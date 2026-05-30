use ark_bn254::Fr;
use ark_ff::{Field, UniformRand};
use ark_ff::{One, Zero};
use ark_poly::univariate::{DenseOrSparsePolynomial, DensePolynomial};
use ark_poly::{
    DenseUVPolynomial, EvaluationDomain, GeneralEvaluationDomain, Polynomial, domain, polynomial,
};
use rand::{SeedableRng, rngs::StdRng, thread_rng};
use sha2::Digest;

use crate::core::{
    PublicValues, compute_merkle_root, interpolate_line_from_two_points, next_power_of_two,
    random_fr_from_hash,
};

pub struct ProverExecutionTrace {
    pub input1: Fr,
    pub input2: Fr,
    pub output: Fr,
    pub data1: Vec<Fr>,
    pub data2: Vec<Fr>,
    pub data3: Vec<Fr>,
    pub initialization: Vec<Fr>,
    pub transition: Vec<Fr>,
    pub termination: Vec<Fr>,
    pub trace_length: usize,
}

pub struct Polynomials {
    pub data1_poly: DensePolynomial<Fr>,
    pub data2_poly: DensePolynomial<Fr>,
    pub data3_poly: DensePolynomial<Fr>,
    pub initialization_poly: DensePolynomial<Fr>,
    pub transition_poly: DensePolynomial<Fr>,
    pub termination_poly: DensePolynomial<Fr>,
    pub mixed_constraint_poly: Option<DensePolynomial<Fr>>,
    pub validity_poly: Option<DensePolynomial<Fr>>,
}

pub struct EvaluatedPolynomials {
    pub data1_poly_evaluation: Vec<Fr>,
    pub data2_poly_evaluation: Vec<Fr>,
    pub data3_poly_evaluation: Vec<Fr>,
    pub control_initialization_poly_evaluation: Vec<Fr>,
    pub control_transition_poly_evaluation: Vec<Fr>,
    pub control_termination_poly_evaluation: Vec<Fr>,
    pub mixed_constraint_poly_evaluation: Option<Vec<Fr>>,
    pub validity_poly_evaluation: Option<Vec<Fr>>,
}

pub struct Commitments {
    pub data1_commitment: [u8; 32],
    pub data2_commitment: [u8; 32],
    pub data3_commitment: [u8; 32],
    pub initialization_commitment: [u8; 32],
    pub transition_commitment: [u8; 32],
    pub termination_commitment: [u8; 32],
    pub validity_commitment: Option<[u8; 32]>,
}

pub struct DEEPValues {
    pub data1_at_z: Fr,
    pub data2_at_z: Fr,
    pub data2_tap_at_z: Fr,
    pub data3_at_z: Fr,
    pub data3_tap_at_z: Fr,
    pub initialization_at_z: Fr,
    pub transition_at_z: Fr,
    pub termination_at_z: Fr,
    pub validity_at_z: Fr,
}

pub struct DEEPPolynomials {
    pub data1_deep_poly: DensePolynomial<Fr>,
    pub data2_deep_poly: DensePolynomial<Fr>,
    pub data3_deep_poly: DensePolynomial<Fr>,
    pub initialization_deep_poly: DensePolynomial<Fr>,
    pub transition_deep_poly: DensePolynomial<Fr>,
    pub termination_deep_poly: DensePolynomial<Fr>,
    pub validity_deep_poly: DensePolynomial<Fr>,
}

pub fn generate_execution_trace(
    target_index: usize,
    input1: Fr,
    input2: Fr,
) -> ProverExecutionTrace {
    assert!(
        target_index >= 2,
        "Target index must be at least 2 to accommodate input and output columns."
    );

    let mut data1 = Vec::from([input1.clone()]);
    let mut data2 = Vec::from([input2.clone()]);
    let mut data3: Vec<Fr> = Vec::from([input1 + input2]);
    let mut initialization: Vec<Fr> = Vec::from([Fr::one()]);
    let mut transition: Vec<Fr> = Vec::new();
    let mut termination: Vec<Fr> = Vec::from([Fr::one()]);

    for entry_index in 1..=target_index - 2 {
        let value1 = data2[entry_index - 1];
        let value2 = data3[entry_index - 1];
        let computed_value = value1 + value2;
        data1.push(value1.clone());
        data2.push(value2.clone());
        data3.push(computed_value);
        initialization.push(Fr::zero());
        transition.push(Fr::one());
        if entry_index != target_index - 2 {
            termination.push(Fr::zero());
        } else {
            termination.push(Fr::one());
        }
    }

    // get the trace length as the next power of two of the actual trace length
    let mut trace_length = next_power_of_two(target_index - 2);
    // we need the trace legnth to be larger than the actual trace length
    // so we could pad it with random noise
    if trace_length == target_index - 2 {
        trace_length *= 2;
    }
    let mut rng = thread_rng();
    for _ in target_index - 1..trace_length {
        data1.push(Fr::rand(&mut rng));
        data2.push(Fr::rand(&mut rng));
        data3.push(Fr::rand(&mut rng));
        initialization.push(Fr::zero());
        transition.push(Fr::zero());
        termination.push(Fr::zero());
    }

    ProverExecutionTrace {
        input1,
        input2,
        output: data3[target_index - 2],
        data1,
        data2,
        data3,
        initialization,
        transition,
        termination,
        trace_length,
    }
}

fn evaluate_on_shifted_extended_domain(
    coefficients: &[Fr],
    extended_domain: &GeneralEvaluationDomain<Fr>,
    shift: Fr,
) -> Vec<Fr> {
    let shifted_coefficients = coefficients
        .iter()
        .enumerate()
        .map(|(i, coeff)| *coeff * shift.pow(&[i as u64]))
        .collect::<Vec<Fr>>();
    extended_domain.fft(&shifted_coefficients)
}

pub fn generate_trace_polynomials(
    trace: &ProverExecutionTrace,
    public_values: &PublicValues,
) -> Polynomials {
    // running iNTT on the trace columns in the domain og length of the trace to get the trace polynomials
    let domain = &public_values.domain;

    let data1_poly = DensePolynomial::from_coefficients_vec(domain.ifft(&trace.data1));
    let data2_poly = DensePolynomial::from_coefficients_vec(domain.ifft(&trace.data2));
    let data3_poly = DensePolynomial::from_coefficients_vec(domain.ifft(&trace.data3));
    let initialization_poly =
        DensePolynomial::from_coefficients_vec(domain.ifft(&trace.initialization));
    let transition_poly = DensePolynomial::from_coefficients_vec(domain.ifft(&trace.transition));
    let termination_poly = DensePolynomial::from_coefficients_vec(domain.ifft(&trace.termination));

    Polynomials {
        data1_poly,
        data2_poly,
        data3_poly,
        initialization_poly,
        transition_poly,
        termination_poly,
        mixed_constraint_poly: None,
        validity_poly: None,
    }
}

pub fn evaluate_trace_polynomials(
    polynomials: &Polynomials,
    public_values: &PublicValues,
) -> EvaluatedPolynomials {
    let extended_domain = &public_values.extended_domain;

    EvaluatedPolynomials {
        data1_poly_evaluation: evaluate_on_shifted_extended_domain(
            &polynomials.data1_poly.coeffs,
            extended_domain,
            public_values.shift,
        ),
        data2_poly_evaluation: evaluate_on_shifted_extended_domain(
            &polynomials.data2_poly.coeffs,
            extended_domain,
            public_values.shift,
        ),
        data3_poly_evaluation: evaluate_on_shifted_extended_domain(
            &polynomials.data3_poly.coeffs,
            extended_domain,
            public_values.shift,
        ),
        control_initialization_poly_evaluation: evaluate_on_shifted_extended_domain(
            &polynomials.initialization_poly.coeffs,
            extended_domain,
            public_values.shift,
        ),
        control_transition_poly_evaluation: evaluate_on_shifted_extended_domain(
            &polynomials.transition_poly.coeffs,
            extended_domain,
            public_values.shift,
        ),
        control_termination_poly_evaluation: evaluate_on_shifted_extended_domain(
            &polynomials.termination_poly.coeffs,
            extended_domain,
            public_values.shift,
        ),
        mixed_constraint_poly_evaluation: None,
        validity_poly_evaluation: None,
    }
}

pub fn commit_to_trace_polynomials(evaluated_polynomials: &EvaluatedPolynomials) -> Commitments {
    Commitments {
        data1_commitment: compute_merkle_root(
            &evaluated_polynomials
                .data1_poly_evaluation
                .iter()
                .map(|x| *x)
                .collect::<Vec<Fr>>(),
        )
        .1,
        data2_commitment: compute_merkle_root(
            &evaluated_polynomials
                .data2_poly_evaluation
                .iter()
                .map(|x| *x)
                .collect::<Vec<Fr>>(),
        )
        .1,
        data3_commitment: compute_merkle_root(
            &evaluated_polynomials
                .data3_poly_evaluation
                .iter()
                .map(|x| *x)
                .collect::<Vec<Fr>>(),
        )
        .1,
        initialization_commitment: compute_merkle_root(
            &evaluated_polynomials
                .control_initialization_poly_evaluation
                .iter()
                .map(|x| *x)
                .collect::<Vec<Fr>>(),
        )
        .1,
        transition_commitment: compute_merkle_root(
            &evaluated_polynomials
                .control_transition_poly_evaluation
                .iter()
                .map(|x| *x)
                .collect::<Vec<Fr>>(),
        )
        .1,
        termination_commitment: compute_merkle_root(
            &evaluated_polynomials
                .control_termination_poly_evaluation
                .iter()
                .map(|x| *x)
                .collect::<Vec<Fr>>(),
        )
        .1,
        validity_commitment: None,
    }
}

pub fn treat_constraints(
    polynomials: &mut Polynomials,
    evaluated_polynomials: &mut EvaluatedPolynomials,
    commitment: &Commitments,
    public_values: &PublicValues,
    trace: &ProverExecutionTrace,
) {
    let domain = &public_values.domain;
    let extended_domain = &public_values.extended_domain;
    let shift = public_values.shift;
    let generator = domain.group_gen();
    let generator_inv = generator.inverse().unwrap();
    let data1_poly = &polynomials.data1_poly;
    let data2_poly = &polynomials.data2_poly;
    let data3_poly = &polynomials.data3_poly;
    let initialization_poly = &polynomials.initialization_poly;
    let transition_poly = &polynomials.transition_poly;
    let termination_poly = &polynomials.termination_poly;

    let is_fib_relation_valid = data1_poly + data2_poly - data3_poly;
    let is_column1_initialization_valid = initialization_poly
        * (data1_poly - DensePolynomial::from_coefficients_vec(vec![trace.input1]));
    let is_column2_initialization_valid = initialization_poly
        * (data2_poly - DensePolynomial::from_coefficients_vec(vec![trace.input2]));
    let is_column3_termination_valid = termination_poly
        * (data3_poly - DensePolynomial::from_coefficients_vec(vec![trace.output]));

    let data2_previous_poly = DensePolynomial::from_coefficients_vec(
        data2_poly
            .coeffs
            .iter()
            .enumerate()
            .map(|(i, coeff)| *coeff * generator_inv.pow(&[i as u64]))
            .collect(),
    );
    let is_data2_to_data1_transition_valid = transition_poly * (data1_poly - &data2_previous_poly);

    let data3_previous_poly = DensePolynomial::from_coefficients_vec(
        data3_poly
            .coeffs
            .iter()
            .enumerate()
            .map(|(i, coeff)| *coeff * generator_inv.pow(&[i as u64]))
            .collect(),
    );
    let is_data3_to_data2_transition_valid = transition_poly * (data2_poly - &data3_previous_poly);
    let constrain_mixing_parameter = random_fr_from_hash(
        &[
            commitment.data1_commitment,
            commitment.data2_commitment,
            commitment.data3_commitment,
            commitment.initialization_commitment,
            commitment.transition_commitment,
            commitment.termination_commitment,
        ]
        .concat(),
    );

    let mixed_constraint_poly = is_fib_relation_valid * constrain_mixing_parameter.pow(&[0])
        + is_column1_initialization_valid * constrain_mixing_parameter.pow(&[1])
        + is_column2_initialization_valid * constrain_mixing_parameter.pow(&[2])
        + is_column3_termination_valid * constrain_mixing_parameter.pow(&[3])
        + is_data2_to_data1_transition_valid * constrain_mixing_parameter.pow(&[4])
        + is_data3_to_data2_transition_valid * constrain_mixing_parameter.pow(&[5]);

    polynomials.mixed_constraint_poly = Some(mixed_constraint_poly.clone());
    evaluated_polynomials.mixed_constraint_poly_evaluation = Some(
        evaluate_on_shifted_extended_domain(&mixed_constraint_poly.coeffs, extended_domain, shift),
    );
}

pub fn treat_validity_polynomial(
    polynomials: &mut Polynomials,
    evaluated_polynomials: &mut EvaluatedPolynomials,
    commitment: &mut Commitments,
    public_values: &PublicValues,
) {
    let domain = &public_values.domain;
    let extended_domain = &public_values.extended_domain;
    let shift = public_values.shift;
    // calculating the vansihing polynomial over the domain: Z(X) = (x-g^0)(x-g^1)...(x-g^{n-1})
    let vanishing_poly = DensePolynomial::from_coefficients_vec(
        (0..domain.size())
            .map(|i| {
                let root = domain.group_gen().pow(&[i as u64]);
                -root
            })
            .collect(),
    );

    let validity_poly =
        DenseOrSparsePolynomial::from(polynomials.mixed_constraint_poly.as_ref().unwrap())
            .divide(&DenseOrSparsePolynomial::from(&vanishing_poly))
            .expect("Vanishing polynomial should divide the mixed constraint polynomial");

    let evaluated_validity_poly =
        evaluate_on_shifted_extended_domain(&validity_poly.coeffs, extended_domain, shift);

    let validity_commitment = compute_merkle_root(&evaluated_validity_poly).1;

    polynomials.validity_poly = Some(validity_poly);
    evaluated_polynomials.validity_poly_evaluation = Some(evaluated_validity_poly);
    commitment.validity_commitment = Some(validity_commitment);
}

pub fn sample_deep_point(public_values: &PublicValues, commitments: &Commitments) -> Fr {
    let seed = [
        commitments.data1_commitment,
        commitments.data2_commitment,
        commitments.data3_commitment,
        commitments.initialization_commitment,
        commitments.transition_commitment,
        commitments.termination_commitment,
        commitments.validity_commitment.unwrap_or([0u8; 32]),
    ]
    .concat();

    let mut z = random_fr_from_hash(&seed);

    let shift = public_values.shift;
    let shift_inv = shift.inverse().unwrap();

    // ensure that z is not in the extended domain
    loop {
        if !public_values
            .extended_domain
            .evaluate_vanishing_polynomial(z)
            .is_zero()
        {
            break;
        }
        z += Fr::one();
    }

    z
}

pub fn generate_deep_values(
    polynomials: &Polynomials,
    commitments: &Commitments,
    public_values: &PublicValues,
) -> (DEEPValues, DEEPPolynomials) {
    let z = sample_deep_point(public_values, commitments);
    let domain = &public_values.domain;
    let generator = domain.group_gen();
    let generator_inv = generator.inverse().unwrap();

    let deep_values = DEEPValues {
        data1_at_z: polynomials.data1_poly.evaluate(&z),
        data2_at_z: polynomials.data2_poly.evaluate(&z),
        data2_tap_at_z: polynomials.data2_poly.evaluate(&(z * generator_inv)),
        data3_at_z: polynomials.data3_poly.evaluate(&z),
        data3_tap_at_z: polynomials.data3_poly.evaluate(&(z * generator_inv)),
        initialization_at_z: polynomials.initialization_poly.evaluate(&z),
        transition_at_z: polynomials.transition_poly.evaluate(&z),
        termination_at_z: polynomials.termination_poly.evaluate(&z),
        validity_at_z: polynomials.validity_poly.as_ref().unwrap().evaluate(&z),
    };

    let data1_deep_poly = (&polynomials.data1_poly
        - DensePolynomial::from_coefficients_vec(vec![deep_values.data1_at_z]))
        / DensePolynomial::from_coefficients_vec(vec![-z, Fr::one()]);

    // interpolate the tap points: (z, data2_at_z) and (z*generator_inv, data2_tap_at_z)
    let data2_taps_poly = interpolate_line_from_two_points(
        z,
        deep_values.data2_at_z,
        z * generator_inv,
        deep_values.data2_tap_at_z,
    );
    let data2_deep_poly = (&polynomials.data2_poly - &data2_taps_poly)
        / (DensePolynomial::from_coefficients_vec(vec![-z, Fr::one()])
            * DensePolynomial::from_coefficients_vec(vec![-z * generator_inv, Fr::one()]));

    // same logic for data3
    let data3_taps_poly = interpolate_line_from_two_points(
        z,
        deep_values.data3_at_z,
        z * generator_inv,
        deep_values.data3_tap_at_z,
    );
    let data3_deep_poly = (&polynomials.data3_poly - &data3_taps_poly)
        / (DensePolynomial::from_coefficients_vec(vec![-z, Fr::one()])
            * DensePolynomial::from_coefficients_vec(vec![-z * generator_inv, Fr::one()]));

    let initialization_deep_poly = (&polynomials.initialization_poly
        - DensePolynomial::from_coefficients_vec(vec![deep_values.initialization_at_z]))
        / DensePolynomial::from_coefficients_vec(vec![-z, Fr::one()]);
    let transition_deep_poly = (&polynomials.transition_poly
        - DensePolynomial::from_coefficients_vec(vec![deep_values.transition_at_z]))
        / DensePolynomial::from_coefficients_vec(vec![-z, Fr::one()]);
    let termination_deep_poly = (&polynomials.termination_poly
        - DensePolynomial::from_coefficients_vec(vec![deep_values.termination_at_z]))
        / DensePolynomial::from_coefficients_vec(vec![-z, Fr::one()]);
    let validity_deep_poly = (polynomials.validity_poly.as_ref().unwrap()
        - DensePolynomial::from_coefficients_vec(vec![deep_values.validity_at_z]))
        / DensePolynomial::from_coefficients_vec(vec![-z, Fr::one()]);

    let deep_polynomials = DEEPPolynomials {
        data1_deep_poly,
        data2_deep_poly,
        data3_deep_poly,
        initialization_deep_poly,
        transition_deep_poly,
        termination_deep_poly,
        validity_deep_poly,
    };

    (deep_values, deep_polynomials)
}

pub fn fri_commit(deep_polynomials: &DEEPPolynomials) {}
