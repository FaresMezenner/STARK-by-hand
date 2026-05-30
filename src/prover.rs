use ark_bn254::Fr;
use ark_ff::{Field, UniformRand};
use ark_ff::{One, Zero};
use ark_poly::univariate::{DenseOrSparsePolynomial, DensePolynomial};
use ark_poly::{DenseUVPolynomial, EvaluationDomain, GeneralEvaluationDomain, Polynomial};
use rand::thread_rng;

use crate::core::{
    PublicValues, compute_merkle_root, extract_path_from_merkle_tree, fr_to_bytes,
    integer_from_hash, interpolate_line_from_two_points, next_power_of_two, random_fr_from_hash,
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
    pub out_of_domain_value: Option<Fr>,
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
    pub fri_initial_poly: Option<DensePolynomial<Fr>>,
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
    pub fri_layers_evals: Vec<Vec<Fr>>,
}

pub struct MerkeTrees {
    pub data1_tree: Vec<Vec<[u8; 32]>>,
    pub data2_tree: Vec<Vec<[u8; 32]>>,
    pub data3_tree: Vec<Vec<[u8; 32]>>,
    pub initialization_tree: Vec<Vec<[u8; 32]>>,
    pub transition_tree: Vec<Vec<[u8; 32]>>,
    pub termination_tree: Vec<Vec<[u8; 32]>>,
    pub validity_tree: Option<Vec<Vec<[u8; 32]>>>,
    pub fri_initial_tree: Option<Vec<Vec<[u8; 32]>>>,
    pub fri_layers_trees: Option<Vec<Vec<Vec<[u8; 32]>>>>,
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

pub struct QueryOpening {
    pub value: Fr,
    pub merkle_path: Vec<[u8; 32]>,
}

pub struct FRIQueryOpening {
    pub opening_at_q: QueryOpening,
    pub opening_at_minus_q: QueryOpening,
}

pub struct QueryOpenings {
    pub data1_opening: QueryOpening,
    pub data2_opening: QueryOpening,
    pub data3_opening: QueryOpening,
    pub initialization_opening: QueryOpening,
    pub transition_opening: QueryOpening,
    pub termination_opening: QueryOpening,
    pub validity_opening: QueryOpening,
    pub initial_fri_opening: FRIQueryOpening,
    pub fri_openings: Vec<FRIQueryOpening>,
    pub final_fri_layer: Fr,
}

pub struct PolynomialsCommitments {
    pub data1_poly_commitment: [u8; 32],
    pub data2_poly_commitment: [u8; 32],
    pub data3_poly_commitment: [u8; 32],
    pub initialization_poly_commitment: [u8; 32],
    pub transition_poly_commitment: [u8; 32],
    pub termination_poly_commitment: [u8; 32],
    pub validity_poly_commitment: [u8; 32],
}

pub struct Proof {
    pub polynomials_commitments: PolynomialsCommitments,
    pub fri_initial_poly_commitment: [u8; 32],
    pub fri_layers_commitments: Vec<[u8; 32]>,
    pub deep_values: DEEPValues,
    pub queries_openings: Vec<QueryOpenings>,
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
    let mut transition: Vec<Fr> = Vec::from([Fr::zero()]);
    let mut termination: Vec<Fr> = Vec::from([Fr::zero()]);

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
        out_of_domain_value: None,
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
        fri_initial_poly: None,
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
        fri_layers_evals: Vec::new(),
    }
}

pub fn calculate_trace_polynomials_merkle_trees(
    evaluated_polynomials: &EvaluatedPolynomials,
) -> MerkeTrees {
    MerkeTrees {
        data1_tree: compute_merkle_root(
            &evaluated_polynomials
                .data1_poly_evaluation
                .iter()
                .map(|x| *x)
                .collect::<Vec<Fr>>(),
        )
        .0,
        data2_tree: compute_merkle_root(
            &evaluated_polynomials
                .data2_poly_evaluation
                .iter()
                .map(|x| *x)
                .collect::<Vec<Fr>>(),
        )
        .0,
        data3_tree: compute_merkle_root(
            &evaluated_polynomials
                .data3_poly_evaluation
                .iter()
                .map(|x| *x)
                .collect::<Vec<Fr>>(),
        )
        .0,
        initialization_tree: compute_merkle_root(
            &evaluated_polynomials
                .control_initialization_poly_evaluation
                .iter()
                .map(|x| *x)
                .collect::<Vec<Fr>>(),
        )
        .0,
        transition_tree: compute_merkle_root(
            &evaluated_polynomials
                .control_transition_poly_evaluation
                .iter()
                .map(|x| *x)
                .collect::<Vec<Fr>>(),
        )
        .0,
        termination_tree: compute_merkle_root(
            &evaluated_polynomials
                .control_termination_poly_evaluation
                .iter()
                .map(|x| *x)
                .collect::<Vec<Fr>>(),
        )
        .0,
        validity_tree: None,
        fri_initial_tree: None,
        fri_layers_trees: None,
    }
}

pub fn treat_constraints(
    polynomials: &mut Polynomials,
    evaluated_polynomials: &mut EvaluatedPolynomials,
    trees: &MerkeTrees,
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
            trees.data1_tree.last().unwrap()[0],
            trees.data2_tree.last().unwrap()[0],
            trees.data3_tree.last().unwrap()[0],
            trees.initialization_tree.last().unwrap()[0],
            trees.transition_tree.last().unwrap()[0],
            trees.termination_tree.last().unwrap()[0],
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
    trees: &mut MerkeTrees,
    public_values: &PublicValues,
) {
    let domain = &public_values.domain;
    let extended_domain = &public_values.extended_domain;
    let shift = public_values.shift;
    // calculating the vansihing polynomial over the domain: Z(X) = (x-g^0)(x-g^1)...(x-g^{n-1})
    let mut z_coeffs = vec![Fr::zero(); domain.size() + 1];
    z_coeffs[0] = -Fr::one();
    z_coeffs[domain.size()] = Fr::one();

    let vanishing_poly = DensePolynomial::from_coefficients_vec(z_coeffs);

    let validity_poly =
        DenseOrSparsePolynomial::from(polynomials.mixed_constraint_poly.as_ref().unwrap())
            .divide(&DenseOrSparsePolynomial::from(&vanishing_poly))
            .expect("Vanishing polynomial should divide the mixed constraint polynomial");

    let evaluated_validity_poly =
        evaluate_on_shifted_extended_domain(&validity_poly.coeffs, extended_domain, shift);

    let validity_tree = compute_merkle_root(&evaluated_validity_poly).0;

    polynomials.validity_poly = Some(validity_poly);
    evaluated_polynomials.validity_poly_evaluation = Some(evaluated_validity_poly);
    trees.validity_tree = Some(validity_tree);
}

pub fn sample_deep_point(public_values: &PublicValues, trees: &MerkeTrees) -> Fr {
    let seed = [
        trees.data1_tree.last().unwrap()[0],
        trees.data2_tree.last().unwrap()[0],
        trees.data3_tree.last().unwrap()[0],
        trees.initialization_tree.last().unwrap()[0],
        trees.transition_tree.last().unwrap()[0],
        trees.termination_tree.last().unwrap()[0],
        trees
            .validity_tree
            .as_ref()
            .unwrap_or(&vec![vec![[0u8; 32]]])
            .last()
            .unwrap()[0],
    ]
    .concat();

    let mut z = random_fr_from_hash(&seed);

    let shift = public_values.shift;
    let shift_inv = shift.inverse().unwrap();

    // ensure that z is not in the extended domain
    loop {
        if !public_values
            .extended_domain
            .evaluate_vanishing_polynomial(z * shift_inv)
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
    trees: &MerkeTrees,
    public_values: &PublicValues,
    trace: &mut ProverExecutionTrace,
) -> (DEEPValues, DEEPPolynomials) {
    let z = sample_deep_point(public_values, trees);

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

    trace.out_of_domain_value = Some(z);

    (deep_values, deep_polynomials)
}

pub fn initial_fri_calculation(
    deep_polynomials: &DEEPPolynomials,
    trace: &ProverExecutionTrace,
    trees: &mut MerkeTrees,
    public_values: &PublicValues,
    polynomials: &mut Polynomials,
    deep_values: &DEEPValues,
) {
    let deep_mixing_factor = random_fr_from_hash(
        &[
            trees.data1_tree.last().unwrap()[0],
            trees.data2_tree.last().unwrap()[0],
            trees.data3_tree.last().unwrap()[0],
            trees.initialization_tree.last().unwrap()[0],
            trees.transition_tree.last().unwrap()[0],
            trees.termination_tree.last().unwrap()[0],
            trees
                .validity_tree
                .as_ref()
                .unwrap_or(&vec![vec![[0u8; 32]]])
                .last()
                .unwrap()[0],
            fr_to_bytes(
                trace
                    .out_of_domain_value
                    .as_ref()
                    .expect("out of domain value must be set"),
            ),
            fr_to_bytes(&deep_values.data1_at_z),
            fr_to_bytes(&deep_values.data2_at_z),
            fr_to_bytes(&deep_values.data3_at_z),
            fr_to_bytes(&deep_values.initialization_at_z),
            fr_to_bytes(&deep_values.transition_at_z),
            fr_to_bytes(&deep_values.termination_at_z),
            fr_to_bytes(&deep_values.validity_at_z),
        ]
        .concat(),
    );
    let f0 = &deep_polynomials.data1_deep_poly
        + &deep_polynomials.data2_deep_poly * deep_mixing_factor.pow(&[1])
        + &deep_polynomials.data3_deep_poly * deep_mixing_factor.pow(&[2])
        + &deep_polynomials.initialization_deep_poly * deep_mixing_factor.pow(&[3])
        + &deep_polynomials.transition_deep_poly * deep_mixing_factor.pow(&[4])
        + &deep_polynomials.termination_deep_poly * deep_mixing_factor.pow(&[5])
        + &deep_polynomials.validity_deep_poly * deep_mixing_factor.pow(&[6]);

    let initial_fri_tree = compute_merkle_root(&evaluate_on_shifted_extended_domain(
        &f0.coeffs,
        &public_values.extended_domain,
        public_values.shift,
    ))
    .0;

    trees.fri_initial_tree = Some(initial_fri_tree);
    polynomials.fri_initial_poly = Some(f0);
}

fn calculate_fri_layer(evals: &[Fr], beta: Fr, domain: &[Fr]) -> (Vec<Fr>, Vec<Fr>) {
    let n = evals.len();
    let half = n / 2;

    let mut next_evals = Vec::with_capacity(half);
    let mut next_domain = Vec::with_capacity(half);

    for i in 0..half {
        let x = domain[i];
        let fx = evals[i];
        let fnx = evals[i + half];

        let two_inv = Fr::from(2u64).inverse().unwrap();
        let g = (fx + fnx) * two_inv;
        let h = (fx - fnx) * two_inv * x.inverse().unwrap();

        next_evals.push(g + beta * h);
        next_domain.push(x * x);
    }
    (next_evals, next_domain)
}

fn calculate_fri_layers(
    initial_fri_poly: &DensePolynomial<Fr>,
    trees: &mut MerkeTrees,
    public_values: &PublicValues,
    trace: &ProverExecutionTrace,
    polynomials_evaluations: &mut EvaluatedPolynomials,
) {
    let extended_domain = &public_values.extended_domain;
    let mut next_evals = evaluate_on_shifted_extended_domain(
        &initial_fri_poly.coeffs,
        extended_domain,
        public_values.shift,
    );
    let mut next_domain: Vec<Fr> = extended_domain
        .elements()
        .map(|x| public_values.shift * x)
        .collect();
    let mut beta_seed = Vec::from([
        trees.data1_tree.last().unwrap()[0],
        trees.data2_tree.last().unwrap()[0],
        trees.data3_tree.last().unwrap()[0],
        trees.initialization_tree.last().unwrap()[0],
        trees.transition_tree.last().unwrap()[0],
        trees.termination_tree.last().unwrap()[0],
        trees
            .validity_tree
            .as_ref()
            .unwrap_or(&vec![vec![[0u8; 32]]])
            .last()
            .unwrap()[0],
        fr_to_bytes(
            trace
                .out_of_domain_value
                .as_ref()
                .expect("out of domain value must be set"),
        ),
        trees
            .fri_initial_tree
            .as_ref()
            .unwrap_or(&vec![vec![[0u8; 32]]])
            .last()
            .unwrap()[0],
    ]);
    let mut fri_layer_trees = Vec::new();
    loop {
        let beta = random_fr_from_hash(&beta_seed.concat());
        (next_evals, next_domain) = calculate_fri_layer(&next_evals, beta, &next_domain);
        let fri_layer_tree = compute_merkle_root(&next_evals).0;
        beta_seed.push(fri_layer_tree.last().unwrap()[0]);
        fri_layer_trees.push(fri_layer_tree);
        polynomials_evaluations
            .fri_layers_evals
            .push(next_evals.clone());
        if next_evals.len() == 1 {
            break;
        }
    }

    trees.fri_layers_trees = Some(fri_layer_trees);
}

fn calculate_query_openings(
    query: Fr,
    query_index: usize,
    polynomials: &Polynomials,
    trees: &MerkeTrees,
    public_values: &PublicValues,
    evaluated_polynomials: &EvaluatedPolynomials,
) -> QueryOpenings {
    let extended_domain = &public_values.extended_domain;
    // we start with the trace polynomials openings
    let data1_opening = QueryOpening {
        value: polynomials.data1_poly.evaluate(&query),
        merkle_path: extract_path_from_merkle_tree(&query_index, &trees.data1_tree),
    };
    let data2_opening = QueryOpening {
        value: polynomials.data2_poly.evaluate(&query),
        merkle_path: extract_path_from_merkle_tree(&query_index, &trees.data2_tree),
    };
    let data3_opening = QueryOpening {
        value: polynomials.data3_poly.evaluate(&query),
        merkle_path: extract_path_from_merkle_tree(&query_index, &trees.data3_tree),
    };
    let initialization_opening = QueryOpening {
        value: polynomials.initialization_poly.evaluate(&query),
        merkle_path: extract_path_from_merkle_tree(&query_index, &trees.initialization_tree),
    };
    let transition_opening = QueryOpening {
        value: polynomials.transition_poly.evaluate(&query),
        merkle_path: extract_path_from_merkle_tree(&query_index, &trees.transition_tree),
    };
    let termination_opening = QueryOpening {
        value: polynomials.termination_poly.evaluate(&query),
        merkle_path: extract_path_from_merkle_tree(&query_index, &trees.termination_tree),
    };
    let validity_opening = QueryOpening {
        value: polynomials.validity_poly.as_ref().unwrap().evaluate(&query),
        merkle_path: extract_path_from_merkle_tree(
            &query_index,
            trees.validity_tree.as_ref().unwrap(),
        ),
    };
    let initial_fri_opening_at_q = QueryOpening {
        value: polynomials
            .fri_initial_poly
            .as_ref()
            .unwrap()
            .evaluate(&query),
        merkle_path: extract_path_from_merkle_tree(
            &query_index,
            trees.fri_initial_tree.as_ref().unwrap(),
        ),
    };

    let initial_fri_opening_at_minus_q = QueryOpening {
        value: polynomials
            .fri_initial_poly
            .as_ref()
            .unwrap()
            .evaluate(&(-query)),
        merkle_path: extract_path_from_merkle_tree(
            &((query_index + extended_domain.size() / 2) % extended_domain.size()),
            trees.fri_initial_tree.as_ref().unwrap(),
        ),
    };

    let initial_fri_opening = FRIQueryOpening {
        opening_at_q: initial_fri_opening_at_q,
        opening_at_minus_q: initial_fri_opening_at_minus_q,
    };

    // for the fri layers openings we need to calculate the query index in each layer domain
    let mut previous_layer_domain_size = extended_domain.size();
    let mut previous_layer_query_index = query_index;
    let mut previous_layer_query = query;
    let mut fri_openings = Vec::new();
    let mut final_fri_layer = Fr::zero();
    for (current_layer_evals, current_layer_tree) in evaluated_polynomials
        .fri_layers_evals
        .iter()
        .zip(trees.fri_layers_trees.as_ref().unwrap().iter())
    {
        if current_layer_evals.len() == 1 {
            final_fri_layer = current_layer_evals[0];
            break;
        }
        let current_layer_query = previous_layer_query * previous_layer_query;
        let current_layer_domain_size = previous_layer_domain_size / 2;
        let current_layer_query_index = previous_layer_query_index % current_layer_domain_size;
        let current_layer_value_at_q = current_layer_evals[current_layer_query_index].clone();
        let current_layer_value_at_minus_q = current_layer_evals[(current_layer_query_index
            + current_layer_domain_size / 2)
            % current_layer_domain_size]
            .clone();
        let current_layer_opening_at_q = QueryOpening {
            value: current_layer_value_at_q,
            merkle_path: extract_path_from_merkle_tree(
                &current_layer_query_index,
                &current_layer_tree,
            ),
        };
        let current_layer_opening_at_minus_q = QueryOpening {
            value: current_layer_value_at_minus_q,
            merkle_path: extract_path_from_merkle_tree(
                &((current_layer_query_index + current_layer_domain_size / 2)
                    % current_layer_domain_size),
                &current_layer_tree,
            ),
        };
        let current_layer_opening = FRIQueryOpening {
            opening_at_q: current_layer_opening_at_q,
            opening_at_minus_q: current_layer_opening_at_minus_q,
        };
        fri_openings.push(current_layer_opening);
        previous_layer_query = current_layer_query;
        previous_layer_query_index = current_layer_query_index;
        previous_layer_domain_size = current_layer_domain_size;
    }

    QueryOpenings {
        data1_opening,
        data2_opening,
        data3_opening,
        initialization_opening,
        transition_opening,
        termination_opening,
        validity_opening,
        initial_fri_opening,
        fri_openings,
        final_fri_layer,
    }
}

pub fn generate_proof(
    input1: Fr,
    input2: Fr,
    target_index: usize,
    blowup_factor: usize,
    num_queries: usize,
) -> (Proof, PublicValues) {
    let mut execution_trace = generate_execution_trace(target_index, input1, input2);
    let domain = GeneralEvaluationDomain::new(execution_trace.trace_length).unwrap();
    let extended_domain =
        GeneralEvaluationDomain::new(execution_trace.trace_length * blowup_factor).unwrap();
    let public_values = PublicValues {
        domain,
        extended_domain,
        shift: domain.group_gen(),
        blowup_factor,
        num_queries,
    };
    let mut trace_polynomials = generate_trace_polynomials(&execution_trace, &public_values);
    let mut evaluated_polynomials = evaluate_trace_polynomials(&trace_polynomials, &public_values);
    let mut trees = calculate_trace_polynomials_merkle_trees(&evaluated_polynomials);

    treat_constraints(
        &mut trace_polynomials,
        &mut evaluated_polynomials,
        &trees,
        &public_values,
        &execution_trace,
    );

    treat_validity_polynomial(
        &mut trace_polynomials,
        &mut evaluated_polynomials,
        &mut trees,
        &public_values,
    );

    let polynomials_commitments = PolynomialsCommitments {
        data1_poly_commitment: trees.data1_tree.last().unwrap()[0],
        data2_poly_commitment: trees.data2_tree.last().unwrap()[0],
        data3_poly_commitment: trees.data3_tree.last().unwrap()[0],
        initialization_poly_commitment: trees.initialization_tree.last().unwrap()[0],
        transition_poly_commitment: trees.transition_tree.last().unwrap()[0],
        termination_poly_commitment: trees.termination_tree.last().unwrap()[0],
        validity_poly_commitment: trees.validity_tree.as_ref().unwrap().last().unwrap()[0],
    };

    let (deep_values, deep_polynomials) = generate_deep_values(
        &trace_polynomials,
        &trees,
        &public_values,
        &mut execution_trace,
    );

    initial_fri_calculation(
        &deep_polynomials,
        &execution_trace,
        &mut trees,
        &public_values,
        &mut trace_polynomials,
        &deep_values,
    );

    calculate_fri_layers(
        trace_polynomials.fri_initial_poly.as_ref().unwrap(),
        &mut trees,
        &public_values,
        &execution_trace,
        &mut evaluated_polynomials,
    );

    let mut query_seed = Vec::new();
    query_seed.extend_from_slice(&polynomials_commitments.data1_poly_commitment);
    query_seed.extend_from_slice(&polynomials_commitments.data2_poly_commitment);
    query_seed.extend_from_slice(&polynomials_commitments.data3_poly_commitment);
    query_seed.extend_from_slice(&polynomials_commitments.initialization_poly_commitment);
    query_seed.extend_from_slice(&polynomials_commitments.transition_poly_commitment);
    query_seed.extend_from_slice(&polynomials_commitments.termination_poly_commitment);
    query_seed.extend_from_slice(&polynomials_commitments.validity_poly_commitment);
    query_seed.extend_from_slice(&fr_to_bytes(&deep_values.data1_at_z));
    query_seed.extend_from_slice(&fr_to_bytes(&deep_values.data2_at_z));
    query_seed.extend_from_slice(&fr_to_bytes(&deep_values.data2_tap_at_z));
    query_seed.extend_from_slice(&fr_to_bytes(&deep_values.data3_at_z));
    query_seed.extend_from_slice(&fr_to_bytes(&deep_values.data3_tap_at_z));
    query_seed.extend_from_slice(&fr_to_bytes(&deep_values.initialization_at_z));
    query_seed.extend_from_slice(&fr_to_bytes(&deep_values.transition_at_z));
    query_seed.extend_from_slice(&fr_to_bytes(&deep_values.termination_at_z));
    query_seed.extend_from_slice(&fr_to_bytes(&deep_values.validity_at_z));
    query_seed.extend_from_slice(&trees.fri_initial_tree.as_ref().unwrap().last().unwrap()[0]);
    if let Some(layers) = trees.fri_layers_trees.as_ref() {
        for layer in layers {
            query_seed.extend_from_slice(&layer.last().unwrap()[0]);
        }
    }
    let extended_domain = &public_values.extended_domain;
    let extended_generator = extended_domain.group_gen();
    let extended_domain_size = extended_domain.size();
    let num_queries = public_values.num_queries;
    let mut queries_openings = Vec::new();
    for _ in 0..num_queries {
        let random_index = integer_from_hash(&query_seed, extended_domain_size) as usize;
        let query = public_values.shift * extended_generator.pow(&[random_index as u64]);
        let query_opening = calculate_query_openings(
            query,
            random_index,
            &trace_polynomials,
            &trees,
            &public_values,
            &evaluated_polynomials,
        );
        queries_openings.push(query_opening);
        query_seed.extend_from_slice(&fr_to_bytes(&query));
    }

    (
        Proof {
            polynomials_commitments,
            deep_values,
            queries_openings,
            fri_initial_poly_commitment: trees.fri_initial_tree.as_ref().unwrap().last().unwrap()
                [0],
            fri_layers_commitments: trees
                .fri_layers_trees
                .as_ref()
                .unwrap()
                .iter()
                .map(|layer| layer.last().unwrap()[0])
                .collect(),
        },
        public_values,
    )
}
