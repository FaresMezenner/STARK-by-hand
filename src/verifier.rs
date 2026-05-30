use ark_bn254::Fr;
use ark_ff::{Field, One, Zero};
use ark_poly::{DenseUVPolynomial, EvaluationDomain, Polynomial, univariate::DensePolynomial};

use crate::{
    core::{
        PublicValues, fr_to_bytes, hash_leaf, hash_pair, integer_from_hash,
        interpolate_line_from_two_points, random_fr_from_hash, sample_deep_point,
    },
    prover::{DEEPValues, FRIQueryOpening, PolynomialsCommitments, Proof, QueryOpenings},
};

fn check_relation_at_z(
    deep_values: &DEEPValues,
    public_values: &PublicValues,
    polynomials_commitments: &PolynomialsCommitments,
) -> Fr {
    let domain = &public_values.domain;
    let z_seed = [
        polynomials_commitments.data1_poly_commitment,
        polynomials_commitments.data2_poly_commitment,
        polynomials_commitments.data3_poly_commitment,
        polynomials_commitments.initialization_poly_commitment,
        polynomials_commitments.transition_poly_commitment,
        polynomials_commitments.termination_poly_commitment,
        polynomials_commitments.validity_poly_commitment,
    ]
    .concat();
    let z = sample_deep_point(public_values, &z_seed);
    // calculate the vanishing polynomial at z
    let mut z_coeffs = vec![Fr::zero(); domain.size() + 1];
    z_coeffs[0] = -Fr::one();
    z_coeffs[domain.size()] = Fr::one();
    let vanishing_poly = DensePolynomial::from_coefficients_vec(z_coeffs);
    let vanishing_at_z = vanishing_poly.evaluate(&z);

    // calculate C(z) from the deep values
    let c_0 = (deep_values.initialization_at_z + deep_values.transition_at_z)
        * (deep_values.data1_at_z + deep_values.data2_at_z - deep_values.data3_at_z);
    let c_1 = deep_values.initialization_at_z * (deep_values.data1_at_z - public_values.input1);
    let c_2 = deep_values.initialization_at_z * (deep_values.data2_at_z - public_values.input2);
    let c_3 = deep_values.termination_at_z * (deep_values.data3_at_z - public_values.output);
    let c_4 = deep_values.transition_at_z * (deep_values.data1_at_z - deep_values.data2_tap_at_z);
    let c5 = deep_values.transition_at_z * (deep_values.data2_at_z - deep_values.data3_tap_at_z);
    let constrain_mixing_parameter = random_fr_from_hash(
        &[
            polynomials_commitments.data1_poly_commitment,
            polynomials_commitments.data2_poly_commitment,
            polynomials_commitments.data3_poly_commitment,
            polynomials_commitments.initialization_poly_commitment,
            polynomials_commitments.transition_poly_commitment,
            polynomials_commitments.termination_poly_commitment,
        ]
        .concat(),
    );
    let c_z = c_0
        + c_1 * constrain_mixing_parameter
        + c_2 * constrain_mixing_parameter.pow([2])
        + c_3 * constrain_mixing_parameter.pow([3])
        + c_4 * constrain_mixing_parameter.pow([4])
        + c5 * constrain_mixing_parameter.pow([5]);

    // checking the relation V(z)*Z(z) = C(z)
    let v_at_z = deep_values.validity_at_z;
    assert_eq!(
        v_at_z * vanishing_at_z,
        c_z,
        "Relation V(X)=C(X)/Z(X) does not hold at z"
    );

    return z;
}

fn verify_merke_path(leaf: Fr, path: &Vec<[u8; 32]>, commited_root: [u8; 32], index: usize) {
    let current_hash = compute_merkle_path_root(leaf, path, index);

    assert_eq!(
        current_hash, commited_root,
        "Merkle path verification failed: expected root does not match computed root"
    );
}

fn compute_merkle_path_root(leaf: Fr, path: &Vec<[u8; 32]>, index: usize) -> [u8; 32] {
    let mut current_hash = hash_leaf(&leaf);
    let mut current_index = index;
    for sibling_hash in path {
        if current_index % 2 == 0 {
            current_hash = hash_pair(&current_hash, sibling_hash);
        } else {
            current_hash = hash_pair(sibling_hash, &current_hash);
        }
        current_index /= 2;
    }
    current_hash
}

fn verify_polynomial_evaluation(
    polynomials_commitments: &PolynomialsCommitments,
    query_openings: &QueryOpenings,
    query_index: usize,
) {
    // verify the opening of the trace data polynomials at the query point
    verify_merke_path(
        query_openings.data1_opening.value,
        &query_openings.data1_opening.merkle_path,
        polynomials_commitments.data1_poly_commitment,
        query_index,
    );
    verify_merke_path(
        query_openings.data2_opening.value,
        &query_openings.data2_opening.merkle_path,
        polynomials_commitments.data2_poly_commitment,
        query_index,
    );
    verify_merke_path(
        query_openings.data3_opening.value,
        &query_openings.data3_opening.merkle_path,
        polynomials_commitments.data3_poly_commitment,
        query_index,
    );
    // verify the opening of the initialization polynomial at the query point
    verify_merke_path(
        query_openings.initialization_opening.value,
        &query_openings.initialization_opening.merkle_path,
        polynomials_commitments.initialization_poly_commitment,
        query_index,
    );
    // verify the opening of the transition polynomial at the query point
    verify_merke_path(
        query_openings.transition_opening.value,
        &query_openings.transition_opening.merkle_path,
        polynomials_commitments.transition_poly_commitment,
        query_index,
    );
    // verify the opening of the termination polynomial at the query point
    verify_merke_path(
        query_openings.termination_opening.value,
        &query_openings.termination_opening.merkle_path,
        polynomials_commitments.termination_poly_commitment,
        query_index,
    );
    // verify the opening of the validity polynomial at the query point
    verify_merke_path(
        query_openings.validity_opening.value,
        &query_openings.validity_opening.merkle_path,
        polynomials_commitments.validity_poly_commitment,
        query_index,
    );
}

fn calculate_expeceted_f0(
    deep_values: &DEEPValues,
    query_openings: &QueryOpenings,
    deep_mixing_factor: Fr,
    query: Fr,
    out_of_domain_value: Fr,
    generator_inv: Fr,
) -> Fr {
    let d2_bar_at_q = interpolate_line_from_two_points(
        out_of_domain_value,
        deep_values.data2_at_z,
        generator_inv * out_of_domain_value,
        deep_values.data2_tap_at_z,
    );
    let d3_bar_at_q = interpolate_line_from_two_points(
        out_of_domain_value,
        deep_values.data3_at_z,
        generator_inv * out_of_domain_value,
        deep_values.data3_tap_at_z,
    );

    let d1_deep_poly_at_q = (query_openings.data1_opening.value - deep_values.data1_at_z)
        / (query - out_of_domain_value);
    let d2_deep_poly_at_q = (query_openings.data2_opening.value - d2_bar_at_q.evaluate(&query))
        / ((query - out_of_domain_value) * (query - generator_inv * out_of_domain_value));
    let d3_deep_poly_at_q = (query_openings.data3_opening.value - d3_bar_at_q.evaluate(&query))
        / ((query - out_of_domain_value) * (query - generator_inv * out_of_domain_value));
    let initialization_deep_poly_at_q = (query_openings.initialization_opening.value
        - deep_values.initialization_at_z)
        / (query - out_of_domain_value);
    let transition_deep_poly_at_q = (query_openings.transition_opening.value
        - deep_values.transition_at_z)
        / (query - out_of_domain_value);
    let termination_deep_poly_at_q = (query_openings.termination_opening.value
        - deep_values.termination_at_z)
        / (query - out_of_domain_value);
    let validity_deep_poly_at_q = (query_openings.validity_opening.value
        - deep_values.validity_at_z)
        / (query - out_of_domain_value);

    let expected_f0_at_q = d1_deep_poly_at_q
        + d2_deep_poly_at_q * deep_mixing_factor
        + d3_deep_poly_at_q * deep_mixing_factor.pow([2])
        + initialization_deep_poly_at_q * deep_mixing_factor.pow([3])
        + transition_deep_poly_at_q * deep_mixing_factor.pow([4])
        + termination_deep_poly_at_q * deep_mixing_factor.pow([5])
        + validity_deep_poly_at_q * deep_mixing_factor.pow([6]);
    return expected_f0_at_q;
}

fn verify_f0_computation(
    polynomials_commitments: &PolynomialsCommitments,
    query_openings: &QueryOpenings,
    out_of_domain_value: Fr,
    deep_values: &DEEPValues,
    query: Fr,
    public_values: &PublicValues,
) {
    // verify that the initial FRI opening is correctly computed
    let f0_at_q = query_openings.initial_fri_opening.opening_at_q.value;
    let deep_mixing_factor = random_fr_from_hash(
        &[
            polynomials_commitments.data1_poly_commitment,
            polynomials_commitments.data2_poly_commitment,
            polynomials_commitments.data3_poly_commitment,
            polynomials_commitments.initialization_poly_commitment,
            polynomials_commitments.transition_poly_commitment,
            polynomials_commitments.termination_poly_commitment,
            polynomials_commitments.validity_poly_commitment,
            fr_to_bytes(&out_of_domain_value),
            fr_to_bytes(&deep_values.data1_at_z),
            fr_to_bytes(&deep_values.data2_at_z),
            fr_to_bytes(&deep_values.data2_tap_at_z),
            fr_to_bytes(&deep_values.data3_at_z),
            fr_to_bytes(&deep_values.data3_tap_at_z),
            fr_to_bytes(&deep_values.initialization_at_z),
            fr_to_bytes(&deep_values.transition_at_z),
            fr_to_bytes(&deep_values.termination_at_z),
            fr_to_bytes(&deep_values.validity_at_z),
        ]
        .concat(),
    );
    let expected_f0_at_q = calculate_expeceted_f0(
        deep_values,
        query_openings,
        deep_mixing_factor,
        query,
        out_of_domain_value,
        public_values.domain.group_gen().inverse().unwrap(),
    );
    assert_eq!(
        f0_at_q, expected_f0_at_q,
        "Initial FRI opening does not match expected value based on the query openings and deep values"
    );
}

fn verify_initial_fri_layer(
    fri_opening: &FRIQueryOpening,
    expected_commitment: [u8; 32],
    query_index: usize,
    domain_size: usize,
) {
    verify_merke_path(
        fri_opening.opening_at_q.value,
        &fri_opening.opening_at_q.merkle_path,
        expected_commitment,
        query_index,
    );

    verify_merke_path(
        fri_opening.opening_at_minus_q.value,
        &fri_opening.opening_at_minus_q.merkle_path,
        expected_commitment,
        (query_index + domain_size / 2) % domain_size,
    );
}

fn calculate_expected_value(
    previous_value_at_q: Fr,
    previous_value_at_minus_q: Fr,
    current_query: Fr,
    beta: Fr,
) -> Fr {
    let expected_value_at_q = (((beta + current_query) / (Fr::from(2u64) * current_query))
        * previous_value_at_q)
        + (((beta - current_query) / (Fr::from(2u64) * (-current_query)))
            * previous_value_at_minus_q);
    expected_value_at_q
}

fn verify_final_fri_layer(
    previous_value_at_q: Fr,
    previous_value_at_minus_q: Fr,
    query: Fr,
    beta: Fr,
    fri_final_layer_commitment: [u8; 32],
) {
    let expected_value_at_q =
        calculate_expected_value(previous_value_at_q, previous_value_at_minus_q, query, beta);
    // hashing the expected value and checking that it mathes the final FRI layer commitment
    // because at the final layer we only have one value, every final fold should give us the same
    // commited value

    let expected_final_commitment_with_value_at_q = hash_leaf(&expected_value_at_q);
    assert_eq!(
        expected_final_commitment_with_value_at_q, fri_final_layer_commitment,
        "Final FRI layer commitment does not match expected commitment based on the previous layer's openings and beta"
    );
}

fn verify_query(
    polynomials_commitments: &PolynomialsCommitments,
    initial_fri_commitment: [u8; 32],
    fri_layers_commitments: &Vec<[u8; 32]>,
    final_fri_layer_commitment: [u8; 32],
    query_openings: &QueryOpenings,
    public_values: &PublicValues,
    query: Fr,
    query_index: usize,
    out_of_domain_value: Fr,
    deep_values: &DEEPValues,
) {
    verify_polynomial_evaluation(polynomials_commitments, query_openings, query_index);
    verify_f0_computation(
        polynomials_commitments,
        query_openings,
        out_of_domain_value,
        deep_values,
        query,
        public_values,
    );
    verify_initial_fri_layer(
        &query_openings.initial_fri_opening,
        initial_fri_commitment,
        query_index,
        public_values.extended_domain.size(),
    );
    let mut beta_seed = Vec::from([
        polynomials_commitments.data1_poly_commitment,
        polynomials_commitments.data2_poly_commitment,
        polynomials_commitments.data3_poly_commitment,
        polynomials_commitments.initialization_poly_commitment,
        polynomials_commitments.transition_poly_commitment,
        polynomials_commitments.termination_poly_commitment,
        polynomials_commitments.validity_poly_commitment,
        fr_to_bytes(&out_of_domain_value),
        initial_fri_commitment,
    ]);
    let mut previous_value_at_q = query_openings.initial_fri_opening.opening_at_q.value;
    let mut previous_value_at_minus_q = query_openings.initial_fri_opening.opening_at_minus_q.value;
    let mut current_domain_size = public_values.extended_domain.size() / 2;
    let mut current_query_index = query_index % current_domain_size;
    // let mut current_query = query * query;
    let mut current_query = query;
    for (i, fri_opening) in query_openings.fri_openings.iter().enumerate() {
        // first we verify the openings at q and -q
        verify_merke_path(
            fri_opening.opening_at_q.value,
            &fri_opening.opening_at_q.merkle_path,
            fri_layers_commitments[i],
            current_query_index,
        );
        verify_merke_path(
            fri_opening.opening_at_minus_q.value,
            &fri_opening.opening_at_minus_q.merkle_path,
            fri_layers_commitments[i],
            (current_query_index + current_domain_size / 2) % current_domain_size,
        );

        // and now we verify that this layer is correctly computed from the previous layer
        let beta = random_fr_from_hash(&beta_seed.concat());
        let expected_value_at_q = calculate_expected_value(
            previous_value_at_q,
            previous_value_at_minus_q,
            current_query,
            beta,
        );
        assert_eq!(
            fri_opening.opening_at_q.value, expected_value_at_q,
            "FRI layer {} opening at query does not match expected value based on previous layer's openings and beta",
            i
        );

        beta_seed.push(fri_layers_commitments[i]);

        previous_value_at_q = fri_opening.opening_at_q.value;
        previous_value_at_minus_q = fri_opening.opening_at_minus_q.value;
        current_domain_size /= 2;
        current_query_index = current_query_index % current_domain_size;
        current_query = current_query * current_query;
    }

    // after we go through all the FRI layers, we should be left with a single value that should match the final FRI layer commitment
    verify_final_fri_layer(
        previous_value_at_q,
        previous_value_at_minus_q,
        current_query,
        random_fr_from_hash(&beta_seed.concat()),
        final_fri_layer_commitment,
    );
}

fn verify_queries(proof: &Proof, public_values: &PublicValues, out_of_domain_value: Fr) {
    let polynomials_commitments = &proof.polynomials_commitments;
    let deep_values = &proof.deep_values;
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
    query_seed.extend_from_slice(&proof.fri_initial_poly_commitment);
    for fri_layer_commitment in proof.fri_layers_commitments.iter() {
        query_seed.extend_from_slice(fri_layer_commitment);
    }

    let extended_domain = &public_values.extended_domain;
    let extended_generator = extended_domain.group_gen();
    let extended_domain_size = extended_domain.size();
    let shift = public_values.shift;

    for query_opening in proof.queries_openings.iter() {
        let random_index = integer_from_hash(&query_seed, extended_domain_size) as usize;
        let query = extended_generator.pow([random_index as u64]) * shift;
        verify_query(
            &proof.polynomials_commitments,
            proof.fri_initial_poly_commitment,
            &proof.fri_layers_commitments,
            proof.fri_final_layer_commitment,
            query_opening,
            public_values,
            query,
            random_index,
            out_of_domain_value,
            &proof.deep_values,
        );
        query_seed.extend_from_slice(&fr_to_bytes(&query));
    }
}

pub fn verify_proof(proof: &Proof, public_values: &PublicValues) {
    // first we check the relation at z and get the deep point z
    let z = check_relation_at_z(
        &proof.deep_values,
        public_values,
        &proof.polynomials_commitments,
    );

    // then we verify the queries
    verify_queries(proof, public_values, z);
}
