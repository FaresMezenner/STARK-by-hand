use ark_bn254::Fr;
use ark_ff::{BigInteger, Field, One, PrimeField, Zero};
use ark_poly::{
    DenseUVPolynomial, EvaluationDomain, GeneralEvaluationDomain, univariate::DensePolynomial,
};
use sha2::{Digest, Sha256};

pub struct PublicValues {
    pub domain: GeneralEvaluationDomain<Fr>,
    pub extended_domain: GeneralEvaluationDomain<Fr>,
    pub shift: Fr,
    pub num_queries: usize,
    pub input1: Fr,
    pub input2: Fr,
    pub output: Fr,
}

pub fn next_power_of_two(n: usize) -> usize {
    if n == 0 {
        return 1;
    }
    let mut power = 1;
    while power < n {
        power *= 2;
    }
    power
}

pub fn fr_to_bytes(fr: &Fr) -> [u8; 32] {
    let bigint = fr.into_bigint();
    let bytes = bigint.to_bytes_le();
    bytes
        .try_into()
        .expect("Fr element should fit into 32 bytes")
}
pub fn hash_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(left);
    hasher.update(right);
    hasher
        .finalize()
        .try_into()
        .expect("Hash output should be 32 bytes")
}

pub fn hash_leaf(value: &Fr) -> [u8; 32] {
    let bytes = fr_to_bytes(value);
    Sha256::digest(bytes)
        .try_into()
        .expect("Hash output should be 32 bytes")
}

pub fn compute_merkle_root(leaves_values: &[Fr]) -> (Vec<Vec<[u8; 32]>>, [u8; 32]) {
    assert!(
        !leaves_values.is_empty(),
        "merkle tree requires at least one leaf"
    );

    let mut current_level: Vec<[u8; 32]> = leaves_values.iter().map(hash_leaf).collect();
    let mut merkle_tree: Vec<Vec<[u8; 32]>> = Vec::new();

    while current_level.len() > 1 {
        merkle_tree.push(current_level.clone());
        current_level = current_level
            .chunks(2)
            .map(|chunk| {
                let left = chunk[0];
                let right = if chunk.len() > 1 { chunk[1] } else { [0u8; 32] };
                hash_pair(&left, &right)
            })
            .collect();
    }
    merkle_tree.push(current_level.clone());
    (merkle_tree, current_level[0])
}

pub fn random_fr_from_hash(input: &[u8]) -> Fr {
    let hash = sha2::Sha256::digest(input);
    let mut bytes = [0u8; 32];
    bytes.copy_from_slice(&hash);
    Fr::from_le_bytes_mod_order(&bytes)
}

pub fn interpolate_line_from_two_points(x0: Fr, y0: Fr, x1: Fr, y1: Fr) -> DensePolynomial<Fr> {
    assert_ne!(x0, x1, "interpolation points must be distinct");

    let slope = (y1 - y0) * (x1 - x0).inverse().unwrap();
    let intercept = y0 - slope * x0;

    DensePolynomial::from_coefficients_vec(vec![intercept, slope])
}

pub fn extract_path_from_merkle_tree(
    index: &usize,
    merkle_tree: &[Vec<[u8; 32]>],
) -> Vec<[u8; 32]> {
    let mut path = Vec::with_capacity(merkle_tree.len());
    let mut current_index = index.clone();
    for level in merkle_tree.iter().take(merkle_tree.len().saturating_sub(1)) {
        // push the sibling of the current node, since the verifier will need the siblings to recalculate the root
        let sibling_index = if current_index % 2 == 0 {
            current_index + 1
        } else {
            current_index - 1
        };
        path.push(level[sibling_index]);

        current_index /= 2;
    }
    path
}

pub fn integer_from_hash(hash: &[u8], modulus: usize) -> usize {
    if modulus == 0 {
        return 0;
    }
    let mut result: usize = 0;
    for byte in hash {
        result = (result.wrapping_mul(256).wrapping_add(*byte as usize)) % modulus;
    }
    result
}

pub fn sample_deep_point(public_values: &PublicValues, seed: &[u8]) -> Fr {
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
