use ark_bn254::Fr;

use crate::{prover::generate_proof, verifier::verify_proof};

mod core;
mod prover;
mod verifier;

fn main() {
    let blowup_factor = 4;
    let num_queries = 5;
    let input1 = Fr::from(3);
    let input2 = Fr::from(5);
    let target_index = 10;
    let (proof, public_values) =
        generate_proof(input1, input2, target_index, blowup_factor, num_queries);

    verify_proof(&proof, &public_values);
}
