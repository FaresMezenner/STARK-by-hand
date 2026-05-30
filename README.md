# STARK by hand

IMPORTANT: This implementation is made 100% by hand and no AI was used to think in my place, AI was only used a documentation source, the point is to learn and showcase my understanding of the concepts.

In this repo I will be implementing the [STARK by hand](https://dev.risczero.com/proof-system/stark-by-hand) tutorial.

I will try to explain further the concepts that I found ambiguous or not clear enough in the tutorial, but overall the whole repo is based on it so make sure you have it by your side.

## Defining the domain

In the tutorial they say they use the multiplicative subgroupe $\mathcal{D}(5^{12})$ of $\mathbb{F}_{97}$ which has the size 8.
In our case we will use the minimum power of two that is bigger than the trace length as the size of the domain, using this size we will define the multiplicative subgroup of field `bn254` as shown in the code where we generate the public values.

It is important to not that the maximum size of any subgroupe is limited by $2^{28}$ because it is the maximum power of two size that divides $p-1$ where $p$ is the prime field of `bn254`.

## Defining the constraint polynomials

In the tutorial they don't explain how they get the constraint polynomials, they just say that they are derived from the execution trace polys.
Here are how I derived them:

1. For the fib relation constrain we define the polynomial $p_0(X) = (c_1(X) + c_2(X))(d_1(X) + d_2(X) - d_3(X))$, where $d_i(X)$ is the interpolation polynomial of the data trace column $i$.

2. for the data 1 initialization constrain we define the polynomial $p_1(X) = c_1(X)·(d_1(X) - input1)$, where $c_1(X)$ is the interpolation polynomial of the control column 1 (the initialization column) and $input1$ is the value of the first element in the data 1 trace column.

3. for the data 2 initialization constrain we define the polynomial $p_2(X) = c_1(X)·(d_2(X) - input2)$, where $c_1(X)$ is the interpolation polynomial of the control column 1 (the initialization column) and $input2$ is the value of the first element in the data 2 trace column.

4. for the last row constrain we define the polynomial $p_3(X) = c_3(X)·(d_3(X) - output)$, where $c_3(X)$ is the interpolation polynomial of the control column 3 (the termination column) and $output$ is the value of the last element in the data 3 trace column.

5. For data 2 to data 1 transition constrain we define the polynomial $p_4(X) = c_2(X)·(d_1(X) - d_2(X·g^{-1}))$, where $c_2(X)$ is the interpolation polynomial of the control column 2 (the transition column) and $g$ is the generator of the domain.

6. for data 3 to data 2 transition constrain we define the polynomial $p_5(X) = c_2(X)·(d_2(X) - d_3(X·g^{-1}))$, where $c_2(X)$ is the interpolation polynomial of the control column 2 (the transition column) and $g$ is the generator of the domain.

## DEEP technique values

To use only one query to verify the relation $V(X)=C(X)/Z(X)$ we need to use the DEEP technique where we sample a random point $z$ outside the extended evaluation domain and we evaluate the polynomials at this point and we use the results to prove the relation by verifying that $V(z) = C(z)/Z(z)$.

Now the verifier can't verify this relation directly because they don't have the polynomials and the committed polynomials are only evaluated at the extended evaluation domain, so we need to go back to our evaluation domain and verify that the evaluated polynomials at at the point $z$ are valid.

We do this by defining the DEEP polynomials using the ACTUALLY committed polynomials as shown in the tutorial, and if these polynomials are valid then we can be sure that the evaluated polynomials at the point $z$ are also valid.

## FRI Folding

In my case I already followed the [STARK-Ware START-101 tutorial](https://github.com/FaresMezenner/STARK-101/) to build a STARK using FRI from scracth so there is nothing that I couldn't understand here.
I advice you to check it out if you want to understand how FRI works in details.
