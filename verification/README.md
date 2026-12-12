# Reproducing the finite computations

The references below follow the [revised manuscript](../arithmetic_of_jacobi_polynomials.pdf). Its Appendices A–C contain the local examples, Kaneko–Zagier cutoff and finite range, and first-derivative calculations. The fixed rational-parameter theorem is now in Appendix D; this reorganization does not change the finite ranges or certificates described here.

## Running the checks

Run the programs from the repository root with Python 3.10 or later, without `-O` so that assertions remain enabled. The following quick checks use only the Python standard library:

```sh
python3 verification/check_manuscript_examples.py
python3 verification/check_cutoff_constants.py
```

They reconstruct the polynomial models, check the small examples and rational logarithm margins, and verify the explicit cutoff constants listed below. The full finite-range verification uses python-flint for polynomial arithmetic and for regenerating the Lean certificate data:

```sh
python3 -m pip install python-flint==0.9.0
python3 verification/run_all.py
```

Each program can also be run separately. It stops if an inequality or certificate fails.

## Finite calculations

| Manuscript calculation | What is checked |
| --- | --- |
| Inequalities in Proposition B.2, four parameter pairs and every degree from 8,333 through 250,000 | Two implementations check both inequalities in every one of the 966,672 cases. The first accumulates prime contributions over residue intervals and uses the series for the logarithm. The second updates the prime contributions by factoring four integers at each degree and encloses logarithms by repeated squaring. [Residue intervals](appendix_b.py) · [Independent check](check_appendix_b_independent.py) |
| Small Kaneko–Zagier irreducibility range | For degrees 1–1,809, Newton polygons and 15,930 modular reductions exclude all possible smaller factors. In degrees 1,810–8,332, the same two inequalities as in Proposition B.2 hold. Together these check 33,328 cases. [Checker](check_kaneko_zagier_irreducibility.py) |
| Finite Galois calculations, assuming irreducibility | For Kaneko–Zagier in degrees below one million, 3,999,945 cases admit the prime pair of Cullinan–Hajir, eight have degree one or two, and 43 use the stored Frobenius witnesses. The script also checks all 46 Legendre quotient polynomials in degrees 3–25. [Checker](check_galois_ranges.py) · [Kaneko–Zagier primes](kz_small_galois_primes.txt) · [Legendre primes](legendre_small_galois_primes.txt) |
| Small Legendre degrees | The order-zero comparison and one-prime irreducibility certificates give a second proof covering all 198 cases in degrees 2–199. [Checker](check_legendre_small.py) |
| Lemma C.2, first derivatives | The original calculation checks 318 inequalities and chooses 254 reductions, with largest prime 317, for the other 80 cases. A second program rechecks the chosen reductions and one full-degree irreducible reduction for each exceptional polynomial, with largest prime 2311. [Original calculation](appendix_c.py) · [Frobenius and gcd checker](check_factor_degrees.py) · [Prime witnesses](appendix_c_primes.txt) |
| Independent Newton-polygon proof of the 80 exceptions | Polygons at primes up to 151 settle 77 cases directly. One translated polygon settles a further case. Only degree two remains in the last two cases, where scalar root tests modulo 13 and 193 finish the proof. [Checker](check_derivative_newton.py) · [Dumas's product rule, pp. 216–217](https://www.numdam.org/item/JMPA_1906_6_2__191_0/) |
| Normalizations, small examples and cutoff constants | The checks reconstruct all 398 derivative models and 50 Legendre quotient models from the Legendre three-term recurrence, and all 43 exceptional Kaneko–Zagier models from the defining Jacobi sum. They also check the ten residual small degrees in the order-zero Legendre comparison, the Appendix A cubic and Newton polygons, the rational logarithm margins in Appendix C, and the endpoint comparisons in Section 5.2 and Appendix B.1. [Polynomial examples](check_manuscript_examples.py) · [Cutoff constants](check_cutoff_constants.py) |

For every degree $8333\le n\le250000$ and all four parameter pairs, the independent checker gives $\Delta_n/n\ge 0.136734$ and $|D_{2,n}\log 2-D_{3,n}\log 3|/n\le 0.262378$. The proof requires the first quantity to exceed $0.001$ and the second to be at most $0.9$. Both reported bounds are rounded outwards.

## Role in the Lean development

Proposition B.2 establishes irreducibility for every degree from 1 through 250,000. The inequalities for degrees 8,333–250,000 enter the Lean development as a computational hypothesis; both Python implementations check every case in this range. For degrees 1–8,332, the Lean proof uses Cullinan–Hajir's published irreducibility computation through modular index $10^5$. The supplementary checker independently verifies this smaller degree range as described in the table.

For Kaneko–Zagier Galois groups in degrees below one million, the Lean proof uses the published result conditional on irreducibility, through modular index $10^9$. The supplementary Galois program independently checks the cases used here. The [main README](../README.md#what-the-lean-proofs-use) identifies the imported mathematical inputs and the public Lean declarations.

For the first derivatives, Lean checks all 318 integer inequalities and the 80 exceptional polynomials. These theorem statements therefore take no Appendix C computation as a hypothesis. The formal certificates and the independent Python checks are described below.

## Certificate details

For the small Galois witnesses, the first squarefree reduction gives an `(n−1)`-cycle with one fixed point. Irreducibility gives transitivity, so the stabilizer of that point is transitive on the other roots. The second reduction gives one 2-cycle and only odd cycles otherwise. An odd power is a transposition. Double transitivity then gives the full symmetric group. For a nonmonic integral polynomial with leading coefficient `a` prime to the reduction prime, the monic polynomial `a^(n−1) f(X/a)` has the same cycle degrees. [Cullinan–Hajir](https://doi.org/10.1090/proc/13212) · [Dedekind's theorem in Milne, Theorem 4.28](https://www.jmilne.org/math/Books/FT0.pdf)

In [appendix_c_primes.txt](appendix_c_primes.txt), the first prime after each pair of indices certifies an irreducible reduction of the full degree. The primes that follow exclude factor degrees by the original procedure.

In the Lean proof of the derivative theorem, Eisenstein's criterion applies directly in 45 cases and after reversal in 24. For each of the eleven others, Lean checks a Frobenius identity in the quotient of the prime-field polynomial ring by the degree-`d` reduction. It checks that the `d`th Frobenius iterate fixes `X`, and that the difference between the `(d/q)`th iterate of `X` and `X` is invertible for every prime divisor `q` of `d`. The largest reduction prime in these eleven certificates is 1163.

The full run also calls `python3 verification/generate_derivative_certificates.py --check`, which regenerates the eleven finite-field certificate files and compares them with the published copies. Use `--output-dir DIR` to write a separate set. Lean checks the identities in the certificates when the project builds. [Generator](generate_derivative_certificates.py)
