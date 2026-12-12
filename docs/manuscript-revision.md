# Manuscript revision and numbering

The revision of 13 December 2026 is available as a [PDF](../arithmetic_of_jacobi_polynomials.pdf) and a [self-contained LaTeX source](../arithmetic_of_jacobi_polynomials.tex). It has 57 pages, 47 references and two vector figures. The source includes the author's declarations of no competing interests and no funding, followed by the AI methodology section immediately before the references.

## Organization

The two named conjectures lead the introduction. The integral-parameter and derivative results follow, together with an account of the real and local resultant estimates and the inertia argument. The general fixed-rational-parameter theorem and its proof have moved to Appendix D. The derivative corollary and the quadratic transformation remain in the main text, where the appendix is used to obtain the eventual Galois and fixed-field conclusions.

All 59 theorem, proposition, lemma, corollary and question environments are retained. Three statements now explicitly specify their integer domains: Proposition 3.6, Proposition 6.3 and Corollary 6.4. Their formulas, ranges and conclusions are unchanged. The final reading also clarified parity removal, the proper-support condition in the sign-kernel summary, the exact finite ranges and the scope of the harmonic-cone application.

## Numbering correspondence

The earlier manuscript is preserved at [revision 4dcebb4](https://github.com/KhaiHoanMath/arithmetic-of-jacobi-polynomials/tree/4dcebb408099c46e16258b0129e8d108299f3a93). The current README and Lean comments use the revised numbering.

| Earlier manuscript | Revised manuscript | Topic |
| --- | --- | --- |
| Theorem 1.6 | Theorem D.1 | Fixed rational parameters |
| Corollary 1.7 | Corollary 1.6 | Fixed derivative Galois groups |
| Lemma 5.13 | Lemma D.2 | Primes in a fixed residue class |
| Corollary 5.14 | Corollary D.3 | Fixed number fields |
| Corollary 5.15 | Corollary D.4 | Symmetric rational parameters |
| Lemma 5.16 | Lemma 5.13 | Unequal integral parameters |
| Proposition 5.17 | Proposition 5.14 | Explicit Galois threshold |
| Section 5.5 | Appendix D | General rational-parameter argument |
| Section 5.6 | Section 5.5 | Unequal integral parameters |
| Section 5.7 | Section 5.6 | Fixed derivatives |

Lean declaration names remain unchanged. In particular, the rational-parameter theorem is still `ArithmeticOfJacobiPolynomials.FixedRationalParameters.fixedRationalParameters_unfolded`, and the derivative corollary is `ArithmeticOfJacobiPolynomials.fixedDerivativesGaloisStatement`.

## Verification scope

The manuscript retains its link to the fixed proof and computation revision `4dcebb408099c46e16258b0129e8d108299f3a93`. The present synchronization updates the article, bibliography, documentation and manuscript references in comments. It does not alter Lean declarations, proofs, imported mathematical hypotheses, finite certificates or verification algorithms.

The [verification guide](../verification/README.md) specifies which finite assertions are checked by Lean and which enter as mathematical or computational hypotheses. In particular, the Kaneko–Zagier inequalities for degrees 8,333–250,000 are checked by two independent programs and enter the formal development as a computational hypothesis. The full Lean project was not rebuilt as part of this manuscript synchronization.
