# a-to-ratio-check

> **Folded and archived.** This repository has been folded into [HeywoodGeblomi/teichmuller-computational-notes](https://github.com/HeywoodGeblomi/teichmuller-computational-notes), which is now the front door for this work. This repository is archived (read-only) and kept as the record; nothing in it was deleted. Apart from this note, the only later change is the merge of PR #2 (the catalog sweep and `PrymPartnerCheck.lean`).

A standalone, core-only Lean 4 check of the stored matrices from `data/kz_along_A.json` in
[omega-ed6-h1plus-measure](https://github.com/HeywoodGeblomi/omega-ed6-h1plus-measure) at `b7c4a7a`.

- `A = [[31, 10], [65, 21]]`
- `M_plus = [[-15, 0, -2, 0], [0, 1, 0, -3], [8, 0, 1, 0], [0, 2, 0, -5]]`

## What is proved (by `decide`, no `sorry`, no Mathlib)

- `charpolys`: χ_A = t² − 52t + 1, and χ_{M_plus} = t⁴ + 18t³ + 58t² + 18t + 1 = (t² + 14t + 1)(t² + 4t + 1).
- `power_relations`: with r = 7 + 4√3 and s = 2 + √3 (encoded in ℤ[√3]), r = s² and ρ(A) = 26 + 15√3 = s³.
- `eigenpairs`: M_plus·v_R = −r·v_R and M_plus·v_S = −s·v_S for explicit nonzero vectors.
- `blocks`, `reordered_same_charpoly`: in basis order (c0, c2, c1, c3), M_plus is block diagonal with block polynomials t² + 14t + 1 and t² + 4t + 1.
- `symplectic_dets`: det 1 for A and both blocks.

## Toy-model arithmetic, not a surface

From r = s² and ρ = s³, the eigenvalues of this stored `M_plus` satisfy
log|eigenvalue| / log ρ(A) = (2/3, 1/3, −1/3, −2/3).
The stored `raw_lyapunov = [1, 1/2, −1/2, −1]` is the same spectrum normalized by log r, the top growth of M_plus itself.
That 2:1 ratio is a calculation about the toy matrices above. It is not backed by a real translation surface.
`square_tiled/RESULTS.md` in [prym-direction-check](https://github.com/HeywoodGeblomi/prym-direction-check) records why: the word twists one cylinder at a time on two separate square tori, and the twist signs do not match the derivative.
The log step needs reals and logarithms, so it is not a Lean theorem.

## Real square-tiled Prym

Recomputed from [prym-direction-check](https://github.com/HeywoodGeblomi/prym-direction-check) at `02f25dfa`, folder `square_tiled` (105 origamis in `cat_*_11.json`, the family searched by `home_search.py`).

The H-first alternating words in that script (lengths 2, 4, 6 and its k-ranges) give 44 maps with |trace| 52, on 11 origamis. The same bounds starting with V give 44 further derivatives. Together these are 88 distinct pairs (origami, derivative). None of the 44 H-first maps has plus characteristic polynomial (t² + 14t + 1)(t² + 4t + 1).

A's polynomial t² − 52t + 1 does not appear in every minus block. It appears for the 16 H-first maps with trace +52, always multiplied by (t − 1)², and those plus blocks are (t − 1)²(t² − 20t + 1) or (t − 1)²(t² − 4t + 1). The other 28 H-first maps have trace −52, so the minus factor is t² + 52t + 1 = χ_A(−t). On the clean origamis below, every multitwist word has trace ≡ 2 (mod 3), while 52 ≡ 1 (mod 3), so χ_A itself is unreachable in that parabolic group.

`RealPrymCheck.lean` certifies one clean pseudo-Anosov map, with no eigenvalue ±1 and a square-free splitting.

- Origami: `square_tiled/cat_14_11.json`, entry 13 (index 64 in the sorted concatenation of the catalogs). 14 squares, stratum H(6), genus 4.
- Permutations: `r = [2,1,11,12,4,5,6,7,8,9,3,0,10,13]`, `u = [1,4,8,0,7,6,12,9,13,3,10,11,2,5]`, `sigma = [12,6,3,2,5,4,1,13,9,8,11,10,0,7]`.
- Cylinder-width lcms: horizontal 3, vertical 6. Word `(H,+3), (V,+1)` in the script's left-to-right product.
- Derivative `D = [[-53, 9], [-6, 1]]`, trace −52, determinant 1. Hyperbolic, so the affine map is pseudo-Anosov. χ_D(t) = t² + 52t + 1, with roots −ρ and −ρ⁻¹, ρ = 26 + 15√3 = (2 + √3)³.
- Absolute homology is 8×8. The Prym involution splits it into minus (columns 0–3 of `P`) and plus (columns 4–7). The period map is −14 times the identity on the first minus plane and zero on the other six columns, so that plane is the tautological plane and it lies in H¹⁻.
- Minus characteristic polynomial: (t² + 52t + 1)(t² + 10t + 1).
- Plus characteristic polynomial: (t² + 34t + 1)(t² + 16t + 1).
- Absolute eigenvalues, the roots greater than 1: ρ = 26 + 15√3, then 17 + 12√2, 8 + 3√7, and 5 + 2√6. These sit in ℚ(√3), ℚ(√2), ℚ(√7), and ℚ(√6). No one of them is an integer power of another.
- Plus-part exponents normalized by log ρ are log(17 + 12√2) / log ρ ≈ 0.8923328418 and log(8 + 3√7) / log ρ ≈ 0.7007714242. Their ratio is about 1.273, not 2. This is not the toy ratio [2/3, 1/3].

`P` satisfies `P · Adj = -784 I`, so it is invertible over ℚ and `M P = P Block` is a genuine splitting. Lean decides that identity, the block characteristic polynomials, the eigenpairs, and ρ = (2 + √3)³. It does not formalize real logarithms, and it does not re-prove that similar matrices have the same characteristic polynomial. The exponent comparison uses that λ ↦ λ + 1/λ is increasing for λ > 1, which is the same kind of real step the toy file leaves unformalized.

## Sweep of every catalog entry

`sweep/square_tiled_sweep.py` enumerates every origami in `cat_8_11.json`, `cat_10_11.json`, `cat_12_11.json`, `cat_14_11.json`, and `cat_16_11.json` (105 surfaces). Every one is stratum H(6). There is no other stratum in those files.

The word bound is exactly `home_search.py`, both orientations, with no trace cutoff: alternating words of length 2 and 4 with each exponent in {±1,±2,±3,±4}, and length 6 with each exponent in {±1,±2}. That is 8,256 words per orientation and 1,733,760 words in total. Inside this finite set every derivative has determinant 1 and absolute trace greater than 2, so none were skipped as non-pseudo-Anosov. All 1,733,760 homology matrices are distinct. Each one has the derivative's characteristic polynomial as a simple factor of the minus block, and that factor is the unique largest absolute trace, so none were skipped as degenerate. Of these, 99,072 have a plus block that is a reciprocal quartic irreducible over ℤ; the rest split into two integer quadratics. Grouped counts are in `sweep/summary.json`.

A match is an equal plus polynomial, the same polynomial after t ↦ −t, or a pair of absolute traces in the power sequences of the target units (trace recurrence T_{k+1} = T·T_k − T_{k−1}).

Target (a), (t² + 34t + 1)(t² + 16t + 1), occurs on two origamis only:

- `cat_14_11.json` entry 13 (the map already certified in `RealPrymCheck.lean`): 8 matrices of trace −52 with that plus polynomial, and 8 of trace 2702 whose plus traces are 1154 and 254, the squares of 17 + 12√2 and 8 + 3√7. The normalized exponents are again about 0.8923 and 0.7008.
- `cat_14_11.json` entry 15: the same two plus polynomials, again 8 matrices of trace −52 and 8 of trace 2702. Its cylinder type is the horizontal/vertical swap of entry 13's, with different stored permutations. `PrymPartnerCheck.lean` certifies the trace −52 word `(H,+1),(V,+3)`, derivative `[[-53, 6], [-9, 1]]`. The splitting is square-free, has no eigenvalue ±1, and the top absolute trace 52 is simple.

No other origami produces target (a), even as a higher power.

Target (b), (t² + 14t + 1)(t² + 4t + 1), does not occur inside this word bound. Not as written, not after t ↦ −t, and not as the absolute-trace pair {14, 4}. What does occur, on four other origamis, is a same-field power relation: both plus absolute traces lie in the sequence 4, 14, 52, 194, 724, 2702, … of powers of 2 + √3, but the two exponents are equal, or are 4 and 5, never 1 and 2. Outside this bound, `ExactPlusRatio.lean` (below) certifies a word in three cusp parabolics on `cat_10_11.json` entry 5 with plus polynomial (t² − 14t + 1)(t² + 4t + 1), whose absolute traces are 14 and 4, ratio exactly 2.

| file | entry | maps | derivative trace | plus absolute traces | powers of 2+√3 |
|---|---|---|---|---|---|
| cat_10_11.json | 5 | 48 | −6346 | 724, 194 | 5 and 4 |
| cat_10_11.json | 19 | 48 | −6346 | 724, 194 | 5 and 4 |
| cat_12_11.json | 19 | 8 | −30 | 14, 14 | 2 and 2 |
| cat_12_11.json | 19 | 40 | 770 or 898 | 194, 194 | 4 and 4 |
| cat_12_11.json | 19 | 8 | −26910 | 2702, 2702 | 6 and 6 |
| cat_8_11.json | 6 | 8 | −16 | 4, 4 | 1 and 1 |
| cat_8_11.json | 6 | 32 | 38, 254, or 578 | 14, 14 | 2 and 2 |
| cat_8_11.json | 6 | 104 | −376, −484, −1564, or −4048 | 52, 52 | 3 and 3 |
| cat_8_11.json | 6 | 36 | 1442 or 3602 | 194, 194 | 4 and 4 |
| cat_8_11.json | 6 | 48 | −22048 | 724, 724 | 5 and 5 |
| cat_8_11.json | 6 | 4 | 54758 | 2702, 2702 | 6 and 6 |

The pairs with equal powers are squares of one quadratic, so they are not square-free. The 48 + 48 maps with traces 724 and 194 are square-free, have no eigenvalue ±1, and have simple top eigenvalue 6346. Their plus-exponent ratio is 5/4, not 2.

The closest plus blocks to the toy exponent pair (2/3, 1/3) that are not a match have distance about 0.0233. One of them, on `cat_10_11.json` entry 5 with derivative trace −2158, has plus polynomial (t² + 142t + 1)(t² + 14t + 1) and normalized exponents about 0.6455 and 0.3431. Only one factor is a power of 2 + √3.

## What is not claimed

- A and M_plus share no eigenvalues (gcd of their characteristic polynomials is 1), so A is not a sub-action of M_plus. The link is only ρ(A) = s³.
- The real map's plus-part ratio is not 2:1, and neither spectrum is a Masur–Veech average. Those averages stay open.
- χ_D is χ_A(−t), not χ_A. The tautological exponent is 1 only after taking absolute values.

## Exact plus ratio 2 from an extra cusp

`ExactPlusRatio.lean` certifies one pseudo-Anosov on `cat_10_11.json` entry 5 (0-based) whose plus absolute eigenvalues are `(2+√3)^2` and `2+√3`. The plus-exponent ratio is exactly 2. The element is the product of three Prym-preserving cusp parabolics (widths 3, 4, and 5), not a word in the horizontal and vertical multitwists alone. Its derivative is `[[159, 88], [56, 31]]`, trace 190. The plus polynomial is `(t^2 - 14t + 1)(t^2 + 4t + 1)`, a sign-mixed form of the old toy polynomial. The minus polynomial is `(t^2 - 190t + 1)(t^2 + 1)`. There is no eigenvalue ±1, and 190 is a simple top absolute trace.

## Independent geometric check

`scripts/verify_affine_homology.py` rebuilds the action on absolute homology from the square gluings. It does not use cylinder multitwists. Horizontal and vertical edges of the squares give a cell complex; H₁ is the integer cycle lattice of the dual graph on the squares, modulo the contractible loops around the vertices, together with the algebraic intersection form (determinant 1). An affine automorphism with a given derivative in SL(2,ℤ) is a lift of that linear map through the torus cover. Pushing a basis of cycles forward along the lift is the induced map on H₁.

On this origami the derivative-I automorphism group is trivial, so each derivative that occurs has one affine map. The three cusps and the derivative `[[159, 88], [56, 31]]` each occur once. The word `C0 C1 C2^{-1}` is that unique map of derivative `D`. Its plus characteristic polynomial is `(t^2 - 14t + 1)(t^2 + 4t + 1)` and its minus characteristic polynomial is `(t^2 - 190t + 1)(t^2 + 1)`. The Prym involution is the unique affine map of derivative `-I`. It has Lefschetz number 2, commutes with the word, and acts by `-1` on holonomy, so the tautological plane sits in the minus summand.

The stored matrices are the same maps in another basis. `QBasis` in `ExactPlusRatio.lean` lies in GL(8,ℤ) and satisfies `stored * QBasis = QBasis * geometric` for `M`, the Prym involution, and the three cusps. `Intersect` is the intersection form in the stored basis. Lean checks that `Intersect` is skew, that `Intersect * IntersectInv = I`, and that `M`, the Prym involution, and the three cusps preserve `Intersect`.

The opposite derivative `-D` is also realized by one affine map. It has the same plus polynomial, hence the same exact ratio 2, and minus polynomial `(t^2 + 190t + 1)(t^2 + 1)`. The stored word is the `+D` map.

```
python3 scripts/verify_affine_homology.py
```

## Build

```
lake build
```

Toolchain pinned to Lean 4.35.0 (`lean-toolchain`).
