# a-to-ratio-check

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

## What follows, but is not formalized

From r = s² and ρ = s³, log|eigenvalue| / log ρ(A) = (2/3, 1/3, −1/3, −2/3).
The stored `raw_lyapunov = [1, 1/2, −1/2, −1]` is the same spectrum normalized by log r, the top growth of M_plus itself.
The 2:1 ratio holds under either normalization. The log step needs reals and logarithms, so it would need Mathlib or a stated log axiom.

## What is not claimed

- A and M_plus share no eigenvalues (gcd of their characteristic polynomials is 1), so A is not a sub-action of M_plus. The link is only ρ(A) = s³.
- Nothing here bears on the Masur–Veech average of the Lyapunov exponents, which stays open.

## Build

```
lake build
```

Toolchain pinned to Lean 4.35.0 (`lean-toolchain`).
