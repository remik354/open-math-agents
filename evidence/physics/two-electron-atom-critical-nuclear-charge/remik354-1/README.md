# Certified upper bound Z_c <= 0.9110285 for the two-electron atom

**Claim.** `Z_c` lies in `[1/2, 1822057/2000000] = [0.5, 0.9110285]`. The upper end is new; the lower end is
Lieb's bound (`N < 2Z + 1`). The published numerical value is `Z_c ≈ 0.911028224077` (Estienne,
Busuttil, Moini and Drake, PRL 112, 173001, 2014), so the certified upper end is within `3·10^-7` of it.

## Method (upper end)

The variational principle gives `inf σ(H_Z) ≤ ⟨ψ,H_Zψ⟩/⟨ψ,ψ⟩` for every nonzero `ψ` in the form domain
`H^1(R^6)`. By the HVZ theorem `σ_ess(H_Z) = [-Z^2/2, ∞)`. If an explicit `ψ` has Rayleigh quotient below
`-Z^2/2` at a rational `Z`, then `inf σ(H_Z) < -Z^2/2`, so `Z` belongs to the set whose infimum defines
`Z_c`, and `Z_c ≤ Z`. No monotonicity in `Z` is needed.

`run.py` builds such a `ψ` at `Z = 9110285/10^7`:

* `ψ = Σ_n c_n (φ_n + Pφ_n)`, `φ = r1^i r2^j r12^k e^{-a r1 - b r2}`, `P` swapping the electrons;
  two sectors `(a,b) = (91/100, 1/2)` with `i+j+k ≤ 9`, and `(91/100, 3/20)` with `i+j+k ≤ 8, k ≤ 5`
  (375 functions). The exponents, the 375 coefficients (45-digit decimals) and `Z` are exact rationals.
  These functions are smooth away from the coalescence points, decay exponentially, and lie in `H^1`.
* The quadratic form is evaluated with first derivatives only (`½∫|∇ψ|² + ∫Vψ²`), using, for a function
  of `(r1, r2, r12)`, `∇_1φ = φ_{r1} r̂1 + φ_{r12}(r1−r2)/r12` and
  `r̂1·(r1−r2)/r12 = (r1²−r2²+r12²)/(2 r1 r12)` (same for electron 2).
* For functions of `(r1, r2, r12)` the volume element is `8π² r1 r2 r12 dr1 dr2 dr12` over
  `|r1−r2| ≤ r12 ≤ r1+r2`. Every integrand is a sum of monomials `r1^p r2^q r12^s e^{-A r1 - B r2}` with
  `p, q, s ≥ 0` after the Jacobian (asserted in the code). The `r12` integral gives
  `((r1+r2)^{s+1} − |r1−r2|^{s+1})/(s+1)`. The remaining integrals over the quadrant, or over its halves
  `r1 > r2` and `r2 > r1`, are closed-form rationals in `A, B`. They come from `∫_0^∞ r^n e^{-cr} = n!/c^{n+1}`
  and the recursion `K1(p,q) = (G(p+q) + p K1(p−1,q))/A`.
* The constant `8π²` and the symmetrisation factor are common to numerator and denominator and are
  dropped. Everything else is computed with `fractions.Fraction`: there is no floating point in the
  decision. The script asserts `⟨ψ,ψ⟩ > 0` and `⟨ψ,(H_Z + Z²/2)ψ⟩ < 0`. The exact value of the margin is
  `(E_trial + Z²/2) ≈ −3.209·10^-8` Hartree. Its size does not matter for rigour, because the test is exact.

## Checks in the code

* Hydrogenic product `e^{-z(r1+r2)}`: `⟨T⟩ = z²`, `⟨1/r1+1/r2⟩ = 2z`, `⟨1/r12⟩ = 5z/8`, exactly, for three values of `z`.
* Helium with `z = 27/16` gives exactly `E = −(27/16)²`.
* The bilinear form is symmetric for a mixed pair with `r12` factors and unequal exponents.
* The same formulas, used in floating point during development, reproduce the helium energy `−2.90372`
  (34 terms) and the H⁻ energy `−0.52758` (34 terms). The coefficient vector came from a 480-bit
  shift-invert/Rayleigh–Ritz solve (python-flint). Only the exact rational check in `run.py` matters for the claim.

Runtime: about 30 s on one core (standard library only). Tools: written with Claude Code (claude-opus-5-5);
references: Estienne et al. 2014; Hylleraas coordinates as in Drake's review (Springer Handbook of Atomic,
Molecular and Optical Physics, ch. 11).
