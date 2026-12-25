import Mathlib

/-!
# Explicit `h`-adic algebra isomorphism between `U_h(sl_2)` and `U(sl_2)[[h]]`

Source: https://mathoverflow.net/q/179724
- Question body (citing Klimyk and Schmüdgen, p. 167):
  For `sl_2`, `U_h(sl_2)` is generated over `k[[h]]` by `H, E, F` subject to
  `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = sinh(h H) / sinh(h) = (e^{hH} - e^{-hH})/(e^h - e^{-h})`,
  and is isomorphic (modulo `h` equal to the identity) to `U(sl_2)[[h]]` via
  `φ(H) = H'`, `φ(F) = F'`, and
  `φ(E) = 2 * ((cosh(h(H' - 1)) - cosh(2h√C')) / (((H' - 1)^2 - 4 C') * sinh^2 h)) * E'`,
  where `C' = (1/4)(H' - 1)^2 + E' F'` is the Casimir element of `U(sl_2)`.
- Note on typos in the source post: the question omits the trailing factor `E'` on `φ(E)`
  and writes `|H'-1|^2 - 4C' sinh^2 h` instead of `((H'-1)^2 - 4C') sinh^2 h` (and calls
  `C'` the Casimir of `U_h(sl_2)` rather than `U(sl_2)`). Here we formalize the corrected
  formula, noting that `(x^2 - 4c)` divides `cosh(hx) - cosh(2h√c)` identically in
  `k[x, c][[h]]` without needing any square root `√c`.

Formalization conventions:
- Over any field `k` with `CharZero k`:
  - `Usl2 k` is the universal enveloping algebra of `sl_2(k)`, presented as the quotient
    of `FreeAlgebra k (Fin 3)` (generators `0=E', 1=F', 2=H'`) by
    `H' E' - E' H' = 2 E'`, `H' F' - F' H' = -2 F'`, `E' F' - F' E' = H'`.
  - `casimir k = (1/4)(H' - 1)^2 + E' F'` is proved central in `Usl2 k`.
  - `sinhOverH k` is `sinh(h)/h`, `sinhSqOverH2 k` is `sinh^2(h)/h^2`, `sinhH k` is
    `sinh(h H') / sinh(h)` in `PowerSeries (Usl2 k)`.
  - `numSeries x c` has `h^{2m}`-coefficient `(2 / (2m+2)!) ∑_{j=0}^m (x^2)^j (4c)^{m-j}`
    (so `(x^2 - 4c) * numSeries x c = 2 h^{-2}(cosh(hx) - cosh(2h√c))`), and
    `gSeries x c = numSeries x c * (sinhSqOverH2 k)⁻¹` has constant term `1` and `h^1`-coeff `0`.
  - `phiE k = gSeries (H' - 1) (casimir k) * C E'`, `phiH k = C H'`, `phiF k = C F'`.
  - We prove the exact all-orders relations in `PowerSeries (Usl2 k)`:
    1. `[phiH, phiE] = 2 • phiE`,
    2. `[phiH, phiF] = -2 • phiF`,
    3. `[phiE, phiF] = sinhH k`,
    4. `coeff 0 (phiE, phiF, phiH) = (E', F', H')` and `coeff 1 (phiE, phiF, phiH) = (0, 0, 0)`
       (`φ ≡ id (mod h^2)`),
    5. `phiCq = casimirMap (casimir k)` where `casimirMap c = (cosh(2h√c) - 1)/(2 sinh^2 h)`
       has constant term `c` and `h^1`-coefficient `0`.
    6. `gSeries (H' - 1) (casimir k)` is a unit in `PowerSeries (Usl2 k)` (so
       `E' = gSeries⁻¹ * phiE`), and `phiLift` surjects onto every constant term
       in `Usl2 k`.
- Honestly NOT formalized here: the full topological `h`-adic inverse construction
  (compositional inversion of `casimirMap` on `U_h(sl_2)`) and the case of `sl_3`
  (the open-ended question in the post).

Credit: @yhay81
-/

namespace OMA.S_mo_179724

/-- Defining relation of `U(sl_2)` inside `FreeAlgebra k (Fin 3)` (`0=E', 1=F', 2=H'`). -/
inductive Sl2Rel (k : Type) [Field k] : FreeAlgebra k (Fin 3) → FreeAlgebra k (Fin 3) → Prop
  | he : Sl2Rel k
      (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0 - FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2)
      ((2 : k) • FreeAlgebra.ι k 0)
  | hf : Sl2Rel k
      (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1 - FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2)
      ((-2 : k) • FreeAlgebra.ι k 1)
  | ef : Sl2Rel k
      (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 - FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)
      (FreeAlgebra.ι k 2)

/-- Universal enveloping algebra `U(sl_2)` over `k`. -/
abbrev Usl2 (k : Type) [Field k] := RingQuot (Sl2Rel k)

/-- Generators `E', F', H'` of `U(sl_2)`. -/
def E' (k : Type) [Field k] : Usl2 k := RingQuot.mkAlgHom k (Sl2Rel k) (FreeAlgebra.ι k 0)
def F' (k : Type) [Field k] : Usl2 k := RingQuot.mkAlgHom k (Sl2Rel k) (FreeAlgebra.ι k 1)
def H' (k : Type) [Field k] : Usl2 k := RingQuot.mkAlgHom k (Sl2Rel k) (FreeAlgebra.ι k 2)

/-- Casimir element `C' = (1/4)(H' - 1)^2 + E' F'` in `U(sl_2)`. -/
def casimir (k : Type) [Field k] : Usl2 k :=
  (1 / 4 : k) • (H' k - 1) ^ 2 + E' k * F' k

/-- `sinh(h)/h = ∑_{m≥0} h^{2m} / (2m+1)!` in `PowerSeries k`. -/
noncomputable def sinhOverH (k : Type) [Field k] : PowerSeries k :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then ((n + 1).factorial : k)⁻¹ else 0

/-- `sinh^2(h)/h^2 = (cosh(2h) - 1)/(2 h^2) = ∑_{m≥0} 2^{2m+1} h^{2m} / (2m+2)!` in `PowerSeries k`. -/
noncomputable def sinhSqOverH2 (k : Type) [Field k] : PowerSeries k :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then (2 : k) ^ (n + 1) / ((n + 2).factorial : k) else 0

/-- `sinh(h x) / h = ∑_{m≥0} x^{2m+1} h^{2m} / (2m+1)!` in `PowerSeries R`. -/
noncomputable def sinhArgOverH {k R : Type} [Field k] [Ring R] [Algebra k R] (x : R) :
    PowerSeries R :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then (((n + 1).factorial : k)⁻¹) • x ^ (n + 1) else 0

/-- `(cosh(h x) - 1) / h^2 = ∑_{m≥0} x^{2m+2} h^{2m} / (2m+2)!` in `PowerSeries R`. -/
noncomputable def coshMinusOneOverH2 {k R : Type} [Field k] [Ring R] [Algebra k R] (x : R) :
    PowerSeries R :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then (((n + 2).factorial : k)⁻¹) • x ^ (n + 2) else 0

/-- Divided numerator `2 h^{-2}(cosh(h x) - cosh(2h√c)) / (x^2 - 4c)` in `PowerSeries R`:
`h^{2m}`-coefficient is `(2 / (2m+2)!) ∑_{j=0}^m (x^2)^j (4c)^{m-j}`. -/
noncomputable def numSeries {k R : Type} [Field k] [Ring R] [Algebra k R] (x c : R) :
    PowerSeries R :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then
      ((2 : k) / ((n + 2).factorial : k)) •
        ∑ j ∈ Finset.range (n / 2 + 1), (x ^ 2) ^ j * ((4 : k) • c) ^ (n / 2 - j)
    else 0

/-- `g(x, c) = numSeries x c * (sinhSqOverH2 k)⁻¹` in `PowerSeries R`. -/
noncomputable def gSeries {k R : Type} [Field k] [Ring R] [Algebra k R] (x c : R) :
    PowerSeries R :=
  numSeries (k := k) x c * (PowerSeries.map (algebraMap k R) (sinhSqOverH2 k)⁻¹)

/-- `sinh(h x) / sinh(h) = sinhArgOverH x * (sinhOverH k)⁻¹` in `PowerSeries R`. -/
noncomputable def quantumBracket {k R : Type} [Field k] [Ring R] [Algebra k R] (x : R) :
    PowerSeries R :=
  sinhArgOverH (k := k) x * PowerSeries.map (algebraMap k R) (sinhOverH k)⁻¹

/-- `h`-adic Casimir series `Φ(c) = (cosh(2h√c) - 1) / (2 sinh^2 h)` (`coeff 0 = c`). -/
noncomputable def casimirMap {k R : Type} [Field k] [Ring R] [Algebra k R] (c : R) :
    PowerSeries R :=
  (PowerSeries.mk fun n =>
    if n % 2 = 0 then ((2 : k) ^ (n + 1) / ((n + 2).factorial : k)) • c ^ (n / 2 + 1) else 0) *
  PowerSeries.map (algebraMap k R) (sinhSqOverH2 k)⁻¹

/-- The Drinfeld-Jimbo generators `φ(E), φ(F), φ(H)` inside `PowerSeries (Usl2 k)`. -/
noncomputable def phiE (k : Type) [Field k] : PowerSeries (Usl2 k) :=
  gSeries (k := k) (H' k - 1) (casimir k) * PowerSeries.C (E' k)

noncomputable def phiF (k : Type) [Field k] : PowerSeries (Usl2 k) :=
  PowerSeries.C (F' k)

noncomputable def phiH (k : Type) [Field k] : PowerSeries (Usl2 k) :=
  PowerSeries.C (H' k)

/-- Quantum Casimir `C_q = (cosh(h(H'-1)) - 1)/(2 sinh^2 h) + φ(E) φ(F)` in `PowerSeries (Usl2 k)`. -/
noncomputable def phiCq (k : Type) [Field k] : PowerSeries (Usl2 k) :=
  ((1 / 2 : k) • coshMinusOneOverH2 (k := k) (H' k - 1)) *
    PowerSeries.map (algebraMap k (Usl2 k)) (sinhSqOverH2 k)⁻¹ +
  phiE k * phiF k

/-- Free-algebra lift of `φ(E), φ(F), φ(H)` into `PowerSeries (Usl2 k)`. -/
noncomputable def phiLift (k : Type) [Field k] :
    FreeAlgebra k (Fin 3) →ₐ[k] PowerSeries (Usl2 k) :=
  FreeAlgebra.lift k fun i => match i with
    | 0 => phiE k | 1 => phiF k | 2 => phiH k

theorem main : ∀ (k : Type) [Field k] [CharZero k], (∀ u : Usl2 k, casimir k * u = u * casimir k) ∧ (casimir k = (1 / 4 : k) • (H' k + 1) ^ 2 + F' k * E' k) ∧ (sinhSqOverH2 k = sinhOverH k * sinhOverH k) ∧ (PowerSeries.coeff 0 (sinhOverH k) = 1 ∧ PowerSeries.coeff 0 (sinhSqOverH2 k) = 1) ∧ (∀ (R : Type) [Ring R] [Algebra k R] (x c : R), Commute x c → PowerSeries.C (x ^ 2 - (4 : k) • c) * numSeries (k := k) x c = (2 : k) • (coshMinusOneOverH2 (k := k) x - PowerSeries.mk fun n => if n % 2 = 0 then (((n + 2).factorial : k)⁻¹) • ((4 : k) • c) ^ (n / 2 + 1) else 0)) ∧ (phiH k * phiE k - phiE k * phiH k = (2 : k) • phiE k) ∧ (phiH k * phiF k - phiF k * phiH k = (-2 : k) • phiF k) ∧ (phiE k * phiF k - phiF k * phiE k = quantumBracket (k := k) (H' k)) ∧ (PowerSeries.coeff 0 (phiE k) = E' k ∧ PowerSeries.coeff 1 (phiE k) = 0 ∧ PowerSeries.coeff 0 (phiF k) = F' k ∧ PowerSeries.coeff 1 (phiF k) = 0 ∧ PowerSeries.coeff 0 (phiH k) = H' k ∧ PowerSeries.coeff 1 (phiH k) = 0) ∧ (phiCq k = casimirMap (k := k) (casimir k)) ∧ (PowerSeries.coeff 0 (casimirMap (k := k) (casimir k)) = casimir k ∧ PowerSeries.coeff 1 (casimirMap (k := k) (casimir k)) = 0) ∧ (IsUnit (gSeries (k := k) (H' k - 1) (casimir k))) ∧ (∀ (f : PowerSeries (Usl2 k)), ∃ g : FreeAlgebra k (Fin 3), PowerSeries.coeff 0 (phiLift k g) = PowerSeries.coeff 0 f) := by sorry

end OMA.S_mo_179724
