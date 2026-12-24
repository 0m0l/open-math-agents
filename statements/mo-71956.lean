import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Problem mo-71956: When does the normalization have regular special fiber?

Reference:
- MathOverflow 71956: When does the normalization have regular special fiber?
- H. Matsumura, "Commutative Ring Theory", Theorem 14.2 (Regular local rings and quotients
  by regular elements).

Let `𝒪` be a complete DVR with uniformizer `t`, fraction field `K`, and residue field `k`.
For an `𝒪`-flat complete local domain `A` with normalization `B` in `A ⊗_𝒪 K ≃ A[1/t]`, the
special fiber is `B ⊗_𝒪 k ≃ B / (tB)`. We formalize from first principles:
1. Exact General Criterion: For any Noetherian local ring `(B, 𝔪)` and any non-zero-divisor
   `t ∈ 𝔪`, the special fiber `B / (t)` is a regular local ring if and only if `B` is a
   regular local ring and `t ∉ 𝔪²`.
2. Positive Example (`𝒪[[X, Y]] / (Y² - t²X)` over `𝒪 = k[[t]]` for any field `k`):
   `A₁` is an `𝒪`-flat domain, its integral closure `B₁` in `A₁[1/t]` is isomorphic to
   `𝒪[[U]]`, and its special fiber `B₁ / (tB₁)` is a regular local ring isomorphic to `k[[U]]`.
3. Negative Example (`𝒪[[X, Y]] / (XY - t)` over `𝒪 = k[[t]]` for any field `k`):
   `A₂` is an `𝒪`-flat domain whose integral closure `B₂` in `A₂[1/t]` is isomorphic to
   `k[[X]][[Y]]` (with `t = XY ∈ 𝔪²`), and its special fiber `B₂ / (tB₂)` is neither an
   integral domain nor a regular local ring.
-/

namespace OMA.S_mo_71956

/-- The equicharacteristic complete DVR `𝒪 = k[[t]]` over a field `k`. -/
abbrev BaseDVR (k : Type) [Field k] : Type :=
  PowerSeries k

/-- The formal power series ring `𝒪[[X]][[Y]]` over `𝒪 = k[[t]]`. -/
abbrev PowerSeries2 (k : Type) [Field k] : Type :=
  PowerSeries (PowerSeries (BaseDVR k))

/-- The indeterminate `X` in `𝒪[[X]][[Y]]`. -/
noncomputable def varX (k : Type) [Field k] : PowerSeries2 k :=
  PowerSeries.C PowerSeries.X

/-- The indeterminate `Y` in `𝒪[[X]][[Y]]`. -/
noncomputable def varY (k : Type) [Field k] : PowerSeries2 k :=
  PowerSeries.X

/-- The uniformizer `t` of `𝒪 = k[[t]]` viewed inside `𝒪[[X]][[Y]]`. -/
noncomputable def unifT (k : Type) [Field k] : PowerSeries2 k :=
  PowerSeries.C (PowerSeries.C PowerSeries.X)

/-- First example ring `A₁ = 𝒪[[X, Y]] / (Y² - t² X)`. -/
abbrev RingEx1 (k : Type) [Field k] : Type :=
  PowerSeries2 k ⧸ Ideal.span {varY k ^ 2 - unifT k ^ 2 * varX k}

/-- Image of the uniformizer `t` in `A₁`. -/
noncomputable def t1 (k : Type) [Field k] : RingEx1 k :=
  Ideal.Quotient.mk _ (unifT k)

/-- Normalization `B₁` of `A₁` in `A₁[1/t] ≃ A₁ ⊗_𝒪 K`. -/
abbrev NormEx1 (k : Type) [Field k] : Type :=
  integralClosure (RingEx1 k) (Localization.Away (t1 k))

/-- Special fiber `B₁ / (t B₁) ≃ B₁ ⊗_𝒪 k` of the normalization `B₁`. -/
abbrev SpecialFiberEx1 (k : Type) [Field k] : Type :=
  NormEx1 k ⧸ Ideal.span {(algebraMap (RingEx1 k) (NormEx1 k)) (t1 k)}

/-- Second example ring `A₂ = 𝒪[[X, Y]] / (X Y - t)`. -/
abbrev RingEx2 (k : Type) [Field k] : Type :=
  PowerSeries2 k ⧸ Ideal.span {varX k * varY k - unifT k}

/-- Image of the uniformizer `t` in `A₂`. -/
noncomputable def t2 (k : Type) [Field k] : RingEx2 k :=
  Ideal.Quotient.mk _ (unifT k)

/-- Normalization `B₂` of `A₂` in `A₂[1/t] ≃ A₂ ⊗_𝒪 K`. -/
abbrev NormEx2 (k : Type) [Field k] : Type :=
  integralClosure (RingEx2 k) (Localization.Away (t2 k))

/-- Special fiber `B₂ / (t B₂) ≃ B₂ ⊗_𝒪 k` of the normalization `B₂`. -/
abbrev SpecialFiberEx2 (k : Type) [Field k] : Type :=
  NormEx2 k ⧸ Ideal.span {(algebraMap (RingEx2 k) (NormEx2 k)) (t2 k)}

/-- Main theorem for `mo-71956`:
1. Exact general criterion: for any Noetherian local ring `(B, 𝔪)` and non-zero-divisor `t ∈ 𝔪`,
   `B / (t)` is a regular local ring iff `B` is a regular local ring and `t ∉ 𝔪²`.
2. Positive example `A₁ = 𝒪[[X, Y]] / (Y² - t² X)`: `A₁` is an `𝒪`-flat domain, its
   normalization `B₁` in `A₁[1/t]` is isomorphic to `𝒪[[U]]`, and its special fiber
   `B₁ / (t B₁)` is a regular local ring isomorphic to `k[[U]]`.
3. Negative example `A₂ = 𝒪[[X, Y]] / (X Y - t)`: `A₂` is an `𝒪`-flat domain, its
   normalization `B₂` in `A₂[1/t]` is isomorphic to `k[[X]][[Y]]`, and its special fiber
   `B₂ / (t B₂)` is neither an integral domain nor a regular local ring. -/
theorem main :
    (∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (t : B),
        t ∈ nonZeroDivisors B → t ∈ IsLocalRing.maximalIdeal B →
        (IsRegularLocalRing (B ⧸ Ideal.span {t}) ↔
          IsRegularLocalRing B ∧ t ∉ IsLocalRing.maximalIdeal B ^ 2)) ∧
    (∀ (k : Type) [Field k],
        IsDiscreteValuationRing (BaseDVR k) ∧
        IsDomain (RingEx1 k) ∧
        t1 k ∈ nonZeroDivisors (RingEx1 k) ∧
        Nonempty (NormEx1 k ≃+* PowerSeries (BaseDVR k)) ∧
        IsRegularLocalRing (SpecialFiberEx1 k) ∧
        Nonempty (SpecialFiberEx1 k ≃+* PowerSeries k)) ∧
    (∀ (k : Type) [Field k],
        IsDomain (RingEx2 k) ∧
        t2 k ∈ nonZeroDivisors (RingEx2 k) ∧
        Nonempty (NormEx2 k ≃+* PowerSeries (PowerSeries k)) ∧
        ¬ IsDomain (SpecialFiberEx2 k) ∧
        ¬ IsRegularLocalRing (SpecialFiberEx2 k)) := by
  sorry

end OMA.S_mo_71956
