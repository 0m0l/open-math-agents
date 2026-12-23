import Mathlib

/-!
# Torsion in the quotient of elliptic-curve points after base change

Source: https://mathoverflow.net/questions/397717/structure-of-al-ak
Credit: @kent234535

We address the integer torsion structure for the elliptic-curve case mentioned
in the question. The canonical injection from the quotient of the point
torsion subgroups into the torsion of the point quotient can have a nonzero
cokernel. Its cokernel is killed by the extension degree, and this is sharp
already in degree two.
-/

open scoped WeierstrassCurve

namespace OMA.S_mo_397717

abbrev Points {K : Type} [Field K] (W : WeierstrassCurve K)
    (F : Type) [Field F] [Algebra K F] :=
  WeierstrassCurve.Affine.Point (W.toAffine⁄F)

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L]

noncomputable abbrev lift (W : WeierstrassCurve K) :=
  WeierstrassCurve.Affine.Point.baseChange (W' := W.toAffine) K L

noncomputable abbrev proj (W : WeierstrassCurve K) :=
  QuotientAddGroup.mk' (lift (L := L) W).range

abbrev ExampleCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, 14, 0⟩

theorem main :
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
      [FiniteDimensional K L] [DecidableEq K] [DecidableEq L]
      (W : WeierstrassCurve K) [W.IsElliptic],
      (∀ t : Points W L, IsOfFinAddOrder t → proj W t = 0 →
        ∃ s : Points W K, IsOfFinAddOrder s ∧ lift W s = t) ∧
      ∀ c : Points W L ⧸ (lift (L := L) W).range, IsOfFinAddOrder c →
        ∃ t : Points W L, IsOfFinAddOrder t ∧ proj W t = Module.finrank K L • c) ∧
    (∃ (F : Type) (fld : Field F), letI := fld
      ∃ alg : Algebra ℚ F, letI := alg
        letI : DecidableEq F := Classical.decEq F
        ExampleCurve.IsElliptic ∧ NumberField F ∧ Module.finrank ℚ F = 2 ∧
        ∃ c : Points ExampleCurve F ⧸ (lift (L := F) ExampleCurve).range,
          c ≠ 0 ∧ (2 : ℕ) • c = 0 ∧
            ∀ t : Points ExampleCurve F, IsOfFinAddOrder t → proj ExampleCurve t ≠ c) := by
  sorry

end OMA.S_mo_397717
