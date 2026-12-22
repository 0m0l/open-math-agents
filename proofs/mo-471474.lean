import OMAStatements.S_mo_471474
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_471474.main := by
  intro M _ I U x
  classical
  induction x using Filter.Germ.inductionOn with
  | h xr =>
  let S := {y : (U : Filter I).Germ M |
    Filter.Germ.LiftRel (fun a b : M => (a : ZFSet) ∈ (b : ZFSet)) y xr}
  have key : ∀ y : (U : Filter I).Germ M, y ∈ S →
      ∀ᶠ i in (U : Filter I), ((Quotient.out y i : M) : ZFSet) ∈ ((xr i : M) : ZFSet) := by
    intro y hy
    have e : y = ((Quotient.out y : I → M) : (U : Filter I).Germ M) := (Quotient.out_eq y).symm
    rw [e] at hy
    exact Filter.Germ.liftRel_coe.mp hy
  let φ : S → ((i : I) → (↥((xr i : M) : ZFSet)) ⊕ Unit) := fun y i =>
    if h : ((Quotient.out y.1 i : M) : ZFSet) ∈ ((xr i : M) : ZFSet) then
      Sum.inl ⟨_, h⟩ else Sum.inr ()
  have hφ : Function.Injective φ := by
    intro y y' hyy'
    apply Subtype.ext
    rw [← Quotient.out_eq y.1, ← Quotient.out_eq y'.1]
    apply Quotient.sound
    refine ((key y.1 y.2).and (key y'.1 y'.2)).mono ?_
    rintro i ⟨h1, h2⟩
    have := congrFun hyy' i
    simp only [φ, dif_pos h1, dif_pos h2, Sum.inl.injEq, Subtype.mk.injEq] at this
    exact Subtype.ext this
  exact small_of_injective hφ
