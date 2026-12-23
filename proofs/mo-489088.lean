import OMAStatements.S_mo_489088

open CStarModule
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q _ hQ D Dadj hadj a _
  constructor
  · intro x hx
    let z := D ⟨a • (x : E),hx⟩ - a • D x
    have hzero : ∀ y ∈ (Q : Set E), inner A z y = 0 := by
      intro y hy
      change inner A (D ⟨_,hx⟩ - a • D x) y = 0
      rw [CStarModule.inner_sub_left, inner_op_smul_left, hadj _ (⟨y,hy⟩ : Q), hadj x (⟨y,hy⟩ : Q)]
      simp
    have hcont : Continuous (fun y : E => inner A z y) :=
      CStarModule.continuous_inner.comp (continuous_const.prodMk continuous_id)
    have heq : ∀ y : E, inner A z y = 0 := fun y => (closure_minimal (t := {v | inner A z v = 0}) hzero (isClosed_eq hcont continuous_const)) (hQ y)
    exact sub_eq_zero.mp (CStarModule.inner_self.mp (heq z))
  · intro L
    let S := P.comap (L a).toLinearMap ⊓ P
    let left : S →ₗ[ℂ] P := ((L a).toLinearMap.comp S.subtype).codRestrict P (fun x => x.property.1)
    let right : S →ₗ[ℂ] P := S.subtype.codRestrict P (fun x => x.property.2)
    refine ⟨D.comp left - (L a).toLinearMap.comp (D.comp right), fun _ => rfl, ?_⟩
    intro C hC
    exact LinearMap.ext hC

