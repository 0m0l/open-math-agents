import OMAStatements.S_mo_489088
import Mathlib

/-!
Part 1: for y in Q, the inner product of D(a x) with y equals that of a x with Dadj y, i.e.
the inner product of x with Dadj y times star a, i.e. that of D x with y times star a, i.e.
that of a (D x) with y. So z = D(a x) - a D x is orthogonal to the dense set Q, hence (by
continuity of the inner product) to itself, so z = 0.
Part 2: the commutator is the difference of two composed linear maps; uniqueness is ext.
-/

theorem OMA.solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q _ hQ D Dadj hD a _
  refine ⟨fun x h => ?_, fun L => ?_⟩
  · have key : ∀ y : Q, inner A (D ⟨a • (x : E), h⟩ - a • D x) (y : E) = 0 := by
      intro y
      have e1 : inner A (D ⟨a • (x : E), h⟩) (y : E) = inner A (a • (x : E)) (Dadj y) :=
        hD _ _
      rw [CStarModule.inner_sub_left, e1, CStarModule.inner_op_smul_left,
        CStarModule.inner_op_smul_left, ← hD x y, sub_self]
    have hc : Continuous (fun w : E => inner A (D ⟨a • (x : E), h⟩ - a • D x) w) :=
      (CStarModule.continuous_inner (A := A) (E := E)).comp
        (continuous_const.prodMk continuous_id)
    have hcl : IsClosed {w : E | inner A (D ⟨a • (x : E), h⟩ - a • D x) w = 0} :=
      isClosed_eq hc continuous_const
    have hsub : closure (Q : Set E) ⊆
        {w : E | inner A (D ⟨a • (x : E), h⟩ - a • D x) w = 0} :=
      closure_minimal (fun w hw => key ⟨w, hw⟩) hcl
    have hzz : inner A (D ⟨a • (x : E), h⟩ - a • D x) (D ⟨a • (x : E), h⟩ - a • D x) = 0 :=
      hsub (hQ.closure_eq ▸ Set.mem_univ _)
    exact sub_eq_zero.1 ((CStarModule.inner_self (A := A)).1 hzz)
  · let S : Submodule ℂ E := P.comap (L a).toLinearMap ⊓ P
    let f1 : S →ₗ[ℂ] P :=
      LinearMap.codRestrict P ((L a).toLinearMap ∘ₗ S.subtype) (fun x => x.property.1)
    let f2 : S →ₗ[ℂ] P := Submodule.inclusion (inf_le_right : S ≤ P)
    refine ⟨D ∘ₗ f1 - (L a).toLinearMap ∘ₗ D ∘ₗ f2, fun x => rfl, fun C hC => ?_⟩
    exact LinearMap.ext fun x => hC x
