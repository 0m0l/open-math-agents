import OMAStatements.S_mo_511383

-- Credit: @bigdegenenergy

namespace OMA.R_mo_511383_R1

open OMA.S_mo_511383 (IsLeftIntegral IsLeftCoideal)
open scoped TensorProduct

/-- The group-algebra case, with no restriction on which two left coideals are chosen. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G]
    (φ : Module.Dual ℂ (MonoidAlgebra ℂ G)), φ ≠ 0 → IsLeftIntegral φ →
    ∀ L K : Subalgebra ℂ (MonoidAlgebra ℂ G), IsLeftCoideal L → IsLeftCoideal K →
      ∀ x ∈ L.toSubmodule ⊔ K.toSubmodule,
        (∀ y ∈ L.toSubmodule ⊔ K.toSubmodule, φ (x * y) = 0) → x = 0

/-- The remainder excludes every Hopf algebra with a finite group-algebra model.
A bialgebra equivalence suffices since the problem only uses multiplication and comultiplication. -/
def H2 : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H],
    (¬ ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nonempty (H ≃ₐc[ℂ] MonoidAlgebra ℂ G)) →
    ∀ (φ : Module.Dual ℂ H), φ ≠ 0 → IsLeftIntegral φ →
      ∀ L K : Subalgebra ℂ H, IsLeftCoideal L → IsLeftCoideal K →
        ∀ x ∈ L.toSubmodule ⊔ K.toSubmodule,
          (∀ y ∈ L.toSubmodule ⊔ K.toSubmodule, φ (x * y) = 0) → x = 0

section

private theorem map_leftCoideal {A B : Type} [Ring A] [Ring B]
    [HopfAlgebra ℂ A] [HopfAlgebra ℂ B] (e : A ≃ₐc[ℂ] B)
    (L : Subalgebra ℂ A) (hL : IsLeftCoideal L) :
    IsLeftCoideal (L.map e.toAlgEquiv.toAlgHom) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hb
  obtain ⟨t, ht⟩ := hL a ha
  let f := e.toAlgEquiv.toAlgHom
  let p := (f.subalgebraMap L).toLinearMap
  let i := L.val.toLinearMap
  let j := (L.map f).val.toLinearMap
  refine ⟨TensorProduct.map f.toLinearMap p t, ?_⟩
  have step : (j.lTensor B).comp (TensorProduct.map f.toLinearMap p) =
      (TensorProduct.map f.toLinearMap f.toLinearMap).comp (i.lTensor A) := by
    apply TensorProduct.ext'
    intro a l
    rfl
  change (j.lTensor B) (TensorProduct.map f.toLinearMap p t) =
    Coalgebra.comul (R := ℂ) (e a)
  calc
    _ = TensorProduct.map f.toLinearMap f.toLinearMap ((i.lTensor A) t) :=
      LinearMap.congr_fun step t
    _ = TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul a) := by rw [ht]
    _ = _ := CoalgHomClass.map_comp_comul_apply e a

private theorem comp_leftIntegral {A B : Type} [Ring A] [Ring B]
    [HopfAlgebra ℂ A] [HopfAlgebra ℂ B] (e : A ≃ₐc[ℂ] B)
    (φ : Module.Dual ℂ B) (hφ : IsLeftIntegral φ) :
    IsLeftIntegral (φ.comp e.toAlgEquiv.toLinearEquiv.toLinearMap) := by
  intro a
  let f := e.toAlgEquiv.toLinearEquiv.toLinearMap
  let T := TensorProduct.map f f
  let rA := (TensorProduct.rid ℂ A).toLinearMap
  let rB := (TensorProduct.rid ℂ B).toLinearMap
  have step : f.comp (rA.comp ((φ.comp f).lTensor A)) =
      rB.comp ((φ.lTensor B).comp T) := by
    apply TensorProduct.ext'
    intro a b
    simp [rA, rB, T]
  apply e.injective
  change f (rA (((φ.comp f).lTensor A) (Coalgebra.comul a))) = f (φ (e a) • 1)
  calc
    _ = rB ((φ.lTensor B) (T (Coalgebra.comul a))) :=
      LinearMap.congr_fun step (Coalgebra.comul a)
    _ = rB ((φ.lTensor B) (Coalgebra.comul (e a))) := by
      rw [show T (Coalgebra.comul a) = Coalgebra.comul (R := ℂ) (e a) from
        CoalgHomClass.map_comp_comul_apply e a]
    _ = φ (e a) • (1 : B) := hφ (e a)
    _ = _ := by simp [f]

end

/-- Transport the group-algebra case, or apply the complementary case if there is no model. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_511383.main := by
  intro h1 h2 H _ _ _ _ φ hφ hI L K hL hK x hx hz
  classical
  by_cases hm : ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nonempty (H ≃ₐc[ℂ] MonoidAlgebra ℂ G)
  · obtain ⟨G, instG, instFin, ⟨e⟩⟩ := hm
    letI := instG
    letI := instFin
    let f := e.toAlgEquiv.toAlgHom
    let ψ : Module.Dual ℂ (MonoidAlgebra ℂ G) :=
      φ.comp e.symm.toAlgEquiv.toLinearEquiv.toLinearMap
    have hψ : ψ ≠ 0 := by
      intro hzero
      apply hφ
      ext a
      have heq := LinearMap.congr_fun hzero (e a)
      change φ (e.symm (e a)) = 0 at heq
      simpa only [e.symm_apply_apply, LinearMap.zero_apply] using heq
    have hmap : (L.toSubmodule ⊔ K.toSubmodule).map f.toLinearMap =
        (L.map f).toSubmodule ⊔ (K.map f).toSubmodule := by
      rw [Submodule.map_sup, Subalgebra.map_toSubmodule, Subalgebra.map_toSubmodule]
    have hmem : e x ∈ (L.map f).toSubmodule ⊔ (K.map f).toSubmodule := by
      rw [← hmap]
      exact ⟨x, hx, rfl⟩
    have hzero : e x = 0 :=
      h1 G ψ hψ (comp_leftIntegral e.symm φ hI) (L.map f) (K.map f)
        (map_leftCoideal e L hL) (map_leftCoideal e K hK) (e x) hmem (by
          intro y hy
          rw [← hmap] at hy
          obtain ⟨z, hzm, rfl⟩ := hy
          change φ (e.symm (e x * e z)) = 0
          rw [← map_mul e x z, e.symm_apply_apply]
          exact hz z hzm)
    exact e.injective (hzero.trans (map_zero e).symm)
  · exact h2 H hm φ hφ hI L K hL hK x hx hz

end OMA.R_mo_511383_R1
