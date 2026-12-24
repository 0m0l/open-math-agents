import OMAStatements.S_mo_172677
import Mathlib

open OMA.S_mo_172677

namespace OMA_Helpers

variable {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]

theorem splitFiltration {n : ℕ} (F : Fin (n + 1) → Submodule R M)
    (h0 : F 0 = ⊥) (hm : Monotone F)
    (hp : ∀ i, Module.Projective R (gr F i)) :
    Nonempty (↥(F (Fin.last n)) ≃ₗ[R] (∀ i, gr F i)) := by
  induction n with
  | zero =>
    have h : F (Fin.last 0) = ⊥ := h0
    rw [h]
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  | succ n ih =>
    let G : Fin (n + 1) → Submodule R M := fun i => F i.castSucc
    obtain ⟨e⟩ := ih G h0 (fun _ _ h => hm (Fin.castSucc_le_castSucc_iff.mpr h))
      (fun i => hp i.castSucc)
    let k := Fin.last n
    let P := (F k.castSucc).comap (F k.succ).subtype
    have : Module.Projective R (↥(F k.succ) ⧸ P) := hp k
    obtain ⟨s, hs⟩ := Module.projective_lifting_property _ LinearMap.id P.mkQ_surjective
    have hle : F k.castSucc ≤ F k.succ := hm Fin.castSucc_lt_succ.le
    have hex : LinearMap.range (Submodule.inclusion hle) = LinearMap.ker P.mkQ := by
      rw [Submodule.range_inclusion, Submodule.ker_mkQ]
    let d := lequivProdOfRightSplitExact (Submodule.inclusion_injective hle) hex hs
    let t : (∀ i, gr F i) ≃ₗ[R] gr F k × (∀ i, gr G i) :=
      { (Fin.snocEquiv (gr F)).symm with
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact ⟨d.symm.trans ((e.prodCongr (LinearEquiv.refl R (gr F k))).trans
      ((LinearEquiv.prodComm R _ _).trans t.symm))⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_172677.main := by
  intro R _ M _ _ n F h0 ht hm hf
  have hp : ∀ i, Module.Projective R (gr F i) := by
    intro i
    refine Module.Projective.of_split (LinearMap.single (R := R) (φ := gr F) i)
      (LinearMap.proj i) ?_
    ext x
    simp
  obtain ⟨e⟩ := OMA_Helpers.splitFiltration F h0 hm hp
  exact ⟨(LinearEquiv.ofTop _ ht).symm.trans e⟩
