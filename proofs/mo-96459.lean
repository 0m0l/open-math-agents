import OMAStatements.S_mo_96459
import Mathlib

namespace OMA_H_S
open LinearMap LinearMap.FiniteRangeSetoid

lemma key {V W G : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (a b : V →ₗ[ℝ] W) (p : W →ₗ[ℝ] G) (h : ∀ x, p (a x - b x) = 0 → a x = b x) : a ≈ b := by
  apply equiv_of_eqOn_coFG (A := ker (p ∘ₗ (a - b)))
  · rw [ker_coFG_iff_hasFiniteRange]
    exact IsNoetherian.noetherian _
  · intro x hx
    exact h x hx
end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_96459.main := by
  intro E F Z _ _ _ _ _ _ _ _ _ A f hf
  constructor
  · rintro ⟨H, _, _, hd, _, hA, hne⟩
    refine ⟨fun x => H 1 (x,0), ?_, fun x hx => hA 1 x hx, fun x h => ?_⟩
    · exact (hd 1).comp (differentiable_id.prodMk (differentiable_const 0))
    · apply hne (x,0)
      simp only [OMA.S_mo_96459.sectionMap, h]
      rfl
  · rintro ⟨g, hg, hgA, hne⟩
    let H : ℝ → E × Z → F := fun t p => (1-t) • f p + t • g p.1
    have hg' : Differentiable ℝ (fun p : E × Z => g p.1) := hg.comp differentiable_fst
    have hd : ∀ t, Differentiable ℝ (H t) := fun t =>
      (hf.const_smul (1-t)).add (hg'.const_smul t)
    refine ⟨H, ?_, ?_, hd, ?_, ?_, ?_⟩
    · have h1 : Continuous (fun q : ℝ × (E × Z) => f q.2) := hf.continuous.comp continuous_snd
      have h2 : Continuous (fun q : ℝ × (E × Z) => g q.2.1) := hg'.continuous.comp continuous_snd
      exact ((continuous_const.sub continuous_fst).smul h1).add (continuous_fst.smul h2)
    · funext p
      simp [H]
    · intro t p
      have hs : HasFDerivAt (OMA.S_mo_96459.sectionMap (H t))
          ((fderiv ℝ (H t) p).prod (ContinuousLinearMap.snd ℝ E Z)) p :=
        (hd t p).hasFDerivAt.prodMk hasFDerivAt_snd
      rw [hs.fderiv]
      apply ContinuousLinearMap.IsFredholm.of_isQuasiInverse
        (v := (ContinuousLinearMap.inr ℝ E Z).comp (ContinuousLinearMap.snd ℝ F Z))
      constructor
      · apply OMA_H_S.key _ _ (LinearMap.fst ℝ E Z)
        intro x hx
        refine Prod.ext ?_ ?_
        · exact sub_eq_zero.mp hx
        · simp
      · apply OMA_H_S.key _ _ (LinearMap.fst ℝ F Z)
        intro x hx
        refine Prod.ext ?_ ?_
        · exact sub_eq_zero.mp hx
        · simp
    · intro t x hx
      simp only [H, hgA x hx]
      rw [← add_smul, sub_add_cancel, one_smul]
    · intro p h
      have := congrArg Prod.fst h
      simp [OMA.S_mo_96459.sectionMap, H] at this
      exact hne _ this
