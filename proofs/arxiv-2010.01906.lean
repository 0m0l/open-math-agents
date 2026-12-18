import OMAStatements.S_arxiv_2010_01906
import Mathlib

theorem Y201001906c {K L M W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : L ≃ₗ[K] M × W) (B : L) (D' : Module.End K M) (T : Module.End K W)
    (hT : ∀ x : L, e ⁅B, x⁆ = (D' (e x).1, T (e x).2)) :
    OMA.S_arxiv_2010_01906.centralizerInLevi e B ↔ IsUnit T := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro hc w hw
    have h1 := hT (e.symm (0, w))
    rw [LinearEquiv.apply_symm_apply] at h1
    simp only [map_zero, hw] at h1
    have h2 : ⁅B, e.symm (0, w)⁆ = 0 := by
      apply e.injective
      rw [h1, map_zero]; rfl
    have := hc _ h2
    rwa [LinearEquiv.apply_symm_apply] at this
  · intro hu x hx
    have h1 := hT x
    rw [hx, map_zero] at h1
    exact hu _ (congrArg Prod.snd h1).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906.main := by
  intro K L M W _ _ _ _ _ _ _ _ e A Ass D Dss S N hA hAss hc hn
  refine ⟨Y201001906c e A D (S + N) hA, ?_, (Y201001906c e Ass Dss S hAss).symm⟩
  constructor
  · intro hu
    have : S = (S + N) + (-N) := by abel
    rw [this]
    exact hn.neg.isUnit_add_left_of_commute hu ((hc.add_right (Commute.refl N)).neg_left)
  · intro hu
    exact hn.isUnit_add_left_of_commute hu hc
