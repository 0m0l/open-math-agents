import OMAStatements.S_mo_283629
import Mathlib
-- Credit: @pankajarm

namespace OMA.X283629

open Filter Topology
open scoped ContDiff
open OMA.S_mo_283629

theorem symm_cancel {M V : Type} {F : M → Type} (a : ∀ x, F x ≃ V) (s : ∀ x, F x)
    (y y' : M) (h : y' = y) : (a y).symm (a y' (s y')) = s y := by
  subst h
  simp

theorem part1 (M E V W ι : Type) [TopologicalSpace M]
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (F H : M → Type)
      (e : ι → OpenPartialHomeomorph M E)
      (a : ι → ∀ x, F x ≃ V) (b : ι → ∀ x, H x ≃ W)
      (L : (E → V) → E → W)
      (hcov : ∀ x, ∃ i, x ∈ (e i).source)
      (hsm : ∀ i j x, x ∈ (e i).source → x ∈ (e j).source →
        ∀ f : E → V, ContDiffAt ℝ ∞ f (e j x) →
          ContDiffAt ℝ ∞ (modelChange (e i) (e j) (a i) (a j) f) (e i x))
      (hloc : ∀ u : E, ∀ f g : E → V, f =ᶠ[𝓝 u] g → L f u = L g u) :
      (realizes e a b L ↔ covariant e a b L) := by
  constructor
  · rintro ⟨D, hD⟩ i j x hi hj f hf
    let s : ∀ x, F x := writeIn (e j) (a j) f
    have hmc : modelChange (e i) (e j) (a i) (a j) f = readIn (e i) (a i) s := rfl
    have hev : readIn (e j) (a j) s =ᶠ[𝓝 (e j x)] f := by
      filter_upwards [(e j).eventually_right_inverse' hj] with u hu
      simp only [readIn, s, writeIn, Equiv.apply_symm_apply, hu]
    have hsj : ContDiffAt ℝ ∞ (readIn (e j) (a j) s) (e j x) := hf.congr_of_eventuallyEq hev
    have h1 := hD s j x hj hsj
    have h2 := hD s i x hi (hmc ▸ hsm i j x hi hj f hf)
    rw [hmc, ← h2, ← hloc _ _ _ hev, ← h1]
    simp
  · intro hC
    choose c hc using hcov
    refine ⟨fun s x => (b (c x) x).symm (L (readIn (e (c x)) (a (c x)) s) (e (c x) x)), ?_⟩
    intro s i x hi hs
    set j := c x
    have hj : x ∈ (e j).source := hc x
    have h1 := hC j i x hj hi (readIn (e i) (a i) s) hs
    have hev : modelChange (e j) (e i) (a j) (a i) (readIn (e i) (a i) s) =ᶠ[𝓝 (e j x)]
        readIn (e j) (a j) s := by
      have ht : Tendsto (e j).symm (𝓝 (e j x)) (𝓝 x) := (e j).tendsto_symm hj
      have hsrc : ∀ᶠ y in 𝓝 x, y ∈ (e i).source := (e i).open_source.eventually_mem hi
      filter_upwards [ht.eventually hsrc, ht.eventually ((e i).eventually_left_inverse hi)]
        with u hu1 hu2
      simp only [modelChange, readIn]
      rw [symm_cancel (a i) s _ _ hu2]
    show b i x ((b j x).symm _) = _
    rw [← hloc _ _ _ hev, h1]
    simp

theorem part2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (φ : E → E) (x v w : E) (hφ : DifferentiableAt ℝ φ x) :
      ((∀ f : E → ℝ, ContDiffAt ℝ ∞ f (φ x) →
          fderiv ℝ (f ∘ φ) x v = fderiv ℝ f (φ x) w) ↔
        fderiv ℝ φ x v = w) := by
  constructor
  · intro h
    rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro g
    have := h g g.contDiff.contDiffAt
    rw [fderiv_comp x g.differentiableAt hφ, ContinuousLinearMap.fderiv] at this
    simpa using this
  · intro h f hf
    have hfd : DifferentiableAt ℝ f (φ x) := hf.differentiableAt (by simp)
    rw [fderiv_comp x hfd hφ, ContinuousLinearMap.comp_apply, h]

theorem part3 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E)
    (h : ∀ f : E → ℝ, ContDiffAt ℝ ∞ f 0 →
        fderiv ℝ (f ∘ Neg.neg) 0 v = fderiv ℝ f 0 v) : v = 0 := by
  have h2 := (part2 E Neg.neg 0 v v (by fun_prop)).1 (by
    intro f hf
    rw [neg_zero] at hf ⊢
    exact h f hf)
  have e : (Neg.neg : E → E) = ⇑(-ContinuousLinearMap.id ℝ E) := by
    funext y
    simp
  rw [e, ContinuousLinearMap.fderiv, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply] at h2
  have : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [← h2]; simp
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

end OMA.X283629

theorem OMA.solution : type_of% @OMA.S_mo_283629.main :=
  ⟨OMA.X283629.part1, OMA.X283629.part2, OMA.X283629.part3⟩
