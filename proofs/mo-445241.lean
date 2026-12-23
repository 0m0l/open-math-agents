import OMAStatements.S_mo_445241
import Mathlib

-- Problem: mo-445241
-- Upstream: https://mathoverflow.net/questions/445241
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.L1 (t₀ : ℝ) : ∀ i : ℕ, ∀ g : ℝ → ℝ, AnalyticAt ℝ g t₀ →
    iteratedDeriv (i+1) (fun t => (t - t₀) * g t) t₀ = (i+1) * iteratedDeriv i g t₀ := by
  intro i
  induction i with
  | zero =>
    intro g hg
    have h : HasDerivAt (fun t => (t - t₀) * g t) (1 * g t₀ + (t₀ - t₀) * deriv g t₀) t₀ :=
      ((hasDerivAt_id t₀).sub_const t₀).mul hg.differentiableAt.hasDerivAt
    simp [iteratedDeriv_one, h.deriv]
  | succ i ih =>
    intro g hg
    have hev : deriv (fun t => (t - t₀) * g t) =ᶠ[nhds t₀] fun t => g t + (t - t₀) * deriv g t := by
      filter_upwards [hg.eventually_analyticAt] with t ht
      have h : HasDerivAt (fun t => (t - t₀) * g t) (1 * g t + (t - t₀) * deriv g t) t :=
        ((hasDerivAt_id t).sub_const t₀).mul ht.differentiableAt.hasDerivAt
      rw [h.deriv]; ring
    have ha : AnalyticAt ℝ (fun t => (t - t₀) * deriv g t) t₀ :=
      (analyticAt_id.sub analyticAt_const).mul hg.deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_fun_add hg.contDiffAt
      ha.contDiffAt, ih _ hg.deriv,
      ← iteratedDeriv_succ']
    push_cast; ring

theorem OMA.L2 (t₀ : ℝ) : ∀ k : ℕ, ∀ f : ℝ → ℝ, AnalyticAt ℝ f t₀ →
    (OMA.S_mo_445241.HasContactOrder f t₀ k ↔ OMA.S_mo_445241.SeparatesAfter t₀ k f) := by
  intro k
  induction k with
  | zero => intro f hf; simp [OMA.S_mo_445241.HasContactOrder, OMA.S_mo_445241.SeparatesAfter]
  | succ k ih =>
    intro f hf
    have key : ∀ g : ℝ → ℝ, AnalyticAt ℝ g t₀ → (∀ᶠ t in nhds t₀, f t = (t - t₀) * g t) →
        (OMA.S_mo_445241.HasContactOrder f t₀ (k+1) ↔ OMA.S_mo_445241.HasContactOrder g t₀ k) := by
      intro g hg he
      have hd : ∀ i : ℕ, iteratedDeriv (i+1) f t₀ = (i+1) * iteratedDeriv i g t₀ := by
        intro i; rw [Filter.EventuallyEq.iteratedDeriv_eq _ he, OMA.L1 t₀ i g hg]
      have h0 : f t₀ = 0 := by have := he.self_of_nhds; simpa using this
      unfold OMA.S_mo_445241.HasContactOrder
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi => ?_, fun h => h2 (by rw [hd, h, mul_zero])⟩
        have := h1 (i+1) (by omega)
        rw [hd] at this
        exact (mul_eq_zero.mp this).resolve_left (by positivity)
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi => ?_, by rw [hd]; exact mul_ne_zero (by positivity) h2⟩
        rcases i with _ | i
        · simpa using h0
        · rw [hd, h1 i (by omega), mul_zero]
    constructor
    · intro hc
      have h0 : f t₀ = 0 := by simpa using hc.1 0 (by omega)
      obtain ⟨p, hp⟩ := hf
      have hg : AnalyticAt ℝ (dslope f t₀) t₀ := ⟨_, hp.has_fpower_series_dslope_fslope⟩
      have he : ∀ᶠ t in nhds t₀, f t = (t - t₀) * dslope f t₀ t := Filter.Eventually.of_forall
        (fun t => by have := sub_smul_dslope f t₀ t; simp only [smul_eq_mul] at this; rw [this, h0]; ring)
      exact ⟨_, hg, he, (ih _ hg).mp ((key _ hg he).mp hc)⟩
    · rintro ⟨g, hg, he, hs⟩
      exact (key g hg he).mpr ((ih g hg).mpr hs)

theorem OMA.solution : type_of% @OMA.S_mo_445241.main := by
  intro γ C t₀ k _ _ hf
  exact OMA.L2 t₀ k _ hf
