import OMAStatements.S_mo_405514
import Mathlib

/-! Counterexample: `e` is the local inverse-function chart of `z ↦ z ^ 2` at `p = 1`, `v = 1`,
`K` the closed unit disc. Near `(0, 1)` the flow satisfies `Φ (t, z) ^ 2 = z ^ 2 + t`; by the
identity theorem this holds on `ball 0 ε ×ˢ ball 0 (1 + δ)`, so `φ t = Φ (t, 0)` satisfies
`φ t ^ 2 = t` with `φ 0 = 0`, whose derivative at `0` would be both `0` and `1`. -/

open Filter Metric Set
open scoped Topology

namespace OMA.P405514

noncomputable def sqf : ℂ → ℂ := fun z => z ^ 2

lemma sq_analytic (z : ℂ) : AnalyticAt ℂ sqf z := by
  unfold sqf; fun_prop

lemma sq_deriv : deriv sqf 1 ≠ 0 := by
  have : deriv sqf 1 = 2 := by
    unfold sqf
    rw [deriv_pow_field]
    norm_num
  rw [this]; norm_num

noncomputable def e : OpenPartialHomeomorph ℂ ℂ :=
  ((sq_analytic 1).hasStrictDerivAt.hasStrictFDerivAt_equiv sq_deriv).toOpenPartialHomeomorph sqf

lemma e_coe : (e : ℂ → ℂ) = sqf := rfl

lemma one_mem : (1 : ℂ) ∈ e.source :=
  HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

lemma e_inv_analytic : AnalyticAt ℂ (fun w => e.symm w) (e 1) :=
  (sq_analytic 1).analyticAt_localInverse sq_deriv

end OMA.P405514

open OMA.P405514 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405514.main) := by
  intro H
  obtain ⟨U, ε, Φ, hU, hKU, hε, hΦ, hΦ0, hloc⟩ := H (closedBall 0 1) (isCompact_closedBall 0 1) 1
    (by simp) e one_mem (by rw [e_coe]; exact sq_analytic 1) e_inv_analytic 1
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0:ℂ) 1).exists_cthickening_subset_open hU hKU
  have hballU : ball (0:ℂ) (1 + δ) ⊆ U := by
    intro z hz
    apply hδU
    rw [cthickening_closedBall hδ.le zero_le_one]
    exact ball_subset_closedBall (by rw [add_comm]; exact hz)
  set D := ball (0:ℂ) ε ×ˢ ball (0:ℂ) (1 + δ) with hD
  have hDsub : D ⊆ ball 0 ε ×ˢ U := prod_mono le_rfl hballU
  have hDconn : IsPreconnected D := ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
  have hG : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => Φ p ^ 2 - (p.2 ^ 2 + p.1)) D := by
    intro p hp
    have h1 : AnalyticAt ℂ Φ p := hΦ p (hDsub hp)
    have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2 ^ 2 + p.1) p :=
      (analyticAt_snd.pow 2).add analyticAt_fst
    exact (h1.pow 2).sub h2
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ × ℂ => (0:ℂ)) D := fun _ _ => analyticAt_const
  have hmem01 : ((0:ℂ), (1:ℂ)) ∈ D := by
    refine ⟨mem_ball_self hε, ?_⟩
    rw [mem_ball, dist_zero_right, norm_one]; linarith
  have hev : (fun p : ℂ × ℂ => Φ p ^ 2 - (p.2 ^ 2 + p.1)) =ᶠ[𝓝 ((0:ℂ), (1:ℂ))] fun _ => 0 := by
    have htgt : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0:ℂ), (1:ℂ)), e p.2 + p.1 * 1 ∈ e.target := by
      have hc : ContinuousAt (fun p : ℂ × ℂ => e p.2 + p.1 * 1) ((0:ℂ), (1:ℂ)) := by
        rw [e_coe]; unfold sqf; fun_prop
      have h1 : e 1 + 0 * 1 ∈ e.target := by
        simpa using e.map_source one_mem
      exact hc.preimage_mem_nhds (e.open_target.mem_nhds h1)
    filter_upwards [hloc, htgt] with p hp ht
    rw [hp]
    have hri := e.right_inv ht
    rw [e_coe] at hri ⊢
    unfold sqf at hri ⊢
    rw [hri]
    ring
  have heq := hG.eqOn_of_preconnected_of_eventuallyEq hzero hDconn hmem01 hev
  -- the slice at z = 0
  set φ : ℂ → ℂ := fun t => Φ (t, 0) with hφ
  have hφ0 : φ 0 = 0 := hΦ0 0 (hKU (by simp))
  have hφan : AnalyticAt ℂ φ 0 := by
    have : AnalyticAt ℂ Φ ((0:ℂ), (0:ℂ)) := hΦ _ ⟨mem_ball_self hε, hKU (by simp)⟩
    have h2 : AnalyticAt ℂ (fun t : ℂ => (t, (0:ℂ))) 0 := analyticAt_id.prod analyticAt_const
    show AnalyticAt ℂ (Φ ∘ fun t : ℂ => (t, (0:ℂ))) 0
    exact AnalyticAt.comp (f := fun t : ℂ => (t, (0:ℂ))) this h2
  have hsqeq : (fun t => φ t ^ 2) =ᶠ[𝓝 (0:ℂ)] fun t => t := by
    filter_upwards [ball_mem_nhds (0:ℂ) hε] with t ht
    have hδ1 : (0:ℝ) < 1 + δ := by linarith
    have := heq (show (t, (0:ℂ)) ∈ D from ⟨ht, mem_ball_self hδ1⟩)
    simp only [Pi.zero_apply] at this
    simp only [hφ]
    linear_combination this
  obtain ⟨φ', hφ'⟩ : ∃ φ', HasDerivAt φ φ' 0 := ⟨_, hφan.differentiableAt.hasDerivAt⟩
  have hd1 : HasDerivAt (fun t => φ t ^ 2) (2 * φ 0 * φ') 0 := by
    exact (hφ'.pow 2).congr_deriv (by simp)
  have hd2 : HasDerivAt (fun t => φ t ^ 2) 1 0 :=
    (hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq hsqeq
  have := hd1.unique hd2
  rw [hφ0] at this
  simp at this
