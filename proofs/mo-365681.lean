import OMAStatements.S_mo_365681
import Mathlib

/-!
The original formalization and disproof are due to the author of PR #74308.
The current record uses a positive solution on the slit plane. Here the two
open half-planes suffice: the profiles are `exp x` above the axis and 1 below.
-/

open OMA.S_mo_365681 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365681.main) := by
  let Ω : Set (ℝ × ℝ) := {p | p.2 ≠ 0}
  have hΩ : IsOpen Ω := (isClosed_eq continuous_snd continuous_const).isOpen_compl
  let φ (p : ℝ × ℝ) : ℝ := if 0 < p.2 then Real.exp p.1 else 1
  have profile (p : ℝ × ℝ) (hp : p ∈ Ω) :
      ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ φ =ᶠ[𝓝 p] fun q => g q.1 := by
    rcases lt_or_gt_of_ne hp with h | h
    · refine ⟨fun _ => 1, contDiff_const, ?_⟩
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with q hq
      exact if_neg hq.le.not_gt
    · refine ⟨Real.exp, Real.contDiff_exp, ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with q hq
      exact if_pos hq
  have vertical (p : ℝ × ℝ) (hp : p ∈ Ω) : dy φ p = 0 := by
    obtain ⟨g, hg, he⟩ := profile p hp
    have hd := ((hg.differentiable (by norm_num) p.1).hasFDerivAt).comp p
      (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    rw [dy, he.fderiv_eq]
    change fderiv ℝ (g ∘ Prod.fst) p (0, 1) = 0
    simp [hd.fderiv]
  intro claim
  obtain ⟨l, r, fac⟩ := claim Ω hΩ φ (fun p hp => by
    obtain ⟨g, hg, he⟩ := profile p hp
    exact ((hg.comp contDiff_fst).contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt) (by
    intro p hp
    have hz : dy φ =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hΩ.mem_nhds hp] with q hq using vertical q hq
    simp [dx, hz.fderiv_eq, vertical p hp])
  have a := fac (0, 1) (by norm_num [Ω])
  have b := fac (0, -1) (by norm_num [Ω])
  have c := fac (1, 1) (by norm_num [Ω])
  have d := fac (1, -1) (by norm_num [Ω])
  norm_num [φ] at a b c d
  have hl : l 0 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at a
    exact one_ne_zero a
  have h : r 1 = r (-1) := mul_left_cancel₀ hl (a.symm.trans b)
  rw [h, ← d] at c
  linarith [Real.one_lt_exp_iff.2 (zero_lt_one : (0 : ℝ) < 1)]
