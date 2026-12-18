import OMAStatements.S_mo_462381
import Mathlib

namespace OMA.W248

open MeasureTheory Filter Set
open scoped ContDiff Laplacian Gradient Topology ENNReal

abbrev E0 := EuclideanSpace ℝ (Fin 0)

instance : Subsingleton E0 := ⟨fun a b => by ext i; exact i.elim0⟩

theorem lap0 (V : E0 → ℝ) (x : E0) : (Δ V) x = 0 := by
  have : V = fun _ => V 0 := funext fun y => congrArg V (Subsingleton.elim _ _)
  rw [this]
  simp

theorem mulle (a b : ℝ) (h : |b| ≤ |a|) : a * b ≤ a ^ 2 := by
  calc a * b ≤ |a * b| := le_abs_self _
    _ = |a| * |b| := abs_mul a b
    _ ≤ |a| * |a| := mul_le_mul_of_nonneg_left h (abs_nonneg a)
    _ = a ^ 2 := by rw [abs_mul_abs_self]; ring

theorem ode (w : ℝ → ℝ) (hd : Differentiable ℝ w) (h0 : w 0 = 0)
    (hw : ∀ t > 0, deriv w t = |w t| - 1) : ∀ t ≥ 0, w t = Real.exp (-t) - 1 := by
  set g : ℝ → ℝ := fun t => (w t - (Real.exp (-t) - 1)) ^ 2 * Real.exp (-2 * t) with hg
  have hu : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-s) - 1) (-Real.exp (-t)) t := by
    intro t
    have := ((hasDerivAt_neg t).exp).sub_const 1
    simpa using this
  have he : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
    simpa using this
  have hgd : ∀ t : ℝ, HasDerivAt g
      (2 * (w t - (Real.exp (-t) - 1)) ^ 1 * (deriv w t - (-Real.exp (-t))) * Real.exp (-2 * t)
        + (w t - (Real.exp (-t) - 1)) ^ 2 * (Real.exp (-2 * t) * (-2))) t := by
    intro t
    have h1 := (((hd t).hasDerivAt.sub (hu t)).pow 2).mul (he t)
    have h2 : HasDerivAt g _ t := h1
    exact h2.congr_deriv (by norm_num)
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun t => (hgd t).continuousAt
  have hanti : AntitoneOn g (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont.continuousOn
    · intro t _; exact (hgd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hgd t).deriv, hw t ht]
      have hpos : 0 < Real.exp (-t) := Real.exp_pos _
      have hlt : Real.exp (-t) < 1 := by
        rw [Real.exp_lt_one_iff]; simpa using ht
      have habs : |Real.exp (-t) - 1| = 1 - Real.exp (-t) := by
        rw [abs_of_neg (by linarith)]; ring
      have h3 : |(|w t| - |Real.exp (-t) - 1|)| ≤ |w t - (Real.exp (-t) - 1)| :=
        abs_abs_sub_abs_le_abs_sub _ _
      have h4 := mulle _ _ h3
      rw [habs] at h4
      have h5 : 0 < Real.exp (-2 * t) := Real.exp_pos _
      have h6 : (w t - (Real.exp (-t) - 1)) * (|w t| - (1 - Real.exp (-t)))
          - (w t - (Real.exp (-t) - 1)) ^ 2 ≤ 0 := by linarith
      have h7 := mul_nonpos_of_nonpos_of_nonneg h6 h5.le
      nlinarith [h7]
  intro t ht
  have h8 : g t ≤ g 0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have h9 : g 0 = 0 := by simp [hg, h0]
  have h10 : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have h11 : (w t - (Real.exp (-t) - 1)) ^ 2 * Real.exp (-2 * t) ≤ 0 := by
    have := h8; rw [h9] at this; exact this
  have h12 : (w t - (Real.exp (-t) - 1)) ^ 2 ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    have := mul_pos hc h10
    linarith
  have h13 : w t - (Real.exp (-t) - 1) = 0 := by
    have := sq_nonneg (w t - (Real.exp (-t) - 1))
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h12 this)
  linarith

theorem aux : ¬ (type_of% @OMA.S_mo_462381.main) := by
  intro hmain
  have key := hmain E0 (volume : Measure E0) (fun _ => -1) (fun r => |r| - 1) (fun _ => 0)
    (fun _ => 1) (fun t _ => Real.exp (-t) - 1) contDiff_const
    (by intro x hx; norm_num at hx)
    (by
      have : {x : E0 | (-1 : ℝ) < 0} = univ := by ext; simp
      rw [this]; exact isConnected_univ)
    ⟨1, LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq]
      have := abs_abs_sub_abs_le_abs_sub a b
      simpa using this⟩
    ⟨0, by intro x _; simp⟩
    (by
      refine ⟨?_, ⟨1, ?_⟩, ?_, ?_, ?_⟩
      · show ContDiff ℝ 2 (fun p : ℝ × E0 => Real.exp (-p.1) - 1)
        exact (Real.contDiff_exp.comp contDiff_fst.neg).sub contDiff_const
      · intro t ht x _
        have hpos : 0 < Real.exp (-t) := Real.exp_pos _
        have hle : Real.exp (-t) ≤ 1 := by
          rw [Real.exp_le_one_iff]; linarith
        rw [abs_le]; constructor <;> linarith
      · intro x _; simp
      · intro t ht x _
        rw [lap0]
        have hu : HasDerivAt (fun s => Real.exp (-s) - 1) (-Real.exp (-t)) t := by
          have := ((hasDerivAt_neg t).exp).sub_const 1
          simpa using this
        rw [hu.deriv]
        have hpos : 0 < Real.exp (-t) := Real.exp_pos _
        have hlt : Real.exp (-t) < 1 := by
          rw [Real.exp_lt_one_iff]; linarith
        show -Real.exp (-t) - 0 = |Real.exp (-t) - 1| - 1
        rw [abs_of_neg (by linarith)]; ring
      · intro t _ x hx
        norm_num at hx)
    (by
      intro v hv t ht x _
      obtain ⟨hc, _, hi, hpde, _⟩ := hv
      have hd : Differentiable ℝ (fun s => v s x) := by
        have h1 : ContDiff ℝ 2 (fun s : ℝ => Function.uncurry v (s, x)) :=
          hc.comp (contDiff_id.prodMk contDiff_const)
        exact h1.differentiable (by norm_num)
      have := ode (fun s => v s x) hd (by simpa using hi x (by norm_num)) (by
        intro s hs
        have := hpde s hs x (by norm_num)
        rw [lap0] at this
        simpa using this) t ht
      show Real.exp (-t) - 1 = v t x
      exact this.symm)
    (by
      refine ⟨contDiff_const, ⟨1, ?_⟩, ?_, ?_⟩
      · intro x _; simp
      · intro x _; rw [lap0]; simp
      · intro x hx; norm_num at hx)
    (by
      intro V hV x _
      obtain ⟨_, ⟨B, hB⟩, hs, _⟩ := hV
      have h1 := hs x (by norm_num)
      rw [lap0] at h1
      have h2 := (hB x (by norm_num)).1
      have h1 : -(0 : ℝ) = |V x| - 1 := h1
      rw [abs_of_nonneg h2] at h1
      show (1 : ℝ) = V x
      linarith)
  have hset : {x : E0 | (-1 : ℝ) < 0} = univ := by ext; simp
  simp only [hset, Measure.restrict_univ, lintegral_const] at key
  have hpos : (0 : ℝ≥0∞) < volume (univ : Set E0) := isOpen_univ.measure_pos _ univ_nonempty
  have hev := (key.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop 0)
  obtain ⟨t, ht, ht0⟩ := hev.exists
  have hle : Real.exp (-t) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have h1 : (1 : ℝ) ≤ (Real.exp (-t) - 1 - 1) ^ 2 := by nlinarith
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((Real.exp (-t) - 1 - 1) ^ 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
  have h3 : volume (univ : Set E0) ≤
      ENNReal.ofReal ((Real.exp (-t) - 1 - 1) ^ 2) * volume (univ : Set E0) :=
    le_mul_of_one_le_left zero_le h2
  exact absurd ht (not_lt.2 h3)

end OMA.W248

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462381.main) := OMA.W248.aux
