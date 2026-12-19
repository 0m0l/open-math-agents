import OMAStatements.S_mo_434222
import Mathlib

open OMA.S_mo_434222 Filter
open scoped Topology

private lemma circle_bound (x : BoundaryCircle) : |x.val.1| ≤ 1 :=
  abs_le.2 ⟨by nlinarith [x.2, sq_nonneg x.val.2], by nlinarith [x.2, sq_nonneg x.val.2]⟩

private lemma circle_diff (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (x y : BoundaryCircle) :
    |x.val.1 - y.val.1| ≤ 2 * dist x y ^ α := by
  have hd : |x.val.1 - y.val.1| ≤ dist x y := le_max_left (dist x.val.1 y.val.1) _
  rcases le_total (dist x y) 1 with h | h
  · linarith [Real.self_le_rpow_of_le_one dist_nonneg h h1, Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α]
  · linarith [Real.one_le_rpow h h0, abs_sub x.val.1 y.val.1, circle_bound x, circle_bound y]

theorem OMA.solution : type_of% @OMA.S_mo_434222.main := by
  intro α hα hα' Z _ _ empty diameter hne N agree hc
  have hs := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have sp (n : ℕ) : 0 < s n := by positivity
  let f (n : ℕ) (_ : BoundaryCircle) := s n
  let g (n : ℕ) (x : BoundaryCircle) := s n * x.val.1
  have hf (n : ℕ) : HolderData α (f n) := ⟨0, le_rfl, fun x y => by simp [f]⟩
  have gdiff (n : ℕ) (x y : BoundaryCircle) : |g n x - g n y| ≤ s n * 2 * dist x y ^ α := by
    rw [← mul_sub, abs_mul, abs_of_pos (sp n), mul_assoc]
    exact mul_le_mul_of_nonneg_left (circle_diff α hα.le hα'.le x y) (sp n).le
  have hg (n : ℕ) : HolderData α (g n) := ⟨_, by linarith [sp n], gdiff n⟩
  have small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, s n < ε / 2 :=
    hs.eventually (gt_mem_nhds (half_pos hε))
  have hfn : HolderNull α f := fun ε hε => by
    filter_upwards [small ε hε] with n hn
    exact ⟨fun x => by simp only [f, abs_of_pos (sp n)]; linarith,
      fun x y => by simpa [f] using mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg α)⟩
  have hgn : HolderNull α g := fun ε hε => by
    filter_upwards [small ε hε] with n hn
    refine ⟨fun x => ?_, fun x y => (gdiff n x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))⟩
    simp only [g, abs_mul, abs_of_pos (sp n)]
    nlinarith [circle_bound x, sp n, abs_nonneg x.val.1]
  let e : BoundaryCircle := ⟨(1, 0), by norm_num⟩
  have hfval (n : ℕ) : N (f n) = empty :=
    (agree (fun _ => s n) continuous_const ⟨contDiffOn_const, fun p _ => by simp⟩ (f n) (hf n)
      ⟨e, (sp n).ne'⟩ fun _ => rfl).1 (by ext; simp [Nodes, (sp n).ne'])
  have hgval (n : ℕ) : N (g n) = diameter :=
    (agree (fun p => s n * p.1) (continuous_const.mul continuous_fst)
      ⟨(contDiff_const.mul contDiff_fst).contDiffOn, fun p _ => by simp⟩ (g n) (hg n)
      ⟨e, by simpa [g, e] using (sp n).ne'⟩ fun _ => rfl).2 (by ext; simp [Nodes, Diameter, (sp n).ne'])
  exact hne ((tendsto_const_nhds_iff.1 (by simpa only [hfval] using hc f hf hfn)).trans
    (tendsto_const_nhds_iff.1 (by simpa only [hgval] using hc g hg hgn)).symm)
