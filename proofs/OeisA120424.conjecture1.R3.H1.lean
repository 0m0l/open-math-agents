/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import OMAReductions.R_OeisA120424_conjecture1_R3

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-! # Convergence of the fair-word logarithmic gain -/

open Filter
open scoped Topology

namespace FairWordGain

private abbrev interval := Set.Icc (-1 : ℝ) 1
private noncomputable def short (x : ℝ) := -x / 2
private noncomputable def long (x : ℝ) := (2 - x) / (16 + x)
private noncomputable def gain (x : ℝ) := Real.log ((16 + x) / 6)
private noncomputable def average (u : ℝ → ℝ) (x : ℝ) := (u (short x) + u (long x)) / 2

private theorem short_mem {x : ℝ} (hx : x ∈ interval) : short x ∈ interval := by
  obtain ⟨hl, hu⟩ := hx
  constructor <;> dsimp [short] <;> linarith

private theorem long_mem {x : ℝ} (hx : x ∈ interval) : long x ∈ interval := by
  obtain ⟨hl, hu⟩ := hx
  have hd : 0 < 16 + x := by linarith
  exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

private theorem short_diff (x y : ℝ) : |short x - short y| = |x - y| / 2 := by
  rw [show short x - short y = -(x - y) / 2 by dsimp [short]; ring, abs_div, abs_neg]
  norm_num

private theorem long_diff {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    |long x - long y| ≤ |x - y| / 2 := by
  have hx' : 15 ≤ 16 + x := by linarith [hx.1]
  have hy' : 15 ≤ 16 + y := by linarith [hy.1]
  have px : 0 < 16 + x := by linarith
  have py : 0 < 16 + y := by linarith
  have hprod : 36 ≤ (16 + x) * (16 + y) :=
    (by norm_num : (36 : ℝ) ≤ 15 * 15).trans (mul_le_mul hx' hy' (by norm_num) px.le)
  have heq : long x - long y = -18 * (x - y) / ((16 + x) * (16 + y)) := by
    dsimp [long]
    field_simp
    ring
  rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos px py), div_le_iff₀ (mul_pos px py)]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_right hprod (abs_nonneg (x - y))]

private theorem gain_diff {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    |gain x - gain y| ≤ |x - y| := by
  have upper {a b : ℝ} (ha : a ∈ interval) (hb : b ∈ interval) :
      gain a - gain b ≤ |a - b| := by
    have pa : 0 < 16 + a := by linarith [ha.1]
    have pb : 0 < 16 + b := by linarith [hb.1]
    have logs : gain a - gain b = Real.log ((16 + a) / (16 + b)) := by
      simp only [gain, Real.log_div pa.ne' (by norm_num : (6 : ℝ) ≠ 0),
        Real.log_div pb.ne' (by norm_num : (6 : ℝ) ≠ 0), Real.log_div pa.ne' pb.ne']
      ring
    rw [logs]
    apply (Real.log_le_sub_one_of_pos (div_pos pa pb)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ pb]
    have h := (le_abs_self (a - b)).trans
      (le_mul_of_one_le_right (abs_nonneg (a - b)) (show 1 ≤ 16 + b by linarith [hb.1]))
    linarith
  have h := upper hy hx
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, upper hx hy⟩

/-- Each application of the averaging operator halves the Lipschitz bound. -/
private theorem iter_diff (n : ℕ) {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    |(average^[n] gain) x - (average^[n] gain) y| ≤ (1 / 2 : ℝ) ^ n * |x - y| := by
  induction n generalizing x y with
  | zero => simpa using gain_diff hx hy
  | succ n ih =>
    let u := average^[n] gain
    let c := (1 / 2 : ℝ) ^ n
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have a : |u (short x) - u (short y)| ≤ c * (|x - y| / 2) := by
      simpa only [short_diff] using ih (short_mem hx) (short_mem hy)
    have b : |u (long x) - u (long y)| ≤ c * (|x - y| / 2) :=
      (ih (long_mem hx) (long_mem hy)).trans (mul_le_mul_of_nonneg_left (long_diff hx hy) hc)
    rw [Function.iterate_succ_apply', pow_succ]
    change |average u x - average u y| ≤ c * (1 / 2) * |x - y|
    rw [show average u x - average u y =
        ((u (short x) - u (short y)) + (u (long x) - u (long y))) / 2 by dsimp [average]; ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (u (short x) - u (short y)) (u (long x) - u (long y))]

private theorem iter_lower (n : ℕ) {x : ℝ} (hx : x ∈ interval) :
    Real.log 2 ≤ (average^[n] gain) x := by
  induction n generalizing x with
  | zero =>
    apply Real.log_le_log (by norm_num)
    linarith [hx.1]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [average]
    linarith [ih (short_mem hx), ih (long_mem hx)]

private theorem sum_step (l : List ℝ) (u : ℝ → ℝ) :
    ((l.map short ++ l.map long).map u).sum = 2 * (l.map (average u)).sum := by
  simp only [List.map_append, List.sum_append, List.map_map]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, average]
    linarith

/-- Evaluate the word list by iterating the averaging operator on its observable. -/
private theorem converges (states : ℕ → List ℝ) (start : states 0 = [0])
    (step : ∀ n, states (n + 1) = (states n).map short ++ (states n).map long) :
    ∃ γ : ℝ, 0 < γ ∧ Tendsto (fun n => ((states n).map gain).sum / (2 : ℝ) ^ n) atTop (𝓝 γ) := by
  have eval (n : ℕ) (u : ℝ → ℝ) :
      ((states n).map u).sum / (2 : ℝ) ^ n = (average^[n] u) 0 := by
    induction n generalizing u with
    | zero => simp [start]
    | succ n ih =>
      rw [step, sum_step, Function.iterate_succ_apply, ← ih, pow_succ]
      ring
  let v (n : ℕ) := (average^[n] gain) 0
  have hzero : (0 : ℝ) ∈ interval := by constructor <;> norm_num
  have cauchy : CauchySeq v := by
    apply cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num)
    intro n
    let u := average^[n] gain
    have h : |u 0 - u (long 0)| ≤ (1 / 2 : ℝ) ^ n * (1 / 8) := by
      simpa only [long, sub_zero, add_zero, zero_sub, abs_neg, show (2 : ℝ) / 16 = 1 / 8 by norm_num,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] using iter_diff n hzero (long_mem hzero)
    rw [Real.dist_eq]
    change |u 0 - (average^[n + 1] gain) 0| ≤ _
    rw [Function.iterate_succ_apply']
    change |u 0 - average u 0| ≤ _
    rw [show u 0 - average u 0 = (u 0 - u (long 0)) / 2 by
      simp [average, short]; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [show 0 ≤ (1 / 2 : ℝ) ^ n by positivity]
  obtain ⟨γ, hγ⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨γ, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le
    (ge_of_tendsto hγ (Eventually.of_forall fun n => iter_lower n hzero)), ?_⟩
  simpa only [eval, v] using hγ

end FairWordGain

theorem OMA.solution : OMA.R_OeisA120424_conjecture1_R3.H1 := by
  apply FairWordGain.converges
  · rfl
  · intro n
    rfl
