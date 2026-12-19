import OMAStatements.S_mo_429976

open OMA.S_mo_429976
open Filter
open scoped Topology BigOperators

namespace OMA.P_mo_429976

noncomputable def a (x : ℝ) : ℝ := -1/4 - x^2 / (16 * (1-x))
noncomputable def b (n : ℕ) : ℝ := a (n : ℝ)⁻¹
noncomputable def r (n : ℕ) : ℝ := (2*(n : ℝ)+3)/(4*((n : ℝ)+1))
noncomputable def d (n : ℕ) : ℝ := (convergentPair b n).2
noncomputable def u (n : ℕ) : ℝ := (convergentPair b n).1
noncomputable def x (n : ℕ) : ℝ := u n / d n
noncomputable def h (n : ℕ) : ℝ := 1/(4*(2*(n : ℝ)+1))

lemma b0 : b 0 = -1/4 := by norm_num [b, a]
lemma b1 : b 1 = -1/4 := by norm_num [b, a]
lemma bform (n : ℕ) : b (n+2) = -1/4 - 1/(16*((n : ℝ)+2)*((n : ℝ)+1)) := by
  unfold b a
  push_cast
  have hp : 0 < (n : ℝ)+1 := by positivity
  have hq : 0 < (n : ℝ)+2 := by positivity
  have hz : 1 - ((n : ℝ)+2)⁻¹ ≠ 0 := by
    intro he
    field_simp at he
    linarith
  field_simp
  ring_nf
  field_simp [show (1 + (n : ℝ)) ≠ 0 by positivity]
  <;> ring

lemma bf (n : ℕ) : b (n+2) = (r (n+1)-1)*r n := by
  rw [bform]
  unfold r
  push_cast
  have hp : 0 < (n : ℝ)+1 := by positivity
  have hq : 0 < (n : ℝ)+2 := by positivity
  field_simp
  <;> ring

lemma dr (n : ℕ) : d (n+2) = d (n+1) + b (n+1)*d n := by
  rfl

lemma ur (n : ℕ) : u (n+2) = u (n+1) + b (n+1)*u n := by
  rfl

lemma ratio (n : ℕ) : d (n+2) = r n * d (n+1) := by
  induction n with
  | zero => norm_num [d, convergentPair, b1, r]
  | succ n ih =>
    rw [dr (n+1), bf n, ih]
    ring

lemma dpos (n : ℕ) : 0 < d n := by
  induction n with
  | zero => norm_num [d, convergentPair]
  | succ n ih =>
    cases n with
    | zero => norm_num [d, convergentPair]
    | succ n =>
      rw [ratio]
      exact mul_pos (by unfold r; positivity) ih

lemma xstep (n : ℕ) :
    d (n+2)*(x (n+2)-x (n+1)) =
      - b (n+1)*d n*(x (n+1)-x n) := by
  unfold x
  have h0 := (dpos n).ne'
  have h1 := (dpos (n+1)).ne'
  have h2 := (dpos (n+2)).ne'
  field_simp
  rw [dr n, ur n]
  ring

lemma diff (n : ℕ) : x (n+1)-x n = -h n := by
  induction n with
  | zero => norm_num [x, u, d, convergentPair, b0, h]
  | succ n ih =>
    cases n with
    | zero => norm_num [x, u, d, convergentPair, b0, b1, h]
    | succ n =>
      have he := xstep (n+1)
      rw [ih, bf n, ratio (n+1), ratio n] at he
      have hd := (dpos (n+1)).ne'
      have hr : r n ≠ 0 := (show 0 < r n by unfold r; positivity).ne'
      have hr' : r (n+1) ≠ 0 := (show 0 < r (n+1) by unfold r; positivity).ne'
      have hh : r (n+1) * (-h (n+2)) = -(r (n+1)-1) * (-h (n+1)) := by
        unfold r h
        push_cast
        have hn : 0 ≤ (n : ℝ) := by positivity
        field_simp
        <;> ring
      apply mul_left_cancel₀ (mul_ne_zero hr' (mul_ne_zero hr hd))
      linear_combination he - (r n * d (n+1)) * hh

lemma bound (n : ℕ) :
    (1/8 : ℝ) * (∑ i ∈ Finset.range n, (1 / ((i : ℝ)+1))) ≤ 1-x n := by
  induction n with
  | zero => norm_num [x, u, d, convergentPair]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hh := diff n
    have hi : (1/8 : ℝ) * (1 / ((n : ℝ)+1)) ≤ h n := by
      unfold h
      rw [show (1/8 : ℝ) * (1 / ((n : ℝ)+1)) = 1/(8*((n : ℝ)+1)) by
        have hn : (n : ℝ)+1 ≠ 0 := by positivity
        field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith

end OMA.P_mo_429976

open OMA.P_mo_429976

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429976.main) := by
  intro hm
  have hb : ∀ n, b n ≠ 0 := by
    intro n
    cases n with
    | zero => norm_num [b0]
    | succ n =>
      cases n with
      | zero => norm_num [b1]
      | succ n =>
        rw [bform]
        have hp : 0 < (1 : ℝ)/(16*((n : ℝ)+2)*((n : ℝ)+1)) := by positivity
        linarith
  have ha : AnalyticAt ℝ a 0 := by
    unfold a
    exact analyticAt_const.sub ((analyticAt_id.pow 2).div (analyticAt_const.mul
      (analyticAt_const.sub analyticAt_id)) (by norm_num))
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^3 * (b n + 1/4 + 1/(16 * (n : ℝ)^2))) atTop (𝓝 (-1/16)) := by
    have hz : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun n : ℕ => (-1 : ℝ)/(16*(1-(n : ℝ)⁻¹))) atTop (𝓝 (-1/16)) := by
      change Tendsto ((fun _ : ℕ => (-1 : ℝ)) / (fun n : ℕ => 16*(1-(n : ℝ)⁻¹))) atTop (𝓝 (-1/16))
      simpa using tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.sub hz))
        (by norm_num : (16 : ℝ)*(1-0) ≠ 0)
    apply hc.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have he : 1 - (n : ℝ)⁻¹ ≠ 0 := by
      intro hh
      field_simp at hh
      linarith
    unfold b a
    field_simp
    ring_nf
    field_simp [show -1 + (n:ℝ) ≠ 0 by linarith]
    <;> ring
  obtain ⟨L, hL⟩ := hm b hb (fun n => (dpos n).ne') ⟨a, ha, fun _ => rfl⟩ ⟨-1/16, ht⟩
  have hinf : Tendsto (fun n => 1-x n) atTop atTop :=
    tendsto_atTop_mono bound (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by norm_num))
  exact not_tendsto_nhds_of_tendsto_atTop hinf _ (tendsto_const_nhds.sub hL)
