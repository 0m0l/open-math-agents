/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @darylmartis (upstream commit de053e07590a952fd2a81b69eab027cd7bc667cc).
Proof from @MattGaiser (PR #187271, commit f1e5c421f0bfb7ca519f5d400e25aac77d241942).
Source: https://github.com/MattGaiser/open-math-agents/blob/f1e5c421f0bfb7ca519f5d400e25aac77d241942/proofs/mo-511021.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_511021
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic
open Set Filter Finset
open scoped Topology
namespace I511021
noncomputable def M : ℕ → ℕ → ℝ
  | 0,n => (n : ℝ) + 1
  | r+1,n => M r n * ∑ p ∈ Finset.range (n+1), (M r p)⁻¹
noncomputable def a (r n : ℕ) : ℝ := (M r n)⁻¹
noncomputable def S (r N : ℕ) : ℝ := ∑ n ∈ Finset.range N, a r n
lemma M_zero (r : ℕ) : M r 0 = 1 := by
  induction r with
  | zero => simp [M]
  | succ r ih => simp [M,ih]
lemma M_pos (r n : ℕ) : 0 < M r n := by
  induction r generalizing n with
  | zero => simp [M]; positivity
  | succ r ih =>
    rw [M]
    apply mul_pos (ih n)
    apply Finset.sum_pos'
    · intro p hp
      exact (inv_pos.mpr (ih p)).le
    · exact ⟨0,by simp,inv_pos.mpr (ih 0)⟩
lemma a_pos (r n : ℕ) : 0 < a r n := inv_pos.mpr (M_pos r n)
lemma a_zero (r : ℕ) : a r 0 = 1 := by simp [a,M_zero]
lemma S_zero (r : ℕ) : S r 0 = 0 := by simp [S]
lemma S_one (r : ℕ) : S r 1 = 1 := by simp [S,a_zero]
lemma S_succ (r n : ℕ) : S r (n+1) = S r n + a r n := by simp [S,Finset.sum_range_succ]
lemma M_succ (r n : ℕ) : M (r+1) n = M r n * S r (n+1) := rfl
lemma S_ge_one (r : ℕ) {n : ℕ} (hn : 0 < n) : 1 ≤ S r n := by
  have h := Finset.single_le_sum (s := Finset.range n) (f := a r)
    (fun i hi => (a_pos r i).le) (show 0 ∈ Finset.range n by simpa using hn)
  simpa only [a_zero,S] using h
lemma S_pos (r : ℕ) {n : ℕ} (hn : 0 < n) : 0 < S r n := lt_of_lt_of_le zero_lt_one (S_ge_one r hn)
lemma S_two (r : ℕ) {n : ℕ} (hn : 0 < n) : 1 + a r n ≤ S r (n+1) := by
  have hsub : ({0,n} : Finset ℕ) ⊆ Finset.range (n+1) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · subst i; simp
    · have hi0 : i = n := Finset.mem_singleton.mp h
      subst i; simp
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi hnot => (a_pos r i).le)
  simpa [show (0 : ℕ) ≠ n by omega,a_zero,S] using h
lemma M_step (r : ℕ) {n : ℕ} (hn : 0 < n) : M r n + 1 ≤ M (r+1) n := by
  have h := mul_le_mul_of_nonneg_left (S_two r hn) (M_pos r n).le
  rw [M_succ]
  have he : M r n * (1 + a r n) = M r n + 1 := by
    dsimp [a]
    field_simp [(M_pos r n).ne']
  rwa [he] at h
lemma M_growth (r : ℕ) {n : ℕ} (hn : 0 < n) : (n : ℝ) + r + 1 ≤ M r n := by
  induction r with
  | zero => simp [M]
  | succ r ih =>
    have hs := M_step r hn
    push_cast
    linarith
noncomputable def q (r n : ℕ) : ℝ := a (r+1) (n+1)
lemma q_pos (r n : ℕ) : 0 < q r n := a_pos _ _
lemma q_le (r n : ℕ) : q r n ≤ 1 / ((n : ℝ) + 2) := by
  rw [q,a,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h := M_growth (r+1) (show 0 < n+1 by omega)
  push_cast at h
  have hr : (0 : ℝ) ≤ r := by positivity
  linarith
lemma q_le_half (r n : ℕ) : q r n ≤ 1 / 2 := by
  apply le_trans (q_le r n)
  apply one_div_le_one_div_of_le (by norm_num)
  have hn : (0 : ℝ) ≤ n := by positivity
  linarith
lemma q_depth_le (r n : ℕ) : q r n ≤ 1 / ((r : ℝ) + 1) := by
  rw [q,a,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h := M_growth (r+1) (show 0 < n+1 by omega)
  push_cast at h
  have hn : (0 : ℝ) ≤ n := by positivity
  linarith
lemma q_tendsto (n : ℕ) : Tendsto (fun r : ℕ => q r n) atTop (𝓝 0) := by
  have hN : Tendsto (fun r : ℕ => ((r+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hi : Tendsto (fun r : ℕ => 1 / ((r : ℝ)+1)) atTop (𝓝 0) := by
    convert! tendsto_inv_atTop_zero.comp hN using 1
    funext r
    simp [one_div,Nat.cast_add,Nat.cast_one]
  exact squeeze_zero (fun r => (q_pos r n).le) (fun r => q_depth_le r n) hi
noncomputable def E (x : ℝ) : ℝ := -Real.log (1-x)-x
lemma E_zero : E 0 = 0 := by simp [E]
lemma E_bounds {x : ℝ} (_hx : 0 ≤ x) (hx1 : x ≤ 1/2) : 0 ≤ E x ∧ E x ≤ 2*x^2 := by
  have hp : 0 < 1-x := by linarith
  have hl := Real.log_le_sub_one_of_pos hp
  have h0 : 0 ≤ E x := by dsimp [E]; linarith
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hu
  have hrewrite : (1-x)⁻¹ - 1 = x / (1-x) := by field_simp [hp.ne']; ring
  rw [hrewrite] at hu
  have hh := (le_div_iff₀ hp).mp hu
  have heprod : E x * (1-x) ≤ x^2 := by dsimp [E]; nlinarith
  refine ⟨h0,?_⟩
  nlinarith [mul_nonneg h0 (show 0 ≤ (1-x)-1/2 by linarith)]
lemma E_cont : ContinuousAt E 0 := by
  unfold E
  exact (((continuousAt_const.sub continuousAt_id).log (by norm_num)).neg).sub continuousAt_id
lemma E_q_bound (r n : ℕ) : ‖E (q r n)‖ ≤ 2 / ((n : ℝ)+2)^2 := by
  obtain ⟨h0,h1⟩ := E_bounds (q_pos r n).le (q_le_half r n)
  rw [Real.norm_eq_abs,abs_of_nonneg h0]
  have hq0 : 0 ≤ q r n := (q_pos r n).le
  calc
    E (q r n) ≤ 2 * (q r n)^2 := h1
    _ ≤ 2 * (1 / ((n : ℝ)+2))^2 := by gcongr; exact q_le r n
    _ = 2 / ((n : ℝ)+2)^2 := by field_simp [show (n : ℝ)+2 ≠ 0 by positivity]

lemma q_mul_S (r n : ℕ) : q r n * S r (n+2) = a r (n+1) := by
  have hm : M r (n+1) ≠ 0 := (M_pos _ _).ne'
  have hs : S r (n+2) ≠ 0 := (S_pos r (by omega : 0 < n+2)).ne'
  simp only [q,a,M_succ]
  field_simp [hm,hs]
lemma link (r n : ℕ) : (1-q r n) * S r (n+2) = S r (n+1) := by
  have hs := S_succ r (n+1)
  have hq := q_mul_S r n
  nlinarith
lemma telescope (r N : ℕ) :
    S (r+1) (N+1) - Real.log (S r (N+1)) =
      1 - ∑ n ∈ Finset.range N, E (q r n) := by
  induction N with
  | zero => simp [S_one]
  | succ N ih =>
    have hs : 0 < S r (N+2) := S_pos r (by omega)
    have hq : 0 < 1-q r N := by linarith [q_le_half r N]
    have hl := congrArg Real.log (link r N)
    rw [Real.log_mul hq.ne' hs.ne'] at hl
    rw [show N+1+1 = N+2 by omega, S_succ (r+1) (N+1), Finset.sum_range_succ]
    change S (r+1) (N+1) + q r N - Real.log (S r (N+2)) =
      1 - ((∑ n ∈ Finset.range N, E (q r n)) + E (q r N))
    simp only [E]
    simp only [E] at ih
    linarith
lemma summable_bound : Summable (fun n : ℕ => 2 / ((n : ℝ)+2)^2) := by
  have hb : Summable (fun n : ℕ => 1 / (n : ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have hs : Summable (fun n : ℕ => 1 / ((n+2 : ℕ) : ℝ)^2) := (summable_nat_add_iff 2).mpr hb
  convert! hs.mul_left 2 using 1
  funext n
  push_cast
  ring
lemma summable_error (r : ℕ) : Summable (fun n : ℕ => E (q r n)) :=
  Summable.of_norm_bounded summable_bound (E_q_bound r)
noncomputable def D (r : ℕ) : ℝ := 1 - ∑' n : ℕ, E (q r n)
lemma tendsto_D : Tendsto D atTop (𝓝 1) := by
  have he (n : ℕ) : Tendsto (fun r : ℕ => E (q r n)) atTop (𝓝 (0 : ℝ)) := by
    convert! E_cont.tendsto.comp (q_tendsto n) using 1
    simp [E_zero]
  have ht := tendsto_tsum_of_dominated_convergence summable_bound he
    (Eventually.of_forall (fun r n => E_q_bound r n))
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  convert! hc.sub ht using 1
  simp
lemma tendsto_error (r : ℕ) :
    Tendsto (fun N : ℕ => S (r+1) N - Real.log (S r N)) atTop (𝓝 (D r)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht : Tendsto (fun N : ℕ => 1 - ∑ n ∈ Finset.range N, E (q r n)) atTop (𝓝 (D r)) :=
    tendsto_const_nhds.sub (summable_error r).hasSum.tendsto_sum_nat
  apply ht.congr'
  exact Eventually.of_forall (fun N => (telescope r N).symm)


lemma grow_from_difference {f g : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop atTop) (hd : Tendsto (fun N => f N-g N) atTop (𝓝 c)) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [(tendsto_order.mp hd).1 (c-1) (by linarith),
    (tendsto_atTop.mp hg) (B-c+1)] with N hdN hgN
  linarith
lemma log_compare {f g : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop atTop) (hd : Tendsto (fun N => f N-g N) atTop (𝓝 c)) :
    Tendsto (fun N => Real.log (f N)-Real.log (g N)) atTop (𝓝 0) := by
  have hf := grow_from_difference hg hd
  have haux : Tendsto (fun N => 1+(f N-g N)/g N) atTop (𝓝 (1 : ℝ)) := by
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    convert! hc.add (hd.div_atTop hg) using 1
    simp
  have hr : Tendsto (fun N => f N/g N) atTop (𝓝 (1 : ℝ)) := by
    apply haux.congr'
    filter_upwards [(tendsto_atTop.mp hg) 1] with N hN
    have hn : g N ≠ 0 := by linarith
    field_simp [hn]
    ring
  have hl : Tendsto (fun N => Real.log (f N/g N)) atTop (𝓝 (0 : ℝ)) := by
    convert! (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hr using 1
    simp
  apply hl.congr'
  filter_upwards [(tendsto_atTop.mp hf) 1,(tendsto_atTop.mp hg) 1] with N hfN hgN
  exact Real.log_div (by linarith : f N ≠ 0) (by linarith : g N ≠ 0)
noncomputable def L : ℕ → ℝ → ℝ
  | 0,x => x
  | r+1,x => Real.log (L r x)
lemma L_tendsto (r : ℕ) : Tendsto (fun N : ℕ => L r (N : ℝ)) atTop atTop := by
  induction r with
  | zero => exact tendsto_natCast_atTop_atTop
  | succ r ih =>
    convert! Real.tendsto_log_atTop.comp ih using 1
lemma S_base (N : ℕ) : S 0 N = (harmonic N : ℝ) := by
  simp only [S,a,M,harmonic]
  push_cast
  rfl
noncomputable def C : ℕ → ℝ
  | 0 => Real.eulerMascheroniConstant
  | r+1 => D r
lemma tendsto_fixed (r : ℕ) :
    Tendsto (fun N : ℕ => S r N - L (r+1) (N : ℝ)) atTop (𝓝 (C r)) := by
  induction r with
  | zero =>
    convert! Real.tendsto_harmonic_sub_log using 1
    simp [S_base, L]
  | succ r ih =>
    have hlog := log_compare (L_tendsto (r+1)) ih
    convert! (tendsto_error r).add hlog using 1
    · funext N
      simp only [L]
      ring
    · simp [C]
lemma tendsto_depth : Tendsto C atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  convert! tendsto_D using 1
lemma whole : ∃ C : ℕ → ℝ,
    (∀ r : ℕ, 0 < r → Tendsto (fun N : ℕ => S r N - L (r+1) N) atTop (𝓝 (C r))) ∧
    Tendsto C atTop (𝓝 1) := by
  exact ⟨C,fun r _ => tendsto_fixed r,tendsto_depth⟩

end I511021

theorem OMA.solution : type_of% @OMA.S_mo_511021.main := by
  have hm (r n : ℕ) : I511021.M r n = OMA.S_mo_511021.M r n := by
    induction r generalizing n with
    | zero => rfl
    | succ r ih => simp only [I511021.M, OMA.S_mo_511021.M, ih]
  have hs (r N : ℕ) : I511021.S r N = OMA.S_mo_511021.partialSum r N := by
    simp only [I511021.S, I511021.a, OMA.S_mo_511021.partialSum, hm]
  have hl (r : ℕ) (x : ℝ) : I511021.L r x = OMA.S_mo_511021.iterLog r x := by
    induction r with
    | zero => rfl
    | succ r ih => simp only [I511021.L, OMA.S_mo_511021.iterLog, ih]
  simpa only [hs, hl] using I511021.whole
