import OMAStatements.S_mo_326517
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Filter OMA.S_mo_326517
open scoped Topology

private lemma extend_time {A : ℝ → ℝ} {a : ℝ} (hm : Monotone A)
    (h : Tendsto (fun n : ℕ => A ((n^2 : ℕ) : ℝ) / ((n^2 : ℕ) : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun t => A t / t) atTop (𝓝 a) := by
  have hn : Tendsto (fun n : ℕ => A n / n) atTop (𝓝 a) := by
    refine tendsto_div_of_monotone_of_exists_subseq_tendsto_div (fun n => A n) a
      (fun i j hij => hm (Nat.cast_le.mpr hij)) ?_
    intro r hr
    refine ⟨fun n => n^2, ?_, tendsto_pow_atTop (by decide), h⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (3 / (r-1))), eventually_ge_atTop 1] with n hx hy
    have hc : (1 : ℝ) ≤ n := by exact_mod_cast hy
    have hd := (div_le_iff₀ (sub_pos.mpr hr)).mp hx
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)]
  have lo : Tendsto (fun t : ℝ => A ⌊t⌋₊ / t) atTop (𝓝 a) := by
    have hu := (hn.comp (tendsto_nat_floor_atTop (α := ℝ))).mul
      (tendsto_nat_floor_div_atTop (R := ℝ))
    rw [mul_one] at hu
    apply hu.congr'
    filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually
      (eventually_gt_atTop 0)] with t ht
    change A ⌊t⌋₊ / (⌊t⌋₊ : ℝ) * ((⌊t⌋₊ : ℝ) / t) = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by exact_mod_cast ht.ne')]
  have up : Tendsto (fun t : ℝ => A ⌈t⌉₊ / t) atTop (𝓝 a) := by
    have hu := (hn.comp (tendsto_nat_ceil_atTop (α := ℝ))).mul
      (tendsto_nat_ceil_div_atTop (R := ℝ))
    rw [mul_one] at hu
    apply hu.congr'
    filter_upwards [(tendsto_nat_ceil_atTop (α := ℝ)).eventually
      (eventually_gt_atTop 0)] with t ht
    change A ⌈t⌉₊ / (⌈t⌉₊ : ℝ) * ((⌈t⌉₊ : ℝ) / t) = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by exact_mod_cast ht.ne')]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact div_le_div_of_nonneg_right (hm (Nat.floor_le ht)) ht
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact div_le_div_of_nonneg_right (hm (Nat.le_ceil t)) ht

private lemma limit_current {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ℝ → Ω → ℝ} {a : ℝ} (h : Current P A a) :
    ∀ᵐ ω ∂P, Tendsto (fun t => A t ω / t) atTop (𝓝 a) := by
  have tail := fun k : ℕ => ae_eventually_notMem
    (h.2 (1 / ((k : ℝ)+1)) (by positivity))
  filter_upwards [h.1,ae_all_iff.mpr tail] with ω hm hw
  apply extend_time hm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hw k] with n hn
  rw [Real.dist_eq]
  exact lt_trans (lt_of_not_ge hn) hk

theorem OMA.solution : type_of% @OMA.S_mo_326517.main := by
  intro Ω _ P _ X A B a b ha hb he
  filter_upwards [limit_current ha,limit_current hb,he] with ω h₁ h₂ hw
  apply (h₁.sub h₂).congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [hw t ht,sub_div]
