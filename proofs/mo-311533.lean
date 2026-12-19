import OMAStatements.S_mo_311533
import Mathlib

open Real Filter Topology in
theorem OMA.r311_lower (m : ℕ) :
    1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 2) + 1) <
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) := by
  have h := Stirling.log_stirlingSeq_sdiff_hasSum m
  have h0 := sum_le_hasSum ({0} : Finset ℕ) (fun k _ => by positivity) h
  simp only [Finset.sum_singleton] at h0
  refine lt_of_lt_of_le ?_ h0
  push_cast
  have hx : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  rw [show (1 : ℝ) / (2 * 1 + 1) * ((1 / (2 * ((m : ℝ) + 1) + 1)) ^ 2) ^ 1 =
      1 / (3 * (2 * ((m : ℝ) + 1) + 1) ^ 2) by field_simp; ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

open Real Filter Topology in
theorem OMA.r311_upper (m : ℕ) :
    Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) <
      1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 2)) := by
  have h := Stirling.log_stirlingSeq_sdiff_hasSum m
  set r : ℝ := ((1 : ℝ) / (2 * ↑(m + 1) + 1)) ^ 2 with hr
  have r0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_pow, one_pow, div_lt_one (by positivity)]
    push_cast
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hg : HasSum (fun j : ℕ => r * r ^ j / 3) (r * (1 - r)⁻¹ / 3) :=
    ((hasSum_geometric_of_lt_one r0.le hr1).mul_left r).div_const 3
  have hlt := hasSum_lt (f := fun k : ℕ => (1 : ℝ) / (2 * ↑(k + 1) + 1) * r ^ (k + 1))
    (g := fun j : ℕ => r * r ^ j / 3) (i := 1) (fun j => ?_) ?_ h hg
  · refine lt_of_lt_of_le hlt (le_of_eq ?_)
    rw [hr]
    have hx : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (1 : ℝ) - (1 / (2 * ((m : ℝ) + 1) + 1)) ^ 2 =
        (2 * (m : ℝ) + 2) * (2 * m + 4) / (2 * (m + 1) + 1) ^ 2 := by field_simp; ring
    push_cast
    rw [h1]
    field_simp
    ring
  · show 1 / (2 * ((j + 1 : ℕ) : ℝ) + 1) * r ^ (j + 1) ≤ r * r ^ j / 3
    rw [div_mul_eq_mul_div, one_mul, pow_succ', mul_comm r]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · show 1 / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * r ^ (1 + 1) < r * r ^ 1 / 3
    have : 0 < r ^ 2 := pow_pos r0 2
    norm_num
    nlinarith

open Real Filter Topology in
theorem OMA.r311_tendsto :
    Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq (m + 1))) atTop (𝓝 (Real.log (√π))) :=
  (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).log
    (by positivity)

open Real Filter Topology in
theorem OMA.r311_t1 (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun m : ℕ => 1 / (12 * ((m : ℝ) + 1) + a)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun m => by positivity) (fun m => ?_)
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

open Real Filter Topology in
theorem OMA.r311_bounds (m : ℕ) :
    Real.log (√π) + 1 / (12 * ((m : ℝ) + 1) + 1) < Real.log (Stirling.stirlingSeq (m + 1)) ∧
    Real.log (Stirling.stirlingSeq (m + 1)) < Real.log (√π) + 1 / (12 * ((m : ℝ) + 1) + 0) := by
  set L : ℕ → ℝ := fun m => Real.log (Stirling.stirlingSeq (m + 1)) with hL
  have hb : StrictAnti (fun m : ℕ => L m - 1 / (12 * ((m : ℝ) + 1) + 1)) := by
    apply strictAnti_nat_of_succ_lt
    intro k
    have := OMA.r311_lower k
    simp only [hL]
    push_cast
    rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
    linarith
  have ha : StrictMono (fun m : ℕ => L m - 1 / (12 * ((m : ℝ) + 1) + 0)) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have := OMA.r311_upper k
    simp only [hL, add_zero]
    push_cast
    rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
    linarith
  have tb : Tendsto (fun m : ℕ => L m - 1 / (12 * ((m : ℝ) + 1) + 1)) atTop (𝓝 (Real.log (√π))) := by
    have := OMA.r311_tendsto.sub (OMA.r311_t1 1 (by norm_num))
    simpa using this
  have ta : Tendsto (fun m : ℕ => L m - 1 / (12 * ((m : ℝ) + 1) + 0)) atTop (𝓝 (Real.log (√π))) := by
    have := OMA.r311_tendsto.sub (OMA.r311_t1 0 (le_refl 0))
    simpa using this
  have h1 := hb.antitone.le_of_tendsto tb (m + 1)
  have h2 := hb (Nat.lt_succ_self m)
  have h3 := ha.monotone.ge_of_tendsto ta (m + 1)
  have h4 := ha (Nat.lt_succ_self m)
  simp only at h1 h2 h3 h4
  constructor <;> linarith

open Real in
theorem OMA.r311_id (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * exp (-(n : ℝ) + c) =
      √π * exp c * (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hn0, Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.exp_add, Real.exp_neg,
    div_pow, Real.exp_one_pow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_311533.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hlo, hhi⟩ := OMA.r311_bounds m
  have hs := Stirling.stirlingSeq'_pos m
  have hD : 0 < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by positivity
  have hsq : 0 < √π := by positivity
  have key : ∀ c : ℝ, (Real.log (√π) + c < Real.log (Stirling.stirlingSeq (m + 1)) ↔
      √π * exp c * (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1)) < ((m + 1).factorial : ℝ)) := by
    intro c
    rw [← Real.log_exp c, ← Real.log_mul hsq.ne' (Real.exp_pos _).ne', Real.log_lt_log_iff (by positivity) hs,
      Stirling.stirlingSeq, lt_div_iff₀ hD, Real.log_exp]
  have key2 : ∀ c : ℝ, (Real.log (Stirling.stirlingSeq (m + 1)) < Real.log (√π) + c ↔
      ((m + 1).factorial : ℝ) < √π * exp c * (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1))) := by
    intro c
    rw [← Real.log_exp c, ← Real.log_mul hsq.ne' (Real.exp_pos _).ne', Real.log_lt_log_iff hs (by positivity),
      Stirling.stirlingSeq, div_lt_iff₀ hD, Real.log_exp]
  rw [OMA.r311_id _ hn, OMA.r311_id _ hn]
  constructor
  · have := (key _).1 hlo
    convert this using 4
    push_cast; ring
  · have := (key2 _).1 hhi
    convert this using 4
    push_cast; ring
