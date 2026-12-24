-- Credit: @GusEllerm
import OMAReductions.R_aist_transcendence_sum_n_over_lucas_2n_R2

open Filter OMA.S_aist_transcendence_sum_n_over_lucas_2n
open scoped Topology

private lemma lucas_ge_pow_two : ∀ m : ℕ, 2 ^ m ≤ lucas (2 * m) ∧ 2 ^ m ≤ lucas (2 * m + 1)
  | 0 => by decide
  | m + 1 => by
    obtain ⟨h0, h1⟩ := lucas_ge_pow_two m
    have heven : lucas (2 * (m + 1)) = lucas (2 * m + 1) + lucas (2 * m) := rfl
    have hodd : lucas (2 * (m + 1) + 1) = lucas (2 * (m + 1)) + lucas (2 * m + 1) := rfl
    constructor <;> omega

private lemma succ_mul_two_pow_le : ∀ n : ℕ, (n + 1) * 2 ^ n ≤ 4 * 3 ^ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih := succ_mul_two_pow_le (n + 1)
    have h1 : (n + 3) * 2 ^ (n + 2) = 2 * ((n + 3) * 2 ^ (n + 1)) := by ring
    have h2 : 4 * 3 ^ (n + 2) = 3 * (4 * 3 ^ (n + 1)) := by ring
    have h3 : 2 * (n + 3) ≤ 3 * (n + 2) := by omega
    calc (n + 3) * 2 ^ (n + 2)
        = (2 * (n + 3)) * 2 ^ (n + 1) := by ring
      _ ≤ (3 * (n + 2)) * 2 ^ (n + 1) := Nat.mul_le_mul_right _ h3
      _ = 3 * ((n + 2) * 2 ^ (n + 1)) := by ring
      _ ≤ 3 * (4 * 3 ^ (n + 1)) := Nat.mul_le_mul_left 3 ih
      _ = 4 * 3 ^ (n + 2) := by ring

private lemma nat_mul_six_pow_le : ∀ n : ℕ, n * 6 ^ n ≤ 8 * 7 ^ n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | 6 => by decide
  | n + 7 => by
    have ih := nat_mul_six_pow_le (n + 6)
    have h3 : 6 * (n + 7) ≤ 7 * (n + 6) := by omega
    calc (n + 7) * 6 ^ (n + 7)
        = (6 * (n + 7)) * 6 ^ (n + 6) := by ring
      _ ≤ (7 * (n + 6)) * 6 ^ (n + 6) := Nat.mul_le_mul_right _ h3
      _ = 7 * ((n + 6) * 6 ^ (n + 6)) := by ring
      _ ≤ 7 * (8 * 7 ^ (n + 6)) := Nat.mul_le_mul_left 7 ih
      _ = 8 * 7 ^ (n + 7) := by ring

private lemma term_le_geom (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) / (lucas (2 * (n + 1)) : ℝ) ≤ 2 * (3 / 4 : ℝ) ^ n := by
  have hluc : (2 ^ (n + 1) : ℝ) ≤ (lucas (2 * (n + 1)) : ℝ) := by
    exact_mod_cast (lucas_ge_pow_two (n + 1)).1
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hbound : ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ 4 * (3 : ℝ) ^ n := by
    exact_mod_cast succ_mul_two_pow_le n
  calc ((n + 1 : ℕ) : ℝ) / (lucas (2 * (n + 1)) : ℝ)
      ≤ ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
        exact div_le_div_of_nonneg_left (by positivity) hpos_pow hluc
    _ ≤ 2 * (3 / 4 : ℝ) ^ n := by
        rw [div_le_iff₀ hpos_pow, div_pow]
        have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
        rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ n)]
        have hrew : ((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ n = (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
          rw [h4]; ring
        have hrew2 : 2 * (3 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) = (4 * (3 : ℝ) ^ n) * (2 : ℝ) ^ n := by
          rw [pow_succ]; ring
        rw [hrew, hrew2]
        exact mul_le_mul_of_nonneg_right hbound (by positivity)

theorem OMA.solution : OMA.R_aist_transcendence_sum_n_over_lucas_2n_R2.H1 := by
  dsimp only [OMA.R_aist_transcendence_sum_n_over_lucas_2n_R2.H1]
  set u : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) / (lucas (2 * (n + 1)) : ℝ)
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n => by positivity
  have hgeom : Summable (fun n : ℕ => 2 * (3 / 4 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have hu : Summable u := Summable.of_nonneg_of_le hu_nonneg term_le_geom hgeom
  refine ⟨hu, ?_⟩
  have htail_le : ∀ N : ℕ,
      (N : ℝ) * ((∑' n, u n) - ∑ n ∈ Finset.range N, u n) ≤ 64 * (7 / 8 : ℝ) ^ N := by
    intro N
    have hsplit : (∑' n, u n) - ∑ n ∈ Finset.range N, u n = ∑' k, u (k + N) := by
      have h := hu.sum_add_tsum_nat_add N
      linarith
    rw [hsplit]
    have hshift : Summable (fun k => u (k + N)) :=
      (summable_nat_add_iff N).mpr hu
    have hgeom_shift : Summable (fun k : ℕ => (2 * (3 / 4 : ℝ) ^ N) * (3 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htsum_le : ∑' k, u (k + N) ≤ ∑' k, (2 * (3 / 4 : ℝ) ^ N) * (3 / 4 : ℝ) ^ k := by
      refine hshift.tsum_le_tsum (fun k => ?_) hgeom_shift
      calc u (k + N)
          ≤ 2 * (3 / 4 : ℝ) ^ (k + N) := term_le_geom (k + N)
        _ = (2 * (3 / 4 : ℝ) ^ N) * (3 / 4 : ℝ) ^ k := by rw [pow_add]; ring
    have htsum_eq : ∑' k, (2 * (3 / 4 : ℝ) ^ N) * (3 / 4 : ℝ) ^ k = 8 * (3 / 4 : ℝ) ^ N := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have hN67 : (N : ℝ) * (6 : ℝ) ^ N ≤ 8 * (7 : ℝ) ^ N := by
      exact_mod_cast nat_mul_six_pow_le N
    have hN34 : (N : ℝ) * (3 / 4 : ℝ) ^ N ≤ 8 * (7 / 8 : ℝ) ^ N := by
      rw [show (3 / 4 : ℝ) = 6 / 8 by norm_num, div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hN67 (by positivity)
    calc (N : ℝ) * ∑' k, u (k + N)
        ≤ (N : ℝ) * (8 * (3 / 4 : ℝ) ^ N) := by
          exact mul_le_mul_of_nonneg_left (htsum_le.trans_eq htsum_eq) (by positivity)
      _ = 8 * ((N : ℝ) * (3 / 4 : ℝ) ^ N) := by ring
      _ ≤ 8 * (8 * (7 / 8 : ℝ) ^ N) := by linarith
      _ = 64 * (7 / 8 : ℝ) ^ N := by ring
  have hlim : Tendsto (fun N : ℕ => 64 * (7 / 8 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 / 8 : ℝ)) (by norm_num) (by norm_num)).const_mul 64
  refine squeeze_zero (fun N => ?_) htail_le hlim
  exact mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr (hu.sum_le_tsum _ (fun n _ => hu_nonneg n)))
