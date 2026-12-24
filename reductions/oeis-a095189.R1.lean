import OMAStatements.S_oeis_a095189

namespace OMA.R_oeis_a095189_R1

def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → Even n →
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → n ≠ 5 → n ≠ 7 →
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n

section Helpers

private theorem rpow_inv_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ (1 / (n : ℝ))) ^ n = (n : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg, one_div_mul_cancel hne, Real.rpow_one]

private theorem rpow_inv_gt_one {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) < (n : ℝ) ^ (1 / (n : ℝ)) := by
  apply Real.one_lt_rpow
  · exact_mod_cast (by omega : 1 < n)
  · positivity

private theorem rpow_inv_lt_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 / (n : ℝ)) < 2 := by
  have hpow : ((n : ℝ) ^ (1 / (n : ℝ))) ^ n < (2 : ℝ) ^ n := by
    rw [rpow_inv_pow_eq (by omega : 1 ≤ n)]
    have hnat : n < 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast hnat
  exact lt_of_pow_lt_pow_left₀ n (by norm_num) hpow

private theorem floor_rpow_inv {n : ℕ} (hn : 2 ≤ n) :
    Nat.floor ((n : ℝ) ^ (1 / (n : ℝ))) = 1 := by
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · exact_mod_cast (rpow_inv_gt_one hn).le
  · push_cast
    linarith [rpow_inv_lt_two hn]

private theorem fractionalPrefix_eq_of_nat_bounds {n k p : ℕ} (hn : 2 ≤ n)
    (hlo : (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n)
    (hhi : n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n) :
    OMA.S_oeis_a095189.fractionalPrefix ((n : ℝ) ^ (1 / (n : ℝ))) k = p := by
  unfold OMA.S_oeis_a095189.fractionalPrefix
  rw [floor_rpow_inv hn]
  push_cast
  have hsub_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ (1 / (n : ℝ)) - 1 := by
    linarith [rpow_inv_gt_one hn]
  rw [Nat.floor_eq_iff (by positivity)]
  have hx_pow : ((n : ℝ) ^ (1 / (n : ℝ)) * (10 : ℝ) ^ k) ^ n = (n : ℝ) * ((10 : ℝ) ^ k) ^ n := by
    rw [mul_pow, rpow_inv_pow_eq (by omega : 1 ≤ n)]
  have hloR : ((10 : ℝ) ^ k + (p : ℝ)) ^ n ≤ ((n : ℝ) ^ (1 / (n : ℝ)) * (10 : ℝ) ^ k) ^ n := by
    rw [hx_pow]
    exact_mod_cast hlo
  have hhiR : ((n : ℝ) ^ (1 / (n : ℝ)) * (10 : ℝ) ^ k) ^ n <
      ((10 : ℝ) ^ k + (p : ℝ) + 1) ^ n := by
    rw [hx_pow]
    exact_mod_cast hhi
  have h1 : (10 : ℝ) ^ k + (p : ℝ) ≤ (n : ℝ) ^ (1 / (n : ℝ)) * (10 : ℝ) ^ k :=
    le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (by positivity) hloR
  have h2 : (n : ℝ) ^ (1 / (n : ℝ)) * (10 : ℝ) ^ k < (10 : ℝ) ^ k + (p : ℝ) + 1 :=
    lt_of_pow_lt_pow_left₀ n (by positivity) hhiR
  constructor <;> linarith

private theorem case_n_2 :
    ∃ k : ℕ, 1 ≤ k ∧ (OMA.S_oeis_a095189.fractionalPrefix ((2 : ℝ) ^ (1 / (2 : ℝ))) k).Prime :=
  ⟨2, by omega, by
    have h := fractionalPrefix_eq_of_nat_bounds (n := 2) (k := 2) (p := 41) (by omega)
      (by norm_num) (by norm_num)
    push_cast at h
    rw [h]
    decide⟩

private theorem case_n_4 :
    ∃ k : ℕ, 1 ≤ k ∧ (OMA.S_oeis_a095189.fractionalPrefix ((4 : ℝ) ^ (1 / (4 : ℝ))) k).Prime :=
  ⟨2, by omega, by
    have h := fractionalPrefix_eq_of_nat_bounds (n := 4) (k := 2) (p := 41) (by omega)
      (by norm_num) (by norm_num)
    push_cast at h
    rw [h]
    decide⟩

private theorem case_n_5 :
    ∃ k : ℕ, 1 ≤ k ∧ (OMA.S_oeis_a095189.fractionalPrefix ((5 : ℝ) ^ (1 / (5 : ℝ))) k).Prime :=
  ⟨1, by omega, by
    have h := fractionalPrefix_eq_of_nat_bounds (n := 5) (k := 1) (p := 3) (by omega)
      (by norm_num) (by norm_num)
    push_cast at h
    rw [h]
    decide⟩

private theorem case_n_6 :
    ∃ k : ℕ, 1 ≤ k ∧ (OMA.S_oeis_a095189.fractionalPrefix ((6 : ℝ) ^ (1 / (6 : ℝ))) k).Prime :=
  ⟨1, by omega, by
    have h := fractionalPrefix_eq_of_nat_bounds (n := 6) (k := 1) (p := 3) (by omega)
      (by norm_num) (by norm_num)
    push_cast at h
    rw [h]
    decide⟩

private theorem case_n_7 :
    ∃ k : ℕ, 1 ≤ k ∧ (OMA.S_oeis_a095189.fractionalPrefix ((7 : ℝ) ^ (1 / (7 : ℝ))) k).Prime :=
  ⟨1, by omega, by
    have h := fractionalPrefix_eq_of_nat_bounds (n := 7) (k := 1) (p := 3) (by omega)
      (by norm_num) (by norm_num)
    push_cast at h
    rw [h]
    decide⟩

private theorem case_n_8 :
    ∃ k : ℕ, 1 ≤ k ∧ (OMA.S_oeis_a095189.fractionalPrefix ((8 : ℝ) ^ (1 / (8 : ℝ))) k).Prime :=
  ⟨1, by omega, by
    have h := fractionalPrefix_eq_of_nat_bounds (n := 8) (k := 1) (p := 2) (by omega)
      (by norm_num) (by norm_num)
    push_cast at h
    rw [h]
    decide⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095189.main := by
  intro h1 h2 n hn
  by_cases h2eq : n = 2
  · subst h2eq; exact case_n_2
  by_cases h4eq : n = 4
  · subst h4eq; exact case_n_4
  by_cases h5eq : n = 5
  · subst h5eq; exact case_n_5
  by_cases h6eq : n = 6
  · subst h6eq; exact case_n_6
  by_cases h7eq : n = 7
  · subst h7eq; exact case_n_7
  by_cases h8eq : n = 8
  · subst h8eq; exact case_n_8
  rcases Nat.even_or_odd n with hev | hodd
  · rcases hev with ⟨t, ht⟩
    have h10 : 10 ≤ n := by omega
    rcases h1 n h10 ⟨t, ht⟩ with ⟨k, p, hk, hp, hlo, hhi⟩
    exact ⟨k, hk, by rwa [fractionalPrefix_eq_of_nat_bounds (by omega) hlo hhi]⟩
  · have h3 : 3 ≤ n := by omega
    rcases h2 n h3 hodd h5eq h7eq with ⟨k, p, hk, hp, hlo, hhi⟩
    exact ⟨k, hk, by rwa [fractionalPrefix_eq_of_nat_bounds (by omega) hlo hhi]⟩

end OMA.R_oeis_a095189_R1
