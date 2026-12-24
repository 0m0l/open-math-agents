import OMAStatements.S_opg_strange_series

namespace OMA.R_opg_strange_series_R2

open OMA.S_opg_strange_series

private lemma f_even {n : ℕ} (_hn : 2 ≤ n) (he : n % 2 = 0) : f n = n / 2 := by
  have h1 : n ≠ 1 := by omega
  have h2 : n % 2 ≠ 1 := by omega
  simp [f, h1, h2]

private lemma f_odd {n : ℕ} (hn : 2 ≤ n) (ho : n % 2 = 1) : f n = 3 * n + 1 := by
  have h1 : n ≠ 1 := by omega
  simp [f, h1, ho]

private lemma drop_even {n : ℕ} (hn : 2 ≤ n) (he : n % 2 = 0) :
    ∃ k : ℕ, f^[k] n < n := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_one, f_even hn he]
  omega

private lemma drop_mod4_eq1 {n : ℕ} (hn : 2 ≤ n) (h4 : n % 4 = 1) :
    ∃ k : ℕ, f^[k] n < n := by
  refine ⟨3, ?_⟩
  have h1 : f n = 3 * n + 1 := f_odd hn (by omega)
  have h2 : f (3 * n + 1) = (3 * n + 1) / 2 := f_even (by omega) (by omega)
  have h3 : f ((3 * n + 1) / 2) = (3 * n + 1) / 2 / 2 := f_even (by omega) (by omega)
  have hiter : f^[3] n = (3 * n + 1) / 2 / 2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, h1, h2, h3]
  rw [hiter]
  omega

private lemma drop_mod16_eq3 {n : ℕ} (hn : 2 ≤ n) (h16 : n % 16 = 3) :
    ∃ k : ℕ, f^[k] n < n := by
  refine ⟨6, ?_⟩
  set m := n / 16 with hm_def
  have hn_eq : n = 16 * m + 3 := by omega
  have s1 : f (16 * m + 3) = 48 * m + 10 := by
    rw [f_odd (by omega) (by omega)]; omega
  have s2 : f (48 * m + 10) = 24 * m + 5 := by
    rw [f_even (by omega) (by omega)]; omega
  have s3 : f (24 * m + 5) = 72 * m + 16 := by
    rw [f_odd (by omega) (by omega)]; omega
  have s4 : f (72 * m + 16) = 36 * m + 8 := by
    rw [f_even (by omega) (by omega)]; omega
  have s5 : f (36 * m + 8) = 18 * m + 4 := by
    rw [f_even (by omega) (by omega)]; omega
  have s6 : f (18 * m + 4) = 9 * m + 2 := by
    rw [f_even (by omega) (by omega)]; omega
  rw [hn_eq]
  have hiter : f^[6] (16 * m + 3) = 9 * m + 2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, s1, s2, s3, s4, s5, s6]
  rw [hiter]
  omega

private lemma drop_mod32_eq11 {n : ℕ} (hn : 2 ≤ n) (h32 : n % 32 = 11) :
    ∃ k : ℕ, f^[k] n < n := by
  refine ⟨8, ?_⟩
  set m := n / 32 with hm_def
  have hn_eq : n = 32 * m + 11 := by omega
  have s1 : f (32 * m + 11) = 96 * m + 34 := by
    rw [f_odd (by omega) (by omega)]; omega
  have s2 : f (96 * m + 34) = 48 * m + 17 := by
    rw [f_even (by omega) (by omega)]; omega
  have s3 : f (48 * m + 17) = 144 * m + 52 := by
    rw [f_odd (by omega) (by omega)]; omega
  have s4 : f (144 * m + 52) = 72 * m + 26 := by
    rw [f_even (by omega) (by omega)]; omega
  have s5 : f (72 * m + 26) = 36 * m + 13 := by
    rw [f_even (by omega) (by omega)]; omega
  have s6 : f (36 * m + 13) = 108 * m + 40 := by
    rw [f_odd (by omega) (by omega)]; omega
  have s7 : f (108 * m + 40) = 54 * m + 20 := by
    rw [f_even (by omega) (by omega)]; omega
  have s8 : f (54 * m + 20) = 27 * m + 10 := by
    rw [f_even (by omega) (by omega)]; omega
  rw [hn_eq]
  have hiter : f^[8] (32 * m + 11) = 27 * m + 10 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      s1, s2, s3, s4, s5, s6, s7, s8]
  rw [hiter]
  omega

private lemma drop_mod32_eq23 {n : ℕ} (hn : 2 ≤ n) (h32 : n % 32 = 23) :
    ∃ k : ℕ, f^[k] n < n := by
  refine ⟨8, ?_⟩
  set m := n / 32 with hm_def
  have hn_eq : n = 32 * m + 23 := by omega
  have s1 : f (32 * m + 23) = 96 * m + 70 := by
    rw [f_odd (by omega) (by omega)]; omega
  have s2 : f (96 * m + 70) = 48 * m + 35 := by
    rw [f_even (by omega) (by omega)]; omega
  have s3 : f (48 * m + 35) = 144 * m + 106 := by
    rw [f_odd (by omega) (by omega)]; omega
  have s4 : f (144 * m + 106) = 72 * m + 53 := by
    rw [f_even (by omega) (by omega)]; omega
  have s5 : f (72 * m + 53) = 216 * m + 160 := by
    rw [f_odd (by omega) (by omega)]; omega
  have s6 : f (216 * m + 160) = 108 * m + 80 := by
    rw [f_even (by omega) (by omega)]; omega
  have s7 : f (108 * m + 80) = 54 * m + 40 := by
    rw [f_even (by omega) (by omega)]; omega
  have s8 : f (54 * m + 40) = 27 * m + 20 := by
    rw [f_even (by omega) (by omega)]; omega
  rw [hn_eq]
  have hiter : f^[8] (32 * m + 23) = 27 * m + 20 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      s1, s2, s3, s4, s5, s6, s7, s8]
  rw [hiter]
  omega

private lemma f_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ f n := by
  unfold f
  split_ifs <;> omega

private lemma f_iter_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ f^[k] n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (f_pos hn)

/-- Finite stopping time for the residue classes `7, 15, 19 (mod 32)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 19) →
    ∃ k : ℕ, f^[k] n < n

/-- Finite stopping time for the residue classes `27, 31 (mod 32)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 32 = 27 ∨ n % 32 = 31) →
    ∃ k : ℕ, f^[k] n < n

theorem main : H1 → H2 → type_of% @OMA.S_opg_strange_series.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · exact ⟨0, by simpa using hn1⟩
    have hn2 : 2 ≤ n := by omega
    have hdrop : ∃ k : ℕ, f^[k] n < n := by
      by_cases he : n % 2 = 0
      · exact drop_even hn2 he
      by_cases h4 : n % 4 = 1
      · exact drop_mod4_eq1 hn2 h4
      by_cases h16 : n % 16 = 3
      · exact drop_mod16_eq3 hn2 h16
      by_cases h11 : n % 32 = 11
      · exact drop_mod32_eq11 hn2 h11
      by_cases h23 : n % 32 = 23
      · exact drop_mod32_eq23 hn2 h23
      by_cases hA : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 19
      · exact h1 n hn2 hA
      · have hB : n % 32 = 27 ∨ n % 32 = 31 := by omega
        exact h2 n hn2 hB
    obtain ⟨k₁, hk₁⟩ := hdrop
    obtain ⟨k₂, hk₂⟩ := ih (f^[k₁] n) hk₁ (f_iter_pos k₁ hn)
    refine ⟨k₂ + k₁, ?_⟩
    rw [Function.iterate_add_apply]
    exact hk₂

end OMA.R_opg_strange_series_R2
