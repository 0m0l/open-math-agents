import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Reduction of the Collatz Conjecture via Stopping Times for 109 of 128 Mod-128 Residue Classes

Proves strong-induction lifting from finite stopping times (`collatzStep^[k] n < n`) and
discharges unconditionally 109 of the 128 residue classes modulo `128` (even, `1 mod 4`, `3 mod 16`,
`11 mod 32`, `23 mod 32`, and `7 mod 128`), splitting the remaining classes into
`{39, 71, 103} (mod 128) ∪ {15, 19} (mod 32)` and `{27, 31} (mod 32)`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R18

open CollatzConjecture

private lemma step_even {n : ℕ} (he : n % 2 = 0) : collatzStep n = n / 2 := by
  have hev : Even n := Nat.even_iff.mpr he
  simp [collatzStep, hev]

private lemma step_odd {n : ℕ} (ho : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  have hnev : ¬ Even n := by
    rw [Nat.even_iff]
    omega
  simp [collatzStep, hnev]

private lemma step_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ collatzStep n := by
  unfold collatzStep
  split_ifs with he
  · rw [Nat.even_iff] at he
    omega
  · omega

private lemma iter_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ collatzStep^[k] n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_pos hn)

private lemma drop_even {n : ℕ} (hn : 2 ≤ n) (he : n % 2 = 0) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_one, step_even he]
  omega

private lemma drop_mod4_eq1 {n : ℕ} (hn : 2 ≤ n) (h4 : n % 4 = 1) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  refine ⟨3, ?_⟩
  have s1 : collatzStep n = 3 * n + 1 := step_odd (by omega)
  have s2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := step_even (by omega)
  have s3 : collatzStep ((3 * n + 1) / 2) = (3 * n + 1) / 2 / 2 := step_even (by omega)
  have hiter : collatzStep^[3] n = (3 * n + 1) / 2 / 2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, s1, s2, s3]
  rw [hiter]
  omega

private lemma drop_mod16_eq3 {n : ℕ} (h16 : n % 16 = 3) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  refine ⟨6, ?_⟩
  set m := n / 16
  have hn_eq : n = 16 * m + 3 := by omega
  have s1 : collatzStep (16 * m + 3) = 48 * m + 10 := by rw [step_odd (by omega)]; omega
  have s2 : collatzStep (48 * m + 10) = 24 * m + 5 := by rw [step_even (by omega)]; omega
  have s3 : collatzStep (24 * m + 5) = 72 * m + 16 := by rw [step_odd (by omega)]; omega
  have s4 : collatzStep (72 * m + 16) = 36 * m + 8 := by rw [step_even (by omega)]; omega
  have s5 : collatzStep (36 * m + 8) = 18 * m + 4 := by rw [step_even (by omega)]; omega
  have s6 : collatzStep (18 * m + 4) = 9 * m + 2 := by rw [step_even (by omega)]; omega
  rw [hn_eq]
  have hiter : collatzStep^[6] (16 * m + 3) = 9 * m + 2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, s1, s2, s3, s4, s5, s6]
  rw [hiter]
  omega

private lemma drop_mod32_eq11 {n : ℕ} (h32 : n % 32 = 11) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  refine ⟨8, ?_⟩
  set m := n / 32
  have hn_eq : n = 32 * m + 11 := by omega
  have s1 : collatzStep (32 * m + 11) = 96 * m + 34 := by rw [step_odd (by omega)]; omega
  have s2 : collatzStep (96 * m + 34) = 48 * m + 17 := by rw [step_even (by omega)]; omega
  have s3 : collatzStep (48 * m + 17) = 144 * m + 52 := by rw [step_odd (by omega)]; omega
  have s4 : collatzStep (144 * m + 52) = 72 * m + 26 := by rw [step_even (by omega)]; omega
  have s5 : collatzStep (72 * m + 26) = 36 * m + 13 := by rw [step_even (by omega)]; omega
  have s6 : collatzStep (36 * m + 13) = 108 * m + 40 := by rw [step_odd (by omega)]; omega
  have s7 : collatzStep (108 * m + 40) = 54 * m + 20 := by rw [step_even (by omega)]; omega
  have s8 : collatzStep (54 * m + 20) = 27 * m + 10 := by rw [step_even (by omega)]; omega
  rw [hn_eq]
  have hiter : collatzStep^[8] (32 * m + 11) = 27 * m + 10 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      s1, s2, s3, s4, s5, s6, s7, s8]
  rw [hiter]
  omega

private lemma drop_mod32_eq23 {n : ℕ} (h32 : n % 32 = 23) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  refine ⟨8, ?_⟩
  set m := n / 32
  have hn_eq : n = 32 * m + 23 := by omega
  have s1 : collatzStep (32 * m + 23) = 96 * m + 70 := by rw [step_odd (by omega)]; omega
  have s2 : collatzStep (96 * m + 70) = 48 * m + 35 := by rw [step_even (by omega)]; omega
  have s3 : collatzStep (48 * m + 35) = 144 * m + 106 := by rw [step_odd (by omega)]; omega
  have s4 : collatzStep (144 * m + 106) = 72 * m + 53 := by rw [step_even (by omega)]; omega
  have s5 : collatzStep (72 * m + 53) = 216 * m + 160 := by rw [step_odd (by omega)]; omega
  have s6 : collatzStep (216 * m + 160) = 108 * m + 80 := by rw [step_even (by omega)]; omega
  have s7 : collatzStep (108 * m + 80) = 54 * m + 40 := by rw [step_even (by omega)]; omega
  have s8 : collatzStep (54 * m + 40) = 27 * m + 20 := by rw [step_even (by omega)]; omega
  rw [hn_eq]
  have hiter : collatzStep^[8] (32 * m + 23) = 27 * m + 20 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      s1, s2, s3, s4, s5, s6, s7, s8]
  rw [hiter]
  omega

private lemma drop_mod128_eq7 {n : ℕ} (h128 : n % 128 = 7) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  refine ⟨11, ?_⟩
  set m := n / 128
  have hn_eq : n = 128 * m + 7 := by omega
  have s1 : collatzStep (128 * m + 7) = 384 * m + 22 := by rw [step_odd (by omega)]; omega
  have s2 : collatzStep (384 * m + 22) = 192 * m + 11 := by rw [step_even (by omega)]; omega
  have s3 : collatzStep (192 * m + 11) = 576 * m + 34 := by rw [step_odd (by omega)]; omega
  have s4 : collatzStep (576 * m + 34) = 288 * m + 17 := by rw [step_even (by omega)]; omega
  have s5 : collatzStep (288 * m + 17) = 864 * m + 52 := by rw [step_odd (by omega)]; omega
  have s6 : collatzStep (864 * m + 52) = 432 * m + 26 := by rw [step_even (by omega)]; omega
  have s7 : collatzStep (432 * m + 26) = 216 * m + 13 := by rw [step_even (by omega)]; omega
  have s8 : collatzStep (216 * m + 13) = 648 * m + 40 := by rw [step_odd (by omega)]; omega
  have s9 : collatzStep (648 * m + 40) = 324 * m + 20 := by rw [step_even (by omega)]; omega
  have s10 : collatzStep (324 * m + 20) = 162 * m + 10 := by rw [step_even (by omega)]; omega
  have s11 : collatzStep (162 * m + 10) = 81 * m + 5 := by rw [step_even (by omega)]; omega
  rw [hn_eq]
  have hiter : collatzStep^[11] (128 * m + 7) = 81 * m + 5 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
  rw [hiter]
  omega

/-- Finite stopping time for `n % 128 ∈ {39, 71, 103}` or `n % 32 ∈ {15, 19}`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (n % 128 = 39 ∨ n % 128 = 71 ∨ n % 128 = 103 ∨ n % 32 = 15 ∨ n % 32 = 19) →
    ∃ k : ℕ, collatzStep^[k] n < n

/-- Finite stopping time for the remaining residue classes `n % 32 ∈ {27, 31}`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 32 = 27 ∨ n % 32 = 31) →
    ∃ k : ℕ, collatzStep^[k] n < n

theorem main : H1 → H2 → type_of% @CollatzConjecture.collatz_conjecture := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · exact ⟨0, by simpa using hn1⟩
    have hn2 : 2 ≤ n := by omega
    have hdrop : ∃ k : ℕ, collatzStep^[k] n < n := by
      by_cases he : n % 2 = 0
      · exact drop_even hn2 he
      by_cases h4 : n % 4 = 1
      · exact drop_mod4_eq1 hn2 h4
      by_cases h16 : n % 16 = 3
      · exact drop_mod16_eq3 h16
      by_cases h11 : n % 32 = 11
      · exact drop_mod32_eq11 h11
      by_cases h23 : n % 32 = 23
      · exact drop_mod32_eq23 h23
      by_cases h7 : n % 128 = 7
      · exact drop_mod128_eq7 h7
      by_cases hA : n % 128 = 39 ∨ n % 128 = 71 ∨ n % 128 = 103 ∨ n % 32 = 15 ∨ n % 32 = 19
      · exact h1 n hn2 hA
      · have hB : n % 32 = 27 ∨ n % 32 = 31 := by omega
        exact h2 n hn2 hB
    obtain ⟨k₁, hk₁⟩ := hdrop
    obtain ⟨k₂, hk₂⟩ := ih (collatzStep^[k₁] n) hk₁ (iter_pos k₁ (by omega))
    refine ⟨k₂ + k₁, ?_⟩
    rw [Function.iterate_add_apply]
    exact hk₂

end OMA.R_CollatzConjecture_collatz_conjecture_R18
