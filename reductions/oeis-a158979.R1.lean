import OMAStatements.S_oeis_a158979

/-!
Reduction oeis-a158979.R1 (A158979: a(n) is the smallest number > n with n^4 + a(n)^4 prime).

Conjecture 1 (existence of a(n) for every n) is split at n = 40.  The finite part n ≤ 40 is
proved here, with the witnesses a(n) listed explicitly and primality checked by `norm_num`.
The residual H1 is the tail n > 40.

Conjecture 2 (a(n) - n = 1 infinitely often, i.e. n^4 + (n+1)^4 prime infinitely often) is
reduced to its even-n subsequence H2: it suffices to show that n^4 + (n+1)^4 is prime for
infinitely many even n.  main derives the full infinitude from H2 by mapping n -> 2*n.

Credit: @hafidh561
-/

namespace OMA.R_oeis_a158979_R1

/-- Conjecture 1 in the tail n > 40. -/
def H1 : Prop := ∀ n : ℕ, 40 < n → ∃ m : ℕ, n < m ∧ Nat.Prime (n ^ 4 + m ^ 4)

/-- Conjecture 2 restricted to even n: n^4 + (n+1)^4 is prime for infinitely many even n. -/
def H2 : Prop := Set.Infinite {n : ℕ | Nat.Prime ((2 * n) ^ 4 + (2 * n + 1) ^ 4)}

/-- Conjecture 1 for 1 ≤ n ≤ 40, with explicit witnesses. -/
lemma small (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 40) :
    ∃ m : ℕ, n < m ∧ Nat.Prime (n ^ 4 + m ^ 4) := by
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact ⟨16, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num⟩
  · exact ⟨22, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num⟩
  · exact ⟨24, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num⟩
  · exact ⟨38, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num⟩
  · exact ⟨27, by norm_num, by norm_num⟩
  · exact ⟨28, by norm_num, by norm_num⟩
  · exact ⟨33, by norm_num, by norm_num⟩
  · exact ⟨34, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num⟩
  · exact ⟨32, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num⟩
  · exact ⟨34, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num⟩
  · exact ⟨52, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num⟩
  · exact ⟨38, by norm_num, by norm_num⟩
  · exact ⟨39, by norm_num, by norm_num⟩
  · exact ⟨46, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a158979.main := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases h : n ≤ 40
    · exact small n hn h
    · exact h1 n (by omega)
  · have hinj : Set.InjOn (fun n : ℕ => 2 * n)
        {n : ℕ | Nat.Prime ((2 * n) ^ 4 + (2 * n + 1) ^ 4)} := by
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) hab
    apply Set.Infinite.mono _ (h2.image hinj)
    rintro x ⟨n, hn, rfl⟩
    exact hn

end OMA.R_oeis_a158979_R1
