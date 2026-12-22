import FormalConjectures.ErdosProblems.«1135»

-- Reduction Erdos1135.erdos_1135.R5 of Erdos Problem 1135 (Collatz Conjecture)
-- Credit: @meat-daemon-404
-- Terras finite stopping-time reduction: even step and strong induction are proved directly, leaving odd mod-4 stopping times H1 (n = 1 mod 4) and H2 (n = 3 mod 4).

namespace OMA.R_Erdos1135_erdos_1135_R5

open CollatzConjecture

private lemma collatzStep_even_lt {n : ℕ} (hn : 1 < n) (he : Even n) :
    collatzStep n < n := by
  unfold collatzStep
  rw [if_pos he]
  exact Nat.div_lt_self (by omega) (by norm_num)

private lemma collatzStep_pos {x : ℕ} (hx : 0 < x) : 0 < collatzStep x := by
  unfold collatzStep
  split_ifs with he
  · obtain ⟨r, hr⟩ := he
    omega
  · omega

private lemma collatzStep_iter_pos : ∀ k x : ℕ, 0 < x → 0 < collatzStep^[k] x := by
  intro k
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ihk =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact collatzStep_pos (ihk x hx)

-- H1: Every odd integer n > 1 with n % 4 = 1 has a finite stopping time (drops below n in 3 steps).
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 4 = 1 → ∃ m : ℕ, collatzStep^[m] n < n

-- H2: Every odd integer n with n % 4 = 3 has a finite stopping time.
def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 3 → ∃ m : ℕ, collatzStep^[m] n < n

theorem main : H1 → H2 → type_of% @Erdos1135.erdos_1135 := by
  intro h1 h2 n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hne1 : n = 1
    · exact ⟨0, by simp [hne1]⟩
    have hgt1 : 1 < n := by omega
    have hdrop : ∃ m : ℕ, collatzStep^[m] n < n ∧ 0 < collatzStep^[m] n := by
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · refine ⟨1, ?_, collatzStep_iter_pos 1 n hn⟩
        simpa using collatzStep_even_lt hgt1 ⟨n / 2, by omega⟩
      · obtain ⟨m, hm'⟩ := h1 n hgt1 hm
        exact ⟨m, hm', collatzStep_iter_pos m n hn⟩
      · refine ⟨1, ?_, collatzStep_iter_pos 1 n hn⟩
        simpa using collatzStep_even_lt hgt1 ⟨n / 2, by omega⟩
      · obtain ⟨m, hm'⟩ := h2 n hm
        exact ⟨m, hm', collatzStep_iter_pos m n hn⟩
    obtain ⟨m1, hlt, hpos⟩ := hdrop
    obtain ⟨m2, hm2⟩ := ih (collatzStep^[m1] n) hlt hpos
    refine ⟨m2 + m1, ?_⟩
    rw [Function.iterate_add_apply, hm2]

end OMA.R_Erdos1135_erdos_1135_R5
