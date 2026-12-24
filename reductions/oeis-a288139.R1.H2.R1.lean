import OMAReductions.R_oeis_a288139_R1
import Mathlib

/-!
# An omitted value forces arbitrarily long gaps in A288139

Suppose a positive integer m never occurs. When a term x has binary weight
wt(x+m) at most four, the next term must be at most m by the greedy rule.
Injectivity therefore allows only finitely many such x. This is H1.

For a finite interval of omitted values, take a common bound for those x.
Reflect the interval about a power of two large enough that its reflection
lies past the bound. The reflected interval must also be omitted, since the
paired values sum to that power of two. The next value is omitted as well:
its sum with the left endpoint is the power of two plus one. Iterating
produces missing intervals of every length. Thus a uniform bound on gaps
in the set of attained values (H2) would prove surjectivity.
-/

namespace OMA.R_oeis_a288139_R1_H2_R1

open OMA.S_oeis_a288139 OMA.R_oeis_a288139_R1

/-- The visited values compatible with a permanently omitted m are bounded. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ n : ℕ, 0 < n → a n ≠ m) →
    ∃ B : ℕ, ∀ n : ℕ, 0 < n → wt (a n + m) ≤ 4 → a n ≤ B

/-- The positive values attained by the sequence have bounded gaps. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ s : ℕ, 0 < s →
    ∃ n : ℕ, 0 < n ∧ s ≤ a n ∧ a n ≤ s + B

lemma wt_pow_eq_one (j : ℕ) : wt (2^j) = 1 := by
  induction j with
  | zero => norm_num [wt]
  | succ j ih => simpa [wt, pow_succ] using ih

lemma wt_pow_add_one_le (j : ℕ) : wt (2^j + 1) ≤ 4 := by
  cases j with
  | zero => norm_num [wt]
  | succ j =>
    have h := wt_pow_eq_one j
    have he : 2^(j+1) + 1 = 1 + 2 * 2^j := by ring
    rw [he, wt, Nat.digits_add 2 (by decide) 1 (2^j) (by decide) (Or.inl one_ne_zero)]
    change (1 : ℕ) + wt (2^j) ≤ 4
    omega

lemma interval_bound (h : H1) {s L : ℕ} (hs : 0 < s)
    (gap : ∀ d ≤ L, ∀ n : ℕ, 0 < n → a n ≠ s + d) :
    ∃ B : ℕ, ∀ d ≤ L, ∀ n : ℕ, 0 < n → wt (a n + (s+d)) ≤ 4 → a n ≤ B := by
  induction L with
  | zero =>
    obtain ⟨B, hB⟩ := h s hs (by simpa using gap 0 (by omega))
    refine ⟨B, ?_⟩
    intro d hd
    obtain rfl : d = 0 := by omega
    simpa using hB
  | succ L ih =>
    obtain ⟨B, hB⟩ := ih (fun d hd => gap d (by omega))
    obtain ⟨C, hC⟩ := h (s + (L+1)) (by omega) (gap (L+1) (by omega))
    refine ⟨max B C, ?_⟩
    intro d hd n hn hw
    by_cases hd' : d ≤ L
    · exact (hB d hd' n hn hw).trans (le_max_left _ _)
    · obtain rfl : d = L+1 := by omega
      exact (hC n hn hw).trans (le_max_right _ _)

lemma extend_gap (h : H1) {s L : ℕ} (hs : 0 < s)
    (gap : ∀ d ≤ L, ∀ n : ℕ, 0 < n → a n ≠ s + d) :
    ∃ t : ℕ, 0 < t ∧ ∀ d ≤ L+1, ∀ n : ℕ, 0 < n → a n ≠ t + d := by
  obtain ⟨B, hB⟩ := interval_bound h hs gap
  let j := B+s+L+1
  have hp : B+s+L < 2^j := by
    exact (Nat.lt_succ_self (B+s+L)).trans (Nat.lt_two_pow_self (n := j))
  let t := 2^j - (s+L)
  have ht : B < t := by dsimp [t]; omega
  refine ⟨t, by omega, ?_⟩
  intro d hd n hn he
  by_cases hd' : d ≤ L
  · have hsum : a n + (s + (L-d)) = 2^j := by dsimp [t] at he; omega
    have hw : wt (a n + (s + (L-d))) ≤ 4 := by rw [hsum]; exact wt_two_pow_le j
    have := hB (L-d) (by omega) n hn hw
    omega
  · have hsum : a n + (s+0) = 2^j + 1 := by dsimp [t] at he; omega
    have hw : wt (a n + (s+0)) ≤ 4 := by rw [hsum]; exact wt_pow_add_one_le j
    have := hB 0 (by omega) n hn hw
    omega

/-- One omitted value produces a missing interval of every prescribed length. -/
lemma gaps_of_missing (h : H1) {m : ℕ} (hm : 0 < m)
    (hmiss : ∀ n : ℕ, 0 < n → a n ≠ m) (L : ℕ) :
    ∃ s : ℕ, 0 < s ∧ ∀ d ≤ L, ∀ n : ℕ, 0 < n → a n ≠ s+d := by
  induction L with
  | zero =>
    refine ⟨m, hm, ?_⟩
    intro d hd
    obtain rfl : d = 0 := by omega
    simpa using hmiss
  | succ L ih =>
    obtain ⟨s, hs, gap⟩ := ih
    exact extend_gap h hs gap

theorem main : H1 → H2 → OMA.R_oeis_a288139_R1.H2 := by
  intro h ⟨B, syndetic⟩ m hm
  change 1 ≤ m at hm
  by_contra hmissing
  have miss : ∀ n : ℕ, 0 < n → a n ≠ m := by
    intro n hn he
    exact hmissing ⟨n, hn, he⟩
  obtain ⟨s, hs, gap⟩ := gaps_of_missing h hm miss B
  obtain ⟨n, hn, hlo, hhi⟩ := syndetic s hs
  exact gap (a n - s) (by omega) n hn (by omega)

end OMA.R_oeis_a288139_R1_H2_R1
