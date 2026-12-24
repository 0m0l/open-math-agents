import OMAStatements.S_oeis_a331807

-- Reduction oeis-a331807.R2 of A331807: a(n) is the smallest prime number p > n, not yet in the sequence, such that p is a palindrome when written in base n.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The greedy rule is removed entirely. Before base `n` only `n - 2` terms have been used, so if at
least `n - 1` primes in `(n, n^3)` are base-`n` palindromes, one of them is still free, the greedy
term is at most that prime, and it has at most three base-`n` digits. What remains is a static
count of palindromic primes with at most three digits, for any leading digit (weaker than the
leading-digit-one supply of R1). H1 is the finite range of small bases, H2 the counting statement.
-/

namespace OMA.R_oeis_a331807_R2

open OMA.S_oeis_a331807

/-- Small bases: at least `n - 1` primes in `(n, n^3)` are palindromes in base `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n < 24 →
    n - 1 ≤ ((Finset.range (n ^ 3)).filter fun p =>
      (Nat.digits n p).reverse = Nat.digits n p ∧ n < p ∧ p.Prime).card

/-- Large bases: at least `n - 1` primes in `(n, n^3)` are palindromes in base `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 24 ≤ n →
    n - 1 ≤ ((Finset.range (n ^ 3)).filter fun p =>
      (Nat.digits n p).reverse = Nat.digits n p ∧ n < p ∧ p.Prime).card

private theorem length_f (k : ℕ) : (f k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [f, ih]

private theorem step_le_of_candidate {n p : ℕ} {L : List ℕ} (hp : p.Prime) (hnp : n < p)
    (hnew : p ∉ L) (hpal : (Nat.digits n p).reverse = Nat.digits n p) :
    step n L ≤ p :=
  Nat.sInf_le (s := {p : ℕ | p.Prime ∧ n < p ∧ p ∉ L ∧
    (Nat.digits n p).reverse = Nat.digits n p}) ⟨hp, hnp, hnew, hpal⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331807.main := by
  intro h1 h2 n hn
  set S := (Finset.range (n ^ 3)).filter fun p =>
      (Nat.digits n p).reverse = Nat.digits n p ∧ n < p ∧ p.Prime with hS
  have hcard : n - 1 ≤ S.card := by
    by_cases hb : n < 24
    · exact h1 n hn hb
    · exact h2 n (by omega)
  have hfree : ∃ p ∈ S, p ∉ f (n - 2) := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hsub : S ⊆ (f (n - 2)).toFinset := fun p hp => List.mem_toFinset.mpr (hcon p hp)
    have h3 := (Finset.card_le_card hsub).trans (List.toFinset_card_le (f (n - 2)))
    rw [length_f] at h3
    omega
  obtain ⟨p, hpS, hpnew⟩ := hfree
  rw [hS, Finset.mem_filter, Finset.mem_range] at hpS
  obtain ⟨hlt, hpal, hnp, hpp⟩ := hpS
  have hle : a n ≤ p := step_le_of_candidate hpp hnp hpnew hpal
  rw [Nat.digits_length_le_iff (by omega)]
  omega

end OMA.R_oeis_a331807_R2
