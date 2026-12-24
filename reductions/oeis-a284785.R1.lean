import OMAStatements.S_oeis_a284785

/-!
Any positive integers omitted from the sequence must all have the
same prime support. To separate two supports, use the terms 2^k*q
for a prime q belonging to exactly one support.
-/

namespace OMA.R_oeis_a284785_R1

open OMA.S_oeis_a284785

/-- Only the overlap with the last term matters for local greediness. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, IsLexLeast f → ∀ i u : ℕ, 0 < u →
    (∀ j, j ≤ i → f j ≠ u) →
    (∀ p : ℕ, p.Prime → p ∣ f i → (p ∣ u ↔ p ∣ f (i+1))) → f (i+1) ≤ u

/-- New prime introductions force every positive even value to occur. -/
def H2 : Prop :=
  (∀ f : ℕ → ℕ, IsLexLeast f → ∀ i u : ℕ, 0 < u →
    (∀ j, j ≤ i → f j ≠ u) →
    (∀ p : ℕ, p.Prime → p ∣ f i → (p ∣ u ↔ p ∣ f (i+1))) → f (i+1) ≤ u) →
  ∀ f : ℕ → ℕ, IsLexLeast f → ∀ x : ℕ, 0 < x → 2 ∣ x → x ∈ Set.range f

/-- At most one prime support can be missing. -/
def H3 : Prop :=
  (∀ f : ℕ → ℕ, IsLexLeast f → ∀ i u : ℕ, 0 < u →
    (∀ j, j ≤ i → f j ≠ u) →
    (∀ p : ℕ, p.Prime → p ∣ f i → (p ∣ u ↔ p ∣ f (i+1))) → f (i+1) ≤ u) →
  (∀ f : ℕ → ℕ, IsLexLeast f → ∀ x : ℕ, 0 < x → 2 ∣ x → x ∈ Set.range f) →
  ∀ f : ℕ → ℕ, IsLexLeast f → ∀ a b : ℕ, 0 < a → 0 < b →
    a ∉ Set.range f → b ∉ Set.range f → a.primeFactors = b.primeFactors

/-- Remaining case. If the sequence contains every positive number
outside one prime support, find arbitrarily high powers on that support. -/
def H4 : Prop :=
  ∀ f : ℕ → ℕ, IsLexLeast f → ∀ m : ℕ, Squarefree m → Odd m → 1 < m →
    (∀ x : ℕ, 0 < x → x.primeFactors ≠ m.primeFactors → x ∈ Set.range f) →
    ∀ B : ℕ, ∃ k : ℕ, B < k ∧ m^k ∈ Set.range f

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a284785.main := by
  intro greedy even unique last f hf m sm odd big finite
  obtain ⟨B,hB⟩ := (finite.image f).bddAbove
  have large : ∀ k : ℕ, B < k → m^k ∉ Set.range f := by
    rintro k hk ⟨i,hi⟩
    have mem : rad (f i) = m := by
      unfold rad
      rw [hi,Nat.primeFactors_pow _ (show k ≠ 0 by omega)]
      exact Nat.prod_primeFactors_of_squarefree sm
    have bound : f i ≤ B := hB ⟨i,mem,rfl⟩
    rw [hi] at bound
    exact (hk.trans (Nat.lt_pow_self big)).not_ge bound
  have rest : ∀ x : ℕ, 0 < x → x.primeFactors ≠ m.primeFactors → x ∈ Set.range f := by
    intro x hx diff
    by_contra miss
    apply diff
    have eq := unique greedy (even greedy) f hf x (m^(B+1)) hx
      (pow_pos (by omega) _) miss (large _ (by omega))
    rwa [Nat.primeFactors_pow _ (Nat.succ_ne_zero B)] at eq
  obtain ⟨k,hk,h⟩ := last f hf m sm odd big rest B
  exact large k hk h

end OMA.R_oeis_a284785_R1
