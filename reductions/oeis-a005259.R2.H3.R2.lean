import OMAReductions.R_oeis_a005259_R2

namespace OMA.R_oeis_a005259_R2_H3_R2

/-- Prime five and the listed primes at which the cubic seed splits completely. -/
def H1 : Prop :=
  ∀ p a : ℕ, p ∈ ([5,23,109,149,199,241,263,271,353,379,431,449,487,499,521,571,577,587,613,631,647,661,761,769,787,887] : List ℕ) →
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^(a+1)))

/-- The listed primes with one linear and one irreducible quadratic factor in the seed. -/
def H2 : Prop :=
  ∀ p a : ℕ, p ∈ ([7,19,29,31,41,53,59,73,83,97,101,103,107,113,127,131,137,139,151,157,163,167,191,193,197,223,229,239,251,257,269,277,293,311,331,337,347,367,373,389,401,409,419,433,439,443,457,479,509,541,569,593,599,607,643,683,701,709,719,727,751,809,811,827,829,859,877,907,929,937,953,967,971,977,991] : List ℕ) →
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^(a+1)))

/-- Additional degrees certified using auxiliary primes. -/
def H3 : Prop :=
  ∀ n : ℕ, n ∈ ([24,39,48,51,1383] : List ℕ) → Irreducible (OMA.S_oeis_a005259.aperyPoly n)

/-- The remaining degrees with at least two distinct prime factors. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ p r : ℕ, p.Prime → n ≠ p^(r+1)) →
    (∀ p a : ℕ, p ∈ ([5,23,109,149,199,241,263,271,353,379,431,449,487,499,521,571,577,587,613,631,647,661,761,769,787,887] : List ℕ) → n ≠ 3*p^(a+1)) →
    (∀ p a : ℕ, p ∈ ([7,19,29,31,41,53,59,73,83,97,101,103,107,113,127,131,137,139,151,157,163,167,191,193,197,223,229,239,251,257,269,277,293,311,331,337,347,367,373,389,401,409,419,433,439,443,457,479,509,541,569,593,599,607,643,683,701,709,719,727,751,809,811,827,829,859,877,907,929,937,953,967,971,977,991] : List ℕ) → n ≠ 3*p^(a+1)) →
    n ∉ ([24,39,48,51,1383] : List ℕ) → Irreducible (OMA.S_oeis_a005259.aperyPoly n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a005259_R2.H3 := by
  intro first second small rest n hn hnp
  by_contra no
  apply no
  apply rest n hn hnp
  · rintro p a hp rfl
    exact no (first p a hp)
  · rintro p a hp rfl
    exact no (second p a hp)
  · exact fun h => no (small n h)

end OMA.R_oeis_a005259_R2_H3_R2
