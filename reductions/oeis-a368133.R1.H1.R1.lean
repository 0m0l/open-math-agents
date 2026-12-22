import OMAReductions.R_oeis_a368133_R1

-- Reduction oeis-a368133.R1.H1.R1 of step oeis-a368133.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a368133_R1_H1_R1
open OMA.S_oeis_a368133

/-- After a mixed debut there is an omission with a prime-power gcd across it. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, FollowsRule a → ∀ p i : ℕ, p.Prime → p ∣ a i →
    (∀ j < i, ¬ p ∣ a j) → a i ≠ p →
    ∃ n e : ℕ, p ∣ a (n+1) ∧ ¬ p ∣ a (n+2) ∧ Nat.gcd (a (n+1)) (a (n+3)) = p^e

/-- A prime-power gcd across an omission forces a singleton requirement. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, FollowsRule a → ∀ p n e : ℕ, p.Prime →
    p ∣ a (n+1) → ¬ p ∣ a (n+2) → Nat.gcd (a (n+1)) (a (n+3)) = p^e →
    divisorFor a n = p

theorem main : H1 → H2 → OMA.R_oeis_a368133_R1.H1 := by
  intro h1 h2 a ha p hp
  classical
  have he := Sycamore368133.all_primes_enter ha hp
  let i := Nat.find he
  by_cases h : a i = p
  · exact ⟨i,h⟩
  · obtain ⟨n,e,hl,hm,hg⟩ := h1 a ha p i hp (Nat.find_spec he)
      (fun j hj => Nat.find_min he hj) h
    exact (Sycamore368133.prime_term_iff_singleton ha hp).2 ⟨n,h2 a ha p n e hp hl hm hg⟩

end OMA.R_oeis_a368133_R1_H1_R1
