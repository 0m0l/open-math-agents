import OMAStatements.S_oeis_a073411

/-!
For a prime square the value is p - 1, while for distinct odd primes
the value at their product is p + q - 2. Ordinary Goldbach permits a
diagonal representation r + r. This reduction isolates exactly the
remaining condition on those diagonals after testing the offsets 1, 3, 5.
-/

namespace OMA.R_oeis_a073411_R1

open OMA.S_oeis_a073411

/-- The two ways a positive even integer can occur in the semiprime image. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → Even k →
    ((∃ x : ℕ, IsOddSemiprime x ∧ x - Nat.totient x - 1 = k) ↔
      (k + 1).Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a + b = k + 2)

/-- Only a prime midpoint without any of the three immediate witnesses remains. -/
def H2 : Prop := GoldbachConjecture → ∀ r : ℕ, r.Prime → 5 < r →
    ¬ (2*r-1).Prime → ¬ (2*r-3).Prime → ¬ (2*r-5).Prime →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a + b = 2*r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073411.main := by
  intro image exceptional gold k hk he
  apply (image k hk he).2
  by_cases hs : (k+1).Prime
  · exact Or.inl hs
  right
  obtain ⟨p, q, hp, hq, hsum⟩ := gold (k+2) (by omega) (he.add (by decide : Even 2))
  by_cases same : p = q
  · subst q
    have heq : 2*p = k+2 := by omega
    by_cases small : p ≤ 5
    · interval_cases p <;> norm_num at hp
      · exact False.elim (hs (by rw [show k+1 = 3 by omega]; decide))
      · exact False.elim (hs (by rw [show k+1 = 5 by omega]; decide))
      · exact ⟨3, 7, by decide, by decide, by decide, by omega⟩
    by_cases h3 : (2*p-3).Prime
    · exact ⟨3, 2*p-3, by decide, h3, by omega, by omega⟩
    by_cases h5 : (2*p-5).Prime
    · exact ⟨5, 2*p-5, by decide, h5, by omega, by omega⟩
    rw [← heq]
    exact exceptional gold p hp (by omega) (by rwa [show 2*p-1 = k+1 by omega]) h3 h5
  · exact ⟨p, q, hp, hq, same, hsum.symm⟩

/-- Necessity confirms that the residual prime-pair condition loses no information. -/
theorem necessary (image : H1) (h : type_of% @OMA.S_oeis_a073411.main) : H2 := by
  intro gold r hr hlarge h1 _ _
  have he : Even (2*r-2) := ⟨r-1, by omega⟩
  rcases (image _ (by omega) he).1 (h gold _ (by omega) he) with hs | ⟨a,b,ha,hb,hab,hs⟩
  · exact False.elim (h1 (by rwa [show 2*r-1 = (2*r-2)+1 by omega]))
  · exact ⟨a,b,ha,hb,hab,by omega⟩

end OMA.R_oeis_a073411_R1
