import OMAReductions.R_oeis_a300362_R1
import Mathlib

/-!
# Shrinking the prime-square cases of A300362

H1 handles 7p² for primes congruent to 1 modulo 4 by a rotation
using Fermat's two-square theorem. H2 is open. It omits the entire
9-family since a pair at p² scales to one at 9p², except when p = 3,
where two explicit witnesses suffice. The equivalence below shows
that the remaining conditions are necessary as well as sufficient.
-/

namespace OMA.R_oeis_a300362_R1_H2_R1
open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

/-- The split primes in the 7-family. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 1 → 1 < a (7*p^2)

/-- Drop the 9-family altogether and keep only primes 3 mod 4 at 7. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∉ ({0, 7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ) →
    n ∉ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ) →
    (Squarefree n ∨ ∃ p m : ℕ, p.Prime ∧ 2 < p ∧ n = p*p*m ∧
      (m ∈ ({7, 14, 19, 22, 26, 34, 41} : Finset ℕ) ∨
       m ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ)) ∧
      (m = 7 → p % 4 = 3)) → 1 < a n

/-- The only overlap of the 9-family with an exceptional square quotient. -/
theorem eighty_one : 1 < a 81 := by
  apply (Set.one_lt_ncard (finite_reps _)).mpr
  exact ⟨(81,0,0,0), ⟨by decide, ⟨9,rfl⟩, by decide, ⟨0,rfl⟩, ⟨0,rfl⟩⟩,
    (61,30,44,2), ⟨by decide, ⟨11,rfl⟩, by decide, ⟨4,rfl⟩, ⟨1,rfl⟩⟩, by decide⟩

theorem residual (seven_prime : H1) : OMA.R_oeis_a300362_R1.H2 ↔ H2 := by
  constructor
  · intro h n hn hb shape
    apply h n hn hb
    rcases shape with sq|⟨p,m,hp,gt,e,hm,_⟩
    · exact .inl sq
    refine .inr ⟨p,m,hp,gt,e,?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    tauto
  intro h n hn hb shape
  rcases shape with sq|⟨p,m,hp,gt,e,hm⟩
  · exact h n hn hb (.inl sq)
  by_cases nine : m = 9
  · subst m
    by_cases three : p = 3
    · rw [e,three]
      exact eighty_one
    have odd := hp.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at odd
    have lo : 5 ≤ p := by omega
    have bound : 25 ≤ p*p := by nlinarith
    have small : 1 < a (p*p) := by
      refine h _ ?_ ?_ (.inr ⟨p,1,hp,gt,by simp,.inr (by decide),by simp⟩)
      · by_cases five : p = 5
        · subst p; decide
        have : 49 ≤ p*p := by nlinarith [show 7 ≤ p by omega]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
    rw [e, show p*p*9 = 3*3*(p*p) by ring]
    exact small.trans_le (square_mono _ 3 (by decide))
  by_cases done : m = 7 ∧ p % 4 = 1
  · rw [e,done.1,show p*p*7 = 7*p^2 by ring]
    exact seven_prime p hp done.2
  refine h n hn hb (.inr ⟨p,m,hp,gt,e,?_,?_⟩)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    tauto
  · have odd := hp.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at odd
    omega

theorem main : H1 → H2 → OMA.R_oeis_a300362_R1.H2 :=
  fun h => (residual h).mpr

end OMA.R_oeis_a300362_R1_H2_R1
