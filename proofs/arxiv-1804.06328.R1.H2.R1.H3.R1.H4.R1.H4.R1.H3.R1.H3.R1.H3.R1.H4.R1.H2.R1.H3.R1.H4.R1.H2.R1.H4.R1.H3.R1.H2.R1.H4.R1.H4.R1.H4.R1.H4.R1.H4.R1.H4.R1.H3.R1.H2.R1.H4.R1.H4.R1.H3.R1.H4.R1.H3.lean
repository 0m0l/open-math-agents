import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-!
# A reciprocity test for the inverse powers

Two distinct primes congruent to three modulo four cannot both have
odd multiplicative order modulo one another.
-/
namespace InversePowers
private lemma lift (p q : ℕ) [Fact p.Prime] (h : legendreSym p q = -1) :
    p∣q^(p/2)+1 := by
  have a := legendreSym.eq_pow p q
  rw [h,Int.cast_neg,Int.cast_one,Int.cast_natCast] at a
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,← a,neg_add_cancel]

theorem solve : ∀ p q : ℕ, p.Prime → q.Prime → p≠q → p%4=3 → q%4=3 →
    p∣q^(p/2)+1 ∨ q∣p^(q/2)+1 := by
  intro p q hp hq ne a b
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have nz : ((q:ℤ):ZMod p)≠0 := by
    rw [Int.cast_natCast,Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  rcases legendreSym.eq_one_or_neg_one p nz with h|h
  · exact Or.inr (lift q p ((legendreSym.quadratic_reciprocity_three_mod_four a b).trans
      (congrArg Neg.neg h)))
  · exact Or.inl (lift p q h)
end InversePowers

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1.H3 := InversePowers.solve
