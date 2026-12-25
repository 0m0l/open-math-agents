import OMAStatements.S_mo_311351
import Mathlib.Algebra.Polynomial.Coeff

namespace OMA.P_mo_311351

lemma pow_sub_one {S : Type} [CommRing S] (p : ℕ) [Fact p.Prime] [CharP S p]
    (n : ℕ) (x : S) : x ^ (p ^ n) - 1 = (x - 1) ^ (p ^ n) := by
  simpa only [iterateFrobenius_def, one_pow] using
    (map_sub (iterateFrobenius S p n) x 1).symm

end OMA.P_mo_311351

open OMA.P_mo_311351

theorem OMA.solution : type_of% @OMA.S_mo_311351.main := by
  intro R _ p _ _
  refine ⟨?_, fun n => pow_sub_one p n Polynomial.X, ?_⟩
  · simpa only [pow_one] using (pow_sub_one p 1 (Polynomial.X : Polynomial R))
  · intro _ n a ha
    have hz : (a - 1) ^ (p ^ n) = 0 := by
      rw [← pow_sub_one p n a, ha, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp hz)
