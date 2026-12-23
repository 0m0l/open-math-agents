import OMAReductions.R_oeis_a000961_R3
import Mathlib

-- Step oeis-a000961.R3.H1: hypothesis H1 of reduction oeis-a000961.R3
-- Credit: @MatEE404
-- H1 := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Odd p) →   let d := ∏ p ∈ S, p   let v := -(∑ p ∈ S, ∏ q ∈ S.erase p, (q : ℤ))   let t := (S.filter fun p => p % 4 = 3).card   jacobiSym v d = (-1 : ℤ) ^ (t+1).choose 2

-- Induction on S, carrying χ₄ d = (-1)^t and Odd d: for r ∉ S with d = ∏ S, the new symbol splits as
-- J(-d | r) J(r | d) J(-σ | d) = χ₄ r · J(d | r)² · qrSign d r · J(-σ | d), and qrSign d r = (χ₄ r)^t.
open Finset jacobiSym ZMod in
theorem A961R3H1key (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ Odd p) :
    jacobiSym (-∑ p ∈ S, ∏ q ∈ S.erase p, (q : ℤ)) (∏ p ∈ S, p) =
      (-1 : ℤ) ^ (#(S.filter (· % 4 = 3)) + 1).choose 2 ∧
    χ₄ (∏ p ∈ S, p : ℕ) = (-1) ^ #(S.filter (· % 4 = 3)) ∧ Odd (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr ih =>
    obtain ⟨hrp, hro⟩ := hS r (by simp)
    obtain ⟨ih1, ih2, hdo⟩ := ih fun p hp => hS p (by simp [hp])
    rcases eq_one_or_neg_one ((Int.gcd_natCast_natCast _ _).trans (Nat.Coprime.prod_left
      fun q hq => (Nat.coprime_primes (hS q (by simp [hq])).1 hrp).2 fun h => hr (h ▸ hq))) with hJ | hJ <;>
    rw [prod_insert hr, OMA.R_oeis_a000961_R3.deletion_sum_insert S r hr, ← Nat.cast_prod, neg_add,
      mul_right' _ hrp.ne_zero hdo.pos.ne', mod_left' (Int.add_neg_mul_emod_self_left ..),
      mod_left' (Int.neg_add_emod_self ..), jacobiSym.neg _ hro, ← mul_neg, jacobiSym.mul_left, ih1,
      quadratic_reciprocity' hro hdo, qrSign, Nat.cast_mul, map_mul, ih2, pow_left,
      at_neg_one hro, filter_insert, hJ] <;>
    (rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hro) with h | h <;>
      [rw [χ₄_nat_one_mod_four h, if_neg (by omega)];
       rw [χ₄_nat_three_mod_four h, if_pos h, card_insert_of_notMem (by simp [hr]),
        Nat.choose_succ_succ' (_ + 1), Nat.choose_one_right]]) <;>
    exact ⟨by ring, by ring, hro.mul hdo⟩

theorem OMA.solution : OMA.R_oeis_a000961_R3.H1 := by
  exact (A961R3H1key · · |>.1)
