import OMAReductions.R_oeis_a281189_R1
import Mathlib

-- Step oeis-a281189.R1.H1
-- Credit: @shingokmg
-- Method: (1 + b^l x) q = q + b^l (x + b^k). Appending base-b digits with zero padding shows the
-- nonzero digits of a + b^l c are those of a and c when a < b^l, so both sides equal
-- nz q + nz x + nz 1; the prime factor list of the product of two primes is a permutation of [P, q].

namespace OMA.P_oeis_a281189_R1_H1

open OMA.S_oeis_a281189

lemma nz_add (b a c l : ℕ) (hb : 1 < b) (ha : a < b ^ l) (hc : 0 < c) :
    nz b (a + b ^ l * c) = nz b a + nz b c := by
  have hlen : (Nat.digits b a).length ≤ l := (Nat.digits_length_le_iff hb a).mpr ha
  have e : a + b ^ l * c = a + b ^ ((Nat.digits b a).length + (l - (Nat.digits b a).length)) * c := by
    rw [Nat.add_sub_cancel' hlen]
  unfold nz
  rw [e, ← Nat.digits_append_zeroes_append_digits hb hc]
  rw [List.filter_append, List.filter_append]
  have hz : (List.replicate (l - (Nat.digits b a).length) 0).filter (fun d => decide (d ≠ 0)) = [] := by
    rw [List.filter_eq_nil_iff]; intro d hd; simp [List.eq_of_mem_replicate hd]
  rw [hz, List.append_nil, ← Multiset.coe_add]

end OMA.P_oeis_a281189_R1_H1

open OMA.S_oeis_a281189 OMA.P_oeis_a281189_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a281189_R1.H1 := by
  intro b q x k l hb hq hP hql hxk hmul
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at hmul; exact absurd hmul (by positivity)
    · exact h
  have hl1 : 1 < b ^ l := by have := hq.two_le; omega
  have hm : (1 + b ^ l * x) * q = q + b ^ l * (x + b ^ k * 1) := by
    rw [show (1 + b ^ l * x) * q = q + b ^ l * (q * x) by ring, hmul, mul_one]
  unfold OMA.S_oeis_a281189.SameDigits
  have hperm := Nat.perm_primeFactorsList_mul hP.ne_zero hq.ne_zero
  rw [Nat.primeFactorsList_prime hP, Nat.primeFactorsList_prime hq] at hperm
  rw [(hperm.map (nz b)).sum_eq]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero]
  rw [hm, nz_add b q _ l hb hql (by positivity), nz_add b x 1 k hb hxk one_pos]
  rw [nz_add b 1 x l hb hl1 hx0]
  abel
