import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
Arithmetic consequences of the two orientations by Codex 4e1cd5b1.
Combining the two congruences gives a short strict interval between
two multiples of q. Quadratic reciprocity restricts the ordering.
-/

namespace TwoGaps
theorem bounds : ∀ p q r m n w : ℕ, p.Prime → q.Prime → r.Prime → p≠q → 2<q → q<r →
    r≤n → (q-1)*n<w → w<q*r → p^(m+1)∣w → q∣w → q∣n →
    p^(m+1)<r ∧ 3*q<r ∧ (p∣n → p*q<r) := by
  intro p q r m n w hp hq hr pq oq qr rn low up dw qw qn
  obtain ⟨b,rfl⟩ := qw
  obtain ⟨a,rfl⟩ := qn
  have br : b<r := lt_of_mul_lt_mul_left up (Nat.zero_le _)
  have ab : (q-1)*a < b := by
    rw [← mul_assoc,mul_comm (q-1) q,mul_assoc] at low
    exact lt_of_mul_lt_mul_left low (Nat.zero_le _)
  have co := (Nat.coprime_primes hp hq).mpr pq
  have db := (co.pow_left (m+1)).dvd_of_dvd_mul_left dw
  have pos : 0<b := lt_of_le_of_lt (Nat.zero_le _) ab
  refine ⟨lt_of_le_of_lt (Nat.le_of_dvd pos db) br,?_,?_⟩
  · have one := hq.one_lt
    have rr : r ≠ q*a := by
      intro e
      exact qr.ne ((Nat.prime_dvd_prime_iff_eq hq hr).mp ⟨a,e⟩)
    by_contra! h
    have a4 : a<4 := by
      by_contra! g
      have := Nat.mul_le_mul_left (q-1) g
      omega
    have eq : a=3 := by
      by_contra g
      have := Nat.mul_le_mul_left q (show a≤2 by omega)
      have := Nat.mul_le_mul_left (q-1) (show 2≤a by
        by_contra! hh
        have := Nat.mul_le_mul_left q (show a≤1 by omega)
        omega)
      omega
    rw [eq] at ab rn rr
    have pq2 := hq.eq_two_or_odd
    have pr2 := hr.eq_two_or_odd
    omega
  · intro dn
    have da := co.dvd_of_dvd_mul_left dn
    have aa := Nat.le_of_dvd (show 0<a from Nat.pos_of_mul_pos_left (hq.pos.trans (qr.trans_le rn))) da
    obtain ⟨t,ht⟩ := (dvd_pow_self p (by omega : m+1≠0)).trans db
    have i : q-1<t := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
      rw [mul_comm p,← ht]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ aa) ab
    exact (Nat.mul_le_mul_left p (show q≤t by omega)).trans_lt (ht ▸ br)
end TwoGaps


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


theorem both_gaps : ∀ p q r m n w k u : ℕ, p.Prime → q.Prime → r.Prime → p≠q → 2<q → q<r →
    r-1≤n → q-1≤k → (k=q-1 → p<q ∧ n≠r-1) →
    (q-1)*n<w → w<q*r → p^(m+1)∣w → (r-1)*k<u → u<r*q →
    ((∃ d : ℕ, p∣q^d+1) → q∣w ∧ q∣n ∧ q∣u) →
    ((∃ d : ℕ, q∣p^d+1) → p∣n) → (q<p → ∀ d : ℕ, ¬q∣p^d+1) →
    (p%4=3 → q%4=3 → p<q ∧ (n=r-1 → p∣r-1)) ∧
    ((∃ d : ℕ, p∣q^d+1) → k=q-1 ∧ p<q ∧ p^(m+1)<r ∧ 3*q<r ∧
      ((∃ d : ℕ, q∣p^d+1) → p*q<r)) := by
  intro p q r m n w k u hp hq hr pq oq qr ln lk orient bw wq dw ku uq inert rev ord
  have special (o : ∃ d : ℕ, p∣q^d+1) : k=q-1 := by
    obtain ⟨b,hb⟩ := (inert o).2.2
    rw [hb] at ku uq
    have low : b < r := lt_of_mul_lt_mul_left (by rw [mul_comm q r];exact uq : q*b<q*r) (Nat.zero_le _)
    by_contra v
    have h := Nat.mul_le_mul_left (r-1) (show q≤k by omega)
    rw [mul_comm (r-1) q] at h
    exact (not_lt_of_ge (Nat.mul_le_mul_left q (show b≤r-1 by omega))) (h.trans_lt ku)
  constructor
  · intro p4 q4
    rcases InversePowers.solve p q hp hq pq p4 q4 with c|c
    · obtain ⟨lt,ne⟩ := orient (special ⟨_,c⟩)
      exact ⟨lt,fun v => (ne v).elim⟩
    · have l : ¬q<p := fun h => ord h _ c
      exact ⟨by omega,fun e => e ▸ rev ⟨_,c⟩⟩
  · intro o
    obtain ⟨lt,ne⟩ := orient (special o)
    obtain ⟨x,y,z⟩ := TwoGaps.bounds p q r m n w hp hq hr pq oq qr (by omega)
      bw wq dw (inert o).1 (inert o).2.1
    exact ⟨special o,lt,x,y,fun v => z (rev v)⟩

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := both_gaps
