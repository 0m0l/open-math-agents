import OMAReductions.R_opg_giugas_conjecture_on_primality_R1_H2_R1
import Mathlib

open Finset

namespace OMA.R_opg_giugas_conjecture_on_primality_R1_H2_R1_H1_R1

/-!
At cofactor index one the number of prime factors is even. If 3 divides
the product, all other factors must be -1 modulo 3, contradicting the
prescribed residue of their product. The remaining factors are at least
5 and no factor divides another factor minus one.

Charge each prime a baseline of 1/997. Only primes below 997 contribute
positive excess. For the large case remove the largest prime p. The
product m of the remaining primes determines p by a single division.
-/

private theorem parity {n : ℕ} (ho : Odd n)
    (hs : (∑ q ∈ n.primeFactors, n / q) = n + 1) :
    Even n.primeFactors.card := by
  have hall (q : ℕ) (hq : q ∈ n.primeFactors) : Odd (n / q) ∧ Odd q := by
    rw [← Nat.odd_mul, Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hq)]
    exact ho
  have h := odd_sum_iff_odd_card_odd (s := n.primeFactors) (fun q => n / q)
  rw [hs, filter_true_of_mem (fun q hq => (hall q hq).1)] at h
  exact Nat.not_odd_iff_even.mp fun hc =>
    Nat.not_odd_iff_even.mpr (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ho)) (h.mpr hc)

private theorem exclude_three {n : ℕ} (sq : Squarefree n)
    (he : Even n.primeFactors.card)
    (ind : ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, ¬ q ∣ r - 1)
    (res : (n / 3) % 3 = 1) (h3 : 3 ∈ n.primeFactors) : False := by
  let T := n.primeFactors.erase 3
  have ht : Odd T.card := by
    rw [Nat.odd_iff, show T.card = n.primeFactors.card - 1 from card_erase_of_mem h3]
    have := card_pos.mpr (show n.primeFactors.Nonempty from ⟨3,h3⟩)
    rw [Nat.even_iff] at he
    omega
  have neg (q : ℕ) (hq : q ∈ T) : (q : ZMod 3) = -1 := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hq
    have hp := Nat.prime_of_mem_primeFactors hmem
    have h0 : ¬ 3 ∣ q := fun h => hne ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h)
    have h1 := ind 3 h3 q hmem
    have hq2 : q % 3 = 2 := by omega
    rw [← ZMod.natCast_mod q 3, hq2]
    decide
  have prodEq : ∏ q ∈ T, q = n / 3 := by
    apply Nat.eq_div_of_mul_eq_left (by decide : 3 ≠ 0)
    exact (prod_erase_mul _ (fun q => q) h3).trans (Nat.prod_primeFactors_of_squarefree sq)
  have h : (1 : ZMod 3) = -1 := by
    calc
      (1 : ZMod 3) = ((n / 3 : ℕ) : ZMod 3) := by
        rw [← ZMod.natCast_mod (n / 3) 3, res, Nat.cast_one]
      _ = ∏ q ∈ T, (q : ZMod 3) := by rw [← prodEq, Nat.cast_prod]
      _ = ∏ _q ∈ T, (-1 : ZMod 3) := prod_congr rfl neg
      _ = -1 := by rw [prod_const, ht.neg_one_pow]
  exact (by decide : (1 : ZMod 3) ≠ -1) h

private theorem many (bound :
  ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 5 ≤ q ∧ q < 997) →
    (∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1) →
    (∑ q ∈ S, ((997 : ℚ) / q - 1)) ≤ 797) {n : ℕ} (hn : 2 ≤ n)
    (hs : (∑ q ∈ n.primeFactors, n / q) = n + 1)
    (large : ∀ q ∈ n.primeFactors, q.Prime ∧ 5 ≤ q)
    (ind : ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, ¬ q ∣ r - 1) :
    200 < n.primeFactors.card := by
  let S := n.primeFactors.filter (· < 997)
  have sub : S ⊆ n.primeFactors := filter_subset _ _
  have hS := bound S (fun q hq =>
    ⟨(large q (sub hq)).1, (large q (sub hq)).2, (mem_filter.mp hq).2⟩)
    (fun q hq r hr => ind q (sub hq) r (sub hr))
  have excess : (∑ q ∈ n.primeFactors, ((997 : ℚ) / q - 1)) ≤ 797 := by
    apply le_trans _ hS
    rw [← sum_sdiff sub]
    apply add_le_of_nonpos_left
    apply sum_nonpos
    intro q hdiff
    obtain ⟨hq,hnot⟩ := mem_sdiff.mp hdiff
    have hge : 997 ≤ q := le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hq,h⟩)
    have hcast : (997 : ℚ) ≤ q := by exact_mod_cast hge
    exact sub_nonpos.mpr ((div_le_one (by linarith : (0 : ℚ) < q)).mpr hcast)
  have hr : (n : ℚ) * (∑ q ∈ n.primeFactors, (997 : ℚ) / q) = 997 * (n + 1 : ℚ) := by
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, ← hs, Nat.cast_sum, mul_sum, mul_sum]
    apply sum_congr rfl
    intro q hq
    rw [Nat.cast_div_charZero (Nat.dvd_of_mem_primeFactors hq)]
    ring
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at excess
  by_contra! hsmall
  have hc : (n.primeFactors.card : ℚ) ≤ 200 := by exact_mod_cast hsmall
  have hnp : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  nlinarith [mul_le_mul_of_nonneg_left (show (∑ q ∈ n.primeFactors, (997 : ℚ) / q) ≤ 997
    by linarith) hnp.le]

/-- Clearing the index-one equation after deleting p gives p D = m - 1.
The divisibility by p - 1 then descends to D since p and p - 1 are coprime. -/
private theorem recover {n p : ℕ} (hp : p ∈ n.primeFactors)
    (hs : (∑ q ∈ n.primeFactors, n / q) = n + 1)
    (hk : p - 1 ∣ n - 1)
    (S : Finset ℕ) (hS : S = n.primeFactors.erase p)
    (m : ℕ) (hm : m = ∏ q ∈ S, q) (hn : m * p = n) (hm1 : 1 < m) :
    let D := m - ∑ q ∈ S, m / q
    0 < D ∧ D ∣ m - 1 ∧ (m - 1) / D = p ∧ p - 1 ∣ D := by
  have pp := (Nat.prime_of_mem_primeFactors hp).pos
  have hdiv : n / p = m := Nat.div_eq_of_eq_mul_left pp hn.symm
  have hsum : (∑ q ∈ S, n / q) = p * ∑ q ∈ S, m / q := by
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have hd : q ∣ m := by rw [hm]; exact dvd_prod_of_mem (fun x => x) hq
    rw [← hn, mul_comm m p, Nat.mul_div_assoc p hd]
  have hbalance := sum_erase_add n.primeFactors (fun q => n / q) hp
  rw [← hS, hsum, hdiv, hs, ← hn, mul_comm m p] at hbalance
  let D := m - ∑ q ∈ S, m / q
  have hd : p * D = m - 1 := by
    unfold D
    rw [Nat.mul_sub_left_distrib]
    omega
  have pos : 0 < D := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hd; omega
  refine ⟨pos, ⟨p, hd.symm.trans (mul_comm p D)⟩,
    Nat.div_eq_of_eq_mul_left pos hd.symm, ?_⟩
  have cop : (p - 1).Coprime p := (Nat.coprime_self_sub_left pp).mpr (Nat.coprime_one_left p)
  apply cop.dvd_of_dvd_mul_left
  rw [hd]
  have heq : n - 1 = m * (p - 1) + (m - 1) := by
    rw [← hn, Nat.mul_sub_left_distrib, mul_one]
    have := Nat.mul_le_mul_left m pp
    omega
  rw [heq] at hk
  exact (Nat.dvd_add_right (dvd_mul_left (p - 1) m)).mp hk

/-- A finite weighted independence bound. One can branch on the least
available prime, deleting its forbidden neighbours on the inclusion
branch. After six such decisions, summing all remaining weights gives
an upper bound without any further exclusions. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 5 ≤ q ∧ q < 997) →
    (∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1) →
    (∑ q ∈ S, ((997 : ℚ) / q - 1)) ≤ 797

/-- Exclude large odd sets of smaller primes whose reciprocal deficit
recovers a larger prime satisfying the remaining divisibility tests. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, 201 ≤ S.card → Odd S.card →
    (∀ q ∈ S, q.Prime ∧ 5 ≤ q) →
    (∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1) →
    let m := ∏ q ∈ S, q
    let D := m - ∑ q ∈ S, m / q
    let p := (m - 1) / D
    0 < D → D ∣ m - 1 → p.Prime → (∀ q ∈ S, q < p) →
    p - 1 ∣ D → (∀ q ∈ S, q - 1 ∣ m * p - 1) → False

theorem main : H1 → H2 → OMA.R_opg_giugas_conjecture_on_primality_R1_H2_R1.H1 := by
  intro bound residual n hn sq _ ho _ hs loc
  have ind : ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, ¬ q ∣ r - 1 := by
    intro q hq r hr h
    have hqn := Nat.dvd_of_mem_primeFactors hq
    have hqn' := h.trans (loc r (Nat.prime_of_mem_primeFactors hr)
      (Nat.dvd_of_mem_primeFactors hr)).1
    have h1 : q ∣ 1 := by
      have := Nat.dvd_sub hqn hqn'
      rwa [show n - (n - 1) = 1 by omega] at this
    exact (Nat.prime_of_mem_primeFactors hq).ne_one (Nat.eq_one_of_dvd_one h1)
  have he := parity ho hs
  have large : ∀ q ∈ n.primeFactors, q.Prime ∧ 5 ≤ q := by
    intro q hq
    have pr := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have odd : Odd q := (Nat.odd_mul.mp (show Odd (n / q * q) by
      rw [Nat.div_mul_cancel hd]; exact ho)).2
    have ne : q ≠ 3 := by
      rintro rfl
      exact exclude_three sq he ind (loc 3 pr hd).2 hq
    have := pr.two_le
    rw [Nat.odd_iff] at odd
    exact ⟨pr, by omega⟩
  have count := many bound hn hs large ind
  have ne : n.primeFactors.Nonempty := card_pos.mp (by omega)
  let p := n.primeFactors.max' ne
  have hp : p ∈ n.primeFactors := max'_mem _ ne
  let S := n.primeFactors.erase p
  have sub : S ⊆ n.primeFactors := erase_subset _ _
  have hc : S.card = n.primeFactors.card - 1 := card_erase_of_mem hp
  rw [Nat.even_iff] at he
  have hc' : 201 ≤ S.card := by omega
  have hodd : Odd S.card := Nat.odd_iff.mpr (by omega)
  let m := ∏ q ∈ S, q
  have prodEq : m * p = n :=
    (prod_erase_mul _ (fun q => q) hp).trans (Nat.prod_primeFactors_of_squarefree sq)
  have hm1 : 1 < m := by
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < S.card by omega)
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at prodEq; omega
    exact (large q (sub hq)).1.one_lt.trans_le
      (Nat.le_of_dvd hm (dvd_prod_of_mem (fun x => x) hq))
  have prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨pos,dvd,eq,div⟩ := recover hp hs (loc p prime (Nat.dvd_of_mem_primeFactors hp)).1
    S rfl m rfl prodEq hm1
  have core := residual S hc' hodd (fun q hq => large q (sub hq))
    (fun q hq r hr => ind q (sub hq) r (sub hr)) pos dvd
  rw [eq] at core
  apply core prime _ div
  · intro q hq
    rw [show (∏ q ∈ S, q) * p = n from prodEq]
    exact (loc q (large q (sub hq)).1 (Nat.dvd_of_mem_primeFactors (sub hq))).1
  · intro q hq
    exact lt_of_le_of_ne (le_max' _ _ (sub hq)) (mem_erase.mp hq).1

end OMA.R_opg_giugas_conjecture_on_primality_R1_H2_R1_H1_R1
