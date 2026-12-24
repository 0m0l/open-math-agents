import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1

open Finset

/- For the odd prime support s of p^4+1, the proposed equality prescribes
both the product and the product after reducing each factor by one. -/
namespace QuarticSupport

private lemma above (p : ℕ) (s : Finset ℕ)
    (pos : ∀ q ∈ s, 1 ≤ q)
    (h : 2 * (∏ q ∈ s, q) = p^4 + 1)
    (k : 2 * (∏ q ∈ s, (q-1)) + p^3 = p^4 + 2)
    (q : ℕ) (hq : q ∈ s) : p + 1 ≤ q := by
  let r := ∏ t ∈ s.erase q, t
  have hr : 2 * (q * r) = p^4 + 1 := by
    simpa only [r, mul_prod_erase s (fun t => t) hq] using h
  have hc : (∏ t ∈ s.erase q, (t-1)) ≤ r :=
    prod_le_prod' fun _ _ => Nat.sub_le _ _
  have hl : 2 * (∏ t ∈ s, (t-1)) + 2 * r ≤ p^4 + 1 := by
    rw [← mul_prod_erase s (fun t => t-1) hq, ← hr]
    calc
      _ ≤ 2 * ((q - 1) * r) + 2 * r := by gcongr
      _ = 2 * (q * r) := by
        rw [← mul_add, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (pos q hq)]
  have hs : 2*r < p^3 := by omega
  by_contra! hsmall
  have hqp : q ≤ p := by omega
  have hv := Nat.mul_le_mul hqp hs.le
  nlinarith only [hr, hv]

-- The first product is 1 modulo 3 and the second is nonzero modulo 3.
-- Thus each odd prime is -1 modulo 3 and their number is even.
private lemma residue (p : ℕ) (s : Finset ℕ)
    (hp : (p : ZMod 3) ≠ 0) (pos : ∀ q ∈ s, 1 ≤ q)
    (h : 2 * (∏ q ∈ s, q) = p^4 + 1)
    (k : 2 * (∏ q ∈ s, (q-1)) + p^3 = p^4 + 2) :
    (2 : ZMod 3) ^ s.card = 1 := by
  have h₃ := congrArg (Nat.cast : ℕ → ZMod 3) h
  have k₃ := congrArg (Nat.cast : ℕ → ZMod 3) k
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat] at h₃ k₃
  have prod_one : (∏ q ∈ s, (q : ZMod 3)) = 1 :=
    (show ∀ x y : ZMod 3, x ≠ 0 → 2 * y = x^4 + 1 → y = 1 by decide) p _ hp h₃
  have prod_ne : (∏ q ∈ s, ((q-1 : ℕ) : ZMod 3)) ≠ 0 :=
    (show ∀ x y : ZMod 3, 2 * y + x^3 = x^4 + 2 → y ≠ 0 by decide) p _ k₃
  have all_two (q : ℕ) (hq : q ∈ s) : (q : ZMod 3) = 2 := by
    have nonzero : (q : ZMod 3) ≠ 0 := by
      intro hz
      have ht := prod_eq_zero (f := fun t : ℕ => (t : ZMod 3)) hq hz
      exact one_ne_zero (prod_one.symm.trans ht)
    have notOne : (q : ZMod 3) ≠ 1 := by
      intro ho
      apply prod_ne
      apply prod_eq_zero hq
      rw [Nat.cast_sub (pos q hq), Nat.cast_one, ho, sub_self]
    exact (show ∀ x : ZMod 3, x ≠ 0 → x ≠ 1 → x = 2 by decide) q nonzero notOne
  rw [← prod_one, ← prod_const]
  exact prod_congr rfl fun q hq => (all_two q hq).symm

-- If the two primes are r+1 and t+1, the equations force
-- 2(r-p)(t-p) = -p^3 + 2p^2 + 3p + 2, negative already at p = 4.
private lemma pairImpossible (p r t : ℕ) (hp : 11 ≤ p) (hr : p ≤ r) (ht : p ≤ t)
    (h : 2 * ((r+1)*(t+1)) = p^4 + 1) (k : 2 * (r*t) + p^3 = p^4 + 2) :
    False := by
  have hs : 2*r + 2*t + 3 = p^3 := by nlinarith only [h, k]
  have hpoly : 2*p^2 + 3*p + 2 < p^3 := by
    nlinarith [Nat.mul_le_mul_right (p^2) hp]
  nlinarith only [hr, ht, k, congrArg (fun z : ℕ => p * z) hs, hpoly]

private lemma impossible (p : ℕ) (s : Finset ℕ)
    (hp : 11 ≤ p) (hp3 : (p : ZMod 3) ≠ 0) (pos : ∀ q ∈ s, 1 ≤ q)
    (h : 2 * (∏ q ∈ s, q) = p^4 + 1)
    (k : 2 * (∏ q ∈ s, (q-1)) + p^3 = p^4 + 2) : False := by
  have large := above p s pos h k
  have ub : s.card < 4 := by
    by_contra! h4
    have le : p^4 ≤ ∏ q ∈ s, q := calc
      p^4 ≤ p^s.card := Nat.pow_le_pow_right (by omega) h4
      _ = ∏ _q ∈ s, p := prod_const p |>.symm
      _ ≤ ∏ q ∈ s, q := prod_le_prod' fun q hq => Nat.le_of_succ_le (large q hq)
    have : 11^4 ≤ p^4 := Nat.pow_le_pow_left hp 4
    omega
  have re := residue p s hp3 pos h k
  have ne : s.card ≠ 0 := by
    intro he
    rw [card_eq_zero.mp he, prod_empty] at h
    have : 11^4 ≤ p^4 := Nat.pow_le_pow_left hp 4
    omega
  have two : s.card = 2 := by
    rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega) with one | two | three
    · rw [one] at re
      exact False.elim ((by decide : (2 : ZMod 3)^1 ≠ 1) re)
    · exact two
    · rw [three] at re
      exact False.elim ((by decide : (2 : ZMod 3)^3 ≠ 1) re)
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp two
  have ha := large a (by simp)
  have hb := large b (by simp)
  simp only [prod_insert (by simpa using hab : a ∉ ({b} : Finset ℕ)), prod_singleton] at h k
  apply pairImpossible p (a-1) (b-1) hp (by omega) (by omega) _ k
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ a), Nat.sub_add_cancel (by omega : 1 ≤ b)]

end QuarticSupport

theorem OMA.solution : OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro p hprime hmod hsf he
  have hp : 11 ≤ p := by omega
  have hp3 : (p : ZMod 3) ≠ 0 := by
    intro hz
    have hd : 3 ∣ p := (ZMod.natCast_eq_zero_iff p 3).mp hz
    rcases (Nat.dvd_prime hprime).mp hd with hh | hh <;> omega
  have h2 : 2 ∈ (p^4+1).primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, by positivity⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, show p%2 = 1 by omega]
  apply QuarticSupport.impossible p ((p^4+1).primeFactors.erase 2) hp hp3
  · intro q hq
    exact (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).pos
  · exact (mul_prod_erase _ (fun t => t) h2).trans (Nat.prod_primeFactors_of_squarefree hsf)
  · rw [← mul_prod_erase _ (fun t => t-1) h2, show 2-1 = 1 by decide, one_mul] at he
    rw [← he, Nat.add_right_comm, ← Nat.mul_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega : 1 ≤ p), ← pow_succ]
