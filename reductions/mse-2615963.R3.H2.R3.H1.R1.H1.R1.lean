import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1

open Finset

private theorem residue_four {n p : ℕ} (hn : 1 < n) (hn4 : n % 4 = 3)
    (hodd : Odd n) (hp : p ∈ n.primeFactors) (hperiod : p - 1 ∣ n - 1) :
    p % 4 = 3 := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hn2 := Nat.odd_iff.mp hodd
  have hp2n : ¬ 2 ∣ p := fun h => by
    have hd := h.trans (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hp4n : ¬ 4 ∣ p - 1 := fun h => by
    have hd := h.trans hperiod
    omega
  omega

private theorem residue_twelve {n p : ℕ} (hn : 1 < n) (hn3 : 3 ∣ n)
    (hp : p ∈ n.primeFactors.erase 3) (hp4 : p % 4 = 3)
    (hperiod : p - 1 ∣ n - 1) : p % 12 = 11 := by
  have hpP := mem_of_mem_erase hp
  have hpprime := Nat.prime_of_mem_primeFactors hpP
  have hp2 := hpprime.two_le
  have hp3n : ¬ 3 ∣ p := fun h =>
    (ne_of_mem_erase hp) (((Nat.prime_dvd_prime_iff_eq (by decide) hpprime).mp h).symm)
  have hp31 : ¬ 3 ∣ p - 1 := fun h => by
    have hd := h.trans hperiod
    omega
  have hp3 : p % 3 = 2 := by
    by_contra h
    have hp31' : p % 3 = 1 := by omega
    exact hp31 (by omega)
  omega

private theorem card_odd {n : ℕ} (hsq : Squarefree n) (hn4 : n % 4 = 3)
    (hp4 : ∀ p ∈ n.primeFactors, p % 4 = 3) : Odd n.primeFactors.card := by
  have cast_four {p : ℕ} (h : p % 4 = 3) : (p : ZMod 4) = -1 := by
    rw [← ZMod.natCast_mod p 4, h]
    decide
  have hprod : (n : ZMod 4) = (-1 : ZMod 4) ^ n.primeFactors.card := by
    calc
      (n : ZMod 4) = ∏ p ∈ n.primeFactors, (p : ZMod 4) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      _ = ∏ _ ∈ n.primeFactors, (-1 : ZMod 4) :=
        prod_congr rfl fun p hp => cast_four (hp4 p hp)
      _ = _ := prod_const _
  exact neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ZMod 4) ≠ 1) |>.mp
    (hprod.symm.trans (cast_four hn4))

private theorem jacobi_product_left (P : Finset ℕ) (a : ℕ) :
    jacobiSym (∏ p ∈ P, (p : ℤ)) a = ∏ p ∈ P, jacobiSym (p : ℤ) a := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih => rw [prod_insert hp, prod_insert hp, jacobiSym.mul_left, ih]

private theorem jacobi_pair {a p : ℕ} (ha : a.Prime) (hp : p.Prime) (hne : a ≠ p)
    (ha4 : a % 4 = 3) (hp4 : p % 4 = 3) :
    jacobiSym (p : ℤ) a * jacobiSym (a : ℤ) p = -1 := by
  have hcop : (p : ℤ).gcd (a : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact ((Nat.coprime_primes hp ha).mpr hne.symm).gcd_eq_one
  rw [jacobiSym.quadratic_reciprocity_three_mod_four ha4 hp4]
  calc
    _ = -(jacobiSym (p : ℤ) a ^ 2) := by ring
    _ = _ := by rw [jacobiSym.sq_one hcop]

private theorem jacobi_off_diagonal (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3) :
    (∏ p ∈ P, jacobiSym (∏ q ∈ P.erase p, (q : ℤ)) p) = (-1 : ℤ) ^ (P.card / 2) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    have ha' := hP a (mem_insert_self _ _)
    have hp' : ∀ p ∈ P, p.Prime ∧ p % 4 = 3 := fun p hp => hP p (mem_insert_of_mem hp)
    rw [prod_insert ha, erase_insert ha, jacobi_product_left, ← prod_mul_distrib,
      card_insert_of_notMem ha]
    calc
      _ = ∏ p ∈ P, (-1 : ℤ) * jacobiSym (∏ q ∈ P.erase p, (q : ℤ)) p := by
        refine prod_congr rfl fun p hp => ?_
        have hne : p ≠ a := fun h => ha (h ▸ hp)
        rw [erase_insert_of_ne hne.symm, prod_insert (fun h => ha (mem_of_mem_erase h)),
          jacobiSym.mul_left, ← mul_assoc,
          jacobi_pair ha'.1 (hp' p hp).1 hne.symm ha'.2 (hp' p hp).2]
      _ = _ := by
        rw [prod_mul_distrib, prod_const, ih hp']
        by_cases he : Even P.card
        · have hs : (P.card + 1) / 2 = P.card / 2 := by
            have := Nat.even_iff.mp he
            omega
          rw [he.neg_one_pow, one_mul, hs]
        · have ho : Odd P.card := Nat.not_even_iff_odd.mp he
          have hs : (P.card + 1) / 2 = P.card / 2 + 1 := by
            have := Nat.odd_iff.mp ho
            omega
          rw [ho.neg_one_pow, hs, pow_succ, mul_comm]

private theorem card_four {n : ℕ} (hsq : Squarefree n)
    (hp4 : ∀ p ∈ n.primeFactors, p % 4 = 3) (hc : Odd n.primeFactors.card)
    (hplus : ∀ p ∈ n.primeFactors, Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) :
    n.primeFactors.card % 4 = 1 := by
  set P := n.primeFactors
  have hprod := jacobi_off_diagonal P fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hp4 p hp⟩
  have hterm : ∀ p ∈ P, jacobiSym (∏ q ∈ P.erase p, (q : ℤ)) p = 1 := by
    intro p hp
    have he : ∏ q ∈ P.erase p, q = n / p := by
      have h := mul_prod_erase P id hp
      change p * (∏ q ∈ P.erase p, q) = ∏ q ∈ P, q at h
      rw [Nat.prod_primeFactors_of_squarefree hsq] at h
      rw [← h, Nat.mul_div_cancel_left _ (Nat.prime_of_mem_primeFactors hp).pos]
    rw [← Nat.cast_prod, he, jacobiSym.mod_left' (hplus p hp), jacobiSym.one_left]
  have hone : (∏ p ∈ P, jacobiSym (∏ q ∈ P.erase p, (q : ℤ)) p) = 1 :=
    prod_eq_one hterm
  have hpow : Even (P.card / 2) :=
    (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)).mp (hprod.symm.trans hone)
  have hq := Nat.even_iff.mp hpow
  have ho := Nat.odd_iff.mp hc
  change P.card % 4 = 1
  change P.card % 2 = 1 at ho
  omega

private theorem cofactor_identity {n : ℕ} (hsq : Squarefree n)
    (hn4 : n % 4 = 3) (hcard : 2 ≤ n.primeFactors.card) (hc : n.primeFactors.card % 4 = 1)
    (hp4 : ∀ p ∈ n.primeFactors, p % 4 = 3)
    (hg : ∀ p ∈ n.primeFactors, p ∣ n / p - 1) :
    ∃ k : ℕ, 0 < k ∧ (∑ p ∈ n.primeFactors, n / p) = n * (4 * k) + 1 := by
  set P := n.primeFactors
  set S := ∑ p ∈ P, n / p with hS
  have hq4 (p : ℕ) (hp : p ∈ P) : n / p % 4 = 1 := by
    have heq := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    have hm := Nat.mul_mod p (n / p) 4
    rw [heq, hn4, hp4 p hp] at hm
    omega
  have hqpos (p : ℕ) (hp : p ∈ P) : 1 ≤ n / p := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    simpa [hz] using hq4 p hp
  have hSge : P.card ≤ S := by
    simpa [hS] using card_nsmul_le_sum P (fun p => n / p) 1 hqpos
  have hdiv : n ∣ S - 1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    apply Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    intro p hp
    have hsplit : S = n / p + ∑ q ∈ P.erase p, n / q := by
      rw [hS, ← add_sum_erase P _ hp]
    have hrest : p ∣ ∑ q ∈ P.erase p, n / q := by
      apply dvd_sum
      intro q hq
      have hqP := mem_of_mem_erase hq
      have hmul : p ∣ q * (n / q) := by
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hqP)]
        exact Nat.dvd_of_mem_primeFactors hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      rcases hpp.dvd_mul.mp hmul with hd | hd
      · exact ((ne_of_mem_erase hq) ((Nat.prime_dvd_prime_iff_eq hpp
          (Nat.prime_of_mem_primeFactors hqP)).mp hd).symm).elim
      · exact hd
    have heq : S - 1 = (n / p - 1) + ∑ q ∈ P.erase p, n / q := by
      have hpq := hqpos p hp
      omega
    rw [heq]
    exact dvd_add (hg p hp) hrest
  have hS4 : S % 4 = 1 := by
    have hs : (S : ZMod 4) = (P.card : ZMod 4) := by
      rw [hS, Nat.cast_sum]
      calc
        _ = ∑ _ ∈ P, (1 : ZMod 4) := sum_congr rfl fun p hp => by
          rw [← ZMod.natCast_mod (n / p) 4, hq4 p hp, Nat.cast_one]
        _ = _ := by simp
    exact ((ZMod.natCast_eq_natCast_iff' S P.card 4).mp hs).trans hc
  obtain ⟨t, ht⟩ := hdiv
  have hmod := Nat.mul_mod n t 4
  rw [← ht, hn4] at hmod
  have ht4 : t % 4 = 0 := by omega
  have htpos : 0 < t := by
    by_contra! hz
    have he : t = 0 := by omega
    simp [he] at ht
    omega
  have hmul : t = 4 * (t / 4) := by omega
  exact ⟨t / 4, by omega, by rw [← hmul]; omega⟩

private theorem cofactor_sum_cast {n : ℕ} :
    ((∑ p ∈ n.primeFactors, n / p : ℕ) : ℚ) =
      (n : ℚ) * ∑ p ∈ n.primeFactors, (1 : ℚ) / p := by
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hp0 : (p : ℚ) ≠ 0 := by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hp) hp0, mul_one_div]

-- Reciprocal bound for the progression containing the prime factors other than three.
def H1 : Prop :=
  ∀ P : Finset ℕ, P.card < 1125899906842624 → (∀ p ∈ P, p % 12 = 11) →
    (1 : ℚ) / 3 + ∑ p ∈ P, (1 : ℚ) / p < 4

-- The remaining case has a cofactor multiplier divisible by four and many prime factors.
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → 3 ∈ n.primeFactors →
    1125899906842624 ≤ (n.primeFactors.erase 3).card → 4 ∣ (n.primeFactors.erase 3).card →
    (∀ p ∈ n.primeFactors.erase 3, p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) →
    (∃ k : ℕ, 0 < k ∧ (∑ p ∈ n.primeFactors, n / p) = n * (4 * k) + 1) →
    False

theorem main : H1 → H2 → OMA.R_mse_2615963_R3_H2_R3_H1_R1.H1 := by
  intro hbound hlarge n hn _ hsq hodd h3 hcard hplus hstrong
  have hn2 := Nat.odd_iff.mp hodd
  have hn4n : ¬ 4 ∣ n - 1 := (hplus 3 h3).2.1
  have hn4 : n % 4 = 3 := by omega
  have hp4 : ∀ p ∈ n.primeFactors, p % 4 = 3 :=
    fun p hp => residue_four hn hn4 hodd hp (hplus p hp).1
  have hp12 : ∀ p ∈ n.primeFactors.erase 3, p % 12 = 11 := fun p hp =>
    residue_twelve hn (Nat.dvd_of_mem_primeFactors h3) hp
      (hp4 p (mem_of_mem_erase hp)) (hplus p (mem_of_mem_erase hp)).1
  have hc := card_four hsq hp4 (card_odd hsq hn4 hp4) fun p hp => (hplus p hp).2.2
  have hce : 4 ∣ (n.primeFactors.erase 3).card := by
    rw [card_erase_of_mem h3]
    omega
  have hident := cofactor_identity hsq hn4 (by omega) hc hp4 fun p hp =>
    dvd_trans (dvd_mul_right p (p - 1)) (hstrong p hp)
  by_cases hlt : (n.primeFactors.erase 3).card < 1125899906842624
  · have hb := hbound _ hlt hp12
    change (fun p : ℕ => (1 : ℚ) / p) 3 +
      ∑ p ∈ n.primeFactors.erase 3, (1 : ℚ) / p < 4 at hb
    rw [add_sum_erase _ (fun p : ℕ => (1 : ℚ) / p) h3] at hb
    obtain ⟨k, hk, he⟩ := hident
    have hge : n * 4 ≤ ∑ p ∈ n.primeFactors, n / p := by
      exact (Nat.mul_le_mul_left n (by omega : 4 ≤ 4 * k)).trans (by omega)
    have hgeq : (n : ℚ) * 4 ≤ ((∑ p ∈ n.primeFactors, n / p : ℕ) : ℚ) := by
      exact_mod_cast hge
    rw [cofactor_sum_cast] at hgeq
    have hnq : (0 : ℚ) < n := by positivity
    exact (not_lt_of_ge hgeq) (mul_lt_mul_of_pos_left hb hnq)
  · exact hlarge n hn hsq h3 (by omega) hce hp12 hstrong hident

end OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1
