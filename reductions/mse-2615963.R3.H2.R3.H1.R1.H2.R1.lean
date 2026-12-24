import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Mod-4 split of the odd Giuga-Carmichael core without the prime three.

`H1`: `n % 4 = 3`. Then every prime factor is `3 mod 4`, the number of prime
factors is `1 mod 4` (quadratic reciprocity), and `∑ n / p = 4 k n + 1` with `k > 0`,
so the reciprocal sum of the prime factors exceeds `4`.

`H2`: `n % 4 = 1`, with the Giuga identity `∑ n / p = k n + 1` (`k > 0`) and the
forbidden divisibility `¬ p ∣ q - 1` between prime factors.
-/

namespace OMA.R_mse_2615963_R3_H2_R3_H1_R1_H2_R1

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

private theorem forbidden_dvd {n : ℕ} (hn : 1 < n)
    (hstrong : ∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1)
    {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) :
    ¬ p ∣ q - 1 := by
  intro hd
  have hqn := Nat.dvd_of_mem_primeFactors hq
  have hqpos := (Nat.prime_of_mem_primeFactors hq).pos
  have hnq := Nat.mul_div_cancel' hqn
  have hcof : 0 < n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hqpos
  have hd' : p ∣ n / q - 1 :=
    hd.trans ((dvd_mul_left (q - 1) q).trans (hstrong q hq))
  have heq : n - 1 = (q - 1) * (n / q) + (n / q - 1) := by
    calc
      n - 1 = q * (n / q) - 1 := by rw [hnq]
      _ = ((q - 1) + 1) * (n / q) - 1 := by rw [show q - 1 + 1 = q by omega]
      _ = _ := by rw [add_mul, one_mul, Nat.add_sub_assoc (by omega : 1 ≤ n / q)]
  have hpn : p ∣ n - 1 := heq ▸ dvd_add (dvd_mul_of_dvd_left hd _) hd'
  have hpone : p ∣ 1 := by
    convert Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hp) hpn using 1
    omega
  exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.dvd_one.mp hpone)

private theorem giuga_identity {n : ℕ} (hsq : Squarefree n) (hcard : 2 ≤ n.primeFactors.card)
    (hg : ∀ p ∈ n.primeFactors, p ∣ n / p - 1) :
    ∃ k : ℕ, 0 < k ∧ (∑ p ∈ n.primeFactors, n / p) = n * k + 1 := by
  set P := n.primeFactors
  set S := ∑ p ∈ P, n / p with hS
  have hqpos (p : ℕ) (hp : p ∈ P) : 1 ≤ n / p := by
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpd) hpp.pos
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
  obtain ⟨t, ht⟩ := hdiv
  have htpos : 0 < t := by
    by_contra! hz
    have he : t = 0 := by omega
    simp [he] at ht
    omega
  exact ⟨t, htpos, by omega⟩

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → 3 ∉ n.primeFactors → 27 ≤ n.primeFactors.card →
    n % 4 = 3 → n.primeFactors.card % 4 = 1 →
    (∀ p ∈ n.primeFactors, p % 4 = 3) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ p ∣ q - 1) →
    (∃ k : ℕ, 0 < k ∧ (∑ p ∈ n.primeFactors, n / p) = n * (4 * k) + 1) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → Odd n → 3 ∉ n.primeFactors → 27 ≤ n.primeFactors.card →
    n % 4 = 1 →
    (∀ p ∈ n.primeFactors,
      (p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ p ∣ q - 1) →
    (∃ k : ℕ, 0 < k ∧ (∑ p ∈ n.primeFactors, n / p) = n * k + 1) →
    False

theorem main : H1 → H2 → OMA.R_mse_2615963_R3_H2_R3_H1_R1.H2 := by
  intro h1 h2 n hn _ hsq hodd h3 hcard hplus hstrong
  have hn2 := Nat.odd_iff.mp hodd
  have hforb : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ p ∣ q - 1 :=
    fun p hp q hq => forbidden_dvd hn hstrong hp hq
  have hg : ∀ p ∈ n.primeFactors, p ∣ n / p - 1 :=
    fun p hp => dvd_trans (dvd_mul_right p (p - 1)) (hstrong p hp)
  by_cases hn4 : n % 4 = 3
  · have hp4 : ∀ p ∈ n.primeFactors, p % 4 = 3 :=
      fun p hp => residue_four hn hn4 hodd hp (hplus p hp).1
    have hc := card_four hsq hp4 (card_odd hsq hn4 hp4) fun p hp => (hplus p hp).2.2
    have hident := cofactor_identity hsq hn4 (by omega) hc hp4 hg
    exact h1 n hn hsq h3 hcard hn4 hc hp4 hstrong hforb hident
  · have hn4' : n % 4 = 1 := by omega
    exact h2 n hn hsq hodd h3 hcard hn4' hplus hstrong hforb (giuga_identity hsq (by omega) hg)

end OMA.R_mse_2615963_R3_H2_R3_H1_R1_H2_R1
