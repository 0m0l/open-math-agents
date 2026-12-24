import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1

open Finset

private theorem cofactor_cast {n : ℕ} :
    ((∑ p ∈ n.primeFactors, n / p : ℕ) : ℚ) =
      (n : ℚ) * ∑ p ∈ n.primeFactors, (1 : ℚ) / p := by
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hp0 : (p : ℚ) ≠ 0 := by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hp) hp0, mul_one_div]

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

private theorem prod_linear (P : Finset ℕ) (f : ℕ → ZMod 16) :
    (∏ p ∈ P, (1 + 4 * f p)) = 1 + 4 * ∑ p ∈ P, f p := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    rw [prod_insert ha, sum_insert ha, ih]
    calc
      _ = 1 + 4 * (f a + ∑ p ∈ P, f p) + (16 : ZMod 16) * (f a * ∑ p ∈ P, f p) := by ring
      _ = _ := by rw [show (16 : ZMod 16) = 0 by decide, zero_mul, add_zero]

private theorem cofactor_card_mod_sixteen {n k : ℕ} (hsq : Squarefree n)
    (hthree : 3 ∈ n.primeFactors) (hcard : 4 ∣ (n.primeFactors.erase 3).card)
    (hres : ∀ p ∈ n.primeFactors.erase 3, p % 12 = 11)
    (hsum : (∑ p ∈ n.primeFactors, n / p) = n * (4 * k) + 1) :
    (n.primeFactors.erase 3).card % 16 = (12 * k) % 16 := by
  set P := n.primeFactors
  have hc : (P.erase 3).card + 1 = P.card := by
    rw [card_erase_of_mem hthree]
    have := card_pos.mpr (show P.Nonempty from ⟨3, hthree⟩)
    omega
  have hodd : Odd P.card := by
    apply Nat.odd_iff.mpr
    omega
  have hfour : ∀ p ∈ P, p % 4 = 3 := by
    intro p hp
    by_cases he : p = 3
    · simp [he]
    · have := hres p (mem_erase.mpr ⟨he, hp⟩)
      omega
  have hn4 : n % 4 = 3 := by
    have hcast : (n : ZMod 4) = (3 : ZMod 4) := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
      calc
        _ = ∏ _ ∈ P, (-1 : ZMod 4) := by
          refine prod_congr rfl fun p hp => ?_
          rw [← ZMod.natCast_mod p 4, hfour p hp]
          decide
        _ = (-1 : ZMod 4) := by rw [prod_const, hodd.neg_one_pow]
        _ = _ := by decide
    exact (ZMod.natCast_eq_natCast_iff' n 3 4).mp hcast
  let f (p : ℕ) : ZMod 16 := ((n / p / 4 : ℕ) : ZMod 16)
  have hq (p : ℕ) (hp : p ∈ P) :
      ((n / p : ℕ) : ZMod 16) = 1 + 4 * f p := by
    have hm := Nat.mul_mod p (n / p) 4
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp), hn4, hfour p hp] at hm
    have hq4 : n / p % 4 = 1 := by omega
    have heq : n / p = 1 + 4 * (n / p / 4) := by omega
    dsimp [f]
    have hc := congrArg (fun a : ℕ => (a : ZMod 16)) heq
    push_cast at hc
    exact hc
  have hn16 : n % 16 = 3 ∨ n % 16 = 7 ∨ n % 16 = 11 ∨ n % 16 = 15 := by omega
  have hquartic : (n : ZMod 16) ^ 4 = 1 := by
    rw [← ZMod.natCast_mod n 16]
    rcases hn16 with hn16 | hn16 | hn16 | hn16 <;> rw [hn16] <;> decide
  have hpq : (n : ZMod 16) * (∏ p ∈ P, ((n / p : ℕ) : ZMod 16)) =
      (n : ZMod 16) ^ P.card := by
    calc
      _ = (∏ p ∈ P, (p : ZMod 16)) * (∏ p ∈ P, ((n / p : ℕ) : ZMod 16)) := by
        have hP : ∏ p ∈ P, p = n := Nat.prod_primeFactors_of_squarefree hsq
        rw [← Nat.cast_prod (s := P) (f := fun p => p), hP]
      _ = ∏ p ∈ P, (n : ZMod 16) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun p hp => ?_
        rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
      _ = _ := prod_const _
  have hpow : (n : ZMod 16) ^ (3 + P.card) = 1 := by
    have h4 : 4 ∣ 3 + P.card := by omega
    obtain ⟨d, hd⟩ := h4
    rw [hd, pow_mul, hquartic, one_pow]
  have hprod : (∏ p ∈ P, ((n / p : ℕ) : ZMod 16)) = 1 := by
    have h := congrArg ((n : ZMod 16) ^ 3 * ·) hpq
    rw [← mul_assoc, ← pow_succ, hquartic, one_mul, ← pow_add, hpow] at h
    exact h
  have hlin : (∏ p ∈ P, ((n / p : ℕ) : ZMod 16)) =
      1 + 4 * ∑ p ∈ P, f p := (prod_congr rfl hq).trans (prod_linear P f)
  have hsum16 : ((∑ p ∈ P, n / p : ℕ) : ZMod 16) = (P.card : ZMod 16) := by
    rw [hprod] at hlin
    rw [Nat.cast_sum, show (∑ p ∈ P, ((n / p : ℕ) : ZMod 16)) =
      ∑ p ∈ P, (1 + 4 * f p) from sum_congr rfl hq, sum_add_distrib, ← mul_sum]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    linear_combination -hlin
  have hm : (∑ p ∈ P, n / p) % 16 = P.card % 16 :=
    (ZMod.natCast_eq_natCast_iff' _ _ 16).mp hsum16
  have hfactor : n * (4 * k) + 1 = 16 * (n / 4 * k) + (12 * k + 1) := by
    conv_lhs => rw [show n = 4 * (n / 4) + 3 by omega]
    ring
  rw [hsum, hfactor] at hm
  omega

private theorem cofactor_mod_twenty_seven {n k : ℕ} (hn : 1 < n)
    (hthree : 3 ∈ n.primeFactors)
    (hres : ∀ p ∈ n.primeFactors.erase 3, p % 12 = 11)
    (hstrong : 3 * (3 - 1) ∣ n / 3 - 1)
    (hsum : (∑ p ∈ n.primeFactors, n / p) = n * (4 * k) + 1) :
    n % 27 = (9 * (k + (n.primeFactors.erase 3).card) + 3) % 27 := by
  set P := n.primeFactors.erase 3
  have h3 : 3 ∣ n := Nat.dvd_of_mem_primeFactors hthree
  have hn3 : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
  have hpos : 0 < n / 3 := Nat.div_pos (Nat.le_of_dvd (by omega) h3) (by decide)
  have hm3 : (n / 3) % 3 = 1 := by omega
  have hn9 : n % 9 = 3 := by omega
  have hq9 (p : ℕ) (hp : p ∈ P) : n / p % 9 = 6 := by
    have hpP := mem_of_mem_erase hp
    have hnq : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hpP)
    have hp3 : p % 3 = 2 := by
      have := hres p hp
      omega
    have h3q : 3 ∣ n / p := by
      have hd : 3 ∣ p * (n / p) := hnq.symm ▸ h3
      rcases (by decide : Nat.Prime 3).dvd_mul.mp hd with hd | hd
      · omega
      · exact hd
    obtain ⟨a, ha⟩ := h3q
    have he : n / 3 = p * a := by
      have hmul : 3 * (n / 3) = 3 * (p * a) := by
        rw [hn3, ← hnq, ha]
        ring
      omega
    have hmod := Nat.mul_mod p a 3
    rw [← he, hp3, hm3] at hmod
    omega
  have hZ : ((∑ p ∈ n.primeFactors, n / p : ℕ) : ZMod 9) =
      ((n / 3 : ℕ) : ZMod 9) + 6 * (P.card : ZMod 9) := by
    rw [← add_sum_erase n.primeFactors (fun p => n / p) hthree, Nat.cast_add, Nat.cast_sum]
    congr 1
    calc
      _ = ∑ _ ∈ P, (6 : ZMod 9) := by
        refine sum_congr rfl fun p hp => ?_
        rw [← ZMod.natCast_mod (n / p) 9, hq9 p hp]
        decide
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hN : (∑ p ∈ n.primeFactors, n / p) % 9 = (n / 3 + 6 * P.card) % 9 := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ 9).mp
    push_cast
    simpa only [Nat.cast_sum] using hZ
  have hnk : (n * (4 * k)) % 9 = (3 * k) % 9 := by
    rw [Nat.mul_mod n (4 * k) 9, hn9]
    omega
  rw [hsum, Nat.add_mod, hnk] at hN
  change n % 27 = (9 * (k + P.card) + 3) % 27
  omega

def H1 : Prop :=
  ∀ (P : Finset ℕ) (k : ℕ), 0 < k → P.card ≤ 2 ^ (76 * 2 ^ (12 * (k - 1) / 5) - 4) →
    (∀ p ∈ P, Nat.Prime p ∧ p % 12 = 11) →
    (1 : ℚ) / 3 + ∑ p ∈ P, (1 : ℚ) / p < 4 * k

def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → Squarefree n → 3 ∈ n.primeFactors → 0 < k →
    2 ^ (76 * 2 ^ (12 * (k - 1) / 5) - 4) < (n.primeFactors.erase 3).card →
    4 ∣ (n.primeFactors.erase 3).card →
    n % 27 = (9 * (k + (n.primeFactors.erase 3).card) + 3) % 27 →
    (n.primeFactors.erase 3).card % 16 = (12 * k) % 16 →
    (∀ p ∈ n.primeFactors.erase 3, p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ p ∣ q - 1) →
    (∑ p ∈ n.primeFactors, n / p) = n * (4 * k) + 1 →
    False

theorem main : H1 → H2 → OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1.H2 := by
  intro hbound hlarge n hn hsq hthree _ hdiv hres hstrong hident
  obtain ⟨k, hk, hsum⟩ := hident
  by_cases hsize : (n.primeFactors.erase 3).card ≤ 2 ^ (76 * 2 ^ (12 * (k - 1) / 5) - 4)
  · have hb := hbound _ k hk hsize fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp), hres p hp⟩
    change (fun p : ℕ => (1 : ℚ) / p) 3 +
      ∑ p ∈ n.primeFactors.erase 3, (1 : ℚ) / p < 4 * k at hb
    rw [add_sum_erase _ (fun p : ℕ => (1 : ℚ) / p) hthree] at hb
    have hge : n * (4 * k) ≤ ∑ p ∈ n.primeFactors, n / p := by rw [hsum]; omega
    have hgeq : (n : ℚ) * (4 * (k : ℚ)) ≤ ((∑ p ∈ n.primeFactors, n / p : ℕ) : ℚ) := by
      exact_mod_cast hge
    rw [cofactor_cast] at hgeq
    have hnq : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    exact (not_lt_of_ge hgeq) (mul_lt_mul_of_pos_left hb hnq)
  · exact hlarge n k hn hsq hthree hk (lt_of_not_ge hsize) hdiv
      (cofactor_mod_twenty_seven hn hthree hres (hstrong 3 hthree) hsum)
      (cofactor_card_mod_sixteen hsq hthree hdiv hres hsum) hres hstrong
      (fun _ hp _ hq => forbidden_dvd hn hstrong hp hq) hsum

end OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1
