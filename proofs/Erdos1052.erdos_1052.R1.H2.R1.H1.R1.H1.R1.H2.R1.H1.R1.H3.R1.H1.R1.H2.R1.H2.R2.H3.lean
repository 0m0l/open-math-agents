import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 664, so 2^664 + 1 divides 2^a + 1.
-- Forced simple primes of n: 43 <- 257 (prime factor of 2^664 + 1); 12062621 <- 3508428556083287152033 (prime factor of 2^664 + 1).
-- Contradiction: 11 divides both 43 + 1 and 12062621 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

private theorem lucas_certificate {p : ℕ} {a : ZMod p} {factors : List ℕ}
    (hprod : p - 1 = factors.prod) (horder : a ^ (p - 1) = 1)
    (hcheck : ∀ q ∈ factors, q.Prime ∧ a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p a horder
  intro q hq hdiv
  rw [hprod] at hdiv
  obtain ⟨r, hr, hdvd⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨hprime, hroot⟩ := hcheck r hr
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp hdvd]

private theorem prime_2607359 : Nat.Prime 2607359 := by
  refine lucas_certificate (a := (29 : ZMod 2607359))
    (factors := [2, 13, 17, 17, 347]) (by norm_num) ?_ ?_
  · change (29 : ZMod 2607359) ^ 2607358 = 1
    reduce_mod_char
  · intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> constructor
    all_goals first | (simp only [Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide) |
      norm_num

private theorem prime_15751691 : Nat.Prime 15751691 := by
  refine lucas_certificate (a := (2 : ZMod 15751691))
    (factors := [2, 5, 17, 92657]) (by norm_num) ?_ ?_
  · change (2 : ZMod 15751691) ^ 15751690 = 1
    reduce_mod_char
  · intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> constructor
    all_goals first | exact prime_2607359 | (simp only [Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide) |
      norm_num

private theorem prime_3508428556083287152033 : Nat.Prime 3508428556083287152033 := by
  refine lucas_certificate (a := (5 : ZMod 3508428556083287152033))
    (factors := [2, 2, 2, 2, 2, 3, 71, 83, 151, 2607359, 15751691]) (by norm_num) ?_ ?_
  · change (5 : ZMod 3508428556083287152033) ^ 3508428556083287152032 = 1
    reduce_mod_char
  · intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first | exact prime_2607359 | exact prime_15751691 | (simp only [Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide) |
      norm_num

/-- `a` is not an odd multiple of `664` when a power of `3` is the only repeated odd prime power. -/
theorem k_d664 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 664 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 664 = (2 ^ 200) ^ 3 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g257 : 257 ∈ P :=
    S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have g43 : 43 ∈ P :=
    S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
  have g3508428556083287152033 : 3508428556083287152033 ∈ P :=
    S2 3508428556083287152033 prime_3508428556083287152033 (by norm_num) (hnz (by norm_num)) (R 3508428556083287152033 (by norm_num))
  have g12062621 : 12062621 ∈ P :=
    S1 12062621 (by norm_num) (by norm_num) (hnz (by norm_num)) 3508428556083287152033 g3508428556083287152033 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 12062621 g12062621 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2.H3 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 664) = 664 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d664 hP E (two_pow_add_one_dvd_of_odd_mul (d := 664) hD)
