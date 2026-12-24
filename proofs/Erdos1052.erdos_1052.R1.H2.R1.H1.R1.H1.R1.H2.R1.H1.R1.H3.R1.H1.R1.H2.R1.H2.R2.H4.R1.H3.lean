import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1
-- The class is empty, so A = 0 works: a is an odd multiple of 1096, so 2^1096 + 1 divides 2^a + 1.
-- Forced simple primes of n: 457024161409 (prime factor of 2^1096 + 1).
-- Contradiction: 257 divides 2 ^ 1096 + 1 and also 457024161409 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.
-- 457024161409 is certified prime by a Lucas certificate checked by the kernel (`luc`).

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

/-- Lucas test: `p + 1` is prime if `p` is the product of the primes in `l`, `a ^ p = 1` and
`a ^ (p / x) ≠ 1` for `x ∈ l` (powers by binary recursion, so that the kernel can check them). -/
theorem luc {p : ℕ} (a : ZMod (p + 1)) (l : List ℕ) (hl : ∀ x ∈ l, x.Prime)
    (h : p = l.prod ∧ npowBinRecAuto p a = 1 ∧ ∀ x ∈ l, npowBinRecAuto (p / x) a ≠ 1) :
    (p + 1).Prime := by
  have e (k) : a ^ k = npowBinRecAuto k a := by
    change npowRecAuto k a = _; rw [npowRec_eq_npowBinRec]
  refine lucas_primality _ a (by simpa [e] using h.2.1) fun q hq hd => ?_
  rw [Nat.add_sub_cancel, h.1, Prime.dvd_prod_iff hq.prime] at hd
  obtain ⟨x, hx, hqx⟩ := hd
  rw [Nat.add_sub_cancel, e, (Nat.prime_dvd_prime_iff_eq hq (hl x hx)).1 hqx]
  exact h.2.2 x hx

/-- `a` is not an odd multiple of `1096` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1096 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1096 + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
  have R (x : ℕ) (hx : (2 ^ 1096 + 1) % x = 0) : x ∣ 2 ^ m + 1 := (Nat.dvd_of_mod_eq_zero hx).trans hd
  have g := S2 457024161409 (luc 11 [2, 2, 2, 2, 2, 2, 2, 3, 19, 137, 457229] (by norm_num)
    (by decide +kernel)) (by norm_num) (by simp) (R _ (by decide +kernel))
  exact S4 257 (by norm_num) (by norm_num) (by simp) (R 257 (by decide +kernel)) _ g (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1.H3 := by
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
  exact OMA.Helpers.k_d1096 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1096) (by rwa [ha]))
