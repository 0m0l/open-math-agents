import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1
-- The class is empty, so A = 0 suffices: since padicValNat 2 n % 1048 = 524,
-- 2^524 + 1 divides 2^(padicValNat 2 n) + 1. The 16-digit prime p = 1271332666556177
-- divides 2^524 + 1, forcing p into the simple odd prime set P. Then 499 divides p + 1,
-- forcing 499 into P, and 5^2 = 25 divides 499 + 1 = 500, contradicting S6.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem lcert {p : ℕ} (a : ZMod p) (L : List ℕ) (h : p - 1 = L.prod) (h1 : a ^ (p - 1) = 1)
    (hL : ∀ q ∈ L, q.Prime) (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

private theorem prime_85962563 : Nat.Prime 85962563 :=
  lcert 2 [2, 7, 7, 877169] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

private theorem prime_3094652269 : Nat.Prime 3094652269 :=
  lcert 2 [2, 2, 3, 3, 85962563] (by norm_num) (by reduce_mod_char) (by simp [prime_85962563] <;> norm_num) (by simp; reduce_mod_char; decide)

private theorem prime_86650263533 : Nat.Prime 86650263533 :=
  lcert 2 [2, 2, 7, 3094652269] (by norm_num) (by reduce_mod_char) (by simp [prime_3094652269] <;> norm_num) (by simp; reduce_mod_char; decide)

private theorem prime_1271332666556177 : Nat.Prime 1271332666556177 :=
  lcert 3 [2, 2, 2, 2, 7, 131, 86650263533] (by norm_num) (by reduce_mod_char) (by simp [prime_86650263533] <;> norm_num) (by simp; reduce_mod_char; decide)

private theorem k_d524 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 524 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, S6, _, _⟩ := facts hP hK E
  have hdiv : 1271332666556177 ∣ 2 ^ 524 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    reduce_mod_char
  have gp : 1271332666556177 ∈ P :=
    S2 1271332666556177 prime_1271332666556177 (by norm_num) (hnz (by norm_num)) (hdiv.trans hd)
  have g499 : 499 ∈ P :=
    S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 1271332666556177 gp (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)

private theorem absurd_d524 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hcls : padicValNat 2 n % 1048 = 524) : False := by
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
  have hD : n.factorization 2 % (2 * 524) = 524 := by
    rw [ha]
    exact hcls
  exact k_d524 hP E (two_pow_add_one_dvd_of_odd_mul (d := 524) hD)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff => ?_⟩
  intro _ _ _ _ hcls
  intros
  exact (OMA.Helpers.absurd_d524 h hiff hcls).elim
