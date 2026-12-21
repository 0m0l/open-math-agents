import OMAReductions.R_Erdos1052_erdos_1052_R15
import Mathlib

/-!
Erdős 1052, reduction R15, hypothesis H1.
Part 1: induction on the minimum of `R` with the invariant `∏ ≤ 1 + 1 / m` for elements above `m`,
using `(1 + 1 / a ^ 2) * (1 + 1 / a) ≤ 1 + 1 / m` when `m < a`.
Part 2: each factor satisfies `1 + 1 / p ≤ w p * (351 / 350) ^ v₂(1 + p)` with
`w p = max 1 ((1 + 1 / p) / (351 / 350))`, which equals `1` for `p ≥ 350`; the remaining
finite product over the eligible primes below `350` is checked by kernel computation.
-/

open Finset

theorem A (R : Finset ℕ) (e : ℕ → ℕ) : ∀ m : ℕ, 6 ≤ m → (∀ q ∈ R, m < q ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / (q ^ e q : ℕ) : ℚ) ≤ 1 + 1 / m := by
  induction R using induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    intro m hm h
    have ⟨h1, h2⟩ := h a (mem_insert_self ..)
    have h3 : 6 ≤ a := by omega
    have := ih a h3 fun q hq => ⟨ha q hq, (h q (mem_insert_of_mem hq)).2⟩
    rw [prod_insert fun h => (ha a h).false]
    calc _ ≤ (1 + 1 / (a : ℚ) ^ 2) * (1 + 1 / a) := by
          gcongr
          exact_mod_cast Nat.pow_le_pow_right (by omega) h2
      _ ≤ _ := by
          field_simp
          nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast h1 : (m : ℚ) + 1 ≤ a)
            (by positivity : (0 : ℚ) ≤ a ^ 2 + a + 1)]

def w (p : ℕ) : ℚ := max 1 ((1 + 1 / p) / (351 / 350))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R15.H1 :=
  ⟨fun R e h => (A R e 6 le_rfl fun q hq => (h q hq).2).trans (by norm_num), fun S hS h => by
    have h0 p : (0 : ℚ) ≤ w p := zero_le_one.trans (le_max_left _ _)
    calc _ ≤ ∏ p ∈ S, (w p * (351 / 350) ^ (1 + p).factorization 2) := by
          refine prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
          have := (hS p hp).2.2.1
          exact ((div_le_iff₀ (by norm_num)).1 (le_max_right _ _)).trans
            (mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num)
              (Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)).ne') (h0 p))
      _ ≤ (∏ p ∈ range 350 with p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4, w p) * (351 / 350) ^ 33 := by
          rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← prod_filter_of_ne (s := S) (p := (· < 350))]
          · exact mul_le_mul (prod_le_prod_of_subset_of_one_le
              (fun p hp => by simp at hp ⊢; exact ⟨hp.2, hS p hp.1⟩) (fun p _ => h0 p)
                fun p _ _ => le_max_left _ _)
              (pow_le_pow_right₀ (by norm_num) h) (by positivity) (prod_nonneg fun p _ => h0 p)
          intro p _ hp
          contrapose! hp
          exact max_eq_left (div_le_one_of_le₀ (by linarith [one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp : (350 : ℚ) ≤ p)]) (by norm_num))
      _ < 80 / 51 := by decide +kernel⟩
