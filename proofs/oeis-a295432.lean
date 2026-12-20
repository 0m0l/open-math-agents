import OMAStatements.S_oeis_a295432
import Mathlib

namespace BalaDivisibility

open Nat

def lower (t : ℕ) := 2*(t/2)+t/3+t/12
def upper (t : ℕ) := t+t/4+t/6

-- Legendre's summand is periodic after the two sides are subtracted.
lemma table (t : ℕ) :
    lower t + (if t%12=1 ∨ t%12=5 ∨ t%12=7 ∨ t%12=8 ∨ t%12=9 ∨ t%12=11
               then 1 else 0) = upper t := by
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 12 ∧ t = b+12*a :=
    ⟨t/12, t%12, mod_lt _ (by decide), (mod_add_div t 12).symm⟩
  interval_cases b <;> simp [lower, upper, add_mul_div_left,
    add_mul_mod_self_left] <;> omega

lemma floor_scale (c k n q : ℕ) (hc : 0 < c) (hck : c*k = 12) :
    12*n/q/c = k*n/q := by
  rw [← hck, mul_assoc, Nat.div_div_eq_div_mul, mul_comm q c,
    Nat.mul_div_mul_left _ _ hc]

lemma strict_factorial (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    (p-1)*m.factorial.factorization p < m := by
  have h := sub_one_mul_factorization_factorial (n := m) hp
  have last := getLast_digit_ne_zero p hm.ne'
  have mem := List.getLast_mem (l := p.digits m) (Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne')
  have le := List.le_sum_of_mem (by simp) mem
  omega

end BalaDivisibility

open BalaDivisibility Nat Finset List

theorem OMA.solution : type_of% @OMA.S_oeis_a295432.main := by
  intro n hn
  have positiveFactor : 0 < 12*n-1 := by omega
  apply (factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [factorization_mul, Finsupp.add_apply]
    by_cases h2 : p = 2
    · subst p
      rw [factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 6*n+1),
        factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 12*n-1),
        show (6 : ℕ).factorization 2 = 1 by decide +kernel]
      have h12 := factorization_factorial_mul (n := 6*n) prime_two
      have h6 := factorization_factorial_mul (n := 3*n) prime_two
      have h4 := factorization_factorial_mul (n := 2*n) prime_two
      have h := strict_factorial 2 n prime_two hn
      norm_num [← mul_assoc] at h12 h6 h4 h
      omega
    by_cases h3 : p = 3
    · subst p
      rw [factorization_eq_zero_of_not_dvd (by omega : ¬3 ∣ 6*n+1),
        factorization_eq_zero_of_not_dvd (by omega : ¬3 ∣ 12*n-1),
        show (6 : ℕ).factorization 3 = 1 by decide +kernel]
      have h12 := factorization_factorial_mul (n := 4*n) prime_three
      have h6 := factorization_factorial_mul (n := 2*n) prime_three
      have h3 := factorization_factorial_mul (n := n) prime_three
      have h := strict_factorial 3 (2*n) prime_three (by omega)
      norm_num [← mul_assoc] at h12 h6 h3 h
      omega
    have h6 : ¬p ∣ 6 := fun h => by
      have := le_of_dvd (by norm_num) h
      interval_cases p <;> norm_num at *
    rw [factorization_eq_zero_of_not_dvd h6, zero_add]
    have bound (k : ℕ) (hk : k ≤ 12*n+1) : log p k < 12*n+2 :=
      (log_le_self p k).trans_lt (by omega)
    have val (k : ℕ) (hk : 0 < k) (hle : k ≤ 12*n+1) :
        k.factorization p = ∑ i ∈ Ico 1 (12*n+2), if p^i ∣ k then 1 else 0 := by
      rw [factorization_eq_card_pow_dvd_of_lt hp hk
        (lt_pow_of_log_lt hp.one_lt (bound k hle))]
      simp [sum_boole]
    rw [val (6*n+1) (by omega) (by omega), val (12*n-1) (by omega) (by omega)]
    simp only [factorization_factorial hp (bound (6*n) (by omega)),
      factorization_factorial hp (bound (4*n) (by omega)),
      factorization_factorial hp (bound n (by omega)),
      factorization_factorial hp (bound (12*n) (by omega)),
      factorization_factorial hp (bound (3*n) (by omega)),
      factorization_factorial hp (bound (2*n) (by omega)), ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hq := one_lt_pow₀ hp.one_lt (by have := (Finset.mem_Ico.mp hi).1; omega : i ≠ 0)
    generalize p^i = q at hq ⊢
    have h := table (12*n/q)
    unfold lower upper at h
    rw [floor_scale 2 6 n q (by decide) (by decide),
        floor_scale 3 4 n q (by decide) (by decide),
        floor_scale 12 1 n q (by decide) (by decide),
        floor_scale 4 3 n q (by decide) (by decide),
        floor_scale 6 2 n q (by decide) (by decide), one_mul] at h
    by_cases h₁ : q ∣ 6*n+1
    · have h₂ : ¬q ∣ 12*n-1 := fun h₂ => by
        have h3 : q ∣ 3 := by
          rw [show 3 = 2*(6*n+1)-(12*n-1) by omega]
          exact dvd_sub (dvd_mul_of_dvd_right h₁ 2) h₂
        have := le_of_dvd (by decide : 0 < 3) h3
        interval_cases q <;> omega
      obtain ⟨k, hk⟩ := id h₁
      have dk : k ∣ 6*n+1 := ⟨q, by rw [hk, mul_comm]⟩
      have h2 : ¬2 ∣ k := fun h => (by omega : ¬2 ∣ 6*n+1) (h.trans dk)
      have h3 : ¬3 ∣ k := fun h => (by omega : ¬3 ∣ 6*n+1) (h.trans dk)
      have ht : 12*n/q + 1 = 2*k := by
        apply le_antisymm
        · apply succ_le_of_lt
          apply (div_lt_iff_lt_mul (by omega : 0 < q)).2
          nlinarith [hk]
        · rw [← add_div_right _ (by omega : 0 < q)]
          exact (le_div_iff_mul_le (by omega)).2 (by nlinarith [hk])
      simp only [if_pos h₁, if_neg h₂]
      split_ifs at h <;> omega
    · by_cases h₂ : q ∣ 12*n-1
      · obtain ⟨k, hk⟩ := id h₂
        have dk : k ∣ 12*n-1 := ⟨q, by rw [hk, mul_comm]⟩
        have h2 : ¬2 ∣ k := fun h => (by omega : ¬2 ∣ 12*n-1) (h.trans dk)
        have h3 : ¬3 ∣ k := fun h => (by omega : ¬3 ∣ 12*n-1) (h.trans dk)
        have he : 12*n = q*k+1 := by omega
        have ht : 12*n/q = k := by
          apply le_antisymm
          · apply le_of_lt_succ
            apply (div_lt_iff_lt_mul (by omega : 0 < q)).2
            nlinarith [he]
          · apply (le_div_iff_mul_le (by omega : 0 < q)).2
            nlinarith [he]
        simp only [if_neg h₁, if_pos h₂]
        split_ifs at h <;> omega
      · simp only [if_neg h₁, if_neg h₂]
        split_ifs at h <;> omega
  · simp [factorization_eq_zero_of_not_prime _ hp]
