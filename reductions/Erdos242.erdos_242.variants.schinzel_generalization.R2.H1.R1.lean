import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2

-- Reduction Erdos242.erdos_242.variants.schinzel_generalization.R2.H1.R1 of step Erdos242.erdos_242.variants.schinzel_generalization.R2.H1
-- Credit: @Genovia35 (family F1 from note #2268062 by @xup5)
-- The family F1 is proved here: if d ∣ p + 1, d < p + 1 and a ∣ p + d, put x = (p + d) / a and
-- t = (p + 1) / d ≥ 2; then a / p = 1 / x + 1 / (t x) + 1 / (t p x). Only the primes with no such d
-- remain: H1 is the residual for a = 4 (Erdős–Straus), H2 the residual for a ≥ 5.

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1

private lemma family_f1 {a p d : ℕ} (hp : 2 ≤ p) (hd : d ∣ p + 1) (hdlt : d < p + 1)
    (had : a ∣ p + d) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨t, ht⟩ := hd
  obtain ⟨x, hx⟩ := had
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; omega
    · exact h
  have ht2 : 2 ≤ t := by
    by_contra h
    have : t ≤ 1 := by omega
    have : d * t ≤ d := by nlinarith
    omega
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at hx; omega
    · exact h
  refine ⟨x, t * x, t * p * x, hx1, ?_, ?_, ?_⟩
  · nlinarith
  · have htx : 0 < t * x := by positivity
    calc t * x = t * x * 1 := by ring
      _ < t * x * p := by exact Nat.mul_lt_mul_of_pos_left (by omega) htx
      _ = t * p * x := by ring
  · have hx' : ((p : ℚ) + d) = a * x := by exact_mod_cast hx
    have ht' : ((p : ℚ) + 1) = d * t := by exact_mod_cast ht
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    have htq : (t : ℚ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    have htx : (t : ℚ) * x ≠ 0 := mul_ne_zero htq hxq
    have htpx : (t : ℚ) * p * x ≠ 0 := mul_ne_zero (mul_ne_zero htq hpq) hxq
    push_cast
    rw [div_add_div _ _ hxq htx, div_add_div _ _ (mul_ne_zero hxq htx) htpx,
      div_eq_div_iff hpq (mul_ne_zero (mul_ne_zero hxq htx) htpx)]
    linear_combination (-((x : ℚ) ^ 2 * t ^ 2 * p)) * hx' + (-((x : ℚ) ^ 2 * t * p)) * ht'

def H1 : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    (∀ d : ℕ, d ∣ p + 1 → d < p + 1 → ¬ 4 ∣ p + d) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ a : ℕ, 5 ≤ a → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    (∀ d : ℕ, d ∣ p + 1 → d < p + 1 → ¬ a ∣ p + d) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2.H1 := by
  intro h1 h2 a ha
  have hres : ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
      (∀ d : ℕ, d ∣ p + 1 → d < p + 1 → ¬ a ∣ p + d) →
      ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a / p : ℚ) = 1 / x + 1 / y + 1 / z := by
    by_cases ha4 : a = 4
    · subst ha4
      obtain ⟨P, hP⟩ := h1
      exact ⟨P, fun p hp hPp hnd => by simpa using hP p hp hPp hnd⟩
    · exact h2 a (by omega)
  obtain ⟨P, hP⟩ := hres
  refine ⟨P, fun p hp hPp => ?_⟩
  by_cases hd : ∃ d : ℕ, d ∣ p + 1 ∧ d < p + 1 ∧ a ∣ p + d
  · obtain ⟨d, hd1, hd2, hd3⟩ := hd
    exact family_f1 hp.two_le hd1 hd2 hd3
  · push_neg at hd
    exact hP p hp hPp fun d h1 h2 h3 => hd d h1 h2 h3

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1
