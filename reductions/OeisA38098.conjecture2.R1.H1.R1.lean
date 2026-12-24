import OMAReductions.R_OeisA38098_conjecture2_R1

-- Reduction OeisA38098.conjecture2.R1.H1.R1 of step OeisA38098.conjecture2.R1.H1
-- Credit: @PetrouilFan
--
-- H1 (injectivity of m ↦ π(m²)/m² over ℚ) splits by gcd structure:
--   * the coprime case is PROVED here: if Nat.Coprime m n and the ratios are equal,
--     cross-multiplication gives m² ∣ π(m²)·n², coprimality gives m² ∣ π(m²),
--     impossible for m ≥ 2 because π(m²) < m²; symmetrically n = 1;
--   * H1: non-coprime with one index dividing the other (the a = 1 shape:
--     π(d²b²) = b²·π(d²));
--   * H2: non-coprime and neither divides the other (the genuinely open tail).

namespace OMA.R_OeisA38098_conjecture2_R1_H1_R1

open OMA.R_OeisA38098_conjecture2_R1

/-- Non-coprime case where one index divides the other. -/
def H1 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ¬ Nat.Coprime m n → (m ∣ n ∨ n ∣ m) →
    (Nat.primeCounting (m ^ 2) : ℚ) / (m ^ 2 : ℚ) =
    (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ) → m = n

/-- Non-coprime case where neither index divides the other. -/
def H2 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ¬ Nat.Coprime m n → ¬ m ∣ n → ¬ n ∣ m →
    (Nat.primeCounting (m ^ 2) : ℚ) / (m ^ 2 : ℚ) =
    (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ) → m = n

/-- π(k²) < k² for k ≥ 1. -/
lemma primeCounting_sq_lt (k : ℕ) (hk : 1 ≤ k) : Nat.primeCounting (k ^ 2) < k ^ 2 := by
  have hcard : Nat.primeCounting (k ^ 2) = (Nat.primesLE (k ^ 2)).card :=
    (Nat.primesLE_card_eq_primeCounting (k ^ 2)).symm
  rw [hcard]
  have hsub : Nat.primesLE (k ^ 2) ⊆ Finset.Icc 2 (k ^ 2) := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
  have h1 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
  calc (Nat.primesLE (k ^ 2)).card ≤ (Finset.Icc 2 (k ^ 2)).card := Finset.card_le_card hsub
    _ = k ^ 2 - 1 := by simp
    _ < k ^ 2 := by omega

/-- If k ≥ 1 and k² ∣ π(k²) then k = 1. -/
lemma eq_one_of_dvd (k : ℕ) (hk : 1 ≤ k) (h : k ^ 2 ∣ Nat.primeCounting (k ^ 2)) : k = 1 := by
  have hlt := primeCounting_sq_lt k hk
  rcases Nat.eq_zero_or_pos (Nat.primeCounting (k ^ 2)) with h0 | hpos
  · have hle : k ^ 2 ≤ 1 := Nat.primeCounting_eq_zero_iff.mp h0
    have hk2 : k ^ 2 = 1 := le_antisymm hle (Nat.one_le_pow 2 k hk)
    nlinarith
  · exact absurd (Nat.le_of_dvd hpos h) (not_le.mpr hlt)

/-- Cross-multiplied integer form of the rational equality. -/
lemma cross (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : (Nat.primeCounting (m ^ 2) : ℚ) / (m ^ 2 : ℚ) =
      (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ)) :
    Nat.primeCounting (m ^ 2) * n ^ 2 = Nat.primeCounting (n ^ 2) * m ^ 2 := by
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  have hm0 : (m ^ 2 : ℚ) ≠ 0 := by simpa using pow_ne_zero 2 hmq
  have hn0 : (n ^ 2 : ℚ) ≠ 0 := by simpa using pow_ne_zero 2 hnq
  have h' := h
  rw [div_eq_div_iff hm0 hn0] at h'
  exact_mod_cast h'

/-- In the coprime case, m² divides π(m²). -/
lemma dvd_of_coprime (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n)
    (h : (Nat.primeCounting (m ^ 2) : ℚ) / (m ^ 2 : ℚ) =
      (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ)) :
    m ^ 2 ∣ Nat.primeCounting (m ^ 2) := by
  have hx := cross m n hm hn h
  have hcop' : Nat.Coprime (m ^ 2) (n ^ 2) := by simpa using hcop
  have hdvd : m ^ 2 ∣ Nat.primeCounting (m ^ 2) * n ^ 2 :=
    ⟨Nat.primeCounting (n ^ 2), by rw [hx, mul_comm]⟩
  exact hcop'.dvd_of_dvd_mul_right hdvd

/-- The coprime case of injectivity. -/
theorem coprime_injective (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n)
    (h : (Nat.primeCounting (m ^ 2) : ℚ) / (m ^ 2 : ℚ) =
      (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ)) :
    m = n := by
  have hm1 : m = 1 := eq_one_of_dvd m hm (dvd_of_coprime m n hm hn hcop h)
  have hn1 : n = 1 := eq_one_of_dvd n hn (dvd_of_coprime n m hn hm hcop.symm h.symm)
  rw [hm1, hn1]

theorem main : H1 → H2 → OMA.R_OeisA38098_conjecture2_R1.H1 := by
  intro h1 h2 m n hm hn h
  by_cases hc : Nat.Coprime m n
  · exact coprime_injective m n hm hn hc h
  · by_cases hd : m ∣ n ∨ n ∣ m
    · exact h1 m n hm hn hc hd h
    · push_neg at hd
      exact h2 m n hm hn hc hd.1 hd.2 h

end OMA.R_OeisA38098_conjecture2_R1_H1_R1
