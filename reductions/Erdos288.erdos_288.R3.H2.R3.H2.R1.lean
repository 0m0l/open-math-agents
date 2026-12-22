import OMAReductions.R_Erdos288_erdos_288_R3_H2_R3

namespace OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1

/-- The tail of the prime interval estimate of ratio 3/2. -/
def H1 : Prop :=
  ∀ b : ℕ, 65789 ≤ b → ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ 2 * b < 3 * p

/-- In a long interval beyond twice the cutoff, some exact prime power exceeds it. -/
def H2 : Prop :=
  ∀ b c d : ℕ, 50 ≤ b → 2 * b < c → c ≤ d → d - c < b →
    2 * b ≤ 3 * (d - c) →
    ∃ z ∈ Finset.Icc c d, ∃ p : ℕ, p.Prime ∧ b < p ^ padicValNat p z

/-- Short runs of divisors of lcm(1,...,b) above the quadratic threshold
must miss at least one of the specified residue classes. -/
def H3 : Prop :=
  ∀ b c d : ℕ, 50 ≤ b → 2 * b < c → c ≤ d → 3 * (d - c) < 2 * b →
    2 * b * (2 * b - 3) ≤ 9 * d →
    (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ 2 * b < 3 * p ∧
      ∀ y ∈ Finset.Icc c d, ¬ p ^ 2 ∣ p + y

theorem main : H1 → H2 → H3 → OMA.R_Erdos288_erdos_288_R3_H2_R3.H2 := by
  intro tail long short a b c d N sol hc gap hb sep
  have orig := sol
  obtain ⟨ha, hab, hbc, hcd, eq⟩ := orig
  exfalso
  have smooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b := by
    intro z hz p hp
    by_contra! big
    have pos : 1 ≤ padicValNat p z := by
      by_contra! h
      rw [show padicValNat p z = 0 by omega, pow_zero] at big
      omega
    exact big.not_ge (E288R3H2A.upper_ppow_factor_le sol hc hp pos hz rfl (by omega))
  have small : 3 * (d - c) < 2 * b := by
    by_contra! h
    obtain ⟨z, hz, p, hp, bad⟩ := long b c d hb sep hcd (by omega) h
    exact bad.not_ge (smooth z hz p hp)
  have start : 3 * a ≤ 2 * b := by
    by_contra! h
    have low := Erdos288.H_le_card_div a b ha
    have high := Erdos288.H_le_card_div c d (by omega)
    have l : ((b + 1 - a : ℕ) : ℚ) / a < 2 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show (b + 1 - a) * 3 < 2 * a by omega)
    have u : ((d + 1 - c : ℕ) : ℚ) / c < 1 / 3 := by
      rw [div_lt_div_iff₀ (by exact_mod_cast (show 0 < c by omega)) (by norm_num)]
      exact_mod_cast (show (d + 1 - c) * 3 < 1 * c by omega)
    have npos : (0 : ℚ) < N := by
      rw [← eq]
      exact add_pos (Erdos288.H_pos_nl2 a b ha hab) (Erdos288.H_pos_nl2 c d (by omega) hcd)
    have n : 0 < N := by exact_mod_cast npos
    have one : (1 : ℚ) ≤ N := by exact_mod_cast n
    linarith
  have cover : ∀ p : ℕ, p.Prime → p ≤ b → 2 * b < 3 * p →
      ∃ y ∈ Finset.Icc c d, p ∣ y ∧ p ^ 2 ∣ p + y := by
    intro p hp pb band
    obtain ⟨y, hy, py⟩ := E288R3H2A.exists_upper_multiple_of_band_prime sol hp
      (by omega) pb (by omega)
    refine ⟨y, hy, py, E288R3H2D.matched_square hp sol (by omega) pb (by omega) hy py ?_⟩
    intro z hz pz
    by_contra ne
    have := E288R3H2A.two_multiples_gap hp hz hy pz py ne
    omega
  obtain ⟨q, hq, qb, band⟩ : ∃ q : ℕ, q.Prime ∧ q ≤ b ∧ 2 * b < 3 * q := by
    by_cases h : b < 65789
    · exact Erdos288NL2.small_prime b (by omega) h
    · exact tail b (by omega)
  obtain ⟨x, hx, qx, sq⟩ := cover q hq qb band
  have bound := E288R3H2A.d_ge_of_sq_dvd hq hx qx sq
  have quad : 2 * b * (2 * b - 3) ≤ 9 * d := by
    calc
      _ ≤ 3 * q * (3 * (q - 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 9 * (q * (q - 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ bound
  obtain ⟨p, hp, pb, top, miss⟩ := short b c d hb sep hcd small quad smooth
  obtain ⟨y, hy, _, div⟩ := cover p hp pb top
  exact miss y hy div

end OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1
