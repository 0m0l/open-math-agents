import OMAReductions.R_oeis_a254748_R2_H2_R1
import Mathlib

-- Credit: @pankajarm. Elimination of the remaining three-prime cases.

-- Geometric sum identity as in @hafidh561's R2, from Mathlib.
private lemma sum_aux (p a : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range (a+1), p^i) * (p - 1) + 1 = p * p^a := by
  have h := geom_sum_mul_of_one_le (x := p) hp (a+1)
  have h1 : 1 ≤ p^(a+1) := one_le_pow₀ hp
  rw [← pow_succ']
  omega

private lemma bounds_aux (r A B C X Y Z : ℕ)
    (hX : X * 2 + 1 = 3 * A) (hY : Y * 4 + 1 = 5 * B)
    (hZ : Z * (r-1) + 1 = r * C)
    (hr : r = 7 ∨ r = 11 ∨ r = 13)
    (ha : A = 9 ∨ 81 ≤ A) (hb : B = 5 ∨ 25 ≤ B) (hc : r^2 ≤ C)
    (he : X * Y * Z = 2 * (A * B * C)) : False := by
  have hp : 0 < A * B * C := by
    have h1 : 0 < A := by omega
    have h2 : 0 < B := by omega
    have h3 : 0 < C := by rcases hr with rfl|rfl|rfl <;> norm_num at hc <;> omega
    positivity
  by_cases h7 : r = 7
  · subst r
    have u : 13 * A ≤ 9 * X := by omega
    have v : 6 * B ≤ 5 * Y := by omega
    have w : 57 * C ≤ 49 * Z := by norm_num at hc hZ; omega
    linarith only [Nat.mul_le_mul (Nat.mul_le_mul u v) w, hp, he]
  have hZ' : 10 * Z ≤ 11 * C := by
    rcases hr with rfl|rfl|rfl <;> norm_num at hZ <;> omega
  rcases ha with h9|ha
  · have u : 9 * X ≤ 13 * A := by omega
    have v : 4 * Y ≤ 5 * B := by omega
    linarith only [Nat.mul_le_mul (Nat.mul_le_mul u v) hZ', hp, he]
  rcases hb with h5|hb
  · have u : 2 * X ≤ 3 * A := by omega
    have v : 5 * Y ≤ 6 * B := by omega
    linarith only [Nat.mul_le_mul (Nat.mul_le_mul u v) hZ', hp, he]
  have u : 121 * A ≤ 81 * X := by omega
  have v : 31 * B ≤ 25 * Y := by omega
  have w : 183 * C ≤ 169 * Z := by
    rcases hr with rfl|rfl|rfl <;> norm_num at hZ hc <;> omega
  linarith only [Nat.mul_le_mul (Nat.mul_le_mul u v) w, hp, he]

theorem OMA.solution : OMA.R_oeis_a254748_R2_H2_R1.H3 := by
  intro r a b c hr ha hb hc he
  have hro : Odd r := by rcases hr with rfl|rfl|rfl <;> decide
  have hodd : Odd (3^a * 5^b * r^c) :=
    ((Odd.pow (by decide : Odd (3:ℕ))).mul (Odd.pow (by decide : Odd (5:ℕ)))).mul (hro.pow)
  have h4 : ¬4 ∣ (∑ i ∈ Finset.range (a+1), 3^i) * (∑ i ∈ Finset.range (b+1), 5^i) *
      (∑ i ∈ Finset.range (c+1), r^i) := by
    rw [he]
    obtain ⟨k,hk⟩ := hodd
    omega
  have hA : 3^a = 9 ∨ 81 ≤ 3^a := by
    by_cases h : 4 ≤ a
    · exact Or.inr (Nat.pow_le_pow_right (by decide : 0 < 3) h)
    interval_cases a
    · exact absurd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) h4
    · exact Or.inl rfl
    · exact absurd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) h4
  have hB : 5^b = 5 ∨ 25 ≤ 5^b := by
    rcases eq_or_lt_of_le (show 1 ≤ b from hb) with rfl|hb
    · exact Or.inl rfl
    · exact Or.inr (Nat.pow_le_pow_right (by decide : 0 < 5) hb)
  have hc2 : 2 ≤ c := by
    by_contra! h
    have hc1 : c = 1 := by omega
    subst c
    rcases hr with rfl|rfl|rfl
    · exact h4 (dvd_mul_of_dvd_right (by decide) _)
    · exact h4 (dvd_mul_of_dvd_right (by decide) _)
    · have h7 : 7 ∣ 2 * (3^a * 5^b * 13^1) := by
        rw [← he]
        exact dvd_mul_of_dvd_right (by decide) _
      have hp : Nat.Prime 7 := by decide
      simp only [hp.dvd_mul, pow_one] at h7
      norm_num at h7
      rcases h7 with h7|h7
      · exact absurd (hp.dvd_of_dvd_pow h7) (by decide)
      · exact absurd (hp.dvd_of_dvd_pow h7) (by decide)
  have hr1 : 1 ≤ r := by omega
  exact bounds_aux r _ _ _ _ _ _ (sum_aux 3 a (by decide)) (sum_aux 5 b (by decide))
    (sum_aux r c hr1) hr hA hB (Nat.pow_le_pow_right hr1 hc2) he
