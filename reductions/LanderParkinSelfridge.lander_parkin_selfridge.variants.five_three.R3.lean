import FormalConjectures.Wikipedia.LanderParkinAndSelfridgeConjecture

-- Reduction LanderParkinSelfridge.lander_parkin_selfridge.variants.five_three.R3 of Lander, Parkin, and Selfridge Conjecture (k=5, n=3, m=1)
-- Credit: @green-notes
-- Reduces x1^5 + x2^5 + x3^5 != y^5 to primitive strictly-ordered large solutions (H1), the two-equal-summands equation 2*x^5 + z^5 != y^5 (H2), and bounded small solutions y <= 40 (H3).

namespace OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R3

private lemma sort_three {a b c y : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : a ^ 5 + b ^ 5 + c ^ 5 = y ^ 5) :
    ∃ u v w : ℕ, 0 < u ∧ u ≤ v ∧ v ≤ w ∧ u ^ 5 + v ^ 5 + w ^ 5 = y ^ 5 := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact ⟨a, b, c, ha, hab, hbc, heq⟩
    · by_cases hac : a ≤ c
      · exact ⟨a, c, b, ha, hac, le_of_not_ge hbc, by linarith⟩
      · exact ⟨c, a, b, hc, le_of_not_ge hac, hab, by linarith⟩
  · by_cases hac : a ≤ c
    · exact ⟨b, a, c, hb, le_of_not_ge hab, hac, by linarith⟩
    · by_cases hbc : b ≤ c
      · exact ⟨b, c, a, hb, hbc, le_of_not_ge hac, by linarith⟩
      · exact ⟨c, b, a, hc, le_of_not_ge hbc, le_of_not_ge hab, by linarith⟩

private lemma reduce_primitive {u v w y : ℕ} (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w)
    (heq : u ^ 5 + v ^ 5 + w ^ 5 = y ^ 5) :
    ∃ a b c z : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < z ∧
      Nat.gcd a (Nat.gcd b c) = 1 ∧ a ^ 5 + b ^ 5 + c ^ 5 = z ^ 5 := by
  let g := Nat.gcd u (Nat.gcd v w)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hgu : g ∣ u := Nat.gcd_dvd_left u (Nat.gcd v w)
  have hgv : g ∣ v := dvd_trans (Nat.gcd_dvd_right u (Nat.gcd v w)) (Nat.gcd_dvd_left v w)
  have hgw : g ∣ w := dvd_trans (Nat.gcd_dvd_right u (Nat.gcd v w)) (Nat.gcd_dvd_right v w)
  have hgy5 : g ^ 5 ∣ y ^ 5 := by
    rw [← heq]
    exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hgu 5) (pow_dvd_pow_of_dvd hgv 5))
      (pow_dvd_pow_of_dvd hgw 5)
  have hgy : g ∣ y := (Nat.pow_dvd_pow_iff (by norm_num : 5 ≠ 0)).mp hgy5
  obtain ⟨a, ha_eq⟩ := hgu
  obtain ⟨b, hb_eq⟩ := hgv
  obtain ⟨c, hc_eq⟩ := hgw
  obtain ⟨z, hz_eq⟩ := hgy
  have ha_pos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by omega
    rw [ha0, mul_zero] at ha_eq
    omega
  have hab : a ≤ b := by nlinarith
  have hbc : b ≤ c := by nlinarith
  have hsum : a ^ 5 + b ^ 5 + c ^ 5 = z ^ 5 := by
    have hmul : g ^ 5 * (a ^ 5 + b ^ 5 + c ^ 5) = g ^ 5 * z ^ 5 := by
      calc
        g ^ 5 * (a ^ 5 + b ^ 5 + c ^ 5)
            = (g * a) ^ 5 + (g * b) ^ 5 + (g * c) ^ 5 := by ring
        _ = u ^ 5 + v ^ 5 + w ^ 5 := by rw [← ha_eq, ← hb_eq, ← hc_eq]
        _ = y ^ 5 := heq
        _ = (g * z) ^ 5 := by rw [← hz_eq]
        _ = g ^ 5 * z ^ 5 := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 5) hmul
  have hcz : c < z := by
    by_contra hle
    have hzc : z ≤ c := le_of_not_gt hle
    have hpow : z ^ 5 ≤ c ^ 5 := Nat.pow_le_pow_left hzc 5
    have ha5 : 0 < a ^ 5 := pow_pos ha_pos 5
    omega
  have hgcd : Nat.gcd a (Nat.gcd b c) = 1 := by
    have hmul_gcd : g * Nat.gcd a (Nat.gcd b c) = g := by
      calc
        g * Nat.gcd a (Nat.gcd b c)
            = Nat.gcd (g * a) (g * Nat.gcd b c) := (Nat.gcd_mul_left g a (Nat.gcd b c)).symm
        _ = Nat.gcd (g * a) (Nat.gcd (g * b) (g * c)) := by rw [← Nat.gcd_mul_left]
        _ = g := by rw [← ha_eq, ← hb_eq, ← hc_eq]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul_gcd)
  exact ⟨a, b, c, z, ha_pos, hab, hbc, hcz, hgcd, hsum⟩

def H1 : Prop :=
  ∀ x₁ x₂ x₃ y : ℕ, 0 < x₁ → x₁ < x₂ → x₂ < x₃ → x₃ < y →
    Nat.gcd x₁ (Nat.gcd x₂ x₃) = 1 → 40 < y →
    x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5

def H2 : Prop :=
  ∀ x z y : ℕ, 0 < x → 0 < z → 0 < y →
    Nat.gcd x z = 1 →
    2 * x ^ 5 + z ^ 5 ≠ y ^ 5

def H3 : Prop :=
  ∀ x₁ x₂ x₃ y : ℕ, 0 < x₁ → x₁ < x₂ → x₂ < x₃ → x₃ < y →
    y ≤ 40 →
    x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5

theorem main : H1 → H2 → H3 →
    type_of% @LanderParkinSelfridge.lander_parkin_selfridge.variants.five_three := by
  intro h1 h2 h3 x₁ x₂ x₃ y hx₁ hx₂ hx₃ hy heq
  obtain ⟨u, v, w, hu, huv, hvw, heq1⟩ := sort_three hx₁ hx₂ hx₃ heq
  obtain ⟨a, b, c, z, ha, hab, hbc, hcz, hgcd, heq2⟩ := reduce_primitive hu huv hvw heq1
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hz : 0 < z := lt_trans hc hcz
  by_cases heq_ab : a = b
  · subst heq_ab
    have hcop : Nat.gcd a c = 1 := by
      rwa [← Nat.gcd_assoc, Nat.gcd_self] at hgcd
    exact h2 a c z ha hc hz hcop (by linarith)
  · by_cases heq_bc : b = c
    · subst heq_bc
      have hcop : Nat.gcd b a = 1 := by
        rw [Nat.gcd_comm]
        rwa [Nat.gcd_self] at hgcd
      exact h2 b a z hb ha hz hcop (by linarith)
    · have hab' : a < b := lt_of_le_of_ne hab heq_ab
      have hbc' : b < c := lt_of_le_of_ne hbc heq_bc
      by_cases hbig : 40 < z
      · exact h1 a b c z ha hab' hbc' hcz hgcd hbig heq2
      · exact h3 a b c z ha hab' hbc' hcz (le_of_not_gt hbig) heq2

end OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R3
