import OMAReductions.R_Erdos288_erdos_288_R3_H2_R4

namespace OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1

open OMA.E288R3H2A

def H1 : Prop :=
  ∀ x : ℕ, 25 ≤ x → ∃ q : ℕ, q.Prime ∧ x < q ∧ 5 * q ≤ 6 * x

/-- Every maximal prime power in an upper denominator is bounded by b. -/
def H2 : Prop :=
  ∀ a b c d N : ℕ, 1 ≤ a → a ≤ b → b < c → c ≤ d →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = (N : ℚ) →
    d - c + 1 < c → d - c < b - a → (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b)

theorem smooth_block : H2 := by
  intro a b c d N ha hab hbc hcd hs hc hl z hz p hp
  by_cases he : padicValNat p z = 0
  · rw [he, pow_zero]
    omega
  by_cases hbig : d - c < p ^ padicValNat p z
  · exact upper_ppow_factor_le (a := a) (N := N) ⟨ha, hab, hbc, hcd, hs⟩ hc hp
      (by omega) hz rfl hbig
  omega

/-- A sieve problem involving only the upper interval. A prime in the top
two fifths must occur, and a unique multiple must be congruent to -p mod p². -/
def H3 : Prop :=
  ∀ b c d : ℕ, 50 ≤ b → 2 * b < c → c ≤ d → 5 * d < 6 * c →
    d - c + 1 < b → (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    (∀ p : ℕ, p.Prime → 3 * b < 5 * p → p ≤ b →
      ∃ y ∈ Finset.Icc c d, p ∣ y ∧
        ((∀ z ∈ Finset.Icc c d, p ∣ z → z = y) → p ^ 2 ∣ p + y)) → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos288_erdos_288_R3_H2_R4.H2 := by
  intro hn hsm sieve a b c d N h hc hl hb hfar
  have ha' := OMA.E288R3H2D.OMA.E288R3H2DR2.a_le_of_two_b_lt_c h hc hb hfar hn
  have hd := d_lt_six_fifths_c h hc (by omega) hn
  obtain ⟨ha, hab, hbc, hcd, hs⟩ := h
  apply False.elim
  refine sieve b c d hb hfar hcd hd (by omega) (hsm a b c d N ha hab hbc hcd hs hc hl) ?_
  intro p hp htop hpb
  have hap : a ≤ p := by omega
  have hhalf : b < 2 * p := by omega
  obtain ⟨y, hy, hpy⟩ := exists_upper_multiple_of_band_prime
    (c := c) (d := d) (N := N) ⟨ha, hab, hbc, hcd, hs⟩ hp hap hpb hhalf
  exact ⟨y, hy, hpy, OMA.E288R3H2D.matched_square hp
    (N := N) ⟨ha, hab, hbc, hcd, hs⟩ hap hpb hhalf hy hpy⟩

end OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1
