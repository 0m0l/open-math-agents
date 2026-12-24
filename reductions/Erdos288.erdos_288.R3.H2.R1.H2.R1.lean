import OMAReductions.R_Erdos288_erdos_288_R3_H2_R1

namespace OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1

open OMA.E288R3H2D

/-- A prime in the last third, a weaker interval estimate than Nagura. -/
def H1 : Prop := ∀ b : ℕ, 50 ≤ b → ∃ p : ℕ, p.Prime ∧ 2*b < 3*p ∧ p ≤ b

/-- Long upper intervals with equal denominators must contain a prime power
factor exceeding b. The length here exceeds two thirds of b. -/
def H2 : Prop :=
  ∀ a b c d : ℕ, 1 ≤ a → 50 ≤ b → b < c → 2*b ≤ d →
    2*b < 3*(d-c) → d-c < b-a →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹).den = (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹).den →
    ∃ z ∈ Finset.Icc c d, ∃ p : ℕ, p.Prime ∧ b < p ^ padicValNat p z

/-- In the shorter range, rule out simultaneous square congruences.
For each fixed lower interval and length the search for c is finite.
In particular a singleton has c equal to the lower denominator. -/
def H3 : Prop :=
  ∀ a b c d : ℕ, 1 ≤ a → 50 ≤ b → 3*a ≤ 2*b+1 → b < c → c ≤ d →
    2*b ≤ d → 3*(d-c) ≤ 2*b → d-c < b-a →
    c ≤ (d-c+1) * (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹).den →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹).den = (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹).den →
    (∃ p : ℕ, p.Prime ∧ 2*b < 3*p ∧ p ≤ b ∧ p*(p-1) ≤ d) →
    (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    ∃ p : ℕ, p.Prime ∧ a ≤ p ∧ p ≤ b ∧ b < 2*p ∧ d-c < p ∧
      ∀ y ∈ Finset.Icc c d, ¬ p^2 ∣ p+y

theorem main : H1 → H2 → H3 → OMA.R_Erdos288_erdos_288_R3_H2_R1.H2 := by
  intro primes wide narrow a b c d N h hc hl hb
  obtain ⟨ha, hab, hbc, hcd, hs⟩ := h
  by_contra! hd
  have den := den_eq_of_sol a b c d N ⟨ha, hab, hbc, hcd, hs⟩
  have smooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b := by
    intro z hz p hp
    by_contra! hbig
    have he : 1 ≤ padicValNat p z := by
      by_contra! he
      rw [show padicValNat p z = 0 by omega, pow_zero] at hbig
      omega
    exact hbig.not_ge (OMA.E288R3H2A.upper_ppow_factor_le
      (a := a) (b := b) (N := N) ⟨ha, hab, hbc, hcd, hs⟩ hc hp he hz rfl (by omega))
  by_cases hw : 2*b < 3*(d-c)
  · obtain ⟨z,hz,p,hp,hgt⟩ := wide a b c d ha hb hbc hd hw hl den
    exact hgt.not_ge (smooth z hz p hp)
  have ha0 : (0 : ℚ) < a := by exact_mod_cast ha
  have bound (u v : ℕ) (hu : a ≤ u) :
      (∑ x ∈ Finset.Icc u v, (x : ℚ)⁻¹) ≤ ((Finset.Icc u v).card : ℚ) * (a : ℚ)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => inv_anti₀ ha0
      (Nat.cast_le.mpr (hu.trans (Finset.mem_Icc.mp hx).1))
  have pos (u v : ℕ) (hu : a ≤ u) (hv : u ≤ v) :
      0 < ∑ x ∈ Finset.Icc u v, (x : ℚ)⁻¹ := by
    apply Finset.sum_pos _ ⟨u, Finset.mem_Icc.mpr ⟨le_rfl,hv⟩⟩
    intro x hx
    have hx0 := ha.trans (hu.trans (Finset.mem_Icc.mp hx).1)
    positivity
  have hac : a ≤ c := by omega
  have hn : 0 < (N : ℚ) := hs ▸ add_pos (pos a b le_rfl hab) (pos c d hac hcd)
  have hn' : 1 ≤ N := by exact_mod_cast hn
  have size : 3*a ≤ 2*b+1 := by
    have ht := add_le_add (bound a b le_rfl) (bound c d hac)
    rw [hs, ← add_mul, ← Nat.cast_add, ← div_eq_mul_inv] at ht
    have hq := (le_div_iff₀ ha0).mp (le_trans (show (1 : ℚ) ≤ N by exact_mod_cast hn') ht)
    rw [one_mul, Nat.cast_le, Nat.card_Icc, Nat.card_Icc] at hq
    omega
  have cover (p : ℕ) (hp : p.Prime) (hap : a ≤ p) (hpb : p ≤ b)
      (hbp : b < 2*p) (hg : d-c < p) :
      ∃ y ∈ Finset.Icc c d, p*(p-1) ≤ y ∧ p^2 ∣ p+y := by
    obtain ⟨y,hy,hpy⟩ := band_prime_covered (c := c) (d := d) (N := N) hp
      ⟨ha,hab,hbc,hcd,hs⟩ hap hpb hbp
    have uniq := (band_prime_covered_by_two (N := N) hp
      ⟨ha,hab,hbc,hcd,hs⟩ hap hpb hbp y hy hpy).resolve_right hg.not_ge
    exact ⟨y,hy, upper_multiple_ge_sq (N := N) hp ⟨ha,hab,hbc,hcd,hs⟩ hap hpb hbp hy hpy uniq,
      matched_square (N := N) hp ⟨ha,hab,hbc,hcd,hs⟩ hap hpb hbp hy hpy uniq⟩
  obtain ⟨q,hq,hq1,hq2⟩ := primes b hb
  obtain ⟨z,hz,hz1,_⟩ := cover q hq (by omega) hq2 (by omega) (by omega)
  obtain ⟨p,hp,hap,hpb,hbp,hg,fail⟩ := narrow a b c d ha hb size hbc hcd hd (by omega)
    hl (upper_le_L_den a b c d N ⟨ha,hab,hbc,hcd,hs⟩) den
    ⟨q,hq,hq1,hq2,hz1.trans (Finset.mem_Icc.mp hz).2⟩ smooth
  obtain ⟨y,hy,_,hmatch⟩ := cover p hp hap hpb hbp hg
  exact fail y hy hmatch

end OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1
