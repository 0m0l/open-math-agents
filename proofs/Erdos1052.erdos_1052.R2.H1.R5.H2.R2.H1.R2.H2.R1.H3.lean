import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R5.H2.R2.H1.R2.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R5.H2.R2.H1.R2.H2.R1
-- Credit: @gbkr

namespace Erdos1052Aux

theorem lte_bound (p x a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ 1 + x ^ a) :
    padicValNat p (1 + x ^ a) ≤ padicValNat p (x ^ (p - 1) - 1) + padicValNat p a := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hnd2 : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega
  have ha : a ≠ 0 := by
    rintro rfl
    exact hnd2 (by simpa using h)
  have hpx : ¬ p ∣ x := fun hd => by
    have h1 : p ∣ x ^ a := dvd_pow hd ha
    have h2 : p ∣ 1 := (Nat.dvd_add_left h1).mp h
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  have hx2 : 2 ≤ x := by
    by_contra hlt
    have hx : x = 0 ∨ x = 1 := by omega
    rcases hx with rfl | rfl
    · exact hpx (dvd_zero p)
    · exact hnd2 (by simpa using h)
  obtain ⟨Y, hY⟩ : ∃ Y, x ^ a = Y + 1 := ⟨x ^ a - 1, by have := Nat.one_le_pow a x (by omega); omega⟩
  have hfac : 1 + x ^ a ∣ x ^ (2 * a) - 1 := by
    refine ⟨Y, ?_⟩
    rw [mul_comm 2 a, pow_mul, hY]
    have : (Y + 1) ^ 2 = (1 + (Y + 1)) * Y + 1 := by ring
    omega
  have h1 : p ∣ x ^ (2 * a) - 1 := dvd_trans h hfac
  have h2 : p ∣ x ^ (p - 1) - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hne : (x : ZMod p) ≠ 0 := fun h0 => hpx ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
  have hgpos : 0 < Nat.gcd (2 * a) (p - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have h3 : p ∣ x ^ Nat.gcd (2 * a) (p - 1) - 1 := by
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd h1 h2
  obtain ⟨n, hn⟩ := Nat.gcd_dvd_left (2 * a) (p - 1)
  have hn0 : n ≠ 0 := by rintro rfl; omega
  have hy1 : 1 < x ^ Nat.gcd (2 * a) (p - 1) := Nat.one_lt_pow hgpos.ne' (by omega)
  have hlte := padicValNat.pow_sub_pow hodd hy1 h3 (fun hd => hpx (hp.dvd_of_dvd_pow hd)) hn0
  rw [one_pow, ← pow_mul, ← hn] at hlte
  have mono : ∀ u v : ℕ, u ∣ v → v ≠ 0 → padicValNat p u ≤ padicValNat p v := fun u v huv hv =>
    (padicValNat_dvd_iff_le hv).mp (dvd_trans pow_padicValNat_dvd huv)
  have hbig : x ^ (2 * a) - 1 ≠ 0 := by
    have : 1 < x ^ (2 * a) := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hbig2 : x ^ (p - 1) - 1 ≠ 0 := by
    have : 1 < x ^ (p - 1) := Nat.one_lt_pow (by omega) (by omega)
    omega
  have e1 := mono _ _ hfac hbig
  have e2 := mono _ _ (Nat.pow_sub_one_dvd_pow_sub_one x (Nat.gcd_dvd_right (2 * a) (p - 1))) hbig2
  have e3 : padicValNat p n ≤ padicValNat p a := by
    have h2a : padicValNat p (2 * a) = padicValNat p a := by
      rw [padicValNat.mul (by norm_num) ha, padicValNat.eq_zero_of_not_dvd hnd2, zero_add]
    rw [← h2a]
    exact mono _ _ ⟨Nat.gcd (2 * a) (p - 1), by rw [mul_comm n]; exact hn⟩ (by omega)
  omega

end Erdos1052Aux

open Erdos1052Aux in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1.H3 := by
  intro p q a hp hp2 _ h
  simp only [Nat.factorization_def _ hp]
  exact lte_bound p q a hp hp2 h
