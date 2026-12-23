import OMAStatements.S_mo_472713
import Mathlib

namespace OMA.P_mo_472713

open Polynomial

private lemma quad_cube_coeffs {K : Type} [Field K] (b c : K) :
    let g : K[X] := X ^ 2 + C b * X + C c
    g.Monic ∧ g.natDegree = 2 ∧
    (g ^ 3).natDegree = 6 ∧
    (g ^ 3).coeff 6 = 1 ∧
    (g ^ 3).coeff 5 = 3 * b ∧
    (g ^ 3).coeff 4 = 3 * b ^ 2 + 3 * c := by
  intro g
  have hdeg1 : (C b * X + C c).natDegree < (X ^ 2 : K[X]).natDegree := by
    rw [natDegree_X_pow]
    have h1 : (C b * X).natDegree ≤ 1 := le_trans (natDegree_C_mul_le b X) (by simp)
    have h2 : (C c).natDegree = 0 := natDegree_C c
    have h3 := natDegree_add_le (C b * X) (C c)
    omega
  have hdeg1_deg : (C b * X + C c).degree < (X ^ 2 : K[X]).degree := by
    by_cases h0 : C b * X + C c = 0
    · rw [h0, degree_zero, degree_X_pow]; exact WithBot.bot_lt_coe 2
    · rw [degree_eq_natDegree h0, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by simpa [natDegree_X_pow] using hdeg1)
  have hmon : g.Monic := by
    have heq : g = X ^ 2 + (C b * X + C c) := by dsimp [g]; ring
    rw [heq]
    exact (monic_X_pow 2).add_of_left hdeg1_deg
  have hdeg : g.natDegree = 2 := by
    have heq : g = X ^ 2 + (C b * X + C c) := by dsimp [g]; ring
    rw [heq, natDegree_add_eq_left_of_natDegree_lt hdeg1, natDegree_X_pow]
  have hdeg3 : (g ^ 3).natDegree = 6 := by
    rw [hmon.natDegree_pow, hdeg]
  have hexp : g ^ 3 = X ^ 6 + C (3 * b) * X ^ 5 + C (3 * b ^ 2 + 3 * c) * X ^ 4 +
      C (b ^ 3 + 6 * b * c) * X ^ 3 + C (3 * b ^ 2 * c + 3 * c ^ 2) * X ^ 2 +
      C (3 * b * c ^ 2) * X + C (c ^ 3) := by
    dsimp [g]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  refine ⟨hmon, hdeg, hdeg3, ?_, ?_, ?_⟩
  · rw [hexp]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
  · rw [hexp]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
  · rw [hexp]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num

private lemma eq_quad_of_monic_deg_two {K : Type} [Field K] {g : K[X]}
    (hmon : g.Monic) (hdeg : g.natDegree = 2) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  ext n
  have hlead : g.coeff 2 = 1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  rcases n with _ | _ | _ | k
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow, hlead]
  · have hgt : g.natDegree < k + 3 := by omega
    have hg0 : g.coeff (k + 3) = 0 := coeff_eq_zero_of_natDegree_lt hgt
    simp [hg0, coeff_X_pow]

end OMA.P_mo_472713

theorem OMA.solution : type_of% @OMA.S_mo_472713.main := by
  intro K _ _ p hp_mon hp_deg
  set b : K := p.coeff 5 / 3
  set c : K := (p.coeff 4 - 3 * b ^ 2) / 3
  set g0 : Polynomial K := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have h3 : (3 : K) ≠ 0 := by norm_num
  obtain ⟨hg0_mon, hg0_deg, hg0_deg3, hg0_c6, hg0_c5, hg0_c4⟩ :=
    OMA.P_mo_472713.quad_cube_coeffs b c
  refine ⟨g0, ⟨hg0_mon, hg0_deg, ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Polynomial.coeff_sub]
    have hp6 : p.coeff 6 = 1 := by rw [← hp_deg]; exact hp_mon.leadingCoeff
    rcases (show N = 4 ∨ N = 5 ∨ N = 6 ∨ 6 < N by omega) with rfl | rfl | rfl | hgt
    · rw [hg0_c4]; dsimp [c]; field_simp; ring
    · rw [hg0_c5]; dsimp [b]; field_simp; ring
    · rw [hp6, hg0_c6, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < N),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [g0]; omega : (g0 ^ 3).natDegree < N), sub_self]
  · rintro g ⟨hg_mon, hg_deg, hdiff⟩
    have hg_eq := OMA.P_mo_472713.eq_quad_of_monic_deg_two hg_mon hg_deg
    obtain ⟨_, _, _, _, hc5, hc4⟩ :=
      OMA.P_mo_472713.quad_cube_coeffs (g.coeff 1) (g.coeff 0)
    have hsub5 : (p - g ^ 3).coeff 5 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (p - g ^ 3).natDegree < 5)
    have hsub4 : (p - g ^ 3).coeff 4 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (p - g ^ 3).natDegree < 4)
    rw [Polynomial.coeff_sub, hg_eq, hc5, sub_eq_zero] at hsub5
    rw [Polynomial.coeff_sub, hg_eq, hc4, sub_eq_zero] at hsub4
    have hb_eq : g.coeff 1 = b := by
      dsimp [b]
      rw [eq_div_iff h3]
      linear_combination -hsub5
    have hc_eq : g.coeff 0 = c := by
      dsimp [c]
      rw [eq_div_iff h3, ← hb_eq]
      linear_combination -hsub4
    rw [hg_eq, hb_eq, hc_eq]
