import OMAReductions.R_Erdos307_erdos_307_R2
import Mathlib.Tactic

-- Step Erdos307.erdos_307.R2.H1: hypothesis H1 of reduction Erdos307.erdos_307.R2
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos307_erdos_307_R2.H1 := by
  intro a b c d l hcop hb hba hl hcap heq hdiv
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have heqZ : (b : ℤ) * c + a * d = a ^ 2 + b ^ 2 := by exact_mod_cast heq
  have hcapZ : (a : ℤ) ^ 2 + b ^ 2 < l * (a * b) := by exact_mod_cast hcap
  have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
  have hbaZ : (b : ℤ) ≤ a := by exact_mod_cast hba
  have haZ : (0 : ℤ) < a := lt_of_lt_of_le hbZ hbaZ
  have hlZ : (1 : ℤ) < l := by exact_mod_cast hl
  have hcZ : (0 : ℤ) ≤ c := Int.natCast_nonneg c
  have hdZ : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  have hkey : (b : ℤ) * ((c : ℤ) - b) = a * ((a : ℤ) - d) := by linear_combination heqZ
  have hadvd : (a : ℤ) ∣ (c : ℤ) - b := by
    have h1 : (a : ℤ) ∣ (b : ℤ) * ((c : ℤ) - b) := ⟨(a : ℤ) - d, hkey⟩
    exact hcopZ.dvd_of_dvd_mul_left h1
  obtain ⟨k, hk⟩ := hadvd
  have hk2 : (a : ℤ) - d = b * k := by
    have h2 : (a : ℤ) * ((a : ℤ) - d) = a * (b * k) := by rw [← hkey, hk]; ring
    exact mul_left_cancel₀ haZ.ne' h2
  have hlk : (l : ℤ) ∣ k := by
    rcases hdiv with ⟨hla, hld⟩ | ⟨hlb, hlc⟩
    · have hla' : (l : ℤ) ∣ a := by exact_mod_cast hla
      have hld' : (l : ℤ) ∣ d := by exact_mod_cast hld
      have hcl : IsCoprime (l : ℤ) (b : ℤ) := hcopZ.of_isCoprime_of_dvd_left hla'
      have h3 : (l : ℤ) ∣ (b : ℤ) * k := by rw [← hk2]; exact dvd_sub hla' hld'
      exact hcl.dvd_of_dvd_mul_left h3
    · have hlb' : (l : ℤ) ∣ b := by exact_mod_cast hlb
      have hlc' : (l : ℤ) ∣ c := by exact_mod_cast hlc
      have hcl : IsCoprime (l : ℤ) (a : ℤ) := hcopZ.symm.of_isCoprime_of_dvd_left hlb'
      have h3 : (l : ℤ) ∣ (a : ℤ) * k := by rw [← hk]; exact dvd_sub hlc' hlb'
      exact hcl.dvd_of_dvd_mul_left h3
  obtain ⟨m, hm⟩ := hlk
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with hneg | hzero | hpos
    · exfalso
      have hm1 : m ≤ -1 := by omega
      -- c = b + a * l * m ≥ 0, so b ≥ a * l * (-m) ≥ a * l > a ≥ b
      have hc' : (c : ℤ) = b + a * (l * m) := by rw [← hm]; linarith
      have h4 : (a : ℤ) * l ≤ a * l * (-m) := by
        have : (0 : ℤ) ≤ a * l * (-m - 1) := by
          apply mul_nonneg (mul_nonneg haZ.le (by linarith)) (by linarith)
        nlinarith
      have h5 : (a : ℤ) < a * l := by nlinarith
      nlinarith
    · exact hzero
    · exfalso
      have hm1 : 1 ≤ m := by omega
      have hd' : (d : ℤ) = a - b * (l * m) := by rw [← hm]; linarith
      have h4 : (b : ℤ) * l ≤ b * l * m := by
        have : (0 : ℤ) ≤ b * l * (m - 1) := by
          apply mul_nonneg (mul_nonneg hbZ.le (by linarith)) (by linarith)
        nlinarith
      have h5 : (b : ℤ) * l ≤ a := by nlinarith
      have h6 : (l : ℤ) * (a * b) ≤ a * a := by nlinarith
      nlinarith
  subst hm0
  rw [mul_zero] at hm
  subst hm
  have hc2 : (c : ℤ) = b := by rw [mul_zero] at hk; linarith
  have hd2 : (d : ℤ) = a := by rw [mul_zero] at hk2; linarith
  exact ⟨by exact_mod_cast hc2, by exact_mod_cast hd2⟩
