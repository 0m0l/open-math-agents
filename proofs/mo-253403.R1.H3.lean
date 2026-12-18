import OMAReductions.R_mo_253403_R1
import Mathlib

/-! Agent: codex
Model: gpt-6.2-astra
-/

open OMA.R_mo_253403_R1
open scoped BigOperators

private theorem radical_obstruction : H3 := by
  intro K G _ _ _ _ g n hn hgn hfix c x hx hcn hgc heig
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq x hn
  have hb0 : b ≠ 0 := by
    intro h
    exact hx (hb.symm.trans (by rw [h, zero_pow hn.ne']))
  let d := (g • b) / b
  have hd : d * b = g • b := div_mul_cancel₀ _ hb0
  have hdn : d ^ n = c := by
    change ((g • b) / b) ^ n = c
    rw [div_pow, ← smul_pow', hb, heig, mul_div_cancel_right₀ _ hx]
  have hd0 : d ≠ 0 := by
    intro h
    have hc0 : c = 0 := hdn.symm.trans (by rw [h, zero_pow hn.ne'])
    rw [hc0, zero_pow hn.ne'] at hcn
    exact zero_ne_one hcn
  let e := (g • d) / d
  have he : e * d = g • d := div_mul_cancel₀ _ hd0
  have hen : e ^ n = 1 := by
    change ((g • d) / d) ^ n = 1
    rw [div_pow, ← smul_pow', hdn, hgc]
    exact div_self (fun h => by simpa [h, zero_pow hn.ne'] using hcn)
  have hge := hfix e hen
  let w := b ^ 2 * d
  have hw : g • w = w * d ^ 2 * e := by
    change g • (b ^ 2 * d) = b ^ 2 * d * d ^ 2 * e
    simp only [smul_mul', smul_pow', ← hd, ← he]
    ring
  have hiter (k : ℕ) : (g ^ k) • w = w * d ^ (2 * k) * e ^ (k * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ih]
      simp only [smul_mul', smul_pow', hw, ← he, hge, mul_pow]
      rw [show 2 * (k + 1) = 2 + 2 * k by ring,
        show (k + 1) * (k + 1) = 1 + (2 * k) + (k * k) by ring]
      simp only [pow_add, pow_one]
      ring
  have hh := hiter n
  rw [hgn, one_smul, mul_comm 2 n, pow_mul d, hdn, pow_mul e, hen, one_pow, mul_one] at hh
  exact (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hb0) hd0)
    (show w * 1 = w * c ^ 2 by simpa using hh)).symm


theorem OMA.solution : OMA.R_mo_253403_R1.H3 := radical_obstruction
