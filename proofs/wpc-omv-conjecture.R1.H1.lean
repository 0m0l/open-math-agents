import OMAReductions.R_wpc_omv_conjecture_R1

/-!
Proves the first OMv reduction step: if no algorithm runs eventually within
`n ^ (3 - 1/(k+1))` for any `k`, then no algorithm runs within `C * n ^ (3 - ε)`.
Given `ε > 0`, pick `k` with `1/(k+1) < ε`; with gap `g = ε - 1/(k+1) > 0`, for
`n ≥ C ^ (1/g)` we have `C ≤ n ^ g`, so `C * n ^ (3 - ε) ≤ n ^ (3 - 1/(k+1))`.
-/

namespace OMAProofR1H1

open OMA.S_wpc_omv_conjecture

theorem key : OMA.R_wpc_omv_conjecture_R1.H1 := by
  intro h ε hε ⟨alg, T, C, hC, hT, hS⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  set g : ℝ := ε - 1 / ((k : ℝ) + 1) with hg
  have hgpos : 0 < g := by rw [hg]; linarith
  apply h k
  refine ⟨alg, T, ⌈C ^ g⁻¹⌉₊ + 1, ?_, hS⟩
  intro n hn
  have hn1 : (⌈C ^ g⁻¹⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hceil := Nat.le_ceil (C ^ g⁻¹)
  have hnpos : (0 : ℝ) < n := by
    have := Real.rpow_nonneg hC.le g⁻¹
    linarith
  have hnN : 0 < n := by exact_mod_cast hnpos
  have h1 := hT n hnN
  have hCn : C ≤ (n : ℝ) ^ g := by
    calc C = (C ^ g⁻¹) ^ g := (Real.rpow_inv_rpow hC.le hgpos.ne').symm
      _ ≤ (n : ℝ) ^ g := by
        apply Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) (by linarith) hgpos.le
  have hsplit : (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1)) = (n : ℝ) ^ g * (n : ℝ) ^ (3 - ε) := by
    rw [← Real.rpow_add hnpos]; congr 1; rw [hg]; ring
  rw [hsplit]
  calc (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε) := h1
    _ ≤ (n : ℝ) ^ g * (n : ℝ) ^ (3 - ε) :=
      mul_le_mul_of_nonneg_right hCn (Real.rpow_nonneg hnpos.le _)

end OMAProofR1H1

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1.H1 := OMAProofR1H1.key
