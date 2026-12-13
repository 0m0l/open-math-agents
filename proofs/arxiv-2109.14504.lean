import OMAStatements.S_arxiv_2109_14504
import Mathlib

open OMA.S_arxiv_2109_14504
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14504.main := by
  intro m n K N q CK CX hCK hCX hsym hsum hq0 hqhom hqtri
  have hqneg : ∀ x, q (-x) = q x := by
    intro x
    have := hqhom (-1 : ℝ) x
    simpa using this
  have hCX_ne0 : (CX : ℝ≥0∞) ≠ 0 := by exact_mod_cast hCX.ne'
  have hCX_ne_top : (CX : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  constructor
  · rw [ENNReal.inv_mul_le_iff hCX_ne0 hCX_ne_top]
    unfold sectionRadius recoveryError
    rw [ENNReal.mul_iInf_of_ne hCX_ne0 hCX_ne_top]
    refine le_iInf fun φ => ?_
    refine iSup₂_le fun x hx => ?_
    have hxK : x ∈ K := hx.1
    have hxker : N x = 0 := hx.2
    have hnxK : -x ∈ K := hsym x hxK
    have h2x : (2 : ℝ) • x = (x - φ (N x)) + -((-x) - φ (N (-x))) := by
      rw [map_neg, hxker, neg_zero]
      ext i; simp; ring
    have hq2x : (2 : ℝ≥0) * q x = q ((2 : ℝ) • x) := by
      rw [hqhom]; simp
    have hstep : (2 : ℝ≥0) * q x ≤ CX * (q (x - φ (N x)) + q ((-x) - φ (N (-x)))) := by
      rw [hq2x, h2x]
      have h := hqtri (x - φ (N x)) (-((-x) - φ (N (-x))))
      rwa [hqneg] at h
    set M : ℝ≥0∞ := ⨆ (y : V m) (_ : y ∈ K), (q (y - φ (N y)) : ℝ≥0∞)
    have h1 : (q (x - φ (N x)) : ℝ≥0∞) ≤ M := le_iSup₂_of_le x hxK le_rfl
    have h2 : (q ((-x) - φ (N (-x))) : ℝ≥0∞) ≤ M := le_iSup₂_of_le (-x) hnxK le_rfl
    have h2e : (2 : ℝ≥0∞) * (q x : ℝ≥0∞) ≤ (2 : ℝ≥0∞) * ((CX : ℝ≥0∞) * M) := by
      calc (2 : ℝ≥0∞) * (q x : ℝ≥0∞)
          = (((2 : ℝ≥0) * q x : ℝ≥0) : ℝ≥0∞) := by simp
        _ ≤ ((CX * (q (x - φ (N x)) + q ((-x) - φ (N (-x)))) : ℝ≥0) : ℝ≥0∞) := by
            exact_mod_cast hstep
        _ = (CX : ℝ≥0∞) * ((q (x - φ (N x)) : ℝ≥0∞) + (q ((-x) - φ (N (-x))) : ℝ≥0∞)) := by
            simp
        _ ≤ (CX : ℝ≥0∞) * (M + M) := by gcongr
        _ = (2 : ℝ≥0∞) * ((CX : ℝ≥0∞) * M) := by rw [two_mul, mul_add]
    calc (q x : ℝ≥0∞)
        = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * (q x : ℝ≥0∞)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * ((CX : ℝ≥0∞) * M)) := by gcongr
      _ = (CX : ℝ≥0∞) * M := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  · classical
    let φ : V n → V m := fun y =>
      if h : ∃ x ∈ K, N x = y then Classical.choose h else 0
    refine le_trans (iInf_le _ φ) ?_
    refine iSup₂_le fun x hxK => ?_
    have hex : ∃ w ∈ K, N w = N x := ⟨x, hxK, rfl⟩
    have hφ_def : φ (N x) = Classical.choose hex := dif_pos hex
    have hφK : φ (N x) ∈ K := hφ_def ▸ (Classical.choose_spec hex).1
    have hφN : N (φ (N x)) = N x := hφ_def ▸ (Classical.choose_spec hex).2
    obtain ⟨z, hzK, hz_eq⟩ := hsum x hxK (-(φ (N x))) (hsym _ hφK)
    have hsub_eq : x - φ (N x) = (CK : ℝ) • z := by
      rw [sub_eq_add_neg]; exact hz_eq
    have hzker : z ∈ (N.ker : Set (V m)) := by
      change N z = 0
      have hNz : (CK : ℝ) • N z = 0 := by
        rw [← map_smul, ← hsub_eq, map_sub, hφN, sub_self]
      have hCK_ne : (CK : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ (CK : ℝ) := by exact_mod_cast hCK
        linarith
      exact (smul_eq_zero.mp hNz).resolve_left hCK_ne
    have hqz : q (x - φ (N x)) = CK * q z := by
      rw [hsub_eq, hqhom]
      congr 1
      simp
    rw [hqz, ENNReal.coe_mul]
    have hle : (q z : ℝ≥0∞) ≤ sectionRadius K N q := le_iSup₂_of_le z ⟨hzK, hzker⟩ le_rfl
    gcongr
