import OMAStatements.S_mo_247677
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

theorem OMA.solution : type_of% @OMA.S_mo_247677.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n i j hij ζ hζ s
    constructor
    · apply LinearMap.ext
      intro x
      ext k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, s, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hki : k = i
      · subst hki
        simp [hij.symm, mul_inv_cancel_left₀ hζ]
      · by_cases hkj : k = j
        · subst hkj
          simp [hki, inv_mul_cancel_left₀ hζ]
        · simp [hki, hkj]
    · intro x
      constructor
      · intro hx
        have hi := congr_fun hx i
        simpa [s] using hi.symm
      · intro hxi
        ext k
        simp only [s, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hki : k = i
        · subst hki
          simp [hxi]
        · by_cases hkj : k = j
          · subst hkj
            simp [hki, hxi, inv_mul_cancel_left₀ hζ]
          · simp [hki, hkj]
  · intro n i r η hηr hη1 t
    have ht_pow : ∀ (m : ℕ) (x : Fin n → ℂ) (k : Fin n),
        (t ^ m) x k = if k = i then η ^ m * x i else x k := by
      intro m
      induction m with
      | zero =>
        intro x k
        split_ifs with h <;> simp [h]
      | succ m ih =>
        intro x k
        rw [pow_succ']
        change t ((t ^ m) x) k = _
        simp only [t, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hki : k = i
        · subst hki
          rw [if_pos rfl, ih x k, if_pos rfl, if_pos rfl, pow_succ']
          ring
        · rw [if_neg hki, ih x k, if_neg hki, if_neg hki]
    constructor
    · apply LinearMap.ext
      intro x
      ext k
      rw [ht_pow r x k, hηr]
      split_ifs with h <;> simp [h]
    · intro x
      constructor
      · intro hx
        have hi := congr_fun hx i
        simp only [t, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte] at hi
        have hsub : (η - 1) * x i = 0 := by linear_combination hi
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hη1)
      · intro hxi
        ext k
        simp only [t, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hki : k = i
        · subst hki
          simp [hxi]
        · simp [hki]
  · intro ω hω s t
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      rw [h1] at hω
      norm_num at hω
    have hω2 : ω ^ 2 = -ω - 1 := by linear_combination hω
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ, pow_succ, pow_one]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [s]
      linear_combination (ω - 1) * hω
    · rw [pow_succ, pow_succ, pow_one]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;>
        (simp [t]; ring_nf; try simp only [hω3, hω2]; ring)
    · intro hs1
      have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hs1
      simp [s] at h11
      exact hω_ne1 h11
    · intro ht1
      have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) ht1
      simp [t] at h01
      exact hω_ne1 (sub_eq_zero.mp h01).symm
    · ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        (simp [s, t]; ring_nf; try simp only [hω3, hω2]; ring)
    · intro v
      constructor
      · intro hv
        have h1 := congr_fun hv 1
        simp only [s, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add] at h1
        have hsub : (ω - 1) * v 1 = 0 := by linear_combination h1
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω_ne1)
      · intro hv1
        ext i
        fin_cases i <;> simp [s, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]
    · intro v
      constructor
      · intro hv
        have h0 := congr_fun hv 0
        simp only [t, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        have hsub : (1 - ω) * (v 1 - 2 * v 0) = 0 := by linear_combination 3 * h0
        have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr hω_ne1.symm
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h1ω)
      · intro hv1
        ext i
        fin_cases i <;>
          simp [t, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1] <;>
          ring
