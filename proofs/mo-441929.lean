import OMAStatements.S_mo_441929
import Mathlib

open OMA.S_mo_441929

theorem OMA.solution : type_of% @OMA.S_mo_441929.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) General Kähler triple identities
    intro n ω J hskew hJ2 hsym
    dsimp only
    intro u v
    have h1 : ω u (J (J v)) = -ω u v := by rw [hJ2 v, map_neg]
    have hJuJv : ω (J u) (J v) = ω u v := by
      calc ω (J u) (J v) = ω v (J (J u)) := hsym (J u) v
        _ = ω v (-u) := by rw [hJ2 u]
        _ = -ω v u := by rw [map_neg]
        _ = ω u v := by rw [hskew u v, neg_neg]
    have hgJJ : ω (J u) (J (J v)) = ω u (J v) := by
      calc ω (J u) (J (J v)) = -ω (J u) v := by rw [hJ2 v, map_neg]
        _ = ω v (J u) := (hskew (J u) v).symm
        _ = ω u (J v) := (hsym u v).symm
    exact ⟨hJuJv, hgJJ, h1, hJuJv⟩
  · -- (2) Wolpert orthogonality identity
    intro n ω J dlα tα tβ hskew hJ2 hsym hwolp
    dsimp only
    have h1 : ω tα (J (J tβ)) = -dlα tβ := by rw [hJ2 tβ, map_neg, hwolp tβ]
    have h2 : ω (J tα) (J tβ) = dlα tβ := by
      calc ω (J tα) (J tβ) = ω tβ (J (J tα)) := hsym (J tα) tβ
        _ = -ω tβ tα := by rw [hJ2 tα, map_neg]
        _ = ω tα tβ := by rw [hskew tα tβ, neg_neg]
        _ = dlα tβ := hwolp tβ
    exact ⟨h1, h2, fun hz => ⟨by rw [h1, hz, neg_zero], by rw [h2, hz]⟩⟩
  · -- (3) 2×2 Fenchel-Nielsen compatible J classification
    intro a b c d
    dsimp only
    constructor
    · rintro ⟨hJ2, _, hpos⟩
      have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hJ2
      have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hJ2
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.neg_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h00 h01
      have hpos1 := hpos ![1, 0] (fun h => by
        have := congr_fun h 0; norm_num at this)
      unfold symp2 Matrix.mulVec dotProduct at hpos1
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos1
      have hc : 0 < c := by linarith
      have had : a + d = 0 := by
        have hfac : b * (a + d) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hb | hsum
        · have : a ^ 2 = -1 := by rw [hb, zero_mul, add_zero] at h00; nlinarith
          nlinarith [sq_nonneg a]
        · exact hsum
      have hd : d = -a := by linarith
      have hbc : b * c = -(a ^ 2 + 1) := by linarith
      exact ⟨hd, hbc, hc⟩
    · rintro ⟨rfl, hbc, hc⟩
      have hb : b = -(a ^ 2 + 1) / c := by
        field_simp [hc.ne']; linarith
      have hJ2 : (Matrix.of ![![a, b], ![c, -a]]) * (Matrix.of ![![a, b], ![c, -a]]) = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.neg_apply,
            Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> linarith
      have hsym : ∀ u v : Fin 2 → ℝ,
          symp2 u ((Matrix.of ![![a, b], ![c, -a]]).mulVec v) =
          symp2 v ((Matrix.of ![![a, b], ![c, -a]]).mulVec u) := fun u v => by
        unfold symp2 Matrix.mulVec dotProduct
        simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hpos : ∀ u : Fin 2 → ℝ, u ≠ 0 →
          0 < symp2 u ((Matrix.of ![![a, b], ![c, -a]]).mulVec u) := fun u hne => by
        unfold symp2 Matrix.mulVec dotProduct
        simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hcomp : c * (u 0 * (c * u 0 + -a * u 1) - u 1 * (a * u 0 + b * u 1)) =
            (c * u 0 - a * u 1) ^ 2 + (u 1) ^ 2 := by
          linear_combination -(u 1) ^ 2 * hbc
        have hpos_rhs : 0 < (c * u 0 - a * u 1) ^ 2 + (u 1) ^ 2 := by
          by_cases hu1 : u 1 = 0
          · have hu0 : u 0 ≠ 0 := fun h0 => hne (funext fun i => by fin_cases i <;> assumption)
            rw [hu1]; nlinarith [sq_pos_of_ne_zero (mul_ne_zero hc.ne' hu0)]
          · nlinarith [sq_nonneg (c * u 0 - a * u 1), sq_pos_of_ne_zero hu1]
        nlinarith
      exact ⟨hJ2, hsym, hpos⟩
  · -- (4) Determinant, trace, metric pairing
    intro a b c hbc hc
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    · rw [Matrix.trace, Fin.sum_univ_two]; simp only [Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    · intro u v; unfold symp2 Matrix.mulVec dotProduct
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
