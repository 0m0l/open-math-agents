import OMAReductions.R_opg_3_colourability_of_arrangements_of_great_circles_R2
import Mathlib

/-!
# Vertices carry oriented labels (step `opg-3-colourability-of-arrangements-of-great-circles.R2.H1`)

For three pairwise distinct circles the normals are linearly independent, so the scalar
triple product of the normals is a nonzero determinant.

A vertex `p` on circles `i` and `j` is orthogonal to both normals, hence parallel to the
cross product `w = n i × n j`. Coordinatewise this is the identity
`(x ⬝ p) (x ⬝ w) (w ⬝ w) = (x ⬝ w)² (w ⬝ p)`, valid whenever `p ⟂ n i, n j`.
The scalar `w ⬝ p` is nonzero, since otherwise `p` would also lie on a third circle.
Ordering the pair `(i, j)` so that `w ⬝ p > 0` makes every external sign
`⟪n l, p⟫ · (n l ⬝ (n i × n j))` positive.
-/

open OMA.S_opg_3_colourability_of_arrangements_of_great_circles
open OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2
open scoped Matrix

namespace OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1

lemma inner_eq_dot (x y : EuclideanSpace ℝ (Fin 3)) : inner ℝ x y = ⇑x ⬝ᵥ ⇑y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- The vector `p` is parallel to `a × b` when it is orthogonal to `a` and `b`. -/
lemma key (a b x p : Fin 3 → ℝ) (ha : a ⬝ᵥ p = 0) (hb : b ⬝ᵥ p = 0) :
    (x ⬝ᵥ p) * (x ⬝ᵥ (a ⨯₃ b)) * ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)) =
      (x ⬝ᵥ (a ⨯₃ b)) ^ 2 * ((a ⨯₃ b) ⬝ᵥ p) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at ha hb ⊢
  generalize a 0 = a0 at *
  generalize a 1 = a1 at *
  generalize a 2 = a2 at *
  generalize b 0 = b0 at *
  generalize b 1 = b1 at *
  generalize b 2 = b2 at *
  generalize x 0 = x0 at *
  generalize x 1 = x1 at *
  generalize x 2 = x2 at *
  generalize p 0 = p0 at *
  generalize p 1 = p1 at *
  generalize p 2 = p2 at *
  linear_combination ((x0*(a1*b2-a2*b1)+x1*(a2*b0-a0*b2)+x2*(a0*b1-a1*b0))*(((a2*b0-a0*b2)*x2-(a0*b1-a1*b0)*x1)*b0+((a0*b1-a1*b0)*x0-(a1*b2-a2*b1)*x2)*b1+((a1*b2-a2*b1)*x1-(a2*b0-a0*b2)*x0)*b2)) * ha - ((x0*(a1*b2-a2*b1)+x1*(a2*b0-a0*b2)+x2*(a0*b1-a1*b0))*(((a2*b0-a0*b2)*x2-(a0*b1-a1*b0)*x1)*a0+((a0*b1-a1*b0)*x0-(a1*b2-a2*b1)*x2)*a1+((a1*b2-a2*b1)*x1-(a2*b0-a0*b2)*x0)*a2)) * hb

lemma cross_self_ne {a b x : Fin 3 → ℝ} (hT : x ⬝ᵥ (a ⨯₃ b) ≠ 0) :
    (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) ≠ 0 := by
  intro h
  rw [dotProduct_self_eq_zero] at h
  rw [h, dotProduct_zero] at hT
  exact hT rfl

lemma cross_self_pos {a b x : Fin 3 → ℝ} (hT : x ⬝ᵥ (a ⨯₃ b) ≠ 0) :
    0 < (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) := by
  have h0 : 0 ≤ (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  exact lt_of_le_of_ne h0 (Ne.symm (cross_self_ne hT))

lemma sign_pos (a b x p : Fin 3 → ℝ) (ha : a ⬝ᵥ p = 0) (hb : b ⬝ᵥ p = 0)
    (hT : x ⬝ᵥ (a ⨯₃ b) ≠ 0) (hs : 0 < (a ⨯₃ b) ⬝ᵥ p) :
    0 < (x ⬝ᵥ p) * (x ⬝ᵥ (a ⨯₃ b)) := by
  have hD := cross_self_pos hT
  have hk := key a b x p ha hb
  have hr : 0 < (x ⬝ᵥ (a ⨯₃ b)) ^ 2 * ((a ⨯₃ b) ⬝ᵥ p) := by positivity
  rw [← hk] at hr
  exact (mul_pos_iff_of_pos_right hD).mp hr

end OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1

open OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1 in
theorem OMA.solution : OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2.H1 := by
  intro k n hk hlin v
  have htri : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → v l ⬝ᵥ (v i ⨯₃ v j) ≠ 0 := by
    intro i j l hij hil hjl
    rw [triple_product_eq_det]
    have hli := (hlin l i j (Ne.symm hil) (Ne.symm hjl) hij).map'
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)
    have hrow : LinearIndependent ℝ
        (Matrix.row (![v l, v i, v j] : Matrix (Fin 3) (Fin 3) ℝ)) := by
      have e : Matrix.row (![v l, v i, v j] : Matrix (Fin 3) (Fin 3) ℝ) =
          ⇑(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ ![n l, n i, n j] := by
        funext m
        fin_cases m <;> rfl
      rw [e]
      exact hli
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hrow)).ne_zero
  refine ⟨htri, ?_⟩
  rintro p ⟨i, j, hij, hpi, hpj⟩
  have hai : v i ⬝ᵥ ⇑p = 0 := by rw [← inner_eq_dot]; exact hpi.2
  have haj : v j ⬝ᵥ ⇑p = 0 := by rw [← inner_eq_dot]; exact hpj.2
  rcases lt_trichotomy ((v i ⨯₃ v j) ⬝ᵥ ⇑p) 0 with hs | hs | hs
  · refine ⟨j, i, Ne.symm hij, hpj, hpi, fun l hjl hil => ?_⟩
    rw [inner_eq_dot]
    refine sign_pos (v j) (v i) (v l) p haj hai (htri j i l (Ne.symm hij) hjl hil) ?_
    rw [← cross_anticomm, neg_dotProduct]
    linarith
  · exfalso
    obtain ⟨l, hil, hjl⟩ := exists_third_index hk i j
    have hT := htri i j l hij hil hjl
    have hk' := key (v i) (v j) (v l) p hai haj
    rw [hs, mul_zero] at hk'
    have hl : v l ⬝ᵥ ⇑p = 0 := by
      rcases mul_eq_zero.mp hk' with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact h'
        · exact absurd h' hT
      · exact absurd h (cross_self_ne hT)
    exact no_three_circles hlin hij hil hjl hpi hpj ⟨hpi.1, by rw [inner_eq_dot]; exact hl⟩
  · refine ⟨i, j, hij, hpi, hpj, fun l hil hjl => ?_⟩
    rw [inner_eq_dot]
    exact sign_pos (v i) (v j) (v l) p hai haj (htri i j l hij hil hjl) hs
