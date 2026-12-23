import OMAStatements.S_mo_82303

open OMA.S_mo_82303 Matrix
open scoped BigOperators

namespace OMA.P_mo_82303

lemma det_scale (M : Mat) (w : Vec) :
    (M * diagonal w).det = 0 ↔ M.det = 0 ∨ ∃ j, w j = 0 := by
  rw [Matrix.det_mul, Matrix.det_diagonal, mul_eq_zero, Finset.prod_eq_zero_iff]
  simp

lemma scale_sum (M : Mat) (w : Vec) (j : Fin 4) :
    columnSum (M * diagonal w) j = columnSum M j * ‖w j‖ := by
  simp only [columnSum, Matrix.mul_diagonal, norm_mul, Finset.sum_mul]

lemma col_nonneg (M : Mat) (j : Fin 4) : 0 ≤ columnSum M j :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma col_ne_zero (M : Mat) (hM : M.det ≠ 0) (j : Fin 4) : columnSum M j ≠ 0 := by
  intro h
  apply hM
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  have hi : ‖M i j‖ ≤ columnSum M j :=
    Finset.single_le_sum (fun k _ => norm_nonneg (M k j)) (Finset.mem_univ i)
  rw [h] at hi
  exact norm_eq_zero.mp (le_antisymm hi (norm_nonneg _))

lemma col_le (M : Mat) (j : Fin 4) : columnSum M j ≤ normOne M :=
  Finset.le_sup' (columnSum M) (Finset.mem_univ j)

lemma optimal (B C : Mat) (w : Vec) (hu : ∀ j, columnSum B j = 1)
    (hC : C.det ≠ 0) (h : C = B * diagonal w) : condition B ≤ condition C := by
  have hinv : B⁻¹ = diagonal w * C⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC)]
  have hw (i : Fin 4) : ‖w i‖ ≤ normOne C := by
    have hs : columnSum C i = ‖w i‖ := by
      rw [h, scale_sum, hu, one_mul]
    rw [← hs]
    exact col_le C i
  have hn : normOne B = 1 :=
    Finset.sup'_eq_of_forall Finset.univ_nonempty (columnSum B) (fun j _ => hu j)
  have hnonneg : 0 ≤ normOne C := (norm_nonneg (w 0)).trans (hw 0)
  unfold condition
  rw [hn, one_mul]
  apply Finset.sup'_le
  intro j _
  rw [hinv]
  simp only [columnSum, Matrix.diagonal_mul, norm_mul]
  calc
    _ ≤ ∑ i : Fin 4, normOne C * ‖C⁻¹ i j‖ :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
    _ = normOne C * columnSum C⁻¹ j := by rw [columnSum, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (col_le C⁻¹ j) hnonneg

end OMA.P_mo_82303

open OMA.P_mo_82303

theorem OMA.solution : type_of% @OMA.S_mo_82303.main := by
  intro T Jx Jy Hx Hy
  dsimp only
  let v : Vec := ![Jx, Jy, Hx, Hy]
  let A : Mat := T * diagonal v
  let B : Mat := balanced T
  let d : Vec := factors T v
  have ha := det_scale T v
  refine ⟨ha, ?_, ?_⟩
  · intro h u
    exact (det_scale A u).2 (Or.inl h)
  · intro h
    have ht : T.det ≠ 0 := fun hz => h (ha.2 (Or.inl hz))
    have hv (j : Fin 4) : v j ≠ 0 := fun hz => h (ha.2 (Or.inr ⟨j, hz⟩))
    have hs (j : Fin 4) : (columnSum T j : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (col_ne_zero T ht j)
    have hd (j : Fin 4) : d j ≠ 0 := mul_ne_zero (hs j) (hv j)
    have hu (j : Fin 4) : columnSum B j = 1 := by
      change columnSum (T * diagonal (fun k => (columnSum T k : ℂ)⁻¹)) j = 1
      rw [scale_sum, norm_inv, Complex.norm_of_nonneg (col_nonneg T j),
        mul_inv_cancel₀ (col_ne_zero T ht j)]
    have hb : B.det ≠ 0 := by
      intro hz
      rcases (det_scale T (fun j => (columnSum T j : ℂ)⁻¹)).1 hz with hz | ⟨j, hj⟩
      · exact ht hz
      · exact inv_ne_zero (hs j) hj
    have hab : B * diagonal d = A := by
      ext i j
      change ((T * diagonal (fun k => (columnSum T k : ℂ)⁻¹)) *
        diagonal (factors T v)) i j = (T * diagonal v) i j
      simp only [Matrix.mul_diagonal, factors]
      rw [mul_assoc, ← mul_assoc ((columnSum T j : ℂ)⁻¹), inv_mul_cancel₀ (hs j), one_mul]
    have hba : A * diagonal (fun j => (d j)⁻¹) = B := by
      ext i j
      rw [← hab]
      simp only [Matrix.mul_diagonal, mul_assoc, mul_inv_cancel₀ (hd j), mul_one]
    refine ⟨hd, hu, hb, ?_, ?_, ?_⟩
    · intro a b
      change A *ᵥ a = b ↔ B *ᵥ (diagonal d *ᵥ a) = b
      rw [Matrix.mulVec_mulVec, hab]
    · intro z b
      change B *ᵥ z = b ↔ A *ᵥ (diagonal (fun j => (d j)⁻¹) *ᵥ z) = b
      rw [Matrix.mulVec_mulVec, hba]
    · intro u hu'
      change condition B ≤ condition (A * diagonal u)
      have hc : (A * diagonal u).det ≠ 0 := by
        intro hz
        rcases (det_scale A u).1 hz with hz | ⟨j, hj⟩
        · exact h hz
        · exact hu' j hj
      apply optimal B (A * diagonal u) (fun j => d j * u j) hu hc
      rw [← hab, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
