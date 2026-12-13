import OMAStatements.S_mo_307352

open OMA.S_mo_307352

namespace OMA.P_mo_307352

open unitInterval

abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℝ

lemma deteq (A : G) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

noncomputable def col (A : G) : ℂ :=
  (A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I

@[simp] lemma col_re (A : G) : (col A).re = A 0 0 := by simp [col, Complex.mul_re]
@[simp] lemma col_im (A : G) : (col A).im = A 1 0 := by simp [col, Complex.mul_im]

lemma col_ne (A : G) : col A ≠ 0 := by
  intro h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp at h₁ h₂
  have hd := deteq A
  rw [h₁, h₂] at hd
  norm_num at hd

noncomputable def s (A : G) : ℝ := ‖col A‖

lemma s_pos (A : G) : 0 < s A := norm_pos_iff.mpr (col_ne A)

lemma ss (A : G) : s A ^ 2 = A 0 0 * A 0 0 + A 1 0 * A 1 0 := by
  simp [s, Complex.sq_norm, Complex.normSq_apply]

lemma cont_col : Continuous col := by
  unfold col
  fun_prop

lemma cont_s : Continuous s := cont_col.norm

noncomputable def inv (A : G) : Circle :=
  ⟨col A / (s A : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (s_pos A).le]
    exact div_self (s_pos A).ne')⟩

@[simp] lemma inv_re (A : G) : (inv A : ℂ).re = A 0 0 / s A := by
  change (col A / (s A : ℂ)).re = _
  simp

@[simp] lemma inv_im (A : G) : (inv A : ℂ).im = A 1 0 / s A := by
  change (col A / (s A : ℂ)).im = _
  simp

lemma cont_inv : Continuous inv := by
  apply Continuous.subtype_mk
  exact cont_col.div (Complex.continuous_ofReal.comp cont_s)
    (fun A => Complex.ofReal_ne_zero.mpr (s_pos A).ne')

lemma cont_rot : Continuous rot := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> change Continuous (fun z : Circle => _) <;>
    first | exact Complex.continuous_re.comp continuous_subtype_val
          | exact Complex.continuous_im.comp continuous_subtype_val
          | exact (Complex.continuous_im.comp continuous_subtype_val).neg

lemma inv_rot (z : Circle) : inv (rot z) = z := by
  have h : col (rot z) = (z : ℂ) := by
    apply Complex.ext <;> simp <;> rfl
  have hs : s (rot z) = 1 := by rw [s, h, Circle.norm_coe]
  apply Circle.ext
  change col (rot z) / (s (rot z) : ℂ) = _
  simp [h, hs]

noncomputable def k (p : I × G) : ℝ := (1 - (p.1 : ℝ)) / s p.2 + (p.1 : ℝ)

lemma k_pos (p : I × G) : 0 < k p := by
  unfold k
  by_cases ht : (p.1 : ℝ) = 0
  · rw [ht]; simp [div_pos, s_pos]
  · exact add_pos_of_nonneg_of_pos
      (div_nonneg (unitInterval.one_minus_nonneg p.1) (s_pos p.2).le)
      (lt_of_le_of_ne (unitInterval.nonneg p.1) (Ne.symm ht))

lemma cont_k : Continuous k := by
  unfold k
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
    (cont_s.comp continuous_snd) (fun p => (s_pos p.2).ne')).add
    (continuous_subtype_val.comp continuous_fst)

noncomputable def mat (p : I × G) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![k p * p.2 0 0, ((1 - (p.1 : ℝ)) * (-p.2 1 0) / s p.2 ^ 2 + (p.1 : ℝ) * p.2 0 1) / k p;
     k p * p.2 1 0, ((1 - (p.1 : ℝ)) * p.2 0 0 / s p.2 ^ 2 + (p.1 : ℝ) * p.2 1 1) / k p]

noncomputable def hom (p : I × G) : G :=
  ⟨mat p, by
    unfold mat
    rw [Matrix.det_fin_two_of]
    calc
      _ = (1 - (p.1 : ℝ)) * (p.2 0 0 * p.2 0 0 + p.2 1 0 * p.2 1 0) / s p.2 ^ 2 +
          (p.1 : ℝ) * (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0) := by
            field_simp [(k_pos p).ne', (s_pos p.2).ne'] <;> ring
      _ = 1 := by
        rw [← ss, deteq]
        field_simp [(s_pos p.2).ne'] <;> ring⟩

lemma cont_hom : Continuous hom := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have hk := cont_k
  have hs := cont_s.comp (continuous_snd : Continuous (Prod.snd : I × G → G))
  have ht : Continuous (fun p : I × G => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hk' : ∀ p : I × G, k p ≠ 0 := fun p => (k_pos p).ne'
  have hs' : ∀ p : I × G, s p.2 ≠ 0 := fun p => (s_pos p.2).ne'
  have hs2 : ∀ p : I × G, s p.2 ^ 2 ≠ 0 := fun p => pow_ne_zero _ (hs' p)
  fin_cases i <;> fin_cases j <;> simp [mat] <;> fun_prop

lemma hom_zero (A : G) : hom (0, A) = rot (inv A) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hom, mat, k, rot, show ((0 : I) : ℝ) = 0 from rfl] <;>
    field_simp [(s_pos A).ne'] <;> ring

lemma hom_one (A : G) : hom (1, A) = A := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hom, mat, k, show ((1 : I) : ℝ) = 1 from rfl]

end OMA.P_mo_307352

open OMA.P_mo_307352

theorem OMA.solution : type_of% @OMA.S_mo_307352.main := by
  constructor
  · intro z w
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (rot (z*w) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((rot z : Matrix (Fin 2) (Fin 2) ℝ) * (rot w : Matrix (Fin 2) (Fin 2) ℝ)) i j
    unfold rot
    rw [Matrix.SpecialLinearGroup.coe_mk, Matrix.SpecialLinearGroup.coe_mk,
      Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_fin_two]
    fin_cases i <;> fin_cases j <;>
      simp [Circle.coe_mul, Complex.mul_re, Complex.mul_im] <;> ring
  · refine ⟨{ toFun := ⟨rot, cont_rot⟩, invFun := ⟨inv, cont_inv⟩,
              left_inv := ?_, right_inv := ?_ }, fun z => rfl⟩
    · have h : (ContinuousMap.comp ⟨inv, cont_inv⟩ ⟨rot, cont_rot⟩) =
          ContinuousMap.id Circle := by
        apply ContinuousMap.ext
        intro z
        exact inv_rot z
      rw [h]
    · exact ⟨{ toFun := hom, continuous_toFun := cont_hom,
               map_zero_left := hom_zero, map_one_left := hom_one }⟩
