import OMAReductions.R_mo_129710_R1
import Mathlib

namespace OMA.P_mo_129710_R1_H1

open Real Set MeasureTheory Filter Topology Matrix
open scoped Pointwise

noncomputable def G (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -cos u, 0, 0; -cos u, 1, -(1/2), 0; 0, -(1/2), 1, -(1/2); 0, 0, -(1/2), 1]

noncomputable def D (u : ℝ) : ℝ := 2 - 3 * cos u ^ 2

noncomputable def H (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 3 * cos u, 2 * cos u, cos u;
     3 * cos u, 3, 2, 1;
     2 * cos u, 2, 4 - 4 * cos u ^ 2, 2 - 2 * cos u ^ 2;
     cos u, 1, 2 - 2 * cos u ^ 2, 3 - 4 * cos u ^ 2]

noncomputable def Ginv (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := (D u)⁻¹ • H u

noncomputable def Hquad (u : ℝ) (y : Fin 4 → ℝ) : ℝ := dotProduct y ((H u).mulVec y)

noncomputable def Q (u : ℝ) (y : Fin 4 → ℝ) : ℝ := dotProduct y ((Ginv u).mulVec y)

noncomputable def V (u : ℝ) : ℝ :=
  volume.real {z : Fin 4 → ℝ | dotProduct z ((G u).mulVec z) ≤ 1 ∧ 0 ≤ (G u).mulVec z} /
  volume.real {z : Fin 4 → ℝ | dotProduct z ((G u).mulVec z) ≤ 1}

lemma det_G (u : ℝ) : (G u).det = D u / 4 := by
  have h := OMA.R_mo_129710_R1.path_det u
  change (G u).det = (1 - 3 * cos (2 * u)) / 8 at h
  rw [h, cos_two_mul, D]
  ring

lemma D_eq_sin (u : ℝ) : D u = 3 * sin u ^ 2 - 1 := by
  rw [D]
  have h := sin_sq_add_cos_sq u
  linarith

lemma H_mul_G (u : ℝ) : H u * G u = D u • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, G, D, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma G_mul_H (u : ℝ) : G u * H u = D u • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, G, D, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma Ginv_mul_G {u : ℝ} (hD : D u ≠ 0) : Ginv u * G u = 1 := by
  rw [Ginv, Matrix.smul_mul, H_mul_G, smul_smul, inv_mul_cancel₀ hD, one_smul]

lemma G_mul_Ginv {u : ℝ} (hD : D u ≠ 0) : G u * Ginv u = 1 := by
  rw [Ginv, Matrix.mul_smul, G_mul_H, smul_smul, inv_mul_cancel₀ hD, one_smul]

lemma Hquad_eq (u : ℝ) (y : Fin 4 → ℝ) :
    Hquad u y = 2 * y 0 ^ 2 + 3 * y 1 ^ 2 + (4 - 4 * cos u ^ 2) * y 2 ^ 2 +
      (3 - 4 * cos u ^ 2) * y 3 ^ 2 + 6 * cos u * y 0 * y 1 + 4 * cos u * y 0 * y 2 +
      2 * cos u * y 0 * y 3 + 4 * y 1 * y 2 + 2 * y 1 * y 3 +
      (4 - 4 * cos u ^ 2) * y 2 * y 3 := by
  simp [Hquad, H, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

lemma Q_eq (u : ℝ) (y : Fin 4 → ℝ) : Q u y = Hquad u y / D u := by
  simp [Q, Hquad, Ginv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]

lemma Hquad_sos (u : ℝ) (y : Fin 4 → ℝ) :
    Hquad u y =
      2 * (y 0 + (3 / 2) * cos u * y 1 + cos u * y 2 + (1 / 2) * cos u * y 3) ^ 2 +
      D u * ((3 / 2) * (y 1 + (2 / 3) * y 2 + (1 / 3) * y 3) ^ 2 +
        (4 / 3) * (y 2 + (1 / 2) * y 3) ^ 2 + y 3 ^ 2) := by
  rw [Hquad_eq, D]
  ring

lemma Q_sos {u : ℝ} (hD : D u ≠ 0) (y : Fin 4 → ℝ) :
    Q u y =
      (2 / D u) * (y 0 + (3 / 2) * cos u * y 1 + cos u * y 2 + (1 / 2) * cos u * y 3) ^ 2 +
      (3 / 2) * (y 1 + (2 / 3) * y 2 + (1 / 3) * y 3) ^ 2 +
      (4 / 3) * (y 2 + (1 / 2) * y 3) ^ 2 + y 3 ^ 2 := by
  rw [Q_eq, Hquad_sos]
  field_simp [hD]
  ring

lemma Q_ge_sum_sq_of_nonneg {u : ℝ} (hD : 0 < D u) (hc : 0 ≤ cos u)
    {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) :
    y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ Q u y := by
  rw [Q_sos hD.ne']
  have hDle : D u ≤ 2 := by rw [D]; nlinarith [sq_nonneg (cos u)]
  have h2D : 1 ≤ 2 / D u := by rw [one_le_div hD]; linarith
  have h0 : y 0 ^ 2 ≤ (y 0 + (3 / 2) * cos u * y 1 + cos u * y 2 + (1 / 2) * cos u * y 3) ^ 2 := by
    have hge : y 0 ≤ y 0 + (3 / 2) * cos u * y 1 + cos u * y 2 + (1 / 2) * cos u * y 3 := by
      nlinarith [hy 1, hy 2, hy 3]
    nlinarith [hy 0]
  have h1 : y 1 ^ 2 ≤ (y 1 + (2 / 3) * y 2 + (1 / 3) * y 3) ^ 2 := by
    have hge : y 1 ≤ y 1 + (2 / 3) * y 2 + (1 / 3) * y 3 := by linarith [hy 2, hy 3]
    nlinarith [hy 1]
  have h2 : y 2 ^ 2 ≤ (y 2 + (1 / 2) * y 3) ^ 2 := by
    have hge : y 2 ≤ y 2 + (1 / 2) * y 3 := by linarith [hy 3]
    nlinarith [hy 2]
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]

-- Section 2: V (π / 4) = 1 / 384

noncomputable def N_B4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     -(1 / √2), 1 / √2, 0, 0;
     0, -(1 / √2), 1 / √2, 0;
     0, 0, -(1 / √2), 1 / √2]

lemma N_B4_mul_transpose : N_B4 * N_B4ᵀ = G (π / 4) := by
  have hsq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hcos : cos (π / 4) = √2 / 2 := cos_pi_div_four
  have hinv : (1 : ℝ) / √2 = √2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linarith [hsq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [N_B4, G, Matrix.mul_apply, Fin.sum_univ_four, hcos, hinv] <;>
    nlinarith [hsq]

lemma det_N_B4 : N_B4.det = (1 / √2) ^ 3 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [N_B4, Matrix.det_fin_three, Fin.succAbove, Fin.succ, Fin.ext_iff]
  ring

lemma det_N_B4_ne_zero : N_B4.det ≠ 0 := by
  rw [det_N_B4]
  positivity

lemma volume_hyperplane_coord_zero (i : Fin 4) :
    volume {x : Fin 4 → ℝ | x i = 0} = 0 := by
  let S : Submodule ℝ (Fin 4 → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)
  have hS : S ≠ ⊤ := by
    intro h
    have hmem : (fun _ : Fin 4 => (1 : ℝ)) ∈ S := by rw [h]; trivial
    simp [S] at hmem
  exact Measure.addHaar_submodule volume S hS

lemma volume_hyperplane_eq (i j : Fin 4) (hij : i ≠ j) (s : ℝ) :
    volume {x : Fin 4 → ℝ | x i = s * x j} = 0 := by
  let f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj i - s • LinearMap.proj j
  let S : Submodule ℝ (Fin 4 → ℝ) := LinearMap.ker f
  have hS : S ≠ ⊤ := by
    intro h
    have hmem : (Pi.single i (1 : ℝ)) ∈ S := by rw [h]; trivial
    simp [S, f, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at hmem
  have heq : {x : Fin 4 → ℝ | x i = s * x j} = (S : Set (Fin 4 → ℝ)) := by
    ext x
    simp [S, f, sub_eq_zero]
  rw [heq]
  exact Measure.addHaar_submodule volume S hS

noncomputable def matrixLinearEquiv (M : Matrix (Fin 4) (Fin 4) ℝ) (hdet : M.det ≠ 0) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := M.mulVec
  map_add' := M.mulVec_add
  map_smul' r x := by simp [Matrix.mulVec_smul]
  invFun := M⁻¹.mulVec
  left_inv x := by
    simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)]
  right_inv x := by
    simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)]

lemma matrixLinearEquiv_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (hdet : M.det ≠ 0) (x : Fin 4 → ℝ) :
    matrixLinearEquiv M hdet x = M.mulVec x := rfl

lemma matrixLinearEquiv_symm_det (M : Matrix (Fin 4) (Fin 4) ℝ) (hdet : M.det ≠ 0) :
    (matrixLinearEquiv M hdet).symm.toLinearMap.det = M.det⁻¹ := by
  have h : (matrixLinearEquiv M hdet).symm.toLinearMap = Matrix.toLin' M⁻¹ := by
    ext x i; rfl
  rw [h, LinearMap.det_toLin', Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

def signedPerm (ε : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x i := (if ε i then (-1 : ℝ) else 1) * x (σ i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [mul_left_comm]
  invFun y j := (if ε (σ.symm j) then (-1 : ℝ) else 1) * y (σ.symm j)
  left_inv x := by
    ext j
    cases h : ε (σ.symm j) <;> simp [h]
  right_inv y := by
    ext i
    cases h : ε i <;> simp [h]

lemma det_signedPerm_abs (ε : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    |(signedPerm ε σ).toLinearMap.det| = 1 := by
  let Dmap : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    Matrix.toLin' (Matrix.diagonal fun i : Fin 4 => if ε i then (-1 : ℝ) else 1)
  let Pmap : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ σ).toLinearMap
  have hcomp : (signedPerm ε σ).toLinearMap = Dmap.comp Pmap := by
    ext x i
    simp [signedPerm, Dmap, Pmap, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [hcomp, LinearMap.det_comp, abs_mul]
  have hD : |Dmap.det| = 1 := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal, Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    cases ε i <;> simp
  have hP : |Pmap.det| = 1 := by
    have hpm : Pmap = Matrix.toLin' (Matrix.submatrix (1 : Matrix (Fin 4) (Fin 4) ℝ) σ id) := by
      ext x i
      simp [Pmap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [hpm, LinearMap.det_toLin', Matrix.det_permute, Matrix.det_one, mul_one]
    cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
    | inl h => simp [h]
    | inr h => simp [h]
  rw [hD, hP, mul_one]

lemma volume_signedPerm_image (ε : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (s : Set (Fin 4 → ℝ)) :
    volume (signedPerm ε σ '' s) = volume s := by
  have himg : signedPerm ε σ '' s = (signedPerm ε σ).symm ⁻¹' s :=
    (signedPerm ε σ).toEquiv.image_eq_preimage_symm s
  rw [himg, Measure.addHaar_preimage_linearEquiv, LinearEquiv.symm_symm,
    det_signedPerm_abs, ENNReal.ofReal_one, one_mul]

lemma V_pi_div_four : V (π / 4) = 1 / 384 := by
  have hdetT : (N_B4ᵀ).det ≠ 0 := by rw [Matrix.det_transpose]; exact det_N_B4_ne_zero
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := matrixLinearEquiv (N_B4ᵀ) hdetT
  let B0 : Set (Fin 4 → ℝ) := {x | dotProduct x x ≤ 1}
  let W : Set (Fin 4 → ℝ) := {x | dotProduct x x ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3}
  let W0 : Set (Fin 4 → ℝ) := {x | dotProduct x x ≤ 1 ∧ 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3}
  have hpreB : {z : Fin 4 → ℝ | dotProduct z ((G (π / 4)).mulVec z) ≤ 1} = e ⁻¹' B0 := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, B0, e, matrixLinearEquiv_apply]
    rw [← N_B4_mul_transpose, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hpreW : {z : Fin 4 → ℝ | dotProduct z ((G (π / 4)).mulVec z) ≤ 1 ∧
      0 ≤ (G (π / 4)).mulVec z} = e ⁻¹' W := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, W, e, matrixLinearEquiv_apply]
    rw [← N_B4_mul_transpose, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    refine and_congr_right fun _ => ?_
    set x := N_B4ᵀ.mulVec z
    have hsqrt : (0 : ℝ) < √2 := by positivity
    constructor
    · intro h
      have h0 : 0 ≤ (N_B4.mulVec x) 0 := h 0
      have h1 : 0 ≤ (N_B4.mulVec x) 1 := h 1
      have h2 : 0 ≤ (N_B4.mulVec x) 2 := h 2
      have h3 : 0 ≤ (N_B4.mulVec x) 3 := h 3
      simp [N_B4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
      refine ⟨h0, ?_, ?_, ?_⟩
      · nlinarith [div_pos one_pos hsqrt]
      · nlinarith [div_pos one_pos hsqrt]
      · nlinarith [div_pos one_pos hsqrt]
    · rintro ⟨h0, h01, h12, h23⟩ i
      fin_cases i <;> simp [N_B4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · exact h0
      · nlinarith [div_pos one_pos hsqrt]
      · nlinarith [div_pos one_pos hsqrt]
      · nlinarith [div_pos one_pos hsqrt]
  have hV_eq : V (π / 4) = volume.real W / volume.real B0 := by
    rw [V, hpreW, hpreB]
    simp only [Measure.real, Measure.addHaar_preimage_linearEquiv]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hdet_symm : e.symm.toLinearMap.det ≠ 0 := by
      rw [matrixLinearEquiv_symm_det]
      exact inv_ne_zero hdetT
    have hc : ENNReal.ofReal |e.symm.toLinearMap.det| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos]
      exact hdet_symm
    have hcr : (ENNReal.ofReal |e.symm.toLinearMap.det|).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hc, ENNReal.ofReal_ne_top⟩
    exact mul_div_mul_left _ _ hcr
  have hW_eq : volume W = volume W0 := by
    apply le_antisymm
    · let N0 : Set (Fin 4 → ℝ) :=
        {x | x 0 = 0} ∪ {x | x 0 = x 1} ∪ {x | x 1 = x 2} ∪ {x | x 2 = x 3}
      have hsub : W ⊆ W0 ∪ N0 := by
        intro x ⟨hB, h0, h01, h12, h23⟩
        by_cases c0 : x 0 = 0
        · exact Or.inr (Or.inl (Or.inl (Or.inl c0)))
        by_cases c1 : x 0 = x 1
        · exact Or.inr (Or.inl (Or.inl (Or.inr c1)))
        by_cases c2 : x 1 = x 2
        · exact Or.inr (Or.inl (Or.inr c2))
        by_cases c3 : x 2 = x 3
        · exact Or.inr (Or.inr c3)
        exact Or.inl ⟨hB, lt_of_le_of_ne h0 (Ne.symm c0), lt_of_le_of_ne h01 c1,
          lt_of_le_of_ne h12 c2, lt_of_le_of_ne h23 c3⟩
      have hN0 : volume N0 = 0 := by
        have h0 : volume {x : Fin 4 → ℝ | x 0 = 0} = 0 := volume_hyperplane_coord_zero 0
        have h1 : volume {x : Fin 4 → ℝ | x 0 = x 1} = 0 := by
          simpa using volume_hyperplane_eq 0 1 (by decide) 1
        have h2 : volume {x : Fin 4 → ℝ | x 1 = x 2} = 0 := by
          simpa using volume_hyperplane_eq 1 2 (by decide) 1
        have h3 : volume {x : Fin 4 → ℝ | x 2 = x 3} = 0 := by
          simpa using volume_hyperplane_eq 2 3 (by decide) 1
        exact measure_union_null (measure_union_null (measure_union_null h0 h1) h2) h3
      calc volume W
          ≤ volume (W0 ∪ N0) := measure_mono hsub
        _ ≤ volume W0 + volume N0 := measure_union_le _ _
        _ = volume W0 := by rw [hN0, add_zero]
    · exact measure_mono fun x ⟨hB, h0, h01, h12, h23⟩ =>
        ⟨hB, h0.le, h01.le, h12.le, h23.le⟩
  have hW0_meas : MeasurableSet W0 := by
    have h1 : MeasurableSet {x : Fin 4 → ℝ | dotProduct x x ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const |>.measurableSet
    have h2 : MeasurableSet {x : Fin 4 → ℝ | 0 < x 0} :=
      isOpen_lt continuous_const (continuous_apply 0) |>.measurableSet
    have h3 : MeasurableSet {x : Fin 4 → ℝ | x 0 < x 1} :=
      isOpen_lt (continuous_apply 0) (continuous_apply 1) |>.measurableSet
    have h4 : MeasurableSet {x : Fin 4 → ℝ | x 1 < x 2} :=
      isOpen_lt (continuous_apply 1) (continuous_apply 2) |>.measurableSet
    have h5 : MeasurableSet {x : Fin 4 → ℝ | x 2 < x 3} :=
      isOpen_lt (continuous_apply 2) (continuous_apply 3) |>.measurableSet
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hsubB : ∀ p : (Fin 4 → Bool) × Equiv.Perm (Fin 4), signedPerm p.1 p.2 '' W0 ⊆ B0 := by
    rintro ⟨ε, σ⟩ _ ⟨x, hx, rfl⟩
    simp only [B0, mem_ofPred_eq, dotProduct, signedPerm, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hsq : ∀ i : Fin 4,
        ((if ε i then (-1 : ℝ) else 1) * x (σ i)) * ((if ε i then (-1 : ℝ) else 1) * x (σ i)) =
        x (σ i) * x (σ i) := by
      intro i; cases ε i <;> simp
    simp_rw [hsq]
    rw [Equiv.sum_comp σ (fun j => x j * x j)]
    exact hx.1
  have hdisj : Pairwise fun p q : (Fin 4 → Bool) × Equiv.Perm (Fin 4) =>
      Disjoint (signedPerm p.1 p.2 '' W0) (signedPerm q.1 q.2 '' W0) := by
    intro p q hpq
    rw [Set.disjoint_left]
    rintro y ⟨x, hx, rfl⟩ ⟨x', hx', heq⟩
    have hxpos : ∀ j : Fin 4, 0 < x j := by
      intro j; fin_cases j <;> dsimp <;> linarith [hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]
    have hx'pos : ∀ j : Fin 4, 0 < x' j := by
      intro j; fin_cases j <;> dsimp <;> linarith [hx'.2.1, hx'.2.2.1, hx'.2.2.2.1, hx'.2.2.2.2]
    have hxmono : StrictMono x := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;>
        linarith [hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]
    have hx'mono : StrictMono x' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;>
        linarith [hx'.2.1, hx'.2.2.1, hx'.2.2.2.1, hx'.2.2.2.2]
    have hε : p.1 = q.1 := by
      ext i
      have hi := congr_fun heq i
      simp only [signedPerm, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at hi
      cases hp : p.1 i <;> cases hq : q.1 i
      · rfl
      · simp [hp, hq] at hi; linarith [hxpos (p.2 i), hx'pos (q.2 i)]
      · simp [hp, hq] at hi; linarith [hxpos (p.2 i), hx'pos (q.2 i)]
      · rfl
    have habs : ∀ i : Fin 4, x (p.2 i) = x' (q.2 i) := by
      intro i
      have hi := congr_fun heq i
      simp only [signedPerm, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hε] at hi
      cases hq : q.1 i
      · simp [hq] at hi; exact hi.symm
      · simp [hq] at hi; linarith
    have hσ : p.2 = q.2 := by
      have hmono : StrictMono (p.2 ∘ q.2.symm) := by
        intro a b hab
        have hlt : x' a < x' b := hx'mono hab
        have ha : x (p.2 (q.2.symm a)) = x' a := by simpa using habs (q.2.symm a)
        have hb : x (p.2 (q.2.symm b)) = x' b := by simpa using habs (q.2.symm b)
        rw [← ha, ← hb] at hlt
        exact hxmono.lt_iff_lt.mp hlt
      have hid : ∀ a : Fin 4, p.2 (q.2.symm a) = a := by
        have hle : ∀ a : Fin 4, a ≤ p.2 (q.2.symm a) := by
          intro a
          have : ∀ k : ℕ, (hk : k < 4) → k ≤ (p.2 (q.2.symm ⟨k, hk⟩)).val := by
            intro k
            induction k with
            | zero => intro _; exact Nat.zero_le _
            | succ k ih =>
              intro hk
              have hlt := hmono (show (⟨k, by omega⟩ : Fin 4) < ⟨k + 1, hk⟩ by simp)
              have hk' := ih (by omega)
              change (p.2 (q.2.symm ⟨k, by omega⟩)).val < (p.2 (q.2.symm ⟨k + 1, hk⟩)).val at hlt
              omega
          exact this a.val a.isLt
        intro a
        by_contra hne
        have hlt : a < p.2 (q.2.symm a) := lt_of_le_of_ne (hle a) (Ne.symm hne)
        have hsum1 : ∑ i : Fin 4, (i : ℕ) = ∑ i : Fin 4, (p.2 (q.2.symm i) : ℕ) :=
          (Equiv.sum_comp (q.2.symm.trans p.2) (fun i : Fin 4 => (i : ℕ))).symm
        have hsum2 : ∑ i : Fin 4, (i : ℕ) < ∑ i : Fin 4, (p.2 (q.2.symm i) : ℕ) :=
          Finset.sum_lt_sum (fun i _ => hle i) ⟨a, Finset.mem_univ _, hlt⟩
        omega
      ext i
      exact congr_arg Fin.val (by simpa using hid (q.2 i))
    exact hpq (Prod.ext hε hσ)
  let Z : Set (Fin 4 → ℝ) :=
    (⋃ i : Fin 4, {x | x i = 0}) ∪
    (⋃ i : Fin 4, ⋃ j : Fin 4, ⋃ (_ : i ≠ j), {x | x i = 1 * x j}) ∪
    (⋃ i : Fin 4, ⋃ j : Fin 4, ⋃ (_ : i ≠ j), {x | x i = (-1) * x j})
  have hZ : volume Z = 0 := by
    have h1 : volume (⋃ i : Fin 4, {x : Fin 4 → ℝ | x i = 0}) = 0 :=
      measure_iUnion_null fun i => volume_hyperplane_coord_zero i
    have h2 : volume (⋃ i : Fin 4, ⋃ j : Fin 4, ⋃ (_ : i ≠ j),
        {x : Fin 4 → ℝ | x i = 1 * x j}) = 0 :=
      measure_iUnion_null fun i => measure_iUnion_null fun j =>
        measure_iUnion_null fun hij => volume_hyperplane_eq i j hij 1
    have h3 : volume (⋃ i : Fin 4, ⋃ j : Fin 4, ⋃ (_ : i ≠ j),
        {x : Fin 4 → ℝ | x i = (-1) * x j}) = 0 :=
      measure_iUnion_null fun i => measure_iUnion_null fun j =>
        measure_iUnion_null fun hij => volume_hyperplane_eq i j hij (-1)
    exact measure_union_null (measure_union_null h1 h2) h3
  have hcover : B0 ⊆ (⋃ p : (Fin 4 → Bool) × Equiv.Perm (Fin 4), signedPerm p.1 p.2 '' W0) ∪ Z := by
    intro y hy
    by_cases hyZ : y ∈ Z
    · exact Or.inr hyZ
    left
    have hy0 : ∀ i : Fin 4, y i ≠ 0 := by
      intro i hi
      exact hyZ (Or.inl (Or.inl (mem_iUnion.mpr ⟨i, hi⟩)))
    have hyabs : Function.Injective (fun i : Fin 4 => |y i|) := by
      intro i j hij
      by_contra hne
      rcases abs_eq_abs.mp hij with heq | heq
      · exact hyZ (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hne, by simpa using heq⟩⟩⟩)))
      · exact hyZ (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hne, by simpa using heq⟩⟩⟩))
    let τ : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => |y i|)
    let σ : Equiv.Perm (Fin 4) := τ.symm
    let ε : Fin 4 → Bool := fun i => decide (y i < 0)
    let x : Fin 4 → ℝ := fun j => |y (τ j)|
    refine mem_iUnion.mpr ⟨(ε, σ), x, ?_, ?_⟩
    · have hxmono : StrictMono x := by
        intro a b hab
        have hle := Tuple.monotone_sort (fun i : Fin 4 => |y i|) hab.le
        exact lt_of_le_of_ne hle fun heq => hab.ne (τ.injective (hyabs heq))
      refine ⟨?_, ?_, hxmono (by decide), hxmono (by decide), hxmono (by decide)⟩
      · simp only [dotProduct, x]
        have hsq : ∀ j : Fin 4, |y (τ j)| * |y (τ j)| = y (τ j) * y (τ j) := by
          intro j; rw [← sq, sq_abs, sq]
        simp_rw [hsq]
        rw [Equiv.sum_comp τ (fun j => y j * y j)]
        exact hy
      · exact abs_pos.mpr (hy0 (τ 0))
    · ext i
      simp only [signedPerm, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, x, σ, ε,
        Equiv.apply_symm_apply]
      by_cases hneg : y i < 0
      · simp [hneg, abs_of_neg hneg]
      · have hpos : 0 ≤ y i := not_lt.mp hneg
        simp [hneg, abs_of_nonneg hpos]
  have hB0_eq : volume B0 = 384 * volume W0 := by
    have hunion : volume (⋃ p : (Fin 4 → Bool) × Equiv.Perm (Fin 4), signedPerm p.1 p.2 '' W0) =
        384 * volume W0 := by
      rw [measure_iUnion hdisj (fun p => by
        have himg : signedPerm p.1 p.2 '' W0 = (signedPerm p.1 p.2).symm ⁻¹' W0 :=
          (signedPerm p.1 p.2).toEquiv.image_eq_preimage_symm W0
        rw [himg]
        exact hW0_meas.preimage (signedPerm p.1 p.2).symm.toContinuousLinearEquiv.continuous.measurable)]
      simp_rw [volume_signedPerm_image]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ]
      have hcard : Fintype.card ((Fin 4 → Bool) × Equiv.Perm (Fin 4)) = 384 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_bool,
          Fintype.card_fin]
        norm_num
      rw [hcard, nsmul_eq_mul]
      norm_num
    apply le_antisymm
    · calc volume B0
          ≤ volume ((⋃ p : (Fin 4 → Bool) × Equiv.Perm (Fin 4), signedPerm p.1 p.2 '' W0) ∪ Z) :=
            measure_mono hcover
        _ ≤ volume (⋃ p : (Fin 4 → Bool) × Equiv.Perm (Fin 4), signedPerm p.1 p.2 '' W0) + volume Z :=
            measure_union_le _ _
        _ = 384 * volume W0 := by rw [hZ, add_zero, hunion]
    · rw [← hunion]
      exact measure_mono (iUnion_subset hsubB)
  have hB0_pos : 0 < volume.real B0 := by
    have hcube_sub : Set.univ.pi (fun _ : Fin 4 => Icc (-(1 / 2 : ℝ)) (1 / 2)) ⊆ B0 := by
      intro x hx
      simp only [B0, mem_ofPred_eq, dotProduct, Fin.sum_univ_four]
      have hsq : ∀ i : Fin 4, x i * x i ≤ 1 / 4 := by
        intro i
        have hi := hx i (mem_univ i)
        nlinarith [hi.1, hi.2]
      linarith [hsq 0, hsq 1, hsq 2, hsq 3]
    have hB0_sub : B0 ⊆ Set.univ.pi (fun _ : Fin 4 => Icc (-1 : ℝ) 1) := by
      intro x hx i _
      simp only [B0, mem_ofPred_eq, dotProduct, Fin.sum_univ_four] at hx
      have hle : x i * x i ≤ 1 := by
        fin_cases i <;> dsimp <;> nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1),
          mul_self_nonneg (x 2), mul_self_nonneg (x 3)]
      exact ⟨by nlinarith, by nlinarith⟩
    have hne0 : volume B0 ≠ 0 := by
      intro h0
      have hle := measure_mono (μ := volume) hcube_sub
      rw [h0, volume_pi_pi] at hle
      simp [Real.volume_Icc] at hle
      norm_num at hle
    have hnetop : volume B0 ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (μ := volume) hB0_sub)
      rw [volume_pi_pi]
      simp [Real.volume_Icc]
    exact ENNReal.toReal_pos hne0 hnetop
  rw [hV_eq, Measure.real, Measure.real, hW_eq, hB0_eq]
  rw [ENNReal.toReal_mul]
  have hW0_pos : 0 < (volume W0).toReal := by
    rw [Measure.real, hB0_eq, ENNReal.toReal_mul] at hB0_pos
    have h384 : (384 : ENNReal).toReal = 384 := by norm_num
    rw [h384] at hB0_pos
    linarith
  have h384 : (384 : ENNReal).toReal = 384 := by norm_num
  rw [h384]
  field_simp [hW0_pos.ne']

-- Section 3: Gaussian ratio representation of V u

noncomputable def fin4Equiv2310 : (Fin 4 → ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 2).trans <|
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) <|
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans <|
        MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) <|
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 1).trans <|
            MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
              (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ))

lemma fin4Equiv2310_apply (y : Fin 4 → ℝ) :
    fin4Equiv2310 y = (y 2, (y 3, (y 1, y 0))) := by
  rfl

lemma fin4Equiv2310_symm_apply (y2 y3 y1 y0 : ℝ) :
    fin4Equiv2310.symm (y2, (y3, (y1, y0))) = ![y0, y1, y2, y3] := by
  apply fin4Equiv2310.injective
  rw [MeasurableEquiv.apply_symm_apply, fin4Equiv2310_apply]
  rfl

lemma measurePreserving_fin4Equiv2310 (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving fin4Equiv2310 (Measure.pi fun _ : Fin 4 => μ)
      (μ.prod (μ.prod (μ.prod μ))) :=
  ((MeasurePreserving.id μ).prod
    (((MeasurePreserving.id μ).prod
      (((MeasurePreserving.id μ).prod (measurePreserving_piUnique (fun _ : Fin 1 => μ))).comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin 2 => μ) 1))).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 2))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => μ) 2)

lemma integral_fin4_prod_gaussian (b : ℝ) (hb : 0 < b) :
    ∫ x : Fin 4 → ℝ, exp (-b * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) = (π / b) ^ 2 := by
  have hmp : MeasurePreserving fin4Equiv2310 (volume : Measure (Fin 4 → ℝ))
      (volume.prod (volume.prod (volume.prod volume))) :=
    measurePreserving_fin4Equiv2310 volume
  let g : ℝ → ℝ := fun t => exp (-b * t ^ 2)
  have hg_val : ∫ t : ℝ, g t = √(π / b) := integral_gaussian b
  have heq : (fun x : Fin 4 → ℝ => exp (-b * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))) =
      fun x => g (fin4Equiv2310 x).1 * (g (fin4Equiv2310 x).2.1 *
        (g (fin4Equiv2310 x).2.2.1 * g (fin4Equiv2310 x).2.2.2)) := by
    ext x
    simp only [fin4Equiv2310_apply, g, ← Real.exp_add]
    congr 1; ring
  rw [heq, hmp.integral_comp' (g := fun p : ℝ × ℝ × ℝ × ℝ => g p.1 * (g p.2.1 * (g p.2.2.1 * g p.2.2.2)))]
  have hprod1 : ∫ p : ℝ × ℝ, g p.1 * g p.2 ∂(volume.prod volume) =
      (∫ t, g t) * (∫ t, g t) :=
    integral_prod_mul g g
  have hprod2 : ∫ p : ℝ × ℝ × ℝ, g p.1 * (g p.2.1 * g p.2.2) ∂(volume.prod (volume.prod volume)) =
      (∫ t, g t) * ((∫ t, g t) * (∫ t, g t)) := by
    rw [integral_prod_mul (μ := volume) (ν := volume.prod volume) g (fun q : ℝ × ℝ => g q.1 * g q.2), hprod1]
  have hprod3 : ∫ p : ℝ × ℝ × ℝ × ℝ, g p.1 * (g p.2.1 * (g p.2.2.1 * g p.2.2.2))
      ∂(volume.prod (volume.prod (volume.prod volume))) =
      (∫ t, g t) * ((∫ t, g t) * ((∫ t, g t) * (∫ t, g t))) := by
    rw [integral_prod_mul (μ := volume) (ν := volume.prod (volume.prod volume))
      g (fun q : ℝ × ℝ × ℝ => g q.1 * (g q.2.1 * g q.2.2)), hprod2]
  rw [hprod3, hg_val]
  have hsq : √(π / b) * √(π / b) = π / b := mul_self_sqrt (by positivity)
  nlinarith [hsq]

lemma integrable_fin4_prod_gaussian (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : Fin 4 → ℝ => exp (-b * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))) := by
  have hmp : MeasurePreserving fin4Equiv2310 (volume : Measure (Fin 4 → ℝ))
      (volume.prod (volume.prod (volume.prod volume))) :=
    measurePreserving_fin4Equiv2310 volume
  let g : ℝ → ℝ := fun t => exp (-b * t ^ 2)
  have hg_int : Integrable g := integrable_exp_neg_mul_sq hb
  have hprod : Integrable (fun p : ℝ × ℝ × ℝ × ℝ => g p.1 * (g p.2.1 * (g p.2.2.1 * g p.2.2.2))) :=
    hg_int.mul_prod (hg_int.mul_prod (hg_int.mul_prod hg_int))
  have heq : (fun x : Fin 4 → ℝ => exp (-b * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))) =
      (fun p : ℝ × ℝ × ℝ × ℝ => g p.1 * (g p.2.1 * (g p.2.2.1 * g p.2.2.2))) ∘ fin4Equiv2310 := by
    ext x
    simp only [Function.comp_apply, fin4Equiv2310_apply, g, ← Real.exp_add]
    congr 1; ring
  rw [heq]
  exact (hmp.integrable_comp_emb fin4Equiv2310.measurableEmbedding).mpr hprod

lemma map_volume_linearEquiv (e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) :
    Measure.map e volume = ENNReal.ofReal |e.symm.toLinearMap.det| • volume := by
  have hmeas : Measurable (e : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
    e.toContinuousLinearEquiv.continuous.measurable
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.addHaar_preimage_linearEquiv,
    Measure.smul_apply, smul_eq_mul]

noncomputable def Tmat (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![√(2 / D u), √(2 / D u) * (3 / 2) * cos u, √(2 / D u) * cos u, √(2 / D u) * (1 / 2) * cos u;
     0, √(3 / 2), √(3 / 2) * (2 / 3), √(3 / 2) * (1 / 3);
     0, 0, √(4 / 3), √(4 / 3) * (1 / 2);
     0, 0, 0, 1]

lemma det_Tmat {u : ℝ} : (Tmat u).det = 2 / √(D u) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Tmat, Matrix.det_fin_three, Fin.succAbove, Fin.succ, Fin.ext_iff]
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]

lemma Tmat_mulVec_sq {u : ℝ} (hD : 0 < D u) (y : Fin 4 → ℝ) :
    ((Tmat u).mulVec y 0) ^ 2 + ((Tmat u).mulVec y 1) ^ 2 +
      ((Tmat u).mulVec y 2) ^ 2 + ((Tmat u).mulVec y 3) ^ 2 = Q u y := by
  rw [Q_sos hD.ne']
  have h0 : √(2 / D u) ^ 2 = 2 / D u := sq_sqrt (by positivity)
  have h1 : √(3 / 2 : ℝ) ^ 2 = 3 / 2 := sq_sqrt (by norm_num)
  have h2 : √(4 / 3 : ℝ) ^ 2 = 4 / 3 := sq_sqrt (by norm_num)
  have m0 : (Tmat u).mulVec y 0 =
      √(2 / D u) * (y 0 + (3 / 2) * cos u * y 1 + cos u * y 2 + (1 / 2) * cos u * y 3) := by
    simp [Tmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have m1 : (Tmat u).mulVec y 1 = √(3 / 2) * (y 1 + (2 / 3) * y 2 + (1 / 3) * y 3) := by
    simp [Tmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have m2 : (Tmat u).mulVec y 2 = √(4 / 3) * (y 2 + (1 / 2) * y 3) := by
    simp [Tmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have m3 : (Tmat u).mulVec y 3 = y 3 := by
    simp [Tmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [m0, m1, m2, m3, mul_pow, mul_pow, mul_pow, h0, h1, h2]

lemma lintegral_exp_neg_Q_full {u : ℝ} (hD : 0 < D u) :
    ∫⁻ y : Fin 4 → ℝ, ENNReal.ofReal (exp (-Q u y / 2)) =
      ENNReal.ofReal (2 * π ^ 2 * √(D u)) := by
  have hdet : (Tmat u).det ≠ 0 := by rw [det_Tmat]; positivity
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := matrixLinearEquiv (Tmat u) hdet
  have hmeas_e : Measurable (e : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
    e.toContinuousLinearEquiv.continuous.measurable
  let Φ : (Fin 4 → ℝ) → ENNReal :=
    fun x => ENNReal.ofReal (exp (-(1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)))
  have hfun : (fun y : Fin 4 → ℝ => ENNReal.ofReal (exp (-Q u y / 2))) = fun y => Φ (e y) := by
    ext y
    simp only [Φ, e, matrixLinearEquiv_apply, Tmat_mulVec_sq hD]
    congr 2; ring
  have hΦ_meas : Measurable Φ := by unfold Φ; fun_prop
  rw [hfun, ← lintegral_map hΦ_meas hmeas_e,
    map_volume_linearEquiv, lintegral_smul_measure, smul_eq_mul, matrixLinearEquiv_symm_det,
    det_Tmat]
  have hgauss : ∫⁻ x : Fin 4 → ℝ, Φ x = ENNReal.ofReal (4 * π ^ 2) := by
    dsimp [Φ]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fin4_prod_gaussian (1 / 2) (by norm_num))
      (ae_of_all _ fun _ => (exp_pos _).le), integral_fin4_prod_gaussian (1 / 2) (by norm_num)]
    congr 1; ring
  rw [hgauss, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
  congr 1
  field_simp [hD.ne']
  ring

lemma integral_t_exp_Ioi (a : ℝ) (ha : 0 ≤ a) :
    ∫ t in Ioi (√a), t * exp (-t ^ 2 / 2) = exp (-a / 2) := by
  let F : ℝ → ℝ := fun t => -exp (-t ^ 2 / 2)
  have hderiv : ∀ t ∈ Ici (√a), HasDerivAt F (t * exp (-t ^ 2 / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-t) t := by
      have h2 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-(2 * t ^ (2 - 1)) / 2) t :=
        ((hasDerivAt_pow 2 t).neg).div_const 2
      exact h2.congr_deriv (by ring)
    exact (h1.exp).neg.congr_deriv (by ring)
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
      have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      have hdiv : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
        hsq.atTop_div_const (by norm_num)
      have hneg := tendsto_neg_atTop_atBot.comp hdiv
      have hfn : Neg.neg ∘ (fun t : ℝ => t ^ 2 / 2) = fun t : ℝ => -t ^ 2 / 2 := by
        ext t; simp [neg_div]
      rwa [hfn] at hneg
    simpa [F] using (tendsto_exp_atBot.comp h1).neg
  have hint : IntegrableOn (fun t : ℝ => t * exp (-t ^ 2 / 2)) (Ioi (√a)) := by
    have hdom : Integrable (fun t : ℝ => (4 : ℝ) * exp (-(1 / 4) * t ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num)).const_mul 4
    refine hdom.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (sqrt_nonneg a).trans ht.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (exp_pos _).le)]
    have hexp : t ^ 2 / 4 + 1 ≤ exp (t ^ 2 / 4) := by linarith [add_one_le_exp (t ^ 2 / 4)]
    have htle : t ≤ t ^ 2 / 4 + 1 := by nlinarith [sq_nonneg (t / 2 - 1)]
    have h1 : t ≤ exp (t ^ 2 / 4) := htle.trans hexp
    have h2 : exp (-t ^ 2 / 2) = exp (-(1 / 4) * t ^ 2) * exp (-(t ^ 2 / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    have h3 : t * exp (-(t ^ 2 / 4)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      exact h1
    nlinarith [exp_pos (-(1 / 4) * t ^ 2)]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp [F, sq_sqrt ha]

lemma lintegral_exp_neg_div_two_eq (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (if a ≤ t ^ 2 then t * exp (-t ^ 2 / 2) else 0) =
      ENNReal.ofReal (exp (-a / 2)) := by
  have hae : (fun t : ℝ => ENNReal.ofReal (if a ≤ t ^ 2 then t * exp (-t ^ 2 / 2) else 0)) =ᵐ[volume.restrict (Ioi 0)]
      (Ioi (√a)).indicator (fun t : ℝ => ENNReal.ofReal (t * exp (-t ^ 2 / 2))) := by
    have hnull : volume ({√a} : Set ℝ) = 0 := volume_singleton
    have hcompl : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ∈ Ioi (0 : ℝ) ∧ t ≠ √a := by
      have h1 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ∈ Ioi (0 : ℝ) :=
        ae_restrict_mem measurableSet_Ioi
      have h2 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ∉ ({√a} : Set ℝ) :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)
      filter_upwards [h1, h2] with t ht1 ht2
      exact ⟨ht1, ht2⟩
    filter_upwards [hcompl] with t ⟨ht0, htne⟩
    have ht0' : 0 < t := ht0
    by_cases hlt : √a < t
    · have hsq : a ≤ t ^ 2 := by
        have := sq_le_sq' (by linarith [sqrt_nonneg a]) hlt.le
        rwa [sq_sqrt ha] at this
      simp [hlt, hsq]
    · have hnot : ¬ a ≤ t ^ 2 := by
        intro hsq
        have hle : √a ≤ t := by
          rw [← Real.sqrt_sq ht0'.le]
          exact Real.sqrt_le_sqrt hsq
        exact hlt (lt_of_le_of_ne hle (Ne.symm htne))
      simp [hlt, hnot]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have hinter : Ioi (√a) ∩ Ioi (0 : ℝ) = Ioi (√a) :=
    inter_eq_left.mpr (Ioi_subset_Ioi (sqrt_nonneg a))
  rw [hinter]
  have hint : IntegrableOn (fun t : ℝ => t * exp (-t ^ 2 / 2)) (Ioi (√a)) := by
    have hdom : Integrable (fun t : ℝ => (4 : ℝ) * exp (-(1 / 4) * t ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num)).const_mul 4
    refine hdom.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (sqrt_nonneg a).trans ht.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (exp_pos _).le)]
    have h1 : t ≤ exp (t ^ 2 / 4) := by
      have hexp := add_one_le_exp (t ^ 2 / 4)
      nlinarith [sq_nonneg (t / 2 - 1)]
    have h2 : exp (-t ^ 2 / 2) = exp (-(1 / 4) * t ^ 2) * exp (-(t ^ 2 / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    have h3 : t * exp (-(t ^ 2 / 4)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      exact h1
    nlinarith [exp_pos (-(1 / 4) * t ^ 2)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg ((sqrt_nonneg a).trans ht.le) (exp_pos _).le)]
  rw [integral_t_exp_Ioi a ha]

lemma lintegral_t5_exp :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 5 * exp (-t ^ 2 / 2)) = ENNReal.ofReal 8 := by
  let F : ℝ → ℝ := fun t => -(t ^ 4 + 4 * t ^ 2 + 8) * exp (-t ^ 2 / 2)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t ^ 5 * exp (-t ^ 2 / 2)) t := by
    intro t _
    have hpoly : HasDerivAt (fun x : ℝ => -(x ^ 4 + 4 * x ^ 2 + 8)) (-(4 * t ^ 3 + 8 * t)) t := by
      exact ((((hasDerivAt_pow 4 t).add ((hasDerivAt_pow 2 t).const_mul 4)).add_const 8).neg).congr_deriv (by ring)
    have hexp : HasDerivAt (fun x : ℝ => exp (-x ^ 2 / 2)) (-t * exp (-t ^ 2 / 2)) t := by
      have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-t) t := by
        have h2 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-(2 * t ^ (2 - 1)) / 2) t :=
          ((hasDerivAt_pow 2 t).neg).div_const 2
        exact h2.congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
    exact (hpoly.mul hexp).congr_deriv (by ring)
  have hbound : ∀ t : ℝ, 0 ≤ t → t ^ 5 * exp (-t ^ 2 / 2) ≤ 4 ^ 5 * exp (-(1 / 4) * t ^ 2) := by
    intro t ht
    have ht1 : t / 4 ≤ exp (t ^ 2 / 20) := by
      have hexp := add_one_le_exp (t ^ 2 / 20)
      nlinarith [sq_nonneg (t - 5 / 2)]
    have h5 : (t / 4) ^ 5 ≤ exp (t ^ 2 / 20) ^ 5 := pow_le_pow_left₀ (by positivity) ht1 5
    rw [← Real.exp_nat_mul] at h5
    have h5' : t ^ 5 ≤ 4 ^ 5 * exp (t ^ 2 / 4) := by
      rw [div_pow] at h5
      have hmul : (5 : ℕ) * (t ^ 2 / 20) = t ^ 2 / 4 := by push_cast; ring
      rw [hmul] at h5
      linarith [mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 4 ^ 5 by norm_num)]
    have hex : exp (-t ^ 2 / 2) = exp (-(1 / 4) * t ^ 2) * exp (-(t ^ 2 / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hex]
    have h6 : t ^ 5 * exp (-(t ^ 2 / 4)) ≤ 4 ^ 5 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      exact h5'
    nlinarith [exp_pos (-(1 / 4) * t ^ 2)]
  have hint : IntegrableOn (fun t : ℝ => t ^ 5 * exp (-t ^ 2 / 2)) (Ioi 0) := by
    have hdom : Integrable (fun t : ℝ => (4 ^ 5 : ℝ) * exp (-(1 / 4) * t ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num)).const_mul (4 ^ 5)
    refine hdom.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht.le 5) (exp_pos _).le)]
    exact hbound t ht.le
  have htend : Tendsto F atTop (𝓝 0) := by
    have hquad : Tendsto (fun t : ℝ => -(1 / 4 : ℝ) * t ^ 2) atTop atBot := by
      have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      have hmul : Tendsto (fun t : ℝ => (1 / 4 : ℝ) * t ^ 2) atTop atTop :=
        hsq.const_mul_atTop (by norm_num)
      have hneg := tendsto_neg_atTop_atBot.comp hmul
      have hfn : Neg.neg ∘ (fun t : ℝ => (1 / 4 : ℝ) * t ^ 2) = fun t : ℝ => -(1 / 4 : ℝ) * t ^ 2 := by
        ext t; simp [neg_mul]
      rwa [hfn] at hneg
    have hzero : Tendsto (fun t : ℝ => (100 : ℝ) * exp (-(1 / 4 : ℝ) * t ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_atBot.comp hquad).const_mul (100 : ℝ)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    have hpos : 0 ≤ t ^ 4 + 4 * t ^ 2 + 8 := by positivity
    rw [show |F t| = (t ^ 4 + 4 * t ^ 2 + 8) * exp (-t ^ 2 / 2) by
      dsimp [F]
      rw [abs_mul, abs_neg, abs_of_nonneg hpos, abs_of_pos (exp_pos _)]]
    have hex : exp (-t ^ 2 / 2) = exp (-(1 / 4) * t ^ 2) * exp (-(t ^ 2 / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hex]
    have hpoly : t ^ 4 + 4 * t ^ 2 + 8 ≤ 100 * exp (t ^ 2 / 4) := by
      have h1 : t ^ 2 / 8 + 1 ≤ exp (t ^ 2 / 8) := by linarith [add_one_le_exp (t ^ 2 / 8)]
      have hsq : (t ^ 2 / 8 + 1) ^ 2 ≤ exp (t ^ 2 / 8) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      rw [← Real.exp_nat_mul] at hsq
      have h2 : (2 : ℕ) * (t ^ 2 / 8) = t ^ 2 / 4 := by push_cast; ring
      rw [h2] at hsq
      nlinarith [sq_nonneg (t ^ 2), sq_nonneg t]
    have h3 : (t ^ 4 + 4 * t ^ 2 + 8) * exp (-(t ^ 2 / 4)) ≤ 100 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      exact hpoly
    nlinarith [exp_pos (-(1 / 4) * t ^ 2)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (pow_nonneg ht.le 5) (exp_pos _).le)]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp [F]

lemma lintegral_exp_neg_Q_cone {u : ℝ} (hD : 0 < D u) (S : Set (Fin 4 → ℝ))
    (hcone : ∀ t : ℝ, 0 < t → (fun y : Fin 4 → ℝ => t • y) ⁻¹' S = S) :
    ∫⁻ y in S, ENNReal.ofReal (exp (-Q u y / 2)) =
      ENNReal.ofReal 8 * volume (S ∩ {y : Fin 4 → ℝ | Q u y ≤ 1}) := by
  have hQnn : ∀ y : Fin 4 → ℝ, 0 ≤ Q u y := by
    intro y
    rw [Q_sos hD.ne']
    positivity
  have hQsmul : ∀ (t : ℝ) (y : Fin 4 → ℝ), Q u (t • y) = t ^ 2 * Q u y := by
    intro t y
    simp only [Q, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have hmeas_fn : Measurable fun p : (Fin 4 → ℝ) × ℝ =>
      ENNReal.ofReal (if Q u p.1 ≤ p.2 ^ 2 then p.2 * exp (-p.2 ^ 2 / 2) else 0) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.ite
    · exact isClosed_le (by unfold Q Ginv H; fun_prop) (by fun_prop) |>.measurableSet
    · fun_prop
    · exact measurable_const
  calc ∫⁻ y in S, ENNReal.ofReal (exp (-Q u y / 2))
      = ∫⁻ y in S, ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (if Q u y ≤ t ^ 2 then t * exp (-t ^ 2 / 2) else 0) := by
        refine lintegral_congr fun y => (lintegral_exp_neg_div_two_eq (Q u y) (hQnn y)).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in S,
          ENNReal.ofReal (if Q u y ≤ t ^ 2 then t * exp (-t ^ 2 / 2) else 0) := by
        exact lintegral_lintegral_swap hmeas_fn.aemeasurable
    _ = ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ 5 * exp (-t ^ 2 / 2)) * volume (S ∩ {y : Fin 4 → ℝ | Q u y ≤ 1}) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        have hSet_meas : MeasurableSet {y : Fin 4 → ℝ | Q u y ≤ t ^ 2} :=
          isClosed_le (by unfold Q Ginv H; fun_prop) continuous_const |>.measurableSet
        have hite : (fun y : Fin 4 → ℝ =>
            ENNReal.ofReal (if Q u y ≤ t ^ 2 then t * exp (-t ^ 2 / 2) else 0)) =
            {y : Fin 4 → ℝ | Q u y ≤ t ^ 2}.indicator
              (fun _ => ENNReal.ofReal (t * exp (-t ^ 2 / 2))) := by
          ext y
          by_cases h : Q u y ≤ t ^ 2 <;> simp [h]
        rw [hite, lintegral_indicator hSet_meas, Measure.restrict_restrict hSet_meas,
          lintegral_const, Measure.restrict_apply_univ, inter_comm]
        have hscale : S ∩ {y : Fin 4 → ℝ | Q u y ≤ t ^ 2} =
            t • (S ∩ {y : Fin 4 → ℝ | Q u y ≤ 1}) := by
          ext y
          simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_smul_set]
          constructor
          · rintro ⟨hyS, hyQ⟩
            refine ⟨t⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ ht0.ne' y⟩
            · have hpre := hcone t ht0
              have : t • (t⁻¹ • y) ∈ S := by rwa [smul_inv_smul₀ ht0.ne']
              exact (Set.ext_iff.mp hpre (t⁻¹ • y)).mp this
            · rw [hQsmul]
              have hinv : (t⁻¹) ^ 2 * Q u y ≤ (t⁻¹) ^ 2 * t ^ 2 :=
                mul_le_mul_of_nonneg_left hyQ (sq_nonneg _)
              have h1 : (t⁻¹) ^ 2 * t ^ 2 = 1 := by field_simp [ht0.ne']
              linarith
          · rintro ⟨x, ⟨hxS, hxQ⟩, rfl⟩
            refine ⟨?_, ?_⟩
            · have hpre := hcone t ht0
              exact (Set.ext_iff.mp hpre x).mpr hxS
            · rw [hQsmul]
              nlinarith [sq_nonneg t]
        rw [hscale, Measure.addHaar_smul_of_nonneg volume ht0.le]
        have hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
        rw [hdim, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg ht0.le (exp_pos _).le)]
        congr 2; ring
    _ = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 5 * exp (-t ^ 2 / 2))) *
          volume (S ∩ {y : Fin 4 → ℝ | Q u y ≤ 1}) := by
        rw [lintegral_mul_const _ (by fun_prop)]
    _ = ENNReal.ofReal 8 * volume (S ∩ {y : Fin 4 → ℝ | Q u y ≤ 1}) := by
        rw [lintegral_t5_exp]

def P_orthant : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ : Fin 4 => Ioi (0 : ℝ))

lemma V_eq_gaussian_integral {u : ℝ} (hD : 0 < D u) :
    V u = (2 * π ^ 2 * √(D u))⁻¹ * ∫ y in P_orthant, exp (-Q u y / 2) := by
  have hdetG : (G u).det ≠ 0 := by rw [det_G]; positivity
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := matrixLinearEquiv (G u) hdetG
  have hQ_pre : ∀ z : Fin 4 → ℝ, dotProduct z ((G u).mulVec z) = Q u (e z) := by
    intro z
    simp only [Q, e, matrixLinearEquiv_apply, Matrix.mulVec_mulVec, Ginv_mul_G hD.ne',
      Matrix.one_mulVec]
    rw [dotProduct_comm]
  let C_nonneg : Set (Fin 4 → ℝ) := {y | 0 ≤ y}
  have hpre1 : {z : Fin 4 → ℝ | dotProduct z ((G u).mulVec z) ≤ 1 ∧ 0 ≤ (G u).mulVec z} =
      e ⁻¹' (C_nonneg ∩ {y | Q u y ≤ 1}) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, C_nonneg, hQ_pre]
    exact and_comm
  have hpre2 : {z : Fin 4 → ℝ | dotProduct z ((G u).mulVec z) ≤ 1} =
      e ⁻¹' (Set.univ ∩ {y | Q u y ≤ 1}) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_univ, true_and, hQ_pre]
  have hV_y : V u = volume.real (C_nonneg ∩ {y | Q u y ≤ 1}) /
      volume.real (Set.univ ∩ {y | Q u y ≤ 1}) := by
    rw [V, hpre1, hpre2]
    simp only [Measure.real, Measure.addHaar_preimage_linearEquiv, ENNReal.toReal_mul]
    have hdet_symm : e.symm.toLinearMap.det ≠ 0 := by
      rw [matrixLinearEquiv_symm_det]; exact inv_ne_zero hdetG
    have hc : ENNReal.ofReal |e.symm.toLinearMap.det| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos]; exact hdet_symm
    have hcr : (ENNReal.ofReal |e.symm.toLinearMap.det|).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hc, ENNReal.ofReal_ne_top⟩
    exact mul_div_mul_left _ _ hcr
  have hC_meas : MeasurableSet C_nonneg := by
    have : C_nonneg = Set.univ.pi (fun _ : Fin 4 => Ici (0 : ℝ)) := by
      ext y; simp [C_nonneg, Pi.le_def]
    rw [this]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ici
  have hC_cone : ∀ t : ℝ, 0 < t → (fun y : Fin 4 → ℝ => t • y) ⁻¹' C_nonneg = C_nonneg := by
    intro t ht; ext y
    simp only [mem_preimage, C_nonneg, mem_ofPred_eq, Pi.le_def, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul]
    exact forall_congr' fun i => mul_nonneg_iff_of_pos_left ht
  have hnum := lintegral_exp_neg_Q_cone hD C_nonneg hC_cone
  have hden := lintegral_exp_neg_Q_cone hD Set.univ (fun _ _ => rfl)
  rw [Measure.restrict_univ, lintegral_exp_neg_Q_full hD] at hden
  have hC_eq_P : (C_nonneg : Set (Fin 4 → ℝ)) =ᵐ[volume] P_orthant := by
    rw [ae_eq_set]
    constructor
    · have hsub : C_nonneg \ P_orthant ⊆ ⋃ i : Fin 4, {y : Fin 4 → ℝ | y i = 0} := by
        intro y ⟨hyC, hyP⟩
        by_contra hnot
        simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnot
        apply hyP
        intro i _
        exact lt_of_le_of_ne (hyC i) (Ne.symm (hnot i))
      exact measure_mono_null hsub (measure_iUnion_null volume_hyperplane_coord_zero)
    · have hemp : P_orthant \ C_nonneg = ∅ := by
        ext y
        simp only [Set.mem_sdiff, P_orthant, C_nonneg, mem_univ_pi, mem_Ioi, mem_ofPred_eq,
          Pi.le_def, Pi.zero_apply, mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun h i => (h i).le
      rw [hemp, measure_empty]
  have hint_full : Integrable (fun y : Fin 4 → ℝ => exp (-Q u y / 2)) := by
    refine ⟨(by unfold Q Ginv H; fun_prop : Continuous fun y => exp (-Q u y / 2)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun y : Fin 4 → ℝ => ‖exp (-Q u y / 2)‖ₑ) =
        fun y => ENNReal.ofReal (exp (-Q u y / 2)) := by
      ext y; rw [Real.enorm_eq_ofReal (exp_pos _).le]
    rw [heq, lintegral_exp_neg_Q_full hD]
    exact ENNReal.ofReal_lt_top
  have hnum_real : (∫ y in P_orthant, exp (-Q u y / 2)) =
      8 * volume.real (C_nonneg ∩ {y | Q u y ≤ 1}) := by
    have h1 := congr_arg ENNReal.toReal hnum
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
    rw [← setIntegral_congr_set hC_eq_P, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => (exp_pos _).le) hint_full.integrableOn.aestronglyMeasurable]
    exact h1
  have hden_real : 2 * π ^ 2 * √(D u) = 8 * volume.real (Set.univ ∩ {y | Q u y ≤ 1}) := by
    have h1 := congr_arg ENNReal.toReal hden
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)] at h1
    exact h1
  rw [hV_y]
  have hden_pos : 0 < 2 * π ^ 2 * √(D u) := by positivity
  have hvol_pos : 0 < volume.real (Set.univ ∩ {y | Q u y ≤ 1}) := by linarith
  rw [hnum_real, hden_real]
  field_simp [hvol_pos.ne']

-- Section 4: 2D Gaussian quadrant integral

lemma integral_2d_quadrant_gaussian {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hdisc : 0 < A * C - B ^ 2) :
    ∫ y2 in Ioi (0 : ℝ), ∫ y3 in Ioi (0 : ℝ),
      exp (-(A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2) / 2) =
      arccos (B / √(A * C)) / √(A * C - B ^ 2) := by
  let S := √(A * C - B ^ 2)
  have hS : 0 < S := sqrt_pos.mpr hdisc
  have hS_sq : S ^ 2 = A * C - B ^ 2 := sq_sqrt hdisc.le
  have hinner : ∀ w : ℝ, w ∈ Ioi (0 : ℝ) →
      ∫⁻ y2 in Ioi (0 : ℝ), ENNReal.ofReal (y2 * exp (-(A + 2 * B * w + C * w ^ 2) * y2 ^ 2 / 2)) =
        ENNReal.ofReal (1 / (A + 2 * B * w + C * w ^ 2)) := by
    intro w hw
    have hw0 : 0 < w := hw
    set q := A + 2 * B * w + C * w ^ 2
    have hq : 0 < q := by positivity
    let F : ℝ → ℝ := fun t => -(1 / q) * exp (-q * t ^ 2 / 2)
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t * exp (-q * t ^ 2 / 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -q * x ^ 2 / 2) (-q * t) t := by
        have h2 := ((hasDerivAt_pow 2 t).const_mul (-q)).div_const 2
        exact h2.congr_deriv (by ring)
      exact ((h1.exp).const_mul (-(1 / q))).congr_deriv (by field_simp [hq.ne'])
    have hint : IntegrableOn (fun t : ℝ => t * exp (-q * t ^ 2 / 2)) (Ioi 0) := by
      have hdom : Integrable (fun t : ℝ => (2 / √q) * exp (-(q / 4) * t ^ 2)) :=
        (integrable_exp_neg_mul_sq (by positivity)).const_mul (2 / √q)
      refine hdom.integrableOn.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0.le (exp_pos _).le)]
      have hsq : √q * √q = q := mul_self_sqrt hq.le
      have h1 : √q * t / 2 ≤ exp (q * t ^ 2 / 4) := by
        have hexp := add_one_le_exp (q * t ^ 2 / 4)
        nlinarith [sq_nonneg (√q * t / 2 - 1), hsq]
      have hex : exp (-q * t ^ 2 / 2) = exp (-(q / 4) * t ^ 2) * exp (-(q * t ^ 2 / 4)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hex]
      have h2 : √q * t / 2 * exp (-(q * t ^ 2 / 4)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
        exact h1
      have h3 : t * exp (-(q * t ^ 2 / 4)) ≤ 2 / √q := by
        rw [le_div_iff₀ (sqrt_pos.mpr hq)]
        linarith
      nlinarith [exp_pos (-(q / 4) * t ^ 2)]
    have htend : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -q * t ^ 2 / 2) atTop atBot := by
        have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
        have hmul : Tendsto (fun t : ℝ => (q / 2) * t ^ 2) atTop atTop :=
          hsq.const_mul_atTop (by positivity)
        have hneg := tendsto_neg_atTop_atBot.comp hmul
        have hfn : Neg.neg ∘ (fun t : ℝ => (q / 2) * t ^ 2) = fun t : ℝ => -q * t ^ 2 / 2 := by
          ext t; simp; ring
        rwa [hfn] at hneg
      have h2 := (tendsto_exp_atBot.comp h1).const_mul (-(1 / q))
      simpa [F] using h2
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg ht.le (exp_pos _).le)]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    simp [F]
  have houter : ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (1 / (A + 2 * B * w + C * w ^ 2)) =
      ENNReal.ofReal (arccos (B / √(A * C)) / S) := by
    let F : ℝ → ℝ := fun w => (1 / S) * arctan ((C * w + B) / S)
    have hderiv : ∀ w ∈ Ici (0 : ℝ), HasDerivAt F (1 / (A + 2 * B * w + C * w ^ 2)) w := by
      intro w _
      have hlin : HasDerivAt (fun x : ℝ => (C * x + B) / S) (C / S) w := by
        exact ((((hasDerivAt_id w).const_mul C).add_const B).div_const S).congr_deriv (by ring)
      have harc := (hasDerivAt_arctan ((C * w + B) / S)).comp w hlin
      have hpos : 0 < A + 2 * B * w + C * w ^ 2 := by
        have h1 : A * (A + 2 * B * w + C * w ^ 2) = (A + B * w) ^ 2 + (A * C - B ^ 2) * w ^ 2 := by ring
        have h2 : 0 < A * (A + 2 * B * w + C * w ^ 2) := by
          rw [h1]
          have h3 : 0 ≤ (A + B * w) ^ 2 := sq_nonneg _
          have h4 : 0 ≤ (A * C - B ^ 2) * w ^ 2 := mul_nonneg hdisc.le (sq_nonneg w)
          by_cases hwz : w = 0
          · subst hwz; nlinarith
          · have : 0 < (A * C - B ^ 2) * w ^ 2 := mul_pos hdisc (sq_pos_of_ne_zero hwz)
            linarith
        nlinarith
      refine (harc.const_mul (1 / S)).congr_deriv ?_
      have h1 : 1 + ((C * w + B) / S) ^ 2 = C * (A + 2 * B * w + C * w ^ 2) / S ^ 2 := by
        field_simp [hS.ne']
        linear_combination hS_sq
      rw [h1]
      field_simp [hS.ne', hpos.ne', hC.ne']
    have hint : IntegrableOn (fun w : ℝ => 1 / (A + 2 * B * w + C * w ^ 2)) (Ioi 0) := by
      have hdom : Integrable (fun w : ℝ => (1 / min A C) * (1 + w ^ 2)⁻¹) :=
        integrable_inv_one_add_sq.const_mul (1 / min A C)
      refine hdom.integrableOn.mono' (by
        have hcont : ContinuousOn (fun w : ℝ => 1 / (A + 2 * B * w + C * w ^ 2)) (Ioi 0) := by
          apply ContinuousOn.div continuousOn_const (by fun_prop)
          intro w hw
          have hw0 : 0 < w := hw
          positivity
        exact hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw0 : 0 < w := hw
      have hq : 0 < A + 2 * B * w + C * w ^ 2 := by positivity
      have hm : 0 < min A C := lt_min hA hC
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [one_div, one_div, ← mul_inv]
      apply inv_anti₀ (by positivity)
      have h1 : min A C ≤ A := min_le_left A C
      have h2 : min A C ≤ C := min_le_right A C
      nlinarith [sq_nonneg w, mul_pos hB hw0]
    have htend : Tendsto F atTop (𝓝 ((1 / S) * (π / 2))) := by
      have hlin : Tendsto (fun w : ℝ => (C * w + B) / S) atTop atTop := by
        have h1 : Tendsto (fun w : ℝ => C * w) atTop atTop :=
          tendsto_id.const_mul_atTop hC
        have h2 : Tendsto (fun w : ℝ => C * w + B) atTop atTop :=
          h1.atTop_add tendsto_const_nhds
        exact h2.atTop_div_const hS
      exact (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp hlin).const_mul (1 / S)
    have hval : ∫ w in Ioi (0 : ℝ), 1 / (A + 2 * B * w + C * w ^ 2) =
        arccos (B / √(A * C)) / S := by
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
      simp only [F, mul_zero, zero_add]
      have hangle : π / 2 - arctan (B / S) = arccos (B / √(A * C)) := by
        have hBS : 0 < B / S := div_pos hB hS
        have hθ1 : 0 ≤ π / 2 - arctan (B / S) := by linarith [arctan_lt_pi_div_two (B / S)]
        have hθ2 : π / 2 - arctan (B / S) ≤ π := by
          linarith [arctan_pos.mpr hBS, pi_pos]
        rw [← arccos_cos hθ1 hθ2, cos_pi_div_two_sub, sin_arctan]
        congr 1
        have h1 : √(1 + (B / S) ^ 2) = √(A * C) / S := by
          have hsq : 1 + (B / S) ^ 2 = (A * C) / S ^ 2 := by
            field_simp [hS.ne']
            linarith [hS_sq]
          rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hS.le]
        rw [h1]
        field_simp [hS.ne']
      rw [← hangle]
      ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => by
        have hw0 : 0 < w := hw; positivity), hval]
  have hdouble :
      ∫⁻ y2 in Ioi (0 : ℝ), ∫⁻ y3 in Ioi (0 : ℝ),
        ENNReal.ofReal (exp (-(A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2) / 2)) =
      ENNReal.ofReal (arccos (B / √(A * C)) / S) := by
    have hscale : ∀ y2 : ℝ, y2 ∈ Ioi (0 : ℝ) →
        ∫⁻ y3 in Ioi (0 : ℝ),
          ENNReal.ofReal (exp (-(A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2) / 2)) =
        ∫⁻ w in Ioi (0 : ℝ),
          ENNReal.ofReal (y2 * exp (-(A + 2 * B * w + C * w ^ 2) * y2 ^ 2 / 2)) := by
      intro y2 hy2
      have hy20 : 0 < y2 := hy2
      have hmul : ∫ y3 in Ioi (0 : ℝ),
          exp (-(A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2) / 2) =
          ∫ w in Ioi (0 : ℝ), y2 * exp (-(A + 2 * B * w + C * w ^ 2) * y2 ^ 2 / 2) := by
        have hsub := integral_comp_mul_left_Ioi'
          (fun y3 => exp (-(A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2) / 2)) 0 hy20
        rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hsub
        rw [← hsub]
        refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
        congr 2; ring
      have hint1 : IntegrableOn (fun y3 : ℝ =>
          exp (-(A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2) / 2)) (Ioi 0) := by
        have hdom : Integrable (fun y3 : ℝ => exp (-(C / 2) * y3 ^ 2)) :=
          integrable_exp_neg_mul_sq (by positivity)
        refine hdom.integrableOn.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y3 hy3
        have hy30 : 0 < y3 := hy3
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg y2, mul_pos hy20 hy30]
      have hint2 : IntegrableOn (fun w : ℝ =>
          y2 * exp (-(A + 2 * B * w + C * w ^ 2) * y2 ^ 2 / 2)) (Ioi 0) := by
        have hdom : Integrable (fun w : ℝ => y2 * exp (-(C * y2 ^ 2 / 2) * w ^ 2)) :=
          (integrable_exp_neg_mul_sq (by positivity)).const_mul y2
        refine hdom.integrableOn.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        have hw0 : 0 < w := hw
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy20.le (exp_pos _).le)]
        apply mul_le_mul_of_nonneg_left _ hy20.le
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg y2, mul_pos hB hw0]
      rw [← ofReal_integral_eq_lintegral_ofReal hint1
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => (exp_pos _).le),
        ← ofReal_integral_eq_lintegral_ofReal hint2
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => mul_nonneg hy20.le (exp_pos _).le),
        hmul]
    calc ∫⁻ y2 in Ioi (0 : ℝ), ∫⁻ y3 in Ioi (0 : ℝ),
            ENNReal.ofReal (exp (-(A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2) / 2))
        = ∫⁻ y2 in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ),
            ENNReal.ofReal (y2 * exp (-(A + 2 * B * w + C * w ^ 2) * y2 ^ 2 / 2)) :=
          setLIntegral_congr_fun measurableSet_Ioi hscale
      _ = ∫⁻ w in Ioi (0 : ℝ), ∫⁻ y2 in Ioi (0 : ℝ),
            ENNReal.ofReal (y2 * exp (-(A + 2 * B * w + C * w ^ 2) * y2 ^ 2 / 2)) :=
          lintegral_lintegral_swap (by fun_prop : Measurable fun p : ℝ × ℝ =>
            ENNReal.ofReal (p.1 * exp (-(A + 2 * B * p.2 + C * p.2 ^ 2) * p.1 ^ 2 / 2))).aemeasurable
      _ = ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (1 / (A + 2 * B * w + C * w ^ 2)) :=
          setLIntegral_congr_fun measurableSet_Ioi hinner
      _ = ENNReal.ofReal (arccos (B / √(A * C)) / S) := houter
  have houter_nonneg : ∀ y2 : ℝ,
      0 ≤ ∫ y3 in Ioi (0 : ℝ), exp (-(A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2) / 2) :=
    fun _ => integral_nonneg fun _ => (exp_pos _).le
  have houter_meas : AEStronglyMeasurable (fun y2 : ℝ =>
      ∫ y3 in Ioi (0 : ℝ), exp (-(A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2) / 2))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun p : ℝ × ℝ =>
      exp (-(A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2) / 2))).integral_prod_right'
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ houter_nonneg) houter_meas]
  have hcongr : ∫⁻ y2 in Ioi (0 : ℝ),
      ENNReal.ofReal (∫ y3 in Ioi (0 : ℝ),
        exp (-(A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2) / 2)) =
      ∫⁻ y2 in Ioi (0 : ℝ), ∫⁻ y3 in Ioi (0 : ℝ),
        ENNReal.ofReal (exp (-(A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2) / 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y2 hy2 => ?_
    have hy20 : 0 < y2 := hy2
    have hint : IntegrableOn (fun y3 : ℝ =>
        exp (-(A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2) / 2)) (Ioi 0) := by
      have hdom : Integrable (fun y3 : ℝ => exp (-(C / 2) * y3 ^ 2)) :=
        integrable_exp_neg_mul_sq (by positivity)
      refine hdom.integrableOn.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y3 hy3
      have hy30 : 0 < y3 := hy3
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg y2, mul_pos hy20 hy30]
    exact ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => (exp_pos _).le)
  rw [hcongr, hdouble, ENNReal.toReal_ofReal (div_nonneg (arccos_nonneg _) hS.le)]

-- Section 5: Plackett differentiation under the integral sign and Schlafli derivative

noncomputable def fDens (u : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  (√(D u))⁻¹ * exp (-Q u y / 2)

noncomputable def L0 (u : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  2 * y 0 + 3 * cos u * y 1 + 2 * cos u * y 2 + cos u * y 3

noncomputable def L1 (u : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  3 * cos u * y 0 + 3 * y 1 + 2 * y 2 + y 3

noncomputable def gDens (u : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  -(L1 u y / D u) * fDens u y

noncomputable def hDens (u : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  (-3 * cos u / D u + L0 u y * L1 u y / D u ^ 2) * fDens u y

noncomputable def fDeriv (u : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  sin u * hDens u y

lemma hasDerivAt_D (u : ℝ) : HasDerivAt D (6 * cos u * sin u) u := by
  unfold D
  have hcos : HasDerivAt (fun v => cos v ^ 2) (2 * cos u * (-sin u)) u :=
    ((hasDerivAt_cos u).pow 2).congr_deriv (by ring)
  exact ((hasDerivAt_const u (2 : ℝ)).sub (hcos.const_mul 3)).congr_deriv (by ring)

lemma hasDerivAt_fDens_u {u : ℝ} (hD : 0 < D u) (y : Fin 4 → ℝ) :
    HasDerivAt (fun v => fDens v y) (fDeriv u y) u := by
  have hsqrt : HasDerivAt (fun v => √(D v)) ((6 * cos u * sin u) / (2 * √(D u))) u :=
    (hasDerivAt_D u).sqrt hD.ne'
  have hinv : HasDerivAt (fun v => (√(D v))⁻¹)
      (-((6 * cos u * sin u) / (2 * √(D u))) / (√(D u)) ^ 2) u :=
    hsqrt.inv (sqrt_pos.mpr hD).ne'
  set dH_dc := -8 * cos u * y 2 ^ 2 - 8 * cos u * y 3 ^ 2 +
      6 * y 0 * y 1 + 4 * y 0 * y 2 + 2 * y 0 * y 3 - 8 * cos u * y 2 * y 3
  have hdH : HasDerivAt (fun v => Hquad v y) ((-sin u) * dH_dc) u := by
    have hfn : (fun v => Hquad v y) = fun v =>
        2 * y 0 ^ 2 + 3 * y 1 ^ 2 + (4 - 4 * cos v ^ 2) * y 2 ^ 2 +
        (3 - 4 * cos v ^ 2) * y 3 ^ 2 + 6 * cos v * y 0 * y 1 + 4 * cos v * y 0 * y 2 +
        2 * cos v * y 0 * y 3 + 4 * y 1 * y 2 + 2 * y 1 * y 3 +
        (4 - 4 * cos v ^ 2) * y 2 * y 3 := by
      ext v; exact Hquad_eq v y
    rw [hfn]
    have hc := hasDerivAt_cos u
    have hc2 : HasDerivAt (fun v => cos v ^ 2) (2 * cos u * (-sin u)) u :=
      (hc.pow 2).congr_deriv (by ring)
    have h1 := hasDerivAt_const u (2 * y 0 ^ 2 + 3 * y 1 ^ 2)
    have h2 := ((hasDerivAt_const u (4 : ℝ)).sub (hc2.const_mul 4)).mul_const (y 2 ^ 2)
    have h3 := ((hasDerivAt_const u (3 : ℝ)).sub (hc2.const_mul 4)).mul_const (y 3 ^ 2)
    have h4 := ((hc.const_mul 6).mul_const (y 0)).mul_const (y 1)
    have h5 := ((hc.const_mul 4).mul_const (y 0)).mul_const (y 2)
    have h6 := ((hc.const_mul 2).mul_const (y 0)).mul_const (y 3)
    have h7 := hasDerivAt_const u (4 * y 1 * y 2)
    have h8 := hasDerivAt_const u (2 * y 1 * y 3)
    have h9 := (((hasDerivAt_const u (4 : ℝ)).sub (hc2.const_mul 4)).mul_const (y 2)).mul_const (y 3)
    exact (((((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9)).congr_deriv
      (by dsimp [dH_dc]; ring)
  have hdQ : HasDerivAt (fun v => -Q v y / 2)
      (-(((-sin u) * dH_dc * D u - Hquad u y * (6 * cos u * sin u)) / D u ^ 2) / 2) u := by
    have hfn : (fun v => -Q v y / 2) = fun v => -(Hquad v y / D v) / 2 := by
      ext v; rw [Q_eq]
    rw [hfn]
    exact (((hdH.div (hasDerivAt_D u) hD.ne').neg).div_const 2)
  have hexp : HasDerivAt (fun v => exp (-Q v y / 2))
      (exp (-Q u y / 2) * (-(((-sin u) * dH_dc * D u - Hquad u y * (6 * cos u * sin u)) / D u ^ 2) / 2)) u :=
    hdQ.exp
  have hprod := hinv.mul hexp
  refine hprod.congr_deriv ?_
  have hplackett : dH_dc * D u + 6 * cos u * Hquad u y = 2 * L0 u y * L1 u y := by
    dsimp [dH_dc]
    rw [Hquad_eq, D, L0, L1]
    ring
  have hsq : √(D u) ^ 2 = D u := sq_sqrt hD.le
  have hspos : √(D u) ≠ 0 := (sqrt_pos.mpr hD).ne'
  have hterm : -((-sin u * dH_dc * D u - Hquad u y * (6 * cos u * sin u)) / D u ^ 2) / 2 =
      sin u * (L0 u y * L1 u y / D u ^ 2) := by
    field_simp [hD.ne']
    linear_combination sin u * hplackett
  have hinv_simp : -(6 * cos u * sin u / (2 * √(D u))) / √(D u) ^ 2 =
      sin u * (-3 * cos u / D u) * (√(D u))⁻¹ := by
    rw [hsq]
    field_simp [hD.ne', hspos]
    ring
  rw [hterm, hinv_simp]
  simp only [fDeriv, hDens, fDens]
  ring

lemma hasDerivAt_fDens_y1 {u : ℝ} (hD : 0 < D u) (y0 y1 y2 y3 : ℝ) :
    HasDerivAt (fun t => fDens u ![y0, t, y2, y3]) (gDens u ![y0, y1, y2, y3]) y1 := by
  have hQ : HasDerivAt (fun t => -Q u ![y0, t, y2, y3] / 2)
      (-(L1 u ![y0, y1, y2, y3] / D u)) y1 := by
    have hfn : (fun t => -Q u ![y0, t, y2, y3] / 2) = fun t =>
        -(2 * y0 ^ 2 + 3 * t ^ 2 + (4 - 4 * cos u ^ 2) * y2 ^ 2 +
          (3 - 4 * cos u ^ 2) * y3 ^ 2 + 6 * cos u * y0 * t + 4 * cos u * y0 * y2 +
          2 * cos u * y0 * y3 + 4 * t * y2 + 2 * t * y3 +
          (4 - 4 * cos u ^ 2) * y2 * y3) / (2 * D u) := by
      ext t; rw [Q_eq, Hquad_eq]; simp; ring
    rw [hfn]
    have hd : HasDerivAt (fun t : ℝ =>
        2 * y0 ^ 2 + 3 * t ^ 2 + (4 - 4 * cos u ^ 2) * y2 ^ 2 +
        (3 - 4 * cos u ^ 2) * y3 ^ 2 + 6 * cos u * y0 * t + 4 * cos u * y0 * y2 +
        2 * cos u * y0 * y3 + 4 * t * y2 + 2 * t * y3 +
        (4 - 4 * cos u ^ 2) * y2 * y3)
        (6 * y1 + 6 * cos u * y0 + 4 * y2 + 2 * y3) y1 := by
      have hi := hasDerivAt_id y1
      have hi2 := hasDerivAt_pow 2 y1
      have h1 := (hasDerivAt_const y1 (2 * y0 ^ 2)).add (hi2.const_mul 3)
      have h2 := (h1.add (hasDerivAt_const y1 ((4 - 4 * cos u ^ 2) * y2 ^ 2))).add
        (hasDerivAt_const y1 ((3 - 4 * cos u ^ 2) * y3 ^ 2))
      have h3 := (h2.add (hi.const_mul (6 * cos u * y0))).add
        (hasDerivAt_const y1 (4 * cos u * y0 * y2))
      have h4 := (h3.add (hasDerivAt_const y1 (2 * cos u * y0 * y3))).add
        ((hi.const_mul 4).mul_const y2)
      have h5 := (h4.add ((hi.const_mul 2).mul_const y3)).add
        (hasDerivAt_const y1 ((4 - 4 * cos u ^ 2) * y2 * y3))
      exact h5.congr_deriv (by ring)
    refine ((hd.neg).div_const (2 * D u)).congr_deriv ?_
    simp [L1]; field_simp [hD.ne']; ring
  exact ((hQ.exp).const_mul (√(D u))⁻¹).congr_deriv (by simp [gDens, fDens]; ring)

lemma hasDerivAt_gDens_y0 {u : ℝ} (hD : 0 < D u) (y0 y1 y2 y3 : ℝ) :
    HasDerivAt (fun t => gDens u ![t, y1, y2, y3]) (hDens u ![y0, y1, y2, y3]) y0 := by
  have hQ : HasDerivAt (fun t => -Q u ![t, y1, y2, y3] / 2)
      (-(L0 u ![y0, y1, y2, y3] / D u)) y0 := by
    have hfn : (fun t => -Q u ![t, y1, y2, y3] / 2) = fun t =>
        -(2 * t ^ 2 + 3 * y1 ^ 2 + (4 - 4 * cos u ^ 2) * y2 ^ 2 +
          (3 - 4 * cos u ^ 2) * y3 ^ 2 + 6 * cos u * t * y1 + 4 * cos u * t * y2 +
          2 * cos u * t * y3 + 4 * y1 * y2 + 2 * y1 * y3 +
          (4 - 4 * cos u ^ 2) * y2 * y3) / (2 * D u) := by
      ext t; rw [Q_eq, Hquad_eq]; simp; ring
    rw [hfn]
    have hd : HasDerivAt (fun t : ℝ =>
        2 * t ^ 2 + 3 * y1 ^ 2 + (4 - 4 * cos u ^ 2) * y2 ^ 2 +
        (3 - 4 * cos u ^ 2) * y3 ^ 2 + 6 * cos u * t * y1 + 4 * cos u * t * y2 +
        2 * cos u * t * y3 + 4 * y1 * y2 + 2 * y1 * y3 +
        (4 - 4 * cos u ^ 2) * y2 * y3)
        (4 * y0 + 6 * cos u * y1 + 4 * cos u * y2 + 2 * cos u * y3) y0 := by
      have hi := hasDerivAt_id y0
      have hi2 := hasDerivAt_pow 2 y0
      have h1 := (hi2.const_mul 2).add (hasDerivAt_const y0 (3 * y1 ^ 2))
      have h2 := (h1.add (hasDerivAt_const y0 ((4 - 4 * cos u ^ 2) * y2 ^ 2))).add
        (hasDerivAt_const y0 ((3 - 4 * cos u ^ 2) * y3 ^ 2))
      have h3 := (h2.add ((hi.const_mul (6 * cos u)).mul_const y1)).add
        ((hi.const_mul (4 * cos u)).mul_const y2)
      have h4 := (h3.add ((hi.const_mul (2 * cos u)).mul_const y3)).add
        (hasDerivAt_const y0 (4 * y1 * y2))
      have h5 := (h4.add (hasDerivAt_const y0 (2 * y1 * y3))).add
        (hasDerivAt_const y0 ((4 - 4 * cos u ^ 2) * y2 * y3))
      exact h5.congr_deriv (by ring)
    refine ((hd.neg).div_const (2 * D u)).congr_deriv ?_
    simp [L0]; field_simp [hD.ne']; ring
  have hf : HasDerivAt (fun t => fDens u ![t, y1, y2, y3])
      (-(L0 u ![y0, y1, y2, y3] / D u) * fDens u ![y0, y1, y2, y3]) y0 :=
    ((hQ.exp).const_mul (√(D u))⁻¹).congr_deriv (by simp [fDens]; ring)
  have hL : HasDerivAt (fun t => -(L1 u ![t, y1, y2, y3] / D u)) (-3 * cos u / D u) y0 := by
    have hfn : (fun t => -(L1 u ![t, y1, y2, y3] / D u)) =
        fun t => -((3 * cos u * t + 3 * y1 + 2 * y2 + y3) / D u) := by
      ext t; simp [L1]
    rw [hfn]
    have hd := ((((hasDerivAt_id y0).const_mul (3 * cos u)).add_const (3 * y1)).add_const (2 * y2)).add_const y3
    exact ((hd.div_const (D u)).neg).congr_deriv (by ring)
  exact (hL.mul hf).congr_deriv (by simp [hDens]; ring)

lemma inv_sqrt_D_le_two {u : ℝ} (hDu : 1 / 4 < D u) : (√(D u))⁻¹ ≤ 2 := by
  have hsqrt_ge : 1 / 2 ≤ √(D u) := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hDu.le
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

lemma fDens_le_two_exp {u : ℝ} (hDu : 1 / 4 < D u) (hcu : 0 < cos u)
    {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) :
    fDens u y ≤ 2 * exp (-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) / 2) := by
  have hDpos : 0 < D u := by linarith
  have hQge := Q_ge_sum_sq_of_nonneg hDpos hcu.le hy
  have hinv_le := inv_sqrt_D_le_two hDu
  have hexp_le : exp (-Q u y / 2) ≤ exp (-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  unfold fDens
  exact mul_le_mul hinv_le hexp_le (exp_pos _).le (by norm_num)

lemma abs_hDens_le {u : ℝ} (hDu : 1 / 4 < D u) (hcu : 0 < cos u)
    {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) :
    |hDens u y| ≤ 20000 * exp (-(1 / 4) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) := by
  have hDpos : 0 < D u := by linarith
  set r2 := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2
  have hf_le : fDens u y ≤ 2 * exp (-r2 / 2) := fDens_le_two_exp hDu hcu hy
  have hf_nn : 0 ≤ fDens u y := by unfold fDens; positivity
  have hcu_le : cos u ≤ 1 := cos_le_one u
  have hL0_nn : 0 ≤ L0 u y := by
    unfold L0; nlinarith [hy 0, hy 1, hy 2, hy 3]
  have hL1_nn : 0 ≤ L1 u y := by
    unfold L1; nlinarith [hy 0, hy 1, hy 2, hy 3]
  have hL0_le : L0 u y ≤ 3 * (y 0 + y 1 + y 2 + y 3) := by
    unfold L0; nlinarith [hy 0, hy 1, hy 2, hy 3]
  have hL1_le : L1 u y ≤ 3 * (y 0 + y 1 + y 2 + y 3) := by
    unfold L1; nlinarith [hy 0, hy 1, hy 2, hy 3]
  have hsum_sq : (y 0 + y 1 + y 2 + y 3) ^ 2 ≤ 4 * r2 := by
    dsimp [r2]
    nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 0 - y 2), sq_nonneg (y 0 - y 3),
      sq_nonneg (y 1 - y 2), sq_nonneg (y 1 - y 3), sq_nonneg (y 2 - y 3)]
  have hLprod : L0 u y * L1 u y ≤ 36 * r2 := by
    have h1 : L0 u y * L1 u y ≤ (3 * (y 0 + y 1 + y 2 + y 3)) ^ 2 := by
      rw [sq]
      exact mul_le_mul hL0_le hL1_le hL1_nn (by linarith [hy 0, hy 1, hy 2, hy 3])
    nlinarith
  have hcoef_le : |-3 * cos u / D u + L0 u y * L1 u y / D u ^ 2| ≤ 12 + 576 * r2 := by
    have h1 : 3 * cos u / D u ≤ 12 := by rw [div_le_iff₀ hDpos]; linarith
    have h2 : L0 u y * L1 u y / D u ^ 2 ≤ 576 * r2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hDpos)]
      have hsq : 1 / 16 ≤ D u ^ 2 := by nlinarith
      nlinarith
    have h3 : 0 ≤ 3 * cos u / D u := by positivity
    have h4 : 0 ≤ L0 u y * L1 u y / D u ^ 2 := by positivity
    have hneg : -3 * cos u / D u = -(3 * cos u / D u) := by ring
    rw [hneg, abs_le]; constructor <;> linarith
  simp only [hDens, abs_mul, abs_of_nonneg hf_nn]
  have ha : |-3 * cos u / D u + L0 u y * L1 u y / D u ^ 2| * fDens u y ≤
      (12 + 576 * r2) * (2 * exp (-r2 / 2)) :=
    mul_le_mul hcoef_le hf_le hf_nn (by positivity)
  have hb : (12 + 576 * r2) * (2 * exp (-r2 / 2)) ≤ 20000 * exp (-(1 / 4) * r2) := by
    have hr2_nn : 0 ≤ r2 := by positivity
    have hexp_ge : 1 + r2 / 4 ≤ exp (r2 / 4) := by linarith [add_one_le_exp (r2 / 4)]
    have hlin : (12 + 576 * r2) * 2 ≤ 20000 * exp (r2 / 4) := by nlinarith
    have hex : exp (-r2 / 2) = exp (-(1 / 4) * r2) * exp (-(r2 / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hex]
    have h3 : (12 + 576 * r2) * 2 * exp (-(r2 / 4)) ≤ 20000 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      exact hlin
    nlinarith [exp_pos (-(1 / 4) * r2)]
  exact ha.trans hb

lemma norm_fDeriv_le_bound {u : ℝ} (hDu : 1 / 4 < D u) (hcu : 0 < cos u)
    {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ‖fDeriv u y‖ ≤ 20000 * exp (-(1 / 4) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) := by
  rw [Real.norm_eq_abs, fDeriv, abs_mul]
  have h1 := abs_hDens_le hDu hcu hy
  have h2 : |sin u| ≤ 1 := abs_sin_le_one u
  have h3 : 0 ≤ |hDens u y| := abs_nonneg _
  nlinarith

lemma abs_gDens_le_exp {u : ℝ} (hDu : 1 / 4 < D u) (hcu : 0 < cos u)
    {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) (k : Fin 4) :
    |gDens u y| ≤ 100 * (1 + (y 0 + y 1 + y 2 + y 3 - y k)) * exp (-(1 / 4) * (y k) ^ 2) := by
  have hDpos : 0 < D u := by linarith
  have hf_le := fDens_le_two_exp hDu hcu hy
  have hf_nn : 0 ≤ fDens u y := by unfold fDens; positivity
  have hL1_nn : 0 ≤ L1 u y := by unfold L1; nlinarith [hy 0, hy 1, hy 2, hy 3]
  have hL1_le : L1 u y ≤ 3 * (y 0 + y 1 + y 2 + y 3) := by
    unfold L1; nlinarith [hy 0, hy 1, hy 2, hy 3, cos_le_one u]
  have hdiv : L1 u y / D u ≤ 12 * (y 0 + y 1 + y 2 + y 3) := by
    rw [div_le_iff₀ hDpos]; nlinarith [hy 0, hy 1, hy 2, hy 3]
  have htk_le : (y k) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
    fin_cases k <;> dsimp <;>
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have hexp_le : exp (-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) / 2) ≤ exp (-(y k) ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hf_le' : fDens u y ≤ 2 * exp (-(y k) ^ 2 / 2) := by linarith
  rw [gDens, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hL1_nn hDpos.le), abs_of_nonneg hf_nn]
  have ha : L1 u y / D u * fDens u y ≤ 24 * (y 0 + y 1 + y 2 + y 3) * exp (-(y k) ^ 2 / 2) := by
    have := mul_le_mul hdiv hf_le' hf_nn (by linarith [hy 0, hy 1, hy 2, hy 3])
    linarith
  have hex : exp (-(y k) ^ 2 / 2) = exp (-(1 / 4) * (y k) ^ 2) * exp (-((y k) ^ 2 / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hex] at ha
  have hrest_nn : 0 ≤ y 0 + y 1 + y 2 + y 3 - y k := by
    fin_cases k <;> dsimp <;> linarith [hy 0, hy 1, hy 2, hy 3]
  have hlin : 24 * (y 0 + y 1 + y 2 + y 3) ≤
      100 * (1 + (y 0 + y 1 + y 2 + y 3 - y k)) * exp ((y k) ^ 2 / 4) := by
    have hexp_ge : 1 + (y k) ^ 2 / 4 ≤ exp ((y k) ^ 2 / 4) := by
      linarith [add_one_le_exp ((y k) ^ 2 / 4)]
    have hyk_le : y k ≤ 1 + (y k) ^ 2 / 4 := by nlinarith [sq_nonneg (y k / 2 - 1)]
    nlinarith [hy k]
  have hb : 24 * (y 0 + y 1 + y 2 + y 3) * exp (-((y k) ^ 2 / 4)) ≤
      100 * (1 + (y 0 + y 1 + y 2 + y 3 - y k)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    exact hlin
  nlinarith [exp_pos (-(1 / 4) * (y k) ^ 2)]

lemma tendsto_exp_neg_mul_sq_atTop (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => exp (-c * t ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hmul : Tendsto (fun t : ℝ => c * t ^ 2) atTop atTop := hsq.const_mul_atTop hc
  have hneg := tendsto_neg_atTop_atBot.comp hmul
  have hfn : Neg.neg ∘ (fun t : ℝ => c * t ^ 2) = fun t : ℝ => -c * t ^ 2 := by
    ext t; simp [neg_mul]
  rw [hfn] at hneg
  exact tendsto_exp_atBot.comp hneg

lemma ftc_y0_eval {u0 : ℝ} (hDu : 1 / 4 < D u0) (hcu : 0 < cos u0)
    {y2 y3 y1 : ℝ} (hy2 : 0 < y2) (hy3 : 0 < y3) (hy1 : 0 < y1) :
    ∫ y0 in Ioi (0 : ℝ), fDeriv u0 ![y0, y1, y2, y3] =
      sin u0 * (-gDens u0 ![0, y1, y2, y3]) := by
  have hD_pos : 0 < D u0 := by linarith
  simp only [fDeriv, integral_const_mul]
  congr 1
  have hderiv0 : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => gDens u0 ![x, y1, y2, y3]) (hDens u0 ![t, y1, y2, y3]) t :=
    fun t _ => hasDerivAt_gDens_y0 hD_pos t y1 y2 y3
  have hint0 : IntegrableOn (fun t => hDens u0 ![t, y1, y2, y3]) (Ioi 0) := by
    have hdom : Integrable (fun t : ℝ => (20000 : ℝ) * exp (-(1 / 4) * t ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num)).const_mul 20000
    refine hdom.integrableOn.mono' (by unfold hDens fDens L0 L1 Q Ginv H; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := ht.le
    rw [Real.norm_eq_abs]
    have h1 := abs_hDens_le hDu hcu (y := ![t, y1, y2, y3])
      (by intro i; fin_cases i <;> dsimp <;> linarith)
    have h2 : exp (-(1 / 4) * (t ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2)) ≤ exp (-(1 / 4) * t ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y1, sq_nonneg y2, sq_nonneg y3])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
    linarith
  have htend0 : Tendsto (fun t => gDens u0 ![t, y1, y2, y3]) atTop (𝓝 0) := by
    let Cg := 100 * (1 + (y1 + y2 + y3))
    have hzero : Tendsto (fun t : ℝ => Cg * exp (-(1 / 4 : ℝ) * t ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_sq_atTop (1 / 4) (by norm_num)).const_mul Cg
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    have h1 := abs_gDens_le_exp hDu hcu (y := ![t, y1, y2, y3])
      (by intro i; fin_cases i <;> dsimp <;> linarith) 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
    have hsub : t + y1 + y2 + y3 - t = y1 + y2 + y3 := by ring
    rwa [hsub] at h1
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv0 hint0 htend0, zero_sub]

lemma ftc_y1_eval {u0 : ℝ} (hDu : 1 / 4 < D u0) (hcu : 0 < cos u0)
    {y2 y3 : ℝ} (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ∫ y1 in Ioi (0 : ℝ), (-gDens u0 ![0, y1, y2, y3]) = fDens u0 ![0, 0, y2, y3] := by
  have hD_pos : 0 < D u0 := by linarith
  have hderiv1 : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -fDens u0 ![0, x, y2, y3]) (-gDens u0 ![0, t, y2, y3]) t :=
    fun t _ => (hasDerivAt_fDens_y1 hD_pos 0 t y2 y3).neg
  have hint1 : IntegrableOn (fun t => -gDens u0 ![0, t, y2, y3]) (Ioi 0) := by
    let Cg := 100 * (1 + (y2 + y3))
    have hdom : Integrable (fun t : ℝ => Cg * exp (-(1 / 4) * t ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num)).const_mul Cg
    refine hdom.integrableOn.mono' (by unfold gDens fDens L1 Q Ginv H; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := ht.le
    rw [Real.norm_eq_abs, abs_neg]
    have h1 := abs_gDens_le_exp hDu hcu (y := ![0, t, y2, y3])
      (by intro i; fin_cases i <;> dsimp <;> linarith) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
    have hsub : 0 + t + y2 + y3 - t = y2 + y3 := by ring
    rwa [hsub] at h1
  have htend1 : Tendsto (fun t => -fDens u0 ![0, t, y2, y3]) atTop (𝓝 0) := by
    have hzero : Tendsto (fun t : ℝ => (2 : ℝ) * exp (-(1 / 2 : ℝ) * t ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_sq_atTop (1 / 2) (by norm_num)).const_mul (2 : ℝ)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by unfold fDens; positivity)]
    have h1 := fDens_le_two_exp hDu hcu (y := ![0, t, y2, y3])
      (by intro i; fin_cases i <;> dsimp <;> linarith)
    have h2 : exp (-(0 ^ 2 + t ^ 2 + y2 ^ 2 + y3 ^ 2) / 2) ≤ exp (-(1 / 2) * t ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y2, sq_nonneg y3])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
    linarith
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv1 hint1 htend1]
  ring

lemma hasDerivAt_V_on_Icc {u0 : ℝ} (hu0 : u0 ∈ Icc (π / 4) (5 * π / 18)) :
    HasDerivAt V (arccos (sin u0 / √(4 * sin u0 ^ 2 - 1)) / (4 * π ^ 2)) u0 := by
  have hpi := pi_pos
  have hu0_pos : 0 < u0 := by linarith [hu0.1]
  have hu0_lt : u0 < π / 2 := by linarith [hu0.2]
  have hsin_pos : 0 < sin u0 := sin_pos_of_pos_of_lt_pi hu0_pos (by linarith)
  have hcos_pos : 0 < cos u0 := cos_pos_of_mem_Ioo ⟨by linarith, hu0_lt⟩
  have hcos_le : cos u0 ≤ cos (π / 4) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hu0.1
  have hcos_sq_le : cos u0 ^ 2 ≤ 1 / 2 := by
    rw [cos_pi_div_four] at hcos_le
    have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    nlinarith [hcos_pos]
  have hD_ge : 1 / 2 ≤ D u0 := by rw [D]; linarith
  have hD_pos : 0 < D u0 := by linarith
  have hDu0 : 1 / 4 < D u0 := by linarith
  let U : Set ℝ := {u | 1 / 4 < D u} ∩ {u | 0 < cos u}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (show Continuous D by unfold D; fun_prop)).inter
      (isOpen_lt continuous_const continuous_cos)
  have hu0_U : u0 ∈ U := ⟨hDu0, hcos_pos⟩
  have hU_nhds : U ∈ 𝓝 u0 := hU_open.mem_nhds hu0_U
  let bound : (Fin 4 → ℝ) → ℝ :=
    fun y => 20000 * exp (-(1 / 4) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2))
  have hbound_int : IntegrableOn bound P_orthant :=
    ((integrable_fin4_prod_gaussian (1 / 4) (by norm_num)).const_mul 20000).integrableOn
  have hP_meas : MeasurableSet P_orthant :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hf_int_u0 : IntegrableOn (fDens u0) P_orthant := by
    have hdom0 : IntegrableOn (fun y : Fin 4 → ℝ => 2 * exp (-(1 / 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2))) P_orthant :=
      ((integrable_fin4_prod_gaussian (1 / 2) (by norm_num)).const_mul 2).integrableOn
    refine hdom0.mono' (by unfold fDens Q Ginv H; fun_prop) ?_
    filter_upwards [ae_restrict_mem hP_meas] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold fDens; positivity)]
    have h1 := fDens_le_two_exp hDu0 hcos_pos (fun i => (hy i (mem_univ i)).le)
    convert h1 using 3; ring
  have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict P_orthant) (F := fDens) (F' := fDeriv) (bound := bound)
    hU_nhds
    (Eventually.of_forall fun u => (by unfold fDens Q Ginv H; fun_prop : Continuous (fDens u)).aestronglyMeasurable)
    hf_int_u0
    (by unfold fDeriv hDens fDens L0 L1 Q Ginv H; fun_prop : Continuous (fDeriv u0)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem hP_meas] with y hy u hu
      exact norm_fDeriv_le_bound hu.1 hu.2 (fun i => (hy i (mem_univ i)).le))
    hbound_int
    (ae_of_all _ fun y u hu => hasDerivAt_fDens_u (by have hDu : 1 / 4 < D u := hu.1; linarith) y)
  have hfDeriv_int : IntegrableOn (fDeriv u0) P_orthant := hdiff_int.1
  have hderiv_I : HasDerivAt (fun u => ∫ y in P_orthant, fDens u y)
      (∫ y in P_orthant, fDeriv u0 y) u0 := hdiff_int.2
  -- Evaluate ∫ y in P_orthant, fDeriv u0 y
  have heval : ∫ y in P_orthant, fDeriv u0 y =
      (2 * π ^ 2) * (arccos (sin u0 / √(4 * sin u0 ^ 2 - 1)) / (4 * π ^ 2)) := by
    let μ0 : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    have hrestrict : volume.restrict P_orthant = Measure.pi (fun _ : Fin 4 => μ0) := by
      rw [P_orthant, ← Measure.restrict_pi_pi]
      rfl
    have hmp : MeasurePreserving fin4Equiv2310 (volume.restrict P_orthant)
        (μ0.prod (μ0.prod (μ0.prod μ0))) := by
      rw [hrestrict]
      exact measurePreserving_fin4Equiv2310 μ0
    have hint_prod : Integrable (fun p : ℝ × ℝ × ℝ × ℝ => fDeriv u0 ![p.2.2.2, p.2.2.1, p.1, p.2.1])
        (μ0.prod (μ0.prod (μ0.prod μ0))) := by
      have heq : (fun y : Fin 4 → ℝ => fDeriv u0 y) =
          (fun p : ℝ × ℝ × ℝ × ℝ => fDeriv u0 ![p.2.2.2, p.2.2.1, p.1, p.2.1]) ∘ fin4Equiv2310 := by
        ext y
        simp only [Function.comp_apply, fin4Equiv2310_apply]
        congr 1; ext i; fin_cases i <;> rfl
      have hfDeriv_int' : Integrable (fun y : Fin 4 → ℝ => fDeriv u0 y) (volume.restrict P_orthant) :=
        hfDeriv_int
      rw [heq] at hfDeriv_int'
      exact (hmp.integrable_comp_emb fin4Equiv2310.measurableEmbedding).mp hfDeriv_int'
    have hfubini : ∫ y in P_orthant, fDeriv u0 y =
        ∫ y2 in Ioi (0 : ℝ), ∫ y3 in Ioi (0 : ℝ), ∫ y1 in Ioi (0 : ℝ), ∫ y0 in Ioi (0 : ℝ),
          fDeriv u0 ![y0, y1, y2, y3] := by
      have heq : (fun y : Fin 4 → ℝ => fDeriv u0 y) =
          fun y => (fun p : ℝ × ℝ × ℝ × ℝ => fDeriv u0 ![p.2.2.2, p.2.2.1, p.1, p.2.1]) (fin4Equiv2310 y) := by
        ext y
        simp only [fin4Equiv2310_apply]
        congr 1; ext i; fin_cases i <;> rfl
      rw [heq, hmp.integral_comp' (g := fun p : ℝ × ℝ × ℝ × ℝ => fDeriv u0 ![p.2.2.2, p.2.2.1, p.1, p.2.1])]
      rw [integral_prod _ hint_prod]
      have hint3 : ∀ᵐ y2 ∂μ0, Integrable
          (fun q : ℝ × ℝ × ℝ => fDeriv u0 ![q.2.2, q.2.1, y2, q.1]) (μ0.prod (μ0.prod μ0)) :=
        hint_prod.prod_right_ae
      refine integral_congr_ae (hint3.mono fun y2 hy2 => ?_)
      dsimp only
      rw [integral_prod _ hy2]
      have hint2 : ∀ᵐ y3 ∂μ0, Integrable
          (fun r : ℝ × ℝ => fDeriv u0 ![r.2, r.1, y2, y3]) (μ0.prod μ0) :=
        hy2.prod_right_ae
      refine integral_congr_ae (hint2.mono fun y3 hy3 => ?_)
      dsimp only
      exact integral_prod _ hy3
    have hreduce : ∫ y in P_orthant, fDeriv u0 y =
        sin u0 * (√(D u0))⁻¹ *
          ∫ y2 in Ioi (0 : ℝ), ∫ y3 in Ioi (0 : ℝ), exp (-Q u0 ![0, 0, y2, y3] / 2) := by
      rw [hfubini]
      have step1 : ∫ y2 in Ioi (0 : ℝ), ∫ y3 in Ioi (0 : ℝ), ∫ y1 in Ioi (0 : ℝ), ∫ y0 in Ioi (0 : ℝ),
          fDeriv u0 ![y0, y1, y2, y3] =
          ∫ y2 in Ioi (0 : ℝ), ∫ y3 in Ioi (0 : ℝ), sin u0 * fDens u0 ![0, 0, y2, y3] := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y2 hy2 => ?_
        refine setIntegral_congr_fun measurableSet_Ioi fun y3 hy3 => ?_
        have hsub : ∫ y1 in Ioi (0 : ℝ), ∫ y0 in Ioi (0 : ℝ), fDeriv u0 ![y0, y1, y2, y3] =
            ∫ y1 in Ioi (0 : ℝ), sin u0 * (-gDens u0 ![0, y1, y2, y3]) :=
          setIntegral_congr_fun measurableSet_Ioi fun y1 hy1 => ftc_y0_eval hDu0 hcos_pos hy2 hy3 hy1
        rw [hsub, integral_const_mul, ftc_y1_eval hDu0 hcos_pos hy2 hy3]
      rw [step1]
      simp only [fDens, ← mul_assoc, integral_const_mul]
    rw [hreduce]
    let A := 4 * sin u0 ^ 2 / D u0
    let B := 2 * sin u0 ^ 2 / D u0
    let C := (4 * sin u0 ^ 2 - 1) / D u0
    have hsin2 : 1 / 2 ≤ sin u0 ^ 2 := by linarith [sin_sq_add_cos_sq u0]
    have h4sin2 : 0 < 4 * sin u0 ^ 2 - 1 := by linarith
    have hA : 0 < A := by positivity
    have hB : 0 < B := by positivity
    have hC : 0 < C := by positivity
    have hdisc_eq : A * C - B ^ 2 = 4 * sin u0 ^ 2 / D u0 := by
      dsimp [A, B, C]
      have hDsin := D_eq_sin u0
      field_simp [hD_pos.ne']
      nlinarith [hDsin]
    have hdisc : 0 < A * C - B ^ 2 := by rw [hdisc_eq]; positivity
    have hQ00 : ∀ y2 y3 : ℝ, Q u0 ![0, 0, y2, y3] = A * y2 ^ 2 + 2 * B * y2 * y3 + C * y3 ^ 2 := by
      intro y2 y3
      rw [Q_eq, Hquad_eq]
      dsimp [A, B, C]
      have hsc := sin_sq_add_cos_sq u0
      field_simp [hD_pos.ne']
      linear_combination -(4 * y2 ^ 2 + 4 * y2 * y3 + 4 * y3 ^ 2) * hsc
    simp_rw [hQ00]
    rw [integral_2d_quadrant_gaussian hA hB hC hdisc, hdisc_eq]
    have hsqrt_disc : √(4 * sin u0 ^ 2 / D u0) = 2 * sin u0 / √(D u0) := by
      rw [Real.sqrt_div (by positivity),
        show 4 * sin u0 ^ 2 = (2 * sin u0) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    have hratio : B / √(A * C) = sin u0 / √(4 * sin u0 ^ 2 - 1) := by
      dsimp [A, B, C]
      have hAC : 4 * sin u0 ^ 2 / D u0 * ((4 * sin u0 ^ 2 - 1) / D u0) =
          (2 * sin u0 / D u0) ^ 2 * (4 * sin u0 ^ 2 - 1) := by ring
      rw [hAC, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hs4 : √(4 * sin u0 ^ 2 - 1) ≠ 0 := (sqrt_pos.mpr h4sin2).ne'
      field_simp [hD_pos.ne', hsin_pos.ne', hs4]
    rw [hsqrt_disc, hratio]
    have hsD : √(D u0) ≠ 0 := (sqrt_pos.mpr hD_pos).ne'
    field_simp [hsin_pos.ne', hsD, pi_pos.ne']
    ring
  have heq_nhds : V =ᶠ[𝓝 u0] fun u => (2 * π ^ 2)⁻¹ * ∫ y in P_orthant, fDens u y := by
    filter_upwards [hU_nhds] with u hu
    have hDu : 1 / 4 < D u := hu.1
    rw [V_eq_gaussian_integral (by linarith)]
    simp only [fDens, integral_const_mul]
    ring
  have hderiv_scaled := hderiv_I.const_mul (2 * π ^ 2)⁻¹
  rw [heval] at hderiv_scaled
  refine (hderiv_scaled.congr_of_eventuallyEq heq_nhds).congr_deriv ?_
  field_simp [pi_pos.ne']

end OMA.P_mo_129710_R1_H1

theorem OMA.solution : OMA.R_mo_129710_R1.H1 :=
  ⟨OMA.P_mo_129710_R1_H1.V_pi_div_four, fun _ hu => OMA.P_mo_129710_R1_H1.hasDerivAt_V_on_Icc hu⟩
