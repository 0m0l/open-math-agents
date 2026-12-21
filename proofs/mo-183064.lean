import OMAStatements.S_mo_183064

open Matrix Filter NormedSpace OMA.S_mo_183064
open scoped OMA.S_mo_183064 Matrix.Norms.Operator

namespace OMA.P_mo_183064

private theorem transpose_eq_inv (g : SL 3 ℝ)
    (h : (g : Mat 3)ᵀ * (g : Mat 3) = 1) :
    (g : Mat 3)ᵀ = ((g⁻¹ : SL 3 ℝ) : Mat 3) := by
  have hinv : (g : Mat 3) * ((g⁻¹ : SL 3 ℝ) : Mat 3) = 1 :=
    congrArg (fun x : SL 3 ℝ => (x : Mat 3)) (mul_inv_cancel g)
  calc
    (g : Mat 3)ᵀ = (g : Mat 3)ᵀ * ((g : Mat 3) * ((g⁻¹ : SL 3 ℝ) : Mat 3)) := by
      rw [hinv, mul_one]
    _ = ((g⁻¹ : SL 3 ℝ) : Mat 3) := by rw [← mul_assoc, h, one_mul]

private def rotations : Subgroup (SL 3 ℝ) where
  carrier := {g | (g : Mat 3)ᵀ * (g : Mat 3) = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (a : Mat 3)ᵀ * (a : Mat 3) = 1 at ha
    change (b : Mat 3)ᵀ * (b : Mat 3) = 1 at hb
    change ((a : Mat 3) * (b : Mat 3))ᵀ * ((a : Mat 3) * (b : Mat 3)) = 1
    rw [transpose_mul, mul_assoc, ← mul_assoc (a : Mat 3)ᵀ, ha, one_mul, hb]
  inv_mem' := by
    intro a ha
    change (a : Mat 3)ᵀ * (a : Mat 3) = 1 at ha
    change (((a⁻¹ : SL 3 ℝ) : Mat 3))ᵀ * ((a⁻¹ : SL 3 ℝ) : Mat 3) = 1
    rw [← transpose_eq_inv a ha, transpose_transpose]
    rw [transpose_eq_inv a ha]
    exact congrArg (fun x : SL 3 ℝ => (x : Mat 3)) (mul_inv_cancel a)

private def G : Subgroup (SL 3 ℝ) :=
  (Subgroup.connectedComponentOfOne rotations).map rotations.subtype

private theorem rotations_closed : IsClosed (rotations : Set (SL 3 ℝ)) := by
  change IsClosed {g : SL 3 ℝ | (g : Mat 3)ᵀ * (g : Mat 3) = 1}
  exact isClosed_eq (by fun_prop) continuous_const

private theorem G_closed : IsClosed (G : Set (SL 3 ℝ)) := by
  change IsClosed ((fun g : rotations => (g : SL 3 ℝ)) '' connectedComponent (1 : rotations))
  exact rotations_closed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

private theorem G_connected : ConnectedSpace G := by
  apply isConnected_iff_connectedSpace.mp
  change IsConnected ((fun g : rotations => (g : SL 3 ℝ)) '' connectedComponent (1 : rotations))
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

private theorem G_le_rotations : G ≤ rotations := by
  rintro _ ⟨g, _, rfl⟩
  exact g.property

private theorem G_transpose (g : G) : ∃ h : G,
    ((h : SL 3 ℝ) : Mat 3) = ((g : SL 3 ℝ) : Mat 3)ᵀ := by
  exact ⟨g⁻¹, (transpose_eq_inv _ (G_le_rotations g.property)).symm⟩

private theorem in_G_of_curve (γ : ℝ → rotations) (hγ : Continuous γ)
    (h₀ : γ 0 = 1) (t : ℝ) : (γ t : SL 3 ℝ) ∈ G := by
  refine ⟨γ t, (isConnected_range hγ).subset_connectedComponent ?_ ⟨t, rfl⟩, rfl⟩
  exact ⟨0, h₀⟩

private abbrev L := LieAlgebra.Orthogonal.so (Fin 3) ℝ

private theorem exp_skew_orthogonal (X : Mat 3) (hX : Xᵀ = -X) :
    (exp X)ᵀ * exp X = 1 := by
  rw [← exp_transpose, hX, ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,
    neg_add_cancel, exp_zero]

private theorem exp_skew_det (X : Mat 3) (hX : Xᵀ = -X) : (exp X).det = 1 := by
  let Y : Mat 3 := (1 / 2 : ℝ) • X
  have hY : Yᵀ = -Y := by simp [Y, hX]
  have hdet := congrArg Matrix.det (exp_skew_orthogonal Y hY)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  have hXY : Y + Y = X := by
    dsimp [Y]
    rw [← add_smul]
    norm_num
  rw [← hXY, Matrix.exp_add_of_commute _ _ (Commute.refl Y), Matrix.det_mul]
  exact hdet

private noncomputable def expCurve (X : Mat 3) (hX : Xᵀ = -X) (t : ℝ) : rotations := by
  have ht : (t • X)ᵀ = -(t • X) := by simp [hX]
  exact ⟨⟨exp (t • X), exp_skew_det _ ht⟩, exp_skew_orthogonal _ ht⟩

private theorem G_lie : IsMatrixLieAlgebra G L := by
  intro X
  rw [LieAlgebra.Orthogonal.mem_so]
  constructor
  · intro hX t
    have hcont : Continuous (expCurve X hX) := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_exp_smul_const X t).continuousAt
    have hzero : expCurve X hX 0 = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      simp [expCurve]
    exact ⟨⟨expCurve X hX t, in_G_of_curve _ hcont hzero t⟩, rfl⟩
  · intro h
    have heq : (fun t : ℝ => exp (t • Xᵀ)) = (fun t : ℝ => exp (t • (-X))) := by
      funext t
      obtain ⟨g, hg⟩ := h t
      have hort : (exp (t • X))ᵀ * exp (t • X) = 1 := by
        rw [← hg]
        exact G_le_rotations g.property
      have hright : exp (t • X) * exp (-(t • X)) = (1 : Mat 3) := by
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X)).neg_right,
          add_neg_cancel, exp_zero]
      rw [← transpose_smul, exp_transpose, smul_neg]
      calc
        (exp (t • X))ᵀ = (exp (t • X))ᵀ * (exp (t • X) * exp (-(t • X))) := by
          rw [hright, mul_one]
        _ = _ := by rw [← mul_assoc, hort, one_mul]
    have h₁ := hasDerivAt_exp_smul_const Xᵀ (0 : ℝ)
    have h₂ := hasDerivAt_exp_smul_const (-X) (0 : ℝ)
    have h₁' := h₁.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (congrFun heq t).symm)
    simpa using h₁'.unique h₂

private def zAxis : L :=
  ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 0], by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply, Matrix.cons_val_two]⟩

private def xAxis : L :=
  ⟨!![0, 0, 0; 0, 0, -1; 0, 1, 0], by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply, Matrix.cons_val_two]⟩

private theorem skew_form (X : Mat 3) (h : Xᵀ = -X) :
    X = !![0, -(X 1 0), X 0 2; X 1 0, 0, -(X 2 1); -(X 0 2), X 2 1, 0] := by
  have hentry (i j : Fin 3) : X j i = -(X i j) :=
    congrArg (fun M : Mat 3 => M i j) h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.cons_val_two] <;> linarith [hentry 0 0, hentry 1 1, hentry 2 2, hentry 1 0,
      hentry 0 2, hentry 2 1]

private theorem L_semisimple : LieAlgebra.HasTrivialRadical ℝ L := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro I hI
  apply le_antisymm _ bot_le
  intro x hx
  have vanish (e : L) : ⁅x, ⁅e, x⁆⁆ = 0 := by
    have he : ⁅e, x⁆ ∈ I := I.lie_mem hx
    have hh : ⁅(⟨x, hx⟩ : I), (⟨⁅e, x⁆, he⟩ : I)⁆ = 0 := trivial_lie_zero I I _ _
    exact congrArg (fun y : I => (y : L)) hh
  let X : Mat 3 := x
  let a := X 2 1
  let b := X 0 2
  let c := X 1 0
  have hX : X = !![0, -c, b; c, 0, -a; -b, a, 0] :=
    skew_form X ((LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ X).mp x.property)
  have hz : a ^ 2 + b ^ 2 = 0 := by
    have h := congrArg (fun y : L => (y : Mat 3) 1 0) (vanish zAxis)
    change (X * ((zAxis : Mat 3) * X - X * (zAxis : Mat 3)) -
      ((zAxis : Mat 3) * X - X * (zAxis : Mat 3)) * X) 1 0 = 0 at h
    rw [hX] at h
    simp [zAxis] at h
    nlinarith
  have hx' : b ^ 2 + c ^ 2 = 0 := by
    have h := congrArg (fun y : L => (y : Mat 3) 2 1) (vanish xAxis)
    change (X * ((xAxis : Mat 3) * X - X * (xAxis : Mat 3)) -
      ((xAxis : Mat 3) * X - X * (xAxis : Mat 3)) * X) 2 1 = 0 at h
    rw [hX] at h
    simp [xAxis, Matrix.cons_val_two] at h
    nlinarith
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hc : c = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
  have hzero : X = 0 := by
    rw [hX, ha, hb, hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_two]
  exact (LieSubmodule.mem_bot x).mpr (Subtype.ext hzero)

private theorem zero_regular : IsRegularSymmetric (0 : L) := by
  refine ⟨by simp, ?_⟩
  intro Y hY
  have hskew := (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ (Y : Mat 3)).mp Y.property
  rw [hY] at hskew
  have hzero : (Y : Mat 3) = 0 := by
    ext i j
    have h := congrArg (fun M : Mat 3 => M i j) hskew
    change (Y : Mat 3) i j = -((Y : Mat 3) i j) at h
    change (Y : Mat 3) i j = 0
    linarith
  rw [show Y = 0 from Subtype.ext hzero]

private noncomputable def rotateZ (t : ℝ) : rotations := by
  refine ⟨⟨!![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1], ?_⟩, ?_⟩
  · simp [Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · change (!![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1] : Mat 3)ᵀ *
      !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1] = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.transpose_apply, Matrix.one_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]

private noncomputable def rotateX (t : ℝ) : rotations := by
  refine ⟨⟨!![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t], ?_⟩, ?_⟩
  · simp [Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · change (!![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t] : Mat 3)ᵀ *
      !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t] = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.transpose_apply, Matrix.one_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]

private noncomputable def aRot : G := by
  refine ⟨rotateZ (Real.pi / 2), in_G_of_curve rotateZ ?_ ?_ _⟩
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_two] <;> fun_prop
  · apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotateZ, Matrix.one_apply, Matrix.cons_val_two]

private noncomputable def bRot : G := by
  refine ⟨rotateX Real.pi, in_G_of_curve rotateX ?_ ?_ _⟩
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_two] <;> fun_prop
  · apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotateX, Matrix.one_apply, Matrix.cons_val_two]

private theorem aRot_matrix : ((aRot : SL 3 ℝ) : Mat 3) = !![0, -1, 0; 1, 0, 0; 0, 0, 1] := by
  simp [aRot, rotateZ, Real.cos_pi_div_two, Real.sin_pi_div_two]

private theorem bRot_matrix : ((bRot : SL 3 ℝ) : Mat 3) = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  simp [bRot, rotateX, Real.cos_pi, Real.sin_pi]

private theorem rotation_relation : aRot * bRot = (aRot * aRot) * (bRot * aRot) := by
  apply Subtype.ext
  apply Subtype.ext
  change ((aRot : SL 3 ℝ) : Mat 3) * ((bRot : SL 3 ℝ) : Mat 3) =
    (((aRot : SL 3 ℝ) : Mat 3) * ((aRot : SL 3 ℝ) : Mat 3)) *
      (((bRot : SL 3 ℝ) : Mat 3) * ((aRot : SL 3 ℝ) : Mat 3))
  rw [aRot_matrix, bRot_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]

private theorem rotation_square : (aRot * aRot) * (aRot * aRot) = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change (((aRot : SL 3 ℝ) : Mat 3) * ((aRot : SL 3 ℝ) : Mat 3)) *
    (((aRot : SL 3 ℝ) : Mat 3) * ((aRot : SL 3 ℝ) : Mat 3)) = 1
  rw [aRot_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.one_apply]

private theorem rotation_nontrivial : aRot * aRot ≠ 1 := by
  intro h
  have h' := congrArg (fun g : G => ((g : SL 3 ℝ) : Mat 3) 0 0) h
  change (((aRot : SL 3 ℝ) : Mat 3) * ((aRot : SL 3 ℝ) : Mat 3)) 0 0 =
    (1 : Mat 3) 0 0 at h'
  rw [aRot_matrix] at h'
  norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two] at h'

private theorem diagonal_mul {n : ℕ} {F : Type} [Field F]
    {A B : Matrix (Fin n) (Fin n) F}
    (ha : A.IsUpperTriangular) (hb : B.IsUpperTriangular) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [ha hlt, zero_mul]
    · rw [hb hgt, mul_zero]
  · simp

private theorem diag_ne_zero {n : ℕ} {F : Type} [Field F]
    (a : SL n F) (ha : a ∈ UpperTriangular n F) (i : Fin n) : a i i ≠ 0 := by
  intro hi
  have hd := det_of_isUpperTriangular ha
  have had : (a : Matrix (Fin n) (Fin n) F).det = 1 := a.property
  have hp : (∏ j : Fin n, (a : Matrix (Fin n) (Fin n) F) j j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi
  exact one_ne_zero (had.symm.trans (hd.trans hp))

private theorem triangular_obstruction {n : ℕ} {F : Type} [Field F] [CharZero F]
    (f : G →* SL n F) (hinj : Function.Injective f)
    (htri : ∀ g, f g ∈ UpperTriangular n F) : False := by
  let A : Matrix (Fin n) (Fin n) F := f aRot
  let B : Matrix (Fin n) (Fin n) F := f bRot
  let C : Matrix (Fin n) (Fin n) F := f (aRot * aRot)
  have ha : A.IsUpperTriangular := htri aRot
  have hb : B.IsUpperTriangular := htri bRot
  have hc : C.IsUpperTriangular := htri (aRot * aRot)
  have hab : A * B = C * (B * A) := by
    have h := congrArg f rotation_relation
    rw [map_mul f aRot bRot, map_mul f (aRot * aRot) (bRot * aRot), map_mul f bRot aRot] at h
    exact congrArg (fun k : SL n F => (k : Matrix (Fin n) (Fin n) F)) h
  have hcc : C * C = 1 := by
    have h := congrArg f rotation_square
    rw [map_mul, map_one] at h
    exact congrArg (fun k : SL n F => (k : Matrix (Fin n) (Fin n) F)) h
  have hd (i : Fin n) : C i i = 1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) F => M i i) hab
    simp only [diagonal_mul ha hb, diagonal_mul hc (hb.mul ha), diagonal_mul hb ha] at h
    have hz : B i i * A i i ≠ 0 :=
      mul_ne_zero (diag_ne_zero _ (htri bRot) _) (diag_ne_zero _ (htri aRot) _)
    exact mul_right_cancel₀ hz (by simpa [mul_comm (B i i) (A i i)] using h.symm)
  have hu : IsUnit (C + 1).det := by
    rw [det_of_isUpperTriangular (hc.add blockTriangular_one)]
    apply isUnit_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp [hd]
  have hprod : (C - 1) * (C + 1) = 0 := by
    rw [sub_mul, mul_add, hcc, mul_one, one_mul, add_comm]
    exact sub_self _
  have hC : C - 1 = 0 := by
    rw [← Matrix.mul_nonsing_inv_cancel_right (C + 1) (C - 1) hu, hprod, zero_mul]
  apply rotation_nontrivial
  apply hinj
  apply Subtype.ext
  rw [map_one]
  exact sub_eq_zero.mp hC

private theorem no_embedding {n : ℕ} {F : Type} [Field F] [CharZero F]
    [TopologicalSpace F] : ¬ Compatible (MinimalParabolic G (0 : Mat 3)) n F := by
  rintro ⟨f, hf, hpart⟩
  apply triangular_obstruction f hf.injective
  intro g
  have hp (x : G) : x ∈ MinimalParabolic G (0 : Mat 3) := by
    refine ⟨x, ?_⟩
    simpa only [smul_zero, neg_zero, exp_zero, one_mul, mul_one] using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => ((x : SL 3 ℝ) : Mat 3)) atTop (nhds ((x : SL 3 ℝ) : Mat 3)))
  obtain ⟨a, ha, b, hb, hh⟩ := (hpart 1 g).mp ⟨g, hp g, 1, hp 1, by simp⟩
  rw [hh, map_one, mul_one]
  exact ha.mul hb

/-- A homomorphism preserves and reflects the cell partition exactly when it
maps the identity cell into the identity cell and separates the double cosets
on a set of representatives. -/
theorem cell_criterion {A B ι : Type} [Group A] [Group B] (P : Subgroup A)
    (Q : Subgroup B) (f : A →* B) (r : ι → A)
    (hr : ∀ x, ∃ i, DoubleCosetRel P (r i) x) :
    (∀ x y, DoubleCosetRel P x y ↔ DoubleCosetRel Q (f x) (f y)) ↔
      (∀ x ∈ P, f x ∈ Q) ∧
      ∀ i j, DoubleCosetRel Q (f (r i)) (f (r j)) → DoubleCosetRel P (r i) (r j) := by
  constructor
  · intro h
    refine ⟨?_, fun i j => (h (r i) (r j)).mpr⟩
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := (h 1 x).mp ⟨x, hx, 1, P.one_mem, by simp⟩
    rw [hab, map_one, mul_one]
    exact Q.mul_mem ha hb
  · rintro ⟨hP, hsep⟩
    have hmap {x y} (h : DoubleCosetRel P x y) : DoubleCosetRel Q (f x) (f y) := by
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      exact ⟨f a, hP a ha, f b, hP b hb, by simp⟩
    intro x y
    refine ⟨hmap, ?_⟩
    intro hxy
    obtain ⟨i, hi⟩ := hr x
    obtain ⟨j, hj⟩ := hr y
    have hQ₁ := (DoubleCoset.eq Q Q _ _).mpr (hmap hi)
    have hQ₂ := (DoubleCoset.eq Q Q _ _).mpr (hmap hj)
    have hQ₃ := (DoubleCoset.eq Q Q _ _).mpr hxy
    have hsep' := hsep i j ((DoubleCoset.eq Q Q _ _).mp (hQ₁.trans (hQ₃.trans hQ₂.symm)))
    have hP₁ := (DoubleCoset.eq P P _ _).mpr hi
    have hP₂ := (DoubleCoset.eq P P _ _).mpr hj
    have hP₃ := (DoubleCoset.eq P P _ _).mpr hsep'
    exact (DoubleCoset.eq P P _ _).mp (hP₁.symm.trans (hP₃.trans hP₂))

end OMA.P_mo_183064

open OMA.P_mo_183064 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_183064.main) := by
  intro claim
  obtain ⟨n, hn⟩ := claim 2 G L G_closed G_connected G_transpose G_lie L_semisimple 0 zero_regular
  exact hn.elim no_embedding no_embedding
