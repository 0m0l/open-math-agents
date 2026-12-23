import OMAStatements.S_mo_222417
import Mathlib

open scoped Matrix.Norms.L2Operator Topology

namespace MO222417

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev I := unitInterval
abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

def IsDiag (M : M2) : Prop := M 0 1 = 0 ∧ M 1 0 = 0

lemma isDiag_zero : IsDiag (0 : M2) := ⟨rfl, rfl⟩
lemma isDiag_one : IsDiag (1 : M2) := ⟨rfl, rfl⟩

lemma isDiag_add {A B : M2} (hA : IsDiag A) (hB : IsDiag B) : IsDiag (A + B) := by
  simp [IsDiag, hA.1, hA.2, hB.1, hB.2]

lemma isDiag_mul {A B : M2} (hA : IsDiag A) (hB : IsDiag B) : IsDiag (A * B) := by
  simp [IsDiag, Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]

lemma isDiag_smul (c : ℂ) {A : M2} (hA : IsDiag A) : IsDiag (c • A) := by
  simp [IsDiag, hA.1, hA.2]

lemma isDiag_star {A : M2} (hA : IsDiag A) : IsDiag (star A) := by
  simp [IsDiag, Matrix.star_apply, hA.1, hA.2]

lemma isDiag_inv {A : M2} (hA : IsDiag A) : IsDiag A⁻¹ := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  simp [IsDiag, hA.1, hA.2]

def diagEndSubalg : StarSubalgebra ℂ C(I, M2) where
  carrier := { f | IsDiag (f 0) ∧ IsDiag (f 1) }
  mul_mem' := fun ha hb => ⟨isDiag_mul ha.1 hb.1, isDiag_mul ha.2 hb.2⟩
  one_mem' := ⟨isDiag_one, isDiag_one⟩
  add_mem' := fun ha hb => ⟨isDiag_add ha.1 hb.1, isDiag_add ha.2 hb.2⟩
  zero_mem' := ⟨isDiag_zero, isDiag_zero⟩
  algebraMap_mem' := fun c => by
    constructor
    · simpa [Algebra.algebraMap_eq_smul_one] using isDiag_smul c isDiag_one
    · simpa [Algebra.algebraMap_eq_smul_one] using isDiag_smul c isDiag_one
  star_mem' := fun ha => ⟨isDiag_star ha.1, isDiag_star ha.2⟩

abbrev DiagAlg := ↥diagEndSubalg

lemma continuous_matrix_entry (i j : Fin 2) : Continuous (fun M : M2 => M i j) := by
  let L : M2 →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.continuous_of_finiteDimensional

lemma isClosed_diagEndSubalg : IsClosed (diagEndSubalg : Set C(I, M2)) := by
  have heval0 : Continuous (fun f : C(I, M2) => f 0) :=
    continuous_eval.comp (continuous_id.prodMk continuous_const)
  have heval1 : Continuous (fun f : C(I, M2) => f 1) :=
    continuous_eval.comp (continuous_id.prodMk continuous_const)
  have h00 : Continuous (fun f : C(I, M2) => (f 0) 0 1) :=
    (continuous_matrix_entry 0 1).comp heval0
  have h01 : Continuous (fun f : C(I, M2) => (f 0) 1 0) :=
    (continuous_matrix_entry 1 0).comp heval0
  have h10 : Continuous (fun f : C(I, M2) => (f 1) 0 1) :=
    (continuous_matrix_entry 0 1).comp heval1
  have h11 : Continuous (fun f : C(I, M2) => (f 1) 1 0) :=
    (continuous_matrix_entry 1 0).comp heval1
  have hEq : (diagEndSubalg : Set C(I, M2)) =
      { f | (f 0) 0 1 = 0 } ∩ { f | (f 0) 1 0 = 0 } ∩
      { f | (f 1) 0 1 = 0 } ∩ { f | (f 1) 1 0 = 0 } := by
    ext f
    simp [diagEndSubalg, IsDiag, and_assoc]
  rw [hEq]
  exact (((isClosed_eq h00 continuous_const).inter (isClosed_eq h01 continuous_const)).inter
    (isClosed_eq h10 continuous_const)).inter (isClosed_eq h11 continuous_const)

instance : CompleteSpace DiagAlg := isClosed_diagEndSubalg.completeSpace_coe

noncomputable instance : CStarAlgebra DiagAlg := CStarAlgebra.mk

lemma continuous_matrix_of_entries {X : Type*} [TopologicalSpace X]
    {a b c d : X → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x : X => (!![a x, b x; c x, d x] : M2)) := by
  let e : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℂ] M2 := LinearEquiv.refl ℂ _
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hpi : Continuous (fun x : X => fun i j : Fin 2 => (!![a x, b x; c x, d x] : M2) i j) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j
    · simpa using ha
    · simpa using hb
    · simpa using hc
    · simpa using hd
  exact he.comp hpi

lemma continuous_matrix_det : Continuous (fun M : M2 => M.det) := by
  have hEq : (fun M : M2 => M.det) = fun M => M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    funext M; exact Matrix.det_fin_two M
  rw [hEq]
  exact ((continuous_matrix_entry 0 0).mul (continuous_matrix_entry 1 1)).sub
    ((continuous_matrix_entry 0 1).mul (continuous_matrix_entry 1 0))

lemma continuous_matrix_inv_of_det_ne_zero {X : Type*} [TopologicalSpace X]
    {f : X → M2} (hf : Continuous f) (hdet : ∀ x, (f x).det ≠ 0) :
    Continuous (fun x => (f x)⁻¹) := by
  have hEq : (fun x => (f x)⁻¹) = fun x =>
      ((f x).det)⁻¹ • !![f x 1 1, -(f x 0 1); -(f x 1 0), f x 0 0] := by
    funext x
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  rw [hEq]
  refine ((continuous_matrix_det.comp hf).inv₀ hdet).smul ?_
  exact continuous_matrix_of_entries
    ((continuous_matrix_entry 1 1).comp hf)
    ((continuous_matrix_entry 0 1).comp hf).neg
    ((continuous_matrix_entry 1 0).comp hf).neg
    ((continuous_matrix_entry 0 0).comp hf)

lemma isUnit_diagAlg_iff (a : DiagAlg) : IsUnit a ↔ ∀ t : I, (a.val t).det ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ t
    have hmul : (u.val : DiagAlg).val t * (u.inv : DiagAlg).val t = 1 :=
      congr_arg (fun x : DiagAlg => x.val t) u.val_inv
    have hdet := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact left_ne_zero_of_mul_eq_one hdet
  · intro hdet
    let g : C(I, M2) := ⟨fun t => (a.val t)⁻¹, continuous_matrix_inv_of_det_ne_zero a.val.continuous hdet⟩
    have hg : g ∈ diagEndSubalg := ⟨isDiag_inv a.prop.1, isDiag_inv a.prop.2⟩
    refine ⟨⟨a, ⟨g, hg⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      ext1 t
      exact Matrix.mul_nonsing_inv (a.val t) (isUnit_iff_ne_zero.mpr (hdet t))
    · apply Subtype.ext
      ext1 t
      exact Matrix.nonsing_inv_mul (a.val t) (isUnit_iff_ne_zero.mpr (hdet t))

/-! ## Part 2: Connectivity of the group of invertibles in DiagAlg -/

def diagMat (a b : ℂ) : M2 := !![a, 0; 0, b]

lemma isDiag_diagMat (a b : ℂ) : IsDiag (diagMat a b) := ⟨rfl, rfl⟩

lemma diagMat_one_one : diagMat 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat]

lemma det_diagMat (a b : ℂ) : (diagMat a b).det = a * b := by
  simp [diagMat, Matrix.det_fin_two]

noncomputable def cPathToOne (z : ℂ) (s : ℝ) : ℂ :=
  ((1 - s + s * ‖z‖⁻¹ : ℝ) : ℂ) * Complex.exp (-(s : ℂ) * (z.arg : ℂ) * Complex.I)

lemma cPathToOne_zero (z : ℂ) : cPathToOne z 0 = 1 := by
  simp [cPathToOne]

lemma cPathToOne_one {z : ℂ} (_hz : z ≠ 0) : cPathToOne z 1 = z⁻¹ := by
  have hexp : Complex.exp (-((z.arg : ℂ) * Complex.I)) =
      (Complex.exp ((z.arg : ℂ) * Complex.I))⁻¹ := Complex.exp_neg _
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  simp only [cPathToOne, sub_self, zero_add, one_mul, Complex.ofReal_one, neg_mul]
  rw [Complex.ofReal_inv, hexp, ← mul_inv, hpolar]

lemma cPathToOne_ne_zero {z : ℂ} (hz : z ≠ 0) {s : ℝ} (hs0 : 0 ≤ s) (_hs1 : s ≤ 1) :
    cPathToOne z s ≠ 0 := by
  apply mul_ne_zero
  · rw [Complex.ofReal_ne_zero]
    have hpos : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
    by_cases hs : s = 0
    · subst hs; norm_num
    · have hs' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      linarith [mul_pos hs' hpos]
  · exact Complex.exp_ne_zero _

lemma continuous_cPathToOne (z : ℂ) : Continuous (cPathToOne z) := by
  unfold cPathToOne
  fun_prop

def mkDiagAlgPath {H : I → I → M2}
    (hcont : Continuous (Function.uncurry H))
    (h0 : ∀ s, IsDiag (H s 0)) (h1 : ∀ s, IsDiag (H s 1)) :
    I → DiagAlg := fun s =>
  ⟨⟨fun t => H s t, hcont.comp (continuous_const.prodMk continuous_id)⟩, ⟨h0 s, h1 s⟩⟩

lemma continuous_mkDiagAlgPath {H : I → I → M2}
    (hcont : Continuous (Function.uncurry H))
    (h0 : ∀ s, IsDiag (H s 0)) (h1 : ∀ s, IsDiag (H s 1)) :
    Continuous (mkDiagAlgPath hcont h0 h1) := by
  refine Continuous.subtype_mk ?_ _
  exact ContinuousMap.continuous_of_continuous_uncurry _ hcont

lemma joinedIn_of_homotopy {a b : DiagAlg} {H : I → I → M2}
    (hcont : Continuous (Function.uncurry H))
    (h0 : ∀ s, IsDiag (H s 0)) (h1 : ∀ s, IsDiag (H s 1))
    (hdet : ∀ s t, (H s t).det ≠ 0)
    (hstart : ∀ t, H 0 t = a.val t)
    (hend : ∀ t, H 1 t = b.val t) :
    JoinedIn { x : DiagAlg | IsUnit x } a b := by
  refine ⟨⟨⟨mkDiagAlgPath hcont h0 h1, continuous_mkDiagAlgPath hcont h0 h1⟩, ?_, ?_⟩, ?_⟩
  · apply Subtype.ext; apply ContinuousMap.ext; exact hstart
  · apply Subtype.ext; apply ContinuousMap.ext; exact hend
  · intro s
    change IsUnit (mkDiagAlgPath hcont h0 h1 s)
    rw [isUnit_diagAlg_iff]
    exact hdet s

lemma exists_joined_endpoints_one (a : DiagAlg) (ha : IsUnit a) :
    ∃ b : DiagAlg, IsUnit b ∧ b.val 0 = 1 ∧ b.val 1 = 1 ∧
      JoinedIn { x : DiagAlg | IsUnit x } a b := by
  have hdet_a : ∀ t : I, (a.val t).det ≠ 0 := (isUnit_diagAlg_iff a).mp ha
  have h0_00 : (a.val 0) 0 0 ≠ 0 := by
    intro h; have hd := hdet_a 0; rw [Matrix.det_fin_two, h, a.prop.1.1] at hd; simp at hd
  have h0_11 : (a.val 0) 1 1 ≠ 0 := by
    intro h; have hd := hdet_a 0; rw [Matrix.det_fin_two, h, a.prop.1.1] at hd; simp at hd
  let H1 : I → I → M2 := fun s t =>
    diagMat (cPathToOne ((a.val 0) 0 0) s) (cPathToOne ((a.val 0) 1 1) s) * a.val t
  have hH1_cont : Continuous (Function.uncurry H1) := by
    have hd : Continuous (fun p : I × I =>
        diagMat (cPathToOne ((a.val 0) 0 0) p.1) (cPathToOne ((a.val 0) 1 1) p.1)) :=
      continuous_matrix_of_entries
        ((continuous_cPathToOne _).comp (continuous_subtype_val.comp continuous_fst))
        continuous_const continuous_const
        ((continuous_cPathToOne _).comp (continuous_subtype_val.comp continuous_fst))
    exact hd.mul (a.val.continuous.comp continuous_snd)
  have hH1_0 : ∀ s, IsDiag (H1 s 0) := fun s => isDiag_mul (isDiag_diagMat _ _) a.prop.1
  have hH1_1 : ∀ s, IsDiag (H1 s 1) := fun s => isDiag_mul (isDiag_diagMat _ _) a.prop.2
  have hH1_det : ∀ s t, (H1 s t).det ≠ 0 := fun s t => by
    simp only [H1, Matrix.det_mul, det_diagMat]
    exact mul_ne_zero (mul_ne_zero (cPathToOne_ne_zero h0_00 s.prop.1 s.prop.2)
      (cPathToOne_ne_zero h0_11 s.prop.1 s.prop.2)) (hdet_a t)
  let a1 : DiagAlg := mkDiagAlgPath hH1_cont hH1_0 hH1_1 1
  have ha1_join : JoinedIn { x : DiagAlg | IsUnit x } a a1 :=
    joinedIn_of_homotopy hH1_cont hH1_0 hH1_1 hH1_det
      (fun t => by simp [H1, cPathToOne_zero, diagMat_one_one])
      (fun _ => rfl)
  have ha1_0 : a1.val 0 = 1 := by
    change diagMat (cPathToOne ((a.val 0) 0 0) 1) (cPathToOne ((a.val 0) 1 1) 1) * a.val 0 = 1
    rw [cPathToOne_one h0_00, cPathToOne_one h0_11]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two, a.prop.1.1, a.prop.1.2,
        inv_mul_cancel₀ h0_00, inv_mul_cancel₀ h0_11]
  have hdet_a1 : ∀ t : I, (a1.val t).det ≠ 0 := hH1_det 1
  have h1_00 : (a1.val 1) 0 0 ≠ 0 := by
    intro h; have hd := hdet_a1 1; rw [Matrix.det_fin_two, h, a1.prop.2.1] at hd; simp at hd
  have h1_11 : (a1.val 1) 1 1 ≠ 0 := by
    intro h; have hd := hdet_a1 1; rw [Matrix.det_fin_two, h, a1.prop.2.1] at hd; simp at hd
  let H2 : I → I → M2 := fun s t =>
    diagMat (cPathToOne ((a1.val 1) 0 0) ((s : ℝ) * (t : ℝ)))
            (cPathToOne ((a1.val 1) 1 1) ((s : ℝ) * (t : ℝ))) * a1.val t
  have hst_cont : Continuous (fun p : I × I => (p.1 : ℝ) * (p.2 : ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hH2_cont : Continuous (Function.uncurry H2) := by
    have hd : Continuous (fun p : I × I =>
        diagMat (cPathToOne ((a1.val 1) 0 0) ((p.1 : ℝ) * (p.2 : ℝ)))
                (cPathToOne ((a1.val 1) 1 1) ((p.1 : ℝ) * (p.2 : ℝ)))) :=
      continuous_matrix_of_entries
        ((continuous_cPathToOne _).comp hst_cont)
        continuous_const continuous_const
        ((continuous_cPathToOne _).comp hst_cont)
    exact hd.mul (a1.val.continuous.comp continuous_snd)
  have hH2_0 : ∀ s, IsDiag (H2 s 0) := fun s => isDiag_mul (isDiag_diagMat _ _) a1.prop.1
  have hH2_1 : ∀ s, IsDiag (H2 s 1) := fun s => isDiag_mul (isDiag_diagMat _ _) a1.prop.2
  have hH2_det : ∀ s t, (H2 s t).det ≠ 0 := fun s t => by
    have hst0 : 0 ≤ (s : ℝ) * (t : ℝ) := mul_nonneg s.prop.1 t.prop.1
    have hst1 : (s : ℝ) * (t : ℝ) ≤ 1 := by nlinarith [s.prop.1, s.prop.2, t.prop.1, t.prop.2]
    simp only [H2, Matrix.det_mul, det_diagMat]
    exact mul_ne_zero (mul_ne_zero (cPathToOne_ne_zero h1_00 hst0 hst1)
      (cPathToOne_ne_zero h1_11 hst0 hst1)) (hdet_a1 t)
  let b : DiagAlg := mkDiagAlgPath hH2_cont hH2_0 hH2_1 1
  have ha1b_join : JoinedIn { x : DiagAlg | IsUnit x } a1 b :=
    joinedIn_of_homotopy hH2_cont hH2_0 hH2_1 hH2_det
      (fun t => by simp [H2, cPathToOne_zero, diagMat_one_one])
      (fun _ => rfl)
  refine ⟨b, (isUnit_diagAlg_iff b).mpr (hH2_det 1), ?_, ?_, ha1_join.trans ha1b_join⟩
  · change diagMat (cPathToOne _ ((1 : ℝ) * (0 : ℝ))) (cPathToOne _ ((1 : ℝ) * (0 : ℝ))) * a1.val 0 = 1
    simp only [mul_zero, cPathToOne_zero, diagMat_one_one, one_mul, ha1_0]
  · change diagMat (cPathToOne _ ((1 : ℝ) * (1 : ℝ))) (cPathToOne _ ((1 : ℝ) * (1 : ℝ))) * a1.val 1 = 1
    rw [mul_one, cPathToOne_one h1_00, cPathToOne_one h1_11]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two, a1.prop.2.1, a1.prop.2.2,
        inv_mul_cancel₀ h1_00, inv_mul_cancel₀ h1_11]

-- Step 2.2: QR reduction to SU(2) loop
noncomputable def colNorm (M : M2) : ℝ :=
  Real.sqrt (Complex.normSq (M 0 0) + Complex.normSq (M 1 0))

lemma colNorm_pos {M : M2} (hdet : M.det ≠ 0) : 0 < colNorm M := by
  unfold colNorm
  apply Real.sqrt_pos.mpr
  by_contra h
  push Not at h
  have h1 : Complex.normSq (M 0 0) ≥ 0 := Complex.normSq_nonneg _
  have h2 : Complex.normSq (M 1 0) ≥ 0 := Complex.normSq_nonneg _
  have hm0 : M 0 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have hm1 : M 1 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  rw [Matrix.det_fin_two, hm0, hm1] at hdet
  simp at hdet

noncomputable def su2Mat (p q : ℂ) : M2 := !![p, -star q; q, star p]

noncomputable def qrU (M : M2) : M2 :=
  su2Mat (M 0 0 / (colNorm M : ℂ)) (M 1 0 / (colNorm M : ℂ))

lemma det_su2Mat (p q : ℂ) : (su2Mat p q).det = (Complex.normSq p + Complex.normSq q : ℝ) := by
  simp only [su2Mat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def, neg_mul, sub_neg_eq_add, Complex.ofReal_add]
  rw [Complex.mul_conj, mul_comm ((starRingEnd ℂ) q) q, Complex.mul_conj]

lemma det_qrU {M : M2} (hdet : M.det ≠ 0) : (qrU M).det = 1 := by
  have hr_pos : 0 < colNorm M := colNorm_pos hdet
  have hr2 : (colNorm M) ^ 2 = Complex.normSq (M 0 0) + Complex.normSq (M 1 0) :=
    Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  unfold qrU
  rw [det_su2Mat]
  simp only [map_div₀, Complex.normSq_ofReal]
  have hsq : Complex.normSq (M 0 0) / (colNorm M * colNorm M) +
      Complex.normSq (M 1 0) / (colNorm M * colNorm M) = 1 := by
    rw [← add_div, ← sq, ← hr2, div_self (ne_of_gt (sq_pos_of_pos hr_pos))]
  rw [hsq, Complex.ofReal_one]

lemma qrU_one : qrU 1 = 1 := by
  have hc : colNorm 1 = 1 := by simp [colNorm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qrU, su2Mat, hc]

lemma qr_factor {M : M2} (hdet : M.det ≠ 0) :
    M = qrU M * !![(colNorm M : ℂ), (star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1) / (colNorm M : ℂ);
                   0, M.det / (colNorm M : ℂ)] := by
  have hr_pos : 0 < colNorm M := colNorm_pos hdet
  have hr : (colNorm M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  have hr2 : (colNorm M : ℂ) ^ 2 =
      M 0 0 * (starRingEnd ℂ) (M 0 0) + M 1 0 * (starRingEnd ℂ) (M 1 0) := by
    have h1 : (colNorm M) ^ 2 = Complex.normSq (M 0 0) + Complex.normSq (M 1 0) :=
      Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    have h2 : ((colNorm M : ℂ) ^ 2) = ((colNorm M ^ 2 : ℝ) : ℂ) := by norm_cast
    rw [h2, h1, Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qrU, su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · field_simp [hr]
  · field_simp [hr]
    rw [hr2]; ring
  · field_simp [hr]
  · field_simp [hr]
    rw [hr2]; ring

lemma continuous_colNorm : Continuous colNorm := by
  unfold colNorm
  have h0 : Continuous (fun M : M2 => Complex.normSq (M 0 0)) :=
    Complex.continuous_normSq.comp (continuous_matrix_entry 0 0)
  have h1 : Continuous (fun M : M2 => Complex.normSq (M 1 0)) :=
    Complex.continuous_normSq.comp (continuous_matrix_entry 1 0)
  exact Real.continuous_sqrt.comp (h0.add h1)

lemma continuous_qrU_comp {X : Type*} [TopologicalSpace X] {f : X → M2}
    (hf : Continuous f) (hdet : ∀ x, (f x).det ≠ 0) :
    Continuous (fun x => qrU (f x)) := by
  have hr : Continuous (fun x => (colNorm (f x) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_colNorm.comp hf)
  have hr_ne : ∀ x, (colNorm (f x) : ℂ) ≠ 0 :=
    fun x => Complex.ofReal_ne_zero.mpr (ne_of_gt (colNorm_pos (hdet x)))
  have hp : Continuous (fun x => (f x 0 0) / (colNorm (f x) : ℂ)) :=
    ((continuous_matrix_entry 0 0).comp hf).div hr hr_ne
  have hq : Continuous (fun x => (f x 1 0) / (colNorm (f x) : ℂ)) :=
    ((continuous_matrix_entry 1 0).comp hf).div hr hr_ne
  exact continuous_matrix_of_entries hp hq.star.neg hq hp.star

lemma joined_to_qrU (b : DiagAlg) (hb : IsUnit b) (hb0 : b.val 0 = 1) (hb1 : b.val 1 = 1) :
    ∃ u : DiagAlg, IsUnit u ∧
      (∀ t, u.val t = qrU (b.val t)) ∧
      JoinedIn { x : DiagAlg | IsUnit x } b u := by
  have hdet_b : ∀ t : I, (b.val t).det ≠ 0 := (isUnit_diagAlg_iff b).mp hb
  let r : I → ℝ := fun t => colNorm (b.val t)
  let w : I → ℂ := fun t =>
    (star (b.val t 0 0) * b.val t 0 1 + star (b.val t 1 0) * b.val t 1 1) / (r t : ℂ)
  let z : I → ℂ := fun t => (b.val t).det / (r t : ℂ)
  have hr_pos : ∀ t, 0 < r t := fun t => colNorm_pos (hdet_b t)
  have hr_ne : ∀ t, (r t : ℂ) ≠ 0 := fun t => Complex.ofReal_ne_zero.mpr (ne_of_gt (hr_pos t))
  have hr_cont : Continuous r := continuous_colNorm.comp b.val.continuous
  have hw_cont : Continuous w := by
    have h00 := (continuous_matrix_entry 0 0).comp b.val.continuous
    have h01 := (continuous_matrix_entry 0 1).comp b.val.continuous
    have h10 := (continuous_matrix_entry 1 0).comp b.val.continuous
    have h11 := (continuous_matrix_entry 1 1).comp b.val.continuous
    exact ((h00.star.mul h01).add (h10.star.mul h11)).div
      (Complex.continuous_ofReal.comp hr_cont) hr_ne
  have hz_cont : Continuous z :=
    (continuous_matrix_det.comp b.val.continuous).div (Complex.continuous_ofReal.comp hr_cont) hr_ne
  have hz_ne : ∀ t, z t ≠ 0 := fun t => div_ne_zero (hdet_b t) (hr_ne t)
  have hr0 : r 0 = 1 := by simp [r, hb0, colNorm]
  have hr1 : r 1 = 1 := by simp [r, hb1, colNorm]
  have hw0 : w 0 = 0 := by simp [w, hb0]
  have hw1 : w 1 = 0 := by simp [w, hb1]
  have hz0 : z 0 = 1 := by simp [z, hb0, hr0]
  have hz1 : z 1 = 1 := by simp [z, hb1, hr1]
  let H1 : I → I → M2 := fun s t =>
    qrU (b.val t) * !![(((1 - (s : ℝ)) * r t + (s : ℝ) : ℝ) : ℂ), ((1 - (s : ℝ)) : ℂ) * w t;
                       0, z t]
  have hH1_cont : Continuous (Function.uncurry H1) := by
    have hU := (continuous_qrU_comp b.val.continuous hdet_b).comp (continuous_snd (X := I) (Y := I))
    have hR : Continuous (fun p : I × I =>
        (!![(((1 - (p.1 : ℝ)) * r p.2 + (p.1 : ℝ) : ℝ) : ℂ), ((1 - (p.1 : ℝ)) : ℂ) * w p.2;
            0, z p.2] : M2)) :=
      continuous_matrix_of_entries
        (Complex.continuous_ofReal.comp
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (hr_cont.comp continuous_snd)).add (continuous_subtype_val.comp continuous_fst)))
        ((continuous_const.sub (Complex.continuous_ofReal.comp
          (continuous_subtype_val.comp continuous_fst))).mul
          (hw_cont.comp continuous_snd))
        continuous_const
        (hz_cont.comp continuous_snd)
    exact hU.mul hR
  have hH1_0 : ∀ s, IsDiag (H1 s 0) := fun s => by
    have h : H1 s 0 = 1 := by
      simp only [H1, hb0, qrU_one, one_mul, hr0, hw0, hz0, mul_one, mul_zero, sub_add_cancel,
        Complex.ofReal_one]
      exact diagMat_one_one
    rw [h]; exact isDiag_one
  have hH1_1 : ∀ s, IsDiag (H1 s 1) := fun s => by
    have h : H1 s 1 = 1 := by
      simp only [H1, hb1, qrU_one, one_mul, hr1, hw1, hz1, mul_one, mul_zero, sub_add_cancel,
        Complex.ofReal_one]
      exact diagMat_one_one
    rw [h]; exact isDiag_one
  have hH1_det : ∀ s t, (H1 s t).det ≠ 0 := fun s t => by
    rw [Matrix.det_mul, det_qrU (hdet_b t), one_mul, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    apply mul_ne_zero
    · rw [Complex.ofReal_ne_zero]
      have h1 : 0 ≤ (1 - (s : ℝ)) * r t := mul_nonneg (sub_nonneg.mpr s.prop.2) (le_of_lt (hr_pos t))
      by_cases hs : (s : ℝ) = 0
      · rw [hs]; linarith [hr_pos t]
      · have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.prop.1 (Ne.symm hs)
        linarith
    · exact hz_ne t
  let b1 : DiagAlg := mkDiagAlgPath hH1_cont hH1_0 hH1_1 1
  have hb_b1 : JoinedIn { x : DiagAlg | IsUnit x } b b1 :=
    joinedIn_of_homotopy hH1_cont hH1_0 hH1_1 hH1_det
      (fun t => by
        simp only [H1, Set.Icc.coe_zero, sub_zero, one_mul, add_zero, Complex.ofReal_zero]
        exact (qr_factor (hdet_b t)).symm)
      (fun _ => rfl)
  let prodI : I × I → I := fun p =>
    ⟨(1 - (p.1 : ℝ)) * (p.2 : ℝ),
      mul_nonneg (sub_nonneg.mpr p.1.prop.2) p.2.prop.1,
      by nlinarith [p.1.prop.1, p.1.prop.2, p.2.prop.1, p.2.prop.2]⟩
  have hprodI_cont : Continuous prodI := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)
  let H2 : I → I → M2 := fun s t => qrU (b.val t) * diagMat 1 (z (prodI (s, t)))
  have hH2_cont : Continuous (Function.uncurry H2) := by
    have hU := (continuous_qrU_comp b.val.continuous hdet_b).comp (continuous_snd (X := I) (Y := I))
    have hD : Continuous (fun p : I × I => diagMat 1 (z (prodI p))) :=
      continuous_matrix_of_entries continuous_const continuous_const continuous_const
        (hz_cont.comp hprodI_cont)
    exact hU.mul hD
  have hH2_0 : ∀ s, IsDiag (H2 s 0) := fun s => by
    simp only [H2, hb0, qrU_one, one_mul]
    exact isDiag_diagMat _ _
  have hH2_1 : ∀ s, IsDiag (H2 s 1) := fun s => by
    simp only [H2, hb1, qrU_one, one_mul]
    exact isDiag_diagMat _ _
  have hH2_det : ∀ s t, (H2 s t).det ≠ 0 := fun s t => by
    rw [Matrix.det_mul, det_qrU (hdet_b t), one_mul, det_diagMat, one_mul]
    exact hz_ne _
  let u : DiagAlg := mkDiagAlgPath hH2_cont hH2_0 hH2_1 1
  have hb1_u : JoinedIn { x : DiagAlg | IsUnit x } b1 u :=
    joinedIn_of_homotopy hH2_cont hH2_0 hH2_1 hH2_det
      (fun t => by
        have hp : prodI (0, t) = t := by ext; simp [prodI]
        change qrU (b.val t) * diagMat 1 (z (prodI (0, t))) = H1 1 t
        rw [hp]
        simp [H1, diagMat])
      (fun _ => rfl)
  refine ⟨u, (isUnit_diagAlg_iff u).mpr (hH2_det 1), ?_, hb_b1.trans hb1_u⟩
  intro t
  have hp : prodI (1, t) = 0 := by ext; simp [prodI]
  change qrU (b.val t) * diagMat 1 (z (prodI (1, t))) = qrU (b.val t)
  rw [hp, hz0, diagMat_one_one, mul_one]

-- Step 2.3: Any SU(2) loop (with endpoints 1) contracts to 1
abbrev R4 := EuclideanSpace ℝ (Fin 4)

noncomputable def r4ToSU2 (v : R4) : M2 :=
  su2Mat ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) ((v 2 : ℂ) + (v 3 : ℂ) * Complex.I)

noncomputable def su2ToR4 (M : M2) : R4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![(M 0 0).re, (M 0 0).im, (M 1 0).re, (M 1 0).im]

lemma continuous_r4ToSU2 : Continuous r4ToSU2 := by
  unfold r4ToSU2 su2Mat
  have hc0 : Continuous (fun v : R4 => (v 0 : ℂ) + (v 1 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (EuclideanSpace.proj 0).continuous).add
      ((Complex.continuous_ofReal.comp (EuclideanSpace.proj 1).continuous).mul continuous_const)
  have hc1 : Continuous (fun v : R4 => (v 2 : ℂ) + (v 3 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (EuclideanSpace.proj 2).continuous).add
      ((Complex.continuous_ofReal.comp (EuclideanSpace.proj 3).continuous).mul continuous_const)
  exact continuous_matrix_of_entries hc0 hc1.star.neg hc1 hc0.star

lemma continuous_su2ToR4 : Continuous su2ToR4 := by
  unfold su2ToR4
  refine (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Complex.continuous_re.comp (continuous_matrix_entry 0 0)
  · exact Complex.continuous_im.comp (continuous_matrix_entry 0 0)
  · exact Complex.continuous_re.comp (continuous_matrix_entry 1 0)
  · exact Complex.continuous_im.comp (continuous_matrix_entry 1 0)

lemma det_r4ToSU2 (v : R4) : (r4ToSU2 v).det = (‖v‖ ^ 2 : ℝ) := by
  unfold r4ToSU2
  rw [det_su2Mat]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four, Complex.normSq_apply, sq]
  ring

lemma r4ToSU2_su2ToR4_qrU {M : M2} : r4ToSU2 (su2ToR4 (qrU M)) = qrU M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r4ToSU2, su2ToR4, qrU, su2Mat, Complex.ext_iff, neg_div]

lemma norm_su2ToR4_qrU {M : M2} (hdet : M.det ≠ 0) : ‖su2ToR4 (qrU M)‖ = 1 := by
  have h := det_r4ToSU2 (su2ToR4 (qrU M))
  rw [r4ToSU2_su2ToR4_qrU, det_qrU hdet] at h
  have hsq : ‖su2ToR4 (qrU M)‖ ^ 2 = 1 := by
    exact_mod_cast h.symm
  nlinarith [norm_nonneg (su2ToR4 (qrU M))]

lemma exists_not_mem_fin_proper_subspaces (L : List (Submodule ℝ R4))
    (hL : ∀ W ∈ L, W ≠ ⊤) : ∃ x : R4, ∀ W ∈ L, x ∉ W := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons W L ih =>
    obtain ⟨x, hx⟩ := ih (fun W' hW' => hL W' (List.mem_cons_of_mem W hW'))
    by_cases hxW : x ∈ W
    · have hW : W ≠ ⊤ := hL W (List.mem_cons_self ..)
      have ⟨y, hy⟩ : ∃ y : R4, y ∉ W := by
        by_contra hall
        push Not at hall
        exact hW (eq_top_iff.mpr fun z _ => hall z)
      have huniq : ∀ W' ∈ W :: L, Set.Subsingleton { t : ℝ | x + t • y ∈ W' } := by
        intro W' hW' t₁ ht₁ t₂ ht₂
        by_contra hne
        have hsub : (t₁ - t₂) • y ∈ W' := by
          have := W'.sub_mem ht₁ ht₂
          simpa [sub_smul] using this
        have hyW' : y ∈ W' := by
          have := W'.smul_mem (t₁ - t₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have hxW' : x ∈ W' := by
          have := W'.sub_mem ht₁ (W'.smul_mem t₁ hyW')
          simpa using this
        rcases List.mem_cons.mp hW' with rfl | hmem
        · exact hy hyW'
        · exact hx W' hmem hxW'
      have hfin : (⋃ W' ∈ (W :: L).toFinset, { t : ℝ | x + t • y ∈ W' }).Finite :=
        (W :: L).toFinset.finite_toSet.biUnion fun W' hW' =>
          (huniq W' (List.mem_toFinset.mp hW')).finite
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hfin).nonempty
      refine ⟨x + t • y, fun W' hW' hmem => ht.2 ?_⟩
      exact Set.mem_biUnion (List.mem_toFinset.mpr hW') hmem
    · exact ⟨x, fun W' hW' => by
        rcases List.mem_cons.mp hW' with rfl | hmem
        · exact hxW
        · exact hx W' hmem⟩

lemma span_pair_ne_top (a b : R4) : Submodule.span ℝ ({a, b} : Set R4) ≠ ⊤ := by
  intro htop
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set R4)) ≤ 2 := by
    calc Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set R4))
        ≤ Fintype.card ({a, b} : Finset R4) := by
          simpa [Finset.coe_insert, Finset.coe_singleton] using
            finrank_span_le_card ({a, b} : Set R4)
      _ ≤ 2 := by
          simpa using (Finset.card_insert_le a {b})
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set R4)) = 4 := by
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  omega

def tent (N : ℕ) (k : ℕ) (t : ℝ) : ℝ := max 0 (1 - |(N : ℝ) * t - (k : ℝ)|)

lemma tent_nonneg (N k : ℕ) (t : ℝ) : 0 ≤ tent N k t := le_max_left _ _

lemma continuous_tent (N k : ℕ) : Continuous (tent N k) := by
  unfold tent; fun_prop

lemma tent_eq_zero_of_dist {N k : ℕ} {t : ℝ} (h : 1 ≤ |(N : ℝ) * t - (k : ℝ)|) :
    tent N k t = 0 := by
  unfold tent; exact max_eq_left (by linarith)

lemma sum_tent_eq_one {N : ℕ} (hN : 0 < N) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ k ∈ Finset.range (N + 1), tent N k t = 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases ht_eq : t = 1
  · subst ht_eq
    rw [Finset.sum_eq_single N]
    · simp [tent]
    · intro k hk hkne
      have hklt : k < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkne
      have hkn : (k : ℝ) + 1 ≤ N := by exact_mod_cast hklt
      apply tent_eq_zero_of_dist
      rw [mul_one, abs_of_nonneg (by linarith)]
      linarith
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h
  · have htlt : t < 1 := lt_of_le_of_ne ht1 ht_eq
    let m : ℕ := ⌊(N : ℝ) * t⌋₊
    have hm_le : (m : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) ht0)
    have hlt_m1 : (N : ℝ) * t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_lt : m < N := by
      have : (m : ℝ) < N := lt_of_le_of_lt hm_le (by nlinarith)
      exact_mod_cast this
    have hsum : ∑ k ∈ Finset.range (N + 1), tent N k t = tent N m t + tent N (m + 1) t := by
      rw [← Finset.sum_subset (s₁ := {m, m + 1})]
      · rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self m))]
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr (by omega)
      · intro k hk hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        apply tent_eq_zero_of_dist
        by_cases hkm : k < m
        · have hk1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hkm2 : m + 2 ≤ k := by omega
          have hk2 : (m : ℝ) + 2 ≤ k := by exact_mod_cast hkm2
          rw [abs_of_neg (by linarith)]; linarith
    rw [hsum]
    have htm : tent N m t = 1 - ((N : ℝ) * t - m) := by
      unfold tent
      rw [abs_of_nonneg (by linarith)]
      exact max_eq_right (by linarith)
    have htm1 : tent N (m + 1) t = 1 - ((m : ℝ) + 1 - (N : ℝ) * t) := by
      unfold tent
      push_cast
      have hneg : (N : ℝ) * t - ((m : ℝ) + 1) ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      have hge : 0 ≤ 1 - -((N : ℝ) * t - ((m : ℝ) + 1)) := by linarith
      rw [max_eq_right hge]
      ring
    rw [htm, htm1]
    ring

noncomputable def stereoProj (q0 x : R4) : R4 :=
  (1 - inner ℝ x q0)⁻¹ • (x - inner ℝ x q0 • q0)

noncomputable def stereoInv (q0 y : R4) : R4 :=
  (‖y‖ ^ 2 + 1)⁻¹ • ((‖y‖ ^ 2 - 1) • q0 + (2 : ℝ) • y)

lemma inner_lt_one_of_unit_ne {q0 x : R4} (hq0 : ‖q0‖ = 1) (hx : ‖x‖ = 1) (hne : x ≠ q0) :
    inner ℝ x q0 < 1 := by
  have hle : inner ℝ x q0 ≤ 1 := by
    calc inner ℝ x q0 ≤ |inner ℝ x q0| := le_abs_self _
      _ ≤ ‖x‖ * ‖q0‖ := abs_real_inner_le_norm x q0
      _ = 1 := by rw [hx, hq0, mul_one]
  apply lt_of_le_of_ne hle
  intro heq
  have hsq : ‖x - q0‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hx, hq0, heq]; ring
  have h0 : x - q0 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (x - q0)])
  exact hne (sub_eq_zero.mp h0)

lemma stereoProj_orth {q0 : R4} (hq0 : ‖q0‖ = 1) (x : R4) :
    inner ℝ (stereoProj q0 x) q0 = 0 := by
  simp [stereoProj, inner_smul_left, inner_sub_left, hq0]

lemma stereoInv_norm {q0 y : R4} (hq0 : ‖q0‖ = 1) (hy : inner ℝ y q0 = 0) :
    ‖stereoInv q0 y‖ = 1 := by
  have hpos : 0 < ‖y‖ ^ 2 + 1 := by positivity
  have hinner : inner ℝ ((‖y‖ ^ 2 - 1) • q0) ((2 : ℝ) • y) = 0 := by
    rw [inner_smul_left, inner_smul_right, real_inner_comm, hy]; simp
  have hsq : ‖(‖y‖ ^ 2 - 1) • q0 + (2 : ℝ) • y‖ ^ 2 = (‖y‖ ^ 2 + 1) ^ 2 := by
    rw [norm_add_sq_real, hinner, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (by norm_num), hq0, mul_one, sq_abs]
    ring
  have hnorm : ‖(‖y‖ ^ 2 - 1) • q0 + (2 : ℝ) • y‖ = ‖y‖ ^ 2 + 1 := by
    nlinarith [norm_nonneg ((‖y‖ ^ 2 - 1) • q0 + (2 : ℝ) • y)]
  rw [stereoInv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)), hnorm,
    inv_mul_cancel₀ (ne_of_gt hpos)]

lemma stereoInv_stereoProj {q0 x : R4} (hq0 : ‖q0‖ = 1) (hx : ‖x‖ = 1) (hne : x ≠ q0) :
    stereoInv q0 (stereoProj q0 x) = x := by
  set c : ℝ := inner ℝ x q0
  have hd : 1 - c ≠ 0 := ne_of_gt (sub_pos.mpr (inner_lt_one_of_unit_ne hq0 hx hne))
  have hysq : ‖stereoProj q0 x‖ ^ 2 = (1 + c) / (1 - c) := by
    have h1 : ‖x - c • q0‖ ^ 2 = 1 - c ^ 2 := by
      rw [norm_sub_sq_real, hx, norm_smul, Real.norm_eq_abs, hq0, mul_one, sq_abs,
        inner_smul_right]
      ring
    have h2 : ‖stereoProj q0 x‖ ^ 2 = (1 - c)⁻¹ ^ 2 * ‖x - c • q0‖ ^ 2 := by
      simp only [stereoProj, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rfl
    rw [h2, h1]
    field_simp [hd]
    ring
  have hden : ‖stereoProj q0 x‖ ^ 2 + 1 = 2 / (1 - c) := by
    rw [hysq]; field_simp [hd]; ring
  have hnum : ‖stereoProj q0 x‖ ^ 2 - 1 = 2 * c / (1 - c) := by
    rw [hysq]; field_simp [hd]; ring
  have hstep : stereoInv q0 (stereoProj q0 x) =
      ((2 / (1 - c))⁻¹ * (2 * c / (1 - c))) • q0 +
      ((2 / (1 - c))⁻¹ * (2 * (1 - c)⁻¹)) • x -
      ((2 / (1 - c))⁻¹ * (2 * ((1 - c)⁻¹ * c))) • q0 := by
    rw [stereoInv, hden, hnum, stereoProj]
    simp only [smul_add, smul_sub, smul_smul]
    abel
  have hc1 : (2 / (1 - c))⁻¹ * (2 * c / (1 - c)) = c := by field_simp [hd]
  have hc2 : (2 / (1 - c))⁻¹ * (2 * (1 - c)⁻¹) = 1 := by field_simp [hd]
  have hc3 : (2 / (1 - c))⁻¹ * (2 * ((1 - c)⁻¹ * c)) = c := by field_simp [hd]
  rw [hstep, hc1, hc2, hc3, one_smul]
  abel

lemma continuous_stereoInv (q0 : R4) : Continuous (stereoInv q0) := by
  unfold stereoInv
  have hden : Continuous (fun y : R4 => (‖y‖ ^ 2 + 1)⁻¹) :=
    ((continuous_norm.pow 2).add continuous_const).inv₀
      (fun y => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one))
  have hnum : Continuous (fun y : R4 => (‖y‖ ^ 2 - 1) • q0 + (2 : ℝ) • y) :=
    (((continuous_norm.pow 2).sub continuous_const).smul continuous_const).add
      (continuous_const_smul (2 : ℝ))
  exact hden.smul hnum

noncomputable def concatHomotopy (H1 H2 : I → I → R4) (s t : I) : R4 :=
  if hs : (s : ℝ) ≤ 1 / 2 then
    H1 ⟨2 * (s : ℝ), by linarith [s.prop.1], by linarith⟩ t
  else
    H2 ⟨2 * (s : ℝ) - 1, by linarith, by linarith [s.prop.2]⟩ t

lemma concatHomotopy_zero (H1 H2 : I → I → R4) (t : I) : concatHomotopy H1 H2 0 t = H1 0 t := by
  unfold concatHomotopy
  rw [dif_pos (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2)]
  congr 1; ext; simp

lemma concatHomotopy_one (H1 H2 : I → I → R4) (t : I) : concatHomotopy H1 H2 1 t = H2 1 t := by
  unfold concatHomotopy
  rw [dif_neg (by norm_num : ¬ (((1 : I) : ℝ) ≤ 1 / 2))]
  congr 1; ext; norm_num

lemma concatHomotopy_apply_eq (H1 H2 : I → I → R4) (s t : I) :
    (∃ s1 : I, concatHomotopy H1 H2 s t = H1 s1 t) ∨
    (∃ s2 : I, concatHomotopy H1 H2 s t = H2 s2 t) := by
  unfold concatHomotopy
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

lemma continuous_concatHomotopy {H1 H2 : I → I → R4}
    (hH1 : Continuous (Function.uncurry H1))
    (hH2 : Continuous (Function.uncurry H2))
    (hglue : ∀ t, H1 1 t = H2 0 t) :
    Continuous (Function.uncurry (concatHomotopy H1 H2)) := by
  have hf1 : Continuous (fun p : I × I =>
      H1 ⟨min 1 (2 * (p.1 : ℝ)), le_min zero_le_one (by linarith [p.1.prop.1]), min_le_left _ _⟩ p.2) :=
    hH1.comp ((Continuous.subtype_mk
      (continuous_const.min (continuous_const.mul (continuous_subtype_val.comp continuous_fst))) _).prodMk
      continuous_snd)
  have hf2 : Continuous (fun p : I × I =>
      H2 ⟨max 0 (2 * (p.1 : ℝ) - 1), le_max_left _ _,
        max_le zero_le_one (by linarith [p.1.prop.2])⟩ p.2) :=
    hH2.comp ((Continuous.subtype_mk
      (continuous_const.max ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
        continuous_const)) _).prodMk continuous_snd)
  have hEq : Function.uncurry (concatHomotopy H1 H2) = fun p : I × I =>
      if (p.1 : ℝ) ≤ 1 / 2 then
        H1 ⟨min 1 (2 * (p.1 : ℝ)), le_min zero_le_one (by linarith [p.1.prop.1]), min_le_left _ _⟩ p.2
      else
        H2 ⟨max 0 (2 * (p.1 : ℝ) - 1), le_max_left _ _,
          max_le zero_le_one (by linarith [p.1.prop.2])⟩ p.2 := by
    funext ⟨s, t⟩
    simp only [Function.uncurry, concatHomotopy]
    split_ifs with h
    · congr 1; ext; exact (min_eq_right (by linarith)).symm
    · congr 1; ext; exact (max_eq_right (by linarith)).symm
  rw [hEq]
  refine Continuous.if_le hf1 hf2 (continuous_subtype_val.comp continuous_fst) continuous_const ?_
  intro ⟨s, t⟩ hs
  have hs' : (s : ℝ) = 1 / 2 := hs
  have h1eq : (⟨min 1 (2 * (s : ℝ)), le_min zero_le_one (by linarith [s.prop.1]), min_le_left _ _⟩ : I) = 1 := by
    ext; simp [hs']
  have h2eq : (⟨max 0 (2 * (s : ℝ) - 1), le_max_left _ _,
      max_le zero_le_one (by linarith [s.prop.2])⟩ : I) = 0 := by
    ext; simp [hs']
  rw [h1eq, h2eq]
  exact hglue t

lemma exists_pl_approx (v : C(I, R4)) (hv0 : v 0 = v 1) :
    ∃ (w : I → R4) (q0 : R4),
      Continuous w ∧ (∀ t, ‖w t - v t‖ < 1 / 2) ∧
      w 0 = v 0 ∧ w 1 = v 0 ∧ ‖q0‖ = 1 ∧ q0 ≠ v 0 ∧
      (∀ t, ∀ c : ℝ, c • w t ≠ q0) := by
  have hunif : UniformContinuous v := CompactSpace.uniformContinuous_of_continuous v.continuous
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (1 / 2) (by norm_num)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0; simp at hN_gt
    linarith [div_pos one_pos hδ_pos]
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hinv_lt : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hN_real]
    have := (div_lt_iff₀ hδ_pos).mp hN_gt
    linarith
  let pt : ℕ → I := fun k =>
    ⟨min 1 ((k : ℝ) / N), le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_real)),
      min_le_left _ _⟩
  let w : I → R4 := fun t => ∑ k ∈ Finset.range (N + 1), tent N k (t : ℝ) • v (pt k)
  have hw_cont : Continuous w := by
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((continuous_tent N k).comp continuous_subtype_val).smul continuous_const
  have hdist_pt : ∀ (t : I) (k : ℕ), k ∈ Finset.range (N + 1) → 0 < tent N k (t : ℝ) →
      ‖v (pt k) - v t‖ < 1 / 2 := by
    intro t k hk hpos
    have habs : |(N : ℝ) * (t : ℝ) - (k : ℝ)| < 1 := by
      by_contra hge; push Not at hge
      exact ne_of_gt hpos (tent_eq_zero_of_dist hge)
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpt : (pt k : ℝ) = (k : ℝ) / N :=
      min_eq_right ((div_le_one hN_real).mpr (by exact_mod_cast hk_le))
    have hdt : dist (pt k) t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, hpt]
      have hdiff : |(k : ℝ) / N - (t : ℝ)| = |(N : ℝ) * (t : ℝ) - (k : ℝ)| / N := by
        rw [abs_sub_comm, ← abs_of_pos hN_real, ← abs_div]
        congr 1
        rw [abs_of_pos hN_real]
        field_simp [ne_of_gt hN_real]
      rw [hdiff]
      exact lt_trans (div_lt_div_of_pos_right habs hN_real) hinv_lt
    simpa [dist_eq_norm] using hδ hdt
  have hw_dist : ∀ t : I, ‖w t - v t‖ < 1 / 2 := by
    intro t
    have hsum1 : ∑ k ∈ Finset.range (N + 1), tent N k (t : ℝ) = 1 :=
      sum_tent_eq_one hN_pos t.prop.1 t.prop.2
    have hrew : w t - v t =
        ∑ k ∈ Finset.range (N + 1), tent N k (t : ℝ) • (v (pt k) - v t) := by
      simp only [w, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
    rw [hrew]
    calc ‖∑ k ∈ Finset.range (N + 1), tent N k (t : ℝ) • (v (pt k) - v t)‖
        ≤ ∑ k ∈ Finset.range (N + 1), ‖tent N k (t : ℝ) • (v (pt k) - v t)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (N + 1), tent N k (t : ℝ) * ‖v (pt k) - v t‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (tent_nonneg N k _)]
      _ < ∑ k ∈ Finset.range (N + 1), tent N k (t : ℝ) * (1 / 2) := by
          apply Finset.sum_lt_sum
          · intro k hk
            by_cases ht_pos : tent N k (t : ℝ) = 0
            · rw [ht_pos]; simp
            · have hpos : 0 < tent N k (t : ℝ) := lt_of_le_of_ne (tent_nonneg N k _) (Ne.symm ht_pos)
              exact le_of_lt (mul_lt_mul_of_pos_left (hdist_pt t k hk hpos) hpos)
          · have hex : ∃ k ∈ Finset.range (N + 1), 0 < tent N k (t : ℝ) := by
              by_contra hall
              push Not at hall
              have h0 : ∑ k ∈ Finset.range (N + 1), tent N k (t : ℝ) = 0 :=
                Finset.sum_eq_zero fun k hk => le_antisymm (hall k hk) (tent_nonneg N k _)
              linarith
            obtain ⟨k, hk, hpos⟩ := hex
            exact ⟨k, hk, mul_lt_mul_of_pos_left (hdist_pt t k hk hpos) hpos⟩
      _ = 1 / 2 := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hw0 : w 0 = v 0 := by
    simp only [w, Set.Icc.coe_zero]
    rw [Finset.sum_eq_single 0]
    · have hpt0 : pt 0 = 0 := by ext; simp [pt]
      simp [tent, hpt0]
    · intro k hk hk0
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have h0 : tent N k 0 = 0 := tent_eq_zero_of_dist (by
        simp only [mul_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        exact_mod_cast hk1)
      rw [h0, zero_smul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h
  have hw1 : w 1 = v 0 := by
    simp only [w, Set.Icc.coe_one]
    rw [Finset.sum_eq_single N]
    · have hptN : pt N = 1 := by ext; simp [pt, div_self (ne_of_gt hN_real)]
      simp [tent, hptN, hv0]
    · intro k hk hkne
      have hklt : k < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkne
      have hkn : (k : ℝ) + 1 ≤ N := by exact_mod_cast hklt
      have h0 : tent N k 1 = 0 := tent_eq_zero_of_dist (by
        rw [mul_one, abs_of_nonneg (by linarith)]; linarith)
      rw [h0, zero_smul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h
  let planes : List (Submodule ℝ R4) :=
    Submodule.span ℝ ({v 0, v 0} : Set R4) ::
      (List.range N).map (fun m => Submodule.span ℝ ({v (pt m), v (pt (m + 1))} : Set R4))
  have hplanes : ∀ W ∈ planes, W ≠ ⊤ := by
    intro W hW
    rcases List.mem_cons.mp hW with rfl | hmem
    · exact span_pair_ne_top _ _
    · rcases List.mem_map.mp hmem with ⟨m, _, rfl⟩
      exact span_pair_ne_top _ _
  obtain ⟨q_raw, hq_raw⟩ := exists_not_mem_fin_proper_subspaces planes hplanes
  have hq_ne : q_raw ≠ 0 := fun h0 =>
    hq_raw _ (List.mem_cons_self ..) (h0 ▸ Submodule.zero_mem _)
  let q0 : R4 := ‖q_raw‖⁻¹ • q_raw
  have hq0_norm : ‖q0‖ = 1 := by
    simp [q0, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq_ne)]
  have hq0_not_mem : ∀ W ∈ planes, q0 ∉ W := fun W hW hmem => by
    have := W.smul_mem ‖q_raw‖ hmem
    rw [show ‖q_raw‖ • q0 = q_raw by
      simp [q0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq_ne)]] at this
    exact hq_raw W hW this
  have hq0_ne_v0 : q0 ≠ v 0 := fun h =>
    hq0_not_mem _ (List.mem_cons_self ..) (h ▸ Submodule.subset_span (Set.mem_insert _ _))
  refine ⟨w, q0, hw_cont, hw_dist, hw0, hw1, hq0_norm, hq0_ne_v0, ?_⟩
  intro t c hc
  have hw_mem : ∃ m < N, w t ∈ Submodule.span ℝ ({v (pt m), v (pt (m + 1))} : Set R4) := by
    by_cases ht1 : (t : ℝ) = 1
    · have ht_eq : t = 1 := Subtype.ext ht1
      refine ⟨N - 1, Nat.sub_lt hN_pos one_pos, ?_⟩
      rw [ht_eq, hw1, hv0]
      have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
      have hptN : pt (N - 1 + 1) = 1 := by
        rw [hN1]; ext; simp [pt, div_self (ne_of_gt hN_real)]
      rw [← hptN]
      exact Submodule.subset_span (by simp)
    · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.prop.2 ht1
      let m : ℕ := ⌊(N : ℝ) * (t : ℝ)⌋₊
      have hm_le : (m : ℝ) ≤ (N : ℝ) * (t : ℝ) := Nat.floor_le (mul_nonneg (le_of_lt hN_real) t.prop.1)
      have hlt_m1 : (N : ℝ) * (t : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm_lt : m < N := by
        have : (m : ℝ) < N := lt_of_le_of_lt hm_le (by nlinarith)
        exact_mod_cast this
      refine ⟨m, hm_lt, ?_⟩
      apply Submodule.sum_mem
      intro k _
      by_cases hkm : k = m ∨ k = m + 1
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        rcases hkm with rfl | rfl <;> simp
      · push Not at hkm
        have h0 : tent N k (t : ℝ) = 0 := by
          apply tent_eq_zero_of_dist
          by_cases hlt : k < m
          · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hlt
            rw [abs_of_nonneg (by linarith)]; linarith
          · have : m + 2 ≤ k := by omega
            have : (m : ℝ) + 2 ≤ k := by exact_mod_cast this
            rw [abs_of_neg (by linarith)]; linarith
        rw [h0, zero_smul]
        exact Submodule.zero_mem _
  obtain ⟨m, hm, hmem⟩ := hw_mem
  have hmem_c : q0 ∈ Submodule.span ℝ ({v (pt m), v (pt (m + 1))} : Set R4) :=
    hc ▸ Submodule.smul_mem _ c hmem
  exact hq0_not_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)) hmem_c

lemma sphere_stage1 (v : C(I, R4)) (hv_norm : ∀ t, ‖v t‖ = 1)
    (w : I → R4) (hw_cont : Continuous w) (hw_dist : ∀ t, ‖w t - v t‖ < 1 / 2)
    (hw0 : w 0 = v 0) (hw1 : w 1 = v 0) (hv0 : v 0 = v 1) :
    ∃ H1 : I → I → R4,
      Continuous (Function.uncurry H1) ∧
      (∀ s t, ‖H1 s t‖ = 1) ∧
      (∀ t, H1 0 t = v t) ∧
      (∀ t, H1 1 t = ‖w t‖⁻¹ • w t) ∧
      (∀ s, H1 s 0 = v 0 ∧ H1 s 1 = v 0) := by
  let g1 : I → I → R4 := fun s t => (1 - (s : ℝ)) • v t + (s : ℝ) • w t
  have hg1_ne : ∀ s t, g1 s t ≠ 0 := fun s t => by
    have hdiff : ‖g1 s t - v t‖ < 1 / 2 := by
      have heq : g1 s t - v t = (s : ℝ) • (w t - v t) := by simp [g1, sub_smul, smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg s.prop.1]
      calc (s : ℝ) * ‖w t - v t‖ ≤ 1 * ‖w t - v t‖ :=
            mul_le_mul_of_nonneg_right s.prop.2 (norm_nonneg _)
        _ = ‖w t - v t‖ := one_mul _
        _ < 1 / 2 := hw_dist t
    have hge : ‖v t‖ - ‖g1 s t‖ ≤ ‖v t - g1 s t‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev, hv_norm t] at hge
    exact norm_ne_zero_iff.mp (ne_of_gt (by linarith))
  refine ⟨fun s t => ‖g1 s t‖⁻¹ • g1 s t, ?_, ?_, ?_, ?_, ?_⟩
  · have hg1_cont : Continuous (Function.uncurry g1) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (v.continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hw_cont.comp continuous_snd))
    exact (hg1_cont.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hg1_ne p.1 p.2)).smul hg1_cont
  · intro s t
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg1_ne s t))]
  · intro t
    have hg : g1 0 t = v t := by simp [g1]
    dsimp only; rw [hg, hv_norm t, inv_one, one_smul]
  · intro t
    have hg : g1 1 t = w t := by simp [g1]
    dsimp only; rw [hg]
  · intro s
    have hg0 : g1 s 0 = v 0 := by
      dsimp only [g1]; rw [hw0, ← add_smul, sub_add_cancel, one_smul]
    have hg1 : g1 s 1 = v 0 := by
      dsimp only [g1]; rw [hw1, ← hv0, ← add_smul, sub_add_cancel, one_smul]
    exact ⟨by dsimp only; rw [hg0, hv_norm 0, inv_one, one_smul],
      by dsimp only; rw [hg1, hv_norm 0, inv_one, one_smul]⟩

lemma sphere_stage2 (q0 v0 : R4) (hq0_norm : ‖q0‖ = 1) (hv0_norm : ‖v0‖ = 1) (hq0_ne : q0 ≠ v0)
    (wNorm : I → R4) (hwNorm_cont : Continuous wNorm) (hwNorm_norm : ∀ t, ‖wNorm t‖ = 1)
    (hwNorm_ne : ∀ t, wNorm t ≠ q0) (hwNorm0 : wNorm 0 = v0) (hwNorm1 : wNorm 1 = v0) :
    ∃ H2 : I → I → R4,
      Continuous (Function.uncurry H2) ∧
      (∀ s t, ‖H2 s t‖ = 1) ∧
      (∀ t, H2 0 t = wNorm t) ∧
      (∀ t, H2 1 t = v0) ∧
      (∀ s, H2 s 0 = v0 ∧ H2 s 1 = v0) := by
  have hstereo_cont : Continuous (fun t => stereoProj q0 (wNorm t)) := by
    unfold stereoProj
    have hinner : Continuous (fun t => inner ℝ (wNorm t) q0) :=
      hwNorm_cont.inner continuous_const
    have hden_cont : Continuous (fun t => 1 - inner ℝ (wNorm t) q0) :=
      continuous_const.sub hinner
    have hden_ne : ∀ t, 1 - inner ℝ (wNorm t) q0 ≠ 0 :=
      fun t => ne_of_gt (sub_pos.mpr (inner_lt_one_of_unit_ne hq0_norm (hwNorm_norm t) (hwNorm_ne t)))
    exact (hden_cont.inv₀ hden_ne).smul
      (hwNorm_cont.sub (hinner.smul continuous_const))
  refine ⟨fun s t => stereoInv q0 ((1 - (s : ℝ)) • stereoProj q0 (wNorm t) + (s : ℝ) • stereoProj q0 v0),
    ?_, ?_, ?_, ?_, ?_⟩
  · have hmid : Continuous (fun p : I × I =>
        (1 - (p.1 : ℝ)) • stereoProj q0 (wNorm p.2) + (p.1 : ℝ) • stereoProj q0 v0) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hstereo_cont.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    exact (continuous_stereoInv q0).comp hmid
  · intro s t
    apply stereoInv_norm hq0_norm
    rw [inner_add_left, inner_smul_left, inner_smul_left,
      stereoProj_orth hq0_norm, stereoProj_orth hq0_norm]
    ring
  · intro t
    dsimp only
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact stereoInv_stereoProj hq0_norm (hwNorm_norm t) (hwNorm_ne t)
  · intro t
    dsimp only
    rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    exact stereoInv_stereoProj hq0_norm hv0_norm hq0_ne.symm
  · intro s
    constructor
    · dsimp only
      rw [hwNorm0, ← add_smul, sub_add_cancel, one_smul]
      exact stereoInv_stereoProj hq0_norm hv0_norm hq0_ne.symm
    · dsimp only
      rw [hwNorm1, ← add_smul, sub_add_cancel, one_smul]
      exact stereoInv_stereoProj hq0_norm hv0_norm hq0_ne.symm

lemma sphere_loop_contractible (v : C(I, R4)) (hv_norm : ∀ t, ‖v t‖ = 1)
    (hv0 : v 0 = v 1) :
    ∃ H : I → I → R4,
      Continuous (Function.uncurry H) ∧
      (∀ s t, ‖H s t‖ = 1) ∧
      (∀ t, H 0 t = v t) ∧
      (∀ t, H 1 t = v 0) ∧
      (∀ s, H s 0 = v 0 ∧ H s 1 = v 0) := by
  obtain ⟨w, q0, hw_cont, hw_dist, hw0, hw1, hq0_norm, hq0_ne_v0, hq0_miss⟩ :=
    exists_pl_approx v hv0
  obtain ⟨H1, hH1_cont, hH1_norm, hH1_0, hH1_1, hH1_end⟩ :=
    sphere_stage1 v hv_norm w hw_cont hw_dist hw0 hw1 hv0
  obtain ⟨H2, hH2_cont, hH2_norm, hH2_0, hH2_1, hH2_end⟩ :=
    sphere_stage2 q0 (v 0) hq0_norm (hv_norm 0) hq0_ne_v0 (H1 1)
      (hH1_cont.comp (continuous_const.prodMk continuous_id))
      (hH1_norm 1) (fun t => by rw [hH1_1 t]; exact hq0_miss t ‖w t‖⁻¹)
      (hH1_end 1).1 (hH1_end 1).2
  refine ⟨concatHomotopy H1 H2, continuous_concatHomotopy hH1_cont hH2_cont (fun t => (hH2_0 t).symm),
    ?_, ?_, ?_, ?_⟩
  · intro s t
    rcases concatHomotopy_apply_eq H1 H2 s t with ⟨s1, heq⟩ | ⟨s2, heq⟩
    · rw [heq]; exact hH1_norm s1 t
    · rw [heq]; exact hH2_norm s2 t
  · intro t; rw [concatHomotopy_zero, hH1_0 t]
  · intro t; rw [concatHomotopy_one, hH2_1 t]
  · intro s
    constructor
    · rcases concatHomotopy_apply_eq H1 H2 s 0 with ⟨s1, heq⟩ | ⟨s2, heq⟩
      · rw [heq]; exact (hH1_end s1).1
      · rw [heq]; exact (hH2_end s2).1
    · rcases concatHomotopy_apply_eq H1 H2 s 1 with ⟨s1, heq⟩ | ⟨s2, heq⟩
      · rw [heq]; exact (hH1_end s1).2
      · rw [heq]; exact (hH2_end s2).2

theorem isConnected_units_diagAlg : IsConnected { a : DiagAlg | IsUnit a } := by
  refine IsPathConnected.isConnected ⟨1, isUnit_one, ?_⟩
  intro a ha
  obtain ⟨b, hb, hb0, hb1, hab⟩ := exists_joined_endpoints_one a ha
  obtain ⟨u, hu, hu_eq, hbu⟩ := joined_to_qrU b hb hb0 hb1
  have hdet_b : ∀ t : I, (b.val t).det ≠ 0 := (isUnit_diagAlg_iff b).mp hb
  let v : C(I, R4) := ⟨fun t => su2ToR4 (u.val t), continuous_su2ToR4.comp u.val.continuous⟩
  have hv_norm : ∀ t, ‖v t‖ = 1 := fun t => by
    change ‖su2ToR4 (u.val t)‖ = 1
    rw [hu_eq t]
    exact norm_su2ToR4_qrU (hdet_b t)
  have hu0 : u.val 0 = 1 := by rw [hu_eq 0, hb0, qrU_one]
  have hu1 : u.val 1 = 1 := by rw [hu_eq 1, hb1, qrU_one]
  have hv01 : v 0 = v 1 := by simp [v, hu0, hu1]
  obtain ⟨H_r4, hH_cont, hH_norm, hH0, hH1, hHend⟩ := sphere_loop_contractible v hv_norm hv01
  let H : I → I → M2 := fun s t => r4ToSU2 (H_r4 s t)
  have hH_m_cont : Continuous (Function.uncurry H) := continuous_r4ToSU2.comp hH_cont
  have hr4_v0 : r4ToSU2 (v 0) = 1 := by
    change r4ToSU2 (su2ToR4 (u.val 0)) = 1
    rw [hu_eq 0, r4ToSU2_su2ToR4_qrU, hb0, qrU_one]
  have hH_0 : ∀ s, IsDiag (H s 0) := fun s => by
    simp only [H, (hHend s).1, hr4_v0]; exact isDiag_one
  have hH_1 : ∀ s, IsDiag (H s 1) := fun s => by
    simp only [H, (hHend s).2, hr4_v0]; exact isDiag_one
  have hH_det : ∀ s t, (H s t).det ≠ 0 := fun s t => by
    simp only [H, det_r4ToSU2, hH_norm s t, one_pow, Complex.ofReal_one]
    exact one_ne_zero
  have hu_one : JoinedIn { x : DiagAlg | IsUnit x } u 1 :=
    joinedIn_of_homotopy hH_m_cont hH_0 hH_1 hH_det
      (fun t => by
        simp only [H, hH0 t]
        change r4ToSU2 (su2ToR4 (u.val t)) = u.val t
        rw [hu_eq t, r4ToSU2_su2ToR4_qrU])
      (fun t => by simp only [H, hH1 t, hr4_v0]; rfl)
  exact (hab.trans (hbu.trans hu_one)).symm

/-! ## Interval Fubini for continuous functions on compact rectangles -/

lemma intervalIntegral_swap_continuous {f : ℝ → ℝ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply MeasureTheory.integral_integral_swap
  rw [MeasureTheory.Measure.prod_restrict]
  have hint : MeasureTheory.IntegrableOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hint.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-! ## Smooth partial derivatives on Fin 4 → ℝ -/

abbrev R4F := Fin 4 → ℝ

noncomputable def partD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 4) (f : R4F → E) (x : R4F) : E :=
  fderiv ℝ f x (Pi.single i 1)

lemma hasDerivAt_update_vec (x : R4F) (i : Fin 4) :
    HasDerivAt (fun u : ℝ => Function.update x i u) (Pi.single i 1) (x i) := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id (x j)
  · simp only [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
    exact hasDerivAt_const (x i) (x j)

lemma hasDerivAt_update_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R4F → E} {f' : R4F →L[ℝ] E} {x : R4F} (i : Fin 4)
    (hf : HasFDerivAt f f' x) :
    HasDerivAt (fun u : ℝ => f (Function.update x i u)) (f' (Pi.single i 1)) (x i) := by
  have h1 : HasFDerivAt f f' (Function.update x i (x i)) := by simpa using hf
  exact h1.comp_hasDerivAt (x i) (hasDerivAt_update_vec x i)

lemma hasDerivAt_update_of_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R4F → E} {x : R4F} (i : Fin 4) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun u : ℝ => f (Function.update x i u)) (partD i f x) (x i) :=
  hasDerivAt_update_of_hasFDerivAt i hf.hasFDerivAt

lemma contDiffAt_partD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R4F → E} {x : R4F} {n : ℕ} (i : Fin 4) (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) :
    ContDiffAt ℝ (n : ℕ) (partD i f) x := by
  have hfd : ContDiffAt ℝ (n : ℕ) (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
  let ev : (R4F →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (Pi.single i 1)
  exact ev.contDiff.contDiffAt.comp x hfd

lemma partD_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R4F → E} {x : R4F} (i j : Fin 4) (hf : ContDiffAt ℝ 2 f x) :
    partD j (partD i f) x = partD i (partD j f) x := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have heq : ∀ a b : Fin 4,
      partD b (partD a f) x = (fderiv ℝ (fderiv ℝ f) x (Pi.single b 1)) (Pi.single a 1) := by
    intro a b
    let ev : (R4F →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (Pi.single a 1)
    have hcomp : HasFDerivAt (fun y => ev (fderiv ℝ f y)) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hfd.hasFDerivAt
    have hfd_eq : fderiv ℝ (partD a f) x = ev.comp (fderiv ℝ (fderiv ℝ f) x) := hcomp.fderiv
    simp [partD, hfd_eq, ev]
  rw [heq i j, heq j i]
  exact hsym.eq (Pi.single j 1) (Pi.single i 1)

noncomputable def entryCLM (a b : Fin 2) : M2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

noncomputable def traceCLM : M2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r M => by simp [Matrix.trace, Fin.sum_univ_two] }

noncomputable def adjugateCLM : M2 →L[ℝ] M2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => !![M 1 1, -M 0 1; -M 1 0, M 0 0]
      map_add' := fun A B => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
      map_smul' := fun r A => by
        ext i j; fin_cases i <;> fin_cases j <;> simp }

noncomputable def scalarMatCLM : ℂ →L[ℝ] M2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => c • (1 : M2)
      map_add' := fun a b => by rw [add_smul]
      map_smul' := fun r a => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] }

lemma contDiffAt_matrix_det {M : R4F → M2} {x : R4F} {n : WithTop ℕ∞}
    (hM : ContDiffAt ℝ n M x) : ContDiffAt ℝ n (fun y => (M y).det) x := by
  have hEq : (fun y => (M y).det) =
      fun y => entryCLM 0 0 (M y) * entryCLM 1 1 (M y) - entryCLM 0 1 (M y) * entryCLM 1 0 (M y) := by
    funext y; exact Matrix.det_fin_two (M y)
  rw [hEq]
  exact (((entryCLM 0 0).contDiff.contDiffAt.comp x hM).mul
      ((entryCLM 1 1).contDiff.contDiffAt.comp x hM)).sub
    (((entryCLM 0 1).contDiff.contDiffAt.comp x hM).mul
      ((entryCLM 1 0).contDiff.contDiffAt.comp x hM))

lemma contDiffAt_matrix_inv {M : R4F → M2} {x : R4F} {n : WithTop ℕ∞}
    (hM : ContDiffAt ℝ n M x) (hdet : (M x).det ≠ 0) :
    ContDiffAt ℝ n (fun y => (M y)⁻¹) x := by
  have hEq : (fun y => (M y)⁻¹) = fun y => scalarMatCLM ((M y).det)⁻¹ * adjugateCLM (M y) := by
    funext y
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    simp [scalarMatCLM, adjugateCLM]
  rw [hEq]
  have hinv : ContDiffAt ℝ n (fun y => ((M y).det)⁻¹) x :=
    (contDiffAt_matrix_det hM).inv hdet
  exact (scalarMatCLM.contDiff.contDiffAt.comp x hinv).mul
    (adjugateCLM.contDiff.contDiffAt.comp x hM)

lemma partD_mul {f g : R4F → M2} {x : R4F} (i : Fin 4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partD i (fun y => f y * g y) x = partD i f x * g x + f x * partD i g x := by
  have hmul := (ContinuousLinearMap.mul ℝ M2).isBoundedBilinearMap.hasFDerivAt (f x, g x)
  have h := hmul.comp x (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  have hfd : fderiv ℝ (fun y => f y * g y) x = _ := h.fderiv
  simp [partD, hfd, add_comm]

lemma partD_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : R4F → E} {x : R4F} (i : Fin 4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partD i (fun y => f y - g y) x = partD i f x - partD i g x := by
  have h := hf.hasFDerivAt.sub hg.hasFDerivAt
  have hfd : fderiv ℝ (fun y => f y - g y) x = _ := h.fderiv
  simp [partD, hfd]

lemma partD_trace {f : R4F → M2} {x : R4F} (i : Fin 4) (hf : DifferentiableAt ℝ f x) :
    partD i (fun y => Matrix.trace (f y)) x = Matrix.trace (partD i f x) := by
  have h := traceCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have hfd : fderiv ℝ (fun y => Matrix.trace (f y)) x = traceCLM.comp (fderiv ℝ f x) := h.fderiv
  simp [partD, hfd, traceCLM]

lemma partD_matrix_inv {M : R4F → M2} {x : R4F} (i : Fin 4)
    (hM : ContDiffAt ℝ 1 M x) (hdet : (M x).det ≠ 0) :
    partD i (fun y => (M y)⁻¹) x = -(M x)⁻¹ * partD i M x * (M x)⁻¹ := by
  have hM_diff : DifferentiableAt ℝ M x := hM.differentiableAt one_ne_zero
  have hinv_diff : DifferentiableAt ℝ (fun y => (M y)⁻¹) x :=
    (contDiffAt_matrix_inv hM hdet).differentiableAt one_ne_zero
  have hprod_ev : ∀ᶠ y in 𝓝 x, (M y)⁻¹ * M y = 1 := by
    have hcont : ContinuousAt (fun y => (M y).det) x := (contDiffAt_matrix_det hM).continuousAt
    have hne : ∀ᶠ y in 𝓝 x, (M y).det ≠ 0 := hcont.eventually_ne hdet
    filter_upwards [hne] with y hy
    exact Matrix.nonsing_inv_mul (M y) (isUnit_iff_ne_zero.mpr hy)
  have h0 : partD i (fun y => (M y)⁻¹ * M y) x = 0 := by
    have hfeq : fderiv ℝ (fun y => (M y)⁻¹ * M y) x = fderiv ℝ (fun _ : R4F => (1 : M2)) x :=
      Filter.EventuallyEq.fderiv_eq hprod_ev
    simp [partD, hfeq]
  rw [partD_mul i hinv_diff hM_diff] at h0
  have h1 : partD i (fun y => (M y)⁻¹) x * M x = -((M x)⁻¹ * partD i M x) :=
    eq_neg_of_add_eq_zero_left h0
  have h2 := congr_arg (fun Z => Z * (M x)⁻¹) h1
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv (M x) (isUnit_iff_ne_zero.mpr hdet),
    Matrix.mul_one, neg_mul] at h2
  simpa [Matrix.mul_assoc, neg_mul] using h2

noncomputable def mcForm (M : R4F → M2) (i : Fin 4) (x : R4F) : M2 :=
  (M x)⁻¹ * partD i M x

lemma contDiffAt_mcForm {M : R4F → M2} {x : R4F} (i : Fin 4)
    (hM : ContDiffAt ℝ 2 M x) (hdet : (M x).det ≠ 0) :
    ContDiffAt ℝ 1 (mcForm M i) x := by
  have hinv : ContDiffAt ℝ 1 (fun y => (M y)⁻¹) x :=
    (contDiffAt_matrix_inv hM hdet).of_le (by norm_num)
  have hd : ContDiffAt ℝ 1 (partD i M) x := contDiffAt_partD (n := 1) i hM
  exact hinv.mul hd

lemma partD_mcForm_sub {M : R4F → M2} {x : R4F} (i j : Fin 4)
    (hM : ContDiffAt ℝ 2 M x) (hdet : (M x).det ≠ 0) :
    partD j (mcForm M i) x - partD i (mcForm M j) x =
      mcForm M i x * mcForm M j x - mcForm M j x * mcForm M i x := by
  have hM1 : ContDiffAt ℝ 1 M x := hM.of_le (by norm_num)
  have hinv_d : DifferentiableAt ℝ (fun y => (M y)⁻¹) x :=
    (contDiffAt_matrix_inv hM1 hdet).differentiableAt one_ne_zero
  have hdi_d : DifferentiableAt ℝ (partD i M) x :=
    (contDiffAt_partD (n := 1) i hM).differentiableAt one_ne_zero
  have hdj_d : DifferentiableAt ℝ (partD j M) x :=
    (contDiffAt_partD (n := 1) j hM).differentiableAt one_ne_zero
  have h1 : partD j (mcForm M i) x =
      -(mcForm M j x * mcForm M i x) + (M x)⁻¹ * partD j (partD i M) x := by
    unfold mcForm
    rw [partD_mul j hinv_d hdi_d, partD_matrix_inv j hM1 hdet]
    simp only [Matrix.mul_assoc, neg_mul]
  have h2 : partD i (mcForm M j) x =
      -(mcForm M i x * mcForm M j x) + (M x)⁻¹ * partD i (partD j M) x := by
    unfold mcForm
    rw [partD_mul i hinv_d hdj_d, partD_matrix_inv i hM1 hdet]
    simp only [Matrix.mul_assoc, neg_mul]
  rw [h1, h2, partD_comm i j hM]
  abel

/-! ## Pure Matrix Algebra: Maurer-Cartan + Jacobi Divergence Identity -/

lemma tr_cyc3 (X Y Z : M2) : (X * Y * Z).trace = (Y * Z * X).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

lemma tr_cyc4 (W X Y Z : M2) : (W * X * Y * Z).trace = (X * Y * Z * W).trace := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

lemma trace_comm_jacobi_div (A0 A1 A2 A3 D01 D02 D03 D12 D13 D23 : M2)
    (D10 D20 D30 D21 D31 D32 : M2)
    (h10 : D10 = D01 + (A1 * A0 - A0 * A1))
    (h20 : D20 = D02 + (A2 * A0 - A0 * A2))
    (h30 : D30 = D03 + (A3 * A0 - A0 * A3))
    (h21 : D21 = D12 + (A2 * A1 - A1 * A2))
    (h31 : D31 = D13 + (A3 * A1 - A1 * A3))
    (h32 : D32 = D23 + (A3 * A2 - A2 * A3)) :
    Matrix.trace (D10 * (A2 * A3 - A3 * A2) + A1 * (D20 * A3 + A2 * D30 - D30 * A2 - A3 * D20)) =
      Matrix.trace (D01 * (A2 * A3 - A3 * A2) + A0 * (D21 * A3 + A2 * D31 - D31 * A2 - A3 * D21)) +
      Matrix.trace (D02 * (A3 * A1 - A1 * A3) + A0 * (D32 * A1 + A3 * D12 - D12 * A3 - A1 * D32)) +
      Matrix.trace (D03 * (A1 * A2 - A2 * A1) + A0 * (D13 * A2 + A1 * D23 - D23 * A1 - A2 * D13)) := by
  subst h10 h20 h30 h21 h31 h32
  have h1 : (A1 * D02 * A3).trace = (D02 * A3 * A1).trace := tr_cyc3 A1 D02 A3
  have h2 : (A1 * A2 * D03).trace = (D03 * A1 * A2).trace := by rw [tr_cyc3, tr_cyc3]
  have h3 : (A1 * D03 * A2).trace = (D03 * A2 * A1).trace := tr_cyc3 A1 D03 A2
  have h4 : (A1 * A3 * D02).trace = (D02 * A1 * A3).trace := by rw [tr_cyc3, tr_cyc3]
  have h5 : (A1 * A0 * A2 * A3).trace = (A0 * A2 * A3 * A1).trace := tr_cyc4 A1 A0 A2 A3
  have h6 : (A1 * A0 * A3 * A2).trace = (A0 * A3 * A2 * A1).trace := tr_cyc4 A1 A0 A3 A2
  have h7 : (A1 * A2 * A0 * A3).trace = (A0 * A3 * A1 * A2).trace := by rw [tr_cyc4, tr_cyc4]
  have h8 : (A1 * A2 * A3 * A0).trace = (A0 * A1 * A2 * A3).trace := by rw [tr_cyc4, tr_cyc4, tr_cyc4]
  have h9 : (A1 * A3 * A0 * A2).trace = (A0 * A2 * A1 * A3).trace := by rw [tr_cyc4, tr_cyc4]
  have h10 : (A1 * A3 * A2 * A0).trace = (A0 * A1 * A3 * A2).trace := by rw [tr_cyc4, tr_cyc4, tr_cyc4]
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.trace_add, Matrix.trace_sub, ← Matrix.mul_assoc]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  ring

lemma cartan_div_identity {M : R4F → M2} {x : R4F}
    (hM : ContDiffAt ℝ 2 M x) (hdet : (M x).det ≠ 0) :
    partD 0 (fun y => Matrix.trace (mcForm M 1 y * (mcForm M 2 y * mcForm M 3 y - mcForm M 3 y * mcForm M 2 y))) x =
    partD 1 (fun y => Matrix.trace (mcForm M 0 y * (mcForm M 2 y * mcForm M 3 y - mcForm M 3 y * mcForm M 2 y))) x +
    partD 2 (fun y => Matrix.trace (mcForm M 0 y * (mcForm M 3 y * mcForm M 1 y - mcForm M 1 y * mcForm M 3 y))) x +
    partD 3 (fun y => Matrix.trace (mcForm M 0 y * (mcForm M 1 y * mcForm M 2 y - mcForm M 2 y * mcForm M 1 y))) x := by
  have hdA : ∀ i : Fin 4, DifferentiableAt ℝ (mcForm M i) x :=
    fun i => (contDiffAt_mcForm i hM hdet).differentiableAt one_ne_zero
  have hterm : ∀ k a b c : Fin 4,
      partD k (fun y => Matrix.trace (mcForm M a y * (mcForm M b y * mcForm M c y - mcForm M c y * mcForm M b y))) x =
      Matrix.trace (partD k (mcForm M a) x * (mcForm M b x * mcForm M c x - mcForm M c x * mcForm M b x) +
        mcForm M a x * (partD k (mcForm M b) x * mcForm M c x + mcForm M b x * partD k (mcForm M c) x -
          partD k (mcForm M c) x * mcForm M b x - mcForm M c x * partD k (mcForm M b) x)) := by
    intro k a b c
    have hbc1 : DifferentiableAt ℝ (fun y => mcForm M b y * mcForm M c y) x := (hdA b).mul (hdA c)
    have hbc2 : DifferentiableAt ℝ (fun y => mcForm M c y * mcForm M b y) x := (hdA c).mul (hdA b)
    have hbc : DifferentiableAt ℝ (fun y => mcForm M b y * mcForm M c y - mcForm M c y * mcForm M b y) x :=
      hbc1.sub hbc2
    have habc : DifferentiableAt ℝ
        (fun y => mcForm M a y * (mcForm M b y * mcForm M c y - mcForm M c y * mcForm M b y)) x :=
      (hdA a).mul hbc
    rw [partD_trace k habc, partD_mul k (hdA a) hbc,
      partD_sub k hbc1 hbc2,
      partD_mul k (hdA b) (hdA c), partD_mul k (hdA c) (hdA b)]
    congr 2; congr 1; abel
  rw [hterm 0 1 2 3, hterm 1 0 2 3, hterm 2 0 3 1, hterm 3 0 1 2]
  exact trace_comm_jacobi_div
    (mcForm M 0 x) (mcForm M 1 x) (mcForm M 2 x) (mcForm M 3 x)
    (partD 1 (mcForm M 0) x) (partD 2 (mcForm M 0) x) (partD 3 (mcForm M 0) x)
    (partD 2 (mcForm M 1) x) (partD 3 (mcForm M 1) x) (partD 3 (mcForm M 2) x)
    (partD 0 (mcForm M 1) x) (partD 0 (mcForm M 2) x) (partD 0 (mcForm M 3) x)
    (partD 1 (mcForm M 2) x) (partD 1 (mcForm M 3) x) (partD 2 (mcForm M 3) x)
    (eq_add_of_sub_eq' (partD_mcForm_sub 1 0 hM hdet))
    (eq_add_of_sub_eq' (partD_mcForm_sub 2 0 hM hdet))
    (eq_add_of_sub_eq' (partD_mcForm_sub 3 0 hM hdet))
    (eq_add_of_sub_eq' (partD_mcForm_sub 2 1 hM hdet))
    (eq_add_of_sub_eq' (partD_mcForm_sub 3 1 hM hdet))
    (eq_add_of_sub_eq' (partD_mcForm_sub 3 2 hM hdet))

/-! ## Spherical parameterization, Cartan 3-form integral, and Homotopy Invariance -/

noncomputable def sphereParam (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

lemma sphereParam_norm_sq (θ φ : ℝ) :
    (sphereParam θ φ 0) ^ 2 + (sphereParam θ φ 1) ^ 2 + (sphereParam θ φ 2) ^ 2 = 1 := by
  simp only [sphereParam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq θ
  nlinarith

lemma sphereParam_periodic (θ φ : ℝ) : sphereParam θ (φ + 2 * Real.pi) = sphereParam θ φ := by
  ext i; fin_cases i <;> simp [sphereParam, Real.sin_add_two_pi, Real.cos_add_two_pi]

lemma sphereParam_zero (φ : ℝ) : sphereParam 0 φ = ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [sphereParam]

lemma sphereParam_pi (φ : ℝ) : sphereParam Real.pi φ = ![0, 0, -1] := by
  ext i; fin_cases i <;> simp [sphereParam]

lemma contDiff_sphereParam : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => sphereParam p.1 p.2) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  · exact Real.contDiff_cos.comp contDiff_fst

noncomputable def liftQ (Q : (Fin 3 → ℝ) × ℝ → M2) : R4F → M2 :=
  fun x => Q (sphereParam (x 1) (x 2), x 3)

noncomputable def cartanIntegrand (Q : (Fin 3 → ℝ) × ℝ → M2) (θ φ t : ℝ) : ℂ :=
  let M := liftQ Q
  let x : R4F := ![0, θ, φ, t]
  Matrix.trace (mcForm M 1 x * (mcForm M 2 x * mcForm M 3 x - mcForm M 3 x * mcForm M 2 x))

noncomputable def cartanIntegral (Q : (Fin 3 → ℝ) × ℝ → M2) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1,
    cartanIntegrand Q θ φ t

lemma contDiff_liftQ {Q : (Fin 3 → ℝ) × ℝ → M2} (hQ : ContDiff ℝ ⊤ Q) :
    ContDiff ℝ ⊤ (liftQ Q) := by
  have h1 : ContDiff ℝ ⊤ (fun x : R4F => (x 1, x 2)) :=
    (contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2)
  have h2 : ContDiff ℝ ⊤ (fun x : R4F => (sphereParam (x 1) (x 2), x 3)) :=
    (contDiff_sphereParam.comp h1).prodMk (contDiff_apply ℝ ℝ 3)
  exact hQ.comp h2

lemma partD_eq_of_eq_on_slice {f g : R4F → M2} {x : R4F} (i : Fin 4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (heq : ∀ u : ℝ, f (Function.update x i u) = g (Function.update x i u)) :
    partD i f x = partD i g x := by
  have h1 := hasDerivAt_update_of_differentiableAt i hf
  have h2 := hasDerivAt_update_of_differentiableAt i hg
  have hfn : (fun u => f (Function.update x i u)) = (fun u => g (Function.update x i u)) :=
    funext heq
  rw [hfn] at h1
  exact h1.unique h2

lemma partD_eq_zero_of_const_slice {f : R4F → M2} {x : R4F} (i : Fin 4)
    (hf : DifferentiableAt ℝ f x)
    (hc : ∀ u : ℝ, f (Function.update x i u) = f x) :
    partD i f x = 0 := by
  have h1 := hasDerivAt_update_of_differentiableAt i hf
  have hfn : (fun u => f (Function.update x i u)) = fun _ => f x := funext hc
  rw [hfn] at h1
  exact h1.unique (hasDerivAt_const (x i) (f x))

lemma isDiag_partD {f : R4F → M2} {x : R4F} (i : Fin 4)
    (hf : DifferentiableAt ℝ f x)
    (hd : ∀ u : ℝ, IsDiag (f (Function.update x i u))) :
    IsDiag (partD i f x) := by
  have h1 := hasDerivAt_update_of_differentiableAt i hf
  constructor
  · have he := (entryCLM 0 1).hasFDerivAt.comp_hasDerivAt (x i) h1
    have h0 : (⇑(entryCLM 0 1) ∘ fun u => f (Function.update x i u)) = fun _ => (0 : ℂ) :=
      funext fun u => (hd u).1
    rw [h0] at he
    exact he.unique (hasDerivAt_const (x i) 0)
  · have he := (entryCLM 1 0).hasFDerivAt.comp_hasDerivAt (x i) h1
    have h0 : (⇑(entryCLM 1 0) ∘ fun u => f (Function.update x i u)) = fun _ => (0 : ℂ) :=
      funext fun u => (hd u).2
    rw [h0] at he
    exact he.unique (hasDerivAt_const (x i) 0)

lemma continuousOn_intervalIntegral {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : IsCompact S) {a b : ℝ} (hab : a ≤ b) {g : X → ℝ → ℂ}
    (hg : ContinuousOn (Function.uncurry g) (S ×ˢ Set.Icc a b)) :
    ContinuousOn (fun x => ∫ u in a..b, g x u) S := by
  have hunif : UniformContinuousOn (Function.uncurry g) (S ×ˢ Set.Icc a b) :=
    (hS.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at hunif
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hden : 0 < b - a + 1 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (b - a + 1)) (div_pos hε hden)
  refine ⟨δ, hδ_pos, fun y hy hyx => ?_⟩
  rw [dist_eq_norm]
  have hint_y : IntervalIntegrable (g y) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hg.comp (continuousOn_const.prodMk continuousOn_id) fun u hu => ⟨hy, hu⟩
  have hint_x : IntervalIntegrable (g x) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hg.comp (continuousOn_const.prodMk continuousOn_id) fun u hu => ⟨hx, hu⟩
  rw [← intervalIntegral.integral_sub hint_y hint_x]
  have hbd : ∀ u ∈ Set.uIoc a b, ‖g y u - g x u‖ ≤ ε / (b - a + 1) := by
    intro u hu
    rw [Set.uIoc_of_le hab] at hu
    have hu_icc : u ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hu
    have hd : dist (y, u) (x, u) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hyx
    have := hδ (y, u) ⟨hy, hu_icc⟩ (x, u) ⟨hx, hu_icc⟩ hd
    exact le_of_lt (by simpa [Function.uncurry, dist_eq_norm] using this)
  calc ‖∫ u in a..b, (g y u - g x u)‖
      ≤ (ε / (b - a + 1)) * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = ε * ((b - a) / (b - a + 1)) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring
    _ < ε * 1 := by
        apply mul_lt_mul_of_pos_left _ hε
        rw [div_lt_one hden]; linarith
    _ = ε := mul_one ε

lemma isDiag_mul_comm {A B : M2} (hA : IsDiag A) (hB : IsDiag B) : A * B = B * A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2, mul_comm]

lemma isDiag_inv_local {A : M2} (hA : IsDiag A) : IsDiag A⁻¹ := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  simp [IsDiag, hA.1, hA.2]

lemma isDiag_mul_local {A B : M2} (hA : IsDiag A) (hB : IsDiag B) : IsDiag (A * B) := by
  simp [IsDiag, Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]

lemma triple_integral_swap_s {G : ℝ → ℝ → ℝ → ℝ → ℂ}
    (hG : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ => G p.2 p.1.1.1 p.1.1.2 p.1.2)
      (((Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)) ×ˢ Set.Icc 0 1) ×ˢ Set.Icc 0 1)) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1,
      ∫ s in (0 : ℝ)..1, G s θ φ t) =
    (∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ t in (0 : ℝ)..1, G s θ φ t) := by
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hswap1 : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, G s θ φ t) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G s θ φ t := by
    intro θ hθ φ hφ
    apply intervalIntegral_swap_continuous zero_le_one zero_le_one
    have hm : Continuous (fun p : ℝ × ℝ => (((θ, φ), p.1), p.2)) := by fun_prop
    exact hG.comp hm.continuousOn fun ⟨t, s⟩ ⟨ht, hs⟩ => ⟨⟨⟨hθ, hφ⟩, ht⟩, hs⟩
  have hGt_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ∫ t in (0 : ℝ)..1, G p.2 p.1.1 p.1.2 t)
      ((Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)) ×ˢ Set.Icc 0 1) := by
    have hG' : ContinuousOn (Function.uncurry fun (p : (ℝ × ℝ) × ℝ) (t : ℝ) => G p.2 p.1.1 p.1.2 t)
        (((Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)) ×ˢ Set.Icc 0 1) ×ˢ Set.Icc 0 1) := by
      have hm : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (((q.1.1.1, q.1.1.2), q.2), q.1.2)) := by fun_prop
      exact hG.comp hm.continuousOn fun ⟨⟨⟨θ, φ⟩, s⟩, t⟩ ⟨⟨⟨hθ, hφ⟩, hs⟩, ht⟩ => ⟨⟨⟨hθ, hφ⟩, ht⟩, hs⟩
    exact continuousOn_intervalIntegral ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) zero_le_one hG'
  have hswap2 : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G s θ φ t) =
      ∫ s in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, G s θ φ t := by
    intro θ hθ
    apply intervalIntegral_swap_continuous h2pi zero_le_one
    have hm : Continuous (fun p : ℝ × ℝ => ((θ, p.1), p.2)) := by fun_prop
    exact hGt_cont.comp hm.continuousOn fun ⟨φ, s⟩ ⟨hφ, hs⟩ => ⟨⟨hθ, hφ⟩, hs⟩
  have hGφt_cont : ContinuousOn (Function.uncurry fun θ s =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, G s θ φ t)
      (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 1) := by
    have hG' : ContinuousOn (Function.uncurry fun (p : ℝ × ℝ) (φ : ℝ) =>
        ∫ t in (0 : ℝ)..1, G p.2 p.1 φ t) ((Set.Icc 0 Real.pi ×ˢ Set.Icc 0 1) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ => ((q.1.1, q.2), q.1.2)) := by fun_prop
      exact hGt_cont.comp hm.continuousOn fun ⟨⟨θ, s⟩, φ⟩ ⟨⟨hθ, hs⟩, hφ⟩ => ⟨⟨hθ, hφ⟩, hs⟩
    exact continuousOn_intervalIntegral (isCompact_Icc.prod isCompact_Icc) h2pi hG'
  calc (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1,
          ∫ s in (0 : ℝ)..1, G s θ φ t)
      = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1,
          ∫ t in (0 : ℝ)..1, G s θ φ t := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le hpi] at hθ
        refine intervalIntegral.integral_congr fun φ hφ => ?_
        rw [Set.uIcc_of_le h2pi] at hφ
        exact hswap1 θ hθ φ hφ
    _ = ∫ θ in (0 : ℝ)..Real.pi, ∫ s in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ t in (0 : ℝ)..1, G s θ φ t := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le hpi] at hθ
        exact hswap2 θ hθ
    _ = ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ t in (0 : ℝ)..1, G s θ φ t :=
        intervalIntegral_swap_continuous hpi zero_le_one hGφt_cont

lemma triple_integral_add {f g : ℝ → ℝ → ℝ → ℂ}
    (hf : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2)
      ((Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)) ×ˢ Set.Icc 0 1))
    (hg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2)
      ((Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)) ×ˢ Set.Icc 0 1)) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, (f θ φ t + g θ φ t)) =
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, f θ φ t) +
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, g θ φ t) := by
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hf_t : ContinuousOn (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, f p.1 p.2 t)
      (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    continuousOn_intervalIntegral (isCompact_Icc.prod isCompact_Icc) zero_le_one hf
  have hg_t : ContinuousOn (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, g p.1 p.2 t)
      (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    continuousOn_intervalIntegral (isCompact_Icc.prod isCompact_Icc) zero_le_one hg
  have hf_φt : ContinuousOn (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, f θ φ t)
      (Set.Icc 0 Real.pi) :=
    continuousOn_intervalIntegral isCompact_Icc h2pi hf_t
  have hg_φt : ContinuousOn (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, g θ φ t)
      (Set.Icc 0 Real.pi) :=
    continuousOn_intervalIntegral isCompact_Icc h2pi hg_t
  have hstep1 : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∫ t in (0 : ℝ)..1, (f θ φ t + g θ φ t)) =
      (∫ t in (0 : ℝ)..1, f θ φ t) + ∫ t in (0 : ℝ)..1, g θ φ t := fun θ hθ φ hφ => by
    have hslice : ContinuousOn (fun t : ℝ => ((θ, φ), t)) (Set.Icc 0 1) := by fun_prop
    apply intervalIntegral.integral_add
    · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
      exact hf.comp hslice fun t ht => ⟨⟨hθ, hφ⟩, ht⟩
    · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
      exact hg.comp hslice fun t ht => ⟨⟨hθ, hφ⟩, ht⟩
  have hstep2 : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, (f θ φ t + g θ φ t)) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, f θ φ t) +
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, g θ φ t) := fun θ hθ => by
    rw [intervalIntegral.integral_congr (fun φ hφ => hstep1 θ hθ φ (by rwa [Set.uIcc_of_le h2pi] at hφ))]
    have hslice : ContinuousOn (fun φ : ℝ => (θ, φ)) (Set.Icc 0 (2 * Real.pi)) := by fun_prop
    apply intervalIntegral.integral_add
    · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le h2pi]
      exact hf_t.comp hslice fun φ hφ => ⟨hθ, hφ⟩
    · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le h2pi]
      exact hg_t.comp hslice fun φ hφ => ⟨hθ, hφ⟩
  rw [intervalIntegral.integral_congr (fun θ hθ => hstep2 θ (by rwa [Set.uIcc_of_le hpi] at hθ))]
  apply intervalIntegral.integral_add
  · apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hpi]
  · apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hpi]

lemma cartanIntegral_eq_of_linear_homotopy {Q1 Q2 : (Fin 3 → ℝ) × ℝ → M2}
    (hQ1 : ContDiff ℝ ⊤ Q1) (hQ2 : ContDiff ℝ ⊤ Q2)
    (hdiag0 : ∀ p, IsDiag (Q1 (p, 0)) ∧ IsDiag (Q2 (p, 0)))
    (hdiag1 : ∀ p, IsDiag (Q1 (p, 1)) ∧ IsDiag (Q2 (p, 1)))
    (hdet : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (((1 - s : ℝ) • Q1 (sphereParam θ φ, t) + s • Q2 (sphereParam θ φ, t)).det) ≠ 0) :
    cartanIntegral Q1 = cartanIntegral Q2 := by
  let H : R4F → M2 := fun x =>
    (1 - x 0) • Q1 (sphereParam (x 1) (x 2), x 3) + x 0 • Q2 (sphereParam (x 1) (x 2), x 3)
  have hH_smooth : ContDiff ℝ ⊤ H := by
    have h1 := contDiff_liftQ hQ1
    have h2 := contDiff_liftQ hQ2
    exact ((contDiff_const.sub (contDiff_apply ℝ ℝ 0)).smul h1).add
      ((contDiff_apply ℝ ℝ 0).smul h2)
  have hH_c2 : ∀ x, ContDiffAt ℝ 2 H x := fun x => (hH_smooth.of_le (by simp)).contDiffAt
  let box : Set R4F :=
    { x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 Real.pi ∧
          x 2 ∈ Set.Icc 0 (2 * Real.pi) ∧ x 3 ∈ Set.Icc 0 1 }
  have hdet_box : ∀ x ∈ box, (H x).det ≠ 0 := fun x hx => hdet (x 0) hx.1 (x 1) (x 2) (x 3) hx.2.2.2
  let ω : R4F → ℂ := fun y =>
    Matrix.trace (mcForm H 1 y * (mcForm H 2 y * mcForm H 3 y - mcForm H 3 y * mcForm H 2 y))
  let B1 : R4F → ℂ := fun y =>
    Matrix.trace (mcForm H 0 y * (mcForm H 2 y * mcForm H 3 y - mcForm H 3 y * mcForm H 2 y))
  let B2 : R4F → ℂ := fun y =>
    Matrix.trace (mcForm H 0 y * (mcForm H 3 y * mcForm H 1 y - mcForm H 1 y * mcForm H 3 y))
  let B3 : R4F → ℂ := fun y =>
    Matrix.trace (mcForm H 0 y * (mcForm H 1 y * mcForm H 2 y - mcForm H 2 y * mcForm H 1 y))
  -- Smoothness on box
  have hC1_form : ∀ a b c : Fin 4, ∀ x ∈ box,
      ContDiffAt ℝ 1 (fun y => Matrix.trace (mcForm H a y * (mcForm H b y * mcForm H c y - mcForm H c y * mcForm H b y))) x := by
    intro a b c x hx
    have ha := contDiffAt_mcForm a (hH_c2 x) (hdet_box x hx)
    have hb := contDiffAt_mcForm b (hH_c2 x) (hdet_box x hx)
    have hc := contDiffAt_mcForm c (hH_c2 x) (hdet_box x hx)
    exact traceCLM.contDiff.contDiffAt.comp x (ha.mul ((hb.mul hc).sub (hc.mul hb)))
  have hCont_partD : ∀ k a b c : Fin 4,
      ContinuousOn (partD k (fun y => Matrix.trace (mcForm H a y * (mcForm H b y * mcForm H c y - mcForm H c y * mcForm H b y)))) box := by
    intro k a b c x hx
    exact (contDiffAt_partD (n := 0) k (hC1_form a b c x hx)).continuousAt.continuousWithinAt
  have hω_0 : ∀ θ φ t, θ ∈ Set.Icc 0 Real.pi → φ ∈ Set.Icc 0 (2 * Real.pi) → t ∈ Set.Icc 0 1 →
      ω ![0, θ, φ, t] = cartanIntegrand Q1 θ φ t := by
    intro θ φ t hθ hφ ht
    have hH_eq : H ![0, θ, φ, t] = liftQ Q1 ![0, θ, φ, t] := by simp [H, liftQ]
    have hmc : ∀ i : Fin 4, i ≠ 0 → mcForm H i ![0, θ, φ, t] = mcForm (liftQ Q1) i ![0, θ, φ, t] := by
      intro i hi
      unfold mcForm
      rw [hH_eq]
      congr 1
      apply partD_eq_of_eq_on_slice i
        ((hH_smooth.differentiable (by simp)).differentiableAt)
        (((contDiff_liftQ hQ1).differentiable (by simp)).differentiableAt)
      intro u
      have hu0 : Function.update (![0, θ, φ, t] : R4F) i u 0 = 0 := by
        rw [Function.update_of_ne (Ne.symm hi)]; rfl
      simp [H, liftQ, hu0]
    simp only [ω, cartanIntegrand, hmc 1 (by decide), hmc 2 (by decide), hmc 3 (by decide)]
  have hω_1 : ∀ θ φ t, θ ∈ Set.Icc 0 Real.pi → φ ∈ Set.Icc 0 (2 * Real.pi) → t ∈ Set.Icc 0 1 →
      ω ![1, θ, φ, t] = cartanIntegrand Q2 θ φ t := by
    intro θ φ t hθ hφ ht
    have hH_eq : H ![1, θ, φ, t] = liftQ Q2 ![0, θ, φ, t] := by simp [H, liftQ]
    have hmc : ∀ i : Fin 4, i ≠ 0 → mcForm H i ![1, θ, φ, t] = mcForm (liftQ Q2) i ![0, θ, φ, t] := by
      intro i hi
      unfold mcForm
      rw [hH_eq]
      congr 1
      have h1 := hasDerivAt_update_of_differentiableAt i ((hH_smooth.differentiable (by simp)).differentiableAt (x := ![1, θ, φ, t]))
      have h2 := hasDerivAt_update_of_differentiableAt i (((contDiff_liftQ hQ2).differentiable (by simp)).differentiableAt (x := ![0, θ, φ, t]))
      have hxi : (![1, θ, φ, t] : R4F) i = (![0, θ, φ, t] : R4F) i := by
        fin_cases i
        · exact absurd rfl hi
        · rfl
        · rfl
        · rfl
      have hfn : (fun u => H (Function.update ![1, θ, φ, t] i u)) =
          (fun u => liftQ Q2 (Function.update ![0, θ, φ, t] i u)) := by
        funext u
        fin_cases i
        · exact absurd rfl hi
        · simp [H, liftQ, Function.update]
        · simp [H, liftQ, Function.update]
        · simp [H, liftQ, Function.update]
      rw [hfn, hxi] at h1
      exact h1.unique h2
    simp only [ω, cartanIntegrand, hmc 1 (by decide), hmc 2 (by decide), hmc 3 (by decide)]
  -- Boundary vanishing of B1, B2, B3
  have hB1_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, B1 ![s, 0, φ, t] = 0 ∧ B1 ![s, Real.pi, φ, t] = 0 := by
    intro s hs φ hφ t ht
    constructor
    · have hmc2 : mcForm H 2 ![s, 0, φ, t] = 0 := by
        unfold mcForm
        have hd0 : partD 2 H ![s, 0, φ, t] = 0 := by
          apply partD_eq_zero_of_const_slice 2 ((hH_smooth.differentiable (by simp)).differentiableAt)
          intro u; simp [H, Function.update, sphereParam_zero]
        rw [hd0, Matrix.mul_zero]
      simp [B1, hmc2]
    · have hmc2 : mcForm H 2 ![s, Real.pi, φ, t] = 0 := by
        unfold mcForm
        have hd0 : partD 2 H ![s, Real.pi, φ, t] = 0 := by
          apply partD_eq_zero_of_const_slice 2 ((hH_smooth.differentiable (by simp)).differentiableAt)
          intro u; simp [H, Function.update, sphereParam_pi]
        rw [hd0, Matrix.mul_zero]
      simp [B1, hmc2]
  have hB2_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, B2 ![s, θ, 2 * Real.pi, t] = B2 ![s, θ, 0, t] := by
    intro s hs θ hθ t ht
    let shift : R4F → R4F := fun y => y + Pi.single 2 (2 * Real.pi)
    have hH_shift : ∀ y, H (shift y) = H y := fun y => by
      simp [H, shift, Pi.add_apply, sphereParam_periodic]
    have hpart_shift : ∀ (i : Fin 4) (y : R4F), partD i H (shift y) = partD i H y := by
      intro i y
      have h1 := ((hH_smooth.differentiable (by simp)).differentiableAt (x := shift y)).hasFDerivAt
      have h2 : HasFDerivAt shift (ContinuousLinearMap.id ℝ R4F) y := by
        simpa [shift] using (hasFDerivAt_id (𝕜 := ℝ) y).add_const (Pi.single (2 : Fin 4) (2 * Real.pi))
      have hcomp := h1.comp y h2
      have hfeq : fderiv ℝ H (shift y) = fderiv ℝ H y := by
        have := hcomp.fderiv
        simp only [ContinuousLinearMap.comp_id] at this
        have hfn : H ∘ shift = H := funext hH_shift
        rw [hfn] at this
        exact this.symm
      simp [partD, hfeq]
    have hmc_shift : ∀ i : Fin 4, mcForm H i ![s, θ, 2 * Real.pi, t] = mcForm H i ![s, θ, 0, t] := by
      intro i
      have hx : (![s, θ, 2 * Real.pi, t] : R4F) = shift ![s, θ, 0, t] := by
        ext j; fin_cases j <;> simp [shift]
      rw [hx]
      unfold mcForm
      rw [hH_shift, hpart_shift]
    simp only [B2, hmc_shift 0, hmc_shift 1, hmc_shift 3]
  have hB3_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), B3 ![s, θ, φ, 0] = 0 ∧ B3 ![s, θ, φ, 1] = 0 := by
    intro s hs θ hθ φ hφ
    have hdiagH : ∀ (t0 : ℝ), (∀ p, IsDiag (Q1 (p, t0)) ∧ IsDiag (Q2 (p, t0))) →
        ∀ a b : ℝ, IsDiag (H ![s, a, b, t0]) := fun t0 hdt a b => by
      have ⟨d1, d2⟩ := hdt (sphereParam a b)
      simp only [H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      constructor
      · simp [d1.1, d2.1]
      · simp [d1.2, d2.2]
    have hvanish : ∀ (t0 : ℝ), (∀ p, IsDiag (Q1 (p, t0)) ∧ IsDiag (Q2 (p, t0))) →
        B3 ![s, θ, φ, t0] = 0 := fun t0 hdt => by
      have hdH : IsDiag (H ![s, θ, φ, t0]) := hdiagH t0 hdt θ φ
      have hd1 : IsDiag (partD 1 H ![s, θ, φ, t0]) :=
        isDiag_partD 1 ((hH_smooth.differentiable (by simp)).differentiableAt) fun u => by
          have : Function.update (![s, θ, φ, t0] : R4F) 1 u = ![s, u, φ, t0] := by
            ext j; fin_cases j <;> simp [Function.update]
          rw [this]; exact hdiagH t0 hdt u φ
      have hd2 : IsDiag (partD 2 H ![s, θ, φ, t0]) :=
        isDiag_partD 2 ((hH_smooth.differentiable (by simp)).differentiableAt) fun u => by
          have : Function.update (![s, θ, φ, t0] : R4F) 2 u = ![s, θ, u, t0] := by
            ext j; fin_cases j <;> simp [Function.update]
          rw [this]; exact hdiagH t0 hdt θ u
      have hm1 : IsDiag (mcForm H 1 ![s, θ, φ, t0]) := isDiag_mul_local (isDiag_inv_local hdH) hd1
      have hm2 : IsDiag (mcForm H 2 ![s, θ, φ, t0]) := isDiag_mul_local (isDiag_inv_local hdH) hd2
      simp [B3, isDiag_mul_comm hm1 hm2]
    exact ⟨hvanish 0 hdiag0, hvanish 1 hdiag1⟩
  -- Now prove cartanIntegral Q2 - cartanIntegral Q1 = 0 by FTC + Fubini!
  let F1 : ℝ → ℝ → ℝ → ℝ → ℂ := fun s θ φ t => partD 1 B1 ![s, θ, φ, t]
  let F2 : ℝ → ℝ → ℝ → ℝ → ℂ := fun s θ φ t => partD 2 B2 ![s, θ, φ, t]
  let F3 : ℝ → ℝ → ℝ → ℝ → ℂ := fun s θ φ t => partD 3 B3 ![s, θ, φ, t]
  have hpi_nonneg : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hbox_mem : ∀ s θ φ t, s ∈ Set.Icc (0 : ℝ) 1 → θ ∈ Set.Icc (0 : ℝ) Real.pi →
      φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → t ∈ Set.Icc (0 : ℝ) 1 → (![s, θ, φ, t] : R4F) ∈ box := by
    intro s θ φ t hs hθ hφ ht
    exact ⟨hs, hθ, hφ, ht⟩
  have hvec_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (![p.1.1, p.1.2, p.2.1, p.2.2] : R4F)) := by
    refine continuous_pi fun j => ?_; fin_cases j <;> fun_prop
  -- Continuity of F1, F2, F3 on the 4D box
  have hCont_F : ∀ (G : R4F → ℂ), ContinuousOn G box →
      ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => G ![p.1.1, p.1.2, p.2.1, p.2.2])
        ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) Real.pi) ×ˢ
         (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1)) := by
    intro G hG
    refine hG.comp hvec_cont.continuousOn ?_
    intro ⟨⟨s, θ⟩, ⟨φ, t⟩⟩ ⟨⟨hs, hθ⟩, ⟨hφ, ht⟩⟩
    exact hbox_mem s θ φ t hs hθ hφ ht
  have hF1_cont := hCont_F (partD 1 B1) (hCont_partD 1 0 2 3)
  have hF2_cont := hCont_F (partD 2 B2) (hCont_partD 2 0 3 1)
  have hF3_cont := hCont_F (partD 3 B3) (hCont_partD 3 0 1 2)
  have hF0_cont := hCont_F (partD 0 ω) (hCont_partD 0 1 2 3)
  -- Helper: any ContinuousOn on the 4D box has continuous partial integrals!
  have hInt_F3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∫ t in (0 : ℝ)..1, F3 s θ φ t = 0 := by
    intro s hs θ hθ φ hφ
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u => B3 ![s, θ, φ, u]) (F3 s θ φ t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hdiff := (hC1_form 0 1 2 ![s, θ, φ, t] (hbox_mem s θ φ t hs hθ hφ ht)).differentiableAt one_ne_zero
      have h := hasDerivAt_update_of_differentiableAt 3 hdiff
      have hfn : (fun u => B3 (Function.update ![s, θ, φ, t] 3 u)) = fun u => B3 ![s, θ, φ, u] := by
        funext u; congr 1; ext j; fin_cases j <;> simp [Function.update]
      rw [hfn] at h
      exact h
    have hint : IntervalIntegrable (fun t => F3 s θ φ t) MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      have hslice : ContinuousOn (fun t : ℝ => ((s, θ), (φ, t))) (Set.Icc 0 1) := by fun_prop
      exact hF3_cont.comp hslice fun t ht => ⟨⟨hs, hθ⟩, ⟨hφ, ht⟩⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      (hB3_zero s hs θ hθ φ hφ).1, (hB3_zero s hs θ hθ φ hφ).2, sub_self]
  have hInt_F2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F2 s θ φ t = 0 := by
    intro s hs θ hθ t ht
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun u => B2 ![s, θ, u, t]) (F2 s θ φ t) φ := by
      intro φ hφ
      rw [Set.uIcc_of_le h2pi_nonneg] at hφ
      have hdiff := (hC1_form 0 3 1 ![s, θ, φ, t] (hbox_mem s θ φ t hs hθ hφ ht)).differentiableAt one_ne_zero
      have h := hasDerivAt_update_of_differentiableAt 2 hdiff
      have hfn : (fun u => B2 (Function.update ![s, θ, φ, t] 2 u)) = fun u => B2 ![s, θ, u, t] := by
        funext u; congr 1; ext j; fin_cases j <;> simp [Function.update]
      rw [hfn] at h
      exact h
    have hint : IntervalIntegrable (fun φ => F2 s θ φ t) MeasureTheory.volume 0 (2 * Real.pi) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le h2pi_nonneg]
      have hslice : ContinuousOn (fun φ : ℝ => ((s, θ), (φ, t))) (Set.Icc 0 (2 * Real.pi)) := by fun_prop
      exact hF2_cont.comp hslice fun φ hφ => ⟨⟨hs, hθ⟩, ⟨hφ, ht⟩⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      hB2_per s hs θ hθ t ht, sub_self]
  have hInt_F1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ θ in (0 : ℝ)..Real.pi, F1 s θ φ t = 0 := by
    intro s hs φ hφ t ht
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun u => B1 ![s, u, φ, t]) (F1 s θ φ t) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le hpi_nonneg] at hθ
      have hdiff := (hC1_form 0 2 3 ![s, θ, φ, t] (hbox_mem s θ φ t hs hθ hφ ht)).differentiableAt one_ne_zero
      have h := hasDerivAt_update_of_differentiableAt 1 hdiff
      have hfn : (fun u => B1 (Function.update ![s, θ, φ, t] 1 u)) = fun u => B1 ![s, u, φ, t] := by
        funext u; congr 1; ext j; fin_cases j <;> simp [Function.update]
      rw [hfn] at h
      exact h
    have hint : IntervalIntegrable (fun θ => F1 s θ φ t) MeasureTheory.volume 0 Real.pi := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hpi_nonneg]
      have hslice : ContinuousOn (fun θ : ℝ => ((s, θ), (φ, t))) (Set.Icc 0 Real.pi) := by fun_prop
      exact hF1_cont.comp hslice fun θ hθ => ⟨⟨hs, hθ⟩, ⟨hφ, ht⟩⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      (hB1_zero s hs φ hφ t ht).1, (hB1_zero s hs φ hφ t ht).2, sub_self]
  -- Pointwise FTC in s + Cartan divergence identity!
  have hdiff_pt : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
      cartanIntegrand Q2 θ φ t - cartanIntegrand Q1 θ φ t =
      (∫ s in (0 : ℝ)..1, F1 s θ φ t) + (∫ s in (0 : ℝ)..1, F2 s θ φ t) +
      (∫ s in (0 : ℝ)..1, F3 s θ φ t) := by
    intro θ hθ φ hφ t ht
    rw [← hω_1 θ φ t hθ hφ ht, ← hω_0 θ φ t hθ hφ ht]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u => ω ![u, θ, φ, t]) (partD 0 ω ![s, θ, φ, t]) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hdiff := (hC1_form 1 2 3 ![s, θ, φ, t] (hbox_mem s θ φ t hs hθ hφ ht)).differentiableAt one_ne_zero
      have h := hasDerivAt_update_of_differentiableAt 0 hdiff
      have hfn : (fun u => ω (Function.update ![s, θ, φ, t] 0 u)) = fun u => ω ![u, θ, φ, t] := by
        funext u; congr 1; ext j; fin_cases j <;> simp [Function.update]
      rw [hfn] at h
      exact h
    have hint0 : IntervalIntegrable (fun s => partD 0 ω ![s, θ, φ, t]) MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      have hslice : ContinuousOn (fun s : ℝ => ((s, θ), (φ, t))) (Set.Icc 0 1) := by fun_prop
      exact hF0_cont.comp hslice fun s hs => ⟨⟨hs, hθ⟩, ⟨hφ, ht⟩⟩
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint0]
    have hintF : ∀ (G : R4F → ℂ), ContinuousOn G box →
        IntervalIntegrable (fun s => G ![s, θ, φ, t]) MeasureTheory.volume 0 1 := by
      intro G hG
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      have hslice : ContinuousOn (fun s : ℝ => ((s, θ), (φ, t))) (Set.Icc 0 1) := by fun_prop
      exact (hCont_F G hG).comp hslice fun s hs => ⟨⟨hs, hθ⟩, ⟨hφ, ht⟩⟩
    have hi1 := hintF (partD 1 B1) (hCont_partD 1 0 2 3)
    have hi2 := hintF (partD 2 B2) (hCont_partD 2 0 3 1)
    have hi3 := hintF (partD 3 B3) (hCont_partD 3 0 1 2)
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add (hi1.add hi2) hi3]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact cartan_div_identity (hH_c2 ![s, θ, φ, t]) (hdet_box ![s, θ, φ, t] (hbox_mem s θ φ t hs hθ hφ ht))
  let I01 : Set ℝ := Set.Icc 0 1
  let Ipi : Set ℝ := Set.Icc 0 Real.pi
  let I2pi : Set ℝ := Set.Icc 0 (2 * Real.pi)
  have hCont4_G : ∀ (G : R4F → ℂ), ContinuousOn G box →
      ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ => G ![p.2, p.1.1.1, p.1.1.2, p.1.2])
        (((Ipi ×ˢ I2pi) ×ˢ I01) ×ˢ I01) := by
    intro G hG
    have hm : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => ((p.2, p.1.1.1), (p.1.1.2, p.1.2))) := by fun_prop
    exact (hCont_F G hG).comp hm.continuousOn fun ⟨⟨⟨θ, φ⟩, t⟩, s⟩ ⟨⟨⟨hθ, hφ⟩, ht⟩, hs⟩ =>
      ⟨⟨hs, hθ⟩, ⟨hφ, ht⟩⟩
  have hZero3 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1,
      ∫ s in (0 : ℝ)..1, F3 s θ φ t) = 0 := by
    rw [triple_integral_swap_s (hCont4_G (partD 3 B3) (hCont_partD 3 0 1 2))]
    have hzero : ∀ s ∈ I01, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ t in (0 : ℝ)..1, F3 s θ φ t = 0 := fun s hs => by
      have h1 : ∀ θ ∈ Ipi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, F3 s θ φ t = 0 := fun θ hθ => by
        calc ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, F3 s θ φ t
            = ∫ φ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ) := by
              refine intervalIntegral.integral_congr fun φ hφ => ?_
              rw [Set.uIcc_of_le h2pi_nonneg] at hφ
              exact hInt_F3 s hs θ hθ φ hφ
          _ = 0 := by simp
      calc ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, F3 s θ φ t
          = ∫ θ in (0 : ℝ)..Real.pi, (0 : ℂ) := by
            refine intervalIntegral.integral_congr fun θ hθ => ?_
            rw [Set.uIcc_of_le hpi_nonneg] at hθ
            exact h1 θ hθ
        _ = 0 := by simp
    calc ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ t in (0 : ℝ)..1, F3 s θ φ t
        = ∫ s in (0 : ℝ)..1, (0 : ℂ) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          exact hzero s hs
      _ = 0 := by simp
  have hZero2 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1,
      ∫ s in (0 : ℝ)..1, F2 s θ φ t) = 0 := by
    rw [triple_integral_swap_s (hCont4_G (partD 2 B2) (hCont_partD 2 0 3 1))]
    have hzero : ∀ s ∈ I01, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ t in (0 : ℝ)..1, F2 s θ φ t = 0 := fun s hs => by
      have h1 : ∀ θ ∈ Ipi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, F2 s θ φ t = 0 := fun θ hθ => by
        rw [intervalIntegral_swap_continuous h2pi_nonneg zero_le_one (by
          have hm : Continuous (fun p : ℝ × ℝ => ((s, θ), (p.1, p.2))) := by fun_prop
          exact hF2_cont.comp hm.continuousOn fun ⟨φ, t⟩ ⟨hφ, ht⟩ => ⟨⟨hs, hθ⟩, ⟨hφ, ht⟩⟩)]
        calc ∫ t in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F2 s θ φ t
            = ∫ t in (0 : ℝ)..1, (0 : ℂ) := by
              refine intervalIntegral.integral_congr fun t ht => ?_
              rw [Set.uIcc_of_le zero_le_one] at ht
              exact hInt_F2 s hs θ hθ t ht
          _ = 0 := by simp
      calc ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, F2 s θ φ t
          = ∫ θ in (0 : ℝ)..Real.pi, (0 : ℂ) := by
            refine intervalIntegral.integral_congr fun θ hθ => ?_
            rw [Set.uIcc_of_le hpi_nonneg] at hθ
            exact h1 θ hθ
        _ = 0 := by simp
    calc ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ t in (0 : ℝ)..1, F2 s θ φ t
        = ∫ s in (0 : ℝ)..1, (0 : ℂ) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          exact hzero s hs
      _ = 0 := by simp
  have hZero1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1,
      ∫ s in (0 : ℝ)..1, F1 s θ φ t) = 0 := by
    rw [triple_integral_swap_s (hCont4_G (partD 1 B1) (hCont_partD 1 0 2 3))]
    have hzero : ∀ s ∈ I01, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ t in (0 : ℝ)..1, F1 s θ φ t = 0 := fun s hs => by
      have hF1_t : ContinuousOn (Function.uncurry fun θ φ => ∫ t in (0 : ℝ)..1, F1 s θ φ t)
          (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)) := by
        have hG' : ContinuousOn (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) => F1 s p.1 p.2 t)
            ((Ipi ×ˢ I2pi) ×ˢ I01) := by
          have hm : Continuous (fun q : (ℝ × ℝ) × ℝ => ((s, q.1.1), (q.1.2, q.2))) := by fun_prop
          exact hF1_cont.comp hm.continuousOn fun ⟨⟨θ, φ⟩, t⟩ ⟨⟨hθ, hφ⟩, ht⟩ => ⟨⟨hs, hθ⟩, ⟨hφ, ht⟩⟩
        exact continuousOn_intervalIntegral (isCompact_Icc.prod isCompact_Icc) zero_le_one hG'
      rw [intervalIntegral_swap_continuous hpi_nonneg h2pi_nonneg hF1_t]
      calc ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..1, F1 s θ φ t
          = ∫ φ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ) := by
            refine intervalIntegral.integral_congr fun φ hφ => ?_
            rw [Set.uIcc_of_le h2pi_nonneg] at hφ
            rw [intervalIntegral_swap_continuous hpi_nonneg zero_le_one (by
              have hm : Continuous (fun p : ℝ × ℝ => ((s, p.1), (φ, p.2))) := by fun_prop
              exact hF1_cont.comp hm.continuousOn fun ⟨θ, t⟩ ⟨hθ, ht⟩ => ⟨⟨hs, hθ⟩, ⟨hφ, ht⟩⟩)]
            calc ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..Real.pi, F1 s θ φ t
                = ∫ t in (0 : ℝ)..1, (0 : ℂ) := by
                  refine intervalIntegral.integral_congr fun t ht => ?_
                  rw [Set.uIcc_of_le zero_le_one] at ht
                  exact hInt_F1 s hs φ hφ t ht
              _ = 0 := by simp
        _ = 0 := by simp
    calc ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ t in (0 : ℝ)..1, F1 s θ φ t
        = ∫ s in (0 : ℝ)..1, (0 : ℂ) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          exact hzero s hs
      _ = 0 := by simp
  have hCont_intS : ∀ (G : R4F → ℂ), ContinuousOn G box →
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ∫ s in (0 : ℝ)..1, G ![s, p.1.1, p.1.2, p.2])
        ((Ipi ×ˢ I2pi) ×ˢ I01) := fun G hG =>
    continuousOn_intervalIntegral ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) zero_le_one
      (hCont4_G G hG)
  have hCont_ω : ∀ (s0 : ℝ), s0 ∈ I01 →
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ω ![s0, p.1.1, p.1.2, p.2]) ((Ipi ×ˢ I2pi) ×ˢ I01) := by
    intro s0 hs0
    have hω_cont : ContinuousOn ω box := fun x hx =>
      (hC1_form 1 2 3 x hx).continuousAt.continuousWithinAt
    have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ => (![s0, p.1.1, p.1.2, p.2] : R4F)) := by
      refine continuous_pi fun j => ?_; fin_cases j <;> fun_prop
    exact hω_cont.comp hmap.continuousOn fun ⟨⟨θ, φ⟩, t⟩ ⟨⟨hθ, hφ⟩, ht⟩ =>
      hbox_mem s0 θ φ t hs0 hθ hφ ht
  have hCont_Q1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => cartanIntegrand Q1 p.1.1 p.1.2 p.2) ((Ipi ×ˢ I2pi) ×ˢ I01) := by
    refine (hCont_ω 0 ⟨le_rfl, zero_le_one⟩).congr fun ⟨⟨θ, φ⟩, t⟩ ⟨⟨hθ, hφ⟩, ht⟩ => ?_
    exact (hω_0 θ φ t hθ hφ ht).symm
  let S1 : ℝ → ℝ → ℝ → ℂ := fun θ φ t => ∫ s in (0 : ℝ)..1, F1 s θ φ t
  let S2 : ℝ → ℝ → ℝ → ℂ := fun θ φ t => ∫ s in (0 : ℝ)..1, F2 s θ φ t
  let S3 : ℝ → ℝ → ℝ → ℂ := fun θ φ t => ∫ s in (0 : ℝ)..1, F3 s θ φ t
  have hCont_S1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => S1 p.1.1 p.1.2 p.2) ((Ipi ×ˢ I2pi) ×ˢ I01) :=
    hCont_intS (partD 1 B1) (hCont_partD 1 0 2 3)
  have hCont_S2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => S2 p.1.1 p.1.2 p.2) ((Ipi ×ˢ I2pi) ×ˢ I01) :=
    hCont_intS (partD 2 B2) (hCont_partD 2 0 3 1)
  have hCont_S3 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => S3 p.1.1 p.1.2 p.2) ((Ipi ×ˢ I2pi) ×ˢ I01) :=
    hCont_intS (partD 3 B3) (hCont_partD 3 0 1 2)
  have hAdd1 := triple_integral_add (f := cartanIntegrand Q1) (g := S1) hCont_Q1 hCont_S1
  have hAdd2 := triple_integral_add (f := fun θ φ t => cartanIntegrand Q1 θ φ t + S1 θ φ t)
    (g := S2) (hCont_Q1.add hCont_S1) hCont_S2
  have hAdd3 := triple_integral_add
    (f := fun θ φ t => (cartanIntegrand Q1 θ φ t + S1 θ φ t) + S2 θ φ t)
    (g := S3) ((hCont_Q1.add hCont_S1).add hCont_S2) hCont_S3
  have heq : cartanIntegral Q2 =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1,
        (((cartanIntegrand Q1 θ φ t + S1 θ φ t) + S2 θ φ t) + S3 θ φ t) := by
    unfold cartanIntegral
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hpi_nonneg] at hθ
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [Set.uIcc_of_le h2pi_nonneg] at hφ
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hd := hdiff_pt θ hθ φ hφ t ht
    change cartanIntegrand Q2 θ φ t = ((cartanIntegrand Q1 θ φ t + S1 θ φ t) + S2 θ φ t) + S3 θ φ t
    linear_combination hd
  have hFinal : cartanIntegral Q2 = cartanIntegral Q1 := by
    rw [heq, hAdd3, hAdd2, hAdd1]
    change ((cartanIntegral Q1 +
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1,
        ∫ s in (0 : ℝ)..1, F1 s θ φ t)) +
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1,
        ∫ s in (0 : ℝ)..1, F2 s θ φ t)) +
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1,
        ∫ s in (0 : ℝ)..1, F3 s θ φ t) = cartanIntegral Q1
    rw [hZero1, hZero2, hZero3, add_zero, add_zero, add_zero]
  exact hFinal.symm

/-! ## Evaluation on Constant 1 and on the Hopf Bott Element -/

lemma cartanIntegral_const_one : cartanIntegral (fun _ => (1 : M2)) = 0 := by
  have h0 : ∀ θ φ t, cartanIntegrand (fun _ => (1 : M2)) θ φ t = 0 := by
    intro θ φ t
    have hd : ∀ i : Fin 4, partD i (liftQ (fun _ => (1 : M2))) ![0, θ, φ, t] = 0 := by
      intro i
      change fderiv ℝ (fun _ : R4F => (1 : M2)) ![0, θ, φ, t] (Pi.single i 1) = 0
      simp
    simp [cartanIntegrand, mcForm, hd]
  simp [cartanIntegral, h0]

noncomputable def hopfP (p : Fin 3 → ℝ) : M2 :=
  (1 / 2 : ℂ) • !![(1 + (p 2 : ℂ)), (p 0 : ℂ) - Complex.I * (p 1 : ℂ);
                   (p 0 : ℂ) + Complex.I * (p 1 : ℂ), (1 - (p 2 : ℂ))]

noncomputable def hopfQ (p : (Fin 3 → ℝ) × ℝ) : M2 :=
  (1 - hopfP p.1) + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) • hopfP p.1

lemma contDiff_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : E → ℂ} (ha : ContDiff ℝ ⊤ a) (hb : ContDiff ℝ ⊤ b)
    (hc : ContDiff ℝ ⊤ c) (hd : ContDiff ℝ ⊤ d) :
    ContDiff ℝ ⊤ (fun x : E => (!![a x, b x; c x, d x] : M2)) := by
  let e : (Fin 2 → Fin 2 → ℂ) →L[ℝ] M2 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f => Matrix.of f
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hpi : ContDiff ℝ ⊤ (fun x : E => fun i j : Fin 2 => (!![a x, b x; c x, d x] : M2) i j) := by
    rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
    fin_cases i <;> fin_cases j
    · simpa using ha
    · simpa using hb
    · simpa using hc
    · simpa using hd
  exact e.contDiff.comp hpi

lemma contDiff_hopfP : ContDiff ℝ ⊤ hopfP := by
  have h0 : ContDiff ℝ ⊤ (fun p : Fin 3 → ℝ => (p 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)
  have h1 : ContDiff ℝ ⊤ (fun p : Fin 3 → ℝ => (p 1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)
  have h2 : ContDiff ℝ ⊤ (fun p : Fin 3 → ℝ => (p 2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 2)
  have hm : ContDiff ℝ ⊤ (fun p : Fin 3 → ℝ =>
      (!![1 + (p 2 : ℂ), (p 0 : ℂ) - Complex.I * (p 1 : ℂ);
          (p 0 : ℂ) + Complex.I * (p 1 : ℂ), 1 - (p 2 : ℂ)] : M2)) :=
    contDiff_matrix_of_entries (contDiff_const.add h2)
      (h0.sub (contDiff_const.mul h1)) (h0.add (contDiff_const.mul h1)) (contDiff_const.sub h2)
  have hsm : hopfP =
      fun p => scalarMatCLM (1 / 2 : ℂ) * !![1 + (p 2 : ℂ), (p 0 : ℂ) - Complex.I * (p 1 : ℂ);
        (p 0 : ℂ) + Complex.I * (p 1 : ℂ), 1 - (p 2 : ℂ)] := by
    funext p; simp [hopfP, scalarMatCLM]
  rw [hsm]
  exact contDiff_const.mul hm

lemma contDiff_hopfQ : ContDiff ℝ ⊤ hopfQ := by
  have hP : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ => hopfP p.1) := contDiff_hopfP.comp contDiff_fst
  have hexp : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ))) :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  have hEq : hopfQ = fun p => (1 - hopfP p.1) +
      scalarMatCLM (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ))) * hopfP p.1 := by
    funext p; simp [hopfQ, scalarMatCLM]
  rw [hEq]
  exact (contDiff_const.sub hP).add ((scalarMatCLM.contDiff.comp hexp).mul hP)

lemma hopfQ_zero (p : Fin 3 → ℝ) : hopfQ (p, 0) = 1 := by
  simp [hopfQ]

lemma hopfQ_one (p : Fin 3 → ℝ) : hopfQ (p, 1) = 1 := by
  simp [hopfQ, Complex.exp_two_pi_mul_I]

lemma hopfP_sq {p : Fin 3 → ℝ} (hp : (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 = 1) :
    hopfP p * hopfP p = hopfP p := by
  have hpc : (p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (p 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hp
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hopfP, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (1 / 4 : ℂ) * hpc - (1 / 4 : ℂ) * (p 1 : ℂ) ^ 2 * hI2
  · ring
  · ring
  · linear_combination (1 / 4 : ℂ) * hpc - (1 / 4 : ℂ) * (p 1 : ℂ) ^ 2 * hI2

lemma hopfQ_inv_mul {p : Fin 3 → ℝ} (hp : (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 = 1) (t : ℝ) :
    ((1 - hopfP p) + Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) • hopfP p) *
      hopfQ (p, t) = 1 := by
  have hP2 := hopfP_sq hp
  have h1 : (1 - hopfP p) * (1 - hopfP p) = 1 - hopfP p := by
    simp [mul_sub, sub_mul, hP2]
  have h2 : (1 - hopfP p) * hopfP p = 0 := by simp [sub_mul, hP2]
  have h3 : hopfP p * (1 - hopfP p) = 0 := by simp [mul_sub, hP2]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [hopfQ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    h1, h2, h3, hP2, smul_zero, add_zero, zero_add, hexp, one_smul, sub_add_cancel]

lemma hopfQ_det_ne_zero {p : Fin 3 → ℝ} (hp : (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 = 1) (t : ℝ) :
    (hopfQ (p, t)).det ≠ 0 := by
  have h := congr_arg Matrix.det (hopfQ_inv_mul hp t)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact right_ne_zero_of_mul_eq_one h

lemma cartanIntegrand_hopfQ (θ φ t : ℝ) :
    cartanIntegrand hopfQ θ φ t =
      (2 * (Real.pi : ℂ)) * (1 - (Real.cos (2 * Real.pi * t) : ℂ)) * (Real.sin θ : ℂ) := by
  let M := liftQ hopfQ
  let x : R4F := ![0, θ, φ, t]
  have hMs : ContDiff ℝ ⊤ M := contDiff_liftQ contDiff_hopfQ
  have hMd : DifferentiableAt ℝ M x := (hMs.differentiable (by simp)).differentiableAt
  have hp : (sphereParam θ φ 0) ^ 2 + (sphereParam θ φ 1) ^ 2 + (sphereParam θ φ 2) ^ 2 = 1 :=
    sphereParam_norm_sq θ φ
  let epos : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
  let eneg : ℂ := Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)))
  let P : M2 := hopfP (sphereParam θ φ)
  have hP2 : P * P = P := hopfP_sq hp
  have hMinv : (M x)⁻¹ = (1 - P) + eneg • P := by
    have hmul : ((1 - P) + eneg • P) * M x = 1 := by
      simpa [M, liftQ, x, P, eneg] using hopfQ_inv_mul hp t
    exact Matrix.inv_eq_left_inv hmul
  have hpart_entry : ∀ (i : Fin 4) (A : M2),
      (∀ a b : Fin 2, HasDerivAt (fun u => M (Function.update x i u) a b) (A a b) (x i)) →
      partD i M x = A := by
    intro i A hA
    have h1 := hasDerivAt_update_of_differentiableAt i hMd
    ext a b
    have he := (entryCLM a b).hasFDerivAt.comp_hasDerivAt (x i) h1
    change HasDerivAt (fun u => M (Function.update x i u) a b) (partD i M x a b) (x i) at he
    exact he.unique (hA a b)
  have hd3 : partD 3 M x = (2 * (Real.pi : ℂ) * Complex.I * epos) • P := by
    apply hpart_entry 3
    intro a b
    have hfn : (fun u : ℝ => M (Function.update x 3 u) a b) =
        fun u : ℝ => (1 - P) a b + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) * P a b := by
      funext u
      simp [M, liftQ, x, P, hopfQ, Function.update]
    rw [hfn]
    have harg : HasDerivAt (fun u : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ))
        (2 * (Real.pi : ℂ) * Complex.I) t := by
      have hid : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using hid.const_mul (2 * (Real.pi : ℂ) * Complex.I)
    have hexp' : HasDerivAt (fun u : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)))
        (2 * (Real.pi : ℂ) * Complex.I * epos) t := by
      have hce := ((Complex.hasDerivAt_exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t harg
      change HasDerivAt (fun u : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)))
        ((2 * (Real.pi : ℂ) * Complex.I) • epos) t at hce
      rwa [smul_eq_mul] at hce
    have htot := (hasDerivAt_const t ((1 - P) a b)).add (hexp'.mul_const (P a b))
    rw [zero_add] at htot
    exact htot
  let dPθ : M2 := (1 / 2 : ℂ) •
    !![-(Real.sin θ : ℂ), (Real.cos θ * Real.cos φ : ℂ) - Complex.I * (Real.cos θ * Real.sin φ : ℂ);
       (Real.cos θ * Real.cos φ : ℂ) + Complex.I * (Real.cos θ * Real.sin φ : ℂ), (Real.sin θ : ℂ)]
  have hd1 : partD 1 M x = (epos - 1) • dPθ := by
    apply hpart_entry 1
    intro a b
    have hfn : (fun u => M (Function.update x 1 u) a b) =
        fun u => (1 : M2) a b + (epos - 1) * hopfP (sphereParam u φ) a b := by
      funext u
      simp [M, liftQ, x, hopfQ, Function.update, epos]; ring
    rw [hfn]
    have hsin : HasDerivAt (fun u : ℝ => (Real.sin u : ℂ)) (Real.cos θ : ℂ) θ :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)
    have hcos : HasDerivAt (fun u : ℝ => (Real.cos u : ℂ)) (-(Real.sin θ : ℂ)) θ := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)
      change HasDerivAt (fun u : ℝ => (Real.cos u : ℂ)) (Complex.ofRealCLM (-Real.sin θ)) θ at h
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_neg] using h
    have hP_deriv : HasDerivAt (fun u : ℝ => hopfP (sphereParam u φ) a b) (dPθ a b) θ := by
      fin_cases a <;> fin_cases b
      · have h := ((hasDerivAt_const θ (1 : ℂ)).add hcos).const_mul (1 / 2 : ℂ)
        simpa [hopfP, sphereParam, dPθ] using h
      · have h := ((hsin.mul_const (Real.cos φ : ℂ)).sub
          ((hsin.mul_const (Real.sin φ : ℂ)).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
        simpa [hopfP, sphereParam, dPθ] using h
      · have h := ((hsin.mul_const (Real.cos φ : ℂ)).add
          ((hsin.mul_const (Real.sin φ : ℂ)).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
        simpa [hopfP, sphereParam, dPθ] using h
      · have h := ((hasDerivAt_const θ (1 : ℂ)).sub hcos).const_mul (1 / 2 : ℂ)
        simpa [hopfP, sphereParam, dPθ] using h
    have hsum := (hasDerivAt_const θ ((1 : M2) a b)).add (hP_deriv.const_mul (epos - 1))
    rw [zero_add] at hsum
    exact hsum
  let dPφ : M2 := (1 / 2 : ℂ) •
    !![0, -(Real.sin θ * Real.sin φ : ℂ) - Complex.I * (Real.sin θ * Real.cos φ : ℂ);
       -(Real.sin θ * Real.sin φ : ℂ) + Complex.I * (Real.sin θ * Real.cos φ : ℂ), 0]
  have hd2 : partD 2 M x = (epos - 1) • dPφ := by
    apply hpart_entry 2
    intro a b
    have hfn : (fun u => M (Function.update x 2 u) a b) =
        fun u => (1 : M2) a b + (epos - 1) * hopfP (sphereParam θ u) a b := by
      funext u
      simp [M, liftQ, x, hopfQ, Function.update, epos]; ring
    rw [hfn]
    have hsin : HasDerivAt (fun u : ℝ => (Real.sin u : ℂ)) (Real.cos φ : ℂ) φ :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (Real.hasDerivAt_sin φ)
    have hcos : HasDerivAt (fun u : ℝ => (Real.cos u : ℂ)) (-(Real.sin φ : ℂ)) φ := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (Real.hasDerivAt_cos φ)
      change HasDerivAt (fun u : ℝ => (Real.cos u : ℂ)) (Complex.ofRealCLM (-Real.sin φ)) φ at h
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_neg] using h
    have hP_deriv : HasDerivAt (fun u : ℝ => hopfP (sphereParam θ u) a b) (dPφ a b) φ := by
      fin_cases a <;> fin_cases b
      · simpa [hopfP, sphereParam, dPφ] using hasDerivAt_const φ ((1 / 2 : ℂ) * (1 + (Real.cos θ : ℂ)))
      · have h1 := ((hcos.const_mul (Real.sin θ : ℂ)).sub
          ((hsin.const_mul (Real.sin θ : ℂ)).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
        simpa [hopfP, sphereParam, dPφ, mul_neg] using h1
      · have h1 := ((hcos.const_mul (Real.sin θ : ℂ)).add
          ((hsin.const_mul (Real.sin θ : ℂ)).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
        simpa [hopfP, sphereParam, dPφ, mul_neg] using h1
      · simpa [hopfP, sphereParam, dPφ] using hasDerivAt_const φ ((1 / 2 : ℂ) * (1 - (Real.cos θ : ℂ)))
    have hsum := (hasDerivAt_const φ ((1 : M2) a b)).add (hP_deriv.const_mul (epos - 1))
    rw [zero_add] at hsum
    exact hsum
  have hmc3 : mcForm M 3 x = (2 * (Real.pi : ℂ) * Complex.I) • P := by
    unfold mcForm
    rw [hMinv, hd3]
    have h1 : (1 - P) * P = 0 := by simp [sub_mul, hP2]
    have hexp : eneg * epos = 1 := by
      simp only [eneg, epos]; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simp only [mul_smul_comm, add_mul, smul_mul_assoc, h1, hP2, zero_add, smul_smul]
    congr 1; linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hexp
  have hmc1 : mcForm M 1 x = ((1 - P) + eneg • P) * ((epos - 1) • dPθ) := by
    unfold mcForm; rw [hMinv, hd1]
  have hmc2 : mcForm M 2 x = ((1 - P) + eneg • P) * ((epos - 1) • dPφ) := by
    unfold mcForm; rw [hMinv, hd2]
  have hcos_exp : epos + eneg = 2 * (Real.cos (2 * Real.pi * t) : ℂ) := by
    rw [Complex.ofReal_cos]
    simp only [epos, eneg, Complex.cos]
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, ← neg_mul]; ring
  have hexp_prod : epos * eneg = 1 := by
    simp only [epos, eneg]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsc_θ : Complex.sin (θ : ℂ) ^ 2 + Complex.cos (θ : ℂ) ^ 2 = 1 :=
    Complex.sin_sq_add_cos_sq (θ : ℂ)
  have hsc_φ : Complex.sin (φ : ℂ) ^ 2 + Complex.cos (φ : ℂ) ^ 2 = 1 :=
    Complex.sin_sq_add_cos_sq (φ : ℂ)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have htr : cartanIntegrand hopfQ θ φ t =
      Matrix.trace (mcForm M 1 x * (mcForm M 2 x * mcForm M 3 x - mcForm M 3 x * mcForm M 2 x)) := rfl
  rw [htr, hmc1, hmc2, hmc3]
  have hP_dPθ : P * dPθ + dPθ * P = dPθ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [P, dPθ, hopfP, sphereParam]
    · linear_combination (1 / 2 : ℂ) * Complex.sin θ * Complex.cos θ * hsc_φ -
        (1 / 2 : ℂ) * Complex.sin θ * Complex.cos θ * Complex.sin φ ^ 2 * hI2
    · ring
    · ring
    · linear_combination (1 / 2 : ℂ) * Complex.sin θ * Complex.cos θ * hsc_φ -
        (1 / 2 : ℂ) * Complex.sin θ * Complex.cos θ * Complex.sin φ ^ 2 * hI2
  have hP_dPφ : P * dPφ + dPφ * P = dPφ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [P, dPφ, hopfP, sphereParam]
    · linear_combination -(1 / 2 : ℂ) * Complex.sin θ ^ 2 * Complex.sin φ * Complex.cos φ * hI2
    · ring
    · ring
    · linear_combination -(1 / 2 : ℂ) * Complex.sin θ ^ 2 * Complex.sin φ * Complex.cos φ * hI2
  have hPdPθP : P * dPθ * P = 0 := by
    have h1 := congr_arg (fun Z => P * Z * P) hP_dPθ
    simp only [mul_add, add_mul] at h1
    rw [← Matrix.mul_assoc P P dPθ, hP2, Matrix.mul_assoc P (dPθ * P) P,
      Matrix.mul_assoc dPθ P P, hP2, ← Matrix.mul_assoc P dPθ P] at h1
    have h2 : P * dPθ * P + P * dPθ * P = P * dPθ * P + 0 := by rw [add_zero]; exact h1
    exact add_left_cancel h2
  have hPdPφP : P * dPφ * P = 0 := by
    have h1 := congr_arg (fun Z => P * Z * P) hP_dPφ
    simp only [mul_add, add_mul] at h1
    rw [← Matrix.mul_assoc P P dPφ, hP2, Matrix.mul_assoc P (dPφ * P) P,
      Matrix.mul_assoc dPφ P P, hP2, ← Matrix.mul_assoc P dPφ P] at h1
    have h2 : P * dPφ * P + P * dPφ * P = P * dPφ * P + 0 := by rw [add_zero]; exact h1
    exact add_left_cancel h2
  have hP_tr_comm : Matrix.trace (P * (dPθ * dPφ - dPφ * dPθ)) = (Complex.I / 2) * (Real.sin θ : ℂ) := by
    simp [P, dPθ, dPφ, hopfP, sphereParam, Matrix.trace, Fin.sum_univ_two]
    linear_combination
      (Complex.I / 2 * Complex.sin θ) * hsc_φ +
      (Complex.I / 2 * Complex.sin θ * (Complex.sin φ ^ 2 + Complex.cos φ ^ 2)) * hsc_θ
  have hA1_simp : ((1 - P) + eneg • P) * ((epos - 1) • dPθ) =
      (epos - 1) • ((1 - P) * dPθ) + (1 - eneg) • (P * dPθ) := by
    simp only [mul_smul_comm, add_mul, smul_mul_assoc, smul_add, smul_smul]
    congr 2; linear_combination hexp_prod
  have hA2_simp : ((1 - P) + eneg • P) * ((epos - 1) • dPφ) =
      (epos - 1) • ((1 - P) * dPφ) + (1 - eneg) • (P * dPφ) := by
    simp only [mul_smul_comm, add_mul, smul_mul_assoc, smul_add, smul_smul]
    congr 2; linear_combination hexp_prod
  rw [hA1_simp, hA2_simp]
  set A1 := (epos - 1) • ((1 - P) * dPθ) + (1 - eneg) • (P * dPθ)
  set A2 := (epos - 1) • ((1 - P) * dPφ) + (1 - eneg) • (P * dPφ)
  have hcyc_tr : Matrix.trace (A1 * (A2 * ((2 * (Real.pi : ℂ) * Complex.I) • P) -
      ((2 * (Real.pi : ℂ) * Complex.I) • P) * A2)) =
      (2 * (Real.pi : ℂ) * Complex.I) * Matrix.trace (P * (A1 * A2 - A2 * A1)) := by
    simp only [mul_sub, Matrix.trace_sub, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    rw [← Matrix.mul_assoc A1 A2 P, Matrix.trace_mul_comm (A1 * A2) P,
      Matrix.trace_mul_comm A1 (P * A2), Matrix.mul_assoc P A2 A1]
  rw [hcyc_tr]
  have hP1P : P * (1 - P) = 0 := by simp [mul_sub, hP2]
  have hPA1 : P * A1 = (1 - eneg) • (P * dPθ) := by
    simp only [A1, mul_add, mul_smul_comm, ← Matrix.mul_assoc, hP1P, hP2,
      Matrix.zero_mul, smul_zero, zero_add]
  have hPA2 : P * A2 = (1 - eneg) • (P * dPφ) := by
    simp only [A2, mul_add, mul_smul_comm, ← Matrix.mul_assoc, hP1P, hP2,
      Matrix.zero_mul, smul_zero, zero_add]
  have hP_A1A2 : P * (A1 * A2) = ((1 - eneg) * (epos - 1)) • (P * dPθ * dPφ) := by
    rw [← Matrix.mul_assoc, hPA1]
    simp only [A2, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hz1 : P * dPθ * ((1 - P) * dPφ) = P * dPθ * dPφ := by
      have : P * dPθ * (1 - P) = P * dPθ := by simp [mul_sub, hPdPθP]
      rw [← Matrix.mul_assoc (P * dPθ) (1 - P) dPφ, this]
    have hz2 : P * dPθ * (P * dPφ) = 0 := by
      rw [← Matrix.mul_assoc (P * dPθ) P dPφ, hPdPθP, Matrix.zero_mul]
    rw [hz1, hz2, smul_zero, add_zero, mul_comm]
  have hP_A2A1 : P * (A2 * A1) = ((1 - eneg) * (epos - 1)) • (P * dPφ * dPθ) := by
    rw [← Matrix.mul_assoc, hPA2]
    simp only [A1, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hz1 : P * dPφ * ((1 - P) * dPθ) = P * dPφ * dPθ := by
      have : P * dPφ * (1 - P) = P * dPφ := by simp [mul_sub, hPdPφP]
      rw [← Matrix.mul_assoc (P * dPφ) (1 - P) dPθ, this]
    have hz2 : P * dPφ * (P * dPθ) = 0 := by
      rw [← Matrix.mul_assoc (P * dPφ) P dPθ, hPdPφP, Matrix.zero_mul]
    rw [hz1, hz2, smul_zero, add_zero, mul_comm]
  have hP_comm : P * (A1 * A2 - A2 * A1) =
      ((1 - eneg) * (epos - 1)) • (P * (dPθ * dPφ - dPφ * dPθ)) := by
    rw [mul_sub, hP_A1A2, hP_A2A1, ← smul_sub]
    congr 1
    simp [mul_sub, Matrix.mul_assoc]
  rw [hP_comm, Matrix.trace_smul, smul_eq_mul, hP_tr_comm]
  have hfac : (1 - eneg) * (epos - 1) = 2 * ((Real.cos (2 * Real.pi * t) : ℂ) - 1) := by
    linear_combination hcos_exp - hexp_prod
  rw [hfac]
  linear_combination (2 * (Real.pi : ℂ) * ((Real.cos (2 * Real.pi * t) : ℂ) - 1) * (Real.sin θ : ℂ)) * hI2

lemma cartanIntegral_hopfQ : cartanIntegral hopfQ = 8 * (Real.pi : ℂ) ^ 2 := by
  unfold cartanIntegral
  simp_rw [cartanIntegrand_hopfQ]
  have ht_int_r : (∫ t in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * t))) = 1 := by
    let F : ℝ → ℝ := fun t => t - Real.sin (2 * Real.pi * t) / (2 * Real.pi)
    have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (1 - Real.cos (2 * Real.pi * t)) t := fun t _ => by
      have harg : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hsin := ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t harg).div_const (2 * Real.pi)
      have hsub := (hasDerivAt_id t).sub hsin
      have hsimp : Real.cos (2 * Real.pi * t) * (2 * Real.pi) / (2 * Real.pi) =
          Real.cos (2 * Real.pi * t) := mul_div_cancel_right₀ _ hpi_ne
      rw [hsimp] at hsub
      exact hsub
    have hint : IntervalIntegrable (fun t : ℝ => 1 - Real.cos (2 * Real.pi * t))
        MeasureTheory.volume 0 1 := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [F, Real.sin_two_pi]
  have ht_int : (∫ t in (0 : ℝ)..1, (1 - (Real.cos (2 * Real.pi * t) : ℂ))) = 1 := by
    have heq : (fun t : ℝ => (1 - (Real.cos (2 * Real.pi * t) : ℂ))) =
        fun t => ((1 - Real.cos (2 * Real.pi * t) : ℝ) : ℂ) := by funext t; push_cast; rfl
    rw [heq, intervalIntegral.integral_ofReal, ht_int_r, Complex.ofReal_one]
  have hθ_int_r : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ) = 2 := by
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun u : ℝ => -Real.cos u) (Real.sin θ) θ := fun θ _ => by
      have h := (Real.hasDerivAt_cos θ).neg
      rw [neg_neg] at h
      exact h
    have hint : IntervalIntegrable Real.sin MeasureTheory.volume 0 Real.pi :=
      Real.continuous_sin.intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.cos_pi]; norm_num
  have hθ_int : (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ : ℂ)) = 2 := by
    rw [intervalIntegral.integral_ofReal, hθ_int_r]; norm_cast
  have hinner : ∀ θ : ℝ,
      (∫ t in (0 : ℝ)..1, (2 * (Real.pi : ℂ)) * (1 - (Real.cos (2 * Real.pi * t) : ℂ)) * (Real.sin θ : ℂ)) =
      (2 * (Real.pi : ℂ)) * (Real.sin θ : ℂ) := fun θ => by
    have heq : (fun t : ℝ => (2 * (Real.pi : ℂ)) * (1 - (Real.cos (2 * Real.pi * t) : ℂ)) * (Real.sin θ : ℂ)) =
        fun t => ((2 * (Real.pi : ℂ)) * (Real.sin θ : ℂ)) * (1 - (Real.cos (2 * Real.pi * t) : ℂ)) := by
      funext t; ring
    rw [heq, intervalIntegral.integral_const_mul, ht_int, mul_one]
  simp_rw [hinner, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    intervalIntegral.integral_const_mul, hθ_int]
  push_cast
  ring


/-! ## Part 3C: Stone-Weierstrass Smoothing and Disconnectedness of C(S², DiagAlg)ˣ -/

abbrev K := S2 × I

noncomputable def s2ToFin3 (p : S2) : Fin 3 → ℝ := fun i => p.val i

lemma continuous_s2ToFin3 : Continuous s2ToFin3 := by
  refine continuous_pi fun i => ?_
  exact (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

noncomputable def sphereParamS2 (θ φ : ℝ) : S2 :=
  ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm (sphereParam θ φ), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm (sphereParam θ φ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      exact sphereParam_norm_sq θ φ
    nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (sphereParam θ φ))]⟩

lemma s2ToFin3_sphereParamS2 (θ φ : ℝ) : s2ToFin3 (sphereParamS2 θ φ) = sphereParam θ φ := by
  ext i; rfl

def SmoothAdmissible (Q : (Fin 3 → ℝ) × ℝ → M2) : Prop :=
  ContDiff ℝ ⊤ Q ∧ (∀ p : Fin 3 → ℝ, IsDiag (Q (p, 0))) ∧ (∀ p : Fin 3 → ℝ, IsDiag (Q (p, 1)))

noncomputable def toCS2A (Q : (Fin 3 → ℝ) × ℝ → M2) (hQ : SmoothAdmissible Q) : C(S2, DiagAlg) :=
  let inner : S2 → C(I, M2) := fun p =>
    ⟨fun t => Q (s2ToFin3 p, (t : ℝ)),
      hQ.1.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hcont : Continuous (Function.uncurry fun p t => inner p t) :=
    hQ.1.continuous.comp
      ((continuous_s2ToFin3.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  ⟨fun p => ⟨inner p, ⟨hQ.2.1 (s2ToFin3 p), hQ.2.2 (s2ToFin3 p)⟩⟩,
    Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry inner hcont) _⟩

lemma isUnit_cs2a_det_ne_zero {F : C(S2, DiagAlg)} (hF : IsUnit F) (p : S2) (t : I) :
    ((F p).val t).det ≠ 0 := by
  rcases hF with ⟨u, rfl⟩
  have hu : IsUnit (u.val p) := by
    refine ⟨⟨u.val p, u.inv p, ?_, ?_⟩, rfl⟩
    · exact congr_arg (fun G : C(S2, DiagAlg) => G p) u.val_inv
    · exact congr_arg (fun G : C(S2, DiagAlg) => G p) u.inv_val
  exact (isUnit_diagAlg_iff (u.val p)).mp hu t

def smoothRealSubalg : Subalgebra ℝ C(K, ℝ) where
  carrier := { f | ∃ g : (Fin 3 → ℝ) × ℝ → ℝ, ContDiff ℝ ⊤ g ∧ ∀ q : K, f q = g (s2ToFin3 q.1, (q.2 : ℝ)) }
  mul_mem' := by
    rintro _ _ ⟨g1, hg1, h1⟩ ⟨g2, hg2, h2⟩
    exact ⟨fun x => g1 x * g2 x, hg1.mul hg2, fun q => by simp [h1 q, h2 q]⟩
  one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨g1, hg1, h1⟩ ⟨g2, hg2, h2⟩
    exact ⟨fun x => g1 x + g2 x, hg1.add hg2, fun q => by simp [h1 q, h2 q]⟩
  zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩

lemma smoothRealSubalg_separatesPoints : smoothRealSubalg.SeparatesPoints := by
  intro q1 q2 hne
  by_cases ht : q1.2 ≠ q2.2
  · let f : C(K, ℝ) := ⟨fun q => (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
    refine ⟨f, ⟨f, ⟨fun x => x.2, contDiff_snd, fun _ => rfl⟩, rfl⟩, ?_⟩
    exact fun h => ht (Subtype.ext h)
  · push Not at ht
    have hp : q1.1 ≠ q2.1 := fun h => hne (Prod.ext h ht)
    have hval : q1.1.val ≠ q2.1.val := fun h => hp (Subtype.ext h)
    have hex : ∃ i : Fin 3, q1.1.val i ≠ q2.1.val i := by
      by_contra hall
      push Not at hall
      exact hval (by ext i; exact hall i)
    obtain ⟨i, hi⟩ := hex
    let f : C(K, ℝ) := ⟨fun q => q.1.val i, (EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_fst)⟩
    refine ⟨f, ⟨f, ⟨fun x => x.1 i, (contDiff_apply ℝ ℝ i).comp contDiff_fst, fun _ => rfl⟩, rfl⟩, hi⟩

lemma exists_smooth_real_approx (f : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (Fin 3 → ℝ) × ℝ → ℝ, ContDiff ℝ ⊤ g ∧
      ∀ q : K, |g (s2ToFin3 q.1, (q.2 : ℝ)) - f q| < ε := by
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    smoothRealSubalg smoothRealSubalg_separatesPoints
  have hmem : f ∈ closure (smoothRealSubalg : Set C(K, ℝ)) := by
    have : f ∈ smoothRealSubalg.topologicalClosure := by rw [htop]; trivial
    exact this
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨h, hh_mem, hdist⟩ := hmem ε hε
  obtain ⟨g, hg_diff, hg_eq⟩ := hh_mem
  refine ⟨g, hg_diff, fun q => ?_⟩
  rw [← hg_eq q]
  have hd : dist (h q) (f q) ≤ dist h f := ContinuousMap.dist_apply_le_dist q
  rw [dist_comm] at hdist
  have hlt : dist (h q) (f q) < ε := lt_of_le_of_lt hd hdist
  simpa [Real.dist_eq] using hlt

lemma exists_smooth_complex_approx (f : C(K, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (Fin 3 → ℝ) × ℝ → ℂ, ContDiff ℝ ⊤ g ∧
      ∀ q : K, ‖g (s2ToFin3 q.1, (q.2 : ℝ)) - f q‖ < ε := by
  let fre : C(K, ℝ) := ⟨fun q => (f q).re, Complex.continuous_re.comp f.continuous⟩
  let fim : C(K, ℝ) := ⟨fun q => (f q).im, Complex.continuous_im.comp f.continuous⟩
  obtain ⟨gre, hgre, hre⟩ := exists_smooth_real_approx fre (half_pos hε)
  obtain ⟨gim, hgim, him⟩ := exists_smooth_real_approx fim (half_pos hε)
  refine ⟨fun x => (gre x : ℂ) + (gim x : ℂ) * Complex.I,
    (Complex.ofRealCLM.contDiff.comp hgre).add ((Complex.ofRealCLM.contDiff.comp hgim).mul contDiff_const),
    fun q => ?_⟩
  have hdiff : ((gre (s2ToFin3 q.1, (q.2 : ℝ)) : ℂ) + (gim (s2ToFin3 q.1, (q.2 : ℝ)) : ℂ) * Complex.I) - f q =
      ((gre (s2ToFin3 q.1, (q.2 : ℝ)) - (f q).re : ℝ) : ℂ) +
      ((gim (s2ToFin3 q.1, (q.2 : ℝ)) - (f q).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hdiff]
  calc ‖((gre (s2ToFin3 q.1, (q.2 : ℝ)) - (f q).re : ℝ) : ℂ) +
          ((gim (s2ToFin3 q.1, (q.2 : ℝ)) - (f q).im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((gre (s2ToFin3 q.1, (q.2 : ℝ)) - (f q).re : ℝ) : ℂ)‖ +
          ‖((gim (s2ToFin3 q.1, (q.2 : ℝ)) - (f q).im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |gre (s2ToFin3 q.1, (q.2 : ℝ)) - (f q).re| + |gim (s2ToFin3 q.1, (q.2 : ℝ)) - (f q).im| := by
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ < ε / 2 + ε / 2 := add_lt_add (hre q) (him q)
    _ = ε := add_halves ε

noncomputable def basisMatCLM (i j : Fin 2) : ℂ →L[ℝ] M2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => Matrix.of fun a b => if a = i ∧ b = j then c else 0
      map_add' := fun x y => by ext a b; by_cases h : a = i ∧ b = j <;> simp [h]
      map_smul' := fun r x => by ext a b; by_cases h : a = i ∧ b = j <;> simp [h] }

lemma matrix_eq_sum_basis (A : M2) :
    A = basisMatCLM 0 0 (A 0 0) + basisMatCLM 0 1 (A 0 1) +
        basisMatCLM 1 0 (A 1 0) + basisMatCLM 1 1 (A 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [basisMatCLM]

lemma exists_smoothAdmissible_approx (F : C(S2, DiagAlg)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : (Fin 3 → ℝ) × ℝ → M2) (hQ : SmoothAdmissible Q),
      dist (toCS2A Q hQ) F < ε := by
  let C : ℝ := 1 + ‖basisMatCLM 0 0‖ + ‖basisMatCLM 0 1‖ + ‖basisMatCLM 1 0‖ + ‖basisMatCLM 1 1‖
  have hC_pos : 0 < C := by
    have h0 := norm_nonneg (basisMatCLM 0 0)
    have h1 := norm_nonneg (basisMatCLM 0 1)
    have h2 := norm_nonneg (basisMatCLM 1 0)
    have h3 := norm_nonneg (basisMatCLM 1 1)
    linarith
  let δ : ℝ := ε / (16 * C)
  have hδ_pos : 0 < δ := by positivity
  have hF_cont : Continuous (fun q : K => (F q.1).val q.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp (F.continuous.comp continuous_fst)).prodMk continuous_snd)
  let efn (i j : Fin 2) : C(K, ℂ) := ⟨fun q => (F q.1).val q.2 i j, (continuous_matrix_entry i j).comp hF_cont⟩
  obtain ⟨g00, hg00, h00⟩ := exists_smooth_complex_approx (efn 0 0) hδ_pos
  obtain ⟨g01, hg01, h01⟩ := exists_smooth_complex_approx (efn 0 1) hδ_pos
  obtain ⟨g10, hg10, h10⟩ := exists_smooth_complex_approx (efn 1 0) hδ_pos
  obtain ⟨g11, hg11, h11⟩ := exists_smooth_complex_approx (efn 1 1) hδ_pos
  let q01 : (Fin 3 → ℝ) × ℝ → ℂ := fun x =>
    g01 x - ((1 - x.2 : ℝ) : ℂ) * g01 (x.1, 0) - (x.2 : ℂ) * g01 (x.1, 1)
  let q10 : (Fin 3 → ℝ) × ℝ → ℂ := fun x =>
    g10 x - ((1 - x.2 : ℝ) : ℂ) * g10 (x.1, 0) - (x.2 : ℂ) * g10 (x.1, 1)
  let Q : (Fin 3 → ℝ) × ℝ → M2 := fun x => !![g00 x, q01 x; q10 x, g11 x]
  have hq01_diff : ContDiff ℝ ⊤ q01 := by
    have h0 : ContDiff ℝ ⊤ (fun x : (Fin 3 → ℝ) × ℝ => g01 (x.1, 0)) :=
      hg01.comp (contDiff_fst.prodMk contDiff_const)
    have h1 : ContDiff ℝ ⊤ (fun x : (Fin 3 → ℝ) × ℝ => g01 (x.1, 1)) :=
      hg01.comp (contDiff_fst.prodMk contDiff_const)
    have ht : ContDiff ℝ ⊤ (fun x : (Fin 3 → ℝ) × ℝ => (x.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    have h1t : ContDiff ℝ ⊤ (fun x : (Fin 3 → ℝ) × ℝ => ((1 - x.2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_snd)
    exact (hg01.sub (h1t.mul h0)).sub (ht.mul h1)
  have hq10_diff : ContDiff ℝ ⊤ q10 := by
    have h0 : ContDiff ℝ ⊤ (fun x : (Fin 3 → ℝ) × ℝ => g10 (x.1, 0)) :=
      hg10.comp (contDiff_fst.prodMk contDiff_const)
    have h1 : ContDiff ℝ ⊤ (fun x : (Fin 3 → ℝ) × ℝ => g10 (x.1, 1)) :=
      hg10.comp (contDiff_fst.prodMk contDiff_const)
    have ht : ContDiff ℝ ⊤ (fun x : (Fin 3 → ℝ) × ℝ => (x.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    have h1t : ContDiff ℝ ⊤ (fun x : (Fin 3 → ℝ) × ℝ => ((1 - x.2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_snd)
    exact (hg10.sub (h1t.mul h0)).sub (ht.mul h1)
  have hQ_adm : SmoothAdmissible Q := by
    refine ⟨contDiff_matrix_of_entries hg00 hq01_diff hq10_diff hg11, ?_, ?_⟩
    · intro p; simp [IsDiag, Q, q01, q10]
    · intro p; simp [IsDiag, Q, q01, q10]
  refine ⟨Q, hQ_adm, ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro p
  change dist ((toCS2A Q hQ_adm p).val) ((F p).val) < ε
  rw [ContinuousMap.dist_lt_iff hε]
  intro t
  rw [dist_eq_norm]
  set D : M2 := Q (s2ToFin3 p, (t : ℝ)) - (F p).val t
  have hD00 : ‖D 0 0‖ < δ := by simpa [D, Q, efn] using h00 (p, t)
  have hD11 : ‖D 1 1‖ < δ := by simpa [D, Q, efn] using h11 (p, t)
  have hD01 : ‖D 0 1‖ < 3 * δ := by
    have h0_zero : (F p).val 0 0 1 = 0 := (F p).prop.1.1
    have h1_zero : (F p).val 1 0 1 = 0 := (F p).prop.2.1
    have hb0 : ‖g01 (s2ToFin3 p, 0)‖ < δ := by simpa [efn, h0_zero] using h01 (p, 0)
    have hb1 : ‖g01 (s2ToFin3 p, 1)‖ < δ := by simpa [efn, h1_zero] using h01 (p, 1)
    have hbt : ‖g01 (s2ToFin3 p, (t : ℝ)) - (F p).val t 0 1‖ < δ := by simpa [efn] using h01 (p, t)
    have heq : D 0 1 = (g01 (s2ToFin3 p, (t : ℝ)) - (F p).val t 0 1) -
        ((1 - (t : ℝ) : ℝ) : ℂ) * g01 (s2ToFin3 p, 0) - ((t : ℝ) : ℂ) * g01 (s2ToFin3 p, 1) := by
      simp [D, Q, q01]; ring
    rw [heq]
    have ht0 : ‖((1 - (t : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr t.prop.2)]; linarith [t.prop.1]
    have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg t.prop.1]; exact t.prop.2
    calc ‖(g01 (s2ToFin3 p, (t : ℝ)) - (F p).val t 0 1) -
            ((1 - (t : ℝ) : ℝ) : ℂ) * g01 (s2ToFin3 p, 0) - ((t : ℝ) : ℂ) * g01 (s2ToFin3 p, 1)‖
        ≤ ‖(g01 (s2ToFin3 p, (t : ℝ)) - (F p).val t 0 1) -
            ((1 - (t : ℝ) : ℝ) : ℂ) * g01 (s2ToFin3 p, 0)‖ +
          ‖((t : ℝ) : ℂ) * g01 (s2ToFin3 p, 1)‖ := norm_sub_le _ _
      _ ≤ ‖g01 (s2ToFin3 p, (t : ℝ)) - (F p).val t 0 1‖ +
          ‖((1 - (t : ℝ) : ℝ) : ℂ) * g01 (s2ToFin3 p, 0)‖ +
          ‖((t : ℝ) : ℂ) * g01 (s2ToFin3 p, 1)‖ := by
          linarith [norm_sub_le (g01 (s2ToFin3 p, (t : ℝ)) - (F p).val t 0 1)
            (((1 - (t : ℝ) : ℝ) : ℂ) * g01 (s2ToFin3 p, 0))]
      _ = ‖g01 (s2ToFin3 p, (t : ℝ)) - (F p).val t 0 1‖ +
          ‖((1 - (t : ℝ) : ℝ) : ℂ)‖ * ‖g01 (s2ToFin3 p, 0)‖ +
          ‖((t : ℝ) : ℂ)‖ * ‖g01 (s2ToFin3 p, 1)‖ := by simp only [norm_mul]
      _ ≤ ‖g01 (s2ToFin3 p, (t : ℝ)) - (F p).val t 0 1‖ +
          1 * ‖g01 (s2ToFin3 p, 0)‖ + 1 * ‖g01 (s2ToFin3 p, 1)‖ := by
          gcongr
      _ < δ + 1 * δ + 1 * δ := by linarith
      _ = 3 * δ := by ring
  have hD10 : ‖D 1 0‖ < 3 * δ := by
    have h0_zero : (F p).val 0 1 0 = 0 := (F p).prop.1.2
    have h1_zero : (F p).val 1 1 0 = 0 := (F p).prop.2.2
    have hb0 : ‖g10 (s2ToFin3 p, 0)‖ < δ := by simpa [efn, h0_zero] using h10 (p, 0)
    have hb1 : ‖g10 (s2ToFin3 p, 1)‖ < δ := by simpa [efn, h1_zero] using h10 (p, 1)
    have hbt : ‖g10 (s2ToFin3 p, (t : ℝ)) - (F p).val t 1 0‖ < δ := by simpa [efn] using h10 (p, t)
    have heq : D 1 0 = (g10 (s2ToFin3 p, (t : ℝ)) - (F p).val t 1 0) -
        ((1 - (t : ℝ) : ℝ) : ℂ) * g10 (s2ToFin3 p, 0) - ((t : ℝ) : ℂ) * g10 (s2ToFin3 p, 1) := by
      simp [D, Q, q10]; ring
    rw [heq]
    have ht0 : ‖((1 - (t : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr t.prop.2)]; linarith [t.prop.1]
    have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg t.prop.1]; exact t.prop.2
    calc ‖(g10 (s2ToFin3 p, (t : ℝ)) - (F p).val t 1 0) -
            ((1 - (t : ℝ) : ℝ) : ℂ) * g10 (s2ToFin3 p, 0) - ((t : ℝ) : ℂ) * g10 (s2ToFin3 p, 1)‖
        ≤ ‖(g10 (s2ToFin3 p, (t : ℝ)) - (F p).val t 1 0) -
            ((1 - (t : ℝ) : ℝ) : ℂ) * g10 (s2ToFin3 p, 0)‖ +
          ‖((t : ℝ) : ℂ) * g10 (s2ToFin3 p, 1)‖ := norm_sub_le _ _
      _ ≤ ‖g10 (s2ToFin3 p, (t : ℝ)) - (F p).val t 1 0‖ +
          ‖((1 - (t : ℝ) : ℝ) : ℂ) * g10 (s2ToFin3 p, 0)‖ +
          ‖((t : ℝ) : ℂ) * g10 (s2ToFin3 p, 1)‖ := by
          linarith [norm_sub_le (g10 (s2ToFin3 p, (t : ℝ)) - (F p).val t 1 0)
            (((1 - (t : ℝ) : ℝ) : ℂ) * g10 (s2ToFin3 p, 0))]
      _ = ‖g10 (s2ToFin3 p, (t : ℝ)) - (F p).val t 1 0‖ +
          ‖((1 - (t : ℝ) : ℝ) : ℂ)‖ * ‖g10 (s2ToFin3 p, 0)‖ +
          ‖((t : ℝ) : ℂ)‖ * ‖g10 (s2ToFin3 p, 1)‖ := by simp only [norm_mul]
      _ ≤ ‖g10 (s2ToFin3 p, (t : ℝ)) - (F p).val t 1 0‖ +
          1 * ‖g10 (s2ToFin3 p, 0)‖ + 1 * ‖g10 (s2ToFin3 p, 1)‖ := by
          gcongr
      _ < δ + 1 * δ + 1 * δ := by linarith
      _ = 3 * δ := by ring
  have hnorm_D : ‖D‖ ≤ ‖basisMatCLM 0 0‖ * ‖D 0 0‖ + ‖basisMatCLM 0 1‖ * ‖D 0 1‖ +
      ‖basisMatCLM 1 0‖ * ‖D 1 0‖ + ‖basisMatCLM 1 1‖ * ‖D 1 1‖ := by
    conv_lhs => rw [matrix_eq_sum_basis D]
    have h1 := norm_add_le (basisMatCLM 0 0 (D 0 0) + basisMatCLM 0 1 (D 0 1) + basisMatCLM 1 0 (D 1 0))
      (basisMatCLM 1 1 (D 1 1))
    have h2 := norm_add_le (basisMatCLM 0 0 (D 0 0) + basisMatCLM 0 1 (D 0 1)) (basisMatCLM 1 0 (D 1 0))
    have h3 := norm_add_le (basisMatCLM 0 0 (D 0 0)) (basisMatCLM 0 1 (D 0 1))
    have hb00 := ContinuousLinearMap.le_opNorm (basisMatCLM 0 0) (D 0 0)
    have hb01 := ContinuousLinearMap.le_opNorm (basisMatCLM 0 1) (D 0 1)
    have hb10 := ContinuousLinearMap.le_opNorm (basisMatCLM 1 0) (D 1 0)
    have hb11 := ContinuousLinearMap.le_opNorm (basisMatCLM 1 1) (D 1 1)
    linarith
  calc ‖D‖ ≤ ‖basisMatCLM 0 0‖ * (3 * δ) + ‖basisMatCLM 0 1‖ * (3 * δ) +
        ‖basisMatCLM 1 0‖ * (3 * δ) + ‖basisMatCLM 1 1‖ * (3 * δ) := by
        have h0 : ‖D 0 0‖ ≤ 3 * δ := by linarith
        have h1 : ‖D 0 1‖ ≤ 3 * δ := le_of_lt hD01
        have h2 : ‖D 1 0‖ ≤ 3 * δ := le_of_lt hD10
        have h3 : ‖D 1 1‖ ≤ 3 * δ := by linarith
        calc ‖D‖ ≤ _ := hnorm_D
          _ ≤ _ := by gcongr
    _ ≤ C * (3 * δ) := by
        have hC_ge : ‖basisMatCLM 0 0‖ + ‖basisMatCLM 0 1‖ + ‖basisMatCLM 1 0‖ + ‖basisMatCLM 1 1‖ ≤ C := by
          dsimp [C]; linarith
        nlinarith
    _ = (3 / 16) * ε := by
        dsimp [δ]; field_simp [ne_of_gt hC_pos]
    _ < ε := by linarith

lemma cartanIntegral_eq_in_unit_ball {F : C(S2, DiagAlg)} {r : ℝ}
    (hball : Metric.ball F r ⊆ { G : C(S2, DiagAlg) | IsUnit G })
    {Q1 Q2 : (Fin 3 → ℝ) × ℝ → M2} (hQ1 : SmoothAdmissible Q1) (hQ2 : SmoothAdmissible Q2)
    (h1 : toCS2A Q1 hQ1 ∈ Metric.ball F r) (h2 : toCS2A Q2 hQ2 ∈ Metric.ball F r) :
    cartanIntegral Q1 = cartanIntegral Q2 := by
  apply cartanIntegral_eq_of_linear_homotopy hQ1.1 hQ2.1
    (fun p => ⟨hQ1.2.1 p, hQ2.2.1 p⟩) (fun p => ⟨hQ1.2.2 p, hQ2.2.2 p⟩)
  intro s hs θ φ t ht
  have hconv : (1 - s) • toCS2A Q1 hQ1 + s • toCS2A Q2 hQ2 ∈ Metric.ball F r :=
    convex_ball F r h1 h2 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hunit : IsUnit ((1 - s) • toCS2A Q1 hQ1 + s • toCS2A Q2 hQ2) := hball hconv
  have hdet := isUnit_cs2a_det_ne_zero hunit (sphereParamS2 θ φ) ⟨t, ht⟩
  simpa [toCS2A, s2ToFin3_sphereParamS2] using hdet

theorem not_isConnected_units_sphere_diagAlg :
    ¬ IsConnected { F : C(S2, DiagAlg) | IsUnit F } := by
  intro hconn
  let U0 : Set C(S2, DiagAlg) :=
    { F | ∃ r > 0, Metric.ball F r ⊆ { G | IsUnit G } ∧
          ∀ Q (hQ : SmoothAdmissible Q), toCS2A Q hQ ∈ Metric.ball F r → cartanIntegral Q = 0 }
  let U1 : Set C(S2, DiagAlg) :=
    { F | ∃ r > 0, Metric.ball F r ⊆ { G | IsUnit G } ∧
          ∀ Q (hQ : SmoothAdmissible Q), toCS2A Q hQ ∈ Metric.ball F r → cartanIntegral Q ≠ 0 }
  have hU0_open : IsOpen U0 := by
    rw [Metric.isOpen_iff]
    rintro F ⟨r, hr, hball, hval⟩
    refine ⟨r / 2, half_pos hr, fun G hG => ⟨r / 2, half_pos hr, ?_, ?_⟩⟩
    · exact (Metric.ball_subset_ball' (by
        have hlt : dist G F < r / 2 := Metric.mem_ball.mp hG
        linarith)).trans hball
    · intro Q hQ hQG
      apply hval Q hQ
      exact Metric.ball_subset_ball' (by
        have hlt : dist G F < r / 2 := Metric.mem_ball.mp hG
        linarith) hQG
  have hU1_open : IsOpen U1 := by
    rw [Metric.isOpen_iff]
    rintro F ⟨r, hr, hball, hval⟩
    refine ⟨r / 2, half_pos hr, fun G hG => ⟨r / 2, half_pos hr, ?_, ?_⟩⟩
    · exact (Metric.ball_subset_ball' (by
        have hlt : dist G F < r / 2 := Metric.mem_ball.mp hG
        linarith)).trans hball
    · intro Q hQ hQG
      apply hval Q hQ
      exact Metric.ball_subset_ball' (by
        have hlt : dist G F < r / 2 := Metric.mem_ball.mp hG
        linarith) hQG
  have hdisj : Disjoint U0 U1 := by
    rw [Set.disjoint_left]
    rintro F ⟨r0, hr0, _, hval0⟩ ⟨r1, hr1, _, hval1⟩
    obtain ⟨Q, hQ, hdist⟩ := exists_smoothAdmissible_approx F (lt_min hr0 hr1)
    have h0 : toCS2A Q hQ ∈ Metric.ball F r0 := lt_of_lt_of_le hdist (min_le_left _ _)
    have h1 : toCS2A Q hQ ∈ Metric.ball F r1 := lt_of_lt_of_le hdist (min_le_right _ _)
    exact hval1 Q hQ h1 (hval0 Q hQ h0)
  have hcov : { F : C(S2, DiagAlg) | IsUnit F } ⊆ U0 ∪ U1 := by
    intro F hF
    have hopen : IsOpen { G : C(S2, DiagAlg) | IsUnit G } := Units.isOpen
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen F hF
    obtain ⟨Q0, hQ0, hdist0⟩ := exists_smoothAdmissible_approx F hr
    by_cases hz : cartanIntegral Q0 = 0
    · left
      refine ⟨r, hr, hball, fun Q hQ hQF => ?_⟩
      rw [cartanIntegral_eq_in_unit_ball hball hQ hQ0 hQF hdist0, hz]
    · right
      refine ⟨r, hr, hball, fun Q hQ hQF => ?_⟩
      rw [cartanIntegral_eq_in_unit_ball hball hQ hQ0 hQF hdist0]
      exact hz
  have h1_adm : SmoothAdmissible (fun _ => (1 : M2)) := ⟨contDiff_const, fun _ => isDiag_one, fun _ => isDiag_one⟩
  have h1_eq : toCS2A (fun _ => (1 : M2)) h1_adm = 1 := by
    ext1 p; apply Subtype.ext; ext1 t; rfl
  have h1_mem_U0 : (1 : C(S2, DiagAlg)) ∈ { F : C(S2, DiagAlg) | IsUnit F } ∩ U0 := by
    refine ⟨isUnit_one, ?_⟩
    have hopen : IsOpen { G : C(S2, DiagAlg) | IsUnit G } := Units.isOpen
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 1 isUnit_one
    refine ⟨r, hr, hball, fun Q hQ hQ1 => ?_⟩
    rw [cartanIntegral_eq_in_unit_ball hball hQ h1_adm hQ1 (by rw [h1_eq]; exact Metric.mem_ball_self hr),
      cartanIntegral_const_one]
  have hhopf_adm : SmoothAdmissible hopfQ :=
    ⟨contDiff_hopfQ, fun p => by rw [hopfQ_zero]; exact isDiag_one,
      fun p => by rw [hopfQ_one]; exact isDiag_one⟩
  let hopfF : C(S2, DiagAlg) := toCS2A hopfQ hhopf_adm
  let hopfInvQ : (Fin 3 → ℝ) × ℝ → M2 := fun p =>
    (1 - hopfP p.1) + Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ))) • hopfP p.1
  have hhopfInv_adm : SmoothAdmissible hopfInvQ := by
    refine ⟨?_, ?_, ?_⟩
    · have hP : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ => hopfP p.1) := contDiff_hopfP.comp contDiff_fst
      have hexp : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ =>
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)))) :=
        Complex.contDiff_exp.comp
          ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).neg)
      have hEq : hopfInvQ = fun p => (1 - hopfP p.1) +
          scalarMatCLM (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)))) * hopfP p.1 := by
        funext p; simp [hopfInvQ, scalarMatCLM]
      rw [hEq]
      exact (contDiff_const.sub hP).add ((scalarMatCLM.contDiff.comp hexp).mul hP)
    · intro p; simp [hopfInvQ, isDiag_one]
    · intro p
      have h1 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
        rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      simp [hopfInvQ, h1, isDiag_one]
  let hopfInvF : C(S2, DiagAlg) := toCS2A hopfInvQ hhopfInv_adm
  have hhopf_unit : IsUnit hopfF := by
    have hnorm_s2 : ∀ p : S2, (s2ToFin3 p 0) ^ 2 + (s2ToFin3 p 1) ^ 2 + (s2ToFin3 p 2) ^ 2 = 1 := fun p => by
      have hnorm : ‖p.val‖ = 1 := by
        have hp' := p.prop
        rwa [Metric.mem_sphere, dist_zero_right] at hp'
      have hsq : ‖p.val‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [s2ToFin3, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq
    refine ⟨⟨hopfF, hopfInvF, ?_, ?_⟩, rfl⟩
    · apply ContinuousMap.ext; intro p; apply Subtype.ext; apply ContinuousMap.ext; intro t
      change hopfQ (s2ToFin3 p, (t : ℝ)) * hopfInvQ (s2ToFin3 p, (t : ℝ)) = 1
      have hl := hopfQ_inv_mul (hnorm_s2 p) (t : ℝ)
      have hinv : (hopfQ (s2ToFin3 p, (t : ℝ)))⁻¹ = hopfInvQ (s2ToFin3 p, (t : ℝ)) :=
        Matrix.inv_eq_left_inv hl
      rw [← hinv]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hopfQ_det_ne_zero (hnorm_s2 p) (t : ℝ)))
    · apply ContinuousMap.ext; intro p; apply Subtype.ext; apply ContinuousMap.ext; intro t
      change hopfInvQ (s2ToFin3 p, (t : ℝ)) * hopfQ (s2ToFin3 p, (t : ℝ)) = 1
      exact hopfQ_inv_mul (hnorm_s2 p) (t : ℝ)
  have hhopf_mem_U1 : hopfF ∈ U1 := by
    have hopen : IsOpen { G : C(S2, DiagAlg) | IsUnit G } := Units.isOpen
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen hopfF hhopf_unit
    refine ⟨r, hr, hball, fun Q hQ hQF => ?_⟩
    rw [cartanIntegral_eq_in_unit_ball hball hQ hhopf_adm hQF (Metric.mem_ball_self hr),
      cartanIntegral_hopfQ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
  have hsub : { F : C(S2, DiagAlg) | IsUnit F } ⊆ U0 :=
    hconn.isPreconnected.subset_left_of_subset_union hU0_open hU1_open hdisj hcov ⟨1, h1_mem_U0⟩
  exact Set.disjoint_left.mp hdisj (hsub hhopf_unit) hhopf_mem_U1

universe u

noncomputable instance instStarULift : Star (ULift.{u} DiagAlg) where
  star x := ULift.up (star x.down)

noncomputable instance instStarRingULift : StarRing (ULift.{u} DiagAlg) where
  star_involutive x := by cases x; exact congr_arg ULift.up (star_star _)
  star_mul x y := by cases x; cases y; exact congr_arg ULift.up (star_mul _ _)
  star_add x y := by cases x; cases y; exact congr_arg ULift.up (star_add _ _)

noncomputable instance instCStarRingULift : CStarRing (ULift.{u} DiagAlg) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.down

noncomputable instance instStarModuleULift : StarModule ℂ (ULift.{u} DiagAlg) where
  star_smul r x := by cases x; exact congr_arg ULift.up (star_smul r _)

noncomputable instance instCStarAlgebraULift : CStarAlgebra (ULift.{u} DiagAlg) := CStarAlgebra.mk

lemma isConnected_units_ulift : IsConnected { a : ULift.{u} DiagAlg | IsUnit a } := by
  have hcont : Continuous (ULift.up : DiagAlg → ULift.{u} DiagAlg) := continuous_uliftUp
  have himg : (ULift.up : DiagAlg → ULift.{u} DiagAlg) '' { a : DiagAlg | IsUnit a } =
      { a : ULift.{u} DiagAlg | IsUnit a } := by
    ext x
    constructor
    · rintro ⟨a, ⟨u, rfl⟩, rfl⟩
      refine ⟨⟨ULift.up u.val, ULift.up u.inv, ?_, ?_⟩, rfl⟩
      · exact congr_arg ULift.up u.val_inv
      · exact congr_arg ULift.up u.inv_val
    · rintro ⟨u, rfl⟩
      refine ⟨u.val.down, ⟨⟨u.val.down, u.inv.down, ?_, ?_⟩, rfl⟩, rfl⟩
      · exact congr_arg ULift.down u.val_inv
      · exact congr_arg ULift.down u.inv_val
  rw [← himg]
  exact isConnected_units_diagAlg.image _ hcont.continuousOn

lemma not_isConnected_units_sphere_ulift :
    ¬ IsConnected { F : C(S2, ULift.{u} DiagAlg) | IsUnit F } := by
  intro hconn
  let downMap : C(S2, ULift.{u} DiagAlg) → C(S2, DiagAlg) := fun F =>
    ⟨fun p => (F p).down, continuous_uliftDown.comp F.continuous⟩
  have hcont : Continuous downMap := by
    rw [Metric.continuous_iff]
    intro F ε hε
    refine ⟨ε, hε, fun G hG => ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro p
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist p) hG
  have himg : downMap '' { F : C(S2, ULift.{u} DiagAlg) | IsUnit F } =
      { F : C(S2, DiagAlg) | IsUnit F } := by
    ext G
    constructor
    · rintro ⟨F, ⟨u, rfl⟩, rfl⟩
      refine ⟨⟨downMap u.val, downMap u.inv, ?_, ?_⟩, rfl⟩
      · ext1 p; exact congr_arg (fun H : C(S2, ULift.{u} DiagAlg) => (H p).down) u.val_inv
      · ext1 p; exact congr_arg (fun H : C(S2, ULift.{u} DiagAlg) => (H p).down) u.inv_val
    · rintro ⟨u, rfl⟩
      let upF : C(S2, ULift.{u} DiagAlg) := ⟨fun p => ULift.up (u.val p), continuous_uliftUp.comp u.val.continuous⟩
      let upInv : C(S2, ULift.{u} DiagAlg) := ⟨fun p => ULift.up (u.inv p), continuous_uliftUp.comp u.inv.continuous⟩
      refine ⟨upF, ⟨⟨upF, upInv, ?_, ?_⟩, rfl⟩, ?_⟩
      · ext1 p; exact congr_arg ULift.up (congr_arg (fun H : C(S2, DiagAlg) => H p) u.val_inv)
      · ext1 p; exact congr_arg ULift.up (congr_arg (fun H : C(S2, DiagAlg) => H p) u.inv_val)
      · ext1 p; rfl
  have hconn_base : IsConnected { F : C(S2, DiagAlg) | IsUnit F } := by
    rw [← himg]
    exact hconn.image downMap hcont.continuousOn
  exact not_isConnected_units_sphere_diagAlg hconn_base

end MO222417

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222417.main) := by
  intro h
  have hiff := h (ULift MO222417.DiagAlg)
  exact MO222417.not_isConnected_units_sphere_ulift (hiff.mpr MO222417.isConnected_units_ulift)
