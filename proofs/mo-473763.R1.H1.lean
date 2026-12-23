import OMAReductions.R_mo_473763_R1
open _root_ renaming TangentSpace → Tan
open _root_ renaming NormedAddCommGroup → NormedAdd
open _root_ renaming NormedSpace → NSpace
open _root_ renaming ModelWithCorners → CornerModel
open _root_ renaming T2Space → Hausdorff
open _root_ renaming TopologicalSpace → TopSpace
open _root_ renaming FiniteDimensional → FinDim
open _root_ renaming IsContMDiffRiemannianBundle → SmoothMetric
open _root_ renaming Bundle.RiemannianBundle → MetricBundle
open _root_ renaming EuclideanSpace → Euclidean
open _root_ renaming MDifferentiableAt → MfDiffAt
open _root_ renaming HasFDerivAt → HasFDeriv
open _root_ renaming DifferentiableAt → DiffAt
open _root_ renaming ContinuousAt → ContAt
open _root_ renaming Module.finrank → finRank
open _root_ renaming ContinuousLinearMap.id → clId
open _root_ renaming ContinuousLinearMap.ext → clExt
open _root_ renaming ContinuousMap.const → cConst
open _root_ renaming FiniteDimensional.complete → finComplete
open _root_ renaming Ring.inverse → ringInv
open _root_ renaming Filter.Eventually.of_forall → always
open _root_ renaming Function.comp_apply → compApply
section
section
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
variable [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem mdifferentiableAt_inner_vector {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    MDiffAt (fun p => inner ℝ (X p) (Y p)) q := by
  exact @MDifferentiableAt.inner_bundle
    E _ _ H _ I M _ _ E _ _ (fun x : M => Tan I x) _
    (fun x => inferInstance) (fun x => inferInstance) _ _
    E _ _ H _ I M _ _ _ (fun x : M => x) X Y q hX hY
theorem koszul_tensorial_right {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q)
    (hY : MDiffAt (T% Y) q) :
    TensorialAt I E (fun Z => koszul I X Y Z q) q where
  smul {f Z} hf hZ := by
    letI : CompleteSpace E := finComplete ℝ E
    have hYZ : MDiffAt (fun p => inner ℝ (Y p) (Z p)) q := mdifferentiableAt_inner_vector I hY hZ
    have hZX : MDiffAt (fun p => inner ℝ (Z p) (X p)) q := mdifferentiableAt_inner_vector I hZ hX
    simp only [koszul, Pi.smul_apply', real_inner_smul_right, real_inner_smul_left, smul_eq_mul]
    rw [mvfderiv_fun_mul hf hYZ, mvfderiv_fun_mul hf hZX,
      mlieBracket_smul_right hf hZ, mlieBracket_smul_left hf hZ]
    simp only [map_smul, add_apply, smul_apply, inner_add_right,
      real_inner_smul_right, smul_eq_mul]
    rw [real_inner_comm (Z q) (X q)]
    ring
  add {Z W} hZ hW := by
    letI : CompleteSpace E := finComplete ℝ E
    have hYZ : MDiffAt (fun p => inner ℝ (Y p) (Z p)) q := mdifferentiableAt_inner_vector I hY hZ
    have hYW : MDiffAt (fun p => inner ℝ (Y p) (W p)) q := mdifferentiableAt_inner_vector I hY hW
    have hZX : MDiffAt (fun p => inner ℝ (Z p) (X p)) q := mdifferentiableAt_inner_vector I hZ hX
    have hWX : MDiffAt (fun p => inner ℝ (W p) (X p)) q := mdifferentiableAt_inner_vector I hW hX
    simp only [koszul, Pi.add_apply, inner_add_right, inner_add_left]
    rw [mvfderiv_fun_add hYZ hYW, mvfderiv_fun_add hZX hWX,
      mlieBracket_add_right hZ hW, mlieBracket_add_left hZ hW]
    simp only [map_add, add_apply, inner_add_right]
    ring
theorem inner_connection_eq_koszul {X Y Z : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q)
    (hY : MDiffAt (T% Y) q)
    (hZ : MDiffAt (T% Z) q) :
    inner ℝ (connection I X Y q) (Z q) = koszul I X Y Z q := by
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  let b := stdOrthonormalBasis ℝ (Tan I q)
  let K := TensorialAt.mkHom (fun Z => koszul I X Y Z q) q (koszul_tensorial_right I hX hY)
  calc
    inner ℝ (connection I X Y q) (Z q) =
        ∑ i, K (b i) * inner ℝ (b i) (Z q) := by
          change inner ℝ (∑ i, K (b i) • b i) (Z q) = _
          simp only [sum_inner, real_inner_smul_left]
    _ = K (∑ i, inner ℝ (b i) (Z q) • b i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = K (Z q) := by rw [b.sum_repr']
    _ = koszul I X Y Z q := TensorialAt.mkHom_apply _ hZ
theorem koszul_add_swap_right (X Y Z : Vector I M) (q : M) :
    koszul I X Y Z q + koszul I X Z Y q =
      mvfderiv I (fun p => inner ℝ (Y p) (Z p)) q (X q) := by
  have hZY : (fun p => inner ℝ (Z p) (Y p)) = (fun p => inner ℝ (Y p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hZX : (fun p => inner ℝ (Z p) (X p)) = (fun p => inner ℝ (X p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hYX : (fun p => inner ℝ (Y p) (X p)) = (fun p => inner ℝ (X p) (Y p)) :=
    funext fun p => real_inner_comm _ _
  simp only [koszul, hZY, hZX, hYX]
  rw [mlieBracket_swap_apply (V := Y) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := Z) (W := Y)]
  simp only [inner_neg_right]
  ring
theorem koszul_sub_swap_left (X Y Z : Vector I M) (q : M) :
    koszul I X Y Z q - koszul I Y X Z q =
      inner ℝ (mlieBracket I X Y q) (Z q) := by
  have hZY : (fun p => inner ℝ (Z p) (Y p)) = (fun p => inner ℝ (Y p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hZX : (fun p => inner ℝ (Z p) (X p)) = (fun p => inner ℝ (X p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hYX : (fun p => inner ℝ (Y p) (X p)) = (fun p => inner ℝ (X p) (Y p)) :=
    funext fun p => real_inner_comm _ _
  simp only [koszul, hZY, hZX, hYX]
  rw [mlieBracket_swap_apply (V := Y) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := Z) (W := Y)]
  simp only [inner_neg_right]
  rw [real_inner_comm (mlieBracket I X Y q) (Z q)]
  ring
theorem connection_metric_compatible {X Y Z : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) (hZ : MDiffAt (T% Z) q) :
    mvfderiv I (fun p => inner ℝ (Y p) (Z p)) q (X q) =
      inner ℝ (connection I X Y q) (Z q) +
      inner ℝ (Y q) (connection I X Z q) := by
  rw [real_inner_comm (connection I X Z q) (Y q),
    inner_connection_eq_koszul I hX hY hZ,
    inner_connection_eq_koszul I hX hZ hY]
  exact (koszul_add_swap_right I X Y Z q).symm
theorem connection_torsion_free {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I X Y q - connection I Y X q = mlieBracket I X Y q := by
  apply ext_inner_right ℝ
  intro z
  let Z := extend E z
  have hZ : MDiffAt (T% Z) q := mdifferentiableAt_extend I E z
  have hz : Z q = z := extend_apply_self E z
  rw [← hz, inner_sub_left, inner_connection_eq_koszul I hX hY hZ,
    inner_connection_eq_koszul I hY hX hZ]
  exact koszul_sub_swap_left I X Y Z q
end OMA.S_mo_473763
end
noncomputable section
section
end
section
end
section
end
noncomputable section
noncomputable section
open Set Bundle
open scoped ContDiff Manifold Bundle
noncomputable section
noncomputable section
namespace OMA.CurvatureAlgebra3
open scoped BigOperators
set_option maxHeartbeats 1600000 in
theorem einstein_components
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (c : ℝ)
    (hfirst : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (hricci : ∀ j k, (∑ i : Fin 3, R i j k i) =
      c * (if j = k then 1 else 0)) :
    ∀ i j k l, R i j k l = (c / 2) *
      ((if j = k then 1 else 0) * (if i = l then 1 else 0) -
       (if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
  have zero₁ (i k l : Fin 3) : R i i k l = 0 := by linarith [hfirst i i k l]
  have zero₂ (i j k : Fin 3) : R i j k k = 0 := by linarith [hlast i j k k]
  have f10 (k l) := hfirst 1 0 k l
  have f20 (k l) := hfirst 2 0 k l
  have f21 (k l) := hfirst 2 1 k l
  have g10 (i j) := hlast i j 1 0
  have g20 (i j) := hlast i j 2 0
  have g21 (i j) := hlast i j 2 1
  have h00 := hricci 0 0
  have h01 := hricci 0 1
  have h02 := hricci 0 2
  have h10 := hricci 1 0
  have h11 := hricci 1 1
  have h12 := hricci 1 2
  have h20 := hricci 2 0
  have h21 := hricci 2 1
  have h22 := hricci 2 2
  have hn02 : (0 : Fin 3) ≠ 2 := by decide
  have hn12 : (1 : Fin 3) ≠ 2 := by decide
  have hn20 : (2 : Fin 3) ≠ 0 := by decide
  have hn21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [Fin.sum_univ_three, hn02, hn12, hn20, hn21, zero₁, zero₂,
    f10, f20, f21, g10, g20, g21] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  have finTwo : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [finTwo] <;>
    norm_num [Fin.reduceFinMk, Fin.reduceOfNat, Fin.reduceEq, hn02, hn12, hn20, hn21,
      zero₁, zero₂, f10, f20, f21, g10, g20, g21] <;>
    linarith only [h00, h01, h02, h10, h11, h12, h20, h21, h22]
end OMA.CurvatureAlgebra3
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle VectorField
open scoped Bundle Manifold ContDiff
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
def HasConstantCurvatureTensor (kappa : ℝ) : Prop :=
  ∀ (q : M) (u v w : Tan I q),
    curvature I (extend E u) (extend E v) (extend E w) q =
      kappa • (inner ℝ v w • u - inner ℝ u w • v)
end OMA.S_mo_473763
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem koszul_tensorial_left {Y Z : Vector I M} {q : M}
    (hY : MDiffAt (T% Y) q) (hZ : MDiffAt (T% Z) q) :
    TensorialAt I E (fun X => koszul I X Y Z q) q where
  smul {f X} hf hX := by
    letI : CompleteSpace E := finComplete ℝ E
    have hZX := mdifferentiableAt_inner_vector I hZ hX
    have hXY := mdifferentiableAt_inner_vector I hX hY
    simp only [koszul, Pi.smul_apply', real_inner_smul_right,
      real_inner_smul_left, smul_eq_mul]
    rw [mvfderiv_fun_mul hf hZX, mvfderiv_fun_mul hf hXY,
      mlieBracket_smul_left hf hX, mlieBracket_smul_right hf hX]
    simp only [map_smul, add_apply, smul_apply, inner_add_right,
      real_inner_smul_right, smul_eq_mul]
    rw [real_inner_comm (Y q) (X q)]
    ring
  add {X W} hX hW := by
    letI : CompleteSpace E := finComplete ℝ E
    have hZX := mdifferentiableAt_inner_vector I hZ hX
    have hZW := mdifferentiableAt_inner_vector I hZ hW
    have hXY := mdifferentiableAt_inner_vector I hX hY
    have hWY := mdifferentiableAt_inner_vector I hW hY
    simp only [koszul, Pi.add_apply, inner_add_right, inner_add_left]
    rw [mvfderiv_fun_add hZX hZW, mvfderiv_fun_add hXY hWY,
      mlieBracket_add_left hX hW, mlieBracket_add_right hX hW]
    simp only [map_add, add_apply, inner_add_right]
    ring
theorem connection_tensorial_left {Y : Vector I M} {q : M}
    (hY : MDiffAt (T% Y) q) :
    TensorialAt I E (fun X => connection I X Y q) q where
  smul {f X} hf hX := by
    apply ext_inner_right ℝ
    intro z
    let Z : Vector I M := extend E z
    have hZ : MDiffAt (T% Z) q := mdifferentiableAt_extend I E z
    have hz : Z q = z := extend_apply_self E z
    rw [← hz, real_inner_smul_left,
      inner_connection_eq_koszul I (hf.smul_section hX) hY hZ,
      inner_connection_eq_koszul I hX hY hZ]
    exact (koszul_tensorial_left I hY hZ).smul hf hX
  add {X W} hX hW := by
    apply ext_inner_right ℝ
    intro z
    let Z : Vector I M := extend E z
    have hZ : MDiffAt (T% Z) q := mdifferentiableAt_extend I E z
    have hz : Z q = z := extend_apply_self E z
    rw [← hz, inner_add_left,
      inner_connection_eq_koszul I (mdifferentiableAt_add_section hX hW) hY hZ,
      inner_connection_eq_koszul I hX hY hZ,
      inner_connection_eq_koszul I hW hY hZ]
    exact (koszul_tensorial_left I hY hZ).add hX hW
theorem connection_congr_left {X X' Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hX' : MDiffAt (T% X') q)
    (hY : MDiffAt (T% Y) q) (h : X q = X' q) :
    connection I X Y q = connection I X' Y q :=
  (connection_tensorial_left I hY).pointwise hX hX' h
theorem connection_add_right {X Y Z : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q)
    (hZ : MDiffAt (T% Z) q) :
    connection I X (Y + Z) q = connection I X Y q + connection I X Z q := by
  have hYZ := mdifferentiableAt_add_section hY hZ
  have h1 := connection_torsion_free I hX hYZ
  have h2 := connection_torsion_free I hX hY
  have h3 := connection_torsion_free I hX hZ
  have h4 := (connection_tensorial_left I hX).add hY hZ
  have h5 := mlieBracket_add_right (V := X) hY hZ
  rw [h4, h5] at h1
  rw [← h2, ← h3] at h1
  have h : connection I X (Y + Z) q - (connection I Y X q + connection I Z X q) =
      (connection I X Y q + connection I X Z q) -
        (connection I Y X q + connection I Z X q) := by
    rw [h1]
    abel
  exact sub_left_inj.mp h
theorem connection_smul_right {X Y : Vector I M} {q : M} {f : M → ℝ}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q)
    (hf : MDiffAt f q) :
    connection I X (f • Y) q =
      f q • connection I X Y q + (mvfderiv I f q (X q)) • Y q := by
  letI : CompleteSpace E := finComplete ℝ E
  have h1 := connection_torsion_free I hX (hf.smul_section hY)
  have h2 := connection_torsion_free I hX hY
  have h3 := (connection_tensorial_left I hX).smul hf hY
  have h4 := mlieBracket_smul_right (V := X) hf hY
  rw [h3, h4] at h1
  rw [← h2, smul_sub] at h1
  have h : connection I X (f • Y) q - f q • connection I Y X q =
      (f q • connection I X Y q + (mvfderiv I f q (X q)) • Y q) -
        f q • connection I Y X q := by
    rw [h1]
    abel
  exact sub_left_inj.mp h
theorem connection_zero_left {Y : Vector I M} {q : M}
    (hY : MDiffAt (T% Y) q) : connection I 0 Y q = 0 :=
  (connection_tensorial_left I hY).zero
theorem connection_neg_left {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I (-X) Y q = -connection I X Y q := by
  have he : (fun _ : M => (-1 : ℝ)) • X = -X := by ext x; simp
  have h := (connection_tensorial_left I hY).smul
    (f := fun _ : M => (-1 : ℝ)) mdifferentiableAt_const hX
  simpa only [he, neg_one_smul] using h
theorem connection_zero_right {X : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) : connection I X 0 q = 0 := by
  have h := connection_torsion_free I hX (mdifferentiableAt_zeroSection ..)
  change connection I X 0 q - connection I 0 X q = mlieBracket I X 0 q at h
  simpa only [connection_zero_left I hX, mlieBracket_zero_right, Pi.zero_apply,
    sub_zero] using h
end OMA.S_mo_473763
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem contMDiffAt_inner_vector {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    CMDiffAt ∞ (fun p => inner ℝ (X p) (Y p)) q := by
  exact @ContMDiffAt.inner_bundle
    E _ _ H _ I ∞ M _ _ E _ _ (fun x : M => Tan I x) _
    (fun x => inferInstance) (fun x => inferInstance) _ _
    E _ _ H _ I M _ _ _ (fun x : M => x) X Y q hX hY
theorem contMDiffAt_mvfderiv_apply_vector {f : M → ℝ} {X : Vector I M} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q) :
    CMDiffAt ∞ (fun p => mvfderiv I f p (X p)) q := by
  have hd := ContMDiffAt.clm_apply_of_inCoordinates
    (hf.mfderiv_const (m := ∞) (by simp)) hX hf
  have hs := (contMDiffAt_totalSpace.mp hd).2
  convert! hs using 1
  ext p
  simp [mvfderiv, NormedSpace.fromTangentSpace]
  rfl
theorem contMDiffAt_koszul {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    CMDiffAt ∞ (fun p => koszul I X Y Z p) q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hYZ := contMDiffAt_inner_vector I hY hZ
  have hZX := contMDiffAt_inner_vector I hZ hX
  have hXY := contMDiffAt_inner_vector I hX hY
  have hXZ := hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hZ (by simp)
  have hYX := hY.mlieBracket_vectorField (m := ⊤) (n := ⊤) hX (by simp)
  have hZY := hZ.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
  have hnum := (((((contMDiffAt_mvfderiv_apply_vector I hYZ hX).add
    (contMDiffAt_mvfderiv_apply_vector I hZX hY)).sub
    (contMDiffAt_mvfderiv_apply_vector I hXY hZ)).sub
    (contMDiffAt_inner_vector I hY hXZ)).sub
    (contMDiffAt_inner_vector I hZ hYX)).add
    (contMDiffAt_inner_vector I hX hZY)
  convert! hnum.div₀ (contMDiffAt_const (c := (2 : ℝ))) (by norm_num) using 1
end OMA.S_mo_473763
namespace OMA.GramRegularity
open scoped BigOperators Manifold ContDiff Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  {I : CornerModel ℝ E H} [TopSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {q : M} {n : ℕ∞ω}
theorem contMDiffAt_det {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, CMDiffAt n (fun p => A p i j) q) :
    CMDiffAt n (fun p => (A p).det) q := by
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun σ _ =>
    contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => hA (σ i) i)
theorem contMDiffAt_adjugate {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, CMDiffAt n (fun p => A p i j) q) (i j : ι) :
    CMDiffAt n (fun p => (A p).adjugate i j) q := by
  simp only [Matrix.adjugate_apply]
  apply contMDiffAt_det
  intro k l
  by_cases hk : k = j
  · subst k
    simpa using (contMDiffAt_const (c := (Pi.single i (1 : ℝ) : ι → ℝ) l)
      (I := I) (n := n))
  · simpa [Matrix.updateRow_apply, hk] using hA k l
theorem contMDiffAt_inverse {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, CMDiffAt n (fun p => A p i j) q)
    (hdet : (A q).det ≠ 0) (i j : ι) :
    CMDiffAt n (fun p => (A p)⁻¹ i j) q := by
  convert! ((contMDiffAt_det hA).inv₀ hdet).mul (contMDiffAt_adjugate hA i j) using 1
  ext p
  simp [Matrix.inv_def, Ring.inverse_eq_inv]
theorem gram_inv_mul_pairings {V : Type*} [NormedAdd V] [InnerProductSpace ℝ V]
    (b : Module.Basis ι ℝ V) (v : V) :
    (Matrix.gram ℝ b)⁻¹ *ᵥ (fun i => inner ℝ v (b i)) = b.repr v := by
  have hdet : (Matrix.gram ℝ b).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
  have hp : (fun i => inner ℝ v (b i)) = Matrix.gram ℝ b *ᵥ (b.repr v) := by
    funext i
    conv_lhs => rw [← b.sum_repr v]
    simp only [sum_inner, real_inner_smul_left, Matrix.mulVec, dotProduct, Matrix.gram_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (b i) (b j), mul_comm]
  rw [hp, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]
end OMA.GramRegularity
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem connection_contMDiffAt {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    CMDiffAt ∞ (T% (connection I X Y)) q := by
  classical
  let e := trivializationAt E (Tan I : M → Type _) q
  let b := Module.Basis.ofVectorSpace ℝ E
  let S := e.localFrame b
  let G := fun p : M => Matrix.gram ℝ (fun i => S i p)
  let K := fun p : M => fun i => koszul I X Y (S i) p
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  have hS : ∀ j, CMDiffAt ∞ (T% (S j)) q := fun j =>
    contMDiffAt_localFrame_of_mem (I := I) ∞ e b j hq
  have hG : ∀ i j, CMDiffAt ∞ (fun p => G p i j) q := fun i j =>
    contMDiffAt_inner_vector I (hS i) (hS j)
  have hK : ∀ j, CMDiffAt ∞ (fun p => K p j) q := fun j =>
    contMDiffAt_koszul I hX hY (hS j)
  have hframe (p : M) (hp : p ∈ e.baseSet) :
      (fun i => S i p) = (e.basisAt b hp) := by
    funext i
    exact e.localFrame_apply_of_mem_baseSet b hp
  have hdet : (G q).det ≠ 0 := by
    change (Matrix.gram ℝ (fun i => S i q)).det ≠ 0
    rw [hframe q hq]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (e.basisAt b hq).linearIndependent
  have hsol : ∀ i, CMDiffAt ∞ (fun p => ((G p)⁻¹ *ᵥ K p) i) q := by
    intro i
    change CMDiffAt ∞ (fun p => ∑ j, (G p)⁻¹ i j * K p j) q
    exact ContMDiffAt.sum fun j _ =>
      (GramRegularity.contMDiffAt_inverse hG hdet i j).mul (hK j)
  have hXnear : ∀ᶠ p in 𝓝 q, MDiffAt (T% X) p := by
    have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
      (hX.of_le (by simp))
    exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
  have hYnear : ∀ᶠ p in 𝓝 q, MDiffAt (T% Y) p := by
    have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
      (hY.of_le (by simp))
    exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
  apply (contMDiffAt_iff_localFrameCoeff (I := I) (e := e) b hq).mpr
  intro i
  apply (hsol i).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq, hXnear, hYnear] with p hp hXp hYp
  change e.localFrameCoeff I b i p (connection I X Y p) = ((G p)⁻¹ *ᵥ K p) i
  rw [e.localFrameCoeff_apply_of_mem_baseSet b hp]
  have hpair : K p = fun j => inner ℝ (connection I X Y p) ((e.basisAt b hp) j) := by
    funext j
    rw [← e.localFrame_apply_of_mem_baseSet b hp]
    exact (inner_connection_eq_koszul I hXp hYp
      ((contMDiffAt_localFrame_of_mem (I := I) ∞ e b j hp).mdifferentiableAt (by simp))).symm
  change _ = ((Matrix.gram ℝ (fun j => S j p))⁻¹ *ᵥ K p) i
  rw [hframe p hp, hpair, GramRegularity.gram_inv_mul_pairings]
theorem curvature_contMDiffAt {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    CMDiffAt ∞ (T% (curvature I X Y Z)) q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hXY := hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
  exact ((connection_contMDiffAt I hX (connection_contMDiffAt I hY hZ)).sub_section
    (connection_contMDiffAt I hY (connection_contMDiffAt I hX hZ))).sub_section
    (connection_contMDiffAt I hXY hZ)
end OMA.S_mo_473763
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem contMDiffAt_mlieBracket_vector {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    CMDiffAt ∞ (T% (mlieBracket I X Y)) q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  exact hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
theorem eventually_mdiffAt_vector {X : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) :
    ∀ᶠ p in 𝓝 q, MDiffAt (T% X) p := by
  have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
    (hX.of_le (by simp))
  exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
theorem eventually_mdiffAt_scalar {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) : ∀ᶠ p in 𝓝 q, MDiffAt f p := by
  have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
    (hf.of_le (by simp))
  exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
theorem eventually_mlieBracket_smul_right {X Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hZ : CMDiffAt ∞ (T% Z) q) :
    mlieBracket I X (f • Z) =ᶠ[𝓝 q]
      ((fun p => mvfderiv I f p (X p)) • Z + f • mlieBracket I X Z) := by
  letI : CompleteSpace E := finComplete ℝ E
  filter_upwards [eventually_mdiffAt_scalar I hf, eventually_mdiffAt_vector I hZ]
    with p hfp hZp
  exact mlieBracket_smul_right hfp hZp
theorem mlieBracket_nested_smul {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    mlieBracket I X (mlieBracket I Y (f • Z)) q =
      mvfderiv I (fun p => mvfderiv I f p (Y p)) q (X q) • Z q
      + mvfderiv I f q (Y q) • mlieBracket I X Z q
      + mvfderiv I f q (X q) • mlieBracket I Y Z q
      + f q • mlieBracket I X (mlieBracket I Y Z) q := by
  letI : CompleteSpace E := finComplete ℝ E
  have hDY := contMDiffAt_mvfderiv_apply_vector I hf hY
  have hYZ := contMDiffAt_mlieBracket_vector I hY hZ
  have he := eventually_mlieBracket_smul_right (X := Y) I hf hZ
  rw [EventuallyEq.rfl.mlieBracket_vectorField_eq he,
    mlieBracket_add_right
      ((hDY.smul_section hZ).mdifferentiableAt (by simp))
      ((hf.smul_section hYZ).mdifferentiableAt (by simp)),
    mlieBracket_smul_right (hDY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)),
    mlieBracket_smul_right (hf.mdifferentiableAt (by simp)) (hYZ.mdifferentiableAt (by simp))]
  abel
theorem mvfderiv_mlieBracket_smul {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    (mvfderiv I f q (mlieBracket I X Y q)) • Z q =
      (mvfderiv I (fun p => mvfderiv I f p (Y p)) q (X q)
       - mvfderiv I (fun p => mvfderiv I f p (X p)) q (Y q)) • Z q := by
  letI : CompleteSpace E := finComplete ℝ E
  haveI : IsManifold I (minSmoothness ℝ 3) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 3 M)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hJac := leibniz_identity_mlieBracket_apply
    (hX.of_le h2) (hY.of_le h2) ((hf.smul_section hZ).of_le h2)
  have hJacZ := leibniz_identity_mlieBracket_apply
    (hX.of_le h2) (hY.of_le h2) (hZ.of_le h2)
  rw [mlieBracket_nested_smul I hf hY hZ,
    mlieBracket_nested_smul I hf hX hZ,
    mlieBracket_smul_right (hf.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))]
      at hJac
  rw [hJacZ, smul_add] at hJac
  rw [sub_smul]
  linear_combination (norm := abel) -hJac
theorem mvfderiv_mlieBracket {X Y : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) :
    mvfderiv I f q (mlieBracket I X Y q) =
      mvfderiv I (fun p => mvfderiv I f p (Y p)) q (X q)
      - mvfderiv I (fun p => mvfderiv I f p (X p)) q (Y q) := by
  by_cases h : Subsingleton (Tan I q)
  · letI := h
    simp only [Subsingleton.elim (mlieBracket I X Y q) 0,
      Subsingleton.elim (X q) 0, Subsingleton.elim (Y q) 0, map_zero, sub_self]
  · haveI : Nontrivial (Tan I q) := not_subsingleton_iff_nontrivial.mp h
    obtain ⟨v, hv⟩ := exists_ne (0 : Tan I q)
    have he := mvfderiv_mlieBracket_smul I hf hX hY
      (FiberBundle.contMDiffAt_extend I E (k := ∞) v)
    rw [FiberBundle.extend_apply_self] at he
    exact (smul_left_injective ℝ hv) he
theorem mvfderiv_eq_of_eventuallyEq {f g : M → ℝ} {q : M}
    (h : f =ᶠ[𝓝 q] g) : mvfderiv I f q = mvfderiv I g q := by
  unfold mvfderiv
  rw [h.eq_of_nhds, h.mfderiv_eq]
theorem mvfderiv_mvfderiv_inner {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    mvfderiv I (fun p => mvfderiv I (fun r => inner ℝ (Z r) (W r)) p (Y p)) q (X q) =
      inner ℝ (connection I X (connection I Y Z) q) (W q)
      + inner ℝ (connection I Y Z q) (connection I X W q)
      + inner ℝ (connection I X Z q) (connection I Y W q)
      + inner ℝ (Z q) (connection I X (connection I Y W) q) := by
  have hYZ := connection_contMDiffAt I hY hZ
  have hYW := connection_contMDiffAt I hY hW
  have hpair₁ := (contMDiffAt_inner_vector I hYZ hW).mdifferentiableAt (by simp)
  have hpair₂ := (contMDiffAt_inner_vector I hZ hYW).mdifferentiableAt (by simp)
  have he : (fun p => mvfderiv I (fun r => inner ℝ (Z r) (W r)) p (Y p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (connection I Y Z p) (W p) + inner ℝ (Z p) (connection I Y W p)) := by
    filter_upwards [eventually_mdiffAt_vector I hY, eventually_mdiffAt_vector I hZ,
      eventually_mdiffAt_vector I hW] with p hYp hZp hWp
    exact connection_metric_compatible I hYp hZp hWp
  have heq : mvfderiv I (fun p => mvfderiv I (fun r => inner ℝ (Z r) (W r)) p (Y p)) q =
      mvfderiv I (fun p => inner ℝ (connection I Y Z p) (W p) +
        inner ℝ (Z p) (connection I Y W p)) q := by
    exact mvfderiv_eq_of_eventuallyEq I he
  rw [heq, mvfderiv_fun_add hpair₁ hpair₂, add_apply,
    connection_metric_compatible I (hX.mdifferentiableAt (by simp))
      (hYZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)),
    connection_metric_compatible I (hX.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp)) (hYW.mdifferentiableAt (by simp))]
  ring
theorem curvature_inner_skew_last {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    inner ℝ (curvature I X Y Z q) (W q) =
      -inner ℝ (Z q) (curvature I X Y W q) := by
  have hXY := contMDiffAt_mlieBracket_vector I hX hY
  have hcomm := mvfderiv_mlieBracket I (contMDiffAt_inner_vector I hZ hW) hX hY
  rw [connection_metric_compatible I (hXY.mdifferentiableAt (by simp))
    (hZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)),
    mvfderiv_mvfderiv_inner I hX hY hZ hW,
    mvfderiv_mvfderiv_inner I hY hX hZ hW] at hcomm
  simp only [curvature, inner_sub_left, inner_sub_right]
  linear_combination -hcomm
end OMA.S_mo_473763
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem koszul_congr_of_eventuallyEq
    {X X' Y Y' Z Z' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') (hZ : Z =ᶠ[𝓝 q] Z') :
    koszul I X Y Z q = koszul I X' Y' Z' q := by
  have hYZ : (fun p => inner ℝ (Y p) (Z p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (Y' p) (Z' p)) := by
    filter_upwards [hY, hZ] with p hp hq
    rw [hp, hq]
  have hZX : (fun p => inner ℝ (Z p) (X p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (Z' p) (X' p)) := by
    filter_upwards [hZ, hX] with p hp hq
    rw [hp, hq]
  have hXY : (fun p => inner ℝ (X p) (Y p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (X' p) (Y' p)) := by
    filter_upwards [hX, hY] with p hp hq
    rw [hp, hq]
  simp only [koszul, mvfderiv, hYZ.mfderiv_eq, hZX.mfderiv_eq, hXY.mfderiv_eq,
    hX.self_of_nhds, hY.self_of_nhds, hZ.self_of_nhds,
    hX.mlieBracket_vectorField_eq hZ, hY.mlieBracket_vectorField_eq hX,
    hZ.mlieBracket_vectorField_eq hY]
  rfl
theorem connection_congr_of_eventuallyEq {X X' Y Y' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') :
    connection I X Y q = connection I X' Y' q := by
  unfold connection
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact koszul_congr_of_eventuallyEq I hX hY (Filter.EventuallyEq.refl _ _)
theorem connection_eventuallyEq {X X' Y Y' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') :
    connection I X Y =ᶠ[𝓝 q] connection I X' Y' := by
  filter_upwards [hX.eventuallyEq_nhds, hY.eventuallyEq_nhds] with p hp hq
  exact connection_congr_of_eventuallyEq I hp hq
theorem curvature_congr_of_eventuallyEq
    {X X' Y Y' Z Z' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') (hZ : Z =ᶠ[𝓝 q] Z') :
    curvature I X Y Z q = curvature I X' Y' Z' q := by
  simp only [curvature,
    connection_congr_of_eventuallyEq I hX (connection_eventuallyEq I hY hZ),
    connection_congr_of_eventuallyEq I hY (connection_eventuallyEq I hX hZ),
    connection_congr_of_eventuallyEq I (hX.mlieBracket_vectorField hY) hZ]
theorem curvature_skew_left {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : MDiffAt (T% Z) q) :
    curvature I X Y Z q = -curvature I Y X Z q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hb := hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
  have hswap : mlieBracket I Y X = -mlieBracket I X Y := mlieBracket_swap
  unfold curvature
  rw [hswap, connection_neg_left I (hb.mdifferentiableAt (by simp)) hZ]
  abel
end OMA.S_mo_473763
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem connection_const_smul_left {X Y : Vector I M} {q : M} (a : ℝ)
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I (a • X) Y q = a • connection I X Y q :=
  (connection_tensorial_left I hY).smul (f := fun _ => a) mdifferentiableAt_const hX
theorem connection_const_smul_right {X Y : Vector I M} {q : M} (a : ℝ)
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I X (a • Y) q = a • connection I X Y q := by
  have he : ((fun _ : M => a) • Y : Vector I M) = a • Y := by ext x; rfl
  simpa only [he, mvfderiv_const, zero_apply, zero_smul, add_zero] using
    (connection_smul_right I hX hY (f := fun _ => a) mdifferentiableAt_const)
theorem curvature_add_first {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    curvature I (X + W) Y Z q = curvature I X Y Z q + curvature I W Y Z q := by
  have hC : connection I (X + W) Z =ᶠ[𝓝 q] connection I X Z + connection I W Z := by
    filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hW,
      eventually_mdiffAt_vector I hZ] with p hpX hpW hpZ
    exact (connection_tensorial_left I hpZ).add hpX hpW
  have hB : mlieBracket I (X + W) Y =ᶠ[𝓝 q] mlieBracket I X Y + mlieBracket I W Y := by
    filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hW] with p hpX hpW
    exact mlieBracket_add_left hpX hpW
  have hbX := (contMDiffAt_mlieBracket_vector I hX hY).mdifferentiableAt (by simp)
  have hbW := (contMDiffAt_mlieBracket_vector I hW hY).mdifferentiableAt (by simp)
  have hcX := (connection_contMDiffAt I hX hZ).mdifferentiableAt (by simp)
  have hcW := (connection_contMDiffAt I hW hZ).mdifferentiableAt (by simp)
  have hcYZ := (connection_contMDiffAt I hY hZ).mdifferentiableAt (by simp)
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have hw := hW.mdifferentiableAt (by simp)
  unfold curvature
  rw [(connection_tensorial_left I hcYZ).add hx hw,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (Filter.EventuallyEq.refl _ _) hC,
    connection_add_right I hy hcX hcW,
    connection_congr_of_eventuallyEq I (Y := Z) (Y' := Z) hB (Filter.EventuallyEq.refl _ _),
    (connection_tensorial_left I hz).add hbX hbW]
  abel
theorem curvature_smul_first {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I (f • X) Y Z q = f q • curvature I X Y Z q := by
  letI : CompleteSpace E := finComplete ℝ E
  let D : M → ℝ := fun p => mvfderiv I f p (Y p)
  have hD : CMDiffAt ∞ D q := contMDiffAt_mvfderiv_apply_vector I hf hY
  have hC : connection I (f • X) Z =ᶠ[𝓝 q] f • connection I X Z := by
    filter_upwards [eventually_mdiffAt_scalar I hf, eventually_mdiffAt_vector I hX,
      eventually_mdiffAt_vector I hZ] with p hfp hpX hpZ
    exact (connection_tensorial_left I hpZ).smul hfp hpX
  have hB : mlieBracket I (f • X) Y =ᶠ[𝓝 q]
      (-D) • X + f • mlieBracket I X Y := by
    filter_upwards [eventually_mdiffAt_scalar I hf, eventually_mdiffAt_vector I hX]
      with p hfp hpX
    exact mlieBracket_smul_left hfp hpX
  have hb := contMDiffAt_mlieBracket_vector I hX hY
  have hcXZ := connection_contMDiffAt I hX hZ
  have hcYZ := connection_contMDiffAt I hY hZ
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have hff := hf.mdifferentiableAt (by simp)
  have hd : MDiffAt (-D) q := by
    convert! hD.neg.mdifferentiableAt (by simp) using 1
  unfold curvature
  rw [(connection_tensorial_left I (hcYZ.mdifferentiableAt (by simp))).smul hff hx,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (EventuallyEq.refl _ _) hC,
    connection_smul_right I hy (hcXZ.mdifferentiableAt (by simp)) hff,
    connection_congr_of_eventuallyEq I (Y := Z) (Y' := Z) hB (EventuallyEq.refl _ _),
    (connection_tensorial_left I hz).add (hd.smul_section hx)
      (hff.smul_section (hb.mdifferentiableAt (by simp))),
    (connection_tensorial_left I hz).smul hd hx,
    (connection_tensorial_left I hz).smul hff (hb.mdifferentiableAt (by simp))]
  simp only [Pi.neg_apply, D, neg_smul, smul_sub]
  abel
theorem curvature_smul_second {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X (f • Y) Z q = f q • curvature I X Y Z q := by
  rw [curvature_skew_left I hX (hf.smul_section hY) (hZ.mdifferentiableAt (by simp)),
    curvature_smul_first I hf hY hX hZ,
    curvature_skew_left I hY hX (hZ.mdifferentiableAt (by simp))]
  simp
theorem curvature_smul_third {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y (f • Z) q = f q • curvature I X Y Z q := by
  apply ext_inner_right ℝ
  intro w
  let W : Vector I M := extend E w
  have hw : W q = w := extend_apply_self E w
  have hW : CMDiffAt ∞ (T% W) q := contMDiffAt_extend I E w
  rw [← hw, curvature_inner_skew_last I hX hY (hf.smul_section hZ) hW,
    real_inner_smul_left, curvature_inner_skew_last I hX hY hZ hW]
  simp only [Pi.smul_apply', real_inner_smul_left]
  ring
theorem curvature_add_second {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    curvature I X (Y + W) Z q = curvature I X Y Z q + curvature I X W Z q := by
  rw [curvature_skew_left I hX (hY.add_section hW) (hZ.mdifferentiableAt (by simp)),
    curvature_add_first I hY hX hZ hW,
    curvature_skew_left I hY hX (hZ.mdifferentiableAt (by simp)),
    curvature_skew_left I hW hX (hZ.mdifferentiableAt (by simp))]
  abel
theorem curvature_add_third {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    curvature I X Y (Z + W) q = curvature I X Y Z q + curvature I X Y W q := by
  have hCX : connection I X (Z + W) =ᶠ[𝓝 q] connection I X Z + connection I X W := by
    filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hZ,
      eventually_mdiffAt_vector I hW] with p hpX hpZ hpW
    exact connection_add_right I hpX hpZ hpW
  have hCY : connection I Y (Z + W) =ᶠ[𝓝 q] connection I Y Z + connection I Y W := by
    filter_upwards [eventually_mdiffAt_vector I hY, eventually_mdiffAt_vector I hZ,
      eventually_mdiffAt_vector I hW] with p hpY hpZ hpW
    exact connection_add_right I hpY hpZ hpW
  have hb := (contMDiffAt_mlieBracket_vector I hX hY).mdifferentiableAt (by simp)
  have hcXZ := (connection_contMDiffAt I hX hZ).mdifferentiableAt (by simp)
  have hcXW := (connection_contMDiffAt I hX hW).mdifferentiableAt (by simp)
  have hcYZ := (connection_contMDiffAt I hY hZ).mdifferentiableAt (by simp)
  have hcYW := (connection_contMDiffAt I hY hW).mdifferentiableAt (by simp)
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have hw := hW.mdifferentiableAt (by simp)
  unfold curvature
  rw [connection_congr_of_eventuallyEq I (X := X) (X' := X) (Filter.EventuallyEq.refl _ _) hCY,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (Filter.EventuallyEq.refl _ _) hCX,
    connection_add_right I hx hcYZ hcYW,
    connection_add_right I hy hcXZ hcXW,
    connection_add_right I hb hz hw]
  abel
end OMA.S_mo_473763
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem tangent_extend_add_eventually {q : M} (u v : Tan I q) :
    (extend E (u + v) : Vector I M) =ᶠ[𝓝 q]
      (extend E u : Vector I M) + (extend E v : Vector I M) := by
  let e := trivializationAt E (Tan I : M → Type _) q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
  change (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) (u + v)) =
    (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) u) +
    (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) v)
  simp only [map_add]
theorem tangent_extend_smul_eventually {q : M} (c : ℝ) (v : Tan I q) :
    (extend E (c • v) : Vector I M) =ᶠ[𝓝 q] c • (extend E v : Vector I M) := by
  let e := trivializationAt E (Tan I : M → Type _) q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
  change (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) (c • v)) =
    c • (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) v)
  simp only [map_smul]
end OMA.S_mo_473763
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
section Tangent
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
def curvatureAt (q : M) (u v w : Tan I q) : Tan I q :=
  curvature I (extend E u) (extend E v) (extend E w) q
theorem curvatureAt_add_first {q : M} (u u' v w : Tan I q) :
    curvatureAt I q (u + u') v w = curvatureAt I q u v w + curvatureAt I q u' v w := by
  unfold curvatureAt
  trans curvature I ((extend E u : Vector I M) + extend E u') (extend E v) (extend E w) q
  · exact curvature_congr_of_eventuallyEq I (tangent_extend_add_eventually I u u')
      (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
  · exact curvature_add_first I (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
      (contMDiffAt_extend I E w) (contMDiffAt_extend I E u')
theorem curvatureAt_smul_first {q : M} (c : ℝ) (u v w : Tan I q) :
    curvatureAt I q (c • u) v w = c • curvatureAt I q u v w := by
  unfold curvatureAt
  trans curvature I (c • (extend E u : Vector I M)) (extend E v) (extend E w) q
  · exact curvature_congr_of_eventuallyEq I (tangent_extend_smul_eventually I c u)
      (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
  · exact curvature_smul_first I (f := fun _ => c) contMDiffAt_const (contMDiffAt_extend I E u)
      (contMDiffAt_extend I E v) (contMDiffAt_extend I E w)
theorem curvatureAt_add_second {q : M} (u v v' w : Tan I q) :
    curvatureAt I q u (v + v') w = curvatureAt I q u v w + curvatureAt I q u v' w := by
  unfold curvatureAt
  trans curvature I (extend E u) ((extend E v : Vector I M) + extend E v') (extend E w) q
  · exact curvature_congr_of_eventuallyEq I (EventuallyEq.refl _ _)
      (tangent_extend_add_eventually I v v') (EventuallyEq.refl _ _)
  · exact curvature_add_second I (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
      (contMDiffAt_extend I E w) (contMDiffAt_extend I E v')
theorem curvatureAt_smul_second {q : M} (c : ℝ) (u v w : Tan I q) :
    curvatureAt I q u (c • v) w = c • curvatureAt I q u v w := by
  unfold curvatureAt
  trans curvature I (extend E u) (c • (extend E v : Vector I M)) (extend E w) q
  · exact curvature_congr_of_eventuallyEq I (EventuallyEq.refl _ _)
      (tangent_extend_smul_eventually I c v) (EventuallyEq.refl _ _)
  · exact curvature_smul_second I (f := fun _ => c) contMDiffAt_const (contMDiffAt_extend I E u)
      (contMDiffAt_extend I E v) (contMDiffAt_extend I E w)
theorem curvatureAt_add_third {q : M} (u v w w' : Tan I q) :
    curvatureAt I q u v (w + w') = curvatureAt I q u v w + curvatureAt I q u v w' := by
  unfold curvatureAt
  trans curvature I (extend E u) (extend E v) ((extend E w : Vector I M) + extend E w') q
  · exact curvature_congr_of_eventuallyEq I (EventuallyEq.refl _ _)
      (EventuallyEq.refl _ _) (tangent_extend_add_eventually I w w')
  · exact curvature_add_third I (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
      (contMDiffAt_extend I E w) (contMDiffAt_extend I E w')
theorem curvatureAt_smul_third {q : M} (c : ℝ) (u v w : Tan I q) :
    curvatureAt I q u v (c • w) = c • curvatureAt I q u v w := by
  unfold curvatureAt
  trans curvature I (extend E u) (extend E v) (c • (extend E w : Vector I M)) q
  · exact curvature_congr_of_eventuallyEq I (EventuallyEq.refl _ _)
      (EventuallyEq.refl _ _) (tangent_extend_smul_eventually I c w)
  · exact curvature_smul_third I (f := fun _ => c) contMDiffAt_const (contMDiffAt_extend I E u)
      (contMDiffAt_extend I E v) (contMDiffAt_extend I E w)
def curvatureAtLinear (q : M) :
    Tan I q →ₗ[ℝ] Tan I q →ₗ[ℝ] Tan I q →ₗ[ℝ] Tan I q where
  toFun u :=
    { toFun := fun v =>
        { toFun := curvatureAt I q u v
          map_add' := curvatureAt_add_third I u v
          map_smul' := fun c w => curvatureAt_smul_third I c u v w }
      map_add' := by intro v v'; ext w; exact curvatureAt_add_second I u v v' w
      map_smul' := by intro c v; ext w; exact curvatureAt_smul_second I c u v w }
  map_add' := by intro u u'; ext v w; exact curvatureAt_add_first I u u' v w
  map_smul' := by intro c u; ext v w; exact curvatureAt_smul_first I c u v w
@[simp]
theorem curvatureAtLinear_apply (q : M) (u v w : Tan I q) :
    curvatureAtLinear I q u v w = curvature I (extend E u) (extend E v) (extend E w) q := rfl
end Tangent
section LinearAlgebra
variable {V : Type*} [NormedAdd V] [InnerProductSpace ℝ V]
def spaceFormCurvatureLinear (κ : ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V where
  toFun u :=
    { toFun := fun v =>
        { toFun := fun w => κ • (inner ℝ v w • u - inner ℝ u w • v)
          map_add' := by intro w w'; simp [inner_add_right, add_smul, smul_add] <;> module
          map_smul' := by intro c w; simp [real_inner_smul_right, smul_sub, mul_smul] <;> module }
      map_add' := by intro v v'; ext w; simp [inner_add_left, add_smul, smul_add] <;> module
      map_smul' := by intro c v; ext w; simp [real_inner_smul_left, smul_sub, mul_smul] <;> module }
  map_add' := by intro u u'; ext v w; simp [inner_add_left, add_smul, smul_add] <;> module
  map_smul' := by intro c u; ext v w; simp [real_inner_smul_left, smul_sub, mul_smul] <;> module
@[simp]
theorem spaceFormCurvatureLinear_apply (κ : ℝ) (u v w : V) :
    spaceFormCurvatureLinear κ u v w = κ • (inner ℝ v w • u - inner ℝ u w • v) := rfl
theorem trilinear_eq_of_orthonormal_components {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V)
    {R S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V}
    (h : ∀ i j k l, inner ℝ (R (b i) (b j) (b k)) (b l) =
      inner ℝ (S (b i) (b j) (b k)) (b l)) : R = S := by
  apply b.toBasis.ext
  intro i
  apply b.toBasis.ext
  intro j
  apply b.toBasis.ext
  intro k
  apply b.repr.injective
  ext l
  simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm,
    OrthonormalBasis.coe_toBasis] using h i j k l
theorem spaceFormCurvatureLinear_components {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ V) (κ : ℝ) (i j k l : ι) :
    inner ℝ (spaceFormCurvatureLinear κ (b i) (b j) (b k)) (b l) =
      κ * ((if j = k then (1 : ℝ) else 0) * (if i = l then (1 : ℝ) else 0)
        - (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0)) := by
  simp only [spaceFormCurvatureLinear_apply, inner_sub_left, real_inner_smul_left,
    b.inner_eq_ite]
end LinearAlgebra
section TangentConsequence
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem curvature_eq_spaceForm_of_components {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : M) (b : OrthonormalBasis ι ℝ (Tan I q)) (κ : ℝ)
    (h : ∀ i j k l,
      inner ℝ (curvature I (extend E (b i)) (extend E (b j)) (extend E (b k)) q) (b l) =
        κ * ((if j = k then (1 : ℝ) else 0) * (if i = l then (1 : ℝ) else 0)
          - (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0)))
    (u v w : Tan I q) :
    curvature I (extend E u) (extend E v) (extend E w) q =
      κ • (inner ℝ v w • u - inner ℝ u w • v) := by
  have he : curvatureAtLinear I q = spaceFormCurvatureLinear κ := by
    apply trilinear_eq_of_orthonormal_components b
    intro i j k l
    rw [curvatureAtLinear_apply, spaceFormCurvatureLinear_components]
    exact h i j k l
  change curvatureAtLinear I q u v w = spaceFormCurvatureLinear κ u v w
  rw [he]
end TangentConsequence
end OMA.S_mo_473763
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
def stdOrthonormalBasisThree (hdim : finRank ℝ E = 3) (q : M) :
    OrthonormalBasis (Fin 3) ℝ (Tan I q) :=
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  (stdOrthonormalBasis ℝ (Tan I q)).reindex
    (finCongr (show finRank ℝ (Tan I q) = 3 from hdim))
theorem ricci_eq_sum_std_three (hdim : finRank ℝ E = 3)
    (q : M) (u v : Tan I q) :
    ricci I q u v = ∑ i : Fin 3,
      inner ℝ (stdOrthonormalBasisThree I hdim q i)
        (curvature I (extend E (stdOrthonormalBasisThree I hdim q i))
          (extend E u) (extend E v) q) := by
  classical
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  unfold ricci stdOrthonormalBasisThree
  simp only [OrthonormalBasis.reindex_apply]
  exact ((finCongr (show finRank ℝ (Tan I q) = 3 from hdim)).symm.sum_comp
    (fun i => inner ℝ (stdOrthonormalBasis ℝ (Tan I q) i)
      (curvature I (extend E (stdOrthonormalBasis ℝ (Tan I q) i))
        (extend E u) (extend E v) q))).symm
theorem einstein_components_std_three (hdim : finRank ℝ E = 3)
    (c : ℝ)
    (hc : ∀ (q : M) (u v : Tan I q), ricci I q u v = c * inner ℝ u v)
    (q : M) :
    ∀ i j k l : Fin 3,
      inner ℝ
        (curvature I (extend E (stdOrthonormalBasisThree I hdim q i))
          (extend E (stdOrthonormalBasisThree I hdim q j))
          (extend E (stdOrthonormalBasisThree I hdim q k)) q)
        (stdOrthonormalBasisThree I hdim q l) = (c / 2) *
          ((if j = k then 1 else 0) * (if i = l then 1 else 0) -
           (if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
  let b := stdOrthonormalBasisThree I hdim q
  let R := fun i j k l : Fin 3 =>
    inner ℝ (curvature I (extend E (b i)) (extend E (b j)) (extend E (b k)) q) (b l)
  have hs (i : Fin 3) : CMDiffAt ∞ (T% (extend E (b i))) q :=
    FiberBundle.contMDiffAt_extend I E (k := ∞) (b i)
  have hfirst : ∀ i j k l, R i j k l = -R j i k l := by
    intro i j k l
    dsimp only [R]
    rw [curvature_skew_left I (hs i) (hs j) ((hs k).mdifferentiableAt (by simp)),
      inner_neg_left]
  have hlast : ∀ i j k l, R i j k l = -R i j l k := by
    intro i j k l
    have h := curvature_inner_skew_last I (hs i) (hs j) (hs k) (hs l)
    rw [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self] at h
    exact h.trans (congrArg Neg.neg (real_inner_comm _ _))
  have hr : ∀ j k, (∑ i : Fin 3, R i j k i) = c * (if j = k then 1 else 0) := by
    intro j k
    calc
      (∑ i : Fin 3, R i j k i) = ricci I q (b j) (b k) := by
        rw [ricci_eq_sum_std_three I hdim]
        apply Finset.sum_congr rfl
        intro i hi
        exact real_inner_comm _ _
      _ = c * inner ℝ (b j) (b k) := hc q (b j) (b k)
      _ = c * (if j = k then 1 else 0) := by rw [b.inner_eq_ite]
  exact OMA.CurvatureAlgebra3.einstein_components R c hfirst hlast hr
end OMA.S_mo_473763
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem hasConstantCurvatureTensor_of_ricci_eq
    (hdim : finRank ℝ E = 3) (c : ℝ)
    (hc : ∀ (q : M) (u v : Tan I q),
      ricci I q u v = c * inner ℝ u v) :
    HasConstantCurvatureTensor (M := M) I (c / 2) := by
  intro q u v w
  exact curvature_eq_spaceForm_of_components I q
    (stdOrthonormalBasisThree I hdim q) (c / 2)
    (einstein_components_std_three I hdim c hc q) u v w
end OMA.S_mo_473763
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
variable {A : Type*} [AddCommGroup A] [Module ℝ A]
structure SmoothTensorialAt (Φ : Vector I M → A) (q : M) : Prop where
  smul : ∀ {f : M → ℝ} {X : Vector I M},
    CMDiffAt ∞ f q → CMDiffAt ∞ (T% X) q → Φ (f • X) = f q • Φ X
  add : ∀ {X Y : Vector I M},
    CMDiffAt ∞ (T% X) q → CMDiffAt ∞ (T% Y) q → Φ (X + Y) = Φ X + Φ Y
namespace SmoothTensorialAt
variable {I} {Φ : Vector I M → A} {q : M}
theorem «local» (hΦ : SmoothTensorialAt I Φ q) {X Y : Vector I M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hXY : X =ᶠ[𝓝 q] Y) : Φ X = Φ Y := by
  classical
  let ψ : M → ℝ := fun p => if X p = Y p then 1 else 0
  have hψq : ψ q = 1 := by simp [ψ, hXY.self_of_nhds]
  have hψ : CMDiffAt ∞ ψ q := by
    apply (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hXY] with p hp
    simp [ψ, hp]
  have he : ψ • X = ψ • Y := by
    funext p
    simp only [Pi.smul_apply', ψ]
    split_ifs with hp <;> simp [hp]
  calc
    Φ X = Φ (ψ • X) := by rw [hΦ.smul hψ hX, hψq, one_smul]
    _ = Φ (ψ • Y) := by rw [he]
    _ = Φ Y := by rw [hΦ.smul hψ hY, hψq, one_smul]
theorem zero (hΦ : SmoothTensorialAt I Φ q) : Φ 0 = 0 := by
  have h0 : CMDiffAt ∞ (T% (0 : Vector I M)) q := contMDiffAt_zeroSection ..
  calc
    Φ 0 = Φ ((0 : M → ℝ) • (0 : Vector I M)) := by simp
    _ = (0 : M → ℝ) q • Φ 0 := hΦ.smul contMDiffAt_const h0
    _ = 0 := by simp
theorem sum (hΦ : SmoothTensorialAt I Φ q) {ι : Type*} {s : Finset ι}
    (X : ι → Vector I M) (hX : ∀ i ∈ s, CMDiffAt ∞ (T% (X i)) q) :
    Φ (fun p => ∑ i ∈ s, X i p) = ∑ i ∈ s, Φ (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hΦ.zero
  | insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hX
    simp only [Finset.sum_insert ha, ← ih hX.2]
    exact hΦ.add hX.1 (ContMDiffAt.sum_section hX.2)
theorem pointwise (hΦ : SmoothTensorialAt I Φ q) {X Y : Vector I M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hXY : X q = Y q) : Φ X = Φ Y := by
  let t := trivializationAt E (Tan I : M → Type _) q
  have hq : q ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  let b := Module.Basis.ofVectorSpace ℝ E
  let S := t.localFrame b
  let c := t.localFrameCoeff I b
  have hS (i) : CMDiffAt ∞ (T% (S i)) q :=
    contMDiffAt_localFrame_of_mem ∞ t b i hq
  have hc {Z : Vector I M} (hZ : CMDiffAt ∞ (T% Z) q) (i) :
      CMDiffAt ∞ (LinearMap.piApply (c i) Z) q :=
    contMDiffAt_localFrameCoeff b hq hZ i
  have hΦeq {Z : Vector I M} (hZ : CMDiffAt ∞ (T% Z) q) :
      Φ Z = Φ (fun p => ∑ i, c i p (Z p) • S i p) :=
    hΦ.local hZ
      (ContMDiffAt.sum_section fun i _ => (hc hZ i).smul_section (hS i))
      (t.eventually_eq_localFrame_sum_coeff_smul b hq)
  rw [hΦeq hX, hΦeq hY, hΦ.sum, hΦ.sum]
  · apply Finset.sum_congr rfl
    intro i hi
    calc
      Φ ((LinearMap.piApply (c i) X) • S i) = c i q (X q) • Φ (S i) :=
        hΦ.smul (hc hX i) (hS i)
      _ = c i q (Y q) • Φ (S i) := by rw [hXY]
      _ = Φ ((LinearMap.piApply (c i) Y) • S i) :=
        (hΦ.smul (hc hY i) (hS i)).symm
  · exact fun i _ => (hc hY i).smul_section (hS i)
  · exact fun i _ => (hc hX i).smul_section (hS i)
end SmoothTensorialAt
theorem curvature_smoothTensorial_first {Y Z : Vector I M} {q : M}
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    SmoothTensorialAt I (fun X => curvature I X Y Z q) q where
  smul hf hX := curvature_smul_first I hf hX hY hZ
  add hX hW := curvature_add_first I hX hY hZ hW
theorem curvature_smoothTensorial_second {X Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    SmoothTensorialAt I (fun Y => curvature I X Y Z q) q where
  smul hf hY := curvature_smul_second I hf hX hY hZ
  add hY hW := curvature_add_second I hX hY hZ hW
theorem curvature_smoothTensorial_third {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    SmoothTensorialAt I (fun Z => curvature I X Y Z q) q where
  smul hf hZ := curvature_smul_third I hf hX hY hZ
  add hZ hW := curvature_add_third I hX hY hZ hW
theorem curvature_congr_pointwise {X X' Y Y' Z Z' : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hX' : CMDiffAt ∞ (T% X') q)
    (hY : CMDiffAt ∞ (T% Y) q) (hY' : CMDiffAt ∞ (T% Y') q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hZ' : CMDiffAt ∞ (T% Z') q)
    (heX : X q = X' q) (heY : Y q = Y' q) (heZ : Z q = Z' q) :
    curvature I X Y Z q = curvature I X' Y' Z' q := by
  trans curvature I X' Y Z q
  · exact (curvature_smoothTensorial_first I hY hZ).pointwise hX hX' heX
  trans curvature I X' Y' Z q
  · exact (curvature_smoothTensorial_second I hX' hZ).pointwise hY hY' heY
  · exact (curvature_smoothTensorial_third I hX' hY').pointwise hZ hZ' heZ
theorem curvature_eq_extend {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y Z q =
      curvature I (extend E (X q)) (extend E (Y q)) (extend E (Z q)) q := by
  apply curvature_congr_pointwise I hX (contMDiffAt_extend I E (X q))
    hY (contMDiffAt_extend I E (Y q)) hZ (contMDiffAt_extend I E (Z q)) <;>
    simp only [extend_apply_self]
theorem HasConstantCurvatureTensor.apply_fields {κ : ℝ}
    (hκ : HasConstantCurvatureTensor (M := M) I κ)
    {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y Z q =
      κ • (inner ℝ (Y q) (Z q) • X q - inner ℝ (X q) (Z q) • Y q) := by
  rw [curvature_eq_extend I hX hY hZ]
  exact hκ q (X q) (Y q) (Z q)
end OMA.S_mo_473763
noncomputable section
noncomputable section
noncomputable section
end
noncomputable section
end
noncomputable section
noncomputable section
end
noncomputable section
end
noncomputable section
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
section
noncomputable section
open scoped ContDiff
local instance (priority := 1001) {G : Type*} [NormedAdd G] :
    AddCommGroup G := NormedAddCommGroup.toAddCommGroup

local instance (priority := 1001) {G : Type*} [AddCommGroup G] :
    AddCommMonoid G := AddCommGroup.toAddCommMonoid
end
end
section
noncomputable section
open Set
open scoped NNReal
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
end
end
section
noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology Interval ContDiff
end
end
section
noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology Interval ContDiff
end
end
section
noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology Interval ContDiff
end
end
section
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
end
end
section
noncomputable section
open Set Filter
open scoped Topology
end
end
section
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
end
end
section
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
end
end
section
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
end
end
section
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
end
end
section
noncomputable section
namespace OMA.LocalFrameRegularity
open Bundle FiberBundle Set Filter Topology
open OMA.S_mo_473763
open scoped BigOperators Bundle Manifold ContDiff Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
  {ι : Type*} [Fintype ι]
  {S : ι → Vector I M} {Y : Vector I M} {U : Set M} {q : M}
theorem contMDiffAt_coeff
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U) (hq : q ∈ U)
    (hY : CMDiffAt ∞ (T% Y) q) (i : ι) :
    CMDiffAt ∞ (fun p => hS.coeff i p (Y p)) q := by
  classical
  let G : M → Matrix ι ι ℝ := fun p => Matrix.gram ℝ (fun j => S j p)
  let K : M → ι → ℝ := fun p j => inner ℝ (Y p) (S j p)
  have hSq (j : ι) : CMDiffAt ∞ (T% (S j)) q := hS.contMDiffAt hU hq j
  have hG : ∀ j k, CMDiffAt ∞ (fun p => G p j k) q :=
    fun j k => contMDiffAt_inner_vector I (hSq j) (hSq k)
  have hK : ∀ j, CMDiffAt ∞ (fun p => K p j) q :=
    fun j => contMDiffAt_inner_vector I hY (hSq j)
  have hdet : (G q).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hS.linearIndependent hq)
  have hsol : CMDiffAt ∞ (fun p => ((G p)⁻¹ *ᵥ K p) i) q := by
    change CMDiffAt ∞ (fun p => ∑ j, (G p)⁻¹ i j * K p j) q
    exact ContMDiffAt.sum fun j _ =>
      (GramRegularity.contMDiffAt_inverse hG hdet i j).mul (hK j)
  apply hsol.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hq] with p hp
  rw [hS.coeff_apply_of_mem hp Y i]
  have hpair := GramRegularity.gram_inv_mul_pairings (hS.toBasisAt hp) (Y p)
  simpa only [G, K, Matrix.gram, IsLocalFrameOn.toBasisAt_coe] using (congrFun hpair i).symm
theorem contMDiffAt_connection_coeff
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U) (hq : q ∈ U)
    (i j k : ι) :
    CMDiffAt ∞ (fun p => hS.coeff k p (connection I (S i) (S j) p)) q :=
  contMDiffAt_coeff I hS hU hq
    (connection_contMDiffAt I (hS.contMDiffAt hU hq i) (hS.contMDiffAt hU hq j)) k
variable {C : Type*} [NormedAdd C] [NSpace ℝ C]
theorem contDiff_connection_coeff_comp
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    (q : C → M) (hq : ContMDiff 𝓘(ℝ, C) I ∞ q)
    (himage : ∀ x, q x ∈ U) (i j k : ι) :
    ContDiff ℝ ∞ (fun x => hS.coeff k (q x) (connection I (S i) (S j) (q x))) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contMDiffAt_connection_coeff I hS hU (himage x) i j k).comp x (hq x)).contDiffAt
theorem contDiff_metric_coeff_comp
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    (q : C → M) (hq : ContMDiff 𝓘(ℝ, C) I ∞ q)
    (himage : ∀ x, q x ∈ U) (i j : ι) :
    ContDiff ℝ ∞ (fun x => inner ℝ (S i (q x)) (S j (q x))) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contMDiffAt_inner_vector I (hS.contMDiffAt hU (himage x) i)
    (hS.contMDiffAt hU (himage x) j)).comp x (hq x)).contDiffAt
end OMA.LocalFrameRegularity
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem connection_sum_right {ι : Type*} (s : Finset ι)
    (Y : ι → Vector I M) {X : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q)
    (hY : ∀ i ∈ s, MDiffAt (T% (Y i)) q) :
    connection I X (fun p => ∑ i ∈ s, Y i p) q =
      ∑ i ∈ s, connection I X (Y i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using connection_zero_right I hX
  | insert i s hi ih =>
      have hYi := hY i (Finset.mem_insert_self i s)
      have hYs : ∀ j ∈ s, MDiffAt (T% (Y j)) q :=
        fun j hj => hY j (Finset.mem_insert_of_mem hj)
      have hsum : MDiffAt (T% (fun p => ∑ j ∈ s, Y j p)) q :=
        MDifferentiableAt.sum_section hYs
      simp only [Finset.sum_insert hi]
      simpa only [Pi.add_def, ih hYs] using connection_add_right I hX hYi hsum
variable {ι : Type*} [Fintype ι]
theorem connection_eq_sum_frame_of_coeff_differentiable
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U)
    {X Y : Vector I M} (hX : MDiffAt (T% X) q)
    (hcoeff : ∀ i, MDiffAt (fun p => hS.coeff i p (Y p)) q) :
    connection I X Y q = ∑ i, (
      (hS.coeff i q (Y q)) • connection I X (S i) q +
        (mvfderiv I (fun p => hS.coeff i p (Y p)) q (X q)) • S i q) := by
  let c : ι → M → ℝ := fun i p => hS.coeff i p (Y p)
  have hSd : ∀ i, MDiffAt (T% (S i)) q :=
    fun i => (hS.contMDiffAt hU hq i).mdifferentiableAt (by simp)
  have hc : ∀ i, MDiffAt (c i) q := hcoeff
  have hsmul : ∀ i, MDiffAt (T% (c i • S i)) q :=
    fun i => (hc i).smul_section (hSd i)
  have hdecomp : Y =ᶠ[𝓝 q] (fun p => ∑ i, c i p • S i p) :=
    hS.eventually_eq_sum_coeff_smul Y (hU.mem_nhds hq)
  calc
    connection I X Y q = connection I X (fun p => ∑ i, c i p • S i p) q :=
      connection_congr_of_eventuallyEq I (Filter.EventuallyEq.refl _ _) hdecomp
    _ = ∑ i, connection I X (c i • S i) q :=
      connection_sum_right I Finset.univ (fun i => c i • S i) hX
        (fun i _ => hsmul i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact connection_smul_right I hX (hSd i) (hc i)
open scoped Classical in
theorem localFrame_coeff_self
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    {q : M} (hq : q ∈ U) (k j : ι) :
    hS.coeff k q (S j q) = if j = k then 1 else 0 := by
  classical
  rw [hS.coeff_apply_of_mem hq (S j) k, ← hS.toBasisAt_coe hq j,
    Module.Basis.repr_self]
  exact Finsupp.single_apply
theorem connection_coeff_of_coeff_differentiable
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U)
    {X Y : Vector I M} (hX : MDiffAt (T% X) q)
    (hcoeff : ∀ i, MDiffAt (fun p => hS.coeff i p (Y p)) q) (k : ι) :
    hS.coeff k q (connection I X Y q) =
      mvfderiv I (fun p => hS.coeff k p (Y p)) q (X q) +
        ∑ j, hS.coeff k q (connection I X (S j) q) * hS.coeff j q (Y q) := by
  classical
  rw [connection_eq_sum_frame_of_coeff_differentiable I hS hU hq hX hcoeff,
    map_sum]
  simp only [map_add, map_smul, smul_eq_mul, localFrame_coeff_self I hS hq,
    Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _
theorem connection_coeff_in_localFrame
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U)
    {X Y : Vector I M} (hX : MDiffAt (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (k : ι) :
    hS.coeff k q (connection I X Y q) =
      mvfderiv I (fun p => hS.coeff k p (Y p)) q (X q) +
        ∑ j, hS.coeff k q (connection I X (S j) q) * hS.coeff j q (Y q) := by
  apply connection_coeff_of_coeff_differentiable I hS hU hq hX
  intro i
  exact (OMA.LocalFrameRegularity.contMDiffAt_coeff I hS hU hq hY i).mdifferentiableAt
    (by simp)
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M => Tan I x)]
  [SmoothMetric I ∞ E (fun x : M => Tan I x)]
  {ι ι' : Type*} [Fintype ι] [Fintype ι']
theorem contMDiffAt_localFrame_transition
    {S : ι → Vector I M} {T : ι' → Vector I M} {U V : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hT : IsLocalFrameOn I E ∞ T V)
    (hU : IsOpen U) (hV : IsOpen V) {q : M}
    (hqU : q ∈ U) (hqV : q ∈ V) (a : ι) (j : ι') :
    CMDiffAt ∞ (fun p => hS.coeff a p (T j p)) q :=
  OMA.LocalFrameRegularity.contMDiffAt_coeff I hS hU hqU
    (hT.contMDiffAt hV hqV j) a
theorem connection_coeff_change_of_localFrame
    {S : ι → Vector I M} {T : ι' → Vector I M} {U V : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hT : IsLocalFrameOn I E ∞ T V)
    (hU : IsOpen U) (hV : IsOpen V) {q : M}
    (hqU : q ∈ U) (hqV : q ∈ V)
    {X : Vector I M} (hX : MDiffAt (T% X) q) (a : ι) (j : ι') :
    mvfderiv I (fun p => hS.coeff a p (T j p)) q (X q) +
        (∑ b, hS.coeff a q (connection I X (S b) q) *
          hS.coeff b q (T j q)) =
      ∑ b, hS.coeff a q (T b q) *
        hT.coeff b q (connection I X (T j) q) := by
  calc
    _ = hS.coeff a q (connection I X (T j) q) :=
      (connection_coeff_in_localFrame I hS hU hqU hX
        (hT.contMDiffAt hV hqV j) a).symm
    _ = ∑ b, hS.coeff a q (T b q) *
        hT.coeff b q (connection I X (T j) q) := by
      have h := congrArg (hS.coeff a q)
        (hT.coeff_sum_eq (connection I X (T j)) hqV)
      simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.LocalFrameRegularity
open Bundle FiberBundle Set Filter Topology
open scoped Bundle Manifold ContDiff
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  {C : Type*} [NormedAdd C] [NSpace ℝ C]
theorem fderiv_scalar_comp
    {f : M → ℝ} {q : C → M} {x : C}
    (hf : MfDiffAt I 𝓘(ℝ, ℝ) f (q x))
    (hq : MfDiffAt 𝓘(ℝ, C) I q x) (u : C) :
    fderiv ℝ (fun y => f (q y)) x u =
      mvfderiv I f (q x) (mfderiv 𝓘(ℝ, C) I q x u) := by
  have h := mvfderiv_comp_apply x hf hq u
  have hm : mvfderiv 𝓘(ℝ, C) (fun y => f (q y)) x u =
      fderiv ℝ (fun y => f (q y)) x u := by
    change mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℝ) (fun y => f (q y)) x u = _
    rw [mfderiv_eq_fderiv]
    rfl
  exact hm.symm.trans h
theorem fderiv_scalar_comp_of_mfderiv_eq
    {f : M → ℝ} {q : C → M} {x : C}
    (hf : MfDiffAt I 𝓘(ℝ, ℝ) f (q x))
    (hq : MfDiffAt 𝓘(ℝ, C) I q x)
    (u : C) (v : Tan I (q x))
    (hdir : mfderiv 𝓘(ℝ, C) I q x u = v) :
    fderiv ℝ (fun y => f (q y)) x u = mvfderiv I f (q x) v := by
  rw [fderiv_scalar_comp I hf hq u, hdir]
end OMA.LocalFrameRegularity
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M => Tan I x)]
  [SmoothMetric I ∞ E (fun x : M => Tan I x)]
  {ι : Type*} [Fintype ι]
theorem connection_coeff_symm_of_commuting
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U) (i j k : ι)
    (hcomm : mlieBracket I (S i) (S j) q = 0) :
    hS.coeff k q (connection I (S i) (S j) q) =
      hS.coeff k q (connection I (S j) (S i) q) := by
  have h := connection_torsion_free I
    ((hS.contMDiffAt hU hq i).mdifferentiableAt (by simp))
    ((hS.contMDiffAt hU hq j).mdifferentiableAt (by simp))
  rw [hcomm] at h
  rw [sub_eq_zero.mp h]
theorem metric_coeff_deriv
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U) (i j l : ι) :
    mvfderiv I (fun p => inner ℝ (S j p) (S l p)) q (S i q) =
      (∑ m, hS.coeff m q (connection I (S i) (S j) q) *
        inner ℝ (S m q) (S l q)) +
      ∑ m, hS.coeff m q (connection I (S i) (S l) q) *
        inner ℝ (S j q) (S m q) := by
  have hd (a : ι) := (hS.contMDiffAt hU hq a).mdifferentiableAt (by simp)
  rw [connection_metric_compatible I (hd i) (hd j) (hd l)]
  conv_lhs =>
    rw [hS.coeff_sum_eq (connection I (S i) (S j)) hq,
      hS.coeff_sum_eq (connection I (S i) (S l)) hq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
theorem curvature_coeff_of_commuting
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U) (i j l k : ι)
    (hcomm : mlieBracket I (S i) (S j) q = 0) :
    hS.coeff k q (curvature I (S i) (S j) (S l) q) =
      mvfderiv I (fun p => hS.coeff k p (connection I (S j) (S l) p)) q (S i q) -
      mvfderiv I (fun p => hS.coeff k p (connection I (S i) (S l) p)) q (S j q) +
      (∑ m, hS.coeff k q (connection I (S i) (S m) q) *
        hS.coeff m q (connection I (S j) (S l) q)) -
      ∑ m, hS.coeff k q (connection I (S j) (S m) q) *
        hS.coeff m q (connection I (S i) (S l) q) := by
  have hs (a : ι) := hS.contMDiffAt hU hq a
  have hd (a : ι) := (hs a).mdifferentiableAt (by simp)
  have hcoeff (a b c : ι) : MDiffAt
      (fun p => hS.coeff c p (connection I (S a) (S b) p)) q :=
    (OMA.LocalFrameRegularity.contMDiffAt_connection_coeff I hS hU hq a b c).mdifferentiableAt
      (by simp)
  have hbr := (contMDiffAt_mlieBracket_vector I (hs i) (hs j)).mdifferentiableAt (by simp)
  have hzero : connection I (mlieBracket I (S i) (S j)) (S l) q = 0 := by
    exact (connection_congr_left I (X' := 0) hbr
      (mdifferentiableAt_zeroSection ..) (hd l) hcomm).trans (connection_zero_left I (hd l))
  rw [curvature, hzero, sub_zero, map_sub,
    connection_coeff_of_coeff_differentiable I hS hU hq (hd i) (hcoeff j l) k,
    connection_coeff_of_coeff_differentiable I hS hU hq (hd j) (hcoeff i l) k]
  ring
open scoped Classical in
theorem connection_coeff_curvature_eq_of_constant
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U) (i j l k : ι)
    (hcomm : mlieBracket I (S i) (S j) q = 0)
    {κ : ℝ} (hκ : HasConstantCurvatureTensor (M := M) I κ) :
    mvfderiv I (fun p => hS.coeff k p (connection I (S j) (S l) p)) q (S i q) -
      mvfderiv I (fun p => hS.coeff k p (connection I (S i) (S l) p)) q (S j q) +
      (∑ m, hS.coeff k q (connection I (S i) (S m) q) *
        hS.coeff m q (connection I (S j) (S l) q)) -
      (∑ m, hS.coeff k q (connection I (S j) (S m) q) *
        hS.coeff m q (connection I (S i) (S l) q)) =
      κ * (inner ℝ (S j q) (S l q) * (if i = k then 1 else 0) -
        inner ℝ (S i q) (S l q) * (if j = k then 1 else 0)) := by
  classical
  rw [← curvature_coeff_of_commuting I hS hU hq i j l k hcomm,
    hκ.apply_fields I (hS.contMDiffAt hU hq i) (hS.contMDiffAt hU hq j)
      (hS.contMDiffAt hU hq l)]
  simp only [map_smul, map_sub, smul_eq_mul, localFrame_coeff_self I hS hq]
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun p : M => Tan I p)]
  [SmoothMetric I ∞ E (fun p : M => Tan I p)]
  {ι : Type*} [Fintype ι]
  {C : Type*} [NormedAdd C] [NSpace ℝ C]
theorem metric_coeff_deriv_comp
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : C → M} {x : C} (hx : q x ∈ U)
    (hq : MfDiffAt 𝓘(ℝ, C) I q x)
    (i j l : ι) (u : C)
    (hdir : mfderiv 𝓘(ℝ, C) I q x u = S i (q x)) :
    fderiv ℝ (fun y => inner ℝ (S j (q y)) (S l (q y))) x u =
      (∑ m, hS.coeff m (q x) (connection I (S i) (S j) (q x)) *
        inner ℝ (S m (q x)) (S l (q x))) +
      ∑ m, hS.coeff m (q x) (connection I (S i) (S l) (q x)) *
        inner ℝ (S j (q x)) (S m (q x)) := by
  have hf := (contMDiffAt_inner_vector I (hS.contMDiffAt hU hx j)
    (hS.contMDiffAt hU hx l)).mdifferentiableAt (by simp)
  rw [OMA.LocalFrameRegularity.fderiv_scalar_comp_of_mfderiv_eq I hf hq u
    (S i (q x)) hdir]
  exact metric_coeff_deriv I hS hU hx i j l
open scoped Classical in
theorem connection_coeff_curvature_comp_of_constant
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : C → M} {x : C} (hx : q x ∈ U)
    (hq : MfDiffAt 𝓘(ℝ, C) I q x)
    (i j l k : ι) (u v : C)
    (hu : mfderiv 𝓘(ℝ, C) I q x u = S i (q x))
    (hv : mfderiv 𝓘(ℝ, C) I q x v = S j (q x))
    (hcomm : mlieBracket I (S i) (S j) (q x) = 0)
    {κ : ℝ} (hκ : HasConstantCurvatureTensor (M := M) I κ) :
    fderiv ℝ (fun y => hS.coeff k (q y) (connection I (S j) (S l) (q y))) x u -
      fderiv ℝ (fun y => hS.coeff k (q y) (connection I (S i) (S l) (q y))) x v +
      (∑ m, hS.coeff k (q x) (connection I (S i) (S m) (q x)) *
        hS.coeff m (q x) (connection I (S j) (S l) (q x))) -
      (∑ m, hS.coeff k (q x) (connection I (S j) (S m) (q x)) *
        hS.coeff m (q x) (connection I (S i) (S l) (q x))) =
      κ * (inner ℝ (S j (q x)) (S l (q x)) * (if i = k then 1 else 0) -
        inner ℝ (S i (q x)) (S l (q x)) * (if j = k then 1 else 0)) := by
  have hf (a b c : ι) : MDiffAt
      (fun p => hS.coeff c p (connection I (S a) (S b) p)) (q x) :=
    (OMA.LocalFrameRegularity.contMDiffAt_connection_coeff I hS hU hx a b c).mdifferentiableAt
      (by simp)
  rw [OMA.LocalFrameRegularity.fderiv_scalar_comp_of_mfderiv_eq I (hf j l k) hq u
      (S i (q x)) hu,
    OMA.LocalFrameRegularity.fderiv_scalar_comp_of_mfderiv_eq I (hf i l k) hq v
      (S j (q x)) hv]
  exact connection_coeff_curvature_eq_of_constant I hS hU hx i j l k hcomm hκ
end OMA.S_mo_473763
end
end
section
noncomputable section
open Set Metric Function Manifold
open scoped ContDiff Manifold Topology
end
end
section
noncomputable section
open Set Metric Bundle FiberBundle VectorField
open scoped ContDiff Manifold Bundle
end
end
end
section
noncomputable section
end
end
section
noncomputable section
end
end
section
noncomputable section
end
end
section
noncomputable section
end
end
section
noncomputable section
end
end
section
noncomputable section
open Bundle Metric Set Manifold
open scoped ContDiff Manifold Bundle
end
end
section
noncomputable section
open Bundle Metric Set Manifold Function VectorField
open scoped ContDiff Manifold Bundle Topology
end
end
section
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
end
end
section
noncomputable section
end
end
section
noncomputable section
open Set Metric
open scoped ContDiff Manifold
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
end
end
section
noncomputable section
end
end
section
noncomputable section
end
end
section
noncomputable section
end
end
section
noncomputable section
end
end
section
noncomputable section
end
end
section
noncomputable section
open Bundle Metric Set Manifold Function VectorField
open scoped ContDiff Manifold Bundle Topology BigOperators
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun p : M => Tan I p)]
  [SmoothMetric I ∞ E (fun p : M => Tan I p)]
  {ι : Type*} [Fintype ι]
theorem connection_direction_expansion
    {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {p : M} (hp : p ∈ U) {X Y : Vector I M}
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    connection I X Y p =
      ∑ i, hS.coeff i p (X p) • connection I (S i) Y p := by
  let L := TensorialAt.mkHom (fun Z => connection I Z Y p) p
    (connection_tensorial_left I hY)
  have hLX : L (X p) = connection I X Y p :=
    (connection_tensorial_left I hY).mkHom_apply hX
  have hLS (i : ι) : L (S i p) = connection I (S i) Y p :=
    (connection_tensorial_left I hY).mkHom_apply
      ((hS.contMDiffAt hU hp i).mdifferentiableAt (by simp))
  have h := congrArg L (hS.coeff_sum_eq X hp)
  simpa only [map_sum, map_smul, hLX, hLS] using h
theorem connection_coeff_direction_expansion
    {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {p : M} (hp : p ∈ U) {X Y : Vector I M}
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) (k : ι) :
    hS.coeff k p (connection I X Y p) =
      ∑ i, hS.coeff i p (X p) * hS.coeff k p (connection I (S i) Y p) := by
  rw [connection_direction_expansion I hS hU hp hX hY, map_sum]
  simp only [map_smul, smul_eq_mul]
end OMA.S_mo_473763
end
end
section
noncomputable section
end
end
section
noncomputable section
end
end
section
noncomputable section
open Set Filter
open scoped Topology
end
end
section
noncomputable section
open Bundle Set Manifold Function
open scoped ContDiff Manifold Bundle Topology
end
end
section
noncomputable section
end
end
section
noncomputable section
end
end
section
noncomputable section
end
end
section
noncomputable section
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
end
noncomputable section
open ContinuousLinearMap
open scoped RealInnerProductSpace
end
noncomputable section
open ContinuousLinearMap Set
open scoped ContDiff RealInnerProductSpace
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
end
noncomputable section
open ContinuousLinearMap Set
open scoped ContDiff Manifold
end
noncomputable section
open ContinuousLinearMap Metric Set
open scoped ContDiff Manifold RealInnerProductSpace
end
end
section
noncomputable section
open Set ContinuousLinearMap Bundle
open scoped ContDiff Manifold
end
end
section
noncomputable section
open Set ContinuousLinearMap Bundle Metric
open scoped ContDiff Manifold RealInnerProductSpace
end
end
section
noncomputable section
end
end
section
noncomputable section
open Set ContinuousLinearMap Bundle
open scoped ContDiff Manifold RealInnerProductSpace
end
end
section
noncomputable section
open Bundle
open scoped ContDiff Manifold Bundle
end
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem ricci_smul_left (q : M) (r : ℝ) (u v : Tan I q) :
    ricci I q (r • u) v = r * ricci I q u v := by
  unfold ricci
  simp only [← curvatureAtLinear_apply, map_smul, LinearMap.smul_apply, real_inner_smul_right,
    Finset.mul_sum]
theorem ricci_smul_right (q : M) (r : ℝ) (u v : Tan I q) :
    ricci I q u (r • v) = r * ricci I q u v := by
  unfold ricci
  simp only [← curvatureAtLinear_apply, map_smul, LinearMap.smul_apply, real_inner_smul_right,
    Finset.mul_sum]
theorem ricci_add_left (q : M) (u u' v : Tan I q) :
    ricci I q (u + u') v = ricci I q u v + ricci I q u' v := by
  unfold ricci
  simp only [← curvatureAtLinear_apply, map_add, LinearMap.add_apply, inner_add_right,
    Finset.sum_add_distrib]
theorem ricci_add_right (q : M) (u v v' : Tan I q) :
    ricci I q u (v + v') = ricci I q u v + ricci I q u v' := by
  unfold ricci
  simp only [← curvatureAtLinear_apply, map_add, LinearMap.add_apply, inner_add_right,
    Finset.sum_add_distrib]
def cotangentScale (r : ℝ) (z : Cotangent I M) : Cotangent I M :=
  ⟨z.1, r • z.2⟩
@[simp] theorem cotangentScale_base (r : ℝ) (z : Cotangent I M) :
    (cotangentScale I r z).1 = z.1 := rfl
@[simp] theorem cotangentScale_covector (r : ℝ) (z : Cotangent I M) :
    (cotangentScale I r z).2 = r • z.2 := rfl
theorem hamiltonian_cotangentScale (r : ℝ) (hr : r ≠ 0) (z : Cotangent I M) :
    hamiltonian I (cotangentScale I r z) = hamiltonian I z := by
  unfold cotangentScale hamiltonian
  simp only [map_smul, ricci_smul_left, ricci_smul_right,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero hr hr)
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.CoordinateEuler
open OMA.S_mo_473763 Filter
open scoped Topology
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
def liouville (z v : Phase E) : ℝ := z.2 v.1
@[simp] theorem omega_apply (v w : Phase E) :
    omega v w = w.2 v.1 - v.2 w.1 := rfl
@[simp] theorem omega_zero : omega (0 : Phase E) = 0 := by
  apply clExt
  intro v
  simp [omega_apply]
theorem omega_injective : Function.Injective (omega : Phase E → Phase E →L[ℝ] ℝ) := by
  intro v w h
  have hf (p : E →L[ℝ] ℝ) : p v.1 = p w.1 := by
    have he := congrArg (fun L : Phase E →L[ℝ] ℝ => L (0, p)) h
    simpa only [omega_apply, map_zero, sub_zero] using he
  have hfst : v.1 = w.1 := by
    apply sub_eq_zero.mp
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro p
    simp only [map_sub, hf p, sub_self]
  have hsnd : v.2 = w.2 := by
    apply clExt
    intro u
    have he := congrArg (fun L : Phase E →L[ℝ] ℝ => L (u, 0)) h
    simpa only [omega_apply, zero_apply, zero_sub, neg_inj] using he
  exact Prod.ext hfst hsnd
theorem radial_derivative_zero {H : Phase E → ℝ} {z : Phase E}
    {L : Phase E →L[ℝ] ℝ} (hH : HasFDeriv H L z)
    (hhom : ∀ r : ℝ, 0 < r → H (z.1, r • z.2) = H z) :
    L (0, z.2) = 0 := by
  have hc : HasDerivAt (fun r : ℝ => (z.1, r • z.2)) (0, z.2) 1 := by
    convert (hasDerivAt_const (1 : ℝ) z.1).prodMk
      ((hasDerivAt_id (1 : ℝ)).smul_const z.2) using 1 <;> simp
  have hd : HasDerivAt (fun r : ℝ => H (z.1, r • z.2)) (L (0, z.2)) 1 := by
    have h := hH.comp_hasDerivAt_of_eq 1 hc (by simp)
    simpa only [Function.comp_def] using h
  have he : (fun r : ℝ => H z) =ᶠ[𝓝 (1 : ℝ)] (fun r => H (z.1, r • z.2)) := by
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact (hhom r hr).symm
  exact (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const (1 : ℝ) (H z))
theorem liouville_hamiltonian_vector_zero {H : Phase E → ℝ} {z v : Phase E}
    (hH : HasFDeriv H (omega v) z)
    (hhom : ∀ r : ℝ, 0 < r → H (z.1, r • z.2) = H z) :
    liouville z v = 0 := by
  have h := radial_derivative_zero hH hhom
  simpa only [omega_apply, map_zero, sub_zero, liouville] using h
end OMA.CoordinateEuler
end
end
section
noncomputable section
open Bundle FiberBundle Set ContinuousLinearMap
open scoped Manifold Bundle ContDiff
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
theorem cotangent_extChartAt_snd (a z : Cotangent I M) :
    (extChartAt (cotangentModel I) a z).2 =
      z.2.comp ((trivializationAt E (Tan I) a.1).symmL ℝ z.1) := by
  rw [FiberBundle.extChartAt]
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
theorem cotangent_extChartAt_eval (a z : Cotangent I M)
    (hz : z.1 ∈ (chartAt H a.1).source) (v : Tan I z.1) :
    (extChartAt (cotangentModel I) a z).2
      (mfderiv I 𝓘(ℝ, E) (extChartAt I a.1) z.1 v) = z.2 v := by
  rw [cotangent_extChartAt_snd]
  change z.2 ((trivializationAt E (Tan I) a.1).symmL ℝ z.1
    ((mfderiv I 𝓘(ℝ, E) (extChartAt I a.1) z.1 : Tan I z.1 →L[ℝ] E) v)) = z.2 v
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hz]
  exact congrArg z.2 (Trivialization.symmL_continuousLinearMapAt
    (trivializationAt E (Tan I) a.1) hz v)
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Bundle FiberBundle Set ContinuousLinearMap
open scoped Manifold Bundle ContDiff
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
abbrev baseProj : Cotangent I M → M := Bundle.TotalSpace.proj
def liouville (z : Cotangent I M)
    (V : Tan (cotangentModel I) z) : ℝ :=
  z.2 (mfderiv (cotangentModel I) I (baseProj I) z V)
theorem cotangent_extChartAt_fst (a z : Cotangent I M) :
    (extChartAt (cotangentModel I) a z).1 = extChartAt I a.1 z.1 := by
  rw [FiberBundle.extChartAt]
  simp [hom_trivializationAt_apply]
theorem cotangent_extChartAt_source (a z : Cotangent I M) :
    z ∈ (extChartAt (cotangentModel I) a).source ↔
      z.1 ∈ (chartAt H a.1).source := by
  rw [FiberBundle.extChartAt]
  simp [hom_trivializationAt_apply]
theorem mfderiv_cotangent_extChartAt_fst (a z : Cotangent I M)
    (hz : z ∈ (extChartAt (cotangentModel I) a).source)
    (V : Tan (cotangentModel I) z) :
    (mfderiv (cotangentModel I) 𝓘(ℝ, Phase E)
      (extChartAt (cotangentModel I) a) z V).1 =
    mfderiv I 𝓘(ℝ, E) (extChartAt I a.1) z.1
      (mfderiv (cotangentModel I) I (baseProj I) z V) := by
  have hzbase := (cotangent_extChartAt_source I a z).mp hz
  have hbase := mdifferentiableAt_extChartAt (I := I) hzbase
  have hchart : MfDiffAt (cotangentModel I) 𝓘(ℝ, Phase E)
      (extChartAt (cotangentModel I) a) z :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hz)
  have hproj : MfDiffAt (cotangentModel I) I (baseProj I) z :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := 1)).mdifferentiableAt one_ne_zero
  have heq : Prod.fst ∘ (extChartAt (cotangentModel I) a) =
      (extChartAt I a.1) ∘ baseProj I := funext (cotangent_extChartAt_fst I a)
  have hfst : MfDiffAt 𝓘(ℝ, Phase E) 𝓘(ℝ, E)
      (Prod.fst : Phase E → E) (extChartAt (cotangentModel I) a z) :=
    differentiableAt_fst.mdifferentiableAt
  let Dc : Tan (cotangentModel I) z →L[ℝ] Phase E :=
    mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) (extChartAt (cotangentModel I) a) z
  let Db : Tan I z.1 →L[ℝ] E :=
    mfderiv I 𝓘(ℝ, E) (extChartAt I a.1) z.1
  let Dp : Tan (cotangentModel I) z →L[ℝ] Tan I z.1 :=
    mfderiv (cotangentModel I) I (baseProj I) z
  change (Dc V).1 = Db (Dp V)
  have hleft :
      (mfderiv (cotangentModel I) 𝓘(ℝ, E)
        (Prod.fst ∘ extChartAt (cotangentModel I) a) z :
        Tan (cotangentModel I) z →L[ℝ] E) =
      (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).comp Dc := by
    have h := mfderiv_comp (I := cotangentModel I) (I' := 𝓘(ℝ, Phase E))
      (I'' := 𝓘(ℝ, E)) z hfst hchart
    simpa only [Dc, mfderiv_eq_fderiv, fderiv_fst] using! h
  have hright :
      (mfderiv (cotangentModel I) 𝓘(ℝ, E)
        ((extChartAt I a.1) ∘ baseProj I) z :
        Tan (cotangentModel I) z →L[ℝ] E) = Db.comp Dp :=
    mfderiv_comp z hbase hproj
  rw [heq] at hleft
  rw [hright] at hleft
  exact congrArg (fun D : Tan (cotangentModel I) z →L[ℝ] E => D V)
    hleft.symm
theorem liouville_eq_coordinate (a z : Cotangent I M)
    (hz : z ∈ (extChartAt (cotangentModel I) a).source)
    (V : Tan (cotangentModel I) z) :
    liouville I z V =
      (extChartAt (cotangentModel I) a z).2
        (mfderiv (cotangentModel I) 𝓘(ℝ, Phase E)
          (extChartAt (cotangentModel I) a) z V).1 := by
  rw [mfderiv_cotangent_extChartAt_fst I a z hz V,
    cotangent_extChartAt_eval I a z ((cotangent_extChartAt_source I a z).mp hz)]
  rfl
theorem cotangent_extChartAt_smul (a z : Cotangent I M) (r : ℝ) :
    extChartAt (cotangentModel I) a (⟨z.1, r • z.2⟩ : Cotangent I M) =
      ((extChartAt (cotangentModel I) a z).1,
        r • (extChartAt (cotangentModel I) a z).2) := by
  apply Prod.ext
  · simp only [cotangent_extChartAt_fst]
  · simp only [cotangent_extChartAt_snd, ContinuousLinearMap.smul_comp]
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Bundle FiberBundle Set
open scoped Manifold Bundle ContDiff
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
theorem cotangent_extChartAt_target_smul (a : Cotangent I M) (w : Phase E)
    (hw : w ∈ (extChartAt (cotangentModel I) a).target) (r : ℝ) :
    (w.1, r • w.2) ∈ (extChartAt (cotangentModel I) a).target := by
  rw [FiberBundle.extChartAt_target] at hw ⊢
  exact ⟨hw.1, Set.mem_univ _⟩
theorem cotangent_extChartAt_symm_smul (a : Cotangent I M) (w : Phase E)
    (hw : w ∈ (extChartAt (cotangentModel I) a).target) (r : ℝ) :
    (extChartAt (cotangentModel I) a).symm (w.1, r • w.2) =
      (⟨((extChartAt (cotangentModel I) a).symm w).1,
        r • ((extChartAt (cotangentModel I) a).symm w).2⟩ : Cotangent I M) := by
  have hscaled := cotangent_extChartAt_target_smul I a w hw r
  have hsource := (extChartAt (cotangentModel I) a).map_target hw
  have hsourceScaled :
      (⟨((extChartAt (cotangentModel I) a).symm w).1,
        r • ((extChartAt (cotangentModel I) a).symm w).2⟩ : Cotangent I M) ∈
      (extChartAt (cotangentModel I) a).source := by
    rw [cotangent_extChartAt_source] at hsource ⊢
    exact hsource
  apply (extChartAt (cotangentModel I) a).injOn
    ((extChartAt (cotangentModel I) a).map_target hscaled) hsourceScaled
  rw [(extChartAt (cotangentModel I) a).right_inv hscaled,
    cotangent_extChartAt_smul,
    (extChartAt (cotangentModel I) a).right_inv hw]
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Bundle FiberBundle Set
open scoped Manifold Bundle ContDiff
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem original_hamiltonian_liouville_zero
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hX : obeysHamiltonianEquation I X)
    (z : Cotangent I M) (hz : z.2 ≠ 0) : liouville I z (X z) = 0 := by
  have hsource : z ∈ (extChartAt (cotangentModel I) z).source := mem_extChartAt_source z
  have htarget := (extChartAt (cotangentModel I) z).map_source hsource
  rw [liouville_eq_coordinate I z z hsource (X z)]
  change CoordinateEuler.liouville (extChartAt (cotangentModel I) z z)
    (mfderiv (cotangentModel I) 𝓘(ℝ, Phase E)
      (extChartAt (cotangentModel I) z) z (X z)) = 0
  apply CoordinateEuler.liouville_hamiltonian_vector_zero (hX z z hz hsource)
  intro r hr
  simp only [compApply]
  rw [cotangent_extChartAt_symm_smul I z _ htarget r]
  exact hamiltonian_cotangentScale I r (ne_of_gt hr)
    ((extChartAt (cotangentModel I) z).symm (extChartAt (cotangentModel I) z z))
end OMA.CotangentChartAudit
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem connection_torsion_eventually {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    connection I X Y =ᶠ[𝓝 q] connection I Y X + mlieBracket I X Y := by
  filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hY]
    with p hpX hpY
  have h := connection_torsion_free I hpX hpY
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
theorem connection_torsion_nested {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    connection I X (connection I Y Z) q - connection I X (connection I Z Y) q -
      connection I (mlieBracket I Y Z) X q = mlieBracket I X (mlieBracket I Y Z) q := by
  have hx := hX.mdifferentiableAt (by simp)
  have hc := (connection_contMDiffAt I hZ hY).mdifferentiableAt (by simp)
  have hb := (contMDiffAt_mlieBracket_vector I hY hZ).mdifferentiableAt (by simp)
  rw [connection_congr_of_eventuallyEq I (X := X) (X' := X)
    (Filter.EventuallyEq.refl _ _) (connection_torsion_eventually I hY hZ),
    connection_add_right I hx hc hb]
  have h := connection_torsion_free I hx hb
  linear_combination (norm := abel) h
theorem mlieBracket_cyclic_sum_zero {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    mlieBracket I X (mlieBracket I Y Z) q +
      mlieBracket I Y (mlieBracket I Z X) q +
      mlieBracket I Z (mlieBracket I X Y) q = 0 := by
  let : CompleteSpace E := finComplete ℝ E
  have : IsManifold I (minSmoothness ℝ 3) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 3 M)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hj := leibniz_identity_mlieBracket_apply
    (hX.of_le h2) (hY.of_le h2) (hZ.of_le h2)
  have hxz := (contMDiffAt_mlieBracket_vector I hX hZ).mdifferentiableAt (by simp)
  have hn : mlieBracket I Y (-mlieBracket I X Z) q =
      -mlieBracket I Y (mlieBracket I X Z) q := by
    have he : (-1 : ℝ) • mlieBracket I X Z = -mlieBracket I X Z := by
      ext p
      simp
    simpa only [he, neg_one_smul] using
      (mlieBracket_const_smul_right (I := I) (V := Y) (c := (-1 : ℝ)) hxz)
  rw [mlieBracket_swap (I := I) (V := Z) (W := X), hn,
    mlieBracket_swap_apply (I := I) (V := Z) (W := mlieBracket I X Y)]
  linear_combination (norm := abel) hj
theorem curvature_first_bianchi {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y Z q + curvature I Y Z X q + curvature I Z X Y q = 0 := by
  have h1 := connection_torsion_nested I hX hY hZ
  have h2 := connection_torsion_nested I hY hZ hX
  have h3 := connection_torsion_nested I hZ hX hY
  have hj := mlieBracket_cyclic_sum_zero I hX hY hZ
  unfold curvature
  linear_combination (norm := abel) h1 + h2 + h3 + hj
theorem curvature_diagonal_contraction_symm {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    inner ℝ (X q) (curvature I X Y Z q) =
      inner ℝ (X q) (curvature I X Z Y q) := by
  have hzero : inner ℝ (X q) (curvature I Y Z X q) = 0 := by
    have h := curvature_inner_skew_last I hY hZ hX hX
    have hc := real_inner_comm (X q) (curvature I Y Z X q)
    linarith only [h, hc]
  have h := congrArg (fun v => inner ℝ (X q) v) (curvature_first_bianchi I hX hY hZ)
  rw [inner_add_right, inner_add_right, inner_zero_right, hzero,
    curvature_skew_left I hZ hX (hY.mdifferentiableAt (by simp)), inner_neg_right] at h
  linarith
theorem ricci_symm (q : M) (u v : Tan I q) :
    ricci I q u v = ricci I q v u := by
  let : FinDim ℝ (Tan I q) :=
    inferInstanceAs (FinDim ℝ E)
  unfold ricci
  apply Finset.sum_congr rfl
  intro i hi
  have h := curvature_diagonal_contraction_symm I
    (contMDiffAt_extend I E ((stdOrthonormalBasis ℝ (Tan I q)) i))
    (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
  simpa only [extend_apply_self] using h
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem ricci_eq_of_diagonal {q : M} {c : ℝ}
    (hdiag : ∀ u : Tan I q, ricci I q u u = c * inner ℝ u u)
    (u v : Tan I q) :
    ricci I q u v = c * inner ℝ u v := by
  have h := hdiag (u + v)
  simp only [ricci_add_left, ricci_add_right, inner_add_left, inner_add_right] at h
  rw [ricci_symm I q v u, real_inner_comm u v, hdiag u, hdiag v] at h
  nlinarith only [h]
theorem einstein_of_ricci_diagonal (c : ℝ)
    (hdiag : ∀ (q : M) (u : Tan I q), ricci I q u u = c * inner ℝ u u) :
    einstein I (M := M) :=
  ⟨c, fun q u v => ricci_eq_of_diagonal I (hdiag q) u v⟩
theorem einstein_of_hamiltonian_const (c : ℝ)
    (hH : ∀ z : Cotangent I M, z.2 ≠ 0 → hamiltonian I z = c) :
    einstein I (M := M) := by
  apply einstein_of_ricci_diagonal I c
  intro q u
  by_cases hu : u = 0
  · subst u
    have hzero := ricci_smul_left I q 0 (0 : Tan I q) (0 : Tan I q)
    simpa only [zero_smul, zero_mul, inner_zero_left, mul_zero] using hzero
  · let : FinDim ℝ (Tan I q) :=
      inferInstanceAs (FinDim ℝ E)
    let : CompleteSpace (Tan I q) := finComplete ℝ (Tan I q)
    let p := InnerProductSpace.toDual ℝ (Tan I q) u
    have hp : p ≠ 0 := by
      intro hp0
      apply hu
      apply (InnerProductSpace.toDual ℝ (Tan I q)).injective
      rw [map_zero]
      exact hp0
    let z : Cotangent I M := ⟨q, p⟩
    have hc := hH z hp
    change ricci I q
      ((InnerProductSpace.toDual ℝ (Tan I q)).symm
        (InnerProductSpace.toDual ℝ (Tan I q) u))
      ((InnerProductSpace.toDual ℝ (Tan I q)).symm
        (InnerProductSpace.toDual ℝ (Tan I q) u)) /
      inner ℝ
        ((InnerProductSpace.toDual ℝ (Tan I q)).symm
          (InnerProductSpace.toDual ℝ (Tan I q) u))
        ((InnerProductSpace.toDual ℝ (Tan I q)).symm
          (InnerProductSpace.toDual ℝ (Tan I q) u)) = c at hc
    simp only [LinearIsometryEquiv.symm_apply_apply] at hc
    exact (div_eq_iff (inner_self_ne_zero.mpr hu)).mp hc
theorem admitsEinsteinMetric_of_hamiltonian_const (c : ℝ)
    (hH : ∀ z : Cotangent I M, z.2 ≠ 0 → hamiltonian I z = c) :
    admitsEinsteinMetric I (M := M) := by
  exact ⟨inferInstance, inferInstance, einstein_of_hamiltonian_const I c hH⟩
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
def ricciEndomorphism (q : M) (u v : Tan I q) :
    Tan I q →ₗ[ℝ] Tan I q where
  toFun w := curvatureAtLinear I q w u v
  map_add' w w' := by simp only [map_add, LinearMap.add_apply]
  map_smul' c w := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
theorem ricci_eq_trace (q : M) (u v : Tan I q) :
    ricci I q u v = LinearMap.trace ℝ (Tan I q) (ricciEndomorphism I q u v) := by
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (Tan I q))]
  rfl
theorem ricci_eq_sum_basis {ι : Type*} [Fintype ι]
    (q : M) (b : Module.Basis ι ℝ (Tan I q)) (u v : Tan I q) :
    ricci I q u v = ∑ i, b.repr (curvatureAtLinear I q (b i) u v) i := by
  classical
  rw [ricci_eq_trace I q u v, LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, ricciEndomorphism]
  rfl
variable {ι : Type*} [Fintype ι] {S : ι → Vector I M} {U : Set M}
theorem ricci_fields_eq_sum_localFrameCoeff
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U) {q : M} (hq : q ∈ U)
    {Y Z : Vector I M} (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    ricci I q (Y q) (Z q) =
      ∑ i, hS.coeff i q (curvature I (S i) Y Z q) := by
  rw [ricci_eq_sum_basis I q (hS.toBasisAt hq)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hS.coeff_apply_of_mem hq (curvature I (S i) Y Z) i]
  rw [curvature_eq_extend I (hS.contMDiffAt hU hq i) hY hZ]
  simp only [IsLocalFrameOn.toBasisAt_coe, curvatureAtLinear_apply]
theorem contMDiffAt_ricci_localFrame
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U) {q : M} (hq : q ∈ U)
    (i j : ι) : CMDiffAt ∞ (fun p => ricci I p (S i p) (S j p)) q := by
  have hcurv (k : ι) := curvature_contMDiffAt I (hS.contMDiffAt hU hq k)
    (hS.contMDiffAt hU hq i) (hS.contMDiffAt hU hq j)
  have hsum : CMDiffAt ∞
      (fun p => ∑ k, hS.coeff k p (curvature I (S k) (S i) (S j) p)) q :=
    ContMDiffAt.sum fun k _ =>
      OMA.LocalFrameRegularity.contMDiffAt_coeff I hS hU hq (hcurv k) k
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hq] with p hp
  exact ricci_fields_eq_sum_localFrameCoeff I hS hU hp
    (hS.contMDiffAt hU hp i) (hS.contMDiffAt hU hp j)
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.RicciRegularity
open Bundle FiberBundle Set VectorField Filter Topology
open OMA.S_mo_473763
open scoped BigOperators Bundle ContDiff Manifold Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem contMDiffAt_covector_eval {V : Vector I M} {z : Cotangent I M}
    (hV : CMDiffAt ∞ (T% V) z.1) :
    ContMDiffAt (cotangentModel I) 𝓘(ℝ, ℝ) ∞ (fun w : Cotangent I M => w.2 (V w.1)) z := by
  have hproj : ContMDiffAt (cotangentModel I) I ∞
      (fun w : Cotangent I M => w.1) z :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := ∞)).contMDiffAt
  have hv : ContMDiffAt (cotangentModel I) I.tangent ∞
      (fun w : Cotangent I M => (⟨w.1, V w.1⟩ : TangentBundle I M)) z :=
    hV.comp z hproj
  have heval := (show ContMDiffAt (cotangentModel I) (cotangentModel I) ∞
      (fun w : Cotangent I M => w) z from contMDiffAt_id).clm_bundle_apply hv
  have hs := (contMDiffAt_totalSpace.mp heval).2
  convert! hs using 1
def metricDual (z : Cotangent I M) : Tan I z.1 :=
  letI : FinDim ℝ (Tan I z.1) := inferInstanceAs (FinDim ℝ E)
  letI := finComplete ℝ (Tan I z.1)
  (InnerProductSpace.toDual ℝ (Tan I z.1)).symm z.2
@[simp] theorem metricDual_inner (z : Cotangent I M) (v : Tan I z.1) :
    inner ℝ (metricDual I z) v = z.2 v := by
  letI : FinDim ℝ (Tan I z.1) := inferInstanceAs (FinDim ℝ E)
  letI := finComplete ℝ (Tan I z.1)
  unfold metricDual
  exact InnerProductSpace.toDual_symm_apply
@[simp] theorem metricDual_ne_zero_iff (z : Cotangent I M) :
    metricDual I z ≠ 0 ↔ z.2 ≠ 0 := by
  letI : FinDim ℝ (Tan I z.1) := inferInstanceAs (FinDim ℝ E)
  letI := finComplete ℝ (Tan I z.1)
  unfold metricDual
  simp only [ne_eq, LinearIsometryEquiv.map_eq_zero_iff]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def metricDualCoeff (S : ι → Vector I M) (z : Cotangent I M) (i : ι) : ℝ :=
  ∑ j, (Matrix.gram ℝ (fun k => S k z.1))⁻¹ i j * z.2 (S j z.1)
theorem contMDiffAt_metricDualCoeff {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {z : Cotangent I M} (hz : z.1 ∈ U) (i : ι) :
    ContMDiffAt (cotangentModel I) 𝓘(ℝ, ℝ) ∞ (metricDualCoeff I S · i) z := by
  have hproj : ContMDiffAt (cotangentModel I) I ∞
      (fun w : Cotangent I M => w.1) z :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := ∞)).contMDiffAt
  have hG (j k : ι) : CMDiffAt ∞
      (fun q => Matrix.gram ℝ (fun l => S l q) j k) z.1 :=
    contMDiffAt_inner_vector I (hS.contMDiffAt hU hz j) (hS.contMDiffAt hU hz k)
  have hdet : (Matrix.gram ℝ (fun k => S k z.1)).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hS.linearIndependent hz)
  apply ContMDiffAt.sum
  intro j _
  exact ((OMA.GramRegularity.contMDiffAt_inverse hG hdet i j).comp z hproj).mul
    (contMDiffAt_covector_eval I (hS.contMDiffAt hU hz j))
theorem metricDualCoeff_eq_repr {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) {z : Cotangent I M} (hz : z.1 ∈ U) (i : ι) :
    metricDualCoeff I S z i = (hS.toBasisAt hz).repr (metricDual I z) i := by
  have h := OMA.GramRegularity.gram_inv_mul_pairings (hS.toBasisAt hz) (metricDual I z)
  have hb : (hS.toBasisAt hz : ι → Tan I z.1) = fun k => S k z.1 :=
    funext fun k => hS.toBasisAt_coe hz k
  rw [hb] at h
  have hi := congrFun h i
  simpa only [Matrix.mulVec, dotProduct, IsLocalFrameOn.toBasisAt_coe,
    metricDual_inner, metricDualCoeff] using hi
theorem metricDual_eq_sum {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) {z : Cotangent I M} (hz : z.1 ∈ U) :
    metricDual I z = ∑ i, metricDualCoeff I S z i • S i z.1 := by
  simp_rw [metricDualCoeff_eq_repr I hS hz]
  simpa only [IsLocalFrameOn.toBasisAt_coe] using
    ((hS.toBasisAt hz).sum_repr (metricDual I z)).symm
end OMA.RicciRegularity
end
end
section
noncomputable section
namespace OMA.RicciRegularity
open Bundle FiberBundle Set VectorField Filter Topology
open OMA.S_mo_473763
open scoped BigOperators Bundle ContDiff Manifold Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
def ricciBilin (q : M) : Tan I q →ₗ[ℝ] Tan I q →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun v := ricci I q u v
      map_add' v v' := ricci_add_right I q u v v'
      map_smul' c v := by simpa only [smul_eq_mul, RingHom.id_apply] using ricci_smul_right I q c u v }
  map_add' u u' := by
    ext v
    exact ricci_add_left I q u u' v
  map_smul' c u := by
    ext v
    simpa only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] using! ricci_smul_left I q c u v
@[simp] theorem ricciBilin_apply (q : M) (u v : Tan I q) :
    ricciBilin I q u v = ricci I q u v := rfl
theorem ricci_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : M) (S : ι → Tan I q) (T : κ → Tan I q)
    (a : ι → ℝ) (b : κ → ℝ) :
    ricci I q (∑ i, a i • S i) (∑ j, b j • T j) =
      ∑ i, ∑ j, a i * b j * ricci I q (S i) (T j) := by
  change ricciBilin I q (∑ i, a i • S i) (∑ j, b j • T j) = _
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, ricciBilin_apply, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def localRicciNumerator (S : ι → Vector I M) (z : Cotangent I M) : ℝ :=
  ∑ i, ∑ j, metricDualCoeff I S z i * metricDualCoeff I S z j *
    ricci I z.1 (S i z.1) (S j z.1)
def localMetricDenominator (S : ι → Vector I M) (z : Cotangent I M) : ℝ :=
  ∑ i, ∑ j, metricDualCoeff I S z i * metricDualCoeff I S z j *
    inner ℝ (S i z.1) (S j z.1)
theorem metricDual_inner_self_eq {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) {z : Cotangent I M} (hz : z.1 ∈ U) :
    inner ℝ (metricDual I z) (metricDual I z) = localMetricDenominator I S z := by
  rw [metricDual_eq_sum I hS hz]
  simp only [localMetricDenominator, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (S j z.1) (S i z.1)]
theorem hamiltonian_eq_local_quotient {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) {z : Cotangent I M} (hz : z.1 ∈ U) :
    hamiltonian I z = localRicciNumerator I S z / localMetricDenominator I S z := by
  change ricci I z.1 (metricDual I z) (metricDual I z) /
    inner ℝ (metricDual I z) (metricDual I z) = _
  rw [metricDual_inner_self_eq I hS hz, metricDual_eq_sum I hS hz,
    ricci_sum_smul I]
  rfl
theorem contMDiffAt_localRicciNumerator {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {z : Cotangent I M} (hz : z.1 ∈ U) :
    ContMDiffAt (cotangentModel I) 𝓘(ℝ, ℝ) ∞ (localRicciNumerator I S) z := by
  have hproj : ContMDiffAt (cotangentModel I) I ∞
      (fun w : Cotangent I M => w.1) z :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := ∞)).contMDiffAt
  exact ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
    ((contMDiffAt_metricDualCoeff I hS hU hz i).mul
      (contMDiffAt_metricDualCoeff I hS hU hz j)).mul
      ((contMDiffAt_ricci_localFrame I hS hU hz i j).comp z hproj)
theorem contMDiffAt_localMetricDenominator {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {z : Cotangent I M} (hz : z.1 ∈ U) :
    ContMDiffAt (cotangentModel I) 𝓘(ℝ, ℝ) ∞ (localMetricDenominator I S) z := by
  have hproj : ContMDiffAt (cotangentModel I) I ∞
      (fun w : Cotangent I M => w.1) z :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := ∞)).contMDiffAt
  exact ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
    ((contMDiffAt_metricDualCoeff I hS hU hz i).mul
      (contMDiffAt_metricDualCoeff I hS hU hz j)).mul
      ((contMDiffAt_inner_vector I (hS.contMDiffAt hU hz i)
        (hS.contMDiffAt hU hz j)).comp z hproj)
theorem contMDiffAt_hamiltonian_of_frame {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {z : Cotangent I M} (hz : z.1 ∈ U) (hz0 : z.2 ≠ 0) :
    ContMDiffAt (cotangentModel I) 𝓘(ℝ, ℝ) ∞ (hamiltonian I) z := by
  have hden : localMetricDenominator I S z ≠ 0 := by
    rw [← metricDual_inner_self_eq I hS hz]
    exact inner_self_ne_zero.mpr ((metricDual_ne_zero_iff I z).mpr hz0)
  have hquot := (contMDiffAt_localRicciNumerator I hS hU hz).div₀
    (contMDiffAt_localMetricDenominator I hS hU hz) hden
  apply hquot.congr_of_eventuallyEq
  have hproj : ContAt (fun w : Cotangent I M => w.1) z :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ)
      (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)).continuousAt
  filter_upwards [hproj.preimage_mem_nhds (hU.mem_nhds hz)] with w hw
  exact hamiltonian_eq_local_quotient I hS hw
theorem contMDiffAt_hamiltonian {z : Cotangent I M} (hz : z.2 ≠ 0) :
    ContMDiffAt (cotangentModel I) 𝓘(ℝ, ℝ) ∞ (hamiltonian I) z := by
  classical
  let e := trivializationAt E (Tan I : M → Type _) z.1
  let b := Module.Basis.ofVectorSpace ℝ E
  have hq : z.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z.1
  exact contMDiffAt_hamiltonian_of_frame I (e.isLocalFrameOn_localFrame_baseSet I ∞ b)
    e.open_baseSet hq hz
end OMA.RicciRegularity
end
end
section
noncomputable section
namespace OMA.CoordinateEuler
open OMA.S_mo_473763
open scoped ContDiff
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
def omegaLinear : Phase E →ₗ[ℝ] (Phase E →L[ℝ] ℝ) where
  toFun := omega
  map_add' v w := by
    apply clExt
    intro u
    change u.2 (v.1 + w.1) - (v.2 + w.2) u.1 =
      (u.2 v.1 - v.2 u.1) + (u.2 w.1 - w.2 u.1)
    simp only [map_add, ContinuousLinearMap.add_apply]
    ring
  map_smul' c v := by
    apply clExt
    intro u
    change u.2 (c • v.1) - (c • v.2) u.1 = c * (u.2 v.1 - v.2 u.1)
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
@[simp] theorem omegaLinear_apply (v : Phase E) : omegaLinear v = omega v := rfl
variable [FinDim ℝ E]
theorem phase_finrank_eq_dual :
    finRank ℝ (Phase E) = finRank ℝ (Phase E →L[ℝ] ℝ) := by
  calc
    finRank ℝ (Phase E) = finRank ℝ (Module.Dual ℝ (Phase E)) :=
      Subspace.dual_finrank_eq.symm
    _ = finRank ℝ (Phase E →L[ℝ] ℝ) :=
      (LinearMap.toContinuousLinearMap :
        (Module.Dual ℝ (Phase E)) ≃ₗ[ℝ] (Phase E →L[ℝ] ℝ)).finrank_eq
def omegaEquiv : Phase E ≃L[ℝ] (Phase E →L[ℝ] ℝ) := by
  have hi : Function.Injective (omegaLinear (E := E)) := by
    intro v w hvw
    exact omega_injective (E := E) hvw
  have hs : Function.Surjective (omegaLinear (E := E)) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℝ) (V := Phase E) (V₂ := Phase E →L[ℝ] ℝ)
      (f := omegaLinear (E := E)) (phase_finrank_eq_dual (E := E))).mp
    exact hi
  let e : Phase E ≃ₗ[ℝ] (Phase E →L[ℝ] ℝ) :=
    LinearEquiv.ofBijective (omegaLinear (E := E)) ⟨hi, hs⟩
  exact LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := Phase E)
    (F := Phase E →L[ℝ] ℝ) e
@[simp] theorem omegaEquiv_apply (v : Phase E) : omegaEquiv v = omega v := rfl
def modelHamiltonianField (H : Phase E → ℝ) : Phase E → Phase E :=
  omegaEquiv.symm ∘ fderiv ℝ H
theorem modelHamiltonianField_eq {H : Phase E → ℝ} {z v : Phase E}
    (hH : HasFDeriv H (omega v) z) : modelHamiltonianField H z = v := by
  simp only [modelHamiltonianField, compApply, hH.fderiv]
  exact omegaEquiv.symm_apply_apply v
theorem contDiffAt_modelHamiltonianField {H : Phase E → ℝ} {z : Phase E}
    (hH : ContDiffAt ℝ ∞ H z) : ContDiffAt ℝ ∞ (modelHamiltonianField H) z := by
  exact omegaEquiv.symm.toContinuousLinearMap.contDiff.contDiffAt.comp z
    (hH.fderiv_right (m := ∞) (by simp))
end OMA.CoordinateEuler
end
end
section
noncomputable section
open Bundle FiberBundle Set Filter Topology
open scoped Bundle ContDiff Manifold
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
theorem cotangent_extChartAt_snd_eq_zero_iff (a z : Cotangent I M)
    (hz : z ∈ (extChartAt (cotangentModel I) a).source) :
    (extChartAt (cotangentModel I) a z).2 = 0 ↔ z.2 = 0 := by
  constructor
  · intro h
    apply clExt
    intro v
    have he := cotangent_extChartAt_eval I a z
      ((cotangent_extChartAt_source I a z).mp hz) v
    rw [h] at he
    exact he.symm
  · intro h
    rw [cotangent_extChartAt_snd, h]
    rfl
theorem cotangent_extChartAt_symm_ne_zero_iff (a : Cotangent I M) (w : Phase E)
    (hw : w ∈ (extChartAt (cotangentModel I) a).target) :
    ((extChartAt (cotangentModel I) a).symm w).2 ≠ 0 ↔ w.2 ≠ 0 := by
  have h := cotangent_extChartAt_snd_eq_zero_iff I a
    ((extChartAt (cotangentModel I) a).symm w)
    ((extChartAt (cotangentModel I) a).map_target hw)
  rw [(extChartAt (cotangentModel I) a).right_inv hw] at h
  exact not_congr h.symm
def coordinateField (a : Cotangent I M)
    (X : Vector (cotangentModel I) (Cotangent I M)) (w : Phase E) : Phase E :=
  mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) (extChartAt (cotangentModel I) a)
    ((extChartAt (cotangentModel I) a).symm w)
    (X ((extChartAt (cotangentModel I) a).symm w))
variable [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem contDiffAt_chartHamiltonian (a : Cotangent I M) {w : Phase E}
    (hw : w ∈ (extChartAt (cotangentModel I) a).target) (hw0 : w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w := by
  have hz0 := (cotangent_extChartAt_symm_ne_zero_iff I a w hw).mpr hw0
  have hH := OMA.RicciRegularity.contMDiffAt_hamiltonian I hz0
  have hc := (contMDiffOn_extChartAt_symm (I := cotangentModel I) (n := ∞) a).contMDiffAt
    (extChartAt_target_mem_nhds' hw)
  exact (hH.comp w hc).contDiffAt
theorem modelHamiltonianField_eq_coordinateField
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M) {w : Phase E}
    (hw : w ∈ (extChartAt (cotangentModel I) a).target) (hw0 : w.2 ≠ 0) :
    CoordinateEuler.modelHamiltonianField
      (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w = coordinateField I a X w := by
  have hz0 := (cotangent_extChartAt_symm_ne_zero_iff I a w hw).mpr hw0
  have hd := hX a ((extChartAt (cotangentModel I) a).symm w) hz0
    ((extChartAt (cotangentModel I) a).map_target hw)
  rw [(extChartAt (cotangentModel I) a).right_inv hw] at hd
  exact CoordinateEuler.modelHamiltonianField_eq hd
theorem contDiffAt_coordinateField
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M) {w : Phase E}
    (hw : w ∈ (extChartAt (cotangentModel I) a).target) (hw0 : w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (coordinateField I a X) w := by
  have hmodel := CoordinateEuler.contDiffAt_modelHamiltonianField
    (contDiffAt_chartHamiltonian I a hw hw0)
  apply hmodel.congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds' hw,
    (continuousAt_snd : ContAt (Prod.snd : Phase E → (E →L[ℝ] ℝ)) w).eventually_ne hw0]
      with v hv hv0
  exact (modelHamiltonianField_eq_coordinateField I hX a hv hv0).symm
def puncturedChartDomain (a : Cotangent I M) : Set (Phase E) :=
  (extChartAt (cotangentModel I) a).target ∩ {w | w.2 ≠ 0}
theorem isOpen_puncturedChartDomain (a : Cotangent I M) :
    IsOpen (puncturedChartDomain I a) :=
  (isOpen_extChartAt_target a).inter (isOpen_ne_fun continuous_snd continuous_const)
theorem contDiffOn_coordinateField
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M) :
    ContDiffOn ℝ ∞ (coordinateField I a X) (puncturedChartDomain I a) := by
  intro w hw
  exact (contDiffAt_coordinateField I hX a hw.1 hw.2).contDiffWithinAt
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Bundle FiberBundle Set Filter Topology
open scoped Bundle ContDiff Manifold
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem contMDiffAt_originalHamiltonianField
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (z : Cotangent I M) (hz0 : z.2 ≠ 0) :
    ContMDiffAt (cotangentModel I) (cotangentModel I).tangent ∞
      (fun w => (⟨w, X w⟩ : TangentBundle (cotangentModel I) (Cotangent I M))) z := by
  have hz : z ∈ (extChartAt (cotangentModel I) z).source := mem_extChartAt_source z
  have hp0 : (extChartAt (cotangentModel I) z z).2 ≠ 0 :=
    mt (cotangent_extChartAt_snd_eq_zero_iff I z z hz).mp hz0
  have hF := (contDiffAt_coordinateField I hX z
    ((extChartAt (cotangentModel I) z).map_source hz) hp0).contMDiffAt
  have hc : ContMDiffAt (cotangentModel I) 𝓘(ℝ, Phase E) ∞
      (extChartAt (cotangentModel I) z) z := contMDiffAt_extChartAt
  have hcomp := hF.comp z hc
  apply (contMDiffAt_section (F := Phase E)
    (E := Tan (cotangentModel I)) z).mpr
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := cotangentModel I) z).mem_nhds hz] with w hw
  change (trivializationAt (Phase E) (Tan (cotangentModel I)) z
    (⟨w, X w⟩ : TangentBundle (cotangentModel I) (Cotangent I M))).2 =
      coordinateField I z X (extChartAt (cotangentModel I) z w)
  unfold coordinateField
  rw [(extChartAt (cotangentModel I) z).left_inv hw]
  have hwchart := hw
  rw [extChartAt_source] at hwchart
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hwchart]
  exact (Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt (Phase E) (Tan (cotangentModel I)) z) hwchart (X w)).symm
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Set Filter Function
open scoped Topology
namespace OMA.PeriodicObstruction
theorem injective_two_columns_of_separating_form
    {V : Type*} [NormedAdd V] [NSpace ℝ V]
    (w X : V) (ell : V →L[ℝ] ℝ)
    (hw : ell w ≠ 0) (hXe : ell X = 0) (hX : X ≠ 0) :
    Injective (fun z : ℝ × ℝ => z.1 • w + z.2 • X) := by
  let L : (ℝ × ℝ) →L[ℝ] V :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight w +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight X
  change Injective L
  apply (injective_iff_map_eq_zero L).mpr
  rintro ⟨a, b⟩ hab
  have he : a • w + b • X = 0 := hab
  have hell := congrArg ell he
  simp only [map_add, map_smul, hXe, smul_eq_mul, mul_zero, add_zero, map_zero] at hell
  have ha : a = 0 := (mul_eq_zero.mp hell).resolve_right hw
  have hb : b = 0 := by
    rw [ha, zero_smul, zero_add] at he
    exact (smul_eq_zero.mp he).resolve_right hX
  exact Prod.ext ha hb
variable {E F : Type*}
  [NormedAdd E] [NSpace ℝ E] [FinDim ℝ E]
  [NormedAdd F] [NSpace ℝ F]
theorem eventually_ne_of_injective_fderiv {f : E → F} {x : E} {c : F}
    (hf : DiffAt ℝ f x)
    (hinj : Injective (fderiv ℝ f x)) :
    ∀ᶠ y in 𝓝[≠] x, f y ≠ c := by
  obtain ⟨K, _, hK⟩ :=
    (fderiv ℝ f x).toLinearMap.injective_iff_antilipschitz.mp hinj
  exact hf.hasFDerivAt.eventually_ne ⟨K, hK⟩
theorem exists_open_inter_fiber_singleton {f : E → F} {x : E}
    (hf : DiffAt ℝ f x)
    (hinj : Injective (fderiv ℝ f x)) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ∩ f ⁻¹' {f x} = {x} := by
  have he : ∀ᶠ y in 𝓝 x, y ≠ x → f y ≠ f x := by
    simpa only [mem_compl_iff, mem_singleton_iff] using
      (eventually_nhdsWithin_iff.mp
        (eventually_ne_of_injective_fderiv (c := f x) hf hinj))
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.mp he
  refine ⟨U, hUo, hxU, ?_⟩
  ext y
  constructor
  · intro hy
    apply mem_singleton_iff.mpr
    by_contra hyx
    exact hU hy.1 hyx hy.2
  · rintro rfl
    exact ⟨hxU, rfl⟩
end OMA.PeriodicObstruction
namespace OMA.PeriodicObstruction
theorem exists_parameter_without_return_of_countable
    {R : Set (ℝ × ℝ)} (hR : R.Countable) {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Ioo a b, ∀ t : ℝ, (s, t) ∉ R := by
  by_contra h
  have hcover : Ioo a b ⊆ Prod.fst '' R := by
    intro s hs
    have hex : ∃ t : ℝ, (s, t) ∈ R := by
      by_contra hnone
      exact h ⟨s, hs, fun t ht => hnone ⟨t, ht⟩⟩
    obtain ⟨t, ht⟩ := hex
    exact ⟨(s, t), ht, rfl⟩
  have hc : (Ioo a b).Countable := (hR.image Prod.fst).mono hcover
  exact (not_le_of_gt hab) (Cardinal.Real.Ioo_countable_iff.mp hc)
end OMA.PeriodicObstruction
end
end
section
noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped Topology
namespace OMA.PeriodicObstruction
open OMA.S_mo_473763
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
def theta (z v : Phase E) : ℝ := z.2 v.1
theorem linearized_euler_identity
    {X : Phase E → Phase E} {z : Phase E}
    (hX : DiffAt ℝ X z)
    (hEuler : ∀ᶠ y in 𝓝 z, theta y (X y) = 0) (v : Phase E) :
    v.2 (X z).1 + z.2 (fderiv ℝ X z v).1 = 0 := by
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).clm_apply hX.hasFDerivAt.fst
  have hzero : HasFDeriv (fun y : Phase E => y.2 (X y).1) 0 z :=
    (hasFDerivAt_const (𝕜 := ℝ) (x := z) (c := (0 : ℝ))).congr_of_eventuallyEq hEuler
  have he := congrArg (fun L : Phase E →L[ℝ] ℝ => L v) (hd.unique hzero)
  change z.2 (fderiv ℝ X z v).1 + v.2 (X z).1 = 0 at he
  linarith
theorem hasDerivAt_theta_variation
    {X : Phase E → Phase E} {H : Phase E → ℝ}
    {γ J : ℝ → Phase E} {t : ℝ}
    (hγ : HasDerivAt γ (X (γ t)) t)
    (hJ : HasDerivAt J (fderiv ℝ X (γ t) (J t)) t)
    (hX : DiffAt ℝ X (γ t))
    (hEuler : ∀ᶠ y in 𝓝 (γ t), theta y (X y) = 0)
    (hHam : fderiv ℝ H (γ t) = omega (X (γ t))) :
    HasDerivAt (fun s => theta (γ s) (J s))
      (-(fderiv ℝ H (γ t) (J t))) t := by
  have hp : HasDerivAt (fun s => (γ s).2) (X (γ t)).2 t :=
    (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt t hγ
  have hq : HasDerivAt (fun s => (J s).1) (fderiv ℝ X (γ t) (J t)).1 t :=
    (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt t hJ
  have hd := hp.clm_apply hq
  have he := linearized_euler_identity hX hEuler (J t)
  have hval : (X (γ t)).2 (J t).1 +
      (γ t).2 (fderiv ℝ X (γ t) (J t)).1 = -(fderiv ℝ H (γ t) (J t)) := by
    rw [hHam]
    change (X (γ t)).2 (J t).1 + (γ t).2 (fderiv ℝ X (γ t) (J t)).1 =
      -((J t).2 (X (γ t)).1 - (X (γ t)).2 (J t).1)
    linarith
  rw [hval] at hd
  exact hd
theorem theta_variation_affine
    {X : Phase E → Phase E} {H : Phase E → ℝ}
    {γ J : ℝ → Phase E} {U : Set ℝ} {t c : ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hγ : ∀ s ∈ U, HasDerivAt γ (X (γ s)) s)
    (hJ : ∀ s ∈ U, HasDerivAt J (fderiv ℝ X (γ s) (J s)) s)
    (hX : ∀ s ∈ U, DiffAt ℝ X (γ s))
    (hEuler : ∀ s ∈ U, ∀ᶠ y in 𝓝 (γ s), theta y (X y) = 0)
    (hHam : ∀ s ∈ U, fderiv ℝ H (γ s) = omega (X (γ s)))
    (henergy : ∀ s ∈ U, fderiv ℝ H (γ s) (J s) = c)
    (h0 : 0 ∈ U) (ht : t ∈ U) :
    theta (γ t) (J t) = theta (γ 0) (J 0) - t * c := by
  let f : ℝ → ℝ := fun s => theta (γ s) (J s) + s * c
  have hd : ∀ s ∈ U, HasDerivAt f 0 s := by
    intro s hs
    have h := hasDerivAt_theta_variation (hγ s hs) (hJ s hs)
      (hX s hs) (hEuler s hs) (hHam s hs)
    rw [henergy s hs] at h
    have hid : HasDerivAt (fun r : ℝ => r * c) c s := by
      exact hasDerivAt_mul_const c
    convert h.add hid using 1 <;> first | rfl | simp
  have heq := hU.is_const_of_deriv_eq_zero hUc
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht h0
  simp only [f, zero_mul, add_zero] at heq
  linarith
theorem hasDerivAt_energy_zero
    {X : Phase E → Phase E} {H : Phase E → ℝ} {γ : ℝ → Phase E} {t : ℝ}
    (hγ : HasDerivAt γ (X (γ t)) t)
    (hH : DiffAt ℝ H (γ t))
    (hHam : fderiv ℝ H (γ t) = omega (X (γ t))) :
    HasDerivAt (fun s => H (γ s)) 0 t := by
  have hd := hH.hasFDerivAt.comp_hasDerivAt t hγ
  have hz : fderiv ℝ H (γ t) (X (γ t)) = 0 := by
    rw [hHam]
    change (X (γ t)).2 (X (γ t)).1 - (X (γ t)).2 (X (γ t)).1 = 0
    exact sub_self _
  rw [hz] at hd
  exact hd
theorem energy_constant_on
    {X : Phase E → Phase E} {H : Phase E → ℝ} {γ : ℝ → Phase E}
    {U : Set ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hγ : ∀ s ∈ U, HasDerivAt γ (X (γ s)) s)
    (hH : ∀ s ∈ U, DiffAt ℝ H (γ s))
    (hHam : ∀ s ∈ U, fderiv ℝ H (γ s) = omega (X (γ s)))
    {s t : ℝ} (hs : s ∈ U) (ht : t ∈ U) :
    H (γ s) = H (γ t) := by
  have hd : ∀ r ∈ U, HasDerivAt (fun s => H (γ s)) 0 r :=
    fun r hr => hasDerivAt_energy_zero (hγ r hr) (hH r hr) (hHam r hr)
  exact hU.is_const_of_deriv_eq_zero hUc
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht
theorem linearized_energy_conservation
    {H : Phase E → ℝ} {φ : Phase E → Phase E} {x : Phase E}
    (hφ : DiffAt ℝ φ x)
    (hHφ : DiffAt ℝ H (φ x)) (hHx : DiffAt ℝ H x)
    (henergy : ∀ᶠ y in 𝓝 x, H (φ y) = H y) (v : Phase E) :
    fderiv ℝ H (φ x) (fderiv ℝ φ x v) = fderiv ℝ H x v := by
  have hd := hHφ.hasFDerivAt.comp x hφ.hasFDerivAt
  have heq := hd.unique (hHx.hasFDerivAt.congr_of_eventuallyEq henergy)
  exact congrArg (fun L : Phase E →L[ℝ] ℝ => L v) heq
end OMA.PeriodicObstruction
end
end
section
noncomputable section
open Set Metric Filter Asymptotics
open scoped Topology
namespace OMA.SmoothFlow
variable {K E F : Type*} [TopSpace K] [CompactSpace K]
  [NormedAdd E] [NSpace ℝ E]
  [NormedAdd F] [NSpace ℝ F]
theorem hasFDerivAt_uniform_of_pointwise
    {f : E → C(K, F)} {f' : E → E →L[ℝ] C(K, F)} {x : E}
    (hder : ∀ᶠ y in 𝓝 x, ∀ k : K,
      HasFDeriv (fun z => f z k) ((ContinuousMap.evalCLM ℝ k).comp (f' y)) y)
    (hcont : ContAt f' x) : HasFDeriv f (f' x) x := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hder (hcont (ball_mem_nhds _ hc)))
  filter_upwards [ball_mem_nhds x hεpos] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2
  intro k
  have bound : ∀ z ∈ ball x ε,
      ‖(ContinuousMap.evalCLM ℝ k).comp (f' z) -
        (ContinuousMap.evalCLM ℝ k).comp (f' x)‖ ≤ c := by
    intro z hz
    apply ContinuousLinearMap.opNorm_le_bound _ hc.le
    intro v
    calc
      ‖((ContinuousMap.evalCLM ℝ k).comp (f' z) -
          (ContinuousMap.evalCLM ℝ k).comp (f' x)) v‖
          = ‖((f' z - f' x) v) k‖ := rfl
      _ ≤ ‖(f' z - f' x) v‖ := ContinuousMap.norm_coe_le_norm _ k
      _ ≤ ‖f' z - f' x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ c * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact le_of_lt (by
          simpa only [Set.mem_preimage, mem_ball, dist_eq_norm] using (hε hz).2)
  exact (convex_ball x ε).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => ((hε hz).1 k).hasFDerivWithinAt) bound (mem_ball_self hεpos) hy
def multiplier (g : C(K, E →L[ℝ] F)) : C(K, E) →L[ℝ] C(K, F) := by
  let L : C(K, E) →ₗ[ℝ] C(K, F) :=
    { toFun := fun u => ⟨fun k => g k (u k), by fun_prop⟩
      map_add' := by intro u v; ext k; simp
      map_smul' := by intro a u; ext k; simp }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(K, E)) (F := C(K, F)) L ‖g‖ ?_
  intro u
  apply (ContinuousMap.norm_le (L u)
    (mul_nonneg (norm_nonneg g) (norm_nonneg u))).2
  intro k
  change ‖g k (u k)‖ ≤ ‖g‖ * ‖u‖
  calc
    ‖g k (u k)‖ ≤ ‖g k‖ * ‖u k‖ := (g k).le_opNorm _
    _ ≤ ‖g‖ * ‖u‖ :=
      mul_le_mul (g.norm_coe_le_norm _) (u.norm_coe_le_norm _)
        (norm_nonneg (u k)) (norm_nonneg g)
@[simp] theorem multiplier_apply (g : C(K, E →L[ℝ] F)) (u : C(K, E)) (k : K) :
    multiplier g u k = g k (u k) := rfl
theorem norm_multiplier_le (g : C(K, E →L[ℝ] F)) :
    ‖multiplier g‖ ≤ ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g)
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro k
  change ‖g k (u k)‖ ≤ ‖g‖ * ‖u‖
  exact ((g k).le_opNorm _).trans
    (mul_le_mul (g.norm_coe_le_norm _) (u.norm_coe_le_norm _)
      (norm_nonneg (u k)) (norm_nonneg g))
def multiplierCLM : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) := by
  let L : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →L[ℝ] C(K, F) :=
    { toFun := multiplier
      map_add' := by intro g h; ext u k; simp
      map_smul' := by intro a g; ext u k; simp }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(K, E →L[ℝ] F)) (F := C(K, E) →L[ℝ] C(K, F)) L 1 ?_
  intro g
  change ‖multiplier g‖ ≤ 1 * ‖g‖
  simpa only [one_mul] using norm_multiplier_le g
@[simp] theorem multiplierCLM_apply (g : C(K, E →L[ℝ] F)) (u : C(K, E)) (k : K) :
    multiplierCLM g u k = g k (u k) := rfl
theorem hasFDerivAt_postcomp
    {X : E → F} (hX : ContDiff ℝ 1 X) (u : C(K, E)) :
    HasFDeriv (fun v : C(K, E) => (⟨X, hX.continuous⟩ : C(E, F)).comp v)
      (multiplierCLM
        ((⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
          C(E, E →L[ℝ] F)).comp u)) u := by
  let D : C(E, E →L[ℝ] F) :=
    ⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩
  let f' : C(K, E) → C(K, E) →L[ℝ] C(K, F) :=
    fun v => multiplierCLM (D.comp v)
  have hc : Continuous f' :=
    multiplierCLM.continuous.comp D.continuous_postcomp
  apply hasFDerivAt_uniform_of_pointwise (f' := f')
  · apply always
    intro v k
    have hd := ((contDiff_one_iff_fderiv.mp hX).1 (v k)).hasFDerivAt.comp v
      (ContinuousMap.evalCLM ℝ k).hasFDerivAt
    convert hd using 1
    · rfl
    · apply clExt
      intro w
      rfl
  · exact hc.continuousAt
theorem contDiff_one_postcomp
    {X : E → F} (hX : ContDiff ℝ 1 X) :
    ContDiff ℝ 1
      (fun u : C(K, E) => (⟨X, hX.continuous⟩ : C(E, F)).comp u) := by
  apply contDiff_one_iff_hasFDerivAt.2
  refine ⟨fun u => multiplierCLM
    ((⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
      C(E, E →L[ℝ] F)).comp u), ?_, ?_⟩
  · exact multiplierCLM.continuous.comp
      (⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
        C(E, E →L[ℝ] F)).continuous_postcomp
  · exact hasFDerivAt_postcomp hX
end OMA.SmoothFlow
end
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace OMA.SmoothFlow
abbrev TimeInterval := Set.Icc (0 : ℝ) 1
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
def extendTime (f : C(TimeInterval, E)) : C(ℝ, E) :=
  f.comp ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩
@[simp] theorem extendTime_coe (f : C(TimeInterval, E)) (t : TimeInterval) :
    extendTime f (t : ℝ) = f t := by simp [extendTime]
def primitiveTime (f : C(TimeInterval, E)) : C(TimeInterval, E) where
  toFun t := ∫ s in 0..(t : ℝ), extendTime f s
  continuous_toFun :=
    (intervalIntegral.differentiable_integral_of_continuous
      (extendTime f).continuous).continuous.comp continuous_subtype_val
@[simp] theorem primitiveTime_apply (f : C(TimeInterval, E)) (t : TimeInterval) :
    primitiveTime f t = ∫ s in 0..(t : ℝ), extendTime f s := rfl
theorem norm_primitiveTime_le (f : C(TimeInterval, E)) : ‖primitiveTime f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
  intro t
  calc
    ‖primitiveTime f t‖ ≤ ‖f‖ * |(t : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      exact f.norm_coe_le_norm _
    _ ≤ ‖f‖ := by
      rw [sub_zero, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right (norm_nonneg f) t.property.2
def primitiveTimeCLM : C(TimeInterval, E) →L[ℝ] C(TimeInterval, E) := by
  let L : C(TimeInterval, E) →ₗ[ℝ] C(TimeInterval, E) :=
    { toFun := primitiveTime
      map_add' := by
        intro f g
        ext t
        exact intervalIntegral.integral_add
          ((extendTime f).continuous.intervalIntegrable _ _)
          ((extendTime g).continuous.intervalIntegrable _ _)
      map_smul' := by
        intro a f
        ext t
        exact intervalIntegral.integral_smul a (extendTime f) }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(TimeInterval, E)) (F := C(TimeInterval, E)) L 1 ?_
  intro f
  change ‖primitiveTime f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using norm_primitiveTime_le f
@[simp] theorem primitiveTimeCLM_apply (f : C(TimeInterval, E)) (t : TimeInterval) :
    primitiveTimeCLM f t = ∫ s in 0..(t : ℝ), extendTime f s := rfl
def picardResidual (X : C(E, E)) (z : (E × ℝ) × C(TimeInterval, E)) :
    C(TimeInterval, E) :=
  z.2 - cConst TimeInterval z.1.1 -
    z.1.2 • primitiveTimeCLM (X.comp z.2)
theorem contDiff_one_picardResidual {X : E → E} (hX : ContDiff ℝ 1 X) :
    ContDiff ℝ 1 (picardResidual (⟨X, hX.continuous⟩ : C(E, E))) := by
  have hx : ContDiff ℝ 1
      (fun z : (E × ℝ) × C(TimeInterval, E) => z.1.1) :=
    contDiff_fst.fst
  have hh : ContDiff ℝ 1
      (fun z : (E × ℝ) × C(TimeInterval, E) => z.1.2) :=
    contDiff_fst.snd
  have hu : ContDiff ℝ 1
      (fun z : (E × ℝ) × C(TimeInterval, E) => z.2) :=
    contDiff_snd
  have hc := (ContinuousLinearMap.const ℝ TimeInterval :
    E →L[ℝ] C(TimeInterval, E)).contDiff.comp hx
  have hN := (contDiff_one_postcomp (K := TimeInterval) hX).comp hu
  have hV := (primitiveTimeCLM : C(TimeInterval, E) →L[ℝ]
    C(TimeInterval, E)).contDiff.comp hN
  exact (hu.sub hc).sub (hh.smul hV)
@[simp] theorem picardResidual_zero_scale (X : C(E, E)) (x : E)
    (u : C(TimeInterval, E)) :
    picardResidual X ((x, 0), u) = u - cConst TimeInterval x := by
  simp [picardResidual]
theorem picardResidual_partial_curve_eq_id {X : E → E}
    (hX : ContDiff ℝ 1 X) (x : E) :
    (fderiv ℝ (picardResidual (⟨X, hX.continuous⟩ : C(E, E)))
      ((x, 0), cConst TimeInterval x)).comp
        (ContinuousLinearMap.inr ℝ (E × ℝ) C(TimeInterval, E)) =
      clId ℝ C(TimeInterval, E) := by
  let u := cConst TimeInterval x
  have hi : HasFDeriv
      (fun v : C(TimeInterval, E) => ((x, (0 : ℝ)), v))
      (ContinuousLinearMap.inr ℝ (E × ℝ) C(TimeInterval, E)) u := by
    convert (hasFDerivAt_const (x, (0 : ℝ)) u).prodMk (hasFDerivAt_id u) using 1 <;> rfl
  have hg := ((contDiff_one_picardResidual hX).differentiable
    (by norm_num) ((x, 0), u)).hasFDerivAt.comp u hi
  have hid : HasFDeriv
      (fun v : C(TimeInterval, E) =>
        picardResidual (⟨X, hX.continuous⟩ : C(E, E)) ((x, 0), v))
      (clId ℝ C(TimeInterval, E)) u := by
    simpa only [picardResidual_zero_scale, id_eq] using!
      (hasFDerivAt_id u).sub_const (cConst TimeInterval x)
  exact hg.unique hid
theorem exists_contDiff_picard_family_unique {X : E → E}
    (hX : ContDiff ℝ 1 X) (x₀ : E) :
    ∃ U : E × ℝ → C(TimeInterval, E),
      ContDiffAt ℝ 1 U (x₀, 0) ∧
      U (x₀, 0) = cConst TimeInterval x₀ ∧
      (∀ᶠ z in 𝓝 (x₀, (0 : ℝ)),
        U z = cConst TimeInterval z.1 +
          z.2 • primitiveTimeCLM
            ((⟨X, hX.continuous⟩ : C(E, E)).comp (U z))) ∧
      ∀ᶠ w in 𝓝 ((x₀, (0 : ℝ)), cConst TimeInterval x₀),
        (w.2 = cConst TimeInterval w.1.1 +
          w.1.2 • primitiveTimeCLM
            ((⟨X, hX.continuous⟩ : C(E, E)).comp w.2)) ↔ U w.1 = w.2 := by
  let G := picardResidual (⟨X, hX.continuous⟩ : C(E, E))
  let u₀ := cConst TimeInterval x₀
  have hG : ContDiffAt ℝ 1 G ((x₀, 0), u₀) :=
    (contDiff_one_picardResidual hX).contDiffAt
  have hinv :
      ((fderiv ℝ G ((x₀, 0), u₀)).comp
        (ContinuousLinearMap.inr ℝ (E × ℝ) C(TimeInterval, E))).IsInvertible := by
    rw [show (fderiv ℝ G ((x₀, 0), u₀)).comp
        (ContinuousLinearMap.inr ℝ (E × ℝ) C(TimeInterval, E)) =
        clId ℝ C(TimeInterval, E) from
          picardResidual_partial_curve_eq_id hX x₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ C(TimeInterval, E), rfl⟩
  let U := hG.implicitFunction (by norm_num) hinv
  refine ⟨U, hG.contDiffAt_implicitFunction (by norm_num) hinv,
    hG.implicitFunction_apply_self (by norm_num) hinv, ?_, ?_⟩
  have hzero : G ((x₀, 0), u₀) = 0 := by simp [G, u₀]
  · filter_upwards [hG.eventually_apply_implicitFunction (by norm_num) hinv] with z hz
    change G (z, U z) = G ((x₀, 0), u₀) at hz
    rw [hzero] at hz
    exact sub_eq_zero.mp (by
      simpa only [G, picardResidual, sub_sub] using hz)
  · filter_upwards [hG.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv] with w hw
    have hzero : G ((x₀, 0), u₀) = 0 := by simp [G, u₀]
    change G w = G ((x₀, 0), u₀) ↔ U w.1 = w.2 at hw
    simpa only [hzero, G, picardResidual, sub_sub, sub_eq_zero] using hw
end OMA.SmoothFlow
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace OMA.SmoothFlow
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
theorem hasDerivWithinAt_of_integral_equation
    {f g : C(TimeInterval, E)} {c : E} {h : ℝ}
    (heq : f = cConst TimeInterval c + h • primitiveTimeCLM g)
    (t : TimeInterval) :
    HasDerivWithinAt (fun s => extendTime f s)
      (h • g t) (Set.Icc (0 : ℝ) 1) (t : ℝ) := by
  have hc := (extendTime g).continuous
  have hd := ((intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 (t : ℝ))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_smul h).const_add c
  have hd' : HasDerivWithinAt
      (fun u => c + h • ∫ s in 0..u, extendTime g s)
      (h • g t) (Set.Icc (0 : ℝ) 1) (t : ℝ) := by
    simpa only [extendTime_coe, Pi.smul_apply] using hd.hasDerivWithinAt
  apply hd'.congr_of_mem _ t.property
  intro u hu
  have hu' : extendTime f u = f ⟨u, hu⟩ := by
    simp only [extendTime, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Set.projIcc_of_mem zero_le_one hu]
  rw [hu']
  exact congrArg (fun w : C(TimeInterval, E) => w ⟨u, hu⟩) heq
theorem picard_equation_hasDerivWithinAt
    (X : C(E, E)) {u : C(TimeInterval, E)} {x : E} {h : ℝ}
    (heq : u = cConst TimeInterval x +
      h • primitiveTimeCLM (X.comp u)) (t : TimeInterval) :
    HasDerivWithinAt (fun s => extendTime u s)
      (h • X (u t)) (Set.Icc (0 : ℝ) 1) (t : ℝ) :=
  hasDerivWithinAt_of_integral_equation heq t
theorem picard_first_variation_integral
    {X : E → E} (hX : ContDiff ℝ 1 X)
    {U : E → C(TimeInterval, E)} {x : E}
    {U' : E →L[ℝ] C(TimeInterval, E)} (hU : HasFDeriv U U' x)
    {h : ℝ}
    (heq : ∀ᶠ y in 𝓝 x, U y = cConst TimeInterval y +
      h • primitiveTimeCLM ((⟨X, hX.continuous⟩ : C(E, E)).comp (U y)))
    (v : E) :
    U' v = cConst TimeInterval v +
      h • primitiveTimeCLM
        (multiplier
          ((⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
            C(E, E →L[ℝ] E)).comp (U x)) (U' v)) := by
  let C : E →L[ℝ] C(TimeInterval, E) := ContinuousLinearMap.const ℝ TimeInterval
  let V : C(TimeInterval, E) →L[ℝ] C(TimeInterval, E) := primitiveTimeCLM
  let D : C(TimeInterval, E) →L[ℝ] C(TimeInterval, E) :=
    multiplierCLM
      ((⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
        C(E, E →L[ℝ] E)).comp (U x))
  have hN := (hasFDerivAt_postcomp (K := TimeInterval) hX (U x)).comp x hU
  have hV := V.hasFDerivAt.comp x hN
  have hrhs := C.hasFDerivAt.add (hV.const_smul h)
  have hd : C + h • (V.comp (D.comp U')) = U' := by
    exact (hrhs.congr_of_eventuallyEq heq).unique hU
  have hv := congrArg (fun L : E →L[ℝ] C(TimeInterval, E) => L v) hd
  exact hv.symm
theorem picard_first_variation_hasDerivWithinAt
    {X : E → E} (hX : ContDiff ℝ 1 X)
    {U : E → C(TimeInterval, E)} {x : E}
    {U' : E →L[ℝ] C(TimeInterval, E)} (hU : HasFDeriv U U' x)
    {h : ℝ}
    (heq : ∀ᶠ y in 𝓝 x, U y = cConst TimeInterval y +
      h • primitiveTimeCLM ((⟨X, hX.continuous⟩ : C(E, E)).comp (U y)))
    (v : E) (t : TimeInterval) :
    HasDerivWithinAt (fun s => extendTime (U' v) s)
      (h • (fderiv ℝ X (U x t) (U' v t)))
      (Set.Icc (0 : ℝ) 1) (t : ℝ) := by
  exact hasDerivWithinAt_of_integral_equation
    (picard_first_variation_integral hX hU heq v) t
theorem picard_time_derivative_at_zero
    {X : E → E} (hX : ContDiff ℝ 1 X)
    {U : ℝ → C(TimeInterval, E)} {U' : C(TimeInterval, E)}
    (hU : HasDerivAt U U' 0) {x : E}
    (heq : ∀ᶠ h in 𝓝 (0 : ℝ), U h = cConst TimeInterval x +
      h • primitiveTimeCLM ((⟨X, hX.continuous⟩ : C(E, E)).comp (U h))) :
    U' = primitiveTimeCLM
      ((⟨X, hX.continuous⟩ : C(E, E)).comp (cConst TimeInterval x)) := by
  have hzero : U 0 = cConst TimeInterval x := by
    simpa only [zero_smul, add_zero] using heq.self_of_nhds
  have hN := (hasFDerivAt_postcomp (K := TimeInterval) hX (U 0)).comp_hasDerivAt 0 hU
  have hV := (primitiveTimeCLM : C(TimeInterval, E) →L[ℝ]
    C(TimeInterval, E)).hasFDerivAt.comp_hasDerivAt 0 hN
  have hrhs := ((hasDerivAt_id (0 : ℝ)).smul hV).const_add
    (cConst TimeInterval x)
  have he := hU.unique (hrhs.congr_of_eventuallyEq heq)
  simpa only [id_eq, compApply, one_smul, zero_smul, zero_add, add_zero, hzero] using he
theorem picard_endpoint_hasDerivAt_zero
    {X : E → E} (hX : ContDiff ℝ 1 X)
    {U : ℝ → C(TimeInterval, E)} {U' : C(TimeInterval, E)}
    (hU : HasDerivAt U U' 0) {x : E}
    (heq : ∀ᶠ h in 𝓝 (0 : ℝ), U h = cConst TimeInterval x +
      h • primitiveTimeCLM ((⟨X, hX.continuous⟩ : C(E, E)).comp (U h))) :
    HasDerivAt (fun h => U h ⟨1, by constructor <;> norm_num⟩) (X x) 0 := by
  let t₁ : TimeInterval := ⟨1, by constructor <;> norm_num⟩
  have hd := (ContinuousMap.evalCLM ℝ t₁).hasFDerivAt.comp_hasDerivAt 0 hU
  have hU' := picard_time_derivative_at_zero hX hU heq
  convert hd using 1 <;> try rfl
  simp [hU', t₁, primitiveTimeCLM_apply, extendTime]
end OMA.SmoothFlow
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace OMA.SmoothFlow
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
def timeRescale (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : C(TimeInterval, TimeInterval) where
  toFun t := ⟨r * (t : ℝ), mul_nonneg hr.1 t.property.1,
    (mul_le_of_le_one_left t.property.1 hr.2).trans t.property.2⟩
  continuous_toFun := by fun_prop
@[simp] theorem timeRescale_coe (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (t : TimeInterval) :
    (timeRescale r hr t : ℝ) = r * (t : ℝ) := rfl
theorem norm_rescale_sub_const_le (u : C(TimeInterval, E)) (x : E)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖u.comp (timeRescale r hr) - cConst TimeInterval x‖ ≤
      ‖u - cConst TimeInterval x‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg (u - cConst TimeInterval x))).2
  intro t
  exact (u - cConst TimeInterval x).norm_coe_le_norm (timeRescale r hr t)
theorem picard_equation_rescale (X : C(E, E))
    {u : C(TimeInterval, E)} {x : E} {h : ℝ}
    (heq : u = cConst TimeInterval x +
      h • primitiveTimeCLM (X.comp u))
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    u.comp (timeRescale r hr) =
      cConst TimeInterval x +
        (h * r) • primitiveTimeCLM (X.comp (u.comp (timeRescale r hr))) := by
  apply ContinuousMap.ext
  intro t
  have hi :
      (∫ s in 0..(t : ℝ), extendTime (X.comp (u.comp (timeRescale r hr))) s) =
        ∫ s in 0..(t : ℝ), extendTime (X.comp u) (r * s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le t.property.1] at hs
      exact ⟨hs.1, hs.2.trans t.property.2⟩
    have hrs : r * s ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr.1 hs'.1, (mul_le_of_le_one_left hs'.1 hr.2).trans hs'.2⟩
    simp only [extendTime, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Set.projIcc_of_mem zero_le_one hs', Set.projIcc_of_mem zero_le_one hrs]
    rfl
  have hi' :
      r • (∫ s in 0..(t : ℝ), extendTime (X.comp (u.comp (timeRescale r hr))) s) =
        ∫ s in 0..(r * (t : ℝ)), extendTime (X.comp u) s := by
    rw [hi]
    simpa only [mul_zero] using
      (intervalIntegral.smul_integral_comp_mul_left
        (fun s => extendTime (X.comp u) s) (a := 0) (b := (t : ℝ)) r)
  have hu := congrArg (fun v : C(TimeInterval, E) => v (timeRescale r hr t)) heq
  change u (timeRescale r hr t) =
    x + (h * r) • (∫ s in 0..(t : ℝ),
      extendTime (X.comp (u.comp (timeRescale r hr))) s)
  rw [mul_smul, hi']
  exact hu
end OMA.SmoothFlow
end
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OMA.SmoothFlow
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
structure LocalPicardData (X : C(E, E)) (x₀ : E) where
  radius : ℝ
  radius_pos : 0 < radius
  curveRadius : ℝ
  curveRadius_pos : 0 < curveRadius
  curves : E × ℝ → C(TimeInterval, E)
  contDiff_at : ∀ z ∈ ball (x₀, (0 : ℝ)) radius, ContDiffAt ℝ 1 curves z
  equation : ∀ z ∈ ball (x₀, (0 : ℝ)) radius,
    curves z = cConst TimeInterval z.1 +
      z.2 • primitiveTimeCLM (X.comp (curves z))
  curve_close : ∀ z ∈ ball (x₀, (0 : ℝ)) radius,
    ‖curves z - cConst TimeInterval x₀‖ < curveRadius
  unique : ∀ z ∈ ball (x₀, (0 : ℝ)) radius, ∀ v : C(TimeInterval, E),
    ‖v - cConst TimeInterval x₀‖ < curveRadius →
    v = cConst TimeInterval z.1 + z.2 • primitiveTimeCLM (X.comp v) →
    curves z = v
theorem exists_localPicardData {X : E → E} (hX : ContDiff ℝ 1 X) (x₀ : E) :
    Nonempty (LocalPicardData (⟨X, hX.continuous⟩ : C(E, E)) x₀) := by
  obtain ⟨U, hU, hzero, heq, huniq⟩ := exists_contDiff_picard_family_unique hX x₀
  let u₀ := cConst TimeInterval x₀
  obtain ⟨δ, hδ, hδuniq⟩ := Metric.mem_nhds_iff.mp huniq
  have hclose : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), ‖U z - u₀‖ < δ := by
    filter_upwards [hU.continuousAt (ball_mem_nhds (U (x₀, 0)) hδ)] with z hz
    simpa only [Set.mem_preimage, mem_ball, hzero, dist_eq_norm, u₀] using hz
  have hall : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)),
      ContDiffAt ℝ 1 U z ∧
      (U z = cConst TimeInterval z.1 +
        z.2 • primitiveTimeCLM ((⟨X, hX.continuous⟩ : C(E, E)).comp (U z))) ∧
      ‖U z - u₀‖ < δ := by
    filter_upwards [hU.eventually (by decide), heq, hclose] with z hc he hn
    exact ⟨hc, he, hn⟩
  obtain ⟨ε, hε, hεall⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨{
    radius := min ε δ
    radius_pos := lt_min hε hδ
    curveRadius := δ
    curveRadius_pos := hδ
    curves := U
    contDiff_at := ?_
    equation := ?_
    curve_close := ?_
    unique := ?_
  }⟩
  · intro z hz
    exact (hεall ((ball_subset_ball (min_le_left ε δ)) hz)).1
  · intro z hz
    exact (hεall ((ball_subset_ball (min_le_left ε δ)) hz)).2.1
  · intro z hz
    exact (hεall ((ball_subset_ball (min_le_left ε δ)) hz)).2.2
  · intro z hz v hv he
    apply (hδuniq (a := (z, v)) ?_).mp he
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hz).trans_le (min_le_right ε δ),
      by simpa only [dist_eq_norm] using hv⟩
namespace LocalPicardData
variable {X : C(E, E)} {x₀ : E} (d : LocalPicardData X x₀)
@[simp] theorem curves_zero {x : E} (hx : dist x x₀ < d.radius) :
    d.curves (x, 0) = cConst TimeInterval x := by
  have hz : (x, (0 : ℝ)) ∈ ball (x₀, (0 : ℝ)) d.radius := by
    simpa only [mem_ball, dist_prod_same_right] using hx
  simpa only [zero_smul, add_zero] using d.equation _ hz
theorem rescaled_mem {x : E} {h : ℝ}
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (x, h * r) ∈ ball (x₀, (0 : ℝ)) d.radius := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right] at hz ⊢
  refine ⟨hz.1, lt_of_le_of_lt ?_ hz.2⟩
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg h)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2
theorem curves_rescale {x : E} {h : ℝ}
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    d.curves (x, h * r) = (d.curves (x, h)).comp (timeRescale r hr) := by
  apply d.unique (x, h * r) (d.rescaled_mem hz hr)
  · exact (norm_rescale_sub_const_le _ _ r hr).trans_lt (d.curve_close _ hz)
  · exact picard_equation_rescale X (d.equation _ hz) r hr
end LocalPicardData
end OMA.SmoothFlow
end
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OMA.SmoothFlow.LocalPicardData
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
variable {X : C(E, E)} {x₀ : E} (d : LocalPicardData X x₀)
def endpoint (z : E × ℝ) : E :=
  d.curves z ⟨1, by constructor <;> norm_num⟩
theorem contDiffAt_endpoint {z : E × ℝ} (hz : z ∈ ball (x₀, (0 : ℝ)) d.radius) :
    ContDiffAt ℝ 1 d.endpoint z := by
  exact (ContinuousMap.evalCLM ℝ (⟨1, by constructor <;> norm_num⟩ : TimeInterval)).contDiff.contDiffAt.comp
    z (d.contDiff_at z hz)
theorem endpoint_zero {x : E} (hx : dist x x₀ < d.radius) :
    d.endpoint (x, 0) = x := by
  simp only [endpoint, d.curves_zero hx, ContinuousMap.const_apply]
theorem endpoint_rescale {x : E} {h : ℝ}
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    d.endpoint (x, h * r) = extendTime (d.curves (x, h)) r := by
  simp only [endpoint, d.curves_rescale hz r hr, ContinuousMap.comp_apply,
    extendTime, ContinuousMap.coe_mk, Set.projIcc_of_mem zero_le_one hr]
  congr 1
  apply Subtype.ext
  simp only [timeRescale_coe, mul_one]
theorem endpoint_hasDerivAt_zero (hX : ContDiff ℝ 1 X)
    {x : E} (hx : dist x x₀ < d.radius) :
    HasDerivAt (fun t => d.endpoint (x, t)) (X x) 0 := by
  have hz : (x, (0 : ℝ)) ∈ ball (x₀, (0 : ℝ)) d.radius := by
    simpa only [mem_ball, dist_prod_same_right] using hx
  have hi : HasDerivAt (fun t : ℝ => (x, t)) (0, (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ))
  have hu := ((d.contDiff_at _ hz).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hi
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ),
      d.curves (x, t) = cConst TimeInterval x +
        t • primitiveTimeCLM (X.comp (d.curves (x, t))) := by
    filter_upwards [hi.continuousAt (isOpen_ball.mem_nhds hz)] with t ht
    exact d.equation _ ht
  exact picard_endpoint_hasDerivAt_zero hX hu heq
theorem endpoint_hasDerivAt_of_ratio
    {x : E} {h t : ℝ} (hh : h ≠ 0)
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius)
    (ht : t / h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => d.endpoint (x, s)) (X (d.endpoint (x, t))) t := by
  let u := d.curves (x, h)
  let r : TimeInterval := ⟨t / h, ht.1.le, ht.2.le⟩
  have hdw := picard_equation_hasDerivWithinAt X (d.equation _ hz) r
  have hd : HasDerivAt (fun s => extendTime u s)
      (h • X (extendTime u (t / h))) (t / h) := by
    change HasDerivAt (fun s => extendTime (d.curves (x, h)) s)
      (h • X (extendTime (d.curves (x, h)) (r : ℝ))) (r : ℝ)
    simpa only [extendTime_coe] using
      hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hratio : HasDerivAt (fun s : ℝ => s / h) (1 / h) t :=
    (hasDerivAt_id t).div_const h
  have heq : (fun s => d.endpoint (x, s)) =ᶠ[𝓝 t]
      (fun s => extendTime u (s / h)) := by
    filter_upwards [hratio.continuousAt (isOpen_Ioo.mem_nhds ht)] with s hs
    have hs' : h * (s / h) = s := by field_simp
    simpa only [hs'] using d.endpoint_rescale hz (s / h) ⟨hs.1.le, hs.2.le⟩
  have heval : d.endpoint (x, t) = extendTime u (t / h) := heq.self_of_nhds
  have hcomp := hd.scomp t hratio
  have hcomp' : HasDerivAt (fun s => extendTime u (s / h))
      (X (d.endpoint (x, t))) t := by
    simpa only [Function.comp_def, one_div, smul_smul, inv_mul_cancel₀ hh, one_smul, ← heval] using hcomp
  exact hcomp'.congr_of_eventuallyEq heq
theorem endpoint_hasDerivAt (hX : ContDiff ℝ 1 X)
    {x : E} {t : ℝ}
    (hx : dist x x₀ < d.radius / 3)
    (ht : t ∈ Ioo (-(d.radius / 3)) (d.radius / 3)) :
    HasDerivAt (fun s => d.endpoint (x, s)) (X (d.endpoint (x, t))) t := by
  by_cases ht0 : t = 0
  · subst t
    have hx' : dist x x₀ < d.radius := by linarith [d.radius_pos]
    simpa only [d.endpoint_zero hx'] using d.endpoint_hasDerivAt_zero hX hx'
  · apply d.endpoint_hasDerivAt_of_ratio (h := 2 * t) (mul_ne_zero (by norm_num) ht0)
    · rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
      refine ⟨by dsimp; linarith [d.radius_pos], ?_⟩
      have hta : |t| < d.radius / 3 := abs_lt.mpr ht
      dsimp
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      change 2 * |t| < d.radius
      linarith [d.radius_pos]
    · have hr : t / (2 * t) = (1 / 2 : ℝ) := by field_simp
      rw [hr]
      constructor <;> norm_num
end OMA.SmoothFlow.LocalPicardData
end
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OMA.SmoothFlow.LocalPicardData
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
variable {X : C(E, E)} {x₀ : E} (d : LocalPicardData X x₀)
def initialDerivative (z : E × ℝ) : E →L[ℝ] C(TimeInterval, E) :=
  (fderiv ℝ d.curves z).comp (ContinuousLinearMap.inl ℝ E ℝ)
theorem hasFDerivAt_curves_initial {x : E} {h : ℝ}
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius) :
    HasFDeriv (fun y => d.curves (y, h)) (d.initialDerivative (x, h)) x := by
  have hi : HasFDeriv (fun y : E => (y, h)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const h x)
  exact ((d.contDiff_at _ hz).differentiableAt (by norm_num)).hasFDerivAt.comp x hi
theorem initialDerivative_continuousAt {z : E × ℝ}
    (hz : z ∈ ball (x₀, (0 : ℝ)) d.radius) :
    ContAt d.initialDerivative z := by
  exact ((d.contDiff_at _ hz).continuousAt_fderiv (by norm_num)).clm_comp continuousAt_const
theorem fderiv_endpoint_initial {x : E} {h : ℝ}
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius) (v : E) :
    fderiv ℝ (fun y => d.endpoint (y, h)) x v =
      d.initialDerivative (x, h) v ⟨1, by constructor <;> norm_num⟩ := by
  have hd := (ContinuousMap.evalCLM ℝ
    (⟨1, by constructor <;> norm_num⟩ : TimeInterval)).hasFDerivAt.comp x
      (d.hasFDerivAt_curves_initial hz)
  exact congrArg (fun L : E →L[ℝ] E => L v) hd.fderiv
theorem first_variation_integral (hX : ContDiff ℝ 1 X)
    {x : E} {h : ℝ} (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius) (v : E) :
    d.initialDerivative (x, h) v = cConst TimeInterval v +
      h • primitiveTimeCLM
        (multiplier
          ((⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
            C(E, E →L[ℝ] E)).comp (d.curves (x, h)))
          (d.initialDerivative (x, h) v)) := by
  apply picard_first_variation_integral hX (d.hasFDerivAt_curves_initial hz)
  have hi : ContAt (fun y : E => (y, h)) x := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hi (isOpen_ball.mem_nhds hz)] with y hy
  exact d.equation _ hy
theorem initialDerivative_zero (hX : ContDiff ℝ 1 X)
    {x : E} (hx : dist x x₀ < d.radius) (v : E) :
    d.initialDerivative (x, 0) v = cConst TimeInterval v := by
  have hz : (x, (0 : ℝ)) ∈ ball (x₀, (0 : ℝ)) d.radius := by
    simpa only [mem_ball, dist_prod_same_right] using hx
  simpa only [zero_smul, add_zero] using d.first_variation_integral hX hz v
theorem fderiv_endpoint_initial_rescale {x : E} {h : ℝ}
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (v : E) :
    fderiv ℝ (fun y => d.endpoint (y, h * r)) x v =
      extendTime (d.initialDerivative (x, h) v) r := by
  let tr : TimeInterval := ⟨r, hr⟩
  have hd := (ContinuousMap.evalCLM ℝ tr).hasFDerivAt.comp x
    (d.hasFDerivAt_curves_initial hz)
  have heq : (fun y => d.endpoint (y, h * r)) =ᶠ[𝓝 x]
      (fun y => d.curves (y, h) tr) := by
    have hi : ContAt (fun y : E => (y, h)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hi (isOpen_ball.mem_nhds hz)] with y hy
    simpa only [extendTime, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Set.projIcc_of_mem zero_le_one hr, tr] using d.endpoint_rescale hy r hr
  have he := congrArg (fun L : E →L[ℝ] E => L v)
    (hd.congr_of_eventuallyEq heq).fderiv
  simpa only [ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
    extendTime, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Set.projIcc_of_mem zero_le_one hr, tr] using he
theorem endpoint_first_variation_of_ratio (hX : ContDiff ℝ 1 X)
    {x : E} {h t : ℝ} (hh : h ≠ 0)
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius)
    (ht : t / h ∈ Ioo (0 : ℝ) 1) (v : E) :
    HasDerivAt (fun s => fderiv ℝ (fun y => d.endpoint (y, s)) x v)
      (fderiv ℝ X (d.endpoint (x, t))
        (fderiv ℝ (fun y => d.endpoint (y, t)) x v)) t := by
  let A := d.initialDerivative (x, h) v
  let r : TimeInterval := ⟨t / h, ht.1.le, ht.2.le⟩
  have hU := d.hasFDerivAt_curves_initial hz
  have heqU : ∀ᶠ y in 𝓝 x, d.curves (y, h) = cConst TimeInterval y +
      h • primitiveTimeCLM (X.comp (d.curves (y, h))) := by
    have hi : ContAt (fun y : E => (y, h)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hi (isOpen_ball.mem_nhds hz)] with y hy
    exact d.equation _ hy
  have hdw := picard_first_variation_hasDerivWithinAt hX hU heqU v r
  have hd : HasDerivAt (fun s => extendTime A s)
      (h • fderiv ℝ X (extendTime (d.curves (x, h)) (t / h))
        (extendTime A (t / h))) (t / h) := by
    simpa only [A, r, extendTime, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩] using
      hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hratio : HasDerivAt (fun s : ℝ => s / h) (1 / h) t :=
    (hasDerivAt_id t).div_const h
  have heq : (fun s => fderiv ℝ (fun y => d.endpoint (y, s)) x v) =ᶠ[𝓝 t]
      (fun s => extendTime A (s / h)) := by
    filter_upwards [hratio.continuousAt (isOpen_Ioo.mem_nhds ht)] with s hs
    have hs' : h * (s / h) = s := by field_simp
    simpa only [hs', A] using
      d.fderiv_endpoint_initial_rescale hz (s / h) ⟨hs.1.le, hs.2.le⟩ v
  have heval := heq.self_of_nhds
  have hbase : d.endpoint (x, t) = extendTime (d.curves (x, h)) (t / h) := by
    have ht' : h * (t / h) = t := by field_simp
    simpa only [ht'] using d.endpoint_rescale hz (t / h) ⟨ht.1.le, ht.2.le⟩
  have hcomp := hd.scomp t hratio
  have hcomp' : HasDerivAt (fun s => extendTime A (s / h))
      (fderiv ℝ X (d.endpoint (x, t))
        (fderiv ℝ (fun y => d.endpoint (y, t)) x v)) t := by
    simpa only [Function.comp_def, one_div, smul_smul, inv_mul_cancel₀ hh,
      one_smul, ← heval, ← hbase] using hcomp
  exact hcomp'.congr_of_eventuallyEq heq
omit [CompleteSpace E] in
theorem hasDerivAt_zero_of_eventually_eq_add_smul
    {f g : ℝ → E} {v : E} (hg : ContAt g 0)
    (heq : ∀ᶠ t in 𝓝 (0 : ℝ), f t = v + t • g t) :
    HasDerivAt f (g 0) 0 := by
  have hf0 : f 0 = v := by
    simpa only [zero_smul, add_zero] using heq.self_of_nhds
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hslope : (fun t : ℝ => t⁻¹ • (f (0 + t) - f 0)) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have htn : t ≠ 0 := ht0
    simp only [zero_add, ht, hf0, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ htn, one_smul]
  exact (tendsto_congr' hslope).mpr (hg.mono_left nhdsWithin_le_nhds)
def variationKernel (hX : ContDiff ℝ 1 X) (z : E × ℝ) (v : E) : E :=
  primitiveTimeCLM
    (multiplier
      ((⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
        C(E, E →L[ℝ] E)).comp (d.curves z))
      (d.initialDerivative z v)) ⟨1, by constructor <;> norm_num⟩
theorem variationKernel_continuousAt (hX : ContDiff ℝ 1 X)
    {z : E × ℝ} (hz : z ∈ ball (x₀, (0 : ℝ)) d.radius) (v : E) :
    ContAt (fun z => d.variationKernel hX z v) z := by
  let D : C(E, E →L[ℝ] E) := ⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩
  have hN := D.continuous_postcomp.continuousAt.comp (d.contDiff_at _ hz).continuousAt
  have hM := multiplierCLM.continuous.continuousAt.comp hN
  have hV := (d.initialDerivative_continuousAt hz).clm_apply (continuousAt_const (y := v))
  have hP := primitiveTimeCLM.continuous.continuousAt.comp (hM.clm_apply hV)
  exact (ContinuousMap.evalCLM ℝ
    (⟨1, by constructor <;> norm_num⟩ : TimeInterval)).continuous.continuousAt.comp hP
theorem variationKernel_zero (hX : ContDiff ℝ 1 X)
    {x : E} (hx : dist x x₀ < d.radius) (v : E) :
    d.variationKernel hX (x, 0) v = fderiv ℝ X x v := by
  unfold variationKernel
  rw [d.curves_zero hx, d.initialDerivative_zero hX hx v]
  simp [primitiveTimeCLM_apply, extendTime]
theorem endpoint_initial_integral (hX : ContDiff ℝ 1 X)
    {x : E} {h : ℝ} (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius) (v : E) :
    fderiv ℝ (fun y => d.endpoint (y, h)) x v =
      v + h • d.variationKernel hX (x, h) v := by
  rw [d.fderiv_endpoint_initial hz]
  exact congrArg (fun u : C(TimeInterval, E) => u ⟨1, by constructor <;> norm_num⟩)
    (d.first_variation_integral hX hz v)
theorem endpoint_first_variation_zero (hX : ContDiff ℝ 1 X)
    {x : E} (hx : dist x x₀ < d.radius) (v : E) :
    HasDerivAt (fun s => fderiv ℝ (fun y => d.endpoint (y, s)) x v)
      (fderiv ℝ X x v) 0 := by
  have hz : (x, (0 : ℝ)) ∈ ball (x₀, (0 : ℝ)) d.radius := by
    simpa only [mem_ball, dist_prod_same_right] using hx
  have hi : ContAt (fun t : ℝ => (x, t)) 0 := continuousAt_const.prodMk continuousAt_id
  have hc := (d.variationKernel_continuousAt hX hz v).comp hi
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ),
      fderiv ℝ (fun y => d.endpoint (y, t)) x v =
        v + t • d.variationKernel hX (x, t) v := by
    filter_upwards [hi (isOpen_ball.mem_nhds hz)] with t ht
    exact d.endpoint_initial_integral hX ht v
  have hd := hasDerivAt_zero_of_eventually_eq_add_smul hc heq
  simpa only [compApply, d.variationKernel_zero hX hx v] using hd
theorem endpoint_first_variation (hX : ContDiff ℝ 1 X)
    {x : E} {t : ℝ}
    (hx : dist x x₀ < d.radius / 3)
    (ht : t ∈ Ioo (-(d.radius / 3)) (d.radius / 3)) (v : E) :
    HasDerivAt (fun s => fderiv ℝ (fun y => d.endpoint (y, s)) x v)
      (fderiv ℝ X (d.endpoint (x, t))
        (fderiv ℝ (fun y => d.endpoint (y, t)) x v)) t := by
  by_cases ht0 : t = 0
  · subst t
    have hx' : dist x x₀ < d.radius := by linarith [d.radius_pos]
    have hz : (x, (0 : ℝ)) ∈ ball (x₀, (0 : ℝ)) d.radius := by
      simpa only [mem_ball, dist_prod_same_right] using hx'
    simpa only [d.endpoint_zero hx', d.fderiv_endpoint_initial hz v,
      d.initialDerivative_zero hX hx' v, ContinuousMap.const_apply] using
      d.endpoint_first_variation_zero hX hx' v
  · apply d.endpoint_first_variation_of_ratio hX (h := 2 * t)
      (mul_ne_zero (by norm_num) ht0) ?_ ?_ v
    · rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
      refine ⟨by dsimp; linarith [d.radius_pos], ?_⟩
      have hta : |t| < d.radius / 3 := abs_lt.mpr ht
      dsimp
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      change 2 * |t| < d.radius
      linarith [d.radius_pos]
    · have hr : t / (2 * t) = (1 / 2 : ℝ) := by field_simp
      rw [hr]
      constructor <;> norm_num
end OMA.SmoothFlow.LocalPicardData
namespace OMA.SmoothFlow
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
theorem exists_contDiff_local_flow_with_variation {X : E → E}
    (hX : ContDiff ℝ 1 X) (x₀ : E) :
    ∃ r : ℝ, 0 < r ∧ ∃ Φ : E × ℝ → E,
      ContDiffOn ℝ 1 Φ (ball x₀ r ×ˢ Ioo (-r) r) ∧
      (∀ x ∈ ball x₀ r, Φ (x, 0) = x) ∧
      (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s => Φ (x, s)) (X (Φ (x, t))) t) ∧
      ∀ x ∈ ball x₀ r, ∀ v : E, ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s => fderiv ℝ (fun y => Φ (y, s)) x v)
          (fderiv ℝ X (Φ (x, t)) (fderiv ℝ (fun y => Φ (y, t)) x v)) t := by
  obtain ⟨d⟩ := exists_localPicardData hX x₀
  refine ⟨d.radius / 3, div_pos d.radius_pos (by norm_num), d.endpoint, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply (d.contDiffAt_endpoint ?_).contDiffWithinAt
    rcases hz with ⟨hx, ht⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
    refine ⟨?_, ?_⟩
    · have hx' := mem_ball.mp hx
      linarith [d.radius_pos]
    · have ht' := abs_lt.mpr ht
      rw [Real.norm_eq_abs]
      linarith [d.radius_pos]
  · intro x hx
    apply d.endpoint_zero
    have hx' := mem_ball.mp hx
    linarith [d.radius_pos]
  · intro x hx t ht
    exact d.endpoint_hasDerivAt hX (mem_ball.mp hx) ht
  · intro x hx v t ht
    exact d.endpoint_first_variation hX (mem_ball.mp hx) ht v
end OMA.SmoothFlow
end
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OMA.SmoothFlow
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
  [FinDim ℝ E]
theorem exists_global_contDiff_extension
    {X : E → E} {V : Set E} (hV : IsOpen V) (hX : ContDiffOn ℝ 1 X V)
    {x₀ : E} (hx₀ : x₀ ∈ V) :
    ∃ Y : E → E, ContDiff ℝ 1 Y ∧ Y =ᶠ[𝓝 x₀] X := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx₀)
  let b : ContDiffBump x₀ :=
    { rIn := ε / 4
      rOut := ε / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hsupp : tsupport b ⊆ V := by
    intro y hy
    rw [b.tsupport_eq] at hy
    apply hball
    rw [mem_ball]
    have hy' := mem_closedBall.mp hy
    dsimp [b] at hy'
    linarith
  let Y : E → E := fun y => b y • X y
  refine ⟨Y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ V
    · exact b.contDiffAt.smul ((hX y hy).contDiffAt (hV.mem_nhds hy))
    · have hb : y ∉ tsupport b := fun h => hy (hsupp h)
      have he : Y =ᶠ[𝓝 y] (fun _ => (0 : E)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hb] with z hz
        simp only [Y, hz, Pi.zero_apply, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp only [Y, hy, Pi.one_apply, one_smul]
end OMA.SmoothFlow
end
noncomputable section
open Set
open scoped ContDiff
namespace OMA.PeriodicObstruction
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
structure LocalFlowVariationData (X : E → E) (V : Set E) (x₀ : E) where
  timeRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  initialDomain : Set E
  isOpen_initialDomain : IsOpen initialDomain
  initial_mem : x₀ ∈ initialDomain
  initialDomain_subset : initialDomain ⊆ V
  flow : E → ℝ → E
  jointly_contDiff : ContDiffOn ℝ 1 (fun z : E × ℝ => flow z.1 z.2)
    (initialDomain ×ˢ Ioo (-timeRadius) timeRadius)
  at_zero : ∀ x ∈ initialDomain, flow x 0 = x
  stays_in_chart : ∀ x ∈ initialDomain, ∀ t ∈ Ioo (-timeRadius) timeRadius,
    flow x t ∈ V
  equation : ∀ x ∈ initialDomain, ∀ t ∈ Ioo (-timeRadius) timeRadius,
    HasDerivAt (flow x) (X (flow x t)) t
  first_variation : ∀ x ∈ initialDomain, ∀ v : E,
    ∀ t ∈ Ioo (-timeRadius) timeRadius,
      HasDerivAt (fun s => fderiv ℝ (fun y => flow y s) x v)
        (fderiv ℝ X (flow x t) (fderiv ℝ (fun y => flow y t) x v)) t
def LocalFlowVariationExistenceClaim [FinDim ℝ E] : Prop :=
  ∀ (X : E → E) (V : Set E), IsOpen V → ContDiffOn ℝ ∞ X V →
    ∀ x₀ ∈ V, Nonempty (LocalFlowVariationData X V x₀)
end OMA.PeriodicObstruction
end
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OMA.SmoothFlow
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
  [FinDim ℝ E]
theorem exists_contDiff_local_flow_on_open_with_variation
    {X : E → E} {V : Set E} (hV : IsOpen V) (hX : ContDiffOn ℝ 1 X V)
    {x₀ : E} (hx₀ : x₀ ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ V ∧ ∃ Φ : E × ℝ → E,
      ContDiffOn ℝ 1 Φ (ball x₀ r ×ˢ Ioo (-r) r) ∧
      (∀ x ∈ ball x₀ r, Φ (x, 0) = x) ∧
      (∀ z ∈ ball x₀ r ×ˢ Ioo (-r) r, Φ z ∈ V) ∧
      (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s => Φ (x, s)) (X (Φ (x, t))) t) ∧
      ∀ x ∈ ball x₀ r, ∀ v : E, ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s => fderiv ℝ (fun y => Φ (y, s)) x v)
          (fderiv ℝ X (Φ (x, t)) (fderiv ℝ (fun y => Φ (y, t)) x v)) t := by
  letI : CompleteSpace E := finComplete ℝ E
  obtain ⟨Y, hY, hYX⟩ := exists_global_contDiff_extension hV hX hx₀
  obtain ⟨R, hR, Φ, hΦ, hzero, hode, hvar⟩ := exists_contDiff_local_flow_with_variation hY x₀
  have hbase : (x₀, (0 : ℝ)) ∈ ball x₀ R ×ˢ Ioo (-R) R := by
    exact ⟨mem_ball_self hR, by constructor <;> linarith⟩
  have hcont : ContAt Φ (x₀, (0 : ℝ)) :=
    ((hΦ _ hbase).contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds hbase)).continuousAt
  have htend : Tendsto Φ (𝓝 (x₀, (0 : ℝ))) (𝓝 x₀) := by
    simpa only [hzero x₀ (mem_ball_self hR)] using hcont.tendsto
  have hgood₀ : ∀ᶠ y in 𝓝 x₀, y ∈ V ∧ Y =ᶠ[𝓝 y] X := by
    filter_upwards [hV.mem_nhds hx₀, hYX.eventuallyEq_nhds] with y hy he
    exact ⟨hy, he⟩
  have hgood : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), Φ z ∈ V ∧ Y =ᶠ[𝓝 (Φ z)] X :=
    htend.eventually hgood₀
  obtain ⟨δ, hδ, hδgood⟩ := Metric.mem_nhds_iff.mp hgood
  let r := min R δ / 2
  have hr : 0 < r := div_pos (lt_min hR hδ) (by norm_num)
  have hrR : r ≤ R := by dsimp [r]; linarith [min_le_left R δ]
  have hrδ : r ≤ δ := by dsimp [r]; linarith [min_le_right R δ]
  have hsub : ball x₀ r ×ˢ Ioo (-r) r ⊆ ball x₀ R ×ˢ Ioo (-R) R := by
    intro z hz
    exact ⟨ball_subset_ball hrR hz.1, by
      rcases hz.2 with ⟨ha, hb⟩
      constructor <;> linarith⟩
  have hsubδ : ball x₀ r ×ˢ Ioo (-r) r ⊆ ball (x₀, (0 : ℝ)) δ := by
    intro z hz
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
    refine ⟨(mem_ball.mp hz.1).trans_le hrδ, ?_⟩
    simpa only [Real.norm_eq_abs] using (abs_lt.mpr hz.2).trans_le hrδ
  have hxV : ball x₀ r ⊆ V := by
    intro x hx
    have hz : (x, (0 : ℝ)) ∈ ball x₀ r ×ˢ Ioo (-r) r :=
      ⟨hx, by constructor <;> linarith⟩
    have h := (hδgood (hsubδ hz)).1
    simpa only [hzero x (ball_subset_ball hrR hx)] using h
  refine ⟨r, hr, hxV, Φ, hΦ.mono hsub, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hzero x (ball_subset_ball hrR hx)
  · intro z hz
    exact (hδgood (hsubδ hz)).1
  · intro x hx t ht
    have hz := hsub (show (x, t) ∈ ball x₀ r ×ˢ Ioo (-r) r from ⟨hx, ht⟩)
    have hd := hode x hz.1 t hz.2
    rwa [(hδgood (hsubδ (show (x, t) ∈ ball x₀ r ×ˢ Ioo (-r) r from ⟨hx, ht⟩))).2.self_of_nhds] at hd
  · intro x hx v t ht
    have hz := hsub (show (x, t) ∈ ball x₀ r ×ˢ Ioo (-r) r from ⟨hx, ht⟩)
    have hd := hvar x hz.1 v t hz.2
    have he := (hδgood (hsubδ (show (x, t) ∈ ball x₀ r ×ˢ Ioo (-r) r from ⟨hx, ht⟩))).2
    rwa [he.fderiv_eq] at hd
theorem localFlowVariationExistenceClaim_proved :
    OMA.PeriodicObstruction.LocalFlowVariationExistenceClaim (E := E) := by
  intro X V hV hX x₀ hx₀
  obtain ⟨r, hr, hsub, Φ, hΦ, hzero, hstay, hode, hvar⟩ :=
    exists_contDiff_local_flow_on_open_with_variation hV
      (hX.of_le (by simp)) hx₀
  exact ⟨{
    timeRadius := r
    timeRadius_pos := hr
    initialDomain := ball x₀ r
    isOpen_initialDomain := isOpen_ball
    initial_mem := mem_ball_self hr
    initialDomain_subset := hsub
    flow := fun x t => Φ (x, t)
    jointly_contDiff := hΦ
    at_zero := hzero
    stays_in_chart := fun x hx t ht => hstay (x, t) ⟨hx, ht⟩
    equation := hode
    first_variation := hvar
  }⟩
end OMA.SmoothFlow
end
end
section
noncomputable section
open ContinuousLinearMap
open scoped RealInnerProductSpace
open Set
open scoped RealInnerProductSpace
open Set
open scoped RealInnerProductSpace
open Set
open scoped RealInnerProductSpace
end
end
section
noncomputable section
open Bundle Bornology Metric
open scoped Manifold ContDiff Bundle RealInnerProductSpace
open Bundle Bornology Metric ContinuousLinearMap Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
open Bundle Metric ContinuousLinearMap
open scoped Manifold ContDiff Bundle RealInnerProductSpace
end
end
end
section
noncomputable section
namespace OMA.HamiltonianCritical
open scoped ContDiff InnerProductSpace
variable {V : Type*} [NormedAdd V] [InnerProductSpace ℝ V]
theorem rayleigh_vertical_identity
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    {u : V} (hu : u ≠ 0) (w : V)
    (hzero : HasDerivAt (fun t : ℝ =>
      B (u + t • w) (u + t • w) / inner ℝ (u + t • w) (u + t • w)) 0 0) :
    B u w = (B u u / inner ℝ u u) * inner ℝ u w := by
  have hnum : HasDerivAt (fun t : ℝ => B (u + t • w) (u + t • w))
      (2 * B u w) 0 := by
    have hpoly := (((hasDerivAt_const (0 : ℝ) (B u u)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (B w u))).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (B u w))).add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const (B w w))
    convert! hpoly using 1
    · ext t
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, Pi.add_apply, Pi.mul_apply, id_eq]
      ring
    · rw [hB w u]
      simp only [id_eq]
      ring
  have hden : HasDerivAt (fun t : ℝ => inner ℝ (u + t • w) (u + t • w))
      (2 * inner ℝ u w) 0 := by
    have hpoly := (((hasDerivAt_const (0 : ℝ) (inner ℝ u u)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ w u))).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ u w))).add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const (inner ℝ w w))
    convert! hpoly using 1
    · ext t
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, Pi.add_apply, Pi.mul_apply, id_eq]
      ring
    · rw [real_inner_comm w u]
      simp only [id_eq]
      ring
  have hD : inner ℝ u u ≠ 0 := inner_self_ne_zero.mpr hu
  have hquot := hnum.div hden (by simpa using hD)
  have heq := hquot.unique hzero
  simp only [zero_smul, add_zero] at heq
  have hn := (div_eq_iff (pow_ne_zero 2 hD)).mp heq
  have hmul : B u w * inner ℝ u u = B u u * inner ℝ u w := by
    nlinarith only [hn]
  calc
    B u w = (B u w * inner ℝ u u) / inner ℝ u u :=
      (mul_div_cancel_right₀ _ hD).symm
    _ = (B u u * inner ℝ u w) / inner ℝ u u := by rw [hmul]
    _ = (B u u / inner ℝ u u) * inner ℝ u w := by ring
theorem exists_scalar_diagonal_of_vertical_identity [Nontrivial V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    (hcrit : ∀ u : V, u ≠ 0 → ∀ w : V,
      B u w = (B u u / inner ℝ u u) * inner ℝ u w) :
    ∃ c : ℝ, ∀ u : V, B u u = c * inner ℝ u u := by
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  let c := B e e / inner ℝ e e
  have hEe (w : V) : B e w = c * inner ℝ e w := hcrit e he w
  refine ⟨c, fun u => ?_⟩
  by_cases hu : u = 0
  · subst u
    simp
  by_cases hue : inner ℝ u e = 0
  · have heu : inner ℝ e u = 0 := by rwa [real_inner_comm]
    have hsum : u + e ≠ 0 := by
      intro h
      have hi := congrArg (fun v : V => inner ℝ v e) h
      simp only [inner_add_left, hue, zero_add, inner_zero_left] at hi
      exact (inner_self_ne_zero.mpr he) hi
    have hv := hcrit (u + e) hsum e
    have hUe : B u e = 0 := by rw [hB u e, hEe u, heu, mul_zero]
    have hpair : B (u + e) e = c * inner ℝ e e := by
      rw [map_add, LinearMap.add_apply, hUe, hEe e, zero_add]
    have hinner : inner ℝ (u + e) e = inner ℝ e e := by
      rw [inner_add_left, hue, zero_add]
    rw [hpair, hinner] at hv
    have hc : B (u + e) (u + e) / inner ℝ (u + e) (u + e) = c :=
      (mul_right_cancel₀ (inner_self_ne_zero.mpr he)) hv.symm
    have hw := hcrit (u + e) hsum u
    rw [hc] at hw
    simpa only [map_add, LinearMap.add_apply, inner_add_left, hEe u, heu,
      mul_zero, add_zero] using hw
  · have hv := hcrit u hu e
    rw [hB u e, hEe u, real_inner_comm u e] at hv
    have hc : B u u / inner ℝ u u = c := (mul_right_cancel₀ hue) hv.symm
    exact (div_eq_iff (inner_self_ne_zero.mpr hu)).mp hc
end OMA.HamiltonianCritical
end
end
section
noncomputable section
namespace OMA.HamiltonianCritical
open Bundle FiberBundle Set Filter Topology
open OMA.S_mo_473763 OMA.CotangentChartAudit
open scoped Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
def HasZeroHamiltonianDifferential : Prop :=
  ∀ (a : Cotangent I M) (w : Phase E), w ∈ puncturedChartDomain I a →
    fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w = 0
theorem rayleigh_line_hasDerivAt_zero
    (hzero : HasZeroHamiltonianDifferential I (M := M))
    (q : M) (u w : Tan I q) (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ =>
      ricci I q (u + t • w) (u + t • w) /
        inner ℝ (u + t • w) (u + t • w)) 0 0 := by
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  letI : CompleteSpace (Tan I q) := finComplete ℝ (Tan I q)
  let D := InnerProductSpace.toDual ℝ (Tan I q)
  let a : Cotangent I M := ⟨q, D u⟩
  let b : Cotangent I M := ⟨q, D w⟩
  let c := extChartAt (cotangentModel I) a
  let β : ℝ → Cotangent I M := fun t => ⟨q, D (u + t • w)⟩
  let η : ℝ → Phase E := fun t => c a + t • (0, (c b).2)
  have ha : a.2 ≠ 0 := by
    change D u ≠ 0
    intro h
    apply hu
    apply D.injective
    simpa only [map_zero] using h
  have has : a ∈ c.source := mem_extChartAt_source a
  have hw : c a ∈ puncturedChartDomain I a :=
    ⟨c.map_source has, mt (cotangent_extChartAt_snd_eq_zero_iff I a a has).mp ha⟩
  have hβsource (t : ℝ) : β t ∈ c.source := by
    rw [cotangent_extChartAt_source]
    exact mem_chart_source H q
  have hchartline (t : ℝ) : c (β t) = η t := by
    apply Prod.ext
    · change (extChartAt (cotangentModel I) a (β t)).1 =
        (extChartAt (cotangentModel I) a a).1 + t • (0 : E)
      rw [cotangent_extChartAt_fst, cotangent_extChartAt_fst]
      simp only [β, a, smul_zero, add_zero]
    · change (extChartAt (cotangentModel I) a (β t)).2 =
        (extChartAt (cotangentModel I) a a).2 + t •
          (extChartAt (cotangentModel I) a b).2
      rw [cotangent_extChartAt_snd, cotangent_extChartAt_snd, cotangent_extChartAt_snd]
      dsimp only [β, a, b]
      simp only [map_add, map_smul, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp]
  have hFd : HasFDeriv (hamiltonian I ∘ c.symm) (0 : Phase E →L[ℝ] ℝ) (c a) := by
    rw [← hzero a (c a) hw]
    exact ((contDiffAt_chartHamiltonian I a hw.1 hw.2).differentiableAt (by simp)).hasFDerivAt
  have hη : HasDerivAt η (0, (c b).2) 0 := by
    simpa only [η, zero_add, one_smul, Pi.add_apply, id_eq] using!
      (hasDerivAt_const (0 : ℝ) (c a)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (0, (c b).2))
  have hline : HasDerivAt (fun t => hamiltonian I (c.symm (η t))) 0 0 := by
    have h := hFd.comp_hasDerivAt_of_eq 0 hη (by simp [η])
    simpa only [compApply, ContinuousLinearMap.zero_apply] using! h
  have heq : (fun t => hamiltonian I (c.symm (η t))) =
      (fun t : ℝ => ricci I q (u + t • w) (u + t • w) /
        inner ℝ (u + t • w) (u + t • w)) := by
    funext t
    rw [← hchartline t, c.left_inv (hβsource t)]
    simp only [hamiltonian, β, D, LinearIsometryEquiv.symm_apply_apply]
  rwa [heq] at hline
theorem ricci_vertical_identity
    (hzero : HasZeroHamiltonianDifferential I (M := M))
    (q : M) (u w : Tan I q) (hu : u ≠ 0) :
    ricci I q u w = (ricci I q u u / inner ℝ u u) * inner ℝ u w := by
  exact rayleigh_vertical_identity (OMA.RicciRegularity.ricciBilin I q)
    (fun u v => ricci_symm I q u v) hu w
    (rayleigh_line_hasDerivAt_zero I hzero q u w hu)
theorem exists_ricci_factor_at [Nontrivial E]
    (hzero : HasZeroHamiltonianDifferential I (M := M)) (q : M) :
    ∃ c : ℝ, ∀ u v : Tan I q, ricci I q u v = c * inner ℝ u v := by
  letI : Nontrivial (Tan I q) := inferInstanceAs (Nontrivial E)
  obtain ⟨c, hc⟩ := exists_scalar_diagonal_of_vertical_identity
    (OMA.RicciRegularity.ricciBilin I q) (fun u v => ricci_symm I q u v)
    (fun u hu w => ricci_vertical_identity I hzero q u w hu)
  exact ⟨c, fun u v => ricci_eq_of_diagonal I hc u v⟩
end OMA.HamiltonianCritical
end
end
section
noncomputable section
namespace OMA.HamiltonianCritical
open Bundle FiberBundle Set Filter Topology
open OMA.S_mo_473763 OMA.CotangentChartAudit
open scoped Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem exists_open_hamiltonian_const_neighborhood
    (hzero : HasZeroHamiltonianDifferential I (M := M))
    (a : Cotangent I M) (ha : a.2 ≠ 0) :
    ∃ U : Set (Cotangent I M), IsOpen U ∧ a ∈ U ∧
      (∀ z ∈ U, z.2 ≠ 0) ∧ (∀ z ∈ U, hamiltonian I z = hamiltonian I a) := by
  let c := extChartAt (cotangentModel I) a
  let ξ : Phase E := c a
  let F : Phase E → ℝ := hamiltonian I ∘ c.symm
  have has : a ∈ c.source := mem_extChartAt_source a
  have hξ : ξ ∈ puncturedChartDomain I a :=
    ⟨c.map_source has, mt (cotangent_extChartAt_snd_eq_zero_iff I a a has).mp ha⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_puncturedChartDomain I a) ξ hξ
  have hdiff : DifferentiableOn ℝ F (Metric.ball ξ r) := by
    intro w hw
    exact ((contDiffAt_chartHamiltonian I a (hball hw).1 (hball hw).2).differentiableAt
      (by simp)).differentiableWithinAt
  have hder : EqOn (fderiv ℝ F) 0 (Metric.ball ξ r) :=
    fun w hw => hzero a w (hball hw)
  have hconst (w : Phase E) (hw : w ∈ Metric.ball ξ r) : F w = F ξ :=
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball ξ r).isPreconnected
      hdiff hder hw (Metric.mem_ball_self hr)
  let U := c.source ∩ c ⁻¹' Metric.ball ξ r
  have hU : IsOpen U :=
    isOpen_extChartAt_preimage' (I := cotangentModel I) a Metric.isOpen_ball
  refine ⟨U, hU, ⟨has, Metric.mem_ball_self hr⟩, ?_, ?_⟩
  · intro z hz
    exact mt (cotangent_extChartAt_snd_eq_zero_iff I a z hz.1).mpr (hball hz.2).2
  · intro z hz
    have h := hconst (c z) hz.2
    simpa only [F, ξ, compApply, c.left_inv hz.1, c.left_inv has] using h
theorem hamiltonian_eq_factor (factor : M → ℝ)
    (hfactor : ∀ q : M, ∀ u v : Tan I q, ricci I q u v = factor q * inner ℝ u v)
    (z : Cotangent I M) (hz : z.2 ≠ 0) : hamiltonian I z = factor z.1 := by
  change ricci I z.1 (OMA.RicciRegularity.metricDual I z) (OMA.RicciRegularity.metricDual I z) /
    inner ℝ (OMA.RicciRegularity.metricDual I z) (OMA.RicciRegularity.metricDual I z) = factor z.1
  rw [hfactor]
  exact mul_div_cancel_right₀ _
    (inner_self_ne_zero.mpr ((OMA.RicciRegularity.metricDual_ne_zero_iff I z).mpr hz))
theorem isLocallyConstant_factor [Nontrivial E]
    (hzero : HasZeroHamiltonianDifferential I (M := M))
    (factor : M → ℝ)
    (hfactor : ∀ q : M, ∀ u v : Tan I q, ricci I q u v = factor q * inner ℝ u v) :
    IsLocallyConstant factor := by
  classical
  apply (IsLocallyConstant.iff_exists_open factor).mpr
  intro q
  letI : Nontrivial (Tan I q) := inferInstanceAs (Nontrivial E)
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  letI : CompleteSpace (Tan I q) := finComplete ℝ (Tan I q)
  obtain ⟨u, hu⟩ := exists_ne (0 : Tan I q)
  let D := InnerProductSpace.toDual ℝ (Tan I q)
  let a : Cotangent I M := ⟨q, D u⟩
  have ha : a.2 ≠ 0 := by
    change D u ≠ 0
    intro h
    apply hu
    apply D.injective
    simpa only [map_zero] using h
  obtain ⟨U, hU, haU, hUnz, hUc⟩ := exists_open_hamiltonian_const_neighborhood I hzero a ha
  have hπ : IsOpenMap (fun z : Cotangent I M => z.1) :=
    FiberBundle.isOpenMap_proj (E →L[ℝ] ℝ)
      (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
  refine ⟨(fun z : Cotangent I M => z.1) '' U, hπ U hU, ⟨a, haU, rfl⟩, ?_⟩
  rintro q' ⟨z, hz, rfl⟩
  exact (hamiltonian_eq_factor I factor hfactor z (hUnz z hz)).symm.trans
    ((hUc z hz).trans (hamiltonian_eq_factor I factor hfactor a ha))
theorem exists_hamiltonian_const_of_zero_differential [ConnectedSpace M]
    (hzero : HasZeroHamiltonianDifferential I (M := M)) :
    ∃ c : ℝ, ∀ z : Cotangent I M, z.2 ≠ 0 → hamiltonian I z = c := by
  classical
  rcases subsingleton_or_nontrivial E with hE | hE
  · letI := hE
    refine ⟨0, fun z hz => ?_⟩
    letI : Subsingleton (Tan I z.1) := inferInstanceAs (Subsingleton E)
    have hp : z.2 = 0 := by
      apply clExt
      intro v
      have hv : v = 0 := Subsingleton.elim _ _
      simp only [hv, map_zero, ContinuousLinearMap.zero_apply]
    exact (hz hp).elim
  · letI := hE
    choose factor hfactor using (fun q : M => exists_ricci_factor_at I hzero q)
    obtain ⟨c, hc⟩ := (isLocallyConstant_factor I hzero factor hfactor).exists_eq_const
    refine ⟨c, fun z hz => ?_⟩
    rw [hamiltonian_eq_factor I factor hfactor z hz, hc]
    rfl
theorem admitsEinsteinMetric_of_zero_hamiltonian_differential [ConnectedSpace M]
    (hzero : HasZeroHamiltonianDifferential I (M := M)) :
    admitsEinsteinMetric I (M := M) := by
  obtain ⟨c, hc⟩ := exists_hamiltonian_const_of_zero_differential I hzero
  exact admitsEinsteinMetric_of_hamiltonian_const I c hc
theorem exists_nonzero_chart_differential_of_not_admits [ConnectedSpace M]
    (hno : ¬ admitsEinsteinMetric I (M := M)) :
    ∃ (a : Cotangent I M) (w : Phase E), w ∈ puncturedChartDomain I a ∧
      fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w ≠ 0 := by
  classical
  by_contra h
  apply hno
  apply admitsEinsteinMetric_of_zero_hamiltonian_differential I
  intro a w hw
  by_contra hder
  exact h ⟨a, w, hw, hder⟩
end OMA.HamiltonianCritical
end
end
section
noncomputable section
namespace OMA.HamiltonianCritical
open Bundle FiberBundle Set Filter Topology
open OMA.S_mo_473763 OMA.CotangentChartAudit
open scoped Bundle ContDiff Manifold
theorem exists_transverse_affine_interval
    {V : Type*} [NormedAdd V] [NSpace ℝ V]
    {F : V → ℝ} {U : Set V} {w : V}
    (hU : IsOpen U) (hw : w ∈ U)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F x) (hcrit : fderiv ℝ F w ≠ 0) :
    ∃ (v : V) (ε : ℝ), 0 < ε ∧ v ≠ 0 ∧
      ∀ s ∈ Ioo (-ε) ε,
        w + s • v ∈ U ∧
        HasDerivAt (fun t : ℝ => F (w + t • v))
          (fderiv ℝ F (w + s • v) v) s ∧
        fderiv ℝ F (w + s • v) v ≠ 0 := by
  classical
  have hex : ∃ v : V, fderiv ℝ F w v ≠ 0 := by
    by_contra h
    apply hcrit
    ext v
    by_contra hv
    exact h ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hex
  have hv0 : v ≠ 0 := by
    intro h
    exact hv (by simp only [h, map_zero])
  let η : ℝ → V := fun s => w + s • v
  have hη : ContDiff ℝ ∞ η :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hη0 : η 0 = w := by simp [η]
  have hstay : ∀ᶠ s in 𝓝 (0 : ℝ), η s ∈ U := by
    apply (hη.continuous.continuousAt (x := 0)).preimage_mem_nhds
    rw [hη0]
    exact hU.mem_nhds hw
  have hDF : ContAt (fderiv ℝ F) w :=
    ((hF w hw).fderiv_right (m := 0) (by simp)).continuousAt
  have hD : ContAt (fun s : ℝ => fderiv ℝ F (η s) v) 0 := by
    exact (hDF.comp_of_eq hη.continuous.continuousAt hη0).clm_apply continuousAt_const
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ F (η s) v ≠ 0 :=
    hD.eventually_ne (by simpa only [hη0] using hv)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hstay.and hne)
  refine ⟨v, ε, hε, hv0, ?_⟩
  intro s hs
  have hsball : s ∈ Metric.ball 0 ε := by rwa [Real.ball_zero_eq_Ioo]
  obtain ⟨hsU, hsne⟩ := hball hsball
  refine ⟨hsU, ?_, hsne⟩
  have hηd : HasDerivAt η v s := by
    simpa only [η, zero_add, one_smul, Pi.add_apply, id_eq] using!
      (hasDerivAt_const s w).add ((hasDerivAt_id s).smul_const v)
  exact ((hF (η s) hsU).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hηd
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
def chartAffineArc (a : Cotangent I M) (w v : Phase E) (s : ℝ) : Cotangent I M :=
  (extChartAt (cotangentModel I) a).symm (w + s • v)
@[simp] theorem chartAffineArc_zero (a : Cotangent I M) (w v : Phase E) :
    chartAffineArc I a w v 0 = (extChartAt (cotangentModel I) a).symm w := by
  simp only [chartAffineArc, zero_smul, add_zero]
theorem exists_transverse_chart_arc (a : Cotangent I M) (w : Phase E)
    (hw : w ∈ puncturedChartDomain I a)
    (hcrit : fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w ≠ 0) :
    ∃ (v : Phase E) (ε : ℝ), 0 < ε ∧ v ≠ 0 ∧
      (∀ s ∈ Ioo (-ε) ε, w + s • v ∈ puncturedChartDomain I a) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (cotangentModel I) ∞ (chartAffineArc I a w v)
        (Ioo (-ε) ε) ∧
      (∀ s ∈ Ioo (-ε) ε, (chartAffineArc I a w v s).2 ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε,
        HasDerivAt (hamiltonian I ∘ chartAffineArc I a w v)
          (fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm)
            (w + s • v) v) s ∧
        deriv (hamiltonian I ∘ chartAffineArc I a w v) s ≠ 0) := by
  obtain ⟨v, ε, hε, hv, hline⟩ := exists_transverse_affine_interval
    (isOpen_puncturedChartDomain I a) hw
    (fun x hx => contDiffAt_chartHamiltonian I a hx.1 hx.2) hcrit
  have hdomain (s : ℝ) (hs : s ∈ Ioo (-ε) ε) := (hline s hs).1
  refine ⟨v, ε, hε, hv, hdomain, ?_, ?_, ?_⟩
  · have hη : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Phase E) ∞
        (fun s : ℝ => w + s • v) :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
    exact (contMDiffOn_extChartAt_symm (I := cotangentModel I) (n := ∞) a).comp
      hη.contMDiffOn (fun s hs => (hdomain s hs).1)
  · intro s hs
    exact (cotangent_extChartAt_symm_ne_zero_iff I a (w + s • v)
      (hdomain s hs).1).mpr (hdomain s hs).2
  · intro s hs
    have hd := (hline s hs).2.1
    refine ⟨hd, ?_⟩
    change deriv (fun t : ℝ =>
      (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) (w + t • v)) s ≠ 0
    rw [hd.deriv]
    exact (hline s hs).2.2
theorem original_field_ne_zero_of_chart_differential
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M) (w : Phase E) (hw : w ∈ puncturedChartDomain I a)
    (hcrit : fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w ≠ 0) :
    X ((extChartAt (cotangentModel I) a).symm w) ≠ 0 := by
  intro hzero
  apply hcrit
  have hz := (cotangent_extChartAt_symm_ne_zero_iff I a w hw.1).mpr hw.2
  have hd := hX a ((extChartAt (cotangentModel I) a).symm w) hz
    ((extChartAt (cotangentModel I) a).map_target hw.1)
  let L : Tan (cotangentModel I) ((extChartAt (cotangentModel I) a).symm w)
      →L[ℝ] Phase E :=
    mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) (extChartAt (cotangentModel I) a)
      ((extChartAt (cotangentModel I) a).symm w)
  have hL : L (X ((extChartAt (cotangentModel I) a).symm w)) = 0 := by
    rw [hzero]
    exact map_zero L
  change HasFDeriv (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm)
    (omega (L (X ((extChartAt (cotangentModel I) a).symm w))))
    (extChartAt (cotangentModel I) a ((extChartAt (cotangentModel I) a).symm w)) at hd
  rw [hL, OMA.CoordinateEuler.omega_zero,
    (extChartAt (cotangentModel I) a).right_inv hw.1] at hd
  exact hd.fderiv
theorem exists_original_transverse_arc_of_not_admits [ConnectedSpace M]
    (hno : ¬ admitsEinsteinMetric I (M := M))
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hX : obeysHamiltonianEquation I X) :
    ∃ (σ : ℝ → Cotangent I M) (ε : ℝ), 0 < ε ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (cotangentModel I) ∞ σ (Ioo (-ε) ε) ∧
      ∀ s ∈ Ioo (-ε) ε, (σ s).2 ≠ 0 ∧ X (σ s) ≠ 0 ∧
        DiffAt ℝ (hamiltonian I ∘ σ) s ∧
        deriv (hamiltonian I ∘ σ) s ≠ 0 := by
  obtain ⟨a, w, hw, hcrit⟩ := exists_nonzero_chart_differential_of_not_admits I hno
  obtain ⟨v, ε, hε, _, hdomain, hsmooth, hnonzero, henergy⟩ :=
    exists_transverse_chart_arc I a w hw hcrit
  refine ⟨chartAffineArc I a w v, ε, hε, hsmooth, ?_⟩
  intro s hs
  obtain ⟨hd, hdne⟩ := henergy s hs
  refine ⟨hnonzero s hs, ?_, hd.differentiableAt, hdne⟩
  apply original_field_ne_zero_of_chart_differential I hX a (w + s • v) (hdomain s hs)
  intro hzero
  apply hdne
  rw [hd.deriv, hzero]
  rfl
end OMA.HamiltonianCritical
end
end
section
noncomputable section
open Set Filter
open scoped Manifold Topology
namespace OMA.FlowContinuation
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] {I : CornerModel ℝ E H}
  [TopSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [I.Boundaryless] [Hausdorff M]
theorem integralCurve_eqOn_of_preconnected
    {X : (x : M) → Tan I x} {γ η : ℝ → M}
    {S : Set ℝ} (hS : IsPreconnected S)
    (hreg : ∀ t ∈ S, ContMDiffAt I I.tangent 1
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) (γ t))
    (hγ : ∀ t ∈ S, IsMIntegralCurveAt γ X t)
    (hη : ∀ t ∈ S, IsMIntegralCurveAt η X t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ S) (heq : γ t₀ = η t₀) :
    EqOn γ η S := by
  letI : PreconnectedSpace S := Subtype.preconnectedSpace hS
  let A : Set S := {t | γ t = η t}
  have hγc : Continuous (fun t : S => γ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hγ t t.property).continuousAt.comp continuousAt_subtype_val
  have hηc : Continuous (fun t : S => η t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hη t t.property).continuousAt.comp continuousAt_subtype_val
  have hAc : IsClosed A := isClosed_eq hγc hηc
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hloc : γ =ᶠ[𝓝 (t : ℝ)] η :=
      isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
        (hreg t t.property) (hγ t t.property) (hη t t.property) ht
    exact continuousAt_subtype_val.eventually hloc
  have hAu : A = univ := (show IsClopen A from ⟨hAc, hAo⟩).eq_univ
    ⟨⟨t₀, ht₀⟩, heq⟩
  intro t ht
  have hm : (⟨t, ht⟩ : S) ∈ A := hAu.symm ▸ mem_univ _
  exact hm
theorem integralCurve_eqOn_Icc
    {X : (x : M) → Tan I x} {γ η : ℝ → M} {a b : ℝ}
    (hab : a ≤ b)
    (hreg : ∀ t ∈ Icc a b, ContMDiffAt I I.tangent 1
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) (γ t))
    (hγ : ∀ t ∈ Icc a b, IsMIntegralCurveAt γ X t)
    (hη : ∀ t ∈ Icc a b, IsMIntegralCurveAt η X t)
    (heq : γ a = η a) : EqOn γ η (Icc a b) :=
  integralCurve_eqOn_of_preconnected isPreconnected_Icc hreg hγ hη
    (left_mem_Icc.mpr hab) heq
end OMA.FlowContinuation
end
end
section
noncomputable section
open Set Filter Function
open scoped Manifold Topology ContDiff Bundle
namespace OMA.FlowContinuation
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
def chartVectorField (a : M) (X : (x : M) → Tan I x) (y : E) : E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I a) ((extChartAt I a).symm y)
    (X ((extChartAt I a).symm y))
theorem inverse_chart_pushforward (a : M) (X : (x : M) → Tan I x)
    {y : E} (hy : y ∈ (extChartAt I a).target) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm y (chartVectorField (E := E) I a X y) =
      X ((extChartAt I a).symm y) := by
  have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) (x := a) hy
  rw [I.range_eq_univ, mfderivWithin_univ] at hi
  exact congrArg (fun L => L (X ((extChartAt I a).symm y))) hi
theorem hasMFDerivAt_inverse_chart_curve
    (a : M) (X : (x : M) → Tan I x) {u : ℝ → E} {t : ℝ}
    (hy : u t ∈ (extChartAt I a).target)
    (hu : HasDerivAt u (chartVectorField (E := E) I a X (u t)) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => (extChartAt I a).symm (u s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X ((extChartAt I a).symm (u t)))) := by
  have hc : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I a).symm (u t) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := 1) a).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have huM : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (chartVectorField (E := E) I a X (u t))) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hu.hasFDerivAt
  have hd := (hc.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp t huM
  apply hd.congr_mfderiv
  apply clExt
  intro r
  change ℝ at r
  change mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm (u t)
      (r • chartVectorField (E := E) I a X (u t)) =
    r • X ((extChartAt I a).symm (u t))
  exact ((mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm (u t)).map_smul r
    (chartVectorField (E := E) I a X (u t))).trans
      (congrArg (fun v : Tan I ((extChartAt I a).symm (u t)) => r • v)
        (inverse_chart_pushforward I a X hy))
theorem inverse_chart_isMIntegralCurveAt
    (a : M) (X : (x : M) → Tan I x) {u : ℝ → E} {t : ℝ}
    (hstay : ∀ᶠ s in 𝓝 t, u s ∈ (extChartAt I a).target)
    (hu : ∀ᶠ s in 𝓝 t, HasDerivAt u (chartVectorField (E := E) I a X (u s)) s) :
    IsMIntegralCurveAt (I := I) (fun s => (extChartAt I a).symm (u s)) X t := by
  filter_upwards [hstay, hu] with s hs hds
  exact hasMFDerivAt_inverse_chart_curve I a X hs hds
structure LocalManifoldFlowData (V : Set M) (X : (x : M) → Tan I x)
    (p : M) where
  domain : Set M
  isOpen_domain : IsOpen domain
  initial_mem : p ∈ domain
  domain_subset : domain ⊆ V
  radius : ℝ
  radius_pos : 0 < radius
  flow : M → ℝ → M
  smooth : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I 1
    (fun z : M × ℝ => flow z.1 z.2) (domain ×ˢ Ioo (-radius) radius)
  initial : ∀ x ∈ domain, flow x 0 = x
  stays : ∀ x ∈ domain, ∀ t ∈ Ioo (-radius) radius, flow x t ∈ V
  equation : ∀ x ∈ domain, ∀ t ∈ Ioo (-radius) radius,
    IsMIntegralCurveAt (I := I) (flow x) X t
end OMA.FlowContinuation
end
end
section
noncomputable section
open Set Filter Function Metric
open scoped Manifold Topology ContDiff Bundle
namespace OMA.FlowContinuation
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
def localManifoldFlowData_of_coordinateFlow
    (V : Set M) (X : (x : M) → Tan I x) (p : M)
    (W : Set E) (hWt : W ⊆ (extChartAt I p).target)
    (hWV : MapsTo (extChartAt I p).symm W V)
    (d : OMA.PeriodicObstruction.LocalFlowVariationData
      (chartVectorField (E := E) I p X) W (extChartAt I p p)) :
    LocalManifoldFlowData I V X p := by
  let c := extChartAt I p
  let U : Set M := c.source ∩ c ⁻¹' d.initialDomain
  let Ψ : M → ℝ → M := fun x t => c.symm (d.flow (c x) t)
  have hcc : ContinuousOn c c.source := by
    simpa only [c, extChartAt_source] using
      (contMDiffOn_extChartAt (I := I) (n := 1) (x := p)).continuousOn
  have hU : IsOpen U :=
    hcc.isOpen_inter_preimage (isOpen_extChartAt_source p) d.isOpen_initialDomain
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, d.initial_mem⟩
  have hUV : U ⊆ V := by
    intro x hx
    have h := hWV (d.initialDomain_subset hx.2)
    change c.symm (c x) ∈ V at h
    simpa only [c.left_inv hx.1] using h
  have hs : ∀ x ∈ U, ∀ t ∈ Ioo (-d.timeRadius) d.timeRadius, d.flow (c x) t ∈ W := by
    intro x hx t ht
    exact d.stays_in_chart (c x) hx.2 t ht
  have hΨ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I 1
      (fun z : M × ℝ => Ψ z.1 z.2) (U ×ˢ Ioo (-d.timeRadius) d.timeRadius) := by
    intro z hz
    have hzsrc : z.1 ∈ (extChartAt I p).source := hz.1.1
    have hc : ContMDiffAt I 𝓘(ℝ, E) 1 c z.1 :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hzsrc)
    have hpair : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) 1
        (fun z : M × ℝ => (c z.1, z.2)) z :=
      (hc.comp z contMDiffAt_fst).prodMk_space contMDiffAt_snd
    have hinput : (c z.1, z.2) ∈ d.initialDomain ×ˢ Ioo (-d.timeRadius) d.timeRadius :=
      ⟨hz.1.2, hz.2⟩
    have hP : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) 1
        (fun y : E × ℝ => d.flow y.1 y.2) (c z.1, z.2) :=
      ((d.jointly_contDiff _ hinput).contDiffAt
        ((d.isOpen_initialDomain.prod isOpen_Ioo).mem_nhds hinput)).contMDiffAt
    have hci : ContMDiffAt 𝓘(ℝ, E) I 1 c.symm (d.flow (c z.1) z.2) :=
      (contMDiffOn_extChartAt_symm (I := I) (n := 1) p).contMDiffAt
        (extChartAt_target_mem_nhds' (hWt (hs z.1 hz.1 z.2 hz.2)))
    have hciP : ContMDiffAt 𝓘(ℝ, E × ℝ) I 1
        (fun w : E × ℝ => c.symm (d.flow w.1 w.2)) (c z.1, z.2) :=
      hci.comp (c z.1, z.2) hP
    exact (hciP.comp z hpair).contMDiffWithinAt
  refine {
    domain := U
    isOpen_domain := hU
    initial_mem := hpU
    domain_subset := hUV
    radius := d.timeRadius
    radius_pos := d.timeRadius_pos
    flow := Ψ
    smooth := hΨ
    initial := ?_
    stays := ?_
    equation := ?_
  }
  · intro x hx
    dsimp [Ψ]
    rw [d.at_zero (c x) hx.2]
    exact c.left_inv hx.1
  · intro x hx t ht
    exact hWV (hs x hx t ht)
  · intro x hx t ht
    apply inverse_chart_isMIntegralCurveAt I p X
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
      exact hWt (hs x hx s hs')
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
      exact d.equation (c x) hx.2 s hs'
end OMA.FlowContinuation
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace OMA.PeriodicObstruction
open OMA.S_mo_473763
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
  {X : Phase E → Phase E} {H : Phase E → ℝ} {V : Set (Phase E)} {x₀ : Phase E}
theorem localFlow_energy
    (d : LocalFlowVariationData X V x₀) (hV : IsOpen V)
    (hH : ContDiffOn ℝ 1 H V)
    (hHam : ∀ y ∈ V, fderiv ℝ H y = omega (X y))
    {x : Phase E} (hx : x ∈ d.initialDomain)
    {t : ℝ} (ht : t ∈ Ioo (-d.timeRadius) d.timeRadius) :
    H (d.flow x t) = H x := by
  have h0 : (0 : ℝ) ∈ Ioo (-d.timeRadius) d.timeRadius :=
    ⟨neg_neg_of_pos d.timeRadius_pos, d.timeRadius_pos⟩
  have he := energy_constant_on isOpen_Ioo isPreconnected_Ioo
    (fun s hs => d.equation x hx s hs)
    (fun s hs => ((hH _ (d.stays_in_chart x hx s hs)).contDiffAt
      (hV.mem_nhds (d.stays_in_chart x hx s hs))).differentiableAt one_ne_zero)
    (fun s hs => hHam _ (d.stays_in_chart x hx s hs)) ht h0
  simpa only [d.at_zero x hx] using he
theorem localFlow_differentiable_initial
    (d : LocalFlowVariationData X V x₀) {x : Phase E}
    (hx : x ∈ d.initialDomain) {t : ℝ}
    (ht : t ∈ Ioo (-d.timeRadius) d.timeRadius) :
    DiffAt ℝ (fun y => d.flow y t) x := by
  have h := (d.jointly_contDiff (x, t) ⟨hx, ht⟩).contDiffAt
    ((d.isOpen_initialDomain.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩)
  exact (h.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
theorem localFlow_differential_initial_zero
    (d : LocalFlowVariationData X V x₀) {x : Phase E}
    (hx : x ∈ d.initialDomain) :
    fderiv ℝ (fun y => d.flow y 0) x = clId ℝ (Phase E) := by
  apply HasFDerivAt.fderiv
  apply (hasFDerivAt_id x).congr_of_eventuallyEq
  filter_upwards [d.isOpen_initialDomain.mem_nhds hx] with y hy
  exact d.at_zero y hy
theorem localFlow_liouville
    (d : LocalFlowVariationData X V x₀) (hV : IsOpen V)
    (hX : ContDiffOn ℝ 1 X V) (hH : ContDiffOn ℝ 1 H V)
    (hHam : ∀ y ∈ V, fderiv ℝ H y = omega (X y))
    (hEuler : ∀ y ∈ V, theta y (X y) = 0)
    {x : Phase E} (hx : x ∈ d.initialDomain) (v : Phase E)
    {t : ℝ} (ht : t ∈ Ioo (-d.timeRadius) d.timeRadius) :
    theta (d.flow x t) (fderiv ℝ (fun y => d.flow y t) x v) =
      theta x v - t * fderiv ℝ H x v := by
  have h0 : (0 : ℝ) ∈ Ioo (-d.timeRadius) d.timeRadius :=
    ⟨neg_neg_of_pos d.timeRadius_pos, d.timeRadius_pos⟩
  have hxV : x ∈ V := d.initialDomain_subset hx
  have hHx : DiffAt ℝ H x :=
    ((hH x hxV).contDiffAt (hV.mem_nhds hxV)).differentiableAt one_ne_zero
  have henergy : ∀ s ∈ Ioo (-d.timeRadius) d.timeRadius,
      fderiv ℝ H (d.flow x s) (fderiv ℝ (fun y => d.flow y s) x v) =
        fderiv ℝ H x v := by
    intro s hs
    apply linearized_energy_conservation
      (localFlow_differentiable_initial d hx hs)
      (((hH _ (d.stays_in_chart x hx s hs)).contDiffAt
        (hV.mem_nhds (d.stays_in_chart x hx s hs))).differentiableAt one_ne_zero) hHx
    filter_upwards [d.isOpen_initialDomain.mem_nhds hx] with y hy
    exact localFlow_energy d hV hH hHam hy hs
  have he := theta_variation_affine isOpen_Ioo isPreconnected_Ioo
    (fun s hs => d.equation x hx s hs)
    (fun s hs => d.first_variation x hx v s hs)
    (fun s hs => ((hX _ (d.stays_in_chart x hx s hs)).contDiffAt
      (hV.mem_nhds (d.stays_in_chart x hx s hs))).differentiableAt one_ne_zero)
    (fun s hs => ?_)
    (fun s hs => hHam _ (d.stays_in_chart x hx s hs))
    henergy h0 ht
  · simpa only [d.at_zero x hx, localFlow_differential_initial_zero d hx,
      ContinuousLinearMap.id_apply] using he
  · filter_upwards [hV.mem_nhds (d.stays_in_chart x hx s hs)] with y hy
    exact hEuler y hy
end OMA.PeriodicObstruction
end
end
section
noncomputable section
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
def curveLiouville (P : ℝ → Cotangent I M) : ℝ :=
  liouville I (P 0) (mfderiv 𝓘(ℝ, ℝ) (cotangentModel I) P 0 1)
theorem curveLiouville_eq_coordinate
    (a : Cotangent I M) {P : ℝ → Cotangent I M}
    (hP : MfDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) P 0)
    (ha : P 0 ∈ (extChartAt (cotangentModel I) a).source) :
    curveLiouville I P =
      PeriodicObstruction.theta (extChartAt (cotangentModel I) a (P 0))
        (deriv (extChartAt (cotangentModel I) a ∘ P) 0) := by
  have hc : MfDiffAt (cotangentModel I) 𝓘(ℝ, Phase E)
      (extChartAt (cotangentModel I) a) (P 0) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)
  have hd := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := cotangentModel I)
    (I'' := 𝓘(ℝ, Phase E)) 0 hc hP
  have he := congrArg (fun L => L (1 : ℝ)) hd
  rw [mfderiv_eq_fderiv] at he
  change deriv (extChartAt (cotangentModel I) a ∘ P) 0 =
    mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) (extChartAt (cotangentModel I) a) (P 0)
      (mfderiv 𝓘(ℝ, ℝ) (cotangentModel I) P 0 1) at he
  unfold curveLiouville
  rw [liouville_eq_coordinate I a (P 0) ha]
  unfold PeriodicObstruction.theta
  exact congrArg (fun v : Phase E => (extChartAt (cotangentModel I) a (P 0)).2 v.1) he.symm
variable [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem chartHamiltonian_curve_derivative
    (a : Cotangent I M) {P : ℝ → Cotangent I M}
    (hP : MfDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) P 0)
    (ha : P 0 ∈ (extChartAt (cotangentModel I) a).source) (hp : (P 0).2 ≠ 0) :
    fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm)
      (extChartAt (cotangentModel I) a (P 0))
      (deriv (extChartAt (cotangentModel I) a ∘ P) 0) =
        deriv (hamiltonian I ∘ P) 0 := by
  let c := extChartAt (cotangentModel I) a
  have hc : MfDiffAt (cotangentModel I) 𝓘(ℝ, Phase E) c (P 0) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)
  have hPc : DiffAt ℝ (c ∘ P) 0 := (hc.comp 0 hP).differentiableAt
  have hcnz : (c (P 0)).2 ≠ 0 :=
    mt (cotangent_extChartAt_snd_eq_zero_iff I a (P 0) ha).mp hp
  have hHc : DiffAt ℝ (hamiltonian I ∘ c.symm) (c (P 0)) :=
    (contDiffAt_chartHamiltonian I a (c.map_source ha) hcnz).differentiableAt (by simp)
  have hd := hHc.hasFDerivAt.comp_hasDerivAt 0 hPc.hasDerivAt
  have heq : (hamiltonian I ∘ c.symm) ∘ (c ∘ P) =ᶠ[𝓝 (0 : ℝ)] hamiltonian I ∘ P := by
    filter_upwards [hP.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds ha)] with s hs
    simp only [compApply, c.left_inv hs]
  exact (hd.congr_of_eventuallyEq heq.symm).deriv.symm
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem chartHamiltonian_differential_eq_omega
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M) {w : Phase E} (hw : w ∈ puncturedChartDomain I a) :
    fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w =
      omega (coordinateField I a X w) := by
  have hd := hX a ((extChartAt (cotangentModel I) a).symm w)
    ((cotangent_extChartAt_symm_ne_zero_iff I a w hw.1).mpr hw.2)
    ((extChartAt (cotangentModel I) a).map_target hw.1)
  rw [(extChartAt (cotangentModel I) a).right_inv hw.1] at hd
  exact hd.fderiv
theorem coordinateField_theta_zero
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M) {w : Phase E} (hw : w ∈ puncturedChartDomain I a) :
    PeriodicObstruction.theta w (coordinateField I a X w) = 0 := by
  have hz := (cotangent_extChartAt_symm_ne_zero_iff I a w hw.1).mpr hw.2
  have he := original_hamiltonian_liouville_zero I hX
    ((extChartAt (cotangentModel I) a).symm w) hz
  rw [liouville_eq_coordinate I a _ ((extChartAt (cotangentModel I) a).map_target hw.1),
    (extChartAt (cotangentModel I) a).right_inv hw.1] at he
  exact he
theorem coordinateLift_energy
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M)
    (d : PeriodicObstruction.LocalFlowVariationData (coordinateField I a X)
      (puncturedChartDomain I a) (extChartAt (cotangentModel I) a a))
    {x : Cotangent I M} (hx : x ∈ (extChartAt (cotangentModel I) a).source)
    (hxD : extChartAt (cotangentModel I) a x ∈ d.initialDomain)
    {t : ℝ} (ht : t ∈ Ioo (-d.timeRadius) d.timeRadius) :
    hamiltonian I ((extChartAt (cotangentModel I) a).symm
      (d.flow (extChartAt (cotangentModel I) a x) t)) = hamiltonian I x := by
  have hH : ContDiffOn ℝ 1
      (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm)
      (puncturedChartDomain I a) := by
    intro w hw
    exact ((contDiffAt_chartHamiltonian I a hw.1 hw.2).of_le (by simp)).contDiffWithinAt
  have he := PeriodicObstruction.localFlow_energy d (isOpen_puncturedChartDomain I a)
    hH (fun w hw => chartHamiltonian_differential_eq_omega I hX a hw) hxD ht
  simpa only [compApply, (extChartAt (cotangentModel I) a).left_inv hx] using he
theorem coordinateLift_curveLiouville
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M)
    (d : PeriodicObstruction.LocalFlowVariationData (coordinateField I a X)
      (puncturedChartDomain I a) (extChartAt (cotangentModel I) a a))
    {P : ℝ → Cotangent I M}
    (hP : MfDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) P 0)
    (ha : P 0 ∈ (extChartAt (cotangentModel I) a).source)
    (hD : extChartAt (cotangentModel I) a (P 0) ∈ d.initialDomain)
    {t : ℝ} (ht : t ∈ Ioo (-d.timeRadius) d.timeRadius) :
    curveLiouville I (fun s => (extChartAt (cotangentModel I) a).symm
      (d.flow (extChartAt (cotangentModel I) a (P s)) t)) =
      curveLiouville I P - t * deriv (hamiltonian I ∘ P) 0 := by
  let c := extChartAt (cotangentModel I) a
  let f : ℝ → Phase E := fun s => d.flow (c (P s)) t
  let Q : ℝ → Cotangent I M := fun s => c.symm (f s)
  have hc : MfDiffAt (cotangentModel I) 𝓘(ℝ, Phase E) c (P 0) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)
  have hPc : DiffAt ℝ (c ∘ P) 0 := (hc.comp 0 hP).differentiableAt
  have hft := PeriodicObstruction.localFlow_differentiable_initial d hD ht
  have hf : HasDerivAt f
      (fderiv ℝ (fun y => d.flow y t) (c (P 0)) (deriv (c ∘ P) 0)) 0 := by
    simpa only [f, Function.comp_def] using
      hft.hasFDerivAt.comp_hasDerivAt 0 hPc.hasDerivAt
  have hfW : f 0 ∈ puncturedChartDomain I a := d.stays_in_chart _ hD t ht
  have hci : MfDiffAt 𝓘(ℝ, Phase E) (cotangentModel I) c.symm (f 0) :=
    ((contMDiffOn_extChartAt_symm (I := cotangentModel I) (n := 1) a).contMDiffAt
      (extChartAt_target_mem_nhds' hfW.1)).mdifferentiableAt one_ne_zero
  have hQ : MfDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) Q 0 :=
    hci.comp 0 hf.differentiableAt.mdifferentiableAt
  have hQa : Q 0 ∈ c.source := c.map_target hfW.1
  have hconj : c ∘ Q =ᶠ[𝓝 (0 : ℝ)] f := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target a).mem_nhds hfW.1)] with s hs
    exact c.right_inv hs
  have hQc := hf.congr_of_eventuallyEq hconj
  have hP0 : (P 0).2 ≠ 0 :=
    mt (cotangent_extChartAt_snd_eq_zero_iff I a (P 0) ha).mpr
      (d.initialDomain_subset hD).2
  have hH : ContDiffOn ℝ 1 (hamiltonian I ∘ c.symm) (puncturedChartDomain I a) := by
    intro w hw
    exact ((contDiffAt_chartHamiltonian I a hw.1 hw.2).of_le (by simp)).contDiffWithinAt
  change curveLiouville I Q = _
  calc
    curveLiouville I Q = PeriodicObstruction.theta (c (Q 0)) (deriv (c ∘ Q) 0) :=
      curveLiouville_eq_coordinate I a hQ hQa
    _ = PeriodicObstruction.theta (d.flow (c (P 0)) t)
        (fderiv ℝ (fun y => d.flow y t) (c (P 0)) (deriv (c ∘ P) 0)) := by
      rw [hQc.deriv]
      congr 1
      exact c.right_inv hfW.1
    _ = PeriodicObstruction.theta (c (P 0)) (deriv (c ∘ P) 0) -
        t * fderiv ℝ (hamiltonian I ∘ c.symm) (c (P 0)) (deriv (c ∘ P) 0) :=
      PeriodicObstruction.localFlow_liouville d (isOpen_puncturedChartDomain I a)
        ((contDiffOn_coordinateField I hX a).of_le (by simp)) hH
        (fun w hw => chartHamiltonian_differential_eq_omega I hX a hw)
        (fun w hw => coordinateField_theta_zero I hX a hw) hD _ ht
    _ = curveLiouville I P - t * deriv (hamiltonian I ∘ P) 0 := by
      rw [← curveLiouville_eq_coordinate I a hP ha,
        chartHamiltonian_curve_derivative I a hP ha hP0]
structure LocalHamiltonianFlowData
    (X : Vector (cotangentModel I) (Cotangent I M)) (p : Cotangent I M)
    extends FlowContinuation.LocalManifoldFlowData (cotangentModel I)
      {z : Cotangent I M | z.2 ≠ 0} X p where
  energy : ∀ x ∈ domain, ∀ t ∈ Ioo (-radius) radius,
    hamiltonian I (flow x t) = hamiltonian I x
  liouville : ∀ P : ℝ → Cotangent I M,
    ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 P 0 → P 0 ∈ domain →
    ∀ t ∈ Ioo (-radius) radius,
      curveLiouville I (fun s => flow (P s) t) =
        curveLiouville I P - t * deriv (hamiltonian I ∘ P) 0
theorem original_localHamiltonianFlow_exists
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (p : Cotangent I M) (hp : p.2 ≠ 0) :
    Nonempty (LocalHamiltonianFlowData I X p) := by
  have hpc : extChartAt (cotangentModel I) p p ∈ puncturedChartDomain I p := by
    refine ⟨(extChartAt (cotangentModel I) p).map_source (mem_extChartAt_source p), ?_⟩
    exact mt (cotangent_extChartAt_snd_eq_zero_iff I p p (mem_extChartAt_source p)).mp hp
  obtain ⟨d⟩ := OMA.SmoothFlow.localFlowVariationExistenceClaim_proved
    (coordinateField I p X) (puncturedChartDomain I p)
    (isOpen_puncturedChartDomain I p) (contDiffOn_coordinateField I hX p)
    (extChartAt (cotangentModel I) p p) hpc
  let m := FlowContinuation.localManifoldFlowData_of_coordinateFlow (cotangentModel I)
    {z : Cotangent I M | z.2 ≠ 0} X p (puncturedChartDomain I p)
    (fun _ h => h.1)
    (fun w hw => (cotangent_extChartAt_symm_ne_zero_iff I p w hw.1).mpr hw.2) d
  refine ⟨{ toLocalManifoldFlowData := m, energy := ?_, liouville := ?_ }⟩
  · intro x hx t ht
    exact coordinateLift_energy I hX p d hx.1 hx.2 ht
  · intro P hP hpD t ht
    exact coordinateLift_curveLiouville I hX p d
      (hP.mdifferentiableAt one_ne_zero) hpD.1 hpD.2 ht
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Set
namespace OMA.FlowContinuation
theorem mem_of_local_forward_steps {R : Set ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hzero : 0 ∈ R)
    (hstep : ∀ t ∈ Icc (0 : ℝ) T, ∃ ε : ℝ, 0 < ε ∧
      ∀ a ∈ R, a ∈ Icc (0 : ℝ) t → t - ε < a →
        ∀ b ∈ Icc a T, b < t + ε → b ∈ R) :
    T ∈ R := by
  let S : Set ℝ := R ∩ Icc (0 : ℝ) T
  have h0S : 0 ∈ S := ⟨hzero, ⟨le_rfl, hT⟩⟩
  have hne : S.Nonempty := ⟨0, h0S⟩
  have hbdd : BddAbove S := ⟨T, fun _ hs => hs.2.2⟩
  have hs0 : 0 ≤ sSup S := le_csSup hbdd h0S
  have hsT : sSup S ≤ T := csSup_le hne (fun _ hs => hs.2.2)
  obtain ⟨ε, hε, hεstep⟩ := hstep (sSup S) ⟨hs0, hsT⟩
  obtain ⟨a, ha, has⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
  have haS : a ≤ sSup S := le_csSup hbdd ha
  have ha0 : 0 ≤ a := ha.2.1
  by_cases hs : sSup S = T
  · exact hεstep a ha.1 ⟨ha0, haS⟩ has T ⟨ha.2.2, le_rfl⟩ (by linarith)
  · have hslt : sSup S < T := lt_of_le_of_ne hsT hs
    let b : ℝ := min T (sSup S + ε / 2)
    have hsb : sSup S < b := lt_min hslt (by linarith)
    have hbT : b ≤ T := min_le_left _ _
    have hbε : b < sSup S + ε := by
      have hb' : b ≤ sSup S + ε / 2 := min_le_right _ _
      linarith
    have hbR : b ∈ R := hεstep a ha.1 ⟨ha0, haS⟩ has b
      ⟨haS.trans hsb.le, hbT⟩ hbε
    have hbS : b ∈ S := ⟨hbR, ⟨hs0.trans hsb.le, hbT⟩⟩
    exact False.elim ((not_lt_of_ge (le_csSup hbdd hbS)) hsb)
theorem Icc_subset_of_local_forward_steps {R : Set ℝ} {T : ℝ}
    (hzero : 0 ∈ R)
    (hstep : ∀ t ∈ Icc (0 : ℝ) T, ∃ ε : ℝ, 0 < ε ∧
      ∀ a ∈ R, a ∈ Icc (0 : ℝ) t → t - ε < a →
        ∀ b ∈ Icc a T, b < t + ε → b ∈ R) :
    Icc (0 : ℝ) T ⊆ R := by
  intro t ht
  apply mem_of_local_forward_steps ht.1 hzero
  intro u hu
  obtain ⟨ε, hε, he⟩ := hstep u ⟨hu.1, hu.2.trans ht.2⟩
  refine ⟨ε, hε, ?_⟩
  intro a ha hau hclose b hb hbε
  exact he a ha hau hclose b ⟨hb.1, hb.2.trans ht.2⟩ hbε
end OMA.FlowContinuation
end
end
section
noncomputable section
open Set Filter Function
open scoped Manifold Topology
namespace OMA.FlowContinuation
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] {I : CornerModel ℝ E H}
  [TopSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [I.Boundaryless] [Hausdorff M]
def RepresentsIntegralEndpoint (V : Set M) (X : (x : M) → Tan I x)
    (σ P : ℝ → M) (A : Set ℝ) (a : ℝ) : Prop :=
  ∀ s ∈ A, ∀ η : ℝ → M, η 0 = σ s →
    (∀ t ∈ Icc (0 : ℝ) a, η t ∈ V ∧ IsMIntegralCurveAt (I := I) η X t) →
      η a = P s
omit [IsManifold I 1 M] [I.Boundaryless] [Hausdorff M] in
theorem representsIntegralEndpoint_zero (V : Set M)
    (X : (x : M) → Tan I x) (σ : ℝ → M) (A : Set ℝ) :
    RepresentsIntegralEndpoint V X σ σ A 0 := by
  intro s hs η hη hcurve
  exact hη
omit [IsManifold I 1 M] [I.Boundaryless] [Hausdorff M] in
theorem RepresentsIntegralEndpoint.mono
    {V : Set M} {X : (x : M) → Tan I x}
    {σ P : ℝ → M} {A B : Set ℝ} {a : ℝ}
    (hP : RepresentsIntegralEndpoint V X σ P A a) (hBA : B ⊆ A) :
    RepresentsIntegralEndpoint V X σ P B a :=
  fun s hs η hη hcurve => hP s (hBA hs) η hη hcurve
theorem RepresentsIntegralEndpoint.comp_positive
    {V : Set M} {X : (x : M) → Tan I x}
    {σ P : ℝ → M} {A : Set ℝ} {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hP : RepresentsIntegralEndpoint V X σ P A a)
    (ψ : M → ℝ → M)
    (hψ0 : ∀ s ∈ A, ψ (P s) 0 = P s)
    (hψreg : ∀ s ∈ A, ∀ t ∈ Icc (0 : ℝ) h,
      ContMDiffAt I I.tangent 1
        (fun x => (⟨x, X x⟩ : TangentBundle I M)) (ψ (P s) t))
    (hψeq : ∀ s ∈ A, ∀ t ∈ Icc (0 : ℝ) h,
      IsMIntegralCurveAt (I := I) (ψ (P s)) X t) :
    RepresentsIntegralEndpoint V X σ (fun s => ψ (P s) h) A (a + h) := by
  intro s hs η hη0 hη
  have haend : a ≤ a + h := le_add_of_nonneg_right hh
  have hPa : η a = P s := hP s hs η hη0 (fun t ht =>
    hη t ⟨ht.1, ht.2.trans haend⟩)
  have hshift : ∀ t ∈ Icc (0 : ℝ) h,
      IsMIntegralCurveAt (I := I) (fun u => η (u + a)) X t := by
    intro t ht
    have ht' : t + a ∈ Icc (0 : ℝ) (a + h) := by
      constructor <;> linarith [ht.1, ht.2]
    simpa only [Function.comp_def, add_sub_cancel_right] using
      (hη (t + a) ht').2.comp_add a
  have heq0 : ψ (P s) 0 = (fun u => η (u + a)) 0 := by
    change ψ (P s) 0 = η (0 + a)
    rw [hψ0 s hs, zero_add, hPa]
  have heq := integralCurve_eqOn_Icc hh (hψreg s hs) (hψeq s hs) hshift heq0
  simpa only [add_comm] using (heq (right_mem_Icc.mpr hh)).symm
end OMA.FlowContinuation
end
end
section
noncomputable section
open Set Metric Filter Function
open scoped Manifold Topology ContDiff
namespace OMA.FlowContinuation
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [Hausdorff M]
structure IntegralEndpointGerm (V : Set M) (X : (x : M) → Tan I x)
    (σ : ℝ → M) (a : ℝ) where
  domain : Set ℝ
  isOpen_domain : IsOpen domain
  zero_mem : 0 ∈ domain
  endpoint : ℝ → M
  smooth : ContMDiffAt 𝓘(ℝ, ℝ) I 1 endpoint 0
  represents : RepresentsIntegralEndpoint V X σ endpoint domain a
variable {I} {V : Set M} {X : (x : M) → Tan I x} {σ : ℝ → M}
def IntegralEndpointGerm.initial (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 σ 0) :
    IntegralEndpointGerm I V X σ 0 where
  domain := univ
  isOpen_domain := isOpen_univ
  zero_mem := mem_univ _
  endpoint := σ
  smooth := hσ
  represents := representsIntegralEndpoint_zero V X σ univ
omit [IsManifold I ∞ M] [I.Boundaryless] [Hausdorff M] in
theorem IntegralEndpointGerm.eq_reference {a : ℝ}
    (g : IntegralEndpointGerm I V X σ a) {γ : ℝ → M}
    (hγ0 : γ 0 = σ 0)
    (hγ : ∀ t ∈ Icc (0 : ℝ) a, γ t ∈ V ∧ IsMIntegralCurveAt (I := I) γ X t) :
    g.endpoint 0 = γ a :=
  (g.represents 0 g.zero_mem γ hγ0 hγ).symm
theorem IntegralEndpointGerm.exists_append {a h : ℝ}
    (g : IntegralEndpointGerm I V X σ a) (ha : 0 ≤ a) (hh : 0 ≤ h)
    {p : M} (d : LocalManifoldFlowData I V X p)
    (hsmall : h < d.radius) (hbase : g.endpoint 0 ∈ d.domain)
    (hreg : ∀ q ∈ V, ContMDiffAt I I.tangent 1
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) q) :
    ∃ g' : IntegralEndpointGerm I V X σ (a + h),
      g'.endpoint = fun s => d.flow (g.endpoint s) h := by
  have hevent : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ g.domain ∧ g.endpoint s ∈ d.domain := by
    filter_upwards [g.isOpen_domain.mem_nhds g.zero_mem,
      g.smooth.continuousAt (d.isOpen_domain.mem_nhds hbase)] with s hs hp
    exact ⟨hs, hp⟩
  obtain ⟨A, hA, hAo, h0A⟩ := _root_.mem_nhds_iff.mp hevent
  have htime : ∀ t ∈ Icc (0 : ℝ) h, t ∈ Ioo (-d.radius) d.radius := by
    intro t ht
    exact ⟨(neg_lt_zero.mpr d.radius_pos).trans_le ht.1, ht.2.trans_lt hsmall⟩
  have hmem : (g.endpoint 0, h) ∈ d.domain ×ˢ Ioo (-d.radius) d.radius :=
    ⟨hbase, htime h (right_mem_Icc.mpr hh)⟩
  have hflow : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I 1
      (fun z : M × ℝ => d.flow z.1 z.2) (g.endpoint 0, h) :=
    d.smooth.contMDiffAt ((d.isOpen_domain.prod isOpen_Ioo).mem_nhds hmem)
  refine ⟨{
    domain := A
    isOpen_domain := hAo
    zero_mem := h0A
    endpoint := fun s => d.flow (g.endpoint s) h
    smooth := hflow.comp 0 (g.smooth.prodMk contMDiffAt_const)
    represents := ?_
  }, rfl⟩
  apply (g.represents.mono (fun s hs => (hA hs).1)).comp_positive ha hh d.flow
  · intro s hs
    exact d.initial _ (hA hs).2
  · intro s hs t ht
    exact hreg _ (d.stays _ (hA hs).2 t (htime t ht))
  · intro s hs t ht
    exact d.equation _ (hA hs).2 t (htime t ht)
theorem endpoint_germs_on_Icc
    {γ : ℝ → M} {T : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 σ 0) (hσ0 : σ 0 = γ 0)
    (hγ : ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ V ∧ IsMIntegralCurveAt (I := I) γ X t)
    (hreg : ∀ q ∈ V, ContMDiffAt I I.tangent 1
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) q)
    (Q : ℝ → (ℝ → M) → Prop) (hQzero : Q 0 σ)
    (hloc : ∀ p ∈ V, ∃ d : LocalManifoldFlowData I V X p,
      ∀ (a : ℝ) (g : IntegralEndpointGerm I V X σ a),
        0 ≤ a → Q a g.endpoint → ∀ h : ℝ, 0 ≤ h → h < d.radius →
          g.endpoint 0 ∈ d.domain → Q (a + h) (fun s => d.flow (g.endpoint s) h)) :
    ∀ a ∈ Icc (0 : ℝ) T,
      ∃ g : IntegralEndpointGerm I V X σ a, Q a g.endpoint := by
  let R : Set ℝ := {a | ∃ g : IntegralEndpointGerm I V X σ a, Q a g.endpoint}
  change Icc (0 : ℝ) T ⊆ R
  apply Icc_subset_of_local_forward_steps
  · exact ⟨IntegralEndpointGerm.initial hσ, hQzero⟩
  · intro t ht
    obtain ⟨d, hQd⟩ := hloc (γ t) (hγ t ht).1
    have hn : ∀ᶠ u in 𝓝 t, γ u ∈ d.domain :=
      (hγ t ht).2.continuousAt (d.isOpen_domain.mem_nhds d.initial_mem)
    obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhds_iff.mp hn
    let ε : ℝ := min η (d.radius / 3)
    have hεpos : 0 < ε := lt_min hηpos (div_pos d.radius_pos (by norm_num))
    refine ⟨ε, hεpos, ?_⟩
    intro a ha hat hclose b hab hbε
    obtain ⟨g, hQg⟩ := ha
    have haη : |a - t| < η := by
      rw [abs_of_nonpos (sub_nonpos.mpr hat.2)]
      have hεη : ε ≤ η := min_le_left _ _
      linarith
    have haD : γ a ∈ d.domain := hη (by simpa only [mem_ball, Real.dist_eq] using haη)
    have hbase : g.endpoint 0 ∈ d.domain := by
      rw [g.eq_reference hσ0.symm
        (fun u hu => hγ u ⟨hu.1, hu.2.trans (hat.2.trans ht.2)⟩)]
      exact haD
    have hnonneg : 0 ≤ b - a := sub_nonneg.mpr hab.1
    have hsmall : b - a < d.radius := by
      have hεr : ε ≤ d.radius / 3 := min_le_right _ _
      linarith [d.radius_pos]
    have hreach : a + (b - a) ∈ R := by
      obtain ⟨g', hg'⟩ := g.exists_append hat.1 hnonneg d hsmall hbase hreg
      refine ⟨g', ?_⟩
      rw [hg']
      exact hQd a g hat.1 hQg (b - a) hnonneg hsmall hbase
    have htime : a + (b - a) = b := by ring
    simpa only [htime] using hreach
omit [IsManifold I ∞ M] [I.Boundaryless] [Hausdorff M] in
theorem endpoint_germ_before_time
    {γ : ℝ → M} {T : ℝ} (hT : 0 < T) (hσ0 : σ 0 = γ 0)
    (hγ : ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ V ∧ IsMIntegralCurveAt (I := I) γ X t)
    (Q : ℝ → (ℝ → M) → Prop)
    (hreach : ∀ a ∈ Icc (0 : ℝ) T,
      ∃ g : IntegralEndpointGerm I V X σ a, Q a g.endpoint)
    (d : LocalManifoldFlowData I V X (γ T)) :
    ∃ a : ℝ, 0 ≤ a ∧ a < T ∧
      ∃ g : IntegralEndpointGerm I V X σ a,
        Q a g.endpoint ∧ g.endpoint 0 ∈ d.domain ∧ T - a < d.radius := by
  have hn : ∀ᶠ u in 𝓝 T, γ u ∈ d.domain :=
    (hγ T (right_mem_Icc.mpr hT.le)).2.continuousAt
      (d.isOpen_domain.mem_nhds d.initial_mem)
  obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhds_iff.mp hn
  let ε : ℝ := min η (min d.radius T)
  have hεpos : 0 < ε := lt_min hηpos (lt_min d.radius_pos hT)
  have hεη : ε ≤ η := min_le_left _ _
  have hεr : ε ≤ d.radius := (min_le_right _ _).trans (min_le_left _ _)
  have hεT : ε ≤ T := (min_le_right _ _).trans (min_le_right _ _)
  let a : ℝ := T - ε / 2
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have haT : a < T := by dsimp [a]; linarith
  obtain ⟨g, hQg⟩ := hreach a ⟨ha0, haT.le⟩
  have haη : |a - T| < η := by
    rw [abs_of_nonpos (sub_nonpos.mpr haT.le)]
    dsimp [a]
    linarith
  have haD : γ a ∈ d.domain := hη (by simpa only [mem_ball, Real.dist_eq] using haη)
  refine ⟨a, ha0, haT, g, hQg, ?_, ?_⟩
  · rw [g.eq_reference hσ0.symm (fun t ht => hγ t ⟨ht.1, ht.2.trans haT.le⟩)]
    exact haD
  · dsimp [a]
    linarith
theorem IntegralEndpointGerm.exists_return_germ {a T : ℝ}
    (g : IntegralEndpointGerm I V X σ a) (ha : 0 ≤ a) (haT : a < T)
    {p : M} (d : LocalManifoldFlowData I V X p)
    (hbase : g.endpoint 0 ∈ d.domain) (hsmall : T - a < d.radius)
    (hreg : ∀ q ∈ V, ContMDiffAt I I.tangent 1
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) q) :
    ∃ (A : Set ℝ) (ε : ℝ), IsOpen A ∧ 0 ∈ A ∧ 0 < ε ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 1
        (fun z : ℝ × ℝ => d.flow (g.endpoint z.1) (z.2 - a))
        (A ×ˢ Ioo (T - ε) (T + ε)) ∧
      (∀ t ∈ Ioo (T - ε) (T + ε), a < t ∧
        RepresentsIntegralEndpoint V X σ
          (fun s => d.flow (g.endpoint s) (t - a)) A t) ∧
      (∀ s ∈ A, ∀ t ∈ Ioo (T - ε) (T + ε), d.flow (g.endpoint s) (t - a) ∈ V) ∧
      ∀ s ∈ A, ∀ t ∈ Ioo (T - ε) (T + ε),
        IsMIntegralCurveAt (I := I) (fun u => d.flow (g.endpoint s) (u - a)) X t := by
  have hsmooth : ∀ᶠ s in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) I 1 g.endpoint s :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp g.smooth
  have hevent : ∀ᶠ s in 𝓝 (0 : ℝ),
      s ∈ g.domain ∧ g.endpoint s ∈ d.domain ∧ ContMDiffAt 𝓘(ℝ, ℝ) I 1 g.endpoint s := by
    filter_upwards [g.isOpen_domain.mem_nhds g.zero_mem,
      g.smooth.continuousAt (d.isOpen_domain.mem_nhds hbase), hsmooth] with s hs hp hc
    exact ⟨hs, hp, hc⟩
  obtain ⟨A, hA, hAo, h0A⟩ := _root_.mem_nhds_iff.mp hevent
  let ε : ℝ := min ((T - a) / 2) ((d.radius - (T - a)) / 2)
  have hεpos : 0 < ε := lt_min (div_pos (sub_pos.mpr haT) (by norm_num))
    (div_pos (sub_pos.mpr hsmall) (by norm_num))
  have htime : ∀ t ∈ Ioo (T - ε) (T + ε), 0 < t - a ∧ t - a < d.radius := by
    intro t ht
    have he1 : ε ≤ (T - a) / 2 := min_le_left _ _
    have he2 : ε ≤ (d.radius - (T - a)) / 2 := min_le_right _ _
    constructor <;> linarith [ht.1, ht.2]
  have htime' : ∀ t ∈ Ioo (T - ε) (T + ε),
      ∀ u ∈ Icc (0 : ℝ) (t - a), u ∈ Ioo (-d.radius) d.radius := by
    intro t ht u hu
    exact ⟨(neg_lt_zero.mpr d.radius_pos).trans_le hu.1, hu.2.trans_lt (htime t ht).2⟩
  refine ⟨A, ε, hAo, h0A, hεpos, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, ℝ)) 1 (fun w : ℝ × ℝ => (g.endpoint w.1, w.2 - a)) z :=
      ((hA hz.1).2.2.comp z contMDiffAt_fst).prodMk
        (contMDiffAt_snd.sub contMDiffAt_const)
    have hmem : (g.endpoint z.1, z.2 - a) ∈ d.domain ×ˢ Ioo (-d.radius) d.radius :=
      ⟨(hA hz.1).2.1, htime' z.2 hz.2 (z.2 - a)
        (right_mem_Icc.mpr (htime z.2 hz.2).1.le)⟩
    have hflow : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I 1
        (fun w : M × ℝ => d.flow w.1 w.2) (g.endpoint z.1, z.2 - a) :=
      d.smooth.contMDiffAt ((d.isOpen_domain.prod isOpen_Ioo).mem_nhds hmem)
    exact (hflow.comp z hpair).contMDiffWithinAt
  · intro t ht
    refine ⟨by linarith [(htime t ht).1], ?_⟩
    have he := (g.represents.mono (fun s hs => (hA hs).1)).comp_positive ha
      (htime t ht).1.le d.flow
      (fun s hs => d.initial _ (hA hs).2.1)
      (fun s hs u hu => hreg _ (d.stays _ (hA hs).2.1 u (htime' t ht u hu)))
      (fun s hs u hu => d.equation _ (hA hs).2.1 u (htime' t ht u hu))
    have hind : a + (t - a) = t := by ring
    simpa only [hind] using he
  · intro s hs t ht
    exact d.stays _ (hA hs).2.1 (t - a)
      (htime' t ht (t - a) (right_mem_Icc.mpr (htime t ht).1.le))
  · intro s hs t ht
    have he := d.equation _ (hA hs).2.1 (t - a)
      (htime' t ht (t - a) (right_mem_Icc.mpr (htime t ht).1.le))
    simpa only [Function.comp_def, sub_add_cancel] using
      (isMIntegralCurveAt_comp_sub (dt := a)).mpr he
end OMA.FlowContinuation
end
end
section
noncomputable section
open Bundle FiberBundle Filter
open scoped Topology
namespace OMA.BundleTopology
theorem totalSpace_t2Space
    {B F : Type*} {V : B → Type*}
    [TopSpace B] [TopSpace F] [∀ b, TopSpace (V b)]
    [TopSpace (TotalSpace F V)] [FiberBundle F V]
    [Hausdorff B] [Hausdorff F] : Hausdorff (TotalSpace F V) := by
  apply t2_iff_nhds.mpr
  intro x y h
  letI : NeBot (𝓝 x ⊓ 𝓝 y) := h
  have hx : Tendsto (Bundle.TotalSpace.proj : TotalSpace F V → B)
      (𝓝 x ⊓ 𝓝 y) (𝓝 x.proj) :=
    (FiberBundle.continuous_proj F V).continuousAt.mono_left inf_le_left
  have hy : Tendsto (Bundle.TotalSpace.proj : TotalSpace F V → B)
      (𝓝 x ⊓ 𝓝 y) (𝓝 y.proj) :=
    (FiberBundle.continuous_proj F V).continuousAt.mono_left inf_le_right
  have hbase : x.proj = y.proj := tendsto_nhds_unique hx hy
  let e := trivializationAt F V x.proj
  have hxs : x ∈ e.source := mem_trivializationAt_proj_source
  have hys : y ∈ e.source := by
    rw [Trivialization.mem_source]
    rw [← hbase]
    exact mem_baseSet_trivializationAt F V x.proj
  have hx' : Tendsto e (𝓝 x ⊓ 𝓝 y) (𝓝 (e x)) :=
    (e.toOpenPartialHomeomorph.continuousAt hxs).mono_left inf_le_left
  have hy' : Tendsto e (𝓝 x ⊓ 𝓝 y) (𝓝 (e y)) :=
    (e.toOpenPartialHomeomorph.continuousAt hys).mono_left inf_le_right
  exact e.injOn hxs hys (tendsto_nhds_unique hx' hy')
end OMA.BundleTopology
end
end
section
noncomputable section
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763 OMA.FlowContinuation
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E] [Hausdorff M]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
def HamiltonianEndpointInvariant (σ : ℝ → Cotangent I M) (a : ℝ)
    (P : ℝ → Cotangent I M) : Prop :=
  (hamiltonian I ∘ P =ᶠ[𝓝 (0 : ℝ)] hamiltonian I ∘ σ) ∧
    curveLiouville I P = curveLiouville I σ - a * deriv (hamiltonian I ∘ σ) 0
theorem hamiltonianEndpointInvariant_initial (σ : ℝ → Cotangent I M) :
    HamiltonianEndpointInvariant I σ 0 σ := by
  exact ⟨Filter.EventuallyEq.rfl, by simp⟩
theorem hamiltonianEndpointInvariant_append
    {X : Vector (cotangentModel I) (Cotangent I M)} {p : Cotangent I M}
    (d : LocalHamiltonianFlowData I X p) {σ P : ℝ → Cotangent I M} {a h : ℝ}
    (hP : ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 P 0)
    (hQ : HamiltonianEndpointInvariant I σ a P)
    (hbase : P 0 ∈ d.domain) (hh : 0 ≤ h) (hsmall : h < d.radius) :
    HamiltonianEndpointInvariant I σ (a + h) (fun s => d.flow (P s) h) := by
  have htime : h ∈ Ioo (-d.radius) d.radius :=
    ⟨(neg_lt_zero.mpr d.radius_pos).trans_le hh, hsmall⟩
  have henergy : hamiltonian I ∘ (fun s => d.flow (P s) h) =ᶠ[𝓝 (0 : ℝ)] hamiltonian I ∘ P := by
    filter_upwards [hP.continuousAt.preimage_mem_nhds
      (d.isOpen_domain.mem_nhds hbase)] with s hs
    exact d.energy (P s) hs h htime
  refine ⟨henergy.trans hQ.1, ?_⟩
  rw [d.liouville P hP hbase h htime, hQ.2, hQ.1.deriv_eq]
  ring
theorem original_endpoint_germs_on_Icc
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    {σ γ : ℝ → Cotangent I M} {T : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 σ 0) (hσ0 : σ 0 = γ 0)
    (hγ : isTrajectoryOn I X γ (Icc (0 : ℝ) T)) :
    ∀ a ∈ Icc (0 : ℝ) T,
      ∃ g : IntegralEndpointGerm (cotangentModel I) {z : Cotangent I M | z.2 ≠ 0} X σ a,
        HamiltonianEndpointInvariant I σ a g.endpoint := by
  letI : Hausdorff (Cotangent I M) := OMA.BundleTopology.totalSpace_t2Space
  have hγ' : ∀ t ∈ Icc (0 : ℝ) T,
      γ t ∈ {z : Cotangent I M | z.2 ≠ 0} ∧
        IsMIntegralCurveAt (I := cotangentModel I) γ X t := hγ
  apply endpoint_germs_on_Icc hσ hσ0 hγ'
    (fun q hq => (contMDiffAt_originalHamiltonianField I hX q hq).of_le (by simp))
    (HamiltonianEndpointInvariant I σ) (hamiltonianEndpointInvariant_initial I σ)
  intro p hp
  obtain ⟨d⟩ := original_localHamiltonianFlow_exists I hX p hp
  refine ⟨d.toLocalManifoldFlowData, ?_⟩
  intro a g _ha hQg h hh hsmall hbase
  exact hamiltonianEndpointInvariant_append I d g.smooth hQg hbase hh hsmall
structure HamiltonianReturnGerm
    (X : Vector (cotangentModel I) (Cotangent I M)) (σ : ℝ → Cotangent I M) (T : ℝ) where
  parameterDomain : Set ℝ
  isOpen_parameterDomain : IsOpen parameterDomain
  zero_mem : 0 ∈ parameterDomain
  radius : ℝ
  radius_pos : 0 < radius
  family : ℝ → ℝ → Cotangent I M
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (cotangentModel I) 1
    (fun z : ℝ × ℝ => family z.1 z.2)
    (parameterDomain ×ˢ Ioo (T - radius) (T + radius))
  at_return : family 0 T = σ 0
  represents : ∀ t ∈ Ioo (T - radius) (T + radius),
    RepresentsIntegralEndpoint {z : Cotangent I M | z.2 ≠ 0} X σ
      (fun s => family s t) parameterDomain t
  stays : ∀ s ∈ parameterDomain, ∀ t ∈ Ioo (T - radius) (T + radius),
    (family s t).2 ≠ 0
  equation : ∀ s ∈ parameterDomain, ∀ t ∈ Ioo (T - radius) (T + radius),
    IsMIntegralCurveAt (I := cotangentModel I) (family s) X t
  liouville : curveLiouville I (fun s => family s T) =
    curveLiouville I σ - T * deriv (hamiltonian I ∘ σ) 0
theorem original_returnGerm_exists
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    {σ γ : ℝ → Cotangent I M} {T : ℝ} (hT : 0 < T)
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 σ 0)
    (hγ0 : γ 0 = σ 0) (hγT : γ T = σ 0)
    (hγ : isTrajectoryOn I X γ (Icc (0 : ℝ) T)) :
    Nonempty (HamiltonianReturnGerm I X σ T) := by
  letI : Hausdorff (Cotangent I M) := OMA.BundleTopology.totalSpace_t2Space
  have hγ' : ∀ t ∈ Icc (0 : ℝ) T,
      γ t ∈ {z : Cotangent I M | z.2 ≠ 0} ∧
        IsMIntegralCurveAt (I := cotangentModel I) γ X t := hγ
  have hreg : ∀ q ∈ {z : Cotangent I M | z.2 ≠ 0},
      ContMDiffAt (cotangentModel I) (cotangentModel I).tangent 1
        (fun x => (⟨x, X x⟩ : TangentBundle (cotangentModel I) (Cotangent I M))) q :=
    fun q hq => (contMDiffAt_originalHamiltonianField I hX q hq).of_le (by simp)
  have hreach := original_endpoint_germs_on_Icc I hX hσ hγ0.symm hγ
  obtain ⟨d⟩ := original_localHamiltonianFlow_exists I hX (γ T)
    (hγ T (right_mem_Icc.mpr hT.le)).1
  obtain ⟨a, ha, haT, g, hQg, hbase, hsmall⟩ :=
    endpoint_germ_before_time hT hγ0.symm hγ' (HamiltonianEndpointInvariant I σ)
      hreach d.toLocalManifoldFlowData
  obtain ⟨A, ε, hAo, h0A, hε, hF, hrep, hstay, hode⟩ :=
    g.exists_return_germ ha haT d.toLocalManifoldFlowData hbase hsmall hreg
  have htime : T ∈ Ioo (T - ε) (T + ε) := by constructor <;> linarith
  have hQlast := hamiltonianEndpointInvariant_append I d g.smooth hQg hbase
    (sub_nonneg.mpr haT.le) hsmall
  have hQfinal : HamiltonianEndpointInvariant I σ T
      (fun s => d.flow (g.endpoint s) (T - a)) := by
    convert hQlast using 1 <;> ring
  refine ⟨{
    parameterDomain := A
    isOpen_parameterDomain := hAo
    zero_mem := h0A
    radius := ε
    radius_pos := hε
    family := fun s t => d.flow (g.endpoint s) (t - a)
    smooth := hF
    at_return := ?_
    represents := fun t ht => (hrep t ht).2
    stays := hstay
    equation := hode
    liouville := hQfinal.2
  }⟩
  exact ((hrep T htime).2 0 h0A γ hγ0 hγ).symm.trans hγT
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Set Filter Function
open scoped Topology
namespace OMA.PeriodicObstruction
variable {F : Type*} [NormedAdd F] [NSpace ℝ F]
theorem fderiv_apply_eq_partial_columns
    {f : (ℝ × ℝ) → F} {s t : ℝ} {w X : F}
    (hf : DiffAt ℝ f (s, t))
    (hs : HasDerivAt (fun r => f (r, t)) w s)
    (ht : HasDerivAt (fun r => f (s, r)) X t)
    (z : ℝ × ℝ) :
    fderiv ℝ f (s, t) z = z.1 • w + z.2 • X := by
  have his : HasDerivAt (fun r : ℝ => (r, t)) (1, (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hit : HasDerivAt (fun r : ℝ => (s, r)) ((0 : ℝ), 1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hw : fderiv ℝ f (s, t) (1, 0) = w :=
    (hf.hasFDerivAt.comp_hasDerivAt s his).unique hs
  have hX : fderiv ℝ f (s, t) (0, 1) = X :=
    (hf.hasFDerivAt.comp_hasDerivAt t hit).unique ht
  have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  calc
    fderiv ℝ f (s, t) z =
        fderiv ℝ f (s, t) (z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ))) :=
      congrArg (fderiv ℝ f (s, t)) hz
    _ = z.1 • w + z.2 • X := by rw [map_add, map_smul, map_smul, hw, hX]
end OMA.PeriodicObstruction
end
end
section
noncomputable section
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763 OMA.PeriodicObstruction
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E] [Hausdorff M]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem original_return_isolated
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    {σ γ : ℝ → Cotangent I M} {T : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 σ 0)
    (hE : deriv (hamiltonian I ∘ σ) 0 ≠ 0) (hstat : X (σ 0) ≠ 0)
    (hT : 0 < T) (hγ0 : γ 0 = σ 0) (hγT : γ T = σ 0)
    (hγ : isTrajectoryOn I X γ (Icc (0 : ℝ) T)) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (0, T) ∈ W ∧
      ∀ s t : ℝ, (s, t) ∈ W → 0 < t →
        (∃ η : ℝ → Cotangent I M, η 0 = σ s ∧ η t = σ s ∧
          isTrajectoryOn I X η (Icc (0 : ℝ) t)) → (s, t) = (0, T) := by
  let : Hausdorff (Cotangent I M) := OMA.BundleTopology.totalSpace_t2Space
  obtain ⟨g⟩ := original_returnGerm_exists I hX hT hσ hγ0 hγT hγ
  let z : Cotangent I M := σ 0
  let c := extChartAt (cotangentModel I) z
  let P : ℝ → Cotangent I M := fun s => g.family s T
  let A : (ℝ × ℝ) → Phase E := fun y => c (g.family y.1 y.2)
  let B : (ℝ × ℝ) → Phase E := fun y => c (σ y.1)
  let F : (ℝ × ℝ) → Phase E := fun y => A y - B y
  let w : Phase E := deriv (c ∘ P) 0 - deriv (c ∘ σ) 0
  let v : Phase E := mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) c z (X z)
  let ell : Phase E →L[ℝ] ℝ := (c z).2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))
  have htime : T ∈ Ioo (T - g.radius) (T + g.radius) := by
    constructor <;> linarith [g.radius_pos]
  have hmem : (0, T) ∈ g.parameterDomain ×ˢ Ioo (T - g.radius) (T + g.radius) :=
    ⟨g.zero_mem, htime⟩
  have hGprod := g.smooth.contMDiffAt
    ((g.isOpen_parameterDomain.prod isOpen_Ioo).mem_nhds hmem)
  have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (cotangentModel I) 1
      (fun y : ℝ × ℝ => g.family y.1 y.2) (0, T) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hGprod
  have hsrc : z ∈ c.source := mem_extChartAt_source z
  have hc : MfDiffAt (cotangentModel I) 𝓘(ℝ, Phase E) c z :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hcG : MfDiffAt (cotangentModel I) 𝓘(ℝ, Phase E) c (g.family 0 T) := by
    simpa only [g.at_return, z] using hc
  have hA : DiffAt ℝ A (0, T) :=
    (hcG.comp (0, T) (hG.mdifferentiableAt one_ne_zero)).differentiableAt
  have hσM := hσ.mdifferentiableAt one_ne_zero
  have hσc : DiffAt ℝ (c ∘ σ) 0 := (hc.comp 0 hσM).differentiableAt
  have hB : DiffAt ℝ B (0, T) := by
    simpa only [B, Function.comp_def] using hσc.comp (0, T)
      (show DiffAt ℝ (Prod.fst : ℝ × ℝ → ℝ) (0, T) from differentiableAt_fst)
  have hF : DiffAt ℝ F (0, T) := hA.sub hB
  have hins : DiffAt ℝ (fun s : ℝ => (s, T)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const T)
  have hP : MfDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) P 0 :=
    (hG.mdifferentiableAt one_ne_zero).comp 0 hins.mdifferentiableAt
  have hPc : DiffAt ℝ (c ∘ P) 0 := by
    simpa only [P, A, Function.comp_def] using hA.comp 0 hins
  have hs : HasDerivAt (fun s => F (s, T)) w 0 := hPc.hasDerivAt.sub hσc.hasDerivAt
  have hcurve := g.equation 0 g.zero_mem T htime
  have hvtime : HasDerivAt (c ∘ g.family 0) v T := by
    have htc := hcurve.hasMFDerivAt.mdifferentiableAt
    have hd := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := cotangentModel I)
      (I'' := 𝓘(ℝ, Phase E)) T hcG htc
    have he := congrArg (fun L => L (1 : ℝ)) hd
    rw [mfderiv_eq_fderiv] at he
    change deriv (c ∘ g.family 0) T =
      mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) c (g.family 0 T)
        (mfderiv 𝓘(ℝ, ℝ) (cotangentModel I) (g.family 0) T 1) at he
    rw [hcurve.hasMFDerivAt.mfderiv] at he
    change deriv (c ∘ g.family 0) T =
      mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) c (g.family 0 T)
        ((1 : ℝ) • X (g.family 0 T)) at he
    rw [one_smul] at he
    have hv : deriv (c ∘ g.family 0) T = v := he.trans
      (congrArg (fun q : Cotangent I M =>
        mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) c q (X q)) g.at_return)
    exact hv ▸ (hcG.comp T htc).differentiableAt.hasDerivAt
  have ht : HasDerivAt (fun t => F (0, t)) v T := hvtime.sub_const (c (σ 0))
  have hP0 : P 0 = z := g.at_return
  have hPa : P 0 ∈ c.source := hP0.symm ▸ hsrc
  have hL := g.liouville
  change curveLiouville I P = curveLiouville I σ - T * deriv (hamiltonian I ∘ σ) 0 at hL
  rw [curveLiouville_eq_coordinate I z hP hPa,
    curveLiouville_eq_coordinate I z hσM hsrc, hP0] at hL
  have hellw : ell w = -(T * deriv (hamiltonian I ∘ σ) 0) := by
    change (c z).2 ((deriv (c ∘ P) 0).1 - (deriv (c ∘ σ) 0).1) = _
    rw [map_sub]
    change theta (c z) (deriv (c ∘ P) 0) - theta (c z) (deriv (c ∘ σ) 0) = _
    linarith only [hL]
  have hwne : ell w ≠ 0 := by
    rw [hellw]
    exact neg_ne_zero.mpr (mul_ne_zero hT.ne' hE)
  have hz : z.2 ≠ 0 := by
    have hn := (hγ 0 (left_mem_Icc.mpr hT.le)).1
    change (σ 0).2 ≠ 0
    exact hγ0 ▸ hn
  have hzer : ell v = 0 := by
    have he := original_hamiltonian_liouville_zero I hX z hz
    rw [liouville_eq_coordinate I z z hsrc] at he
    exact he
  have hvne : v ≠ 0 := by
    intro hv
    apply hstat
    dsimp only [v, c] at hv
    rw [mfderiv_extChartAt_self] at hv
    change X (σ 0) = 0 at hv
    exact hv
  have hcol := fderiv_apply_eq_partial_columns hF hs ht
  have hinj : Injective (fderiv ℝ F (0, T)) := by
    intro u u' hu
    apply injective_two_columns_of_separating_form w v ell hwne hzer hvne
    exact (hcol u).symm.trans (hu.trans (hcol u'))
  have hFzero : F (0, T) = 0 := by
    dsimp only [F, A, B]
    rw [g.at_return, sub_self]
  have hcap : ∀ᶠ y in 𝓝 ((0 : ℝ), T),
      (∃ η : ℝ → Cotangent I M, η 0 = σ y.1 ∧ η y.2 = σ y.1 ∧
        isTrajectoryOn I X η (Icc (0 : ℝ) y.2)) → F y = F (0, T) := by
    filter_upwards [(g.isOpen_parameterDomain.prod isOpen_Ioo).mem_nhds hmem]
      with y hy hret
    obtain ⟨η, hη0, hηT, hη⟩ := hret
    have he := (g.represents y.2 hy.2 y.1 hy.1 η hη0 hη).symm.trans hηT
    change g.family y.1 y.2 = σ y.1 at he
    dsimp only [F, A, B]
    simp only [he, g.at_return, sub_self]
  obtain ⟨W, hWo, h0W, hWF⟩ := exists_open_inter_fiber_singleton hF hinj
  obtain ⟨N, hN, hNo, h0N⟩ := _root_.mem_nhds_iff.mp hcap
  refine ⟨W ∩ N, hWo.inter hNo, ⟨h0W, h0N⟩, ?_⟩
  intro s t hst _ht hret
  have hfiber : (s, t) ∈ W ∩ F ⁻¹' {F (0, T)} := ⟨hst.1, hN hst.2 hret⟩
  rw [hWF] at hfiber
  exact hfiber
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
namespace OMA.PeriodicObstruction
open OMA.S_mo_473763 OMA.CotangentChartAudit OMA.HamiltonianCritical
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E] [Hausdorff M]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
def originalPositiveReturnSet
    (X : Vector (cotangentModel I) (Cotangent I M))
    (σ : ℝ → Cotangent I M) (U : Set ℝ) : Set (ℝ × ℝ) :=
  {y | y.1 ∈ U ∧ 0 < y.2 ∧ ∃ γ : ℝ → Cotangent I M,
    γ 0 = σ y.1 ∧ γ y.2 = σ y.1 ∧ isTrajectoryOn I X γ (Icc 0 y.2)}
theorem isDiscrete_originalPositiveReturnSet_of_centered_isolation
    {X : Vector (cotangentModel I) (Cotangent I M)}
    {σ : ℝ → Cotangent I M} {U : Set ℝ}
    (hlocal : ∀ s₀ ∈ U, ∀ T : ℝ, 0 < T →
      (∃ γ : ℝ → Cotangent I M,
        γ 0 = σ s₀ ∧ γ T = σ s₀ ∧ isTrajectoryOn I X γ (Icc 0 T)) →
      ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (0, T) ∈ W ∧
        ∀ s t : ℝ, (s, t) ∈ W → 0 < t →
          (∃ η : ℝ → Cotangent I M,
            η 0 = σ (s₀ + s) ∧ η t = σ (s₀ + s) ∧
              isTrajectoryOn I X η (Icc 0 t)) → (s, t) = (0, T)) :
    IsDiscrete (originalPositiveReturnSet I X σ U) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro ⟨s₀, T⟩ ⟨hs₀, hT, hreturn⟩
  obtain ⟨W, hWo, hTW, hW⟩ := hlocal s₀ hs₀ T hT hreturn
  let shift : (ℝ × ℝ) → (ℝ × ℝ) := fun y => (y.1 - s₀, y.2)
  have hshift : Continuous shift :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  refine ⟨shift ⁻¹' W, hWo.preimage hshift, ?_⟩
  ext y
  constructor
  · rintro ⟨hyW, hyU, hyt, γ, hγ0, hγt, hγ⟩
    have hbase : s₀ + (y.1 - s₀) = y.1 := by ring
    have hyiso := hW (y.1 - s₀) y.2 hyW hyt
      ⟨γ, by simpa only [hbase] using hγ0, by simpa only [hbase] using hγt, hγ⟩
    apply mem_singleton_iff.mpr
    apply Prod.ext
    · exact sub_eq_zero.mp (congrArg Prod.fst hyiso)
    · have hsecond := congrArg (fun z : ℝ × ℝ => z.2) hyiso
      exact hsecond
  · rintro rfl
    refine ⟨?_, hs₀, hT, hreturn⟩
    change (s₀ - s₀, T) ∈ W
    simpa only [sub_self] using hTW
theorem not_periodicOrStationary_of_countable_returns
    {X : Vector (cotangentModel I) (Cotangent I M)}
    {σ : ℝ → Cotangent I M} {a b : ℝ} (hab : a < b)
    (hnz : ∀ s ∈ Ioo a b, (σ s).2 ≠ 0)
    (hstat : ∀ s ∈ Ioo a b, X (σ s) ≠ 0)
    (hcount : (originalPositiveReturnSet I X σ (Ioo a b)).Countable) :
    ¬ periodicOrStationary I X := by
  obtain ⟨s, hs, hnoreturn⟩ := exists_parameter_without_return_of_countable hcount hab
  intro hperiodic
  rcases hperiodic (σ s) (hnz s hs) with hzero | ⟨T, hT, γ, hγ0, hγT, hγ⟩
  · exact hstat s hs hzero
  · exact hnoreturn T ⟨hs, hT, γ, hγ0, hγT, hγ⟩
theorem contMDiffAt_shifted_arc
    {σ : ℝ → Cotangent I M} {s₀ : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 σ s₀) :
    ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 (fun s => σ (s₀ + s)) 0 := by
  have hshift : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ => s₀ + s) 0 :=
    (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
  exact hσ.comp_of_eq hshift (by simp)
theorem deriv_hamiltonian_shifted_arc (σ : ℝ → Cotangent I M) (s₀ : ℝ) :
    deriv (hamiltonian I ∘ (fun s : ℝ => σ (s₀ + s))) 0 =
      deriv (hamiltonian I ∘ σ) s₀ := by
  change deriv (fun s : ℝ => (hamiltonian I ∘ σ) (s₀ + s)) 0 = _
  simpa only [add_zero] using deriv_comp_const_add (hamiltonian I ∘ σ) s₀ (0 : ℝ)
def HasCenteredReturnIsolation
    (X : Vector (cotangentModel I) (Cotangent I M)) : Prop :=
  ∀ (σ γ : ℝ → Cotangent I M) (T : ℝ),
    ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 σ 0 →
    deriv (hamiltonian I ∘ σ) 0 ≠ 0 → X (σ 0) ≠ 0 → 0 < T →
    γ 0 = σ 0 → γ T = σ 0 → isTrajectoryOn I X γ (Icc 0 T) →
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (0, T) ∈ W ∧
      ∀ s t : ℝ, (s, t) ∈ W → 0 < t →
        (∃ η : ℝ → Cotangent I M,
          η 0 = σ s ∧ η t = σ s ∧ isTrajectoryOn I X η (Icc 0 t)) →
        (s, t) = (0, T)
theorem countable_originalPositiveReturnSet_of_centered_isolation
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hisolate : HasCenteredReturnIsolation I X)
    {σ : ℝ → Cotangent I M} {U : Set ℝ} (hU : IsOpen U)
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ) (cotangentModel I) 1 σ U)
    (henergy : ∀ s ∈ U, deriv (hamiltonian I ∘ σ) s ≠ 0)
    (hstat : ∀ s ∈ U, X (σ s) ≠ 0) :
    (originalPositiveReturnSet I X σ U).Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_originalPositiveReturnSet_of_centered_isolation I
  intro s₀ hs₀ T hT hreturn
  obtain ⟨γ, hγ0, hγT, hγ⟩ := hreturn
  let τ : ℝ → Cotangent I M := fun s => σ (s₀ + s)
  have hτ : ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 τ 0 :=
    contMDiffAt_shifted_arc I (hσ.contMDiffAt (hU.mem_nhds hs₀))
  have hτenergy : deriv (hamiltonian I ∘ τ) 0 ≠ 0 := by
    rw [deriv_hamiltonian_shifted_arc]
    exact henergy s₀ hs₀
  have hτstat : X (τ 0) ≠ 0 := by
    have transport (q : Cotangent I M) (heq : q = σ s₀) : X q ≠ 0 := by
      subst q
      exact hstat s₀ hs₀
    exact transport (τ 0) (by simp only [τ, add_zero])
  exact hisolate τ γ T hτ hτenergy hτstat hT
    (by simpa only [τ, add_zero] using hγ0)
    (by simpa only [τ, add_zero] using hγT) hγ
theorem not_periodicOrStationary_of_not_admits_and_centered_isolation
    [ConnectedSpace M]
    (hno : ¬ admitsEinsteinMetric I (M := M))
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hX : obeysHamiltonianEquation I X)
    (hisolate : HasCenteredReturnIsolation I X) :
    ¬ periodicOrStationary I X := by
  obtain ⟨σ, ε, hε, hσ, hregular⟩ :=
    exists_original_transverse_arc_of_not_admits I hno hX
  have hcount : (originalPositiveReturnSet I X σ (Ioo (-ε) ε)).Countable :=
    countable_originalPositiveReturnSet_of_centered_isolation I hisolate isOpen_Ioo
      (hσ.of_le (by simp)) (fun s hs => (hregular s hs).2.2.2)
      (fun s hs => (hregular s hs).2.1)
  exact not_periodicOrStationary_of_countable_returns I (by linarith)
    (fun s hs => (hregular s hs).1) (fun s hs => (hregular s hs).2.1) hcount
theorem original_hasCenteredReturnIsolation
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hX : obeysHamiltonianEquation I X) : HasCenteredReturnIsolation I X := by
  intro σ γ T hσ hE hstat hT hγ0 hγT hγ
  exact original_return_isolated I hX hσ hE hstat hT hγ0 hγT hγ
theorem not_periodicOrStationary_of_not_admits [ConnectedSpace M]
    (hno : ¬ admitsEinsteinMetric I (M := M))
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hX : obeysHamiltonianEquation I X) : ¬ periodicOrStationary I X :=
  not_periodicOrStationary_of_not_admits_and_centered_isolation I hno hX
    (original_hasCenteredReturnIsolation I hX)
omit [MetricBundle (fun q : M => Tan I q)]
    [SmoothMetric I ∞ E (fun q : M => Tan I q)] in
theorem not_hasPeriodicOrbitPropertyWithoutEinsteinMetric [ConnectedSpace M] :
    ¬ hasOrbitPropertyWithoutEinsteinMetric I (periodicOrStationary I (M := M)) := by
  rintro ⟨hno, g, hg, X, hX, hperiodic⟩
  letI : MetricBundle (fun q : M => Tan I q) := g
  letI : SmoothMetric I ∞ E (fun q : M => Tan I q) := hg
  exact not_periodicOrStationary_of_not_admits I hno hX hperiodic
end OMA.PeriodicObstruction
namespace OMA.PeriodicObstruction
open OMA.S_mo_473763
universe u v w
theorem not_periodicExample : ¬ periodicExample.{u, v, w} := by
  rintro ⟨F, K, N, hAdd, hSpace, hFinite, hTopK, J, hBoundary, hTopN,
    hChart, hManifold, hHausdorff, hConnected, hProperty⟩
  letI : NormedAdd F := hAdd
  letI : NSpace ℝ F := hSpace
  letI : FinDim ℝ F := hFinite
  letI : TopSpace K := hTopK
  letI : J.Boundaryless := hBoundary
  letI : TopSpace N := hTopN
  letI : ChartedSpace K N := hChart
  letI : IsManifold J ∞ N := hManifold
  letI : Hausdorff N := hHausdorff
  letI : ConnectedSpace N := hConnected
  exact not_hasPeriodicOrbitPropertyWithoutEinsteinMetric J (M := N) hProperty
end OMA.PeriodicObstruction
end
end
section
noncomputable section
open Filter ContinuousLinearMap
open scoped Topology ContDiff
namespace OMA.CanonicalImmersion
open OMA.S_mo_473763
variable {E F G : Type*}
  [NormedAdd E] [NSpace ℝ E]
  [NormedAdd F] [NSpace ℝ F]
  [NormedAdd G] [NSpace ℝ G]
theorem omega_of_liouville_pairing
    (B : G →L[ℝ] F →L[ℝ] ℝ)
    {f : Phase E → F} {g : Phase E → G} {x : Phase E}
    (hf : ContDiffAt ℝ 2 f x) (hg : DiffAt ℝ g x)
    (hθ : ∀ᶠ y in 𝓝 x, ∀ v : Phase E,
      B (g y) (fderiv ℝ f y v) = y.2 v.1)
    (u v : Phase E) :
    B (fderiv ℝ g x v) (fderiv ℝ f x u) -
        B (fderiv ℝ g x u) (fderiv ℝ f x v) = omega u v := by
  have hdf : DiffAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hid (a b : Phase E) :
      B (g x) (fderiv ℝ (fderiv ℝ f) x a b) +
        B (fderiv ℝ g x a) (fderiv ℝ f x b) = a.2 b.1 := by
    have hfun : (fun y => B (g y) (fderiv ℝ f y b)) =ᶠ[𝓝 x]
        (fun y : Phase E => y.2 b.1) :=
      hθ.mono (fun y hy => hy b)
    have hleft := B.hasFDerivAt_of_bilinear hg.hasFDerivAt
      (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const b x))
    let ell : Phase E →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ b.1).comp
        (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))
    have hright : HasFDeriv (fun y : Phase E => y.2 b.1) ell x :=
      ell.hasFDerivAt
    have heq := (hleft.congr_of_eventuallyEq hfun.symm).unique hright
    have heval := congrArg (fun L : Phase E →L[ℝ] ℝ => L a) heq
    simpa [ell] using heval
  have hsym := (hf.isSymmSndFDerivAt (by norm_num)).eq u v
  have huv := hid u v
  have hvu := hid v u
  rw [← hsym] at hvu
  change _ = v.2 u.1 - u.2 v.1
  linarith
end OMA.CanonicalImmersion
end
end
section
noncomputable section
open Bundle FiberBundle Set Filter Function ContinuousLinearMap
open scoped Manifold Topology ContDiff
namespace OMA.CanonicalImmersion
open OMA.S_mo_473763 OMA.CotangentChartAudit
variable {E H M F G : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [NormedAdd F] [NSpace ℝ F]
  [NormedAdd G] [NSpace ℝ G]
theorem fderiv_comp_mvfderiv
    {k : G → M} {f : M → F} {x : G}
    (hf : MfDiffAt I 𝓘(ℝ, F) f (k x))
    (hk : MfDiffAt 𝓘(ℝ, G) I k x) (v : G) :
    fderiv ℝ (f ∘ k) x v =
      mvfderiv I f (k x) (mfderiv 𝓘(ℝ, G) I k x v) := by
  have hd := mfderiv_comp x hf hk
  have he := congrArg
    (fun L : Tan 𝓘(ℝ, G) x →L[ℝ] Tan 𝓘(ℝ, F) (f (k x)) =>
      NormedSpace.fromTangentSpace (f (k x)) (L v)) hd
  rw [mfderiv_eq_fderiv] at he
  exact he
theorem liouville_pairing_in_chart
    (B : G →L[ℝ] F →L[ℝ] ℝ) {f : M → F} {g : Cotangent I M → G}
    (hf : MDifferentiable I 𝓘(ℝ, F) f)
    (hpair : ∀ (z : Cotangent I M) (v : Tan I z.1),
      B (g z) (mvfderiv I f z.1 v) = z.2 v)
    (a : Cotangent I M) {x : Phase E}
    (hx : x ∈ (extChartAt (cotangentModel I) a).target) (v : Phase E) :
    B (g ((extChartAt (cotangentModel I) a).symm x))
      (fderiv ℝ (fun y => f (((extChartAt (cotangentModel I) a).symm y).1)) x v) =
        x.2 v.1 := by
  let c := extChartAt (cotangentModel I) a
  let z := c.symm x
  have hci : MfDiffAt 𝓘(ℝ, Phase E) (cotangentModel I) c.symm x :=
    ((contMDiffOn_extChartAt_symm (I := cotangentModel I) (n := 1) a).contMDiffAt
      (extChartAt_target_mem_nhds' hx)).mdifferentiableAt one_ne_zero
  have hp : MfDiffAt (cotangentModel I) I (baseProj I) z :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := 1)).mdifferentiableAt one_ne_zero
  have hcomp := fderiv_comp_mvfderiv I (k := baseProj I ∘ c.symm)
    (x := x) (hf z.1) (hp.comp x hci) v
  have hproj := mfderiv_comp x hp hci
  change B (g z) (fderiv ℝ (f ∘ (baseProj I ∘ c.symm)) x v) = _
  rw [hcomp, hproj]
  change B (g z) (mvfderiv I f z.1
    (mfderiv (cotangentModel I) I (baseProj I) z
      (mfderiv 𝓘(ℝ, Phase E) (cotangentModel I) c.symm x v))) = _
  rw [hpair]
  have hθ := liouville_eq_coordinate I a z (c.map_target hx)
    (mfderiv 𝓘(ℝ, Phase E) (cotangentModel I) c.symm x v)
  have hinv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
    (I := cotangentModel I) (x := a) hx
  rw [(cotangentModel I).range_eq_univ, mfderivWithin_univ] at hinv
  have hinvv := congrArg (fun L => L v) hinv
  change mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) c z
      (mfderiv 𝓘(ℝ, Phase E) (cotangentModel I) c.symm x v) = v at hinvv
  change z.2 (mfderiv (cotangentModel I) I (baseProj I) z
    (mfderiv 𝓘(ℝ, Phase E) (cotangentModel I) c.symm x v)) = _ at hθ
  rw [hinvv, c.right_inv hx] at hθ
  exact hθ
theorem omega_in_chart
    (B : G →L[ℝ] F →L[ℝ] ℝ) {f : M → F} {g : Cotangent I M → G}
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hg : ContMDiff (cotangentModel I) 𝓘(ℝ, G) 1 g)
    (hpair : ∀ (z : Cotangent I M) (v : Tan I z.1),
      B (g z) (mvfderiv I f z.1 v) = z.2 v)
    (a : Cotangent I M) {x : Phase E}
    (hx : x ∈ (extChartAt (cotangentModel I) a).target) (u v : Phase E) :
    B (fderiv ℝ (g ∘ (extChartAt (cotangentModel I) a).symm) x v)
        (fderiv ℝ (fun y => f (((extChartAt (cotangentModel I) a).symm y).1)) x u) -
      B (fderiv ℝ (g ∘ (extChartAt (cotangentModel I) a).symm) x u)
        (fderiv ℝ (fun y => f (((extChartAt (cotangentModel I) a).symm y).1)) x v) =
      omega u v := by
  let c := extChartAt (cotangentModel I) a
  have hci : ContMDiffAt 𝓘(ℝ, Phase E) (cotangentModel I) 2 c.symm x :=
    (contMDiffOn_extChartAt_symm (I := cotangentModel I) (n := 2) a).contMDiffAt
      (extChartAt_target_mem_nhds' hx)
  have hp : ContMDiffAt (cotangentModel I) I 2 (baseProj I) (c.symm x) :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := 2)).contMDiffAt
  have hf' : ContDiffAt ℝ 2 (fun y => f ((c.symm y).1)) x :=
    ((hf _).comp x (hp.comp x hci)).contDiffAt
  have hg' : DiffAt ℝ (g ∘ c.symm) x :=
    (((hg _).comp x (hci.of_le (by norm_num))).mdifferentiableAt one_ne_zero).differentiableAt
  apply omega_of_liouville_pairing B hf' hg'
  filter_upwards [(isOpen_extChartAt_target a).mem_nhds hx] with y hy
  exact liouville_pairing_in_chart I B (hf.mdifferentiable (by norm_num)) hpair a hy
end OMA.CanonicalImmersion
end
end
section
noncomputable section
open Bundle Bornology Metric ContinuousLinearMap
open scoped Manifold ContDiff Bundle RealInnerProductSpace
end
end
section
noncomputable section
open Bundle Bornology Metric ContinuousLinearMap Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
end
end
section
noncomputable section
open Bundle Metric ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
end
end
section
noncomputable section
open Bundle FiberBundle Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology BigOperators
end
end
section
noncomputable section
open Bundle Set Filter Function ContinuousLinearMap
open scoped Manifold Topology ContDiff RealInnerProductSpace
end
end
section
noncomputable section
open Set Function ContinuousLinearMap
open scoped Manifold Topology ContDiff
namespace OMA.CanonicalImmersion
variable {E H M F : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [NormedAdd F] [NSpace ℝ F]
theorem fderiv_inverse_chart_apply
    {f : M → F} (a z : M) (hz : z ∈ (extChartAt I a).source)
    (hf : MfDiffAt I 𝓘(ℝ, F) f z) (v : Tan I z) :
    fderiv ℝ (f ∘ (extChartAt I a).symm) (extChartAt I a z)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I a) z v) = mvfderiv I f z v := by
  let c := extChartAt I a
  have ht : c z ∈ c.target := c.map_source hz
  have hi : MfDiffAt 𝓘(ℝ, E) I c.symm (c z) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := 1) a).contMDiffAt
      (extChartAt_target_mem_nhds' ht)).mdifferentiableAt one_ne_zero
  have hf' : MfDiffAt I 𝓘(ℝ, F) f (c.symm (c z)) := by
    simpa only [c.left_inv hz] using hf
  have hd := fderiv_comp_mvfderiv I (k := c.symm) (x := c z) hf' hi
    (mfderiv I 𝓘(ℝ, E) c z v)
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt
    (I := I) (x := a) ht
  rw [I.range_eq_univ, mfderivWithin_univ] at hinv
  change (mfderiv 𝓘(ℝ, E) I c.symm (c z)).comp
      (mfderiv I 𝓘(ℝ, E) c (c.symm (c z))) = clId ℝ _ at hinv
  rw [c.left_inv hz] at hd hinv
  have he := congrArg (fun L : Tan I z →L[ℝ] Tan I z => L v) hinv
  change mfderiv 𝓘(ℝ, E) I c.symm (c z) (mfderiv I 𝓘(ℝ, E) c z v) = v at he
  exact hd.trans (congrArg (fun w : Tan I z => mvfderiv I f z w) he)
end OMA.CanonicalImmersion
end
end
section
noncomputable section
open Function ContinuousLinearMap
open scoped Manifold ContDiff
end
end
section
noncomputable section
open Bundle Metric ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
end
end
section
noncomputable section
open Bundle Metric Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
end
end
section
noncomputable section
open Bundle FiberBundle Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
end
end
section
noncomputable section
open Set ContinuousLinearMap
open scoped RealInnerProductSpace
end
end
section
noncomputable section
open Bundle Set Filter Function ContinuousLinearMap
open scoped Manifold Topology ContDiff RealInnerProductSpace
end
end
section
noncomputable section
open Bundle FiberBundle Metric Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
end
end
section
noncomputable section
open Bundle FiberBundle Metric Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
end
end
section
noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped Manifold Topology ContDiff RealInnerProductSpace
namespace OMA.CanonicalImmersion
variable {E H M F : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [NormedAdd F] [NSpace ℝ F]
theorem deriv_comp_eq_mvfderiv
    {e : M → F} {γ : ℝ → M} {t : ℝ}
    (he : MfDiffAt I 𝓘(ℝ, F) e (γ t))
    (hγ : MfDiffAt 𝓘(ℝ, ℝ) I γ t) :
    deriv (e ∘ γ) t = mvfderiv I e (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
  exact fderiv_comp_mvfderiv I he hγ (1 : ℝ)
theorem mvfderiv_apply_transport {e : M → F} {p q : M}
    (h : p = q) (v : Tan I p) :
    mvfderiv I e q (h ▸ v) = mvfderiv I e p v := by
  cases h
  rfl
theorem isMIntegralCurve_of_injective_mvfderiv
    {e : M → F} {γ : ℝ → M}
    {X : (q : M) → Tan I q} {Y : F → F}
    (he : ∀ t, MfDiffAt I 𝓘(ℝ, F) e (γ t))
    (hγ : ∀ t, MfDiffAt 𝓘(ℝ, ℝ) I γ t)
    (hinj : ∀ t, Injective (mvfderiv I e (γ t)))
    (hX : ∀ t, mvfderiv I e (γ t) (X (γ t)) = Y (e (γ t)))
    (hODE : ∀ t, HasDerivAt (e ∘ γ) (Y (e (γ t))) t) :
    IsMIntegralCurve (I := I) γ X := by
  intro t
  have hv : mfderiv 𝓘(ℝ, ℝ) I γ t 1 = X (γ t) := by
    apply hinj t
    exact (deriv_comp_eq_mvfderiv I (he t) (hγ t)).symm.trans
      ((hODE t).deriv.trans (hX t).symm)
  apply (hγ t).hasMFDerivAt.congr_mfderiv
  apply clExt
  intro r
  change ℝ at r
  change mfderiv 𝓘(ℝ, ℝ) I γ t r = r • X (γ t)
  calc
    mfderiv 𝓘(ℝ, ℝ) I γ t r = mfderiv 𝓘(ℝ, ℝ) I γ t (r • (1 : ℝ)) := by
      rw [smul_eq_mul, mul_one]
    _ = r • mfderiv 𝓘(ℝ, ℝ) I γ t 1 :=
      (mfderiv 𝓘(ℝ, ℝ) I γ t).map_smul r 1
    _ = r • X (γ t) := congrArg (fun w : Tan I (γ t) => r • w) hv
end OMA.CanonicalImmersion
end
end
section
noncomputable section
open Bundle FiberBundle Metric Set ContinuousLinearMap
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
end
end
section
noncomputable section
open Bundle Set Filter Function
open scoped Manifold Topology ContDiff
end
end

theorem OMA.solution : OMA.R_mo_473763_R1.H1 :=
  OMA.PeriodicObstruction.not_periodicExample
