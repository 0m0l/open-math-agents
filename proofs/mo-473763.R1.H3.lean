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
end
end
section
noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped Topology
end
end
section
noncomputable section
open Set Metric Filter Asymptotics
open scoped Topology
end
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
end
noncomputable section
open Set Metric Filter
open scoped Topology
end
noncomputable section
open Set Metric Filter
open scoped Topology
end
noncomputable section
open Set Metric Filter
open scoped Topology
end
noncomputable section
open Set Metric Filter
open scoped Topology
end
noncomputable section
open Set
open scoped ContDiff
end
noncomputable section
open Set Metric Filter
open scoped Topology
end
end
section
noncomputable section
open ContinuousLinearMap
open scoped RealInnerProductSpace
namespace OMA.ProductHamiltonianODE
variable {E : Type*} [NormedAdd E] [InnerProductSpace ℝ E]
def speedSq (v : E) : ℝ := ⟪v, v⟫
def energy (v : E) (b : ℝ) : ℝ := speedSq v + b ^ 2
def hamiltonian (v : E) (b : ℝ) : ℝ := speedSq v / energy v b
def sphereCoefficient (v : E) (b : ℝ) : ℝ := 2 * b ^ 2 / (energy v b) ^ 2
def circleCoefficient (v : E) (b : ℝ) : ℝ := -2 * speedSq v * b / (energy v b) ^ 2
@[simp] theorem speedSq_eq_norm_sq (v : E) : speedSq v = ‖v‖ ^ 2 :=
  real_inner_self_eq_norm_sq v
theorem energy_pos {v : E} {b : ℝ} (h : v ≠ 0 ∨ b ≠ 0) : 0 < energy v b := by
  rw [energy, speedSq_eq_norm_sq]
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)) (sq_nonneg b)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg ‖v‖) (sq_pos_of_ne_zero h)
theorem hasDerivAt_hamiltonian
    {v : ℝ → E} {b : ℝ → ℝ} {v' : E} {b' t : ℝ}
    (hv : HasDerivAt v v' t) (hb : HasDerivAt b b' t)
    (hE : energy (v t) (b t) ≠ 0) :
    HasDerivAt (fun s => hamiltonian (v s) (b s))
      (sphereCoefficient (v t) (b t) * ⟪v t, v'⟫ +
        circleCoefficient (v t) (b t) * b') t := by
  have hA := hv.inner ℝ hv
  have hB := hb.pow 2
  have h := hA.div (hA.add hB) hE
  convert! h using 1
  dsimp [sphereCoefficient, circleCoefficient, energy, speedSq]
  rw [real_inner_comm v' (v t)]
  field_simp [hE]
  ring
theorem hasDerivAt_energy
    {v : ℝ → E} {b : ℝ → ℝ} {v' : E} {b' t : ℝ}
    (hv : HasDerivAt v v' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => energy (v s) (b s))
      (2 * ⟪v t, v'⟫ + 2 * b t * b') t := by
  convert! (hv.inner ℝ hv).add (hb.pow 2) using 1
  rw [real_inner_comm v' (v t)]
  ring
theorem hamiltonian_pairing (q v dq dv : E) (b db dθ : ℝ)
    (htangent : ⟪q, dq⟫ = 0) :
    ⟪sphereCoefficient v b • v, dv⟫ -
        ⟪(-(sphereCoefficient v b * speedSq v)) • q, dq⟫ +
        circleCoefficient v b * db - 0 * dθ =
      sphereCoefficient v b * ⟪v, dv⟫ + circleCoefficient v b * db := by
  simp [inner_smul_left, htangent]
theorem hasDerivAt_energy_zero
    {q v : ℝ → E} {b : ℝ → ℝ} {t : ℝ}
    (hv : HasDerivAt v
      ((-(sphereCoefficient (v t) (b t) * speedSq (v t))) • q t) t)
    (hb : HasDerivAt b 0 t)
    (htangent : ⟪q t, v t⟫ = 0) :
    HasDerivAt (fun s => energy (v s) (b s)) 0 t := by
  have h := hasDerivAt_energy hv hb
  have hvq : ⟪v t, q t⟫ = 0 := by rw [real_inner_comm]; exact htangent
  simpa [inner_smul_right, hvq] using h
def position (α r : ℝ) (q v : E) (t : ℝ) : E :=
  Real.cos (α * r * t) • q + (Real.sin (α * r * t) / r) • v
def velocity (α r : ℝ) (q v : E) (t : ℝ) : E :=
  (-(r * Real.sin (α * r * t))) • q + Real.cos (α * r * t) • v
@[simp] theorem position_zero (α r : ℝ) (q v : E) : position α r q v 0 = q := by
  simp [position]
@[simp] theorem velocity_zero (α r : ℝ) (q v : E) : velocity α r q v 0 = v := by
  simp [velocity]
theorem hasDerivAt_position (α r : ℝ) (q v : E) (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (position α r q v) (α • velocity α r q v t) t := by
  have hlin : HasDerivAt (fun s : ℝ => α * r * s) (α * r) t :=
    by simpa using (hasDerivAt_id t).const_mul (α * r)
  have h := (hlin.cos.smul_const q).add ((hlin.sin.div_const r).smul_const v)
  convert h using 1
  · rfl
  · dsimp [velocity]
    rw [smul_add, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> field_simp
theorem hasDerivAt_velocity (α r : ℝ) (q v : E) (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (velocity α r q v) ((-(α * r ^ 2)) • position α r q v t) t := by
  have hlin : HasDerivAt (fun s : ℝ => α * r * s) (α * r) t :=
    by simpa using (hasDerivAt_id t).const_mul (α * r)
  have h := (((hlin.sin.const_mul r).neg).smul_const q).add (hlin.cos.smul_const v)
  convert h using 1
  · rfl
  · dsimp [position]
    rw [smul_add, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> field_simp
end OMA.ProductHamiltonianODE
open Set
open scoped RealInnerProductSpace
namespace OMA.ProductHamiltonianODE
variable {E : Type*} [NormedAdd E] [InnerProductSpace ℝ E]
theorem position_inner_self (α r : ℝ) (q v : E) (hr : r ≠ 0)
    (hqq : ⟪q, q⟫ = 1) (hqv : ⟪q, v⟫ = 0) (hvv : ⟪v, v⟫ = r ^ 2) (t : ℝ) :
    ⟪position α r q v t, position α r q v t⟫ = 1 := by
  have hvq : ⟪v, q⟫ = 0 := by rw [real_inner_comm]; exact hqv
  have he : ⟪position α r q v t, position α r q v t⟫ =
      Real.cos (α * r * t) ^ 2 + Real.sin (α * r * t) ^ 2 := by
    simp only [position, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hqq, hqv, hvq, hvv]
    field_simp
    ring
  rw [he, Real.cos_sq_add_sin_sq]
theorem velocity_inner_self (α r : ℝ) (q v : E)
    (hqq : ⟪q, q⟫ = 1) (hqv : ⟪q, v⟫ = 0) (hvv : ⟪v, v⟫ = r ^ 2) (t : ℝ) :
    ⟪velocity α r q v t, velocity α r q v t⟫ = r ^ 2 := by
  have hvq : ⟪v, q⟫ = 0 := by rw [real_inner_comm]; exact hqv
  have he : ⟪velocity α r q v t, velocity α r q v t⟫ =
      r ^ 2 * (Real.sin (α * r * t) ^ 2 + Real.cos (α * r * t) ^ 2) := by
    simp only [velocity, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hqq, hqv, hvq, hvv]
    ring
  rw [he, Real.sin_sq_add_cos_sq, mul_one]
theorem position_inner_velocity (α r : ℝ) (q v : E) (hr : r ≠ 0)
    (hqq : ⟪q, q⟫ = 1) (hqv : ⟪q, v⟫ = 0) (hvv : ⟪v, v⟫ = r ^ 2) (t : ℝ) :
    ⟪position α r q v t, velocity α r q v t⟫ = 0 := by
  have hvq : ⟪v, q⟫ = 0 := by rw [real_inner_comm]; exact hqv
  simp only [position, velocity, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, hqq, hqv, hvq, hvv]
  field_simp
  ring
abbrev LiftedState (E : Type*) := (E × E) × (ℝ × ℝ)
def liftedCurve (q v : E) (θ b : ℝ) (t : ℝ) : LiftedState E :=
  ((position (sphereCoefficient v b) ‖v‖ q v t,
    velocity (sphereCoefficient v b) ‖v‖ q v t),
    (θ + circleCoefficient v b * t, b))
@[simp] theorem liftedCurve_zero (q v : E) (θ b : ℝ) :
    liftedCurve q v θ b 0 = ((q, v), (θ, b)) := by simp [liftedCurve]
end OMA.ProductHamiltonianODE
open Set
open scoped RealInnerProductSpace
namespace OMA.ProductHamiltonianODE
variable {E : Type*} [NormedAdd E] [InnerProductSpace ℝ E]
abbrev AmbientState (E : Type*) := (E × E) × (ℂ × ℝ)
end OMA.ProductHamiltonianODE
open Set
open scoped RealInnerProductSpace
namespace OMA.ProductHamiltonianODE
variable {E : Type*} [NormedAdd E] [InnerProductSpace ℝ E]
def circlePosition (β : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Real.cos (β * t) • z + Real.sin (β * t) • (Complex.I * z)
@[simp] theorem circlePosition_zero (β : ℝ) (z : ℂ) : circlePosition β z 0 = z := by
  simp [circlePosition]
def ambientCurve (q v : E) (z : ℂ) (b : ℝ) (t : ℝ) : AmbientState E :=
  ((position (sphereCoefficient v b) ‖v‖ q v t,
    velocity (sphereCoefficient v b) ‖v‖ q v t),
    (circlePosition (circleCoefficient v b) z t, b))
@[simp] theorem ambientCurve_zero (q v : E) (z : ℂ) (b : ℝ) :
    ambientCurve q v z b 0 = ((q, v), (z, b)) := by simp [ambientCurve]
end OMA.ProductHamiltonianODE
end
end
section
noncomputable section
open Bundle Bornology Metric
open scoped Manifold ContDiff Bundle RealInnerProductSpace
namespace OMA.SphereInducedMetric
abbrev Ambient (n : ℕ) := Euclidean ℝ (Fin (n + 1))
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Ambient n) 1
abbrev ModelVector (n : ℕ) := Euclidean ℝ (Fin n)
def inclusionDerivative (n : ℕ) (q : Sphere n) : Tan (𝓡 n) q →L[ℝ] Ambient n :=
  mvfderiv (𝓡 n) (Subtype.val : Sphere n → Ambient n) q
theorem inclusionDerivative_injective (n : ℕ) (q : Sphere n) :
    Function.Injective (inclusionDerivative n q) := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact injective_mvfderiv_subtypeVal_sphere q
def metricInner (n : ℕ) (q : Sphere n) :
    Tan (𝓡 n) q →L[ℝ] Tan (𝓡 n) q →L[ℝ] ℝ := by
  letI : NormedAdd (Tan (𝓡 n) q) :=
    inferInstanceAs (NormedAdd (ModelVector n))
  letI : NSpace ℝ (Tan (𝓡 n) q) :=
    inferInstanceAs (NSpace ℝ (ModelVector n))
  exact (innerSL ℝ : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ).bilinearComp
    (inclusionDerivative n q) (inclusionDerivative n q)
@[simp] theorem metricInner_apply (n : ℕ) (q : Sphere n) (v w : Tan (𝓡 n) q) :
    metricInner n q v w = ⟪inclusionDerivative n q v, inclusionDerivative n q w⟫ := rfl
end OMA.SphereInducedMetric
open Bundle Bornology Metric ContinuousLinearMap Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
open Bundle Metric ContinuousLinearMap
open scoped Manifold ContDiff Bundle RealInnerProductSpace
namespace OMA.SphereInducedMetric
theorem inclusionDerivative_orthogonal (n : ℕ) (q : Sphere n)
    (u : Tan (𝓡 n) q) : ⟪(q : Ambient n), inclusionDerivative n q u⟫ = 0 := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [← range_mvfderiv_subtypeVal (n := n) q]
  exact ⟨u, rfl⟩
end OMA.SphereInducedMetric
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
end
end
section
noncomputable section
open Set Filter Function Metric
open scoped Manifold Topology ContDiff Bundle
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
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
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
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Set
end
end
section
noncomputable section
open Set Filter Function
open scoped Manifold Topology
end
end
section
noncomputable section
open Set Metric Filter Function
open scoped Manifold Topology ContDiff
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
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Set Filter Function
open scoped Topology
end
end
section
noncomputable section
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
end
end
section
noncomputable section
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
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
namespace OMA.ProductInducedMetric
abbrev Sphere := SphereInducedMetric.Sphere
abbrev Ambient := SphereInducedMetric.Ambient
abbrev Base (m n : ℕ) := Sphere m × Sphere n
abbrev ModelVector (m n : ℕ) := SphereInducedMetric.ModelVector m × SphereInducedMetric.ModelVector n
abbrev model (m n : ℕ) := (𝓡 m).prod (𝓡 n)
def inclusion₁ (m n : ℕ) : Base m n → Ambient m := fun q => q.1
def inclusion₂ (m n : ℕ) : Base m n → Ambient n := fun q => q.2
theorem inclusion₁_contMDiff (m n : ℕ) :
    ContMDiff (model m n) 𝓘(ℝ, Ambient m) ω (inclusion₁ m n) := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  exact contMDiff_coe_sphere.comp contMDiff_fst
theorem inclusion₂_contMDiff (m n : ℕ) :
    ContMDiff (model m n) 𝓘(ℝ, Ambient n) ω (inclusion₂ m n) := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact contMDiff_coe_sphere.comp contMDiff_snd
def inclusionDerivative₁ (m n : ℕ) (q : Base m n) :
    Tan (model m n) q →L[ℝ] Ambient m := mvfderiv (model m n) (inclusion₁ m n) q
def inclusionDerivative₂ (m n : ℕ) (q : Base m n) :
    Tan (model m n) q →L[ℝ] Ambient n := mvfderiv (model m n) (inclusion₂ m n) q
theorem inclusionDerivative₁_apply (m n : ℕ) (q : Base m n)
    (v : Tan (model m n) q) :
    inclusionDerivative₁ m n q v = SphereInducedMetric.inclusionDerivative m q.1 v.1 := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  have hi := (contMDiff_coe_sphere (n := m) (m := ∞) q.1).mdifferentiableAt (by simp)
  have h := hi.hasMFDerivAt.comp q
    (mdifferentiableAt_fst (I := 𝓡 m) (I' := 𝓡 n)).hasMFDerivAt
  have he := congrArg (fun D : Tan (model m n) q →L[ℝ]
      Tan 𝓘(ℝ, Ambient m) (q.1 : Ambient m) =>
    NormedSpace.fromTangentSpace (q.1 : Ambient m) (D v)) h.mfderiv
  simp only [mfderiv_fst] at he
  convert! he using 1
theorem inclusionDerivative₂_apply (m n : ℕ) (q : Base m n)
    (v : Tan (model m n) q) :
    inclusionDerivative₂ m n q v = SphereInducedMetric.inclusionDerivative n q.2 v.2 := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hi := (contMDiff_coe_sphere (n := n) (m := ∞) q.2).mdifferentiableAt (by simp)
  have h := hi.hasMFDerivAt.comp q
    (mdifferentiableAt_snd (I := 𝓡 m) (I' := 𝓡 n)).hasMFDerivAt
  have he := congrArg (fun D : Tan (model m n) q →L[ℝ]
      Tan 𝓘(ℝ, Ambient n) (q.2 : Ambient n) =>
    NormedSpace.fromTangentSpace (q.2 : Ambient n) (D v)) h.mfderiv
  simp only [mfderiv_snd] at he
  convert! he using 1
def inclusionDerivative (m n : ℕ) (q : Base m n) :
    Tan (model m n) q →L[ℝ] Ambient m × Ambient n :=
  (inclusionDerivative₁ m n q).prod (inclusionDerivative₂ m n q)
theorem inclusionDerivative_injective (m n : ℕ) (q : Base m n) :
    Function.Injective (inclusionDerivative m n q) := by
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [inclusionDerivative, ContinuousLinearMap.prod_apply,
    inclusionDerivative₁_apply, inclusionDerivative₂_apply] at h₁ h₂
  exact Prod.ext (SphereInducedMetric.inclusionDerivative_injective m q.1 h₁)
    (SphereInducedMetric.inclusionDerivative_injective n q.2 h₂)
def metricInner (m n : ℕ) (q : Base m n) :
    Tan (model m n) q →L[ℝ] Tan (model m n) q →L[ℝ] ℝ := by
  let : NormedAdd (Tan (model m n) q) :=
    inferInstanceAs (NormedAdd (ModelVector m n))
  let : NSpace ℝ (Tan (model m n) q) :=
    inferInstanceAs (NSpace ℝ (ModelVector m n))
  exact (innerSL ℝ : Ambient m →L[ℝ] Ambient m →L[ℝ] ℝ).bilinearComp
      (inclusionDerivative₁ m n q) (inclusionDerivative₁ m n q) +
    (innerSL ℝ : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ).bilinearComp
      (inclusionDerivative₂ m n q) (inclusionDerivative₂ m n q)
@[simp] theorem metricInner_apply (m n : ℕ) (q : Base m n)
    (v w : Tan (model m n) q) :
    metricInner m n q v w =
      ⟪inclusionDerivative₁ m n q v, inclusionDerivative₁ m n q w⟫ +
      ⟪inclusionDerivative₂ m n q v, inclusionDerivative₂ m n q w⟫ := rfl
theorem metricInner_eq_sum (m n : ℕ) (q : Base m n)
    (v w : Tan (model m n) q) :
    metricInner m n q v w = SphereInducedMetric.metricInner m q.1 v.1 w.1 +
      SphereInducedMetric.metricInner n q.2 v.2 w.2 := by
  simp only [metricInner_apply, inclusionDerivative₁_apply, inclusionDerivative₂_apply]
  rfl
theorem metricInner_pos (m n : ℕ) (q : Base m n)
    (v : Tan (model m n) q) (hv : v ≠ 0) : 0 < metricInner m n q v v := by
  have hne : inclusionDerivative m n q v ≠ 0 := by
    intro h
    apply hv
    apply inclusionDerivative_injective m n q
    simpa using h
  rw [metricInner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  by_contra h
  have h₁ : inclusionDerivative₁ m n q v = 0 := norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖inclusionDerivative₂ m n q v‖,
      norm_nonneg (inclusionDerivative₁ m n q v)])
  have h₂ : inclusionDerivative₂ m n q v = 0 := norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖inclusionDerivative₁ m n q v‖,
      norm_nonneg (inclusionDerivative₂ m n q v)])
  apply hne
  simp [inclusionDerivative, h₁, h₂]
theorem metricInner_isVonNBounded (m n : ℕ) (q : Base m n) :
    IsVonNBounded ℝ {v : Tan (model m n) q | metricInner m n q v v < 1} := by
  let : NormedAdd (Tan (model m n) q) :=
    inferInstanceAs (NormedAdd (ModelVector m n))
  let : NSpace ℝ (Tan (model m n) q) :=
    inferInstanceAs (NSpace ℝ (ModelVector m n))
  let : FinDim ℝ (Tan (model m n) q) :=
    inferInstanceAs (FinDim ℝ (ModelVector m n))
  obtain ⟨K, hKpos, hK⟩ := (inclusionDerivative m n q).toLinearMap.injective_iff_antilipschitz.mp
    (inclusionDerivative_injective m n q)
  apply NormedSpace.isVonNBounded_of_isBounded ℝ
  apply (hK.isBounded_preimage (Metric.isBounded_ball
    (x := (0 : Ambient m × Ambient n)) (r := 1))).subset
  intro v hv
  change dist (inclusionDerivative m n q v) 0 < 1
  rw [dist_zero_right, Prod.norm_def, max_lt_iff]
  have hsum : ‖inclusionDerivative₁ m n q v‖ ^ 2 +
      ‖inclusionDerivative₂ m n q v‖ ^ 2 < 1 := by
    simpa only [Set.mem_ofPred_eq, metricInner_apply, real_inner_self_eq_norm_sq] using hv
  change ‖inclusionDerivative₁ m n q v‖ < 1 ∧ ‖inclusionDerivative₂ m n q v‖ < 1
  constructor
  · nlinarith [sq_nonneg ‖inclusionDerivative₂ m n q v‖]
  · nlinarith [sq_nonneg ‖inclusionDerivative₁ m n q v‖]
def productRiemannianMetric (m n : ℕ) :
    RiemannianMetric (fun q : Base m n => Tan (model m n) q) where
  inner := metricInner m n
  symm q v w := by simp only [metricInner_apply, real_inner_comm]
  pos := metricInner_pos m n
  continuousAt q := by
    change ContAt (fun v =>
      ⟪inclusionDerivative₁ m n q v, inclusionDerivative₁ m n q v⟫ +
      ⟪inclusionDerivative₂ m n q v, inclusionDerivative₂ m n q v⟫) 0
    exact (((inclusionDerivative₁ m n q).continuous.inner (inclusionDerivative₁ m n q).continuous).add
      ((inclusionDerivative₂ m n q).continuous.inner (inclusionDerivative₂ m n q).continuous)).continuousAt
  isVonNBounded := metricInner_isVonNBounded m n
abbrev productRiemannianBundle (m n : ℕ) :
    MetricBundle (fun q : Base m n => Tan (model m n) q) :=
  ⟨productRiemannianMetric m n⟩
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle Bornology Metric ContinuousLinearMap Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
def derivativeCoordinates₁ (m n : ℕ) (q : Base m n) :
    Base m n → ModelVector m n →L[ℝ] Ambient m :=
  inTangentCoordinates (model m n) 𝓘(ℝ, Ambient m) id (inclusion₁ m n)
    (mfderiv (model m n) 𝓘(ℝ, Ambient m) (inclusion₁ m n)) q
def derivativeCoordinates₂ (m n : ℕ) (q : Base m n) :
    Base m n → ModelVector m n →L[ℝ] Ambient n :=
  inTangentCoordinates (model m n) 𝓘(ℝ, Ambient n) id (inclusion₂ m n)
    (mfderiv (model m n) 𝓘(ℝ, Ambient n) (inclusion₂ m n)) q
theorem derivativeCoordinates₁_smooth (m n : ℕ) (q : Base m n) :
    ContMDiffAt (model m n) 𝓘(ℝ, ModelVector m n →L[ℝ] Ambient m) ∞
      (derivativeCoordinates₁ m n q) q := by
  exact (inclusion₁_contMDiff m n q).mfderiv_const (m := ∞) (by simp)
theorem derivativeCoordinates₂_smooth (m n : ℕ) (q : Base m n) :
    ContMDiffAt (model m n) 𝓘(ℝ, ModelVector m n →L[ℝ] Ambient n) ∞
      (derivativeCoordinates₂ m n q) q := by
  exact (inclusion₂_contMDiff m n q).mfderiv_const (m := ∞) (by simp)
theorem derivativeCoordinates₁_apply (m n : ℕ) (q p : Base m n) (v : ModelVector m n) :
    derivativeCoordinates₁ m n q p v = inclusionDerivative₁ m n p
      ((trivializationAt (ModelVector m n) (Tan (model m n)) q).symmL ℝ p v) := by
  simp [derivativeCoordinates₁, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    inclusionDerivative₁, mvfderiv]
  rfl
theorem derivativeCoordinates₂_apply (m n : ℕ) (q p : Base m n) (v : ModelVector m n) :
    derivativeCoordinates₂ m n q p v = inclusionDerivative₂ m n p
      ((trivializationAt (ModelVector m n) (Tan (model m n)) q).symmL ℝ p v) := by
  simp [derivativeCoordinates₂, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    inclusionDerivative₂, mvfderiv]
  rfl
def gram {E F : Type*} [NormedAdd E] [NSpace ℝ E]
    [NormedAdd F] [InnerProductSpace ℝ F] (L : E →L[ℝ] F) :
    E →L[ℝ] E →L[ℝ] ℝ := (L.precomp ℝ).comp ((innerSL ℝ).comp L)
@[simp] theorem gram_apply {E F : Type*} [NormedAdd E] [NSpace ℝ E]
    [NormedAdd F] [InnerProductSpace ℝ F] (L : E →L[ℝ] F) (v w : E) :
    gram L v w = ⟪L v, L w⟫ := rfl
theorem gram_contMDiffAt {m n : ℕ} {F : Type*} [NormedAdd F] [InnerProductSpace ℝ F]
    {q : Base m n} {L : Base m n → ModelVector m n →L[ℝ] F}
    (hL : ContMDiffAt (model m n) 𝓘(ℝ, ModelVector m n →L[ℝ] F) ∞ L q) :
    ContMDiffAt (model m n) 𝓘(ℝ, ModelVector m n →L[ℝ] ModelVector m n →L[ℝ] ℝ) ∞
      (fun p => gram (L p)) q := by
  let Linner : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  have hP : ContMDiffAt (model m n)
      𝓘(ℝ, (F →L[ℝ] ℝ) →L[ℝ] (ModelVector m n →L[ℝ] ℝ)) ∞
      (fun p => (L p).precomp ℝ) q := hL.clm_precomp
  have hI : ContMDiffAt (model m n) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞
      (fun _ : Base m n => Linner) q := contMDiffAt_const
  exact hP.clm_comp (hI.clm_comp hL)
theorem metricInner_coordinates (m n : ℕ) (q p : Base m n)
    (hp : p ∈ (trivializationAt (ModelVector m n) (Tan (model m n)) q).baseSet) :
    inCoordinates (ModelVector m n) (Tan (model m n))
      (ModelVector m n →L[ℝ] ℝ) (fun x => Tan (model m n) x →L[ℝ] ℝ)
      q p q p (metricInner m n p) =
      gram (derivativeCoordinates₁ m n q p) + gram (derivativeCoordinates₂ m n q p) := by
  apply clExt
  intro v
  apply clExt
  intro w
  rw [inCoordinates_apply_eq₂ hp hp (by simp)]
  simp only [ContinuousLinearMap.add_apply, metricInner_apply, gram_apply,
    derivativeCoordinates₁_apply, derivativeCoordinates₂_apply]
  simp
  have hv := Trivialization.symmL_apply (R := ℝ)
    (trivializationAt (ModelVector m n) (Tan (model m n)) q) hp v
  have hw := Trivialization.symmL_apply (R := ℝ)
    (trivializationAt (ModelVector m n) (Tan (model m n)) q) hp w
  exact congrArg₂ (fun a b : Tan (model m n) p => metricInner m n p a b) hv.symm hw.symm
theorem metricInner_contMDiff (m n : ℕ) :
    ContMDiff (model m n)
      ((model m n).prod 𝓘(ℝ, ModelVector m n →L[ℝ] ModelVector m n →L[ℝ] ℝ)) ∞
      (fun q : Base m n => TotalSpace.mk' (ModelVector m n →L[ℝ] ModelVector m n →L[ℝ] ℝ)
        q (metricInner m n q)) := by
  intro q
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have h₁ := gram_contMDiffAt (derivativeCoordinates₁_smooth m n q)
  have h₂ := gram_contMDiffAt (derivativeCoordinates₂_smooth m n q)
  apply (h₁.add h₂).congr_of_eventuallyEq
  filter_upwards [(trivializationAt (ModelVector m n) (Tan (model m n)) q).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' q)] with p hp
  exact metricInner_coordinates m n q p hp
theorem productRiemannianBundle_smooth (m n : ℕ) :
    letI := productRiemannianBundle m n
    SmoothMetric (model m n) ∞ (ModelVector m n)
      (fun q : Base m n => Tan (model m n) q) := by
  let := productRiemannianBundle m n
  exact ⟨metricInner m n, metricInner_contMDiff m n, fun _ _ _ => rfl⟩
theorem product_inner_eq (m n : ℕ) (q : Base m n)
    (v w : Tan (model m n) q) :
    letI := productRiemannianBundle m n
    inner ℝ v w = metricInner m n q v w := rfl
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle Metric ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
variable {F : Type*} [NormedAdd F] [InnerProductSpace ℝ F]
theorem contMDiffAt_mvfderiv_apply_ambient (m n : ℕ)
    {f : Base m n → F} {X : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hf : ContMDiffAt (model m n) 𝓘(ℝ, F) ∞ f q)
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q) :
    ContMDiffAt (model m n) 𝓘(ℝ, F) ∞
      (fun p => mvfderiv (model m n) f p (X p)) q := by
  have hd := ContMDiffAt.clm_apply_of_inCoordinates
    (hf.mfderiv_const (m := ∞) (by simp)) hX hf
  have hs := (contMDiffAt_totalSpace.mp hd).2
  convert! hs using 1
  ext p
  simp [mvfderiv, NormedSpace.fromTangentSpace]
  rfl
theorem mvfderiv_clm_apply (m n : ℕ) (L : F →L[ℝ] ℝ)
    {f : Base m n → F} {q : Base m n}
    (hf : MfDiffAt (model m n) 𝓘(ℝ, F) f q)
    (u : Tan (model m n) q) :
    mvfderiv (model m n) (fun p => L (f p)) q u = L (mvfderiv (model m n) f q u) := by
  have h := L.hasFDerivAt.hasMFDerivAt.comp q hf.hasMFDerivAt
  have he := congrArg (fun D : Tan (model m n) q →L[ℝ] Tan 𝓘(ℝ) (L (f q)) =>
    NormedSpace.fromTangentSpace (L (f q)) (D u)) h.mfderiv
  convert! he using 1
theorem mvfderiv_inner_apply (m n : ℕ) {f g : Base m n → F} {q : Base m n}
    (hf : MfDiffAt (model m n) 𝓘(ℝ, F) f q)
    (hg : MfDiffAt (model m n) 𝓘(ℝ, F) g q)
    (u : Tan (model m n) q) :
    mvfderiv (model m n) (fun p => ⟪f p, g p⟫) q u =
      ⟪f q, mvfderiv (model m n) g q u⟫ + ⟪mvfderiv (model m n) f q u, g q⟫ := by
  have hinner := (hasFDerivAt_fst (𝕜 := ℝ) (p := (f q, g q))).inner ℝ
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (f q, g q)))
  have h := hinner.hasMFDerivAt.comp q (hf.hasMFDerivAt.prodMk hg.hasMFDerivAt)
  have he := congrArg (fun L : Tan (model m n) q →L[ℝ] Tan 𝓘(ℝ) ⟪f q, g q⟫ =>
    NormedSpace.fromTangentSpace ⟪f q, g q⟫ (L u)) h.mfderiv
  convert! he using 1
theorem contMDiffAt_inner_ambient (m n : ℕ) {f g : Base m n → F} {q : Base m n}
    (hf : ContMDiffAt (model m n) 𝓘(ℝ, F) ∞ f q)
    (hg : ContMDiffAt (model m n) 𝓘(ℝ, F) ∞ g q) :
    ContMDiffAt (model m n) 𝓘(ℝ) ∞ (fun p => ⟪f p, g p⟫) q := by
  have hi : ContDiff ℝ ∞ (fun v : F × F => ⟪v.1, v.2⟫) :=
    contDiff_fst.inner ℝ contDiff_snd
  exact hi.contDiffAt.contMDiffAt.comp q (hf.prodMk_space hg)
theorem mvfderiv_eq_of_eventuallyEq_ambient (m n : ℕ)
    {f g : Base m n → F} {q : Base m n}
    (h : f =ᶠ[𝓝 q] g) : mvfderiv (model m n) f q = mvfderiv (model m n) g q := by
  unfold mvfderiv
  rw [h.eq_of_nhds, h.mfderiv_eq]
theorem mvfderiv_mlieBracket_ambient (m n : ℕ)
    {f : Base m n → F} {X Y : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hf : ContMDiffAt (model m n) 𝓘(ℝ, F) ∞ f q)
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    mvfderiv (model m n) f q (mlieBracket (model m n) X Y q) =
      mvfderiv (model m n) (fun p => mvfderiv (model m n) f p (Y p)) q (X q) -
        mvfderiv (model m n) (fun p => mvfderiv (model m n) f p (X p)) q (Y q) := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  have hfnear : ∀ᶠ p in 𝓝 q, MfDiffAt (model m n) 𝓘(ℝ, F) f p := by
    have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
      (hf.of_le (by simp))
    exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
  have hDX := contMDiffAt_mvfderiv_apply_ambient m n hf hX
  have hDY := contMDiffAt_mvfderiv_apply_ambient m n hf hY
  apply ext_inner_left ℝ
  intro w
  let L : F →L[ℝ] ℝ := innerSL ℝ w
  have hscalar := S_mo_473763.mvfderiv_mlieBracket (model m n)
    (L.contMDiffAt.comp q hf) hX hY
  simp only [Function.comp_def] at hscalar
  have heX : (fun p => mvfderiv (model m n) (fun r => L (f r)) p (X p)) =ᶠ[𝓝 q]
      (fun p => L (mvfderiv (model m n) f p (X p))) := by
    filter_upwards [hfnear] with p hp
    exact mvfderiv_clm_apply m n L hp (X p)
  have heY : (fun p => mvfderiv (model m n) (fun r => L (f r)) p (Y p)) =ᶠ[𝓝 q]
      (fun p => L (mvfderiv (model m n) f p (Y p))) := by
    filter_upwards [hfnear] with p hp
    exact mvfderiv_clm_apply m n L hp (Y p)
  rw [S_mo_473763.mvfderiv_eq_of_eventuallyEq (model m n) heX,
    S_mo_473763.mvfderiv_eq_of_eventuallyEq (model m n) heY,
    mvfderiv_clm_apply m n L (hf.mdifferentiableAt (by simp)),
    mvfderiv_clm_apply m n L (hDY.mdifferentiableAt (by simp)),
    mvfderiv_clm_apply m n L (hDX.mdifferentiableAt (by simp))] at hscalar
  simpa only [L, innerSL_apply_apply, inner_sub_right] using hscalar
theorem ambientLift₁_contMDiffAt (m n : ℕ)
    {Y : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    ContMDiffAt (model m n) 𝓘(ℝ, Ambient m) ∞
      (fun p => inclusionDerivative₁ m n p (Y p)) q :=
  contMDiffAt_mvfderiv_apply_ambient m n ((inclusion₁_contMDiff m n q).of_le le_top) hY
theorem ambientLift₂_contMDiffAt (m n : ℕ)
    {Y : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    ContMDiffAt (model m n) 𝓘(ℝ, Ambient n) ∞
      (fun p => inclusionDerivative₂ m n p (Y p)) q :=
  contMDiffAt_mvfderiv_apply_ambient m n ((inclusion₂_contMDiff m n q).of_le le_top) hY
theorem inclusionDerivative₁_orthogonal (m n : ℕ) (q : Base m n)
    (u : Tan (model m n) q) : ⟪(q.1 : Ambient m), inclusionDerivative₁ m n q u⟫ = 0 := by
  rw [inclusionDerivative₁_apply]
  exact SphereInducedMetric.inclusionDerivative_orthogonal m q.1 u.1
theorem inclusionDerivative₂_orthogonal (m n : ℕ) (q : Base m n)
    (u : Tan (model m n) q) : ⟪(q.2 : Ambient n), inclusionDerivative₂ m n q u⟫ = 0 := by
  rw [inclusionDerivative₂_apply]
  exact SphereInducedMetric.inclusionDerivative_orthogonal n q.2 u.2
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle FiberBundle Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology BigOperators
namespace OMA.ProductInducedMetric
abbrev AmbientPhase (m n : ℕ) := (Ambient m × Ambient m) × (Ambient n × Ambient n)
def sharp (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    Tan (model m n) z.1 := by
  let := productRiemannianBundle m n
  exact RicciRegularity.metricDual (model m n) z
def momentum₁ (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n)) : Ambient m :=
  inclusionDerivative₁ m n z.1 (sharp m n z)
def momentum₂ (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n)) : Ambient n :=
  inclusionDerivative₂ m n z.1 (sharp m n z)
def cotangentEmbedding (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    AmbientPhase m n :=
  (((z.1.1 : Ambient m), momentum₁ m n z), ((z.1.2 : Ambient n), momentum₂ m n z))
theorem sharp_inner (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n))
    (v : Tan (model m n) z.1) :
    letI := productRiemannianBundle m n
    inner ℝ (sharp m n z) v = z.2 v := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  exact RicciRegularity.metricDual_inner (model m n) z v
theorem sharp_ne_zero_iff (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    sharp m n z ≠ 0 ↔ z.2 ≠ 0 := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  exact RicciRegularity.metricDual_ne_zero_iff (model m n) z
theorem covector_eq_ambient_pairing (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n))
    (v : Tan (model m n) z.1) :
    z.2 v = ⟪momentum₁ m n z, inclusionDerivative₁ m n z.1 v⟫ +
      ⟪momentum₂ m n z, inclusionDerivative₂ m n z.1 v⟫ := by
  let := productRiemannianBundle m n
  rw [← sharp_inner m n z v, product_inner_eq]
  rfl
theorem momentum₁_contMDiffAt (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ContMDiffAt (S_mo_473763.cotangentModel (model m n)) 𝓘(ℝ, Ambient m) ∞
      (momentum₁ m n) z := by
  classical
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  let e := trivializationAt (ModelVector m n) (Tan (model m n) : Base m n → Type _) z.1
  let b := Module.Basis.ofVectorSpace ℝ (ModelVector m n)
  let S := e.localFrame b
  have hS : IsLocalFrameOn (model m n) (ModelVector m n) ∞ S e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet (model m n) ∞ b
  have hq : z.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z.1
  have hproj : ContMDiffAt (S_mo_473763.cotangentModel (model m n)) (model m n) ∞
      (fun w : S_mo_473763.Cotangent (model m n) (Base m n) => w.1) z :=
    (contMDiff_proj (fun q : Base m n =>
      Tan (model m n) q →L[ℝ] Bundle.Trivial (Base m n) ℝ q)
      (IB := model m n) (n := ∞)).contMDiffAt
  have hs : ContMDiffAt (S_mo_473763.cotangentModel (model m n)) 𝓘(ℝ, Ambient m) ∞
      (fun w => ∑ i, RicciRegularity.metricDualCoeff (model m n) S w i •
        inclusionDerivative₁ m n w.1 (S i w.1)) z := by
    apply ContMDiffAt.sum
    intro i _
    exact (RicciRegularity.contMDiffAt_metricDualCoeff (model m n) hS e.open_baseSet hq i).smul
      ((ambientLift₁_contMDiffAt m n (hS.contMDiffAt e.open_baseSet hq i)).comp z hproj)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hproj.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hq)] with w hw
  change inclusionDerivative₁ m n w.1 (RicciRegularity.metricDual (model m n) w) = _
  rw [RicciRegularity.metricDual_eq_sum (model m n) hS hw]
  simp only [map_sum, map_smul]
theorem momentum₂_contMDiffAt (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ContMDiffAt (S_mo_473763.cotangentModel (model m n)) 𝓘(ℝ, Ambient n) ∞
      (momentum₂ m n) z := by
  classical
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  let e := trivializationAt (ModelVector m n) (Tan (model m n) : Base m n → Type _) z.1
  let b := Module.Basis.ofVectorSpace ℝ (ModelVector m n)
  let S := e.localFrame b
  have hS : IsLocalFrameOn (model m n) (ModelVector m n) ∞ S e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet (model m n) ∞ b
  have hq : z.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z.1
  have hproj : ContMDiffAt (S_mo_473763.cotangentModel (model m n)) (model m n) ∞
      (fun w : S_mo_473763.Cotangent (model m n) (Base m n) => w.1) z :=
    (contMDiff_proj (fun q : Base m n =>
      Tan (model m n) q →L[ℝ] Bundle.Trivial (Base m n) ℝ q)
      (IB := model m n) (n := ∞)).contMDiffAt
  have hs : ContMDiffAt (S_mo_473763.cotangentModel (model m n)) 𝓘(ℝ, Ambient n) ∞
      (fun w => ∑ i, RicciRegularity.metricDualCoeff (model m n) S w i •
        inclusionDerivative₂ m n w.1 (S i w.1)) z := by
    apply ContMDiffAt.sum
    intro i _
    exact (RicciRegularity.contMDiffAt_metricDualCoeff (model m n) hS e.open_baseSet hq i).smul
      ((ambientLift₂_contMDiffAt m n (hS.contMDiffAt e.open_baseSet hq i)).comp z hproj)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hproj.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hq)] with w hw
  change inclusionDerivative₂ m n w.1 (RicciRegularity.metricDual (model m n) w) = _
  rw [RicciRegularity.metricDual_eq_sum (model m n) hS hw]
  simp only [map_sum, map_smul]
theorem cotangentEmbedding_contMDiff (m n : ℕ) :
    ContMDiff (S_mo_473763.cotangentModel (model m n)) 𝓘(ℝ, AmbientPhase m n) ∞
      (cotangentEmbedding m n) := by
  intro z
  have hproj : ContMDiffAt (S_mo_473763.cotangentModel (model m n)) (model m n) ∞
      (fun w : S_mo_473763.Cotangent (model m n) (Base m n) => w.1) z :=
    (contMDiff_proj (fun q : Base m n =>
      Tan (model m n) q →L[ℝ] Bundle.Trivial (Base m n) ℝ q)
      (IB := model m n) (n := ∞)).contMDiffAt
  have h₁ := ((inclusion₁_contMDiff m n z.1).of_le (show ∞ ≤ ω from le_top)).comp z hproj
  have h₂ := ((inclusion₂_contMDiff m n z.1).of_le (show ∞ ≤ ω from le_top)).comp z hproj
  exact (h₁.prodMk_space (momentum₁_contMDiffAt m n z)).prodMk_space
    (h₂.prodMk_space (momentum₂_contMDiffAt m n z))
theorem cotangentEmbedding_constraints (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ‖(cotangentEmbedding m n z).1.1‖ = 1 ∧
    ⟪(cotangentEmbedding m n z).1.1, (cotangentEmbedding m n z).1.2⟫ = 0 ∧
    ‖(cotangentEmbedding m n z).2.1‖ = 1 ∧
    ⟪(cotangentEmbedding m n z).2.1, (cotangentEmbedding m n z).2.2⟫ = 0 := by
  exact ⟨norm_eq_of_mem_sphere z.1.1, inclusionDerivative₁_orthogonal m n z.1 (sharp m n z),
    norm_eq_of_mem_sphere z.1.2, inclusionDerivative₂_orthogonal m n z.1 (sharp m n z)⟩
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle Set Filter Function ContinuousLinearMap
open scoped Manifold Topology ContDiff RealInnerProductSpace
namespace OMA.ProductInducedMetric
open OMA.S_mo_473763
def baseEmbedding (m n : ℕ) (q : Base m n) : Ambient m × Ambient n :=
  (inclusion₁ m n q, inclusion₂ m n q)
def momentum (m n : ℕ) (z : Cotangent (model m n) (Base m n)) : Ambient m × Ambient n :=
  (momentum₁ m n z, momentum₂ m n z)
def sumPairing (m n : ℕ) :
    (Ambient m × Ambient n) →L[ℝ] (Ambient m × Ambient n) →L[ℝ] ℝ :=
  (innerSL ℝ : Ambient m →L[ℝ] Ambient m →L[ℝ] ℝ).bilinearComp
    (ContinuousLinearMap.fst ℝ (Ambient m) (Ambient n))
    (ContinuousLinearMap.fst ℝ (Ambient m) (Ambient n)) +
  (innerSL ℝ : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ).bilinearComp
    (ContinuousLinearMap.snd ℝ (Ambient m) (Ambient n))
    (ContinuousLinearMap.snd ℝ (Ambient m) (Ambient n))
def positionsProjection (m n : ℕ) : AmbientPhase m n →L[ℝ] (Ambient m × Ambient n) :=
  ((ContinuousLinearMap.fst ℝ (Ambient m) (Ambient m)).comp
    (ContinuousLinearMap.fst ℝ (Ambient m × Ambient m) (Ambient n × Ambient n))).prod
  ((ContinuousLinearMap.fst ℝ (Ambient n) (Ambient n)).comp
    (ContinuousLinearMap.snd ℝ (Ambient m × Ambient m) (Ambient n × Ambient n)))
def momentaProjection (m n : ℕ) : AmbientPhase m n →L[ℝ] (Ambient m × Ambient n) :=
  ((ContinuousLinearMap.snd ℝ (Ambient m) (Ambient m)).comp
    (ContinuousLinearMap.fst ℝ (Ambient m × Ambient m) (Ambient n × Ambient n))).prod
  ((ContinuousLinearMap.snd ℝ (Ambient n) (Ambient n)).comp
    (ContinuousLinearMap.snd ℝ (Ambient m × Ambient m) (Ambient n × Ambient n)))
def ambientOmega (m n : ℕ) (u v : AmbientPhase m n) : ℝ :=
  ⟪u.1.1, v.1.2⟫ - ⟪u.1.2, v.1.1⟫ +
    ⟪u.2.1, v.2.2⟫ - ⟪u.2.2, v.2.1⟫
theorem baseEmbedding_contMDiff (m n : ℕ) :
    ContMDiff (model m n) 𝓘(ℝ, Ambient m × Ambient n) 2 (baseEmbedding m n) :=
  fun q => ((inclusion₁_contMDiff m n q).of_le (by simp)).prodMk_space
    ((inclusion₂_contMDiff m n q).of_le (by simp))
theorem mvfderiv_baseEmbedding (m n : ℕ) (q : Base m n)
    (v : Tan (model m n) q) :
    mvfderiv (model m n) (baseEmbedding m n) q v = inclusionDerivative m n q v := by
  have hf := (baseEmbedding_contMDiff m n q).mdifferentiableAt (by norm_num)
  apply Prod.ext
  · have h := mfderiv_comp q
      (show MfDiffAt 𝓘(ℝ, Ambient m × Ambient n) 𝓘(ℝ, Ambient m)
        Prod.fst (baseEmbedding m n q) from differentiableAt_fst.mdifferentiableAt) hf
    have he := congrArg
      (fun L : Tan (model m n) q →L[ℝ]
          Tan 𝓘(ℝ, Ambient m) (inclusion₁ m n q) =>
        NormedSpace.fromTangentSpace (inclusion₁ m n q) (L v)) h
    rw [mfderiv_eq_fderiv, fderiv_fst] at he
    exact he.symm
  · have h := mfderiv_comp q
      (show MfDiffAt 𝓘(ℝ, Ambient m × Ambient n) 𝓘(ℝ, Ambient n)
        Prod.snd (baseEmbedding m n q) from differentiableAt_snd.mdifferentiableAt) hf
    have he := congrArg
      (fun L : Tan (model m n) q →L[ℝ]
          Tan 𝓘(ℝ, Ambient n) (inclusion₂ m n q) =>
        NormedSpace.fromTangentSpace (inclusion₂ m n q) (L v)) h
    rw [mfderiv_eq_fderiv, fderiv_snd] at he
    exact he.symm
theorem momentum_contMDiff (m n : ℕ) :
    ContMDiff (cotangentModel (model m n)) 𝓘(ℝ, Ambient m × Ambient n) 1 (momentum m n) :=
  fun z => ((momentum₁_contMDiffAt m n z).of_le (by simp)).prodMk_space
    ((momentum₂_contMDiffAt m n z).of_le (by simp))
theorem cotangentEmbedding_omega_in_chart (m n : ℕ)
    (a : Cotangent (model m n) (Base m n)) {x : Phase (ModelVector m n)}
    (hx : x ∈ (extChartAt (cotangentModel (model m n)) a).target)
    (u v : Phase (ModelVector m n)) :
    ambientOmega m n
      (fderiv ℝ (cotangentEmbedding m n ∘
        (extChartAt (cotangentModel (model m n)) a).symm) x u)
      (fderiv ℝ (cotangentEmbedding m n ∘
        (extChartAt (cotangentModel (model m n)) a).symm) x v) = omega u v := by
  let c := extChartAt (cotangentModel (model m n)) a
  let J := cotangentEmbedding m n ∘ c.symm
  have hJ : DiffAt ℝ J x :=
    (((cotangentEmbedding_contMDiff m n (c.symm x)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp x
      ((contMDiffOn_extChartAt_symm (I := cotangentModel (model m n)) (n := 1) a).contMDiffAt
        (extChartAt_target_mem_nhds' hx))).mdifferentiableAt one_ne_zero |>.differentiableAt
  have hpos : fderiv ℝ (fun y => baseEmbedding m n ((c.symm y).1)) x =
      (positionsProjection m n).comp (fderiv ℝ J x) :=
    ((positionsProjection m n).hasFDerivAt.comp x hJ.hasFDerivAt).fderiv
  have hmom : fderiv ℝ (momentum m n ∘ c.symm) x =
      (momentaProjection m n).comp (fderiv ℝ J x) :=
    ((momentaProjection m n).hasFDerivAt.comp x hJ.hasFDerivAt).fderiv
  have hp : ∀ (z : Cotangent (model m n) (Base m n)) (w : Tan (model m n) z.1),
      sumPairing m n (momentum m n z) (mvfderiv (model m n) (baseEmbedding m n) z.1 w) = z.2 w := by
    intro z w
    rw [mvfderiv_baseEmbedding]
    exact (covector_eq_ambient_pairing m n z w).symm
  have h := CanonicalImmersion.omega_in_chart (model m n) (sumPairing m n)
    (baseEmbedding_contMDiff m n) (momentum_contMDiff m n) hp a hx u v
  rw [hpos, hmom] at h
  change
    (⟪(fderiv ℝ J x v).1.2, (fderiv ℝ J x u).1.1⟫ +
      ⟪(fderiv ℝ J x v).2.2, (fderiv ℝ J x u).2.1⟫) -
    (⟪(fderiv ℝ J x u).1.2, (fderiv ℝ J x v).1.1⟫ +
      ⟪(fderiv ℝ J x u).2.2, (fderiv ℝ J x v).2.1⟫) = omega u v at h
  rw [real_inner_comm (fderiv ℝ J x u).1.1 (fderiv ℝ J x v).1.2,
    real_inner_comm (fderiv ℝ J x u).2.1 (fderiv ℝ J x v).2.2] at h
  change ambientOmega m n (fderiv ℝ J x u) (fderiv ℝ J x v) = _
  unfold ambientOmega
  linarith
theorem cotangentEmbedding_chart_derivative_injective (m n : ℕ)
    (a : Cotangent (model m n) (Base m n)) {x : Phase (ModelVector m n)}
    (hx : x ∈ (extChartAt (cotangentModel (model m n)) a).target) :
    Function.Injective (fderiv ℝ (cotangentEmbedding m n ∘
      (extChartAt (cotangentModel (model m n)) a).symm) x) := by
  intro u v huv
  apply CoordinateEuler.omega_injective
  apply clExt
  intro w
  rw [← cotangentEmbedding_omega_in_chart m n a hx u w,
    ← cotangentEmbedding_omega_in_chart m n a hx v w, huv]
end OMA.ProductInducedMetric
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
namespace OMA.ProductInducedMetric
open OMA.S_mo_473763
theorem cotangentEmbedding_mvfderiv_injective (m n : ℕ)
    (z : Cotangent (model m n) (Base m n)) :
    Function.Injective (mvfderiv (cotangentModel (model m n)) (cotangentEmbedding m n) z) := by
  let c := extChartAt (cotangentModel (model m n)) z
  have hz : z ∈ c.source := mem_extChartAt_source z
  intro u v huv
  apply (isInvertible_mfderiv_extChartAt hz).injective
  apply cotangentEmbedding_chart_derivative_injective m n z (c.map_source hz)
  rw [CanonicalImmersion.fderiv_inverse_chart_apply _ z z hz
      ((cotangentEmbedding_contMDiff m n z).mdifferentiableAt (by simp)) u,
    CanonicalImmersion.fderiv_inverse_chart_apply _ z z hz
      ((cotangentEmbedding_contMDiff m n z).mdifferentiableAt (by simp)) v]
  exact huv
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle Metric ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
def factorInner₁ (m n : ℕ) (q : Base m n) (u v : Tan (model m n) q) : ℝ :=
  ⟪inclusionDerivative₁ m n q u, inclusionDerivative₁ m n q v⟫
def factorInner₂ (m n : ℕ) (q : Base m n) (u v : Tan (model m n) q) : ℝ :=
  ⟪inclusionDerivative₂ m n q u, inclusionDerivative₂ m n q v⟫
def ambientConnection₁ (m n : ℕ) (X Y : ∀ q : Base m n, Tan (model m n) q)
    (q : Base m n) : Ambient m :=
  mvfderiv (model m n) (fun p => inclusionDerivative₁ m n p (Y p)) q (X q) +
    factorInner₁ m n q (X q) (Y q) • (q.1 : Ambient m)
def ambientConnection₂ (m n : ℕ) (X Y : ∀ q : Base m n, Tan (model m n) q)
    (q : Base m n) : Ambient n :=
  mvfderiv (model m n) (fun p => inclusionDerivative₂ m n p (Y p)) q (X q) +
    factorInner₂ m n q (X q) (Y q) • (q.2 : Ambient n)
theorem normal_derivative (m n : ℕ) {F : Type*} [NormedAdd F] [InnerProductSpace ℝ F]
    {f Y : Base m n → F} {q : Base m n}
    (hf : MfDiffAt (model m n) 𝓘(ℝ, F) f q)
    (hY : MfDiffAt (model m n) 𝓘(ℝ, F) Y q)
    (htangent : ∀ p : Base m n, ⟪f p, Y p⟫ = 0)
    (u : Tan (model m n) q) :
    ⟪f q, mvfderiv (model m n) Y q u⟫ = -⟪mvfderiv (model m n) f q u, Y q⟫ := by
  have hd := mvfderiv_inner_apply m n hf hY u
  have he : (fun p : Base m n => ⟪f p, Y p⟫) = fun _ => (0 : ℝ) := funext htangent
  rw [he, mvfderiv_const] at hd
  change 0 = _ at hd
  linarith
theorem ambientConnection₁_tangent (m n : ℕ)
    (X Y : ∀ q : Base m n, Tan (model m n) q) (q : Base m n)
    (hY : MfDiffAt (model m n) 𝓘(ℝ, Ambient m)
      (fun p => inclusionDerivative₁ m n p (Y p)) q) :
    ⟪(q.1 : Ambient m), ambientConnection₁ m n X Y q⟫ = 0 := by
  have hd := normal_derivative m n ((inclusion₁_contMDiff m n q).mdifferentiableAt (by simp)) hY
    (fun p => inclusionDerivative₁_orthogonal m n p (Y p)) (X q)
  have hq : ⟪(q.1 : Ambient m), (q.1 : Ambient m)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q.1]
    norm_num
  simp only [ambientConnection₁, inner_add_right, inner_smul_right, hq, mul_one, factorInner₁]
  exact add_eq_zero_iff_eq_neg.mpr hd
theorem ambientConnection₂_tangent (m n : ℕ)
    (X Y : ∀ q : Base m n, Tan (model m n) q) (q : Base m n)
    (hY : MfDiffAt (model m n) 𝓘(ℝ, Ambient n)
      (fun p => inclusionDerivative₂ m n p (Y p)) q) :
    ⟪(q.2 : Ambient n), ambientConnection₂ m n X Y q⟫ = 0 := by
  have hd := normal_derivative m n ((inclusion₂_contMDiff m n q).mdifferentiableAt (by simp)) hY
    (fun p => inclusionDerivative₂_orthogonal m n p (Y p)) (X q)
  have hq : ⟪(q.2 : Ambient n), (q.2 : Ambient n)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q.2]
    norm_num
  simp only [ambientConnection₂, inner_add_right, inner_smul_right, hq, mul_one, factorInner₂]
  exact add_eq_zero_iff_eq_neg.mpr hd
theorem existsUnique_inducedConnection_value (m n : ℕ)
    (X Y : ∀ q : Base m n, Tan (model m n) q) (q : Base m n)
    (hY₁ : MfDiffAt (model m n) 𝓘(ℝ, Ambient m)
      (fun p => inclusionDerivative₁ m n p (Y p)) q)
    (hY₂ : MfDiffAt (model m n) 𝓘(ℝ, Ambient n)
      (fun p => inclusionDerivative₂ m n p (Y p)) q) :
    ∃! u : Tan (model m n) q,
      inclusionDerivative m n q u = (ambientConnection₁ m n X Y q, ambientConnection₂ m n X Y q) := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have ha₁ : ambientConnection₁ m n X Y q ∈ (SphereInducedMetric.inclusionDerivative m q.1).range := by
    change ambientConnection₁ m n X Y q ∈ (mvfderiv (𝓡 m) Subtype.val q.1).range
    rw [range_mvfderiv_subtypeVal (n := m) q.1]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (ambientConnection₁_tangent m n X Y q hY₁)
  have ha₂ : ambientConnection₂ m n X Y q ∈ (SphereInducedMetric.inclusionDerivative n q.2).range := by
    change ambientConnection₂ m n X Y q ∈ (mvfderiv (𝓡 n) Subtype.val q.2).range
    rw [range_mvfderiv_subtypeVal (n := n) q.2]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (ambientConnection₂_tangent m n X Y q hY₂)
  obtain ⟨u₁, hu₁⟩ := ha₁
  obtain ⟨u₂, hu₂⟩ := ha₂
  have hu : inclusionDerivative m n q (u₁, u₂) =
      (ambientConnection₁ m n X Y q, ambientConnection₂ m n X Y q) := by
    apply Prod.ext
    · convert! (inclusionDerivative₁_apply m n q (u₁, u₂)).trans hu₁ using 1
    · convert! (inclusionDerivative₂_apply m n q (u₁, u₂)).trans hu₂ using 1
  exact ⟨(u₁, u₂), hu, fun v hv => inclusionDerivative_injective m n q (hv.trans hu.symm)⟩
theorem inclusionDerivative₁_mlieBracket (m n : ℕ)
    {X Y : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    inclusionDerivative₁ m n q (mlieBracket (model m n) X Y q) =
      mvfderiv (model m n) (fun p => inclusionDerivative₁ m n p (Y p)) q (X q) -
      mvfderiv (model m n) (fun p => inclusionDerivative₁ m n p (X p)) q (Y q) :=
  mvfderiv_mlieBracket_ambient m n ((inclusion₁_contMDiff m n q).of_le le_top) hX hY
theorem inclusionDerivative₂_mlieBracket (m n : ℕ)
    {X Y : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    inclusionDerivative₂ m n q (mlieBracket (model m n) X Y q) =
      mvfderiv (model m n) (fun p => inclusionDerivative₂ m n p (Y p)) q (X q) -
      mvfderiv (model m n) (fun p => inclusionDerivative₂ m n p (X p)) q (Y q) :=
  mvfderiv_mlieBracket_ambient m n ((inclusion₂_contMDiff m n q).of_le le_top) hX hY
theorem mvfderiv_metricInner_apply (m n : ℕ)
    {Y Z : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q)
    (u : Tan (model m n) q) :
    mvfderiv (model m n) (fun p => metricInner m n p (Y p) (Z p)) q u =
      ⟪inclusionDerivative₁ m n q (Y q), mvfderiv (model m n) (fun p => inclusionDerivative₁ m n p (Z p)) q u⟫ +
      ⟪mvfderiv (model m n) (fun p => inclusionDerivative₁ m n p (Y p)) q u, inclusionDerivative₁ m n q (Z q)⟫ +
      (⟪inclusionDerivative₂ m n q (Y q), mvfderiv (model m n) (fun p => inclusionDerivative₂ m n p (Z p)) q u⟫ +
      ⟪mvfderiv (model m n) (fun p => inclusionDerivative₂ m n p (Y p)) q u, inclusionDerivative₂ m n q (Z q)⟫) := by
  have hY₁ := ambientLift₁_contMDiffAt m n hY
  have hY₂ := ambientLift₂_contMDiffAt m n hY
  have hZ₁ := ambientLift₁_contMDiffAt m n hZ
  have hZ₂ := ambientLift₂_contMDiffAt m n hZ
  have hi₁ := (contMDiffAt_inner_ambient m n hY₁ hZ₁).mdifferentiableAt (by simp)
  have hi₂ := (contMDiffAt_inner_ambient m n hY₂ hZ₂).mdifferentiableAt (by simp)
  simp only [metricInner_apply]
  rw [mvfderiv_fun_add hi₁ hi₂, ContinuousLinearMap.add_apply,
    mvfderiv_inner_apply m n (hY₁.mdifferentiableAt (by simp)) (hZ₁.mdifferentiableAt (by simp)),
    mvfderiv_inner_apply m n (hY₂.mdifferentiableAt (by simp)) (hZ₂.mdifferentiableAt (by simp))]
theorem koszul_eq_ambient_pairing (m n : ℕ)
    {X Y Z : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    letI := productRiemannianBundle m n
    S_mo_473763.koszul (model m n) X Y Z q =
      ⟪ambientConnection₁ m n X Y q, inclusionDerivative₁ m n q (Z q)⟫ +
      ⟪ambientConnection₂ m n X Y q, inclusionDerivative₂ m n q (Z q)⟫ := by
  let := productRiemannianBundle m n
  unfold S_mo_473763.koszul
  simp only [product_inner_eq]
  rw [mvfderiv_metricInner_apply m n hY hZ, mvfderiv_metricInner_apply m n hZ hX,
    mvfderiv_metricInner_apply m n hX hY]
  simp only [metricInner_apply]
  rw [inclusionDerivative₁_mlieBracket m n hX hZ,
    inclusionDerivative₁_mlieBracket m n hY hX,
    inclusionDerivative₁_mlieBracket m n hZ hY,
    inclusionDerivative₂_mlieBracket m n hX hZ,
    inclusionDerivative₂_mlieBracket m n hY hX,
    inclusionDerivative₂_mlieBracket m n hZ hY]
  simp only [ambientConnection₁, ambientConnection₂, inner_sub_right, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, inclusionDerivative₁_orthogonal, inclusionDerivative₂_orthogonal,
    mul_zero, add_zero]
  simp only [real_inner_comm (inclusionDerivative₁ m n q (X q)),
    real_inner_comm (inclusionDerivative₁ m n q (Y q)),
    real_inner_comm (inclusionDerivative₁ m n q (Z q)),
    real_inner_comm (inclusionDerivative₂ m n q (X q)),
    real_inner_comm (inclusionDerivative₂ m n q (Y q)),
    real_inner_comm (inclusionDerivative₂ m n q (Z q))]
  ring
theorem inclusionDerivative_connection (m n : ℕ)
    {X Y : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    letI := productRiemannianBundle m n
    inclusionDerivative m n q (S_mo_473763.connection (model m n) X Y q) =
      (ambientConnection₁ m n X Y q, ambientConnection₂ m n X Y q) := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  obtain ⟨u, hu, _⟩ := existsUnique_inducedConnection_value m n X Y q
    ((ambientLift₁_contMDiffAt m n hY).mdifferentiableAt (by simp))
    ((ambientLift₂_contMDiffAt m n hY).mdifferentiableAt (by simp))
  have hu₁ : inclusionDerivative₁ m n q u = ambientConnection₁ m n X Y q := congrArg Prod.fst hu
  have hu₂ : inclusionDerivative₂ m n q u = ambientConnection₂ m n X Y q := congrArg Prod.snd hu
  rw [← hu]
  congr 1
  apply ext_inner_right ℝ
  intro v
  have hZ := FiberBundle.contMDiffAt_extend (model m n) (ModelVector m n) (k := ∞) v
  have hk := S_mo_473763.inner_connection_eq_koszul (model m n)
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
    (hZ.mdifferentiableAt (by simp))
  rw [FiberBundle.extend_apply_self, koszul_eq_ambient_pairing m n hX hY hZ,
    FiberBundle.extend_apply_self, ← hu₁, ← hu₂] at hk
  simpa only [product_inner_eq, metricInner_apply] using hk
theorem inclusionDerivative₁_connection (m n : ℕ)
    {X Y : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    letI := productRiemannianBundle m n
    inclusionDerivative₁ m n q (S_mo_473763.connection (model m n) X Y q) =
      ambientConnection₁ m n X Y q :=
  congrArg Prod.fst (inclusionDerivative_connection m n hX hY)
theorem inclusionDerivative₂_connection (m n : ℕ)
    {X Y : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    letI := productRiemannianBundle m n
    inclusionDerivative₂ m n q (S_mo_473763.connection (model m n) X Y q) =
      ambientConnection₂ m n X Y q :=
  congrArg Prod.snd (inclusionDerivative_connection m n hX hY)
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle Metric Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
theorem factorInner₁_contMDiffAt (m n : ℕ)
    {Y Z : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    ContMDiffAt (model m n) 𝓘(ℝ) ∞ (fun p => factorInner₁ m n p (Y p) (Z p)) q :=
  contMDiffAt_inner_ambient m n (ambientLift₁_contMDiffAt m n hY)
    (ambientLift₁_contMDiffAt m n hZ)
theorem factorInner₁_connection_metric_compatible (m n : ℕ)
    {X Y Z : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    letI := productRiemannianBundle m n
    mvfderiv (model m n) (fun p => factorInner₁ m n p (Y p) (Z p)) q (X q) =
      factorInner₁ m n q (S_mo_473763.connection (model m n) X Y q) (Z q) +
      factorInner₁ m n q (Y q) (S_mo_473763.connection (model m n) X Z q) := by
  let := productRiemannianBundle m n
  have hd := mvfderiv_inner_apply m n
    ((ambientLift₁_contMDiffAt m n hY).mdifferentiableAt (by simp))
    ((ambientLift₁_contMDiffAt m n hZ).mdifferentiableAt (by simp)) (X q)
  have hYq : ⟪inclusionDerivative₁ m n q (Y q), (q.1 : Ambient m)⟫ = 0 := by
    rw [real_inner_comm]
    exact inclusionDerivative₁_orthogonal m n q (Y q)
  simp only [factorInner₁]
  rw [hd, inclusionDerivative₁_connection m n hX hY,
    inclusionDerivative₁_connection m n hX hZ]
  simp only [ambientConnection₁, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, inclusionDerivative₁_orthogonal,
    hYq, mul_zero, add_zero]
  ring
theorem normal_curvature_coefficient₁_zero (m n : ℕ)
    {X Y Z : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    letI := productRiemannianBundle m n
    mvfderiv (model m n) (fun p => factorInner₁ m n p (Y p) (Z p)) q (X q) -
      mvfderiv (model m n) (fun p => factorInner₁ m n p (X p) (Z p)) q (Y q) +
      factorInner₁ m n q (X q) (S_mo_473763.connection (model m n) Y Z q) -
      factorInner₁ m n q (Y q) (S_mo_473763.connection (model m n) X Z q) -
      factorInner₁ m n q (mlieBracket (model m n) X Y q) (Z q) = 0 := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  have h1 := factorInner₁_connection_metric_compatible m n hX hY hZ
  have h2 := factorInner₁_connection_metric_compatible m n hY hX hZ
  have ht := congrArg (fun v : Tan (model m n) q => factorInner₁ m n q v (Z q))
    (S_mo_473763.connection_torsion_free (model m n)
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)))
  simp only [factorInner₁, map_sub, inner_sub_left] at h1 h2 ht ⊢
  linarith
theorem mvfderiv_lift_connection₁_on (m n : ℕ)
    {U : Set (Base m n)} (hU : IsOpen U)
    {Y Z : ∀ p : Base m n, Tan (model m n) p}
    (hY : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) U)
    (hZ : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) U)
    {q : Base m n} (hq : q ∈ U) (u : Tan (model m n) q) :
    letI := productRiemannianBundle m n
    mvfderiv (model m n)
      (fun p => inclusionDerivative₁ m n p (S_mo_473763.connection (model m n) Y Z p)) q u =
      mvfderiv (model m n) (fun p => mvfderiv (model m n)
        (fun r => inclusionDerivative₁ m n r (Z r)) p (Y p)) q u +
      factorInner₁ m n q (Y q) (Z q) • inclusionDerivative₁ m n q u +
      mvfderiv (model m n) (fun p => factorInner₁ m n p (Y p) (Z p)) q u • (q.1 : Ambient m) := by
  let := productRiemannianBundle m n
  have hYq := (hY q hq).contMDiffAt (hU.mem_nhds hq)
  have hZq := (hZ q hq).contMDiffAt (hU.mem_nhds hq)
  have he : (fun p => inclusionDerivative₁ m n p (S_mo_473763.connection (model m n) Y Z p)) =ᶠ[𝓝 q]
      ambientConnection₁ m n Y Z := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact inclusionDerivative₁_connection m n
      ((hY p hp).contMDiffAt (hU.mem_nhds hp)) ((hZ p hp).contMDiffAt (hU.mem_nhds hp))
  have hD := (contMDiffAt_mvfderiv_apply_ambient m n
    (ambientLift₁_contMDiffAt m n hZq) hYq).mdifferentiableAt (by simp)
  have hm := (factorInner₁_contMDiffAt m n hYq hZq).mdifferentiableAt (by simp)
  have hi := (inclusion₁_contMDiff m n q).mdifferentiableAt (by simp)
  rw [mvfderiv_eq_of_eventuallyEq_ambient m n he]
  unfold ambientConnection₁
  have hadd := mvfderiv_fun_add hD (hm.smul hi)
  simp only [Pi.smul_apply', inclusion₁] at hadd
  rw [hadd, mvfderiv_smul hm hi]
  simp [inclusionDerivative₁, inclusion₁, add_assoc]
theorem gauss₁_on (m n : ℕ)
    {U : Set (Base m n)} (hU : IsOpen U)
    {X Y Z : ∀ p : Base m n, Tan (model m n) p}
    (hX : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) U)
    (hY : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) U)
    (hZ : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) U)
    {q : Base m n} (hq : q ∈ U) :
    letI := productRiemannianBundle m n
    inclusionDerivative₁ m n q (S_mo_473763.curvature (model m n) X Y Z q) =
      factorInner₁ m n q (Y q) (Z q) • inclusionDerivative₁ m n q (X q) -
      factorInner₁ m n q (X q) (Z q) • inclusionDerivative₁ m n q (Y q) := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  have hXq := (hX q hq).contMDiffAt (hU.mem_nhds hq)
  have hYq := (hY q hq).contMDiffAt (hU.mem_nhds hq)
  have hZq := (hZ q hq).contMDiffAt (hU.mem_nhds hq)
  have hYZ := S_mo_473763.connection_contMDiffAt (model m n) hYq hZq
  have hXZ := S_mo_473763.connection_contMDiffAt (model m n) hXq hZq
  have hbr := S_mo_473763.contMDiffAt_mlieBracket_vector (model m n) hXq hYq
  have hc := mvfderiv_mlieBracket_ambient m n (ambientLift₁_contMDiffAt m n hZq) hXq hYq
  have hn := normal_curvature_coefficient₁_zero m n hXq hYq hZq
  unfold S_mo_473763.curvature
  rw [map_sub, map_sub, inclusionDerivative₁_connection m n hXq hYZ,
    inclusionDerivative₁_connection m n hYq hXZ, inclusionDerivative₁_connection m n hbr hZq]
  unfold ambientConnection₁
  rw [mvfderiv_lift_connection₁_on m n hU hY hZ hq (X q),
    mvfderiv_lift_connection₁_on m n hU hX hZ hq (Y q)]
  rw [hc]
  have hnq := congrArg (fun a : ℝ => a • (q.1 : Ambient m)) hn
  simp only [sub_smul, add_smul, zero_smul] at hnq
  linear_combination (norm := module) hnq
theorem factorInner₂_contMDiffAt (m n : ℕ)
    {Y Z : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    ContMDiffAt (model m n) 𝓘(ℝ) ∞ (fun p => factorInner₂ m n p (Y p) (Z p)) q :=
  contMDiffAt_inner_ambient m n (ambientLift₂_contMDiffAt m n hY)
    (ambientLift₂_contMDiffAt m n hZ)
theorem factorInner₂_connection_metric_compatible (m n : ℕ)
    {X Y Z : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    letI := productRiemannianBundle m n
    mvfderiv (model m n) (fun p => factorInner₂ m n p (Y p) (Z p)) q (X q) =
      factorInner₂ m n q (S_mo_473763.connection (model m n) X Y q) (Z q) +
      factorInner₂ m n q (Y q) (S_mo_473763.connection (model m n) X Z q) := by
  let := productRiemannianBundle m n
  have hd := mvfderiv_inner_apply m n
    ((ambientLift₂_contMDiffAt m n hY).mdifferentiableAt (by simp))
    ((ambientLift₂_contMDiffAt m n hZ).mdifferentiableAt (by simp)) (X q)
  have hYq : ⟪inclusionDerivative₂ m n q (Y q), (q.2 : Ambient n)⟫ = 0 := by
    rw [real_inner_comm]
    exact inclusionDerivative₂_orthogonal m n q (Y q)
  simp only [factorInner₂]
  rw [hd, inclusionDerivative₂_connection m n hX hY,
    inclusionDerivative₂_connection m n hX hZ]
  simp only [ambientConnection₂, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, inclusionDerivative₂_orthogonal,
    hYq, mul_zero, add_zero]
  ring
theorem normal_curvature_coefficient₂_zero (m n : ℕ)
    {X Y Z : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    letI := productRiemannianBundle m n
    mvfderiv (model m n) (fun p => factorInner₂ m n p (Y p) (Z p)) q (X q) -
      mvfderiv (model m n) (fun p => factorInner₂ m n p (X p) (Z p)) q (Y q) +
      factorInner₂ m n q (X q) (S_mo_473763.connection (model m n) Y Z q) -
      factorInner₂ m n q (Y q) (S_mo_473763.connection (model m n) X Z q) -
      factorInner₂ m n q (mlieBracket (model m n) X Y q) (Z q) = 0 := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  have h1 := factorInner₂_connection_metric_compatible m n hX hY hZ
  have h2 := factorInner₂_connection_metric_compatible m n hY hX hZ
  have ht := congrArg (fun v : Tan (model m n) q => factorInner₂ m n q v (Z q))
    (S_mo_473763.connection_torsion_free (model m n)
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)))
  simp only [factorInner₂, map_sub, inner_sub_left] at h1 h2 ht ⊢
  linarith
theorem mvfderiv_lift_connection₂_on (m n : ℕ)
    {U : Set (Base m n)} (hU : IsOpen U)
    {Y Z : ∀ p : Base m n, Tan (model m n) p}
    (hY : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) U)
    (hZ : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) U)
    {q : Base m n} (hq : q ∈ U) (u : Tan (model m n) q) :
    letI := productRiemannianBundle m n
    mvfderiv (model m n)
      (fun p => inclusionDerivative₂ m n p (S_mo_473763.connection (model m n) Y Z p)) q u =
      mvfderiv (model m n) (fun p => mvfderiv (model m n)
        (fun r => inclusionDerivative₂ m n r (Z r)) p (Y p)) q u +
      factorInner₂ m n q (Y q) (Z q) • inclusionDerivative₂ m n q u +
      mvfderiv (model m n) (fun p => factorInner₂ m n p (Y p) (Z p)) q u • (q.2 : Ambient n) := by
  let := productRiemannianBundle m n
  have hYq := (hY q hq).contMDiffAt (hU.mem_nhds hq)
  have hZq := (hZ q hq).contMDiffAt (hU.mem_nhds hq)
  have he : (fun p => inclusionDerivative₂ m n p (S_mo_473763.connection (model m n) Y Z p)) =ᶠ[𝓝 q]
      ambientConnection₂ m n Y Z := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact inclusionDerivative₂_connection m n
      ((hY p hp).contMDiffAt (hU.mem_nhds hp)) ((hZ p hp).contMDiffAt (hU.mem_nhds hp))
  have hD := (contMDiffAt_mvfderiv_apply_ambient m n
    (ambientLift₂_contMDiffAt m n hZq) hYq).mdifferentiableAt (by simp)
  have hm := (factorInner₂_contMDiffAt m n hYq hZq).mdifferentiableAt (by simp)
  have hi := (inclusion₂_contMDiff m n q).mdifferentiableAt (by simp)
  rw [mvfderiv_eq_of_eventuallyEq_ambient m n he]
  unfold ambientConnection₂
  have hadd := mvfderiv_fun_add hD (hm.smul hi)
  simp only [Pi.smul_apply', inclusion₂] at hadd
  rw [hadd, mvfderiv_smul hm hi]
  simp [inclusionDerivative₂, inclusion₂, add_assoc]
theorem gauss₂_on (m n : ℕ)
    {U : Set (Base m n)} (hU : IsOpen U)
    {X Y Z : ∀ p : Base m n, Tan (model m n) p}
    (hX : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) U)
    (hY : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) U)
    (hZ : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) U)
    {q : Base m n} (hq : q ∈ U) :
    letI := productRiemannianBundle m n
    inclusionDerivative₂ m n q (S_mo_473763.curvature (model m n) X Y Z q) =
      factorInner₂ m n q (Y q) (Z q) • inclusionDerivative₂ m n q (X q) -
      factorInner₂ m n q (X q) (Z q) • inclusionDerivative₂ m n q (Y q) := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  have hXq := (hX q hq).contMDiffAt (hU.mem_nhds hq)
  have hYq := (hY q hq).contMDiffAt (hU.mem_nhds hq)
  have hZq := (hZ q hq).contMDiffAt (hU.mem_nhds hq)
  have hYZ := S_mo_473763.connection_contMDiffAt (model m n) hYq hZq
  have hXZ := S_mo_473763.connection_contMDiffAt (model m n) hXq hZq
  have hbr := S_mo_473763.contMDiffAt_mlieBracket_vector (model m n) hXq hYq
  have hc := mvfderiv_mlieBracket_ambient m n (ambientLift₂_contMDiffAt m n hZq) hXq hYq
  have hn := normal_curvature_coefficient₂_zero m n hXq hYq hZq
  unfold S_mo_473763.curvature
  rw [map_sub, map_sub, inclusionDerivative₂_connection m n hXq hYZ,
    inclusionDerivative₂_connection m n hYq hXZ, inclusionDerivative₂_connection m n hbr hZq]
  unfold ambientConnection₂
  rw [mvfderiv_lift_connection₂_on m n hU hY hZ hq (X q),
    mvfderiv_lift_connection₂_on m n hU hX hZ hq (Y q)]
  rw [hc]
  have hnq := congrArg (fun a : ℝ => a • (q.2 : Ambient n)) hn
  simp only [sub_smul, add_smul, zero_smul] at hnq
  linear_combination (norm := module) hnq
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle FiberBundle Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
theorem factorInner₁_eq_round (m n : ℕ) (q : Base m n)
    (u v : Tan (model m n) q) :
    factorInner₁ m n q u v = SphereInducedMetric.metricInner m q.1 u.1 v.1 := by
  unfold factorInner₁
  rw [inclusionDerivative₁_apply, inclusionDerivative₁_apply]
  rfl
theorem factorInner₂_eq_round (m n : ℕ) (q : Base m n)
    (u v : Tan (model m n) q) :
    factorInner₂ m n q u v = SphereInducedMetric.metricInner n q.2 u.2 v.2 := by
  unfold factorInner₂
  rw [inclusionDerivative₂_apply, inclusionDerivative₂_apply]
  rfl
theorem curvature_extend_eq_round_product (m n : ℕ) (q : Base m n)
    (u v w : Tan (model m n) q) :
    letI := productRiemannianBundle m n
    S_mo_473763.curvature (model m n) (extend (ModelVector m n) u)
      (extend (ModelVector m n) v) (extend (ModelVector m n) w) q =
      (factorInner₁ m n q v w • u.1 - factorInner₁ m n q u w • v.1,
       factorInner₂ m n q v w • u.2 - factorInner₂ m n q u w • v.2) := by
  let := productRiemannianBundle m n
  obtain ⟨s₁, hs₁, hu⟩ := exists_contMDiffOn_extend (model m n) (ModelVector m n) (k := ∞) u
  obtain ⟨s₂, hs₂, hv⟩ := exists_contMDiffOn_extend (model m n) (ModelVector m n) (k := ∞) v
  obtain ⟨s₃, hs₃, hw⟩ := exists_contMDiffOn_extend (model m n) (ModelVector m n) (k := ∞) w
  obtain ⟨U, hUs, hU, hqU⟩ := _root_.mem_nhds_iff.mp (inter_mem hs₁ (inter_mem hs₂ hs₃))
  have hcu := hu.mono (fun p hp => (hUs hp).1)
  have hcv := hv.mono (fun p hp => (hUs hp).2.1)
  have hcw := hw.mono (fun p hp => (hUs hp).2.2)
  apply Prod.ext
  · apply SphereInducedMetric.inclusionDerivative_injective m q.1
    have h := gauss₁_on m n hU hcu hcv hcw hqU
    simp only [extend_apply_self, inclusionDerivative₁_apply] at h
    convert! h using 1
    exact ((SphereInducedMetric.inclusionDerivative m q.1).map_sub _ _).trans
      (congrArg₂ (fun a b : Ambient m => a - b)
        ((SphereInducedMetric.inclusionDerivative m q.1).map_smul _ _)
        ((SphereInducedMetric.inclusionDerivative m q.1).map_smul _ _))
  · apply SphereInducedMetric.inclusionDerivative_injective n q.2
    have h := gauss₂_on m n hU hcu hcv hcw hqU
    simp only [extend_apply_self, inclusionDerivative₂_apply] at h
    convert! h using 1
    exact ((SphereInducedMetric.inclusionDerivative n q.2).map_sub _ _).trans
      (congrArg₂ (fun a b : Ambient n => a - b)
        ((SphereInducedMetric.inclusionDerivative n q.2).map_smul _ _)
        ((SphereInducedMetric.inclusionDerivative n q.2).map_smul _ _))
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def roundCurvatureMap (c : ℝ) (dual : E →ₗ[ℝ] ℝ) (u : E) : E →ₗ[ℝ] E :=
  c • LinearMap.id - dual.smulRight u

theorem trace_roundCurvatureMap [FinDim ℝ E]
    (c : ℝ) (dual : E →ₗ[ℝ] ℝ) (u : E) :
    LinearMap.trace ℝ E (roundCurvatureMap c dual u) =
      (finRank ℝ E : ℝ) * c - dual u := by
  simp [roundCurvatureMap, LinearMap.trace_id, mul_comm]

set_option maxHeartbeats 1600000 in
theorem ricci_product_formula (m n : ℕ) (q : Base m n)
    (u v : Tan (model m n) q) :
    letI := productRiemannianBundle m n
    S_mo_473763.ricci (model m n) q u v =
      ((m : ℝ) - 1) * SphereInducedMetric.metricInner m q.1 u.1 v.1 +
      ((n : ℝ) - 1) * SphereInducedMetric.metricInner n q.2 u.2 v.2 := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  let : FinDim ℝ (Tan (𝓡 m) q.1) :=
    inferInstanceAs (FinDim ℝ (SphereInducedMetric.ModelVector m))
  let : FinDim ℝ (Tan (𝓡 n) q.2) :=
    inferInstanceAs (FinDim ℝ (SphereInducedMetric.ModelVector n))
  have dim₁ : finRank ℝ (Tan (𝓡 m) q.1) = m := by
    change finRank ℝ (SphereInducedMetric.ModelVector m) = m
    simp
  have dim₂ : finRank ℝ (Tan (𝓡 n) q.2) = n := by
    change finRank ℝ (SphereInducedMetric.ModelVector n) = n
    simp
  let B₁ := SphereInducedMetric.metricInner m q.1
  let B₂ := SphereInducedMetric.metricInner n q.2
  have sym₁ (a b : Tan (𝓡 m) q.1) : B₁ a b = B₁ b a := by
    simp only [B₁, SphereInducedMetric.metricInner_apply]
    exact real_inner_comm _ _
  have sym₂ (a b : Tan (𝓡 n) q.2) : B₂ a b = B₂ b a := by
    simp only [B₂, SphereInducedMetric.metricInner_apply]
    exact real_inner_comm _ _
  let L₁ : Tan (𝓡 m) q.1 →ₗ[ℝ] Tan (𝓡 m) q.1 :=
    roundCurvatureMap (B₁ u.1 v.1) (B₁ v.1).toLinearMap u.1
  let L₂ : Tan (𝓡 n) q.2 →ₗ[ℝ] Tan (𝓡 n) q.2 :=
    roundCurvatureMap (B₂ u.2 v.2) (B₂ v.2).toLinearMap u.2
  have hEnd : S_mo_473763.ricciEndomorphism (model m n) q u v =
      LinearMap.prodMap L₁ L₂ := by
    apply LinearMap.ext
    intro w
    change S_mo_473763.curvature (model m n) (extend (ModelVector m n) w)
      (extend (ModelVector m n) u) (extend (ModelVector m n) v) q = _
    refine (curvature_extend_eq_round_product m n q w u v).trans ?_
    simp only [factorInner₁_eq_round, factorInner₂_eq_round]
    change (B₁ u.1 v.1 • w.1 - B₁ w.1 v.1 • u.1, B₂ u.2 v.2 • w.2 - B₂ w.2 v.2 • u.2) =
      (B₁ u.1 v.1 • w.1 - B₁ v.1 w.1 • u.1, B₂ u.2 v.2 • w.2 - B₂ v.2 w.2 • u.2)
    rw [sym₁ v.1 w.1, sym₂ v.2 w.2]
  have h₁ : LinearMap.trace ℝ (Tan (𝓡 m) q.1) L₁ =
      ((m : ℝ) - 1) * SphereInducedMetric.metricInner m q.1 u.1 v.1 := by
    refine (trace_roundCurvatureMap (B₁ u.1 v.1) (B₁ v.1).toLinearMap u.1).trans ?_
    change (finRank ℝ (Tan (𝓡 m) q.1) : ℝ) * B₁ u.1 v.1 - B₁ v.1 u.1 =
      ((m : ℝ) - 1) * B₁ u.1 v.1
    rw [dim₁, sym₁ v.1 u.1]
    ring
  have h₂ : LinearMap.trace ℝ (Tan (𝓡 n) q.2) L₂ =
      ((n : ℝ) - 1) * SphereInducedMetric.metricInner n q.2 u.2 v.2 := by
    refine (trace_roundCurvatureMap (B₂ u.2 v.2) (B₂ v.2).toLinearMap u.2).trans ?_
    change (finRank ℝ (Tan (𝓡 n) q.2) : ℝ) * B₂ u.2 v.2 - B₂ v.2 u.2 =
      ((n : ℝ) - 1) * B₂ u.2 v.2
    rw [dim₂, sym₂ v.2 u.2]
    ring
  exact (S_mo_473763.ricci_eq_trace (model m n) q u v).trans
    ((congrArg (fun L : Tan (model m n) q →ₗ[ℝ] Tan (model m n) q =>
      LinearMap.trace ℝ (Tan (model m n) q) L) hEnd).trans
      ((LinearMap.trace_prodMap' L₁ L₂).trans
        (congrArg₂ (fun a b : ℝ => a + b) h₁ h₂)))

theorem ricci_sphere_two_circle (q : Base 2 1) (u v : Tan (model 2 1) q) :
    letI := productRiemannianBundle 2 1
    S_mo_473763.ricci (model 2 1) q u v = SphereInducedMetric.metricInner 2 q.1 u.1 v.1 := by
  have h := ricci_product_formula 2 1 q u v
  norm_num at h
  exact h
theorem hamiltonian_sphere_two_circle (z : S_mo_473763.Cotangent (model 2 1) (Base 2 1)) :
    letI := productRiemannianBundle 2 1
    S_mo_473763.hamiltonian (model 2 1) z =
      factorInner₁ 2 1 z.1 (sharp 2 1 z) (sharp 2 1 z) /
      (factorInner₁ 2 1 z.1 (sharp 2 1 z) (sharp 2 1 z) +
       factorInner₂ 2 1 z.1 (sharp 2 1 z) (sharp 2 1 z)) := by
  let := productRiemannianBundle 2 1
  change S_mo_473763.ricci (model 2 1) z.1 (sharp 2 1 z) (sharp 2 1 z) /
    inner ℝ (sharp 2 1 z) (sharp 2 1 z) = _
  rw [ricci_sphere_two_circle, product_inner_eq, metricInner_eq_sum]
  simp only [factorInner₁_eq_round, factorInner₂_eq_round]
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Set ContinuousLinearMap
open scoped RealInnerProductSpace
namespace OMA.SpherePairFlow
variable {E F : Type*} [NormedAdd E] [InnerProductSpace ℝ E]
  [NormedAdd F] [InnerProductSpace ℝ F]
abbrev State (E F : Type*) := (E × E) × (F × F)
def speedSq (v : E) : ℝ := ⟪v, v⟫
def energy (v : E) (w : F) : ℝ := speedSq v + speedSq w
def hamiltonian (v : E) (w : F) : ℝ := speedSq v / energy v w
def coefficient₁ (v : E) (w : F) : ℝ := 2 * speedSq w / (energy v w) ^ 2
def coefficient₂ (v : E) (w : F) : ℝ := -2 * speedSq v / (energy v w) ^ 2
def field (z : State E F) : State E F :=
  ((coefficient₁ z.1.2 z.2.2 • z.1.2,
    (-(coefficient₁ z.1.2 z.2.2 * speedSq z.1.2)) • z.1.1),
   (coefficient₂ z.1.2 z.2.2 • z.2.2,
    (-(coefficient₂ z.1.2 z.2.2 * speedSq z.2.2)) • z.2.1))
def sphereCurve (a : ℝ) (q v : E) (t : ℝ) : E × E :=
  (ProductHamiltonianODE.position a ‖v‖ q v t, ProductHamiltonianODE.velocity a ‖v‖ q v t)
def curve (z : State E F) (t : ℝ) : State E F :=
  (sphereCurve (coefficient₁ z.1.2 z.2.2) z.1.1 z.1.2 t,
   sphereCurve (coefficient₂ z.1.2 z.2.2) z.2.1 z.2.2 t)
@[simp] theorem sphereCurve_zero (a : ℝ) (q v : E) : sphereCurve a q v 0 = (q, v) := by
  simp [sphereCurve]
@[simp] theorem curve_zero (z : State E F) : curve z 0 = z := by simp [curve]
theorem energy_pos {v : E} {w : F} (h : v ≠ 0 ∨ w ≠ 0) : 0 < energy v w := by
  simp only [energy, speedSq, real_inner_self_eq_norm_sq]
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)) (sq_nonneg ‖w‖)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg ‖v‖) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
theorem hasDerivAt_sphereCurve (a : ℝ) (q v : E) (t : ℝ) :
    HasDerivAt (sphereCurve a q v)
      (a • (sphereCurve a q v t).2, (-(a * speedSq v)) • (sphereCurve a q v t).1) t := by
  by_cases hv : v = 0
  · subst v
    have he : sphereCurve a q 0 = fun _ => ((q, 0) : E × E) := by
      funext s
      simp [sphereCurve, ProductHamiltonianODE.position, ProductHamiltonianODE.velocity]
    rw [he]
    convert! (hasDerivAt_const t ((q, 0) : E × E)) using 1 <;> simp [speedSq]
  · have hr := norm_ne_zero_iff.mpr hv
    have h := (ProductHamiltonianODE.hasDerivAt_position a ‖v‖ q v hr t).prodMk
      (ProductHamiltonianODE.hasDerivAt_velocity a ‖v‖ q v hr t)
    convert! h using 1 <;> simp only [sphereCurve, speedSq, real_inner_self_eq_norm_sq]
theorem sphereCurve_constraints (a : ℝ) (q v : E)
    (hqq : ⟪q, q⟫ = 1) (hqv : ⟪q, v⟫ = 0) (t : ℝ) :
    ⟪(sphereCurve a q v t).1, (sphereCurve a q v t).1⟫ = 1 ∧
    ⟪(sphereCurve a q v t).1, (sphereCurve a q v t).2⟫ = 0 ∧
    speedSq (sphereCurve a q v t).2 = speedSq v := by
  by_cases hv : v = 0
  · subst v
    simpa [sphereCurve, ProductHamiltonianODE.position, ProductHamiltonianODE.velocity, speedSq] using hqq
  · have hr := norm_ne_zero_iff.mpr hv
    exact ⟨ProductHamiltonianODE.position_inner_self a ‖v‖ q v hr hqq hqv
      (real_inner_self_eq_norm_sq v) t,
      ProductHamiltonianODE.position_inner_velocity a ‖v‖ q v hr hqq hqv
        (real_inner_self_eq_norm_sq v) t,
      (ProductHamiltonianODE.velocity_inner_self a ‖v‖ q v hqq hqv
        (real_inner_self_eq_norm_sq v) t).trans (real_inner_self_eq_norm_sq v).symm⟩
def constraints (z : State E F) : Prop :=
  ⟪z.1.1, z.1.1⟫ = 1 ∧ ⟪z.1.1, z.1.2⟫ = 0 ∧
  ⟪z.2.1, z.2.1⟫ = 1 ∧ ⟪z.2.1, z.2.2⟫ = 0
theorem curve_constraints {z : State E F} (hz : constraints z) (t : ℝ) : constraints (curve z t) := by
  have h₁ := sphereCurve_constraints (coefficient₁ z.1.2 z.2.2) z.1.1 z.1.2 hz.1 hz.2.1 t
  have h₂ := sphereCurve_constraints (coefficient₂ z.1.2 z.2.2) z.2.1 z.2.2 hz.2.2.1 hz.2.2.2 t
  exact ⟨h₁.1, h₁.2.1, h₂.1, h₂.2.1⟩
theorem curve_speeds {z : State E F} (hz : constraints z) (t : ℝ) :
    speedSq (curve z t).1.2 = speedSq z.1.2 ∧ speedSq (curve z t).2.2 = speedSq z.2.2 := by
  exact ⟨(sphereCurve_constraints _ z.1.1 z.1.2 hz.1 hz.2.1 t).2.2,
    (sphereCurve_constraints _ z.2.1 z.2.2 hz.2.2.1 hz.2.2.2 t).2.2⟩
theorem curve_energy {z : State E F} (hz : constraints z) (t : ℝ) :
    energy (curve z t).1.2 (curve z t).2.2 = energy z.1.2 z.2.2 := by
  simp only [energy, (curve_speeds hz t).1, (curve_speeds hz t).2]
theorem isIntegralCurve_curve {z : State E F} (hz : constraints z) :
    IsIntegralCurve (curve z) (fun _ => field) := by
  intro t
  have h := (hasDerivAt_sphereCurve (coefficient₁ z.1.2 z.2.2) z.1.1 z.1.2 t).prodMk
    (hasDerivAt_sphereCurve (coefficient₂ z.1.2 z.2.2) z.2.1 z.2.2 t)
  have h₁ : coefficient₁ (curve z t).1.2 (curve z t).2.2 = coefficient₁ z.1.2 z.2.2 := by
    simp only [coefficient₁, energy, (curve_speeds hz t).1, (curve_speeds hz t).2]
  have h₂ : coefficient₂ (curve z t).1.2 (curve z t).2.2 = coefficient₂ z.1.2 z.2.2 := by
    simp only [coefficient₂, energy, (curve_speeds hz t).1, (curve_speeds hz t).2]
  convert! h using 1
  change field (curve z t) = _
  simp only [field, h₁, h₂, (curve_speeds hz t).1, (curve_speeds hz t).2]
  rfl
theorem hasDerivAt_hamiltonian {v : ℝ → E} {w : ℝ → F} {v' : E} {w' : F} {t : ℝ}
    (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t)
    (hE : energy (v t) (w t) ≠ 0) :
    HasDerivAt (fun s => hamiltonian (v s) (w s))
      (coefficient₁ (v t) (w t) * ⟪v t, v'⟫ + coefficient₂ (v t) (w t) * ⟪w t, w'⟫) t := by
  have hA := hv.inner ℝ hv
  have hB := hw.inner ℝ hw
  have h := hA.div (hA.add hB) hE
  convert! h using 1
  dsimp [coefficient₁, coefficient₂, energy, speedSq]
  rw [real_inner_comm v' (v t), real_inner_comm w' (w t)]
  field_simp [hE]
  ring
theorem hamiltonian_pairing (z dz : State E F)
    (h₁ : ⟪z.1.1, dz.1.1⟫ = 0) (h₂ : ⟪z.2.1, dz.2.1⟫ = 0) :
    ⟪(field z).1.1, dz.1.2⟫ - ⟪(field z).1.2, dz.1.1⟫ +
      (⟪(field z).2.1, dz.2.2⟫ - ⟪(field z).2.2, dz.2.1⟫) =
      coefficient₁ z.1.2 z.2.2 * ⟪z.1.2, dz.1.2⟫ +
      coefficient₂ z.1.2 z.2.2 * ⟪z.2.2, dz.2.2⟫ := by
  simp [field, inner_smul_left, h₁, h₂]
theorem hasDerivAt_energy_zero {γ : ℝ → State E F} {t : ℝ}
    (hγ : HasDerivAt γ (field (γ t)) t) (htangent : constraints (γ t)) :
    HasDerivAt (fun s => energy (γ s).1.2 (γ s).2.2) 0 t := by
  have hv := hγ.hasFDerivAt.fst.snd.hasDerivAt
  have hw := hγ.hasFDerivAt.snd.snd.hasDerivAt
  have h := (hv.inner ℝ hv).add (hw.inner ℝ hw)
  have h₁ : ⟪(γ t).1.2, (γ t).1.1⟫ = 0 := by rw [real_inner_comm]; exact htangent.2.1
  have h₂ : ⟪(γ t).2.2, (γ t).2.1⟫ = 0 := by rw [real_inner_comm]; exact htangent.2.2.2
  convert! h using 1 <;> simp [field, energy, speedSq, inner_smul_left, inner_smul_right,
    htangent.2.1, htangent.2.2.2, h₁, h₂]
end OMA.SpherePairFlow
end
end
section
noncomputable section
open Bundle Set Filter Function ContinuousLinearMap
open scoped Manifold Topology ContDiff RealInnerProductSpace
namespace OMA.ProductInducedMetric
open OMA.S_mo_473763
theorem original_hamiltonian_eq_ambient (z : Cotangent (model 2 1) (Base 2 1)) :
    letI := productRiemannianBundle 2 1
    hamiltonian (model 2 1) z = SpherePairFlow.hamiltonian (momentum₁ 2 1 z) (momentum₂ 2 1 z) := by
  letI := productRiemannianBundle 2 1
  rw [hamiltonian_sphere_two_circle]
  rfl
theorem momentum_energy_pos (m n : ℕ) (z : Cotangent (model m n) (Base m n))
    (hz : z.2 ≠ 0) : 0 < SpherePairFlow.energy (momentum₁ m n z) (momentum₂ m n z) := by
  have h := metricInner_pos m n z.1 (sharp m n z) ((sharp_ne_zero_iff m n z).mpr hz)
  exact h
theorem embedding_chart_differentiableAt (m n : ℕ)
    (a : Cotangent (model m n) (Base m n)) {x : Phase (ModelVector m n)}
    (hx : x ∈ (extChartAt (cotangentModel (model m n)) a).target) :
    DiffAt ℝ (cotangentEmbedding m n ∘
      (extChartAt (cotangentModel (model m n)) a).symm) x := by
  exact (((cotangentEmbedding_contMDiff m n _).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp x
    ((contMDiffOn_extChartAt_symm (I := cotangentModel (model m n)) (n := 1) a).contMDiffAt
      (extChartAt_target_mem_nhds' hx))).mdifferentiableAt one_ne_zero |>.differentiableAt
theorem embedding_chart_position_derivatives_tangent (m n : ℕ)
    (a : Cotangent (model m n) (Base m n)) {x : Phase (ModelVector m n)}
    (hx : x ∈ (extChartAt (cotangentModel (model m n)) a).target)
    (v : Phase (ModelVector m n)) :
    let J := cotangentEmbedding m n ∘ (extChartAt (cotangentModel (model m n)) a).symm
    ⟪(J x).1.1, (fderiv ℝ J x v).1.1⟫ = 0 ∧
      ⟪(J x).2.1, (fderiv ℝ J x v).2.1⟫ = 0 := by
  let J := cotangentEmbedding m n ∘ (extChartAt (cotangentModel (model m n)) a).symm
  have hJ := embedding_chart_differentiableAt m n a hx
  have h₁ : (fun y => ⟪(J y).1.1, (J y).1.1⟫) = fun _ => (1 : ℝ) := by
    funext y
    have h := (cotangentEmbedding_constraints m n
      ((extChartAt (cotangentModel (model m n)) a).symm y)).1
    rw [real_inner_self_eq_norm_sq]
    change ‖(cotangentEmbedding m n ((extChartAt (cotangentModel (model m n)) a).symm y)).1.1‖ ^ 2 = 1
    rw [h, one_pow]
  have h₂ : (fun y => ⟪(J y).2.1, (J y).2.1⟫) = fun _ => (1 : ℝ) := by
    funext y
    have h := (cotangentEmbedding_constraints m n
      ((extChartAt (cotangentModel (model m n)) a).symm y)).2.2.1
    rw [real_inner_self_eq_norm_sq]
    change ‖(cotangentEmbedding m n ((extChartAt (cotangentModel (model m n)) a).symm y)).2.1‖ ^ 2 = 1
    rw [h, one_pow]
  have hd₁ := hJ.hasFDerivAt.fst.fst.inner ℝ hJ.hasFDerivAt.fst.fst
  have hd₂ := hJ.hasFDerivAt.snd.fst.inner ℝ hJ.hasFDerivAt.snd.fst
  change HasFDeriv (fun y => ⟪(J y).1.1, (J y).1.1⟫) _ x at hd₁
  change HasFDeriv (fun y => ⟪(J y).2.1, (J y).2.1⟫) _ x at hd₂
  rw [h₁] at hd₁
  rw [h₂] at hd₂
  have he₁ := congrArg (fun L : Phase (ModelVector m n) →L[ℝ] ℝ => L v)
    (hd₁.unique (hasFDerivAt_const (1 : ℝ) x))
  have he₂ := congrArg (fun L : Phase (ModelVector m n) →L[ℝ] ℝ => L v)
    (hd₂.unique (hasFDerivAt_const (1 : ℝ) x))
  change ⟪(J x).1.1, (fderiv ℝ J x v).1.1⟫ + ⟪(fderiv ℝ J x v).1.1, (J x).1.1⟫ = 0 at he₁
  change ⟪(J x).2.1, (fderiv ℝ J x v).2.1⟫ + ⟪(fderiv ℝ J x v).2.1, (J x).2.1⟫ = 0 at he₂
  rw [real_inner_comm (J x).1.1 (fderiv ℝ J x v).1.1] at he₁
  rw [real_inner_comm (J x).2.1 (fderiv ℝ J x v).2.1] at he₂
  constructor <;> linarith
theorem original_chart_hamiltonian_derivative
    (a : Cotangent (model 2 1) (Base 2 1)) {x : Phase (ModelVector 2 1)}
    (hx : x ∈ (extChartAt (cotangentModel (model 2 1)) a).target)
    (hz : ((extChartAt (cotangentModel (model 2 1)) a).symm x).2 ≠ 0)
    (v : Phase (ModelVector 2 1)) :
    letI := productRiemannianBundle 2 1
    let J := cotangentEmbedding 2 1 ∘ (extChartAt (cotangentModel (model 2 1)) a).symm
    fderiv ℝ (hamiltonian (model 2 1) ∘ (extChartAt (cotangentModel (model 2 1)) a).symm) x v =
      SpherePairFlow.coefficient₁ (J x).1.2 (J x).2.2 * ⟪(J x).1.2, (fderiv ℝ J x v).1.2⟫ +
      SpherePairFlow.coefficient₂ (J x).1.2 (J x).2.2 * ⟪(J x).2.2, (fderiv ℝ J x v).2.2⟫ := by
  letI := productRiemannianBundle 2 1
  letI := productRiemannianBundle_smooth 2 1
  let c := extChartAt (cotangentModel (model 2 1)) a
  let J := cotangentEmbedding 2 1 ∘ c.symm
  have hJ := embedding_chart_differentiableAt 2 1 a hx
  have hη : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    convert! (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1 <;> simp
  have hline : HasDerivAt (fun t : ℝ => J (x + t • v)) (fderiv ℝ J x v) 0 := by
    convert! hJ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hη (by simp) using 1
  have hE : SpherePairFlow.energy (J x).1.2 (J x).2.2 ≠ 0 :=
    ne_of_gt (momentum_energy_pos 2 1 (c.symm x) hz)
  have hconcrete := SpherePairFlow.hasDerivAt_hamiltonian hline.fst.snd hline.snd.snd
    (show SpherePairFlow.energy (J (x + (0 : ℝ) • v)).1.2
      (J (x + (0 : ℝ) • v)).2.2 ≠ 0 by simpa using hE)
  simp only [zero_smul, add_zero] at hconcrete
  have hp : x.2 ≠ 0 := (CotangentChartAudit.cotangent_extChartAt_symm_ne_zero_iff
    (model 2 1) a x hx).mp hz
  have hH := (CotangentChartAudit.contDiffAt_chartHamiltonian (model 2 1) a hx hp).differentiableAt
    (by simp)
  have horiginal := hH.hasFDerivAt.comp_hasDerivAt_of_eq 0 hη (by simp)
  have heq : ((hamiltonian (model 2 1) ∘ c.symm) ∘ (fun t : ℝ => x + t • v)) =
      (fun t => SpherePairFlow.hamiltonian (J (x + t • v)).1.2 (J (x + t • v)).2.2) := by
    funext t
    exact original_hamiltonian_eq_ambient (c.symm (x + t • v))
  rw [heq] at horiginal
  exact horiginal.unique hconcrete
theorem obeysHamiltonianEquation_of_ambient_field
    (X : Vector (cotangentModel (model 2 1)) (Cotangent (model 2 1) (Base 2 1)))
    (hfield : ∀ z : Cotangent (model 2 1) (Base 2 1), z.2 ≠ 0 →
      mvfderiv (cotangentModel (model 2 1)) (cotangentEmbedding 2 1) z (X z) =
        SpherePairFlow.field (cotangentEmbedding 2 1 z)) :
    letI := productRiemannianBundle 2 1
    obeysHamiltonianEquation (model 2 1) X := by
  letI := productRiemannianBundle 2 1
  letI := productRiemannianBundle_smooth 2 1
  intro a z hz hsrc
  let c := extChartAt (cotangentModel (model 2 1)) a
  have hx : c z ∈ c.target := c.map_source hsrc
  have hp : (c z).2 ≠ 0 :=
    mt (CotangentChartAudit.cotangent_extChartAt_snd_eq_zero_iff
      (model 2 1) a z hsrc).mp hz
  have hH := (CotangentChartAudit.contDiffAt_chartHamiltonian (model 2 1) a hx hp).differentiableAt
    (by simp)
  apply hH.hasFDerivAt.congr_fderiv
  apply clExt
  intro v
  let J := cotangentEmbedding 2 1 ∘ c.symm
  have hcan := cotangentEmbedding_omega_in_chart 2 1 a hx
    (mfderiv (cotangentModel (model 2 1)) 𝓘(ℝ, Phase (ModelVector 2 1)) c z (X z)) v
  have hpush := CanonicalImmersion.fderiv_inverse_chart_apply
    (cotangentModel (model 2 1)) a z hsrc
    ((cotangentEmbedding_contMDiff 2 1 z).mdifferentiableAt (by simp)) (X z)
  have hfield' : fderiv ℝ J (c z)
      (mfderiv (cotangentModel (model 2 1)) 𝓘(ℝ, Phase (ModelVector 2 1)) c z (X z)) =
      SpherePairFlow.field (cotangentEmbedding 2 1 z) := hpush.trans (hfield z hz)
  rw [hfield'] at hcan
  have htan := embedding_chart_position_derivatives_tangent 2 1 a hx v
  have hpai := SpherePairFlow.hamiltonian_pairing (J (c z)) (fderiv ℝ J (c z) v) htan.1 htan.2
  have hz' : (c.symm (c z)).2 ≠ 0 := by
    have transport (w : Cotangent (model 2 1) (Base 2 1)) (heq : w = z) : w.2 ≠ 0 := by
      subst w
      exact hz
    exact transport _ (c.left_inv hsrc)
  have hder := original_chart_hamiltonian_derivative a hx
    hz' v
  dsimp only at hder
  change fderiv ℝ (hamiltonian (model 2 1) ∘ c.symm) (c z) v =
    SpherePairFlow.coefficient₁ (J (c z)).1.2 (J (c z)).2.2 *
      ⟪(J (c z)).1.2, (fderiv ℝ J (c z) v).1.2⟫ +
    SpherePairFlow.coefficient₂ (J (c z)).1.2 (J (c z)).2.2 *
      ⟪(J (c z)).2.2, (fderiv ℝ J (c z) v).2.2⟫ at hder
  have hJz : J (c z) = cotangentEmbedding 2 1 z := by
    simp only [J, compApply, c.left_inv hsrc]
  rw [hJz] at hpai hder
  change _ = omega _ v
  rw [hder]
  change ambientOmega 2 1 (SpherePairFlow.field (cotangentEmbedding 2 1 z))
    (fderiv ℝ J (c z) v) = _ at hcan
  unfold ambientOmega at hcan
  linarith
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle FiberBundle Metric Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
abbrev LowerDomain (m n : ℕ) := Base m n × (Ambient m × Ambient n)
abbrev lowerModel (m n : ℕ) := (model m n).prod 𝓘(ℝ, Ambient m × Ambient n)
def lowerCovector (m n : ℕ) (q : Base m n) (v : Ambient m) (w : Ambient n) :
    Tan (model m n) q →L[ℝ] Bundle.Trivial (Base m n) ℝ q :=
  (innerSL ℝ v).comp (inclusionDerivative₁ m n q) +
  (innerSL ℝ w).comp (inclusionDerivative₂ m n q)
def lower (m n : ℕ) (z : LowerDomain m n) : S_mo_473763.Cotangent (model m n) (Base m n) :=
  ⟨z.1, lowerCovector m n z.1 z.2.1 z.2.2⟩
theorem lowerCovector_coordinates (m n : ℕ) (q p : Base m n) (v : Ambient m) (w : Ambient n) :
    inCoordinates (ModelVector m n) (Tan (model m n))
      ℝ (Bundle.Trivial (Base m n) ℝ) q p q p (lowerCovector m n p v w) =
      (innerSL ℝ v).comp (derivativeCoordinates₁ m n q p) +
      (innerSL ℝ w).comp (derivativeCoordinates₂ m n q p) := by
  apply clExt
  intro u
  simp [inCoordinates, lowerCovector, derivativeCoordinates₁_apply, derivativeCoordinates₂_apply]
theorem lowerCoordinates_contMDiffAt (m n : ℕ) (z : LowerDomain m n) :
    ContMDiffAt (lowerModel m n) 𝓘(ℝ, ModelVector m n →L[ℝ] ℝ) ∞
      (fun p => (innerSL ℝ p.2.1).comp (derivativeCoordinates₁ m n z.1 p.1) +
        (innerSL ℝ p.2.2).comp (derivativeCoordinates₂ m n z.1 p.1)) z := by
  have hbase : ContMDiffAt (lowerModel m n) (model m n) ∞ (fun p : LowerDomain m n => p.1) z :=
    contMDiffAt_fst
  have hmom : ContMDiffAt (lowerModel m n) 𝓘(ℝ, Ambient m × Ambient n) ∞
      (fun p : LowerDomain m n => p.2) z := contMDiffAt_snd
  have hv : ContMDiffAt (lowerModel m n) 𝓘(ℝ, Ambient m) ∞ (fun p : LowerDomain m n => p.2.1) z :=
    (ContinuousLinearMap.fst ℝ (Ambient m) (Ambient n)).contMDiffAt.comp z hmom
  have hw : ContMDiffAt (lowerModel m n) 𝓘(ℝ, Ambient n) ∞ (fun p : LowerDomain m n => p.2.2) z :=
    (ContinuousLinearMap.snd ℝ (Ambient m) (Ambient n)).contMDiffAt.comp z hmom
  let B₁ : Ambient m →L[ℝ] Ambient m →L[ℝ] ℝ := innerSL ℝ
  let B₂ : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := innerSL ℝ
  exact ((B₁.contMDiffAt.comp z hv).clm_comp ((derivativeCoordinates₁_smooth m n z.1).comp z hbase)).add
    ((B₂.contMDiffAt.comp z hw).clm_comp ((derivativeCoordinates₂_smooth m n z.1).comp z hbase))
theorem lower_contMDiff (m n : ℕ) :
    ContMDiff (lowerModel m n) (S_mo_473763.cotangentModel (model m n)) ∞ (lower m n) := by
  intro z
  change ContMDiffAt (lowerModel m n) (S_mo_473763.cotangentModel (model m n)) ∞
    (fun p : LowerDomain m n => (⟨p.1, lowerCovector m n p.1 p.2.1 p.2.2⟩ :
      S_mo_473763.Cotangent (model m n) (Base m n))) z
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_fst, ?_⟩
  apply (lowerCoordinates_contMDiffAt m n z).congr_of_eventuallyEq
  filter_upwards [] with p
  exact lowerCovector_coordinates m n z.1 p.1 p.2.1 p.2.2
theorem lower_momenta (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    lower m n (z.1, (momentum₁ m n z, momentum₂ m n z)) = z := by
  cases z with
  | mk q p =>
    have hp : lowerCovector m n q (momentum₁ m n ⟨q, p⟩) (momentum₂ m n ⟨q, p⟩) = p := by
      apply clExt
      intro v
      exact (covector_eq_ambient_pairing m n ⟨q, p⟩ v).symm
    exact congrArg (fun a : Tan (model m n) q →L[ℝ] Bundle.Trivial (Base m n) ℝ q =>
      (⟨q, a⟩ : S_mo_473763.Cotangent (model m n) (Base m n))) hp
theorem cotangentEmbedding_lower_of_tangent (m n : ℕ) (q : Base m n)
    (v : Ambient m) (w : Ambient n)
    (hv : ⟪(q.1 : Ambient m), v⟫ = 0) (hw : ⟪(q.2 : Ambient n), w⟫ = 0) :
    cotangentEmbedding m n (lower m n (q, (v, w))) = (((q.1 : Ambient m), v), ((q.2 : Ambient n), w)) := by
  let := productRiemannianBundle m n
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hv' : v ∈ (SphereInducedMetric.inclusionDerivative m q.1).range := by
    change v ∈ (mvfderiv (𝓡 m) Subtype.val q.1).range
    rw [range_mvfderiv_subtypeVal (n := m) q.1]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv
  have hw' : w ∈ (SphereInducedMetric.inclusionDerivative n q.2).range := by
    change w ∈ (mvfderiv (𝓡 n) Subtype.val q.2).range
    rw [range_mvfderiv_subtypeVal (n := n) q.2]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw
  obtain ⟨u₁, hu₁⟩ := hv'
  obtain ⟨u₂, hu₂⟩ := hw'
  let u : Tan (model m n) q := (u₁, u₂)
  have h₁ : inclusionDerivative₁ m n q u = v := by
    convert! (inclusionDerivative₁_apply m n q u).trans hu₁ using 1
  have h₂ : inclusionDerivative₂ m n q u = w := by
    convert! (inclusionDerivative₂_apply m n q u).trans hu₂ using 1
  have hsharp : sharp m n (lower m n (q, (v, w))) = u := by
    apply ext_inner_right ℝ
    intro a
    change Tan (model m n) q at a
    have hp : metricInner m n q u a = lowerCovector m n q v w a := by
      rw [metricInner_apply, h₁, h₂]
      rfl
    exact (sharp_inner m n (lower m n (q, (v, w))) a).trans
      ((product_inner_eq m n q u a).trans hp).symm
  change (((q.1 : Ambient m), inclusionDerivative₁ m n q (sharp m n (lower m n (q, (v, w))))),
    ((q.2 : Ambient n), inclusionDerivative₂ m n q (sharp m n (lower m n (q, (v, w)))))) = _
  rw [hsharp, h₁, h₂]
theorem cotangentEmbedding_injective (m n : ℕ) : Function.Injective (cotangentEmbedding m n) := by
  intro z w h
  have hq : z.1 = w.1 := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun p : AmbientPhase m n => p.1.1) h
    · apply Subtype.ext
      exact congrArg (fun p : AmbientPhase m n => p.2.1) h
  have hv : momentum₁ m n z = momentum₁ m n w := congrArg (fun p : AmbientPhase m n => p.1.2) h
  have hw : momentum₂ m n z = momentum₂ m n w := congrArg (fun p : AmbientPhase m n => p.2.2) h
  calc
    z = lower m n (z.1, (momentum₁ m n z, momentum₂ m n z)) := (lower_momenta m n z).symm
    _ = lower m n (w.1, (momentum₁ m n w, momentum₂ m n w)) := by rw [hq, hv, hw]
    _ = w := lower_momenta m n w
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle FiberBundle Metric Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
theorem cotangentEmbedding_flowConstraints (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    SpherePairFlow.constraints (cotangentEmbedding m n z) := by
  have h := cotangentEmbedding_constraints m n z
  refine ⟨?_, h.2.1, ?_, h.2.2.2⟩
  · rw [real_inner_self_eq_norm_sq, h.1]
    norm_num
  · rw [real_inner_self_eq_norm_sq, h.2.2.1]
    norm_num
theorem ambientCurve_contDiff (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ContDiff ℝ ∞ (SpherePairFlow.curve (cotangentEmbedding m n z)) := by
  unfold SpherePairFlow.curve SpherePairFlow.sphereCurve
    ProductHamiltonianODE.position ProductHamiltonianODE.velocity
  fun_prop
theorem curve_position₁_mem (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) :
    (SpherePairFlow.curve (cotangentEmbedding m n z) t).1.1 ∈ Sphere m := by
  have h := (SpherePairFlow.curve_constraints (cotangentEmbedding_flowConstraints m n z) t).1
  rw [real_inner_self_eq_norm_sq] at h
  have hn : ‖(SpherePairFlow.curve (cotangentEmbedding m n z) t).1.1‖ = 1 := by
    nlinarith [norm_nonneg (SpherePairFlow.curve (cotangentEmbedding m n z) t).1.1]
  simpa only [Sphere, SphereInducedMetric.Sphere, Metric.mem_sphere, dist_zero_right] using hn
theorem curve_position₂_mem (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) :
    (SpherePairFlow.curve (cotangentEmbedding m n z) t).2.1 ∈ Sphere n := by
  have h := (SpherePairFlow.curve_constraints (cotangentEmbedding_flowConstraints m n z) t).2.2.1
  rw [real_inner_self_eq_norm_sq] at h
  have hn : ‖(SpherePairFlow.curve (cotangentEmbedding m n z) t).2.1‖ = 1 := by
    nlinarith [norm_nonneg (SpherePairFlow.curve (cotangentEmbedding m n z) t).2.1]
  simpa only [Sphere, SphereInducedMetric.Sphere, Metric.mem_sphere, dist_zero_right] using hn
def firstPositionCurve (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) : ℝ → Sphere m :=
  Set.codRestrict (fun t => (SpherePairFlow.curve (cotangentEmbedding m n z) t).1.1) (Sphere m)
    (curve_position₁_mem m n z)
def secondPositionCurve (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) : ℝ → Sphere n :=
  Set.codRestrict (fun t => (SpherePairFlow.curve (cotangentEmbedding m n z) t).2.1) (Sphere n)
    (curve_position₂_mem m n z)
def baseCurve (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) : Base m n :=
  (firstPositionCurve m n z t, secondPositionCurve m n z t)
def curveData (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) : LowerDomain m n :=
  (baseCurve m n z t, ((SpherePairFlow.curve (cotangentEmbedding m n z) t).1.2,
    (SpherePairFlow.curve (cotangentEmbedding m n z) t).2.2))
def cotangentCurve (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) :
    S_mo_473763.Cotangent (model m n) (Base m n) := lower m n (curveData m n z t)
theorem baseCurve_contMDiff (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ContMDiff 𝓘(ℝ, ℝ) (model m n) ∞ (baseCurve m n z) := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have h := ambientCurve_contDiff m n z
  have h₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 m) ∞ (firstPositionCurve m n z) :=
    h.fst.fst.contMDiff.codRestrict_sphere (n := m) (curve_position₁_mem m n z)
  have h₂ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (secondPositionCurve m n z) :=
    h.snd.fst.contMDiff.codRestrict_sphere (n := n) (curve_position₂_mem m n z)
  exact h₁.prodMk h₂
theorem curveData_contMDiff (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ContMDiff 𝓘(ℝ, ℝ) (lowerModel m n) ∞ (curveData m n z) := by
  have h := ambientCurve_contDiff m n z
  exact (baseCurve_contMDiff m n z).prodMk
    (h.fst.snd.contMDiff.prodMk_space h.snd.snd.contMDiff)
theorem cotangentCurve_contMDiff (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ContMDiff 𝓘(ℝ, ℝ) (S_mo_473763.cotangentModel (model m n)) ∞ (cotangentCurve m n z) :=
  (lower_contMDiff m n).comp (curveData_contMDiff m n z)
theorem cotangentEmbedding_cotangentCurve (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) :
    cotangentEmbedding m n (cotangentCurve m n z t) = SpherePairFlow.curve (cotangentEmbedding m n z) t := by
  have h := SpherePairFlow.curve_constraints (cotangentEmbedding_flowConstraints m n z) t
  exact cotangentEmbedding_lower_of_tangent m n (baseCurve m n z t)
    (SpherePairFlow.curve (cotangentEmbedding m n z) t).1.2
    (SpherePairFlow.curve (cotangentEmbedding m n z) t).2.2 h.2.1 h.2.2.2
theorem cotangentCurve_zero (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) : cotangentCurve m n z 0 = z := by
  apply cotangentEmbedding_injective m n
  rw [cotangentEmbedding_cotangentCurve, SpherePairFlow.curve_zero]
theorem cotangentCurve_energy (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) :
    SpherePairFlow.energy (momentum₁ m n (cotangentCurve m n z t)) (momentum₂ m n (cotangentCurve m n z t)) =
      SpherePairFlow.energy (momentum₁ m n z) (momentum₂ m n z) := by
  have h := congrArg (fun s : AmbientPhase m n => SpherePairFlow.energy s.1.2 s.2.2)
    (cotangentEmbedding_cotangentCurve m n z t)
  exact h.trans (SpherePairFlow.curve_energy (cotangentEmbedding_flowConstraints m n z) t)
theorem cotangentCurve_nonzero (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (hz : z.2 ≠ 0) (t : ℝ) :
    (cotangentCurve m n z t).2 ≠ 0 := by
  have hpos : 0 < SpherePairFlow.energy (momentum₁ m n z) (momentum₂ m n z) := by
    have h := metricInner_pos m n z.1 (sharp m n z) ((sharp_ne_zero_iff m n z).mpr hz)
    exact h
  intro ht
  have hs : sharp m n (cotangentCurve m n z t) = 0 := by
    by_contra hs
    exact (sharp_ne_zero_iff m n (cotangentCurve m n z t)).mp hs ht
  have he := cotangentCurve_energy m n z t
  have he0 : SpherePairFlow.energy (momentum₁ m n (cotangentCurve m n z t))
      (momentum₂ m n (cotangentCurve m n z t)) = 0 := by
    simp [momentum₁, momentum₂, hs, SpherePairFlow.energy, SpherePairFlow.speedSq]
  rw [he0] at he
  exact hpos.ne' he.symm
end OMA.ProductInducedMetric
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
namespace OMA.ProductInducedMetric
open OMA.S_mo_473763
def cotangentField (m n : ℕ) (z : Cotangent (model m n) (Base m n)) :
    Tan (cotangentModel (model m n)) z :=
  cotangentCurve_zero m n z ▸
    (mfderiv 𝓘(ℝ, ℝ) (cotangentModel (model m n)) (cotangentCurve m n z) 0 1)
theorem cotangentField_pushforward (m n : ℕ)
    (z : Cotangent (model m n) (Base m n)) :
    mvfderiv (cotangentModel (model m n)) (cotangentEmbedding m n) z
      (cotangentField m n z) = SpherePairFlow.field (cotangentEmbedding m n z) := by
  have hcurve := (cotangentCurve_contMDiff m n z 0).mdifferentiableAt (by simp)
  have he := (cotangentEmbedding_contMDiff m n (cotangentCurve m n z 0)).mdifferentiableAt
    (by simp)
  have hd := CanonicalImmersion.deriv_comp_eq_mvfderiv
    (cotangentModel (model m n)) he hcurve
  have hfun : cotangentEmbedding m n ∘ cotangentCurve m n z =
      SpherePairFlow.curve (cotangentEmbedding m n z) :=
    funext (cotangentEmbedding_cotangentCurve m n z)
  rw [hfun] at hd
  have hODE := SpherePairFlow.isIntegralCurve_curve
    (cotangentEmbedding_flowConstraints m n z) 0
  have hvel : deriv (SpherePairFlow.curve (cotangentEmbedding m n z)) 0 =
      SpherePairFlow.field (cotangentEmbedding m n z) := by
    simpa only [SpherePairFlow.curve_zero] using hODE.deriv
  unfold cotangentField
  rw [CanonicalImmersion.mvfderiv_apply_transport]
  exact hd.symm.trans hvel
theorem isMIntegralCurve_cotangentCurve (m n : ℕ)
    (z : Cotangent (model m n) (Base m n)) :
    IsMIntegralCurve (I := cotangentModel (model m n))
      (cotangentCurve m n z) (cotangentField m n) := by
  apply CanonicalImmersion.isMIntegralCurve_of_injective_mvfderiv
    (cotangentModel (model m n))
    (e := cotangentEmbedding m n) (Y := SpherePairFlow.field)
    (fun t => (cotangentEmbedding_contMDiff m n (cotangentCurve m n z t)).mdifferentiableAt
      (by simp))
    (fun t => (cotangentCurve_contMDiff m n z t).mdifferentiableAt (by simp))
    (fun t => cotangentEmbedding_mvfderiv_injective m n (cotangentCurve m n z t))
    (fun t => cotangentField_pushforward m n (cotangentCurve m n z t))
  intro t
  have hfun : cotangentEmbedding m n ∘ cotangentCurve m n z =
      SpherePairFlow.curve (cotangentEmbedding m n z) :=
    funext (cotangentEmbedding_cotangentCurve m n z)
  rw [hfun, cotangentEmbedding_cotangentCurve]
  exact SpherePairFlow.isIntegralCurve_curve (cotangentEmbedding_flowConstraints m n z) t
theorem isTrajectoryOn_cotangentCurve (m n : ℕ)
    (z : Cotangent (model m n) (Base m n)) (hz : z.2 ≠ 0) :
    isTrajectoryOn (model m n) (cotangentField m n) (cotangentCurve m n z) univ := by
  intro t _
  exact ⟨cotangentCurve_nonzero m n z hz t,
    (isMIntegralCurve_cotangentCurve m n z).isMIntegralCurveAt t⟩
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle FiberBundle Metric Set ContinuousLinearMap
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
def cotangentEnergy (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) : ℝ :=
  SpherePairFlow.energy (momentum₁ m n z) (momentum₂ m n z)
def cotangentEnergyLevel (m n : ℕ) (C : ℝ) :
    Set (S_mo_473763.Cotangent (model m n) (Base m n)) :=
  {z | cotangentEnergy m n z = C}
theorem cotangentEnergy_eq_norm_sq (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    cotangentEnergy m n z = ‖momentum₁ m n z‖ ^ 2 + ‖momentum₂ m n z‖ ^ 2 := by
  simp only [cotangentEnergy, SpherePairFlow.energy, SpherePairFlow.speedSq,
    real_inner_self_eq_norm_sq]
theorem cotangentEnergy_continuous (m n : ℕ) : Continuous (cotangentEnergy m n) := by
  have h₁ : Continuous (momentum₁ m n) :=
    continuous_iff_continuousAt.mpr (fun z => (momentum₁_contMDiffAt m n z).continuousAt)
  have h₂ : Continuous (momentum₂ m n) :=
    continuous_iff_continuousAt.mpr (fun z => (momentum₂_contMDiffAt m n z).continuousAt)
  exact (h₁.inner h₁).add (h₂.inner h₂)
theorem momenta_zero_iff_covector_zero (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    (momentum₁ m n z = 0 ∧ momentum₂ m n z = 0) ↔ z.2 = 0 := by
  classical
  constructor
  · rintro ⟨h₁, h₂⟩
    apply clExt
    intro v
    rw [covector_eq_ambient_pairing m n z v, h₁, h₂]
    simp only [inner_zero_left, add_zero, ContinuousLinearMap.zero_apply]
  · intro hz
    have hsharp : sharp m n z = 0 := by
      by_contra h
      exact ((sharp_ne_zero_iff m n z).mp h) hz
    constructor
    · simp only [momentum₁, hsharp, map_zero]
    · simp only [momentum₂, hsharp, map_zero]
theorem cotangentEnergy_eq_zero_of_covector_zero (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (hz : z.2 = 0) :
    cotangentEnergy m n z = 0 := by
  obtain ⟨h₁, h₂⟩ := (momenta_zero_iff_covector_zero m n z).mpr hz
  simp only [cotangentEnergy_eq_norm_sq, h₁, h₂, norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero]
theorem cotangentEnergy_pos (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (hz : z.2 ≠ 0) :
    0 < cotangentEnergy m n z := by
  have hm : momentum₁ m n z ≠ 0 ∨ momentum₂ m n z ≠ 0 := by
    by_cases h₁ : momentum₁ m n z = 0
    · right
      intro h₂
      exact hz ((momenta_zero_iff_covector_zero m n z).mp ⟨h₁, h₂⟩)
    · exact Or.inl h₁
  exact SpherePairFlow.energy_pos hm
theorem cotangentEnergy_momentum_bounds (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) {C : ℝ}
    (hz : cotangentEnergy m n z = C) :
    ‖momentum₁ m n z‖ ≤ C + 1 ∧ ‖momentum₂ m n z‖ ≤ C + 1 := by
  rw [cotangentEnergy_eq_norm_sq] at hz
  constructor
  · nlinarith [norm_nonneg (momentum₁ m n z), sq_nonneg (‖momentum₁ m n z‖ - 1),
      sq_nonneg ‖momentum₂ m n z‖]
  · nlinarith [norm_nonneg (momentum₂ m n z), sq_nonneg (‖momentum₂ m n z‖ - 1),
      sq_nonneg ‖momentum₁ m n z‖]
theorem isCompact_cotangentEnergyLevel (m n : ℕ) (C : ℝ) :
    IsCompact (cotangentEnergyLevel m n C) := by
  let A : Set (LowerDomain m n) :=
    univ ×ˢ (closedBall (0 : Ambient m) (C + 1) ×ˢ closedBall (0 : Ambient n) (C + 1))
  have hA : IsCompact A :=
    isCompact_univ.prod ((isCompact_closedBall (0 : Ambient m) (C + 1)).prod
      (isCompact_closedBall (0 : Ambient n) (C + 1)))
  have hclosed : IsClosed (cotangentEnergyLevel m n C) :=
    isClosed_eq (cotangentEnergy_continuous m n) continuous_const
  apply (hA.image (lower_contMDiff m n).continuous).of_isClosed_subset hclosed
  intro z hz
  obtain ⟨h₁, h₂⟩ := cotangentEnergy_momentum_bounds m n z hz
  refine ⟨(z.1, (momentum₁ m n z, momentum₂ m n z)), ?_, lower_momenta m n z⟩
  exact ⟨mem_univ _, mem_closedBall_zero_iff.mpr h₁, mem_closedBall_zero_iff.mpr h₂⟩
theorem cotangentEnergyLevel_subset_punctured (m n : ℕ) {C : ℝ} (hC : 0 < C) :
    cotangentEnergyLevel m n C ⊆
      {z : S_mo_473763.Cotangent (model m n) (Base m n) | z.2 ≠ 0} := by
  intro z hz hzero
  exact (ne_of_gt hC) (hz.symm.trans (cotangentEnergy_eq_zero_of_covector_zero m n z hzero))
theorem compact_energy_level_through (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (hz : z.2 ≠ 0) :
    IsCompact (cotangentEnergyLevel m n (cotangentEnergy m n z)) ∧
      cotangentEnergyLevel m n (cotangentEnergy m n z) ⊆
        {w : S_mo_473763.Cotangent (model m n) (Base m n) | w.2 ≠ 0} ∧
      z ∈ cotangentEnergyLevel m n (cotangentEnergy m n z) :=
  ⟨isCompact_cotangentEnergyLevel m n _,
    cotangentEnergyLevel_subset_punctured m n (cotangentEnergy_pos m n z hz), rfl⟩
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle Set Filter Function
open scoped Manifold Topology ContDiff
namespace OMA.ProductInducedMetric
open OMA.S_mo_473763
theorem cotangentField_obeysHamiltonianEquation :
    letI := productRiemannianBundle 2 1
    obeysHamiltonianEquation (model 2 1) (cotangentField 2 1) :=
  obeysHamiltonianEquation_of_ambient_field (cotangentField 2 1)
    (fun z _hz => cotangentField_pushforward 2 1 z)
theorem compactOrbits_cotangentField :
    compactOrbits (model 2 1) (cotangentField 2 1) := by
  letI := productRiemannianBundle 2 1
  letI := productRiemannianBundle_smooth 2 1
  letI : Hausdorff (Cotangent (model 2 1) (Base 2 1)) := BundleTopology.totalSpace_t2Space
  intro z hz
  obtain ⟨hcompact, hsubset, hzK⟩ := compact_energy_level_through 2 1 z hz
  refine ⟨cotangentEnergyLevel 2 1 (cotangentEnergy 2 1 z), hcompact, hsubset, hzK,
    ⟨cotangentCurve 2 1 z, cotangentCurve_zero 2 1 z, isTrajectoryOn_cotangentCurve 2 1 z hz⟩, ?_⟩
  intro γ J _hJo hJ hzero hγ0 hγ
  have hκ := isTrajectoryOn_cotangentCurve 2 1 z hz
  have heq : EqOn (cotangentCurve 2 1 z) γ J :=
    FlowContinuation.integralCurve_eqOn_of_preconnected hJ
      (fun t _ht =>
        (CotangentChartAudit.contMDiffAt_originalHamiltonianField (model 2 1)
          cotangentField_obeysHamiltonianEquation (cotangentCurve 2 1 z t)
          (hκ t (mem_univ t)).1).of_le (by simp))
      (fun t _ht => (hκ t (mem_univ t)).2)
      (fun t ht => (hγ t ht).2) hzero
      ((cotangentCurve_zero 2 1 z).trans hγ0.symm)
  intro t ht
  rw [← heq ht]
  exact cotangentCurve_energy 2 1 z t
end OMA.ProductInducedMetric
end
end

theorem OMA.solution : OMA.R_mo_473763_R1.H3 :=
  ⟨OMA.ProductInducedMetric.productRiemannianBundle 2 1,
    OMA.ProductInducedMetric.productRiemannianBundle_smooth 2 1,
    OMA.ProductInducedMetric.cotangentField 2 1,
    OMA.ProductInducedMetric.cotangentField_obeysHamiltonianEquation,
    OMA.ProductInducedMetric.compactOrbits_cotangentField⟩
