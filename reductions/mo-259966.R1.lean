import OMAStatements.S_mo_259966

open Bundle Complex Filter Topology Set Metric Finset Matrix
open scoped Manifold ContDiff

namespace OMA.R_mo_259966_R1

noncomputable section

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι) {U : Set ℂ}
    {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun w => ∏ i ∈ s, f i w) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a t ha ih =>
    have h1 : (fun w => ∏ i ∈ insert a t, f i w) = fun w => f a w * ∏ i ∈ t, f i w := by
      ext w; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_det {r : ℕ} {U : Set ℂ} {M : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun w => M w a b) U) :
    DifferentiableOn ℂ (fun w => (M w).det) U := by
  have heq : (fun w => (M w).det) = fun w => ∑ σ : Equiv.Perm (Fin r),
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin r, M w (σ k) k) := by
    ext w; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (differentiableOn_finset_prod Finset.univ fun k _ => hM (σ k) k)

private lemma differentiableOn_adjugate {r : ℕ} {U : Set ℂ} {M : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun w => M w a b) U) (a b : Fin r) :
    DifferentiableOn ℂ (fun w => (M w).adjugate a b) U := by
  have heq : (fun w => (M w).adjugate a b) = fun w => ((M w).updateRow b (Pi.single a 1)).det := by
    ext w; exact Matrix.adjugate_apply (M w) a b
  rw [heq]
  refine differentiableOn_det fun c d => ?_
  by_cases hcb : c = b
  · subst hcb
    have h1 : (fun w => (M w).updateRow c (Pi.single a 1) c d) =
        fun _ => Pi.single (M := fun _ => ℂ) a (1 : ℂ) d := by
      ext w; simp [Matrix.updateRow_apply]
    rw [h1]; exact differentiableOn_const _
  · have h1 : (fun w => (M w).updateRow b (Pi.single a 1) c d) = fun w => M w c d := by
      ext w; simp [Matrix.updateRow_apply, hcb]
    rw [h1]; exact hM c d

private lemma differentiableOn_matrix_inv {r : ℕ} {U : Set ℂ} {M : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun w => M w a b) U)
    (hU : ∀ w ∈ U, IsUnit (M w)) (a b : Fin r) :
    DifferentiableOn ℂ (fun w => (M w)⁻¹ a b) U := by
  have hdet_ne : ∀ w ∈ U, (M w).det ≠ 0 := fun w hw =>
    ((Matrix.isUnit_iff_isUnit_det (M w)).mp (hU w hw)).ne_zero
  have h1 : DifferentiableOn ℂ (fun w => ((M w).det)⁻¹ * (M w).adjugate a b) U :=
    ((differentiableOn_det hM).inv hdet_ne).mul (differentiableOn_adjugate hM a b)
  refine h1.congr fun w hw => ?_
  have hd : IsUnit (M w).det := (Matrix.isUnit_iff_isUnit_det (M w)).mp (hU w hw)
  rw [Matrix.nonsing_inv_apply (M w) hd]
  simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1
  exact Units.val_inv_eq_inv_val hd.unit

private lemma disc_toFun_mem_ball {X : Type} [TopologicalSpace X]
    {b : OpenPartialHomeomorph X ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : X} (hx : x ∈ b.source ∩ b ⁻¹' ball c ρ) :
    (b x - c) / (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]
  simpa [mem_ball, dist_eq_norm] using hx.2

private lemma disc_left_inv {X : Type} [TopologicalSpace X]
    {b : OpenPartialHomeomorph X ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : X} (hx : x ∈ b.source ∩ b ⁻¹' ball c ρ) :
    b.symm (c + (ρ : ℂ) * ((b x - c) / (ρ : ℂ))) = x := by
  have hr : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have h1 : c + (ρ : ℂ) * ((b x - c) / (ρ : ℂ)) = b x := by field_simp [hr]; ring
  rw [h1]; exact b.left_inv hx.1

private lemma disc_mem_source_of_invFun {X : Type} [TopologicalSpace X]
    {b : OpenPartialHomeomorph X ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : closedBall c ρ ⊆ b.target) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    b.symm (c + (ρ : ℂ) * w) ∈ b.source ∩ b ⁻¹' ball c ρ := by
  have hmem_ball : c + (ρ : ℂ) * w ∈ ball c ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have hw1 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
    nlinarith
  have hmem_tgt : c + (ρ : ℂ) * w ∈ b.target := hball (ball_subset_closedBall hmem_ball)
  refine ⟨b.map_target hmem_tgt, ?_⟩
  simp only [Set.mem_preimage, b.right_inv hmem_tgt]
  exact hmem_ball

private lemma exists_disc_subset {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {x : X} {O : Set X} (hOo : IsOpen O) (hxO : x ∈ O) :
    ∃ (b : OpenPartialHomeomorph X ℂ) (c : ℂ) (ρ : ℝ),
      b ∈ atlas ℂ X ∧ 0 < ρ ∧ closedBall c ρ ⊆ b.target ∧
      x ∈ b.source ∩ b ⁻¹' ball c ρ ∧ b.source ∩ b ⁻¹' ball c ρ ⊆ O := by
  let e := chartAt ℂ x
  have he_src : x ∈ e.source := mem_chart_source ℂ x
  have he_mem : e ∈ atlas ℂ X := chart_mem_atlas ℂ x
  have hO_im : IsOpen (e.target ∩ e.symm ⁻¹' O) :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target hOo
  have hex_mem : e x ∈ e.target ∩ e.symm ⁻¹' O :=
    ⟨e.map_source he_src, by simp [Set.mem_preimage, e.left_inv he_src, hxO]⟩
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hO_im (e x) hex_mem
  have hcb_sub : closedBall (e x) (r / 2) ⊆ e.target ∩ e.symm ⁻¹' O :=
    (closedBall_subset_ball (by linarith)).trans hrsub
  refine ⟨e, e x, r / 2, he_mem, by positivity, hcb_sub.trans inter_subset_left,
    ⟨he_src, mem_ball_self (by positivity)⟩, ?_⟩
  intro y ⟨hys, hyb⟩
  have hye : e y ∈ e.target ∩ e.symm ⁻¹' O := hcb_sub (ball_subset_closedBall hyb)
  have := hye.2
  simpa [Set.mem_preimage, e.left_inv hys] using this

private lemma disc_toFun_contMDiffOn {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] {b : OpenPartialHomeomorph X ℂ} (hb : b ∈ atlas ℂ X)
    (c : ℂ) (ρ : ℝ) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (b x - c) / (ρ : ℂ)) (b.source ∩ b ⁻¹' ball c ρ) := by
  have hbase_md : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b : X → ℂ) b.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hb)
  have haff : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂ => (z - c) / (ρ : ℂ)) univ :=
    ((contDiff_id.sub contDiff_const).div_const (ρ : ℂ)).contDiffOn.contMDiffOn
  exact haff.comp (hbase_md.mono inter_subset_left) (fun _ _ => mem_univ _)

private lemma disc_invFun_contMDiffOn {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] {b : OpenPartialHomeomorph X ℂ} (hb : b ∈ atlas ℂ X)
    (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall c ρ ⊆ b.target) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => b.symm (c + (ρ : ℂ) * w)) (ball (0 : ℂ) 1) := by
  have hsymm_md : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b.symm : ℂ → X) b.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hb)
  have haff : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : ℂ => c + (ρ : ℂ) * w) (ball (0 : ℂ) 1) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn.contMDiffOn
  have hmaps : MapsTo (fun w : ℂ => c + (ρ : ℂ) * w) (ball (0 : ℂ) 1) b.target := by
    intro w hw; apply hball
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    have hw1 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
    nlinarith
  exact hsymm_md.comp haff hmaps

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
   [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X], ¬ IsCompact (univ : Set X) →
   let S {ι : Type} (b : ι → OpenPartialHomeomorph X ℂ) (c : ι → ℂ) (ρ : ι → ℝ) i :=
    (b i).source ∩ b i ⁻¹' ball (c i) (ρ i)
   let φ {ι : Type} (b : ι → OpenPartialHomeomorph X ℂ) (c : ι → ℂ) (ρ : ι → ℝ) i x :=
    (b i x - c i) / (ρ i : ℂ)
   let ψ {ι : Type} (b : ι → OpenPartialHomeomorph X ℂ) (c : ι → ℂ) (ρ : ι → ℝ) i w :=
    (b i).symm (c i + (ρ i : ℂ) * w)
   let P (ι : Type) [Countable ι] (r : ℕ) b c ρ (g : ι → ι → X → Matrix (Fin r) (Fin r) ℂ) :=
    (∀ i, b i ∈ atlas ℂ X) ∧ (∀ i, 0 < ρ i) ∧ (∀ i, closedBall (c i) (ρ i) ⊆ (b i).target) ∧
    (∀ x, ∃ i, x ∈ S b c ρ i) ∧
    (∀ i j a d, DifferentiableOn ℂ (fun z => g i j (ψ b c ρ i z) a d) (φ b c ρ i '' (S b c ρ j ∩ S b c ρ i))) ∧
    (∀ i x, x ∈ S b c ρ i → g i i x = 1) ∧
    (∀ i j k x, x ∈ S b c ρ i → x ∈ S b c ρ j → x ∈ S b c ρ k → g i j x * g j k x = g i k x)
   ∀ (ι : Type) [Countable ι] (r : ℕ) b c ρ g, P ι r b c ρ g →
    ∀ α : ι → X → Fin r → ℂ,
     (∀ i a, ContDiffOn ℝ ∞ (fun z => α i (ψ b c ρ i z) a) (ball 0 1)) →
     (∀ i j x, x ∈ S b c ρ i → x ∈ S b c ρ j →
      α i x = star (deriv (fun z => φ b c ρ j (ψ b c ρ i z)) (φ b c ρ i x)) • (g i j x *ᵥ α j x)) →
     ∃ u : ι → X → Fin r → ℂ,
      (∀ i a, ContDiffOn ℝ ∞ (fun z => u i (ψ b c ρ i z) a) (ball 0 1)) ∧
      (∀ i j x, x ∈ S b c ρ i → x ∈ S b c ρ j → u i x = g i j x *ᵥ u j x) ∧
      (∀ i x a, x ∈ S b c ρ i →
       (1/2 : ℂ) * (fderiv ℝ (fun z => u i (ψ b c ρ i z) a) (φ b c ρ i x) 1 +
        I * fderiv ℝ (fun z => u i (ψ b c ρ i z) a) (φ b c ρ i x) I) = α i x a)

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
   [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X], ¬ IsCompact (univ : Set X) →
   let S {ι : Type} (b : ι → OpenPartialHomeomorph X ℂ) (c : ι → ℂ) (ρ : ι → ℝ) i :=
    (b i).source ∩ b i ⁻¹' ball (c i) (ρ i)
   let φ {ι : Type} (b : ι → OpenPartialHomeomorph X ℂ) (c : ι → ℂ) (ρ : ι → ℝ) i x :=
    (b i x - c i) / (ρ i : ℂ)
   let ψ {ι : Type} (b : ι → OpenPartialHomeomorph X ℂ) (c : ι → ℂ) (ρ : ι → ℝ) i w :=
    (b i).symm (c i + (ρ i : ℂ) * w)
   let P (ι : Type) [Countable ι] (r : ℕ) b c ρ (g : ι → ι → X → Matrix (Fin r) (Fin r) ℂ) :=
    (∀ i, b i ∈ atlas ℂ X) ∧ (∀ i, 0 < ρ i) ∧ (∀ i, closedBall (c i) (ρ i) ⊆ (b i).target) ∧
    (∀ x, ∃ i, x ∈ S b c ρ i) ∧
    (∀ i j a d, DifferentiableOn ℂ (fun z => g i j (ψ b c ρ i z) a d) (φ b c ρ i '' (S b c ρ j ∩ S b c ρ i))) ∧
    (∀ i x, x ∈ S b c ρ i → g i i x = 1) ∧
    (∀ i j k x, x ∈ S b c ρ i → x ∈ S b c ρ j → x ∈ S b c ρ k → g i j x * g j k x = g i k x)
   (∀ (ι : Type) [Countable ι] (r : ℕ) b c ρ g, P ι r b c ρ g →
    ∀ α : ι → X → Fin r → ℂ,
     (∀ i a, ContDiffOn ℝ ∞ (fun z => α i (ψ b c ρ i z) a) (ball 0 1)) →
     (∀ i j x, x ∈ S b c ρ i → x ∈ S b c ρ j →
      α i x = star (deriv (fun z => φ b c ρ j (ψ b c ρ i z)) (φ b c ρ i x)) • (g i j x *ᵥ α j x)) →
     ∃ u : ι → X → Fin r → ℂ,
      (∀ i a, ContDiffOn ℝ ∞ (fun z => u i (ψ b c ρ i z) a) (ball 0 1)) ∧
      (∀ i j x, x ∈ S b c ρ i → x ∈ S b c ρ j → u i x = g i j x *ᵥ u j x) ∧
      (∀ i x a, x ∈ S b c ρ i →
       (1/2 : ℂ) * (fderiv ℝ (fun z => u i (ψ b c ρ i z) a) (φ b c ρ i x) 1 +
        I * fderiv ℝ (fun z => u i (ψ b c ρ i z) a) (φ b c ρ i x) I) = α i x a)) →
   ∀ (ι : Type) [Countable ι] (r : ℕ) b c ρ g, P ι r b c ρ g →
    ∃ H : ι → X → Matrix (Fin r) (Fin r) ℂ,
     (∀ i a d, DifferentiableOn ℂ (fun z => H i (ψ b c ρ i z) a d) (ball 0 1)) ∧
     (∀ i x, x ∈ S b c ρ i → IsUnit (H i x)) ∧
     (∀ i j x, x ∈ S b c ρ i → x ∈ S b c ρ j → H i x = g i j x * H j x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_259966.main := fun h1 h2 => by
  intro X _ _ _ _ _ _ hnc F _ _ _ V _ _ _ _ _ _ _
  classical
  let r : ℕ := Module.finrank ℂ F
  let B := Module.finBasis ℂ F
  let Φ : F ≃L[ℂ] (Fin r → ℂ) := B.equivFun.toContinuousLinearEquiv
  let E_op : Fin r → Fin r → (F →L[ℂ] F) := fun a b =>
    ((ContinuousLinearMap.proj (R := ℂ) b).comp Φ.toContinuousLinearMap).smulRight (Φ.symm (Pi.single a 1))
  let matToCLM : Matrix (Fin r) (Fin r) ℂ → (F →L[ℂ] F) := fun M =>
    ∑ a : Fin r, ∑ b : Fin r, M a b • E_op a b
  have hmatToCLM_apply : ∀ (M : Matrix (Fin r) (Fin r) ℂ) (v : F),
      matToCLM M v = Φ.symm (M *ᵥ Φ v) := fun M v => by
    dsimp only [matToCLM, E_op]
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe]
    have hsum : ∑ a : Fin r, ∑ b : Fin r, M a b • Φ v b • Φ.symm (Pi.single a (1 : ℂ)) =
        Φ.symm (∑ a : Fin r, (∑ b : Fin r, M a b * Φ v b) • Pi.single a (1 : ℂ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_smul]
    rw [hsum]; congr 1; ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
  have hmatToCLM_mul : ∀ M N : Matrix (Fin r) (Fin r) ℂ,
      matToCLM (M * N) = (matToCLM M).comp (matToCLM N) := fun M N => by
    ext v; simp [hmatToCLM_apply, Matrix.mulVec_mulVec]
  have hmatToCLM_one : matToCLM 1 = ContinuousLinearMap.id ℂ F := by
    ext v; simp [hmatToCLM_apply]
  have hdisc : ∀ x : X, ∃ (b : OpenPartialHomeomorph X ℂ) (c : ℂ) (ρ : ℝ),
      b ∈ atlas ℂ X ∧ 0 < ρ ∧ closedBall c ρ ⊆ b.target ∧
      x ∈ b.source ∩ b ⁻¹' ball c ρ ∧ b.source ∩ b ⁻¹' ball c ρ ⊆ (trivializationAt F V x).baseSet := fun x =>
    exists_disc_subset (trivializationAt F V x).open_baseSet (mem_baseSet_trivializationAt F V x)
  choose bOf cOf ρOf hb_at hρ_pos hcb_tgt hx_src hsrc_sub using hdisc
  have hsrc_open : ∀ x : X, IsOpen ((bOf x).source ∩ bOf x ⁻¹' ball (cOf x) (ρOf x)) := fun x =>
    (bOf x).continuousOn_toFun.isOpen_inter_preimage (bOf x).open_source isOpen_ball
  obtain ⟨S, hSc, hScov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : X => (bOf x).source ∩ bOf x ⁻¹' ball (cOf x) (ρOf x)) hsrc_open
  have : Countable S := hSc.to_subtype
  let b : S → OpenPartialHomeomorph X ℂ := fun i => bOf i.1
  let c : S → ℂ := fun i => cOf i.1
  let ρ : S → ℝ := fun i => ρOf i.1
  let src : S → Set X := fun i => (b i).source ∩ b i ⁻¹' ball (c i) (ρ i)
  let φ : S → X → ℂ := fun i x => (b i x - c i) / (ρ i : ℂ)
  let ψ : S → ℂ → X := fun i w => (b i).symm (c i + (ρ i : ℂ) * w)
  have hsrc_o : ∀ i : S, IsOpen (src i) := fun i => hsrc_open i.1
  have hcov : ∀ p : X, ∃ i : S, p ∈ src i := fun p => by
    have hp : p ∈ ⋃ x ∈ S, (bOf x).source ∩ bOf x ⁻¹' ball (cOf x) (ρOf x) :=
      hScov ▸ mem_iUnion.mpr ⟨p, hx_src p⟩
    rcases mem_iUnion₂.mp hp with ⟨x, hxS, hpx⟩
    exact ⟨⟨x, hxS⟩, hpx⟩
  let tr : S → Trivialization F (TotalSpace.proj : TotalSpace F V → X) := fun i => trivializationAt F V i.1
  have htr_sub : ∀ i : S, src i ⊆ (tr i).baseSet := fun i => hsrc_sub i.1
  have hcc_mat : ∀ (i j : S) (x : X) (v : F),
      (Matrix.of fun a d => Φ (((tr j).coordChangeL ℂ (tr i) x) (Φ.symm (Pi.single d 1))) a) *ᵥ Φ v =
      Φ (((tr j).coordChangeL ℂ (tr i) x) v) := fun i j x v => by
    have hv : v = ∑ d : Fin r, Φ v d • Φ.symm (Pi.single d (1 : ℂ)) := by
      apply Φ.injective; rw [map_sum]; ext a
      simp only [Finset.sum_apply, map_smul, ContinuousLinearEquiv.apply_symm_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_rhs => rw [hv]
    rw [map_sum, map_sum]; ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun d _ => mul_comm _ _
  let g : S → S → X → Matrix (Fin r) (Fin r) ℂ := fun i j x =>
    Matrix.of fun a d => Φ (((tr j).coordChangeL ℂ (tr i) x) (Φ.symm (Pi.single d 1))) a
  have hg_holo : ∀ i j (a d : Fin r),
      DifferentiableOn ℂ (fun z => g i j (ψ i z) a d) (φ i '' (src j ∩ src i)) := by
    intro i j a d
    have hcc_md : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω
        (fun x => ((tr j).coordChangeL ℂ (tr i) x : F →L[ℂ] F)) ((tr j).baseSet ∩ (tr i).baseSet) :=
      contMDiffOn_coordChangeL (tr j) (tr i)
    let evalL : (F →L[ℂ] F) →L[ℂ] ℂ :=
      ((ContinuousLinearMap.proj (R := ℂ) a).comp Φ.toContinuousLinearMap).comp
        (ContinuousLinearMap.apply ℂ F (Φ.symm (Pi.single d 1)))
    have heval_md : ContMDiffOn 𝓘(ℂ, F →L[ℂ] F) 𝓘(ℂ, ℂ) ω evalL Set.univ :=
      evalL.contDiff.contDiffOn.contMDiffOn
    have hcomp1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun x => Φ (((tr j).coordChangeL ℂ (tr i) x) (Φ.symm (Pi.single d 1))) a)
        ((tr j).baseSet ∩ (tr i).baseSet) :=
      heval_md.comp hcc_md (fun _ _ => Set.mem_univ _)
    have hdom_ball : φ i '' (src j ∩ src i) ⊆ ball (0 : ℂ) 1 := by
      rintro _ ⟨q, ⟨_, hqi⟩, rfl⟩; exact disc_toFun_mem_ball (hρ_pos i.1) hqi
    have hmaps : MapsTo (ψ i) (φ i '' (src j ∩ src i)) ((tr j).baseSet ∩ (tr i).baseSet) := by
      rintro _ ⟨q, ⟨hqj, hqi⟩, rfl⟩
      dsimp only [ψ, φ]
      rw [disc_left_inv (hρ_pos i.1) hqi]
      exact ⟨htr_sub j hqj, htr_sub i hqi⟩
    have hcomp2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun w => Φ (((tr j).coordChangeL ℂ (tr i) (ψ i w)) (Φ.symm (Pi.single d 1))) a)
        (φ i '' (src j ∩ src i)) :=
      hcomp1.comp ((disc_invFun_contMDiffOn (hb_at i.1) (c i) (hρ_pos i.1) (hcb_tgt i.1)).mono hdom_ball) hmaps
    exact hcomp2.contDiffOn.differentiableOn (by simp)
  have hg_diag : ∀ i x, x ∈ src i → g i i x = 1 := fun i x hxi => by
    ext a d; simp only [g, Matrix.of_apply, Matrix.one_apply]
    have hxb : x ∈ (tr i).baseSet := htr_sub i hxi
    rw [Trivialization.coordChangeL_apply (tr i) (tr i) ⟨hxb, hxb⟩,
      Trivialization.apply_mk_symm (tr i) hxb, ContinuousLinearEquiv.apply_symm_apply]
    simp [Pi.single_apply]
  have hg_coc : ∀ i j k x, x ∈ src i → x ∈ src j → x ∈ src k → g i j x * g j k x = g i k x :=
    fun i j k x hxi hxj hxk => by
      ext a d
      have h1 : (g i j x * g j k x) *ᵥ Pi.single d 1 = g i k x *ᵥ Pi.single d 1 := by
        have hps : Φ (Φ.symm (Pi.single d (1 : ℂ))) = Pi.single d 1 := Φ.apply_symm_apply _
        rw [← Matrix.mulVec_mulVec, ← hps, hcc_mat j k x, hcc_mat i j x, hcc_mat i k x]
        congr 1
        have hbi := htr_sub i hxi; have hbj := htr_sub j hxj; have hbk := htr_sub k hxk
        rw [Trivialization.coordChangeL_apply (tr j) (tr i) ⟨hbj, hbi⟩,
          Trivialization.coordChangeL_apply (tr k) (tr j) ⟨hbk, hbj⟩,
          Trivialization.coordChangeL_apply (tr k) (tr i) ⟨hbk, hbi⟩,
          Trivialization.symm_apply_apply_mk (tr j) hbj]
      have h2 := congrFun h1 a
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
  dsimp only [H1] at h1; dsimp only [H2] at h2
  obtain ⟨H, hH_hol, hH_unit, hH_compat⟩ := h2 X hnc (h1 X hnc) S r b c ρ g
    ⟨fun i => hb_at i.1, fun i => hρ_pos i.1, fun i => hcb_tgt i.1, hcov, hg_holo, hg_diag, hg_coc⟩
  let Hinv : S → X → Matrix (Fin r) (Fin r) ℂ := fun i x => (H i x)⁻¹
  have hHinv_hol : ∀ (i : S) (a d : Fin r),
      DifferentiableOn ℂ (fun w => Hinv i (ψ i w) a d) (ball (0 : ℂ) 1) := fun i a d =>
    differentiableOn_matrix_inv (fun p q => hH_hol i p q)
      (fun w hw => hH_unit i _ (disc_mem_source_of_invFun (hρ_pos i.1) (hcb_tgt i.1) hw)) a d
  have hH_mul_inv : ∀ (i : S) (x : X), x ∈ src i → H i x * Hinv i x = 1 := fun i x hxi =>
    Matrix.mul_nonsing_inv (H i x) ((Matrix.isUnit_iff_isUnit_det _).mp (hH_unit i x hxi))
  have hH_inv_mul : ∀ (i : S) (x : X), x ∈ src i → Hinv i x * H i x = 1 := fun i x hxi =>
    Matrix.nonsing_inv_mul (H i x) ((Matrix.isUnit_iff_isUnit_det _).mp (hH_unit i x hxi))
  have hHinv_compat : ∀ (i j : S) (x : X), x ∈ src i → x ∈ src j →
      Hinv i x * g i j x = Hinv j x := fun i j x hxi hxj => by
    calc Hinv i x * g i j x
        = Hinv i x * g i j x * (H j x * Hinv j x) := by rw [hH_mul_inv j x hxj, Matrix.mul_one]
      _ = Hinv i x * (g i j x * H j x) * Hinv j x := by simp only [Matrix.mul_assoc]
      _ = (Hinv i x * H i x) * Hinv j x := by rw [← hH_compat i j x hxi hxj]
      _ = Hinv j x := by rw [hH_inv_mul i x hxi, Matrix.one_mul]
  have hmat_md : ∀ (i : S) (M : X → Matrix (Fin r) (Fin r) ℂ),
      (∀ a d, DifferentiableOn ℂ (fun w => M (ψ i w) a d) (ball (0 : ℂ) 1)) →
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω (fun x => matToCLM (M x)) (src i) := by
    intro i M hM
    have hent : ∀ a d, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => M x a d) (src i) := fun a d => by
      have hcd : ContDiffOn ℂ ω (fun w => M (ψ i w) a d) (ball (0 : ℂ) 1) :=
        ((hM a d).analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
      have hcomp := hcd.contMDiffOn.comp (disc_toFun_contMDiffOn (hb_at i.1) (c i) (ρ i))
        (fun x hx => disc_toFun_mem_ball (hρ_pos i.1) hx)
      exact hcomp.congr fun x hx => by dsimp only [Function.comp_apply, ψ]; rw [disc_left_inv (hρ_pos i.1) hx]
    intro x hx
    have hsum_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω (fun y => matToCLM (M y)) x := by
      dsimp only [matToCLM]
      refine ContMDiffAt.sum fun a _ => ContMDiffAt.sum fun d _ => ?_
      exact ((hent a d).contMDiffAt ((hsrc_o i).mem_nhds hx)).smul contMDiffAt_const
    exact hsum_at.contMDiffWithinAt
  have hH_md : ∀ i : S, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω (fun x => matToCLM (H i x)) (src i) :=
    fun i => hmat_md i (H i) (hH_hol i)
  have hHinv_md : ∀ i : S, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω (fun x => matToCLM (Hinv i x)) (src i) :=
    fun i => hmat_md i (Hinv i) (hHinv_hol i)
  let iOf : X → S := fun x => (hcov x).choose
  have hiOf : ∀ x : X, x ∈ src (iOf x) := fun x => (hcov x).choose_spec
  let toF : TotalSpace F V → X × F := fun p =>
    (p.proj, matToCLM (Hinv (iOf p.proj) p.proj) ((tr (iOf p.proj) p).2))
  let invF : X × F → TotalSpace F V := fun q =>
    (tr (iOf q.1)).toOpenPartialHomeomorph.symm (q.1, matToCLM (H (iOf q.1) q.1) q.2)
  have htoF_eq : ∀ (i : S) (p : TotalSpace F V), p.proj ∈ src i →
      toF p = (p.proj, matToCLM (Hinv i p.proj) ((tr i p).2)) := fun i p hpi => by
    rcases p with ⟨x, v⟩
    dsimp only [toF]
    congr 1
    have hbi := htr_sub i hpi
    have hbi0 := htr_sub (iOf x) (hiOf x)
    have hcc : (tr (iOf x) ⟨x, v⟩).2 = ((tr i).coordChangeL ℂ (tr (iOf x)) x) ((tr i ⟨x, v⟩).2) := by
      rw [Trivialization.coordChangeL_apply (tr i) (tr (iOf x)) ⟨hbi, hbi0⟩,
        Trivialization.symm_apply_apply_mk (tr i) hbi]
    have hEg : ((tr i).coordChangeL ℂ (tr (iOf x)) x) ((tr i ⟨x, v⟩).2) =
        matToCLM (g (iOf x) i x) ((tr i ⟨x, v⟩).2) := by
      rw [hmatToCLM_apply]; dsimp only [g]; rw [hcc_mat (iOf x) i x, Φ.symm_apply_apply]
    rw [hcc, hEg, ← ContinuousLinearMap.comp_apply, ← hmatToCLM_mul, hHinv_compat (iOf x) i x (hiOf x) hpi]
  have hinvF_eq : ∀ (i : S) (q : X × F), q.1 ∈ src i →
      invF q = (tr i).toOpenPartialHomeomorph.symm (q.1, matToCLM (H i q.1) q.2) := by
    rintro i ⟨x, v⟩ hxi
    dsimp only [invF]
    have hbi := htr_sub i hxi
    have hbi0 := htr_sub (iOf x) (hiOf x)
    have htarget : (x, matToCLM (H i x) v) ∈ (tr i).target := (tr i).mem_target.mpr hbi
    have hsrc : (tr i).toOpenPartialHomeomorph.symm (x, matToCLM (H i x) v) ∈ (tr (iOf x)).source := by
      rw [(tr (iOf x)).mem_source, (tr i).proj_symm_apply htarget]; exact hbi0
    rw [← (tr (iOf x)).symm_apply_apply hsrc]
    congr 1
    apply Prod.ext
    · dsimp only; rw [(tr (iOf x)).coe_fst hsrc, (tr i).proj_symm_apply htarget]
    · dsimp only
      have hcc_eq := Trivialization.coordChangeL_apply (R := ℂ) (tr i) (tr (iOf x)) ⟨hbi, hbi0⟩ (matToCLM (H i x) v)
      rw [← Trivialization.mk_symm (tr i) hbi, ← hcc_eq]
      have hEg : ((tr i).coordChangeL ℂ (tr (iOf x)) x) (matToCLM (H i x) v) =
          matToCLM (g (iOf x) i x) (matToCLM (H i x) v) := by
        rw [hmatToCLM_apply (g (iOf x) i x)]; dsimp only [g]; rw [hcc_mat (iOf x) i x, Φ.symm_apply_apply]
      rw [hEg, ← ContinuousLinearMap.comp_apply, ← hmatToCLM_mul, ← hH_compat (iOf x) i x (hiOf x) hxi]
  have hleft : ∀ p : TotalSpace F V, invF (toF p) = p := fun p => by
    let i := iOf p.proj
    have hpi := hiOf p.proj
    have hbi := htr_sub i hpi
    dsimp only [invF, toF]
    rw [← ContinuousLinearMap.comp_apply, ← hmatToCLM_mul, hH_mul_inv i p.proj hpi, hmatToCLM_one,
      ContinuousLinearMap.id_apply]
    have hpsrc : p ∈ (tr i).source := (tr i).mem_source.mpr hbi
    have hp1 : (p.proj, (tr i p).2) = tr i p := Prod.ext ((tr i).proj_toFun p hpsrc).symm rfl
    rw [hp1, (tr i).symm_apply_apply hpsrc]
  have hright : ∀ q : X × F, toF (invF q) = q := by
    rintro ⟨x, v⟩
    let i := iOf x
    have hxi := hiOf x
    have hbi := htr_sub i hxi
    have htarget : (x, matToCLM (H i x) v) ∈ (tr i).target := (tr i).mem_target.mpr hbi
    have hproj : ((tr i).toOpenPartialHomeomorph.symm (x, matToCLM (H i x) v)).proj = x := (tr i).proj_symm_apply htarget
    dsimp only [invF]
    rw [htoF_eq i _ (hproj.symm ▸ hxi), hproj, (tr i).apply_symm_apply htarget]
    dsimp only
    rw [← ContinuousLinearMap.comp_apply, ← hmatToCLM_mul, hH_inv_mul i x hxi, hmatToCLM_one,
      ContinuousLinearMap.id_apply]
  have htoF_cont : Continuous toF := by
    rw [continuous_iff_continuousAt]; intro p
    let i := iOf p.proj
    have hpi := hiOf p.proj
    let U : Set (TotalSpace F V) := TotalSpace.proj ⁻¹' src i
    have hUo : IsOpen U := (hsrc_o i).preimage (FiberBundle.continuous_proj F V)
    have hev : toF =ᶠ[𝓝 p] fun q => (q.proj, matToCLM (Hinv i q.proj) ((tr i q).2)) := by
      filter_upwards [hUo.mem_nhds hpi] with q hq; exact htoF_eq i q hq
    have hc1 : ContinuousAt (fun q : TotalSpace F V => q.proj) p := (FiberBundle.continuous_proj F V).continuousAt
    have hcH : ContinuousAt (fun q : TotalSpace F V => matToCLM (Hinv i q.proj)) p :=
      ContinuousAt.comp (g := fun y => matToCLM (Hinv i y)) (f := TotalSpace.proj)
        ((hHinv_md i).continuousOn.continuousAt ((hsrc_o i).mem_nhds hpi)) hc1
    have hctr : ContinuousAt (fun q : TotalSpace F V => (tr i q).2) p :=
      continuous_snd.continuousAt.comp ((tr i).continuousOn.continuousAt
        ((tr i).open_source.mem_nhds ((tr i).mem_source.mpr (htr_sub i hpi))))
    have hc2 : ContinuousAt (fun q : TotalSpace F V => matToCLM (Hinv i q.proj) ((tr i q).2)) p :=
      (isBoundedBilinearMap_apply.continuous.continuousAt).comp (hcH.prodMk hctr)
    exact (hc1.prodMk hc2).congr hev.symm
  have hinvF_cont : Continuous invF := by
    rw [continuous_iff_continuousAt]; rintro ⟨x, v⟩
    let i := iOf x
    have hxi := hiOf x
    let U : Set (X × F) := src i ×ˢ Set.univ
    have hUo : IsOpen U := (hsrc_o i).prod isOpen_univ
    have hev : invF =ᶠ[𝓝 (x, v)] fun q => (tr i).toOpenPartialHomeomorph.symm (q.1, matToCLM (H i q.1) q.2) := by
      filter_upwards [hUo.mem_nhds ⟨hxi, Set.mem_univ v⟩] with q hq; exact hinvF_eq i q hq.1
    have hcH : ContinuousAt (fun q : X × F => matToCLM (H i q.1)) (x, v) :=
      ContinuousAt.comp (g := fun y => matToCLM (H i y)) (f := Prod.fst)
        ((hH_md i).continuousOn.continuousAt ((hsrc_o i).mem_nhds hxi)) continuous_fst.continuousAt
    have hc2 : ContinuousAt (fun q : X × F => matToCLM (H i q.1) q.2) (x, v) :=
      (isBoundedBilinearMap_apply.continuous.continuousAt).comp (hcH.prodMk continuous_snd.continuousAt)
    have hcp : ContinuousAt (fun q : X × F => (q.1, matToCLM (H i q.1) q.2)) (x, v) :=
      continuous_fst.continuousAt.prodMk hc2
    have htr_inv : ContinuousAt (tr i).toOpenPartialHomeomorph.symm (x, matToCLM (H i x) v) :=
      (tr i).toOpenPartialHomeomorph.symm.continuousOn.continuousAt
        ((tr i).open_target.mem_nhds ((tr i).mem_target.mpr (htr_sub i hxi)))
    exact (ContinuousAt.comp (g := (tr i).toOpenPartialHomeomorph.symm)
      (f := fun q : X × F => (q.1, matToCLM (H i q.1) q.2)) htr_inv hcp).congr hev.symm
  let e : Trivialization F (TotalSpace.proj : TotalSpace F V → X) :=
    { toFun := toF
      invFun := invF
      source := Set.univ
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun _ _ => Set.mem_univ _
      left_inv' := fun p _ => hleft p
      right_inv' := fun q _ => hright q
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := htoF_cont.continuousOn
      continuousOn_invFun := hinvF_cont.continuousOn
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := by simp
      target_eq := by simp
      proj_toFun := fun _ _ => rfl }
  have he_lin : e.IsLinear ℂ :=
    { linear := fun b0 _ => by
        let i := iOf b0
        have hbi : b0 ∈ (tr i).baseSet := htr_sub i (hiOf b0)
        have hlin_tr : IsLinearMap ℂ (fun y : V b0 => (tr i ⟨b0, y⟩).2) := (tr i).linear ℂ hbi
        exact
          { map_add := fun u w => by
              change matToCLM (Hinv i b0) ((tr i ⟨b0, u + w⟩).2) =
                matToCLM (Hinv i b0) ((tr i ⟨b0, u⟩).2) + matToCLM (Hinv i b0) ((tr i ⟨b0, w⟩).2)
              rw [hlin_tr.map_add, map_add]
            map_smul := fun z0 u => by
              change matToCLM (Hinv i b0) ((tr i ⟨b0, z0 • u⟩).2) =
                z0 • matToCLM (Hinv i b0) ((tr i ⟨b0, u⟩).2)
              rw [hlin_tr.map_smul, map_smul] } }
  refine ⟨e, rfl, he_lin, fun e' _ => ⟨?_, ?_⟩⟩
  · intro x₀ hx₀
    let i := iOf x₀
    have hxi := hiOf x₀
    have hU : IsOpen (e'.baseSet ∩ src i) := e'.open_baseSet.inter (hsrc_o i)
    have hcc1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω
        (fun x => (e'.coordChangeL ℂ (tr i) x : F →L[ℂ] F)) x₀ :=
      (contMDiffOn_coordChangeL e' (tr i)).contMDiffAt
        ((e'.open_baseSet.inter (tr i).open_baseSet).mem_nhds ⟨hx₀, htr_sub i hxi⟩)
    have hHinv_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω (fun x => matToCLM (Hinv i x)) x₀ :=
      (hHinv_md i).contMDiffAt ((hsrc_o i).mem_nhds hxi)
    have hcomp_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω
        (fun x => (matToCLM (Hinv i x)).comp (e'.coordChangeL ℂ (tr i) x : F →L[ℂ] F)) x₀ :=
      hHinv_at.clm_comp hcc1
    have hev : (fun x => ((@Trivialization.coordChangeL ℂ X F V _ _ _ _ _ _ _ _ e' e _ he_lin x) : F →L[ℂ] F)) =ᶠ[𝓝 x₀]
        fun x => (matToCLM (Hinv i x)).comp (e'.coordChangeL ℂ (tr i) x : F →L[ℂ] F) := by
      filter_upwards [hU.mem_nhds ⟨hx₀, hxi⟩] with x ⟨hbe', hbi⟩
      ext v
      have h1 := @Trivialization.coordChangeL_apply ℂ X F V _ _ _ _ _ _ _ _ e' e _ he_lin x ⟨hbe', mem_univ x⟩ v
      have h2 := Trivialization.coordChangeL_apply (R := ℂ) e' (tr i) ⟨hbe', htr_sub i hbi⟩ v
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1 h2 ⊢
      rw [h1, h2]
      exact congrArg Prod.snd (htoF_eq i ⟨x, e'.symm x v⟩ hbi)
    exact (hcomp_at.congr_of_eventuallyEq hev).contMDiffWithinAt
  · intro x₀ hx₀
    let i := iOf x₀
    have hxi := hiOf x₀
    have hU : IsOpen (e'.baseSet ∩ src i) := e'.open_baseSet.inter (hsrc_o i)
    have hcc1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω
        (fun x => ((tr i).coordChangeL ℂ e' x : F →L[ℂ] F)) x₀ :=
      (contMDiffOn_coordChangeL (tr i) e').contMDiffAt
        (((tr i).open_baseSet.inter e'.open_baseSet).mem_nhds ⟨htr_sub i hxi, hx₀⟩)
    have hH_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω (fun x => matToCLM (H i x)) x₀ :=
      (hH_md i).contMDiffAt ((hsrc_o i).mem_nhds hxi)
    have hcomp_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω
        (fun x => ((tr i).coordChangeL ℂ e' x : F →L[ℂ] F).comp (matToCLM (H i x))) x₀ :=
      hcc1.clm_comp hH_at
    have hev : (fun x => ((@Trivialization.coordChangeL ℂ X F V _ _ _ _ _ _ _ _ e e' he_lin _ x) : F →L[ℂ] F)) =ᶠ[𝓝 x₀]
        fun x => ((tr i).coordChangeL ℂ e' x : F →L[ℂ] F).comp (matToCLM (H i x)) := by
      filter_upwards [hU.mem_nhds ⟨hx₀, hxi⟩] with x ⟨hbe', hbi⟩
      ext v
      have h1 := @Trivialization.coordChangeL_apply ℂ X F V _ _ _ _ _ _ _ _ e e' he_lin _ x ⟨mem_univ x, hbe'⟩ v
      have h2 := Trivialization.coordChangeL_apply (R := ℂ) (tr i) e' ⟨htr_sub i hbi, hbe'⟩ (matToCLM (H i x) v)
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1 h2 ⊢
      rw [h1, h2]
      have hmk1 : (⟨x, e.symm x v⟩ : TotalSpace F V) = e.toOpenPartialHomeomorph.symm (x, v) :=
        Trivialization.mk_symm e (mem_univ x) v
      have hmk2 : (⟨x, (tr i).symm x (matToCLM (H i x) v)⟩ : TotalSpace F V) =
          (tr i).toOpenPartialHomeomorph.symm (x, matToCLM (H i x) v) :=
        Trivialization.mk_symm (tr i) (htr_sub i hbi) (matToCLM (H i x) v)
      rw [hmk1, hmk2]
      exact congrArg (fun p => (e' p).2) (hinvF_eq i (x, v) hbi)
    exact (hcomp_at.congr_of_eventuallyEq hev).contMDiffWithinAt

end

end OMA.R_mo_259966_R1
