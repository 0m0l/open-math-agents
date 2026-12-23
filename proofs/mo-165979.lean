import OMAStatements.S_mo_165979

open OMA.S_mo_165979 Matrix MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators NNReal ENNReal

namespace OMA.MO165979

abbrev Mat (n p : ℕ) := Matrix (Fin n) (Fin p) ℂ
abbrev Idx (n p : ℕ) := Fin n × Fin p
abbrev Euc (n p : ℕ) := EuclideanSpace ℝ (Idx n p ⊕ Idx n p)

noncomputable instance {n p : ℕ} : MeasurableSpace (Mat n p) := borel _
instance {n p : ℕ} : BorelSpace (Mat n p) := ⟨rfl⟩
noncomputable instance {n : ℕ} : MeasurableSpace (UnitaryMatrix n) := borel _
instance {n : ℕ} : BorelSpace (UnitaryMatrix n) := ⟨rfl⟩

lemma val_mul {n : ℕ} (V W : UnitaryMatrix n) : ((V * W : UnitaryMatrix n) : Mat n n) = (V : Mat n n) * (W : Mat n n) := rfl
lemma val_one {n : ℕ} : ((1 : UnitaryMatrix n) : Mat n n) = 1 := rfl
lemma unit_gram {n : ℕ} (V : UnitaryMatrix n) : (V : Mat n n)ᴴ * (V : Mat n n) = 1 :=
  Matrix.UnitaryGroup.star_mul_self V
lemma mul_gram {n p : ℕ} (V : UnitaryMatrix n) (X : Mat n p) :
    ((V : Mat n n) * X)ᴴ * ((V : Mat n n) * X) = Xᴴ * X := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (V : Mat n n), unit_gram, Matrix.one_mul]

instance {n p : ℕ} : MulAction (UnitaryMatrix n) (Mat n p) where
  smul V X := (V : Mat n n) * X
  one_smul X := Matrix.one_mul X
  mul_smul V W X := Matrix.mul_assoc (V : Mat n n) (W : Mat n n) X

lemma action_meas {n p : ℕ} : Measurable (fun z : UnitaryMatrix n × Mat n p => z.1 • z.2) := by
  apply Continuous.measurable
  change Continuous (fun z : UnitaryMatrix n × Mat n p => (z.1 : Mat n n) * z.2)
  exact (continuous_subtype_val.comp continuous_fst).matrix_mul continuous_snd

lemma average {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableMul G] [MeasurableInv G] [MulAction G X]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure X) [IsProbabilityMeasure ν] (F : X → Y) (hF : Measurable F)
    (ha : Measurable (fun z : G × X => z.1 • z.2))
    (hν : ∀ g : G, ν.map (fun x : X => g • x) = ν)
    (x₀ : X) (horb : ∀ᵐ x ∂ν, ∃ g : G, x = g • x₀) :
    ν.map F = μ.map (fun g : G => F (g⁻¹ • x₀)) := by
  let f : G × X → Y := fun z => F (z.1⁻¹ • z.2)
  have hf : Measurable f := hF.comp (ha.comp (measurable_fst.inv.prodMk measurable_snd))
  have hsec (x : X) : Measurable (fun g : G => F (g⁻¹ • x)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hleft : (μ.prod ν).map f = ν.map F := by
    ext s hs
    rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), Measure.map_apply hF hs]
    have aux (g : G) : ν (Prod.mk g ⁻¹' (f ⁻¹' s)) = ν (F ⁻¹' s) := by
      have hg : Measurable (fun x : X => g⁻¹ • x) := ha.comp (measurable_const.prodMk measurable_id)
      calc
        _ = (ν.map (fun x : X => g⁻¹ • x)) (F ⁻¹' s) := (Measure.map_apply hg (hF hs)).symm
        _ = _ := by rw [hν]
    simp [aux]
  rw [← hleft]
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hf hs)]
  have aux : (fun x => μ ((fun g => (g, x)) ⁻¹' (f ⁻¹' s))) =ᵐ[ν]
      (fun _ => (μ.map (fun g : G => F (g⁻¹ • x₀))) s) := by
    filter_upwards [horb] with x hx
    obtain ⟨a, rfl⟩ := hx
    have he : (fun g : G => F (g⁻¹ • (a • x₀))) =
        (fun g : G => F (g⁻¹ • x₀)) ∘ (fun g : G => a⁻¹ * g) := by
      funext g
      simp [mul_smul]
    change μ ((fun g : G => F (g⁻¹ • (a • x₀))) ⁻¹' s) = _
    rw [← Measure.map_apply (hsec _) hs, he,
      ← Measure.map_map (hsec x₀) (measurePreserving_mul_left μ a⁻¹).measurable,
      (measurePreserving_mul_left μ a⁻¹).map_eq]
  rw [lintegral_congr_ae aux]
  simp

lemma extend_basis {n r : ℕ} (h : r ≤ n) (v : Fin r → EuclideanSpace ℂ (Fin n)) (hv : Orthonormal ℂ v) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)), ∀ j, b (Fin.castLE h j) = v j := by
  classical
  let e : Fin r → Fin n := Fin.castLE h
  have he : Function.Injective e := Fin.castLE_injective h
  let w : Fin n → EuclideanSpace ℂ (Fin n) := fun j => if hj : j ∈ Set.range e then v (Classical.choose hj) else 0
  have hw (j : Fin r) : w (e j) = v j := by
    simp only [w, dif_pos (Set.mem_range_self j)]
    congr 1
    exact he (Classical.choose_spec (Set.mem_range_self j))
  have hr : Orthonormal ℂ ((Set.range e).domRestrict w) := by
    let f : Set.range e → Fin r := fun j => Classical.choose j.property
    have hf (j : Set.range e) : e (f j) = j.val := Classical.choose_spec j.property
    have hfi : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      rw [← hf a, ← hf b, hab]
    convert hv.comp f hfi using 1
    funext j
    change w j.val = v (f j)
    rw [← hf j, hw]
  obtain ⟨b, hb⟩ := hr.exists_orthonormalBasis_extension_of_card_eq (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n))
  exact ⟨b, fun j => (hb _ (Set.mem_range_self j)).trans (hw j)⟩

lemma iso_cols {n p : ℕ} (Q : Mat n p) :
    Orthonormal ℂ (fun j : Fin p => (WithLp.toLp 2 (fun i : Fin n => Q i j) : EuclideanSpace ℂ (Fin n))) ↔ Qᴴ * Q = 1 := by
  rw [orthonormal_iff_ite]
  constructor
  · intro h
    ext i j
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply, dotProduct, Matrix.one_apply, mul_comm] using h i j
  · intro h i j
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply, dotProduct, Matrix.one_apply, mul_comm] using congrFun (congrFun h i) j

lemma qr {n p : ℕ} (h : p ≤ n) (T : Mat n p) :
    ∃ Q : Mat n p, ∃ R : Mat p p, Qᴴ * Q = 1 ∧ T = Q * R := by
  classical
  let E := EuclideanSpace ℂ (Fin n)
  let x : Fin p → E := fun j => WithLp.toLp 2 (fun i => T i j)
  let K : Submodule ℂ E := Submodule.span ℂ (Set.range x)
  let r := Module.finrank ℂ K
  have hr : r ≤ p := by
    letI : Fintype (Set.range x) := Set.fintypeRange x
    refine (finrank_span_le_card (Set.range x)).trans ?_
    rw [Set.toFinset_card]
    exact (Fintype.card_le_of_surjective _ (Set.rangeFactorization_surjective (f := x))).trans_eq (Fintype.card_fin p)
  let bK := stdOrthonormalBasis ℂ K
  let y : Fin r → E := fun j => (bK j : E)
  have hy : Orthonormal ℂ y := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp bK.orthonormal i j
  obtain ⟨b, hb⟩ := extend_basis (hr.trans h) y hy
  let Q : Mat n p := Matrix.of fun i j => b (Fin.castLE h j) i
  let xK (j : Fin p) : K := ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩
  let R : Mat p p := Matrix.of fun i j => if hi : (i : ℕ) < r then bK.repr (xK j) ⟨i,hi⟩ else 0
  refine ⟨Q, R, (iso_cols Q).mp ?_, ?_⟩
  · exact b.orthonormal.comp _ (Fin.castLE_injective h)
  · ext i j
    have hx : (∑ k : Fin r, bK.repr (xK j) k • y k) = x j := by
      simpa [y, Submodule.coe_sum] using congrArg (fun z : K => (z : E)) (bK.sum_repr (xK j))
    have hx' := congrArg (EuclideanSpace.projₗ i) hx
    simp only [map_sum, map_smul] at hx'
    simp only [Matrix.mul_apply]
    change T i j = ∑ k : Fin p, b (Fin.castLE h k) i * (if hk : (k : ℕ) < r then bK.repr (xK j) ⟨k,hk⟩ else 0)
    let e : Fin r ↪ Fin p := ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
    · symm
      simpa [e, hb, mul_comm] using hx'
    · intro k _ hk
      have hkr : ¬ (k : ℕ) < r := fun hkr => hk (Finset.mem_map.mpr ⟨⟨k,hkr⟩, Finset.mem_univ _, rfl⟩)
      simp [hkr]

lemma extend_unitary {n p : ℕ} (h : p ≤ n) (Q : Mat n p) (hQ : Qᴴ * Q = 1) :
    ∃ W : UnitaryMatrix n, (W : Mat n n).submatrix id (Fin.castLE h) = Q := by
  obtain ⟨b, hb⟩ := extend_basis h _ ((iso_cols Q).mpr hQ)
  let b₀ := EuclideanSpace.basisFun (Fin n) ℂ
  refine ⟨⟨b₀.toBasis.toMatrix b, b₀.toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  ext i j
  change b₀.toBasis.toMatrix b i (Fin.castLE h j) = Q i j
  rw [Module.Basis.toMatrix_apply, hb j]
  rfl

lemma orbit {n p : ℕ} (h : p ≤ n) (Q X : Mat n p) (hQ : Qᴴ * Q = 1) (hX : Xᴴ * X = 1) :
    ∃ W : UnitaryMatrix n, X = W • Q := by
  obtain ⟨U, hU⟩ := extend_unitary h Q hQ
  obtain ⟨V, hV⟩ := extend_unitary h X hX
  refine ⟨V * U⁻¹, ?_⟩
  rw [← hU, ← hV]
  change _ = ((V * U⁻¹ : UnitaryMatrix n) : Mat n n) * (U : Mat n n).submatrix id (Fin.castLE h)
  have hh : ((V * U⁻¹ : UnitaryMatrix n) : Mat n n) * (U : Mat n n) = (V : Mat n n) := by
    rw [← val_mul, inv_mul_cancel_right]
  rw [← hh]
  rfl

lemma sqrt_meas {p : ℕ} : Measurable (CFC.sqrt : Mat p p → Mat p p) := by
  classical
  have hclosed : IsClosed {M : Mat p p | 0 ≤ M} := isClosed_le continuous_const continuous_id
  convert CFC.continuousOn_sqrt.measurable_piecewise (continuousOn_const (c := 0)) hclosed.measurableSet using 1
  funext M
  by_cases h : 0 ≤ M <;> simp [h, CFC.sqrt_of_not_nonneg]

lemma inv_meas {p : ℕ} : Measurable (fun M : Mat p p => M⁻¹) := by
  have h : Measurable (fun M : Mat p p => M.det⁻¹) := by fun_prop
  have hc : Continuous (fun M : Mat p p => M.adjugate) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.adjugate_apply]
    fun_prop
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.smul hc.measurable

noncomputable def polar {n p : ℕ} (X : Mat n p) : Mat n p :=
  X * (CFC.sqrt (Xᴴ * X))⁻¹

lemma polar_meas {n p : ℕ} : Measurable (polar : Mat n p → Mat n p) := by
  have h : Measurable (fun X : Mat n p => Xᴴ * X) := (show Continuous (fun X : Mat n p => Xᴴ * X) by fun_prop).measurable
  have hs := inv_meas.comp (sqrt_meas.comp h)
  exact (continuous_fst.matrix_mul continuous_snd).measurable.comp (measurable_id.prodMk hs)

lemma polar_gram {n p : ℕ} (X : Mat n p) (h : IsUnit (Xᴴ * X)) :
    (polar X)ᴴ * polar X = 1 := by
  let C := CFC.sqrt (Xᴴ * X)
  have hc : C * C = Xᴴ * X := CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hs : Cᴴ = C := (CFC.sqrt_nonneg (Xᴴ * X)).isSelfAdjoint.star_eq
  have hu : IsUnit C := isUnit_of_mul_isUnit_left (hc ▸ h)
  have hd := (Matrix.isUnit_iff_isUnit_det C).mp hu
  change (X * C⁻¹)ᴴ * (X * C⁻¹) = 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hs, Matrix.mul_assoc,
      ← Matrix.mul_assoc Xᴴ, ← hc, Matrix.mul_assoc C, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one, Matrix.nonsing_inv_mul _ hd]

lemma gram_unit {n p : ℕ} (h : p ≤ n) (X : Mat n p) (hd : (X.submatrix (Fin.castLE h) id).det ≠ 0) : IsUnit (Xᴴ * X) := by
  have hu : IsUnit (X.submatrix (Fin.castLE h) id) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  apply (Matrix.PosDef.conjTranspose_mul_self X ?_).isUnit
  intro x y hxy
  apply Matrix.mulVec_injective_of_isUnit hu
  funext i
  exact congrFun hxy (Fin.castLE h i)

lemma polar_comm {n p : ℕ} (V : UnitaryMatrix n) (X : Mat n p) : polar (V • X) = V • polar X := by
  change polar ((V : Mat n n) * X) = (V : Mat n n) * polar X
  simp only [polar, mul_gram, Matrix.mul_assoc]

noncomputable def pack (n p : ℕ) : Euc n p ≃ₗ[ℝ] Mat n p where
  toFun x := Matrix.of (fun i j => ⟨x (Sum.inl (i,j)), x (Sum.inr (i,j))⟩)
  invFun M := WithLp.toLp 2 (Sum.elim (fun ij => (M ij.1 ij.2).re) (fun ij => (M ij.1 ij.2).im))
  left_inv x := by ext (ij|ij) <;> rfl
  right_inv M := by ext i j <;> rfl
  map_add' x y := by ext i j <;> rfl
  map_smul' r x := by
    ext i j
    apply Complex.ext <;> simp [Matrix.smul_apply, Complex.real_smul, PiLp.smul_apply]

lemma pack_cont {n p : ℕ} : Continuous (pack n p) :=
  (pack n p).toLinearMap.continuous_of_finiteDimensional

lemma pack_norm {n p : ℕ} (M : Mat n p) :
    ‖(pack n p).symm M‖ ^ 2 = ∑ j, ((Mᴴ * M) j j).re := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  change (∑ ij : Fin n × Fin p, (M ij.1 ij.2).re ^ 2) +
    (∑ ij : Fin n × Fin p, (M ij.1 ij.2).im ^ 2) = _
  rw [← Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_comm]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_re, pow_two]

noncomputable def unit_iso {n p : ℕ} (V : UnitaryMatrix n) : Euc n p ≃ₗᵢ[ℝ] Euc n p := by
  let L : Euc n p ≃ₗ[ℝ] Euc n p := {
    toFun := fun x => (pack n p).symm ((V : Mat n n) * pack n p x)
    invFun := fun x => (pack n p).symm (((V⁻¹ : UnitaryMatrix n) : Mat n n) * pack n p x)
    left_inv := by
      intro x
      simp only [LinearEquiv.apply_symm_apply, ← Matrix.mul_assoc, ← val_mul, inv_mul_cancel, val_one, Matrix.one_mul, LinearEquiv.symm_apply_apply]
    right_inv := by
      intro x
      simp only [LinearEquiv.apply_symm_apply, ← Matrix.mul_assoc, ← val_mul, mul_inv_cancel, val_one, Matrix.one_mul, LinearEquiv.symm_apply_apply]
    map_add' := by simp [Matrix.mul_add]
    map_smul' := by simp [Matrix.mul_smul] }
  refine ⟨L, fun x => ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(pack n p).symm ((V : Mat n n) * pack n p x)‖ ^ 2 = ‖x‖ ^ 2
  rw [pack_norm, mul_gram, ← pack_norm, LinearEquiv.symm_apply_apply]

lemma unit_iso_pack {n p : ℕ} (V : UnitaryMatrix n) (x : Euc n p) :
    pack n p (unit_iso V x) = V • pack n p x :=
  (pack n p).apply_symm_apply _

noncomputable def flat {ι : Type*} : ((ι → ℝ × ℝ)) ≃ᵐ ((ι ⊕ ι) → ℝ) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).trans (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm

lemma flat_mp {ι : Type*} [Fintype ι] (ν : Measure ℝ) [SigmaFinite ν] :
    MeasurePreserving (flat (ι := ι)) (Measure.pi (fun _ => ν.prod ν)) (Measure.pi fun _ => ν) := by
  exact (measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ ι => ν)).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => ν) (fun _ => ν))

lemma pi_ac_fin {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ)) ≪ (Measure.pi (fun _ : Fin n => ν)) := by
  induction n with
  | zero =>
    have he : Measure.pi (fun _ : Fin 0 => μ) = Measure.pi (fun _ : Fin 0 => ν) := by congr 1; funext i; exact i.elim0
    rw [he]
  | succ n ih =>
    have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    have hn := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm
    rw [← hm.map_eq, ← hn.map_eq]
    exact (h.prod ih).map hm.measurable

lemma pi_ac {ι α : Type*} [MeasurableSpace α] [Fintype ι] (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) : (Measure.pi (fun _ : ι => μ)) ≪ (Measure.pi (fun _ : ι => ν)) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have hm := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  have hn := measurePreserving_piCongrLeft (fun _ : ι => ν) e
  rw [← hm.map_eq, ← hn.map_eq]
  exact (pi_ac_fin μ ν h _).map hm.measurable

lemma gauss_lp {ι : Type*} [Fintype ι] :
    (Measure.pi (fun _ : ι => gaussianReal 0 (1/2))).map (WithLp.toLp 2) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => (Real.sqrt (1/2 : ℝ)) • x) := by
  let c : ℝ := Real.sqrt (1/2)
  have hm : (gaussianReal 0 1).map (fun x => c * x) = gaussianReal 0 (1/2) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    simp [c]
  haveI : ∀ _ : ι, SigmaFinite ((gaussianReal 0 1).map (fun x => c * x)) := fun _ => hm ▸ inferInstanceAs (SigmaFinite (gaussianReal 0 (1/2)))
  have hp : (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun x i => c * x i) =
      Measure.pi (fun _ : ι => gaussianReal 0 (1/2)) := by
    rw [Measure.pi_map_pi (fun _ => (show Measurable (fun x : ℝ => c * x) by fun_prop).aemeasurable)]
    simp only [hm]
  rw [← hp, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

noncomputable def eucLaw (n p : ℕ) : Measure (Euc n p) :=
  (Measure.pi (fun _ : Idx n p ⊕ Idx n p => gaussianReal 0 (1/2))).map (WithLp.toLp 2)

noncomputable def matLaw (n p : ℕ) : Measure (Mat n p) := (eucLaw n p).map (pack n p)

lemma matLaw_eq (n p : ℕ) : matLaw n p = (gaussianCoordinatesLaw n p).map matrixOfCoordinates := by
  have hf := flat_mp (ι := Idx n p) (gaussianReal 0 (1/2))
  change (Measure.map (pack n p) (Measure.map (WithLp.toLp 2) _)) = _
  rw [← hf.map_eq, Measure.map_map (by fun_prop) hf.measurable, Measure.map_map pack_cont.measurable (Measurable.comp (by fun_prop) hf.measurable)]
  rfl

lemma eucLaw_ac (n p : ℕ) : eucLaw n p ≪ volume := by
  have hp := PiLp.volume_preserving_toLp (Idx n p ⊕ Idx n p)
  rw [← hp.map_eq]
  exact (pi_ac (gaussianReal 0 (1/2)) (volume : Measure ℝ) (gaussianReal_absolutelyContinuous 0 (by norm_num))).map hp.measurable

lemma eucLaw_inv {n p : ℕ} (V : UnitaryMatrix n) : (eucLaw n p).map (unit_iso (p := p) V) = eucLaw n p := by
  let u := unit_iso (p := p) V
  let s : Euc n p → Euc n p := fun x => Real.sqrt (1/2 : ℝ) • x
  have hs : Measurable s := by dsimp [s]; fun_prop
  have hcomm : u ∘ s = s ∘ u := by funext x; exact u.map_smul _ _
  change (eucLaw n p).map u = _
  rw [eucLaw, gauss_lp, Measure.map_map u.continuous.measurable hs, hcomm,
    ← Measure.map_map hs u.continuous.measurable, stdGaussian_map]

lemma matLaw_inv {n p : ℕ} (V : UnitaryMatrix n) : (matLaw n p).map (fun X : Mat n p => V • X) = matLaw n p := by
  have hV : Measurable (fun X : Mat n p => V • X) := action_meas.comp (measurable_const.prodMk measurable_id)
  have he : (fun X : Mat n p => V • X) ∘ pack n p = pack n p ∘ unit_iso V := by
    funext x
    exact (unit_iso_pack V x).symm
  rw [matLaw, Measure.map_map hV pack_cont.measurable, he,
    ← Measure.map_map pack_cont.measurable (unit_iso V).continuous.measurable, eucLaw_inv]

lemma vol_rank {n p : ℕ} (h : p ≤ n) :
    ∀ᵐ x : Euc n p ∂volume, ((pack n p x).submatrix (Fin.castLE h) id).det ≠ 0 := by
  classical
  let P := pack n p
  let cut : Mat n p → Mat p p := fun X => X.submatrix (Fin.castLE h) id
  let I : Mat n p := Matrix.of fun i j => if i = Fin.castLE h j then 1 else 0
  let v := P.symm I
  have hcut (x : Euc n p) (t : ℝ) : cut (P (x - t • v)) = cut (P x) - Matrix.scalar (Fin p) (t : ℂ) := by
    rw [map_sub, map_smul, P.apply_symm_apply]
    ext i j
    simp [cut, I, Matrix.scalar, Matrix.diagonal_apply, Fin.castLE_injective h |>.eq_iff, Matrix.sub_apply, Complex.real_smul]
  have hcont : Continuous P := pack_cont
  have hc : Continuous cut := by dsimp [cut]; fun_prop
  let s := {z : Euc n p × ℝ | (cut (P (z.1 - z.2 • v))).det = 0}
  have hmeas : MeasurableSet s :=
    (show Continuous (fun z : Euc n p × ℝ => (cut (P (z.1 - z.2 • v))).det) by fun_prop).measurable (measurableSet_singleton 0)
  have hnull : ((volume : Measure (Euc n p)).prod (volume : Measure ℝ)) s = 0 := by
    rw [Measure.prod_apply hmeas, lintegral_eq_zero_iff' (measurable_measure_prodMk_left hmeas).aemeasurable]
    filter_upwards with x
    have hc' : (-(cut (P x))).charpoly ≠ 0 := Matrix.charpoly_monic _ |>.ne_zero
    have hf : (Prod.mk x ⁻¹' s).Finite := by
      have hi : Function.Injective (fun t : ℝ => -(t : ℂ)) := fun _ _ hab => Complex.ofReal_injective (neg_injective hab)
      have ha : Set.Finite ((fun t : ℝ => -(t : ℂ)) ⁻¹' {t | (-(cut (P x))).charpoly.eval t = 0}) :=
        (Polynomial.finite_setOfPred_isRoot hc').preimage hi.injOn
      apply ha.subset
      intro t ht
      change (cut (P (x - t • v))).det = 0 at ht
      rw [hcut] at ht
      change (-(cut (P x))).charpoly.eval (-(t : ℂ)) = 0
      rw [Matrix.eval_charpoly]
      simpa [map_neg, sub_eq_add_neg, add_comm] using ht
    exact hf.measure_zero _
  have hex : ∃ t : ℝ, (volume : Measure (Euc n p)) ((fun x => (x, t)) ⁻¹' s) = 0 := by
    rw [Measure.prod_apply_symm hmeas, lintegral_eq_zero_iff'] at hnull
    · exact hnull.exists
    · exact (measurable_measure_prodMk_right hmeas).aemeasurable
  obtain ⟨t, ht⟩ := hex
  have hp := measurePreserving_sub_right (volume : Measure (Euc n p)) (t • v)
  have hm : MeasurableSet {x : Euc n p | (cut (P x)).det = 0} :=
    (show Continuous (fun x : Euc n p => (cut (P x)).det) by fun_prop).measurable (measurableSet_singleton 0)
  change volume ((fun x : Euc n p => x - t • v) ⁻¹' {x : Euc n p | (cut (P x)).det = 0}) = 0 at ht
  rw [← Measure.map_apply hp.measurable hm, hp.map_eq] at ht
  rw [ae_iff]
  simpa only [not_ne_iff] using ht

lemma matLaw_rank {n p : ℕ} (h : p ≤ n) :
    ∀ᵐ X ∂matLaw n p, (X.submatrix (Fin.castLE h) id).det ≠ 0 := by
  have hm : MeasurableSet {X : Mat n p | (X.submatrix (Fin.castLE h) id).det ≠ 0} :=
    ((show Continuous (fun X : Mat n p => (X.submatrix (Fin.castLE h) id).det) by fun_prop).measurable (measurableSet_singleton 0)).compl
  exact (ae_map_iff pack_cont.measurable.aemeasurable hm).2 ((eucLaw_ac n p).ae_le (vol_rank h))

noncomputable def frameLaw (n p : ℕ) : Measure (Mat n p) := (matLaw n p).map polar

lemma frameLaw_inv {n p : ℕ} (V : UnitaryMatrix n) : (frameLaw n p).map (fun X : Mat n p => V • X) = frameLaw n p := by
  have hV : Measurable (fun X : Mat n p => V • X) := action_meas.comp (measurable_const.prodMk measurable_id)
  have he : (fun X : Mat n p => V • X) ∘ polar = polar ∘ (fun X : Mat n p => V • X) := by
    funext X
    exact (polar_comm V X).symm
  rw [frameLaw, Measure.map_map hV polar_meas, he, ← Measure.map_map polar_meas hV, matLaw_inv]

lemma frameLaw_gram {n p : ℕ} (h : p ≤ n) : ∀ᵐ X ∂frameLaw n p, Xᴴ * X = 1 := by
  have hm : MeasurableSet {X : Mat n p | Xᴴ * X = 1} :=
    (show Continuous (fun X : Mat n p => Xᴴ * X) by fun_prop).measurable (measurableSet_singleton 1)
  apply (ae_map_iff polar_meas.aemeasurable hm).2
  filter_upwards [matLaw_rank h] with X hX
  exact polar_gram X (gram_unit h X hX)

lemma frameLaw_prob (n p : ℕ) : IsProbabilityMeasure (frameLaw n p) := by
  have hm : Measurable (WithLp.toLp 2 : ((Idx n p ⊕ Idx n p) → ℝ) → Euc n p) := by fun_prop
  refine ⟨?_⟩
  simp only [frameLaw, matLaw, eucLaw, Measure.map_apply polar_meas MeasurableSet.univ, Set.preimage_univ,
    Measure.map_apply pack_cont.measurable MeasurableSet.univ, Measure.map_apply hm MeasurableSet.univ, measure_univ]

def rowEquiv {n m : ℕ} (h : m ≤ n) : Fin m ⊕ Fin (n-m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
def indexEquiv {n m p : ℕ} (h : m ≤ n) : Idx m p ⊕ Idx (n-m) p ≃ Idx n p :=
  (Equiv.sumProdDistrib (Fin m) (Fin (n-m)) (Fin p)).symm.trans
    (Equiv.prodCongr (rowEquiv h) (Equiv.refl _))

lemma rowEquiv_left {n m : ℕ} (h : m ≤ n) (i : Fin m) : rowEquiv h (Sum.inl i) = Fin.castLE h i := by
  apply Fin.ext
  rfl

noncomputable def join {n m p : ℕ} (h : m ≤ n) : GaussianCoordinates m p × GaussianCoordinates (n-m) p ≃ᵐ GaussianCoordinates n p :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx m p ⊕ Idx (n-m) p => ℝ × ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Idx n p => ℝ × ℝ) (indexEquiv h))

lemma join_mp {n m p : ℕ} (h : m ≤ n) : MeasurePreserving (join (p := p) h)
    ((gaussianCoordinatesLaw m p).prod (gaussianCoordinatesLaw (n-m) p)) (gaussianCoordinatesLaw n p) := by
  let ν := gaussianReal 0 (1 / 2)
  exact (measurePreserving_piCongrLeft (fun _ : Idx n p => ν.prod ν) (indexEquiv h)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Idx m p ⊕ Idx (n-m) p => ν.prod ν))

lemma join_inl {n m p : ℕ} (h : m ≤ n) (x : GaussianCoordinates m p × GaussianCoordinates (n-m) p) (i : Fin m) (j : Fin p) :
    matrixOfCoordinates (join h x) (rowEquiv h (Sum.inl i)) j = matrixOfCoordinates x.1 i j := by
  have he : (indexEquiv h).symm (rowEquiv h (Sum.inl i), j) = Sum.inl (i,j) := by
    apply (indexEquiv h).injective
    simp [indexEquiv]
  simp [matrixOfCoordinates, join, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, he]
  exact ⟨rfl, rfl⟩

lemma join_inr {n m p : ℕ} (h : m ≤ n) (x : GaussianCoordinates m p × GaussianCoordinates (n-m) p) (i : Fin (n-m)) (j : Fin p) :
    matrixOfCoordinates (join h x) (rowEquiv h (Sum.inr i)) j = matrixOfCoordinates x.2 i j := by
  have he : (indexEquiv h).symm (rowEquiv h (Sum.inr i), j) = Sum.inr (i,j) := by
    apply (indexEquiv h).injective
    simp [indexEquiv]
  simp [matrixOfCoordinates, join, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, he]
  exact ⟨rfl, rfl⟩

lemma join_left {n m p : ℕ} (h : m ≤ n) (x : GaussianCoordinates m p × GaussianCoordinates (n-m) p) :
    (matrixOfCoordinates (join h x)).submatrix (Fin.castLE h) id = matrixOfCoordinates x.1 := by
  ext i j
  change matrixOfCoordinates (join h x) (Fin.castLE h i) j = _
  rw [← rowEquiv_left h i]
  exact join_inl h x i j

lemma join_gram {n m p : ℕ} (h : m ≤ n) (x : GaussianCoordinates m p × GaussianCoordinates (n-m) p) :
    (matrixOfCoordinates (join h x))ᴴ * matrixOfCoordinates (join h x) =
      (matrixOfCoordinates x.1)ᴴ * matrixOfCoordinates x.1 + (matrixOfCoordinates x.2)ᴴ * matrixOfCoordinates x.2 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply]
  rw [← (rowEquiv h).sum_comp, Fintype.sum_sum_type]
  simp only [join_inl, join_inr]

noncomputable def obs {n m p : ℕ} (h : m ≤ n) (R : Mat p p) (X : Mat n p) : Mat p p :=
  ((X.submatrix (Fin.castLE h) id) * R)ᴴ * ((X.submatrix (Fin.castLE h) id) * R)

lemma obs_meas {n m p : ℕ} (h : m ≤ n) (R : Mat p p) : Measurable (obs h R) :=
  (show Continuous (obs h R) by unfold obs; fun_prop).measurable

lemma obs_left {n m p : ℕ} (h : m ≤ n) (Q : Mat n p) (R : Mat p p) (V : UnitaryMatrix n) :
    let U := (V : Mat n n).submatrix id (Fin.castLE h)
    (Q * R)ᴴ * U * Uᴴ * (Q * R) = obs h R (V⁻¹ • Q) := by
  intro U
  have hc : (V⁻¹ • Q).submatrix (Fin.castLE h) id = Uᴴ * Q := rfl
  unfold obs
  rw [hc]
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma obs_right {n m p : ℕ} (h : m ≤ n) (R : Mat p p) (x : GaussianCoordinates m p × GaussianCoordinates (n-m) p) :
    let G := matrixOfCoordinates x.1
    let H := matrixOfCoordinates x.2
    let A := Gᴴ * G
    let B := Hᴴ * H
    let S := (CFC.sqrt (A + B))⁻¹
    obs h R (polar (matrixOfCoordinates (join h x))) = Rᴴ * S * A * S * R := by
  intro G H A B S
  let X := matrixOfCoordinates (join h x)
  have hs : Sᴴ = S := by
    change (CFC.sqrt (A + B))⁻¹ᴴ = (CFC.sqrt (A + B))⁻¹
    rw [Matrix.conjTranspose_nonsing_inv]
    exact congrArg Inv.inv (CFC.sqrt_nonneg (A+B)).isSelfAdjoint.star_eq
  have he : (polar X).submatrix (Fin.castLE h) id = G * S := by
    have hh : (X * (CFC.sqrt (Xᴴ * X))⁻¹).submatrix (Fin.castLE h) id =
        (X.submatrix (Fin.castLE h) id) * (CFC.sqrt (Xᴴ * X))⁻¹ := rfl
    rw [polar, hh, join_left h x, join_gram h x]
  change obs h R (polar X) = _
  rw [obs, he]
  simp [Matrix.conjTranspose_mul, hs, Matrix.mul_assoc, A]

end OMA.MO165979

open OMA.MO165979

theorem OMA.solution : type_of% @OMA.S_mo_165979.main := by
  intro n m p hpm hmn T μ hμ hprob
  let h : m ≤ n := hmn.le
  have hp : p ≤ n := hpm.le.trans h
  obtain ⟨Q,R,hQ,hT⟩ := qr hp T
  refine ⟨Q,R,hQ,hT,?_⟩
  rw [hT]
  have hframe : IsProbabilityMeasure (frameLaw n p) := frameLaw_prob n p
  have h1 := OMA.MO165979.average μ (frameLaw n p) (obs h R) (obs_meas h R) action_meas frameLaw_inv Q
    ((frameLaw_gram hp).mono (fun X hX => orbit hp Q X hQ hX))
  have hg : Measurable (matrixOfCoordinates : GaussianCoordinates n p → Mat n p) := by
    apply Continuous.measurable
    unfold matrixOfCoordinates
    apply continuous_matrix
    intro i j
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_apply (i,j))
  have hleft : (fun V : UnitaryMatrix n =>
      let U := (V : Mat n n).submatrix id (Fin.castLE h)
      (Q * R)ᴴ * U * Uᴴ * (Q * R)) = (fun V : UnitaryMatrix n => obs h R (V⁻¹ • Q)) := funext (obs_left h Q R)
  rw [hleft, ← h1, frameLaw, matLaw_eq, ← (join_mp (p := p) h).map_eq,
    Measure.map_map hg (join h).measurable,
    Measure.map_map polar_meas (hg.comp (join h).measurable),
    Measure.map_map (obs_meas h R) (polar_meas.comp (hg.comp (join h).measurable))]
  exact congrArg (fun f : GaussianCoordinates m p × GaussianCoordinates (n-m) p → Mat p p =>
    Measure.map f ((gaussianCoordinatesLaw m p).prod (gaussianCoordinatesLaw (n-m) p))) (funext (obs_right h R))
