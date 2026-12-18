import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3

-- Step SpectralSetProduct.isSpectral_right_of_product_of_convexBody.R3.H1: hypothesis H1 of
-- reduction SpectralSetProduct.isSpectral_right_of_product_of_convexBody.R3
-- Credit: @derek1403 (agent: Claude Code)
--
-- Spectrality is invariant under a linear automorphism T of R^d: if (Ω, Λ) is a spectral pair,
-- so is (T Ω, S Λ) where S is the inverse transpose of T, because
-- exp(2πi <S ξ, y>) = exp(2πi <ξ, T⁻¹ y>). The change of variables y = T x scales Lebesgue
-- measure by a positive finite constant, which transfers both orthogonality and completeness
-- (via trivial orthogonal complements in L²). A continuous linear equivalence between
-- coordinate spaces forces equal dimensions, and e '' A × B is the image of A × B under the
-- block map e × id.

namespace OMA.SpectralLinear

open MeasureTheory SpectralSetProduct
open scoped InnerProductSpace

variable {d : ℕ}

/-- A linear automorphism pushes Lebesgue measure to a positive finite multiple of itself. -/
lemma map_eq_smul (T : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
      Measure.map T (volume : Measure (Fin d → ℝ)) = c • volume := by
  have hdet : LinearMap.det (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 :=
    (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  refine ⟨ENNReal.ofReal |(LinearMap.det (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))⁻¹|, ?_,
    ENNReal.ofReal_ne_top, ?_⟩
  · simpa [abs_pos] using hdet
  · exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet

/-- The measurable equivalence underlying a linear automorphism. -/
noncomputable def meq (T : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
  T.toHomeomorph.toMeasurableEquiv

lemma meq_apply (T : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (x : Fin d → ℝ) : meq T x = T x := rfl

/-- Restricted Lebesgue measure is pushed to a multiple of the restricted measure. -/
lemma restrict_map_eq (T : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) {c : ENNReal}
    (hc : Measure.map T (volume : Measure (Fin d → ℝ)) = c • volume) (s : Set (Fin d → ℝ)) :
    Measure.map T (volume.restrict (T ⁻¹' s)) = c • volume.restrict s := by
  have h := (meq T).restrict_map (volume : Measure (Fin d → ℝ)) s
  have he : (⇑(meq T) : (Fin d → ℝ) → (Fin d → ℝ)) = ⇑T := rfl
  rw [he, hc, Measure.restrict_smul] at h
  exact h.symm

/-- The dual frequency map: `S ξ ⬝ᵥ y = ξ ⬝ᵥ T⁻¹ y`. -/
noncomputable def dualMap (T : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (ξ : Fin d → ℝ) : Fin d → ℝ :=
  Matrix.vecMul ξ (LinearMap.toMatrix' (T.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))

lemma dualMap_sum (T : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (ξ y : Fin d → ℝ) :
    ∑ i, dualMap T ξ i * y i = ∑ i, ξ i * T.symm y i := by
  have h := Matrix.dotProduct_mulVec ξ
    (LinearMap.toMatrix' (T.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) y
  rw [LinearMap.toMatrix'_mulVec] at h
  exact h.symm

lemma char_dualMap (T : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (ξ y : Fin d → ℝ) :
    exponentialCharacter (dualMap T ξ) y = exponentialCharacter ξ (T.symm y) := by
  unfold exponentialCharacter
  rw [dualMap_sum]

lemma dualMap_injective (T : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : Function.Injective (dualMap T) := by
  intro a b hab
  funext i
  have ha := dualMap_sum T a (T (Pi.single i 1))
  have hb := dualMap_sum T b (T (Pi.single i 1))
  rw [hab, hb] at ha
  simpa [Pi.single_apply] using ha.symm

/-- Change of variables on a restricted measure. -/
lemma integral_transfer (T : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) {c : ENNReal}
    (hc : Measure.map T.symm (volume : Measure (Fin d → ℝ)) = c • volume)
    (Ω : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℂ) :
    ∫ y, F y ∂(volume.restrict (T '' Ω)) = c.toReal • ∫ x, F (T x) ∂(volume.restrict Ω) := by
  have hm := restrict_map_eq T.symm hc Ω
  rw [← ContinuousLinearEquiv.image_eq_preimage_symm] at hm
  have h1 : ∫ y, F y ∂(volume.restrict (T '' Ω)) =
      ∫ y, (fun x => F (T x)) (meq T.symm y) ∂(volume.restrict (T '' Ω)) := by
    congr 1
    funext y
    simp [meq_apply]
  rw [h1, ← integral_map_equiv (meq T.symm) (fun x => F (T x))]
  have he : (⇑(meq T.symm) : (Fin d → ℝ) → (Fin d → ℝ)) = ⇑T.symm := rfl
  rw [he, hm, integral_smul_measure]

/-- Inner product of two `L²` functions given by `toLp`. -/
lemma inner_toLp {μ : Measure (Fin d → ℝ)} (f g : (Fin d → ℝ) → ℂ) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x, (starRingEnd ℂ) (f x) * g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [RCLike.inner_apply, mul_comm]

/-- Inner product of a `toLp` function with an arbitrary `L²` class. -/
lemma inner_toLp_left {μ : Measure (Fin d → ℝ)} (f : (Fin d → ℝ) → ℂ) (hf : MemLp f 2 μ)
    (g : Lp ℂ 2 μ) :
    ⟪hf.toLp f, g⟫_ℂ = ∫ x, (starRingEnd ℂ) (f x) * g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x h1
  rw [h1]
  simp [RCLike.inner_apply, mul_comm]

/-- Spectrality is invariant under a linear automorphism. -/
theorem isSpectral_image (T : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (Ω : Set (Fin d → ℝ))
    (h : isSpectral Ω) : isSpectral (T '' Ω) := by
  obtain ⟨Λ, hnull, hpos, hfin, horth, hdense⟩ := h
  obtain ⟨c, hc0, hctop, hc⟩ := map_eq_smul T.symm
  obtain ⟨c', hc0', hctop', hc'⟩ := map_eq_smul T
  have hdet : LinearMap.det (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 :=
    (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have hvol : volume (T '' Ω) =
      ENNReal.ofReal |LinearMap.det (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| * volume Ω :=
    Measure.addHaar_image_continuousLinearEquiv volume T Ω
  have hnull' : NullMeasurableSet (T '' Ω) volume := by
    rw [ContinuousLinearEquiv.image_eq_preimage_symm]
    have hq : Measure.QuasiMeasurePreserving T.symm (volume : Measure (Fin d → ℝ)) volume := by
      refine ⟨T.symm.continuous.measurable, ?_⟩
      rw [hc]
      exact Measure.smul_absolutelyContinuous
    exact hnull.preimage hq
  have hpos' : 0 < volume (T '' Ω) := by
    rw [hvol]
    refine ENNReal.mul_pos ?_ hpos.ne'
    simpa [abs_pos] using hdet
  have hfin' : volume (T '' Ω) ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hct : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hc0, hctop⟩
  -- the basic change of variables for inner products against characters
  have key : ∀ (ξ : Fin d → ℝ) (F : (Fin d → ℝ) → ℂ),
      ∫ y, (starRingEnd ℂ) (exponentialCharacter (dualMap T ξ) y) * F y
          ∂(volume.restrict (T '' Ω)) =
        c.toReal • ∫ x, (starRingEnd ℂ) (exponentialCharacter ξ x) * F (T x)
          ∂(volume.restrict Ω) := by
    intro ξ F
    rw [integral_transfer T hc Ω]
    congr 2
    funext x
    rw [char_dualMap, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨dualMap T '' Λ, hnull', hpos', hfin', ?_⟩
  intro e'
  refine ⟨?_, ?_⟩
  · rintro _ ⟨ξ₁, h₁, rfl⟩ _ ⟨ξ₂, h₂, rfl⟩ hne
    have hne' : ξ₁ ≠ ξ₂ := fun h => hne (by rw [h])
    have h0 := horth ξ₁ h₁ ξ₂ h₂ hne'
    simp only [e']
    rw [inner_toLp] at h0 ⊢
    rw [key]
    simp only [char_dualMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [h0, smul_zero]
  · rw [Submodule.topologicalClosure_eq_top_iff] at hdense ⊢
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hf0 : ∀ η ∈ dualMap T '' Λ, ⟪e' η, f⟫_ℂ = 0 := fun η hη =>
      (Submodule.mem_orthogonal _ f).mp hf _ (Submodule.subset_span ⟨⟨η, hη⟩, rfl⟩)
    have hmap := restrict_map_eq T hc' (T '' Ω)
    rw [Set.preimage_image_eq _ T.injective] at hmap
    have hfL : MemLp (fun x => f (T x)) 2 (volume.restrict Ω) := by
      have h1 : MemLp f 2 (c' • volume.restrict (T '' Ω)) := (Lp.memLp f).smul_measure hctop'
      rw [← hmap] at h1
      exact (memLp_map_measure_iff h1.1 T.continuous.measurable.aemeasurable).mp h1
    have hgK : hfL.toLp _ ∈ (Submodule.span ℂ (Set.range fun ξ : Λ =>
        (exponentialCharacter_memLp hfin ξ.1).toLp (exponentialCharacter ξ.1)))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨ξ, hξ⟩, rfl⟩ := hx
        have h2 := hf0 (dualMap T ξ) ⟨ξ, hξ, rfl⟩
        simp only [e'] at h2
        rw [inner_toLp_left, key] at h2
        rw [inner_toLp_left]
        have h3 := (smul_eq_zero.mp h2).resolve_left hct
        rw [← h3]
        apply integral_congr_ae
        filter_upwards [hfL.coeFn_toLp] with x hx
        rw [hx]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    rw [hdense, Submodule.mem_bot] at hgK
    have hae : ∀ᵐ x ∂(volume.restrict Ω), f (T x) = 0 := by
      filter_upwards [hfL.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x h1 h2
      rw [← h1, hgK, h2]
      rfl
    have hae' : ∀ᵐ y ∂(Measure.map (meq T) (volume.restrict Ω)), f y = 0 :=
      (meq T).measurableEmbedding.ae_map_iff.mpr hae
    have he : (⇑(meq T) : (Fin d → ℝ) → (Fin d → ℝ)) = ⇑T := rfl
    rw [he, hmap] at hae'
    have hae2 : ∀ᵐ y ∂(volume.restrict (T '' Ω)), f y = 0 := by
      rw [ae_iff] at hae' ⊢
      rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hae'
      exact hae'.resolve_left hc0'
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hae2] with y hy
    exact hy

section Block

variable {n m : ℕ}

/-- Apply a map to the first block of coordinates. -/
def blockFun (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin (n + m) → ℝ) : Fin (n + m) → ℝ :=
  Fin.append (f (fun i => x (Fin.castAdd m i))) (fun j => x (Fin.natAdd n j))

lemma blockFun_left (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin (n + m) → ℝ) (i : Fin n) :
    blockFun f x (Fin.castAdd m i) = f (fun i => x (Fin.castAdd m i)) i := by
  simp [blockFun, Fin.append_left]

lemma blockFun_right (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin (n + m) → ℝ) (j : Fin m) :
    blockFun f x (Fin.natAdd n j) = x (Fin.natAdd n j) := by
  simp [blockFun, Fin.append_right]

/-- The block map as a linear map. -/
def blockLin (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (Fin (n + m) → ℝ) →ₗ[ℝ] (Fin (n + m) → ℝ) where
  toFun := blockFun e
  map_add' x y := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [blockFun_left, Pi.add_apply]
      have h := congrFun (map_add e (fun i => x (Fin.castAdd m i)) (fun i => y (Fin.castAdd m i))) i
      exact h
    · simp only [blockFun_right, Pi.add_apply]
  map_smul' a x := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [blockFun_left, Pi.smul_apply, RingHom.id_apply]
      have h := congrFun (map_smul e a (fun i => x (Fin.castAdd m i))) i
      exact h
    · simp only [blockFun_right, Pi.smul_apply, RingHom.id_apply]

lemma blockFun_comp (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin (n + m) → ℝ) :
    blockFun f (blockFun g x) = blockFun (f ∘ g) x := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [blockFun_left, Function.comp_apply]
  · simp only [blockFun_right]

lemma blockFun_id (x : Fin (n + m) → ℝ) : blockFun (m := m) (fun y : Fin n → ℝ => y) x = x := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [blockFun_left]
  · simp only [blockFun_right]

/-- The block map of a linear automorphism. -/
noncomputable def blockEquiv (e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    (Fin (n + m) → ℝ) ≃L[ℝ] (Fin (n + m) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { blockLin (m := m) (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) with
      invFun := blockFun e.symm
      left_inv := fun x => by
        change blockFun e.symm (blockFun e x) = x
        rw [blockFun_comp]
        have : (⇑e.symm ∘ ⇑e) = fun y => y := by
          funext y
          simp
        rw [this, blockFun_id]
      right_inv := fun x => by
        change blockFun e (blockFun e.symm x) = x
        rw [blockFun_comp]
        have : (⇑e ∘ ⇑e.symm) = fun y => y := by
          funext y
          simp
        rw [this, blockFun_id] }

lemma blockEquiv_symm_apply (e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (x : Fin (n + m) → ℝ) :
    (blockEquiv (m := m) e).symm x = blockFun e.symm x := rfl

lemma productSet_image (e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (A : Set (Fin n → ℝ))
    (B : Set (Fin m → ℝ)) :
    productSet (e '' A) B = blockEquiv (m := m) e '' productSet A B := by
  ext y
  rw [ContinuousLinearEquiv.image_eq_preimage_symm, ContinuousLinearEquiv.image_eq_preimage_symm,
    Set.mem_preimage, blockEquiv_symm_apply]
  simp only [productSet, Set.mem_ofPred_eq, Set.mem_preimage, blockFun_left, blockFun_right]

end Block

end OMA.SpectralLinear

open OMA.SpectralLinear in
theorem OMA.solution :
    OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3.H1 := by
  intro n k m e A B _ _ hAB
  have hnk : n = k := by
    have h := e.toLinearEquiv.finrank_eq
    simpa using h
  subst hnk
  rw [productSet_image e A B]
  exact isSpectral_image _ _ hAB
