import OMAStatements.S_mo_385660

open MeasureTheory Filter Set OMA.S_mo_385660
open scoped ContDiff ENNReal NNReal Topology BoundedContinuousFunction

namespace OUProof

section Semigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : ℝ≥0 → E →L[ℝ] E}

private theorem orbit_zero (hzero : ∀ x, T 0 x = x) (x : E) : orbit T x 0 = x := by
  simp [orbit, hzero]

private theorem orbit_deriv_right
    (hadd : ∀ s t x, T (s + t) x = T s (T t x)) {x y : E}
    (h : (x, y) ∈ generatorGraph T) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (orbit T x) (orbit T y s) (Ioi s) s := by
  have h' : HasDerivWithinAt (orbit T x) y (Ioi (0 : ℝ)) 0 := h
  have hshift : HasDerivWithinAt (fun t : ℝ ↦ t - s) 1 (Ioi s) s :=
    ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ ↦ t - s) (Ioi s) (Ioi 0) := by
    intro t ht
    change 0 < t - s
    exact sub_pos.mpr ht
  have hcomp := h'.scomp_of_eq s hshift hmaps (sub_self s).symm
  have ht := (T s.toNNReal).hasFDerivAt.comp_hasDerivWithinAt s hcomp
  refine (by simpa only [one_smul, ContinuousLinearMap.fderiv, orbit, Function.comp_def] using ht :
    HasDerivWithinAt (fun t : ℝ ↦ T s.toNNReal (T (t - s).toNNReal x))
      (orbit T y s) (Ioi s) s).congr ?_ ?_
  · intro t ht
    change T t.toNNReal x = T s.toNNReal (T (t-s).toNNReal x)
    rw [← hadd, ← Real.toNNReal_add hs (sub_nonneg.mpr ht.le)]
    rw [show s + (t - s) = t by ring]
  · simp [orbit, ← hadd]

private theorem orbit_commutes (hadd : ∀ s t x, T (s + t) x = T s (T t x))
    {x y : E} (h : (x,y) ∈ generatorGraph T) (t : ℝ≥0) :
    (T t x, T t y) ∈ generatorGraph T := by
  have h' : HasDerivWithinAt (orbit T x) y (Ioi (0 : ℝ)) 0 := h
  have heq : orbit T (T t x) = T t ∘ orbit T x := by
    funext s
    simp only [orbit, Function.comp_def, ← hadd]
    rw [add_comm]
  change HasDerivWithinAt (orbit T (T t x)) (T t y) (Ioi 0) 0
  rw [heq]
  exact (T t).hasFDerivAt.comp_hasDerivWithinAt 0 h'

private noncomputable def orbitIntegral (T : ℝ≥0 → E →L[ℝ] E)
    (hcont : ∀ x, Continuous (orbit T x)) (hnorm : ∀ t, ‖T t‖ ≤ 1)
    (t : ℝ) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ s in (0 : ℝ)..t, orbit T x s
      map_add' := by
        intro x y
        simp only [orbit, map_add]
        exact intervalIntegral.integral_add ((hcont x).intervalIntegrable _ _)
          ((hcont y).intervalIntegrable _ _)
      map_smul' := by
        intro c x
        simp [orbit, intervalIntegral.integral_smul] }
    |t| (by
      intro x
      have h : ∀ s ∈ uIoc 0 t, ‖orbit T x s‖ ≤ ‖x‖ := fun s _ ↦
        ((T s.toNNReal).le_opNorm x).trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnorm s.toNNReal) (norm_nonneg x))
      change ‖∫ s in (0 : ℝ)..t, orbit T x s‖ ≤ |t| * ‖x‖
      simpa only [sub_zero, mul_comm] using (intervalIntegral.norm_integral_le_of_norm_le_const h))

variable [CompleteSpace E]

private theorem orbitIntegral_deriv (hcont : ∀ x, Continuous (orbit T x))
    (hnorm : ∀ t, ‖T t‖ ≤ 1) (x : E) :
    HasDerivAt (fun t ↦ orbitIntegral T hcont hnorm t x) (orbit T x 0) 0 := by
  exact intervalIntegral.integral_hasDerivAt_right ((hcont x).intervalIntegrable _ _)
    (hcont x).stronglyMeasurable.stronglyMeasurableAtFilter (hcont x).continuousAt

private theorem generator_iff_integral (hzero : ∀ x, T 0 x = x)
    (hadd : ∀ s t x, T (s + t) x = T s (T t x)) (hcont : ∀ x, Continuous (orbit T x))
    (hnorm : ∀ t, ‖T t‖ ≤ 1) (x y : E) :
    (x,y) ∈ generatorGraph T ↔
      ∀ t : ℝ, 0 ≤ t → orbitIntegral T hcont hnorm t y = orbit T x t - x := by
  constructor
  · intro h t ht
    nth_rw 2 [← orbit_zero hzero x]
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht (hcont x).continuousOn
      (fun s hs ↦ orbit_deriv_right hadd h hs.1.le) ((hcont y).intervalIntegrable _ _)
  · intro h
    have hd := (orbitIntegral_deriv hcont hnorm y).hasDerivWithinAt (s := Ici 0)
    have hd' := hd.add_const x
    have : HasDerivWithinAt (orbit T x) (orbit T y 0) (Ici 0) 0 := by
      exact hd'.congr (fun t ht ↦ by rw [h t ht, sub_add_cancel]) (by rw [h 0 le_rfl, sub_add_cancel])
    change HasDerivWithinAt (orbit T x) y (Ioi 0) 0
    simpa only [orbit_zero hzero] using this.Ioi_of_Ici

private theorem isClosed_generator (hzero : ∀ x, T 0 x = x)
    (hadd : ∀ s t x, T (s + t) x = T s (T t x)) (hcont : ∀ x, Continuous (orbit T x))
    (hnorm : ∀ t, ‖T t‖ ≤ 1) : IsClosed (generatorGraph T) := by
  have heq : generatorGraph T = ⋂ t : Ici (0 : ℝ),
      {z : E × E | orbitIntegral T hcont hnorm t z.2 = orbit T z.1 t - z.1} := by
    ext z
    rcases z with ⟨x,y⟩
    rw [generator_iff_integral hzero hadd hcont hnorm, Set.mem_iInter]
    exact ⟨fun h t ↦ h t t.2, fun h t ht ↦ h ⟨t, ht⟩⟩
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_eq
    ((orbitIntegral T hcont hnorm t).continuous.comp continuous_snd)
    (((T (t : ℝ).toNNReal).continuous.comp continuous_fst).sub continuous_fst)

private theorem intervalIntegral_mem_submodule {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (K : Submodule ℝ F) (hK : IsClosed (K : Set F))
    {f : ℝ → F} (hf : Continuous f) (t : ℝ) (ht : 0 ≤ t)
    (hmem : ∀ s : ℝ, 0 ≤ s → f s ∈ K) : (∫ s in (0 : ℝ)..t, f s) ∈ K := by
  have : IsClosed (K : Set F) := hK
  apply (Submodule.Quotient.mk_eq_zero K).1
  change K.mkQL (∫ s in (0 : ℝ)..t, f s) = 0
  rw [← K.mkQL.intervalIntegral_comp_comm (hf.intervalIntegrable 0 t)]
  have heq : (∫ s in (0 : ℝ)..t, K.mkQL (f s)) = ∫ _ in (0 : ℝ)..t, (0 : F ⧸ K) := by
    apply intervalIntegral.integral_congr
    intro s hs
    exact (Submodule.Quotient.mk_eq_zero K).2 (hmem s (by rw [uIcc_of_le ht] at hs; exact hs.1))
  rw [heq, intervalIntegral.integral_zero]

-- Average the orbits of graph pairs in the closed submodule. The first coordinates of
-- the test pairs are dense, so the integrated graph identities extend to all inputs.
private theorem closed_core
    (hzero : ∀ x, T 0 x = x)
    (hadd : ∀ s t x, T (s + t) x = T s (T t x)) (hcont : ∀ x, Continuous (orbit T x))
    (hnorm : ∀ t, ‖T t‖ ≤ 1) (D : Submodule ℝ (E × E))
    (hsub : (D : Set (E × E)) ⊆ generatorGraph T)
    (hdense : Dense (Prod.fst '' (D : Set (E × E))))
    (hlift : ∀ z ∈ D, ∀ t : ℝ≥0, ∃ y, (T t z.1, y) ∈ D.topologicalClosure) :
    closure (D : Set (E × E)) = generatorGraph T := by
  let K := D.topologicalClosure
  have hclosed : IsClosed (K : Set (E × E)) := D.isClosed_topologicalClosure
  have hK : (K : Set (E × E)) ⊆ generatorGraph T :=
    closure_minimal hsub (isClosed_generator hzero hadd hcont hnorm)
  have huniq {x y z : E} (hy : (x,y) ∈ generatorGraph T) (hz : (x,z) ∈ generatorGraph T) :
      y = z :=
    UniqueDiffWithinAt.eq_deriv (Ici 0) ((uniqueDiffOn_Ici 0) 0 self_mem_Ici)
      hy.Ici_of_Ioi hz.Ici_of_Ioi
  apply le_antisymm hK
  rintro ⟨x,y⟩ hxy
  have hi (t : ℝ) (ht : 0 ≤ t) (x' : E) :
      (orbitIntegral T hcont hnorm t x', orbit T x' t - x') ∈ K := by
    refine hdense.induction (fun v hv ↦ ?_) ?_ x'
    · rcases hv with ⟨⟨a,b⟩,hab,rfl⟩
      have hm (s : ℝ) (_ : 0 ≤ s) : (orbit T a s, orbit T b s) ∈ K := by
        obtain ⟨v,hv⟩ := hlift (a,b) hab s.toNNReal
        have hgen := orbit_commutes hadd (hsub hab) s.toNNReal
        have heq : v = orbit T b s := huniq (hK hv) hgen
        change (T s.toNNReal a, orbit T b s) ∈ D.topologicalClosure
        exact heq ▸ hv
      have hj := intervalIntegral_mem_submodule K hclosed ((hcont a).prodMk (hcont b)) t ht hm
      change (∫ s in (0 : ℝ)..t, (orbit T a s, orbit T b s)) ∈ K at hj
      have hprod : (∫ s in (0 : ℝ)..t, (orbit T a s, orbit T b s)) =
          (orbitIntegral T hcont hnorm t a, orbitIntegral T hcont hnorm t b) := by
        apply Prod.ext
        · exact (ContinuousLinearMap.fst ℝ E E).intervalIntegral_comp_comm
            (((hcont a).prodMk (hcont b)).intervalIntegrable 0 t) |>.symm
        · exact (ContinuousLinearMap.snd ℝ E E).intervalIntegral_comp_comm
            (((hcont a).prodMk (hcont b)).intervalIntegrable 0 t) |>.symm
      rwa [hprod, (generator_iff_integral hzero hadd hcont hnorm a b).1 (hsub hab) t ht] at hj
    · exact hclosed.preimage
        ((orbitIntegral T hcont hnorm t).continuous.prodMk
          ((T t.toNNReal).continuous.sub continuous_id))
  have hxlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).1
    (orbitIntegral_deriv hcont hnorm x).hasDerivWithinAt
  have hylim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).1
    (show HasDerivWithinAt (orbit T x) y (Ioi 0) 0 from hxy)
  change Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ •
    (orbitIntegral T hcont hnorm t x - orbitIntegral T hcont hnorm 0 x)) _ _ at hxlim
  change Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ • (orbit T x t - orbit T x 0)) _ _ at hylim
  have hiz : orbitIntegral T hcont hnorm 0 x = 0 := intervalIntegral.integral_same
  simp only [hiz, sub_zero, orbit_zero hzero] at hxlim
  simp only [orbit_zero hzero, sub_zero] at hylim
  change (x,y) ∈ K
  exact hclosed.mem_of_tendsto (hxlim.prodMk_nhds hylim) <| by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    exact K.smul_mem t⁻¹ (hi t ht.le x)

end Semigroup


section Differential

variable {d : ℕ}

private theorem laplacian_test (f : Space d → ℝ) (hf : IsTest f) :
    IsTest (Laplacian.laplacian f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  have hcont : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 f) := hf.1.iteratedFDeriv_right (by
    change (↑((⊤ : ℕ∞) + 2) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)
  have hsupp := hf.2.iteratedFDeriv (𝕜 := ℝ) 2
  have hfinite (i : Fin d) :
      ContDiff ℝ ∞ (fun x ↦ iteratedFDeriv ℝ 2 f x
        ![EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i]) := by
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Space d) ℝ
      ![EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i]).contDiff.comp hcont
  constructor
  · exact ContDiff.sum (fun i _ ↦ hfinite i)
  · apply hsupp.mono
    intro x hx
    by_contra hn
    apply hx
    have hz : iteratedFDeriv ℝ 2 f x = 0 := Classical.not_not.mp hn
    simp [hz]

private theorem drift_test (f : Space d → ℝ) (hf : IsTest f) :
    IsTest (fun x ↦ fderiv ℝ f x x) := by
  refine ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_id, ?_⟩
  apply (hf.2.fderiv ℝ).mono
  intro x hx
  by_contra hn
  apply hx
  have hz : fderiv ℝ f x = 0 := Classical.not_not.mp hn
  simp [hz]

private theorem differential_test (f : Space d → ℝ) (hf : IsTest f) :
    IsTest (differential f) :=
  ⟨(laplacian_test f hf).1.sub (drift_test f hf).1,
   (laplacian_test f hf).2.sub (drift_test f hf).2⟩

private theorem differential_add (f g : Space d → ℝ)
    (hf : IsTest f) (hg : IsTest g) (x : Space d) :
    differential (f + g) x = differential f x + differential g x := by
  have hf2 : ContDiffAt ℝ 2 f x := (hf.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hg2 : ContDiffAt ℝ 2 g x := (hg.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  simp only [differential, hf2.laplacian_add hg2,
    fderiv_add (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x),
    add_apply]
  ring

private theorem differential_smul (c : ℝ) (f : Space d → ℝ)
    (hf : IsTest f) (x : Space d) :
    differential (c • f) x = c • differential f x := by
  have hf2 : ContDiffAt ℝ 2 f x := (hf.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  simp only [differential, InnerProductSpace.laplacian_smul c hf2,
    fderiv_const_smul (hf.1.differentiable (by simp) x),
    smul_apply, smul_eq_mul]
  ring

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def testSubmodule (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (GaussianLp d p × GaussianLp d p) where
  carrier := testGraph d p
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero⟩, Lp.coeFn_zero ℝ p (gamma d), ?_⟩
    exact (Lp.coeFn_zero ℝ p (gamma d)).trans (Filter.Eventually.of_forall fun x ↦ by
      change (0 : ℝ) = Laplacian.laplacian (fun _ : Space d ↦ (0 : ℝ)) x -
        fderiv ℝ (fun _ : Space d ↦ (0 : ℝ)) x x
      simp)
  add_mem' := by
    rintro ⟨x₁,y₁⟩ ⟨x₂,y₂⟩ ⟨f,hf,hx₁,hy₁⟩ ⟨g,hg,hx₂,hy₂⟩
    refine ⟨f + g, ⟨hf.1.add hg.1, hf.2.add hg.2⟩, (Lp.coeFn_add x₁ x₂).trans (hx₁.add hx₂), ?_⟩
    refine (Lp.coeFn_add y₁ y₂).trans ((hy₁.add hy₂).trans ?_)
    exact Filter.Eventually.of_forall fun x ↦ (differential_add f g hf hg x).symm
  smul_mem' := by
    rintro c ⟨x,y⟩ ⟨f,hf,hx,hy⟩
    refine ⟨c • f, ⟨hf.1.const_smul c, hf.2.smul_left (f := fun _ ↦ c)⟩,
      (Lp.coeFn_smul c x).trans (hx.const_smul c), ?_⟩
    refine (Lp.coeFn_smul c y).trans ((hy.const_smul c).trans ?_)
    exact Filter.Eventually.of_forall fun x ↦ (differential_smul c f hf x).symm

private theorem dense_testSubmodule (hp : p ≠ ⊤) :
    Dense (Prod.fst '' (testSubmodule d p : Set (GaussianLp d p × GaussianLp d p))) := by
  apply (Lp.dense_hasCompactSupport_contDiff (μ := gamma d) (F := ℝ) hp).mono
  rintro x ⟨f,hx,hcs,hcd⟩
  have hf := differential_test f ⟨hcd,hcs⟩
  have hm : MemLp (differential f) p (gamma d) := hf.1.continuous.memLp_of_hasCompactSupport hf.2
  exact ⟨(x,hm.toLp _), ⟨f,⟨hcd,hcs⟩,hx,hm.coeFn_toLp⟩, rfl⟩

end Differential

section Affine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F]

private noncomputable def compactBCF {f : E → F} (hs : HasCompactSupport f)
    (hc : Continuous f) : E →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hc
    (hs.exists_bound_of_continuous hc).choose (hs.exists_bound_of_continuous hc).choose_spec

private def affineBCF (a : ℝ) (g : E →ᵇ F) (v : E) : E →ᵇ F :=
  g.compContinuous ⟨fun x ↦ a • x + v, by fun_prop⟩

private theorem norm_affineBCF (a : ℝ) (g : E →ᵇ F) (v : E) :
    ‖affineBCF a g v‖ ≤ ‖g‖ := by
  exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦
    g.norm_coe_le_norm (a • x + v)

private theorem continuous_affineBCF (a : ℝ) (g : E →ᵇ F) {C : ℝ≥0}
    (h : LipschitzWith C (g : E → F)) : Continuous (affineBCF a g) := by
  apply (show LipschitzWith C (affineBCF a g) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (BoundedContinuousFunction.dist_le (by positivity)).2
  intro z
  change dist (g (a • z + x)) (g (a • z + y)) ≤ (C : ℝ) * dist x y
  simpa only [dist_add_left] using h.dist_le_mul (a • z + x) (a • z + y)

private noncomputable def evaluateBCF (g : E →ᵇ (E →L[ℝ] ℝ)) (v : E) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ g x v) (by fun_prop)
    (‖g‖ * ‖v‖) (fun x ↦ ((g x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg v)))

private theorem norm_evaluateBCF (g : E →ᵇ (E →L[ℝ] ℝ)) (v : E) :
    ‖evaluateBCF g v‖ ≤ ‖g‖ * ‖v‖ :=
  (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦
    ((g x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg v))

private theorem continuous_evaluateBCF :
    Continuous (fun z : (E →ᵇ (E →L[ℝ] ℝ)) × E ↦ evaluateBCF z.1 z.2) := by
  have h : IsBoundedBilinearMap ℝ
      (fun z : (E →ᵇ (E →L[ℝ] ℝ)) × E ↦ evaluateBCF z.1 z.2) := by
    constructor
    · intro g h v
      ext x
      rfl
    · intro c g v
      ext x
      rfl
    · intro g v w
      ext x
      exact (g x).map_add v w
    · intro c g v
      ext x
      exact (g x).map_smul c v
    · exact ⟨1, zero_lt_one, fun g v ↦ by simpa using norm_evaluateBCF g v⟩
  exact h.continuous

end Affine

section Mehler

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem affine_isTest (f : Space d → ℝ) (hf : IsTest f) (a : ℝ)
    (ha : a ≠ 0) (v : Space d) : IsTest (fun x ↦ f (a • x + v)) := by
  refine ⟨hf.1.comp (by fun_prop), ?_⟩
  exact hf.2.comp_homeomorph ((Homeomorph.smulOfNeZero a ha).trans (Homeomorph.addRight v))

private theorem differential_affine (f : Space d → ℝ) (hf : IsTest f) (a : ℝ)
    (v x : Space d) :
    differential (fun z ↦ f (a • z + v)) x =
      (a ^ 2 * Laplacian.laplacian f (a • x + v) -
        fderiv ℝ f (a • x + v) (a • x + v)) + fderiv ℝ f (a • x + v) v := by
  let A : Space d →L[ℝ] Space d := a • ContinuousLinearMap.id ℝ (Space d)
  have hA (u : Space d) : A u = a • u := rfl
  have hcd : ContDiff ℝ ∞ (fun z ↦ f (z + v)) := hf.1.comp (by fun_prop)
  have hΔ : Laplacian.laplacian (fun z ↦ f (a • z + v)) x =
      a ^ 2 * Laplacian.laplacian f (a • x + v) := by
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change iteratedFDeriv ℝ 2 ((fun z ↦ f (z+v)) ∘ A) x ![e i,e i] =
      a ^ 2 * iteratedFDeriv ℝ 2 f (a • x + v) ![e i,e i]
    rw [A.iteratedFDeriv_comp_right hcd x (WithTop.coe_le_coe.mpr le_top), iteratedFDeriv_comp_add_right]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hA]
    let M := iteratedFDeriv ℝ 2 f (a • x + v)
    change M (fun j ↦ a • (![e i,e i] : Fin 2 → Space d) j) = a ^ 2 * M ![e i,e i]
    simpa [Finset.prod_const, smul_eq_mul] using
      M.toMultilinearMap.map_smul_univ (fun _ ↦ a) ![e i,e i]
  have hD : fderiv ℝ (fun z ↦ f (a • z + v)) x x = fderiv ℝ f (a • x + v) (a • x) := by
    change (fderiv ℝ ((fun z ↦ f (z + v)) ∘ A) x) x = _
    rw [fderiv_comp x (hcd.differentiable (by simp) _) A.differentiableAt, A.fderiv,
      fderiv_comp_add_right]
    rfl
  simp only [differential, hΔ, hD, map_add]
  ring

-- Mehler averaging is a Gaussian integral of affine pullbacks of a test function.
-- Both coordinates have an integrable bound, so their integral belongs to the closed graph.
private theorem exists_graph_image (T : ℝ≥0 → GaussianLp d p →L[ℝ] GaussianLp d p)
    (hT : IsOUSemigroup T) (z : GaussianLp d p × GaussianLp d p)
    (hz : z ∈ testSubmodule d p) (t : ℝ≥0) :
    ∃ w, (T t z.1, w) ∈ (testSubmodule d p).topologicalClosure := by
  rcases hz with ⟨f,hf,hfirst,_⟩
  let a := Real.exp (- (t : ℝ))
  let b := Real.sqrt (1 - a ^ 2)
  have ha : a ≠ 0 := Real.exp_ne_zero _
  let g : Space d → ℝ := fun x ↦ a ^ 2 * Laplacian.laplacian f x - fderiv ℝ f x x
  have hg : IsTest g :=
    ⟨((laplacian_test f hf).1.const_smul (a ^ 2)).sub (drift_test f hf).1,
      ((laplacian_test f hf).2.smul_left (f := fun _ ↦ a ^ 2)).sub (drift_test f hf).2⟩
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.1.fderiv_right (by simp)
  let F := compactBCF hf.2 hf.1.continuous
  let G := compactBCF hg.2 hg.1.continuous
  let D := compactBCF (hf.2.fderiv ℝ) hD.continuous
  obtain ⟨_, hFl⟩ := hf.1.lipschitzWith_of_hasCompactSupport hf.2 (by simp)
  obtain ⟨_, hGl⟩ := hg.1.lipschitzWith_of_hasCompactSupport hg.2 (by simp)
  obtain ⟨_, hDl⟩ := hD.lipschitzWith_of_hasCompactSupport (hf.2.fderiv ℝ) (by simp)
  let j : Space d → (Space d →ᵇ ℝ) × (Space d →ᵇ ℝ) := fun y ↦
    (affineBCF a F (b • y), affineBCF a G (b • y) + evaluateBCF (affineBCF a D (b • y)) (b • y))
  have hjc : Continuous j :=
    ((continuous_affineBCF a F hFl).comp (continuous_id.const_smul b)).prodMk
      (((continuous_affineBCF a G hGl).comp (continuous_id.const_smul b)).add
        (continuous_evaluateBCF.comp
          (((continuous_affineBCF a D hDl).comp (continuous_id.const_smul b)).prodMk
            (continuous_id.const_smul b))))
  have hji : Integrable j (gamma d) := by
    refine Integrable.mono' (g := fun y : Space d ↦ ‖F‖ + ‖G‖ + (‖D‖ * ‖b‖) * ‖y‖)
      ?_ hjc.stronglyMeasurable.aestronglyMeasurable ?_
    · exact (integrable_const _).add
        ((ProbabilityTheory.IsGaussian.integrable_id (μ := gamma d)).norm.const_mul _)
    · apply Filter.Eventually.of_forall
      intro y
      have hFy := norm_affineBCF a F (b • y)
      have hGy := norm_affineBCF a G (b • y)
      have hDy := (norm_evaluateBCF (affineBCF a D (b • y)) (b • y)).trans
        (mul_le_mul_of_nonneg_right (norm_affineBCF a D (b • y)) (norm_nonneg _))
      simp only [norm_smul, ← mul_assoc] at hDy
      change max ‖affineBCF a F (b • y)‖
        ‖affineBCF a G (b • y) + evaluateBCF (affineBCF a D (b • y)) (b • y)‖ ≤ _
      refine max_le ?_ ((norm_add_le _ _).trans ?_)
      · linarith [hFy, norm_nonneg G, mul_nonneg (mul_nonneg (norm_nonneg D) (norm_nonneg b))
          (norm_nonneg y)]
      · linarith [norm_nonneg F]
  let e : (Space d →ᵇ ℝ) →L[ℝ] GaussianLp d p :=
    BoundedContinuousFunction.toLp p (gamma d) ℝ
  let A := e.prodMap e
  let K := (testSubmodule d p).topologicalClosure
  have hjmem (y : Space d) : A (j y) ∈ testSubmodule d p := by
    let f' : Space d → ℝ := fun x ↦ f (a • x + b • y)
    refine ⟨f', affine_isTest f hf a ha (b • y),
      BoundedContinuousFunction.coeFn_toLp p (gamma d) ℝ (j y).1, ?_⟩
    refine (BoundedContinuousFunction.coeFn_toLp p (gamma d) ℝ (j y).2).trans ?_
    exact Filter.Eventually.of_forall fun x ↦ (differential_affine f hf a (b • y) x).symm
  have hjint : A (∫ y, j y ∂(gamma d)) ∈ K := by
    rw [← A.integral_comp_comm hji]
    exact K.convex.integral_mem (testSubmodule d p).isClosed_topologicalClosure
      (Filter.Eventually.of_forall fun y ↦ (testSubmodule d p).le_topologicalClosure (hjmem y))
      (A.integrable_comp hji)
  let v := ∫ y, j y ∂(gamma d)
  have hev (x : Space d) : v.1 x = mehler t f x := by
    let L := (BoundedContinuousFunction.evalCLM ℝ x).comp
      (ContinuousLinearMap.fst ℝ (Space d →ᵇ ℝ) (Space d →ᵇ ℝ))
    change L (∫ y, j y ∂(gamma d)) = _
    rw [← L.integral_comp_comm hji]
    rfl
  have hfirst' : e v.1 = T t z.1 := by
    apply Lp.ext
    exact ((BoundedContinuousFunction.coeFn_toLp p (gamma d) ℝ v.1).trans
      (Filter.Eventually.of_forall hev)).trans (hT.mehler_apply t z.1 f hf hfirst).symm
  change (e v.1, e v.2) ∈ K at hjint
  rw [hfirst'] at hjint
  exact ⟨e v.2, hjint⟩

end Mehler

end OUProof

open OUProof in
theorem OMA.solution : type_of% @OMA.S_mo_385660.main := by
  intro d p hp hp'
  let _ : Fact (1 ≤ p) := ⟨hp.le⟩
  intro T hT
  exact (closed_core hT.zero_apply hT.add_apply hT.continuous_orbit hT.norm_le
    (testSubmodule d p) hT.extends_test (dense_testSubmodule hp') (exists_graph_image T hT)).symm
