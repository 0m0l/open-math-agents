import OMAStatements.S_mo_386287
import Mathlib

namespace CurlQuotientProof

open MeasureTheory Filter Topology Metric Set
open scoped FourierTransform SchwartzMap ContDiff RealInnerProductSpace
open OMA.S_mo_386287

abbrev CSpace := EuclideanSpace ℂ (Fin 3)

noncomputable def eVec (i : Fin 3) : Space := EuclideanSpace.single i 1

lemma inner_eVec (x : Space) (i : Fin 3) : inner ℝ x (eVec i) = x i := by
  simp [eVec, EuclideanSpace.inner_single_right]

-- Basic TestFunction helpers
lemma test_contDiff (φ : Test) : ContDiff ℝ (⊤ : ℕ∞) (⇑φ) :=
  TestFunctionClass.map_contDiff φ

lemma test_hasCompactSupport (φ : Test) : HasCompactSupport (⇑φ) :=
  TestFunctionClass.map_hasCompactSupport φ

def mkTest (f : Space → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) : Test :=
  ⟨f, hf, hs, Set.subset_univ _⟩

@[simp] lemma mkTest_apply (f : Space → ℝ) (hf hs) (x : Space) : mkTest f hf hs x = f x := rfl

lemma contDiff_testPartial (i : Fin 3) (φ : Test) : ContDiff ℝ (⊤ : ℕ∞) (testPartial i φ) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (⇑φ)) :=
    (test_contDiff φ).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact hf.clm_apply contDiff_const

lemma hasCompactSupport_testPartial (i : Fin 3) (φ : Test) :
    HasCompactSupport (testPartial i φ) := by
  apply HasCompactSupport.of_support_subset_isCompact (test_hasCompactSupport φ)
  intro x hx
  contrapose! hx
  rw [Function.notMem_support]
  have hzero : fderiv ℝ (⇑φ) x = 0 := by
    by_contra hne
    exact hx (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))
  simp [testPartial, hzero]

noncomputable def testPartialTest (i : Fin 3) (φ : Test) : Test :=
  mkTest (testPartial i φ) (contDiff_testPartial i φ) (hasCompactSupport_testPartial i φ)

@[simp] lemma testPartialTest_apply (i : Fin 3) (φ : Test) (x : Space) :
    testPartialTest i φ x = testPartial i φ x := rfl

lemma testPartial_comm (i j : Fin 3) (φ : Test) (x : Space) :
    testPartial i (testPartialTest j φ) x = testPartial j (testPartialTest i φ) x := by
  have h2 : ContDiffAt ℝ (2 : ℕ∞) (⇑φ) x :=
    ((test_contDiff φ).of_le (by exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
  have hsym := h2.isSymmSndFDerivAt (by simp)
  have h1 : ∀ k : Fin 3, fderiv ℝ (fun y => fderiv ℝ (⇑φ) y (eVec k)) x =
      (ContinuousLinearMap.apply ℝ ℝ (eVec k)).comp (fderiv ℝ (fderiv ℝ (⇑φ)) x) := by
    intro k
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (⇑φ)) :=
      (test_contDiff φ).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have hd : DifferentiableAt ℝ (fderiv ℝ (⇑φ)) x :=
      (hf.differentiable (by simp)) x
    exact ((ContinuousLinearMap.apply ℝ ℝ (eVec k)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have hlhs : testPartial i (testPartialTest j φ) x =
      fderiv ℝ (fun y => fderiv ℝ (⇑φ) y (eVec j)) x (eVec i) := rfl
  have hrhs : testPartial j (testPartialTest i φ) x =
      fderiv ℝ (fun y => fderiv ℝ (⇑φ) y (eVec i)) x (eVec j) := rfl
  rw [hlhs, hrhs, h1 j, h1 i]
  simpa [ContinuousLinearMap.comp_apply] using hsym.eq (eVec i) (eVec j)

-- LocallySquareIntegrable helpers
lemma lsi_zero {F : Type*} [NormedAddCommGroup F] :
    LocallySquareIntegrable (0 : Space → F) := fun _ _ => MemLp.zero

lemma lsi_add {F : Type*} [NormedAddCommGroup F] {f g : Space → F}
    (hf : LocallySquareIntegrable f) (hg : LocallySquareIntegrable g) :
    LocallySquareIntegrable (f + g) := fun K hK => (hf K hK).add (hg K hK)

lemma lsi_sub {F : Type*} [NormedAddCommGroup F] {f g : Space → F}
    (hf : LocallySquareIntegrable f) (hg : LocallySquareIntegrable g) :
    LocallySquareIntegrable (f - g) := fun K hK => (hf K hK).sub (hg K hK)

lemma lsi_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → F}
    (c : ℝ) (hf : LocallySquareIntegrable f) :
    LocallySquareIntegrable (c • f) := fun K hK => (hf K hK).const_smul c

lemma lsi_of_memLp {F : Type*} [NormedAddCommGroup F] {f : Space → F}
    (hf : MemLp f 2 (volume : Measure Space)) : LocallySquareIntegrable f :=
  fun _ _ => hf.restrict _

lemma lsi_of_continuous {F : Type*} [NormedAddCommGroup F] {f : Space → F}
    (hf : Continuous f) : LocallySquareIntegrable f := by
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hK.measurableSet hC)

lemma lsi_locallyIntegrable {F : Type*} [NormedAddCommGroup F] {f : Space → F}
    (hf : LocallySquareIntegrable f) : LocallyIntegrable f volume := by
  intro x
  refine ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one, ?_⟩
  have hK : IsCompact (closedBall x 1) := isCompact_closedBall x 1
  have : IsFiniteMeasure (volume.restrict (closedBall x 1)) := ⟨by simp⟩
  exact (hf _ hK).integrable one_le_two

lemma lsi_coord {u : Space → Space} (hu : LocallySquareIntegrable u) (i : Fin 3) :
    LocallySquareIntegrable (fun x => (u x) i) := fun K hK =>
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).lipschitz.comp_memLp (map_zero _) (hu K hK)

lemma lsi_coord_mul_test_integrable {u : Space → Space}
    (hu : LocallySquareIntegrable u) (i : Fin 3) (φ : Test) :
    Integrable (fun x => (u x) i * φ x) volume := by
  have hu' : LocallyIntegrable (fun x => (u x) i) volume :=
    lsi_locallyIntegrable (lsi_coord hu i)
  have := hu'.integrable_smul_left_of_hasCompactSupport (test_contDiff φ).continuous
    (test_hasCompactSupport φ)
  simpa [smul_eq_mul, mul_comm] using this

-- Fundamental lemma for Lp Space 2
lemma lp_eq_zero_of_test_integral_eq_zero (g : Lp Space 2 (volume : Measure Space))
    (hg : ∀ (φ : Test) (i : Fin 3), ∫ x, (g x) i * φ x = 0) : g = 0 := by
  have hcomp : ∀ i : Fin 3, ∀ᵐ x ∂(volume : Measure Space), (g x) i = 0 := by
    intro i
    have hli : LocallyIntegrable (fun x => (g x) i) volume :=
      lsi_locallyIntegrable (lsi_coord (lsi_of_memLp (Lp.memLp g)) i)
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hli
    intro ψ hψ hsupp
    have := hg (mkTest ψ hψ hsupp) i
    simpa [smul_eq_mul, mul_comm] using this
  have hae : ∀ᵐ x ∂(volume : Measure Space), g x = 0 := by
    rw [← ae_all_iff] at hcomp
    filter_upwards [hcomp] with x hx
    ext i
    exact hx i
  apply Lp.ext
  filter_upwards [hae, Lp.coeFn_zero Space 2 volume] with x hx _
  simp [hx]

-- L2 norm formula
lemma lp_norm_eq_sqrt_integral (g : Lp Space 2 (volume : Measure Space)) :
    ‖g‖ = Real.sqrt (∫ x, ‖g x‖ ^ 2) := by
  have h1 : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1; ext x
    exact real_inner_self_eq_norm_sq (g x)
  rw [← h1, Real.sqrt_sq (norm_nonneg g)]

-- Well-definedness of curl on gradient cosets
lemma hasWeakCurl_zero_of_isLocalSobolevGradient {p : Space → ℝ} {w : Space → Space}
    (h : IsLocalSobolevGradient p w) : HasWeakCurl w 0 := by
  intro φ i
  have h0 : ∫ x, ((0 : Lp Space 2 (volume : Measure Space)) x) i * φ x = 0 := by
    have : (fun x => ((0 : Lp Space 2 (volume : Measure Space)) x) i * φ x) =ᵐ[volume]
        fun _ => (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero Space 2 volume] with x hx
      simp [hx]
    rw [integral_congr_ae this, integral_zero]
  rw [h0]
  have h1 := h.2.2 (testPartialTest (i + 2) φ) (i + 1)
  have h2 := h.2.2 (testPartialTest (i + 1) φ) (i + 2)
  have hint1 := lsi_coord_mul_test_integrable h.2.1 (i + 1) (testPartialTest (i + 2) φ)
  have hint2 := lsi_coord_mul_test_integrable h.2.1 (i + 2) (testPartialTest (i + 1) φ)
  change 0 = ∫ x, ((w x) (i + 1) * (testPartialTest (i + 2) φ) x -
      (w x) (i + 2) * (testPartialTest (i + 1) φ) x)
  rw [integral_sub hint1 hint2, h1, h2]
  have heq : (fun x => p x * testPartial (i + 1) (testPartialTest (i + 2) φ) x) =
      (fun x => p x * testPartial (i + 2) (testPartialTest (i + 1) φ) x) := by
    ext x
    rw [testPartial_comm]
  rw [heq]
  ring

lemma hasWeakCurl_sub {u v : Space → Space} {gu gv : Lp Space 2 (volume : Measure Space)}
    (hu : LocallySquareIntegrable u) (hv : LocallySquareIntegrable v)
    (hcu : HasWeakCurl u gu) (hcv : HasWeakCurl v gv) :
    HasWeakCurl (u - v) (gu - gv) := by
  intro φ i
  have hsub_ae : (fun x => ((gu - gv : Lp Space 2 (volume : Measure Space)) x) i * φ x) =ᵐ[volume]
      (fun x => (gu x) i * φ x - (gv x) i * φ x) := by
    filter_upwards [Lp.coeFn_sub gu gv] with x hx
    rw [hx]
    simp [Pi.sub_apply, sub_mul]
  rw [integral_congr_ae hsub_ae]
  have hgi : Integrable (fun x => (gu x) i * φ x) volume :=
    lsi_coord_mul_test_integrable (lsi_of_memLp (Lp.memLp gu)) i φ
  have hgj : Integrable (fun x => (gv x) i * φ x) volume :=
    lsi_coord_mul_test_integrable (lsi_of_memLp (Lp.memLp gv)) i φ
  rw [integral_sub hgi hgj, hcu φ i, hcv φ i]
  have hu1 : Integrable (fun x => (u x) (i + 1) * testPartial (i + 2) φ x) volume :=
    lsi_coord_mul_test_integrable hu (i + 1) (testPartialTest (i + 2) φ)
  have hu2 : Integrable (fun x => (u x) (i + 2) * testPartial (i + 1) φ x) volume :=
    lsi_coord_mul_test_integrable hu (i + 2) (testPartialTest (i + 1) φ)
  have hv1 : Integrable (fun x => (v x) (i + 1) * testPartial (i + 2) φ x) volume :=
    lsi_coord_mul_test_integrable hv (i + 1) (testPartialTest (i + 2) φ)
  have hv2 : Integrable (fun x => (v x) (i + 2) * testPartial (i + 1) φ x) volume :=
    lsi_coord_mul_test_integrable hv (i + 2) (testPartialTest (i + 1) φ)
  have hu12 : Integrable (fun x => (u x) (i + 1) * testPartial (i + 2) φ x -
      (u x) (i + 2) * testPartial (i + 1) φ x) volume := hu1.sub hu2
  have hv12 : Integrable (fun x => (v x) (i + 1) * testPartial (i + 2) φ x -
      (v x) (i + 2) * testPartial (i + 1) φ x) volume := hv1.sub hv2
  rw [← integral_sub hu12 hv12]
  congr 1; ext x
  simp [Pi.sub_apply]
  ring

lemma hasWeakCurl_add {u v : Space → Space} {gu gv : Lp Space 2 (volume : Measure Space)}
    (hu : LocallySquareIntegrable u) (hv : LocallySquareIntegrable v)
    (hcu : HasWeakCurl u gu) (hcv : HasWeakCurl v gv) :
    HasWeakCurl (u + v) (gu + gv) := by
  intro φ i
  have hadd_ae : (fun x => ((gu + gv : Lp Space 2 (volume : Measure Space)) x) i * φ x) =ᵐ[volume]
      (fun x => (gu x) i * φ x + (gv x) i * φ x) := by
    filter_upwards [Lp.coeFn_add gu gv] with x hx
    rw [hx]
    simp [Pi.add_apply, add_mul]
  rw [integral_congr_ae hadd_ae]
  have hgi : Integrable (fun x => (gu x) i * φ x) volume :=
    lsi_coord_mul_test_integrable (lsi_of_memLp (Lp.memLp gu)) i φ
  have hgj : Integrable (fun x => (gv x) i * φ x) volume :=
    lsi_coord_mul_test_integrable (lsi_of_memLp (Lp.memLp gv)) i φ
  rw [integral_add hgi hgj, hcu φ i, hcv φ i]
  have hu1 : Integrable (fun x => (u x) (i + 1) * testPartial (i + 2) φ x) volume :=
    lsi_coord_mul_test_integrable hu (i + 1) (testPartialTest (i + 2) φ)
  have hu2 : Integrable (fun x => (u x) (i + 2) * testPartial (i + 1) φ x) volume :=
    lsi_coord_mul_test_integrable hu (i + 2) (testPartialTest (i + 1) φ)
  have hv1 : Integrable (fun x => (v x) (i + 1) * testPartial (i + 2) φ x) volume :=
    lsi_coord_mul_test_integrable hv (i + 1) (testPartialTest (i + 2) φ)
  have hv2 : Integrable (fun x => (v x) (i + 2) * testPartial (i + 1) φ x) volume :=
    lsi_coord_mul_test_integrable hv (i + 2) (testPartialTest (i + 1) φ)
  have hu12 : Integrable (fun x => (u x) (i + 1) * testPartial (i + 2) φ x -
      (u x) (i + 2) * testPartial (i + 1) φ x) volume := hu1.sub hu2
  have hv12 : Integrable (fun x => (v x) (i + 1) * testPartial (i + 2) φ x -
      (v x) (i + 2) * testPartial (i + 1) φ x) volume := hv1.sub hv2
  rw [← integral_add hu12 hv12]
  congr 1; ext x
  simp [Pi.add_apply]
  ring

lemma hasWeakCurl_smul {u : Space → Space} {gu : Lp Space 2 (volume : Measure Space)}
    (c : ℝ) (hcu : HasWeakCurl u gu) :
    HasWeakCurl (c • u) (c • gu) := by
  intro φ i
  have hsmul_ae : (fun x => ((c • gu : Lp Space 2 (volume : Measure Space)) x) i * φ x) =ᵐ[volume]
      (fun x => c * ((gu x) i * φ x)) := by
    filter_upwards [Lp.coeFn_smul c gu] with x hx
    rw [hx]
    simp [Pi.smul_apply, mul_assoc]
  rw [integral_congr_ae hsmul_ae, integral_const_mul, hcu φ i, ← integral_const_mul]
  congr 1; ext x
  simp [Pi.smul_apply]
  ring

lemma curl_eq_of_mem_gradientCoset {u v : CurlField} (h : v.field ∈ gradientCoset u.field) :
    u.curl = v.curl := by
  rcases h with ⟨p, hp⟩
  have h0 : HasWeakCurl (v.field - u.field) 0 := hasWeakCurl_zero_of_isLocalSobolevGradient hp
  have hsub : HasWeakCurl (v.field - u.field) (v.curl - u.curl) :=
    hasWeakCurl_sub v.localField u.localField v.weakCurl u.weakCurl
  have hdiff : v.curl - u.curl = 0 := by
    apply lp_eq_zero_of_test_integral_eq_zero
    intro φ i
    rw [hsub φ i, ← h0 φ i]
    have : (fun x => ((0 : Lp Space 2 (volume : Measure Space)) x) i * φ x) =ᵐ[volume]
        fun _ => (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero Space 2 volume] with x hx
      simp [hx]
    rw [integral_congr_ae this, integral_zero]
  exact (sub_eq_zero.mp hdiff).symm

-- Divergence-free closed submodule
def DivFree : Submodule ℝ (Lp Space 2 (volume : Measure Space)) where
  carrier := {g | ∀ φ : Test, ∫ x, ∑ i : Fin 3, (g x) i * testPartial i φ x = 0}
  zero_mem' φ := by
    have : (fun x => ∑ i : Fin 3, ((0 : Lp Space 2 (volume : Measure Space)) x) i *
        testPartial i φ x) =ᵐ[volume] fun _ => (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero Space 2 volume] with x hx
      simp [hx]
    rw [integral_congr_ae this, integral_zero]
  add_mem' {g₁ g₂} hg₁ hg₂ φ := by
    have hae : (fun x => ∑ i : Fin 3, ((g₁ + g₂ : Lp Space 2 (volume : Measure Space)) x) i *
        testPartial i φ x) =ᵐ[volume]
        (fun x => (∑ i : Fin 3, (g₁ x) i * testPartial i φ x) +
          (∑ i : Fin 3, (g₂ x) i * testPartial i φ x)) := by
      filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
      rw [hx]
      simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [integral_congr_ae hae, integral_add]
    · rw [hg₁ φ, hg₂ φ, add_zero]
    · exact integrable_finsetSum _ fun i _ =>
        lsi_coord_mul_test_integrable (lsi_of_memLp (Lp.memLp g₁)) i (testPartialTest i φ)
    · exact integrable_finsetSum _ fun i _ =>
        lsi_coord_mul_test_integrable (lsi_of_memLp (Lp.memLp g₂)) i (testPartialTest i φ)
  smul_mem' c {g} hg φ := by
    have hae : (fun x => ∑ i : Fin 3, ((c • g : Lp Space 2 (volume : Measure Space)) x) i *
        testPartial i φ x) =ᵐ[volume]
        (fun x => c * ∑ i : Fin 3, (g x) i * testPartial i φ x) := by
      filter_upwards [Lp.coeFn_smul c g] with x hx
      rw [hx]
      simp [Pi.smul_apply, Finset.mul_sum, mul_assoc]
    rw [integral_congr_ae hae, integral_const_mul, hg φ, mul_zero]

lemma isClosed_divFree : IsClosed (DivFree : Set (Lp Space 2 (volume : Measure Space))) := by
  have heq : (DivFree : Set (Lp Space 2 (volume : Measure Space))) =
      ⋂ φ : Test, {g | ∫ x, ∑ i : Fin 3, (g x) i * testPartial i φ x = 0} := by
    ext g; simp [DivFree]
  rw [heq]
  refine isClosed_iInter fun φ => ?_
  let gradφ : Space → Space := fun x => WithLp.toLp 2 (fun i => testPartial i φ x)
  have hgrad_cont : Continuous gradφ := by
    have hcont : Continuous (fun x => fun i : Fin 3 => testPartial i φ x) :=
      continuous_pi fun i => (contDiff_testPartial i φ).continuous
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hcont
  have hgrad_supp : HasCompactSupport gradφ := by
    have hsub : Function.support gradφ ⊆ tsupport (⇑φ) := by
      intro x hx
      contrapose! hx
      rw [Function.notMem_support]
      ext i
      have hzero : fderiv ℝ (⇑φ) x = 0 := by
        by_contra hne
        exact hx (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))
      simp [gradφ, testPartial, hzero]
    exact HasCompactSupport.of_support_subset_isCompact (test_hasCompactSupport φ) hsub
  have hmem : MemLp gradφ 2 (volume : Measure Space) :=
    hgrad_cont.memLp_of_hasCompactSupport hgrad_supp
  let gradLp : Lp Space 2 (volume : Measure Space) := hmem.toLp gradφ
  have hfun : ∀ g : Lp Space 2 (volume : Measure Space),
      (∫ x, ∑ i : Fin 3, (g x) i * testPartial i φ x) = inner ℝ gradLp g := by
    intro g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, gradφ]
  simp_rw [hfun]
  exact isClosed_eq ((innerSL ℝ gradLp).continuous) continuous_const

lemma curl_mem_divFree (u : CurlField) : u.curl ∈ DivFree := by
  intro φ
  have hint : ∀ i : Fin 3, Integrable (fun x => (u.curl x) i * testPartial i φ x) volume :=
    fun i => lsi_coord_mul_test_integrable (lsi_of_memLp (Lp.memLp u.curl)) i (testPartialTest i φ)
  rw [integral_finsetSum _ (fun i _ => hint i)]
  have hterm : ∀ i : Fin 3, ∫ x, (u.curl x) i * testPartial i φ x =
      ∫ x, ((u.field x) (i + 1) * testPartial (i + 2) (testPartialTest i φ) x -
            (u.field x) (i + 2) * testPartial (i + 1) (testPartialTest i φ) x) :=
    fun i => u.weakCurl (testPartialTest i φ) i
  simp_rw [hterm]
  have hint2 : ∀ i : Fin 3, Integrable (fun x =>
      (u.field x) (i + 1) * testPartial (i + 2) (testPartialTest i φ) x -
      (u.field x) (i + 2) * testPartial (i + 1) (testPartialTest i φ) x) volume := fun i =>
    (lsi_coord_mul_test_integrable u.localField (i + 1) (testPartialTest (i + 2) (testPartialTest i φ))).sub
    (lsi_coord_mul_test_integrable u.localField (i + 2) (testPartialTest (i + 1) (testPartialTest i φ)))
  rw [← integral_finsetSum _ (fun i _ => hint2 i)]
  have hzero : ∀ x : Space, ∑ i : Fin 3,
      ((u.field x) (i + 1) * testPartial (i + 2) (testPartialTest i φ) x -
       (u.field x) (i + 2) * testPartial (i + 1) (testPartialTest i φ) x) = 0 := by
    intro x
    rw [Fin.sum_univ_three]
    have h01 := testPartial_comm 0 1 φ x
    have h02 := testPartial_comm 0 2 φ x
    have h12 := testPartial_comm 1 2 φ x
    change ((u.field x) 1 * testPartial 2 (testPartialTest 0 φ) x -
            (u.field x) 2 * testPartial 1 (testPartialTest 0 φ) x) +
           ((u.field x) 2 * testPartial 0 (testPartialTest 1 φ) x -
            (u.field x) 0 * testPartial 2 (testPartialTest 1 φ) x) +
           ((u.field x) 0 * testPartial 1 (testPartialTest 2 φ) x -
            (u.field x) 1 * testPartial 0 (testPartialTest 2 φ) x) = 0
    rw [h01, h02, h12]
    ring
  simp [hzero]

-- Section 2: Fourier surjectivity onto DivFree

noncomputable def toCSpaceCLM : Space →L[ℝ] CSpace :=
  ((EuclideanSpace.equiv (Fin 3) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    (ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj i))

noncomputable def ofCSpaceReCLM : CSpace →L[ℝ] Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.reCLM.comp
      ((EuclideanSpace.proj i : CSpace →L[ℂ] ℂ).restrictScalars ℝ))

@[simp] lemma toCSpaceCLM_apply (v : Space) (i : Fin 3) : (toCSpaceCLM v) i = (v i : ℂ) := rfl
@[simp] lemma ofCSpaceReCLM_apply (v : CSpace) (i : Fin 3) : (ofCSpaceReCLM v) i = (v i).re := rfl

noncomputable def crossC (ξ : Space) (v : CSpace) : CSpace :=
  WithLp.toLp 2 (fun i => (ξ (i + 1) : ℂ) * v (i + 2) - (ξ (i + 2) : ℂ) * v (i + 1))

lemma crossC_apply (ξ : Space) (v : CSpace) (i : Fin 3) :
    (crossC ξ v) i = (ξ (i + 1) : ℂ) * v (i + 2) - (ξ (i + 2) : ℂ) * v (i + 1) := rfl

lemma norm_crossC_le (ξ : Space) (v : CSpace) : ‖crossC ξ v‖ ≤ 6 * ‖ξ‖ * ‖v‖ := by
  have hcoord : ∀ i : Fin 3, ‖(crossC ξ v) i‖ ≤ 2 * ‖ξ‖ * ‖v‖ := by
    intro i
    rw [crossC_apply]
    calc ‖(ξ (i + 1) : ℂ) * v (i + 2) - (ξ (i + 2) : ℂ) * v (i + 1)‖
        ≤ ‖(ξ (i + 1) : ℂ) * v (i + 2)‖ + ‖(ξ (i + 2) : ℂ) * v (i + 1)‖ := norm_sub_le _ _
      _ = ‖ξ (i + 1)‖ * ‖v (i + 2)‖ + ‖ξ (i + 2)‖ * ‖v (i + 1)‖ := by simp
      _ ≤ ‖ξ‖ * ‖v‖ + ‖ξ‖ * ‖v‖ := by
          gcongr <;> exact PiLp.norm_apply_le _ _
      _ = 2 * ‖ξ‖ * ‖v‖ := by ring
  have hsq : ‖crossC ξ v‖ ^ 2 ≤ (6 * ‖ξ‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    nlinarith [norm_nonneg ((crossC ξ v) 0), norm_nonneg ((crossC ξ v) 1),
      norm_nonneg ((crossC ξ v) 2), norm_nonneg ξ, norm_nonneg v]
  exact le_of_sq_le_sq hsq (by positivity)

lemma crossC_crossC (ξ : Space) (v : CSpace) (i : Fin 3) :
    (crossC ξ (crossC ξ v)) i =
      (∑ j : Fin 3, (ξ j : ℂ) * v j) * (ξ i : ℂ) - ((‖ξ‖ ^ 2 : ℝ) : ℂ) * v i := by
  have hnorm : (‖ξ‖ ^ 2 : ℝ) = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs]
  rw [hnorm, Fin.sum_univ_three]
  fin_cases i <;> simp [crossC_apply] <;> ring

lemma ae_coord_ne_zero : ∀ᵐ ξ ∂(volume : Measure Space), ∀ i : Fin 3, ξ i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have hne : LinearMap.ker (EuclideanSpace.proj i : Space →L[ℝ] ℝ).toLinearMap ≠ ⊤ := by
    intro htop
    have hmem : eVec i ∈ LinearMap.ker (EuclideanSpace.proj i : Space →L[ℝ] ℝ).toLinearMap := by
      rw [htop]; trivial
    have : (eVec i) i = 0 := hmem
    simp [eVec] at this
  have hmeas : volume (LinearMap.ker (EuclideanSpace.proj i : Space →L[ℝ] ℝ).toLinearMap : Set Space) = 0 :=
    Measure.addHaar_submodule volume _ hne
  rw [ae_iff]
  convert hmeas using 1
  congr 1; ext ξ; simp

lemma integrableOn_inv_norm_sq_ball :
    IntegrableOn (fun ξ : Space => ‖ξ‖⁻¹ ^ 2) (ball 0 1) (volume : Measure Space) := by
  let Q : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hball_sub : ball (0 : Space) 1 ⊆ WithLp.ofLp ⁻¹' Q := by
    intro ξ hξ i _
    have hle : |ξ i| ≤ 1 := by
      have h1 : ‖ξ i‖ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ i
      have h2 : ‖ξ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hξ
      exact (h1.trans h2.le)
    exact abs_le.mp hle
  have h1d : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Icc (-1) 1) volume := by
    have hpos : IntervalIntegrable (fun t : ℝ => t ^ (-(2 : ℝ) / 3)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h01 : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Icc 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine hpos.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [abs_of_nonneg ht.1.le]
    have hm10 : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Icc (-1) 0) volume := by
      have hcomp := h01.comp_neg
      have himg : -(Icc (0 : ℝ) 1) = Icc (-1) 0 := by ext t; simp [neg_le]
      rw [himg] at hcomp
      simpa [abs_neg] using hcomp
    have hunion : Icc (-1 : ℝ) 1 = Icc (-1) 0 ∪ Icc 0 1 := by
      ext t; constructor
      · rintro ⟨h1, h2⟩; rcases le_total t 0 with ht | ht
        · exact Or.inl ⟨h1, ht⟩
        · exact Or.inr ⟨ht, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    rw [hunion]
    exact hm10.union h01
  have hprod : IntegrableOn (fun x : Fin 3 → ℝ => ∏ i : Fin 3, |x i| ^ (-(2 : ℝ) / 3)) Q volume := by
    have hpi : Integrable (fun x : Fin 3 → ℝ => ∏ i : Fin 3,
        (Icc (-1 : ℝ) 1).indicator (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (x i))
        (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) :=
      MeasureTheory.Integrable.fintype_prod
        (f := fun (_ : Fin 3) (t : ℝ) => (Icc (-1 : ℝ) 1).indicator (fun s : ℝ => |s| ^ (-(2 : ℝ) / 3)) t)
        fun _ => (integrable_indicator_iff measurableSet_Icc).mpr h1d
    have hvol : (volume : Measure (Fin 3 → ℝ)) = Measure.pi fun _ : Fin 3 => (volume : Measure ℝ) := rfl
    rw [hvol]
    refine (hpi.integrableOn (s := Q)).congr_fun ?_ (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    intro x hx
    refine Finset.prod_congr rfl fun i _ => ?_
    exact indicator_of_mem (hx i (mem_univ i)) _
  have hmp : MeasurePreserving (WithLp.ofLp : Space → Fin 3 → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hemb : MeasurableEmbedding (WithLp.ofLp : Space → Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  have hQ : IntegrableOn (fun ξ : Space => ∏ i : Fin 3, |ξ i| ^ (-(2 : ℝ) / 3))
      (WithLp.ofLp ⁻¹' Q) volume :=
    (hmp.integrableOn_comp_preimage hemb).mpr hprod
  have hdom : IntegrableOn (fun ξ : Space => ∏ i : Fin 3, |ξ i| ^ (-(2 : ℝ) / 3)) (ball 0 1) volume :=
    hQ.mono_set hball_sub
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_of_ae ae_coord_ne_zero] with ξ h0
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hpos : ∀ i : Fin 3, 0 < |ξ i| := fun i => abs_pos.mpr (h0 i)
  have h3 : (∏ i : Fin 3, |ξ i| ^ ((2 : ℝ) / 3)) ≤ ‖ξ‖ ^ 2 := by
    have hsq : ‖ξ‖ ^ 2 = |ξ 0| ^ 2 + |ξ 1| ^ 2 + |ξ 2| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs]
    rw [hsq, Fin.prod_univ_three]
    set a := |ξ 0| ^ ((2 : ℝ) / 3)
    set b := |ξ 1| ^ ((2 : ℝ) / 3)
    set c := |ξ 2| ^ ((2 : ℝ) / 3)
    have ha : 0 ≤ a := Real.rpow_nonneg (abs_nonneg _) _
    have hb : 0 ≤ b := Real.rpow_nonneg (abs_nonneg _) _
    have hc : 0 ≤ c := Real.rpow_nonneg (abs_nonneg _) _
    have ha3 : a ^ 3 = |ξ 0| ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    have hb3 : b ^ 3 = |ξ 1| ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    have hc3 : c ^ 3 = |ξ 2| ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    rw [← ha3, ← hb3, ← hc3]
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
      mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
      mul_nonneg hc (sq_nonneg (a - b))]
  have hprod_pos : 0 < ∏ i : Fin 3, |ξ i| ^ ((2 : ℝ) / 3) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hpos i) _
  have hinv : (‖ξ‖ ^ 2)⁻¹ ≤ (∏ i : Fin 3, |ξ i| ^ ((2 : ℝ) / 3))⁻¹ :=
    inv_anti₀ hprod_pos h3
  calc ‖ξ‖⁻¹ ^ 2 = (‖ξ‖ ^ 2)⁻¹ := by rw [inv_pow]
    _ ≤ (∏ i : Fin 3, |ξ i| ^ ((2 : ℝ) / 3))⁻¹ := hinv
    _ = ∏ i : Fin 3, |ξ i| ^ (-(2 : ℝ) / 3) := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [neg_div, Real.rpow_neg (abs_nonneg _)]

-- Lemma D0: DivFree extends from Test to SchwartzMap Space ℂ
lemma divFree_schwartz {g : Lp Space 2 (volume : Measure Space)} (hg : g ∈ DivFree)
    (ψ : 𝓢(Space, ℂ)) :
    ∫ x, ∑ i : Fin 3, ((g x) i : ℂ) * (LineDeriv.lineDerivOp (eVec i) ψ x) = 0 := by
  let b : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) b := b.contDiff
  have hdb_cont : Continuous (fun x : Space => fderiv ℝ b x) :=
    (hb_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
  have hdb_supp : HasCompactSupport (fun x : Space => fderiv ℝ b x) :=
    b.hasCompactSupport.fderiv ℝ
  obtain ⟨M, hM⟩ := hdb_cont.bounded_above_of_compact_support hdb_supp
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hR_pos : ∀ n, 0 < R n := fun n => by positivity
  let χ : ℕ → Space → ℝ := fun n x => b ((R n)⁻¹ • x)
  have hχ_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n) := fun n =>
    hb_cd.comp (contDiff_id.const_smul (R n)⁻¹)
  have hχ_supp : ∀ n, HasCompactSupport (χ n) := by
    intro n
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) (2 * R n))
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra hlt
    push_neg at hlt
    have hnorm : 2 ≤ dist ((R n)⁻¹ • x) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le)]
      have h1 : 2 * R n < ‖x‖ := hlt
      exact (le_inv_mul_iff₀ (hR_pos n)).mpr (by linarith)
    have h0 : b ((R n)⁻¹ • x) = 0 := b.zero_of_le_dist hnorm
    exact hx h0
  have hzero : ∀ n : ℕ,
      ∫ x, ∑ i : Fin 3, ((g x) i : ℂ) *
        (fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x (eVec i)) = 0 := by
    intro n
    let φre : Test := mkTest (fun x => χ n x * (ψ x).re)
      ((hχ_cd n).mul (Complex.reCLM.contDiff.comp (ψ.smooth ⊤)))
      ((hχ_supp n).mul_right)
    let φim : Test := mkTest (fun x => χ n x * (ψ x).im)
      ((hχ_cd n).mul (Complex.imCLM.contDiff.comp (ψ.smooth ⊤)))
      ((hχ_supp n).mul_right)
    have hre := hg φre
    have him := hg φim
    have hpt : ∀ x (i : Fin 3),
        fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x (eVec i) =
          (testPartial i φre x : ℂ) + Complex.I * (testPartial i φim x : ℂ) := by
      intro x i
      have hd : DifferentiableAt ℝ (fun y => (χ n y : ℂ) * ψ y) x :=
        ((Complex.ofRealCLM.contDiff.comp (hχ_cd n)).mul (ψ.smooth ⊤)).differentiable (by simp) x
      have hre_d : fderiv ℝ (⇑φre) x = Complex.reCLM.comp (fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x) := by
        have hcomp : (⇑φre : Space → ℝ) = fun y => Complex.reCLM ((χ n y : ℂ) * ψ y) := by
          ext y; simp [φre]
        rw [hcomp]
        exact (Complex.reCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      have him_d : fderiv ℝ (⇑φim) x = Complex.imCLM.comp (fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x) := by
        have hcomp : (⇑φim : Space → ℝ) = fun y => Complex.imCLM ((χ n y : ℂ) * ψ y) := by
          ext y; simp [φim]
        rw [hcomp]
        exact (Complex.imCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      apply Complex.ext
      · simp [testPartial, hre_d, him_d, eVec]
      · simp [testPartial, hre_d, him_d, eVec]
    simp_rw [hpt]
    have hsplit : (fun x => ∑ i : Fin 3, ((g x) i : ℂ) *
          ((testPartial i φre x : ℂ) + Complex.I * (testPartial i φim x : ℂ))) =
        (fun x => ((∑ i : Fin 3, (g x) i * testPartial i φre x : ℝ) : ℂ) +
          Complex.I * ((∑ i : Fin 3, (g x) i * testPartial i φim x : ℝ) : ℂ)) := by
      ext x
      simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    have hre_int : Integrable (fun x => ∑ i : Fin 3, (g x) i * testPartial i φre x) volume :=
      integrable_finsetSum _ fun i _ =>
        lsi_coord_mul_test_integrable (lsi_of_memLp (Lp.memLp g)) i (testPartialTest i φre)
    have him_int : Integrable (fun x => ∑ i : Fin 3, (g x) i * testPartial i φim x) volume :=
      integrable_finsetSum _ fun i _ =>
        lsi_coord_mul_test_integrable (lsi_of_memLp (Lp.memLp g)) i (testPartialTest i φim)
    have hreC : Integrable (fun x => ((∑ i : Fin 3, (g x) i * testPartial i φre x : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hre_int
    have himC : Integrable (fun x => Complex.I * ((∑ i : Fin 3, (g x) i * testPartial i φim x : ℝ) : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I
    rw [hsplit, integral_add hreC himC]
    rw [integral_const_mul,
      show (∫ x, ((∑ i : Fin 3, (g x) i * testPartial i φre x : ℝ) : ℂ)) =
        Complex.ofRealCLM (∫ x, ∑ i : Fin 3, (g x) i * testPartial i φre x) from
        Complex.ofRealCLM.integral_comp_comm hre_int,
      show (∫ x, ((∑ i : Fin 3, (g x) i * testPartial i φim x : ℝ) : ℂ)) =
        Complex.ofRealCLM (∫ x, ∑ i : Fin 3, (g x) i * testPartial i φim x) from
        Complex.ofRealCLM.integral_comp_comm him_int,
      hre, him]
    simp
  have hderiv : ∀ n x (i : Fin 3),
      fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x (eVec i) =
        (χ n x : ℂ) * (LineDeriv.lineDerivOp (eVec i) ψ x) +
        (((R n)⁻¹ * fderiv ℝ b ((R n)⁻¹ • x) (eVec i) : ℝ) : ℂ) * ψ x := by
    intro n x i
    have hχd : HasFDerivAt (fun y => (χ n y : ℂ))
        ((R n)⁻¹ • (Complex.ofRealCLM.comp (fderiv ℝ b ((R n)⁻¹ • x)))) x := by
      have hb : HasFDerivAt (⇑b) (fderiv ℝ (⇑b) ((R n)⁻¹ • x)) ((R n)⁻¹ • x) :=
        (hb_cd.differentiable (by simp) _).hasFDerivAt
      have hsc : HasFDerivAt (fun y : Space => (R n)⁻¹ • y)
          ((R n)⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
        (hasFDerivAt_id x).const_smul (R n)⁻¹
      have h1 : HasFDerivAt (fun y : Space => (χ n y : ℂ))
          (Complex.ofRealCLM.comp ((fderiv ℝ (⇑b) ((R n)⁻¹ • x)).comp
            ((R n)⁻¹ • ContinuousLinearMap.id ℝ Space))) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x (hb.comp x hsc)
      have hL : Complex.ofRealCLM.comp ((fderiv ℝ (⇑b) ((R n)⁻¹ • x)).comp
            ((R n)⁻¹ • ContinuousLinearMap.id ℝ Space)) =
          (R n)⁻¹ • (Complex.ofRealCLM.comp (fderiv ℝ (⇑b) ((R n)⁻¹ • x))) := by
        ext v; simp
      rwa [hL] at h1
    have hψd : HasFDerivAt (⇑ψ) (fderiv ℝ (⇑ψ) x) x :=
      ((ψ.smooth ⊤).differentiable (by simp) x).hasFDerivAt
    have hmul : HasFDerivAt (fun y => (χ n y : ℂ) * ψ y)
        ((χ n x : ℂ) • fderiv ℝ (⇑ψ) x +
          ψ x • ((R n)⁻¹ • (Complex.ofRealCLM.comp (fderiv ℝ (⇑b) ((R n)⁻¹ • x))))) x :=
      hχd.mul hψd
    rw [hmul.fderiv]
    simp [LineDeriv.lineDerivOp, SchwartzMap.lineDerivOp_apply_eq_fderiv, add_comm, mul_comm,
      Complex.real_smul]
  let bound : Space → ℝ := fun x =>
    ∑ i : Fin 3, ‖g x‖ * (‖LineDeriv.lineDerivOp (eVec i) ψ x‖ + M * ‖ψ x‖)
  have hbound_int : Integrable bound volume := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hg2 : MemLp (fun x => ‖g x‖) 2 volume := (Lp.memLp g).norm
    have hψ2 : MemLp (fun x => ‖LineDeriv.lineDerivOp (eVec i) ψ x‖ + M * ‖ψ x‖) 2 volume :=
      ((LineDeriv.lineDerivOp (eVec i) ψ).memLp 2 volume).norm.add
        ((ψ.memLp 2 volume).norm.const_mul M)
    exact hg2.integrable_mul hψ2
  have hlim : Tendsto (fun n => ∫ x, ∑ i : Fin 3, ((g x) i : ℂ) *
        (fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x (eVec i))) atTop
      (𝓝 (∫ x, ∑ i : Fin 3, ((g x) i : ℂ) * (LineDeriv.lineDerivOp (eVec i) ψ x))) := by
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n
      have hterm : ∀ i : Fin 3, AEStronglyMeasurable
          (fun x => ((g x) i : ℂ) * (fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x (eVec i))) volume := by
        intro i
        have hg_m : AEStronglyMeasurable (fun x => ((g x) i : ℂ)) volume :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable g))
        have hd_m : Continuous (fun x => fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x (eVec i)) := by
          have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y => (χ n y : ℂ) * ψ y) :=
            (Complex.ofRealCLM.contDiff.comp (hχ_cd n)).mul (ψ.smooth ⊤)
          exact ((hcd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
        exact hg_m.mul hd_m.aestronglyMeasurable
      have hsum : (fun x => ∑ i : Fin 3, ((g x) i : ℂ) * (fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x (eVec i))) =
          fun x => (((g x) 0 : ℂ) * (fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x (eVec 0)) +
            ((g x) 1 : ℂ) * (fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x (eVec 1))) +
            ((g x) 2 : ℂ) * (fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x (eVec 2)) := by
        ext x; rw [Fin.sum_univ_three]
      rw [hsum]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    · intro n
      filter_upwards with x
      calc ‖∑ i : Fin 3, ((g x) i : ℂ) * (fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x (eVec i))‖
          ≤ ∑ i : Fin 3, ‖((g x) i : ℂ) * (fderiv ℝ (fun y => (χ n y : ℂ) * ψ y) x (eVec i))‖ :=
            norm_sum_le _ _
        _ ≤ bound x := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, Complex.norm_real, hderiv n x i]
            have hgi : ‖(g x) i‖ ≤ ‖g x‖ := PiLp.norm_apply_le (g x) i
            have hχ_le : |χ n x| ≤ 1 := by
              rw [abs_of_nonneg b.nonneg]; exact b.le_one
            have hR_le : (R n)⁻¹ ≤ 1 := by
              rw [inv_le_one₀ (hR_pos n)]; dsimp [R]; linarith
            have he_norm : ‖eVec i‖ = 1 := by simp [eVec]
            have hterm : ‖(χ n x : ℂ) * LineDeriv.lineDerivOp (eVec i) ψ x +
                (((R n)⁻¹ * fderiv ℝ b ((R n)⁻¹ • x) (eVec i) : ℝ) : ℂ) * ψ x‖ ≤
                ‖LineDeriv.lineDerivOp (eVec i) ψ x‖ + M * ‖ψ x‖ := by
              calc _ ≤ ‖(χ n x : ℂ) * LineDeriv.lineDerivOp (eVec i) ψ x‖ +
                    ‖(((R n)⁻¹ * fderiv ℝ b ((R n)⁻¹ • x) (eVec i) : ℝ) : ℂ) * ψ x‖ :=
                      norm_add_le _ _
                _ = |χ n x| * ‖LineDeriv.lineDerivOp (eVec i) ψ x‖ +
                    |(R n)⁻¹ * fderiv ℝ b ((R n)⁻¹ • x) (eVec i)| * ‖ψ x‖ := by
                      simp [Complex.norm_real]
                _ ≤ 1 * ‖LineDeriv.lineDerivOp (eVec i) ψ x‖ + M * ‖ψ x‖ := by
                      gcongr
                      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (hR_pos n).le), ← Real.norm_eq_abs]
                      calc (R n)⁻¹ * ‖fderiv ℝ b ((R n)⁻¹ • x) (eVec i)‖
                          ≤ 1 * (‖fderiv ℝ b ((R n)⁻¹ • x)‖ * ‖eVec i‖) := by
                            gcongr
                            exact ContinuousLinearMap.le_opNorm _ _
                        _ ≤ 1 * (M * 1) := by rw [he_norm]; gcongr; exact hM _
                        _ = M := by ring
                _ = _ := by ring
            exact mul_le_mul hgi hterm (norm_nonneg _) (norm_nonneg _)
    · filter_upwards with x
      refine tendsto_finsetSum _ fun i _ => ?_
      simp_rw [hderiv _ x i]
      refine Tendsto.const_mul _ ?_
      have hχ_lim : Tendsto (fun n => (χ n x : ℂ)) atTop (𝓝 1) := by
        have hev : ∀ᶠ n : ℕ in atTop, χ n x = 1 := by
          filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
          apply b.one_of_mem_closedBall
          rw [mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le)]
          have h1 : ‖x‖ ≤ R n := by
            have hceil : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
            have hn' : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            dsimp [R]; linarith
          exact (inv_mul_le_iff₀ (hR_pos n)).mpr (by linarith)
        exact tendsto_const_nhds.congr' (hev.mono fun n hn => by simp [hn])
      have h2_lim : Tendsto (fun n =>
          (((R n)⁻¹ * fderiv ℝ b ((R n)⁻¹ • x) (eVec i) : ℝ) : ℂ) * ψ x) atTop (𝓝 0) := by
        have hzero_r : Tendsto (fun n => (R n)⁻¹ * fderiv ℝ b ((R n)⁻¹ • x) (eVec i)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
          refine ⟨N, fun n hn => ?_⟩
          rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hR_pos n).le),
            ← Real.norm_eq_abs]
          have hle : ‖fderiv ℝ b ((R n)⁻¹ • x) (eVec i)‖ ≤ M := by
            calc ‖fderiv ℝ b ((R n)⁻¹ • x) (eVec i)‖
                ≤ ‖fderiv ℝ b ((R n)⁻¹ • x)‖ * ‖eVec i‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ M * 1 := by rw [show ‖eVec i‖ = 1 by simp [eVec]]; gcongr; exact hM _
              _ = M := mul_one M
          calc (R n)⁻¹ * ‖fderiv ℝ b ((R n)⁻¹ • x) (eVec i)‖
              ≤ (R n)⁻¹ * M := by gcongr
            _ < ε := by
                rw [inv_mul_lt_iff₀ (hR_pos n)]
                have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
                have hMε : M < ε * (N : ℝ) := (div_lt_iff₀ hε).mp hN |> fun h => by linarith
                dsimp [R]; nlinarith
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hzero_r).mul_const (ψ x)
      simpa using (hχ_lim.mul_const (LineDeriv.lineDerivOp (eVec i) ψ x)).add h2_lim
  simp_rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

lemma memLp_integrable_smul {f : Space → ℂ} {g : Space → CSpace}
    (hf : MemLp f 2 (volume : Measure Space)) (hg : MemLp g 2 (volume : Measure Space)) :
    Integrable (fun x => f x • g x) volume :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.1.smul hg.1)
    (Eventually.of_forall fun x => by simp [norm_smul])

-- Lemma D1: ξ · ghat(ξ) = 0 a.e.
lemma ae_dot_fourier_eq_zero {g : Lp Space 2 (volume : Measure Space)} (hg : g ∈ DivFree) :
    let gC : Lp (α := Space) CSpace 2 := toCSpaceCLM.compLp g
    let ghat : Lp (α := Space) CSpace 2 := 𝓕 gC
    ∀ᵐ ξ ∂(volume : Measure Space), ∑ i : Fin 3, (ξ i : ℂ) * (ghat ξ) i = 0 := by
  intro gC ghat
  have hgC_ae : ∀ᵐ x ∂(volume : Measure Space), ∀ i : Fin 3, (gC x) i = ((g x) i : ℂ) := by
    filter_upwards [toCSpaceCLM.coeFn_compLp g] with x hx i
    rw [hx]; rfl
  have hli_term : ∀ i : Fin 3, LocallyIntegrable (fun ξ : Space => (ξ i : ℂ) * (ghat ξ) i) volume := by
    intro i
    have h1 : LocallySquareIntegrable (fun ξ : Space => (ξ i : ℂ)) :=
      lsi_of_continuous (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)
    have h2 : LocallySquareIntegrable (fun ξ : Space => (ghat ξ) i) := fun K hK =>
      (EuclideanSpace.proj i : CSpace →L[ℂ] ℂ).lipschitz.comp_memLp (map_zero _) ((Lp.memLp ghat).restrict K)
    intro x
    refine ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one, ?_⟩
    exact (h1 _ (isCompact_closedBall x 1)).integrable_mul (h2 _ (isCompact_closedBall x 1))
  have hli : LocallyIntegrable (fun ξ : Space => ∑ i : Fin 3, (ξ i : ℂ) * (ghat ξ) i) volume := by
    have heq : (fun ξ : Space => ∑ i : Fin 3, (ξ i : ℂ) * (ghat ξ) i) =
        fun ξ => ((ξ 0 : ℂ) * (ghat ξ) 0 + (ξ 1 : ℂ) * (ghat ξ) 1) + (ξ 2 : ℂ) * (ghat ξ) 2 := by
      ext ξ; rw [Fin.sum_univ_three]
    rw [heq]
    exact ((hli_term 0).add (hli_term 1)).add (hli_term 2)
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hli
  intro η hη hsupp
  let ηC : Space → ℂ := fun ξ => (η ξ : ℂ)
  have hηC_cd : ContDiff ℝ ∞ ηC := Complex.ofRealCLM.contDiff.comp hη
  have hηC_supp : HasCompactSupport ηC := hsupp.comp_left Complex.ofReal_zero
  let ηS : 𝓢(Space, ℂ) := hηC_supp.toSchwartzMap hηC_cd
  have hdiv := divFree_schwartz hg (𝓕 ηS)
  have hpair : ∀ i : Fin 3,
      ∫ x, ((g x) i : ℂ) * ((LineDeriv.lineDerivOp (eVec i) (𝓕 ηS) : 𝓢(Space, ℂ)) x) =
        -(2 * Real.pi * Complex.I) * ∫ ξ, (η ξ : ℂ) * ((ξ i : ℂ) * (ghat ξ) i) := by
    intro i
    have htg : (inner ℝ · (eVec i)).HasTemperateGrowth := by fun_prop
    let φi : 𝓢(Space, ℂ) := -(2 * Real.pi * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ (inner ℝ · (eVec i)) ηS
    have hline : LineDeriv.lineDerivOp (eVec i) (𝓕 ηS) = 𝓕 φi :=
      SchwartzMap.lineDerivOp_fourier_eq ηS (eVec i)
    have hdist : (ghat : 𝓢'(Space, CSpace)) φi = (gC : 𝓢'(Space, CSpace)) (𝓕 φi) := by
      have h := Lp.fourier_toTemperedDistribution_eq gC
      have h2 := congr_arg (fun T : 𝓢'(Space, CSpace) => T φi) h.symm
      simpa [ghat] using h2
    have hproj := congr_arg (EuclideanSpace.proj i : CSpace →L[ℂ] ℂ) hdist
    have hlhs_int : Integrable (fun ξ => φi ξ • ghat ξ) volume :=
      memLp_integrable_smul (φi.memLp 2 volume) (Lp.memLp ghat)
    have hrhs_int : Integrable (fun x => (𝓕 φi) x • gC x) volume :=
      memLp_integrable_smul ((𝓕 φi).memLp 2 volume) (Lp.memLp gC)
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
      ← (EuclideanSpace.proj i : CSpace →L[ℂ] ℂ).integral_comp_comm hlhs_int,
      ← (EuclideanSpace.proj i : CSpace →L[ℂ] ℂ).integral_comp_comm hrhs_int] at hproj
    have hleft : ∫ x, ((g x) i : ℂ) * ((LineDeriv.lineDerivOp (eVec i) (𝓕 ηS) : 𝓢(Space, ℂ)) x) =
        ∫ x, (EuclideanSpace.proj i : CSpace →L[ℂ] ℂ) ((𝓕 φi) x • gC x) := by
      rw [hline]
      refine integral_congr_ae ?_
      filter_upwards [hgC_ae] with x hx
      simp [hx i, mul_comm]
    rw [hleft, ← hproj, ← integral_const_mul]
    congr 1; ext ξ
    have hsm : (SchwartzMap.smulLeftCLM ℂ (inner ℝ · (eVec i)) ηS) ξ =
        (ξ i : ℂ) * (η ξ : ℂ) := by
      rw [SchwartzMap.smulLeftCLM_apply_apply htg, inner_eVec, Complex.real_smul]
      rfl
    simp only [ContinuousLinearMap.map_smul, PiLp.proj_apply, smul_eq_mul, φi,
      smul_apply, hsm]
    ring
  have hsum_int : ∀ i : Fin 3, Integrable (fun x => ((g x) i : ℂ) * ((LineDeriv.lineDerivOp (eVec i) (𝓕 ηS) : 𝓢(Space, ℂ)) x)) volume := by
    intro i
    have h1 : MemLp (fun x => ((g x) i : ℂ)) 2 volume :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)).lipschitz.comp_memLp
        (map_zero _) (Lp.memLp g)
    exact h1.integrable_mul ((LineDeriv.lineDerivOp (eVec i) (𝓕 ηS) : 𝓢(Space, ℂ)).memLp 2 volume)
  rw [integral_finsetSum _ (fun i _ => hsum_int i)] at hdiv
  simp_rw [hpair] at hdiv
  rw [← Finset.mul_sum] at hdiv
  have hne : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hzero : ∑ i : Fin 3, ∫ ξ, (η ξ : ℂ) * ((ξ i : ℂ) * (ghat ξ) i) = 0 :=
    (mul_eq_zero.mp hdiv).resolve_left hne
  have hint2 : ∀ i : Fin 3, Integrable (fun ξ => (η ξ : ℂ) * ((ξ i : ℂ) * (ghat ξ) i)) volume := by
    intro i
    have h2 : MemLp (fun ξ => (η ξ : ℂ) * (ξ i : ℂ)) 2 volume := by
      have hcd : Continuous (fun ξ : Space => (η ξ : ℂ) * (ξ i : ℂ)) :=
        (Complex.continuous_ofReal.comp hη.continuous).mul
          (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)
      exact hcd.memLp_of_hasCompactSupport (hηC_supp.mul_right)
    have h3 : MemLp (fun ξ => (ghat ξ) i) 2 volume :=
      (EuclideanSpace.proj i : CSpace →L[ℂ] ℂ).lipschitz.comp_memLp (map_zero _) (Lp.memLp ghat)
    have hmul := h2.integrable_mul h3
    refine hmul.congr (Eventually.of_forall fun ξ => ?_)
    simp [Pi.mul_apply, mul_assoc]
  rw [← integral_finsetSum _ (fun i _ => hint2 i)] at hzero
  convert hzero using 1
  congr 1; ext ξ
  simp [Complex.real_smul, Finset.mul_sum]

lemma curl_fourier_alg (pi_c nsq fval x1 x2 c1 c2 gi : ℂ)
    (hnsq : nsq ≠ 0) (hpi : pi_c ≠ 0)
    (hcross : x1 * c2 - x2 * c1 = -nsq * gi) :
    (-(2 * pi_c * Complex.I) * (x2 * fval)) * ((Complex.I / (2 * pi_c * nsq)) * c1) -
      (-(2 * pi_c * Complex.I) * (x1 * fval)) * ((Complex.I / (2 * pi_c * nsq)) * c2) =
    fval * gi := by
  calc _ = -(fval / nsq) * (x1 * c2 - x2 * c1) := by
        field_simp [hnsq, hpi]
        rw [Complex.I_sq]
        ring
    _ = -(fval / nsq) * (-nsq * gi) := by rw [hcross]
    _ = fval * gi := by field_simp [hnsq]

noncomputable def uhatVec (ξ : Space) (v : CSpace) : CSpace :=
  if ξ = 0 then 0
  else (Complex.I / (2 * (Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) • crossC ξ v

noncomputable def uhatOf (ghat : Lp (α := Space) CSpace 2) (ξ : Space) : CSpace :=
  uhatVec ξ (ghat ξ)

-- Helper: construct uLow and uHighLp for a divergence-free L² field
lemma exists_uC_fourier_pair (g : Lp Space 2 (volume : Measure Space)) :
    let ghat : Lp (α := Space) CSpace 2 := 𝓕 (toCSpaceCLM.compLp g)
    ∃ uC : Space → CSpace, LocallySquareIntegrable uC ∧
      (∀ ψ : 𝓢(Space, ℂ), Integrable (fun x => ψ x • uC x) volume) ∧
      (∀ ψ : 𝓢(Space, ℂ), Integrable (fun ξ => (𝓕⁻ ψ) ξ • uhatOf ghat ξ) volume) ∧
      (∀ ψ : 𝓢(Space, ℂ), ∫ x, ψ x • uC x = ∫ ξ, (𝓕⁻ ψ) ξ • uhatOf ghat ξ) := by
  intro ghat
  let uhat := uhatOf ghat
  have hne0 : ∀ᵐ ξ ∂(volume : Measure Space), ξ ≠ 0 := by
    filter_upwards [ae_coord_ne_zero] with ξ hξ h0
    exact hξ 0 (by simp [h0])
  have huhat_meas : AEStronglyMeasurable uhat volume := by
    have hcross_m : AEStronglyMeasurable (fun ξ => crossC ξ (ghat ξ)) volume := by
      have hterm : ∀ i : Fin 3, AEStronglyMeasurable
          (fun ξ : Space => (crossC ξ (ghat ξ)) i • EuclideanSpace.single i (1 : ℂ)) volume := by
        intro i
        have h1 : AEStronglyMeasurable (fun ξ : Space => (ξ (i + 1) : ℂ)) volume :=
          (Complex.continuous_ofReal.comp (EuclideanSpace.proj (i + 1)).continuous).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun ξ : Space => (ghat ξ) (i + 2)) volume :=
          (EuclideanSpace.proj (i + 2) : CSpace →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable ghat)
        have h3 : AEStronglyMeasurable (fun ξ : Space => (ξ (i + 2) : ℂ)) volume :=
          (Complex.continuous_ofReal.comp (EuclideanSpace.proj (i + 2)).continuous).aestronglyMeasurable
        have h4 : AEStronglyMeasurable (fun ξ : Space => (ghat ξ) (i + 1)) volume :=
          (EuclideanSpace.proj (i + 1) : CSpace →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable ghat)
        exact ((h1.mul h2).sub (h3.mul h4)).smul aestronglyMeasurable_const
      have hsum : (fun ξ => crossC ξ (ghat ξ)) =
          fun ξ => ((crossC ξ (ghat ξ)) 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
            (crossC ξ (ghat ξ)) 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℂ)) +
            (crossC ξ (ghat ξ)) 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℂ) := by
        ext ξ j
        fin_cases j <;> simp [EuclideanSpace.single]
      rw [hsum]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    have hsc_m : Measurable (fun ξ : Space =>
        Complex.I / (2 * (Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) := by fun_prop
    refine (hsc_m.aestronglyMeasurable.smul hcross_m).congr ?_
    filter_upwards [hne0] with ξ hξ0
    simp [uhat, uhatOf, uhatVec, hξ0]
  have huhat_norm : ∀ ξ : Space, ‖uhat ξ‖ ≤ (3 / Real.pi) * (‖ξ‖⁻¹ * ‖ghat ξ‖) := by
    intro ξ
    by_cases h0 : ξ = 0
    · simp [uhat, uhatOf, uhatVec, h0]
    · have hξ : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
      have hpi : 0 < Real.pi := Real.pi_pos
      simp only [uhat, uhatOf, uhatVec, if_neg h0, norm_smul, norm_div, Complex.norm_I, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hpi.le,
        Real.norm_of_nonneg (sq_nonneg ‖ξ‖)]
      calc 1 / (2 * Real.pi * ‖ξ‖ ^ 2) * ‖crossC ξ (ghat ξ)‖
          ≤ 1 / (2 * Real.pi * ‖ξ‖ ^ 2) * (6 * ‖ξ‖ * ‖ghat ξ‖) := by
            gcongr; exact norm_crossC_le ξ (ghat ξ)
        _ = (3 / Real.pi) * (‖ξ‖⁻¹ * ‖ghat ξ‖) := by
            field_simp [hξ.ne', hpi.ne']
            ring
  let S_low : Set Space := ball 0 1
  let S_high : Set Space := S_lowᶜ
  let uhatLow : Space → CSpace := S_low.indicator uhat
  let uhatHigh : Space → CSpace := S_high.indicator uhat
  have huhat_split : ∀ ξ, uhat ξ = uhatLow ξ + uhatHigh ξ := by
    intro ξ
    by_cases h : ξ ∈ S_low
    · simp [uhatLow, uhatHigh, S_high, h]
    · simp [uhatLow, uhatHigh, S_high, h]
  have hHigh_memLp : MemLp uhatHigh 2 (volume : Measure Space) := by
    have hbound : MemLp (fun ξ => (3 / Real.pi) * ‖ghat ξ‖) 2 volume :=
      (Lp.memLp ghat).norm.const_mul (3 / Real.pi)
    refine hbound.mono' (huhat_meas.indicator measurableSet_ball.compl) ?_
    filter_upwards with ξ
    dsimp only [uhatHigh]
    by_cases h : ξ ∈ S_high
    · have hge : 1 ≤ ‖ξ‖ := by
        simpa [S_high, S_low, mem_ball, dist_zero_right] using h
      rw [indicator_of_mem h]
      calc ‖uhat ξ‖ ≤ (3 / Real.pi) * (‖ξ‖⁻¹ * ‖ghat ξ‖) := huhat_norm ξ
        _ ≤ (3 / Real.pi) * (1 * ‖ghat ξ‖) := by
            gcongr
            exact inv_le_one_of_one_le₀ hge
        _ = (3 / Real.pi) * ‖ghat ξ‖ := by ring
    · rw [indicator_of_notMem h, norm_zero]
      positivity
  have hLow_int : Integrable uhatLow (volume : Measure Space) := by
    have hinv_memLp : MemLp (S_low.indicator (fun ξ : Space => ‖ξ‖⁻¹)) 2 (volume : Measure Space) := by
      have hsq : Integrable (fun ξ : Space => ‖S_low.indicator (fun η : Space => ‖η‖⁻¹) ξ‖ ^ 2) volume := by
        have heq : (fun ξ : Space => ‖S_low.indicator (fun η : Space => ‖η‖⁻¹) ξ‖ ^ 2) =
            S_low.indicator (fun ξ : Space => ‖ξ‖⁻¹ ^ 2) := by
          ext ξ
          by_cases h : ξ ∈ S_low <;> simp [h]
        rw [heq, integrable_indicator_iff measurableSet_ball]
        exact integrableOn_inv_norm_sq_ball
      have hmeas : AEStronglyMeasurable (S_low.indicator (fun ξ : Space => ‖ξ‖⁻¹)) volume :=
        (by fun_prop : Measurable fun ξ : Space => ‖ξ‖⁻¹).aestronglyMeasurable.indicator measurableSet_ball
      exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq
    have hdom : Integrable (fun ξ : Space => (3 / Real.pi) * (S_low.indicator (fun η : Space => ‖η‖⁻¹) ξ * ‖ghat ξ‖)) volume :=
      (hinv_memLp.integrable_mul (Lp.memLp ghat).norm).const_mul (3 / Real.pi)
    refine hdom.mono' (huhat_meas.indicator measurableSet_ball) ?_
    filter_upwards with ξ
    by_cases h : ξ ∈ S_low
    · simp only [uhatLow, indicator_of_mem h]
      exact huhat_norm ξ
    · simp only [uhatLow, indicator_of_notMem h, norm_zero, zero_mul, mul_zero, le_refl]
  let uHighLp : Lp (α := Space) CSpace 2 := 𝓕⁻ (hHigh_memLp.toLp uhatHigh)
  let uLow : Space → CSpace := 𝓕⁻ uhatLow
  have huLow_cont : Continuous uLow :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner.neg hLow_int
  have huLow_bound : ∀ x, ‖uLow x‖ ≤ ∫ ξ, ‖uhatLow ξ‖ := fun x => by
    dsimp only [uLow]
    rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; ext ξ
    rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
  let uC : Space → CSpace := fun x => uLow x + uHighLp x
  have huC_lsi : LocallySquareIntegrable uC :=
    lsi_add (lsi_of_continuous huLow_cont) (lsi_of_memLp (Lp.memLp uHighLp))
  have hint_low : ∀ ψ : 𝓢(Space, ℂ), Integrable (fun x => ψ x • uLow x) volume := fun ψ =>
    (ψ.integrable.norm.mul_const (∫ ξ, ‖uhatLow ξ‖)).mono'
      (ψ.continuous.aestronglyMeasurable.smul huLow_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (huLow_bound x) (norm_nonneg _))
  have hint_high : ∀ ψ : 𝓢(Space, ℂ), Integrable (fun x => ψ x • uHighLp x) volume := fun ψ =>
    memLp_integrable_smul (ψ.memLp 2 volume) (Lp.memLp uHighLp)
  have hint_hat_low : ∀ ψ : 𝓢(Space, ℂ), Integrable (fun ξ => (𝓕⁻ ψ) ξ • uhatLow ξ) volume := fun ψ => by
    obtain ⟨C, hC⟩ := (𝓕⁻ ψ).decay' 0 0
    have hC' : ∀ ξ, ‖(𝓕⁻ ψ) ξ‖ ≤ C := fun ξ => by
      have h1 := hC ξ
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
      exact h1
    exact (hLow_int.norm.const_mul C).mono'
      ((𝓕⁻ ψ).continuous.aestronglyMeasurable.smul hLow_int.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC' ξ) (norm_nonneg _))
  have hint_hat_high : ∀ ψ : 𝓢(Space, ℂ), Integrable (fun ξ => (𝓕⁻ ψ) ξ • uhatHigh ξ) volume := fun ψ =>
    memLp_integrable_smul ((𝓕⁻ ψ).memLp 2 volume) hHigh_memLp
  have hint_uC : ∀ ψ : 𝓢(Space, ℂ), Integrable (fun x => ψ x • uC x) volume := fun ψ => by
    have h : Integrable (fun x => ψ x • uLow x + ψ x • uHighLp x) volume :=
      (hint_low ψ).add (hint_high ψ)
    exact h.congr (Eventually.of_forall fun x => by dsimp only [uC]; rw [smul_add])
  have hint_uhat : ∀ ψ : 𝓢(Space, ℂ), Integrable (fun ξ => (𝓕⁻ ψ) ξ • uhat ξ) volume := fun ψ => by
    have h : Integrable (fun ξ => (𝓕⁻ ψ) ξ • uhatLow ξ + (𝓕⁻ ψ) ξ • uhatHigh ξ) volume :=
      (hint_hat_low ψ).add (hint_hat_high ψ)
    exact h.congr (Eventually.of_forall fun ξ => by dsimp only; rw [huhat_split ξ, smul_add])
  refine ⟨uC, huC_lsi, hint_uC, hint_uhat, fun ψ => ?_⟩
  have hLow_pair : ∫ x, ψ x • uLow x = ∫ ξ, (𝓕⁻ ψ) ξ • uhatLow ξ := by
    have hfub := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] CSpace →L[ℂ] CSpace).flip
      (L := -innerₗ Space) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner.neg hLow_int ψ.integrable
    have hflip : (-innerₗ Space).flip = -innerₗ Space := by
      ext x y; simp [innerₗ, real_inner_comm]
    rw [hflip] at hfub
    have hL : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Space) uhatLow x = uLow x :=
      fun x => by simp [uLow, Real.fourierInv_eq, VectorFourier.fourierIntegral]
    have hR : ∀ ξ, VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Space) (⇑ψ) ξ = (𝓕⁻ ψ) ξ :=
      fun ξ => by simp [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, VectorFourier.fourierIntegral]
    simpa [hL, hR] using hfub
  have hHigh_pair : ∫ x, ψ x • uHighLp x = ∫ ξ, (𝓕⁻ ψ) ξ • uhatHigh ξ := by
    have hdist := Lp.fourierInv_toTemperedDistribution_eq (hHigh_memLp.toLp uhatHigh)
    have h2 := congr_arg (fun T : 𝓢'(Space, CSpace) => T ψ) hdist.symm
    simp only [Lp.toTemperedDistribution_apply, TemperedDistribution.fourierInv_apply] at h2
    rw [h2]
    refine integral_congr_ae ?_
    filter_upwards [hHigh_memLp.coeFn_toLp] with ξ hξ
    rw [hξ]
  have hadd_x : (fun x => ψ x • uC x) = (fun x => ψ x • uLow x + ψ x • uHighLp x) := by
    ext x; simp [uC, smul_add]
  have hadd_ξ : (fun ξ => (𝓕⁻ ψ) ξ • uhat ξ) = (fun ξ => (𝓕⁻ ψ) ξ • uhatLow ξ + (𝓕⁻ ψ) ξ • uhatHigh ξ) := by
    ext ξ; rw [huhat_split ξ, smul_add]
  rw [hadd_x, integral_add (hint_low ψ) (hint_high ψ), hLow_pair, hHigh_pair,
    ← integral_add (hint_hat_low ψ) (hint_hat_high ψ), ← hadd_ξ]

lemma fourierInv_lineDerivOp_eVec_apply (φS : 𝓢(Space, ℂ)) (k : Fin 3) (ξ : Space) :
    (𝓕⁻ (LineDeriv.lineDerivOp (eVec k) φS : 𝓢(Space, ℂ))) ξ =
      -(2 * (Real.pi : ℂ) * Complex.I) * ((ξ k : ℂ) * (𝓕⁻ φS) ξ) := by
  have htg : (inner ℝ · (eVec k)).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.fourierInv_lineDerivOp_eq φS (eVec k)]
  change (-(2 * (Real.pi : ℂ) * Complex.I)) •
      (SchwartzMap.smulLeftCLM ℂ (inner ℝ · (eVec k)) (𝓕⁻ φS)) ξ = _
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, inner_eVec, Complex.real_smul, smul_eq_mul]

lemma uhatVec_apply (ξ : Space) (v : CSpace) (hξ0 : ξ ≠ 0) (k : Fin 3) :
    (uhatVec ξ v) k =
      (Complex.I / (2 * (Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) * (crossC ξ v) k := by
  unfold uhatVec
  rw [if_neg hξ0, PiLp.smul_apply, smul_eq_mul]

-- Standalone pointwise Fourier curl identity (no Lp / volume in scope)
lemma curl_fourier_pointwise (v : CSpace) (φS : 𝓢(Space, ℂ))
    (i : Fin 3) (ξ : Space) (hξ0 : ξ ≠ 0)
    (hξdot : ∑ j : Fin 3, (ξ j : ℂ) * v j = 0) :
    (EuclideanSpace.proj (i + 1) : CSpace →L[ℂ] ℂ)
        ((𝓕⁻ (LineDeriv.lineDerivOp (eVec (i + 2)) φS : 𝓢(Space, ℂ))) ξ • uhatVec ξ v) -
      (EuclideanSpace.proj (i + 2) : CSpace →L[ℂ] ℂ)
        ((𝓕⁻ (LineDeriv.lineDerivOp (eVec (i + 1)) φS : 𝓢(Space, ℂ))) ξ • uhatVec ξ v) =
      (𝓕⁻ φS) ξ * v i := by
  have hcc := crossC_crossC ξ v i
  rw [hξdot, zero_mul, zero_sub] at hcc
  have hcross_expand : (ξ (i + 1) : ℂ) * (crossC ξ v) (i + 2) -
      (ξ (i + 2) : ℂ) * (crossC ξ v) (i + 1) = -((‖ξ‖ ^ 2 : ℝ) : ℂ) * v i := by
    simpa [crossC_apply] using hcc
  have hnorm_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos (norm_pos_iff.mpr hξ0) 2).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    PiLp.proj_apply, PiLp.proj_apply, smul_eq_mul, smul_eq_mul,
    uhatVec_apply ξ v hξ0 (i + 1), uhatVec_apply ξ v hξ0 (i + 2),
    fourierInv_lineDerivOp_eVec_apply φS (i + 2) ξ,
    fourierInv_lineDerivOp_eVec_apply φS (i + 1) ξ]
  exact curl_fourier_alg _ _ _ _ _ _ _ _ hnorm_ne hpi_ne hcross_expand

-- Lemma D2: Every g ∈ DivFree has a vector potential u ∈ CurlField with u.curl = g
lemma exists_curlField_of_mem_divFree {g : Lp Space 2 (volume : Measure Space)} (hg : g ∈ DivFree) :
    ∃ u : CurlField, u.curl = g := by
  let gC : Lp (α := Space) CSpace 2 := toCSpaceCLM.compLp g
  let ghat : Lp (α := Space) CSpace 2 := 𝓕 gC
  have hgC_ae : ∀ᵐ x ∂(volume : Measure Space), ∀ i : Fin 3, (gC x) i = ((g x) i : ℂ) := by
    filter_upwards [toCSpaceCLM.coeFn_compLp g] with x hx i
    rw [hx]; rfl
  have hdot : ∀ᵐ ξ ∂(volume : Measure Space), ∑ j : Fin 3, (ξ j : ℂ) * (ghat ξ) j = 0 :=
    ae_dot_fourier_eq_zero hg
  have hne0 : ∀ᵐ ξ ∂(volume : Measure Space), ξ ≠ 0 := by
    filter_upwards [ae_coord_ne_zero] with ξ hξ h0
    exact hξ 0 (by simp [h0])
  obtain ⟨uC, huC_lsi, hint_uC, hint_uhat, huC_pair⟩ := exists_uC_fourier_pair g
  let u : Space → Space := fun x => ofCSpaceReCLM (uC x)
  have hu_lsi : LocallySquareIntegrable u := fun K hK =>
    ofCSpaceReCLM.lipschitz.comp_memLp (map_zero _) (huC_lsi K hK)
  refine ⟨⟨u, g, hu_lsi, ?_⟩, rfl⟩
  intro φ i
  let φC : Space → ℂ := fun x => (φ x : ℂ)
  have hφC_cd : ContDiff ℝ ∞ φC := Complex.ofRealCLM.contDiff.comp (test_contDiff φ)
  have hφC_supp : HasCompactSupport φC := (test_hasCompactSupport φ).comp_left Complex.ofReal_zero
  let φS : 𝓢(Space, ℂ) := hφC_supp.toSchwartzMap hφC_cd
  have hderivS : ∀ j : Fin 3, ∀ x : Space,
      (LineDeriv.lineDerivOp (eVec j) φS : 𝓢(Space, ℂ)) x = (testPartial j φ x : ℂ) := by
    intro j x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hd : DifferentiableAt ℝ (⇑φ) x := ((test_contDiff φ).differentiable (by simp)) x
    have hf : fderiv ℝ (⇑φS) x = Complex.ofRealCLM.comp (fderiv ℝ (⇑φ) x) :=
      (Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    simp [hf, testPartial, eVec]
  have hp1 := congr_arg (EuclideanSpace.proj (i + 1) : CSpace →L[ℂ] ℂ)
    (huC_pair (LineDeriv.lineDerivOp (eVec (i + 2)) φS))
  have hp2 := congr_arg (EuclideanSpace.proj (i + 2) : CSpace →L[ℂ] ℂ)
    (huC_pair (LineDeriv.lineDerivOp (eVec (i + 1)) φS))
  rw [← (EuclideanSpace.proj (i + 1) : CSpace →L[ℂ] ℂ).integral_comp_comm (hint_uC _),
      ← (EuclideanSpace.proj (i + 1) : CSpace →L[ℂ] ℂ).integral_comp_comm (hint_uhat _)] at hp1
  rw [← (EuclideanSpace.proj (i + 2) : CSpace →L[ℂ] ℂ).integral_comp_comm (hint_uC _),
      ← (EuclideanSpace.proj (i + 2) : CSpace →L[ℂ] ℂ).integral_comp_comm (hint_uhat _)] at hp2
  have hsub_C : ∫ x, ((uC x) (i + 1) * (testPartial (i + 2) φ x : ℂ) -
        (uC x) (i + 2) * (testPartial (i + 1) φ x : ℂ)) =
      ∫ ξ, (𝓕⁻ φS) ξ * (ghat ξ) i := by
    have h1_int : Integrable (fun x => (EuclideanSpace.proj (i + 1) : CSpace →L[ℂ] ℂ)
        ((LineDeriv.lineDerivOp (eVec (i + 2)) φS : 𝓢(Space, ℂ)) x • uC x)) volume :=
      (EuclideanSpace.proj (i + 1) : CSpace →L[ℂ] ℂ).integrable_comp (hint_uC _)
    have h2_int : Integrable (fun x => (EuclideanSpace.proj (i + 2) : CSpace →L[ℂ] ℂ)
        ((LineDeriv.lineDerivOp (eVec (i + 1)) φS : 𝓢(Space, ℂ)) x • uC x)) volume :=
      (EuclideanSpace.proj (i + 2) : CSpace →L[ℂ] ℂ).integrable_comp (hint_uC _)
    have h3_int : Integrable (fun ξ => (EuclideanSpace.proj (i + 1) : CSpace →L[ℂ] ℂ)
        ((𝓕⁻ (LineDeriv.lineDerivOp (eVec (i + 2)) φS : 𝓢(Space, ℂ))) ξ • uhatOf ghat ξ)) volume :=
      (EuclideanSpace.proj (i + 1) : CSpace →L[ℂ] ℂ).integrable_comp (hint_uhat _)
    have h4_int : Integrable (fun ξ => (EuclideanSpace.proj (i + 2) : CSpace →L[ℂ] ℂ)
        ((𝓕⁻ (LineDeriv.lineDerivOp (eVec (i + 1)) φS : 𝓢(Space, ℂ))) ξ • uhatOf ghat ξ)) volume :=
      (EuclideanSpace.proj (i + 2) : CSpace →L[ℂ] ℂ).integrable_comp (hint_uhat _)
    have hlhs : ∫ x, ((uC x) (i + 1) * (testPartial (i + 2) φ x : ℂ) -
          (uC x) (i + 2) * (testPartial (i + 1) φ x : ℂ)) =
        (∫ x, (EuclideanSpace.proj (i + 1) : CSpace →L[ℂ] ℂ)
          ((LineDeriv.lineDerivOp (eVec (i + 2)) φS : 𝓢(Space, ℂ)) x • uC x)) -
        (∫ x, (EuclideanSpace.proj (i + 2) : CSpace →L[ℂ] ℂ)
          ((LineDeriv.lineDerivOp (eVec (i + 1)) φS : 𝓢(Space, ℂ)) x • uC x)) := by
      rw [← integral_sub h1_int h2_int]
      congr 1; ext x
      simp [hderivS, mul_comm]
    rw [hlhs, hp1, hp2, ← integral_sub h3_int h4_int]
    refine integral_congr_ae ?_
    filter_upwards [hdot, hne0] with ξ hξdot hξ0
    exact curl_fourier_pointwise (ghat ξ) φS i ξ hξ0 hξdot
  have hrhs_C : ∫ ξ, (𝓕⁻ φS) ξ * (ghat ξ) i = ∫ x, ((g x) i : ℂ) * (φ x : ℂ) := by
    have hdist := Lp.fourier_toTemperedDistribution_eq gC
    have h2 := congr_arg (fun T : 𝓢'(Space, CSpace) => T (𝓕⁻ φS)) hdist.symm
    simp only [Lp.toTemperedDistribution_apply, TemperedDistribution.fourier_apply,
      FourierTransform.fourier_fourierInv_eq] at h2
    have hproj := congr_arg (EuclideanSpace.proj i : CSpace →L[ℂ] ℂ) h2
    have h1_i : Integrable (fun ξ => (𝓕⁻ φS) ξ • ghat ξ) volume :=
      memLp_integrable_smul ((𝓕⁻ φS).memLp 2 volume) (Lp.memLp ghat)
    have h2_i : Integrable (fun x => φS x • gC x) volume :=
      memLp_integrable_smul (φS.memLp 2 volume) (Lp.memLp gC)
    rw [← (EuclideanSpace.proj i : CSpace →L[ℂ] ℂ).integral_comp_comm h1_i,
        ← (EuclideanSpace.proj i : CSpace →L[ℂ] ℂ).integral_comp_comm h2_i] at hproj
    have hlhs_eq : ∫ ξ, (𝓕⁻ φS) ξ * (ghat ξ) i =
        ∫ ξ, (EuclideanSpace.proj i : CSpace →L[ℂ] ℂ) ((𝓕⁻ φS) ξ • ghat ξ) := by
      congr 1
    rw [hlhs_eq, hproj]
    refine integral_congr_ae ?_
    filter_upwards [hgC_ae] with x hx
    simp [hx i, φS, φC, mul_comm]
  have hC_eq : ∫ x, ((g x) i : ℂ) * (φ x : ℂ) =
      ∫ x, ((uC x) (i + 1) * (testPartial (i + 2) φ x : ℂ) -
            (uC x) (i + 2) * (testPartial (i + 1) φ x : ℂ)) :=
    (hsub_C.trans hrhs_C).symm
  have hre := congr_arg Complex.re hC_eq
  have hint_L : Integrable (fun x => ((g x) i : ℂ) * (φ x : ℂ)) volume := by
    have h1 := lsi_coord_mul_test_integrable (lsi_of_memLp (Lp.memLp g)) i φ
    simpa using Complex.ofRealCLM.integrable_comp h1
  have hint_R : Integrable (fun x => (uC x) (i + 1) * (testPartial (i + 2) φ x : ℂ) -
        (uC x) (i + 2) * (testPartial (i + 1) φ x : ℂ)) volume := by
    have h1 : Integrable (fun x => (uC x) (i + 1) * (testPartial (i + 2) φ x : ℂ)) volume := by
      have hi := (EuclideanSpace.proj (i + 1) : CSpace →L[ℂ] ℂ).integrable_comp
        (hint_uC (LineDeriv.lineDerivOp (eVec (i + 2)) φS))
      simpa [hderivS, mul_comm] using hi
    have h2 : Integrable (fun x => (uC x) (i + 2) * (testPartial (i + 1) φ x : ℂ)) volume := by
      have hi := (EuclideanSpace.proj (i + 2) : CSpace →L[ℂ] ℂ).integrable_comp
        (hint_uC (LineDeriv.lineDerivOp (eVec (i + 1)) φS))
      simpa [hderivS, mul_comm] using hi
    exact h1.sub h2
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_L,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_R] at hre
  simpa [u] using hre

-- Section 3: Poincaré Lemma for curl-free L²_loc fields on ℝ³

noncomputable def bump0 : ContDiffBump (0 : Space) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
noncomputable def χ0 : Space → ℝ := bump0.normed (volume : Measure Space)

noncomputable def rayPot (v : Space → Space) (y x : Space) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, inner ℝ (v (y + t • (x - y))) (x - y)

noncomputable def avgPoincare (v : Space → Space) (x : Space) : ℝ :=
  ∫ y : Space, χ0 y * rayPot v y x

-- Step 3.2: Classical Poincaré lemma for smooth curl-free vector fields
lemma smooth_rayPot_hasLineDerivAt {v : Space → Space} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hcurl : ∀ x (j k : Fin 3), (fderiv ℝ v x (eVec j)) k = (fderiv ℝ v x (eVec k)) j)
    (y x : Space) (i : Fin 3) :
    HasLineDerivAt ℝ (rayPot v y) ((v x) i) x (eVec i) := by
  change HasDerivAt (fun s : ℝ => ∫ t in Ioc (0 : ℝ) 1,
      inner ℝ (v (y + t • (x + s • eVec i - y))) (x + s • eVec i - y)) ((v x) i) 0
  have heq_int : (fun s : ℝ => ∫ t in Ioc (0 : ℝ) 1,
        inner ℝ (v (y + t • (x + s • eVec i - y))) (x + s • eVec i - y)) =
      fun s : ℝ => ∫ t in (0 : ℝ)..1,
        inner ℝ (v (y + t • (x + s • eVec i - y))) (x + s • eVec i - y) := by
    ext s; rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [heq_int]
  let F : ℝ → ℝ → ℝ := fun s t =>
    inner ℝ (v (y + t • (x + s • eVec i - y))) (x + s • eVec i - y)
  let F' : ℝ → ℝ → ℝ := fun s t =>
    t * inner ℝ (fderiv ℝ v (y + t • (x + s • eVec i - y)) (eVec i)) (x + s • eVec i - y) +
      (v (y + t • (x + s • eVec i - y))) i
  have hF_deriv : ∀ s t : ℝ, HasDerivAt (fun s' => F s' t) (F' s t) s := by
    intro s t
    let g1 : ℝ → Space := fun s' => y + t • (x + s' • eVec i - y)
    let g2 : ℝ → Space := fun s' => x + s' • eVec i - y
    have hg2 : HasDerivAt g2 (eVec i) s := by
      have h1 : HasDerivAt (fun s' : ℝ => s' • eVec i) ((1 : ℝ) • eVec i) s :=
        (hasDerivAt_id s).smul_const (eVec i)
      simpa [g2] using ((h1.const_add x).sub_const y)
    have hg1 : HasDerivAt g1 (t • eVec i) s := by
      simpa [g1] using (hg2.const_smul t).const_add y
    have hvg1 : HasDerivAt (fun s' => v (g1 s')) (fderiv ℝ v (g1 s) (t • eVec i)) s := by
      have hv_d : HasFDerivAt v (fderiv ℝ v (g1 s)) (g1 s) :=
        (hv.differentiable (by simp) (g1 s)).hasFDerivAt
      exact hv_d.comp_hasDerivAt s hg1
    have hinner := hvg1.inner ℝ hg2
    exact hinner.congr_deriv (by
      dsimp only [F', g1, g2]
      rw [map_smul, real_inner_smul_left, inner_eVec, add_comm])
  have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    have hv_cont : Continuous v := hv.continuous
    have hdv_cont : Continuous (fderiv ℝ v) := (hv.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
    have hg_cont : Continuous (fun p : ℝ × ℝ => y + p.2 • (x + p.1 • eVec i - y)) := by fun_prop
    have h1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ v (y + p.2 • (x + p.1 • eVec i - y)) (eVec i)) :=
      (hdv_cont.comp hg_cont).clm_apply continuous_const
    have h2 : Continuous (fun p : ℝ × ℝ => x + p.1 • eVec i - y) := by fun_prop
    have h3 : Continuous (fun p : ℝ × ℝ => (v (y + p.2 • (x + p.1 • eVec i - y))) i) :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp (hv_cont.comp hg_cont)
    exact (continuous_snd.mul (h1.inner h2)).add h3
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hdiff : HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, F s t) (∫ t in (0 : ℝ)..1, F' 0 t) 0 := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ => B) (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards with s
      have hFs_cont : Continuous (F s) := by
        have hv_cont : Continuous v := hv.continuous
        exact (hv_cont.comp (by fun_prop)).inner continuous_const
      exact hFs_cont.aestronglyMeasurable
    · have hF0_cont : Continuous (F 0) := (hv.continuous.comp (by fun_prop)).inner continuous_const
      exact hF0_cont.intervalIntegrable 0 1
    · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht s hs => ?_
      have hs' : s ∈ Icc (-1 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        exact abs_le.mp hs.le
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact ⟨ht.1.le, ht.2⟩
      exact hB (s, t) ⟨hs', ht'⟩
    · exact intervalIntegrable_const
    · filter_upwards with t _ s _
      exact hF_deriv s t
  have hftc : ∫ t in (0 : ℝ)..1, F' 0 t = (v x) i := by
    have hanti : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => u * (v (y + u • (x - y))) i) (F' 0 t) t := by
      intro t _
      have hg : HasDerivAt (fun u : ℝ => y + u • (x - y)) (x - y) t := by
        simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
      have hvg : HasDerivAt (fun u : ℝ => v (y + u • (x - y)))
          (fderiv ℝ v (y + t • (x - y)) (x - y)) t :=
        (hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hg
      have hcomp : HasDerivAt (fun u : ℝ => (v (y + u • (x - y))) i)
          ((fderiv ℝ v (y + t • (x - y)) (x - y)) i) t :=
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hvg
      have hmul := (hasDerivAt_id t).mul hcomp
      have hsym : inner ℝ (fderiv ℝ v (y + t • (x - y)) (eVec i)) (x - y) =
          (fderiv ℝ v (y + t • (x - y)) (x - y)) i := by
        have hdecomp : x - y = ∑ k : Fin 3, (x - y) k • eVec k := by
          ext j
          fin_cases j <;> simp [eVec, Fin.sum_univ_three, EuclideanSpace.single]
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        calc ∑ k : Fin 3, (x - y) k * (fderiv ℝ v (y + t • (x - y)) (eVec i)) k
            = ∑ k : Fin 3, (x - y) k * (fderiv ℝ v (y + t • (x - y)) (eVec k)) i := by
              refine Finset.sum_congr rfl fun k _ => by rw [hcurl _ i k]
          _ = (fderiv ℝ v (y + t • (x - y)) (∑ k : Fin 3, (x - y) k • eVec k)) i := by
              rw [map_sum]
              simp [map_smul, Finset.sum_apply]
          _ = (fderiv ℝ v (y + t • (x - y)) (x - y)) i := by rw [← hdecomp]
      exact hmul.congr_deriv (by
        dsimp only [F', id_eq]
        rw [zero_smul, add_zero, hsym]
        ring)
    have hcont0 : Continuous (F' 0) :=
      hF'_cont.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hcont0.intervalIntegrable 0 1)]
    dsimp only
    rw [one_mul, zero_mul, sub_zero, one_smul, add_sub_cancel]
  rwa [hftc] at hdiff

lemma smooth_avgPoincare_ibp {v : Space → Space} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hcurl : ∀ x (j k : Fin 3), (fderiv ℝ v x (eVec j)) k = (fderiv ℝ v x (eVec k)) j)
    (φ : Test) (i : Fin 3) :
    (∫ x, (v x) i * φ x) = -(∫ x, avgPoincare v x * testPartial i φ x) := by
  have hray_cont : Continuous (fun p : Space × Space => rayPot v p.1 p.2) := by
    have heq : (fun p : Space × Space => rayPot v p.1 p.2) =
        fun p : Space × Space => ∫ t in (0 : ℝ)..1, inner ℝ (v (p.1 + t • (p.2 - p.1))) (p.2 - p.1) := by
      ext p; simp [rayPot, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [heq]
    have hg : Continuous (fun q : (Space × Space) × ℝ =>
        inner ℝ (v (q.1.1 + q.2 • (q.1.2 - q.1.1))) (q.1.2 - q.1.1)) :=
      (hv.continuous.comp (by fun_prop)).inner (by fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1
  have hibp_y : ∀ y : Space,
      (∫ x, rayPot v y x * testPartial i φ x) = -(∫ x, (v x) i * φ x) := by
    intro y
    have hrc : Continuous (rayPot v y) := hray_cont.comp (continuous_const.prodMk continuous_id)
    have hvc : Continuous (fun x => (v x) i) :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp hv.continuous
    have hf'g : Integrable (fun x => (v x) i * φ x) volume :=
      (hvc.mul (test_contDiff φ).continuous).integrable_of_hasCompactSupport
        ((test_hasCompactSupport φ).mul_left)
    have hfg' : Integrable (fun x => rayPot v y x * testPartial i φ x) volume :=
      (hrc.mul (contDiff_testPartial i φ).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_testPartial i φ).mul_left)
    have hfg : Integrable (fun x => rayPot v y x * φ x) volume :=
      (hrc.mul (test_contDiff φ).continuous).integrable_of_hasCompactSupport
        ((test_hasCompactSupport φ).mul_left)
    have h1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
      hf'g hfg' hfg
      (fun x _ => smooth_rayPot_hasLineDerivAt hv hcurl y x i)
      (fun x _ => ((test_contDiff φ).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (eVec i))
    simpa [testPartial, eVec] using h1
  -- Average over y with χ0 (∫ χ0 = 1) using Fubini
  have hprod_int : Integrable (Function.uncurry fun x y : Space => χ0 y * rayPot v y x * testPartial i φ x)
      (volume.prod volume) := by
    have hcont : Continuous (fun p : Space × Space => χ0 p.2 * rayPot v p.2 p.1 * testPartial i φ p.1) :=
      ((bump0.continuous_normed.comp continuous_snd).mul
        (hray_cont.comp continuous_swap)).mul ((contDiff_testPartial i φ).continuous.comp continuous_fst)
    have hsupp : HasCompactSupport (fun p : Space × Space => χ0 p.2 * rayPot v p.2 p.1 * testPartial i φ p.1) := by
      apply HasCompactSupport.of_support_subset_isCompact
        ((hasCompactSupport_testPartial i φ).prod (bump0.hasCompactSupport_normed (μ := volume)))
      intro p hp
      constructor
      · exact subset_tsupport _ (fun h0 => hp (by change χ0 p.2 * rayPot v p.2 p.1 * testPartial i φ p.1 ≠ 0 at hp; simp [h0] at hp))
      · exact subset_tsupport _ (fun h0 => hp (by change χ0 p.2 * rayPot v p.2 p.1 * testPartial i φ p.1 ≠ 0 at hp; simp [χ0, h0] at hp))
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hswap := MeasureTheory.integral_integral_swap hprod_int
  have hL : ∫ x, avgPoincare v x * testPartial i φ x =
      ∫ x, ∫ y, χ0 y * rayPot v y x * testPartial i φ x := by
    congr 1; ext x
    simp only [avgPoincare, ← integral_mul_const]
  have hR : ∫ y, ∫ x, χ0 y * rayPot v y x * testPartial i φ x = -(∫ x, (v x) i * φ x) := by
    have hinner : ∀ y, ∫ x, χ0 y * rayPot v y x * testPartial i φ x =
        χ0 y * -(∫ x, (v x) i * φ x) := by
      intro y
      simp_rw [mul_assoc, integral_const_mul, hibp_y y]
    simp_rw [hinner, integral_mul_const]
    have h1 : ∫ y, χ0 y = 1 := bump0.integral_normed
    rw [h1, one_mul]
  rw [hL, hswap, hR, neg_neg]

-- Step 3.1: Mollification of curl-free L²_loc field is smooth and pointwise curl-free
noncomputable def mollBump (n : ℕ) : ContDiffBump (0 : Space) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) h]
    linarith⟩

noncomputable def mollKernel (n : ℕ) : Space → ℝ := (mollBump n).normed (volume : Measure Space)

noncomputable def mollify (n : ℕ) (w : Space → Space) : Space → Space :=
  convolution (mollKernel n) w (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma mollify_contDiff {w : Space → Space} (hw : LocallySquareIntegrable w) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify n w) :=
  (mollBump n).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollBump n).contDiff_normed (lsi_locallyIntegrable hw)

lemma mollify_coord_eq {w : Space → Space} (hw : LocallySquareIntegrable w) (n : ℕ)
    (y : Space) (k : Fin 3) :
    (mollify n w y) k = ∫ z, mollKernel n (y - z) * (w z) k := by
  have hint_y : Integrable (fun t => mollKernel n t • w (y - t)) volume :=
    (mollBump n).hasCompactSupport_normed.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (mollBump n).continuous_normed (lsi_locallyIntegrable hw) y
  have h1 : (mollify n w y) k = ∫ t, mollKernel n t * (w (y - t)) k := by
    have hproj := (EuclideanSpace.proj k : Space →L[ℝ] ℝ).integral_comp_comm hint_y
    change (EuclideanSpace.proj k : Space →L[ℝ] ℝ) (∫ t, mollKernel n t • w (y - t)) = _
    rw [← hproj]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp)
  rw [h1]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun z => mollKernel n z * (w (y - z)) k) volume y
  rw [← hsub]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp)

lemma mollKernel_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (mollKernel n) :=
  (mollBump n).contDiff_normed

lemma mollKernel_hasCompactSupport (n : ℕ) : HasCompactSupport (mollKernel n) :=
  (mollBump n).hasCompactSupport_normed

lemma mollKernel_fderiv_zero_of_norm_gt (n : ℕ) (j : Fin 3) (u : Space) (hu : 1 < ‖u‖) :
    fderiv ℝ (mollKernel n) u (eVec j) = 0 := by
  have hrOut_le : (mollBump n).rOut ≤ 1 := by
    change 1 / ((n : ℝ) + 1) ≤ 1
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hnot : u ∉ tsupport (mollKernel n) := by
    rw [show tsupport (mollKernel n) = closedBall 0 (mollBump n).rOut from
      (mollBump n).tsupport_normed_eq (μ := volume), mem_closedBall, dist_zero_right, not_le]
    linarith
  have hnot' : u ∉ tsupport (fderiv ℝ (mollKernel n)) :=
    fun h => hnot (tsupport_fderiv_subset ℝ h)
  have hz : fderiv ℝ (mollKernel n) u = 0 := image_eq_zero_of_notMem_tsupport hnot'
  simp [hz]

lemma mollify_fderiv_coord_eq {w : Space → Space} (hw : LocallySquareIntegrable w) (n : ℕ)
    (x : Space) (j k : Fin 3) :
    (fderiv ℝ (mollify n w) x (eVec j)) k =
      ∫ z, fderiv ℝ (mollKernel n) (x - z) (eVec j) * (w z) k := by
  have hcd_ker : ContDiff ℝ (⊤ : ℕ∞) (mollKernel n) := mollKernel_contDiff n
  have hderiv_ker_cont : Continuous (fun u : Space => fderiv ℝ (mollKernel n) u (eVec j)) :=
    ((hcd_ker.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hderiv_ker_supp : HasCompactSupport (fun u : Space => fderiv ℝ (mollKernel n) u (eVec j)) :=
    ((mollKernel_hasCompactSupport n).fderiv ℝ).comp_left
      (g := fun L : Space →L[ℝ] ℝ => L (eVec j)) (by simp)
  obtain ⟨C, hC⟩ := hderiv_ker_supp.exists_bound_of_continuous hderiv_ker_cont
  let F : ℝ → Space → ℝ := fun s z => mollKernel n (x + s • eVec j - z) * (w z) k
  let F' : ℝ → Space → ℝ := fun s z => (fderiv ℝ (mollKernel n) (x + s • eVec j - z) (eVec j)) * (w z) k
  let bound : Space → ℝ := (closedBall x 2).indicator (fun z => C * ‖(w z) k‖)
  have hwk_meas : AEStronglyMeasurable (fun z => (w z) k) volume :=
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      (lsi_locallyIntegrable hw).aestronglyMeasurable
  have hbound_int : Integrable bound volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall x 2)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have h1 : IntegrableOn (fun z => C * ‖(w z) k‖) (closedBall x 2) volume :=
      (((EuclideanSpace.proj k : Space →L[ℝ] ℝ).lipschitz.comp_memLp (map_zero _)
        (hw (closedBall x 2) (isCompact_closedBall x 2))).integrable one_le_two).norm.const_mul C
    exact h1.integrable_indicator measurableSet_closedBall
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := fun s =>
    (hcd_ker.continuous.comp (by fun_prop : Continuous fun z : Space => x + s • eVec j - z)).aestronglyMeasurable.mul hwk_meas
  have hF_int : Integrable (F 0) volume := by
    have hint_x : Integrable (fun t => mollKernel n t • w (x - t)) volume :=
      (mollBump n).hasCompactSupport_normed.convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (mollBump n).continuous_normed (lsi_locallyIntegrable hw) x
    have h1 : Integrable (fun t => mollKernel n t * (w (x - t)) k) volume :=
      ((EuclideanSpace.proj k : Space →L[ℝ] ℝ).integrable_comp hint_x).congr
        (Eventually.of_forall fun t => by simp)
    simpa [F] using h1.comp_sub_left x
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    (hderiv_ker_cont.comp (by fun_prop : Continuous fun z : Space => x + (0 : ℝ) • eVec j - z)).aestronglyMeasurable.mul hwk_meas
  have h_bound : ∀ z : Space, ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖F' s z‖ ≤ bound z := by
    intro z s hs
    have hs_lt : |s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    by_cases hz : z ∈ closedBall x 2
    · simp only [bound, indicator_of_mem hz, F', norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · simp only [bound, indicator_of_notMem hz, F', norm_mul]
      have hgt : 2 < ‖x - z‖ := by
        rw [mem_closedBall, dist_eq_norm', not_le] at hz
        exact hz
      have hnorm_gt : 1 < ‖x + s • eVec j - z‖ := by
        have htri : ‖x - z‖ ≤ ‖x + s • eVec j - z‖ + ‖s • eVec j‖ := by
          have : x - z = (x + s • eVec j - z) + (-(s • eVec j)) := by abel
          calc ‖x - z‖ = ‖(x + s • eVec j - z) + (-(s • eVec j))‖ := by rw [this]
            _ ≤ ‖x + s • eVec j - z‖ + ‖-(s • eVec j)‖ := norm_add_le _ _
            _ = ‖x + s • eVec j - z‖ + ‖s • eVec j‖ := by rw [norm_neg]
        have hsn : ‖s • eVec j‖ < 1 := by
          rw [norm_smul, Real.norm_eq_abs, show ‖eVec j‖ = 1 by simp [eVec], mul_one]
          exact hs_lt
        linarith
      rw [mollKernel_fderiv_zero_of_norm_gt n j _ hnorm_gt, norm_zero, zero_mul]
  have h_diff : ∀ z : Space, ∀ s : ℝ, HasDerivAt (fun s' => F s' z) (F' s z) s := by
    intro z s
    have hg : HasDerivAt (fun s' : ℝ => x + s' • eVec j - z) (eVec j) s := by
      have h1 : HasDerivAt (fun s' : ℝ => s' • eVec j) ((1 : ℝ) • eVec j) s :=
        (hasDerivAt_id s).smul_const (eVec j)
      simpa using ((h1.const_add x).sub_const z)
    have hker : HasDerivAt (fun s' => mollKernel n (x + s' • eVec j - z))
        (fderiv ℝ (mollKernel n) (x + s • eVec j - z) (eVec j)) s :=
      (hcd_ker.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hg
    exact hker.mul_const ((w z) k)
  have hd_int : HasDerivAt (fun s => ∫ z, F s z) (∫ z, F' 0 z) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall hF_meas) hF_int hF'_meas
      (Eventually.of_forall h_bound) hbound_int
      (Eventually.of_forall fun z s _ => h_diff z s)).2
  have hd_eq : (fun s => ∫ z, F s z) = fun s => (mollify n w (x + s • eVec j)) k := by
    ext s; exact (mollify_coord_eq hw n (x + s • eVec j) k).symm
  rw [hd_eq] at hd_int
  have hd_lhs : HasDerivAt (fun s : ℝ => (mollify n w (x + s • eVec j)) k)
      ((fderiv ℝ (mollify n w) x (eVec j)) k) (0 : ℝ) := by
    have hg : HasDerivAt (fun s : ℝ => x + s • eVec j) (eVec j) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec j)).const_add x
    have hm : HasFDerivAt (mollify n w) (fderiv ℝ (mollify n w) x) (x + (0 : ℝ) • eVec j) := by
      rw [zero_smul, add_zero]
      exact ((mollify_contDiff hw n).differentiable (by simp) x).hasFDerivAt
    have h1 := ((EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt.comp _ hm).comp_hasDerivAt (0 : ℝ) hg
    exact h1.congr_deriv (by simp)
  have heq_deriv : (fderiv ℝ (mollify n w) x (eVec j)) k = ∫ z, F' 0 z :=
    hd_lhs.unique hd_int
  rw [heq_deriv]
  have hF'0 : F' 0 = fun z => fderiv ℝ (mollKernel n) (x - z) (eVec j) * (w z) k := by
    ext z; dsimp only [F']; rw [zero_smul, add_zero]
  rw [hF'0]

lemma mollify_fderiv_coord {w : Space → Space} (hw : LocallySquareIntegrable w) (n : ℕ)
    (x : Space) (j k : Fin 3) :
    let ψ : Test := mkTest (fun z => mollKernel n (x - z))
      ((mollKernel_contDiff n).comp (contDiff_const.sub contDiff_id))
      ((mollKernel_hasCompactSupport n).comp_homeomorph (Homeomorph.subLeft x))
    (fderiv ℝ (mollify n w) x (eVec j)) k = -(∫ z, (w z) k * testPartial j ψ z) := by
  intro ψ
  rw [mollify_fderiv_coord_eq hw n x j k, ← integral_neg]
  congr 1; ext z
  have hψ_fun : (⇑ψ : Space → ℝ) = fun u => mollKernel n (x - u) := by
    ext u; exact mkTest_apply _ _ _ u
  have hderiv_ψ : testPartial j ψ z = -(fderiv ℝ (mollKernel n) (x - z) (eVec j)) := by
    have h1 : HasFDerivAt (mollKernel n) (fderiv ℝ (mollKernel n) (x - z)) (x - z) :=
      ((mollKernel_contDiff n).differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt (fun u : Space => x - u) (-ContinuousLinearMap.id ℝ Space) z := by
      have hsub := (hasFDerivAt_const (𝕜 := ℝ) (E := Space) x z).sub
        (hasFDerivAt_id (𝕜 := ℝ) (E := Space) z)
      rw [zero_sub] at hsub
      exact hsub
    have h3 : HasFDerivAt (fun u : Space => mollKernel n (x - u))
        ((fderiv ℝ (mollKernel n) (x - z)).comp (-ContinuousLinearMap.id ℝ Space)) z :=
      h1.comp z h2
    simp only [testPartial, hψ_fun, h3.fderiv]
    simp [eVec]
  rw [hderiv_ψ]
  ring

lemma mollify_curl_free {w : Space → Space} (hw : LocallySquareIntegrable w)
    (hcurl : HasWeakCurl w 0) (n : ℕ) (x : Space) (j k : Fin 3) :
    (fderiv ℝ (mollify n w) x (eVec j)) k = (fderiv ℝ (mollify n w) x (eVec k)) j := by
  let ψ : Test := mkTest (fun z => mollKernel n (x - z))
    ((mollKernel_contDiff n).comp (contDiff_const.sub contDiff_id))
    ((mollKernel_hasCompactSupport n).comp_homeomorph (Homeomorph.subLeft x))
  have h1 := mollify_fderiv_coord hw n x j k
  have h2 := mollify_fderiv_coord hw n x k j
  dsimp only at h1 h2
  rw [h1, h2]
  have h0 : ∀ i : Fin 3,
      ∫ z, ((w z) (i + 1) * testPartial (i + 2) ψ z - (w z) (i + 2) * testPartial (i + 1) ψ z) = 0 := by
    intro i
    have hc := hcurl ψ i
    have hzero : ∫ z, ((0 : Lp Space 2 (volume : Measure Space)) z) i * ψ z = 0 := by
      have : (fun z => ((0 : Lp Space 2 (volume : Measure Space)) z) i * ψ z) =ᵐ[volume]
          fun _ => (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero Space 2 volume] with z hz
        simp [hz]
      rw [integral_congr_ae this, integral_zero]
    linarith
  have heq : ∀ i : Fin 3,
      ∫ z, (w z) (i + 1) * testPartial (i + 2) ψ z =
      ∫ z, (w z) (i + 2) * testPartial (i + 1) ψ z := by
    intro i
    have hi1 : Integrable (fun z => (w z) (i + 1) * testPartial (i + 2) ψ z) volume :=
      lsi_coord_mul_test_integrable hw (i + 1) (testPartialTest (i + 2) ψ)
    have hi2 : Integrable (fun z => (w z) (i + 2) * testPartial (i + 1) ψ z) volume :=
      lsi_coord_mul_test_integrable hw (i + 2) (testPartialTest (i + 1) ψ)
    have hsub := h0 i
    rw [integral_sub hi1 hi2] at hsub
    linarith
  fin_cases j <;> fin_cases k
  · rfl
  · exact congr_arg Neg.neg (heq 2).symm
  · exact congr_arg Neg.neg (heq 1)
  · exact congr_arg Neg.neg (heq 2)
  · rfl
  · exact congr_arg Neg.neg (heq 0).symm
  · exact congr_arg Neg.neg (heq 1).symm
  · exact congr_arg Neg.neg (heq 0)
  · rfl

-- Step 3.3: L² bounds for avgPoincare and L² convergence of mollify

lemma lintegral_comp_affine {f : Space → ENNReal} (hf : AEMeasurable f volume)
    {c : ℝ} (hc : c ≠ 0) (a : Space) :
    ∫⁻ x : Space, f (a + c • x) = ENNReal.ofReal (|c⁻¹| ^ 3) * ∫⁻ z : Space, f z := by
  have hmeas_smul : Measurable (fun x : Space => c • x) := measurable_const_smul c
  have hmap : Measure.map (fun x : Space => c • x) (volume : Measure Space) =
      ENNReal.ofReal (|c⁻¹| ^ 3) • (volume : Measure Space) := by
    have h := Measure.map_addHaar_smul (volume : Measure Space) hc
    simpa [finrank_euclideanSpace_fin] using h
  have hf_add : AEMeasurable (fun y : Space => f (a + y)) (Measure.map (fun x : Space => c • x) volume) := by
    rw [hmap]
    exact (hf.comp_quasiMeasurePreserving (measurePreserving_add_left volume a).quasiMeasurePreserving).smul_measure _
  have h1 := lintegral_map' hf_add hmeas_smul.aemeasurable
  rw [hmap, lintegral_smul_measure] at h1
  simpa [lintegral_add_left_eq_self] using h1.symm

lemma ofReal_norm_integral_le_lintegral {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : α → F) :
    ENNReal.ofReal ‖∫ x, f x ∂μ‖ ≤ ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ := by
  simpa [ofReal_norm] using enorm_integral_le_lintegral_enorm f

lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.1.aemeasurable.ennreal_ofReal hg.1.aemeasurable.ennreal_ofReal
  simp only [Pi.mul_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h1
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hL : ENNReal.ofReal (∫ x, f x * g x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hfg
      (Eventually.of_forall fun x => mul_nonneg (hf0 x) (hg0 x))]
    exact lintegral_congr fun x => ENNReal.ofReal_mul (hf0 x)
  have hf_sq : Integrable (fun x => f x ^ 2) μ :=
    hf.norm.integrable_sq.congr (Eventually.of_forall fun x => by simp)
  have hg_sq : Integrable (fun x => g x ^ 2) μ :=
    hg.norm.integrable_sq.congr (Eventually.of_forall fun x => by simp)
  have hf_eq : (∫⁻ x, ENNReal.ofReal (f x) ^ 2 ∂μ) = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_sq (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lintegral_congr fun x => (ENNReal.ofReal_pow (hf0 x) 2).symm
  have hg_eq : (∫⁻ x, ENNReal.ofReal (g x) ^ 2 ∂μ) = ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_sq (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lintegral_congr fun x => (ENNReal.ofReal_pow (hg0 x) 2).symm
  rw [← hL, hf_eq, hg_eq,
    show (1 : ℝ) / ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp h1

lemma lintegral_sq_le_mul_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ENNReal} (hg : AEMeasurable g μ) :
    (∫⁻ x, g x ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun _ => (1 : ENNReal)) aemeasurable_const hg
  have h2 : ∫⁻ x, g x ∂μ ≤ (μ Set.univ) ^ ((1 : ℝ) / 2) * (∫⁻ x, g x ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
    simpa [Pi.mul_apply, ENNReal.rpow_two] using h
  calc (∫⁻ x, g x ∂μ) ^ 2
      ≤ ((μ Set.univ) ^ ((1 : ℝ) / 2) * (∫⁻ x, g x ^ 2 ∂μ) ^ ((1 : ℝ) / 2)) ^ 2 := by
        gcongr
    _ = ((μ Set.univ) ^ ((1 : ℝ) / 2)) ^ 2 * ((∫⁻ x, g x ^ 2 ∂μ) ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [mul_pow]
    _ = μ Set.univ * ∫⁻ x, g x ^ 2 ∂μ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

lemma avgPoincare_l2_bound (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Space → Space}, LocallySquareIntegrable u →
      MemLp (avgPoincare u) 2 (volume.restrict (closedBall 0 R)) ∧
      (∫ x in closedBall (0 : Space) R, ‖avgPoincare u x‖ ^ 2) ≤
        C * (∫ z in closedBall (0 : Space) R, ‖u z‖ ^ 2) ∧
      (∀ᵐ x ∂(volume.restrict (closedBall (0 : Space) R)),
        Integrable (Function.uncurry fun (y : Space) (t : ℝ) =>
          χ0 y * inner ℝ (u (y + t • (x - y))) (x - y))
          (volume.prod (volume.restrict (Ioc (0 : ℝ) 1)))) := by
  obtain ⟨C0, hC0⟩ := bump0.continuous_normed.bounded_above_of_compact_support
    (bump0.hasCompactSupport_normed (μ := volume))
  have hC0_nonneg : 0 ≤ C0 := le_trans (norm_nonneg _) (hC0 0)
  have hχ0_le : ∀ y, χ0 y ≤ C0 := fun y => by
    have := hC0 y
    rwa [Real.norm_of_nonneg (bump0.nonneg_normed y)] at this
  let V : ℝ := (volume (closedBall (0 : Space) R)).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  let K1 : ℝ := 2 * (4 * C0 * (R + 1)) ^ 2 * V ^ 2
  let K2 : ℝ := 2 * (2 * (R + 1) ^ 2)
  refine ⟨K1 + K2, by positivity, ?_⟩
  intro u hu
  let BR : Set Space := closedBall (0 : Space) R
  have hBR_meas : MeasurableSet BR := measurableSet_closedBall
  have hBR_lt : volume BR < ⊤ := (isCompact_closedBall (0 : Space) R).measure_lt_top
  have hBR_fin : IsFiniteMeasure (volume.restrict BR) := ⟨by rw [Measure.restrict_apply_univ]; exact hBR_lt⟩
  let uR : Space → Space := BR.indicator u
  have huR_memLp : MemLp uR 2 volume :=
    (memLp_indicator_iff_restrict hBR_meas).mpr (hu BR (isCompact_closedBall 0 R))
  have huR_int : Integrable uR volume :=
    (integrable_indicator_iff hBR_meas).mpr ((hu BR (isCompact_closedBall 0 R)).integrable one_le_two)
  have hconv_mem : ∀ {x y : Space} {t : ℝ}, x ∈ BR → y ∈ closedBall (0 : Space) 1 → t ∈ Ioc (0 : ℝ) 1 →
      y + t • (x - y) ∈ BR := by
    intro x y t hx hy ht
    rw [mem_closedBall, dist_zero_right] at hx hy ⊢
    have heq : y + t • (x - y) = (1 - t) • y + t • x := by module
    rw [heq]
    calc ‖(1 - t) • y + t • x‖ ≤ ‖(1 - t) • y‖ + ‖t • x‖ := norm_add_le _ _
      _ = (1 - t) * ‖y‖ + t * ‖x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
            Real.norm_of_nonneg ht.1.le]
      _ ≤ (1 - t) * 1 + t * R := by
          gcongr
          · linarith [ht.2]
          · exact ht.1.le
      _ ≤ (1 - t) * R + t * R := by
          have : 0 ≤ 1 - t := by linarith [ht.2]
          nlinarith
      _ = R := by ring
  have hxy_bound : ∀ {x y : Space}, x ∈ BR → y ∈ closedBall (0 : Space) 1 → ‖x - y‖ ≤ R + 1 := by
    intro x y hx hy
    rw [mem_closedBall, dist_zero_right] at hx hy
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ R + 1 := by linarith
  -- Strongly measurable representative v of uR and measurable null set N
  let v : Space → Space := huR_memLp.1.mk uR
  have hv_meas : StronglyMeasurable v := huR_memLp.1.stronglyMeasurable_mk
  have hv_ae : uR =ᵐ[volume] v := huR_memLp.1.ae_eq_mk
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hv_ae
  let μ01 : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let μ1 : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (1 / 2))
  let μ2 : Measure ℝ := volume.restrict (Ioc (1 / 2 : ℝ) 1)
  have hμ01_split : μ01 = μ1 + μ2 := by
    have hunion : Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) 1 := by
      ext t; constructor
      · rintro ⟨h1, h2⟩; rcases le_or_gt t (1 / 2) with ht | ht
        · exact Or.inl ⟨h1, ht⟩
        · exact Or.inr ⟨ht, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioc (1 / 2 : ℝ) 1) :=
      Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
    rw [show μ01 = volume.restrict (Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) 1) by rw [← hunion],
      Measure.restrict_union hdisj measurableSet_Ioc]
  -- Null-set invariance on (x, y, t)
  have hae_N : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ y ∂(volume : Measure Space),
      ∀ᵐ t ∂μ01, y + t • (x - y) ∉ N := by
    let S : Set (Space × (Space × ℝ)) := {q | q.2.1 + q.2.2 • (q.1 - q.2.1) ∈ N}
    have hS_meas : MeasurableSet S := hN_meas.preimage (by fun_prop)
    have hS_zero : (volume.prod (volume.prod μ01)) S = 0 := by
      rw [Measure.prod_apply hS_meas]
      -- Swap to integrate over x inside (y, t)
      have hswap : ∫⁻ x : Space, (volume.prod μ01) (Prod.mk x ⁻¹' S) =
          ∫⁻ p : Space × ℝ, volume {x : Space | p.1 + p.2 • (x - p.1) ∈ N} ∂(volume.prod μ01) := by
        have h1 : ∀ x : Space, (volume.prod μ01) (Prod.mk x ⁻¹' S) =
            ∫⁻ p : Space × ℝ, S.indicator 1 (x, p) ∂(volume.prod μ01) := fun x => by
          rw [← lintegral_indicator_one (hS_meas.preimage measurable_prodMk_left)]
          rfl
        have h2 : ∀ p : Space × ℝ, volume {x : Space | p.1 + p.2 • (x - p.1) ∈ N} =
            ∫⁻ x : Space, S.indicator 1 (x, p) := fun p => by
          have heq : {x : Space | p.1 + p.2 • (x - p.1) ∈ N} = (fun x => (x, p)) ⁻¹' S := rfl
          rw [heq, ← lintegral_indicator_one (hS_meas.preimage measurable_prodMk_right)]
          rfl
        simp_rw [h1, h2]
        exact lintegral_lintegral_swap (measurable_const.indicator hS_meas).aemeasurable
      rw [hswap]
      have hinner : ∀ᵐ p ∂((volume : Measure Space).prod μ01), volume {x : Space | p.1 + p.2 • (x - p.1) ∈ N} = 0 := by
        have ht_pos : ∀ᵐ (p : Space × ℝ) ∂((volume : Measure Space).prod μ01), 0 < p.2 := by
          have : ∀ᵐ t ∂μ01, (0 : ℝ) < t := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using ht.1
          exact Measure.quasiMeasurePreserving_snd.ae this
        filter_upwards [ht_pos] with p hp
        have haff := lintegral_comp_affine (f := N.indicator 1)
          (measurable_const.indicator hN_meas).aemeasurable hp.ne' ((1 - p.2) • p.1)
        have hlhs : volume {x : Space | p.1 + p.2 • (x - p.1) ∈ N} =
            ∫⁻ x : Space, N.indicator 1 ((1 - p.2) • p.1 + p.2 • x) := by
          have heq : (fun x : Space => N.indicator (1 : Space → ENNReal) ((1 - p.2) • p.1 + p.2 • x)) =
              {x : Space | p.1 + p.2 • (x - p.1) ∈ N}.indicator 1 := by
            ext x
            have hmod : (1 - p.2) • p.1 + p.2 • x = p.1 + p.2 • (x - p.1) := by module
            rw [hmod]
            by_cases hx : p.1 + p.2 • (x - p.1) ∈ N <;> simp [hx]
          have hmeas_pre : MeasurableSet {x : Space | p.1 + p.2 • (x - p.1) ∈ N} :=
            hN_meas.preimage (by fun_prop : Measurable fun x : Space => p.1 + p.2 • (x - p.1))
          rw [heq, lintegral_indicator_one hmeas_pre]
        rw [hlhs, haff, lintegral_indicator_one hN_meas, hN_vol, mul_zero]
      exact lintegral_eq_zero_iff' (by
        have : (fun p : Space × ℝ => volume {x : Space | p.1 + p.2 • (x - p.1) ∈ N}) =
            fun p => ∫⁻ x : Space, S.indicator 1 (x, p) := by
          ext p
          have heq : {x : Space | p.1 + p.2 • (x - p.1) ∈ N} = (fun x => (x, p)) ⁻¹' S := rfl
          rw [heq, ← lintegral_indicator_one (hS_meas.preimage measurable_prodMk_right)]
          rfl
        rw [this]
        exact (measurable_const.indicator hS_meas).lintegral_prod_left'.aemeasurable) |>.mpr hinner
    have hae1 : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ p ∂(volume.prod μ01), (x, p) ∉ S :=
      Measure.ae_prod_iff_ae_ae hS_meas.compl |>.mp (by
        rw [ae_iff]; convert hS_zero using 1; congr 1; ext q; simp)
    filter_upwards [hae1] with x hx
    exact (Measure.ae_prod_iff_ae_ae (hS_meas.preimage measurable_prodMk_left).compl).mp hx
  -- Measurable integrand with v
  let g : Space → Space × ℝ → ℝ := fun x p => χ0 p.1 * inner ℝ (v (p.1 + p.2 • (x - p.1))) (x - p.1)
  have hg_meas : StronglyMeasurable (Function.uncurry g) := by
    have h1 : Measurable (fun q : Space × (Space × ℝ) => q.2.1 + q.2.2 • (q.1 - q.2.1)) := by fun_prop
    have h2 : StronglyMeasurable (fun q : Space × (Space × ℝ) => v (q.2.1 + q.2.2 • (q.1 - q.2.1))) :=
      hv_meas.comp_measurable h1
    have h3 : StronglyMeasurable (fun q : Space × (Space × ℝ) => q.1 - q.2.1) :=
      (by fun_prop : Continuous fun q : Space × (Space × ℝ) => q.1 - q.2.1).stronglyMeasurable
    have h4 : StronglyMeasurable (fun q : Space × (Space × ℝ) => χ0 q.2.1) :=
      (bump0.continuous_normed.comp (continuous_fst.comp continuous_snd)).stronglyMeasurable
    exact h4.mul (h2.inner h3)
  have hg_bound : ∀ x ∈ BR, ∀ y t, ‖g x (y, t)‖ ≤ χ0 y * (R + 1) * ‖v (y + t • (x - y))‖ := by
    intro x hx y t
    by_cases hy : y ∈ closedBall (0 : Space) 1
    · dsimp only [g, χ0]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump0.nonneg_normed y)]
      calc bump0.normed volume y * |inner ℝ (v (y + t • (x - y))) (x - y)|
          ≤ bump0.normed volume y * (‖v (y + t • (x - y))‖ * ‖x - y‖) := by
            gcongr; exact bump0.nonneg_normed y; exact abs_real_inner_le_norm _ _
        _ ≤ bump0.normed volume y * (‖v (y + t • (x - y))‖ * (R + 1)) := by
            gcongr; exact bump0.nonneg_normed y; exact hxy_bound hx hy
        _ = bump0.normed volume y * (R + 1) * ‖v (y + t • (x - y))‖ := by ring
    · have h0 : χ0 y = 0 := by
        by_contra hne
        exact hy (by rw [show (1 : ℝ) = bump0.rOut from rfl, ← bump0.tsupport_normed_eq (μ := volume)]; exact subset_tsupport _ hne)
      simp [g, h0]
  have hv_l1 : ∫⁻ z : Space, ENNReal.ofReal ‖v z‖ = ∫⁻ z : Space, ENNReal.ofReal ‖uR z‖ :=
    lintegral_congr_ae (hv_ae.symm.mono fun z hz => by dsimp only; rw [hz])
  have hv_l2 : ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2) = ∫⁻ z : Space, ENNReal.ofReal (‖uR z‖ ^ 2) :=
    lintegral_congr_ae (hv_ae.symm.mono fun z hz => by dsimp only; rw [hz])
  have hv_l2_fin : ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2) < ⊤ := by
    rw [hv_l2]
    have hsq : Integrable (fun z => ‖uR z‖ ^ 2) volume := huR_memLp.norm.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hv_l1_le : (∫⁻ z : Space, ENNReal.ofReal ‖v z‖) ^ 2 ≤
      ENNReal.ofReal V * ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2) := by
    rw [hv_l1, hv_l2]
    have h1 : ∫⁻ z : Space, ENNReal.ofReal ‖uR z‖ = ∫⁻ z in BR, ENNReal.ofReal ‖u z‖ := by
      have : (fun z : Space => ENNReal.ofReal ‖uR z‖) = BR.indicator (fun z => ENNReal.ofReal ‖u z‖) := by
        ext z; by_cases hz : z ∈ BR <;> simp [uR, hz]
      rw [this, lintegral_indicator hBR_meas]
    have h2 : ∫⁻ z : Space, ENNReal.ofReal (‖uR z‖ ^ 2) = ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2) := by
      have : (fun z : Space => ENNReal.ofReal (‖uR z‖ ^ 2)) = BR.indicator (fun z => ENNReal.ofReal (‖u z‖ ^ 2)) := by
        ext z; by_cases hz : z ∈ BR <;> simp [uR, hz]
      rw [this, lintegral_indicator hBR_meas]
    rw [h1, h2]
    have hcs := lintegral_sq_le_mul_lintegral (μ := volume.restrict BR)
      (g := fun z => ENNReal.ofReal ‖u z‖) ((hu BR (isCompact_closedBall 0 R)).1.norm.aemeasurable.ennreal_ofReal)
    rw [Measure.restrict_apply_univ] at hcs
    have hV_eq : volume BR = ENNReal.ofReal V := (ENNReal.ofReal_toReal hBR_lt.ne).symm
    rw [hV_eq] at hcs
    have heq2 : (∫⁻ z in BR, ENNReal.ofReal ‖u z‖ ^ 2) = ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2) :=
      lintegral_congr fun z => (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
    rwa [heq2] at hcs
  let I1 : Space → ENNReal := fun x =>
    ∫⁻ p : Space × ℝ, ENNReal.ofReal ‖g x p‖ ∂(volume.prod μ1)
  have hI1_bound : ∀ x ∈ BR,
      I1 x ≤ ENNReal.ofReal (4 * C0 * (R + 1)) * ∫⁻ z : Space, ENNReal.ofReal ‖v z‖ := by
    intro x hx
    have hgx_meas : Measurable (fun p : Space × ℝ => ENNReal.ofReal ‖g x p‖) :=
      (hg_meas.comp_measurable measurable_prodMk_left).norm.measurable.ennreal_ofReal
    have hle1 : I1 x ≤ ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ∫⁻ y : Space,
        ENNReal.ofReal (C0 * (R + 1) * ‖v (y + t • (x - y))‖) := by
      dsimp only [I1]
      rw [MeasureTheory.lintegral_prod_symm _ hgx_meas.aemeasurable]
      refine lintegral_mono fun t => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
      calc ‖g x (y, t)‖ ≤ χ0 y * (R + 1) * ‖v (y + t • (x - y))‖ := hg_bound x hx y t
        _ ≤ C0 * (R + 1) * ‖v (y + t • (x - y))‖ := by gcongr; exact hχ0_le y
    refine hle1.trans ?_
    have hinner : ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
        ∫⁻ y : Space, ENNReal.ofReal (C0 * (R + 1) * ‖v (y + t • (x - y))‖) ≤
          ENNReal.ofReal (8 * C0 * (R + 1)) * ∫⁻ z : Space, ENNReal.ofReal ‖v z‖ := by
      intro t ht
      have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
      have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
      have haff := lintegral_comp_affine (f := fun z => ENNReal.ofReal ‖v z‖)
        hv_meas.norm.measurable.ennreal_ofReal.aemeasurable h1mt (t • x)
      have heq : (fun y : Space => ENNReal.ofReal (C0 * (R + 1) * ‖v (y + t • (x - y))‖)) =
          fun y => ENNReal.ofReal (C0 * (R + 1)) * ENNReal.ofReal ‖v (t • x + (1 - t) • y)‖ := by
        ext y
        have hmod : y + t • (x - y) = t • x + (1 - t) • y := by module
        rw [hmod, ENNReal.ofReal_mul (by positivity)]
      rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, haff, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      have hinv : |(1 - t)⁻¹| ≤ 2 := by
        rw [abs_of_pos (inv_pos.mpr h1mt_pos)]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith [ht.2])
      have hpow : |(1 - t)⁻¹| ^ 3 ≤ 8 := by
        calc |(1 - t)⁻¹| ^ 3 ≤ 2 ^ 3 := by gcongr
          _ = 8 := by norm_num
      have hcoef : C0 * (R + 1) * |(1 - t)⁻¹| ^ 3 ≤ 8 * C0 * (R + 1) := by
        rw [show 8 * C0 * (R + 1) = C0 * (R + 1) * 8 by ring]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      gcongr
    calc ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ∫⁻ y : Space, ENNReal.ofReal (C0 * (R + 1) * ‖v (y + t • (x - y))‖)
        ≤ ∫⁻ _t in Ioc (0 : ℝ) (1 / 2), (ENNReal.ofReal (8 * C0 * (R + 1)) * ∫⁻ z, ENNReal.ofReal ‖v z‖) :=
          setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hinner)
      _ = ENNReal.ofReal (8 * C0 * (R + 1)) * (∫⁻ z, ENNReal.ofReal ‖v z‖) * volume (Ioc (0 : ℝ) (1 / 2)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (4 * C0 * (R + 1)) * ∫⁻ z, ENNReal.ofReal ‖v z‖ := by
          rw [Real.volume_Ioc, sub_zero, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  let I2 : Space → ENNReal := fun x =>
    ∫⁻ p : Space × ℝ, ENNReal.ofReal ‖g x p‖ ∂(volume.prod μ2)
  have hI2_l2 : ∫⁻ x in BR, I2 x ^ 2 ≤
      ENNReal.ofReal (2 * (R + 1) ^ 2) * ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2) := by
    let νY : Measure Space := volume.withDensity (fun y => ENNReal.ofReal (χ0 y))
    have hνY_univ : νY Set.univ = 1 := by
      dsimp only [νY, χ0]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (bump0.integrable_normed (μ := volume))
          (Eventually.of_forall bump0.nonneg_normed),
        bump0.integral_normed, ENNReal.ofReal_one]
    have hνY_fin : IsFiniteMeasure νY := ⟨by rw [hνY_univ]; exact ENNReal.one_lt_top⟩
    have hμ2_univ : μ2 Set.univ = ENNReal.ofReal (1 / 2) := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num
    have hμ2_fin : IsFiniteMeasure μ2 := ⟨by rw [hμ2_univ]; exact ENNReal.ofReal_lt_top⟩
    let ν : Measure (Space × ℝ) := νY.prod μ2
    have hν_univ : ν Set.univ = ENNReal.ofReal (1 / 2) := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, hνY_univ, hμ2_univ, one_mul]
    have hI2_pt : ∀ x ∈ BR, I2 x ^ 2 ≤
        ENNReal.ofReal ((1 / 2) * (R + 1) ^ 2) *
          ∫⁻ p : Space × ℝ, ENNReal.ofReal (‖v (p.1 + p.2 • (x - p.1))‖ ^ 2) ∂ν := by
      intro x hx
      have hgx_meas : Measurable (fun p : Space × ℝ => ENNReal.ofReal ‖g x p‖) :=
        (hg_meas.comp_measurable measurable_prodMk_left).norm.measurable.ennreal_ofReal
      have h1 : I2 x ≤ ENNReal.ofReal (R + 1) *
          ∫⁻ p : Space × ℝ, ENNReal.ofReal ‖v (p.1 + p.2 • (x - p.1))‖ ∂ν := by
        dsimp only [I2]
        rw [MeasureTheory.lintegral_prod _ hgx_meas.aemeasurable]
        have h2 : ∫⁻ y : Space, ∫⁻ t : ℝ, ENNReal.ofReal ‖g x (y, t)‖ ∂μ2 ≤
            ∫⁻ y : Space, ENNReal.ofReal (χ0 y) * (ENNReal.ofReal (R + 1) *
              ∫⁻ t : ℝ, ENNReal.ofReal ‖v (y + t • (x - y))‖ ∂μ2) := by
          refine lintegral_mono fun y => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun t => ?_
          dsimp only [χ0]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (bump0.nonneg_normed y),
            ← ENNReal.ofReal_mul (mul_nonneg (bump0.nonneg_normed y) (by linarith))]
          exact ENNReal.ofReal_le_ofReal (hg_bound x hx y t)
        refine h2.trans (le_of_eq ?_)
        have h3 : ∫⁻ y : Space, ENNReal.ofReal (χ0 y) * (ENNReal.ofReal (R + 1) *
              ∫⁻ t : ℝ, ENNReal.ofReal ‖v (y + t • (x - y))‖ ∂μ2) =
            ENNReal.ofReal (R + 1) * ∫⁻ y : Space,
              (∫⁻ t : ℝ, ENNReal.ofReal ‖v (y + t • (x - y))‖ ∂μ2) ∂νY := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hmeas_inner : Measurable (fun y : Space => ∫⁻ t : ℝ, ENNReal.ofReal ‖v (y + t • (x - y))‖ ∂μ2) :=
            (hv_meas.norm.measurable.ennreal_ofReal.comp (by fun_prop : Measurable fun p : Space × ℝ => p.1 + p.2 • (x - p.1))).lintegral_prod_right'
          dsimp only [νY, χ0]
          exact (lintegral_withDensity_eq_lintegral_mul volume
            bump0.continuous_normed.measurable.ennreal_ofReal (measurable_const.mul hmeas_inner)).symm
        have hvp : Measurable (fun p : Space × ℝ => ENNReal.ofReal ‖v (p.1 + p.2 • (x - p.1))‖) :=
          hv_meas.norm.measurable.ennreal_ofReal.comp (by fun_prop : Measurable fun p : Space × ℝ => p.1 + p.2 • (x - p.1))
        rw [h3, MeasureTheory.lintegral_prod _ hvp.aemeasurable]
      have hcs := lintegral_sq_le_mul_lintegral (μ := ν)
        (g := fun p : Space × ℝ => ENNReal.ofReal ‖v (p.1 + p.2 • (x - p.1))‖)
        (hv_meas.norm.measurable.ennreal_ofReal.comp (by fun_prop : Measurable fun p : Space × ℝ => p.1 + p.2 • (x - p.1))).aemeasurable
      rw [hν_univ] at hcs
      calc I2 x ^ 2 ≤ (ENNReal.ofReal (R + 1) *
              ∫⁻ p : Space × ℝ, ENNReal.ofReal ‖v (p.1 + p.2 • (x - p.1))‖ ∂ν) ^ 2 := by gcongr
        _ = ENNReal.ofReal ((R + 1) ^ 2) *
              (∫⁻ p : Space × ℝ, ENNReal.ofReal ‖v (p.1 + p.2 • (x - p.1))‖ ∂ν) ^ 2 := by
            rw [mul_pow, ENNReal.ofReal_pow (by linarith) 2]
        _ ≤ ENNReal.ofReal ((R + 1) ^ 2) * (ENNReal.ofReal (1 / 2) *
              ∫⁻ p : Space × ℝ, (ENNReal.ofReal ‖v (p.1 + p.2 • (x - p.1))‖) ^ 2 ∂ν) := by gcongr
        _ = ENNReal.ofReal ((1 / 2) * (R + 1) ^ 2) *
              ∫⁻ p : Space × ℝ, ENNReal.ofReal (‖v (p.1 + p.2 • (x - p.1))‖ ^ 2) ∂ν := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm ((R + 1) ^ 2)]
            congr 1; exact lintegral_congr fun p => (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
    have hmeas_v2 : Measurable (fun q : Space × (Space × ℝ) =>
        ENNReal.ofReal (‖v (q.2.1 + q.2.2 • (q.1 - q.2.1))‖ ^ 2)) :=
      (hv_meas.norm.measurable.pow_const 2).ennreal_ofReal.comp (by fun_prop)
    have hI2_meas : Measurable (fun x : Space => I2 x) :=
      (hg_meas.norm.measurable.ennreal_ofReal).lintegral_prod_right'
    calc ∫⁻ x in BR, I2 x ^ 2
        ≤ ∫⁻ x in BR, ENNReal.ofReal ((1 / 2) * (R + 1) ^ 2) *
            ∫⁻ p : Space × ℝ, ENNReal.ofReal (‖v (p.1 + p.2 • (x - p.1))‖ ^ 2) ∂ν :=
          setLIntegral_mono_ae (aemeasurable_const.mul hmeas_v2.lintegral_prod_right'.aemeasurable)
            (Eventually.of_forall hI2_pt)
      _ ≤ ∫⁻ x : Space, ENNReal.ofReal ((1 / 2) * (R + 1) ^ 2) *
            ∫⁻ p : Space × ℝ, ENNReal.ofReal (‖v (p.1 + p.2 • (x - p.1))‖ ^ 2) ∂ν :=
          setLIntegral_le_lintegral BR _
      _ = ENNReal.ofReal ((1 / 2) * (R + 1) ^ 2) *
            ∫⁻ p : Space × ℝ, (∫⁻ x : Space, ENNReal.ofReal (‖v (p.1 + p.2 • (x - p.1))‖ ^ 2)) ∂ν := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_lintegral_swap hmeas_v2.aemeasurable]
      _ ≤ ENNReal.ofReal ((1 / 2) * (R + 1) ^ 2) *
            ∫⁻ _p : Space × ℝ, (ENNReal.ofReal 8 * ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2)) ∂ν := by
          have hinner_le : ∫⁻ p : Space × ℝ, (∫⁻ x : Space, ENNReal.ofReal (‖v (p.1 + p.2 • (x - p.1))‖ ^ 2)) ∂ν ≤
              ∫⁻ _p : Space × ℝ, (ENNReal.ofReal 8 * ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2)) ∂ν := by
            refine lintegral_mono_ae ?_
            have ht_gt : ∀ᵐ p ∂ν, (1 / 2 : ℝ) < p.2 := by
              have : ∀ᵐ t ∂μ2, (1 / 2 : ℝ) < t := by
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using ht.1
              exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd this
            filter_upwards [ht_gt] with p hp
            have hp_pos : 0 < p.2 := by linarith
            have haff := lintegral_comp_affine (f := fun z => ENNReal.ofReal (‖v z‖ ^ 2))
              (hv_meas.norm.measurable.pow_const 2).ennreal_ofReal.aemeasurable hp_pos.ne' ((1 - p.2) • p.1)
            have heq : (fun x : Space => ENNReal.ofReal (‖v (p.1 + p.2 • (x - p.1))‖ ^ 2)) =
                fun x => ENNReal.ofReal (‖v ((1 - p.2) • p.1 + p.2 • x)‖ ^ 2) := by
              ext x
              have hmod : p.1 + p.2 • (x - p.1) = (1 - p.2) • p.1 + p.2 • x := by module
              rw [hmod]
            rw [heq, haff]
            gcongr
            have hinv : |p.2⁻¹| ≤ 2 := by
              rw [abs_of_pos (inv_pos.mpr hp_pos)]
              exact inv_le_of_inv_le₀ (by norm_num) (by linarith : (2 : ℝ)⁻¹ ≤ p.2)
            calc |p.2⁻¹| ^ 3 ≤ 2 ^ 3 := by gcongr
              _ = 8 := by norm_num
          gcongr
      _ = ENNReal.ofReal (2 * (R + 1) ^ 2) * ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2) := by
          rw [lintegral_const, hν_univ, mul_right_comm, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hI2_ae_fin : ∀ᵐ x ∂(volume.restrict BR), I2 x < ⊤ := by
    have hsq_fin : ∫⁻ x in BR, I2 x ^ 2 < ⊤ :=
      hI2_l2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_l2_fin)
    have hI2_meas : Measurable (fun x : Space => I2 x) :=
      (hg_meas.norm.measurable.ennreal_ofReal).lintegral_prod_right'
    have hsq_ae := ae_lt_top (hI2_meas.pow_const 2) hsq_fin.ne
    filter_upwards [hsq_ae] with x hx
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    simp [htop] at hx
  have hI1_fin : ∀ x ∈ BR, I1 x < ⊤ := fun x hx =>
    (hI1_bound x hx).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
      rw [hv_l1, ← ofReal_integral_eq_lintegral_ofReal huR_int.norm (Eventually.of_forall fun _ => norm_nonneg _)]
      exact ENNReal.ofReal_lt_top))
  have hg_int_ae : ∀ᵐ x ∂(volume.restrict BR), Integrable (g x) (volume.prod μ01) := by
    filter_upwards [ae_restrict_mem hBR_meas, hI2_ae_fin] with x hx h2fin
    refine ⟨(hg_meas.comp_measurable measurable_prodMk_left).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, hμ01_split, Measure.prod_add, lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨hI1_fin x hx, h2fin⟩
  have hu_eq_g_ae : ∀ᵐ x ∂(volume.restrict BR),
      (Function.uncurry fun (y : Space) (t : ℝ) => χ0 y * inner ℝ (u (y + t • (x - y))) (x - y))
        =ᵐ[volume.prod μ01] g x := by
    filter_upwards [ae_restrict_mem hBR_meas, ae_restrict_of_ae hae_N] with x hx hNx
    have hNprod : ∀ᵐ p ∂(volume.prod μ01), p.1 + p.2 • (x - p.1) ∉ N :=
      (Measure.ae_prod_iff_ae_ae (hN_meas.preimage (by fun_prop)).compl).mpr hNx
    have ht01 : ∀ᵐ p : Space × ℝ ∂(volume.prod μ01), p.2 ∈ Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hNprod, ht01] with p hpN hpt
    dsimp only [Function.uncurry, g]
    by_cases hy : p.1 ∈ closedBall (0 : Space) 1
    · have hmem : p.1 + p.2 • (x - p.1) ∈ BR := hconv_mem hx hy hpt
      have hvu : v (p.1 + p.2 • (x - p.1)) = u (p.1 + p.2 • (x - p.1)) := by
        have h1 : uR (p.1 + p.2 • (x - p.1)) = v (p.1 + p.2 • (x - p.1)) := by
          by_contra hne; exact hpN (hN_sub hne)
        rw [← h1]
        dsimp only [uR]
        exact indicator_of_mem hmem u
      rw [hvu]
    · have h0 : χ0 p.1 = 0 := by
        by_contra hne
        dsimp only [χ0] at hne
        exact hy (by rw [show (1 : ℝ) = bump0.rOut from rfl, ← bump0.tsupport_normed_eq (μ := volume)]; exact subset_tsupport _ hne)
      simp [h0]
  have hu_int_ae : ∀ᵐ x ∂(volume.restrict BR),
      Integrable (Function.uncurry fun (y : Space) (t : ℝ) =>
        χ0 y * inner ℝ (u (y + t • (x - y))) (x - y)) (volume.prod μ01) := by
    filter_upwards [hg_int_ae, hu_eq_g_ae] with x hgi heq
    exact hgi.congr heq.symm
  have havg_ae : avgPoincare u =ᵐ[volume.restrict BR] fun x => ∫ p, g x p ∂(volume.prod μ01) := by
    filter_upwards [hu_int_ae, hu_eq_g_ae] with x hui heq
    dsimp only [avgPoincare, rayPot]
    have h1 : (∫ y : Space, χ0 y * ∫ t in Ioc (0 : ℝ) 1, inner ℝ (u (y + t • (x - y))) (x - y)) =
        ∫ y : Space, ∫ t : ℝ, (Function.uncurry fun (y : Space) (t : ℝ) =>
          χ0 y * inner ℝ (u (y + t • (x - y))) (x - y)) (y, t) ∂μ01 := by
      congr 1; ext y; simp [Function.uncurry, integral_const_mul, μ01]
    rw [h1, ← integral_prod _ hui, integral_congr_ae heq]
  have havg_meas : AEStronglyMeasurable (avgPoincare u) (volume.restrict BR) :=
    (hg_meas.integral_prod_right'.aestronglyMeasurable).congr havg_ae.symm
  have havg_l2_lintegral : ∫⁻ x in BR, ENNReal.ofReal (‖avgPoincare u x‖ ^ 2) ≤
      ENNReal.ofReal (K1 + K2) * ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2) := by
    have hpt : ∀ᵐ x ∂(volume.restrict BR),
        ENNReal.ofReal (‖avgPoincare u x‖ ^ 2) ≤ 2 * I1 x ^ 2 + 2 * I2 x ^ 2 := by
      filter_upwards [havg_ae] with x hx
      rw [hx]
      have hnorm : ENNReal.ofReal ‖∫ p, g x p ∂(volume.prod μ01)‖ ≤ I1 x + I2 x := by
        calc ENNReal.ofReal ‖∫ p, g x p ∂(volume.prod μ01)‖
            ≤ ∫⁻ p, ENNReal.ofReal ‖g x p‖ ∂(volume.prod μ01) := ofReal_norm_integral_le_lintegral _
          _ = I1 x + I2 x := by rw [hμ01_split, Measure.prod_add, lintegral_add_measure]
      calc ENNReal.ofReal (‖∫ p, g x p ∂(volume.prod μ01)‖ ^ 2)
          = (ENNReal.ofReal ‖∫ p, g x p ∂(volume.prod μ01)‖) ^ 2 := ENNReal.ofReal_pow (norm_nonneg _) 2
        _ ≤ (I1 x + I2 x) ^ 2 := by gcongr
        _ ≤ 2 * I1 x ^ 2 + 2 * I2 x ^ 2 := by
            have hsq : ∀ a b : ENNReal, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
              intro a b
              rcases eq_or_ne a ⊤ with rfl | ha
              · simp
              rcases eq_or_ne b ⊤ with rfl | hb
              · simp
              lift a to NNReal using ha
              lift b to NNReal using hb
              norm_cast
              rw [← NNReal.coe_le_coe]
              push_cast
              nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
            exact hsq _ _
    have hI1_meas : Measurable (fun x : Space => I1 x) :=
      (hg_meas.norm.measurable.ennreal_ofReal).lintegral_prod_right'
    have hI1_l2 : ∫⁻ x in BR, 2 * I1 x ^ 2 ≤
        ENNReal.ofReal K1 * ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2) := by
      have hI1_sq : ∀ x ∈ BR, 2 * I1 x ^ 2 ≤
          ENNReal.ofReal (2 * (4 * C0 * (R + 1)) ^ 2 * V) * ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2) := by
        intro x hx
        calc 2 * I1 x ^ 2
            ≤ 2 * (ENNReal.ofReal (4 * C0 * (R + 1)) * ∫⁻ z : Space, ENNReal.ofReal ‖v z‖) ^ 2 := by
              gcongr; exact hI1_bound x hx
          _ = ENNReal.ofReal (2 * (4 * C0 * (R + 1)) ^ 2) * (∫⁻ z : Space, ENNReal.ofReal ‖v z‖) ^ 2 := by
              rw [mul_pow, ← mul_assoc]
              congr 1
              rw [← ENNReal.ofReal_pow (by positivity) 2,
                show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          _ ≤ ENNReal.ofReal (2 * (4 * C0 * (R + 1)) ^ 2) *
                (ENNReal.ofReal V * ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2)) := by gcongr
          _ = ENNReal.ofReal (2 * (4 * C0 * (R + 1)) ^ 2 * V) * ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hv_eq_BR : ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2) = ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2) := by
        rw [hv_l2]
        have : (fun z : Space => ENNReal.ofReal (‖uR z‖ ^ 2)) = BR.indicator (fun z => ENNReal.ofReal (‖u z‖ ^ 2)) := by
          ext z; by_cases hz : z ∈ BR <;> simp [uR, hz]
        rw [this, lintegral_indicator hBR_meas]
      calc ∫⁻ x in BR, 2 * I1 x ^ 2
          ≤ ∫⁻ _x in BR, ENNReal.ofReal (2 * (4 * C0 * (R + 1)) ^ 2 * V) *
              ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2) :=
            setLIntegral_mono_ae aemeasurable_const (Eventually.of_forall hI1_sq)
        _ = ENNReal.ofReal (2 * (4 * C0 * (R + 1)) ^ 2 * V) * (∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2)) *
              volume BR := by rw [setLIntegral_const]
        _ = ENNReal.ofReal K1 * ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2) := by
            rw [hv_eq_BR, show volume BR = ENNReal.ofReal V from (ENNReal.ofReal_toReal hBR_lt.ne).symm,
              mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; dsimp only [K1]; ring
    have hI2_l2' : ∫⁻ x in BR, 2 * I2 x ^ 2 ≤
        ENNReal.ofReal K2 * ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2) := by
      have hv_eq_BR : ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2) = ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2) := by
        rw [hv_l2]
        have : (fun z : Space => ENNReal.ofReal (‖uR z‖ ^ 2)) = BR.indicator (fun z => ENNReal.ofReal (‖u z‖ ^ 2)) := by
          ext z; by_cases hz : z ∈ BR <;> simp [uR, hz]
        rw [this, lintegral_indicator hBR_meas]
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      calc 2 * ∫⁻ x in BR, I2 x ^ 2
          ≤ 2 * (ENNReal.ofReal (2 * (R + 1) ^ 2) * ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2)) := by
            gcongr
        _ = ENNReal.ofReal K2 * ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2) := by
            rw [hv_eq_BR, ← mul_assoc]
            congr 1
            rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    calc ∫⁻ x in BR, ENNReal.ofReal (‖avgPoincare u x‖ ^ 2)
        ≤ ∫⁻ x in BR, (2 * I1 x ^ 2 + 2 * I2 x ^ 2) := lintegral_mono_ae hpt
      _ = (∫⁻ x in BR, 2 * I1 x ^ 2) + (∫⁻ x in BR, 2 * I2 x ^ 2) :=
          lintegral_add_left (measurable_const.mul (hI1_meas.pow_const 2)) _
      _ ≤ (ENNReal.ofReal K1 * ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2)) +
            (ENNReal.ofReal K2 * ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2)) := add_le_add hI1_l2 hI2_l2'
      _ = ENNReal.ofReal (K1 + K2) * ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hu_sq_int : IntegrableOn (fun z => ‖u z‖ ^ 2) BR volume :=
    (hu BR (isCompact_closedBall 0 R)).norm.integrable_sq
  have havg_sq_int : IntegrableOn (fun x => ‖avgPoincare u x‖ ^ 2) BR volume := by
    refine ⟨(havg_meas.norm.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ∫⁻ x in BR, ENNReal.ofReal (‖avgPoincare u x‖ ^ 2)
        ≤ ENNReal.ofReal (K1 + K2) * ∫⁻ z in BR, ENNReal.ofReal (‖u z‖ ^ 2) := havg_l2_lintegral
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
          rw [← ofReal_integral_eq_lintegral_ofReal hu_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_lt_top)
  refine ⟨(memLp_two_iff_integrable_sq_norm havg_meas).mpr havg_sq_int, ?_, hu_int_ae⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (setIntegral_nonneg hBR_meas fun _ _ => sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal havg_sq_int (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hu_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
  exact havg_l2_lintegral

-- Step 3.4: Young's inequality and L² convergence of mollify n w → w on closedBall 0 R
lemma mollify_l2_le {f : Space → Space} (hf : MemLp f 2 (volume : Measure Space)) (n : ℕ) :
    MemLp (mollify n f) 2 volume ∧ ∫ x, ‖mollify n f x‖ ^ 2 ≤ ∫ z, ‖f z‖ ^ 2 := by
  let ν : Measure Space := volume.withDensity (fun y => ENNReal.ofReal (mollKernel n y))
  have hν_univ : ν Set.univ = 1 := by
    dsimp only [ν, mollKernel]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((mollBump n).integrable_normed (μ := volume))
        (Eventually.of_forall (mollBump n).nonneg_normed),
      (mollBump n).integral_normed, ENNReal.ofReal_one]
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.one_lt_top⟩
  let v : Space → Space := hf.1.mk f
  have hv_meas : StronglyMeasurable v := hf.1.stronglyMeasurable_mk
  have hv_ae : f =ᵐ[volume] v := hf.1.ae_eq_mk
  have hmoll_eq : ∀ x, mollify n f x = ∫ y, mollKernel n y • v (x - y) := by
    intro x
    dsimp only [mollify, convolution_def]
    refine integral_congr_ae ?_
    have hshift : (fun y => f (x - y)) =ᵐ[volume] fun y => v (x - y) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hv_ae
    filter_upwards [hshift] with y hy
    simp [hy]
  have hpt : ∀ x, ENNReal.ofReal (‖mollify n f x‖ ^ 2) ≤
      ∫⁻ y : Space, ENNReal.ofReal (‖v (x - y)‖ ^ 2) ∂ν := by
    intro x
    rw [hmoll_eq x]
    have h1 : ENNReal.ofReal ‖∫ y, mollKernel n y • v (x - y)‖ ≤
        ∫⁻ y : Space, ENNReal.ofReal ‖v (x - y)‖ ∂ν := by
      calc ENNReal.ofReal ‖∫ y, mollKernel n y • v (x - y)‖
          ≤ ∫⁻ y : Space, ENNReal.ofReal ‖mollKernel n y • v (x - y)‖ :=
            ofReal_norm_integral_le_lintegral _
        _ = ∫⁻ y : Space, ENNReal.ofReal (mollKernel n y) * ENNReal.ofReal ‖v (x - y)‖ := by
            refine lintegral_congr fun y => ?_
            dsimp only [mollKernel]
            rw [norm_smul, Real.norm_of_nonneg ((mollBump n).nonneg_normed y),
              ENNReal.ofReal_mul ((mollBump n).nonneg_normed y)]
        _ = ∫⁻ y : Space, ENNReal.ofReal ‖v (x - y)‖ ∂ν :=
            (lintegral_withDensity_eq_lintegral_mul _ (mollBump n).continuous_normed.measurable.ennreal_ofReal
              (hv_meas.norm.measurable.ennreal_ofReal.comp (measurable_const.sub measurable_id))).symm
    have hcs := lintegral_sq_le_mul_lintegral (μ := ν)
      (g := fun y => ENNReal.ofReal ‖v (x - y)‖)
      (hv_meas.norm.measurable.ennreal_ofReal.comp (measurable_const.sub measurable_id)).aemeasurable
    rw [hν_univ, one_mul] at hcs
    calc ENNReal.ofReal (‖∫ y, mollKernel n y • v (x - y)‖ ^ 2)
        = (ENNReal.ofReal ‖∫ y, mollKernel n y • v (x - y)‖) ^ 2 := ENNReal.ofReal_pow (norm_nonneg _) 2
      _ ≤ (∫⁻ y : Space, ENNReal.ofReal ‖v (x - y)‖ ∂ν) ^ 2 := by gcongr
      _ ≤ ∫⁻ y : Space, (ENNReal.ofReal ‖v (x - y)‖) ^ 2 ∂ν := hcs
      _ = ∫⁻ y : Space, ENNReal.ofReal (‖v (x - y)‖ ^ 2) ∂ν :=
          lintegral_congr fun y => (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
  have hswap : ∫⁻ x : Space, ENNReal.ofReal (‖mollify n f x‖ ^ 2) ≤
      ∫⁻ z : Space, ENNReal.ofReal (‖f z‖ ^ 2) := by
    calc ∫⁻ x : Space, ENNReal.ofReal (‖mollify n f x‖ ^ 2)
        ≤ ∫⁻ x : Space, ∫⁻ y : Space, ENNReal.ofReal (‖v (x - y)‖ ^ 2) ∂ν := lintegral_mono hpt
      _ = ∫⁻ y : Space, (∫⁻ x : Space, ENNReal.ofReal (‖v (x - y)‖ ^ 2)) ∂ν :=
          lintegral_lintegral_swap ((hv_meas.norm.measurable.pow_const 2).ennreal_ofReal.comp
            (measurable_fst.sub measurable_snd)).aemeasurable
      _ = ∫⁻ _y : Space, (∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2)) ∂ν := by
          refine lintegral_congr fun y => lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (‖v z‖ ^ 2)) y
      _ = ∫⁻ z : Space, ENNReal.ofReal (‖v z‖ ^ 2) := by rw [lintegral_const, hν_univ, mul_one]
      _ = ∫⁻ z : Space, ENNReal.ofReal (‖f z‖ ^ 2) :=
          lintegral_congr_ae (hv_ae.symm.mono fun z hz => by dsimp only; rw [hz])
  have hcont : Continuous (mollify n f) := (mollify_contDiff (lsi_of_memLp hf) n).continuous
  have hf_sq : Integrable (fun z => ‖f z‖ ^ 2) volume := hf.norm.integrable_sq
  have hmoll_sq : Integrable (fun x => ‖mollify n f x‖ ^ 2) volume := by
    refine ⟨(hcont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ∫⁻ x, ENNReal.ofReal (‖mollify n f x‖ ^ 2)
        ≤ ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) := hswap
      _ < ⊤ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hf_sq (Eventually.of_forall fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hmoll_sq, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hmoll_sq (Eventually.of_forall fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hf_sq (Eventually.of_forall fun _ => sq_nonneg _)]
  exact hswap

lemma mollify_tendsto_l2 {w : Space → Space} (hw : LocallySquareIntegrable w) (R : ℝ) (hR : 1 ≤ R) :
    Tendsto (fun n => ∫ x in closedBall (0 : Space) R, ‖mollify n w x - w x‖ ^ 2) atTop (𝓝 0) := by
  let BR : Set Space := closedBall (0 : Space) R
  let BR1 : Set Space := closedBall (0 : Space) (R + 1)
  let wR : Space → Space := BR1.indicator w
  have hwR_memLp : MemLp wR 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_closedBall).mpr (hw BR1 (isCompact_closedBall 0 (R + 1)))
  have hmoll_eq_BR : ∀ (n : ℕ) (x : Space), x ∈ BR → mollify n w x = mollify n wR x := by
    intro n x hx
    dsimp only [mollify, convolution_def]
    congr 1; ext y
    by_cases hy : y ∈ ball (0 : Space) (1 / ((n : ℝ) + 1))
    · have hmem : x - y ∈ BR1 := by
        rw [mem_closedBall, dist_zero_right] at hx ⊢
        rw [mem_ball, dist_zero_right] at hy
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ ≤ R + 1 := by linarith
      simp [wR, hmem]
    · have h0 : mollKernel n y = 0 := by
        by_contra hne
        have hmem : y ∈ Function.support (mollKernel n) := hne
        rw [show mollKernel n = (mollBump n).normed volume from rfl,
          (mollBump n).support_normed_eq] at hmem
        exact hy hmem
      simp [h0]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let V : ℝ := (volume BR).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  let δ : ℝ := Real.sqrt ε / 4
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨g, hg_supp, hg_eLp, hg_cont, hg_memLp⟩ :=
    hwR_memLp.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hdiff_l2 : ∫ z, ‖wR z - g z‖ ^ 2 ≤ δ ^ 2 := by
    have hmem : MemLp (wR - g) 2 volume := hwR_memLp.sub hg_memLp
    have h2 : (∫⁻ z, ENNReal.ofReal (‖wR z - g z‖ ^ 2)) ≤ ENNReal.ofReal (δ ^ 2) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at hg_eLp
      simp only [ENNReal.toReal_ofNat, one_div] at hg_eLp
      have hpow : ((∫⁻ z, ‖wR z - g z‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) ≤ (ENNReal.ofReal δ) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hg_eLp (by norm_num)
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow hδ_pos.le] at hpow
      refine le_trans (le_of_eq ?_) hpow
      refine lintegral_congr fun z => ?_
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    have hmem_sq : Integrable (fun z => ‖wR z - g z‖ ^ 2) volume := hmem.norm.integrable_sq
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg δ),
      ofReal_integral_eq_lintegral_ofReal hmem_sq (Eventually.of_forall fun _ => sq_nonneg _)]
    exact h2
  have hg_unif : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  let η : ℝ := δ / (Real.sqrt V + 1)
  have hη_pos : 0 < η := by positivity
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuous_iff.mp hg_unif η hη_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _)]
  have hr_n : 1 / ((n : ℝ) + 1) < r := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < r * (N : ℝ) := (div_lt_iff₀ hr_pos).mp hN |> fun h => by linarith
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith
  have hmoll_g : ∀ x : Space, ‖mollify n g x - g x‖ ≤ η := by
    intro x
    have h1 : mollify n g x - g x = ∫ y, mollKernel n y • (g (x - y) - g x) := by
      dsimp only [mollify, convolution_def]
      have hconst : g x = ∫ y, mollKernel n y • g x := ((mollBump n).integral_normed_smul volume (g x)).symm
      calc (∫ y, mollKernel n y • g (x - y)) - g x
          = (∫ y, mollKernel n y • g (x - y)) - (∫ y, mollKernel n y • g x) := by rw [← hconst]
        _ = ∫ y, (mollKernel n y • g (x - y) - mollKernel n y • g x) := by
            rw [← integral_sub]
            · exact ((mollBump n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
                (ContinuousLinearMap.lsmul ℝ ℝ) (mollBump n).continuous_normed hg_cont.locallyIntegrable x
            · exact ((mollBump n).integrable_normed (μ := volume)).smul_const (g x)
        _ = ∫ y, mollKernel n y • (g (x - y) - g x) := by
            congr 1; ext y; rw [smul_sub]
    rw [h1]
    calc ‖∫ y, mollKernel n y • (g (x - y) - g x)‖
        ≤ ∫ y, ‖mollKernel n y • (g (x - y) - g x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, mollKernel n y * η := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (((mollBump n).integrable_normed (μ := volume)).mul_const η) (Eventually.of_forall fun y => ?_)
          dsimp only
          by_cases hy : y ∈ ball (0 : Space) (1 / ((n : ℝ) + 1))
          · dsimp only [mollKernel]
            rw [norm_smul, Real.norm_of_nonneg ((mollBump n).nonneg_normed y)]
            gcongr
            · exact (mollBump n).nonneg_normed y
            · have hdist : dist (x - y) x < r := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                rw [mem_ball, dist_zero_right] at hy
                exact hy.trans hr_n
              exact (hr hdist).le
          · have h0 : mollKernel n y = 0 := by
              by_contra hne
              have hmem : y ∈ Function.support (mollKernel n) := hne
              rw [show mollKernel n = (mollBump n).normed volume from rfl,
                (mollBump n).support_normed_eq] at hmem
              exact hy hmem
            simp [h0]
      _ = η := by
          dsimp only [mollKernel]
          rw [integral_mul_const, (mollBump n).integral_normed, one_mul]
  -- Split mollify n w x - w x = mollify n (wR - g) x + (mollify n g x - g x) + (g x - wR x) on BR
  have hsub_eq : ∀ x ∈ BR, mollify n w x - w x =
      mollify n (wR - g) x + (mollify n g x - g x) + (g x - wR x) := by
    intro x hx
    have hBR_sub : x ∈ BR1 := by
      rw [mem_closedBall, dist_zero_right] at hx ⊢; linarith
    have hwR_x : wR x = w x := indicator_of_mem hBR_sub w
    have hlin : mollify n wR x = mollify n (wR - g) x + mollify n g x := by
      dsimp only [mollify, convolution_def]
      rw [← integral_add]
      · congr 1; ext y; simp [Pi.sub_apply, smul_sub]
      · exact ((mollBump n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (mollBump n).continuous_normed
          (lsi_locallyIntegrable (lsi_of_memLp (hwR_memLp.sub hg_memLp))) x
      · exact ((mollBump n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (mollBump n).continuous_normed hg_cont.locallyIntegrable x
    rw [hmoll_eq_BR n x hx, ← hwR_x, hlin]
    abel
  have hbound_pt : ∀ x ∈ BR, ‖mollify n w x - w x‖ ^ 2 ≤
      3 * ‖mollify n (wR - g) x‖ ^ 2 + 3 * η ^ 2 + 3 * ‖wR x - g x‖ ^ 2 := by
    intro x hx
    rw [hsub_eq x hx]
    have htri : ‖mollify n (wR - g) x + (mollify n g x - g x) + (g x - wR x)‖ ≤
        ‖mollify n (wR - g) x‖ + η + ‖wR x - g x‖ := by
      calc _ ≤ ‖mollify n (wR - g) x + (mollify n g x - g x)‖ + ‖g x - wR x‖ := norm_add_le _ _
        _ ≤ ‖mollify n (wR - g) x‖ + ‖mollify n g x - g x‖ + ‖wR x - g x‖ := by
            rw [norm_sub_rev (g x) (wR x)]; gcongr; exact norm_add_le _ _
        _ ≤ _ := by gcongr; exact hmoll_g x
    have hsq3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
      intro a b c _ _ _; nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    calc ‖mollify n (wR - g) x + (mollify n g x - g x) + (g x - wR x)‖ ^ 2
        ≤ (‖mollify n (wR - g) x‖ + η + ‖wR x - g x‖) ^ 2 := by gcongr
      _ ≤ 3 * ‖mollify n (wR - g) x‖ ^ 2 + 3 * η ^ 2 + 3 * ‖wR x - g x‖ ^ 2 :=
          hsq3 _ _ _ (norm_nonneg _) hη_pos.le (norm_nonneg _)
  have hyoung := mollify_l2_le (hwR_memLp.sub hg_memLp) n
  have hBR_fin : IsFiniteMeasure (volume.restrict BR) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : Space) R).measure_lt_top⟩
  have hint_lhs : IntegrableOn (fun x => ‖mollify n w x - w x‖ ^ 2) BR volume :=
    (((lsi_of_continuous (mollify_contDiff hw n).continuous BR (isCompact_closedBall 0 R)).sub
      (hw BR (isCompact_closedBall 0 R))).norm.integrable_sq)
  have hint_1 : IntegrableOn (fun x => 3 * ‖mollify n (wR - g) x‖ ^ 2) BR volume :=
    (hyoung.1.norm.integrable_sq.const_mul 3).integrableOn
  have hint_2 : IntegrableOn (fun _ : Space => 3 * η ^ 2) BR volume :=
    integrableOn_const (hs := (isCompact_closedBall (0 : Space) R).measure_lt_top.ne)
  have hint_3 : IntegrableOn (fun x => 3 * ‖wR x - g x‖ ^ 2) BR volume :=
    ((hwR_memLp.sub hg_memLp).norm.integrable_sq.const_mul 3).integrableOn
  have hint_12 : IntegrableOn (fun x => 3 * ‖mollify n (wR - g) x‖ ^ 2 + 3 * η ^ 2) BR volume :=
    hint_1.add hint_2
  have hle_int : ∫ x in BR, ‖mollify n w x - w x‖ ^ 2 ≤
      (3 * ∫ x, ‖mollify n (wR - g) x‖ ^ 2) + 3 * η ^ 2 * V + (3 * ∫ x, ‖wR x - g x‖ ^ 2) := by
    calc ∫ x in BR, ‖mollify n w x - w x‖ ^ 2
        ≤ ∫ x in BR, (3 * ‖mollify n (wR - g) x‖ ^ 2 + 3 * η ^ 2 + 3 * ‖wR x - g x‖ ^ 2) :=
          setIntegral_mono_on hint_lhs (hint_12.add hint_3) measurableSet_closedBall hbound_pt
      _ = (∫ x in BR, 3 * ‖mollify n (wR - g) x‖ ^ 2) + (∫ _x in BR, 3 * η ^ 2) +
            (∫ x in BR, 3 * ‖wR x - g x‖ ^ 2) := by
          rw [integral_add hint_12 hint_3, integral_add hint_1 hint_2]
      _ ≤ (3 * ∫ x, ‖mollify n (wR - g) x‖ ^ 2) + 3 * η ^ 2 * V +
            (3 * ∫ x, ‖wR x - g x‖ ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def,
            integral_const_mul, integral_const_mul,
            show (volume BR).toReal * (3 * η ^ 2) = 3 * η ^ 2 * V by dsimp only [V]; ring]
          have h3_eq : Integrable (fun x => ‖wR x - g x‖ ^ 2) volume :=
            (hwR_memLp.sub hg_memLp).norm.integrable_sq
          have hle1 : ∫ a in BR, ‖mollify n (wR - g) a‖ ^ 2 ≤ ∫ x, ‖mollify n (wR - g) x‖ ^ 2 :=
            setIntegral_le_integral hyoung.1.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
          have hle2 : ∫ x in BR, ‖wR x - g x‖ ^ 2 ≤ ∫ x, ‖wR x - g x‖ ^ 2 :=
            setIntegral_le_integral h3_eq (Eventually.of_forall fun _ => sq_nonneg _)
          linarith
  have hηV : η ^ 2 * V ≤ δ ^ 2 := by
    dsimp only [η]
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hVsq : V = Real.sqrt V ^ 2 := (Real.sq_sqrt hV_nonneg).symm
    nlinarith [sq_nonneg δ, Real.sqrt_nonneg V, hVsq]
  have hδsq : δ ^ 2 = ε / 16 := by
    dsimp only [δ]; rw [div_pow, Real.sq_sqrt hε.le]; norm_num
  calc ∫ x in BR, ‖mollify n w x - w x‖ ^ 2
      ≤ (3 * ∫ x, ‖mollify n (wR - g) x‖ ^ 2) + 3 * η ^ 2 * V + (3 * ∫ x, ‖wR x - g x‖ ^ 2) := hle_int
    _ ≤ 3 * δ ^ 2 + 3 * δ ^ 2 + 3 * δ ^ 2 := by
        have h1 : ∫ x, ‖mollify n (wR - g) x‖ ^ 2 ≤ δ ^ 2 := hyoung.2.trans hdiff_l2
        nlinarith [h1, hdiff_l2, hηV]
    _ = 9 * δ ^ 2 := by ring
    _ < ε := by rw [hδsq]; linarith

-- Complete Poincaré Lemma
lemma poincare_lemma {w : Space → Space} (hw : LocallySquareIntegrable w)
    (hcurl : HasWeakCurl w 0) : ∃ p : Space → ℝ, IsLocalSobolevGradient p w := by
  refine ⟨avgPoincare w, ?_, hw, ?_⟩
  · -- LocallySquareIntegrable (avgPoincare w)
    intro K hK
    obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : Space)
    let R : ℝ := max R0 1
    have hR : 1 ≤ R := le_max_right R0 1
    have hsub : K ⊆ closedBall (0 : Space) R := hR0.trans (closedBall_subset_closedBall (le_max_left R0 1))
    obtain ⟨_, _, hbound⟩ := avgPoincare_l2_bound R hR
    exact (hbound hw).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  · -- Weak gradient identity for all φ : Test, i : Fin 3
    intro φ i
    obtain ⟨R0, hR0⟩ := (test_hasCompactSupport φ).isBounded.subset_closedBall (0 : Space)
    let R : ℝ := max R0 1
    have hR : 1 ≤ R := le_max_right R0 1
    let BR : Set Space := closedBall (0 : Space) R
    have hsupp_φ : tsupport (⇑φ) ⊆ BR := hR0.trans (closedBall_subset_closedBall (le_max_left R0 1))
    have hsupp_dφ : tsupport (testPartial i φ) ⊆ BR := by
      intro x hx
      apply hsupp_φ
      by_contra hnot
      have hopen : IsOpen (tsupport (⇑φ))ᶜ := (isClosed_tsupport (⇑φ)).isOpen_compl
      have hzero_nhds : ∀ᶠ y in 𝓝 x, testPartial i φ y = 0 := by
        filter_upwards [hopen.mem_nhds hnot] with y hy
        have hfd : fderiv ℝ (⇑φ) y = 0 := by
          by_contra hne; exact hy (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))
        simp [testPartial, hfd]
      have hnot2 : x ∉ tsupport (testPartial i φ) := notMem_tsupport_iff_eventuallyEq.mpr hzero_nhds
      exact hnot2 hx
    obtain ⟨C, hC_nonneg, hbound⟩ := avgPoincare_l2_bound R hR
    have hmoll_lim := mollify_tendsto_l2 hw R hR
    -- Limit of LHS: ∫ (mollify n w x) i * φ x → ∫ (w x) i * φ x
    have hLHS_lim : Tendsto (fun n => ∫ x, (mollify n w x) i * φ x) atTop (𝓝 (∫ x, (w x) i * φ x)) := by
      have hφ_memLp : MemLp (⇑φ) 2 (volume.restrict BR) :=
        ((test_contDiff φ).continuous.memLp_of_hasCompactSupport (test_hasCompactSupport φ)).restrict BR
      let Mφ : ℝ := Real.sqrt (∫ x in BR, ‖φ x‖ ^ 2)
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε' : 0 < (ε / (Mφ + 1)) ^ 2 := by positivity
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmoll_lim) _ hε'
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hwn_lsi : LocallySquareIntegrable (mollify n w) :=
        lsi_of_continuous (mollify_contDiff hw n).continuous
      have hsub : (∫ x, (mollify n w x) i * φ x) - (∫ x, (w x) i * φ x) =
          ∫ x in BR, ((mollify n w x - w x) i) * φ x := by
        rw [← integral_sub (lsi_coord_mul_test_integrable hwn_lsi i φ)
          (lsi_coord_mul_test_integrable hw i φ)]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        · congr 1; ext x; simp [Pi.sub_apply, sub_mul]
        · intro x hx
          have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp_φ h))
          simp [h0]
      rw [hsub]
      have hdiff_memLp : MemLp (fun x => (mollify n w x - w x) i) 2 (volume.restrict BR) :=
        (lsi_coord (lsi_sub hwn_lsi hw) i) BR (isCompact_closedBall 0 R)
      have hcs : |∫ x in BR, ((mollify n w x - w x) i) * φ x| ≤
          Real.sqrt (∫ x in BR, ‖mollify n w x - w x‖ ^ 2) * Mφ := by
        have h1 : |∫ x in BR, ((mollify n w x - w x) i) * φ x| ≤
            ∫ x in BR, ‖(mollify n w x - w x) i‖ * ‖φ x‖ := by
          calc |∫ x in BR, ((mollify n w x - w x) i) * φ x|
              = ‖∫ x in BR, ((mollify n w x - w x) i) * φ x‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ x in BR, ‖((mollify n w x - w x) i) * φ x‖ := norm_integral_le_integral_norm _
            _ = ∫ x in BR, ‖(mollify n w x - w x) i‖ * ‖φ x‖ := by simp_rw [norm_mul]
        have h2 : ∫ x in BR, ‖(mollify n w x - w x) i‖ * ‖φ x‖ ≤
            ∫ x in BR, ‖mollify n w x - w x‖ * ‖φ x‖ := by
          refine setIntegral_mono_on (hdiff_memLp.norm.integrable_mul hφ_memLp.norm)
            (((hwn_lsi BR (isCompact_closedBall 0 R)).sub (hw BR (isCompact_closedBall 0 R))).norm.integrable_mul hφ_memLp.norm)
            measurableSet_closedBall fun x _ => by
              gcongr; exact PiLp.norm_apply_le _ _
        have h3 := integral_mul_le_sqrt_mul_sqrt
          ((hwn_lsi BR (isCompact_closedBall 0 R)).sub (hw BR (isCompact_closedBall 0 R))).norm
          hφ_memLp.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        exact (h1.trans h2).trans h3
      have hN' := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _)] at hN'
      have hsqrt_lt : Real.sqrt (∫ x in BR, ‖mollify n w x - w x‖ ^ 2) < ε / (Mφ + 1) := by
        rw [Real.sqrt_lt' (by positivity)]
        exact hN'
      calc |∫ x in BR, ((mollify n w x - w x) i) * φ x|
          ≤ Real.sqrt (∫ x in BR, ‖mollify n w x - w x‖ ^ 2) * Mφ := hcs
        _ ≤ (ε / (Mφ + 1)) * Mφ := by gcongr
        _ < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            have : 0 ≤ Mφ := Real.sqrt_nonneg _
            nlinarith
    -- Limit of RHS: ∫ avgPoincare (mollify n w) x * testPartial i φ x → ∫ avgPoincare w x * testPartial i φ x
    have hRHS_lim : Tendsto (fun n => -(∫ x, avgPoincare (mollify n w) x * testPartial i φ x)) atTop
        (𝓝 (-(∫ x, avgPoincare w x * testPartial i φ x))) := by
      refine Tendsto.neg ?_
      have hdφ_memLp : MemLp (testPartial i φ) 2 (volume.restrict BR) :=
        ((contDiff_testPartial i φ).continuous.memLp_of_hasCompactSupport (hasCompactSupport_testPartial i φ)).restrict BR
      let Mdφ : ℝ := Real.sqrt (∫ x in BR, ‖testPartial i φ x‖ ^ 2)
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε' : 0 < (ε / ((Real.sqrt C + 1) * (Mdφ + 1))) ^ 2 := by positivity
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmoll_lim) _ hε'
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hwn_lsi : LocallySquareIntegrable (mollify n w) :=
        lsi_of_continuous (mollify_contDiff hw n).continuous
      have havg_wn := hbound hwn_lsi
      have havg_w := hbound hw
      have havg_diff := hbound (lsi_sub hwn_lsi hw)
      have hsub_ae : (fun x => avgPoincare (mollify n w) x - avgPoincare w x) =ᵐ[volume.restrict BR]
          avgPoincare (mollify n w - w) := by
        filter_upwards [havg_wn.2.2, havg_w.2.2] with x h1 h2
        dsimp only [avgPoincare, rayPot]
        have heq1 : (∫ y : Space, χ0 y * ∫ t in Ioc (0 : ℝ) 1, inner ℝ (mollify n w (y + t • (x - y))) (x - y)) =
            ∫ p : Space × ℝ, (Function.uncurry fun (y : Space) (t : ℝ) =>
              χ0 y * inner ℝ (mollify n w (y + t • (x - y))) (x - y)) p
              ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
          rw [integral_prod _ h1]; congr 1; ext y; simp [Function.uncurry, integral_const_mul]
        have heq2 : (∫ y : Space, χ0 y * ∫ t in Ioc (0 : ℝ) 1, inner ℝ (w (y + t • (x - y))) (x - y)) =
            ∫ p : Space × ℝ, (Function.uncurry fun (y : Space) (t : ℝ) =>
              χ0 y * inner ℝ (w (y + t • (x - y))) (x - y)) p
              ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
          rw [integral_prod _ h2]; congr 1; ext y; simp [Function.uncurry, integral_const_mul]
        have h12 : Integrable (Function.uncurry fun (y : Space) (t : ℝ) =>
            χ0 y * inner ℝ ((mollify n w - w) (y + t • (x - y))) (x - y))
            (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
          refine (h1.sub h2).congr (Eventually.of_forall fun p => ?_)
          simp [Function.uncurry, Pi.sub_apply, inner_sub_left, mul_sub]
        have heq3 : (∫ y : Space, χ0 y * ∫ t in Ioc (0 : ℝ) 1, inner ℝ ((mollify n w - w) (y + t • (x - y))) (x - y)) =
            ∫ p : Space × ℝ, (Function.uncurry fun (y : Space) (t : ℝ) =>
              χ0 y * inner ℝ ((mollify n w - w) (y + t • (x - y))) (x - y)) p
              ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
          rw [integral_prod _ h12]; congr 1; ext y; simp [Function.uncurry, integral_const_mul]
        rw [heq1, heq2, heq3, ← integral_sub h1 h2]
        congr 1; ext p; simp [Function.uncurry, Pi.sub_apply, inner_sub_left, mul_sub]
      have hint_wn : Integrable (fun x => avgPoincare (mollify n w) x * testPartial i φ x) volume := by
        have := (lsi_locallyIntegrable (fun K hK => by
          obtain ⟨R1, hR1⟩ := hK.isBounded.subset_closedBall (0 : Space)
          obtain ⟨_, _, hb1⟩ := avgPoincare_l2_bound (max R1 1) (le_max_right R1 1)
          exact (hb1 hwn_lsi).1.mono_measure (Measure.restrict_mono (hR1.trans (closedBall_subset_closedBall (le_max_left R1 1))) le_rfl))).integrable_smul_left_of_hasCompactSupport
            (contDiff_testPartial i φ).continuous (hasCompactSupport_testPartial i φ)
        simpa [smul_eq_mul, mul_comm] using this
      have hint_w : Integrable (fun x => avgPoincare w x * testPartial i φ x) volume := by
        have := (lsi_locallyIntegrable (fun K hK => by
          obtain ⟨R1, hR1⟩ := hK.isBounded.subset_closedBall (0 : Space)
          obtain ⟨_, _, hb1⟩ := avgPoincare_l2_bound (max R1 1) (le_max_right R1 1)
          exact (hb1 hw).1.mono_measure (Measure.restrict_mono (hR1.trans (closedBall_subset_closedBall (le_max_left R1 1))) le_rfl))).integrable_smul_left_of_hasCompactSupport
            (contDiff_testPartial i φ).continuous (hasCompactSupport_testPartial i φ)
        simpa [smul_eq_mul, mul_comm] using this
      have hsub : (∫ x, avgPoincare (mollify n w) x * testPartial i φ x) -
            (∫ x, avgPoincare w x * testPartial i φ x) =
          ∫ x in BR, avgPoincare (mollify n w - w) x * testPartial i φ x := by
        rw [← integral_sub hint_wn hint_w, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
        · refine integral_congr_ae ?_
          filter_upwards [hsub_ae] with x hx
          rw [← hx, sub_mul]
        · intro x hx
          have h0 : testPartial i φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp_dφ h))
          simp [h0]
      rw [hsub]
      have hcs := integral_mul_le_sqrt_mul_sqrt havg_diff.1.norm hdφ_memLp.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hle1 : |∫ x in BR, avgPoincare (mollify n w - w) x * testPartial i φ x| ≤
          Real.sqrt (∫ x in BR, ‖avgPoincare (mollify n w - w) x‖ ^ 2) * Mdφ := by
        calc |∫ x in BR, avgPoincare (mollify n w - w) x * testPartial i φ x|
            = ‖∫ x in BR, avgPoincare (mollify n w - w) x * testPartial i φ x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x in BR, ‖avgPoincare (mollify n w - w) x * testPartial i φ x‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ x in BR, ‖avgPoincare (mollify n w - w) x‖ * ‖testPartial i φ x‖ := by simp_rw [norm_mul]
          _ ≤ Real.sqrt (∫ x in BR, ‖avgPoincare (mollify n w - w) x‖ ^ 2) * Mdφ := hcs
      have hle2 : Real.sqrt (∫ x in BR, ‖avgPoincare (mollify n w - w) x‖ ^ 2) ≤
          Real.sqrt C * Real.sqrt (∫ x in BR, ‖mollify n w x - w x‖ ^ 2) := by
        rw [← Real.sqrt_mul hC_nonneg]
        exact Real.sqrt_le_sqrt havg_diff.2.1
      have hN' := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _)] at hN'
      have hsqrt_lt : Real.sqrt (∫ x in BR, ‖mollify n w x - w x‖ ^ 2) <
          ε / ((Real.sqrt C + 1) * (Mdφ + 1)) := by
        rw [Real.sqrt_lt' (by positivity)]
        exact hN'
      calc |∫ x in BR, avgPoincare (mollify n w - w) x * testPartial i φ x|
          ≤ Real.sqrt C * Real.sqrt (∫ x in BR, ‖mollify n w x - w x‖ ^ 2) * Mdφ :=
            hle1.trans (mul_le_mul_of_nonneg_right hle2 (Real.sqrt_nonneg _))
        _ ≤ Real.sqrt C * (ε / ((Real.sqrt C + 1) * (Mdφ + 1))) * Mdφ := by
            gcongr
        _ < ε := by
            have h1 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
            have h2 : 0 ≤ Mdφ := Real.sqrt_nonneg _
            have h3 : Real.sqrt C * Mdφ < (Real.sqrt C + 1) * (Mdφ + 1) := by nlinarith
            have h4 : 0 < (Real.sqrt C + 1) * (Mdφ + 1) := by positivity
            calc Real.sqrt C * (ε / ((Real.sqrt C + 1) * (Mdφ + 1))) * Mdφ
                = ε * (Real.sqrt C * Mdφ) / ((Real.sqrt C + 1) * (Mdφ + 1)) := by ring
              _ < ε * ((Real.sqrt C + 1) * (Mdφ + 1)) / ((Real.sqrt C + 1) * (Mdφ + 1)) := by
                  gcongr
              _ = ε := mul_div_cancel_right₀ ε h4.ne'
    have heq_n : ∀ n : ℕ, (∫ x, (mollify n w x) i * φ x) =
        -(∫ x, avgPoincare (mollify n w) x * testPartial i φ x) := fun n =>
      smooth_avgPoincare_ibp (mollify_contDiff hw n) (mollify_curl_free hw hcurl n) φ i
    simp_rw [heq_n] at hLHS_lim
    exact tendsto_nhds_unique hLHS_lim hRHS_lim

-- Section 4: Assemble bijection CurlQuotient ≃ DivFree and prove main

lemma gradientCoset_self (u : Space → Space) (hu : LocallySquareIntegrable u) :
    u ∈ gradientCoset u := by
  refine ⟨0, lsi_zero, ?_, fun φ i => ?_⟩
  · simpa using lsi_zero (F := Space)
  · simp

lemma gradientCoset_eq_iff {u v : CurlField} :
    gradientCoset u.field = gradientCoset v.field ↔ u.curl = v.curl := by
  constructor
  · intro h
    have hv : v.field ∈ gradientCoset u.field := by
      rw [h]; exact gradientCoset_self v.field v.localField
    exact curl_eq_of_mem_gradientCoset hv
  · intro h
    have hsub_curl : HasWeakCurl (v.field - u.field) 0 := by
      have h1 := hasWeakCurl_sub v.localField u.localField v.weakCurl u.weakCurl
      rwa [h, sub_self] at h1
    obtain ⟨p, hp⟩ := poincare_lemma (lsi_sub v.localField u.localField) hsub_curl
    ext w
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q - p, lsi_sub hq.1 hp.1, ?_, fun φ i => ?_⟩
      · have heq : w - v.field = (w - u.field) - (v.field - u.field) := by abel
        rw [heq]; exact lsi_sub hq.2.1 hp.2.1
      · have heq : w - v.field = (w - u.field) - (v.field - u.field) := by abel
        rw [heq]
        have h1 := hq.2.2 φ i
        have h2 := hp.2.2 φ i
        have hi1 := lsi_coord_mul_test_integrable hq.2.1 i φ
        have hi2 := lsi_coord_mul_test_integrable hp.2.1 i φ
        have hp1 : Integrable (fun x => q x * testPartial i φ x) volume := by
          have := (lsi_locallyIntegrable hq.1).integrable_smul_left_of_hasCompactSupport
            (contDiff_testPartial i φ).continuous (hasCompactSupport_testPartial i φ)
          simpa [smul_eq_mul, mul_comm] using this
        have hp2 : Integrable (fun x => p x * testPartial i φ x) volume := by
          have := (lsi_locallyIntegrable hp.1).integrable_smul_left_of_hasCompactSupport
            (contDiff_testPartial i φ).continuous (hasCompactSupport_testPartial i φ)
          simpa [smul_eq_mul, mul_comm] using this
        have hL : ∫ x, ((w - u.field - (v.field - u.field)) x) i * φ x =
            (∫ x, ((w - u.field) x) i * φ x) - (∫ x, ((v.field - u.field) x) i * φ x) := by
          rw [← integral_sub hi1 hi2]; congr 1; ext x; simp [Pi.sub_apply]; ring
        have hR : ∫ x, (q - p) x * testPartial i φ x =
            (∫ x, q x * testPartial i φ x) - (∫ x, p x * testPartial i φ x) := by
          rw [← integral_sub hp1 hp2]; congr 1; ext x; simp [Pi.sub_apply]; ring
        rw [hL, hR, h1, h2]; ring
    · rintro ⟨q, hq⟩
      refine ⟨q + p, lsi_add hq.1 hp.1, ?_, fun φ i => ?_⟩
      · have heq : w - u.field = (w - v.field) + (v.field - u.field) := by abel
        rw [heq]; exact lsi_add hq.2.1 hp.2.1
      · have heq : w - u.field = (w - v.field) + (v.field - u.field) := by abel
        rw [heq]
        have h1 := hq.2.2 φ i
        have h2 := hp.2.2 φ i
        have hi1 := lsi_coord_mul_test_integrable hq.2.1 i φ
        have hi2 := lsi_coord_mul_test_integrable hp.2.1 i φ
        have hp1 : Integrable (fun x => q x * testPartial i φ x) volume := by
          have := (lsi_locallyIntegrable hq.1).integrable_smul_left_of_hasCompactSupport
            (contDiff_testPartial i φ).continuous (hasCompactSupport_testPartial i φ)
          simpa [smul_eq_mul, mul_comm] using this
        have hp2 : Integrable (fun x => p x * testPartial i φ x) volume := by
          have := (lsi_locallyIntegrable hp.1).integrable_smul_left_of_hasCompactSupport
            (contDiff_testPartial i φ).continuous (hasCompactSupport_testPartial i φ)
          simpa [smul_eq_mul, mul_comm] using this
        have hL : ∫ x, ((w - v.field + (v.field - u.field)) x) i * φ x =
            (∫ x, ((w - v.field) x) i * φ x) + (∫ x, ((v.field - u.field) x) i * φ x) := by
          rw [← integral_add hi1 hi2]; congr 1; ext x; simp [Pi.add_apply]; ring
        have hR : ∫ x, (q + p) x * testPartial i φ x =
            (∫ x, q x * testPartial i φ x) + (∫ x, p x * testPartial i φ x) := by
          rw [← integral_add hp1 hp2]; congr 1; ext x; simp [Pi.add_apply]; ring
        rw [hL, hR, h1, h2]; ring

noncomputable def curlEquiv : CurlQuotient ≃ DivFree :=
  Equiv.ofBijective
    (fun q => ⟨(q.2.choose).curl, curl_mem_divFree q.2.choose⟩)
    ⟨by
      intro q1 q2 h
      apply Subtype.ext
      have hcurl : q1.2.choose.curl = q2.2.choose.curl := congr_arg Subtype.val h
      rw [← q1.2.choose_spec, ← q2.2.choose_spec]
      exact gradientCoset_eq_iff.mpr hcurl,
     by
      rintro ⟨g, hg⟩
      obtain ⟨u, rfl⟩ := exists_curlField_of_mem_divFree hg
      refine ⟨classOf u, ?_⟩
      apply Subtype.ext
      exact gradientCoset_eq_iff.mp (classOf u).2.choose_spec⟩

lemma curlEquiv_classOf (u : CurlField) : (curlEquiv (classOf u)).val = u.curl := by
  exact gradientCoset_eq_iff.mp (classOf u).2.choose_spec

noncomputable def normedAddCommGroupOfEquiv {α β : Type*} [NormedAddCommGroup β] (e : α ≃ β) :
    NormedAddCommGroup α :=
  letI : AddCommGroup α := e.addCommGroup
  let f : α →+ β :=
    { toFun := e
      map_zero' := e.apply_symm_apply 0
      map_add' := fun x y => e.apply_symm_apply (e x + e y) }
  NormedAddCommGroup.induced α β f e.injective

noncomputable def normedSpaceOfEquiv {α β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (e : α ≃ β) :
    @NormedSpace ℝ α _ (normedAddCommGroupOfEquiv e).toSeminormedAddCommGroup :=
  letI : NormedAddCommGroup α := normedAddCommGroupOfEquiv e
  { smul := fun c x => e.symm (c • e x)
    one_smul := fun x => by change e.symm ((1 : ℝ) • e x) = x; rw [one_smul, e.symm_apply_apply]
    mul_smul := fun a b x => by
      change e.symm ((a * b) • e x) = e.symm (a • e (e.symm (b • e x)))
      rw [e.apply_symm_apply, mul_smul]
    smul_zero := fun a => by
      change e.symm (a • e (e.symm 0)) = e.symm 0
      rw [e.apply_symm_apply, smul_zero]
    smul_add := fun a x y => by
      change e.symm (a • e (e.symm (e x + e y))) = e.symm (e (e.symm (a • e x)) + e (e.symm (a • e y)))
      rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, smul_add]
    add_smul := fun a b x => by
      change e.symm ((a + b) • e x) = e.symm (e (e.symm (a • e x)) + e (e.symm (b • e x)))
      rw [e.apply_symm_apply, e.apply_symm_apply, add_smul]
    zero_smul := fun x => by
      change e.symm ((0 : ℝ) • e x) = e.symm 0
      rw [zero_smul]
    norm_smul_le := fun c x => by
      change ‖e (e.symm (c • e x))‖ ≤ ‖c‖ * ‖e x‖
      rw [e.apply_symm_apply, norm_smul] }

theorem main_proof :
    ∃ (group : NormedAddCommGroup CurlQuotient),
      letI : NormedAddCommGroup CurlQuotient := group
      ∃ (space : NormedSpace ℝ CurlQuotient),
        letI : NormedSpace ℝ CurlQuotient := space
        CompleteSpace CurlQuotient ∧
          ((0 : CurlQuotient).val = gradientCoset 0) ∧
          (∀ u v : CurlField, (classOf u + classOf v).val = gradientCoset (u.field + v.field)) ∧
          (∀ (c : ℝ) (u : CurlField), (c • classOf u).val = gradientCoset (c • u.field)) ∧
          (∀ u : CurlField, ‖classOf u‖ = Real.sqrt (∫ x, ‖u.curl x‖ ^ 2)) := by
  let e := curlEquiv
  let grp : NormedAddCommGroup CurlQuotient := normedAddCommGroupOfEquiv e
  letI : NormedAddCommGroup CurlQuotient := grp
  let spc : NormedSpace ℝ CurlQuotient := normedSpaceOfEquiv e
  letI : NormedSpace ℝ CurlQuotient := spc
  refine ⟨grp, spc, ?_, ?_, ?_, ?_, ?_⟩
  · -- CompleteSpace CurlQuotient via IsometryEquiv with closed subspace DivFree
    haveI : CompleteSpace DivFree := isClosed_divFree.completeSpace_coe
    let iso : CurlQuotient ≃ᵢ DivFree :=
      { toEquiv := e
        isometry_toFun := Isometry.of_dist_eq fun x y => by
          change dist (e x) (e y) = dist (e x) (e y)
          rfl }
    exact iso.completeSpace_iff.mpr inferInstance
  · -- 0.val = gradientCoset 0
    have h0curl : HasWeakCurl (0 : Space → Space) 0 :=
      hasWeakCurl_zero_of_isLocalSobolevGradient ⟨lsi_zero, lsi_zero, fun _ _ => by simp⟩
    let u0 : CurlField := ⟨0, 0, lsi_zero, h0curl⟩
    have he0 : e (classOf u0) = 0 := by
      apply Subtype.ext; exact curlEquiv_classOf u0
    have h0 : (0 : CurlQuotient) = classOf u0 := by
      change e.symm 0 = classOf u0
      rw [← he0, e.symm_apply_apply]
    rw [h0]; rfl
  · -- (classOf u + classOf v).val = gradientCoset (u.field + v.field)
    intro u v
    let uv : CurlField := ⟨u.field + v.field, u.curl + v.curl,
      lsi_add u.localField v.localField,
      hasWeakCurl_add u.localField v.localField u.weakCurl v.weakCurl⟩
    have heuv : e (classOf uv) = e (classOf u) + e (classOf v) := by
      apply Subtype.ext
      change (e (classOf uv)).val = (e (classOf u)).val + (e (classOf v)).val
      rw [curlEquiv_classOf uv, curlEquiv_classOf u, curlEquiv_classOf v]
    have hadd : classOf u + classOf v = classOf uv := by
      change e.symm (e (classOf u) + e (classOf v)) = classOf uv
      rw [← heuv, e.symm_apply_apply]
    rw [hadd]; rfl
  · -- (c • classOf u).val = gradientCoset (c • u.field)
    intro c u
    let cu : CurlField := ⟨c • u.field, c • u.curl,
      lsi_smul c u.localField, hasWeakCurl_smul c u.weakCurl⟩
    have hecu : e (classOf cu) = c • e (classOf u) := by
      apply Subtype.ext
      change (e (classOf cu)).val = c • (e (classOf u)).val
      rw [curlEquiv_classOf cu, curlEquiv_classOf u]
    have hsm : c • classOf u = classOf cu := by
      change e.symm (c • e (classOf u)) = classOf cu
      rw [← hecu, e.symm_apply_apply]
    rw [hsm]; rfl
  · -- ‖classOf u‖ = Real.sqrt (∫ x, ‖u.curl x‖ ^ 2)
    intro u
    change ‖(e (classOf u)).val‖ = Real.sqrt (∫ x, ‖u.curl x‖ ^ 2)
    rw [curlEquiv_classOf u, lp_norm_eq_sqrt_integral]

end CurlQuotientProof

theorem OMA.solution : type_of% @OMA.S_mo_386287.main :=
  CurlQuotientProof.main_proof
