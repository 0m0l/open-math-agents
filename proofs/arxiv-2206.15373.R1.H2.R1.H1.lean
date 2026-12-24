import OMAReductions.R_arxiv_2206_15373_R1_H2_R1
import Mathlib

/-
Credit: @bigdegenenergy

Twisted Poisson summation over Z^8 for Schwartz functions on R^4 x R^4.
The Poisson summation part (integer lattice, any finite index type) is adapted from
openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0),
Analysis/Fourier/WavePackets, via the merged proof of
wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.
The target follows from Poisson summation for the Fourier transform of f at the shift v,
together with Fourier inversion.
-/

namespace OMA.P_arxiv_2206_15373_R1_H2_R1_H1
noncomputable section

section
-- Periodization

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace

/-- The standard integer lattice, realized as a discrete submodule of
Euclidean space so that lattice summation uses its Euclidean norm. -/
noncomputable def integerLattice (n : Type) [Fintype n] : Submodule ℤ (EuclideanSpace ℝ n) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun n ℝ).toBasis)

instance (n : Type) [Fintype n] : DiscreteTopology (integerLattice n) := by
  unfold integerLattice
  infer_instance

instance (n : Type) [Fintype n] : IsZLattice ℝ (integerLattice n) := by
  unfold integerLattice
  infer_instance

theorem integerLattice_coordinate {n : Type} [Fintype n] (k : integerLattice n) (i : n) :
    ∃ m : ℤ, (m : ℝ) = (k : EuclideanSpace ℝ n) i := by
  have hi := ((EuclideanSpace.basisFun n ℝ).toBasis.mem_span_iff_repr_mem ℤ
    (k : EuclideanSpace ℝ n)).mp k.property i
  simpa using hi
end

section
-- Periodic

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Integer frequency vectors in Euclidean coordinates. -/
def integerVector {n : Type} [Fintype n] (k : n → ℤ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

theorem integerVector_injective {n : Type} [Fintype n] : Function.Injective (integerVector (n := n)) := by
  intro k l h
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ n => x i) h
  change (k i : ℝ) = (l i : ℝ) at hi
  exact_mod_cast hi

theorem integerVector_mem {n : Type} [Fintype n] (k : n → ℤ) : integerVector k ∈ integerLattice n := by
  apply ((EuclideanSpace.basisFun n ℝ).toBasis.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  exact ⟨k i, by simp [integerVector]⟩

noncomputable def integerLatticeEquiv (n : Type) [Fintype n] : (n → ℤ) ≃ integerLattice n :=
  Equiv.ofBijective (fun k => ⟨integerVector k, integerVector_mem k⟩) (by
    constructor
    · intro k l h
      exact integerVector_injective (congrArg Subtype.val h)
    · intro z
      choose k hk using integerLattice_coordinate z
      refine ⟨k, ?_⟩
      apply Subtype.ext
      ext i
      exact hk i)

theorem norm_mFourier_apply {n : Type} [Fintype n] (k : n → ℤ) (x : UnitAddTorus n) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

end

section
-- Poisson

open _root_.MeasureTheory
open Topology
open scoped Pointwise ENNReal RealInnerProductSpace FourierTransform

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def unitCell (n : Type) [Fintype n] : Set (EuclideanSpace ℝ n) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun n ℝ).toBasis

def torusProjection {n : Type} [Fintype n] (x : EuclideanSpace ℝ n) : UnitAddTorus n :=
  fun i => (x i : UnitAddCircle)

theorem continuous_torusProjection {n : Type} [Fintype n] : Continuous (torusProjection (n := n)) := by
  apply continuous_pi
  intro i
  exact continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)

theorem torusProjection_add_integerVector {n : Type} [Fintype n] (x : EuclideanSpace ℝ n)
    (k : n → ℤ) : torusProjection (integerVector k + x) = torusProjection x := by
  ext i
  simp [torusProjection, integerVector]

theorem integral_eq_tsum_unitCell {n : Type} [Fintype n] {f : EuclideanSpace ℝ n → ℂ}
    (hf : Integrable f) :
    (∫ x, f x) = ∑' k : n → ℤ, ∫ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun n ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun n ℝ).toBasis volume).integral_eq_tsum'' f hf]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm

theorem lintegral_eq_tsum_unitCell {n : Type} [Fintype n] (f : EuclideanSpace ℝ n → ℝ≥0∞) :
    (∫⁻ x, f x) = ∑' k : n → ℤ, ∫⁻ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun n ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun n ℝ).toBasis volume).lintegral_eq_tsum'' f]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm

theorem integral_torus_eq_unitCell {n : Type} [Fintype n] (f : UnitAddTorus n → ℂ) :
    (∫ x, f x) = ∫ x in unitCell n, f (torusProjection x) := by
  rw [UnitAddTorus.integral_preimage f (fun _ => 0)]
  have hbox : (volume : Measure (n → ℝ)).restrict
      {x | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)} =
      volume.restrict {x | ∀ i, x i ∈ Set.Ico 0 1} := by
    have hset (s : Set ℝ) : {x : n → ℝ | ∀ i, x i ∈ s} = Set.univ.pi (fun _ => s) := by
      ext x
      simp
    rw [hset, hset]
    change (Measure.pi fun _ : n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc 0 (0 + 1)) =
      (Measure.pi fun _ : n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ico 0 1)
    simp_rw [Measure.restrict_pi_pi, zero_add, ← restrict_Ico_eq_restrict_Ioc]
  rw [hbox]
  have hpres := (PiLp.volume_preserving_ofLp n).setIntegral_preimage_emb
    (PiLp.homeomorph 2 (fun _ : n => ℝ)).measurableEmbedding
    (fun x => f (fun i => (x i : UnitAddCircle))) {x : n → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  convert hpres.symm using 1
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl

/-- Fourier transform samples in the convention with the character `exp(-2π i k·x)`. -/
noncomputable def latticeFourierSample {n : Type} [Fintype n] (f : EuclideanSpace ℝ n → ℂ)
    (k : n → ℤ) : ℂ :=
  ∫ x, UnitAddTorus.mFourier (-k) (torusProjection x) * f x

theorem integrable_lattice_character_mul {n : Type} [Fintype n] {f : EuclideanSpace ℝ n → ℂ}
    (hf : Integrable f) (k : n → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier k (torusProjection x) * f x) := by
  exact hf.bdd_mul ((UnitAddTorus.mFourier k).continuous.comp
    continuous_torusProjection).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_mFourier_apply k (torusProjection x)).le)

/-- The Fourier coefficients of an integrable lattice periodization are the
Euclidean Fourier transform sampled on the dual lattice. -/
theorem mFourierCoeff_periodization {n : Type} [Fintype n] {f : EuclideanSpace ℝ n → ℂ}
    (hf : Integrable f) (F : UnitAddTorus n → ℂ)
    (hF : ∀ x, F (torusProjection x) = ∑' k : n → ℤ, f (integerVector k + x))
    (m : n → ℤ) : UnitAddTorus.mFourierCoeff F m = latticeFourierSample f m := by
  let g : EuclideanSpace ℝ n → ℂ := fun x =>
    UnitAddTorus.mFourier (-m) (torusProjection x) * f x
  have hg : Integrable g := integrable_lattice_character_mul hf (-m)
  have hgshift (k : n → ℤ) (x : EuclideanSpace ℝ n) :
      g (integerVector k + x) = UnitAddTorus.mFourier (-m) (torusProjection x) *
        f (integerVector k + x) := by simp [g, torusProjection_add_integerVector]
  change (∫ x, UnitAddTorus.mFourier (-m) x * F x) = ∫ x, g x
  rw [integral_torus_eq_unitCell, integral_eq_tsum_unitCell hg]
  simp_rw [hF, ← tsum_mul_left, ← hgshift]
  apply integral_tsum
  · intro k
    exact (hg.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_left volume (integerVector k))).restrict
  · rw [← lintegral_eq_tsum_unitCell (fun x => ‖g x‖ₑ)]
    exact hg.hasFiniteIntegral.ne

/-- Multidimensional Poisson summation for an integrable function whose
periodization is continuous and whose dual-lattice samples are summable. -/
theorem poisson_of_continuous_periodization {n : Type} [Fintype n]
    {f : EuclideanSpace ℝ n → ℂ} (hf : Integrable f)
    (F : C(UnitAddTorus n, ℂ))
    (hF : ∀ x, F (torusProjection x) = ∑' k : n → ℤ, f (integerVector k + x))
    (hs : Summable (latticeFourierSample f)) (x : EuclideanSpace ℝ n) :
    (∑' k : n → ℤ, f (integerVector k + x)) =
      ∑' k : n → ℤ, latticeFourierSample f k *
        UnitAddTorus.mFourier k (torusProjection x) := by
  have hcoeff := mFourierCoeff_periodization hf F hF
  have heq : UnitAddTorus.mFourierCoeff F = latticeFourierSample f := funext hcoeff
  have hs' : Summable (UnitAddTorus.mFourierCoeff F) := heq ▸ hs
  rw [← hF]
  simpa only [hcoeff, smul_eq_mul] using
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (torusProjection x)).tsum_eq.symm

theorem torusProjection_surjective {n : Type} [Fintype n] : Function.Surjective (torusProjection (n := n)) := by
  intro x
  choose y hy using fun i => Quotient.exists_rep (x i)
  refine ⟨WithLp.toLp 2 y, ?_⟩
  ext i
  exact hy i

theorem isQuotientMap_torusProjection {n : Type} [Fintype n] : IsQuotientMap (torusProjection (n := n)) := by
  apply IsOpenMap.isQuotientMap _ continuous_torusProjection torusProjection_surjective
  change IsOpenMap ((Pi.map fun _ : n => ((↑) : ℝ → UnitAddCircle)) ∘ WithLp.ofLp)
  exact (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => Quotient.mk''_surjective)).comp
      (PiLp.homeomorph 2 (fun _ : n => ℝ)).isOpenMap

theorem torusProjection_fiber {n : Type} [Fintype n] {x y : EuclideanSpace ℝ n}
    (h : torusProjection x = torusProjection y) :
    ∃ k : n → ℤ, x = integerVector k + y := by
  have hi (i : n) : ∃ k : ℤ, (k : ℝ) = x i - y i := by
    have hzero : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      simpa [torusProjection] using sub_eq_zero.mpr (congrFun h i)
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hzero
  choose k hk using hi
  refine ⟨k, ?_⟩
  ext i
  change x i = (k i : ℝ) + y i
  linarith [hk i]

theorem integerVector_add {n : Type} [Fintype n] (k l : n → ℤ) :
    integerVector (k + l) = integerVector k + integerVector l := by
  ext i
  simp [integerVector]

theorem lattice_sum_periodic {n : Type} [Fintype n] (f : EuclideanSpace ℝ n → ℂ)
    (k : n → ℤ) (x : EuclideanSpace ℝ n) :
    (∑' l : n → ℤ, f (integerVector l + (integerVector k + x))) =
      ∑' l : n → ℤ, f (integerVector l + x) := by
  simpa only [Equiv.coe_addRight, integerVector_add, add_assoc] using
    (Equiv.addRight k).tsum_eq (fun l : n → ℤ => f (integerVector l + x))

/-- Local normal convergence allows the periodized sum to descend continuously
to the torus. This is a construction, rather than an assumed periodic extension. -/
theorem exists_continuous_periodization {n : Type} [Fintype n] (f : C(EuclideanSpace ℝ n, ℂ))
    (hs : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ n),
      Summable fun k : n → ℤ =>
        ‖(f.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) :
    ∃ F : C(UnitAddTorus n, ℂ), ∀ x,
      F (torusProjection x) = ∑' k : n → ℤ, f (integerVector k + x) := by
  classical
  let g : C(EuclideanSpace ℝ n, ℂ) :=
    ∑' k : n → ℤ, f.comp (ContinuousMap.addLeft (integerVector k))
  have hg (x : EuclideanSpace ℝ n) :
      g x = ∑' k : n → ℤ, f (integerVector k + x) := by
    exact (ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm hs) x).symm
  let F : UnitAddTorus n → ℂ := fun x => g (torusProjection_surjective x).choose
  have hF (x : EuclideanSpace ℝ n) : F (torusProjection x) = g x := by
    have hq := (torusProjection_surjective (torusProjection x)).choose_spec
    obtain ⟨k, hk⟩ := torusProjection_fiber hq
    dsimp [F]
    rw [hk, hg, lattice_sum_periodic, ← hg]
  have hc : Continuous F := isQuotientMap_torusProjection.continuous_iff.mpr (by
    have heq : F ∘ torusProjection = g := funext hF
    rw [heq]
    exact g.continuous)
  exact ⟨⟨F, hc⟩, fun x => (hF x).trans (hg x)⟩

set_option maxHeartbeats 2000000 in
theorem summable_subtypeWeight (n : Type) [Fintype n] (M : ℕ) (hM : Module.finrank ℤ (integerLattice n) < M) :
    Summable (fun k : integerLattice n => ((1 + ‖k‖) ^ M)⁻¹) := by
  classical
  have hs0 : Summable (Pi.single (0 : integerLattice n) (1 : ℝ)) :=
    (hasSum_single 0 (by intro b hb; simp [hb])).summable
  have hs := hs0.add
    (ZLattice.summable_norm_pow_inv (integerLattice n) M hM)
  have hw : Summable (fun z : integerLattice n => ((1 + ‖z‖) ^ M)⁻¹) := by
    apply hs.of_nonneg_of_le (fun z => by positivity)
    intro z
    by_cases hz : z = 0
    · subst z
      simp only [norm_zero, add_zero, one_pow, inv_one, Pi.single_eq_same]
      exact le_add_of_nonneg_right (pow_nonneg (by simp) M)
    · simp only [Pi.single_eq_of_ne hz, zero_add]
      simpa only [inv_pow] using (inv_le_inv₀ (by positivity : 0 < (1 + ‖z‖) ^ M)
        (pow_pos (norm_pos_iff.mpr hz) M)).mpr
        (pow_le_pow_left₀ (norm_nonneg z) (by linarith [norm_nonneg z]) M)
  exact hw

set_option maxHeartbeats 2000000 in
theorem summable_integerWeight (n : Type) [Fintype n] (M : ℕ) (hM : Module.finrank ℤ (integerLattice n) < M) :
    Summable (fun k : n → ℤ => ((1 + ‖integerVector k‖) ^ M)⁻¹) := by
  have h := (summable_subtypeWeight n M hM).comp_injective (integerLatticeEquiv n).injective
  apply h.congr
  intro k
  rfl

/-- Schwartz decay gives locally normal convergence of all lattice translates. -/
theorem schwartz_lattice_locally_summable {n : Type} [Fintype n]
    (f : SchwartzMap (EuclideanSpace ℝ n) ℂ)
    (K : TopologicalSpace.Compacts (EuclideanSpace ℝ n)) :
    Summable (fun k : n → ℤ =>
      ‖(f.toContinuousMap.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) := by
  classical
  let M := Module.finrank ℤ (integerLattice n) + 1
  let C := 2 ^ M * ((Finset.Iic (M, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hC : 0 ≤ C := by positivity
  have hb (x : EuclideanSpace ℝ n) : (1 + ‖x‖) ^ M * ‖f x‖ ≤ C := by
    simpa [C] using (SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (M, 0)) (k := M) (n := 0) le_rfl le_rfl f x)
  obtain ⟨R, hR, hbound⟩ := K.isCompact.isBounded.exists_pos_norm_le
  have hmajor (k : n → ℤ) (x : K) :
      ‖f (integerVector k + x)‖ ≤ C * (1 + R) ^ M * ((1 + ‖integerVector k‖) ^ M)⁻¹ := by
    have hnorm : 1 + ‖integerVector k‖ ≤ (1 + R) * (1 + ‖integerVector k + x‖) := by
      have ht := norm_sub_le (integerVector k + (x : EuclideanSpace ℝ n)) x
      have hx := hbound x x.property
      simp only [add_sub_cancel_right] at ht
      nlinarith [norm_nonneg (integerVector k + (x : EuclideanSpace ℝ n))]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖integerVector k‖) hnorm M
    rw [mul_pow] at hp
    have hmul := mul_le_mul_of_nonneg_right hp (norm_nonneg (f (integerVector k + x)))
    have hdecay := mul_le_mul_of_nonneg_left (hb (integerVector k + x))
      (pow_nonneg (by linarith : 0 ≤ 1 + R) M)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  apply ((summable_integerWeight n M (by dsimp [M]; omega)).mul_left (C * (1 + R) ^ M)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro k
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact hmajor k x

theorem mFourier_torusProjection {n : Type} [Fintype n] (k : n → ℤ)
    (x : EuclideanSpace ℝ n) :
    UnitAddTorus.mFourier k (torusProjection x) =
      Complex.exp (((2 * Real.pi * ⟪x, integerVector k⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProjection,
    fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, integerVector, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

theorem latticeFourierSample_eq_fourier {n : Type} [Fintype n]
    (f : EuclideanSpace ℝ n → ℂ) (k : n → ℤ) :
    latticeFourierSample f k = 𝓕 f (integerVector k) := by
  rw [latticeFourierSample, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mFourier_torusProjection]
  have hneg : integerVector (-k) = -integerVector k := by ext i; simp [integerVector]
  simp only [hneg, inner_neg_right, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, smul_eq_mul]
  congr 2
  ring

theorem summable_schwartz_lattice {n : Type} [Fintype n]
    (f : SchwartzMap (EuclideanSpace ℝ n) ℂ) :
    Summable (fun k : n → ℤ => f (integerVector k)) := by
  have hs := ContinuousMap.summable_of_locally_summable_norm (schwartz_lattice_locally_summable f)
  have ha := ((ContinuousMap.evalCLM ℂ (0 : EuclideanSpace ℝ n)).hasSum hs.hasSum).summable
  apply ha.congr
  intro k
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addLeft,
    add_zero]
  rfl

/-- Poisson summation on the full Euclidean integer lattice, in every finite dimension. -/
theorem schwartz_poisson {n : Type} [Fintype n] (f : SchwartzMap (EuclideanSpace ℝ n) ℂ)
    (x : EuclideanSpace ℝ n) :
    (∑' k : n → ℤ, f (integerVector k + x)) =
      ∑' k : n → ℤ, 𝓕 f (integerVector k) *
        UnitAddTorus.mFourier k (torusProjection x) := by
  obtain ⟨F, hF⟩ := exists_continuous_periodization f.toContinuousMap
    (schwartz_lattice_locally_summable f)
  have hs : Summable (latticeFourierSample (f : EuclideanSpace ℝ n → ℂ)) := by
    convert summable_schwartz_lattice (𝓕 f) using 1
    funext k
    rw [latticeFourierSample_eq_fourier, SchwartzMap.fourier_coe]
  simpa only [latticeFourierSample_eq_fourier, ← SchwartzMap.fourier_coe] using
    poisson_of_continuous_periodization f.integrable F hF hs x
end

section
open MeasureTheory
open scoped RealInnerProductSpace FourierTransform

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E8 := EuclideanSpace ℝ (Fin 4 ⊕ Fin 4)

theorem summable_shift {n : Type} [Fintype n]
    (f : SchwartzMap (EuclideanSpace ℝ n) ℂ) (x : EuclideanSpace ℝ n) :
    Summable (fun k : n → ℤ => f (integerVector k + x)) := by
  have hs := ContinuousMap.summable_of_locally_summable_norm (schwartz_lattice_locally_summable f)
  have ha := ((ContinuousMap.evalCLM ℂ x).hasSum hs.hasSum).summable
  apply ha.congr
  intro k
  rfl

/-- Poisson summation for the Fourier transform, with a shift on the dual side. -/
theorem twisted_poisson {n : Type} [Fintype n]
    (g : SchwartzMap (EuclideanSpace ℝ n) ℂ) (v : EuclideanSpace ℝ n) :
    (∑' k : n → ℤ, g (integerVector k) *
      Complex.exp (((-2 * Real.pi * ⟪integerVector k, v⟫ : ℝ) : ℂ) * Complex.I)) =
      ∑' k : n → ℤ, 𝓕 g (integerVector k + v) := by
  rw [schwartz_poisson (𝓕 g) v, ← (Equiv.neg (n → ℤ)).tsum_eq]
  apply tsum_congr
  intro k
  have hneg : integerVector (-k) = -integerVector k := by ext i; simp [integerVector]
  have h1 : 𝓕 (𝓕 g) (integerVector k) = g (-integerVector k) := by
    have h2 : 𝓕⁻ (𝓕 g) (-integerVector k) = g (-integerVector k) := by
      rw [FourierTransform.fourierInv_fourier_eq]
    rw [← h2, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
      SchwartzMap.fourier_coe]
  rw [h1, mFourier_torusProjection, Equiv.neg_apply, hneg, inner_neg_left,
    real_inner_comm v (integerVector k)]
  congr 3
  push_cast
  ring

def L : E8 ≃L[ℝ] E4 × E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (WithLp.toLp 2 (fun i => y (Sum.inl i)), WithLp.toLp 2 (fun i => y (Sum.inr i)))
      invFun := fun z => WithLp.toLp 2 (Sum.elim (fun i => z.1 i) (fun i => z.2 i))
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      left_inv := fun y => by
        ext i
        rcases i with i | i <;> rfl
      right_inv := fun z => rfl }

theorem L_apply (y : E8) : L y =
    (WithLp.toLp 2 (fun i => y (Sum.inl i)), WithLp.toLp 2 (fun i => y (Sum.inr i))) := rfl

theorem inner_L (y w : E8) : ⟪y, w⟫ = ⟪(L y).1, (L w).1⟫ + ⟪(L y).2, (L w).2⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, L_apply]

theorem L_mp : MeasurePreserving (fun y : E8 => L y) volume volume := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 4 ⊕ Fin 4)
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 4 ⊕ Fin 4 => ℝ)
  have h3 := (PiLp.volume_preserving_toLp (Fin 4)).prod (PiLp.volume_preserving_toLp (Fin 4))
  exact h3.comp (h2.comp h1)

theorem integral_L (F : E4 × E4 → ℂ) : ∫ y : E8, F (L y) = ∫ z : E4 × E4, F z :=
  L_mp.integral_comp L.toHomeomorph.measurableEmbedding F

def lift (f : SchwartzMap (E4 × E4) ℝ) : SchwartzMap E8 ℂ :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L f)

theorem lift_apply (f : SchwartzMap (E4 × E4) ℝ) (y : E8) : lift f y = (f (L y) : ℂ) := rfl

theorem fourier_lift (f : SchwartzMap (E4 × E4) ℝ) (w : E8) :
    𝓕 (lift f) w = ∫ z : E4 × E4, (f z : ℂ) * Complex.exp
      (-2 * (Real.pi : ℂ) * Complex.I * ((⟪z.1, (L w).1⟫ + ⟪z.2, (L w).2⟫ : ℝ) : ℂ)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_L]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [lift_apply, inner_L, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

def idx : ((Fin 4 → ℤ) × (Fin 4 → ℤ)) ≃ (Fin 4 ⊕ Fin 4 → ℤ) :=
  (Equiv.sumArrowEquivProdArrow (Fin 4) (Fin 4) ℤ).symm

theorem L_idx (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) : L (integerVector (idx p)) =
    (WithLp.toLp 2 (fun i => (p.1 i : ℝ)), WithLp.toLp 2 (fun i => (p.2 i : ℝ))) := rfl

theorem final : OMA.R_arxiv_2206_15373_R1_H2_R1.H1 := by
  intro f v
  have hv : L (L.symm v) = v := L.apply_symm_apply v
  have hF : ∀ m : (Fin 4 → ℤ) × (Fin 4 → ℤ),
      𝓕 (lift f) (integerVector (idx m) + L.symm v) =
      ∫ z : E4 × E4, (f z : ℂ) * Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I * ((⟪z.1, WithLp.toLp 2 (fun i => (m.1 i : ℝ)) + v.1⟫ +
          ⟪z.2, WithLp.toLp 2 (fun i => (m.2 i : ℝ)) + v.2⟫ : ℝ) : ℂ)) := by
    intro m
    rw [fourier_lift, map_add, hv, L_idx]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := (summable_schwartz_lattice (lift f)).comp_injective idx.injective
    have h2 := Complex.reCLM.summable h
    exact h2.congr fun p => rfl
  · exact ((summable_shift (𝓕 (lift f)) (L.symm v)).comp_injective idx.injective).congr
      fun m => (hF m)
  · have h := twisted_poisson (lift f) (L.symm v)
    rw [← idx.tsum_eq, ← idx.tsum_eq (fun k => 𝓕 (lift f) (integerVector k + L.symm v))] at h
    rw [← tsum_congr hF, ← h]
    apply tsum_congr
    intro p
    rw [lift_apply, inner_L, hv, L_idx]
    congr 2
    push_cast
    ring

end

end
end OMA.P_arxiv_2206_15373_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2206_15373_R1_H2_R1.H1 :=
  OMA.P_arxiv_2206_15373_R1_H2_R1_H1.final
