-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2409_03687
import Mathlib

/- Reduction for arxiv-2409.03687 (Theorem 1.1: complex moments of the derivative of
the characteristic polynomial of a Haar-random U(n) matrix inside the unit disk).

This reduction establishes:
1. Compactness, second-countability, and uniqueness of the left-invariant Borel
   probability measure on U(n), reducing arbitrary Haar measures to a canonical witness.
2. The complete s = 0 case for all ‖z‖ < 1.
3. Exact evaluation of characteristic U 0 = 1 and deriv (characteristic U) 0 = -trace (star U).
4. Rotational invariance via left multiplication by scalar unitary matrices, reducing
   arbitrary z with ‖z‖ < 1 to real r with 0 ≤ r < 1.
5. A clean split into H1 (the z = 0 positive integer moment case, Diaconis-Shahshahani)
   and H2 (the remaining real radial cases 0 ≤ r < 1, -1 < s.re, s ≠ 0). -/

open Filter MeasureTheory
open scoped Topology

namespace OMA.R_arxiv_2409_03687_R1

private lemma secondCountable_uGroup (n : ℕ) :
    SecondCountableTopology (OMA.S_arxiv_2409_03687.UGroup n) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    show SecondCountableTopology (Fin n → Fin n → ℂ) from inferInstance
  exact Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal

private lemma compact_uGroup (n : ℕ) :
    CompactSpace (OMA.S_arxiv_2409_03687.UGroup n) := by
  have hclosed : IsClosed
      (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    have hset : (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        {A : Matrix (Fin n) (Fin n) ℂ | A * star A = 1} := by
      ext A
      exact Matrix.mem_unitaryGroup_iff
    rw [hset]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have hsub : (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆
      Set.pi Set.univ (fun _ : Fin n =>
        Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1)) := by
    intro A hA i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmul : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
    have hjj : (star A * A) j j = 1 := by simp [hmul]
    have hsum : ∑ r : Fin n, ‖A r j‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hjj
      simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hle : ‖A i j‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun r _ => sq_nonneg ‖A r j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (A i j)]
  have hbox : IsCompact
      (Set.pi Set.univ (fun _ : Fin n =>
        Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1)) :
        Set (Matrix (Fin n) (Fin n) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hcomp : IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    hbox.of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hcomp

private lemma haar_unique (n : ℕ)
    (μ₁ μ₂ : @Measure (OMA.S_arxiv_2409_03687.UGroup n) (borel _))
    (h1p : @IsProbabilityMeasure _ (borel _) μ₁)
    (h2p : @IsProbabilityMeasure _ (borel _) μ₂)
    (h1i : @Measure.IsMulLeftInvariant _ (borel _) _ μ₁)
    (h2i : @Measure.IsMulLeftInvariant _ (borel _) _ μ₂) :
    μ₁ = μ₂ := by
  let _ : MeasurableSpace (OMA.S_arxiv_2409_03687.UGroup n) := borel _
  have : BorelSpace (OMA.S_arxiv_2409_03687.UGroup n) := ⟨rfl⟩
  have : SecondCountableTopology (OMA.S_arxiv_2409_03687.UGroup n) := secondCountable_uGroup n
  have : CompactSpace (OMA.S_arxiv_2409_03687.UGroup n) := compact_uGroup n
  have : IsProbabilityMeasure μ₁ := h1p
  have : IsProbabilityMeasure μ₂ := h2p
  have : μ₁.IsMulLeftInvariant := h1i
  have : μ₂.IsMulLeftInvariant := h2i
  let K₀ : TopologicalSpace.PositiveCompacts (OMA.S_arxiv_2409_03687.UGroup n) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp [Set.univ_nonempty]⟩
  have e1 := Measure.haarMeasure_unique μ₁ K₀
  have e2 := Measure.haarMeasure_unique μ₂ K₀
  have hu1 : μ₁ (K₀ : Set (OMA.S_arxiv_2409_03687.UGroup n)) = 1 := measure_univ
  have hu2 : μ₂ (K₀ : Set (OMA.S_arxiv_2409_03687.UGroup n)) = 1 := measure_univ
  rw [hu1, one_smul] at e1
  rw [hu2, one_smul] at e2
  exact e1.trans e2.symm

private lemma characteristic_zero {n : ℕ} (U : OMA.S_arxiv_2409_03687.UGroup n) :
    OMA.S_arxiv_2409_03687.characteristic U 0 = 1 := by
  simp [OMA.S_arxiv_2409_03687.characteristic]

private lemma characteristic_eq_sum {n : ℕ} (U : OMA.S_arxiv_2409_03687.UGroup n) (z : ℂ) :
    OMA.S_arxiv_2409_03687.characteristic U z =
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i) := by
  unfold OMA.S_arxiv_2409_03687.characteristic
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1

private lemma characteristic_differentiable {n : ℕ} (U : OMA.S_arxiv_2409_03687.UGroup n) :
    Differentiable ℂ (OMA.S_arxiv_2409_03687.characteristic U) := by
  have heq : OMA.S_arxiv_2409_03687.characteristic U =
      fun z => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i) :=
    funext (characteristic_eq_sum U)
  rw [heq]
  refine Differentiable.fun_sum fun σ _ => ?_
  refine (differentiable_const _).mul ?_
  have hfp : Differentiable ℂ
      (∏ i : Fin n, fun z : ℂ =>
        (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i) := by
    refine Differentiable.finsetProd (𝕜 := ℂ) (u := Finset.univ)
      (f := fun i z => (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i)
      fun i _ => ?_
    exact (differentiable_const _).sub (differentiable_id.mul (differentiable_const _))
  have hfun : (∏ i : Fin n, fun z : ℂ =>
      (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i) =
      (fun z : ℂ => ∏ i : Fin n,
        ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i)) := by
    funext z
    exact Finset.prod_apply z Finset.univ _
  rwa [hfun] at hfp

private lemma hasDerivAt_characteristic_zero {n : ℕ} (U : OMA.S_arxiv_2409_03687.UGroup n) :
    HasDerivAt (OMA.S_arxiv_2409_03687.characteristic U) (-Matrix.trace (star U.val)) 0 := by
  have heq : OMA.S_arxiv_2409_03687.characteristic U =
      fun z => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i) :=
    funext (characteristic_eq_sum U)
  rw [heq]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt
        (fun z => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i))
        (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ j : Fin n,
            (∏ i ∈ Finset.univ.erase j,
              ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - 0 * (star U.val) (σ i) i)) *
            (-(star U.val) (σ j) j))
        0 := by
    intro σ
    have hprod :
        HasDerivAt
          (fun z : ℂ => ∏ i : Fin n,
            ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i))
          (∑ j : Fin n,
            (∏ i ∈ Finset.univ.erase j,
              ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - 0 * (star U.val) (σ i) i)) *
            (-(star U.val) (σ j) j))
          0 := by
      have hfp :
          HasDerivAt
            (∏ i : Fin n, fun z : ℂ =>
              (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i)
            (∑ j : Fin n,
              (∏ i ∈ Finset.univ.erase j,
                ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - 0 * (star U.val) (σ i) i)) •
              (-(star U.val) (σ j) j))
            0 := by
        refine HasDerivAt.finsetProd (𝕜 := ℂ) (u := Finset.univ)
          (f := fun i z => (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i)
          (f' := fun i => -(star U.val) (σ i) i)
          fun i _ => ?_
        have h1 : HasDerivAt (fun _ : ℂ => (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i) 0 0 :=
          hasDerivAt_const 0 _
        have h2 : HasDerivAt (fun z : ℂ => z * (star U.val) (σ i) i) ((star U.val) (σ i) i) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).mul_const ((star U.val) (σ i) i)
        simpa using h1.fun_sub h2
      have hfun :
          (∏ i : Fin n, fun z : ℂ =>
            (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i) =
          (fun z : ℂ => ∏ i : Fin n,
            ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - z * (star U.val) (σ i) i)) := by
        funext z
        exact Finset.prod_apply z Finset.univ _
      rw [hfun] at hfp
      simpa [smul_eq_mul] using hfp
    exact hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hterm σ)
  have hval :
      (∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ j : Fin n,
            (∏ i ∈ Finset.univ.erase j,
              ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - 0 * (star U.val) (σ i) i)) *
            (-(star U.val) (σ j) j)) =
      -Matrix.trace (star U.val) := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp [Matrix.trace, Matrix.diag, Matrix.one_apply]
    · intro σ _ hσ
      suffices hzero :
          ∑ j : Fin n,
            (∏ i ∈ Finset.univ.erase j,
              ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - 0 * (star U.val) (σ i) i)) *
            (-(star U.val) (σ j) j) = 0 by
        rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hmoved : ∃ a : Fin n, σ a ≠ a := by
        by_contra h
        push Not at h
        exact hσ (Equiv.ext h)
      obtain ⟨a, ha⟩ := hmoved
      have hex : ∃ i ∈ Finset.univ.erase j, σ i ≠ i := by
        by_cases haj : a = j
        · refine ⟨σ j, ?_, ?_⟩
          · rw [Finset.mem_erase]
            exact ⟨haj ▸ ha, Finset.mem_univ _⟩
          · intro hfix
            exact (haj ▸ ha) (σ.injective hfix)
        · exact ⟨a, Finset.mem_erase.mpr ⟨haj, Finset.mem_univ _⟩, ha⟩
      obtain ⟨i, hi, hne⟩ := hex
      have hpi : ∏ x ∈ Finset.univ.erase j,
          ((1 : Matrix (Fin n) (Fin n) ℂ) (σ x) x - 0 * (star U.val) (σ x) x) = 0 := by
        refine Finset.prod_eq_zero hi ?_
        simp [hne]
      rw [hpi, zero_mul]
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  rwa [hval] at hsum

private lemma deriv_characteristic_zero {n : ℕ} (U : OMA.S_arxiv_2409_03687.UGroup n) :
    deriv (OMA.S_arxiv_2409_03687.characteristic U) 0 = -Matrix.trace (star U.val) :=
  (hasDerivAt_characteristic_zero U).deriv

private lemma kummerAtOne_zero (a : ℂ) :
    OMA.S_arxiv_2409_03687.kummerAtOne a 0 = 1 := by
  unfold OMA.S_arxiv_2409_03687.kummerAtOne
  rw [tsum_eq_single 0]
  · simp [ascPochhammer_zero]
  · intro k hk
    simp [zero_pow hk]

private lemma derivativePower_zero_nat {n : ℕ} (k : ℕ) (U : OMA.S_arxiv_2409_03687.UGroup n) :
    OMA.S_arxiv_2409_03687.derivativePower 0 (k : ℂ) U =
      (‖Matrix.trace (star U.val)‖ : ℂ) ^ (2 * k) := by
  unfold OMA.S_arxiv_2409_03687.derivativePower
  rw [deriv_characteristic_zero, norm_neg]
  have hexp : (2 : ℂ) * (k : ℂ) = ((2 * k : ℕ) : ℂ) := by push_cast; ring
  rw [hexp]
  exact Complex.cpow_natCast (‖Matrix.trace (star U.val)‖ : ℂ) (2 * k)

private lemma derivativePower_s_zero {n : ℕ} (z : ℂ) (U : OMA.S_arxiv_2409_03687.UGroup n) :
    OMA.S_arxiv_2409_03687.derivativePower z 0 U = 1 := by
  unfold OMA.S_arxiv_2409_03687.derivativePower
  simp [Complex.cpow_zero]

private lemma derivativePower_rot_invariance {n : ℕ} (u : ℂ) (hu : ‖u‖ = 1) (r : ℝ) (s : ℂ) :
    ∃ V : OMA.S_arxiv_2409_03687.UGroup n,
      ∀ U : OMA.S_arxiv_2409_03687.UGroup n,
        OMA.S_arxiv_2409_03687.derivativePower (r : ℂ) s (V * U) =
          OMA.S_arxiv_2409_03687.derivativePower ((r : ℂ) * u) s U := by
  have hu_mul : u * star u = 1 := by
    rw [RCLike.star_def, Complex.mul_conj']
    simp [hu]
  let V : OMA.S_arxiv_2409_03687.UGroup n :=
    ⟨star u • (1 : Matrix (Fin n) (Fin n) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, star_star, mul_smul_comm, mul_one, smul_smul]
      rw [hu_mul, one_smul]⟩
  refine ⟨V, fun U => ?_⟩
  have hchar : ∀ w : ℂ,
      OMA.S_arxiv_2409_03687.characteristic (V * U) w =
        OMA.S_arxiv_2409_03687.characteristic U (w * u) := by
    intro w
    unfold OMA.S_arxiv_2409_03687.characteristic
    have hVU : (V * U).val = star u • U.val := by
      change (star u • (1 : Matrix (Fin n) (Fin n) ℂ)) * U.val = star u • U.val
      simp
    rw [hVU, star_smul, star_star, smul_smul]
  have hderiv :
      deriv (OMA.S_arxiv_2409_03687.characteristic (V * U)) (r : ℂ) =
        deriv (OMA.S_arxiv_2409_03687.characteristic U) ((r : ℂ) * u) * u := by
    have hfn : OMA.S_arxiv_2409_03687.characteristic (V * U) =
        fun w => OMA.S_arxiv_2409_03687.characteristic U (w * u) := funext hchar
    rw [hfn]
    have hd1 : HasDerivAt (OMA.S_arxiv_2409_03687.characteristic U)
        (deriv (OMA.S_arxiv_2409_03687.characteristic U) ((r : ℂ) * u)) ((r : ℂ) * u) :=
      (characteristic_differentiable U ((r : ℂ) * u)).hasDerivAt
    have hd2 : HasDerivAt (fun w : ℂ => w * u) u (r : ℂ) := by
      simpa using (hasDerivAt_id (r : ℂ)).mul_const u
    exact (hd1.comp (r : ℂ) hd2).deriv
  unfold OMA.S_arxiv_2409_03687.derivativePower
  rw [hderiv, norm_mul, hu, mul_one]

private lemma integrable_and_integral_rot {n : ℕ}
    (μ : @Measure (OMA.S_arxiv_2409_03687.UGroup n) (borel _))
    (hinv : @Measure.IsMulLeftInvariant _ (borel _) _ μ)
    (z s : ℂ) :
    letI : MeasurableSpace (OMA.S_arxiv_2409_03687.UGroup n) := borel _
    (Integrable (OMA.S_arxiv_2409_03687.derivativePower z s) μ ↔
      Integrable (OMA.S_arxiv_2409_03687.derivativePower ((‖z‖ : ℝ) : ℂ) s) μ) ∧
    (∫ U : OMA.S_arxiv_2409_03687.UGroup n,
        OMA.S_arxiv_2409_03687.derivativePower z s U ∂μ =
      ∫ U : OMA.S_arxiv_2409_03687.UGroup n,
        OMA.S_arxiv_2409_03687.derivativePower ((‖z‖ : ℝ) : ℂ) s U ∂μ) := by
  let _ : MeasurableSpace (OMA.S_arxiv_2409_03687.UGroup n) := borel _
  have : BorelSpace (OMA.S_arxiv_2409_03687.UGroup n) := ⟨rfl⟩
  have : μ.IsMulLeftInvariant := hinv
  have : MeasurableMul (OMA.S_arxiv_2409_03687.UGroup n) :=
    ⟨fun g => (continuous_const.mul continuous_id).measurable,
     fun g => (continuous_id.mul continuous_const).measurable⟩
  by_cases hz : z = 0
  · subst hz
    simp
  · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr hz
    let u : ℂ := z / (‖z‖ : ℂ)
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
    have hru : ((‖z‖ : ℝ) : ℂ) * u = z := by
      dsimp [u]
      exact mul_div_cancel₀ z hnorm_ne
    obtain ⟨V, hV⟩ := derivativePower_rot_invariance (n := n) u hu ‖z‖ s
    have hfun : OMA.S_arxiv_2409_03687.derivativePower z s =
        fun U => OMA.S_arxiv_2409_03687.derivativePower ((‖z‖ : ℝ) : ℂ) s (V * U) := by
      funext U
      rw [hV U, hru]
    constructor
    · rw [hfun]
      have hmp : MeasurePreserving (fun U : OMA.S_arxiv_2409_03687.UGroup n => V * U) μ μ :=
        measurePreserving_mul_left μ V
      have hemb : MeasurableEmbedding (fun U : OMA.S_arxiv_2409_03687.UGroup n => V * U) :=
        (MeasurableEquiv.mulLeft V).measurableEmbedding
      exact hmp.integrable_comp_emb (g := OMA.S_arxiv_2409_03687.derivativePower ((‖z‖ : ℝ) : ℂ) s) hemb
    · rw [hfun]
      exact integral_mul_left_eq_self
        (OMA.S_arxiv_2409_03687.derivativePower ((‖z‖ : ℝ) : ℂ) s) V

def H1 : Prop :=
  letI : ∀ n, MeasurableSpace (OMA.S_arxiv_2409_03687.UGroup n) := fun _ => borel _
  ∃ μ : (n : ℕ) → Measure (OMA.S_arxiv_2409_03687.UGroup n),
    (∀ n, IsProbabilityMeasure (μ n)) ∧
    (∀ n, Measure.IsMulLeftInvariant (μ n)) ∧
    ∀ k : ℕ, 1 ≤ k →
      (∀ᶠ n : ℕ in atTop,
        Integrable (fun U : OMA.S_arxiv_2409_03687.UGroup n =>
          (‖Matrix.trace (star U.val)‖ : ℂ) ^ (2 * k)) (μ n)) ∧
      Tendsto
        (fun n : ℕ =>
          ∫ U : OMA.S_arxiv_2409_03687.UGroup n,
            (‖Matrix.trace (star U.val)‖ : ℂ) ^ (2 * k) ∂(μ n))
        atTop (𝓝 (k.factorial : ℂ))

def H2 : Prop :=
  letI : ∀ n, MeasurableSpace (OMA.S_arxiv_2409_03687.UGroup n) := fun _ => borel _
  ∃ μ : (n : ℕ) → Measure (OMA.S_arxiv_2409_03687.UGroup n),
    (∀ n, IsProbabilityMeasure (μ n)) ∧
    (∀ n, Measure.IsMulLeftInvariant (μ n)) ∧
    ∀ (r : ℝ) (s : ℂ), 0 ≤ r → r < 1 → -1 < s.re → s ≠ 0 →
      ¬ (r = 0 ∧ ∃ k : ℕ, 1 ≤ k ∧ s = (k : ℂ)) →
      let t : ℂ := (r : ℂ) ^ 2
      (∀ᶠ n : ℕ in atTop,
        Integrable (OMA.S_arxiv_2409_03687.derivativePower (r : ℂ) s) (μ n)) ∧
      Tendsto
        (fun n : ℕ =>
          ∫ U : OMA.S_arxiv_2409_03687.UGroup n,
            OMA.S_arxiv_2409_03687.derivativePower (r : ℂ) s U ∂(μ n))
        atTop
        (𝓝 (Complex.exp (-(s ^ 2 * t)) * Complex.Gamma (s + 1) /
          Complex.cpow (1 - t) (s ^ 2 + 2 * s) *
          OMA.S_arxiv_2409_03687.kummerAtOne (s + 1) (s ^ 2 * t)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2409_03687.main := by
  intro h1 h2 μ hprob hinv z s hz hs
  let _ : ∀ n, MeasurableSpace (OMA.S_arxiv_2409_03687.UGroup n) := fun _ => borel _
  change
    (∀ᶠ n : ℕ in atTop, Integrable (OMA.S_arxiv_2409_03687.derivativePower z s) (μ n)) ∧
    Tendsto (fun n : ℕ => ∫ U : OMA.S_arxiv_2409_03687.UGroup n,
      OMA.S_arxiv_2409_03687.derivativePower z s U ∂(μ n)) atTop
      (𝓝 (Complex.exp (-(s ^ 2 * ((‖z‖ : ℂ) ^ 2))) * Complex.Gamma (s + 1) /
        Complex.cpow (1 - ((‖z‖ : ℂ) ^ 2)) (s ^ 2 + 2 * s) *
        OMA.S_arxiv_2409_03687.kummerAtOne (s + 1) (s ^ 2 * ((‖z‖ : ℂ) ^ 2))))
  by_cases hs0 : s = 0
  · subst hs0
    have hrhs :
        Complex.exp (-((0 : ℂ) ^ 2 * ((‖z‖ : ℂ) ^ 2))) * Complex.Gamma ((0 : ℂ) + 1) /
          Complex.cpow (1 - ((‖z‖ : ℂ) ^ 2)) ((0 : ℂ) ^ 2 + 2 * 0) *
          OMA.S_arxiv_2409_03687.kummerAtOne ((0 : ℂ) + 1) ((0 : ℂ) ^ 2 * ((‖z‖ : ℂ) ^ 2)) = 1 := by
      simp [Complex.Gamma_one, Complex.cpow_zero, kummerAtOne_zero]
    rw [hrhs]
    constructor
    · refine Eventually.of_forall fun n => ?_
      have : IsProbabilityMeasure (μ n) := hprob n
      have hfn : OMA.S_arxiv_2409_03687.derivativePower (n := n) z 0 = fun _ => (1 : ℂ) :=
        funext (derivativePower_s_zero (n := n) z)
      rw [hfn]
      exact integrable_const (1 : ℂ)
    · have hint : (fun n : ℕ => ∫ U : OMA.S_arxiv_2409_03687.UGroup n,
          OMA.S_arxiv_2409_03687.derivativePower z 0 U ∂(μ n)) = fun _ => (1 : ℂ) := by
        funext n
        have : IsProbabilityMeasure (μ n) := hprob n
        simp [derivativePower_s_zero]
      rw [hint]
      exact tendsto_const_nhds
  · have hrot_int : ∀ n : ℕ,
        Integrable (OMA.S_arxiv_2409_03687.derivativePower z s) (μ n) ↔
          Integrable (OMA.S_arxiv_2409_03687.derivativePower ((‖z‖ : ℝ) : ℂ) s) (μ n) :=
      fun n => (integrable_and_integral_rot (μ n) (hinv n) z s).1
    have hrot_val : ∀ n : ℕ,
        (∫ U : OMA.S_arxiv_2409_03687.UGroup n,
          OMA.S_arxiv_2409_03687.derivativePower z s U ∂(μ n)) =
        ∫ U : OMA.S_arxiv_2409_03687.UGroup n,
          OMA.S_arxiv_2409_03687.derivativePower ((‖z‖ : ℝ) : ℂ) s U ∂(μ n) :=
      fun n => (integrable_and_integral_rot (μ n) (hinv n) z s).2
    simp_rw [hrot_int, hrot_val]
    by_cases hcase : ‖z‖ = 0 ∧ ∃ k : ℕ, 1 ≤ k ∧ s = (k : ℂ)
    · obtain ⟨hz0, k, hk1, rfl⟩ := hcase
      obtain ⟨μ₁, h1p, h1i, h1lim⟩ := h1
      have hμeq : ∀ n, μ n = μ₁ n := fun n =>
        haar_unique n (μ n) (μ₁ n) (hprob n) (h1p n) (hinv n) (h1i n)
      obtain ⟨hint1, htend1⟩ := h1lim k hk1
      rw [hz0]
      have hrhs :
          Complex.exp (-((k : ℂ) ^ 2 * ((0 : ℝ) : ℂ) ^ 2)) * Complex.Gamma ((k : ℂ) + 1) /
            Complex.cpow (1 - ((0 : ℝ) : ℂ) ^ 2) ((k : ℂ) ^ 2 + 2 * (k : ℂ)) *
            OMA.S_arxiv_2409_03687.kummerAtOne ((k : ℂ) + 1)
              ((k : ℂ) ^ 2 * ((0 : ℝ) : ℂ) ^ 2) = (k.factorial : ℂ) := by
        simp [Complex.Gamma_nat_eq_factorial, kummerAtOne_zero]
      rw [hrhs]
      simp only [Complex.ofReal_zero]
      have hfn : ∀ n, OMA.S_arxiv_2409_03687.derivativePower (n := n) 0 (k : ℂ) =
          fun U : OMA.S_arxiv_2409_03687.UGroup n =>
            (‖Matrix.trace (star U.val)‖ : ℂ) ^ (2 * k) :=
        fun n => funext (derivativePower_zero_nat (n := n) k)
      constructor
      · refine hint1.mono fun n hn => ?_
        rw [hμeq n, hfn n]
        exact hn
      · have heq : (fun n : ℕ =>
            ∫ U : OMA.S_arxiv_2409_03687.UGroup n,
              OMA.S_arxiv_2409_03687.derivativePower 0 (k : ℂ) U ∂(μ n)) =
            (fun n : ℕ =>
              ∫ U : OMA.S_arxiv_2409_03687.UGroup n,
                (‖Matrix.trace (star U.val)‖ : ℂ) ^ (2 * k) ∂(μ₁ n)) := by
          funext n
          rw [hμeq n, hfn n]
        rw [heq]
        exact htend1
    · obtain ⟨μ₂, h2p, h2i, h2lim⟩ := h2
      have hμeq : ∀ n, μ n = μ₂ n := fun n =>
        haar_unique n (μ n) (μ₂ n) (hprob n) (h2p n) (hinv n) (h2i n)
      obtain ⟨hint2, htend2⟩ := h2lim ‖z‖ s (norm_nonneg z) hz hs hs0 hcase
      constructor
      · refine hint2.mono fun n hn => ?_
        rw [hμeq n]
        exact hn
      · have heq : (fun n : ℕ =>
            ∫ U : OMA.S_arxiv_2409_03687.UGroup n,
              OMA.S_arxiv_2409_03687.derivativePower ((‖z‖ : ℝ) : ℂ) s U ∂(μ n)) =
            (fun n : ℕ =>
              ∫ U : OMA.S_arxiv_2409_03687.UGroup n,
                OMA.S_arxiv_2409_03687.derivativePower ((‖z‖ : ℝ) : ℂ) s U ∂(μ₂ n)) := by
          funext n
          rw [hμeq n]
        rw [heq]
        exact htend2

end OMA.R_arxiv_2409_03687_R1
