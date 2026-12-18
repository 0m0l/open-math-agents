import OMAStatements.S_mo_484056
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence

namespace OMA.S_mo_484056

open Filter Set MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Topology Interval MatrixOrder RealInnerProductSpace InnerProductSpace

theorem meshCov_hermitian (p : Bool) (x : ℝ) (n : ℕ) : (meshCov p x n).IsHermitian := by
  ext i j
  change star (meshCov p x n j i) = meshCov p x n i j
  simp only [star_trivial, meshCov, Matrix.of_apply, incrementCov, kernel]
  rw [min_comm (sample p x n (true, j)) (sample p x n (true, i)),
    min_comm (sample p x n (true, j)) (sample p x n (false, i)),
    min_comm (sample p x n (false, j)) (sample p x n (true, i)),
    min_comm (sample p x n (false, j)) (sample p x n (false, i))]
  ring

noncomputable instance : IsProbabilityMeasure chiSquareOne :=
  Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable (fun z : ℝ => z ^ 2) (gaussianReal 0 1))

private theorem mesh_limit (f : ℝ → ℝ) (hf : Continuous f) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (a / (n + 1 : ℕ)) *
      ∑ j : Fin (n + 1), f (grid a n j)) atTop (𝓝 (∫ t in (0 : ℝ)..a, f t)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  have hc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0 : ℝ) a) hf.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp hc (ε / (2 * a)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (a / δ)
  refine ⟨N, fun n hn => ?_⟩
  let h : ℝ := a / (n + 1 : ℕ)
  have nn : (0 : ℝ) < (↑(n + 1) : ℝ) := by positivity
  have hp : 0 < h := div_pos ha nn
  have hd : h < δ := by
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hh : a / δ < (↑(n + 1) : ℝ) := by push_cast; linarith
    rw [div_lt_iff₀ hδ] at hh
    exact (div_lt_iff₀ nn).2 (by linarith [hh])
  have hend : grid a n (n + 1) = a := by
    dsimp [grid]
    field_simp
  have hzero : grid a n 0 = 0 := by simp [grid]
  have inc (k : ℕ) : grid a n (k + 1) - grid a n k = h := by
    simp [grid, h, Nat.cast_add_one, add_mul]
  have mono : Monotone (grid a n) := fun i j hij =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hp.le
  have whole : (∑ k ∈ Finset.range (n + 1),
      ∫ t in grid a n k..grid a n (k + 1), f t) = ∫ t in (0 : ℝ)..a, f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => hf.intervalIntegrable _ _), hzero, hend]
  have bound (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      ‖h * f (grid a n k) - (∫ t in grid a n k..grid a n (k + 1), f t)‖
        ≤ (ε / (2 * a)) * h := by
    have hk' : k + 1 ≤ n + 1 := Finset.mem_range.mp hk
    have hab := mono (Nat.le_succ k)
    have hconst : (∫ _ in grid a n k..grid a n (k + 1), f (grid a n k)) =
        h * f (grid a n k) := by simp [intervalIntegral.integral_const, inc, smul_eq_mul]
    rw [← hconst, ← intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    rw [← abs_of_pos hp, ← inc k]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hab] at ht
    have hlow : 0 ≤ grid a n k := hzero ▸ mono (Nat.zero_le k)
    have hup := mono hk'
    rw [hend] at hup
    have htk : grid a n k ≤ t := ht.1.le
    have hdist : dist (grid a n k) t < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htk)]
      linarith [ht.2, inc k]
    exact (hu (grid a n k) ⟨hlow, hab.trans hup⟩ t
      ⟨hlow.trans htk, ht.2.trans hup⟩ hdist).le
  rw [dist_eq_norm, Fin.sum_univ_eq_sum_range (fun k : ℕ => f (grid a n k)),
    ← whole, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1),
        ‖h * f (grid a n k) - (∫ t in grid a n k..grid a n (k + 1), f t)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), (ε / (2 * a)) * h := Finset.sum_le_sum bound
    _ < ε := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnh : (↑(n + 1) : ℝ) * h = a := hend
      calc
        _ = ε / 2 := by
          rw [mul_left_comm, hnh]
          field_simp
        _ < ε := by linarith

private theorem endpoint_pos (p : Bool) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 < endpoint p x := by
  cases p
  · simp [endpoint, sub_pos.mpr hx.2]
  · simp [endpoint]

private theorem sample_mem (p : Bool) {x : ℝ} (hx : x ∈ Ioo 0 1) (n : ℕ)
    (i : Bool × Fin (n + 1)) : sample p x n i ∈ Icc 0 1 := by
  obtain ⟨b, j⟩ := i
  let a := endpoint p x
  have ha := endpoint_pos p hx
  have hp : (0 : ℝ) < (↑(n + 1) : ℝ) := by positivity
  have hj : (j.val : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast j.isLt.le
  have hg0 : 0 ≤ grid a n j := by unfold grid; positivity
  have hg1 : grid a n j ≤ a := by
    rw [grid, ← mul_div_assoc, div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right hj ha.le).trans_eq (mul_comm _ _)
  cases p <;> cases b
  · exact ⟨hg0, hg1.trans (by simp [a, endpoint]; linarith [hx.1])⟩
  · change _ + x ∈ Icc 0 1
    change grid a n j + x ∈ Icc 0 1
    change grid a n j ≤ 1 - x at hg1
    exact ⟨by linarith [hx.1], by linarith⟩
  · exact ⟨hg0, hg1⟩
  · change (if grid a n j + x ≤ 1 then grid a n j + x
      else grid a n j + x - 1) ∈ Icc 0 1
    change grid a n j ≤ 1 at hg1
    split <;> rename_i h
    · exact ⟨by linarith [hx.1], h⟩
    · exact ⟨by linarith, by linarith [hx.2]⟩

private theorem continuous_shifted (p : Bool) (x : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hends : f 1 = f 0) : Continuous (fun t => f (shifted p x t)) := by
  cases p
  · exact hf.comp (continuous_id.add continuous_const)
  · have hshift : (fun t => f (shifted true x t)) =
          (Iic (1 - x)).piecewise (fun t => f (t + x)) (fun t => f (t + x - 1)) := by
      funext t
      have ht : t + x ≤ 1 ↔ t ≤ 1 - x := by constructor <;> intro h <;> linarith
      by_cases ht' : t ≤ 1 - x <;> simp [shifted, ht, ht', piecewise]
    rw [hshift]
    apply Continuous.piecewise _ (hf.comp (continuous_id.add continuous_const))
      (hf.comp ((continuous_id.add continuous_const).sub continuous_const))
    intro t ht
    rw [frontier_Iic, mem_singleton_iff] at ht
    subst t
    simpa using hends

private theorem centered_gaussian_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {C : Matrix ι ι ℝ}
    (h : CenteredGaussianWith μ C) (hC : C.IsHermitian) :
    C.PosSemidef ∧ μ = multivariateGaussian 0 C := by
  let := h.gaussian
  have hp : C.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hC fun x => by
    simpa only [star_trivial, h.cov] using
      (covarianceBilin_self_nonneg (μ := μ) (toLp 2 x))
  refine ⟨hp, IsGaussian.ext (by simpa [id] using h.mean) ?_⟩
  ext a b
  rw [h.cov, covarianceBilin_multivariateGaussian hp]

private theorem gaussian_square_law {ι : Type} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (hp : C.PosSemidef) :
    (multivariateGaussian 0 C).map (fun z => ‖z‖ ^ 2) =
      (Measure.pi (fun _ : ι => chiSquareOne)).map
        (fun z => ∑ i, hC.eigenvalues i * z i) := by
  let b := hC.eigenvectorBasis
  let U : (ι → ℝ) → EuclideanSpace ℝ ι := fun z => ∑ i, z i • b i
  let D := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) C
  have hD : IsSelfAdjoint D := (CFC.sqrt_nonneg C).isSelfAdjoint.map _
  have hDD : D * D = L := by
    dsimp [D, L]
    rw [← map_mul, CFC.sqrt_mul_sqrt_self _ hp.nonneg]
  have hLb (i : ι) : L (b i) = hC.eigenvalues i • b i := by
    apply (ofLp_injective 2)
    simpa [L, b, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply] using hC.mulVec_eigenvectorBasis i
  have hval (z : ι → ℝ) : ‖D (U z)‖ ^ 2 = ∑ i, hC.eigenvalues i * (z i) ^ 2 := by
    calc
      ‖D (U z)‖ ^ 2 = ⟪D (U z), D (U z)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪U z, L (U z)⟫_ℝ := by
        rw [← D.adjoint_inner_right, hD.adjoint_eq, ← hDD]
        rfl
      _ = ∑ i, hC.eigenvalues i * (z i) ^ 2 := by
        simp only [U, map_sum, map_smul, hLb, sum_inner, inner_sum,
          real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
        simp [mul_comm, mul_assoc, pow_two]
  have hπ : Measure.pi (fun _ : ι => chiSquareOne) =
      (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun z i => z i ^ 2) := by
    symm
    exact Measure.pi_map_pi (fun _ => (by fun_prop : AEMeasurable
      (fun z : ℝ => z ^ 2) (gaussianReal 0 1)))
  have hU : Measurable U := by unfold U; fun_prop
  have hDmeas : Measurable D := D.continuous.measurable
  rw [multivariateGaussian, show (fun x => (0 : EuclideanSpace ℝ ι) + D x) = D by
    ext x i; simp, Measure.map_map (by fun_prop) hDmeas,
    stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map (by fun_prop) hU,
    hπ, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  exact hval z

private theorem mesh_distribution {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ → Ω → ℝ} (hB : IsBridge P B)
    (p : Bool) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ∃ laws : ℕ → ProbabilityMeasure ℝ, ∃ law : ProbabilityMeasure ℝ,
      (∀ n, (laws n : Measure ℝ) = approxLaw p x n (meshCov_hermitian p x n)) ∧
      (law : Measure ℝ) = P.map (energy B p x) ∧
      Tendsto laws atTop (𝓝 law) := by
  let a := endpoint p x
  let r (n : ℕ) := Real.sqrt (a / (n + 1 : ℕ))
  have hr (n : ℕ) : r n ^ 2 = a / (n + 1 : ℕ) := by
    apply Real.sq_sqrt
    exact div_nonneg (endpoint_pos p hx).le (by positivity)
  let z (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin (n + 1)) :=
    toLp 2 (fun i => r n * (B (sample p x n (true, i)) ω - B (sample p x n (false, i)) ω))
  let Y (n : ℕ) (ω : Ω) := ‖z n ω‖ ^ 2
  have hz (n : ℕ) : AEMeasurable (z n) P := by
    exact (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i => ((hB.coordinate _).sub (hB.coordinate _)).const_mul _)
  have hY (n : ℕ) : AEMeasurable (Y n) P := (hz n).norm.pow_const 2
  have hLaw (n : ℕ) : P.map (Y n) = approxLaw p x n (meshCov_hermitian p x n) := by
    have hcenter : CenteredGaussianWith (P.map (z n)) (meshCov p x n) := by
      simpa only [z, meshCov, hr n, a] using hB.finiteLaw (Fin (n + 1))
        (fun i => sample p x n (false, i)) (fun i => sample p x n (true, i)) (r n)
        (fun i => sample_mem p hx n (false, i)) (fun i => sample_mem p hx n (true, i))
    obtain ⟨hp, hμ⟩ := centered_gaussian_eq hcenter (meshCov_hermitian p x n)
    change P.map ((fun z : EuclideanSpace ℝ (Fin (n + 1)) => ‖z‖ ^ 2) ∘ z n) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hz n), hμ]
    exact gaussian_square_law (meshCov_hermitian p x n) hp
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (energy B p x ω)) := by
    filter_upwards [hB.paths] with ω hω
    let f (t : ℝ) := (B (shifted p x t) ω - B t ω) ^ 2
    have hf : Continuous f :=
      ((continuous_shifted p x hω.1 (hω.2.2.trans hω.2.1.symm)).sub hω.1).pow 2
    simpa only [Y, z, EuclideanSpace.real_norm_sq_eq, ofLp_toLp, mul_pow, hr,
      ← Finset.mul_sum, sample, ↓reduceIte, Bool.false_eq_true, if_false, f, energy, a]
      using mesh_limit f hf (endpoint_pos p hx)
  have hQ := aemeasurable_of_tendsto_metrizable_ae atTop hY hlim
  let hWeak := tendstoInDistribution_of_ae_tendsto hY hQ hlim
  exact ⟨fun n => ⟨P.map (Y n), Measure.isProbabilityMeasure_map (hY n)⟩,
    ⟨P.map (energy B p x), Measure.isProbabilityMeasure_map hQ⟩, hLaw, rfl, hWeak.tendsto⟩

/-- Covariance of the periodic increments as a function of time separation. -/
private noncomputable def cyclicCov (x d : ℝ) : ℝ :=
  max (x - d) 0 + max (x + d - 1) 0 - x ^ 2

private theorem cyclicCov_reflect (x d : ℝ) : cyclicCov x (1 - d) = cyclicCov x d := by
  unfold cyclicCov
  rw [show x - (1 - d) = x + d - 1 by ring,
    show x + (1 - d) - 1 = x - d by ring, add_comm]

private theorem incrementCov_swap (s u t v : ℝ) :
    incrementCov s u t v = incrementCov t v s u := by
  unfold incrementCov kernel
  rw [min_comm u v, min_comm u t, min_comm s v, min_comm s t]
  ring

private theorem periodic_incrementCov {x s t : ℝ} (hx : x ∈ Ioo 0 1)
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    incrementCov s (shifted true x s) t (shifted true x t) = cyclicCov x |t - s| := by
  wlog hst : s ≤ t generalizing s t
  · rw [incrementCov_swap, ← abs_neg (t - s), neg_sub]
    exact this ht hs (le_of_not_ge hst)
  rcases hx with ⟨hx0, hx1⟩
  rcases hs with ⟨hs0, hs1⟩
  rcases ht with ⟨ht0, ht1⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  simp only [shifted, ↓reduceIte]
  unfold cyclicCov incrementCov kernel
  by_cases hu : s + x ≤ 1
  · by_cases hv : t + x ≤ 1
    · rw [if_pos hu, if_pos hv, min_eq_left (by linarith : s + x ≤ t + x),
        min_eq_left (by linarith : s ≤ t + x), min_eq_left hst,
        max_eq_right (by linarith : x + (t - s) - 1 ≤ 0)]
      by_cases h : s + x ≤ t
      · rw [min_eq_left h, max_eq_right (by linarith : x - (t - s) ≤ 0)]
        ring
      · rw [min_eq_right (le_of_not_ge h), max_eq_left (by linarith : 0 ≤ x - (t - s))]
        ring
    · rw [if_pos hu, if_neg hv, min_eq_right (by linarith : t + x - 1 ≤ s + x),
        min_eq_left hst]
      by_cases h₁ : s + x ≤ t
      · rw [min_eq_left h₁, max_eq_right (by linarith : x - (t - s) ≤ 0)]
        by_cases h₂ : s ≤ t + x - 1
        · rw [min_eq_left h₂, max_eq_left (by linarith : 0 ≤ x + (t - s) - 1)]
          ring
        · rw [min_eq_right (le_of_not_ge h₂), max_eq_right (by linarith : x + (t - s) - 1 ≤ 0)]
          ring
      · rw [min_eq_right (le_of_not_ge h₁), max_eq_left (by linarith : 0 ≤ x - (t - s))]
        by_cases h₂ : s ≤ t + x - 1
        · rw [min_eq_left h₂, max_eq_left (by linarith : 0 ≤ x + (t - s) - 1)]
          ring
        · rw [min_eq_right (le_of_not_ge h₂), max_eq_right (by linarith : x + (t - s) - 1 ≤ 0)]
          ring
  · have hv : ¬ t + x ≤ 1 := by linarith
    rw [if_neg hu, if_neg hv, min_eq_left (by linarith : s + x - 1 ≤ t + x - 1),
      min_eq_left (by linarith : s + x - 1 ≤ t), min_eq_left hst]
    by_cases h : s ≤ t + x - 1
    · rw [min_eq_left h, max_eq_left (by linarith : 0 ≤ x + (t - s) - 1)]
      have : t - s ≤ x := by linarith
      rw [max_eq_left (sub_nonneg.mpr this)]
      ring
    · rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith : x + (t - s) - 1 ≤ 0)]
      have : t - s ≤ x := by linarith
      rw [max_eq_left (sub_nonneg.mpr this)]
      ring

private theorem periodic_mesh_cov (x : ℝ) (hx : x ∈ Ioo 0 1)
    (n : ℕ) (i j : Fin (n + 1)) :
    meshCov true x n i j = (1 / (n + 1 : ℕ)) * cyclicCov x (grid 1 n ((j - i : Fin (n + 1)).val)) := by
  have hs := sample_mem true hx n (false, i)
  have ht := sample_mem true hx n (false, j)
  change grid 1 n i ∈ Icc 0 1 at hs
  change grid 1 n j ∈ Icc 0 1 at ht
  change _ * incrementCov (grid 1 n i) (shifted true x (grid 1 n i))
    (grid 1 n j) (shifted true x (grid 1 n j)) = _
  rw [periodic_incrementCov hx hs ht]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  by_cases h : i ≤ j
  · have hcast : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
    have hs : grid 1 n i ≤ grid 1 n j := by
      exact mul_le_mul_of_nonneg_right hcast (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    have hd : grid 1 n ((j - i : Fin (n + 1)).val) = grid 1 n j - grid 1 n i := by
      simp [grid, Fin.sub_val_of_le h, Nat.cast_sub h, sub_mul]
    rw [hd]
    rfl
  · have hcast : (j.val : ℝ) ≤ i.val := by exact_mod_cast le_of_not_ge h
    have hs : grid 1 n j ≤ grid 1 n i := by
      exact mul_le_mul_of_nonneg_right hcast (by positivity)
    rw [abs_of_nonpos (sub_nonpos.mpr hs), neg_sub]
    have hsub := Fin.intCast_val_sub_eq_sub_add_ite j i
    rw [if_neg h] at hsub
    have hsubR : ((j - i).val : ℝ) = (j.val : ℝ) - i.val + (n + 1 : ℕ) := by
      exact_mod_cast hsub
    have hd : grid 1 n ((j - i : Fin (n + 1)).val) = 1 - (grid 1 n i - grid 1 n j) := by
      simp only [grid, hsubR]
      field_simp
      ring
    rw [hd, cyclicCov_reflect]
    rfl

private theorem sum_eigenvalues_sq {ι : Type} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) :
    ∑ i, hC.eigenvalues i ^ 2 = ∑ i, ∑ j, C i j ^ 2 := by
  have hsymm (i j : ι) : C j i = C i j := by
    have hij := congrFun (congrFun hC.eq i) j
    simpa only [Matrix.conjTranspose_apply, star_trivial] using hij
  calc
    _ = (C * C).trace := by
      conv_rhs =>
        rw [hC.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
        Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
      simp [pow_two]
    _ = _ := by simp [Matrix.trace, Matrix.mul_apply, hsymm, pow_two]

private theorem abs_eigenvalue_le_row_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) {M : ℝ}
    (hrows : ∀ i, ∑ j, |C i j| ≤ M) (k : ι) : |hC.eigenvalues k| ≤ M := by
  let v := hC.eigenvectorBasis k
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => |v i|) (Finset.univ_nonempty_iff.mpr ⟨k⟩)
  have hle (j : ι) : |v j| ≤ |v i| := hi j (Finset.mem_univ j)
  have hp : 0 < |v i| := by
    by_contra! hn
    have hz (j : ι) : v j = 0 := abs_nonpos_iff.mp ((hle j).trans hn)
    exact (hC.eigenvectorBasis.orthonormal.ne_zero k) (PiLp.ext hz)
  have hmul := congrFun (hC.mulVec_eigenvectorBasis k) i
  change ∑ j, C i j * v j = hC.eigenvalues k * v i at hmul
  refine le_of_mul_le_mul_right (a := |v i|) ?_ hp
  calc
    _ = |∑ j, C i j * v j| := by rw [hmul, abs_mul]
    _ ≤ ∑ j, |C i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |C i j| * |v i| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hle j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hrows i) hp.le

private theorem integral_affine_sq (a b c d : ℝ) :
    (∫ t in a..b, (c + d * t) ^ 2) =
      (c ^ 2 * b + c * d * b ^ 2 + d ^ 2 * b ^ 3 / 3) -
        (c ^ 2 * a + c * d * a ^ 2 + d ^ 2 * a ^ 3 / 3) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    convert (((hasDerivAt_id t).const_mul (c ^ 2)).add
      (((hasDerivAt_id t).pow 2).const_mul (c * d))).add
      ((((hasDerivAt_id t).pow 3).const_mul (d ^ 2)).div_const 3) using 1
    · funext u; rfl
    · simp only [id, Nat.cast_ofNat, Nat.reduceSub]; ring
  · exact (by fun_prop : Continuous fun t => (c + d * t) ^ 2).intervalIntegrable _ _

private theorem periodic_cov_sq_integral {x : ℝ} (hx : 0 < x) (hhalf : x < 1 / 2) :
    (∫ t in (0 : ℝ)..1, cyclicCov x t ^ 2) = 2 * x ^ 3 / 3 - x ^ 4 := by
  have hf : Continuous (fun t => cyclicCov x t ^ 2) := by unfold cyclicCov; fun_prop
  have hleft : (∫ t in (0 : ℝ)..x, cyclicCov x t ^ 2) =
      ∫ t in (0 : ℝ)..x, (x - x ^ 2 + (-1) * t) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.le] at ht
    dsimp [cyclicCov]
    rw [max_eq_left (by linarith [ht.2] : 0 ≤ x - t),
      max_eq_right (by linarith [ht.2] : x + t - 1 ≤ 0)]
    ring
  have hmid : (∫ t in x..(1 - x), cyclicCov x t ^ 2) =
      ∫ t in x..(1 - x), (-(x ^ 2) + 0 * t) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : x ≤ 1 - x)] at ht
    dsimp [cyclicCov]
    rw [max_eq_right (by linarith [ht.1] : x - t ≤ 0),
      max_eq_right (by linarith [ht.2] : x + t - 1 ≤ 0)]
    ring
  have hright : (∫ t in (1 - x)..1, cyclicCov x t ^ 2) =
      ∫ t in (1 - x)..1, (x - 1 - x ^ 2 + 1 * t) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : 1 - x ≤ 1)] at ht
    dsimp [cyclicCov]
    rw [max_eq_right (by linarith [ht.1] : x - t ≤ 0),
      max_eq_left (by linarith [ht.1] : 0 ≤ x + t - 1)]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (1 - x)) (hf.intervalIntegrable (1 - x) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 x) (hf.intervalIntegrable x (1 - x)), hleft, hmid, hright]
  simp only [integral_affine_sq]
  ring

private theorem periodic_eigenvalues_sq_limit {x : ℝ} (hx : x ∈ Ioo 0 (1 / 2)) :
    Tendsto (fun n : ℕ => ∑ i, (meshCov_hermitian true x n).eigenvalues i ^ 2)
      atTop (𝓝 (2 * x ^ 3 / 3 - x ^ 4)) := by
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hf : Continuous (fun d => cyclicCov x d ^ 2) := by unfold cyclicCov; fun_prop
  rw [← periodic_cov_sq_integral hx.1 hx.2]
  convert mesh_limit _ hf zero_lt_one using 1
  ext n
  rw [sum_eigenvalues_sq]
  simp_rw [periodic_mesh_cov x hx' n, mul_pow]
  have hrotate (i : Fin (n + 1)) : (∑ j : Fin (n + 1), cyclicCov x (grid 1 n ((j - i : Fin (n + 1)).val)) ^ 2)
      = ∑ j : Fin (n + 1), cyclicCov x (grid 1 n j) ^ 2 := by
    exact (Equiv.subRight i).sum_comp (fun j : Fin (n + 1) => cyclicCov x (grid 1 n j) ^ 2)
  simp_rw [← Finset.mul_sum, hrotate, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn : (↑(n + 1) : ℝ) ≠ 0 := by positivity
  field_simp

private noncomputable def cyclicBound (x d : ℝ) : ℝ :=
  max (x - d) 0 + max (x + d - 1) 0 + x ^ 2

private theorem cyclicBound_integral {x : ℝ} (hx : x ∈ Ioo 0 (1 / 2)) :
    (∫ t in (0 : ℝ)..1, cyclicBound x t) = 2 * x ^ 2 := by
  have hx1 : x ≤ 1 := by linarith [hx.2]
  have hm : 0 ≤ 1 - x := by linarith
  have hL : Continuous (fun t => max (x - t) 0) := by fun_prop
  have hR : Continuous (fun t => max (x + t - 1) 0) := by fun_prop
  have hLeft : (∫ t in (0 : ℝ)..1, max (x - t) 0) = x ^ 2 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hL.intervalIntegrable 0 x) (hL.intervalIntegrable x 1)]
    have h₁ : (∫ t in (0 : ℝ)..x, max (x - t) 0) = ∫ t in (0 : ℝ)..x, x - t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx.1.le] at ht
      exact max_eq_left (sub_nonneg.mpr ht.2)
    have h₂ : (∫ t in x..(1 : ℝ), max (x - t) 0) = ∫ _ in x..(1 : ℝ), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx1] at ht
      exact max_eq_right (sub_nonpos.mpr ht.1)
    rw [h₁, h₂, intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable 0 x)
      (show IntervalIntegrable (fun t : ℝ => t) volume 0 x from continuous_id.intervalIntegrable _ _)]
    simp [integral_id]
    ring
  have hRight : (∫ t in (0 : ℝ)..1, max (x + t - 1) 0) = x ^ 2 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hR.intervalIntegrable 0 (1 - x)) (hR.intervalIntegrable (1 - x) 1)]
    have h₁ : (∫ t in (0 : ℝ)..(1 - x), max (x + t - 1) 0) =
        ∫ _ in (0 : ℝ)..(1 - x), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hm] at ht
      exact max_eq_right (by linarith [ht.2])
    have h₂ : (∫ t in (1 - x)..(1 : ℝ), max (x + t - 1) 0) =
        ∫ t in (1 - x)..(1 : ℝ), (x - 1) + t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith [hx.1] : 1 - x ≤ 1)] at ht
      change max (x + t - 1) 0 = x - 1 + t
      rw [max_eq_left (by linarith [ht.1] : 0 ≤ x + t - 1)]
      ring
    rw [h₁, h₂, intervalIntegral.integral_add
      (continuous_const.intervalIntegrable (1 - x) 1)
      (show IntervalIntegrable (fun t : ℝ => t) volume (1 - x) 1 from continuous_id.intervalIntegrable _ _)]
    simp [integral_id]
    ring
  unfold cyclicBound
  rw [intervalIntegral.integral_add (f := fun t => max (x - t) 0 + max (x + t - 1) 0)
      (g := fun _ => x ^ 2) ((hL.add hR).intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_add (hL.intervalIntegrable _ _) (hR.intervalIntegrable _ _),
      hLeft, hRight]
  simp
  ring

private theorem periodic_eigenvalues_bound {x : ℝ} (hx : x ∈ Ioo 0 (1 / 2)) :
    ∀ᶠ n : ℕ in atTop, ∀ i, |(meshCov_hermitian true x n).eigenvalues i| ≤ 3 * x ^ 2 := by
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hf : Continuous (cyclicBound x) := by unfold cyclicBound; fun_prop
  have hlim := mesh_limit _ hf zero_lt_one
  rw [cyclicBound_integral hx] at hlim
  have hsmall : 2 * x ^ 2 < 3 * x ^ 2 := by nlinarith [sq_pos_of_pos hx.1]
  filter_upwards [hlim.eventually_lt_const hsmall] with n hn k
  apply abs_eigenvalue_le_row_bound _ _ k
  intro i
  calc
    _ ≤ ∑ j : Fin (n + 1), (1 / (n + 1 : ℕ)) * cyclicBound x (grid 1 n ((j - i : Fin (n + 1)).val)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [periodic_mesh_cov x hx' n, abs_mul, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold cyclicCov cyclicBound
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg x)])
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hrotate := (Equiv.subRight i).sum_comp (fun j : Fin (n + 1) => cyclicBound x (grid 1 n j))
      change (∑ j : Fin (n + 1), cyclicBound x (grid 1 n ((j - i : Fin (n + 1)).val))) = _ at hrotate
      rw [hrotate]
      exact hn.le

private noncomputable def squareLog (u : ℝ) : ℂ :=
  -Complex.log (1 - 2 * (u : ℂ) * Complex.I) / 2 - (u : ℂ) * Complex.I

private theorem charFun_centered_chiSquare (u : ℝ) :
    charFun (chiSquareOne.map (fun z => z - 1)) u = Complex.exp (squareLog u) := by
  let A : ℝ := 2 * Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  let w (u : ℝ) : ℂ := 1 - 2 * (u : ℂ) * Complex.I
  have hwre (u : ℝ) : (w u).re = 1 := by simp [w, Complex.mul_re, Complex.mul_im]
  have hwnz (u : ℝ) : w u ≠ 0 := by
    intro hv
    have := hwre u
    rw [hv] at this
    norm_num at this
  have hwarg (u : ℝ) : (w u).arg ≠ Real.pi :=
    ne_of_lt ((Complex.arg_lt_pi_div_two_iff.mpr (.inl (by rw [hwre]; norm_num))).trans
      (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi))
  have hf (u : ℝ) : charFun chiSquareOne u =
      ((Real.sqrt A)⁻¹ : ℝ) • ((A : ℂ) * (w u)⁻¹) ^ (1 / 2 : ℂ) := by
    rw [chiSquareOne, charFun_apply, integral_map (by fun_prop) (by fun_prop),
      integral_gaussianReal_eq_integral_smul (by norm_num)]
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    have hi : (fun z : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(z ^ 2) / 2)) • Complex.exp (⟪z ^ 2, u⟫_ℝ * Complex.I)) =
        (fun z : ℝ => (Real.sqrt A)⁻¹ • Complex.exp (-(w u / 2) * (z : ℂ) ^ 2)) := by
      funext z
      rw [mul_smul]
      change (Real.sqrt A)⁻¹ • (Real.exp (-(z ^ 2) / 2) • _) = _
      congr 1
      rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [w, real_inner_comm, Real.inner_apply, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    rw [hi, integral_smul, integral_gaussian_complex (by simp [hwre])]
    congr 2
    dsimp [A]
    push_cast
    field_simp [hwnz u]
  have hlog (u : ℝ) : Complex.log ((A : ℂ) * (w u)⁻¹) =
      (Real.log A : ℂ) - Complex.log (w u) := by
    rw [Complex.log_ofReal_mul hA (inv_ne_zero (hwnz u)), Complex.log_inv _ (hwarg u)]
    ring
  have hfactor (u : ℝ) : ((A : ℂ) * (w u)⁻¹) ^ (1 / 2 : ℂ) =
      Complex.exp ((Real.log A : ℂ) / 2) * Complex.exp (-Complex.log (w u) / 2) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne')
      (inv_ne_zero (hwnz u))), hlog, ← Complex.exp_add]
    congr 1
    ring
  have hnorm : ((Real.sqrt A)⁻¹ : ℝ) • Complex.exp ((Real.log A : ℂ) / 2) = 1 := by
    have h := hf 0
    rw [hfactor] at h
    simpa [w] using h.symm
  have hs (v : ℝ) : charFun chiSquareOne v = Complex.exp (-Complex.log (w v) / 2) := by
    rw [hf, hfactor, ← smul_mul_assoc, hnorm, one_mul]
  rw [show (fun z : ℝ => z - 1) = (· + -1) by funext z; ring,
    charFun_map_add_const, hs, ← Complex.exp_add]
  congr 1
  simp [squareLog, w, sub_eq_add_neg]

private theorem squareLog_error {u : ℝ} (h : |u| ≤ 1 / 4) :
    ‖squareLog u + (u : ℂ) ^ 2‖ ≤ 3 * |u| ^ 3 := by
  let z : ℂ := -2 * (u : ℂ) * Complex.I
  have hz : ‖z‖ = 2 * |u| := by simp [z, Real.norm_eq_abs]
  have hz' : ‖z‖ < 1 := by rw [hz]; linarith
  have he := Complex.norm_log_sub_logTaylor_le 2 hz'
  have ht : Complex.logTaylor 3 z = z - z ^ 2 / 2 := by
    norm_num [Complex.logTaylor, Finset.sum_range_succ]
    ring
  rw [ht, hz] at he
  have heq : squareLog u + (u : ℂ) ^ 2 =
      (-1 / 2 : ℂ) * (Complex.log (1 + z) - (z - z ^ 2 / 2)) := by
    unfold squareLog
    rw [show (1 : ℂ) - 2 * (u : ℂ) * Complex.I = 1 + z by dsimp [z]; ring]
    simp only [z]
    have hI := Complex.I_sq
    linear_combination (u : ℂ) ^ 2 * hI
  rw [heq, norm_mul]
  norm_num
  have hden : 0 < 1 - 2 * |u| := by linarith
  have hi : (1 - 2 * |u|)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hden]
    linarith
  have hg := mul_le_mul_of_nonneg_left hi (show 0 ≤ (2 * |u|) ^ 3 by positivity)
  nlinarith [abs_nonneg u, pow_nonneg (abs_nonneg u) 3]

private theorem charFun_weighted_centered {ι : Type} [Fintype ι] (b : ι → ℝ) (t : ℝ) :
    charFun ((Measure.pi (fun _ : ι => chiSquareOne)).map
      (fun z => ∑ i, b i * (z i - 1))) t =
        Complex.exp (∑ i, squareLog (b i * t)) := by
  classical
  have hind : iIndepFun (fun (i : ι) (z : ι → ℝ) => b i * (z i - 1))
      (Measure.pi (fun _ : ι => chiSquareOne)) :=
    iIndepFun_pi (μ := fun _ : ι => chiSquareOne) (X := fun i z => b i * (z - 1))
      (fun _ => by fun_prop)
  rw [hind.charFun_map_fun_sum_eq_prod (fun i =>
    ((measurable_pi_apply i).aemeasurable.sub_const 1).const_mul (b i)),
    Finset.prod_apply, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [charFun_map_mul_comp ((measurable_pi_apply i).aemeasurable.sub_const 1)]
  have hmap : (Measure.pi (fun _ : ι => chiSquareOne)).map (fun z => z i - 1) =
      chiSquareOne.map (fun z => z - 1) := by
    rw [show (fun z : ι → ℝ => z i - 1) = (fun z : ℝ => z - 1) ∘ (fun z => z i) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), (measurePreserving_eval _ i).map_eq]
  rw [hmap, charFun_centered_chiSquare]

private theorem periodic_trace {x : ℝ} (hx : x ∈ Ioo 0 1) (n : ℕ) :
    ∑ i, (meshCov_hermitian true x n).eigenvalues i = x - x ^ 2 := by
  have htrace := (meshCov_hermitian true x n).trace_eq_sum_eigenvalues
  change (meshCov true x n).trace = ∑ i, (meshCov_hermitian true x n).eigenvalues i at htrace
  rw [← htrace]
  simp only [Matrix.trace, Matrix.diag, periodic_mesh_cov x hx n, sub_self,
    Fin.val_zero, grid, Nat.cast_zero, zero_mul, cyclicCov, sub_zero,
    max_eq_left hx.1.le, max_eq_right (sub_nonpos.mpr hx.2.le),
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem energy_aemeasurable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ → Ω → ℝ} (hB : IsBridge P B)
    (p : Bool) {x : ℝ} (hx : x ∈ Ioo 0 1) : AEMeasurable (energy B p x) P := by
  obtain ⟨_, ν, _, hν, _⟩ := mesh_distribution hB p hx
  by_contra h
  have he := congrArg (fun μ : Measure ℝ => μ univ) hν
  simp [Measure.map_of_not_aemeasurable h] at he

private noncomputable def normalized {Ω : Type} (B : ℝ → Ω → ℝ) (p : Bool) (x : ℝ)
    (ω : Ω) : ℝ :=
  if x ∈ Ioo 0 1 then (energy B p x ω - x) / (x * Real.sqrt x) else 0

private theorem normalized_aemeasurable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ → Ω → ℝ} (hB : IsBridge P B)
    (p : Bool) (x : ℝ) : AEMeasurable (normalized B p x) P := by
  unfold normalized
  split
  · exact ((energy_aemeasurable hB p ‹_›).sub_const _).div_const _
  · exact aemeasurable_const

private theorem sum_squareLog_error {ι : Type} [Fintype ι] (b : ι → ℝ) {M : ℝ}
    (hm : M ≤ 1 / 4) (hb : ∀ i, |b i| ≤ M) :
    ‖(∑ i, squareLog (b i)) + (↑(∑ i, b i ^ 2) : ℂ)‖ ≤
      3 * M * ∑ i, b i ^ 2 := by
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (squareLog_error ((hb i).trans hm)).trans ?_
  rw [pow_succ, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left (hb i) (sq_nonneg (b i))]

private theorem periodic_clt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ → Ω → ℝ} (hB : IsBridge P B) :
    TendstoInDistribution (normalized B true) (𝓝[>] (0 : ℝ)) id
      (fun _ => P) (gaussianReal 0 (4 / 3)) := by
  refine ⟨normalized_aemeasurable hB true, by fun_prop, ?_⟩
  refine Filter.tendsto_of_seq_tendsto (fun seq hseq => ?_)
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  refine (show Tendsto (fun x => charFun (P.map (normalized B true x)) t)
    (𝓝[>] (0 : ℝ)) _ from ?_).comp hseq
  simp only [Measure.map_id]
  let l := 𝓝[>] (0 : ℝ)
  have h₀ : Tendsto (fun x : ℝ => x) l (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp h₀
  let M (x : ℝ) := 3 * |t| * Real.sqrt x
  have hM : Tendsto M l (𝓝 0) := by simpa [M] using hr.const_mul (3 * |t|)
  have hpos : ∀ᶠ x in l, x ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hex (x : ℝ) (hx : x ∈ Ioo 0 (1 / 2)) :
      ∃ n, (∀ i, |(meshCov_hermitian true x n).eigenvalues i| ≤ 3 * x ^ 2) ∧
        |(∑ i, (meshCov_hermitian true x n).eigenvalues i ^ 2) -
          (2 * x ^ 3 / 3 - x ^ 4)| < x ^ 4 ∧
        dist (charFun ((approxLaw true x n (meshCov_hermitian true x n)).map (fun z => (z - x) / (x * Real.sqrt x))) t)
          (charFun (P.map (normalized B true x)) t) < x := by
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    obtain ⟨μn, μ, hμn, hμ, hlim⟩ := mesh_distribution hB true hx'
    let f (z : ℝ) := (z - x) / (x * Real.sqrt x)
    have hc : Continuous f := by unfold f; fun_prop
    have hmap := (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp hlim
    have hchar := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hmap t
    have hen := (Metric.tendsto_nhds.mp hchar) x hx.1
    have hev := Metric.tendsto_nhds.mp (periodic_eigenvalues_sq_limit hx) (x ^ 4) (pow_pos hx.1 _)
    apply Filter.Eventually.exists (f := atTop)
    filter_upwards [periodic_eigenvalues_bound hx, hev, hen] with n hbound hvar hcf
    refine ⟨hbound, by simpa only [Real.dist_eq] using hvar, ?_⟩
    change dist (charFun ((μn n : Measure ℝ).map f) t)
      (charFun ((μ : Measure ℝ).map f) t) < x at hcf
    rw [hμn, hμ, AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable
      (energy_aemeasurable hB true hx')] at hcf
    have hnrm : normalized B true x = f ∘ energy B true x := funext fun _ => if_pos hx'
    rwa [← hnrm] at hcf
  let n (x : ℝ) : ℕ := if hx : x ∈ Ioo 0 (1 / 2) then (hex x hx).choose else 0
  let b (x : ℝ) (i : Fin (n x + 1)) :=
    t / (x * Real.sqrt x) * (meshCov_hermitian true x (n x)).eigenvalues i
  let v (x : ℝ) := ∑ i, b x i ^ 2
  let F (x : ℝ) : ℂ := (∑ i, squareLog (b x i)) - (Real.sqrt x * t : ℝ) * Complex.I
  have hv : Tendsto v l (𝓝 (t ^ 2 * (2 / 3))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ?_ (by simpa using h₀.const_mul (2 * t ^ 2))
    filter_upwards [hpos] with x hx
    have hh := (hex x hx).choose_spec.2.1
    have hrx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.1.le
    have hden : 0 < x ^ 3 := pow_pos hx.1 _
    have hn : n x = (hex x hx).choose := dif_pos hx
    rw [← hn] at hh
    have hv' : v x = t ^ 2 * (∑ i, (meshCov_hermitian true x (n x)).eigenvalues i ^ 2) / x ^ 3 := by
      simp only [v, b, mul_pow, div_pow, hrx, ← Finset.mul_sum]
      rw [← pow_succ, div_mul_eq_mul_div]
    rw [Real.dist_eq, hv', div_sub' hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have hnorm := abs_lt.mp hh
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hnorm.1.le (sq_nonneg t),
      mul_le_mul_of_nonneg_left hnorm.2.le (sq_nonneg t)]
  have he : Tendsto (fun x => (∑ i, squareLog (b x i)) + (v x : ℂ)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun x => 3 * M x * v x)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hpos, hM.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with x hx hm
      apply sum_squareLog_error (b x) hm.le
      intro i
      have hh := (hex x hx).choose_spec.1
      have hn : n x = (hex x hx).choose := dif_pos hx
      rw [← hn] at hh
      have hx' := hx.1
      have hrx := Real.sq_sqrt hx'.le
      have hden : 0 < x * Real.sqrt x := by positivity
      simp only [b, M, abs_mul, abs_div, abs_of_pos hden]
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      calc
        _ ≤ |t| * (3 * x ^ 2) := mul_le_mul_of_nonneg_left (hh i) (abs_nonneg t)
        _ = 3 * |t| * x * (Real.sqrt x) ^ 2 := by rw [hrx]; ring
        _ = _ := by ring
    · simpa using (hM.const_mul 3).mul hv
  have hF : Tendsto F l (𝓝 (-(t ^ 2 * (2 / 3)) : ℂ)) := by
    have hcast := Complex.continuous_ofReal.continuousAt.tendsto.comp hv
    have hshift := Complex.continuous_ofReal.continuousAt.tendsto.comp (hr.mul_const t)
    convert (he.sub hcast).sub (hshift.mul_const Complex.I) using 1
    · ext x; simp only [F, Function.comp_apply]; ring
    · simp
  have hcf : Tendsto (fun x => charFun (P.map (normalized B true x)) t) l
      (𝓝 (Complex.exp (-(t ^ 2 * (2 / 3)) : ℂ))) := by
    refine (Complex.continuous_exp.continuousAt.tendsto.comp hF).congr_dist ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₀
    filter_upwards [hpos] with x hx
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    have hn : n x = (hex x hx).choose := dif_pos hx
    have hh := (hex x hx).choose_spec.2.2
    rw [← hn] at hh
    have hc : charFun ((approxLaw true x (n x) (meshCov_hermitian true x (n x))).map
        (fun z => (z - x) / (x * Real.sqrt x))) t = Complex.exp (F x) := by
      have hden : 0 < x * Real.sqrt x := by have := hx.1; positivity
      have hshift : -(x ^ 2) / (x * Real.sqrt x) = -Real.sqrt x := by
        apply (div_eq_iff hden.ne').2
        rw [neg_mul, mul_left_comm (Real.sqrt x) x, ← pow_two, Real.sq_sqrt hx.1.le]
        ring
      unfold approxLaw
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have heq : (fun z : Fin (n x + 1) → ℝ =>
          ((∑ j, (meshCov_hermitian true x (n x)).eigenvalues j * z j) - x) / (x * Real.sqrt x)) =
          (fun z => (x * Real.sqrt x)⁻¹ *
            (∑ j, (meshCov_hermitian true x (n x)).eigenvalues j * (z j - 1)) + -Real.sqrt x) := by
        funext z
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, periodic_trace hx' (n x)]
        rw [← hshift]
        ring
      simp only [Function.comp_def]
      rw [heq]
      change charFun (Measure.map ((· + -Real.sqrt x) ∘ _) _) t = _
      have hm : AEMeasurable
          (fun z : Fin (n x + 1) → ℝ =>
            ∑ j, (meshCov_hermitian true x (n x)).eigenvalues j * (z j - 1))
          (Measure.pi (fun _ => chiSquareOne)) :=
        Finset.aemeasurable_fun_sum _ (fun j _ =>
          ((measurable_pi_apply j).aemeasurable.sub_const 1).const_mul _)
      rw [← Measure.map_map (by fun_prop) (by fun_prop),
        charFun_map_add_const, charFun_map_mul_comp hm, charFun_weighted_centered,
        ← Complex.exp_add]
      have hargs (i : Fin (n x + 1)) :
          (meshCov_hermitian true x (n x)).eigenvalues i * ((x * Real.sqrt x)⁻¹ * t) =
            t / (x * Real.sqrt x) * (meshCov_hermitian true x (n x)).eigenvalues i := by ring
      congr 1
      simp only [F, b, Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_neg, hargs]
      ring
    rw [hc] at hh
    simpa only [dist_comm, Function.comp_apply] using hh.le
  convert hcf using 1
  change 𝓝 (charFun (gaussianReal 0 (4 / 3)) t) = _
  rw [charFun_gaussianReal]
  congr 2
  norm_num <;> ring

private theorem increment_gaussian {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hB : IsBridge P B) {s t : ℝ}
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    P.map (fun ω => B t ω - B s ω) =
      gaussianReal 0 (incrementCov s t s t).toNNReal := by
  let z : Ω → EuclideanSpace ℝ (Fin 1) := fun ω => toLp 2 (fun _ => B t ω - B s ω)
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => incrementCov s t s t
  have hc : C.IsHermitian := by
    ext i j
    change star (C j i) = C i j
    simp [C]
  have hm : AEMeasurable z P :=
    (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun _ => (hB.coordinate t).sub (hB.coordinate s))
  obtain ⟨hp, hl⟩ := centered_gaussian_eq (C := C) (μ := P.map z)
    (by simpa only [one_pow, one_mul, z, C] using
      hB.finiteLaw (Fin 1) (fun _ => s) (fun _ => t) 1 (fun _ => hs) (fun _ => ht)) hc
  have he := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
    hp (i := (0 : Fin 1))).map_eq
  rw [← hl, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm] at he
  simpa [z, C, Function.comp_def] using he

private theorem boundary_lintegral_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ → Ω → ℝ} (hB : IsBridge P B) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    (∫⁻ ω, ENNReal.ofReal |normalized B true x ω - normalized B false x ω| ∂P)
      ≤ ENNReal.ofReal (Real.sqrt x) := by
  let a := 1 - x
  let d := x * Real.sqrt x
  have hd : 0 < d := by dsimp [d]; have := hx.1; positivity
  let f (t : ℝ) (ω : Ω) := (B (shifted true x t) ω - B t ω) ^ 2
  let R (n : ℕ) (ω : Ω) := (x / (n + 1 : ℕ)) / d *
    ∑ j : Fin (n + 1), f (grid x n j + a) ω
  have hR (n : ℕ) : AEMeasurable (R n) P := by
    apply AEMeasurable.const_mul
    apply Finset.aemeasurable_fun_sum
    intro j _
    exact ((hB.coordinate _).sub (hB.coordinate _)).pow_const _
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ENNReal.ofReal (R n ω)) atTop
      (𝓝 (ENNReal.ofReal |normalized B true x ω - normalized B false x ω|)) := by
    filter_upwards [hB.paths] with ω hω
    have hf : Continuous (fun t => f t ω) :=
      ((continuous_shifted true x hω.1 (hω.2.2.trans hω.2.1.symm)).sub hω.1).pow 2
    have h := (mesh_limit (fun t => f (t + a) ω)
      (hf.comp (continuous_id.add continuous_const)) hx.1).div_const d
    rw [intervalIntegral.integral_comp_add_right (f := fun t => f t ω) a,
      zero_add, show x + a = 1 by dsimp [a]; ring] at h
    have hsplit : energy B true x ω = energy B false x ω + ∫ t in a..1, f t ω := by
      rw [energy]
      change (∫ t in (0 : ℝ)..1, f t ω) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a 1)]
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (sub_nonneg.mpr hx.2.le)] at ht
      have htx : t + x ≤ 1 := by have hta : t ≤ 1 - x := ht.2; linarith
      simp [shifted, f, htx]
    have hn : 0 ≤ (∫ t in a..1, f t ω) / d :=
      div_nonneg (intervalIntegral.integral_nonneg (by dsimp [a]; linarith [hx.1])
        (fun _ _ => sq_nonneg _)) hd.le
    have he : |normalized B true x ω - normalized B false x ω| =
        (∫ t in a..1, f t ω) / d := by
      simp only [normalized, if_pos hx, hsplit, d, ← sub_div]
      convert abs_of_nonneg hn using 2 <;> ring
    rw [he]
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    simpa only [R, div_mul_eq_mul_div] using h
  have hInt (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (R n ω) ∂P) ≤ ENNReal.ofReal (Real.sqrt x) := by
    have hpoint (j : Fin (n + 1)) : ∫ ω, f (grid x n j + a) ω ∂P = x - x ^ 2 := by
      let t := grid x n j + a
      have ht0 : 0 ≤ grid x n j := by unfold grid; have := hx.1; positivity
      have hg : grid x n j ≤ x := by
        rw [grid, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have hj : (j.val : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast j.isLt.le
        exact (mul_le_mul_of_nonneg_right hj hx.1.le).trans_eq (mul_comm _ _)
      have ht : t ∈ Icc 0 1 := ⟨by dsimp [t, a]; linarith [hx.2], by dsimp [t, a]; linarith⟩
      have hu : shifted true x t ∈ Icc 0 1 := by
        simp only [shifted, ↓reduceIte]
        split <;> constructor <;> linarith [ht.1, ht.2, hx.1, hx.2]
      have hcov : incrementCov t (shifted true x t) t (shifted true x t) = x - x ^ 2 := by
        rw [periodic_incrementCov hx ht ht]
        simp [cyclicCov, max_eq_left hx.1.le, max_eq_right (sub_nonpos.mpr hx.2.le)]
      have hl := increment_gaussian hB ht hu
      rw [hcov] at hl
      have hvar := variance_fun_id_gaussianReal (μ := 0) (v := (x - x ^ 2).toNNReal)
      rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
      simp only [integral_id_gaussianReal, sub_zero, Real.coe_toNNReal' _] at hvar
      have hp : 0 ≤ x - x ^ 2 := by nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)]
      rw [max_eq_left hp] at hvar
      have hme : AEMeasurable (fun ω => B (shifted true x t) ω - B t ω) P :=
        (hB.coordinate _).sub (hB.coordinate _)
      rw [← hl, integral_map hme (by fun_prop)] at hvar
      exact hvar
    have hi (j : Fin (n + 1)) : Integrable (f (grid x n j + a)) P :=
      Integrable.of_integral_ne_zero (by rw [hpoint]; nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)])
    have hir : Integrable (R n) P :=
      (integrable_finsetSum _ fun j _ => hi j).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hir
      (ae_of_all _ fun ω => by unfold R f; have := hx.1; positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show R n = fun ω => (x / (n + 1 : ℕ)) / d *
      ∑ j : Fin (n + 1), f (grid x n j + a) ω from rfl, integral_const_mul,
      integral_finsetSum _ (fun j _ => hi j)]
    simp only [hpoint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs := Real.sq_sqrt hx.1.le
    have hp : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
    dsimp [d] at *
    have hE : x / (↑(n + 1) : ℝ) / (x * Real.sqrt x) *
        (↑(n + 1) * (x - x ^ 2)) = Real.sqrt x * (1 - x) := by
      field_simp
      nlinarith [congrArg (fun u : ℝ => u * (1 - x)) hs]
    exact hE.le.trans (by nlinarith [mul_nonneg hp.le hx.1.le])
  calc
    _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (R n ω)) atTop ∂P :=
      lintegral_congr_ae (hlim.mono (fun _ h => h.liminf_eq.symm))
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (R n ω) ∂P) atTop :=
      lintegral_liminf_le' (fun n => (hR n).ennreal_ofReal)
    _ ≤ _ := Filter.liminf_le_of_le (h := fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hInt n))

private theorem ordinary_clt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ → Ω → ℝ} (hB : IsBridge P B) :
    TendstoInDistribution (normalized B false) (𝓝[>] (0 : ℝ)) id
      (fun _ => P) (gaussianReal 0 (4 / 3)) := by
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ (periodic_clt hB)
    ?_ (normalized_aemeasurable hB false)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hr : Tendsto (fun x : ℝ => ENNReal.ofReal (Real.sqrt x) / ENNReal.ofReal ε)
      (𝓝[>] 0) (𝓝 0) := by
    simp_rw [← ENNReal.ofReal_div_of_pos hε]
    have ht : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [Function.comp_def, zero_div, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp
        (by simpa only [zero_div] using ht.div_const ε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
  · exact Eventually.of_forall fun _ => zero_le
  filter_upwards [hpos] with x hx
  let g (ω : Ω) := ENNReal.ofReal |normalized B true x ω - normalized B false x ω|
  have hg : AEMeasurable g P :=
    (((normalized_aemeasurable hB true x).sub (normalized_aemeasurable hB false x)).abs).ennreal_ofReal
  have hmark := meas_ge_le_lintegral_div hg (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top
  apply le_trans _ (hmark.trans (by gcongr; exact boundary_lintegral_bound hB hx))
  apply measure_mono
  intro ω hω
  apply ENNReal.ofReal_le_ofReal
  simpa [g, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] using hω

end OMA.S_mo_484056

open Filter Set MeasureTheory ProbabilityTheory OMA.S_mo_484056 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_484056.main := by
  intro Ω m P hP B hB p
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨laws, law, hweights, hlaw, hlim⟩ := mesh_distribution hB p hx
    exact ⟨laws, law, fun n => ⟨meshCov_hermitian p x n, hweights n⟩, hlaw, hlim⟩
  let laws (x : ℝ) : ProbabilityMeasure ℝ :=
    ⟨P.map (normalized B p x), Measure.isProbabilityMeasure_map (normalized_aemeasurable hB p x)⟩
  refine ⟨laws, fun x hx => ?_, ?_⟩
  · change P.map (normalized B p x) = _
    congr 1
    funext ω
    exact if_pos hx
  · cases p
    · simpa [laws] using (ordinary_clt hB).tendsto
    · simpa [laws] using (periodic_clt hB).tendsto
