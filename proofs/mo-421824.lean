import OMAStatements.S_mo_421824
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Prescribing real-analytic area-preserving variations (MathOverflow 421824)

We resolve MathOverflow 421824 in the affirmative for every real-analytic Riemannian `3`-manifold
`(M, g)` without boundary, every closed real-analytic surface `S`, every two-sided non-minimal
real-analytic embedding `φ : S → M` with real-analytic unit normal `N`, and every real-analytic
function `f : S → ℝ` satisfying `∫_S f H_S dA = 0`.

Outline of proof:
1. **Cauchy polydisk analyticity, complexification, and the scalar real-analytic IFT**: a
   continuous bounded separately holomorphic function on an open complex polydisk restricts on
   `ℝᵈ` (after taking real parts) to a real-analytic function; conversely, every real-analytic
   function `ℝᵈ → ℝ` extends to a bounded holomorphic function on a small complex polydisk. Via
   `OpenPartialHomeomorph.hasFPowerSeriesAt_symm`, this yields the scalar real-analytic implicit
   function theorem for `A(t, s) = A(0, 0)`.
2. **Real-analytic geodesic exponential map and Euler–Lagrange covariance**: complexified Picard
   iteration for the geodesic ODE `γ''ᶜ + ∑ Γᶜ_{ab}(γ) γ'ᵃ γ'ᵇ = 0` constructs a jointly
   real-analytic local exponential map `locExp(y, v)` in each chart of `M`; ODE uniqueness and
   covariance of the Euler–Lagrange one-form patch these maps globally along the compact surface
   `S`.
3. **Real-analyticity of the mean curvature `H_S` and the first variation identity**: in any local
   charts `(e, κ)`, differentiating `√(det(ψ_τ* g))` along a normal variation with velocity `u N`
   yields `-2 u H_{e,κ} √(det(φ* g))`, proving both chart-independence and real-analyticity of
   `H_S = meanCurvature g φ N`, and hence `∫_S H_S² dA > 0` since `φ` is non-minimal.
4. **Two-parameter normal variation and area preservation**: for
   `ψ(t, s, p) = exp_{φ(p)}((t f(p) + s H_S(p)) N(p))`, the surface area
   `A(t, s) = surfaceArea g (ψ t s)` is real-analytic near `(0, 0)` (by complexifying
   `√(det(ψ_{t,s}* g))` over a finite smooth partition of unity) with `∂_t A(0, 0) = 0` and
   `∂_s A(0, 0) = -2 ∫_S H_S² dA < 0`. Solving `A(t, σ(t)) = A(0, 0)` gives a real-analytic curve
   `σ` with `σ(0) = σ'(0) = 0`, so `Φ t p := ψ(t, σ(t), p)` is a real-analytic variation through
   embeddings preserving `Area(S, Φ_t* g)` with initial variational vector field `f N`.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace MO421824Proof

private lemma contMDiffAt_prod_dom
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {H₃ : Type*} [TopologicalSpace H₃] {J : ModelWithCorners ℝ E₃ H₃}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H₃ N]
    {n : ℕ∞ω} {f : E₁ × E₂ → N} {x : E₁ × E₂}
    (h : ContMDiffAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) J n f x) :
    ContMDiffAt 𝓘(ℝ, E₁ × E₂) J n f x := by
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  simpa only [extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.refl_prod_refl,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id,
    ModelWithCorners.range_prod, modelWithCornersSelf_coe, Set.range_id, Set.univ_prod_univ]
    using h.2

private lemma mdifferentiableAt_prod_dom
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {H₃ : Type*} [TopologicalSpace H₃] {J : ModelWithCorners ℝ E₃ H₃}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H₃ N]
    {f : E₁ × E₂ → N} {x : E₁ × E₂}
    (h : MDifferentiableAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) J f x) :
    MDifferentiableAt 𝓘(ℝ, E₁ × E₂) J f x := by
  rw [mdifferentiableAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  simpa only [writtenInExtChartAt, extChartAt_prod, extChartAt_model_space_eq_id,
    PartialEquiv.refl_prod_refl,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id,
    ModelWithCorners.range_prod, modelWithCornersSelf_coe, Set.range_id, Set.univ_prod_univ]
    using h.2

private lemma tendsto_intervalIntegral_of_tendstoUniformlyOn
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} [l.NeBot] {F : ι → ℝ → E} {f : ℝ → E} {a b : ℝ}
    (hu : TendstoUniformlyOn F f l (Set.uIcc a b))
    (hF : ∀ᶠ i in l, ContinuousOn (F i) (Set.uIcc a b)) :
    Tendsto (fun i => ∫ t in a..b, F i t) l (𝓝 (∫ t in a..b, f t)) := by
  have hf : ContinuousOn f (Set.uIcc a b) := hu.continuousOn hF.frequently
  rw [Metric.tendsto_nhds]; intro ε hε
  have hδ : 0 < ε / (|b - a| + 1) := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hδ, hF] with i hi hFi
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hFi.intervalIntegrable hf.intervalIntegrable]
  have hbd : ∀ t ∈ Set.uIoc a b, ‖F i t - f t‖ ≤ ε / (|b - a| + 1) := fun t ht => by
    rw [← dist_eq_norm']; exact (hi t (uIoc_subset_uIcc ht)).le
  calc ‖∫ t in a..b, (F i t - f t)‖
      ≤ (ε / (|b - a| + 1)) * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ < (ε / (|b - a| + 1)) * (|b - a| + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma omega_ne_zero : (ω : ℕ∞ω) ≠ 0 :=
  ENat.one_le_iff_ne_zero_withTop.mp le_top

open OMA.S_mo_421824

/-! ## Section 1: Cauchy polydisk analyticity, complexification, and scalar analytic IFT -/

private noncomputable def ofRealVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℂ :=
  fun j => (x j : ℂ)

private lemma norm_ofRealVec {d : ℕ} (x : Fin d → ℝ) : ‖ofRealVec x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  · simpa [ofRealVec] using norm_le_pi_norm x j
  · simpa [ofRealVec] using norm_le_pi_norm (ofRealVec x) j

private lemma ofRealVec_add {d : ℕ} (x y : Fin d → ℝ) :
    ofRealVec (x + y) = ofRealVec x + ofRealVec y := by
  ext j; simp [ofRealVec]

private lemma ofRealVec_sub {d : ℕ} (x y : Fin d → ℝ) :
    ofRealVec (x - y) = ofRealVec x - ofRealVec y := by
  ext j; simp [ofRealVec]

private def cPolydisk {d : ℕ} (z₀ : Fin d → ℂ) (ρ : ℝ) : Set (Fin d → ℂ) :=
  {z | ∀ j : Fin d, ‖z j - z₀ j‖ ≤ ρ}

private def oPolydisk {d : ℕ} (z₀ : Fin d → ℂ) (ρ : ℝ) : Set (Fin d → ℂ) :=
  {z | ∀ j : Fin d, ‖z j - z₀ j‖ < ρ}

private lemma oPolydisk_eq_ball {d : ℕ} (z₀ : Fin d → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    oPolydisk z₀ ρ = ball z₀ ρ := by
  ext z; simp [oPolydisk, mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]

private def coordOfMulti : ∀ {d : ℕ} (m : Fin d → ℕ), Fin (∑ j : Fin d, m j) → Fin d
  | 0, _, i => Fin.elim0 i
  | _ + 1, m, i =>
      (Fin.cast (Fin.sum_univ_succ m) i).addCases
        (fun _ => 0)
        (fun r => (coordOfMulti (Fin.tail m) r).succ)

private lemma prod_coordOfMulti :
    ∀ {d : ℕ} (m : Fin d → ℕ) (h : Fin d → ℂ),
      (∏ l : Fin (∑ j : Fin d, m j), h (coordOfMulti m l)) = ∏ j : Fin d, h j ^ m j
  | 0, m, h => by
      have : IsEmpty (Fin (∑ j : Fin 0, m j)) := by simp; infer_instance
      simp
  | d + 1, m, h => by
      rw [Fin.prod_univ_succ]
      let e : Fin (m 0 + ∑ j : Fin d, Fin.tail m j) ≃ Fin (∑ j : Fin (d + 1), m j) :=
        finCongr (Fin.sum_univ_succ m).symm
      rw [← Equiv.prod_comp e, Fin.prod_univ_add]
      congr 1
      · calc (∏ l : Fin (m 0), h (coordOfMulti m (e (Fin.castAdd _ l))))
            = ∏ _ : Fin (m 0), h 0 :=
              Finset.prod_congr rfl fun l _ => by
                have hc : Fin.cast (Fin.sum_univ_succ m) (e (Fin.castAdd _ l)) =
                    Fin.castAdd (∑ j : Fin d, m j.succ) l := Fin.ext rfl
                dsimp only [coordOfMulti]; rw [hc, Fin.addCases_left]
          _ = h 0 ^ m 0 := by simp
      · calc (∏ r : Fin (∑ j : Fin d, Fin.tail m j), h (coordOfMulti m (e (Fin.natAdd _ r))))
            = ∏ r : Fin (∑ j : Fin d, Fin.tail m j),
                (fun j : Fin d => h j.succ) (coordOfMulti (Fin.tail m) r) :=
              Finset.prod_congr rfl fun r _ => by
                let r' : Fin (∑ j : Fin d, m j.succ) := r
                have hc : Fin.cast (Fin.sum_univ_succ m) (e (Fin.natAdd _ r)) =
                    Fin.natAdd (m 0) r' := Fin.ext rfl
                have hadd : Fin.addCases (m := m 0) (n := ∑ j : Fin d, m j.succ)
                    (fun _ => (0 : Fin (d + 1)))
                    (fun s => (coordOfMulti (Fin.tail m) s).succ) (Fin.natAdd (m 0) r') =
                    (coordOfMulti (Fin.tail m) r').succ :=
                  Fin.addCases_right (m := m 0) (n := ∑ j : Fin d, m j.succ) r'
                dsimp only [coordOfMulti]; rw [hc, hadd]
          _ = ∏ j : Fin d, h j.succ ^ m j.succ :=
              prod_coordOfMulti (Fin.tail m) (fun j : Fin d => h j.succ)

private noncomputable def cauchyCoeff :
    ∀ {d : ℕ}, (Fin d → ℂ) → ℝ → ((Fin d → ℂ) → ℂ) → (Fin d → ℕ) → ℂ
  | 0, _, _, F, _ => F Fin.elim0
  | _ + 1, z₀, ρ, F, m =>
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(z₀ 0, ρ),
          cauchyCoeff (Fin.tail z₀) ρ (fun z' => F (Fin.cons w z')) (Fin.tail m) /
            (w - z₀ 0) ^ (m 0 + 1)

private lemma norm_cauchyCoeff_le :
    ∀ {d : ℕ} (z₀ : Fin d → ℂ) {ρ M : ℝ} (_hρ : 0 < ρ) (_hM : 0 ≤ M)
      (F : (Fin d → ℂ) → ℂ) (_hbd : ∀ z ∈ cPolydisk z₀ ρ, ‖F z‖ ≤ M) (m : Fin d → ℕ),
      ‖cauchyCoeff z₀ ρ F m‖ ≤ M / ρ ^ (∑ j : Fin d, m j)
  | 0, _, _, _, _, _, F, hbd, _ => by
      simpa [cauchyCoeff] using hbd Fin.elim0 (fun j => Fin.elim0 j)
  | d + 1, z₀, ρ, M, hρ, hM, F, hbd, m => by
      simp only [cauchyCoeff, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      have hsub : ∀ w ∈ sphere (z₀ 0) ρ,
          ‖cauchyCoeff (Fin.tail z₀) ρ (fun z' => F (Fin.cons w z')) (Fin.tail m) /
              (w - z₀ 0) ^ (m 0 + 1)‖ ≤
            (M / ρ ^ (∑ j : Fin d, Fin.tail m j)) / ρ ^ (m 0 + 1) := by
        intro w hw
        have hwρ : ‖w - z₀ 0‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hw
        rw [norm_div, norm_pow, hwρ]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine norm_cauchyCoeff_le (Fin.tail z₀) hρ hM
          (fun z' => F (Fin.cons w z')) (fun z' hz' => hbd _ fun j => ?_) (Fin.tail m)
        exact Fin.cases (by simp [hwρ]) (fun i => by simpa [Fin.tail] using hz' i) j
      have hint := circleIntegral.norm_integral_le_of_norm_le_const hρ.le hsub
      calc (2 * Real.pi)⁻¹ *
            ‖∮ w in C(z₀ 0, ρ),
              cauchyCoeff (Fin.tail z₀) ρ (fun z' => F (Fin.cons w z')) (Fin.tail m) /
                (w - z₀ 0) ^ (m 0 + 1)‖
          ≤ (2 * Real.pi)⁻¹ *
              (2 * Real.pi * ρ * ((M / ρ ^ (∑ j : Fin d, Fin.tail m j)) / ρ ^ (m 0 + 1))) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = M / ρ ^ (∑ j : Fin (d + 1), m j) := by
            have htl : (∑ j : Fin d, Fin.tail m j) = ∑ j : Fin d, m j.succ := rfl
            rw [htl, Fin.sum_univ_succ, pow_add, pow_succ]
            have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
            have hρ0 : ρ ≠ 0 := hρ.ne'
            field_simp [hπ, hρ0]; ring

private def multiDeg (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter fun m => (∑ j, m j) = k

private lemma mem_multiDeg {d k : ℕ} {m : Fin d → ℕ} :
    m ∈ multiDeg d k ↔ (∑ j : Fin d, m j) = k := by
  simp only [multiDeg, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun j => ?_, h⟩⟩
  have : m j ≤ ∑ i : Fin d, m i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

private lemma card_multiDeg_le (d k : ℕ) : (multiDeg d k).card ≤ (k + 1) ^ d :=
  (Finset.card_filter_le _ _).trans (by simp [Fintype.card_piFinset])

private lemma pow_succ_le_two_pow (d k : ℕ) : ((k + 1 : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ (d * k) := by
  have h1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ n ih =>
        rw [pow_succ]
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        push_cast at ih ⊢; linarith
  calc ((k + 1 : ℕ) : ℝ) ^ d ≤ ((2 : ℝ) ^ k) ^ d :=
        pow_le_pow_left₀ (by positivity) h1 d
    _ = (2 : ℝ) ^ (d * k) := by rw [← pow_mul, mul_comm]

private lemma continuous_cauchyCoeff :
    ∀ {d : ℕ} (z₀ : Fin d → ℂ) {ρ : ℝ} (_hρ : 0 < ρ)
      {E : Type*} [TopologicalSpace E] (G : E → (Fin d → ℂ) → ℂ)
      (_hcont : ContinuousOn (fun p : E × (Fin d → ℂ) => G p.1 p.2) (univ ×ˢ cPolydisk z₀ ρ))
      (m : Fin d → ℕ),
      Continuous (fun e : E => cauchyCoeff z₀ ρ (G e) m)
  | 0, _, _, _, _, _, G, hcont, _ => by
      simp only [cauchyCoeff]
      exact hcont.comp_continuous (continuous_id.prodMk continuous_const)
        fun e => ⟨mem_univ e, fun j => Fin.elim0 j⟩
  | d + 1, z₀, ρ, hρ, E, _, G, hcont, m => by
      simp only [cauchyCoeff]
      refine continuous_const.mul ?_
      unfold circleIntegral
      let H : (E × ℝ) → (Fin d → ℂ) → ℂ :=
        fun p z' => G p.1 (Fin.cons (circleMap (z₀ 0) ρ p.2) z')
      have hH : ContinuousOn (fun q : (E × ℝ) × (Fin d → ℂ) => H q.1 q.2)
          (univ ×ˢ cPolydisk (Fin.tail z₀) ρ) := by
        have hmap : Continuous (fun q : (E × ℝ) × (Fin d → ℂ) =>
            (q.1.1, (Fin.cons (circleMap (z₀ 0) ρ q.1.2) q.2 : Fin (d + 1) → ℂ))) := by
          refine continuous_fst.fst.prodMk (continuous_pi fun j => ?_)
          exact Fin.cases ((continuous_circleMap (z₀ 0) ρ).comp continuous_fst.snd)
            (fun i => (continuous_apply i).comp continuous_snd) j
        refine hcont.comp hmap.continuousOn fun q hq => ⟨mem_univ _, fun j => ?_⟩
        exact Fin.cases (by simp [circleMap, abs_of_pos hρ])
          (fun i => by simpa [Fin.tail] using hq.2 i) j
      have hIH := continuous_cauchyCoeff (Fin.tail z₀) hρ H hH (Fin.tail m)
      have hd : Continuous (fun p : E × ℝ => deriv (circleMap (z₀ 0) ρ) p.2) := by
        have heq : (fun p : E × ℝ => deriv (circleMap (z₀ 0) ρ) p.2) =
            fun p => circleMap 0 ρ p.2 * Complex.I := funext fun p => deriv_circleMap _ _ p.2
        rw [heq]; exact ((continuous_circleMap 0 ρ).comp continuous_snd).mul continuous_const
      have hint_cont : Continuous (fun p : E × ℝ =>
          deriv (circleMap (z₀ 0) ρ) p.2 •
            (cauchyCoeff (Fin.tail z₀) ρ (H p) (Fin.tail m) /
              (circleMap (z₀ 0) ρ p.2 - z₀ 0) ^ (m 0 + 1))) := by
        refine hd.smul (hIH.div ?_ fun p => pow_ne_zero _ fun h0 => ?_)
        · exact (((continuous_circleMap (z₀ 0) ρ).comp continuous_snd).sub continuous_const).pow _
        · have : ‖circleMap (z₀ 0) ρ p.2 - z₀ 0‖ = ρ := by simp [circleMap, abs_of_pos hρ]
          rw [h0, norm_zero] at this; linarith
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hint_cont 0
        (2 * Real.pi)

private lemma summable_half_multi (d : ℕ) :
    Summable (fun m : Fin d → ℕ => ∏ j : Fin d, (1 / 2 : ℝ) ^ m j) := by
  induction d with
  | zero =>
      refine summable_of_ne_finset_zero (s := {Fin.elim0}) fun m hm => ?_
      exact (hm (Finset.mem_singleton.mpr (Subsingleton.elim m Fin.elim0))).elim
  | succ n ih =>
      have hg : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      let fn : (Fin n → ℕ) → ℝ := fun m => ∏ j : Fin n, (1 / 2 : ℝ) ^ m j
      have hprod : Summable (fun p : ℕ × (Fin n → ℕ) => (1 / 2 : ℝ) ^ p.1 * fn p.2) :=
        Summable.mul_of_nonneg (f := fun k : ℕ => (1 / 2 : ℝ) ^ k) (g := fn)
          hg ih (fun _ => by positivity)
          (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
      let eq : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun m => (m 0, Fin.tail m)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun m => funext fun j => Fin.cases rfl (fun _ => rfl) j }
      refine eq.summable_iff.mp (hprod.congr fun ⟨_, _⟩ => ?_)
      simp only [fn, Function.comp_apply, eq, Equiv.coe_fn_mk, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]

private lemma summable_cauchySeries {d : ℕ} {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    {h : Fin d → ℂ} (hh : ∀ j : Fin d, ‖h j‖ ≤ ρ / 2) :
    Summable (fun m : Fin d → ℕ => M / ρ ^ (∑ j, m j) * ∏ j, ‖h j‖ ^ m j) := by
  refine ((summable_half_multi d).mul_left M).of_nonneg_of_le (fun _ => by positivity) fun m => ?_
  rw [div_eq_mul_inv, mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_) hM
  rw [← inv_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ (m j)
  calc ρ⁻¹ * ‖h j‖ ≤ ρ⁻¹ * (ρ / 2) := mul_le_mul_of_nonneg_left (hh j) (by positivity)
    _ = 1 / 2 := by field_simp [hρ.ne']

private lemma cauchy_polydisk_hasSum {d : ℕ} :
    ∀ (z₀ : Fin d → ℂ) {ρ M : ℝ} (_hρ : 0 < ρ) (_hM : 0 ≤ M)
      (F : (Fin d → ℂ) → ℂ)
      (_hcont : ContinuousOn F (cPolydisk z₀ (ρ + ρ / 4)))
      (_hbd : ∀ z ∈ cPolydisk z₀ ρ, ‖F z‖ ≤ M)
      (_hsep : ∀ z ∈ oPolydisk z₀ (ρ + ρ / 4),
        ∀ j : Fin d, DifferentiableAt ℂ (fun w : ℂ => F (Function.update z j w)) (z j))
      {h : Fin d → ℂ} (_hh : ∀ j : Fin d, ‖h j‖ ≤ ρ / 2),
      HasSum (fun m : Fin d → ℕ => cauchyCoeff z₀ ρ F m * ∏ j : Fin d, h j ^ m j)
        (F (z₀ + h)) := by
  induction d with
  | zero =>
      intro z₀ ρ _ _ _ F _ _ _ h _
      have heq : z₀ + h = Fin.elim0 := funext fun j => Fin.elim0 j
      rw [heq]
      have hss : ∀ m : Fin 0 → ℕ, cauchyCoeff z₀ ρ F m * ∏ j : Fin 0, h j ^ m j =
          if m = Fin.elim0 then F Fin.elim0 else 0 := fun m => by
        rw [if_pos (Subsingleton.elim m Fin.elim0)]; simp [cauchyCoeff]
      simp_rw [hss]; exact hasSum_ite_eq Fin.elim0 (F Fin.elim0)
  | succ d ih_cauchy =>
      intro z₀ ρ M hρ hM F hcont hbd hsep h hh
      have hh0 : z₀ 0 + h 0 ∈ ball (z₀ 0) ρ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact lt_of_le_of_lt (hh 0) (by linarith)
      have hc1 : ContinuousOn (fun w : ℂ => F (Fin.cons w (Fin.tail z₀ + Fin.tail h)))
          (closedBall (z₀ 0) ρ) := by
        refine hcont.comp (continuous_pi fun j =>
          Fin.cases continuous_id (fun _ => continuous_const) j).continuousOn fun w hw j => ?_
        refine Fin.cases ?_ (fun i => ?_) j
        · have : ‖w - z₀ 0‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
          simpa using this.trans (by linarith)
        · simp only [Fin.cons_succ, Pi.add_apply, Fin.tail, add_sub_cancel_left]
          exact (hh i.succ).trans (by linarith)
      have hd1 : ∀ w ∈ ball (z₀ 0) ρ \ (∅ : Set ℂ),
          DifferentiableAt ℂ (fun u : ℂ => F (Fin.cons u (Fin.tail z₀ + Fin.tail h))) w := by
        rintro w ⟨hw, _⟩
        let z : Fin (d + 1) → ℂ := Fin.cons w (Fin.tail z₀ + Fin.tail h)
        have hz : z ∈ oPolydisk z₀ (ρ + ρ / 4) := fun j => Fin.cases
          (by have : ‖w - z₀ 0‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
              simpa [z] using this.trans (by linarith))
          (fun i => by
            simp only [z, Fin.cons_succ, Pi.add_apply, Fin.tail, add_sub_cancel_left]
            exact lt_of_le_of_lt (hh i.succ) (by linarith)) j
        have hupd : (fun u : ℂ => F (Function.update z 0 u)) =
            fun u : ℂ => F (Fin.cons u (Fin.tail z₀ + Fin.tail h)) := by
          ext u; congr 1; ext j; exact Fin.cases (by simp [z]) (fun i => by simp [z]) j
        simpa [hupd, z] using hsep z hz 0
      have hcauchy := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
        countable_empty hh0 hc1 hd1
      have hcons_eq : Fin.cons (z₀ 0 + h 0) (Fin.tail z₀ + Fin.tail h) = z₀ + h := by
        ext j; exact Fin.cases rfl (fun _ => rfl) j
      have hpi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hFval : F (z₀ + h) = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ w in C(z₀ 0, ρ),
            F (Fin.cons w (Fin.tail z₀ + Fin.tail h)) / (w - (z₀ 0 + h 0)) := by
        rw [← hcons_eq, hcauchy, inv_mul_cancel_left₀ hpi0]
      let eq : (ℕ × (Fin d → ℕ)) ≃ (Fin (d + 1) → ℕ) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun m => (m 0, Fin.tail m)
          left_inv := fun p => by simp
          right_inv := fun m => by ext j; exact Fin.cases rfl (fun _ => rfl) j }
      have hsm_all : Summable (fun m : Fin (d + 1) → ℕ =>
          cauchyCoeff z₀ ρ F m * ∏ j : Fin (d + 1), h j ^ m j) :=
        Summable.of_norm_bounded (summable_cauchySeries hρ hM hh) fun m => by
          rw [norm_mul, norm_prod]
          simp only [norm_pow]
          exact mul_le_mul_of_nonneg_right (norm_cauchyCoeff_le z₀ hρ hM F hbd m)
            (Finset.prod_nonneg fun _ _ => by positivity)
      suffices hsum_eq : ∑' p : ℕ × (Fin d → ℕ),
            cauchyCoeff z₀ ρ F (eq p) * (∏ j, h j ^ (eq p j)) = F (z₀ + h) by
        rw [← hsum_eq,
          eq.tsum_eq (fun m => cauchyCoeff z₀ ρ F m * ∏ j, h j ^ m j)]
        exact hsm_all.hasSum
      let gTerm : (Fin (d + 1) → ℕ) → ℂ := fun m => cauchyCoeff z₀ ρ F m * ∏ j, h j ^ m j
      have hsm_p : Summable (fun p : ℕ × (Fin d → ℕ) =>
          cauchyCoeff z₀ ρ F (eq p) * ∏ j, h j ^ (eq p j)) :=
        (Equiv.summable_iff (f := gTerm) eq).mpr hsm_all
      have hterm_int : ∀ n : ℕ,
          (∑' m' : Fin d → ℕ, cauchyCoeff z₀ ρ F (eq (n, m')) * ∏ j, h j ^ (eq (n, m') j)) =
            (2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ w in C(z₀ 0, ρ),
                F (Fin.cons w (Fin.tail z₀ + Fin.tail h)) *
                  (h 0 ^ n / (w - z₀ 0) ^ (n + 1)) := by
        intro n
        have hpt : ∀ w ∈ sphere (z₀ 0) ρ,
            HasSum (fun m' : Fin d → ℕ =>
              cauchyCoeff (Fin.tail z₀) ρ (fun z' => F (Fin.cons w z')) m' *
                (∏ i : Fin d, h i.succ ^ m' i))
              (F (Fin.cons w (Fin.tail z₀ + Fin.tail h))) := by
          intro w hw
          have hwρ : ‖w - z₀ 0‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hw
          refine ih_cauchy (Fin.tail z₀) hρ hM (fun z' => F (Fin.cons w z'))
            ?_ ?_ ?_ (fun i => hh i.succ)
          · refine hcont.comp (continuous_pi fun j =>
              Fin.cases continuous_const (fun i => continuous_apply i) j).continuousOn
              fun z' hz' j => Fin.cases (by simp [hwρ]; linarith) (fun i => hz' i) j
          · intro z' hz'; exact hbd _ fun j => Fin.cases (by simp [hwρ]) (fun i => hz' i) j
          · intro z' hz' i
            let z : Fin (d + 1) → ℂ := Fin.cons w z'
            have hz : z ∈ oPolydisk z₀ (ρ + ρ / 4) := fun j =>
              Fin.cases (by simp [z, hwρ]; linarith) (fun l => hz' l) j
            have hupd : (fun u => F (Function.update z i.succ u)) =
                fun u => F (Fin.cons w (Function.update z' i u)) := by
              ext u; congr 1; ext j
              refine Fin.cases
                (by rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; rfl) (fun l => ?_) j
              by_cases hli : l = i
              · subst hli; simp [z]
              · have hs : l.succ ≠ i.succ := fun hs => hli (Fin.succ_injective _ hs)
                simp [z, hli, hs]
            simpa [hupd, z] using hsep z hz i.succ
        let aFn : (Fin d → ℕ) → ℝ → ℂ := fun m' θ =>
          deriv (circleMap (z₀ 0) ρ) θ •
            (cauchyCoeff (Fin.tail z₀) ρ
              (fun z' => F (Fin.cons (circleMap (z₀ 0) ρ θ) z')) m' /
              (circleMap (z₀ 0) ρ θ - z₀ 0) ^ (n + 1)) *
            (h 0 ^ n * ∏ i : Fin d, h i.succ ^ m' i)
        have ha_cont : ∀ m', Continuous (aFn m') := fun m' => by
          have hG : ContinuousOn (fun p : ℝ × (Fin d → ℂ) =>
              F (Fin.cons (circleMap (z₀ 0) ρ p.1) p.2))
              (univ ×ˢ cPolydisk (Fin.tail z₀) ρ) := by
            have hmap : Continuous (fun p : ℝ × (Fin d → ℂ) =>
                (Fin.cons (circleMap (z₀ 0) ρ p.1) p.2 : Fin (d + 1) → ℂ)) := by
              refine continuous_pi fun j => Fin.cases ?_ (fun i => ?_) j
              · exact (continuous_circleMap (z₀ 0) ρ).comp continuous_fst
              · exact (continuous_apply i).comp continuous_snd
            have hcont0 : ContinuousOn F (cPolydisk z₀ ρ) :=
              hcont.mono fun z hz j => (hz j).trans (by linarith)
            refine hcont0.comp hmap.continuousOn fun p hp j =>
              Fin.cases (by simp [circleMap, abs_of_pos hρ]) (fun i => hp.2 i) j
          have hcc := continuous_cauchyCoeff (Fin.tail z₀) hρ
            (fun θ z' => F (Fin.cons (circleMap (z₀ 0) ρ θ) z')) hG m'
          have hd : Continuous (deriv (circleMap (z₀ 0) ρ)) := by
            rw [funext (deriv_circleMap (z₀ 0) ρ)]
            exact (continuous_circleMap 0 ρ).mul continuous_const
          refine (hd.smul (hcc.div ?_ fun θ => pow_ne_zero _ fun h0 => ?_)).mul continuous_const
          · exact ((continuous_circleMap (z₀ 0) ρ).sub continuous_const).pow _
          · have : ‖circleMap (z₀ 0) ρ θ - z₀ 0‖ = ρ := by simp [circleMap, abs_of_pos hρ]
            rw [h0, norm_zero] at this; linarith
        have ha_bound : ∀ m' θ,
            ‖aFn m' θ‖ ≤ (ρ * (‖h 0‖ ^ n / ρ ^ (n + 1))) *
              (M / ρ ^ (∑ i : Fin d, m' i) * ∏ i : Fin d, ‖h i.succ‖ ^ m' i) := by
          intro m' θ; dsimp only [aFn]
          have hcm : ‖circleMap (z₀ 0) ρ θ - z₀ 0‖ = ρ := by simp [circleMap, abs_of_pos hρ]
          have hdm : ‖deriv (circleMap (z₀ 0) ρ) θ‖ = ρ := by
            rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
              abs_of_pos hρ]
          rw [smul_eq_mul, norm_mul, norm_mul, norm_div, hdm, norm_pow, hcm, norm_mul, norm_pow,
            norm_prod]
          simp only [norm_pow]
          have hcc := norm_cauchyCoeff_le (Fin.tail z₀) hρ hM
            (fun z' => F (Fin.cons (circleMap (z₀ 0) ρ θ) z'))
            (fun z' hz' => hbd _ fun j => Fin.cases
              (by simp [circleMap, abs_of_pos hρ]) (fun i => hz' i) j) m'
          calc ρ * (‖cauchyCoeff (Fin.tail z₀) ρ
                  (fun z' => F (Fin.cons (circleMap (z₀ 0) ρ θ) z')) m'‖ / ρ ^ (n + 1)) *
                (‖h 0‖ ^ n * ∏ i : Fin d, ‖h i.succ‖ ^ m' i)
              ≤ ρ * ((M / ρ ^ (∑ i : Fin d, m' i)) / ρ ^ (n + 1)) *
                  (‖h 0‖ ^ n * ∏ i : Fin d, ‖h i.succ‖ ^ m' i) := by gcongr
            _ = (ρ * (‖h 0‖ ^ n / ρ ^ (n + 1))) *
                  (M / ρ ^ (∑ i : Fin d, m' i) * ∏ i : Fin d, ‖h i.succ‖ ^ m' i) := by ring
        have hdom := (summable_cauchySeries hρ hM (fun i => hh i.succ)).mul_left
          (ρ * (‖h 0‖ ^ n / ρ ^ (n + 1)))
        have htu := (tendstoUniformly_tsum hdom ha_bound).tendstoUniformlyOn
          (s := Set.uIcc 0 (2 * Real.pi))
        have hint_swap :
            (∑' m' : Fin d → ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), aFn m' θ) =
              ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' m' : Fin d → ℕ, aFn m' θ := by
          refine HasSum.tsum_eq ?_
          have hlim := tendsto_intervalIntegral_of_tendstoUniformlyOn htu
            (Eventually.of_forall fun s =>
              (continuous_finsetSum s fun m' _ => ha_cont m').continuousOn)
          change Tendsto (fun s : Finset (Fin d → ℕ) =>
              ∑ m' ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi), aFn m' θ) atTop
            (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' m' : Fin d → ℕ, aFn m' θ))
          simpa only [intervalIntegral.integral_finsetSum
            (fun m' _ => (ha_cont m').intervalIntegrable _ _)] using hlim
        have hlhs : ∀ m' : Fin d → ℕ,
            cauchyCoeff z₀ ρ F (eq (n, m')) * (∏ j, h j ^ (eq (n, m') j)) =
              (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), aFn m' θ := by
          intro m'
          have heq0 : eq (n, m') = Fin.cons n m' := rfl
          rw [heq0, Fin.prod_univ_succ]
          simp only [cauchyCoeff, aFn, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, mul_assoc]
          congr 1
          rw [circleIntegral, ← intervalIntegral.integral_mul_const]
        simp_rw [hlhs, tsum_mul_left, hint_swap]
        congr 1
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hhs := (hpt _ (circleMap_mem_sphere (z₀ 0) hρ.le θ)).mul_left
          (deriv (circleMap (z₀ 0) ρ) θ * (h 0 ^ n / (circleMap (z₀ 0) ρ θ - z₀ 0) ^ (n + 1)))
        convert hhs.tsum_eq using 1
        · congr 1; ext m'; dsimp only [aFn]; rw [smul_eq_mul]; ring
        · rw [smul_eq_mul]; ring
      rw [hsm_p.tsum_prod, funext hterm_int, tsum_mul_left, hFval]
      congr 1
      let bFn : ℕ → ℝ → ℂ := fun n θ =>
        deriv (circleMap (z₀ 0) ρ) θ •
          (F (Fin.cons (circleMap (z₀ 0) ρ θ) (Fin.tail z₀ + Fin.tail h)) *
            (h 0 ^ n / (circleMap (z₀ 0) ρ θ - z₀ 0) ^ (n + 1)))
      have hb_cont : ∀ n, Continuous (bFn n) := fun n => by
        have hd : Continuous (deriv (circleMap (z₀ 0) ρ)) := by
          rw [funext (deriv_circleMap (z₀ 0) ρ)]
          exact (continuous_circleMap 0 ρ).mul continuous_const
        have hfθ : Continuous (fun θ =>
            F (Fin.cons (circleMap (z₀ 0) ρ θ) (Fin.tail z₀ + Fin.tail h))) :=
          hc1.comp_continuous (continuous_circleMap (z₀ 0) ρ) fun θ =>
            sphere_subset_closedBall (circleMap_mem_sphere (z₀ 0) hρ.le θ)
        refine hd.smul (hfθ.mul (continuous_const.div ?_ fun θ => pow_ne_zero _ fun h0 => ?_))
        · exact ((continuous_circleMap (z₀ 0) ρ).sub continuous_const).pow _
        · have : ‖circleMap (z₀ 0) ρ θ - z₀ 0‖ = ρ := by simp [circleMap, abs_of_pos hρ]
          rw [h0, norm_zero] at this; linarith
      have hb_bd : ∀ n θ, ‖bFn n θ‖ ≤ M * (1 / 2 : ℝ) ^ n := fun n θ => by
        dsimp only [bFn]
        have hcm : ‖circleMap (z₀ 0) ρ θ - z₀ 0‖ = ρ := by simp [circleMap, abs_of_pos hρ]
        have hdm : ‖deriv (circleMap (z₀ 0) ρ) θ‖ = ρ := by
          rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
            abs_of_pos hρ]
        have hFbd : ‖F (Fin.cons (circleMap (z₀ 0) ρ θ) (Fin.tail z₀ + Fin.tail h))‖ ≤ M :=
          hbd _ fun j => Fin.cases (by simp [circleMap, abs_of_pos hρ]) (fun i => by
            simp only [Fin.cons_succ, Pi.add_apply, Fin.tail, add_sub_cancel_left]
            exact (hh i.succ).trans (by linarith)) j
        rw [smul_eq_mul, norm_mul, norm_mul, norm_div, hdm, norm_pow, norm_pow, hcm, pow_succ]
        have hq : ‖h 0‖ / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ]; linarith [hh 0]
        calc ρ * (‖F (Fin.cons (circleMap (z₀ 0) ρ θ) (Fin.tail z₀ + Fin.tail h))‖ *
                (‖h 0‖ ^ n / (ρ ^ n * ρ)))
            = ‖F (Fin.cons (circleMap (z₀ 0) ρ θ) (Fin.tail z₀ + Fin.tail h))‖ *
                (‖h 0‖ / ρ) ^ n := by rw [div_pow]; field_simp [hρ.ne']
          _ ≤ M * (1 / 2 : ℝ) ^ n :=
              mul_le_mul hFbd (pow_le_pow_left₀ (by positivity) hq n) (by positivity) hM
      have hbg : Summable (fun n : ℕ => M * (1 / 2 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
      have hunifB := (tendstoUniformly_tsum hbg hb_bd).tendstoUniformlyOn
        (s := Set.uIcc 0 (2 * Real.pi))
      have hswapB : (∑' n : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), bFn n θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' n : ℕ, bFn n θ := by
        refine HasSum.tsum_eq ?_
        have hlim := tendsto_intervalIntegral_of_tendstoUniformlyOn hunifB
          (Eventually.of_forall fun s =>
            (continuous_finsetSum s fun n _ => hb_cont n).continuousOn)
        change Tendsto (fun s : Finset ℕ =>
            ∑ n ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi), bFn n θ) atTop
          (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' n : ℕ, bFn n θ))
        simpa only [intervalIntegral.integral_finsetSum
          (fun n _ => (hb_cont n).intervalIntegrable _ _)] using hlim
      change (∑' n : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), bFn n θ) = _
      rw [hswapB]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      set w : ℂ := circleMap (z₀ 0) ρ θ
      have hwρ : ‖w - z₀ 0‖ = ρ := by simp [w, circleMap, abs_of_pos hρ]
      have hw0 : w - z₀ 0 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hwρ; linarith
      have hr : ‖h 0 / (w - z₀ 0)‖ < 1 := by
        rw [norm_div, hwρ, div_lt_one hρ]; exact lt_of_le_of_lt (hh 0) (by linarith)
      have hgeom := (hasSum_geometric_of_norm_lt_one hr).mul_left
        (deriv (circleMap (z₀ 0) ρ) θ *
          F (Fin.cons w (Fin.tail z₀ + Fin.tail h)) * (w - z₀ 0)⁻¹)
      convert hgeom.tsum_eq using 1
      · congr 1; ext n; dsimp only [bFn]
        rw [smul_eq_mul, div_pow, pow_succ]; dsimp only [w] at hw0 ⊢; field_simp [hw0]
      · rw [smul_eq_mul]
        have hsub0 : w - (z₀ 0 + h 0) ≠ 0 := fun heq => by
          have : w - z₀ 0 = h 0 := by rw [sub_eq_zero.mp heq]; ring
          rw [this] at hwρ; linarith [hh 0]
        have h1sub : (1 : ℂ) - h 0 / (w - z₀ 0) = (w - (z₀ 0 + h 0)) / (w - z₀ 0) := by
          field_simp [hw0]; ring
        rw [h1sub, inv_div]; field_simp [hw0, hsub0]

private lemma analyticAt_re_of_sep_holomorphic {d : ℕ} {x₀ : Fin d → ℝ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) {F : (Fin d → ℂ) → ℂ}
    (hcont : ContinuousOn F (oPolydisk (ofRealVec x₀) R))
    (hbd : ∀ z ∈ oPolydisk (ofRealVec x₀) R, ‖F z‖ ≤ M)
    (hsep : ∀ z ∈ oPolydisk (ofRealVec x₀) R, ∀ j : Fin d,
      DifferentiableAt ℂ (fun w : ℂ => F (Function.update z j w)) (z j)) :
    AnalyticAt ℝ (fun x : Fin d → ℝ => (F (ofRealVec x)).re) x₀ := by
  set ρ : ℝ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hsub_c : cPolydisk (ofRealVec x₀) (ρ + ρ / 4) ⊆ oPolydisk (ofRealVec x₀) R :=
    fun _ hz j => lt_of_le_of_lt (hz j) (by dsimp only [ρ]; linarith)
  have hsub_c0 : cPolydisk (ofRealVec x₀) ρ ⊆ oPolydisk (ofRealVec x₀) R :=
    fun _ hz j => lt_of_le_of_lt (hz j) (by dsimp only [ρ]; linarith)
  have hsub_o : oPolydisk (ofRealVec x₀) (ρ + ρ / 4) ⊆ oPolydisk (ofRealVec x₀) R :=
    fun _ hz j => (hz j).trans (by dsimp only [ρ]; linarith)
  let monoMap (k : ℕ) (m : Fin d → ℕ) (hm : (∑ j, m j) = k) :
      ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin d → ℝ) ℝ :=
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ).compContinuousLinearMap
      fun l : Fin k => ContinuousLinearMap.proj (coordOfMulti m (Fin.cast hm.symm l))
  let p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ := fun k =>
    ∑ m ∈ (multiDeg d k).attach,
      (cauchyCoeff (ofRealVec x₀) ρ F m.1).re • monoMap k m.1 (mem_multiDeg.mp m.2)
  have hmono_norm : ∀ k m hm, ‖monoMap k m hm‖ ≤ 1 := fun k m hm => by
    refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun v => ?_
    simp only [monoMap, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn,
      ContinuousLinearMap.proj_apply, norm_prod, one_mul]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l _ => norm_le_pi_norm (v l) _
  have hp_norm : ∀ k : ℕ, ‖p k‖ ≤ M * ((2 : ℝ) ^ d / ρ) ^ k := fun k => by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m : {m // m ∈ multiDeg d k},
        ‖(cauchyCoeff (ofRealVec x₀) ρ F m.1).re •
            monoMap k m.1 (mem_multiDeg.mp m.2)‖ ≤ M / ρ ^ k := fun m => by
      have hm : (∑ j, m.1 j) = k := mem_multiDeg.mp m.2
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |(cauchyCoeff (ofRealVec x₀) ρ F m.1).re| ≤ M / ρ ^ k := by
        refine (Complex.abs_re_le_norm _).trans ?_
        exact (norm_cauchyCoeff_le (ofRealVec x₀) hρ hM F
          (fun z hz => hbd z (hsub_c0 hz)) m.1).trans_eq (by rw [hm])
      exact (mul_le_of_le_one_right (abs_nonneg _) (hmono_norm k m.1 hm)).trans h1
    calc ∑ m ∈ (multiDeg d k).attach,
          ‖(cauchyCoeff (ofRealVec x₀) ρ F m.1).re •
              monoMap k m.1 (mem_multiDeg.mp m.2)‖
        ≤ ∑ _ ∈ (multiDeg d k).attach, (M / ρ ^ k) := Finset.sum_le_sum fun m _ => hterm m
      _ = ((multiDeg d k).card : ℝ) * (M / ρ ^ k) := by simp
      _ ≤ ((2 : ℝ) ^ (d * k)) * (M / ρ ^ k) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (Nat.cast_le.mpr (card_multiDeg_le d k)).trans
            (by simpa using pow_succ_le_two_pow d k)
      _ = M * ((2 : ℝ) ^ d / ρ) ^ k := by
          have hp2 : (2 : ℝ) ^ (d * k) = ((2 : ℝ) ^ d) ^ k := pow_mul 2 d k
          rw [hp2, ← mul_div_assoc, mul_comm (((2 : ℝ) ^ d) ^ k) M, mul_div_assoc, ← div_pow]
  set r₀ : ℝ := min (ρ / 2) (ρ / (2 : ℝ) ^ (d + 1))
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  let rNN : ℝ≥0 := ⟨r₀, hr₀.le⟩
  have hrad : (rNN : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound (M + 1) fun k => ?_
    calc ‖p k‖ * (rNN : ℝ) ^ k
        ≤ M * ((2 : ℝ) ^ d / ρ) ^ k * (ρ / (2 : ℝ) ^ (d + 1)) ^ k :=
          mul_le_mul (hp_norm k) (pow_le_pow_left₀ hr₀.le (min_le_right _ _) k)
            (by positivity) (by positivity)
      _ = M * (1 / 2 : ℝ) ^ k := by
          rw [mul_assoc, ← mul_pow]; congr 1; congr 1
          rw [pow_succ]; field_simp [hρ.ne']
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hM
      _ ≤ M + 1 := by linarith
  refine ⟨p, ⟨rNN, hrad, ENNReal.coe_pos.mpr hr₀, ?_⟩⟩
  intro y hy
  have hyn : ‖y‖ < r₀ := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
    have hr_eq : (rNN : ℝ≥0∞) = ENNReal.ofReal r₀ := (ENNReal.ofReal_eq_coe_nnreal hr₀.le).symm
    rw [hr_eq] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff hr₀).mp hy
  have hyρ : ∀ j : Fin d, ‖(ofRealVec y) j‖ ≤ ρ / 2 := fun j => by
    simp only [ofRealVec, Complex.norm_real]
    exact (norm_le_pi_norm y j).trans (hyn.le.trans (min_le_left _ _))
  have hcsum := cauchy_polydisk_hasSum (ofRealVec x₀) hρ hM F
    (hcont.mono hsub_c) (fun z hz => hbd z (hsub_c0 hz))
    (fun z hz => hsep z (hsub_o hz)) hyρ
  have hresum : HasSum (fun m : Fin d → ℕ =>
      (cauchyCoeff (ofRealVec x₀) ρ F m * ∏ j : Fin d, (y j : ℂ) ^ m j).re)
      (F (ofRealVec (x₀ + y))).re := by
    rw [ofRealVec_add]; exact Complex.reCLM.hasSum hcsum
  have hprod_real : ∀ m : Fin d → ℕ,
      (cauchyCoeff (ofRealVec x₀) ρ F m * ∏ j : Fin d, (y j : ℂ) ^ m j).re =
        (cauchyCoeff (ofRealVec x₀) ρ F m).re * ∏ j : Fin d, y j ^ m j := fun m => by
    have : (∏ j : Fin d, (y j : ℂ) ^ m j) = ((∏ j : Fin d, y j ^ m j : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [hprod_real] at hresum
  have hpk : ∀ k : ℕ, p k (fun _ => y) =
      ∑ m ∈ multiDeg d k, (cauchyCoeff (ofRealVec x₀) ρ F m).re * ∏ j : Fin d, y j ^ m j := by
    intro k
    simp only [p, sum_apply, smul_apply, smul_eq_mul]
    rw [← Finset.sum_attach (multiDeg d k)
      (fun m => (cauchyCoeff (ofRealVec x₀) ρ F m).re * ∏ j : Fin d, y j ^ m j)]
    refine Finset.sum_congr rfl fun ms _ => ?_
    set m : Fin d → ℕ := ms.1
    have hm : m ∈ multiDeg d k := ms.2
    congr 1
    have hmk : (∑ j, m j) = k := mem_multiDeg.mp hm
    let ec : Fin (∑ j, m j) ≃ Fin k := finCongr hmk
    have hval : monoMap k m hmk (fun _ => y) =
        ∏ l : Fin (∑ j, m j), y (coordOfMulti m l) := by
      simp only [monoMap, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn,
        ContinuousLinearMap.proj_apply]
      rw [← Equiv.prod_comp ec]; rfl
    rw [hval]
    have hc := prod_coordOfMulti m (ofRealVec y)
    have h1 : (∏ l, ofRealVec y (coordOfMulti m l)) =
        ((∏ l, y (coordOfMulti m l) : ℝ) : ℂ) := by simp [ofRealVec]
    have h2 : (∏ j, ofRealVec y j ^ m j) = ((∏ j, y j ^ m j : ℝ) : ℂ) := by simp [ofRealVec]
    rw [h1, h2] at hc
    exact Complex.ofReal_injective hc
  simp_rw [hpk]
  have hfib : ∀ k : ℕ,
      HasSum (fun m : {m : Fin d → ℕ // (∑ j, m j) = k} =>
        (cauchyCoeff (ofRealVec x₀) ρ F m.1).re * ∏ j, y j ^ m.1 j)
        (∑ m ∈ multiDeg d k, (cauchyCoeff (ofRealVec x₀) ρ F m).re * ∏ j, y j ^ m j) := by
    intro k
    have hfin : Finite {m : Fin d → ℕ // (∑ j, m j) = k} :=
      Finite.of_injective
        (fun m : {m : Fin d → ℕ // (∑ j, m j) = k} =>
          (⟨m.1, mem_multiDeg.mpr m.2⟩ : {m // m ∈ multiDeg d k}))
        fun _ _ h => Subtype.ext (congrArg (fun q : {m // m ∈ multiDeg d k} => q.1) h)
    cases nonempty_fintype {m : Fin d → ℕ // (∑ j, m j) = k}
    convert hasSum_fintype _ using 1
    symm
    exact Finset.sum_bij (fun m _ => m.1) (fun m _ => mem_multiDeg.mpr m.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun m hm => ⟨⟨m, mem_multiDeg.mp hm⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  let eqSig := Equiv.sigmaFiberEquiv (fun m : Fin d → ℕ => ∑ j, m j)
  exact (eqSig.hasSum_iff.mpr hresum).sigma hfib

private lemma complexify_analyticAt {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x₀ : Fin d → ℝ}
    (hf : AnalyticAt ℝ f x₀) :
    ∃ (R M : ℝ) (F : (Fin d → ℂ) → ℂ),
      0 < R ∧ 0 < M ∧
      DifferentiableOn ℂ F (ball (ofRealVec x₀) R) ∧
      (∀ z ∈ ball (ofRealVec x₀) R, ‖F z‖ ≤ M) ∧
      ∀ x ∈ ball x₀ R, F (ofRealVec x) = (f x : ℂ) := by
  obtain ⟨p, r, hp⟩ := hf
  let polyC (k : ℕ) (w : Fin d → ℂ) : ℂ :=
    ∑ α : Fin k → Fin d,
      ((p k (fun l => Pi.single (α l) (1 : ℝ)) : ℝ) : ℂ) * ∏ l : Fin k, w (α l)
  have hpoly_real : ∀ (k : ℕ) (u : Fin d → ℝ),
      polyC k (ofRealVec u) = (p k (fun _ => u) : ℂ) := fun k u => by
    have hexp : (fun _ : Fin k => u) =
        fun _ : Fin k => ∑ j : Fin d, u j • Pi.single j (1 : ℝ) := by
      ext _ j; simp [Pi.single_apply]
    conv_rhs => rw [hexp, ContinuousMultilinearMap.map_sum_finset]
    simp only [polyC, ofRealVec]; push_cast
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsm : p k (fun l => u (α l) • Pi.single (α l) (1 : ℝ)) =
        (∏ l : Fin k, u (α l)) * p k (fun l => Pi.single (α l) (1 : ℝ)) := by
      simp [ContinuousMultilinearMap.map_smul_univ]
    rw [hsm]; push_cast; ring
  have hcoeff_le : ∀ (k : ℕ) (α : Fin k → Fin d),
      ‖p k (fun l => Pi.single (α l) (1 : ℝ))‖ ≤ ‖p k‖ := fun k α => by
    refine ((p k).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun l _ => ?_
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
    by_cases h : j = α l <;> simp [h]
  have hpoly_norm : ∀ (k : ℕ) (w : Fin d → ℂ),
      ‖polyC k w‖ ≤ ‖p k‖ * ((d : ℝ) * ‖w‖) ^ k := fun k w => by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ α : Fin k → Fin d,
        ‖((p k (fun l => Pi.single (α l) (1 : ℝ)) : ℝ) : ℂ) * ∏ l : Fin k, w (α l)‖ ≤
          ‖p k‖ * ‖w‖ ^ k := fun α => by
      rw [norm_mul, Complex.norm_real, norm_prod]
      have h2 : (∏ l : Fin k, ‖w (α l)‖) ≤ ‖w‖ ^ k :=
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l _ => norm_le_pi_norm w (α l)).trans_eq
          (by simp)
      exact mul_le_mul (hcoeff_le k α) h2
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    calc ∑ α : Fin k → Fin d,
          ‖((p k (fun l => Pi.single (α l) (1 : ℝ)) : ℝ) : ℂ) * ∏ l : Fin k, w (α l)‖
        ≤ ∑ _ : Fin k → Fin d, (‖p k‖ * ‖w‖ ^ k) := Finset.sum_le_sum fun α _ => hterm α
      _ = ‖p k‖ * ((d : ℝ) * ‖w‖) ^ k := by simp [mul_pow]; ring
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_lt⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ENNReal.ofReal ρ₀ < min r 1 := by
    rcases ENNReal.lt_iff_exists_real_btwn.mp (lt_min hp.r_pos zero_lt_one) with ⟨x, _, hx0, hxl⟩
    have hxp : 0 < x := ENNReal.ofReal_pos.mp hx0
    exact ⟨x / 2, half_pos hxp,
      lt_trans ((ENNReal.ofReal_lt_ofReal_iff hxp).mpr (half_lt_self hxp)) hxl⟩
  have hρ₀_r : ENNReal.ofReal ρ₀ < p.radius :=
    lt_of_lt_of_le (hρ₀_lt.trans_le (min_le_left _ _)) hp.r_le
  set R : ℝ := ρ₀ / ((d : ℝ) + 1)
  have hR : 0 < R := div_pos hρ₀_pos (by positivity)
  have hdR : (d : ℝ) * R ≤ ρ₀ := by
    dsimp only [R]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  have hdom : Summable (fun k : ℕ => ‖p k‖ * ρ₀ ^ k) := by
    obtain ⟨ρNN, hρNN⟩ : ∃ ρNN : ℝ≥0, (ρNN : ℝ) = ρ₀ := ⟨⟨ρ₀, hρ₀_pos.le⟩, rfl⟩
    have hnn : (ρNN : ℝ≥0∞) < p.radius := by
      rw [← hρNN, ENNReal.ofReal_coe_nnreal] at hρ₀_r; exact hρ₀_r
    have hs0 := FormalMultilinearSeries.summable_norm_mul_pow p hnn
    rwa [hρNN] at hs0
  let F : (Fin d → ℂ) → ℂ := fun z => ∑' k : ℕ, polyC k (z - ofRealVec x₀)
  have hterm_le : ∀ k : ℕ, ∀ z ∈ ball (ofRealVec x₀) R,
      ‖polyC k (z - ofRealVec x₀)‖ ≤ ‖p k‖ * ρ₀ ^ k := fun k z hz => by
    have hzn : ‖z - ofRealVec x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
    exact (hpoly_norm k _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left hzn.le (Nat.cast_nonneg d)).trans hdR) k) (norm_nonneg _))
  set M : ℝ := (∑' k : ℕ, ‖p k‖ * ρ₀ ^ k) + 1
  have hM : 0 < M := by
    have : 0 ≤ ∑' k : ℕ, ‖p k‖ * ρ₀ ^ k := tsum_nonneg fun _ => by positivity
    dsimp only [M]; linarith
  have hbd : ∀ z ∈ ball (ofRealVec x₀) R, ‖F z‖ ≤ M := fun z hz => by
    have hs := hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => hterm_le k z hz
    exact (norm_tsum_le_tsum_norm hs).trans
      ((hs.tsum_le_tsum (fun k => hterm_le k z hz) hdom).trans (by dsimp only [M]; linarith))
  have hF_diff : DifferentiableOn ℂ F (ball (ofRealVec x₀) R) := by
    let pC : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ := fun k =>
      ∑ α : Fin k → Fin d,
        ((p k (fun l => Pi.single (α l) (1 : ℝ)) : ℝ) : ℂ) •
          ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
            fun l : Fin k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) (α l))
    have hpC_eq : ∀ k w, pC k (fun _ => w) = polyC k w := fun k w => by
      simp [pC, polyC, List.prod_ofFn]
    have hpC_norm : ∀ k : ℕ, ‖pC k‖ ≤ ‖p k‖ * (d : ℝ) ^ k := fun k => by
      refine (norm_sum_le _ _).trans ?_
      have ht : ∀ α : Fin k → Fin d,
          ‖((p k (fun l => Pi.single (α l) (1 : ℝ)) : ℝ) : ℂ) •
            ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
              fun l : Fin k => ContinuousLinearMap.proj (R := ℂ)
                (φ := fun _ : Fin d => ℂ) (α l))‖ ≤ ‖p k‖ := fun α => by
        rw [norm_smul, Complex.norm_real]
        have h2 : ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
            fun l : Fin k => ContinuousLinearMap.proj (R := ℂ)
              (φ := fun _ : Fin d => ℂ) (α l)‖ ≤ 1 := by
          refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun v => ?_
          simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
            ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn,
            ContinuousLinearMap.proj_apply, one_mul, norm_prod]
          exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l _ => norm_le_pi_norm (v l) _
        exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans (hcoeff_le k α)
      calc (∑ α : Fin k → Fin d, _) ≤ ∑ _ : Fin k → Fin d, ‖p k‖ :=
            Finset.sum_le_sum fun α _ => ht α
        _ = ‖p k‖ * (d : ℝ) ^ k := by simp [mul_comm]
    let RNN : ℝ≥0 := ⟨R, hR.le⟩
    have hpC_rad : (RNN : ℝ≥0∞) ≤ pC.radius := by
      refine pC.le_radius_of_bound M fun k => ?_
      calc ‖pC k‖ * (RNN : ℝ) ^ k
          ≤ (‖p k‖ * (d : ℝ) ^ k) * R ^ k :=
            mul_le_mul_of_nonneg_right (hpC_norm k) (by positivity)
        _ = ‖p k‖ * ((d : ℝ) * R) ^ k := by rw [mul_pow, mul_assoc]
        _ ≤ ‖p k‖ * ρ₀ ^ k := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hdR k) (norm_nonneg _)
        _ ≤ M := (hdom.le_tsum k fun _ _ => by positivity).trans (by dsimp only [M]; linarith)
    have hfps : HasFPowerSeriesOnBall F pC (ofRealVec x₀) RNN :=
      { r_le := hpC_rad
        r_pos := ENNReal.coe_pos.mpr hR
        hasSum := fun {w} hw => by
          have hwn : ‖w‖ < R := by
            rw [Metric.mem_eball, edist_dist, dist_zero_right] at hw
            have hr_eq : (RNN : ℝ≥0∞) = ENNReal.ofReal R :=
              (ENNReal.ofReal_eq_coe_nnreal hR.le).symm
            rw [hr_eq] at hw
            exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hw
          have hz : ofRealVec x₀ + w ∈ ball (ofRealVec x₀) R := by
            simpa [mem_ball, dist_eq_norm] using hwn
          have hs : Summable (fun k : ℕ => polyC k w) :=
            Summable.of_norm_bounded hdom fun k => by
              simpa using hterm_le k (ofRealVec x₀ + w) hz
          simp only [F, hpC_eq, add_sub_cancel_left]; exact hs.hasSum }
    intro z hz
    have hze : z ∈ Metric.eball (ofRealVec x₀) RNN := by
      rw [Metric.mem_eball, edist_dist]
      have hr_eq : (RNN : ℝ≥0∞) = ENNReal.ofReal R := (ENNReal.ofReal_eq_coe_nnreal hR.le).symm
      rw [hr_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (mem_ball.mp hz)
    exact (hfps.analyticAt_of_mem hze).differentiableAt.differentiableWithinAt
  have hreal : ∀ x ∈ ball x₀ R, F (ofRealVec x) = (f x : ℂ) := fun x hx => by
    have hxn : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
    have h1 : ‖x - x₀‖ ≤ ρ₀ := hxn.le.trans (div_le_self hρ₀_pos.le
      (by linarith [Nat.cast_nonneg (α := ℝ) d]))
    have hxr : x - x₀ ∈ Metric.eball (0 : Fin d → ℝ) r := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h1) (hρ₀_lt.trans_le (min_le_left _ _))
    have hps := hp.hasSum hxr
    rw [show x₀ + (x - x₀) = x by abel] at hps
    simp only [F, ← ofRealVec_sub, hpoly_real]
    exact (Complex.ofRealCLM.hasSum hps).tsum_eq
  exact ⟨R, M, F, hR, hM, hF_diff, hbd, hreal⟩

private lemma lipschitz_of_holomorphic_bounded {d : ℕ} {z₀ : Fin d → ℂ} {R M : ℝ}
    (hR : 0 < R) {F : (Fin d → ℂ) → ℂ}
    (hdiff : DifferentiableOn ℂ F (ball z₀ R))
    (hbd : ∀ z ∈ ball z₀ R, ‖F z‖ ≤ M) :
    ∀ z₁ ∈ ball z₀ (R / 2), ∀ z₂ ∈ ball z₀ (R / 2),
      ‖F z₁ - F z₂‖ ≤ (4 * M / R) * ‖z₁ - z₂‖ := by
  intro z₁ hz₁ z₂ hz₂
  by_cases h12 : z₁ = z₂
  · simp [h12]
  have h1 : ‖z₁ - z₀‖ < R / 2 := by simpa [mem_ball, dist_eq_norm] using hz₁
  have h2 : ‖z₂ - z₀‖ < R / 2 := by simpa [mem_ball, dist_eq_norm] using hz₂
  have hpos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  let g : ℂ → ℂ := fun u => F (z₂ + u • (z₁ - z₂))
  set ρ : ℝ := R / (4 * ‖z₁ - z₂‖)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hdisk : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ closedBall (t : ℂ) ρ,
      z₂ + u • (z₁ - z₂) ∈ ball z₀ R := by
    intro t ht u hu
    rw [mem_ball, dist_eq_norm]
    have hut : ‖u - (t : ℂ)‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hu
    have hpt : ‖(z₂ + (t : ℂ) • (z₁ - z₂)) - z₀‖ < R / 2 := by
      have hconv : z₂ + (t : ℂ) • (z₁ - z₂) - z₀ =
          ((1 - t : ℝ) : ℂ) • (z₂ - z₀) + (t : ℂ) • (z₁ - z₀) := by ext j; simp; ring
      rw [hconv]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      by_cases ht0 : t = 0
      · subst ht0; simpa using h2
      · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        linarith [mul_le_mul_of_nonneg_left h2.le (show 0 ≤ 1 - t by linarith [ht.2]),
          mul_lt_mul_of_pos_left h1 htp]
    have hrem : ‖(u - (t : ℂ)) • (z₁ - z₂)‖ ≤ R / 4 := by
      rw [norm_smul]
      calc ‖u - (t : ℂ)‖ * ‖z₁ - z₂‖ ≤ ρ * ‖z₁ - z₂‖ :=
            mul_le_mul_of_nonneg_right hut hpos.le
        _ = R / 4 := by dsimp only [ρ]; field_simp [hpos.ne']
    rw [show z₂ + u • (z₁ - z₂) - z₀ =
      (z₂ + (t : ℂ) • (z₁ - z₂) - z₀) + (u - (t : ℂ)) • (z₁ - z₂) by rw [sub_smul]; abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hg_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ g (t : ℂ) ∧
      ‖deriv g (t : ℂ)‖ ≤ (4 * M / R) * ‖z₁ - z₂‖ := fun t ht => by
    have hlin : Differentiable ℂ (fun u : ℂ => z₂ + u • (z₁ - z₂)) :=
      (differentiable_const z₂).add (differentiable_id.smul_const (z₁ - z₂))
    have hdo : DifferentiableOn ℂ g (closedBall (t : ℂ) ρ) := fun u hu =>
      ((hdiff.differentiableAt (isOpen_ball.mem_nhds (hdisk t ht u hu))).comp u
        (hlin u)).differentiableWithinAt
    have hgc : DiffContOnCl ℂ g (ball (t : ℂ) ρ) :=
      (hdo.mono closure_ball_subset_closedBall).diffContOnCl
    have hd : DifferentiableAt ℂ g (t : ℂ) :=
      (hdiff.differentiableAt
        (isOpen_ball.mem_nhds (hdisk t ht (t : ℂ) (mem_closedBall_self hρ.le)))).comp
        (t : ℂ) (hlin (t : ℂ))
    have hcau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hgc
      fun u hu => hbd _ (hdisk t ht u (sphere_subset_closedBall hu))
    refine ⟨hd, hcau.trans_eq ?_⟩
    dsimp only [ρ]; field_simp [hR.ne', hpos.ne']
  have hreal_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => g (s : ℂ)) (deriv g (t : ℂ)) (Icc 0 1) t := fun t ht => by
    have hc := (hg_diff t ht).1.hasDerivAt.comp t Complex.ofRealCLM.hasDerivAt
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, one_smul, Complex.ofReal_one,
      mul_one] using hc.hasDerivWithinAt
  simpa [g] using norm_image_sub_le_of_norm_deriv_le_segment_01' hreal_d
    fun t ht => (hg_diff t ⟨ht.1, ht.2.le⟩).2

private lemma analytic_implicit_1d {A : ℝ × ℝ → ℝ} (hA : AnalyticAt ℝ A (0, 0))
    (hdt : HasDerivAt (fun t : ℝ => A (t, 0)) 0 0)
    {c : ℝ} (hc : c ≠ 0) (hds : HasDerivAt (fun s : ℝ => A (0, s)) c 0) :
    ∃ (ε : ℝ) (σ : ℝ → ℝ),
      0 < ε ∧
      (∀ t ∈ Ioo (-ε) ε, AnalyticAt ℝ σ t) ∧
      σ 0 = 0 ∧
      HasDerivAt σ 0 0 ∧
      ∀ t ∈ Ioo (-ε) ε, A (t, σ t) = A (0, 0) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, A q - A (0, 0))
  obtain ⟨p, hp⟩ :=
    (analyticAt_fst.prod (hA.sub analyticAt_const) : AnalyticAt ℝ F (0, 0))
  have hstrict := hp.hasStrictFDerivAt
  have hfdA := hA.differentiableAt.hasFDerivAt
  have hA10 : fderiv ℝ A (0, 0) (1, 0) = 0 :=
    (hfdA.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ => (t, (0 : ℝ)))
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).unique hdt
  have hA01 : fderiv ℝ A (0, 0) (0, 1) = c :=
    (hfdA.comp_hasDerivAt (x := (0 : ℝ)) (f := fun s : ℝ => ((0 : ℝ), s))
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))).unique hds
  have hA_apply : ∀ q : ℝ × ℝ, fderiv ℝ A (0, 0) q = c * q.2 := fun q => by
    conv_lhs => rw [show q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul, hA10, hA01, smul_eq_mul, smul_eq_mul]; ring
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun q => (q.1, c * q.2)
      invFun := fun q => (q.1, c⁻¹ * q.2)
      left_inv := fun q => by ext <;> simp [inv_mul_cancel_left₀ hc]
      right_inv := fun q => by ext <;> simp [mul_inv_cancel_left₀ hc]
      map_add' := fun u v => by ext <;> simp [mul_add]
      map_smul' := fun r u => by ext <;> simp; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hF_fd : HasFDerivAt F (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    refine (hasFDerivAt_fst.prodMk (hfdA.sub (hasFDerivAt_const (A (0, 0)) (0, 0)))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q => Prod.ext (by simp [L]) (by simp [L, hA_apply q])
  have hL_eq : (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)) (p 1) =
      (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := hstrict.hasFDerivAt.unique hF_fd
  have hstrictL : HasStrictFDerivAt F (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := hL_eq ▸ hstrict
  let eF : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := hstrictL.toOpenPartialHomeomorph F
  have h0_src : ((0 : ℝ), (0 : ℝ)) ∈ eF.source := hstrictL.mem_toOpenPartialHomeomorph_source
  have hF0 : F (0, 0) = (0, 0) := by simp [F]
  have hp1 : p 1 =
      (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    by
      rw [← hL_eq]
      exact ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm_apply_apply _).symm
  have hsymm_an : AnalyticAt ℝ eF.symm (0, 0) := by
    have hs := eF.hasFPowerSeriesAt_symm h0_src hp hp1
    have he0 : eF (0, 0) = (0, 0) := hF0
    rw [he0] at hs; exact ⟨_, hs⟩
  let σ : ℝ → ℝ := fun t => (eF.symm (t, 0)).2
  have hcont_line : Continuous (fun t : ℝ => (t, (0 : ℝ))) := by fun_prop
  have hev_t : ∀ᶠ t : ℝ in 𝓝 0,
      AnalyticAt ℝ eF.symm (t, 0) ∧ (t, (0 : ℝ)) ∈ eF.target :=
    (hcont_line.continuousAt (x := 0)).eventually
      (hsymm_an.eventually_analyticAt.and
        (eF.open_target.mem_nhds (hF0 ▸ eF.map_source h0_src)))
  obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff.mp hev_t
  refine ⟨ε, σ, hε, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hlt : dist t 0 < ε := by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht
    have hin : AnalyticAt ℝ (fun s : ℝ => (s, (0 : ℝ))) t :=
      analyticAt_id.prod analyticAt_const
    have hmid : AnalyticAt ℝ (fun s : ℝ => eF.symm (s, 0)) t :=
      AnalyticAt.comp (g := eF.symm) (f := fun s : ℝ => (s, (0 : ℝ))) (hε_prop hlt).1 hin
    exact AnalyticAt.comp (g := Prod.snd) analyticAt_snd hmid
  · have hsymm0 : eF.symm (0, 0) = (0, 0) := by simpa [eF, hF0] using eF.left_inv h0_src
    simp [σ, hsymm0]
  · have hfd_symm : HasFDerivAt eF.symm (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
      have h0 := hstrictL.to_localInverse.hasFDerivAt
      rw [hF0] at h0; exact h0
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => (eF.symm p).2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (0, 0) :=
      HasFDerivAt.comp (g := Prod.snd) (0, 0) hasFDerivAt_snd hfd_symm
    have h2 : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) 0 :=
      (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) (0 : ℝ) h1 h2
    have hval : ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (1, 0) = 0 := by
      change (L.symm (1, 0)).2 = 0
      have : L.symm (1, 0) = (1, 0) := L.injective (by simp [L])
      rw [this]
    have hcomp' : HasDerivAt σ 0 0 := by rw [hval] at hcomp; exact hcomp
    exact hcomp'
  · intro t ht
    have hlt : dist t 0 < ε := by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht
    have hright : F (eF.symm (t, 0)) = (t, 0) := eF.right_inv (hε_prop hlt).2
    have hfst : (eF.symm (t, 0)).1 = t := congrArg Prod.fst hright
    have hpair : eF.symm (t, 0) = (t, σ t) := Prod.ext hfst rfl
    have h2 : A (eF.symm (t, 0)) - A (0, 0) = 0 := congrArg Prod.snd hright
    rw [hpair] at h2; linarith

/-! ## Section 2: Real-analytic local geodesic exponential map and Euler–Lagrange covariance -/

private noncomputable def eucToVec (n : ℕ) : Euc n ≃L[ℝ] (Fin n → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv

private lemma eucToVec_apply {n : ℕ} (x : Euc n) (i : Fin n) :
    eucToVec n x i = x.ofLp i := rfl

private lemma eucToVec_symm_ofLp {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    ((eucToVec n).symm x).ofLp i = x i := rfl

private def splitL {d : ℕ} (q : Fin (d + d) → ℂ) : Fin d → ℂ :=
  fun a => q (Fin.castAdd d a)

private def splitR {d : ℕ} (q : Fin (d + d) → ℂ) : Fin d → ℂ :=
  fun a => q (Fin.natAdd d a)

private def joinLR {d : ℕ} (z w : Fin d → ℂ) : Fin (d + d) → ℂ :=
  Fin.addCases z w

@[simp] private lemma splitL_joinLR {d : ℕ} (z w : Fin d → ℂ) :
    splitL (joinLR z w) = z := by ext a; simp only [splitL, joinLR, Fin.addCases_left]

@[simp] private lemma splitR_joinLR {d : ℕ} (z w : Fin d → ℂ) :
    splitR (joinLR z w) = w := by ext a; simp only [splitR, joinLR, Fin.addCases_right]

private lemma norm_joinLR_le {d : ℕ} {z w : Fin d → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hz : ‖z‖ ≤ C) (hw : ‖w‖ ≤ C) : ‖joinLR z w‖ ≤ C := by
  rw [pi_norm_le_iff_of_nonneg hC]
  exact fun i => Fin.addCases
    (fun a => by simp only [joinLR, Fin.addCases_left]; exact (norm_le_pi_norm z a).trans hz)
    (fun a => by simp only [joinLR, Fin.addCases_right]; exact (norm_le_pi_norm w a).trans hw) i

private lemma norm_splitL_le {d : ℕ} (q : Fin (d + d) → ℂ) : ‖splitL q‖ ≤ ‖q‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr fun a => norm_le_pi_norm q (Fin.castAdd d a)

private lemma norm_splitR_le {d : ℕ} (q : Fin (d + d) → ℂ) : ‖splitR q‖ ≤ ‖q‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr fun a => norm_le_pi_norm q (Fin.natAdd d a)

private noncomputable def cGeodRHS (cΓ : Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℂ)
    (q : Fin 6 → ℂ) : Fin 6 → ℂ :=
  joinLR (d := 3) (splitR (d := 3) q)
    fun c => -∑ a : Fin 3, ∑ b : Fin 3,
      cΓ c a b (splitL (d := 3) q) * splitR (d := 3) q a * splitR (d := 3) q b

private noncomputable def geodPicard (cΓ : Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℂ) :
    ℕ → ℝ → (Fin 6 → ℂ) → (Fin 6 → ℂ)
  | 0, _, q => q
  | n + 1, τ, q => q + ∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ n σ q)

private def IsGeodesicCurve (Γ : Euc 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (U : Set (Euc 3)) (γ γ' γ'' : ℝ → Euc 3) : Prop :=
  (∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ U) ∧
    ContinuousOn γ (Icc 0 1) ∧
    ContinuousOn γ' (Icc 0 1) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' τ) (Icc 0 1) τ) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ' (γ'' τ) (Icc 0 1) τ) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ c : Fin 3,
      (γ'' τ).ofLp c +
        ∑ a : Fin 3, ∑ b : Fin 3, Γ (γ τ) c a b * (γ' τ).ofLp a * (γ' τ).ofLp b = 0

private lemma differentiableAt_intervalIntegral
    {H : ℝ → ℂ → ℂ} {τ η : ℝ} {w₀ : ℂ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hη : 0 < η)
    (hHc : ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2) (Icc 0 1 ×ˢ closedBall w₀ (η / 2)))
    (hHd : ∀ σ ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (H σ) (ball w₀ (η / 2))) :
    DifferentiableAt ℂ (fun w => ∫ σ in (0 : ℝ)..τ, H σ w) w₀ := by
  let rsum : ℕ → ℂ → ℂ := fun N w =>
    ((τ / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
      ∑ l ∈ Finset.range (N + 1), H (τ * (l : ℝ) / ((N + 1 : ℕ) : ℝ)) w
  have hptI : ∀ (N l : ℕ), l ≤ N + 1 →
      τ * (l : ℝ) / ((N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun N l hl => by
    have hle : (l : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hl
    exact ⟨div_nonneg (mul_nonneg hτ.1 (Nat.cast_nonneg l)) (by positivity),
      (div_le_one (by positivity)).mpr
      (by nlinarith [hτ.1, hτ.2, Nat.cast_nonneg (α := ℝ) l])⟩
  have hrsum_d : ∀ N : ℕ, DifferentiableOn ℂ (rsum N) (ball w₀ (η / 2)) := fun N =>
    DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun l hl =>
      hHd _ (hptI N l (Finset.mem_range.mp hl).le)) _
  have hunif_rs : TendstoUniformlyOn rsum
      (fun w => ∫ σ in (0 : ℝ)..τ, H σ w) atTop (ball w₀ (η / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δu, hδu, huc⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod (isCompact_closedBall w₀ (η / 2))).uniformContinuousOn_of_continuous
        hHc) (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (1 / δu), fun N hN w hw => ?_⟩
    have hNδ : τ / ((N + 1 : ℕ) : ℝ) < δu := by
      have h1 : 1 / δu < ((N + 1 : ℕ) : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_of_le hN)
      rw [div_lt_iff₀ (by positivity)]
      have : 1 < δu * ((N + 1 : ℕ) : ℝ) := by rw [div_lt_iff₀ hδu] at h1; linarith
      nlinarith [hτ.2, hδu]
    have hw_cl : w ∈ closedBall w₀ (η / 2) := ball_subset_closedBall hw
    have hiH : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        IntervalIntegrable (fun σ => H σ w) volume a b := fun a b ha hb =>
      ((hHc.comp (continuous_id.prodMk continuous_const).continuousOn
        fun σ hσ => ⟨hσ, hw_cl⟩).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    let pt (l : ℕ) : ℝ := τ * (l : ℝ) / ((N + 1 : ℕ) : ℝ)
    have hsplit : (∫ σ in (0 : ℝ)..τ, H σ w) =
        ∑ l ∈ Finset.range (N + 1), ∫ σ in pt l..pt (l + 1), H σ w := by
      have h0 : pt 0 = 0 := by simp [pt]
      have h1 : pt (N + 1) = τ := by
        dsimp only [pt]; field_simp [show ((N + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      rw [← h0, ← h1]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun l hl =>
        hiH _ _ (hptI N l hl.le) (hptI N (l + 1) hl)).symm
    have hrsum_eq : rsum N w =
        ∑ l ∈ Finset.range (N + 1), ∫ _σ in pt l..pt (l + 1), H (pt l) w := by
      simp only [rsum, Finset.mul_sum, intervalIntegral.integral_const, Complex.real_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show pt (l + 1) - pt l = τ / ((N + 1 : ℕ) : ℝ) by dsimp only [pt]; push_cast; ring]
    rw [dist_eq_norm, hsplit, hrsum_eq, ← Finset.sum_sub_distrib]
    have hstep : ∀ l ∈ Finset.range (N + 1),
        ‖(∫ σ in pt l..pt (l + 1), H σ w) - (∫ _ in pt l..pt (l + 1), H (pt l) w)‖ ≤
          (ε / 2) * (τ / ((N + 1 : ℕ) : ℝ)) := fun l hl => by
      have hl1 : l + 1 ≤ N + 1 := Finset.mem_range.mp hl
      rw [← intervalIntegral.integral_sub
        (hiH _ _ (hptI N l (Nat.le_of_succ_le hl1)) (hptI N (l + 1) hl1)) intervalIntegrable_const]
      have hlen : pt (l + 1) - pt l = τ / ((N + 1 : ℕ) : ℝ) := by
        dsimp only [pt]; push_cast; ring
      have hle_pt : pt l ≤ pt (l + 1) := by
        have : 0 ≤ pt (l + 1) - pt l := by rw [hlen]; exact div_nonneg hτ.1 (by positivity)
        linarith
      have hbd : ∀ σ ∈ Set.uIoc (pt l) (pt (l + 1)), ‖H σ w - H (pt l) w‖ ≤ ε / 2 := fun σ hσ => by
        rw [Set.uIoc_of_le hle_pt] at hσ
        have hσI : σ ∈ Icc (0 : ℝ) 1 := ⟨(hptI N l (Nat.le_of_succ_le hl1)).1.trans hσ.1.le,
          hσ.2.trans (hptI N (l + 1) hl1).2⟩
        have hd : dist (σ, w) (pt l, w) < δu := by
          simp only [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_pos (sub_pos.mpr hσ.1)]
          exact max_lt ((sub_le_sub_right hσ.2 _).trans_lt (hlen.symm ▸ hNδ)) hδu
        rw [← dist_eq_norm]
        exact (huc (σ, w) ⟨hσI, hw_cl⟩ (pt l, w) ⟨hptI N l (Nat.le_of_succ_le hl1), hw_cl⟩ hd).le
      have hi0 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rwa [abs_of_nonneg (sub_nonneg.mpr hle_pt), hlen] at hi0
    calc ‖∑ l ∈ Finset.range (N + 1),
            ((∫ σ in pt l..pt (l + 1), H σ w) - (∫ _ in pt l..pt (l + 1), H (pt l) w))‖
        ≤ ∑ l ∈ Finset.range (N + 1), (ε / 2) * (τ / ((N + 1 : ℕ) : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hstep)
      _ = (ε / 2) * τ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast at hne ⊢; field_simp [hne]
      _ ≤ ε / 2 := mul_le_of_le_one_right (half_pos hε).le hτ.2
      _ < ε := half_lt_self hε
  exact (hunif_rs.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall hrsum_d) isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self (half_pos hη)))

private lemma geodPicard_step_diff
    {x₀ : Fin 3 → ℝ} {R₀ : ℝ} {cΓ : Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℂ}
    (hRHS_diff : ∀ q : Fin 6 → ℂ, splitL (d := 3) q ∈ ball (ofRealVec x₀) (R₀ / 2) →
      DifferentiableAt ℂ (cGeodRHS cΓ) q)
    {Ω : Set (Fin 6 → ℂ)} (hΩ_open : IsOpen Ω) {m : ℕ}
    (hrhs_c : ContinuousOn (fun p : ℝ × (Fin 6 → ℂ) =>
      cGeodRHS cΓ (geodPicard cΓ m p.1 p.2)) (Icc 0 1 ×ˢ Ω))
    (hboxL : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω,
      splitL (d := 3) (geodPicard cΓ m τ q) ∈ ball (ofRealVec x₀) (R₀ / 2))
    (hdiff_m : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω, ∀ j : Fin 6,
      DifferentiableAt ℂ (fun w : ℂ => geodPicard cΓ m τ (Function.update q j w)) (q j))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q : Fin 6 → ℂ} (hq : q ∈ Ω) (j : Fin 6) :
    DifferentiableAt ℂ
      (fun w : ℂ => geodPicard cΓ (m + 1) τ (Function.update q j w)) (q j) := by
  have hupd_c : Continuous (fun w : ℂ => Function.update q j w) :=
    continuous_pi fun i => by
      by_cases hij : i = j
      · subst hij; simpa only [Function.update_self] using continuous_id'
      · simp [Function.update_of_ne hij, continuous_const]
  have hqj_mem : Function.update q j (q j) ∈ Ω := by rwa [Function.update_eq_self]
  obtain ⟨η, hη, hsubW⟩ := Metric.isOpen_iff.mp (hΩ_open.preimage hupd_c) (q j) hqj_mem
  have hq_add : DifferentiableAt ℂ (fun w : ℂ => Function.update q j w) (q j) :=
    differentiableAt_pi.mpr fun i => by
      by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_of_ne hij]
  refine hq_add.add (differentiableAt_pi.mpr fun i => ?_)
  obtain ⟨G, hG⟩ : ∃ G : ℝ × (Fin 6 → ℂ) → ℂ,
      ∀ r, G r = cGeodRHS cΓ (geodPicard cΓ m r.1 r.2) i :=
    ⟨fun r => cGeodRHS cΓ (geodPicard cΓ m r.1 r.2) i, fun _ => rfl⟩
  have hGc : ContinuousOn G (Icc 0 1 ×ˢ Ω) := by
    have heq : G = (fun v : Fin 6 → ℂ => v i) ∘
        (fun r : ℝ × (Fin 6 → ℂ) => cGeodRHS cΓ (geodPicard cΓ m r.1 r.2)) :=
      funext hG
    rw [heq]; exact (continuous_apply i).comp_continuousOn hrhs_c
  let φp : ℝ × ℂ → ℝ × (Fin 6 → ℂ) := fun p => (p.1, Function.update q j p.2)
  have hφp : Continuous φp := continuous_fst.prodMk (hupd_c.comp continuous_snd)
  let H : ℝ → ℂ → ℂ := fun σ w => G (σ, Function.update q j w)
  have hHc : ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2)
      (Icc 0 1 ×ˢ closedBall (q j) (η / 2)) :=
    ContinuousOn.comp (g := G) (f := φp) hGc hφp.continuousOn
      fun p hp => ⟨hp.1, hsubW (closedBall_subset_ball (half_lt_self hη) hp.2)⟩
  have hHd : ∀ σ ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (H σ) (ball (q j) (η / 2)) := by
    intro σ hσ w hw
    have hqw : Function.update q j w ∈ Ω := hsubW (ball_subset_ball (half_lt_self hη).le hw)
    have h1' : DifferentiableAt ℂ
        (fun u => geodPicard cΓ m σ (Function.update q j u)) w := by
      have h0 := hdiff_m σ hσ (Function.update q j w) hqw j
      simpa only [Function.update_self, Function.update_idem] using h0
    have h2' : DifferentiableAt ℂ
        (fun u => cGeodRHS cΓ (geodPicard cΓ m σ (Function.update q j u))) w :=
      DifferentiableAt.comp (g := cGeodRHS cΓ) w (hRHS_diff _ (hboxL σ hσ _ hqw)) h1'
    have h3' : DifferentiableAt ℂ (H σ) w := by
      have heq : H σ = fun u => cGeodRHS cΓ (geodPicard cΓ m σ (Function.update q j u)) i :=
        funext fun u => hG (σ, Function.update q j u)
      rw [heq]
      exact DifferentiableAt.comp (g := fun v : Fin 6 → ℂ => v i) w
        ((differentiable_apply (𝕜 := ℂ) i).differentiableAt) h2'
    exact h3'.differentiableWithinAt
  have hdH := differentiableAt_intervalIntegral hτ hη hHc hHd
  refine hdH.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hη))] with w hw
  simp only [H, hG]
  have hqw : Function.update q j w ∈ Ω := hsubW (ball_subset_ball (half_lt_self hη).le hw)
  have hiw : IntervalIntegrable
      (fun σ => cGeodRHS cΓ (geodPicard cΓ m σ (Function.update q j w))) volume 0 τ :=
    ((hrhs_c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun σ hσ => ⟨hσ, hqw⟩).mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ)).intervalIntegrable
  exact ((ContinuousLinearMap.proj (R := ℂ) i).intervalIntegral_comp_comm hiw).symm

private lemma geodPicard_inv
    {Γ : Euc 3 → Fin 3 → Fin 3 → Fin 3 → ℝ} {x₀ : Fin 3 → ℝ}
    {R₀ r₁ δ₀ : ℝ} (_hR₀ : 0 < R₀) (hr₁_eq : r₁ = R₀ / 4) (hδ₀ : 0 < δ₀)
    (h2δ_lt_r1 : 2 * δ₀ < r₁)
    {cΓ : Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℂ}
    (hcΓ_real : ∀ c a b, ∀ x ∈ ball x₀ R₀,
      cΓ c a b (ofRealVec x) = (Γ ((eucToVec 3).symm x) c a b : ℂ))
    (hRHS_L : ∀ q : Fin 6 → ℂ, ‖splitL (d := 3) (cGeodRHS cΓ q)‖ = ‖splitR (d := 3) q‖)
    (hRHS_R_le : ∀ q, splitL (d := 3) q ∈ ball (ofRealVec x₀) (R₀ / 2) →
      ‖splitR (d := 3) q‖ ≤ 2 * δ₀ → ‖splitR (d := 3) (cGeodRHS cΓ q)‖ ≤ δ₀)
    (hRHS_cont : ContinuousOn (cGeodRHS cΓ)
      {q | splitL (d := 3) q ∈ ball (ofRealVec x₀) (R₀ / 2)})
    (hRHS_diff : ∀ q : Fin 6 → ℂ, splitL (d := 3) q ∈ ball (ofRealVec x₀) (R₀ / 2) →
      DifferentiableAt ℂ (cGeodRHS cΓ) q)
    {Ω : Set (Fin 6 → ℂ)}
    (hΩ_def : Ω = {q : Fin 6 → ℂ |
      splitL (d := 3) q ∈ ball (ofRealVec x₀) r₁ ∧ ‖splitR (d := 3) q‖ < δ₀})
    (hΩ_open : IsOpen Ω) :
    ∀ n : ℕ,
      ContinuousOn (fun p : ℝ × (Fin 6 → ℂ) => geodPicard cΓ n p.1 p.2) (Icc 0 1 ×ˢ Ω) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω,
        splitL (d := 3) (geodPicard cΓ n τ q) ∈ ball (ofRealVec x₀) (R₀ / 2) ∧
        ‖splitR (d := 3) (geodPicard cΓ n τ q)‖ ≤ 2 * δ₀) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω, ∀ j : Fin 6,
        DifferentiableAt ℂ (fun w : ℂ => geodPicard cΓ n τ (Function.update q j w)) (q j)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q : Fin 6 → ℝ, ofRealVec q ∈ Ω →
        ∀ j : Fin 6, (geodPicard cΓ n τ (ofRealVec q) j).im = 0) := by
  intro n; induction n with
  | zero =>
      refine ⟨continuous_snd.continuousOn, fun _ _ q hq => by
        rw [hΩ_def] at hq
        exact ⟨ball_subset_ball (by linarith) hq.1, hq.2.le.trans (by linarith)⟩,
        fun _ _ q _ j => differentiableAt_pi.mpr fun i => ?_,
        fun _ _ _ _ _ => by simp [geodPicard, ofRealVec]⟩
      simp only [geodPicard]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_of_ne hij, differentiableAt_const]
  | succ m ih =>
      rcases ih with ⟨hcont_m, hbox_m, hdiff_m, hreal_m⟩
      have hrhs_c : ContinuousOn (fun p : ℝ × (Fin 6 → ℂ) =>
          cGeodRHS cΓ (geodPicard cΓ m p.1 p.2)) (Icc 0 1 ×ˢ Ω) :=
        hRHS_cont.comp hcont_m fun p hp => (hbox_m p.1 hp.1 p.2 hp.2).1
      have hcont_s : ContinuousOn (fun p : ℝ × (Fin 6 → ℂ) =>
          geodPicard cΓ (m + 1) p.1 p.2) (Icc 0 1 ×ˢ Ω) := by
        refine continuous_snd.continuousOn.add ?_
        rintro ⟨τ₀, q₀⟩ ⟨hτ₀, hq₀⟩
        rw [Metric.continuousWithinAt_iff]; intro ε hε
        obtain ⟨ηΩ, hηΩ, hsubΩ⟩ := Metric.isOpen_iff.mp hΩ_open q₀ hq₀
        have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall q₀ (ηΩ / 2)) :=
          isCompact_Icc.prod (isCompact_closedBall _ _)
        have hsubK : Icc (0 : ℝ) 1 ×ˢ closedBall q₀ (ηΩ / 2) ⊆ Icc 0 1 ×ˢ Ω :=
          fun p hp => ⟨hp.1, hsubΩ (closedBall_subset_ball (half_lt_self hηΩ) hp.2)⟩
        obtain ⟨ηu, hηu, huc⟩ := Metric.uniformContinuousOn_iff.mp
          (hK.uniformContinuousOn_of_continuous (hrhs_c.mono hsubK)) (ε / 2) (half_pos hε)
        set δ_all : ℝ := min (min (ηΩ / 2) ηu) (ε / (4 * (2 * δ₀ + 1)))
        refine ⟨δ_all, lt_min (lt_min (half_pos hηΩ) hηu) (by positivity), ?_⟩
        rintro ⟨τ, q⟩ ⟨hτ, hq⟩ hdist
        have hdτ : |τ - τ₀| < δ_all := by
          simpa [Real.dist_eq] using (le_max_left _ _).trans_lt hdist
        have hdq : dist q q₀ < min (ηΩ / 2) ηu :=
          ((le_max_right _ _).trans_lt hdist).trans_le (min_le_left _ _)
        have hi1 : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → ∀ q' ∈ Ω,
            IntervalIntegrable (fun σ => cGeodRHS cΓ (geodPicard cΓ m σ q')) volume a b :=
          fun a b ha hb q' hq' =>
            ((hrhs_c.comp (continuous_id.prodMk continuous_const).continuousOn
              fun σ hσ => ⟨hσ, hq'⟩).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
        rw [dist_eq_norm]; dsimp only
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (hi1 0 τ₀ ⟨le_rfl, zero_le_one⟩ hτ₀ q hq) (hi1 τ₀ τ hτ₀ hτ q hq),
          show (∫ σ in (0 : ℝ)..τ₀, cGeodRHS cΓ (geodPicard cΓ m σ q)) +
              (∫ σ in τ₀..τ, cGeodRHS cΓ (geodPicard cΓ m σ q)) -
              (∫ σ in (0 : ℝ)..τ₀, cGeodRHS cΓ (geodPicard cΓ m σ q₀)) =
            (∫ σ in (0 : ℝ)..τ₀, (cGeodRHS cΓ (geodPicard cΓ m σ q) -
              cGeodRHS cΓ (geodPicard cΓ m σ q₀))) +
            (∫ σ in τ₀..τ, cGeodRHS cΓ (geodPicard cΓ m σ q)) by
            rw [intervalIntegral.integral_sub (hi1 0 τ₀ ⟨le_rfl, zero_le_one⟩ hτ₀ q hq)
              (hi1 0 τ₀ ⟨le_rfl, zero_le_one⟩ hτ₀ q₀ hq₀)]; abel]
        have hI1 : ‖∫ σ in (0 : ℝ)..τ₀, (cGeodRHS cΓ (geodPicard cΓ m σ q) -
            cGeodRHS cΓ (geodPicard cΓ m σ q₀))‖ ≤ ε / 2 := by
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
            fun σ hσ => ?_).trans ?_
          · have hσI := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ₀ (uIoc_subset_uIcc hσ)
            have hcl : q ∈ closedBall q₀ (ηΩ / 2) :=
              ball_subset_closedBall (mem_ball.mpr (hdq.trans_le (min_le_left _ _)))
            have hpd : dist (σ, q) (σ, q₀) < ηu := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
              exact hdq.trans_le (min_le_right _ _)
            rw [← dist_eq_norm]
            exact (huc (σ, q) ⟨hσI, hcl⟩ (σ, q₀)
              ⟨hσI, mem_closedBall_self (half_pos hηΩ).le⟩ hpd).le
          · rw [sub_zero, abs_of_nonneg hτ₀.1]
            exact mul_le_of_le_one_right (by positivity) hτ₀.2
        have hI2 : ‖∫ σ in τ₀..τ, cGeodRHS cΓ (geodPicard cΓ m σ q)‖ < ε / 2 := by
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * δ₀)
            fun σ hσ => ?_).trans_lt ?_
          · obtain ⟨hbL, hbR⟩ :=
              hbox_m σ (uIcc_subset_Icc hτ₀ hτ (uIoc_subset_uIcc hσ)) q hq
            exact norm_joinLR_le (by positivity) hbR ((hRHS_R_le _ hbL hbR).trans (by linarith))
          · calc 2 * δ₀ * |τ - τ₀| ≤ (2 * δ₀ + 1) * |τ - τ₀| :=
                  mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
              _ < (2 * δ₀ + 1) * (ε / (4 * (2 * δ₀ + 1))) :=
                  mul_lt_mul_of_pos_left (hdτ.trans_le (min_le_right _ _)) (by positivity)
              _ = ε / 4 := by
                  have hne : (2 * δ₀ + 1 : ℝ) ≠ 0 := by linarith
                  field_simp [hne]
              _ < ε / 2 := by linarith
        exact (norm_add_le _ _).trans_lt (by linarith)
      have hbox_s : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω,
          splitL (d := 3) (geodPicard cΓ (m + 1) τ q) ∈ ball (ofRealVec x₀) (R₀ / 2) ∧
          ‖splitR (d := 3) (geodPicard cΓ (m + 1) τ q)‖ ≤ 2 * δ₀ := fun τ hτ q hq => by
        have hi : IntervalIntegrable
            (fun σ => cGeodRHS cΓ (geodPicard cΓ m σ q)) volume 0 τ :=
          ((hrhs_c.comp (continuous_id.prodMk continuous_const).continuousOn
            fun σ hσ => ⟨hσ, hq⟩).mono
            (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ)).intervalIntegrable
        have hL_bd : ‖splitL (d := 3)
            (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q))‖ ≤ 2 * δ₀ := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro a
          have hev : (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q)) (Fin.castAdd 3 a) =
              ∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q) (Fin.castAdd 3 a) :=
            ((ContinuousLinearMap.proj (R := ℂ)
              (Fin.castAdd 3 a)).intervalIntegral_comp_comm hi).symm
          dsimp only [splitL]; rw [hev]
          have hbd1 : ∀ σ ∈ Set.uIoc 0 τ,
              ‖cGeodRHS cΓ (geodPicard cΓ m σ q) (Fin.castAdd 3 a)‖ ≤ 2 * δ₀ := fun σ hσ => by
            have hσI := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ (uIoc_subset_uIcc hσ)
            exact (norm_le_pi_norm (splitL (d := 3) (cGeodRHS cΓ (geodPicard cΓ m σ q))) a).trans
              ((hRHS_L _).trans_le (hbox_m σ hσI q hq).2)
          have hi1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd1
          rw [sub_zero, abs_of_nonneg hτ.1] at hi1
          exact hi1.trans (mul_le_of_le_one_right (by positivity) hτ.2)
        have hR_bd : ‖splitR (d := 3)
            (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q))‖ ≤ δ₀ := by
          rw [pi_norm_le_iff_of_nonneg hδ₀.le]; intro a
          have hev : (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q)) (Fin.natAdd 3 a) =
              ∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q) (Fin.natAdd 3 a) :=
            ((ContinuousLinearMap.proj (R := ℂ)
              (Fin.natAdd 3 a)).intervalIntegral_comp_comm hi).symm
          dsimp only [splitR]; rw [hev]
          have hbd2 : ∀ σ ∈ Set.uIoc 0 τ,
              ‖cGeodRHS cΓ (geodPicard cΓ m σ q) (Fin.natAdd 3 a)‖ ≤ δ₀ := fun σ hσ => by
            have hσI := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ (uIoc_subset_uIcc hσ)
            obtain ⟨hbL, hbR⟩ := hbox_m σ hσI q hq
            exact (norm_le_pi_norm (splitR (d := 3) (cGeodRHS cΓ (geodPicard cΓ m σ q))) a).trans
              (hRHS_R_le _ hbL hbR)
          have hi2 := intervalIntegral.norm_integral_le_of_norm_le_const hbd2
          rw [sub_zero, abs_of_nonneg hτ.1] at hi2
          exact hi2.trans (mul_le_of_le_one_right hδ₀.le hτ.2)
        have hq' : splitL (d := 3) q ∈ ball (ofRealVec x₀) r₁ ∧ ‖splitR (d := 3) q‖ < δ₀ := by
          rwa [hΩ_def] at hq
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]
          have hq1 : ‖splitL (d := 3) q - ofRealVec x₀‖ < r₁ := by
            simpa [mem_ball, dist_eq_norm] using hq'.1
          rw [show splitL (d := 3) (geodPicard cΓ (m + 1) τ q) - ofRealVec x₀ =
            (splitL (d := 3) q - ofRealVec x₀) +
              splitL (d := 3) (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q)) by
            ext a; simp [geodPicard, splitL]; ring]
          refine (norm_add_le _ _).trans_lt ?_
          linarith
        · rw [show splitR (d := 3) (geodPicard cΓ (m + 1) τ q) =
            splitR (d := 3) q +
              splitR (d := 3) (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q)) by
            ext a; simp [geodPicard, splitR]]
          exact (norm_add_le _ _).trans (by linarith [hq'.2])
      have hdiff_s : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω, ∀ j : Fin 6,
          DifferentiableAt ℂ
            (fun w : ℂ => geodPicard cΓ (m + 1) τ (Function.update q j w)) (q j) :=
        fun τ hτ q hq j => geodPicard_step_diff hRHS_diff hΩ_open hrhs_c
          (fun σ hσ r hr => (hbox_m σ hσ r hr).1) hdiff_m hτ hq j
      have hreal_s : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q : Fin 6 → ℝ, ofRealVec q ∈ Ω →
          ∀ j : Fin 6, (geodPicard cΓ (m + 1) τ (ofRealVec q) j).im = 0 := by
        intro τ hτ q hq j
        have hi : IntervalIntegrable
            (fun σ => cGeodRHS cΓ (geodPicard cΓ m σ (ofRealVec q))) volume 0 τ :=
          ((hrhs_c.comp (continuous_id.prodMk continuous_const).continuousOn
            fun σ hσ => ⟨hσ, hq⟩).mono
            (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ)).intervalIntegrable
        let Lim : (Fin 6 → ℂ) →L[ℝ] ℝ :=
          Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)
        have hev : ((∫ σ in (0 : ℝ)..τ,
              cGeodRHS cΓ (geodPicard cΓ m σ (ofRealVec q))) j).im =
            ∫ σ in (0 : ℝ)..τ, (cGeodRHS cΓ (geodPicard cΓ m σ (ofRealVec q)) j).im :=
          (Lim.intervalIntegral_comp_comm hi).symm
        simp only [geodPicard, Pi.add_apply, Complex.add_im, ofRealVec, Complex.ofReal_im,
          zero_add, hev]
        have hzero : ∀ σ ∈ Set.uIoc 0 τ,
            (cGeodRHS cΓ (geodPicard cΓ m σ (ofRealVec q)) j).im = 0 := fun σ hσ => by
          have hσI := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ (uIoc_subset_uIcc hσ)
          let pr : Fin 6 → ℝ := fun l => (geodPicard cΓ m σ (ofRealVec q) l).re
          have hpr : geodPicard cΓ m σ (ofRealVec q) = ofRealVec pr := by
            ext l; exact Complex.ext (by simp [ofRealVec, pr])
              (by simp [ofRealVec, hreal_m σ hσI q hq l])
          rw [hpr]
          refine Fin.addCases (m := 3) (n := 3)
            (fun _ => by simp [cGeodRHS, joinLR, splitR, ofRealVec])
            (fun c => ?_) j
          have hx_in : (fun a => pr (Fin.castAdd 3 a)) ∈ ball x₀ R₀ := by
            have hL := (hbox_m σ hσI _ hq).1
            rw [hpr] at hL
            have heqL : splitL (d := 3) (ofRealVec pr) =
                ofRealVec (fun a => pr (Fin.castAdd 3 a)) := rfl
            have : ‖ofRealVec (fun a => pr (Fin.castAdd 3 a)) - ofRealVec x₀‖ < R₀ / 2 := by
              rw [heqL, mem_ball, dist_eq_norm] at hL; exact hL
            rw [← ofRealVec_sub, norm_ofRealVec] at this
            rw [mem_ball, dist_eq_norm]; linarith
          have hcΓr : ∀ a b : Fin 3, cΓ c a b (splitL (ofRealVec pr)) =
              (Γ ((eucToVec 3).symm fun i => pr (Fin.castAdd 3 i)) c a b : ℂ) :=
            fun a b => hcΓ_real c a b _ hx_in
          simp only [cGeodRHS, joinLR, Fin.addCases_right, hcΓr, splitR, ofRealVec]
          rw [show (-∑ a : Fin 3, ∑ b : Fin 3,
              (Γ ((eucToVec 3).symm fun i => pr (Fin.castAdd 3 i)) c a b : ℂ) *
                (pr (Fin.natAdd 3 a) : ℂ) * (pr (Fin.natAdd 3 b) : ℂ)) =
              ((-∑ a : Fin 3, ∑ b : Fin 3,
                Γ ((eucToVec 3).symm fun i => pr (Fin.castAdd 3 i)) c a b *
                  pr (Fin.natAdd 3 a) * pr (Fin.natAdd 3 b) : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_im]
        rw [intervalIntegral.integral_congr_ae (ae_of_all _ hzero),
          intervalIntegral.integral_zero]
      exact ⟨hcont_s, hbox_s, hdiff_s, hreal_s⟩

private lemma geodPicard_diff
    {x₀ : Fin 3 → ℝ} {R₀ δ₀ K_lip : ℝ} (hδ₀ : 0 < δ₀) (hK_pos : 0 < K_lip)
    {cΓ : Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℂ}
    (hRHS_R_le : ∀ q, splitL (d := 3) q ∈ ball (ofRealVec x₀) (R₀ / 2) →
      ‖splitR (d := 3) q‖ ≤ 2 * δ₀ → ‖splitR (d := 3) (cGeodRHS cΓ q)‖ ≤ δ₀)
    (hRHS_lip : ∀ q₁ q₂,
      splitL (d := 3) q₁ ∈ ball (ofRealVec x₀) (R₀ / 2) → ‖splitR (d := 3) q₁‖ ≤ 2 * δ₀ →
      splitL (d := 3) q₂ ∈ ball (ofRealVec x₀) (R₀ / 2) → ‖splitR (d := 3) q₂‖ ≤ 2 * δ₀ →
      ‖cGeodRHS cΓ q₁ - cGeodRHS cΓ q₂‖ ≤ K_lip * ‖q₁ - q₂‖)
    (hRHS_cont : ContinuousOn (cGeodRHS cΓ)
      {q | splitL (d := 3) q ∈ ball (ofRealVec x₀) (R₀ / 2)})
    {Ω : Set (Fin 6 → ℂ)}
    (hpic_cont : ∀ n, ContinuousOn (fun p : ℝ × (Fin 6 → ℂ) => geodPicard cΓ n p.1 p.2)
      (Icc 0 1 ×ˢ Ω))
    (hpic_box : ∀ n, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω,
      splitL (d := 3) (geodPicard cΓ n τ q) ∈ ball (ofRealVec x₀) (R₀ / 2) ∧
      ‖splitR (d := 3) (geodPicard cΓ n τ q)‖ ≤ 2 * δ₀) :
    ∀ n : ℕ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω,
      ‖geodPicard cΓ (n + 1) τ q - geodPicard cΓ n τ q‖ ≤
        2 * δ₀ * (K_lip * τ) ^ n / (Nat.factorial n : ℝ) := by
  intro n; induction n with
  | zero =>
      intro τ hτ q hq
      simp only [geodPicard, add_sub_cancel_left, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, div_one]
      obtain ⟨hbL, hbR⟩ := hpic_box 0 0 ⟨le_rfl, zero_le_one⟩ q hq
      dsimp only [geodPicard] at hbL hbR
      have hbd : ‖cGeodRHS cΓ q‖ ≤ 2 * δ₀ :=
        norm_joinLR_le (by positivity) hbR ((hRHS_R_le q hbL hbR).trans (by linarith))
      have hint : ‖∫ _ in (0 : ℝ)..τ, cGeodRHS cΓ q‖ ≤ 2 * δ₀ * |τ - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => hbd
      rw [sub_zero, abs_of_nonneg hτ.1] at hint
      exact hint.trans (mul_le_of_le_one_right (by positivity) hτ.2)
  | succ m ih =>
      intro τ hτ q hq
      have hi_fn : ∀ k : ℕ, IntervalIntegrable
          (fun σ => cGeodRHS cΓ (geodPicard cΓ k σ q)) volume 0 τ := fun k =>
        (((hRHS_cont.comp (hpic_cont k)
          fun p hp => (hpic_box k p.1 hp.1 p.2 hp.2).1).comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun σ hσ => ⟨hσ, hq⟩).mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ)).intervalIntegrable
      have hsub : geodPicard cΓ (m + 2) τ q - geodPicard cΓ (m + 1) τ q =
          ∫ σ in (0 : ℝ)..τ, (cGeodRHS cΓ (geodPicard cΓ (m + 1) σ q) -
            cGeodRHS cΓ (geodPicard cΓ m σ q)) := by
        change (q + ∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ (m + 1) σ q)) -
          (q + ∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q)) = _
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi_fn (m + 1)) (hi_fn m)]
      rw [hsub]
      have hstep : ∀ σ ∈ Icc (0 : ℝ) τ,
          ‖cGeodRHS cΓ (geodPicard cΓ (m + 1) σ q) - cGeodRHS cΓ (geodPicard cΓ m σ q)‖ ≤
            (2 * δ₀ * K_lip ^ (m + 1) / (Nat.factorial m : ℝ)) * σ ^ m := fun σ hσ => by
        have hσI : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans hτ.2⟩
        obtain ⟨hL1, hR1⟩ := hpic_box (m + 1) σ hσI q hq
        obtain ⟨hL0, hR0⟩ := hpic_box m σ hσI q hq
        calc ‖cGeodRHS cΓ (geodPicard cΓ (m + 1) σ q) - cGeodRHS cΓ (geodPicard cΓ m σ q)‖
            ≤ K_lip * ‖geodPicard cΓ (m + 1) σ q - geodPicard cΓ m σ q‖ :=
              hRHS_lip _ _ hL1 hR1 hL0 hR0
          _ ≤ K_lip * (2 * δ₀ * (K_lip * σ) ^ m / (Nat.factorial m : ℝ)) :=
              mul_le_mul_of_nonneg_left (ih σ hσI q hq) hK_pos.le
          _ = (2 * δ₀ * K_lip ^ (m + 1) / (Nat.factorial m : ℝ)) * σ ^ m := by
              rw [mul_pow, pow_succ]; ring
      calc ‖∫ σ in (0 : ℝ)..τ, (cGeodRHS cΓ (geodPicard cΓ (m + 1) σ q) -
              cGeodRHS cΓ (geodPicard cΓ m σ q))‖
          ≤ ∫ σ in (0 : ℝ)..τ, ‖cGeodRHS cΓ (geodPicard cΓ (m + 1) σ q) -
              cGeodRHS cΓ (geodPicard cΓ m σ q)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hτ.1
        _ ≤ ∫ σ in (0 : ℝ)..τ,
              (2 * δ₀ * K_lip ^ (m + 1) / (Nat.factorial m : ℝ)) * σ ^ m :=
            intervalIntegral.integral_mono_on hτ.1 ((hi_fn (m + 1)).sub (hi_fn m)).norm
              (((continuous_pow m).const_mul _).intervalIntegrable 0 τ) hstep
        _ = 2 * δ₀ * (K_lip * τ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
            have h1 : (Nat.factorial m : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
            have hpow : ∫ x in (0 : ℝ)..τ, x ^ m = τ ^ (m + 1) / ((m : ℝ) + 1) := by
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (f := fun x : ℝ => x ^ (m + 1) / ((m : ℝ) + 1))
                (f' := fun x : ℝ => x ^ m)
                (fun x _ => ((hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1)).congr_deriv
                  (by push_cast; rw [mul_div_cancel_left₀ _ h2]))
                ((continuous_pow m).intervalIntegrable 0 τ)
              simpa [zero_pow (Nat.succ_ne_zero m)] using hftc
            rw [intervalIntegral.integral_const_mul, hpow, Nat.factorial_succ, Nat.cast_mul,
              mul_pow]
            push_cast; field_simp [h1, h2]

private lemma cGeodRHS_lip
    {x₀ : Fin 3 → ℝ} {R₀ M₀ L₀ δ₀ : ℝ} (hR₀ : 0 < R₀) (hM₀ : 0 < M₀) (hL₀ : 0 < L₀)
    (hδ₀ : 0 < δ₀) {cΓ : Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℂ}
    (hcΓ_bd : ∀ c a b, ∀ z ∈ ball (ofRealVec x₀) R₀, ‖cΓ c a b z‖ ≤ M₀)
    (hcΓ_lip : ∀ c a b, ∀ z₁ ∈ ball (ofRealVec x₀) (R₀ / 2),
      ∀ z₂ ∈ ball (ofRealVec x₀) (R₀ / 2), ‖cΓ c a b z₁ - cΓ c a b z₂‖ ≤ L₀ * ‖z₁ - z₂‖)
    {q₁ q₂ : Fin 6 → ℂ}
    (hL₁ : splitL (d := 3) q₁ ∈ ball (ofRealVec x₀) (R₀ / 2))
    (hR₁ : ‖splitR (d := 3) q₁‖ ≤ 2 * δ₀)
    (hL₂ : splitL (d := 3) q₂ ∈ ball (ofRealVec x₀) (R₀ / 2))
    (hR₂ : ‖splitR (d := 3) q₂‖ ≤ 2 * δ₀) :
    ‖cGeodRHS cΓ q₁ - cGeodRHS cΓ q₂‖ ≤
      (1 + 36 * L₀ * δ₀ ^ 2 + 36 * M₀ * δ₀) * ‖q₁ - q₂‖ := by
  set K_lip : ℝ := 1 + 36 * L₀ * δ₀ ^ 2 + 36 * M₀ * δ₀
  have _ : 0 < R₀ := hR₀
  have _ : 0 < δ₀ := hδ₀
  rw [pi_norm_le_iff_of_nonneg (by dsimp only [K_lip]; positivity)]
  refine fun i => Fin.addCases (m := 3) (n := 3) (fun a => ?_) (fun c => ?_) i
  · have : (cGeodRHS cΓ q₁ - cGeodRHS cΓ q₂) (Fin.castAdd 3 a) =
        (q₁ - q₂) (Fin.natAdd 3 a) := by simp [cGeodRHS, joinLR, splitR]
    rw [this]
    calc ‖(q₁ - q₂) (Fin.natAdd 3 a)‖ ≤ 1 * ‖q₁ - q₂‖ := by
          simpa using norm_le_pi_norm (q₁ - q₂) (Fin.natAdd 3 a)
      _ ≤ K_lip * ‖q₁ - q₂‖ := mul_le_mul_of_nonneg_right
          (by dsimp only [K_lip]; linarith [show 0 ≤ 36 * L₀ * δ₀ ^ 2 by positivity,
            show 0 ≤ 36 * M₀ * δ₀ by positivity]) (norm_nonneg _)
  · have hval : (cGeodRHS cΓ q₁ - cGeodRHS cΓ q₂) (Fin.natAdd 3 c) =
        -(∑ a : Fin 3, ∑ b : Fin 3,
          ((cΓ c a b (splitL q₁) - cΓ c a b (splitL q₂)) * splitR q₁ a * splitR q₁ b +
            cΓ c a b (splitL q₂) * (splitR q₁ a - splitR q₂ a) * splitR q₁ b +
            cΓ c a b (splitL q₂) * splitR q₂ a * (splitR q₁ b - splitR q₂ b))) := by
      simp only [Pi.sub_apply, cGeodRHS, joinLR, Fin.addCases_right]
      rw [neg_sub_neg, ← neg_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hval, norm_neg]
    have hdL := norm_splitL_le (d := 3) (q₁ - q₂)
    have hdR := norm_splitR_le (d := 3) (q₁ - q₂)
    have hterm : ∀ a b : Fin 3,
        ‖(cΓ c a b (splitL q₁) - cΓ c a b (splitL q₂)) * splitR q₁ a * splitR q₁ b +
          cΓ c a b (splitL q₂) * (splitR q₁ a - splitR q₂ a) * splitR q₁ b +
          cΓ c a b (splitL q₂) * splitR q₂ a * (splitR q₁ b - splitR q₂ b)‖ ≤
          (4 * L₀ * δ₀ ^ 2 + 4 * M₀ * δ₀) * ‖q₁ - q₂‖ := fun a b => by
      refine (norm_add₃_le).trans ?_
      have hc1 := (hcΓ_lip c a b _ hL₁ _ hL₂).trans (mul_le_mul_of_nonneg_left hdL hL₀.le)
      have hc2 := hcΓ_bd c a b _ (ball_subset_ball (by linarith) hL₂)
      have ht1 := mul_le_mul (mul_le_mul hc1 ((norm_le_pi_norm _ a).trans hR₁)
        (norm_nonneg _) (by positivity)) ((norm_le_pi_norm _ b).trans hR₁)
        (norm_nonneg _) (by positivity)
      have ht2 := mul_le_mul (mul_le_mul hc2
        ((norm_le_pi_norm (splitR q₁ - splitR q₂) a).trans hdR) (norm_nonneg _) hM₀.le)
        ((norm_le_pi_norm _ b).trans hR₁) (norm_nonneg _) (by positivity)
      have ht3 := mul_le_mul (mul_le_mul hc2 ((norm_le_pi_norm _ a).trans hR₂)
        (norm_nonneg _) hM₀.le) ((norm_le_pi_norm (splitR q₁ - splitR q₂) b).trans hdR)
        (norm_nonneg _) (by positivity)
      simp only [norm_mul]
      have ht1' : ‖cΓ c a b (splitL q₁) - cΓ c a b (splitL q₂)‖ *
          ‖splitR q₁ a‖ * ‖splitR q₁ b‖ ≤ 4 * L₀ * δ₀ ^ 2 * ‖q₁ - q₂‖ :=
        ht1.trans_eq (by ring)
      have ht2' : ‖cΓ c a b (splitL q₂)‖ *
          ‖(splitR (d := 3) q₁ - splitR (d := 3) q₂) a‖ *
          ‖splitR q₁ b‖ ≤ 2 * M₀ * δ₀ * ‖q₁ - q₂‖ := ht2.trans_eq (by ring)
      have ht3' : ‖cΓ c a b (splitL q₂)‖ * ‖splitR q₂ a‖ *
          ‖(splitR (d := 3) q₁ - splitR (d := 3) q₂) b‖ ≤
          2 * M₀ * δ₀ * ‖q₁ - q₂‖ := ht3.trans_eq (by ring)
      change _ ≤ (4 * L₀ * δ₀ ^ 2 + 4 * M₀ * δ₀) * ‖q₁ - q₂‖
      simp only [Pi.sub_apply] at ht2' ht3'
      linarith
    calc ‖∑ a : Fin 3, ∑ b : Fin 3, _‖
        ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, ((4 * L₀ * δ₀ ^ 2 + 4 * M₀ * δ₀) * ‖q₁ - q₂‖) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hterm a b))
      _ = (36 * L₀ * δ₀ ^ 2 + 36 * M₀ * δ₀) * ‖q₁ - q₂‖ := by simp; ring
      _ ≤ K_lip * ‖q₁ - q₂‖ :=
          mul_le_mul_of_nonneg_right (by dsimp only [K_lip]; linarith) (norm_nonneg _)

private lemma hasDerivWithinAt_of_eq_add_integral
    {g₀ : Euc 3} {g1 g2 : ℝ → Euc 3} (hg2 : ContinuousOn g2 (Icc 0 1))
    (heq : ∀ τ ∈ Icc (0 : ℝ) 1, g1 τ = g₀ + ∫ σ in (0 : ℝ)..τ, g2 σ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt g1 (g2 τ₀) (Icc 0 1) τ₀ := by
  refine HasDerivWithinAt.congr (f := fun τ => g₀ + ∫ σ in (0 : ℝ)..τ, g2 σ) ?_
    heq (heq τ₀ hτ₀)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨η, hη, hcl⟩ := Metric.continuousWithinAt_iff.mp (hg2 τ₀ hτ₀) (ε / 2) (half_pos hε)
  filter_upwards [inter_mem_nhdsWithin (Icc 0 1) (ball_mem_nhds τ₀ hη)] with τ ⟨hτ, hdτ⟩
  have hig : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable g2 volume a b := fun a b ha hb =>
    (hg2.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  rw [add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hig 0 τ₀ ⟨le_rfl, zero_le_one⟩ hτ₀) (hig τ₀ τ hτ₀ hτ),
    add_sub_cancel_left, ← intervalIntegral.integral_const (g2 τ₀),
    ← intervalIntegral.integral_sub (hig τ₀ τ hτ₀ hτ) intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
    fun σ hσ => ?_).trans (by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (τ - τ₀)])
  have hσI := uIcc_subset_Icc hτ₀ hτ (uIoc_subset_uIcc hσ)
  have h1' : |τ - τ₀| < η := by simpa [mem_ball, Real.dist_eq] using hdτ
  have hσd : dist σ τ₀ < η := by
    rw [Real.dist_eq, abs_lt]; rw [abs_lt] at h1'
    rcases Set.mem_uIcc.mp (uIoc_subset_uIcc hσ) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      exact ⟨by linarith, by linarith⟩
  exact dist_eq_norm (g2 σ) (g2 τ₀) ▸ (hcl hσI hσd).le

private lemma hasDerivAt_of_quad_bound
    {F : Euc 3 → Euc 3} {y : Euc 3} {δ₀ M₀ : ℝ} (hδ₀ : 0 < δ₀) (hM₀ : 0 < M₀)
    (hquad : ∀ w : Euc 3, ‖w‖ < δ₀ / 2 → ‖F w - y - w‖ ≤ 72 * M₀ * ‖w‖ ^ 2)
    (v : Euc 3) :
    HasDerivAt (fun τ : ℝ => F (τ • v)) v 0 := by
  have hF0 : F 0 = y := by
    have h0 := hquad 0 (by simpa using half_pos hδ₀)
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
    exact h0
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set η : ℝ := min (δ₀ / (2 * (‖v‖ + 1))) (ε / (72 * M₀ * (‖v‖ + 1) ^ 2))
  have hη : 0 < η := by dsimp only [η]; positivity
  filter_upwards [ball_mem_nhds (0 : ℝ) hη] with τ hτ
  have hτa : |τ| < η := by simpa [mem_ball, Real.dist_eq] using hτ
  have hw_lt : ‖τ • v‖ < δ₀ / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |τ| * ‖v‖ ≤ |τ| * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg τ)
      _ < (δ₀ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
          mul_lt_mul_of_pos_right (hτa.trans_le (min_le_left _ _)) (by positivity)
      _ = δ₀ / 2 := by
          have h1 : ‖v‖ + 1 ≠ 0 := by positivity
          field_simp [h1]
  have hbd := hquad (τ • v) hw_lt
  simp only [zero_smul, hF0, sub_zero, norm_smul, Real.norm_eq_abs] at hbd ⊢
  calc ‖F (τ • v) - y - τ • v‖
      ≤ 72 * M₀ * (|τ| * ‖v‖) ^ 2 := hbd
    _ = (72 * M₀ * ‖v‖ ^ 2 * |τ|) * |τ| := by ring
    _ ≤ (72 * M₀ * (‖v‖ + 1) ^ 2 * η) * |τ| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg τ)
        refine mul_le_mul ?_ hτa.le (abs_nonneg τ) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg v) (by linarith) 2) (by positivity)
    _ ≤ ε * |τ| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg τ)
        calc 72 * M₀ * (‖v‖ + 1) ^ 2 * η
            ≤ 72 * M₀ * (‖v‖ + 1) ^ 2 * (ε / (72 * M₀ * (‖v‖ + 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma local_exp_quad_bound
    {x₀ : Fin 3 → ℝ} {R₀ M₀ δ₀ : ℝ} (hR₀ : 0 < R₀) (hM₀ : 0 < M₀) (hδ₀ : 0 < δ₀)
    (h36Mδ : 36 * M₀ * δ₀ ≤ 1)
    {cΓ : Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℂ}
    (hcΓ_bd : ∀ c a b, ∀ z ∈ ball (ofRealVec x₀) R₀, ‖cΓ c a b z‖ ≤ M₀)
    {Ω : Set (Fin 6 → ℂ)}
    (hRHS_cont : ContinuousOn (cGeodRHS cΓ)
      {q : Fin 6 → ℂ | splitL (d := 3) q ∈ ball (ofRealVec x₀) (R₀ / 2)})
    (hpic_c : ∀ m, ContinuousOn (fun p : ℝ × (Fin 6 → ℂ) => geodPicard cΓ m p.1 p.2)
      (Icc 0 1 ×ˢ Ω))
    (hpic_L : ∀ m, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω,
      splitL (d := 3) (geodPicard cΓ m τ q) ∈ ball (ofRealVec x₀) (R₀ / 2))
    {Φ : ℝ → (Fin 6 → ℂ) → (Fin 6 → ℂ)}
    (hΦ_unif : TendstoUniformlyOn
      (fun (n : ℕ) (p : ℝ × (Fin 6 → ℂ)) => geodPicard cΓ n p.1 p.2)
      (fun p => Φ p.1 p.2) atTop (Icc 0 1 ×ˢ Ω))
    (hΦ_cont : ContinuousOn (fun p : ℝ × (Fin 6 → ℂ) => Φ p.1 p.2) (Icc 0 1 ×ˢ Ω))
    (hΦ_L : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω,
      splitL (d := 3) (Φ τ q) ∈ ball (ofRealVec x₀) (R₀ / 2))
    (hΦ_int : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω,
      Φ τ q = q + ∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (Φ σ q))
    {y w : Euc 3} {q : Fin 6 → ℝ} (hq : ofRealVec q ∈ Ω)
    (hqL : ∀ a, q (Fin.castAdd 3 a) = y.ofLp a)
    (hqR : ∀ a, q (Fin.natAdd 3 a) = w.ofLp a)
    (hw : ‖w‖ < δ₀ / 2) :
    ‖((eucToVec 3).symm fun a => (Φ 1 (ofRealVec q) (Fin.castAdd 3 a)).re) - y - w‖ ≤
      72 * M₀ * ‖w‖ ^ 2 := by
  have _ : 0 < R₀ := hR₀
  have _ : 0 < δ₀ := hδ₀
  have hqR_le : ‖splitR (d := 3) (ofRealVec q)‖ ≤ ‖w‖ := by
    rw [show splitR (d := 3) (ofRealVec q) = ofRealVec (eucToVec 3 w) by
      ext a; simp only [splitR, ofRealVec, hqR, eucToVec_apply], norm_ofRealVec]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun a => PiLp.norm_apply_le w a
  have hpic_w : ∀ n : ℕ, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖splitR (d := 3) (geodPicard cΓ n τ (ofRealVec q))‖ ≤ 2 * ‖w‖ := fun n => by
    induction n with
    | zero => intro _ _; dsimp only [geodPicard]; linarith [norm_nonneg w, hqR_le]
    | succ m ih =>
        intro τ hτ
        have hi : IntervalIntegrable
            (fun σ => cGeodRHS cΓ (geodPicard cΓ m σ (ofRealVec q))) volume 0 τ :=
          (((hRHS_cont.comp (hpic_c m) fun p hp => hpic_L m p.1 hp.1 p.2 hp.2).comp
            (continuous_id.prodMk continuous_const).continuousOn
            fun σ hσ => ⟨hσ, hq⟩).mono
            (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ)).intervalIntegrable
        have h36w : 36 * M₀ * ‖w‖ ^ 2 ≤ ‖w‖ := by
          have h1 : 36 * M₀ * ‖w‖ ≤ 1 :=
            (mul_le_mul_of_nonneg_left (hw.le.trans (by linarith))
              (by positivity)).trans h36Mδ
          nlinarith [norm_nonneg w]
        have hint_R : ‖splitR (d := 3)
            (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ (ofRealVec q)))‖ ≤ ‖w‖ := by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]; intro c
          have hev : (∫ σ in (0 : ℝ)..τ,
                cGeodRHS cΓ (geodPicard cΓ m σ (ofRealVec q))) (Fin.natAdd 3 c) =
              ∫ σ in (0 : ℝ)..τ,
                cGeodRHS cΓ (geodPicard cΓ m σ (ofRealVec q)) (Fin.natAdd 3 c) :=
            ((ContinuousLinearMap.proj (R := ℝ)
              (Fin.natAdd 3 c)).intervalIntegral_comp_comm hi).symm
          dsimp only [splitR]; rw [hev]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖w‖)
            fun σ hσ => ?_).trans
            (by rw [sub_zero, abs_of_nonneg hτ.1]
                exact mul_le_of_le_one_right (norm_nonneg w) hτ.2)
          have hσI := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ (uIoc_subset_uIcc hσ)
          have hbL := hpic_L m σ hσI _ hq
          have hbR := ih σ hσI
          simp only [cGeodRHS, joinLR, Fin.addCases_right, norm_neg]
          refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
              show ‖_‖ ≤ M₀ * (2 * ‖w‖) * (2 * ‖w‖) from by
                rw [norm_mul, norm_mul]
                exact mul_le_mul
                  (mul_le_mul (hcΓ_bd c a b _ (ball_subset_ball (by linarith) hbL))
                    ((norm_le_pi_norm _ a).trans hbR) (norm_nonneg _) hM₀.le)
                  ((norm_le_pi_norm _ b).trans hbR)
                  (norm_nonneg _) (by positivity)))).trans ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; linarith
        rw [show splitR (d := 3) (geodPicard cΓ (m + 1) τ (ofRealVec q)) =
          splitR (d := 3) (ofRealVec q) + splitR (d := 3)
            (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ (ofRealVec q))) by
          ext a; simp [geodPicard, splitR]]
        exact (norm_add_le _ _).trans (by linarith)
  have hcR : Continuous (splitR (d := 3)) :=
    continuous_pi fun a => continuous_apply (Fin.natAdd 3 a)
  have hΦ_w : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖splitR (d := 3) (Φ τ (ofRealVec q))‖ ≤ 2 * ‖w‖ := fun τ hτ =>
    le_of_tendsto (hcR.norm.continuousAt.tendsto.comp
      (TendstoUniformlyOn.tendsto_at hΦ_unif (x := (τ, ofRealVec q)) ⟨hτ, hq⟩))
      (Eventually.of_forall fun n => hpic_w n τ hτ)
  have hRHSc : ContinuousOn (fun σ => cGeodRHS cΓ (Φ σ (ofRealVec q))) (Icc 0 1) :=
    hRHS_cont.comp
      (hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun σ hσ => ⟨hσ, hq⟩) fun σ hσ => hΦ_L σ hσ _ hq
  have hvel_d : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖splitR (d := 3) (Φ τ (ofRealVec q)) - ofRealVec (eucToVec 3 w)‖ ≤
        36 * M₀ * ‖w‖ ^ 2 := fun τ hτ => by
    have hhi : IntervalIntegrable
        (fun σ => cGeodRHS cΓ (Φ σ (ofRealVec q))) volume 0 τ :=
      (hRHSc.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ)).intervalIntegrable
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro c
    have h1 := congrArg (fun z : Fin 6 → ℂ => z (Fin.natAdd 3 c)) (hΦ_int τ hτ _ hq)
    have hev : (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (Φ σ (ofRealVec q))) (Fin.natAdd 3 c) =
        ∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (Φ σ (ofRealVec q)) (Fin.natAdd 3 c) :=
      ((ContinuousLinearMap.proj (R := ℝ)
        (Fin.natAdd 3 c)).intervalIntegral_comp_comm hhi).symm
    have heq_c : (splitR (d := 3) (Φ τ (ofRealVec q)) - ofRealVec (eucToVec 3 w)) c =
        ∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (Φ σ (ofRealVec q)) (Fin.natAdd 3 c) := by
      simp only [Pi.sub_apply, splitR, h1, Pi.add_apply, ofRealVec, hqR, eucToVec_apply,
        add_sub_cancel_left]
      exact hev
    rw [heq_c]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 36 * M₀ * ‖w‖ ^ 2)
      fun σ hσ => ?_).trans
      (by rw [sub_zero, abs_of_nonneg hτ.1]
          exact mul_le_of_le_one_right (by positivity) hτ.2)
    have hσI := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ (uIoc_subset_uIcc hσ)
    have hbL := hΦ_L σ hσI _ hq; have hbR := hΦ_w σ hσI
    simp only [cGeodRHS, joinLR, Fin.addCases_right, norm_neg]
    calc ‖∑ a : Fin 3, ∑ b : Fin 3, _‖
        ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, (M₀ * (2 * ‖w‖) * (2 * ‖w‖)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
              rw [norm_mul, norm_mul]
              exact mul_le_mul
                (mul_le_mul (hcΓ_bd c a b _ (ball_subset_ball (by linarith) hbL))
                  ((norm_le_pi_norm _ a).trans hbR) (norm_nonneg _) hM₀.le)
                ((norm_le_pi_norm _ b).trans hbR) (norm_nonneg _) (by positivity)))
      _ = 36 * M₀ * ‖w‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  set res : Euc 3 :=
    ((eucToVec 3).symm fun a => (Φ 1 (ofRealVec q) (Fin.castAdd 3 a)).re) - y - w
  have hpos_d : ‖eucToVec 3 res‖ ≤ 36 * M₀ * ‖w‖ ^ 2 := by
    have h01 : Set.uIcc (0 : ℝ) 1 ⊆ Icc 0 1 :=
      uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hhi : IntervalIntegrable
        (fun σ => cGeodRHS cΓ (Φ σ (ofRealVec q))) volume 0 1 :=
      (hRHSc.mono h01).intervalIntegrable
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro a
    have h1 := congrArg (fun z : Fin 6 → ℂ => z (Fin.castAdd 3 a))
      (hΦ_int 1 ⟨zero_le_one, le_rfl⟩ _ hq)
    have hev : (∫ σ in (0 : ℝ)..1, cGeodRHS cΓ (Φ σ (ofRealVec q))) (Fin.castAdd 3 a) =
        ∫ σ in (0 : ℝ)..1, cGeodRHS cΓ (Φ σ (ofRealVec q)) (Fin.castAdd 3 a) :=
      ((ContinuousLinearMap.proj (R := ℝ)
        (Fin.castAdd 3 a)).intervalIntegral_comp_comm hhi).symm
    have hi1 : IntervalIntegrable
        (fun σ => cGeodRHS cΓ (Φ σ (ofRealVec q)) (Fin.castAdd 3 a)) volume 0 1 :=
      (((continuous_apply (Fin.castAdd 3 a)).comp_continuousOn hRHSc).mono h01).intervalIntegrable
    have heq_a : eucToVec 3 res a =
        (∫ σ in (0 : ℝ)..1,
          (splitR (d := 3) (Φ σ (ofRealVec q)) a - (w.ofLp a : ℂ))).re := by
      have hsub_i : (∫ σ in (0 : ℝ)..1,
          (splitR (d := 3) (Φ σ (ofRealVec q)) a - (w.ofLp a : ℂ))) =
          (∫ σ in (0 : ℝ)..1, cGeodRHS cΓ (Φ σ (ofRealVec q)) (Fin.castAdd 3 a)) -
            (w.ofLp a : ℂ) := by
        simpa only [cGeodRHS, joinLR, Fin.addCases_left, intervalIntegral.integral_const,
          sub_zero, one_smul] using intervalIntegral.integral_sub hi1
          (intervalIntegrable_const (μ := volume) (c := (w.ofLp a : ℂ)))
      simp only [res, eucToVec_apply, PiLp.sub_apply, eucToVec_symm_ofLp, h1, Pi.add_apply,
        ofRealVec, hqL, hev, hsub_i, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      ring
    rw [heq_a, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans
      ((intervalIntegral.norm_integral_le_of_norm_le_const (C := 36 * M₀ * ‖w‖ ^ 2)
        fun σ hσ => ?_).trans (by simp))
    rw [uIoc_of_le zero_le_one] at hσ
    exact (norm_le_pi_norm _ a).trans (hvel_d σ ⟨hσ.1.le, hσ.2⟩)
  have hsq : (∑ a : Fin 3, ‖eucToVec 3 res a‖ ^ 2) ≤ (2 * ‖eucToVec 3 res‖) ^ 2 := by
    have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (eucToVec 3 res) 0) 2
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (eucToVec 3 res) 1) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (eucToVec 3 res) 2) 2
    rw [Fin.sum_univ_three]; nlinarith [sq_nonneg ‖eucToVec 3 res‖]
  have hres_le : ‖res‖ ≤ 2 * ‖eucToVec 3 res‖ := by
    rw [EuclideanSpace.norm_eq]
    simpa only [eucToVec_apply] using
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  linarith

private lemma exists_local_analytic_exp
    {Γ : Euc 3 → Fin 3 → Fin 3 → Fin 3 → ℝ} {U : Set (Euc 3)} (hU : IsOpen U)
    {y₀ : Euc 3} (hy₀ : y₀ ∈ U)
    (hΓ : ∀ c a b : Fin 3, AnalyticAt ℝ (fun y : Euc 3 => Γ y c a b) y₀) :
    ∃ (ry δv : ℝ) (locExp : Euc 3 × Euc 3 → Euc 3),
      0 < ry ∧ 0 < δv ∧
      ball y₀ ry ⊆ U ∧
      (∀ p ∈ ball y₀ ry ×ˢ ball (0 : Euc 3) δv, AnalyticAt ℝ locExp p) ∧
      (∀ y ∈ ball y₀ ry, ∀ v ∈ ball (0 : Euc 3) δv,
        ∃ γ γ' γ'' : ℝ → Euc 3,
          IsGeodesicCurve Γ U γ γ' γ'' ∧
          γ 0 = y ∧ γ' 0 = v ∧ γ 1 = locExp (y, v)) ∧
      (∀ y ∈ ball y₀ ry, locExp (y, 0) = y) ∧
      ∀ y ∈ ball y₀ ry, ∀ v : Euc 3,
        HasDerivAt (fun τ : ℝ => locExp (y, τ • v)) v 0 := by
  let x₀ : Fin 3 → ℝ := eucToVec 3 y₀
  have hcomp : ∀ idx : Fin 3 × Fin 3 × Fin 3,
      ∃ (R M : ℝ) (F : (Fin 3 → ℂ) → ℂ),
        0 < R ∧ 0 < M ∧
        DifferentiableOn ℂ F (ball (ofRealVec x₀) R) ∧
        (∀ z ∈ ball (ofRealVec x₀) R, ‖F z‖ ≤ M) ∧
        ∀ x ∈ ball x₀ R, F (ofRealVec x) =
          (Γ ((eucToVec 3).symm x) idx.1 idx.2.1 idx.2.2 : ℂ) := fun idx =>
    complexify_analyticAt (f := fun x => Γ ((eucToVec 3).symm x) idx.1 idx.2.1 idx.2.2)
      ((show AnalyticAt ℝ (fun y => Γ y idx.1 idx.2.1 idx.2.2) ((eucToVec 3).symm x₀) by
          simpa only [x₀, ContinuousLinearEquiv.symm_apply_apply] using
            hΓ idx.1 idx.2.1 idx.2.2).comp
        ((eucToVec 3).symm.analyticAt x₀))
  choose Rfn Mfn Ffn hRfn hMfn hDfn hBfn hRealfn using hcomp
  obtain ⟨rU, hrU, hballU⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
  have heuc_le : ∀ u : Fin 3 → ℝ, ‖(eucToVec 3).symm u‖ ≤ 2 * ‖u‖ := fun u => by
    rw [EuclideanSpace.norm_eq]
    have hsq : (∑ a : Fin 3, ‖u a‖ ^ 2) ≤ (2 * ‖u‖) ^ 2 := by
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u 0) 2
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u 1) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u 2) 2
      rw [Fin.sum_univ_three]; nlinarith [sq_nonneg ‖u‖]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hvec_le : ∀ v : Euc 3, ‖eucToVec 3 v‖ ≤ ‖v‖ := fun v =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun a => PiLp.norm_apply_le v a
  obtain ⟨R₀, hR₀, hR₀_rU, hR₀_le⟩ :
      ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ rU / 2 ∧ ∀ c a b, R₀ ≤ Rfn (c, a, b) :=
    ⟨min (rU / 2) (Finset.univ.inf' Finset.univ_nonempty Rfn),
      lt_min (half_pos hrU) ((Finset.lt_inf'_iff _).mpr fun idx _ => hRfn idx),
      min_le_left _ _,
      fun c a b => (min_le_right _ _).trans (Finset.inf'_le Rfn (Finset.mem_univ (c, a, b)))⟩
  obtain ⟨M₀, hM₀, hM₀_ge⟩ :
      ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ c a b, Mfn (c, a, b) ≤ M₀ :=
    ⟨Finset.univ.sup' Finset.univ_nonempty Mfn,
      lt_of_lt_of_le (hMfn (0, 0, 0)) (Finset.le_sup' Mfn (Finset.mem_univ (0, 0, 0))),
      fun c a b => Finset.le_sup' Mfn (Finset.mem_univ (c, a, b))⟩
  obtain ⟨cΓ, hcΓ_diff, hcΓ_bd, hcΓ_real⟩ :
      ∃ cΓ : Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℂ,
        (∀ c a b, DifferentiableOn ℂ (cΓ c a b) (ball (ofRealVec x₀) R₀)) ∧
        (∀ c a b, ∀ z ∈ ball (ofRealVec x₀) R₀, ‖cΓ c a b z‖ ≤ M₀) ∧
        (∀ c a b, ∀ z ∈ ball x₀ R₀,
          cΓ c a b (ofRealVec z) = (Γ ((eucToVec 3).symm z) c a b : ℂ)) :=
    ⟨fun c a b => Ffn (c, a, b),
      fun c a b => (hDfn (c, a, b)).mono (ball_subset_ball (hR₀_le c a b)),
      fun c a b z hz =>
        (hBfn (c, a, b) z (ball_subset_ball (hR₀_le c a b) hz)).trans (hM₀_ge c a b),
      fun c a b z hz => hRealfn (c, a, b) z (ball_subset_ball (hR₀_le c a b) hz)⟩
  set L₀ : ℝ := 4 * M₀ / R₀
  have hL₀ : 0 < L₀ := by dsimp only [L₀]; positivity
  have hcΓ_lip : ∀ c a b, ∀ z₁ ∈ ball (ofRealVec x₀) (R₀ / 2),
      ∀ z₂ ∈ ball (ofRealVec x₀) (R₀ / 2), ‖cΓ c a b z₁ - cΓ c a b z₂‖ ≤ L₀ * ‖z₁ - z₂‖ :=
    fun c a b => lipschitz_of_holomorphic_bounded hR₀ (hcΓ_diff c a b) (hcΓ_bd c a b)
  set r₁ : ℝ := R₀ / 4
  have hr₁ : 0 < r₁ := by dsimp only [r₁]; positivity
  obtain ⟨δ₀, hδ₀, h2δ_lt_r1, h36Mδ⟩ :
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ 2 * δ₀ < r₁ ∧ 36 * M₀ * δ₀ ≤ 1 := by
    refine ⟨min (r₁ / 4) (1 / (36 * M₀ + 1)), by positivity,
      by linarith [min_le_left (r₁ / 4) (1 / (36 * M₀ + 1))], ?_⟩
    calc 36 * M₀ * min (r₁ / 4) (1 / (36 * M₀ + 1)) ≤ 36 * M₀ * (1 / (36 * M₀ + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ 1 := by rw [← div_eq_mul_one_div, div_le_one (by positivity)]; linarith
  have hRHS_L : ∀ q, ‖splitL (d := 3) (cGeodRHS cΓ q)‖ = ‖splitR (d := 3) q‖ :=
    fun q => by simp [cGeodRHS]
  have hRHS_R_le : ∀ q, splitL (d := 3) q ∈ ball (ofRealVec x₀) (R₀ / 2) →
      ‖splitR (d := 3) q‖ ≤ 2 * δ₀ → ‖splitR (d := 3) (cGeodRHS cΓ q)‖ ≤ δ₀ := by
    intro q hqL hqR
    have hsq : ‖splitR (d := 3) (cGeodRHS cΓ q)‖ ≤ 36 * M₀ * δ₀ ^ 2 := by
      simp only [cGeodRHS, splitR_joinLR]
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro c; rw [norm_neg]
      calc ‖∑ a : Fin 3, ∑ b : Fin 3, cΓ c a b (splitL q) * splitR q a * splitR q b‖
          ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, (M₀ * (2 * δ₀) * (2 * δ₀)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
                rw [norm_mul, norm_mul]
                exact mul_le_mul
                  (mul_le_mul (hcΓ_bd c a b _ (ball_subset_ball (by linarith) hqL))
                    ((norm_le_pi_norm _ a).trans hqR) (norm_nonneg _) hM₀.le)
                  ((norm_le_pi_norm _ b).trans hqR) (norm_nonneg _) (by positivity)))
        _ = 36 * M₀ * δ₀ ^ 2 := by simp; ring
    exact hsq.trans (by nlinarith [h36Mδ, hδ₀])
  obtain ⟨K_lip, hK_pos, hRHS_lip⟩ : ∃ K_lip : ℝ, 0 < K_lip ∧
      ∀ q₁ q₂,
        splitL (d := 3) q₁ ∈ ball (ofRealVec x₀) (R₀ / 2) → ‖splitR (d := 3) q₁‖ ≤ 2 * δ₀ →
        splitL (d := 3) q₂ ∈ ball (ofRealVec x₀) (R₀ / 2) → ‖splitR (d := 3) q₂‖ ≤ 2 * δ₀ →
        ‖cGeodRHS cΓ q₁ - cGeodRHS cΓ q₂‖ ≤ K_lip * ‖q₁ - q₂‖ :=
    ⟨1 + 36 * L₀ * δ₀ ^ 2 + 36 * M₀ * δ₀, by positivity,
      fun _ _ h1 h2 h3 h4 => cGeodRHS_lip hR₀ hM₀ hL₀ hδ₀ hcΓ_bd hcΓ_lip h1 h2 h3 h4⟩
  let Ω : Set (Fin 6 → ℂ) :=
    {q | splitL (d := 3) q ∈ ball (ofRealVec x₀) r₁ ∧ ‖splitR (d := 3) q‖ < δ₀}
  have hcL_all : Continuous (splitL (d := 3)) :=
    continuous_pi fun a => continuous_apply (Fin.castAdd 3 a)
  have hcR_all : Continuous (splitR (d := 3)) :=
    continuous_pi fun a => continuous_apply (Fin.natAdd 3 a)
  have hΩ_open : IsOpen Ω :=
    (isOpen_ball.preimage hcL_all).inter (isOpen_lt hcR_all.norm continuous_const)
  have hRHS_cont : ContinuousOn (cGeodRHS cΓ)
      {q | splitL (d := 3) q ∈ ball (ofRealVec x₀) (R₀ / 2)} := fun q hq => by
    rw [continuousWithinAt_pi]
    refine fun i => Fin.addCases (m := 3) (n := 3) (fun a => ?_) (fun c => ?_) i
    · simp only [cGeodRHS, joinLR, Fin.addCases_left]
      exact ((continuous_apply a).comp hcR_all).continuousWithinAt
    · simp only [cGeodRHS, joinLR, Fin.addCases_right]
      refine ContinuousAt.continuousWithinAt (ContinuousAt.neg
        (tendsto_finsetSum Finset.univ fun a _ =>
          tendsto_finsetSum Finset.univ fun b _ => ?_))
      have h1 : ContinuousAt (fun r => cΓ c a b (splitL r)) q :=
        ((hcΓ_diff c a b).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hq))).comp hcL_all.continuousAt
      exact (h1.mul ((continuous_apply a).comp hcR_all).continuousAt).mul
        ((continuous_apply b).comp hcR_all).continuousAt
  have hRHS_diff : ∀ q : Fin 6 → ℂ, splitL (d := 3) q ∈ ball (ofRealVec x₀) (R₀ / 2) →
      DifferentiableAt ℂ (cGeodRHS cΓ) q := fun q hq => by
    have hdL : Differentiable ℂ (splitL (d := 3)) :=
      differentiable_pi.mpr fun a => differentiable_apply (Fin.castAdd 3 a)
    have hdR : Differentiable ℂ (splitR (d := 3)) :=
      differentiable_pi.mpr fun a => differentiable_apply (Fin.natAdd 3 a)
    rw [differentiableAt_pi]
    refine fun i => Fin.addCases (m := 3) (n := 3) (fun a => ?_) (fun c => ?_) i
    · simp only [cGeodRHS, joinLR, Fin.addCases_left]
      exact ((differentiable_apply a).comp hdR) q
    · simp only [cGeodRHS, joinLR, Fin.addCases_right]
      refine DifferentiableAt.neg (DifferentiableAt.fun_sum fun a _ =>
        DifferentiableAt.fun_sum fun b _ => ?_)
      have h1 : DifferentiableAt ℂ (fun r => cΓ c a b (splitL r)) q :=
        ((hcΓ_diff c a b).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hq))).comp q (hdL q)
      exact (h1.mul (((differentiable_apply a).comp hdR) q)).mul
        (((differentiable_apply b).comp hdR) q)
  have hpic_inv := geodPicard_inv hR₀ rfl hδ₀ h2δ_lt_r1 hcΓ_real
    hRHS_L hRHS_R_le hRHS_cont hRHS_diff rfl hΩ_open
  have hpic_diff := geodPicard_diff hδ₀ hK_pos hRHS_R_le hRHS_lip hRHS_cont
    (fun n => (hpic_inv n).1) (fun n => (hpic_inv n).2.1)
  let uDom : ℕ → ℝ := fun n => 2 * δ₀ * K_lip ^ n / (Nat.factorial n : ℝ)
  have huDom : Summable uDom :=
    ((Real.summable_pow_div_factorial K_lip).mul_left (2 * δ₀)).congr fun n => by
      dsimp only [uDom]; ring
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : ℝ → (Fin 6 → ℂ) → (Fin 6 → ℂ),
      ∀ τ q, Φ τ q = q + ∑' n : ℕ, (geodPicard cΓ (n + 1) τ q - geodPicard cΓ n τ q) :=
    ⟨fun τ q => q + ∑' n : ℕ, (geodPicard cΓ (n + 1) τ q - geodPicard cΓ n τ q), fun _ _ => rfl⟩
  have hΦ_unif : TendstoUniformlyOn
      (fun (n : ℕ) (p : ℝ × (Fin 6 → ℂ)) => geodPicard cΓ n p.1 p.2)
      (fun p => Φ p.1 p.2) atTop (Icc 0 1 ×ˢ Ω) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add uDom) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn p hp => ?_⟩
    have hstep_le : ∀ k, ‖geodPicard cΓ (k + 1) p.1 p.2 - geodPicard cΓ k p.1 p.2‖ ≤ uDom k :=
      fun k => (hpic_diff k p.1 hp.1 p.2 hp.2).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hK_pos.le hp.1.1)
          (mul_le_of_le_one_right hK_pos.le hp.1.2) k) (by positivity)) (Nat.cast_nonneg _))
    have hsm := Summable.of_norm_bounded huDom hstep_le
    have htel : p.2 + (∑ k ∈ Finset.range n,
        (geodPicard cΓ (k + 1) p.1 p.2 - geodPicard cΓ k p.1 p.2)) =
        geodPicard cΓ n p.1 p.2 := by
      rw [Finset.sum_range_sub (fun k => geodPicard cΓ k p.1 p.2) n]; simp [geodPicard]
    have hdiff_eq : Φ p.1 p.2 - geodPicard cΓ n p.1 p.2 =
        ∑' k : ℕ, (geodPicard cΓ (k + n + 1) p.1 p.2 - geodPicard cΓ (k + n) p.1 p.2) := by
      rw [hΦ_def, ← htel, ← hsm.sum_add_tsum_nat_add n]; abel
    rw [dist_eq_norm, hdiff_eq]
    have hu_sh := huDom.comp_injective (add_left_injective n)
    have hsn := hu_sh.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => hstep_le (k + n)
    refine ((norm_tsum_le_tsum_norm hsn).trans
      (hsn.tsum_le_tsum (fun k => hstep_le (k + n)) hu_sh)).trans_lt ?_
    have hnn : 0 ≤ ∑' k : ℕ, uDom (k + n) :=
      tsum_nonneg fun k => (norm_nonneg _).trans (hstep_le (k + n))
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hN n hn
  have hΦ_cont : ContinuousOn (fun p : ℝ × (Fin 6 → ℂ) => Φ p.1 p.2) (Icc 0 1 ×ˢ Ω) :=
    hΦ_unif.continuousOn (Eventually.of_forall fun n => (hpic_inv n).1).frequently
  have hΦ_box : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω,
      splitL (d := 3) (Φ τ q) ∈ ball (ofRealVec x₀) (R₀ / 2) ∧
      ‖splitR (d := 3) (Φ τ q)‖ ≤ 2 * δ₀ := fun τ hτ q hq => by
    have hpt := TendstoUniformlyOn.tendsto_at hΦ_unif (x := (τ, q)) ⟨hτ, hq⟩
    have hL_le : ‖splitL (d := 3) (Φ τ q) - ofRealVec x₀‖ ≤ r₁ + 2 * δ₀ := by
      refine le_of_tendsto (((hcL_all.sub continuous_const).norm).continuousAt.tendsto.comp hpt)
        (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hq1 : ‖splitL (d := 3) q - ofRealVec x₀‖ < r₁ := by
        simpa [mem_ball, dist_eq_norm] using hq.1
      have hi : IntervalIntegrable
          (fun σ => cGeodRHS cΓ (geodPicard cΓ m σ q)) volume 0 τ :=
        (((hRHS_cont.comp (hpic_inv m).1
          fun p hp => ((hpic_inv m).2.1 p.1 hp.1 p.2 hp.2).1).comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun σ hσ => ⟨hσ, hq⟩).mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ)).intervalIntegrable
      have hint_le : ‖splitL (d := 3)
          (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q))‖ ≤ 2 * δ₀ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro a
        have hev : (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q)) (Fin.castAdd 3 a) =
            ∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q) (Fin.castAdd 3 a) :=
          ((ContinuousLinearMap.proj (R := ℂ)
            (Fin.castAdd 3 a)).intervalIntegral_comp_comm hi).symm
        dsimp only [splitL]; rw [hev]
        have hbd1 : ∀ σ ∈ Set.uIoc 0 τ,
            ‖cGeodRHS cΓ (geodPicard cΓ m σ q) (Fin.castAdd 3 a)‖ ≤ 2 * δ₀ := fun σ hσ => by
          have hσI := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ (uIoc_subset_uIcc hσ)
          exact (norm_le_pi_norm (splitL (d := 3) (cGeodRHS cΓ (geodPicard cΓ m σ q))) a).trans
            ((hRHS_L _).trans_le ((hpic_inv m).2.1 σ hσI q hq).2)
        have hi1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd1
        rw [sub_zero, abs_of_nonneg hτ.1] at hi1
        exact hi1.trans (mul_le_of_le_one_right (by positivity) hτ.2)
      change ‖splitL (d := 3) (geodPicard cΓ (m + 1) τ q) - ofRealVec x₀‖ ≤ r₁ + 2 * δ₀
      rw [show splitL (d := 3) (geodPicard cΓ (m + 1) τ q) - ofRealVec x₀ =
        (splitL (d := 3) q - ofRealVec x₀) +
          splitL (d := 3) (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ m σ q)) by
        ext a; simp [geodPicard, splitL]; ring]
      exact (norm_add_le _ _).trans (by linarith)
    exact ⟨by rw [mem_ball, dist_eq_norm]; dsimp only [r₁] at hL_le h2δ_lt_r1; linarith,
      le_of_tendsto (hcR_all.norm.continuousAt.tendsto.comp hpt)
        (Eventually.of_forall fun n => ((hpic_inv n).2.1 τ hτ q hq).2)⟩
  have hΦ_int : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω,
      Φ τ q = q + ∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (Φ σ q) := fun τ hτ q hq => by
    have hpt1 := (TendstoUniformlyOn.tendsto_at hΦ_unif (x := (τ, q)) ⟨hτ, hq⟩).comp
      (tendsto_add_atTop_nat 1)
    have hunif_rhs : TendstoUniformlyOn
        (fun n σ => cGeodRHS cΓ (geodPicard cΓ n σ q))
        (fun σ => cGeodRHS cΓ (Φ σ q)) atTop (Set.uIcc 0 τ) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hΦ_unif (ε / K_lip)
        (div_pos hε hK_pos)] with n hn σ hσ
      have hσI := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ hσ
      obtain ⟨hL1, hR1⟩ := hΦ_box σ hσI q hq
      obtain ⟨hL2, hR2⟩ := (hpic_inv n).2.1 σ hσI q hq
      rw [dist_eq_norm]
      calc ‖cGeodRHS cΓ (Φ σ q) - cGeodRHS cΓ (geodPicard cΓ n σ q)‖
          ≤ K_lip * ‖Φ σ q - geodPicard cΓ n σ q‖ := hRHS_lip _ _ hL1 hR1 hL2 hR2
        _ < K_lip * (ε / K_lip) :=
            mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hn (σ, q) ⟨hσI, hq⟩) hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    have hcont_rhs : ∀ n, ContinuousOn
        (fun σ => cGeodRHS cΓ (geodPicard cΓ n σ q)) (Set.uIcc 0 τ) := fun n =>
      (((hRHS_cont.comp (hpic_inv n).1
        fun p hp => ((hpic_inv n).2.1 p.1 hp.1 p.2 hp.2).1).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun σ hσ => ⟨hσ, hq⟩).mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ))
    have hpt1' : Tendsto (fun n => geodPicard cΓ (n + 1) τ q) atTop (𝓝 (Φ τ q)) := hpt1
    have hint_0 : Tendsto (fun n => ∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (geodPicard cΓ n σ q))
        atTop (𝓝 (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (Φ σ q))) :=
      tendsto_intervalIntegral_of_tendstoUniformlyOn hunif_rhs (Eventually.of_forall hcont_rhs)
    have hint_t : Tendsto (fun n => geodPicard cΓ (n + 1) τ q) atTop
        (𝓝 (q + ∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (Φ σ q))) :=
      tendsto_const_nhds.add hint_0
    exact tendsto_nhds_unique hpt1' hint_t
  have hΦ_real : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q : Fin 6 → ℝ, ofRealVec q ∈ Ω →
      ∀ j : Fin 6, (Φ τ (ofRealVec q) j).im = 0 := fun τ hτ q hq j => by
    have hpt_r : Tendsto (fun n => geodPicard cΓ n τ (ofRealVec q)) atTop
        (𝓝 (Φ τ (ofRealVec q))) :=
      TendstoUniformlyOn.tendsto_at hΦ_unif (x := (τ, ofRealVec q)) ⟨hτ, hq⟩
    have him_c : Continuous (fun v : Fin 6 → ℂ => (v j).im) :=
      Complex.continuous_im.comp (continuous_apply j)
    have h1 : Tendsto (fun n => (geodPicard cΓ n τ (ofRealVec q) j).im) atTop
        (𝓝 (Φ τ (ofRealVec q) j).im) := him_c.continuousAt.tendsto.comp hpt_r
    have h2 : Tendsto (fun n => (geodPicard cΓ n τ (ofRealVec q) j).im) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ))).congr fun n =>
        ((hpic_inv n).2.2.2 τ hτ q hq j).symm
    exact tendsto_nhds_unique h1 h2
  have hΦ1_sep : ∀ q ∈ Ω, ∀ k j : Fin 6,
      DifferentiableAt ℂ (fun w : ℂ => Φ 1 (Function.update q k w) j) (q k) := by
    intro q hq k j
    have hupd_c : Continuous (fun w : ℂ => Function.update q k w) :=
      continuous_pi fun i => by
        by_cases hik : i = k
        · subst hik; simpa only [Function.update_self] using continuous_id'
        · simpa [Function.update_of_ne hik] using continuous_const
    obtain ⟨η, hη, hsubW⟩ := Metric.isOpen_iff.mp (hΩ_open.preimage hupd_c) (q k)
      (by simpa using hq)
    have hunif_w : TendstoUniformlyOn
        (fun n w => geodPicard cΓ n 1 (Function.update q k w) j)
        (fun w => Φ 1 (Function.update q k w) j) atTop (ball (q k) η) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hΦ_unif ε hε] with n hn w hw
      rw [dist_eq_norm]
      refine (norm_le_pi_norm (Φ 1 (Function.update q k w) -
        geodPicard cΓ n 1 (Function.update q k w)) j).trans_lt ?_
      simpa [dist_eq_norm] using hn (1, Function.update q k w) ⟨⟨zero_le_one, le_rfl⟩, hsubW hw⟩
    have hd_n : ∀ n, DifferentiableOn ℂ
        (fun w => geodPicard cΓ n 1 (Function.update q k w) j) (ball (q k) η) := fun n w hw => by
      have h1' : DifferentiableAt ℂ
          (fun u => geodPicard cΓ n 1 (Function.update q k u)) w := by
        simpa [Function.update_self, Function.update_idem] using
          (hpic_inv n).2.2.1 1 ⟨zero_le_one, le_rfl⟩ (Function.update q k w) (hsubW hw) k
      exact ((differentiable_apply j _).comp w h1').differentiableWithinAt
    exact (hunif_w.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall hd_n) isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hη))
  let pairCLM : (Euc 3 × Euc 3) →L[ℝ] (Fin 6 → ℝ) :=
    ContinuousLinearMap.pi fun i => Fin.addCases (m := 3) (n := 3)
      (fun a => ((ContinuousLinearMap.proj a).comp (eucToVec 3).toContinuousLinearMap).comp
        (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 3)))
      (fun a => ((ContinuousLinearMap.proj a).comp (eucToVec 3).toContinuousLinearMap).comp
        (ContinuousLinearMap.snd ℝ (Euc 3) (Euc 3))) i
  let locExp : Euc 3 × Euc 3 → Euc 3 := fun p =>
    (eucToVec 3).symm fun a => (Φ 1 (ofRealVec (pairCLM p)) (Fin.castAdd 3 a)).re
  have hpair_L : ∀ y v a, pairCLM (y, v) (Fin.castAdd 3 a) = y.ofLp a := fun y v a => by
    dsimp only [pairCLM]; rw [ContinuousLinearMap.pi_apply, Fin.addCases_left]; rfl
  have hpair_R : ∀ y v a, pairCLM (y, v) (Fin.natAdd 3 a) = v.ofLp a := fun y v a => by
    dsimp only [pairCLM]; rw [ContinuousLinearMap.pi_apply, Fin.addCases_right]; rfl
  have hpair_mem : ∀ y ∈ ball y₀ r₁, ∀ v ∈ ball (0 : Euc 3) δ₀,
      ofRealVec (pairCLM (y, v)) ∈ Ω := fun y hy v hv => by
    have hyn : ‖y - y₀‖ < r₁ := by simpa [mem_ball, dist_eq_norm] using hy
    have hvn : ‖v‖ < δ₀ := by simpa [mem_ball] using hv
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm,
        show splitL (d := 3) (ofRealVec (pairCLM (y, v))) - ofRealVec x₀ =
          ofRealVec (eucToVec 3 (y - y₀)) by
            ext a
            simp only [splitL, Pi.sub_apply, ofRealVec, hpair_L, x₀, eucToVec_apply,
              PiLp.sub_apply, Complex.ofReal_sub],
        norm_ofRealVec]
      exact (hvec_le _).trans_lt hyn
    · rw [show splitR (d := 3) (ofRealVec (pairCLM (y, v))) = ofRealVec (eucToVec 3 v) by
        ext a; simp only [splitR, ofRealVec, hpair_R, eucToVec_apply], norm_ofRealVec]
      exact (hvec_le v).trans_lt hvn
  have hball_sub_U : ∀ z : Fin 3 → ℝ, z ∈ ball x₀ (R₀ / 2) → (eucToVec 3).symm z ∈ U := by
    intro z hz
    apply hballU; rw [mem_ball, dist_eq_norm]
    have hzn : ‖z - x₀‖ < R₀ / 2 := by simpa [mem_ball, dist_eq_norm] using hz
    rw [show (eucToVec 3).symm z - y₀ = (eucToVec 3).symm (z - x₀) by simp [map_sub, x₀]]
    linarith [heuc_le (z - x₀), hR₀_rU]
  have hlocExp_zero : ∀ y ∈ ball y₀ r₁, locExp (y, 0) = y := fun y hy => by
    set q0 := pairCLM (y, 0)
    have hq0 : ofRealVec q0 ∈ Ω := hpair_mem y hy 0 (mem_ball_self hδ₀)
    have hsR0 : ∀ a : Fin 3, splitR (d := 3) (ofRealVec q0) a = 0 := fun a => by
      simp only [splitR, ofRealVec, q0, hpair_R, PiLp.zero_apply, Complex.ofReal_zero]
    have hc0 : cGeodRHS cΓ (ofRealVec q0) = 0 := by
      ext i; exact Fin.addCases (m := 3) (n := 3)
        (fun a => by simp only [cGeodRHS, joinLR, Fin.addCases_left, hsR0, Pi.zero_apply])
        (fun c => by
          simp only [cGeodRHS, joinLR, Fin.addCases_right, hsR0, mul_zero,
            Finset.sum_const_zero, neg_zero, Pi.zero_apply]) i
    have hfix : ∀ n τ, geodPicard cΓ n τ (ofRealVec q0) = ofRealVec q0 := fun n => by
      induction n with
      | zero => intro _; rfl
      | succ m ih => intro τ; simp [geodPicard, ih, hc0]
    have hΦ0 : Φ 1 (ofRealVec q0) = ofRealVec q0 :=
      tendsto_nhds_unique
        (TendstoUniformlyOn.tendsto_at hΦ_unif (x := (1, ofRealVec q0))
          ⟨⟨zero_le_one, le_rfl⟩, hq0⟩)
        ((tendsto_const_nhds (x := ofRealVec q0)).congr fun n => (hfix n 1).symm)
    ext a
    simp only [locExp, eucToVec_symm_ofLp, q0, hΦ0, ofRealVec, hpair_L, Complex.ofReal_re]
  refine ⟨r₁, δ₀, locExp, hr₁, hδ₀, ?_, ?_, ?_, hlocExp_zero, ?_⟩
  · intro y hy
    have hyn : ‖eucToVec 3 y - x₀‖ < R₀ / 2 := by
      have : ‖y - y₀‖ < r₁ := by simpa [mem_ball, dist_eq_norm] using hy
      rw [show eucToVec 3 y - x₀ = eucToVec 3 (y - y₀) by simp [x₀, map_sub]]
      exact (hvec_le _).trans_lt (this.trans (by dsimp only [r₁]; linarith))
    simpa using hball_sub_U (eucToVec 3 y) (by rwa [mem_ball, dist_eq_norm])
  · rintro ⟨y, v⟩ ⟨hy, hv⟩
    set q₀ := pairCLM (y, v)
    obtain ⟨ρq, hρq, hsubΩ⟩ := Metric.isOpen_iff.mp hΩ_open (ofRealVec q₀) (hpair_mem y hy v hv)
    have hpoly_sub : oPolydisk (ofRealVec q₀) ρq ⊆ Ω := by
      rw [oPolydisk_eq_ball _ hρq]; exact hsubΩ
    have hcoord_an : ∀ a : Fin 3,
        AnalyticAt ℝ (fun q : Fin 6 → ℝ => (Φ 1 (ofRealVec q) (Fin.castAdd 3 a)).re) q₀ := by
      intro a
      refine analyticAt_re_of_sep_holomorphic (M := ‖ofRealVec x₀‖ + R₀ / 2) hρq (by positivity)
        (((continuous_apply (Fin.castAdd 3 a)).comp_continuousOn hΦ_cont).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun q hq => ⟨⟨zero_le_one, le_rfl⟩, hpoly_sub hq⟩)
        (fun q hq => ?_)
        (fun q hq k => hΦ1_sep q (hpoly_sub hq) k (Fin.castAdd 3 a))
      have hbL : ‖splitL (d := 3) (Φ 1 q) - ofRealVec x₀‖ < R₀ / 2 := by
        simpa [mem_ball, dist_eq_norm] using (hΦ_box 1 ⟨zero_le_one, le_rfl⟩ q (hpoly_sub hq)).1
      have h3 := norm_add_le (splitL (d := 3) (Φ 1 q) - ofRealVec x₀) (ofRealVec x₀)
      simp only [sub_add_cancel] at h3
      exact (norm_le_pi_norm (splitL (d := 3) (Φ 1 q)) a).trans (by linarith)
    have hca : ∀ a : Fin 3, AnalyticAt ℝ
        (fun p : Euc 3 × Euc 3 =>
          (Φ 1 (ofRealVec (pairCLM p)) (Fin.castAdd 3 a)).re •
            (EuclideanSpace.single a (1 : ℝ) : Euc 3)) (y, v) :=
      fun a => ((hcoord_an a).comp (pairCLM.analyticAt (y, v))).smul analyticAt_const
    have hloc_sum : locExp = fun p =>
        (Φ 1 (ofRealVec (pairCLM p)) (Fin.castAdd 3 0)).re • EuclideanSpace.single 0 1 +
        (Φ 1 (ofRealVec (pairCLM p)) (Fin.castAdd 3 1)).re • EuclideanSpace.single 1 1 +
        (Φ 1 (ofRealVec (pairCLM p)) (Fin.castAdd 3 2)).re • EuclideanSpace.single 2 1 := by
      ext p a; fin_cases a <;> simp [locExp, eucToVec_symm_ofLp]
    rw [hloc_sum]; exact ((hca 0).add (hca 1)).add (hca 2)
  · intro y hy v hv
    set q := pairCLM (y, v)
    have hq : ofRealVec q ∈ Ω := hpair_mem y hy v hv
    let γ : ℝ → Euc 3 := fun τ =>
      (eucToVec 3).symm fun a => (Φ τ (ofRealVec q) (Fin.castAdd 3 a)).re
    let γ' : ℝ → Euc 3 := fun τ =>
      (eucToVec 3).symm fun a => (Φ τ (ofRealVec q) (Fin.natAdd 3 a)).re
    let γ'' : ℝ → Euc 3 := fun τ =>
      (eucToVec 3).symm fun c =>
        -∑ a : Fin 3, ∑ b : Fin 3, Γ (γ τ) c a b * (γ' τ).ofLp a * (γ' τ).ofLp b
    have hΦ_eq : ∀ τ ∈ Icc (0 : ℝ) 1, Φ τ (ofRealVec q) =
        joinLR (d := 3) (ofRealVec (eucToVec 3 (γ τ))) (ofRealVec (eucToVec 3 (γ' τ))) := by
      intro τ hτ; ext i; exact Fin.addCases (m := 3) (n := 3)
        (fun a => Complex.ext
          (by simp only [joinLR, Fin.addCases_left, ofRealVec, Complex.ofReal_re, γ,
                ContinuousLinearEquiv.apply_symm_apply])
          (by simp only [joinLR, Fin.addCases_left, ofRealVec, Complex.ofReal_im,
                hΦ_real τ hτ q hq (Fin.castAdd 3 a)]))
        (fun a => Complex.ext
          (by simp only [joinLR, Fin.addCases_right, ofRealVec, Complex.ofReal_re, γ',
                ContinuousLinearEquiv.apply_symm_apply])
          (by simp only [joinLR, Fin.addCases_right, ofRealVec, Complex.ofReal_im,
                hΦ_real τ hτ q hq (Fin.natAdd 3 a)])) i
    have hγ_ball : ∀ τ ∈ Icc (0 : ℝ) 1, eucToVec 3 (γ τ) ∈ ball x₀ (R₀ / 2) := fun τ hτ => by
      have hL := (hΦ_box τ hτ _ hq).1
      rw [hΦ_eq τ hτ, splitL_joinLR, mem_ball, dist_eq_norm, ← ofRealVec_sub,
        norm_ofRealVec] at hL
      rwa [mem_ball, dist_eq_norm]
    have hRHS_eq : ∀ τ ∈ Icc (0 : ℝ) 1, cGeodRHS cΓ (Φ τ (ofRealVec q)) =
        joinLR (d := 3) (ofRealVec (eucToVec 3 (γ' τ))) (ofRealVec (eucToVec 3 (γ'' τ))) := by
      intro τ hτ
      have hgb := hγ_ball τ hτ
      rw [hΦ_eq τ hτ]; ext i
      refine Fin.addCases (m := 3) (n := 3) (fun _ => by simp [cGeodRHS, joinLR]) (fun c => ?_) i
      have hcΓr : ∀ a b : Fin 3,
          cΓ c a b (ofRealVec (eucToVec 3 (γ τ))) = (Γ (γ τ) c a b : ℂ) := fun a b => by
        simpa using hcΓ_real c a b _ (ball_subset_ball (by linarith : R₀ / 2 ≤ R₀) hgb)
      simp only [cGeodRHS, joinLR, Fin.addCases_right, splitL_joinLR, splitR_joinLR, hcΓr,
        γ'', ContinuousLinearEquiv.apply_symm_apply, ofRealVec, eucToVec_apply]
      push_cast; rfl
    have hΦc_sl : ContinuousOn (fun τ => Φ τ (ofRealVec q)) (Icc 0 1) :=
      hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ => ⟨hτ, hq⟩
    have hγc : ContinuousOn γ (Icc 0 1) :=
      (eucToVec 3).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun a =>
        Complex.continuous_re.comp_continuousOn
          ((continuous_apply (Fin.castAdd 3 a)).comp_continuousOn hΦc_sl))
    have hγ'c : ContinuousOn γ' (Icc 0 1) :=
      (eucToVec 3).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun a =>
        Complex.continuous_re.comp_continuousOn
          ((continuous_apply (Fin.natAdd 3 a)).comp_continuousOn hΦc_sl))
    have hRHSc : ContinuousOn (fun τ => cGeodRHS cΓ (Φ τ (ofRealVec q))) (Icc 0 1) :=
      hRHS_cont.comp hΦc_sl fun τ hτ => (hΦ_box τ hτ _ hq).1
    have hγ''c : ContinuousOn γ'' (Icc 0 1) :=
      (eucToVec 3).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun c =>
        (Complex.continuous_re.comp_continuousOn
          ((continuous_apply (Fin.natAdd 3 c)).comp_continuousOn hRHSc)).congr
          fun τ hτ => by
            simp only [Function.comp_apply, hRHS_eq τ hτ, joinLR, Fin.addCases_right,
              ofRealVec, Complex.ofReal_re, γ'', ContinuousLinearEquiv.apply_symm_apply])
    have hγ_int : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ = y + ∫ σ in (0 : ℝ)..τ, γ' σ := fun τ hτ => by
      have hhi : IntervalIntegrable
          (fun σ => cGeodRHS cΓ (Φ σ (ofRealVec q))) volume 0 τ :=
        (hRHSc.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ)).intervalIntegrable
      have hi' : IntervalIntegrable γ' volume 0 τ :=
        (hγ'c.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ)).intervalIntegrable
      ext a
      have h1 := congrArg (fun z : Fin 6 → ℂ => (z (Fin.castAdd 3 a)).re) (hΦ_int τ hτ _ hq)
      let L1 : (Fin 6 → ℂ) →L[ℝ] ℝ :=
        Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd 3 a))
      have hev1 : ((∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (Φ σ (ofRealVec q))) (Fin.castAdd 3 a)).re =
          ∫ σ in (0 : ℝ)..τ, (γ' σ).ofLp a := by
        change L1 (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (Φ σ (ofRealVec q))) = _
        rw [← L1.intervalIntegral_comp_comm hhi]
        exact intervalIntegral.integral_congr fun σ hσ => by
          simp only [L1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            Complex.reCLM_apply, hRHS_eq σ (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ hσ),
            joinLR, Fin.addCases_left, ofRealVec, Complex.ofReal_re, eucToVec_apply]
      let L2 : Euc 3 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj a).comp (eucToVec 3).toContinuousLinearMap
      have hev2 : (∫ σ in (0 : ℝ)..τ, γ' σ).ofLp a =
          ∫ σ in (0 : ℝ)..τ, (γ' σ).ofLp a := (L2.intervalIntegral_comp_comm hi').symm
      simp only [Pi.add_apply, Complex.add_re, q, ofRealVec, hpair_L, Complex.ofReal_re,
        hev1] at h1
      change (Φ τ (ofRealVec q) (Fin.castAdd 3 a)).re =
        y.ofLp a + (∫ σ in (0 : ℝ)..τ, γ' σ).ofLp a
      rw [hev2]; exact h1
    have hγ'_int : ∀ τ ∈ Icc (0 : ℝ) 1, γ' τ = v + ∫ σ in (0 : ℝ)..τ, γ'' σ := fun τ hτ => by
      have hhi : IntervalIntegrable
          (fun σ => cGeodRHS cΓ (Φ σ (ofRealVec q))) volume 0 τ :=
        (hRHSc.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ)).intervalIntegrable
      have hi'' : IntervalIntegrable γ'' volume 0 τ :=
        (hγ''c.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ)).intervalIntegrable
      ext a
      have h1 := congrArg (fun z : Fin 6 → ℂ => (z (Fin.natAdd 3 a)).re) (hΦ_int τ hτ _ hq)
      let L1 : (Fin 6 → ℂ) →L[ℝ] ℝ :=
        Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd 3 a))
      have hev1 : ((∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (Φ σ (ofRealVec q))) (Fin.natAdd 3 a)).re =
          ∫ σ in (0 : ℝ)..τ, (γ'' σ).ofLp a := by
        change L1 (∫ σ in (0 : ℝ)..τ, cGeodRHS cΓ (Φ σ (ofRealVec q))) = _
        rw [← L1.intervalIntegral_comp_comm hhi]
        exact intervalIntegral.integral_congr fun σ hσ => by
          simp only [L1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            Complex.reCLM_apply, hRHS_eq σ (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ hσ),
            joinLR, Fin.addCases_right, ofRealVec, Complex.ofReal_re, eucToVec_apply]
      let L2 : Euc 3 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj a).comp (eucToVec 3).toContinuousLinearMap
      have hev2 : (∫ σ in (0 : ℝ)..τ, γ'' σ).ofLp a =
          ∫ σ in (0 : ℝ)..τ, (γ'' σ).ofLp a := (L2.intervalIntegral_comp_comm hi'').symm
      simp only [Pi.add_apply, Complex.add_re, q, ofRealVec, hpair_R, Complex.ofReal_re,
        hev1] at h1
      change (Φ τ (ofRealVec q) (Fin.natAdd 3 a)).re =
        v.ofLp a + (∫ σ in (0 : ℝ)..τ, γ'' σ).ofLp a
      rw [hev2]; exact h1
    refine ⟨γ, γ', γ'', ⟨fun τ hτ => hball_sub_U _ (hγ_ball τ hτ), hγc, hγ'c,
      fun _ hτ => hasDerivWithinAt_of_eq_add_integral hγ'c hγ_int hτ,
      fun _ hτ => hasDerivWithinAt_of_eq_add_integral hγ''c hγ'_int hτ,
      fun τ _ c => by simp [γ'', eucToVec_symm_ofLp]⟩,
      by simpa using hγ_int 0 ⟨le_rfl, zero_le_one⟩,
      by simpa using hγ'_int 0 ⟨le_rfl, zero_le_one⟩, rfl⟩
  · exact fun y hy v => hasDerivAt_of_quad_bound hδ₀ hM₀ (fun w hw =>
      local_exp_quad_bound hR₀ hM₀ hδ₀ h36Mδ hcΓ_bd hRHS_cont
        (fun m => (hpic_inv m).1) (fun m τ hτ q hq => ((hpic_inv m).2.1 τ hτ q hq).1)
        hΦ_unif hΦ_cont (fun τ hτ q hq => (hΦ_box τ hτ q hq).1) hΦ_int
        (hpair_mem y hy w (by rw [mem_ball, dist_zero_right]; linarith))
        (hpair_L y w) (hpair_R y w) hw) v

/-- Uniqueness of `C²` geodesic curves on `[0, 1]` with prescribed initial position and velocity. -/
private lemma geodesic_unique {Γ : Euc 3 → Fin 3 → Fin 3 → Fin 3 → ℝ} {U : Set (Euc 3)}
    (hU : IsOpen U) (hΓ : ∀ c a b, ContDiffOn ℝ 1 (fun y => Γ y c a b) U)
    {γ₁ γ₁' γ₁'' γ₂ γ₂' γ₂'' : ℝ → Euc 3}
    (h₁ : IsGeodesicCurve Γ U γ₁ γ₁' γ₁'') (h₂ : IsGeodesicCurve Γ U γ₂ γ₂' γ₂'')
    (h0 : γ₁ 0 = γ₂ 0) (h0' : γ₁' 0 = γ₂' 0) :
    ∀ τ ∈ Icc (0 : ℝ) 1, γ₁ τ = γ₂ τ := by
  obtain ⟨V₁, hV₁⟩ := (isCompact_Icc.image_of_continuousOn h₁.2.2.1).isBounded.subset_closedBall 0
  obtain ⟨V₂, hV₂⟩ := (isCompact_Icc.image_of_continuousOn h₂.2.2.1).isBounded.subset_closedBall 0
  set V : ℝ := max (max V₁ V₂) 1
  have hV : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hγ₁'_le : ∀ τ ∈ Icc (0 : ℝ) 1, ‖γ₁' τ‖ ≤ V := fun τ hτ =>
    (show ‖γ₁' τ‖ ≤ V₁ by simpa using hV₁ ⟨τ, hτ, rfl⟩).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hγ₂'_le : ∀ τ ∈ Icc (0 : ℝ) 1, ‖γ₂' τ‖ ≤ V := fun τ hτ =>
    (show ‖γ₂' τ‖ ≤ V₂ by simpa using hV₂ ⟨τ, hτ, rfl⟩).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  let err : ℝ → ℝ := fun τ => ‖γ₁ τ - γ₂ τ‖ + ‖γ₁' τ - γ₂' τ‖
  have herr_c : ContinuousOn err (Icc 0 1) :=
    ((h₁.2.1.sub h₂.2.1).norm).add ((h₁.2.2.1.sub h₂.2.2.1).norm)
  let S : Set (Icc (0 : ℝ) 1) := {t | err t.1 = 0}
  have hS_cl : IsClosed S := isClosed_eq (continuousOn_iff_continuous_domRestrict.mp herr_c)
    continuous_const
  have hS_op : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro ⟨τ₀, hτ₀⟩ h0_err
    have h0_val : ‖γ₁ τ₀ - γ₂ τ₀‖ + ‖γ₁' τ₀ - γ₂' τ₀‖ = 0 := h0_err
    have hγ0 : γ₁ τ₀ = γ₂ τ₀ := sub_eq_zero.mp (norm_eq_zero.mp
      (by linarith [norm_nonneg (γ₁ τ₀ - γ₂ τ₀), norm_nonneg (γ₁' τ₀ - γ₂' τ₀)]))
    have hγ'0 : γ₁' τ₀ = γ₂' τ₀ := sub_eq_zero.mp (norm_eq_zero.mp
      (by linarith [norm_nonneg (γ₁ τ₀ - γ₂ τ₀), norm_nonneg (γ₁' τ₀ - γ₂' τ₀)]))
    set y : Euc 3 := γ₁ τ₀
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hU y (h₁.1 τ₀ hτ₀)
    have hcb : closedBall y (r / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hr)).trans hbr
    have hbd_each : ∀ idx : Fin 3 × Fin 3 × Fin 3,
        ∃ C > (0 : ℝ), (∀ z ∈ closedBall y (r / 2), ‖Γ z idx.1 idx.2.1 idx.2.2‖ ≤ C) ∧
          ∀ z ∈ closedBall y (r / 2),
            ‖fderiv ℝ (fun w => Γ w idx.1 idx.2.1 idx.2.2) z‖ ≤ C := fun idx => by
      have hcd := hΓ idx.1 idx.2.1 idx.2.2
      have hK := isCompact_closedBall y (r / 2)
      obtain ⟨C₁, hC₁⟩ :=
        (hK.image_of_continuousOn (hcd.continuousOn.mono hcb)).isBounded.subset_closedBall 0
      have hc2 : ContinuousOn (fun w => fderiv ℝ (fun z => Γ z idx.1 idx.2.1 idx.2.2) w)
          (closedBall y (r / 2)) := fun w hw =>
        ((hcd.contDiffAt (hU.mem_nhds (hcb hw))).continuousAt_fderiv one_ne_zero).continuousWithinAt
      obtain ⟨C₂, hC₂⟩ := (hK.image_of_continuousOn hc2).isBounded.subset_closedBall 0
      exact ⟨max (max C₁ C₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
        fun z hz => (show ‖_‖ ≤ C₁ by simpa using hC₁ ⟨z, hz, rfl⟩).trans
          ((le_max_left _ _).trans (le_max_left _ _)),
        fun z hz => (show ‖_‖ ≤ C₂ by simpa using hC₂ ⟨z, hz, rfl⟩).trans
          ((le_max_right _ _).trans (le_max_left _ _))⟩
    choose Cfn hCfn hCval hCder using hbd_each
    set C₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty Cfn
    have hC₀ : 0 < C₀ := lt_of_lt_of_le (hCfn (0, 0, 0))
      (Finset.le_sup' Cfn (Finset.mem_univ (0, 0, 0)))
    have hΓ_lip : ∀ c a b, ∀ z₁ ∈ closedBall y (r / 2), ∀ z₂ ∈ closedBall y (r / 2),
        |Γ z₁ c a b - Γ z₂ c a b| ≤ C₀ * ‖z₁ - z₂‖ := fun c a b z₁ hz₁ z₂ hz₂ => by
      simpa [Real.norm_eq_abs] using
        (convex_closedBall y (r / 2)).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz => ((hΓ c a b).contDiffAt (hU.mem_nhds (hcb hz))).differentiableAt one_ne_zero)
          (fun z hz => (hCder (c, a, b) z hz).trans
            (Finset.le_sup' Cfn (Finset.mem_univ (c, a, b)))) hz₂ hz₁
    obtain ⟨δ₁, hδ₁, hcl₁⟩ :=
      Metric.continuousWithinAt_iff.mp (h₁.2.1 τ₀ hτ₀) (r / 2) (half_pos hr)
    obtain ⟨δ₂, hδ₂, hcl₂⟩ :=
      Metric.continuousWithinAt_iff.mp (h₂.2.1 τ₀ hτ₀) (r / 2) (half_pos hr)
    set L : ℝ := 1 + 18 * C₀ * V ^ 2 + 36 * C₀ * V
    have hL : 0 < L := by dsimp only [L]; positivity
    have h1L : 1 ≤ L := by
      dsimp only [L]
      linarith [show 0 ≤ 18 * C₀ * V ^ 2 by positivity, show 0 ≤ 36 * C₀ * V by positivity]
    set δ : ℝ := min (min δ₁ δ₂) (1 / (2 * L))
    refine ⟨δ, lt_min (lt_min hδ₁ hδ₂) (by positivity), ?_⟩
    rintro ⟨τ, hτ⟩ hτd
    set η' : ℝ := |τ - τ₀|
    have hη'δ : η' < δ := by simpa [Subtype.dist_eq, Real.dist_eq, η'] using hτd
    let J : Set ℝ := Icc (max 0 (τ₀ - η')) (min 1 (τ₀ + η'))
    have hJI : J ⊆ Icc 0 1 := fun s hs =>
      ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
    have hτ₀J : τ₀ ∈ J := ⟨max_le hτ₀.1 (by linarith [abs_nonneg (τ - τ₀)]),
      le_min hτ₀.2 (by linarith [abs_nonneg (τ - τ₀)])⟩
    have hτJ : τ ∈ J := ⟨max_le hτ.1 (by linarith [neg_abs_le (τ - τ₀)]),
      le_min hτ.2 (by linarith [le_abs_self (τ - τ₀)])⟩
    obtain ⟨sm, hsm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨τ₀, hτ₀J⟩ (herr_c.mono hJI)
    have hacc : ∀ s ∈ J, ‖γ₁'' s - γ₂'' s‖ ≤ (L - 1) * err sm := fun s hs => by
      have hsd : dist s τ₀ < min δ₁ δ₂ := by
        have h1 : |s - τ₀| ≤ η' := abs_le.mpr
          ⟨by linarith [(le_max_right 0 (τ₀ - η')).trans hs.1],
            by linarith [hs.2.trans (min_le_right 1 (τ₀ + η'))]⟩
        rw [Real.dist_eq]; exact lt_of_le_of_lt h1 (hη'δ.trans_le (min_le_left _ _))
      have hb1 : γ₁ s ∈ closedBall y (r / 2) :=
        ball_subset_closedBall (hcl₁ (hJI hs) (hsd.trans_le (min_le_left _ _)))
      have hb2 : γ₂ s ∈ closedBall y (r / 2) :=
        hγ0.symm ▸ ball_subset_closedBall (hcl₂ (hJI hs) (hsd.trans_le (min_le_right _ _)))
      have hpr : ∀ (w : Euc 3) (i : Fin 3), |w.ofLp i| ≤ ‖w‖ := fun w i => by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
      set B : ℝ := 9 * C₀ * V ^ 2 * ‖γ₁ s - γ₂ s‖ + 18 * C₀ * V * ‖γ₁' s - γ₂' s‖
      have hcomp_c : ∀ c : Fin 3, |(γ₁'' s - γ₂'' s).ofLp c| ≤ B := fun c => by
        have heq1 := h₁.2.2.2.2.2 s (hJI hs) c
        have heq2 := h₂.2.2.2.2.2 s (hJI hs) c
        have hsub : (γ₁'' s - γ₂'' s).ofLp c =
            -(∑ a : Fin 3, ∑ b : Fin 3,
              ((Γ (γ₁ s) c a b - Γ (γ₂ s) c a b) * (γ₁' s).ofLp a * (γ₁' s).ofLp b +
                Γ (γ₂ s) c a b * ((γ₁' s).ofLp a - (γ₂' s).ofLp a) * (γ₁' s).ofLp b +
                Γ (γ₂ s) c a b * (γ₂' s).ofLp a * ((γ₁' s).ofLp b - (γ₂' s).ofLp b))) := by
          change (γ₁'' s).ofLp c - (γ₂'' s).ofLp c = _
          have hg1 : (γ₁'' s).ofLp c =
              -∑ a, ∑ b, Γ (γ₁ s) c a b * (γ₁' s).ofLp a * (γ₁' s).ofLp b := by linarith
          have hg2 : (γ₂'' s).ofLp c =
              -∑ a, ∑ b, Γ (γ₂ s) c a b * (γ₂' s).ofLp a * (γ₂' s).ofLp b := by linarith
          rw [hg1, hg2, neg_sub_neg, ← neg_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hsub, abs_neg]
        have hv1 := hγ₁'_le s (hJI hs); have hv2 := hγ₂'_le s (hJI hs)
        have ht : ∀ a b : Fin 3,
            |(Γ (γ₁ s) c a b - Γ (γ₂ s) c a b) * (γ₁' s).ofLp a * (γ₁' s).ofLp b +
              Γ (γ₂ s) c a b * ((γ₁' s).ofLp a - (γ₂' s).ofLp a) * (γ₁' s).ofLp b +
              Γ (γ₂ s) c a b * (γ₂' s).ofLp a * ((γ₁' s).ofLp b - (γ₂' s).ofLp b)| ≤
              C₀ * V ^ 2 * ‖γ₁ s - γ₂ s‖ + 2 * C₀ * V * ‖γ₁' s - γ₂' s‖ := fun a b => by
          refine ((abs_add_three _ _ _)).trans ?_
          have hΓ2 : |Γ (γ₂ s) c a b| ≤ C₀ := by
            simpa [Real.norm_eq_abs] using (hCval (c, a, b) _ hb2).trans
              (Finset.le_sup' Cfn (Finset.mem_univ (c, a, b)))
          have hs1 := mul_le_mul (mul_le_mul (hΓ_lip c a b _ hb1 _ hb2)
            ((hpr _ a).trans hv1) (abs_nonneg _) (by positivity))
            ((hpr _ b).trans hv1) (abs_nonneg _) (by positivity)
          have hs2 := mul_le_mul (mul_le_mul hΓ2 (hpr (γ₁' s - γ₂' s) a) (abs_nonneg _) hC₀.le)
            ((hpr _ b).trans hv1) (abs_nonneg _) (by positivity)
          have hs3 := mul_le_mul (mul_le_mul hΓ2 ((hpr _ a).trans hv2) (abs_nonneg _) hC₀.le)
            (hpr (γ₁' s - γ₂' s) b) (abs_nonneg _) (by positivity)
          simp only [abs_mul]
          have hs1' : |Γ (γ₁ s) c a b - Γ (γ₂ s) c a b| * |(γ₁' s).ofLp a| * |(γ₁' s).ofLp b| ≤
              C₀ * V ^ 2 * ‖γ₁ s - γ₂ s‖ := hs1.trans_eq (by ring)
          have hs2' : |Γ (γ₂ s) c a b| * |(γ₁' s - γ₂' s).ofLp a| * |(γ₁' s).ofLp b| ≤
              C₀ * V * ‖γ₁' s - γ₂' s‖ := hs2.trans_eq (by ring)
          have hs3' : |Γ (γ₂ s) c a b| * |(γ₂' s).ofLp a| * |(γ₁' s - γ₂' s).ofLp b| ≤
              C₀ * V * ‖γ₁' s - γ₂' s‖ := hs3
          simp only [PiLp.sub_apply] at hs2' hs3'
          linarith
        calc |∑ a : Fin 3, ∑ b : Fin 3, _|
            ≤ ∑ _a : Fin 3, ∑ _b : Fin 3,
                (C₀ * V ^ 2 * ‖γ₁ s - γ₂ s‖ + 2 * C₀ * V * ‖γ₁' s - γ₂' s‖) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ht a b))
          _ = B := by dsimp only [B]; simp; ring
      have h12 : ‖γ₁'' s - γ₂'' s‖ ≤ 2 * B := by
        rw [EuclideanSpace.norm_eq]
        have hsq : (∑ c : Fin 3, ‖(γ₁'' s - γ₂'' s).ofLp c‖ ^ 2) ≤ (2 * B) ^ 2 := by
          have hc0 := pow_le_pow_left₀ (abs_nonneg _) (hcomp_c 0) 2
          have hc1 := pow_le_pow_left₀ (abs_nonneg _) (hcomp_c 1) 2
          have hc2 := pow_le_pow_left₀ (abs_nonneg _) (hcomp_c 2) 2
          simp only [Fin.sum_univ_three, Real.norm_eq_abs]; nlinarith [sq_nonneg B]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by dsimp only [B]; positivity))
      have h18 : 18 * C₀ * V ^ 2 * ‖γ₁ s - γ₂ s‖ ≤ 18 * C₀ * V ^ 2 * err s :=
        mul_le_mul_of_nonneg_left (by dsimp only [err]; linarith [norm_nonneg (γ₁' s - γ₂' s)])
          (by positivity)
      have h36 : 36 * C₀ * V * ‖γ₁' s - γ₂' s‖ ≤ 36 * C₀ * V * err s :=
        mul_le_mul_of_nonneg_left (by dsimp only [err]; linarith [norm_nonneg (γ₁ s - γ₂ s)])
          (by positivity)
      have hLm := mul_le_mul_of_nonneg_left (hmax hs) (sub_nonneg.mpr h1L)
      dsimp only [B, L] at h12 hLm ⊢; linarith
    have hmvt : ∀ {f1 f2 : ℝ → Euc 3} {B : ℝ}, 0 ≤ B →
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f1 (f2 s) (Icc 0 1) s) →
        (∀ s ∈ J, ‖f2 s‖ ≤ B) → f1 τ₀ = 0 → ‖f1 sm‖ ≤ B * η' := by
      intro f1 f2 B hB hd hbd hf0
      have hdl : |sm - τ₀| ≤ η' := abs_le.mpr
        ⟨by linarith [(le_max_right 0 (τ₀ - η')).trans hsm.1],
          by linarith [hsm.2.trans (min_le_right 1 (τ₀ + η'))]⟩
      rcases le_total τ₀ sm with hle | hle
      · have hsub : Icc τ₀ sm ⊆ J := fun s hs => ⟨hτ₀J.1.trans hs.1, hs.2.trans hsm.2⟩
        have := norm_image_sub_le_of_norm_deriv_le_segment'
          (fun s hs => (hd s (hJI (hsub hs))).mono (hsub.trans hJI))
          (fun s hs => hbd s (hsub ⟨hs.1, hs.2.le⟩)) sm (right_mem_Icc.mpr hle)
        rw [hf0, sub_zero] at this; rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdl
        exact this.trans (mul_le_mul_of_nonneg_left hdl hB)
      · have hsub : Icc sm τ₀ ⊆ J := fun s hs => ⟨hsm.1.trans hs.1, hs.2.trans hτ₀J.2⟩
        have := norm_image_sub_le_of_norm_deriv_le_segment'
          (fun s hs => (hd s (hJI (hsub hs))).mono (hsub.trans hJI))
          (fun s hs => hbd s (hsub ⟨hs.1, hs.2.le⟩)) τ₀ (right_mem_Icc.mpr hle)
        rw [hf0, zero_sub, norm_neg] at this
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hdl
        exact this.trans (mul_le_mul_of_nonneg_left hdl hB)
    have hsm_nn : 0 ≤ err sm := by dsimp only [err]; positivity
    have hb1 := hmvt (f1 := fun s => γ₁ s - γ₂ s) (f2 := fun s => γ₁' s - γ₂' s) hsm_nn
      (fun s hs => (h₁.2.2.2.1 s hs).sub (h₂.2.2.2.1 s hs))
      (fun s hs => (le_add_of_nonneg_left (norm_nonneg _)).trans (hmax hs)) (sub_eq_zero.mpr hγ0)
    have hb2 := hmvt (f1 := fun s => γ₁' s - γ₂' s) (f2 := fun s => γ₁'' s - γ₂'' s)
      (mul_nonneg (sub_nonneg.mpr h1L) hsm_nn)
      (fun s hs => (h₁.2.2.2.2.1 s hs).sub (h₂.2.2.2.2.1 s hs)) hacc (sub_eq_zero.mpr hγ'0)
    have hLδ : L * δ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le).trans_eq
        (by field_simp [hL.ne'])
    have hsum : err sm ≤ (1 / 2 : ℝ) * err sm :=
      calc err sm ≤ (L * η') * err sm := by dsimp only [err]; linarith
        _ ≤ (L * δ) * err sm :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη'δ.le hL.le) hsm_nn
        _ ≤ (1 / 2) * err sm := mul_le_mul_of_nonneg_right hLδ hsm_nn
    have hle0 : err τ ≤ 0 := (hmax hτJ).trans (by linarith)
    exact le_antisymm hle0 (by dsimp only [err]; positivity)
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h0S : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Icc (0 : ℝ) 1) ∈ S := by
    simp [S, err, h0, h0']
  have huniv : S = univ := IsClopen.eq_univ ⟨hS_cl, hS_op⟩ ⟨_, h0S⟩
  intro τ hτ
  have hmem : err τ = 0 := by
    have : (⟨τ, hτ⟩ : Icc (0 : ℝ) 1) ∈ S := huniv ▸ mem_univ _
    exact this
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (by dsimp only [err] at hmem
        linarith [norm_nonneg (γ₁ τ - γ₂ τ), norm_nonneg (γ₁' τ - γ₂' τ)]))

/-! ## Section 3: Metric matrices, Christoffel symbols, and Euler–Lagrange covariance -/

private lemma extChart_model_euc {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc n) X]
    (e : OpenPartialHomeomorph X (Euc n)) :
    (e.extend (𝓡 n) : X → Euc n) = e := rfl

private lemma mfderiv_chart_comp_symm {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ω X]
    {e₁ e₂ : OpenPartialHomeomorph X (Euc n)}
    (he₁ : e₁ ∈ atlas (Euc n) X) (he₂ : e₂ ∈ atlas (Euc n) X)
    {x : Euc n} (hx₁ : x ∈ e₁.target) (hx₂ : e₁.symm x ∈ e₂.source) (v : Euc n) :
    mfderiv (𝓡 n) 𝓘(ℝ, Euc n) e₂ (e₁.symm x) (mfderiv 𝓘(ℝ, Euc n) (𝓡 n) e₁.symm x v) =
      fderiv ℝ (e₂ ∘ e₁.symm) x v := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, Euc n) (𝓡 n) e₁.symm x :=
    (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he₁) hx₁).mdifferentiableAt
      omega_ne_zero
  have hd2 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Euc n) e₂ (e₁.symm x) :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he₂) hx₂).mdifferentiableAt
      omega_ne_zero
  have hcomp := mfderiv_comp x hd2 hd1
  rw [mfderiv_eq_fderiv] at hcomp
  exact (DFunLike.congr_fun hcomp v).symm

private lemma mfderiv_symm_comp_chart {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ω X]
    {e : OpenPartialHomeomorph X (Euc n)} (he : e ∈ atlas (Euc n) X)
    {p : X} (hp : p ∈ e.source) (v : TangentSpace (𝓡 n) p) :
    mfderiv 𝓘(ℝ, Euc n) (𝓡 n) e.symm (e p) (mfderiv (𝓡 n) 𝓘(ℝ, Euc n) e p v) = v := by
  have hd1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Euc n) e p :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hp).mdifferentiableAt
      omega_ne_zero
  have hd2 : MDifferentiableAt 𝓘(ℝ, Euc n) (𝓡 n) e.symm (e p) :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
      (e.map_source hp)).mdifferentiableAt omega_ne_zero
  have hcomp := (mfderiv_comp p hd2 hd1).symm
  have hev : (e.symm ∘ e) =ᶠ[𝓝 p] id := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq using e.left_inv hq
  have hid : mfderiv (𝓡 n) (𝓡 n) (e.symm ∘ e) p = mfderiv (𝓡 n) (𝓡 n) id p :=
    hev.mfderiv_eq
  rw [hid, mfderiv_id] at hcomp
  exact DFunLike.congr_fun hcomp v

private lemma mfderiv_chart_comp_self {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ω X]
    {e : OpenPartialHomeomorph X (Euc n)} (he : e ∈ atlas (Euc n) X)
    {y : Euc n} (hy : y ∈ e.target) (v : Euc n) :
    mfderiv (𝓡 n) 𝓘(ℝ, Euc n) e (e.symm y) (mfderiv 𝓘(ℝ, Euc n) (𝓡 n) e.symm y v) = v := by
  rw [mfderiv_chart_comp_symm he he hy (e.map_target hy)]
  have hev : (e ∘ e.symm) =ᶠ[𝓝 y] fun z => z := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz using e.right_inv hz
  rw [hev.fderiv_eq, fderiv_fun_id]; rfl

private lemma analyticOn_chart_transition {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ω X]
    {e₁ e₂ : OpenPartialHomeomorph X (Euc n)}
    (he₁ : e₁ ∈ atlas (Euc n) X) (he₂ : e₂ ∈ atlas (Euc n) X)
    {y : Euc n} (hy₁ : y ∈ e₁.target) (hy₂ : e₁.symm y ∈ e₂.source) :
    AnalyticAt ℝ (e₂ ∘ e₁.symm) y := by
  have hc1 : ContMDiffAt 𝓘(ℝ, Euc n) (𝓡 n) ω e₁.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he₁) hy₁
  have hc2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc n) ω e₂ (e₁.symm y) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he₂) hy₂
  exact (hc2.comp y hc1).contDiffAt.analyticAt

private lemma euc_expand {n : ℕ} (v : Euc n) :
    v = ∑ a : Fin n, v.ofLp a • EuclideanSpace.single a (1 : ℝ) := by
  ext a; simp [Pi.single_apply]

private lemma inner_sum_sum
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M) (p : M)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (c₁ : ι₁ → ℝ) (v₁ : ι₁ → TangentSpace (𝓡 3) p)
    (c₂ : ι₂ → ℝ) (v₂ : ι₂ → TangentSpace (𝓡 3) p) :
    g.inner p (∑ a, c₁ a • v₁ a) (∑ b, c₂ b • v₂ b) =
      ∑ a, ∑ b, g.inner p (v₁ a) (v₂ b) * c₁ a * c₂ b := by
  let B : Euc 3 →L[ℝ] Euc 3 →L[ℝ] ℝ := g.inner p
  let w₁ : ι₁ → Euc 3 := v₁
  let w₂ : ι₂ → Euc 3 := v₂
  change B (∑ a, c₁ a • w₁ a) (∑ b, c₂ b • w₂ b) = ∑ a, ∑ b, B (w₁ a) (w₂ b) * c₁ a * c₂ b
  rw [map_sum B, sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul B, smul_apply, smul_eq_mul, map_sum (B (w₁ a)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul (B (w₁ a)), smul_eq_mul]; ring

private lemma inner_eq_metricMatrix
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {κ : OpenPartialHomeomorph M (Euc 3)} (_hκ : κ ∈ atlas (Euc 3) M)
    {y : Euc 3} (_hy : y ∈ κ.target) (u v : Euc 3) :
    g.inner (κ.symm y) (mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm y u)
        (mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm y v) =
      ∑ a : Fin 3, ∑ b : Fin 3, metricMatrix g κ y a b * u.ofLp a * v.ofLp b := by
  let L : Euc 3 →L[ℝ] Euc 3 := mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm y
  have hu : mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm y u =
      ∑ a : Fin 3, u.ofLp a • mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm y (EuclideanSpace.single a 1) := by
    change L u = ∑ a : Fin 3, u.ofLp a • L (EuclideanSpace.single a 1)
    conv_lhs => rw [euc_expand u]
    simp only [map_sum, map_smul]
  have hv : mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm y v =
      ∑ b : Fin 3, v.ofLp b • mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm y (EuclideanSpace.single b 1) := by
    change L v = ∑ b : Fin 3, v.ofLp b • L (EuclideanSpace.single b 1)
    conv_lhs => rw [euc_expand v]
    simp only [map_sum, map_smul]
  rw [hu, hv, inner_sum_sum]; rfl

private lemma metricMatrix_symm
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M) (κ : OpenPartialHomeomorph M (Euc 3))
    (y : Euc 3) (a b : Fin 3) :
    metricMatrix g κ y a b = metricMatrix g κ y b a :=
  g.symm _ _ _

private lemma metricMatrix_pos_def
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {κ : OpenPartialHomeomorph M (Euc 3)} (hκ : κ ∈ atlas (Euc 3) M)
    {y : Euc 3} (hy : y ∈ κ.target) {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < ∑ a : Fin 3, ∑ b : Fin 3, metricMatrix g κ y a b * v a * v b := by
  let u : Euc 3 := (eucToVec 3).symm v
  have hu : u ≠ 0 := fun h => hv (by simpa [u] using congrArg (eucToVec 3) h)
  have hdu : mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm y u ≠ 0 := fun h => by
    have := mfderiv_chart_comp_self hκ hy u
    rw [h, map_zero] at this; exact hu this.symm
  have hpos := g.pos (κ.symm y) _ hdu
  rwa [inner_eq_metricMatrix g hκ hy u u] at hpos

private lemma metricMatrix_isUnit_det
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {κ : OpenPartialHomeomorph M (Euc 3)} (hκ : κ ∈ atlas (Euc 3) M)
    {y : Euc 3} (hy : y ∈ κ.target) :
    IsUnit (metricMatrix g κ y).det := by
  rw [isUnit_iff_ne_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv, hmv⟩
  have hpos := metricMatrix_pos_def g hκ hy hv
  have hzero : (∑ a : Fin 3, ∑ b : Fin 3, metricMatrix g κ y a b * v a * v b) = 0 := by
    have : ∀ a : Fin 3, (∑ b : Fin 3, metricMatrix g κ y a b * v b) = 0 :=
      fun a => congrFun hmv a
    calc (∑ a, ∑ b, metricMatrix g κ y a b * v a * v b)
        = ∑ a, v a * (∑ b, metricMatrix g κ y a b * v b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by simp [this]
  linarith

private lemma metricMatrix_change
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {κ₁ κ₂ : OpenPartialHomeomorph M (Euc 3)}
    (hκ₁ : κ₁ ∈ atlas (Euc 3) M) (hκ₂ : κ₂ ∈ atlas (Euc 3) M)
    {y : Euc 3} (hy₁ : y ∈ κ₁.target) (hy₂ : κ₁.symm y ∈ κ₂.source) (a b : Fin 3) :
    metricMatrix g κ₁ y a b =
      ∑ p : Fin 3, ∑ q : Fin 3,
        metricMatrix g κ₂ (κ₂ (κ₁.symm y)) p q *
          (fderiv ℝ (κ₂ ∘ κ₁.symm) y (EuclideanSpace.single a 1)).ofLp p *
          (fderiv ℝ (κ₂ ∘ κ₁.symm) y (EuclideanSpace.single b 1)).ofLp q := by
  have h1 := mfderiv_chart_comp_symm hκ₁ hκ₂ hy₁ hy₂ (EuclideanSpace.single a 1)
  have h2 := mfderiv_chart_comp_symm hκ₁ hκ₂ hy₁ hy₂ (EuclideanSpace.single b 1)
  have hu := mfderiv_symm_comp_chart hκ₂ hy₂
    (mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ₁.symm y (EuclideanSpace.single a 1))
  have hv := mfderiv_symm_comp_chart hκ₂ hy₂
    (mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ₁.symm y (EuclideanSpace.single b 1))
  rw [h1] at hu; rw [h2] at hv
  have heq := inner_eq_metricMatrix g hκ₂ (κ₂.map_source hy₂)
    (fderiv ℝ (κ₂ ∘ κ₁.symm) y (EuclideanSpace.single a 1))
    (fderiv ℝ (κ₂ ∘ κ₁.symm) y (EuclideanSpace.single b 1))
  rw [hu, hv, κ₂.left_inv hy₂] at heq
  exact heq

private lemma contMDiffAt_inner_metric
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {base : E → M} {u v : ∀ x : E, TangentSpace (𝓡 3) (base x)} {x₀ : E}
    (hu : ContMDiffAt 𝓘(ℝ, E) ((𝓡 3).prod 𝓘(ℝ, Euc 3)) ω
      (fun x => Bundle.TotalSpace.mk' (Euc 3) (base x) (u x)) x₀)
    (hv : ContMDiffAt 𝓘(ℝ, E) ((𝓡 3).prod 𝓘(ℝ, Euc 3)) ω
      (fun x => Bundle.TotalSpace.mk' (Euc 3) (base x) (v x)) x₀) :
    AnalyticAt ℝ (fun x => g.inner (base x) (u x) (v x)) x₀ := by
  have hb : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ω base x₀ := (Bundle.contMDiffAt_totalSpace.mp hu).1
  have htot : ContMDiffAt 𝓘(ℝ, E) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ω
      (fun x => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (base x)
        (g.inner (base x) (u x) (v x))) x₀ :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := Euc 3) (F₂ := Euc 3)
      (g.contMDiff.contMDiffAt.comp x₀ hb) hu hv
  exact (Bundle.contMDiffAt_totalSpace.mp htot).2.contDiffAt.analyticAt

private lemma contMDiffAt_mfderiv_vec
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → M} {x₀ : E} (hΦ : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ω Φ x₀) (w : E) :
    ContMDiffAt 𝓘(ℝ, E) ((𝓡 3).prod 𝓘(ℝ, Euc 3)) ω
      (fun x => Bundle.TotalSpace.mk' (Euc 3) (Φ x) (mfderiv 𝓘(ℝ, E) (𝓡 3) Φ x w)) x₀ := by
  obtain ⟨U, hUo, hx₀U, hΦU⟩ : ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧
      ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ω Φ U := by
    obtain ⟨V, hV, hΦV⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hΦ
    obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨ball x₀ r, isOpen_ball, mem_ball_self hr, hΦV.mono hbr⟩
  have htm := hΦU.contMDiffOn_tangentMapWithin (m := ω) (by simp) hUo.uniqueMDiffOn
  have hsec' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ω
      (fun x : E => (Bundle.TotalSpace.mk' E x w : TangentBundle 𝓘(ℝ, E) E)) x₀ := by
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ω (fun _ : E => w) x₀ := contMDiffAt_const
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)
  have hmem : (Bundle.TotalSpace.mk' E x₀ w : TangentBundle 𝓘(ℝ, E) E) ∈
      (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, E) E → E) ⁻¹' U := hx₀U
  have hopen_pre : IsOpen ((Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, E) E → E) ⁻¹' U) :=
    hUo.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))
  have hcomp : ContMDiffAt 𝓘(ℝ, E) ((𝓡 3).prod 𝓘(ℝ, Euc 3)) ω _ x₀ :=
    (htm.contMDiffAt (hopen_pre.mem_nhds hmem)).comp x₀ hsec'
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hUo.mem_nhds hx₀U] with x hx
  dsimp only [tangentMapWithin, Function.comp_apply]
  rw [mfderivWithin_eq_mfderiv (hUo.uniqueMDiffOn x hx)
    ((hΦU.contMDiffAt (hUo.mem_nhds hx)).mdifferentiableAt omega_ne_zero)]

private lemma analyticAt_metricMatrix
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {κ : OpenPartialHomeomorph M (Euc 3)} (hκ : κ ∈ atlas (Euc 3) M)
    {y : Euc 3} (hy : y ∈ κ.target) (a b : Fin 3) :
    AnalyticAt ℝ (fun z => metricMatrix g κ z a b) y := by
  have hsym : ContMDiffAt 𝓘(ℝ, Euc 3) (𝓡 3) ω κ.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hκ) hy
  exact contMDiffAt_inner_metric g
    (contMDiffAt_mfderiv_vec hsym (EuclideanSpace.single a 1))
    (contMDiffAt_mfderiv_vec hsym (EuclideanSpace.single b 1))

private lemma analyticAt_matrix_inv {n : ℕ} [Fintype (Fin n)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Matrix (Fin n) (Fin n) ℝ} {x : E}
    (hG : ∀ i j : Fin n, AnalyticAt ℝ (fun z => G z i j) x)
    (hdet : (G x).det ≠ 0) (i j : Fin n) :
    AnalyticAt ℝ (fun z => (G z)⁻¹ i j) x := by
  have han_poly : ∀ (B : E → Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, AnalyticAt ℝ (fun z => B z a b) x) →
      AnalyticAt ℝ (fun z => (B z).det) x := fun B hB => by
    simp only [Matrix.det_apply']
    exact Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun a _ => hB (σ a) a)
  have hdet_an : AnalyticAt ℝ (fun z => (G z).det) x := han_poly G hG
  have hadj_an : AnalyticAt ℝ (fun z => (G z).adjugate i j) x := by
    simp only [Matrix.adjugate_apply]
    refine han_poly _ fun a b => ?_
    by_cases ha : a = j
    · subst ha; simp only [Matrix.updateRow_self]
      exact analyticAt_const
    · simp only [Matrix.updateRow_ne ha]; exact hG a b
  have heq : ∀ z, (G z)⁻¹ i j = ((G z).det)⁻¹ * (G z).adjugate i j := fun z => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp_rw [heq]
  exact (hdet_an.inv hdet).mul hadj_an

private lemma analyticAt_fderiv_dir
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : E → ℝ} {x : E} (hh : AnalyticAt ℝ h x) (v : E) :
    AnalyticAt ℝ (fun z => fderiv ℝ h z v) x :=
  ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hh.fderiv

private lemma analyticAt_christoffel
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {κ : OpenPartialHomeomorph M (Euc 3)} (hκ : κ ∈ atlas (Euc 3) M)
    {y : Euc 3} (hy : y ∈ κ.target) (c a b : Fin 3) :
    AnalyticAt ℝ (fun z => christoffel g κ z c a b) y := by
  unfold christoffel
  have hdet : (metricMatrix g κ y).det ≠ 0 := (metricMatrix_isUnit_det g hκ hy).ne_zero
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun d _ => ?_)
  have hinv := analyticAt_matrix_inv (fun i j => analyticAt_metricMatrix g hκ hy i j) hdet c d
  have hd1 := analyticAt_fderiv_dir (analyticAt_metricMatrix g hκ hy b d)
    (EuclideanSpace.single a 1)
  have hd2 := analyticAt_fderiv_dir (analyticAt_metricMatrix g hκ hy a d)
    (EuclideanSpace.single b 1)
  have hd3 := analyticAt_fderiv_dir (analyticAt_metricMatrix g hκ hy a b)
    (EuclideanSpace.single d 1)
  exact hinv.mul ((hd1.add hd2).sub hd3)

private lemma sum_metric_mul_christoffel
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {κ : OpenPartialHomeomorph M (Euc 3)} (hκ : κ ∈ atlas (Euc 3) M)
    {y : Euc 3} (hy : y ∈ κ.target) (e a b : Fin 3) :
    (∑ c : Fin 3, metricMatrix g κ y e c * christoffel g κ y c a b) =
      (1 / 2 : ℝ) *
        (fderiv ℝ (fun z => metricMatrix g κ z b e) y (EuclideanSpace.single a 1) +
          fderiv ℝ (fun z => metricMatrix g κ z a e) y (EuclideanSpace.single b 1) -
          fderiv ℝ (fun z => metricMatrix g κ z a b) y (EuclideanSpace.single e 1)) := by
  have hmul : metricMatrix g κ y * (metricMatrix g κ y)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (metricMatrix_isUnit_det g hκ hy)
  let T (d : Fin 3) : ℝ :=
    fderiv ℝ (fun z => metricMatrix g κ z b d) y (EuclideanSpace.single a 1) +
      fderiv ℝ (fun z => metricMatrix g κ z a d) y (EuclideanSpace.single b 1) -
      fderiv ℝ (fun z => metricMatrix g κ z a b) y (EuclideanSpace.single d 1)
  calc (∑ c, metricMatrix g κ y e c * christoffel g κ y c a b)
      = (1 / 2 : ℝ) * ∑ d : Fin 3,
          (∑ c : Fin 3, metricMatrix g κ y e c * (metricMatrix g κ y)⁻¹ c d) * T d := by
        have hce : ∀ c, metricMatrix g κ y e c * christoffel g κ y c a b =
            ∑ d : Fin 3, (1 / 2 : ℝ) *
              (metricMatrix g κ y e c * (metricMatrix g κ y)⁻¹ c d * T d) := fun c => by
          unfold christoffel
          rw [← mul_assoc, mul_comm (metricMatrix g κ y e c), mul_assoc, Finset.mul_sum,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by dsimp only [T]; ring
        simp_rw [hce]; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = (1 / 2 : ℝ) * ∑ d : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) e d * T d := by
        congr 2; ext d; congr 1
        exact congrFun (congrFun hmul e) d
    _ = (1 / 2 : ℝ) * T e := by simp [Matrix.one_apply]

/-- Chart covariance of `C²` geodesics via the covariant Euler–Lagrange identity. -/
private lemma geodesic_chart_covariant
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {κ₁ κ₂ : OpenPartialHomeomorph M (Euc 3)}
    (hκ₁ : κ₁ ∈ atlas (Euc 3) M) (hκ₂ : κ₂ ∈ atlas (Euc 3) M)
    {γ₁ γ₁' γ₁'' : ℝ → Euc 3}
    (h₁ : IsGeodesicCurve (christoffel g κ₁) κ₁.target γ₁ γ₁' γ₁'')
    (hmem₂ : ∀ τ ∈ Icc (0 : ℝ) 1, κ₁.symm (γ₁ τ) ∈ κ₂.source) :
    ∃ γ₂' γ₂'' : ℝ → Euc 3,
      IsGeodesicCurve (christoffel g κ₂) κ₂.target ((κ₂ ∘ κ₁.symm) ∘ γ₁) γ₂' γ₂'' ∧
      γ₂' 0 = fderiv ℝ (κ₂ ∘ κ₁.symm) (γ₁ 0) (γ₁' 0) := by
  let ψ : Euc 3 → Euc 3 := κ₂ ∘ κ₁.symm
  let U₁₂ : Set (Euc 3) := κ₁.target ∩ κ₁.symm ⁻¹' κ₂.source
  have hU₁₂ : IsOpen U₁₂ := κ₁.isOpen_inter_preimage_symm κ₂.open_source
  have hγU : ∀ τ ∈ Icc (0 : ℝ) 1, γ₁ τ ∈ U₁₂ := fun τ hτ => ⟨h₁.1 τ hτ, hmem₂ τ hτ⟩
  have hψ_an : ∀ y ∈ U₁₂, AnalyticAt ℝ ψ y := fun y hy =>
    analyticOn_chart_transition hκ₁ hκ₂ hy.1 hy.2
  let γ₂ : ℝ → Euc 3 := ψ ∘ γ₁
  let γ₂' : ℝ → Euc 3 := fun τ => fderiv ℝ ψ (γ₁ τ) (γ₁' τ)
  let γ₂'' : ℝ → Euc 3 := fun τ =>
    fderiv ℝ (fderiv ℝ ψ) (γ₁ τ) (γ₁' τ) (γ₁' τ) + fderiv ℝ ψ (γ₁ τ) (γ₁'' τ)
  have hγ₂_tgt : ∀ τ ∈ Icc (0 : ℝ) 1, γ₂ τ ∈ κ₂.target :=
    fun τ hτ => κ₂.map_source (hmem₂ τ hτ)
  have hψ_c2 : ContDiffOn ℝ 2 ψ U₁₂ :=
    fun y hy => ((hψ_an y hy).contDiffAt (n := 2)).contDiffWithinAt
  have hγ₂c : ContinuousOn γ₂ (Icc 0 1) := hψ_c2.continuousOn.comp h₁.2.1 hγU
  have hγ₂'c : ContinuousOn γ₂' (Icc 0 1) := fun τ hτ => by
    have hfd_c : ContinuousAt (fderiv ℝ ψ) (γ₁ τ) :=
      ((hψ_an (γ₁ τ) (hγU τ hτ)).contDiffAt (n := 2)).continuousAt_fderiv (by norm_num)
    exact (hfd_c.continuousWithinAt.comp (h₁.2.1 τ hτ) (mapsTo_univ _ _)).clm_apply
      (h₁.2.2.1 τ hτ)
  have hd_γ₂ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₂ (γ₂' τ) (Icc 0 1) τ := fun τ hτ =>
    (hψ_an (γ₁ τ) (hγU τ hτ)).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt τ
      (h₁.2.2.2.1 τ hτ)
  have hd_γ₂' : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₂' (γ₂'' τ) (Icc 0 1) τ := fun τ hτ => by
    have hfd_d : DifferentiableAt ℝ (fderiv ℝ ψ) (γ₁ τ) :=
      ((hψ_an (γ₁ τ) (hγU τ hτ)).fderiv).differentiableAt
    have h1 := hfd_d.hasFDerivAt.comp_hasDerivWithinAt τ (h₁.2.2.2.1 τ hτ)
    exact h1.clm_apply (h₁.2.2.2.2.1 τ hτ)
  -- Establish the geodesic equation via the covariant Euler–Lagrange one-form `EL`.
  have hEL_formula : ∀ (κ : OpenPartialHomeomorph M (Euc 3)), κ ∈ atlas (Euc 3) M →
      ∀ {c c' c'' : ℝ → Euc 3} {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → c τ ∈ κ.target →
      HasDerivWithinAt c (c' τ) (Icc 0 1) τ →
      HasDerivWithinAt c' (c'' τ) (Icc 0 1) τ →
      ∀ d : Fin 3,
        HasDerivWithinAt (fun s => ∑ b : Fin 3, metricMatrix g κ (c s) d b * (c' s).ofLp b)
          ((∑ e : Fin 3, metricMatrix g κ (c τ) d e *
              ((c'' τ).ofLp e + ∑ a : Fin 3, ∑ b : Fin 3,
                christoffel g κ (c τ) e a b * (c' τ).ofLp a * (c' τ).ofLp b)) +
            (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
              fderiv ℝ (fun z => metricMatrix g κ z a b) (c τ) (EuclideanSpace.single d 1) *
                (c' τ).ofLp a * (c' τ).ofLp b) (Icc 0 1) τ := by
    intro κ hκ c c' c'' τ _ hcτ hdc hdc' d
    have hcomp_d : ∀ b : Fin 3,
        HasDerivWithinAt (fun s => metricMatrix g κ (c s) d b)
          (∑ a : Fin 3,
            fderiv ℝ (fun z => metricMatrix g κ z b d) (c τ) (EuclideanSpace.single a 1) *
              (c' τ).ofLp a) (Icc 0 1) τ := fun b => by
      simp_rw [metricMatrix_symm g κ _ d b]
      have hfd := (analyticAt_metricMatrix g hκ hcτ b d).differentiableAt.hasFDerivAt
      refine (hfd.comp_hasDerivWithinAt τ hdc).congr_deriv ?_
      conv_lhs => rw [euc_expand (c' τ)]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    have hcrd : ∀ b : Fin 3,
        HasDerivWithinAt (fun s => (c' s).ofLp b) ((c'' τ).ofLp b) (Icc 0 1) τ := fun b => by
      let pr : Euc 3 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj b).comp (eucToVec 3).toContinuousLinearMap
      exact pr.hasFDerivAt.comp_hasDerivWithinAt τ hdc'
    have hsum_d := HasDerivWithinAt.sum fun b (_ : b ∈ Finset.univ) =>
      (hcomp_d b).mul (hcrd b)
    refine hsum_d.congr_deriv ?_
    have hchr : ∀ a b : Fin 3,
        (∑ e : Fin 3, metricMatrix g κ (c τ) d e * christoffel g κ (c τ) e a b) =
          (1 / 2 : ℝ) *
            (fderiv ℝ (fun z => metricMatrix g κ z b d) (c τ) (EuclideanSpace.single a 1) +
              fderiv ℝ (fun z => metricMatrix g κ z a d) (c τ) (EuclideanSpace.single b 1) -
              fderiv ℝ (fun z => metricMatrix g κ z a b) (c τ) (EuclideanSpace.single d 1)) :=
      fun a b => sum_metric_mul_christoffel g hκ hcτ d a b
    have h1 : (∑ e, metricMatrix g κ (c τ) d e *
          ((c'' τ).ofLp e + ∑ a, ∑ b,
            christoffel g κ (c τ) e a b * (c' τ).ofLp a * (c' τ).ofLp b)) =
        (∑ b, metricMatrix g κ (c τ) d b * (c'' τ).ofLp b) +
          ∑ a, ∑ b, (∑ e, metricMatrix g κ (c τ) d e * christoffel g κ (c τ) e a b) *
            (c' τ).ofLp a * (c' τ).ofLp b := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
    rw [h1]; simp_rw [hchr]
    have hsym_ab :
        (∑ a : Fin 3, ∑ b : Fin 3,
          fderiv ℝ (fun z => metricMatrix g κ z a d) (c τ) (EuclideanSpace.single b 1) *
            (c' τ).ofLp a * (c' τ).ofLp b) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          fderiv ℝ (fun z => metricMatrix g κ z b d) (c τ) (EuclideanSpace.single a 1) *
            (c' τ).ofLp a * (c' τ).ofLp b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hexp :
        (∑ a : Fin 3, ∑ b : Fin 3,
          (1 / 2 : ℝ) *
            (fderiv ℝ (fun z => metricMatrix g κ z b d) (c τ) (EuclideanSpace.single a 1) +
              fderiv ℝ (fun z => metricMatrix g κ z a d) (c τ) (EuclideanSpace.single b 1) -
              fderiv ℝ (fun z => metricMatrix g κ z a b) (c τ) (EuclideanSpace.single d 1)) *
            (c' τ).ofLp a * (c' τ).ofLp b) +
        (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
          fderiv ℝ (fun z => metricMatrix g κ z a b) (c τ) (EuclideanSpace.single d 1) *
            (c' τ).ofLp a * (c' τ).ofLp b =
        ∑ b : Fin 3, (∑ a : Fin 3,
          fderiv ℝ (fun z => metricMatrix g κ z b d) (c τ) (EuclideanSpace.single a 1) *
            (c' τ).ofLp a) * (c' τ).ofLp b := by
      have hl : (∑ b : Fin 3, (∑ a : Fin 3,
            fderiv ℝ (fun z => metricMatrix g κ z b d) (c τ) (EuclideanSpace.single a 1) *
              (c' τ).ofLp a) * (c' τ).ofLp b) =
          ∑ a : Fin 3, ∑ b : Fin 3,
            fderiv ℝ (fun z => metricMatrix g κ z b d) (c τ) (EuclideanSpace.single a 1) *
              (c' τ).ofLp a * (c' τ).ofLp b := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      rw [hl]
      have hsplit : ∀ a b : Fin 3,
          (1 / 2 : ℝ) *
            (fderiv ℝ (fun z => metricMatrix g κ z b d) (c τ) (EuclideanSpace.single a 1) +
              fderiv ℝ (fun z => metricMatrix g κ z a d) (c τ) (EuclideanSpace.single b 1) -
              fderiv ℝ (fun z => metricMatrix g κ z a b) (c τ) (EuclideanSpace.single d 1)) *
            (c' τ).ofLp a * (c' τ).ofLp b =
          (1 / 2 : ℝ) * (fderiv ℝ (fun z => metricMatrix g κ z b d) (c τ)
              (EuclideanSpace.single a 1) * (c' τ).ofLp a * (c' τ).ofLp b) +
            (1 / 2 : ℝ) * (fderiv ℝ (fun z => metricMatrix g κ z a d) (c τ)
              (EuclideanSpace.single b 1) * (c' τ).ofLp a * (c' τ).ofLp b) -
            (1 / 2 : ℝ) * (fderiv ℝ (fun z => metricMatrix g κ z a b) (c τ)
              (EuclideanSpace.single d 1) * (c' τ).ofLp a * (c' τ).ofLp b) :=
        fun _ _ => by ring
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsym_ab]
      ring
    calc (∑ x : Fin 3, ((∑ a : Fin 3,
            fderiv ℝ (fun z => metricMatrix g κ z x d) (c τ) (EuclideanSpace.single a 1) *
              (c' τ).ofLp a) * (c' τ).ofLp x +
            metricMatrix g κ (c τ) d x * (c'' τ).ofLp x))
        = (∑ b, metricMatrix g κ (c τ) d b * (c'' τ).ofLp b) +
            ∑ b, (∑ a, fderiv ℝ (fun z => metricMatrix g κ z b d) (c τ)
              (EuclideanSpace.single a 1) * (c' τ).ofLp a) * (c' τ).ofLp b := by
          rw [Finset.sum_add_distrib, add_comm]
      _ = _ := by rw [← hexp]; ring
  refine ⟨γ₂', γ₂'', ⟨hγ₂_tgt, hγ₂c, hγ₂'c, hd_γ₂, hd_γ₂', ?_⟩, rfl⟩
  intro τ hτ
  let res (e : Fin 3) : ℝ :=
    (γ₂'' τ).ofLp e + ∑ r : Fin 3, ∑ q : Fin 3,
      christoffel g κ₂ (γ₂ τ) e r q * (γ₂' τ).ofLp r * (γ₂' τ).ofLp q
  let el₂ (p : Fin 3) : ℝ := ∑ e : Fin 3, metricMatrix g κ₂ (γ₂ τ) p e * res e
  -- Relate the two Euler–Lagrange derivatives using `metricMatrix_change`.
  let dψ (y : Euc 3) (a : Fin 3) (p : Fin 3) : ℝ :=
    (fderiv ℝ ψ y (EuclideanSpace.single a 1)).ofLp p
  have hdψ_sym : ∀ y ∈ U₁₂, ∀ a d p : Fin 3,
      fderiv ℝ (fun z => dψ z a p) y (EuclideanSpace.single d 1) =
        fderiv ℝ (fun z => dψ z d p) y (EuclideanSpace.single a 1) := fun y hy a d p => by
    let pr : Euc 3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj p).comp (eucToVec 3).toContinuousLinearMap
    have hcd : ContDiffAt ℝ ω (pr ∘ ψ) y :=
      ((pr.analyticAt _).comp (hψ_an y hy)).contDiffAt
    have hsym := hcd.isSymmSndFDerivAt_of_omega
    have hcalc : ∀ i j : Fin 3,
        fderiv ℝ (fun z => dψ z i p) y (EuclideanSpace.single j 1) =
          fderiv ℝ (fderiv ℝ (pr ∘ ψ)) y (EuclideanSpace.single j 1)
            (EuclideanSpace.single i 1) := fun i j => by
      have hev : (fun z => dψ z i p) =ᶠ[𝓝 y]
          fun z => fderiv ℝ (pr ∘ ψ) z (EuclideanSpace.single i 1) := by
        filter_upwards [hU₁₂.mem_nhds hy] with z hz
        have := (pr.hasFDerivAt.comp z (hψ_an z hz).differentiableAt.hasFDerivAt).fderiv
        simpa [dψ, pr, eucToVec_apply] using
          (DFunLike.congr_fun this (EuclideanSpace.single i 1)).symm
      rw [hev.fderiv_eq]
      have hfd2 : DifferentiableAt ℝ (fderiv ℝ (pr ∘ ψ)) y :=
        (pr.analyticAt _ |>.comp (hψ_an y hy)).fderiv.differentiableAt
      have hap := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp y
        hfd2.hasFDerivAt).fderiv
      exact DFunLike.congr_fun hap (EuclideanSpace.single j 1)
    rw [hcalc a d, hcalc d a]
    exact hsym.eq (EuclideanSpace.single d 1) (EuclideanSpace.single a 1)
  have hγ₂'_comp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q : Fin 3,
      (γ₂' s).ofLp q = ∑ b : Fin 3, dψ (γ₁ s) b q * (γ₁' s).ofLp b := fun s _ q => by
    dsimp only [γ₂', dψ]
    conv_lhs => rw [euc_expand (γ₁' s)]
    simp [map_sum, map_smul, mul_comm]
  have hEL_cov : ∀ d : Fin 3, ∑ p : Fin 3, dψ (γ₁ τ) d p * el₂ p = 0 := fun d => by
    have hmom_eq : ∀ s ∈ Icc (0 : ℝ) 1,
        (∑ b : Fin 3, metricMatrix g κ₁ (γ₁ s) d b * (γ₁' s).ofLp b) =
          ∑ p : Fin 3, dψ (γ₁ s) d p *
            (∑ q : Fin 3, metricMatrix g κ₂ (γ₂ s) p q * (γ₂' s).ofLp q) := fun s hs => by
      have hch : ∀ b, metricMatrix g κ₁ (γ₁ s) d b =
          ∑ p, ∑ q, metricMatrix g κ₂ (γ₂ s) p q * dψ (γ₁ s) d p * dψ (γ₁ s) b q :=
        fun b => metricMatrix_change g hκ₁ hκ₂ (h₁.1 s hs) (hmem₂ s hs) d b
      simp_rw [hch, hγ₂'_comp s hs, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => by ring
    have hd_lhs := (hEL_formula κ₁ hκ₁ hτ (h₁.1 τ hτ) (h₁.2.2.2.1 τ hτ)
      (h₁.2.2.2.2.1 τ hτ) d).congr (fun s hs => (hmom_eq s hs).symm) (hmom_eq τ hτ).symm
    have hgeod1 : ∀ e, (γ₁'' τ).ofLp e + ∑ a, ∑ b,
        christoffel g κ₁ (γ₁ τ) e a b * (γ₁' τ).ofLp a * (γ₁' τ).ofLp b = 0 :=
      h₁.2.2.2.2.2 τ hτ
    simp only [hgeod1, mul_zero, Finset.sum_const_zero, zero_add] at hd_lhs
    -- Differentiate the RHS product directly.
    have hdψ_an : ∀ a p : Fin 3, AnalyticAt ℝ (fun z => dψ z a p) (γ₁ τ) := fun a p => by
      let pr : Euc 3 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj p).comp (eucToVec 3).toContinuousLinearMap
      let ev : (Euc 3 →L[ℝ] Euc 3) →L[ℝ] Euc 3 :=
        ContinuousLinearMap.apply ℝ (Euc 3) (EuclideanSpace.single a 1)
      have h1 : AnalyticAt ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single a 1)) (γ₁ τ) :=
        AnalyticAt.comp (g := ev) (ev.analyticAt _) (hψ_an (γ₁ τ) (hγU τ hτ)).fderiv
      exact AnalyticAt.comp (g := pr) (pr.analyticAt _) h1
    have hd_dψ : ∀ p : Fin 3, HasDerivWithinAt (fun s => dψ (γ₁ s) d p)
        (∑ a : Fin 3, fderiv ℝ (fun z => dψ z d p) (γ₁ τ) (EuclideanSpace.single a 1) *
          (γ₁' τ).ofLp a) (Icc 0 1) τ := fun p => by
      refine ((hdψ_an d p).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt τ
        (h₁.2.2.2.1 τ hτ)).congr_deriv ?_
      conv_lhs => rw [euc_expand (γ₁' τ)]
      simp [map_sum, map_smul, mul_comm]
    have hd_rhs := HasDerivWithinAt.sum fun p (_ : p ∈ Finset.univ) =>
      (hd_dψ p).mul (hEL_formula κ₂ hκ₂ hτ (hγ₂_tgt τ hτ) (hd_γ₂ τ hτ) (hd_γ₂' τ hτ) p)
    have heq_der :
        (1 / 2 : ℝ) * (∑ a, ∑ b,
          fderiv ℝ (fun z => metricMatrix g κ₁ z a b) (γ₁ τ) (EuclideanSpace.single d 1) *
            (γ₁' τ).ofLp a * (γ₁' τ).ofLp b) = _ :=
      (uniqueDiffOn_Icc zero_lt_one τ hτ).eq_deriv _ hd_lhs hd_rhs
    -- Expand `∂_d (metricMatrix g κ₁)_{ab}` at `γ₁ τ` by differentiating `metricMatrix_change`.
    have hdg1 : ∀ a b : Fin 3,
        fderiv ℝ (fun z => metricMatrix g κ₁ z a b) (γ₁ τ) (EuclideanSpace.single d 1) =
          ∑ p : Fin 3, ∑ q : Fin 3,
            (((∑ r : Fin 3, fderiv ℝ (fun w => metricMatrix g κ₂ w p q) (γ₂ τ)
                (EuclideanSpace.single r 1) * dψ (γ₁ τ) d r) *
                dψ (γ₁ τ) a p * dψ (γ₁ τ) b q) +
              metricMatrix g κ₂ (γ₂ τ) p q *
                fderiv ℝ (fun z => dψ z d p) (γ₁ τ) (EuclideanSpace.single a 1) *
                dψ (γ₁ τ) b q +
              metricMatrix g κ₂ (γ₂ τ) p q * dψ (γ₁ τ) a p *
                fderiv ℝ (fun z => dψ z d q) (γ₁ τ) (EuclideanSpace.single b 1)) := by
      intro a b
      have hev : (fun z => metricMatrix g κ₁ z a b) =ᶠ[𝓝 (γ₁ τ)] fun z =>
          ∑ p, ∑ q, metricMatrix g κ₂ (ψ z) p q * dψ z a p * dψ z b q := by
        filter_upwards [hU₁₂.mem_nhds (hγU τ hτ)] with z hz
        exact metricMatrix_change g hκ₁ hκ₂ hz.1 hz.2 a b
      have hg2_fd : ∀ p q : Fin 3,
          HasFDerivAt (fun z => metricMatrix g κ₂ (ψ z) p q)
            ((fderiv ℝ (fun w => metricMatrix g κ₂ w p q) (γ₂ τ)).comp
              (fderiv ℝ ψ (γ₁ τ))) (γ₁ τ) := fun p q =>
        HasFDerivAt.comp (g := fun w => metricMatrix g κ₂ w p q) (γ₁ τ)
          (analyticAt_metricMatrix g hκ₂ (hγ₂_tgt τ hτ) p q).differentiableAt.hasFDerivAt
          (hψ_an (γ₁ τ) (hγU τ hτ)).differentiableAt.hasFDerivAt
      have hprod_fd := HasFDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
        HasFDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) =>
          ((hg2_fd p q).mul (hdψ_an a p).differentiableAt.hasFDerivAt).mul
            (hdψ_an b q).differentiableAt.hasFDerivAt
      have hp_eq : fderiv ℝ (fun z => ∑ p, ∑ q,
          metricMatrix g κ₂ (ψ z) p q * dψ z a p * dψ z b q) (γ₁ τ) = _ := hprod_fd.fderiv
      rw [hev.fderiv_eq, hp_eq]
      simp only [sum_apply, add_apply, Pi.mul_apply,
        smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hchn : fderiv ℝ (fun w => metricMatrix g κ₂ w p q) (γ₂ τ)
            (fderiv ℝ ψ (γ₁ τ) (EuclideanSpace.single d 1)) =
          ∑ r : Fin 3, fderiv ℝ (fun w => metricMatrix g κ₂ w p q) (γ₂ τ)
            (EuclideanSpace.single r 1) * dψ (γ₁ τ) d r := by
        conv_lhs => rw [euc_expand (fderiv ℝ ψ (γ₁ τ) (EuclideanSpace.single d 1))]
        simp [map_sum, map_smul, dψ, mul_comm]
      have hψγ : ψ (γ₁ τ) = γ₂ τ := rfl
      rw [hψγ, hchn, hdψ_sym _ (hγU τ hτ) a d p, hdψ_sym _ (hγU τ hτ) b d q]; ring
    -- Match the three terms on the left with the non-`el₂` terms on the right!
    have hcancel :
        (1 / 2 : ℝ) * (∑ a, ∑ b,
          fderiv ℝ (fun z => metricMatrix g κ₁ z a b) (γ₁ τ) (EuclideanSpace.single d 1) *
            (γ₁' τ).ofLp a * (γ₁' τ).ofLp b) =
        (∑ p, (∑ a, fderiv ℝ (fun z => dψ z d p) (γ₁ τ) (EuclideanSpace.single a 1) *
            (γ₁' τ).ofLp a) * (∑ q, metricMatrix g κ₂ (γ₂ τ) p q * (γ₂' τ).ofLp q)) +
          ∑ p, dψ (γ₁ τ) d p * ((1 / 2 : ℝ) * ∑ r, ∑ q,
            fderiv ℝ (fun z => metricMatrix g κ₂ z r q) (γ₂ τ) (EuclideanSpace.single p 1) *
              (γ₂' τ).ofLp r * (γ₂' τ).ofLp q) := by
      simp only [hdg1, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
      have ht1 :
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            (∑ r : Fin 3, fderiv ℝ (fun w => metricMatrix g κ₂ w p q) (γ₂ τ)
              (EuclideanSpace.single r 1) * dψ (γ₁ τ) d r) *
              dψ (γ₁ τ) a p * dψ (γ₁ τ) b q * (γ₁' τ).ofLp a * (γ₁' τ).ofLp b) =
          ∑ r : Fin 3, dψ (γ₁ τ) d r * (∑ p : Fin 3, ∑ q : Fin 3,
            fderiv ℝ (fun w => metricMatrix g κ₂ w p q) (γ₂ τ) (EuclideanSpace.single r 1) *
              (γ₂' τ).ofLp p * (γ₂' τ).ofLp q) := by
        calc (∑ a, ∑ b, ∑ p, ∑ q,
              (∑ r, fderiv ℝ (fun w => metricMatrix g κ₂ w p q) (γ₂ τ)
                (EuclideanSpace.single r 1) * dψ (γ₁ τ) d r) *
                dψ (γ₁ τ) a p * dψ (γ₁ τ) b q * (γ₁' τ).ofLp a * (γ₁' τ).ofLp b)
            = ∑ p, ∑ q, (∑ r, fderiv ℝ (fun w => metricMatrix g κ₂ w p q) (γ₂ τ)
                (EuclideanSpace.single r 1) * dψ (γ₁ τ) d r) *
                (∑ a, dψ (γ₁ τ) a p * (γ₁' τ).ofLp a) *
                (∑ b, dψ (γ₁ τ) b q * (γ₁' τ).ofLp b) := by
              conv_lhs =>
                rw [Finset.sum_comm]
                arg 2; ext b; rw [Finset.sum_comm]
                arg 2; ext p; rw [Finset.sum_comm]
              conv_lhs =>
                rw [Finset.sum_comm]
                arg 2; ext p; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              simp only [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun r _ => by ring
          _ = ∑ p, ∑ q, ∑ r, dψ (γ₁ τ) d r *
                (fderiv ℝ (fun w => metricMatrix g κ₂ w p q) (γ₂ τ)
                  (EuclideanSpace.single r 1) * (γ₂' τ).ofLp p * (γ₂' τ).ofLp q) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              rw [← hγ₂'_comp τ hτ p, ← hγ₂'_comp τ hτ q, Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun r _ => by ring
          _ = _ := by
              conv_lhs =>
                arg 2; ext p; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
      have ht2 :
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            metricMatrix g κ₂ (γ₂ τ) p q *
              fderiv ℝ (fun z => dψ z d p) (γ₁ τ) (EuclideanSpace.single a 1) *
              dψ (γ₁ τ) b q * (γ₁' τ).ofLp a * (γ₁' τ).ofLp b) =
          ∑ p : Fin 3, (∑ a : Fin 3, fderiv ℝ (fun z => dψ z d p) (γ₁ τ)
              (EuclideanSpace.single a 1) * (γ₁' τ).ofLp a) *
            (∑ q : Fin 3, metricMatrix g κ₂ (γ₂ τ) p q * (γ₂' τ).ofLp q) := by
        conv_lhs =>
          arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hγ₂'_comp τ hτ q, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      have ht3 :
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            metricMatrix g κ₂ (γ₂ τ) p q * dψ (γ₁ τ) a p *
              fderiv ℝ (fun z => dψ z d q) (γ₁ τ) (EuclideanSpace.single b 1) *
              (γ₁' τ).ofLp a * (γ₁' τ).ofLp b) =
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            metricMatrix g κ₂ (γ₂ τ) p q *
              fderiv ℝ (fun z => dψ z d p) (γ₁ τ) (EuclideanSpace.single a 1) *
              dψ (γ₁ τ) b q * (γ₁' τ).ofLp a * (γ₁' τ).ofLp b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [metricMatrix_symm g κ₂ (γ₂ τ) q p]; ring
      have ht1' : (∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
            fderiv ℝ (fun w => metricMatrix g κ₂ w p q) (γ₂ τ)
              (EuclideanSpace.single r 1) * dψ (γ₁ τ) d r *
              dψ (γ₁ τ) a p * dψ (γ₁ τ) b q * (γ₁' τ).ofLp a * (γ₁' τ).ofLp b) =
          ∑ r : Fin 3, dψ (γ₁ τ) d r * (∑ p : Fin 3, ∑ q : Fin 3,
            fderiv ℝ (fun w => metricMatrix g κ₂ w p q) (γ₂ τ) (EuclideanSpace.single r 1) *
              (γ₂' τ).ofLp p * (γ₂' τ).ofLp q) := by
        simpa only [Finset.sum_mul] using ht1
      rw [ht1', ht3, ht2]
      have hpull : (∑ p, dψ (γ₁ τ) d p * ((1 / 2 : ℝ) * ∑ r, ∑ q,
            fderiv ℝ (fun z => metricMatrix g κ₂ z r q) (γ₂ τ) (EuclideanSpace.single p 1) *
              (γ₂' τ).ofLp r * (γ₂' τ).ofLp q)) =
          (1 / 2 : ℝ) * ∑ r, dψ (γ₁ τ) d r * (∑ p, ∑ q,
            fderiv ℝ (fun w => metricMatrix g κ₂ w p q) (γ₂ τ) (EuclideanSpace.single r 1) *
              (γ₂' τ).ofLp p * (γ₂' τ).ofLp q) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [hpull]; simp_rw [← Finset.sum_mul]; ring
    have hrhs_split :
        (∑ x : Fin 3, ((∑ a, fderiv ℝ (fun z => dψ z d x) (γ₁ τ) (EuclideanSpace.single a 1) *
              (γ₁' τ).ofLp a) * (∑ b, metricMatrix g κ₂ (γ₂ τ) x b * (γ₂' τ).ofLp b) +
            dψ (γ₁ τ) d x * (el₂ x + (1 / 2 : ℝ) * ∑ a, ∑ b,
              fderiv ℝ (fun z => metricMatrix g κ₂ z a b) (γ₂ τ) (EuclideanSpace.single x 1) *
                (γ₂' τ).ofLp a * (γ₂' τ).ofLp b))) =
        (∑ p, dψ (γ₁ τ) d p * el₂ p) +
          ((∑ p, (∑ a, fderiv ℝ (fun z => dψ z d p) (γ₁ τ) (EuclideanSpace.single a 1) *
              (γ₁' τ).ofLp a) * (∑ q, metricMatrix g κ₂ (γ₂ τ) p q * (γ₂' τ).ofLp q)) +
            ∑ p, dψ (γ₁ τ) d p * ((1 / 2 : ℝ) * ∑ r, ∑ q,
              fderiv ℝ (fun z => metricMatrix g κ₂ z r q) (γ₂ τ) (EuclideanSpace.single p 1) *
                (γ₂' τ).ofLp r * (γ₂' τ).ofLp q)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]; ring
    dsimp only [el₂, res] at hrhs_split ⊢
    linarith [heq_der, hcancel, hrhs_split]
  -- Invert `fderiv ℝ ψ (γ₁ τ)` via `fderiv ℝ (κ₁ ∘ κ₂.symm) (γ₂ τ)`, then `metricMatrix g κ₂`.
  have hel₂_zero : ∀ p : Fin 3, el₂ p = 0 := fun p => by
    let ψinv : Euc 3 → Euc 3 := κ₁ ∘ κ₂.symm
    have hcomp_id : (ψ ∘ ψinv) =ᶠ[𝓝 (γ₂ τ)] id := by
      have hopen : IsOpen (κ₂.target ∩ κ₂.symm ⁻¹' κ₁.source) :=
        κ₂.isOpen_inter_preimage_symm κ₁.open_source
      have hmem : γ₂ τ ∈ κ₂.target ∩ κ₂.symm ⁻¹' κ₁.source :=
        ⟨hγ₂_tgt τ hτ, by simpa [γ₂, ψ, κ₂.left_inv (hmem₂ τ hτ)] using κ₁.map_target (h₁.1 τ hτ)⟩
      filter_upwards [hopen.mem_nhds hmem] with w hw
      simp [ψ, ψinv, κ₁.left_inv hw.2, κ₂.right_inv hw.1]
    have hinv_an : AnalyticAt ℝ ψinv (γ₂ τ) :=
      analyticOn_chart_transition hκ₂ hκ₁ (hγ₂_tgt τ hτ)
        (by simpa [γ₂, ψ, κ₂.left_inv (hmem₂ τ hτ)] using κ₁.map_target (h₁.1 τ hτ))
    have hψγ : ψinv (γ₂ τ) = γ₁ τ := by
      simp [ψinv, γ₂, ψ, κ₂.left_inv (hmem₂ τ hτ), κ₁.right_inv (h₁.1 τ hτ)]
    have hfd_id : (fderiv ℝ ψ (γ₁ τ)).comp (fderiv ℝ ψinv (γ₂ τ)) = ContinuousLinearMap.id ℝ _ := by
      have hfd1 : HasFDerivAt ψ (fderiv ℝ ψ (γ₁ τ)) (ψinv (γ₂ τ)) := by
        rw [hψγ]; exact (hψ_an (γ₁ τ) (hγU τ hτ)).differentiableAt.hasFDerivAt
      have h1 := (hfd1.comp (γ₂ τ) hinv_an.differentiableAt.hasFDerivAt).fderiv
      rw [hcomp_id.fderiv_eq, fderiv_id] at h1; exact h1.symm
    let v : Euc 3 := (fderiv ℝ ψinv (γ₂ τ)) (EuclideanSpace.single p 1)
    have hvp : fderiv ℝ ψ (γ₁ τ) v = EuclideanSpace.single p 1 := by
      simpa [v] using DFunLike.congr_fun hfd_id (EuclideanSpace.single p 1)
    have hsum_v : ∑ d : Fin 3, v.ofLp d * (∑ q : Fin 3, dψ (γ₁ τ) d q * el₂ q) = 0 := by
      simp [hEL_cov]
    have hlhs : (∑ d : Fin 3, v.ofLp d * ∑ q : Fin 3, dψ (γ₁ τ) d q * el₂ q) = el₂ p := by
      calc _ = ∑ q : Fin 3, (∑ d : Fin 3, v.ofLp d * dψ (γ₁ τ) d q) * el₂ q := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ q : Fin 3, (fderiv ℝ ψ (γ₁ τ) v).ofLp q * el₂ q := by
            refine Finset.sum_congr rfl fun q _ => ?_; congr 1
            conv_rhs => rw [euc_expand v]
            simp [map_sum, map_smul, dψ]
        _ = el₂ p := by simp [hvp, PiLp.single_apply]
    linarith
  have hmv : (metricMatrix g κ₂ (γ₂ τ)).mulVec res = 0 := by
    ext p; exact hel₂_zero p
  have hres0 : res = 0 := by
    by_contra hne
    exact (metricMatrix_isUnit_det g hκ₂ (hγ₂_tgt τ hτ)).ne_zero
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨res, hne, hmv⟩)
  exact fun c => congrFun hres0 c

/-! ## Section 4: Global two-parameter real-analytic normal variation and embedding stability -/

private lemma analyticAt_normal_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {φ : S → M} (hφ : ContMDiff (𝓡 2) (𝓡 3) ω φ)
    {N : ∀ p : S, TangentSpace (𝓡 3) (φ p)} (hN : IsUnitNormalField g φ N)
    {e : OpenPartialHomeomorph S (Euc 2)} (he : e ∈ atlas (Euc 2) S)
    {κ : OpenPartialHomeomorph M (Euc 3)} (hκ : κ ∈ atlas (Euc 3) M)
    {x : Euc 2} (hx : x ∈ e.target) (hφx : φ (e.symm x) ∈ κ.source) :
    AnalyticAt ℝ (fun z : Euc 2 => mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (φ (e.symm z)) (N (e.symm z)))
      x := by
  set p₀ : S := e.symm x
  set κ₀ := chartAt (Euc 3) (φ p₀)
  have hκ₀ : κ₀ ∈ atlas (Euc 3) M := chart_mem_atlas (Euc 3) (φ p₀)
  have hes : ContMDiffAt 𝓘(ℝ, Euc 2) (𝓡 2) ω e.symm x :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hx
  have hsec := (hN.1 p₀).comp x hes
  rw [Bundle.contMDiffAt_totalSpace] at hsec
  -- The fiber part of `hsec.2` at `x` is `z ↦ mfderiv κ₀ (φ (e.symm z)) (N (e.symm z))`.
  have hfib_an : AnalyticAt ℝ
      (fun z : Euc 2 => mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ₀ (φ (e.symm z)) (N (e.symm z))) x := by
    have h2 : AnalyticAt ℝ
        (fun z => (trivializationAt (Euc 3) (TangentSpace (𝓡 3)) (φ p₀)
          (Bundle.TotalSpace.mk' (Euc 3) (φ (e.symm z)) (N (e.symm z)))).2) x :=
      hsec.2.contDiffAt.analyticAt
    refine h2.congr ?_
    filter_upwards [e.open_target.mem_nhds hx,
      (hφ.continuous.continuousAt.comp (e.continuousOn_symm.continuousAt
        (e.open_target.mem_nhds hx))).preimage_mem_nhds
        (κ₀.open_source.mem_nhds (mem_chart_source (Euc 3) (φ p₀)))] with z _ hzκ₀
    have hmem : φ (e.symm z) ∈ κ₀.source := hzκ₀
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Euc 3) κ₀ (φ (e.symm z)) :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hκ₀) hmem).mdifferentiableAt
        omega_ne_zero
    classical
    rw [TangentBundle.trivializationAt_apply]
    change _ = (if MDifferentiableAt (𝓡 3) 𝓘(ℝ, Euc 3) κ₀ (φ (e.symm z)) then
      fderivWithin ℝ (writtenInExtChartAt (𝓡 3) 𝓘(ℝ, Euc 3) (φ (e.symm z)) κ₀)
        (Set.range (𝓡 3)) (extChartAt (𝓡 3) (φ (e.symm z)) (φ (e.symm z))) else 0)
        (N (e.symm z))
    rw [if_pos hd]
    simp [κ₀, writtenInExtChartAt, extChartAt, chartAt_self_eq]
  have htr_an : AnalyticAt ℝ (κ ∘ κ₀.symm) (κ₀ (φ p₀)) :=
    analyticOn_chart_transition hκ₀ hκ (κ₀.map_source (mem_chart_source (Euc 3) (φ p₀)))
      (by rwa [κ₀.left_inv (mem_chart_source (Euc 3) (φ p₀))])
  have hφ_an : AnalyticAt ℝ (κ₀ ∘ φ ∘ e.symm) x :=
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hκ₀)
      (mem_chart_source (Euc 3) (φ p₀))).comp x ((hφ p₀).comp x hes)).contDiffAt.analyticAt
  have hcomb : AnalyticAt ℝ
      (fun z : Euc 2 => fderiv ℝ (κ ∘ κ₀.symm) ((κ₀ ∘ φ ∘ e.symm) z)
        (mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ₀ (φ (e.symm z)) (N (e.symm z)))) x :=
    (((AnalyticAt.comp (g := fderiv ℝ (κ ∘ κ₀.symm)) (f := κ₀ ∘ φ ∘ e.symm)
      htr_an.fderiv hφ_an).contDiffAt (n := ω)).clm_apply
      (hfib_an.contDiffAt (n := ω))).analyticAt
  refine hcomb.congr ?_
  have hcont_φe : ContinuousAt (φ ∘ e.symm) x :=
    hφ.continuous.continuousAt.comp (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx))
  filter_upwards [hcont_φe.preimage_mem_nhds
      (κ₀.open_source.mem_nhds (mem_chart_source (Euc 3) (φ p₀))),
    hcont_φe.preimage_mem_nhds (κ.open_source.mem_nhds hφx)] with z hz₀ hzκ
  have hu := mfderiv_symm_comp_chart hκ₀ hz₀ (N (e.symm z))
  have hch := mfderiv_chart_comp_symm hκ₀ hκ (κ₀.map_source hz₀)
    (by rwa [κ₀.left_inv hz₀]) (mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ₀ (φ (e.symm z)) (N (e.symm z)))
  dsimp only [Function.comp_apply] at hu hch ⊢
  rw [← hch, hu]
  let w : Euc 3 := N (e.symm z)
  exact congrArg
    (fun pt => (mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ pt : Euc 3 →L[ℝ] Euc 3) w) (κ₀.left_inv hz₀)

/-- Global two-parameter real-analytic normal variation
`ψ(t, s, p) = exp_{φ(p)}((t * u(p) + s * w(p)) • N(p))` through real-analytic embeddings. -/
private lemma exists_two_param_variation
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {φ : S → M} (hφ : IsAnalyticEmbedding φ)
    {N : ∀ p : S, TangentSpace (𝓡 3) (φ p)} (hN : IsUnitNormalField g φ N)
    {u w : S → ℝ} (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ω u) (hw : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ω w) :
    ∃ (δ : ℝ) (ψ : ℝ → ℝ → S → M),
      0 < δ ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 3) ω
        (fun q : (ℝ × ℝ) × S => ψ q.1.1 q.1.2 q.2)
        ((Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ×ˢ univ) ∧
      (∀ p : S, ψ 0 0 p = φ p) ∧
      (∀ (p : S) {σ₁ σ₂ : ℝ → ℝ} {a₁ a₂ : ℝ},
        σ₁ 0 = 0 → σ₂ 0 = 0 → HasDerivAt σ₁ a₁ 0 → HasDerivAt σ₂ a₂ 0 →
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => ψ (σ₁ t) (σ₂ t) p) 0 (1 : ℝ) =
          (a₁ * u p + a₂ * w p) • N p) ∧
      ∀ t ∈ Ioo (-δ) δ, ∀ s ∈ Ioo (-δ) δ, IsAnalyticEmbedding (ψ t s) := by
  by_cases hSne : Nonempty S
  swap
  · refine ⟨1, fun _ _ p => φ p, zero_lt_one, fun q _ => (hSne ⟨q.2⟩).elim,
      fun p => (hSne ⟨p⟩).elim, fun p => (hSne ⟨p⟩).elim, fun _ _ _ _ => hφ⟩
  -- For every `p ∈ S`, build a local exponential chart around `φ p`.
  have hloc : ∀ p : S,
      ∃ (ry δv : ℝ) (locExp : Euc 3 × Euc 3 → Euc 3),
        let κ := chartAt (Euc 3) (φ p)
        0 < ry ∧ 0 < δv ∧
        ball (κ (φ p)) ry ⊆ κ.target ∧
        (∀ z ∈ ball (κ (φ p)) ry ×ˢ ball (0 : Euc 3) δv, AnalyticAt ℝ locExp z) ∧
        (∀ y ∈ ball (κ (φ p)) ry, ∀ v ∈ ball (0 : Euc 3) δv,
          ∃ γ γ' γ'' : ℝ → Euc 3,
            IsGeodesicCurve (christoffel g κ) κ.target γ γ' γ'' ∧
            γ 0 = y ∧ γ' 0 = v ∧ γ 1 = locExp (y, v)) ∧
        (∀ y ∈ ball (κ (φ p)) ry, locExp (y, 0) = y) ∧
        ∀ y ∈ ball (κ (φ p)) ry, ∀ v : Euc 3,
          HasDerivAt (fun τ : ℝ => locExp (y, τ • v)) v 0 := fun p =>
    exists_local_analytic_exp (chartAt (Euc 3) (φ p)).open_target
      ((chartAt (Euc 3) (φ p)).map_source (mem_chart_source (Euc 3) (φ p)))
      fun c a b => analyticAt_christoffel g (chart_mem_atlas (Euc 3) (φ p))
        ((chartAt (Euc 3) (φ p)).map_source (mem_chart_source (Euc 3) (φ p))) c a b
  choose ry δv locExp hry hδv hsub_tgt hloc_an hloc_geod hloc_zero hloc_der using hloc
  let κp (p : S) := chartAt (Euc 3) (φ p)
  let ep (p : S) := chartAt (Euc 2) p
  let νp (p q : S) : Euc 3 := mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) (κp p) (φ q) (N q)
  let W (p : S) : Set S :=
    (ep p).source ∩ {q ∈ φ ⁻¹' (κp p).source | κp p (φ q) ∈ ball (κp p (φ p)) (ry p)}
  have hW_open : ∀ p : S, IsOpen (W p) := fun p => by
    refine (ep p).open_source.inter ?_
    have h1 : IsOpen ((κp p).source ∩ κp p ⁻¹' ball (κp p (φ p)) (ry p)) :=
      (κp p).isOpen_inter_preimage isOpen_ball
    exact h1.preimage hφ.1.continuous
  have hW_mem : ∀ p : S, p ∈ W p := fun p =>
    ⟨mem_chart_source (Euc 2) p, mem_chart_source (Euc 3) (φ p), mem_ball_self (hry p)⟩
  -- Shrink each `W p` to a smaller open neighborhood `W₀ p` with `closure (W₀ p) ⊆ W p`.
  have hW₀ : ∀ p : S, ∃ V : Set S, IsOpen V ∧ p ∈ V ∧ closure V ⊆ W p ∧
      ∃ δ₁ > (0 : ℝ), ∀ t ∈ Ioo (-δ₁) δ₁, ∀ s ∈ Ioo (-δ₁) δ₁, ∀ q ∈ V,
        (t * u q + s * w q) • νp p q ∈ ball (0 : Euc 3) (δv p) := by
    intro p
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp ((ep p).isOpen_inter_preimage_symm (hW_open p))
      (ep p p) ⟨(ep p).map_source (mem_chart_source _ p),
        by simpa [(ep p).left_inv (mem_chart_source _ p)] using hW_mem p⟩
    have hcb : closedBall (ep p p) (r / 2) ⊆ (ep p).target ∩ (ep p).symm ⁻¹' W p :=
      (closedBall_subset_ball (half_lt_self hr)).trans hbr
    let V : Set S := (ep p).source ∩ (ep p) ⁻¹' ball (ep p p) (r / 2)
    have hVo : IsOpen V := (ep p).isOpen_inter_preimage isOpen_ball
    have hpV : p ∈ V := ⟨mem_chart_source _ p, mem_ball_self (half_pos hr)⟩
    let K : Set S := (ep p).symm '' closedBall (ep p p) (r / 2)
    have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
      ((ep p).continuousOn_symm.mono fun z hz => (hcb hz).1)
    have hVK : V ⊆ K := fun q hq =>
      ⟨ep p q, ball_subset_closedBall hq.2, (ep p).left_inv hq.1⟩
    have hKW : K ⊆ W p := by rintro _ ⟨z, hz, rfl⟩; exact (hcb hz).2
    have hclV : closure V ⊆ W p := (closure_minimal hVK hKc.isClosed).trans hKW
    -- Bound `(|u q| + |w q|) * ‖νp p q‖` on compact `K`.
    have hν_cont : ContinuousOn (νp p) (W p) := fun q hq => by
      have han := analyticAt_normal_chart g hφ.1 hN (chart_mem_atlas (Euc 2) p)
        (chart_mem_atlas (Euc 3) (φ p)) ((ep p).map_source hq.1)
        (by rw [(chartAt (Euc 2) p).left_inv hq.1]; exact hq.2.1)
      have hc1 := han.continuousAt.continuousWithinAt.comp
        ((ep p).continuousOn.continuousWithinAt hq.1) (mapsTo_univ _ _)
      exact (hc1.congr (fun q' hq' => by
          change _ = mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) (κp p) (φ ((ep p).symm (ep p q')))
            (N ((ep p).symm (ep p q')))
          rw [(ep p).left_inv hq'])
        (by change _ = mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) (κp p) (φ ((ep p).symm (ep p q)))
              (N ((ep p).symm (ep p q)))
            rw [(ep p).left_inv hq.1])).mono inter_subset_left
    have hspd_c : ContinuousOn (fun q => (|u q| + |w q|) * ‖νp p q‖) K :=
      (((hu.continuous.abs.add hw.continuous.abs).continuousOn).mul ((hν_cont.mono hKW).norm))
    obtain ⟨B, hB⟩ := (hKc.image_of_continuousOn hspd_c).isBounded.subset_closedBall 0
    set B₁ : ℝ := max B 1
    have hB₁ : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set δ₁ : ℝ := δv p / (2 * B₁)
    refine ⟨V, hVo, hpV, hclV, δ₁, div_pos (hδv p) (by positivity), fun t ht s hs q hq => ?_⟩
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hts : |t| < δ₁ ∧ |s| < δ₁ := ⟨abs_lt.mpr ht, abs_lt.mpr hs⟩
    have hbq : (|u q| + |w q|) * ‖νp p q‖ ≤ B₁ := by
      have h0 : ‖(|u q| + |w q|) * ‖νp p q‖‖ ≤ B :=
        mem_closedBall_zero_iff.mp (hB ⟨q, hVK hq, rfl⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h0
      exact h0.trans (le_max_left B 1)
    calc |t * u q + s * w q| * ‖νp p q‖
        ≤ (|t| * |u q| + |s| * |w q|) * ‖νp p q‖ :=
          mul_le_mul_of_nonneg_right
            ((abs_add_le _ _).trans (by simp [abs_mul])) (norm_nonneg _)
      _ ≤ δ₁ * ((|u q| + |w q|) * ‖νp p q‖) := by
          have : |t| * |u q| + |s| * |w q| ≤ δ₁ * (|u q| + |w q|) := by
            nlinarith [hts.1, hts.2, abs_nonneg (u q), abs_nonneg (w q)]
          nlinarith [norm_nonneg (νp p q)]
      _ ≤ δ₁ * B₁ := mul_le_mul_of_nonneg_left hbq
          (div_nonneg (hδv p).le (mul_nonneg zero_le_two hB₁.le))
      _ = δv p / 2 := by dsimp only [δ₁]; field_simp [hB₁.ne']
      _ < δv p := half_lt_self (hδv p)
  choose Vp hVp_open hpVp hVp_cl δ₁p hδ₁p hδ₁_mem using hW₀
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover Vp hVp_open
    fun p _ => mem_iUnion.mpr ⟨p, hpVp p⟩
  have hFne : F.Nonempty := by
    obtain ⟨p₀⟩ := hSne
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (hF_cov (mem_univ p₀))
    exact ⟨p, hp⟩
  set δ₀ : ℝ := F.inf' hFne δ₁p
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun p _ => hδ₁p p
  -- Chart overlap agreement: on `closure (Vp p₁) ∩ closure (Vp p₂)`, the two local maps agree
  -- whenever the geodesic stays inside both charts!
  let locPsi (p : S) (t s : ℝ) (q : S) : M :=
    (κp p).symm (locExp p (κp p (φ q), (t * u q + s * w q) • νp p q))
  have hagree_pair : ∀ p₁ ∈ F, ∀ p₂ ∈ F,
      ∃ δ₂ ∈ Ioo (0 : ℝ) δ₀, ∀ t ∈ Ioo (-δ₂) δ₂, ∀ s ∈ Ioo (-δ₂) δ₂,
        ∀ q ∈ Vp p₁ ∩ Vp p₂, locPsi p₁ t s q = locPsi p₂ t s q := by
    intro p₁ hp₁ p₂ hp₂
    let K₁₂ : Set S := closure (Vp p₁) ∩ closure (Vp p₂)
    have hK₁₂ : IsCompact K₁₂ := isClosed_closure.isCompact.inter isClosed_closure.isCompact
    by_cases hKne : K₁₂.Nonempty
    swap
    · refine ⟨δ₀ / 2, ⟨half_pos hδ₀, half_lt_self hδ₀⟩, fun _ _ _ _ q hq =>
        (hKne ⟨q, subset_closure hq.1, subset_closure hq.2⟩).elim⟩
    -- For every `q ∈ K₁₂`, `q ∈ W p₁ ∩ W p₂`, so for small `|t|, |s|` the geodesic in `κp p₁`
    -- stays inside `(κp p₂).source`.
    have hstay : ∀ q₀ ∈ K₁₂, ∃ (U_q : Set S) (η_q : ℝ),
        IsOpen U_q ∧ q₀ ∈ U_q ∧ 0 < η_q ∧ η_q ≤ δ₀ ∧
        ∀ t ∈ Ioo (-η_q) η_q, ∀ s ∈ Ioo (-η_q) η_q, ∀ q ∈ U_q ∩ K₁₂,
          locPsi p₁ t s q = locPsi p₂ t s q := by
      intro q₀ hq₀
      have hqW1 : q₀ ∈ W p₁ := hVp_cl p₁ hq₀.1
      have hqV2 : q₀ ∈ W p₂ := hVp_cl p₂ hq₀.2
      -- Pull `(κp p₂).source` back into `(κp p₁).target` around `y₁ := κp p₁ (φ q₀)`.
      set y₁ : Euc 3 := κp p₁ (φ q₀)
      have hy₁_ball : y₁ ∈ ball (κp p₁ (φ p₁)) (ry p₁) := hqW1.2.2
      have hopen12 : IsOpen ((κp p₁).target ∩ (κp p₁).symm ⁻¹' (κp p₂).source) :=
        (κp p₁).isOpen_inter_preimage_symm (κp p₂).open_source
      obtain ⟨r₁₂, hr₁₂, hbr₁₂⟩ := Metric.isOpen_iff.mp hopen12 y₁
        ⟨hsub_tgt p₁ hy₁_ball, by simpa [y₁, (κp p₁).left_inv hqW1.2.1] using hqV2.2.1⟩
      -- Construct a local geodesic exponential map of `κp p₁` at `y₁` inside `ball y₁ r₁₂`.
      obtain ⟨ry', δv', locExp', hry', hδv', hsub', _, hgeod', _, _⟩ :=
        exists_local_analytic_exp (isOpen_ball (x := y₁) (ε := r₁₂)) (mem_ball_self hr₁₂)
          fun c a b => analyticAt_christoffel g (chart_mem_atlas (Euc 3) (φ p₁))
            (hsub_tgt p₁ hy₁_ball) c a b
      have hU_q : IsOpen {q ∈ W p₁ ∩ W p₂ | κp p₁ (φ q) ∈ ball y₁ ry'} :=
        ((hW_open p₁).inter (hW_open p₂)).inter
          (((κp p₁).isOpen_inter_preimage isOpen_ball).preimage hφ.1.continuous)
          |> fun ho => by
            convert ho using 1; ext q
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, h1.2.1, h3⟩,
              fun ⟨⟨h1, h2⟩, _, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      have hq₀U : q₀ ∈ {q ∈ W p₁ ∩ W p₂ | κp p₁ (φ q) ∈ ball y₁ ry'} :=
        ⟨⟨hqW1, hqV2⟩, mem_ball_self hry'⟩
      -- Continuity of `(|u q| + |w q|) * (‖νp p₁ q‖ + ‖νp p₂ q‖ + 1)` at `q₀`.
      have hν1_c : ContinuousAt (νp p₁) q₀ := by
        have han := analyticAt_normal_chart g hφ.1 hN (chart_mem_atlas (Euc 2) p₁)
          (chart_mem_atlas (Euc 3) (φ p₁)) ((ep p₁).map_source hqW1.1)
          (by rw [(chartAt (Euc 2) p₁).left_inv hqW1.1]; exact hqW1.2.1)
        exact (han.continuousAt.comp ((ep p₁).continuousOn.continuousAt
          ((ep p₁).open_source.mem_nhds hqW1.1))).congr
          (by filter_upwards [(ep p₁).open_source.mem_nhds hqW1.1] with q hq
              change mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) (κp p₁) (φ ((ep p₁).symm (ep p₁ q)))
                (N ((ep p₁).symm (ep p₁ q))) = _
              rw [(ep p₁).left_inv hq])
      have hν2_c : ContinuousAt (νp p₂) q₀ := by
        have han := analyticAt_normal_chart g hφ.1 hN (chart_mem_atlas (Euc 2) p₂)
          (chart_mem_atlas (Euc 3) (φ p₂)) ((ep p₂).map_source hqV2.1)
          (by rw [(chartAt (Euc 2) p₂).left_inv hqV2.1]; exact hqV2.2.1)
        exact (han.continuousAt.comp ((ep p₂).continuousOn.continuousAt
          ((ep p₂).open_source.mem_nhds hqV2.1))).congr
          (by filter_upwards [(ep p₂).open_source.mem_nhds hqV2.1] with q hq
              change mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) (κp p₂) (φ ((ep p₂).symm (ep p₂ q)))
                (N ((ep p₂).symm (ep p₂ q))) = _
              rw [(ep p₂).left_inv hq])
      set Mq : ℝ := (|u q₀| + |w q₀| + 1) * (‖νp p₁ q₀‖ + ‖νp p₂ q₀‖ + 2)
      have hMq : 0 < Mq := by dsimp only [Mq]; positivity
      have hev_bd : ∀ᶠ q in 𝓝 q₀,
          (|u q| + |w q|) * ‖νp p₁ q‖ < Mq ∧ (|u q| + |w q|) * ‖νp p₂ q‖ < Mq := by
        have h1 : ContinuousAt (fun q => (|u q| + |w q|) * ‖νp p₁ q‖) q₀ :=
          (hu.continuous.abs.add hw.continuous.abs).continuousAt.mul hν1_c.norm
        have h2 : ContinuousAt (fun q => (|u q| + |w q|) * ‖νp p₂ q‖) q₀ :=
          (hu.continuous.abs.add hw.continuous.abs).continuousAt.mul hν2_c.norm
        have hlt1 : (|u q₀| + |w q₀|) * ‖νp p₁ q₀‖ < Mq := by
          dsimp only [Mq]
          nlinarith [abs_nonneg (u q₀), abs_nonneg (w q₀), norm_nonneg (νp p₁ q₀),
            norm_nonneg (νp p₂ q₀)]
        have hlt2 : (|u q₀| + |w q₀|) * ‖νp p₂ q₀‖ < Mq := by
          dsimp only [Mq]
          nlinarith [abs_nonneg (u q₀), abs_nonneg (w q₀), norm_nonneg (νp p₁ q₀),
            norm_nonneg (νp p₂ q₀)]
        exact (h1.eventually (gt_mem_nhds hlt1)).and (h2.eventually (gt_mem_nhds hlt2))
      obtain ⟨U₀, hU₀_sub, hU₀_open, hq₀U₀⟩ := mem_nhds_iff.mp
        (inter_mem (hU_q.mem_nhds hq₀U) hev_bd)
      set δmin : ℝ := min (min (δv p₁) (δv p₂)) δv'
      have hδmin : 0 < δmin := lt_min (lt_min (hδv p₁) (hδv p₂)) hδv'
      set η_q : ℝ := min δ₀ (δmin / (2 * Mq))
      have hη_q : 0 < η_q := lt_min hδ₀ (div_pos hδmin (by positivity))
      refine ⟨U₀, η_q, hU₀_open, hq₀U₀, hη_q, min_le_left _ _, fun t ht s hs q hq => ?_⟩
      obtain ⟨⟨⟨hq1, hq2⟩, hqy'⟩, hbd1, hbd2⟩ := hU₀_sub hq.1
      set α : ℝ := t * u q + s * w q
      have hnorm_lt : ∀ {v : Euc 3}, (|u q| + |w q|) * ‖v‖ < Mq → ‖α • v‖ < δmin := by
        intro v hv
        rw [norm_smul, Real.norm_eq_abs]
        have hts : |t| < η_q ∧ |s| < η_q := ⟨abs_lt.mpr ht, abs_lt.mpr hs⟩
        have hα : |α| * ‖v‖ ≤ η_q * ((|u q| + |w q|) * ‖v‖) := by
          have : |α| ≤ η_q * (|u q| + |w q|) :=
            calc |α| ≤ |t * u q| + |s * w q| := abs_add_le _ _
              _ = |t| * |u q| + |s| * |w q| := by rw [abs_mul, abs_mul]
              _ ≤ η_q * (|u q| + |w q|) := by
                  nlinarith [(abs_lt.mpr ht).le, (abs_lt.mpr hs).le,
                    abs_nonneg (u q), abs_nonneg (w q)]
          nlinarith [norm_nonneg v]
        calc |α| * ‖v‖ ≤ η_q * Mq := hα.trans (mul_le_mul_of_nonneg_left hv.le hη_q.le)
          _ ≤ (δmin / (2 * Mq)) * Mq := mul_le_mul_of_nonneg_right (min_le_right _ _) hMq.le
          _ = δmin / 2 := by field_simp [hMq.ne']
          _ < δmin := half_lt_self hδmin
      have hv1 : α • νp p₁ q ∈ ball (0 : Euc 3) (δv p₁) := by
        rw [mem_ball, dist_zero_right]
        exact (hnorm_lt hbd1).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hv1' : α • νp p₁ q ∈ ball (0 : Euc 3) δv' := by
        rw [mem_ball, dist_zero_right]; exact (hnorm_lt hbd1).trans_le (min_le_right _ _)
      have hv2 : α • νp p₂ q ∈ ball (0 : Euc 3) (δv p₂) := by
        rw [mem_ball, dist_zero_right]
        exact (hnorm_lt hbd2).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      obtain ⟨γ₁, γ₁', γ₁'', hg₁, hγ₁0, hγ₁'0, hγ₁1⟩ := hloc_geod p₁ _ hq1.2.2 _ hv1
      obtain ⟨γs, γs', γs'', hgs, hγs0, hγs'0, _⟩ := hgeod' _ hqy' _ hv1'
      obtain ⟨γ₂, γ₂', γ₂'', hg₂, hγ₂0, hγ₂'0, hγ₂1⟩ := hloc_geod p₂ _ hq2.2.2 _ hv2
      have hgs_big : IsGeodesicCurve (christoffel g (κp p₁)) (κp p₁).target γs γs' γs'' :=
        ⟨fun τ hτ => (hbr₁₂ (hgs.1 τ hτ)).1, hgs.2.1, hgs.2.2.1, hgs.2.2.2.1, hgs.2.2.2.2.1,
          hgs.2.2.2.2.2⟩
      have hΓ1_c1 : ∀ c a b, ContDiffOn ℝ 1 (fun z => christoffel g (κp p₁) z c a b)
          (κp p₁).target := fun c a b z hz =>
        ((analyticAt_christoffel g (chart_mem_atlas _ _) hz c a b).contDiffAt
          (n := 1)).contDiffWithinAt
      have hΓ2_c1 : ∀ c a b, ContDiffOn ℝ 1 (fun z => christoffel g (κp p₂) z c a b)
          (κp p₂).target := fun c a b z hz =>
        ((analyticAt_christoffel g (chart_mem_atlas _ _) hz c a b).contDiffAt
          (n := 1)).contDiffWithinAt
      have heq_1s := geodesic_unique (κp p₁).open_target hΓ1_c1 hgs_big hg₁
        (hγs0.trans hγ₁0.symm) (hγs'0.trans hγ₁'0.symm)
      have hmem2 : ∀ τ ∈ Icc (0 : ℝ) 1, (κp p₁).symm (γs τ) ∈ (κp p₂).source :=
        fun τ hτ => (hbr₁₂ (hgs.1 τ hτ)).2
      obtain ⟨γc', γc'', hgc, hγc'0⟩ := geodesic_chart_covariant g
        (chart_mem_atlas (Euc 3) (φ p₁)) (chart_mem_atlas (Euc 3) (φ p₂)) hgs_big hmem2
      have hν_tr : fderiv ℝ (κp p₂ ∘ (κp p₁).symm) (κp p₁ (φ q)) (α • νp p₁ q) = α • νp p₂ q := by
        rw [map_smul]; congr 1
        have hch := mfderiv_chart_comp_symm (chart_mem_atlas (Euc 3) (φ p₁))
          (chart_mem_atlas (Euc 3) (φ p₂)) ((κp p₁).map_source hq1.2.1)
          (by rw [(chartAt (Euc 3) (φ p₁)).left_inv hq1.2.1]; exact hq2.2.1)
          (νp p₁ q)
        rw [mfderiv_symm_comp_chart (chart_mem_atlas (Euc 3) (φ p₁)) hq1.2.1 (N q),
          (κp p₁).left_inv hq1.2.1] at hch
        exact hch.symm
      have heq_c2 := geodesic_unique (κp p₂).open_target hΓ2_c1 hgc hg₂
        (by change κp p₂ ((κp p₁).symm (γs 0)) = γ₂ 0
            rw [hγs0, hγ₂0, (κp p₁).left_inv hq1.2.1])
        (by rw [hγc'0, hγs0, hγs'0, hν_tr, hγ₂'0])
      have h1_eq := heq_c2 1 ⟨zero_le_one, le_rfl⟩
      simp only [Function.comp_apply, hγ₂1] at h1_eq
      dsimp only [locPsi, α]
      rw [← hγ₁1, ← heq_1s 1 ⟨zero_le_one, le_rfl⟩, ← h1_eq,
        (κp p₂).left_inv (hmem2 1 ⟨zero_le_one, le_rfl⟩)]
    choose Uq ηq hUq_op hqUq hηq_pos hηq_le hUq_eq using hstay
    obtain ⟨G, hG_cov⟩ := hK₁₂.elim_nhds_subcover' Uq
      fun q hq => (hUq_op q hq).mem_nhds (hqUq q hq)
    have hGne : G.Nonempty := by
      obtain ⟨q₀, hq₀⟩ := hKne
      obtain ⟨q, hq, _⟩ := mem_iUnion₂.mp (hG_cov hq₀)
      exact ⟨q, hq⟩
    set δ₂ : ℝ := min (δ₀ / 2) (G.inf' hGne fun q => ηq q.1 q.2)
    have hδ₂ : 0 < δ₂ := lt_min (half_pos hδ₀)
      ((Finset.lt_inf'_iff _).mpr fun q _ => hηq_pos q.1 q.2)
    refine ⟨δ₂, ⟨hδ₂, (min_le_left _ _).trans_lt (half_lt_self hδ₀)⟩, fun t ht s hs q hq => ?_⟩
    have hqK : q ∈ K₁₂ := ⟨subset_closure hq.1, subset_closure hq.2⟩
    obtain ⟨q₀, hq₀G, hqU⟩ := mem_iUnion₂.mp (hG_cov hqK)
    have hle : δ₂ ≤ ηq q₀.1 q₀.2 :=
      (min_le_right _ _).trans (Finset.inf'_le (fun q : K₁₂ => ηq q.1 q.2) hq₀G)
    exact hUq_eq q₀.1 q₀.2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      s ⟨by linarith [hs.1], by linarith [hs.2]⟩ q ⟨hqU, hqK⟩
  choose δ₂f hδ₂f hδ₂_eq using hagree_pair
  let pairs : Finset (S × S) := F ×ˢ F
  have hpairs_ne : pairs.Nonempty := hFne.product hFne
  set δa : ℝ := pairs.attach.inf' (Finset.attach_nonempty_iff.mpr hpairs_ne) fun x =>
    δ₂f x.1.1 (Finset.mem_product.mp x.2).1 x.1.2 (Finset.mem_product.mp x.2).2
  have hδa : 0 < δa := (Finset.lt_inf'_iff _).mpr fun x _ =>
    (hδ₂f x.1.1 (Finset.mem_product.mp x.2).1 x.1.2 (Finset.mem_product.mp x.2).2).1
  have hδa_lt : δa < δ₀ := by
    obtain ⟨p₀, hp₀⟩ := hFne
    exact (Finset.inf'_le _
      (Finset.mem_attach pairs ⟨(p₀, p₀), Finset.mk_mem_product hp₀ hp₀⟩)).trans_lt
      (hδ₂f p₀ hp₀ p₀ hp₀).2
  have hchoose_p : ∀ q : S, ∃ p ∈ F, q ∈ Vp p := fun q => by
    simpa using hF_cov (mem_univ q)
  choose pSel hpSelF hqpSel using hchoose_p
  let ψ : ℝ → ℝ → S → M := fun t s q =>
    if t ∈ Ioo (-δa) δa ∧ s ∈ Ioo (-δa) δa then locPsi (pSel q) t s q else φ q
  have hψ_eq : ∀ p ∈ F, ∀ t ∈ Ioo (-δa) δa, ∀ s ∈ Ioo (-δa) δa, ∀ q ∈ Vp p,
      ψ t s q = locPsi p t s q := by
    intro p hp t ht s hs q hq
    have hcond : t ∈ Ioo (-δa) δa ∧ s ∈ Ioo (-δa) δa := ⟨ht, hs⟩
    dsimp only [ψ]; rw [if_pos hcond]
    have hle : δa ≤ δ₂f (pSel q) (hpSelF q) p hp :=
      Finset.inf'_le
        (fun x : {x // x ∈ pairs} =>
          δ₂f x.1.1 (Finset.mem_product.mp x.2).1 x.1.2 (Finset.mem_product.mp x.2).2)
        (Finset.mem_attach pairs ⟨(pSel q, p), Finset.mk_mem_product (hpSelF q) hp⟩)
    exact hδ₂_eq (pSel q) (hpSelF q) p hp t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      s ⟨by linarith [hs.1], by linarith [hs.2]⟩ q ⟨hqpSel q, hq⟩
  -- Local real-analyticity of `(t, s, q) ↦ locPsi p t s q` on `(Ioo (-δa) δa)² ×ˢ Vp p`.
  have hlocPsi_an : ∀ p ∈ F, ∀ t₀ ∈ Ioo (-δa) δa, ∀ s₀ ∈ Ioo (-δa) δa, ∀ q₀ ∈ Vp p,
      ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 3) ω
        (fun x : (ℝ × ℝ) × S => locPsi p x.1.1 x.1.2 x.2) ((t₀, s₀), q₀) := by
    intro p hp t₀ ht₀ s₀ hs₀ q₀ hq₀
    have hqW : q₀ ∈ W p := hVp_cl p (subset_closure hq₀)
    have hle1 : δa ≤ δ₁p p := hδa_lt.le.trans (Finset.inf'_le δ₁p hp)
    have hv_mem : (t₀ * u q₀ + s₀ * w q₀) • νp p q₀ ∈ ball (0 : Euc 3) (δv p) :=
      hδ₁_mem p t₀ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
        s₀ ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩ q₀ hq₀
    have harg1 : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, Euc 3) ω
        (fun x : (ℝ × ℝ) × S => κp p (φ x.2)) ((t₀, s₀), q₀) :=
      ContMDiffAt.comp (f := Prod.snd) ((t₀, s₀), q₀)
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))
          hqW.2.1).comp q₀ (hφ.1 q₀)) contMDiffAt_snd
    have hν_cm : ContMDiffAt (𝓡 2) 𝓘(ℝ, Euc 3) ω (νp p) q₀ := by
      have han := analyticAt_normal_chart g hφ.1 hN (chart_mem_atlas (Euc 2) p)
        (chart_mem_atlas (Euc 3) (φ p)) ((ep p).map_source hqW.1)
        (by rw [(chartAt (Euc 2) p).left_inv hqW.1]; exact hqW.2.1)
      have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, Euc 3) ω
          (fun q => νp p ((ep p).symm (ep p q))) q₀ :=
        (han.contDiffAt.contMDiffAt).comp q₀
          (contMDiffAt_of_mem_maximalAtlas
            (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)) hqW.1)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(ep p).open_source.mem_nhds hqW.1] with q hq
      simp [(ep p).left_inv hq]
    have hcoef : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ω
        (fun x : (ℝ × ℝ) × S => x.1.1 * u x.2 + x.1.2 * w x.2) ((t₀, s₀), q₀) :=
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).mul ((hu q₀).comp _ contMDiffAt_snd)).add
        ((contMDiffAt_snd.comp _ contMDiffAt_fst).mul ((hw q₀).comp _ contMDiffAt_snd))
    have harg2 : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, Euc 3) ω
        (fun x : (ℝ × ℝ) × S => (x.1.1 * u x.2 + x.1.2 * w x.2) • νp p x.2) ((t₀, s₀), q₀) :=
      hcoef.smul (ContMDiffAt.comp (f := Prod.snd) ((t₀, s₀), q₀) hν_cm contMDiffAt_snd)
    have hexp_an := hloc_an p (κp p (φ q₀), (t₀ * u q₀ + s₀ * w q₀) • νp p q₀)
      ⟨hqW.2.2, hv_mem⟩
    have hexp_val_tgt : locExp p (κp p (φ q₀), (t₀ * u q₀ + s₀ * w q₀) • νp p q₀) ∈
        (κp p).target := by
      obtain ⟨γ, _, _, hg, _, _, h1⟩ := hloc_geod p _ hqW.2.2 _ hv_mem
      exact h1 ▸ hg.1 1 ⟨zero_le_one, le_rfl⟩
    have hsym_cm : ContMDiffAt 𝓘(ℝ, Euc 3) (𝓡 3) ω (κp p).symm
        (locExp p (κp p (φ q₀), (t₀ * u q₀ + s₀ * w q₀) • νp p q₀)) :=
      contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)) hexp_val_tgt
    have hexp_cm : ContMDiffAt 𝓘(ℝ, Euc 3 × Euc 3) 𝓘(ℝ, Euc 3) ω (locExp p)
        (κp p (φ q₀), (t₀ * u q₀ + s₀ * w q₀) • νp p q₀) := hexp_an.contDiffAt.contMDiffAt
    exact ContMDiffAt.comp _ hsym_cm
      (ContMDiffAt.comp _ hexp_cm (harg1.prodMk_space harg2))
  have hψ_cm : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 3) ω
      (fun x : (ℝ × ℝ) × S => ψ x.1.1 x.1.2 x.2)
      ((Ioo (-δa) δa ×ˢ Ioo (-δa) δa) ×ˢ univ) := by
    rintro ⟨⟨t₀, s₀⟩, q₀⟩ ⟨⟨ht₀, hs₀⟩, _⟩
    set p := pSel q₀
    have hopen : IsOpen ((Ioo (-δa) δa ×ˢ Ioo (-δa) δa) ×ˢ Vp p) :=
      (isOpen_Ioo.prod isOpen_Ioo).prod (hVp_open p)
    have hca := (hlocPsi_an p (hpSelF q₀) t₀ ht₀ s₀ hs₀ q₀ (hqpSel q₀)).congr_of_eventuallyEq
      (by filter_upwards [hopen.mem_nhds ⟨⟨ht₀, hs₀⟩, hqpSel q₀⟩] with x hx
          exact hψ_eq p (hpSelF q₀) x.1.1 hx.1.1 x.1.2 hx.1.2 x.2 hx.2)
    exact hca.contMDiffWithinAt
  have h0_mem : (0 : ℝ) ∈ Ioo (-δa) δa := ⟨by linarith, hδa⟩
  have hψ_zero : ∀ q : S, ψ 0 0 q = φ q := fun q => by
    rw [hψ_eq (pSel q) (hpSelF q) 0 h0_mem 0 h0_mem q (hqpSel q)]
    have hqW := hVp_cl (pSel q) (subset_closure (hqpSel q))
    simp only [locPsi, zero_mul, add_zero, zero_smul, hloc_zero (pSel q) _ hqW.2.2,
      (κp (pSel q)).left_inv hqW.2.1]
  have hψ_vel : ∀ (q : S) {σ₁ σ₂ : ℝ → ℝ} {a₁ a₂ : ℝ},
      σ₁ 0 = 0 → σ₂ 0 = 0 → HasDerivAt σ₁ a₁ 0 → HasDerivAt σ₂ a₂ 0 →
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => ψ (σ₁ t) (σ₂ t) q) 0 (1 : ℝ) =
        (a₁ * u q + a₂ * w q) • N q := by
    intro q σ₁ σ₂ a₁ a₂ hσ₁0 hσ₂0 hd₁ hd₂
    set p := pSel q
    have hqW := hVp_cl p (subset_closure (hqpSel q))
    let α : ℝ → ℝ := fun t => σ₁ t * u q + σ₂ t * w q
    have hα0 : α 0 = 0 := by simp [α, hσ₁0, hσ₂0]
    have hαd : HasDerivAt α (a₁ * u q + a₂ * w q) 0 :=
      (hd₁.mul_const (u q)).add (hd₂.mul_const (w q))
    let γe : ℝ → Euc 3 := fun τ => locExp p (κp p (φ q), τ • νp p q)
    have hγe0 : γe 0 = κp p (φ q) := by simp [γe, hloc_zero p _ hqW.2.2]
    have hγed : HasDerivAt γe (νp p q) 0 := hloc_der p _ hqW.2.2 (νp p q)
    have hcomp_e : HasDerivAt (γe ∘ α) ((a₁ * u q + a₂ * w q) • νp p q) 0 := by
      have hγed' : HasDerivAt γe (νp p q) (α 0) := by rwa [hα0]
      exact (hγed'.scomp (0 : ℝ) hαd)
    have hsym_d : MDifferentiableAt 𝓘(ℝ, Euc 3) (𝓡 3) (κp p).symm (κp p (φ q)) :=
      (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))
        ((κp p).map_source hqW.2.1)).mdifferentiableAt omega_ne_zero
    have hge_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc 3) (γe ∘ α) 0 :=
      hcomp_e.differentiableAt.mdifferentiableAt
    have hmf := mfderiv_comp (0 : ℝ) (by simpa [Function.comp, hα0, hγe0] using hsym_d) hge_md
    have hev : (fun t : ℝ => ψ (σ₁ t) (σ₂ t) q) =ᶠ[𝓝 0] ((κp p).symm ∘ (γe ∘ α)) := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), σ₁ t ∈ Ioo (-δa) δa :=
        hd₁.continuousAt.eventually (hσ₁0.symm ▸ isOpen_Ioo.mem_nhds h0_mem)
      have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), σ₂ t ∈ Ioo (-δa) δa :=
        hd₂.continuousAt.eventually (hσ₂0.symm ▸ isOpen_Ioo.mem_nhds h0_mem)
      filter_upwards [h1, h2] with t ht1 ht2
      exact hψ_eq p (hpSelF q) (σ₁ t) ht1 (σ₂ t) ht2 q (hqpSel q)
    have hfd_val : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc 3) (γe ∘ α) 0 (1 : ℝ) =
        (a₁ * u q + a₂ * w q) • νp p q := by
      have h0 : fderiv ℝ (γe ∘ α) 0 (1 : ℝ) = (a₁ * u q + a₂ * w q) • νp p q := by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
          using DFunLike.congr_fun hcomp_e.hasFDerivAt.fderiv (1 : ℝ)
      rw [mfderiv_eq_fderiv]; exact h0
    have hstep1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => ψ (σ₁ t) (σ₂ t) q) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) (κp p).symm (γe (α 0))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc 3) (γe ∘ α) 0 (1 : ℝ)) :=
      (DFunLike.congr_fun hev.mfderiv_eq (1 : ℝ)).trans (DFunLike.congr_fun hmf (1 : ℝ))
    have hstep2 : mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) (κp p).symm (γe (α 0))
          ((a₁ * u q + a₂ * w q) • νp p q) =
        (a₁ * u q + a₂ * w q) • N q := by
      have hsm : ∀ (y : Euc 3) (c : ℝ) (z : Euc 3),
          mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) (κp p).symm y (c • z) =
            c • mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) (κp p).symm y z :=
        fun y c z => (mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) (κp p).symm y).map_smul c z
      refine (hsm (γe (α 0)) (a₁ * u q + a₂ * w q) (νp p q)).trans
        (congrArg ((a₁ * u q + a₂ * w q) • ·) ?_)
      have h0 : γe (α 0) = κp p (φ q) := by rw [hα0, hγe0]
      have hpt0 : ∀ {y₁ y₂ : Euc 3}, y₁ = y₂ →
          mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) (κp p).symm y₁ (νp p q) =
          mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) (κp p).symm y₂ (νp p q) := by
        rintro y₁ _ rfl; rfl
      exact (hpt0 h0).trans
        (mfderiv_symm_comp_chart (chart_mem_atlas (Euc 3) (φ p)) hqW.2.1 (N q))
    exact hstep1.trans ((congrArg (mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) (κp p).symm (γe (α 0)))
      hfd_val).trans hstep2)
  -- Embedding stability: shrink `δ ∈ (0, δa]` so `ψ t s` is an immersion and injective on `S`.
  have himm_inj : ∃ δ ∈ Ioo (0 : ℝ) δa,
      ∀ t ∈ Ioo (-δ) δ, ∀ s ∈ Ioo (-δ) δ, IsAnalyticEmbedding (ψ t s) := by
    -- Step A: uniform local injectivity and immersion on a neighborhood of each `q₀ ∈ S`.
    have hloc_emb : ∀ q₀ : S, ∃ (Uq : Set S) (ηq : ℝ),
        IsOpen Uq ∧ q₀ ∈ Uq ∧ 0 < ηq ∧ ηq < δa ∧
        (∀ t ∈ Ioo (-ηq) ηq, ∀ s ∈ Ioo (-ηq) ηq, ∀ q ∈ Uq,
          Function.Injective (mfderiv (𝓡 2) (𝓡 3) (ψ t s) q)) ∧
        ∀ t ∈ Ioo (-ηq) ηq, ∀ s ∈ Ioo (-ηq) ηq, Set.InjOn (ψ t s) Uq := by
      intro q₀
      let e := chartAt (Euc 2) q₀
      let κ := chartAt (Euc 3) (φ q₀)
      let Ψ : (ℝ × ℝ) × Euc 2 → Euc 3 := fun r => κ (ψ r.1.1 r.1.2 (e.symm r.2))
      set x₀ : Euc 2 := e q₀
      have hx₀ : x₀ ∈ e.target := e.map_source (mem_chart_source _ q₀)
      have hΨ_cm : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Euc 2)) 𝓘(ℝ, Euc 3) ω
          Ψ ((0, 0), x₀) := by
        have h1 : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Euc 2))
            ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) ω
            (fun r : (ℝ × ℝ) × Euc 2 => (r.1, e.symm r.2)) ((0, 0), x₀) :=
          contMDiffAt_fst.prodMk
            (ContMDiffAt.comp (f := Prod.snd) ((0, 0), x₀)
              (contMDiffAt_symm_of_mem_maximalAtlas
                (IsManifold.subset_maximalAtlas (chart_mem_atlas _ q₀)) hx₀) contMDiffAt_snd)
        have h0_pt : (((0 : ℝ), (0 : ℝ)), e.symm x₀) ∈
            (Ioo (-δa) δa ×ˢ Ioo (-δa) δa) ×ˢ (univ : Set S) :=
          ⟨⟨h0_mem, h0_mem⟩, mem_univ _⟩
        have h2 := (hψ_cm.contMDiffAt
          (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds h0_pt)).comp ((0, 0), x₀) h1
        have hκ_cm : ContMDiffAt (𝓡 3) 𝓘(ℝ, Euc 3) ω κ (ψ 0 0 (e.symm x₀)) := by
          rw [e.left_inv (mem_chart_source _ q₀), hψ_zero q₀]
          exact contMDiffAt_of_mem_maximalAtlas
            (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)) (mem_chart_source _ _)
        exact ContMDiffAt.comp ((0, 0), x₀) hκ_cm h2
      let L₀ : Euc 2 →L[ℝ] Euc 3 := fderiv ℝ (fun x => Ψ ((0, 0), x)) x₀
      have hL₀_inj : Function.Injective L₀ := by
        intro v₁ v₂ hv
        have heq_fn : (fun x => Ψ ((0, 0), x)) = κ ∘ φ ∘ e.symm := by
          ext x; simp [Ψ, hψ_zero]
        have hmf_eq : ∀ v : Euc 2, L₀ v =
            mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (φ q₀)
              (mfderiv (𝓡 2) (𝓡 3) φ q₀
                (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e.symm x₀ v)) := by
          intro v
          have hxq : e.symm x₀ = q₀ := e.left_inv (mem_chart_source (Euc 2) q₀)
          have hκs : φ (e.symm x₀) ∈ κ.source := by
            rw [hxq]; exact mem_chart_source (Euc 3) (φ q₀)
          have hd_e : MDifferentiableAt 𝓘(ℝ, Euc 2) (𝓡 2) e.symm x₀ :=
            (contMDiffAt_symm_of_mem_maximalAtlas
              (IsManifold.subset_maximalAtlas (chart_mem_atlas (Euc 2) q₀)) hx₀).mdifferentiableAt
              omega_ne_zero
          have hd_φ : MDifferentiableAt (𝓡 2) (𝓡 3) φ (e.symm x₀) :=
            (hφ.1 (e.symm x₀)).mdifferentiableAt omega_ne_zero
          have hd_κ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Euc 3) κ (φ (e.symm x₀)) :=
            (contMDiffAt_of_mem_maximalAtlas
              (IsManifold.subset_maximalAtlas (chart_mem_atlas (Euc 3) (φ q₀)))
              hκs).mdifferentiableAt omega_ne_zero
          have hc1 := DFunLike.congr_fun (mfderiv_comp x₀ hd_κ (hd_φ.comp x₀ hd_e)) v
          have hc2 := DFunLike.congr_fun (mfderiv_comp x₀ hd_φ hd_e) v
          have hL0 : L₀ v = fderiv ℝ (κ ∘ φ ∘ e.symm) x₀ v :=
            DFunLike.congr_fun (congrArg (fun fn => fderiv ℝ fn x₀) heq_fn) v
          have hL1 : fderiv ℝ (κ ∘ φ ∘ e.symm) x₀ v =
              mfderiv 𝓘(ℝ, Euc 2) 𝓘(ℝ, Euc 3) (κ ∘ φ ∘ e.symm) x₀ v := by
            rw [mfderiv_eq_fderiv]; rfl
          let v' : Euc 2 := mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e.symm x₀ v
          have hpt : ∀ {p₁ p₂ : S}, p₁ = p₂ →
              mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (φ p₁) (mfderiv (𝓡 2) (𝓡 3) φ p₁ v') =
              mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (φ p₂) (mfderiv (𝓡 2) (𝓡 3) φ p₂ v') := by
            intro p₁ p₂ hp; cases hp; rfl
          exact hL0.trans (hL1.trans (hc1.trans
            ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (φ (e.symm x₀))) hc2).trans (hpt hxq))))
        have h1 := (hmf_eq v₁).symm.trans (hv.trans (hmf_eq v₂))
        have h2 : mfderiv (𝓡 2) (𝓡 3) φ q₀ (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e.symm x₀ v₁) =
            mfderiv (𝓡 2) (𝓡 3) φ q₀ (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e.symm x₀ v₂) := by
          have := congrArg (mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm (κ (φ q₀))) h1
          dsimp only [κ] at this
          rw [mfderiv_symm_comp_chart (chart_mem_atlas (Euc 3) (φ q₀))
              (mem_chart_source (Euc 3) (φ q₀)),
            mfderiv_symm_comp_chart (chart_mem_atlas (Euc 3) (φ q₀))
              (mem_chart_source (Euc 3) (φ q₀))] at this
          exact this
        have h3 := hφ.2.2 q₀ h2
        have := congrArg (mfderiv (𝓡 2) 𝓘(ℝ, Euc 2) e (e.symm x₀)) h3
        dsimp only [e] at this
        rw [mfderiv_chart_comp_self (chart_mem_atlas (Euc 2) q₀) hx₀,
          mfderiv_chart_comp_self (chart_mem_atlas (Euc 2) q₀) hx₀] at this
        exact this
      -- Positive lower bound `c₀ * ‖v‖ ≤ ‖L₀ v‖` from compactness of the unit sphere in `Euc 2`.
      have hsph_ne : (sphere (0 : Euc 2) 1).Nonempty :=
        ⟨EuclideanSpace.single 0 1, by simp⟩
      obtain ⟨v_min, hv_min, hmin⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_isMinOn hsph_ne
        L₀.continuous.norm.continuousOn
      set c₀ : ℝ := ‖L₀ v_min‖
      have hc₀ : 0 < c₀ := norm_pos_iff.mpr fun h0 => by
        have : v_min = 0 := hL₀_inj (by rw [h0, map_zero])
        have : ‖v_min‖ = 1 := by simpa using hv_min
        simp_all
      have hL₀_lb : ∀ v : Euc 2, c₀ * ‖v‖ ≤ ‖L₀ v‖ := fun v => by
        by_cases hv0 : v = 0
        · simp [hv0]
        · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          have hu_sph : (‖v‖⁻¹ • v) ∈ sphere (0 : Euc 2) 1 := by
            simp [norm_smul, inv_mul_cancel₀ hvn.ne']
          have hle0 : c₀ ≤ ‖L₀ (‖v‖⁻¹ • v)‖ := hmin hu_sph
          rw [map_smul, norm_smul, norm_inv, norm_norm] at hle0
          calc c₀ * ‖v‖ ≤ (‖v‖⁻¹ * ‖L₀ v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hle0 hvn.le
            _ = ‖L₀ v‖ := by rw [mul_comm (‖v‖⁻¹), mul_assoc, inv_mul_cancel₀ hvn.ne', mul_one]
      -- Continuity of `r ↦ fderiv ℝ (fun x => Ψ (r.1, x)) r.2` at `((0, 0), x₀)`.
      let dΨx : (ℝ × ℝ) × Euc 2 → (Euc 2 →L[ℝ] Euc 3) :=
        fun r => (fderiv ℝ Ψ r).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Euc 2))
      have hΨ_an : AnalyticAt ℝ Ψ ((0, 0), x₀) := by
        have hΨ_cm' : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × Euc 2) 𝓘(ℝ, Euc 3) ω Ψ ((0, 0), x₀) := by
          simp_rw +instances [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
          exact hΨ_cm
        exact hΨ_cm'.contDiffAt.analyticAt
      have hdΨ_c : ContinuousAt dΨx ((0, 0), x₀) :=
        ((ContinuousLinearMap.compL ℝ (Euc 2) ((ℝ × ℝ) × Euc 2) (Euc 3)).flip
          (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Euc 2))).continuous.continuousAt.comp
          (hΨ_an.fderiv.continuousAt)
      have hdΨ0 : dΨx ((0, 0), x₀) = L₀ := by
        have := (hΨ_an.differentiableAt.hasFDerivAt.comp x₀
          (hasFDerivAt_prodMk_right (0, 0) x₀)).fderiv
        exact this.symm
      have hev_all : ∀ᶠ r : (ℝ × ℝ) × Euc 2 in 𝓝 ((0, 0), x₀),
          AnalyticAt ℝ Ψ r ∧ ‖dΨx r - L₀‖ < c₀ / 2 ∧
          r.2 ∈ e.target ∧ ψ r.1.1 r.1.2 (e.symm r.2) ∈ κ.source := by
        have hcont_ψe : ContinuousAt (fun r : (ℝ × ℝ) × Euc 2 => ψ r.1.1 r.1.2 (e.symm r.2))
            ((0, 0), x₀) := by
          have h0_prod : (((0 : ℝ), (0 : ℝ)), q₀) ∈
              (Ioo (-δa) δa ×ˢ Ioo (-δa) δa) ×ˢ (univ : Set S) := ⟨⟨h0_mem, h0_mem⟩, mem_univ q₀⟩
          have h1 := hψ_cm.continuousOn.continuousAt
            (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds h0_prod)
          have h2 : ContinuousAt (fun r : (ℝ × ℝ) × Euc 2 => (r.1, e.symm r.2)) ((0, 0), x₀) :=
            continuousAt_fst.prodMk
              (ContinuousAt.comp (f := Prod.snd)
                (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx₀)) continuousAt_snd)
          have hxq : e.symm x₀ = q₀ := e.left_inv (mem_chart_source (Euc 2) q₀)
          have h1' : ContinuousAt (fun p : (ℝ × ℝ) × S => ψ p.1.1 p.1.2 p.2)
              ((0, 0), e.symm x₀) := by rw [hxq]; exact h1
          exact ContinuousAt.comp (g := fun p : (ℝ × ℝ) × S => ψ p.1.1 p.1.2 p.2)
            (f := fun r : (ℝ × ℝ) × Euc 2 => (r.1, e.symm r.2)) h1' h2
        have hdΨ_ev : ∀ᶠ r in 𝓝 (((0 : ℝ), (0 : ℝ)), x₀), ‖dΨx r - L₀‖ < c₀ / 2 :=
          hdΨ_c.preimage_mem_nhds
            ((isOpen_lt (continuous_sub_right L₀).norm continuous_const).mem_nhds
              (by rw [hdΨ0]; simp [hc₀]))
        have hκ_mem : ψ 0 0 (e.symm x₀) ∈ κ.source := by
          rw [e.left_inv (mem_chart_source (Euc 2) q₀), hψ_zero q₀]
          exact mem_chart_source (Euc 3) (φ q₀)
        exact Filter.inter_mem hΨ_an.eventually_analyticAt
          (Filter.inter_mem hdΨ_ev
            (Filter.inter_mem (continuousAt_snd.preimage_mem_nhds (e.open_target.mem_nhds hx₀))
              (hcont_ψe.preimage_mem_nhds (κ.open_source.mem_nhds hκ_mem))))
      obtain ⟨ρ, hρ, hρ_prop⟩ := Metric.eventually_nhds_iff.mp hev_all
      set ηq : ℝ := min ρ (δa / 2)
      have hηq : 0 < ηq := lt_min hρ (half_pos hδa)
      let Uq : Set S := e.source ∩ e ⁻¹' ball x₀ ηq
      have hprop' : ∀ t ∈ Ioo (-ηq) ηq, ∀ s ∈ Ioo (-ηq) ηq, ∀ x ∈ ball x₀ ηq,
          AnalyticAt ℝ Ψ ((t, s), x) ∧ ‖dΨx ((t, s), x) - L₀‖ < c₀ / 2 ∧
          x ∈ e.target ∧ ψ t s (e.symm x) ∈ κ.source := fun t ht s hs x hx => by
        refine hρ_prop ?_
        rw [Prod.dist_eq, Prod.dist_eq]
        exact max_lt (max_lt
          (by rw [Real.dist_eq, sub_zero]; exact (abs_lt.mpr ht).trans_le (min_le_left _ _))
          (by rw [Real.dist_eq, sub_zero]; exact (abs_lt.mpr hs).trans_le (min_le_left _ _)))
          ((mem_ball.mp hx).trans_le (min_le_left _ _))
      have hdiff_lb : ∀ t ∈ Ioo (-ηq) ηq, ∀ s ∈ Ioo (-ηq) ηq,
          ∀ x₁ ∈ ball x₀ ηq, ∀ x₂ ∈ ball x₀ ηq,
          (c₀ / 2) * ‖x₁ - x₂‖ ≤ ‖Ψ ((t, s), x₁) - Ψ ((t, s), x₂)‖ := by
        intro t ht s hs x₁ hx₁ x₂ hx₂
        let R_fn : Euc 2 → Euc 3 := fun x => Ψ ((t, s), x) - L₀ x
        have hRd : ∀ x ∈ ball x₀ ηq, HasFDerivAt R_fn (dΨx ((t, s), x) - L₀) x := fun x hx =>
          (((hprop' t ht s hs x hx).1.differentiableAt.hasFDerivAt.comp x
            (hasFDerivAt_prodMk_right (t, s) x)).sub L₀.hasFDerivAt)
        have hrem := (convex_ball x₀ ηq).norm_image_sub_le_of_norm_fderiv_le
          (fun x hx => (hRd x hx).differentiableAt)
          (fun x hx => by rw [(hRd x hx).fderiv]; exact (hprop' t ht s hs x hx).2.1.le) hx₂ hx₁
        have hsp : L₀ (x₁ - x₂) = (Ψ ((t, s), x₁) - Ψ ((t, s), x₂)) - (R_fn x₁ - R_fn x₂) := by
          simp [R_fn, map_sub]; abel
        have htri : ‖L₀ (x₁ - x₂)‖ ≤ ‖Ψ ((t, s), x₁) - Ψ ((t, s), x₂)‖ + ‖R_fn x₁ - R_fn x₂‖ := by
          rw [hsp]; exact norm_sub_le _ _
        linarith [hL₀_lb (x₁ - x₂)]
      refine ⟨Uq, ηq, e.isOpen_inter_preimage isOpen_ball,
        ⟨mem_chart_source _ q₀, mem_ball_self hηq⟩, hηq,
        (min_le_right _ _).trans_lt (half_lt_self hδa), ?_, ?_⟩
      · intro t ht s hs q hq v₁ v₂ hv
        have hpr := hprop' t ht s hs (e q) hq.2
        have hfd_x : HasFDerivAt (fun x => Ψ ((t, s), x)) (dΨx ((t, s), e q)) (e q) :=
          hpr.1.differentiableAt.hasFDerivAt.comp (e q) (hasFDerivAt_prodMk_right (t, s) (e q))
        have hdΨ_inj : Function.Injective (dΨx ((t, s), e q)) := fun u₁ u₂ hu => by
          by_contra hne
          have hup : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
          have h1 : ‖(dΨx ((t, s), e q) - L₀) (u₁ - u₂)‖ ≤ (c₀ / 2) * ‖u₁ - u₂‖ :=
            ((dΨx ((t, s), e q) - L₀).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hpr.2.1.le hup.le)
          have h2 : (dΨx ((t, s), e q) - L₀) (u₁ - u₂) = -(L₀ (u₁ - u₂)) := by
            simp [map_sub, hu]
          rw [h2, norm_neg] at h1
          have := hL₀_lb (u₁ - u₂)
          nlinarith
        have hta : t ∈ Ioo (-δa) δa :=
          ⟨by linarith [ht.1, min_le_right ρ (δa / 2)], by linarith [ht.2, min_le_right ρ (δa / 2)]⟩
        have hsa : s ∈ Ioo (-δa) δa :=
          ⟨by linarith [hs.1, min_le_right ρ (δa / 2)], by linarith [hs.2, min_le_right ρ (δa / 2)]⟩
        have hψ_md : MDifferentiableAt (𝓡 2) (𝓡 3) (ψ t s) q := by
          have htsq : ((t, s), q) ∈ (Ioo (-δa) δa ×ˢ Ioo (-δa) δa) ×ˢ (univ : Set S) :=
            ⟨⟨hta, hsa⟩, mem_univ q⟩
          have hc := (hψ_cm.contMDiffAt (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
            htsq)).comp q ((contMDiffAt_const (c := (t, s))).prodMk contMDiffAt_id)
          exact hc.mdifferentiableAt omega_ne_zero
        have hchain : ∀ u : Euc 2, dΨx ((t, s), e q) u =
            mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (ψ t s q)
              (mfderiv (𝓡 2) (𝓡 3) (ψ t s) q (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e.symm (e q) u)) := by
          intro u
          have hde := (contMDiffAt_symm_of_mem_maximalAtlas
            (IsManifold.subset_maximalAtlas (I := 𝓡 2)
              (chart_mem_atlas _ q₀)) hpr.2.2.1).mdifferentiableAt
            omega_ne_zero
          have hdκ := (contMDiffAt_of_mem_maximalAtlas
            (IsManifold.subset_maximalAtlas (I := 𝓡 3)
              (chart_mem_atlas _ _)) hpr.2.2.2).mdifferentiableAt omega_ne_zero
          have hdψ' : MDifferentiableAt (𝓡 2) (𝓡 3) (ψ t s) (e.symm (e q)) := by
            rwa [e.left_inv hq.1]
          have hdκ' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Euc 3) κ (ψ t s (e.symm (e q))) := by
            simpa only [e.left_inv hq.1] using hdκ
          have hc1 := DFunLike.congr_fun (mfderiv_comp (e q) hdκ' (hdψ'.comp (e q) hde)) u
          have hc2 := DFunLike.congr_fun (mfderiv_comp (e q) hdψ' hde) u
          have hL0 : dΨx ((t, s), e q) u = fderiv ℝ (κ ∘ ψ t s ∘ e.symm) (e q) u :=
            (DFunLike.congr_fun hfd_x.fderiv u).symm
          have hL1 : fderiv ℝ (κ ∘ ψ t s ∘ e.symm) (e q) u =
              mfderiv 𝓘(ℝ, Euc 2) 𝓘(ℝ, Euc 3) (κ ∘ ψ t s ∘ e.symm) (e q) u := by
            rw [mfderiv_eq_fderiv]; rfl
          let u' : Euc 2 := mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e.symm (e q) u
          have hpt : ∀ {p₁ p₂ : S}, p₁ = p₂ →
              mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (ψ t s p₁) (mfderiv (𝓡 2) (𝓡 3) (ψ t s) p₁ u') =
              mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (ψ t s p₂) (mfderiv (𝓡 2) (𝓡 3) (ψ t s) p₂ u') := by
            intro p₁ p₂ hp; cases hp; rfl
          exact hL0.trans (hL1.trans (hc1.trans
            ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (ψ t s (e.symm (e q)))) hc2).trans
              (hpt (e.left_inv hq.1)))))
        let u₁ := mfderiv (𝓡 2) 𝓘(ℝ, Euc 2) e q v₁
        let u₂ := mfderiv (𝓡 2) 𝓘(ℝ, Euc 2) e q v₂
        have hu12 : dΨx ((t, s), e q) u₁ = dΨx ((t, s), e q) u₂ := by
          rw [hchain u₁, hchain u₂,
            mfderiv_symm_comp_chart (chart_mem_atlas _ q₀) hq.1 v₁,
            mfderiv_symm_comp_chart (chart_mem_atlas _ q₀) hq.1 v₂, hv]
        have heq_u := hdΨ_inj hu12
        have := congrArg (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e.symm (e q)) heq_u
        dsimp only [u₁, u₂, e] at this
        rw [mfderiv_symm_comp_chart (chart_mem_atlas (Euc 2) q₀) hq.1,
          mfderiv_symm_comp_chart (chart_mem_atlas (Euc 2) q₀) hq.1] at this
        exact this
      · intro t ht s hs q₁ hq₁ q₂ hq₂ h12
        have hΨ12 : Ψ ((t, s), e q₁) = Ψ ((t, s), e q₂) := by
          simp [Ψ, e.left_inv hq₁.1, e.left_inv hq₂.1, h12]
        have hlb := hdiff_lb t ht s hs (e q₁) hq₁.2 (e q₂) hq₂.2
        rw [hΨ12, sub_self, norm_zero] at hlb
        have hn0 : ‖e q₁ - e q₂‖ = 0 := by nlinarith [norm_nonneg (e q₁ - e q₂)]
        exact e.injOn hq₁.1 hq₂.1 (sub_eq_zero.mp (norm_eq_zero.mp hn0))
    choose Uq ηq hUq_op hqUq hηq_pos hηq_lt hUq_imm hUq_inj using hloc_emb
    obtain ⟨E, hE_cov⟩ := isCompact_univ.elim_finite_subcover Uq hUq_op
      fun q _ => mem_iUnion.mpr ⟨q, hqUq q⟩
    have hEne : E.Nonempty := by
      obtain ⟨q₀⟩ := hSne
      obtain ⟨q, hq, _⟩ := mem_iUnion₂.mp (hE_cov (mem_univ q₀))
      exact ⟨q, hq⟩
    set η₀ : ℝ := E.inf' hEne ηq
    have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff _).mpr fun q _ => hηq_pos q
    have hη₀_lt : η₀ < δa := by
      obtain ⟨q₀, hq₀⟩ := hEne
      exact (Finset.inf'_le ηq hq₀).trans_lt (hηq_lt q₀)
    -- Step B: global injectivity on compact `S × S \ ⋃_{q ∈ E} (Uq q ×ˢ Uq q)`.
    let D_far : Set (S × S) := (⋃ q ∈ E, Uq q ×ˢ Uq q)ᶜ
    have hD_compact : IsCompact D_far :=
      (isOpen_biUnion fun q _ => (hUq_op q).prod (hUq_op q)).isClosed_compl.isCompact
    have hfar_sep : ∃ δ ∈ Ioo (0 : ℝ) η₀, ∀ t ∈ Ioo (-δ) δ, ∀ s ∈ Ioo (-δ) δ,
        ∀ x ∈ D_far, ψ t s x.1 ≠ ψ t s x.2 := by
      by_contra hno; push Not at hno
      have hseq : ∀ n : ℕ, ∃ t s : ℝ, ∃ x ∈ D_far,
          let r := η₀ / ((n + 2 : ℕ) : ℝ)
          t ∈ Ioo (-r) r ∧ s ∈ Ioo (-r) r ∧ ψ t s x.1 = ψ t s x.2 := fun n => by
        set r : ℝ := η₀ / ((n + 2 : ℕ) : ℝ)
        have hr : r ∈ Ioo (0 : ℝ) η₀ :=
          ⟨by positivity, div_lt_self hη₀ (by exact_mod_cast (by omega : 1 < n + 2))⟩
        obtain ⟨t, ht, s, hs, x, hx, heq⟩ := hno r hr
        exact ⟨t, s, x, hx, ht, hs, heq⟩
      choose tn sn xn hxn htn hsn heqn using hseq
      have : FirstCountableTopology S := ⟨fun p => by
        rw [← (chartAt (Euc 2) p).symm_map_nhds_eq (mem_chart_source (Euc 2) p)]
        infer_instance⟩
      obtain ⟨x₀, hx₀D, sub, hsub_mono, hsub_lim⟩ := hD_compact.tendsto_subseq hxn
      have h0_lim : ∀ {an : ℕ → ℝ},
          (∀ n, an n ∈ Ioo (-(η₀ / ((n + 2 : ℕ) : ℝ))) (η₀ / ((n + 2 : ℕ) : ℝ))) →
          Tendsto (an ∘ sub) atTop (𝓝 0) := fun {an} han => by
        rw [Metric.tendsto_atTop]; intro ε hε
        refine ⟨Nat.ceil (η₀ / ε), fun n hn => ?_⟩
        have hge : n ≤ sub n := hsub_mono.id_le n
        have hlt : η₀ / ((sub n + 2 : ℕ) : ℝ) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have hsn : n ≤ sub n := hsub_mono.id_le n
          have h1 : η₀ / ε < ((sub n + 2 : ℕ) : ℝ) :=
            lt_of_le_of_lt (Nat.le_ceil _)
              (by exact_mod_cast (by omega : Nat.ceil (η₀ / ε) < sub n + 2))
          rw [div_lt_iff₀ hε] at h1; linarith
        rw [Real.dist_eq, sub_zero, Function.comp_apply]
        exact (abs_lt.mpr (han (sub n))).trans hlt
      have ht_lim := h0_lim htn
      have hs_lim := h0_lim hsn
      have hcont_at : ∀ q : S,
          ContinuousAt (fun r : (ℝ × ℝ) × S => ψ r.1.1 r.1.2 r.2) ((0, 0), q) := fun q =>
        hψ_cm.continuousOn.continuousAt
          (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
            ⟨⟨h0_mem, h0_mem⟩, mem_univ q⟩)
      have hlim1 : Tendsto (fun n => ψ (tn (sub n)) (sn (sub n)) (xn (sub n)).1)
          atTop (𝓝 (φ x₀.1)) := by
        rw [← hψ_zero x₀.1]
        exact (hcont_at x₀.1).tendsto.comp
          ((ht_lim.prodMk_nhds hs_lim).prodMk_nhds
            (continuous_fst.continuousAt.tendsto.comp hsub_lim))
      have hlim2 : Tendsto (fun n => ψ (tn (sub n)) (sn (sub n)) (xn (sub n)).2)
          atTop (𝓝 (φ x₀.2)) := by
        rw [← hψ_zero x₀.2]
        exact (hcont_at x₀.2).tendsto.comp
          ((ht_lim.prodMk_nhds hs_lim).prodMk_nhds
            (continuous_snd.continuousAt.tendsto.comp hsub_lim))
      have hφeq : φ x₀.1 = φ x₀.2 :=
        tendsto_nhds_unique hlim1 (by simpa only [heqn] using hlim2)
      have hx_eq : x₀.1 = x₀.2 := hφ.2.1.injective hφeq
      obtain ⟨q, hqE, hqU⟩ := mem_iUnion₂.mp (hE_cov (mem_univ x₀.1))
      exact hx₀D (mem_iUnion₂.mpr ⟨q, hqE, hqU, hx_eq ▸ hqU⟩)
    obtain ⟨δ, ⟨hδ, hδη⟩, hfar⟩ := hfar_sep
    refine ⟨δ, ⟨hδ, hδη.trans hη₀_lt⟩, fun t ht s hs => ?_⟩
    have hta : t ∈ Ioo (-δa) δa := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsa : s ∈ Ioo (-δa) δa := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcm_ts : ContMDiff (𝓡 2) (𝓡 3) ω (ψ t s) := fun q => by
      have htsq : ((t, s), q) ∈ (Ioo (-δa) δa ×ˢ Ioo (-δa) δa) ×ˢ (univ : Set S) :=
        ⟨⟨hta, hsa⟩, mem_univ q⟩
      exact (hψ_cm.contMDiffAt (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
        htsq)).comp q ((contMDiffAt_const (c := (t, s))).prodMk contMDiffAt_id)
    have hinj_ts : Function.Injective (ψ t s) := fun q₁ q₂ h12 => by
      by_cases hmem : (q₁, q₂) ∈ ⋃ q ∈ E, Uq q ×ˢ Uq q
      · obtain ⟨q, hqE, hq₁, hq₂⟩ := mem_iUnion₂.mp hmem
        have hle : δ ≤ ηq q := hδη.le.trans (Finset.inf'_le ηq hqE)
        exact hUq_inj q t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          s ⟨by linarith [hs.1], by linarith [hs.2]⟩ hq₁ hq₂ h12
      · exact (hfar t ht s hs (q₁, q₂) hmem h12).elim
    have hemb_ts : Topology.IsEmbedding (ψ t s) :=
      (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        hcm_ts.continuous hinj_ts hcm_ts.continuous.isClosedMap).isEmbedding
    refine ⟨hcm_ts, hemb_ts, fun q => ?_⟩
    obtain ⟨q₀, hq₀E, hqU⟩ := mem_iUnion₂.mp (hE_cov (mem_univ q))
    have hle : δ ≤ ηq q₀ := hδη.le.trans (Finset.inf'_le ηq hq₀E)
    exact hUq_imm q₀ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      s ⟨by linarith [hs.1], by linarith [hs.2]⟩ q hqU
  obtain ⟨δ, ⟨hδ, hδ_lt⟩, hemb⟩ := himm_inj
  have hsub_dom : ((Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ×ˢ (univ : Set S)) ⊆
      (Ioo (-δa) δa ×ˢ Ioo (-δa) δa) ×ˢ univ :=
    fun q hq => ⟨⟨⟨by linarith [hq.1.1.1], by linarith [hq.1.1.2]⟩,
      ⟨by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩⟩, mem_univ _⟩
  exact ⟨δ, ψ, hδ, hψ_cm.mono hsub_dom, hψ_zero, hψ_vel, hemb⟩

/-! ## Section 5: Pullback Gram matrix, first variation density, and real-analyticity of `H_S` -/

private lemma pullbackGram_symm
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    (ψ : S → M) (e : OpenPartialHomeomorph S (Euc 2)) (x : Euc 2) (i j : Fin 2) :
    pullbackGram g ψ e x i j = pullbackGram g ψ e x j i :=
  g.symm _ _ _

private lemma det_fin2 (G : Matrix (Fin 2) (Fin 2) ℝ) :
    G.det = G 0 0 * G 1 1 - G 0 1 * G 1 0 :=
  Matrix.det_fin_two G

private lemma pullbackGram_det_pos
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {ψ : S → M} (hψ_d : MDifferentiable (𝓡 2) (𝓡 3) ψ)
    (hψ_imm : ∀ p : S, Function.Injective (mfderiv (𝓡 2) (𝓡 3) ψ p))
    {e : OpenPartialHomeomorph S (Euc 2)} (he : e ∈ atlas (Euc 2) S)
    {x : Euc 2} (hx : x ∈ e.target) :
    0 < (pullbackGram g ψ e x).det := by
  set G := pullbackGram g ψ e x
  have hpos_vec : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      0 < a ^ 2 * G 0 0 + 2 * a * b * G 0 1 + b ^ 2 * G 1 1 := by
    intro a b hab
    let v : Euc 2 := a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1
    have hv : v ≠ 0 := by
      intro h0
      rcases hab with ha | hb
      · exact ha (by simpa [v, PiLp.single_apply] using congrArg (fun w => w.ofLp 0) h0)
      · exact hb (by simpa [v, PiLp.single_apply] using congrArg (fun w => w.ofLp 1) h0)
    have hde : MDifferentiableAt 𝓘(ℝ, Euc 2) (𝓡 2) e.symm x :=
      (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas he) hx).mdifferentiableAt
        omega_ne_zero
    have hdv : mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e.symm) x v ≠ 0 := by
      intro h0
      have hcv : mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e.symm) x v =
          mfderiv (𝓡 2) (𝓡 3) ψ (e.symm x) (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e.symm x v) :=
        DFunLike.congr_fun (mfderiv_comp x (hψ_d (e.symm x)) hde) v
      rw [h0] at hcv
      have h1 : mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e.symm x v = 0 :=
        hψ_imm (e.symm x) (by rw [← hcv, map_zero])
      have := mfderiv_chart_comp_self he hx v
      rw [h1, map_zero] at this; exact hv this.symm
    have hp := g.pos (ψ (e.symm x)) _ hdv
    have hexp : g.inner (ψ (e.symm x)) (mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e.symm) x v)
          (mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e.symm) x v) =
        a ^ 2 * G 0 0 + 2 * a * b * G 0 1 + b ^ 2 * G 1 1 := by
      have h10 : G 1 0 = G 0 1 := pullbackGram_symm g ψ e x 1 0
      let L : Euc 2 →L[ℝ] Euc 3 := mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e.symm) x
      have hLv : mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e.symm) x v =
          ∑ i : Fin 2, (![a, b] i) •
            mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e.symm) x (EuclideanSpace.single i 1) := by
        change L (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1) =
          ∑ i : Fin 2, (![a, b] i) • L (EuclideanSpace.single i 1)
        simp [Fin.sum_univ_two]
      rw [hLv, inner_sum_sum]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      change G 0 0 * a * a + G 0 1 * a * b + (G 1 0 * b * a + G 1 1 * b * b) = _
      rw [h10]; ring
    rwa [hexp] at hp
  have h00 : 0 < G 0 0 := by simpa using hpos_vec 1 0 (Or.inl one_ne_zero)
  have hdisc := hpos_vec (-G 0 1) (G 0 0) (Or.inr h00.ne')
  rw [det_fin2]; dsimp only [G] at h00 hdisc ⊢
  rw [pullbackGram_symm g ψ e x 1 0]
  have : (-G 0 1) ^ 2 * G 0 0 + 2 * (-G 0 1) * G 0 0 * G 0 1 + G 0 0 ^ 2 * G 1 1 =
      G 0 0 * (G 0 0 * G 1 1 - G 0 1 * G 0 1) := by ring
  nlinarith

private lemma pullbackGram_change
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {ψ : S → M} (hψ : MDifferentiable (𝓡 2) (𝓡 3) ψ)
    {e₁ e₂ : OpenPartialHomeomorph S (Euc 2)}
    (he₁ : e₁ ∈ atlas (Euc 2) S) (he₂ : e₂ ∈ atlas (Euc 2) S)
    {x : Euc 2} (hx₁ : x ∈ e₁.target) (hx₂ : e₁.symm x ∈ e₂.source) :
    (pullbackGram g ψ e₁ x).det =
      (fderiv ℝ (e₂ ∘ e₁.symm) x).det ^ 2 * (pullbackGram g ψ e₂ (e₂ (e₁.symm x))).det := by
  let τ : Euc 2 → Euc 2 := e₂ ∘ e₁.symm
  let J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun k i => (fderiv ℝ τ x (EuclideanSpace.single i 1)).ofLp k
  have hG_eq : pullbackGram g ψ e₁ x =
      J.transpose * pullbackGram g ψ e₂ (τ x) * J := by
    ext i j
    have hvec : ∀ l : Fin 2,
        mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e₁.symm) x (EuclideanSpace.single l 1) =
          ∑ k : Fin 2, J k l •
            mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e₂.symm) (τ x) (EuclideanSpace.single k 1) := by
      intro l
      have hde1 := (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓡 2) he₁) hx₁).mdifferentiableAt omega_ne_zero
      have hde2 := (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓡 2) he₂)
        (e₂.map_source hx₂)).mdifferentiableAt omega_ne_zero
      have h1 := mfderiv_chart_comp_symm he₁ he₂ hx₁ hx₂ (EuclideanSpace.single l 1)
      have h2 := mfderiv_symm_comp_chart he₂ hx₂
        (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e₁.symm x (EuclideanSpace.single l 1))
      rw [h1] at h2
      have hc1 := DFunLike.congr_fun (mfderiv_comp x (hψ (e₁.symm x)) hde1)
        (EuclideanSpace.single l 1)
      have hc2 : ∀ k, mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e₂.symm) (τ x) (EuclideanSpace.single k 1) =
          mfderiv (𝓡 2) (𝓡 3) ψ (e₁.symm x)
            (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e₂.symm (τ x) (EuclideanSpace.single k 1)) := fun k => by
        have h0 : mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e₂.symm) (τ x) (EuclideanSpace.single k 1) =
            mfderiv (𝓡 2) (𝓡 3) ψ (e₂.symm (τ x))
              (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e₂.symm (τ x) (EuclideanSpace.single k 1)) :=
          DFunLike.congr_fun (mfderiv_comp (τ x) (hψ (e₂.symm (τ x))) hde2)
            (EuclideanSpace.single k 1)
        have h2e : e₂.symm (τ x) = e₁.symm x := e₂.left_inv hx₂
        rwa [h2e] at h0
      have hc1' : mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e₁.symm) x (EuclideanSpace.single l 1) =
          mfderiv (𝓡 2) (𝓡 3) ψ (e₁.symm x)
            (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e₁.symm x (EuclideanSpace.single l 1)) := hc1
      rw [hc1', ← h2]
      let L2 : Euc 2 →L[ℝ] Euc 3 :=
        (mfderiv (𝓡 2) (𝓡 3) ψ (e₁.symm x)).comp (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e₂.symm (τ x))
      have hexp : L2 (fderiv ℝ τ x (EuclideanSpace.single l 1)) =
          ∑ k : Fin 2, J k l • L2 (EuclideanSpace.single k 1) := by
        conv_lhs => rw [euc_expand (fderiv ℝ τ x (EuclideanSpace.single l 1))]
        simp only [map_sum, map_smul, J, Matrix.of_apply]
      have hexp' : mfderiv (𝓡 2) (𝓡 3) ψ (e₁.symm x)
            (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e₂.symm (τ x)
              (fderiv ℝ (e₂ ∘ e₁.symm) x (EuclideanSpace.single l 1))) =
          ∑ k : Fin 2, J k l •
            mfderiv (𝓡 2) (𝓡 3) ψ (e₁.symm x)
              (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e₂.symm (τ x) (EuclideanSpace.single k 1)) := hexp
      exact hexp'.trans
        (Finset.sum_congr rfl fun k _ => (congrArg (J k l • ·) (hc2 k)).symm)
    have hbil : pullbackGram g ψ e₁ x i j =
        ∑ k : Fin 2, ∑ l : Fin 2, J k i * pullbackGram g ψ e₂ (τ x) k l * J l j := by
      unfold pullbackGram; simp only [Matrix.of_apply]
      rw [hvec i, hvec j]
      refine (inner_sum_sum g (ψ (e₁.symm x)) (fun k => J k i) _ (fun l => J l j) _).trans
        (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_)
      have h2e : e₂.symm (τ x) = e₁.symm x := e₂.left_inv hx₂
      let wk : Euc 3 := mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e₂.symm) (τ x) (EuclideanSpace.single k 1)
      let wl : Euc 3 := mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e₂.symm) (τ x) (EuclideanSpace.single l 1)
      change g.inner (ψ (e₁.symm x)) wk wl * J k i * J l j =
        J k i * (g.inner (ψ (e₂.symm (τ x))) wk wl) * J l j
      rw [h2e]; ring
    rw [hbil]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hJ_det : J.det = (fderiv ℝ τ x).det := by
    let b : Module.Basis (Fin 2) ℝ (Euc 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hmat : LinearMap.toMatrix b b (fderiv ℝ τ x).toLinearMap = J := by
      ext k i
      simp [LinearMap.toMatrix_apply, b, J]
    rw [← hmat, LinearMap.det_toMatrix]
  rw [hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hJ_det]
  dsimp only [τ, Function.comp_apply]; ring

private lemma pullbackGram_eq_in_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {ψ : S → M} (hψ : MDifferentiable (𝓡 2) (𝓡 3) ψ)
    {e : OpenPartialHomeomorph S (Euc 2)} (he : e ∈ atlas (Euc 2) S)
    {κ : OpenPartialHomeomorph M (Euc 3)} (hκ : κ ∈ atlas (Euc 3) M)
    {x : Euc 2} (hx : x ∈ e.target) (hψx : ψ (e.symm x) ∈ κ.source) (i j : Fin 2) :
    pullbackGram g ψ e x i j =
      ∑ a : Fin 3, ∑ b : Fin 3,
        metricMatrix g κ (κ (ψ (e.symm x))) a b *
          (fderiv ℝ (κ ∘ ψ ∘ e.symm) x (EuclideanSpace.single i 1)).ofLp a *
          (fderiv ℝ (κ ∘ ψ ∘ e.symm) x (EuclideanSpace.single j 1)).ofLp b := by
  have hd_ψe : MDifferentiableAt 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e.symm) x :=
    (hψ (e.symm x)).comp x ((contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he) hx).mdifferentiableAt omega_ne_zero)
  have hd_κ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Euc 3) κ (ψ (e.symm x)) :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hκ) hψx).mdifferentiableAt
      omega_ne_zero
  have hvec : ∀ l : Fin 2,
      mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm (κ (ψ (e.symm x)))
        (fderiv ℝ (κ ∘ ψ ∘ e.symm) x (EuclideanSpace.single l 1)) =
      mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e.symm) x (EuclideanSpace.single l 1) := fun l => by
    have hc := DFunLike.congr_fun (mfderiv_comp x hd_κ hd_ψe) (EuclideanSpace.single l 1)
    rw [mfderiv_eq_fderiv] at hc
    have hc' : fderiv ℝ (κ ∘ ψ ∘ e.symm) x (EuclideanSpace.single l 1) =
        mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (ψ (e.symm x))
          (mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e.symm) x (EuclideanSpace.single l 1)) := hc
    rw [hc']
    exact mfderiv_symm_comp_chart hκ hψx _
  have heq := inner_eq_metricMatrix g hκ (κ.map_source hψx)
    (fderiv ℝ (κ ∘ ψ ∘ e.symm) x (EuclideanSpace.single i 1))
    (fderiv ℝ (κ ∘ ψ ∘ e.symm) x (EuclideanSpace.single j 1))
  rw [hvec i, hvec j, κ.left_inv hψx] at heq
  exact heq

private noncomputable def localMeanCurv
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    (φ : S → M) (N : ∀ p : S, TangentSpace (𝓡 3) (φ p))
    (e : OpenPartialHomeomorph S (Euc 2)) (κ : OpenPartialHomeomorph M (Euc 3))
    (x : Euc 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
    (pullbackGram g φ e x)⁻¹ i j * secondFundForm g φ N e κ x i j

private lemma hasDerivAt_sqrt_det_fin2 {G : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {G' : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < (G 0).det) (hsym : G 0 1 0 = G 0 0 1)
    (hd : ∀ i j : Fin 2, HasDerivAt (fun τ => G τ i j) (G' i j) 0) :
    HasDerivAt (fun τ => Real.sqrt (G τ).det)
      ((1 / 2 : ℝ) * Real.sqrt (G 0).det * ∑ i : Fin 2, ∑ j : Fin 2, (G 0)⁻¹ i j * G' i j) 0 := by
  have hdd : HasDerivAt (fun τ => (G τ).det)
      (G' 0 0 * G 0 1 1 + G 0 0 0 * G' 1 1 - (G' 0 1 * G 0 1 0 + G 0 0 1 * G' 1 0)) 0 := by
    simp_rw [det_fin2]
    exact ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0))
  refine (hdd.sqrt hpos.ne').congr_deriv ?_
  have hs0 : Real.sqrt (G 0).det ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd0 : (G 0).det ≠ 0 := hpos.ne'
  have hsq : Real.sqrt (G 0).det * Real.sqrt (G 0).det = (G 0).det := Real.mul_self_sqrt hpos.le
  have htr : (∑ i : Fin 2, ∑ j : Fin 2, (G 0)⁻¹ i j * G' i j) =
      ((G 0).det)⁻¹ *
        (G 0 1 1 * G' 0 0 - G 0 0 1 * G' 0 1 - G 0 1 0 * G' 1 0 + G 0 0 0 * G' 1 1) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
    simp [Fin.sum_univ_two]; ring
  rw [htr]
  set d := (G 0).det
  set sr := Real.sqrt d
  set num := G 0 1 1 * G' 0 0 - G 0 0 1 * G' 0 1 - G 0 1 0 * G' 1 0 + G 0 0 0 * G' 1 1
  have hnum : G' 0 0 * G 0 1 1 + G 0 0 0 * G' 1 1 -
      (G' 0 1 * G 0 1 0 + G 0 0 1 * G' 1 0) = num := by dsimp only [num]; rw [hsym]; ring
  rw [hnum]
  calc num / (2 * sr) = (num * sr) / (2 * (sr * sr)) := by field_simp [hs0]
    _ = (num * sr) / (2 * d) := by rw [hsq]
    _ = 1 / 2 * sr * (d⁻¹ * num) := by field_simp [hd0]

/-- Pure finite-sum Christoffel cancellation in the covariant first variation of the induced
Riemannian metric. -/
private lemma covariant_first_var_algebra
    (gmat : Fin 3 → Fin 3 → ℝ) (hsym : ∀ a b, gmat a b = gmat b a)
    (dg : Fin 3 → Fin 3 → Fin 3 → ℝ) (hdg_sym : ∀ a b c, dg a b c = dg b a c)
    (v : Fin 3 → ℝ) (dΦ : Fin 2 → Fin 3 → ℝ) (dν : Fin 2 → Fin 3 → ℝ)
    (ddΦ : Fin 2 → Fin 2 → Fin 3 → ℝ) (II : Fin 2 → Fin 2 → ℝ)
    (horth_der : ∀ k l : Fin 2,
      (∑ a, ∑ b, gmat a b * dν k a * dΦ l b) =
        -((∑ a, ∑ b, (∑ c, dg a b c * dΦ k c) * v a * dΦ l b) +
          (∑ a, ∑ b, gmat a b * v a * ddΦ k l b)))
    (hII_exp : ∀ k l : Fin 2, II k l =
      (∑ a, ∑ b, gmat a b * v a * ddΦ k l b) +
        (1 / 2 : ℝ) * ∑ a, ∑ b, ∑ c,
          (dg b c a + dg a c b - dg a b c) * dΦ k a * dΦ l b * v c)
    (i j : Fin 2) :
    (∑ a, ∑ b, (∑ c, dg a b c * v c) * dΦ i a * dΦ j b) +
      (∑ a, ∑ b, gmat a b * dν i a * dΦ j b) +
      (∑ a, ∑ b, gmat a b * dΦ i a * dν j b) =
      -(II i j + II j i) := by
  have hswap3 : (∑ a, ∑ b, gmat a b * dΦ i a * dν j b) =
      ∑ a, ∑ b, gmat a b * dν j a * dΦ i b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hsym b a]; ring
  rw [hswap3, horth_der i j, horth_der j i, hII_exp i j, hII_exp j i]
  have hr1 : (∑ a, ∑ b, (∑ c, dg a b c * dΦ i c) * v a * dΦ j b) =
      ∑ a, ∑ b, ∑ c, dg b c a * dΦ i a * dΦ j b * v c := by
    simp_rw [Finset.sum_mul]
    calc (∑ c, ∑ b, ∑ a, dg c b a * dΦ i a * v c * dΦ j b)
        = ∑ b, ∑ c, ∑ a, dg c b a * dΦ i a * v c * dΦ j b := Finset.sum_comm
      _ = ∑ b, ∑ a, ∑ c, dg b c a * dΦ i a * dΦ j b * v c :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by
              rw [hdg_sym c b a]; ring)
      _ = _ := Finset.sum_comm
  have hr2 : (∑ a, ∑ b, (∑ c, dg a b c * dΦ j c) * v a * dΦ i b) =
      ∑ a, ∑ b, ∑ c, dg a c b * dΦ i a * dΦ j b * v c := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      rw [hdg_sym c a b]; ring
  have hr3 : (∑ a, ∑ b, ∑ c, (dg b c a + dg a c b - dg a b c) * dΦ j a * dΦ i b * v c) =
      ∑ a, ∑ b, ∑ c, (dg b c a + dg a c b - dg a b c) * dΦ i a * dΦ j b * v c := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by rw [hdg_sym b a c]; ring
  rw [hr1, hr2, hr3]
  have hsp3 : (∑ a, ∑ b, ∑ c, (dg b c a + dg a c b - dg a b c) * dΦ i a * dΦ j b * v c) =
      (∑ a, ∑ b, ∑ c, dg b c a * dΦ i a * dΦ j b * v c) +
      (∑ a, ∑ b, ∑ c, dg a c b * dΦ i a * dΦ j b * v c) -
      (∑ a, ∑ b, (∑ c, dg a b c * v c) * dΦ i a * dΦ j b) := by
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1; simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [hsp3]; ring

private lemma hasDerivAt_area_density
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {φ : S → M} (hφ : IsAnalyticEmbedding φ)
    {N : ∀ p : S, TangentSpace (𝓡 3) (φ p)} (hN : IsUnitNormalField g φ N)
    {u : S → ℝ} (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ω u)
    {δ : ℝ} (hδ : 0 < δ) {Ψ : ℝ → S → M}
    (hΨ_cm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ω (Function.uncurry Ψ)
      (Ioo (-δ) δ ×ˢ univ))
    (hΨ0 : ∀ p : S, Ψ 0 p = φ p)
    (hΨv : ∀ p : S, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => Ψ τ p) 0 (1 : ℝ) = u p • N p)
    {e : OpenPartialHomeomorph S (Euc 2)} (he : e ∈ atlas (Euc 2) S)
    {κ : OpenPartialHomeomorph M (Euc 3)} (hκ : κ ∈ atlas (Euc 3) M)
    {x₀ : Euc 2} (hx₀ : x₀ ∈ e.target) (hφx₀ : φ (e.symm x₀) ∈ κ.source) :
    HasDerivAt (fun τ : ℝ => Real.sqrt (pullbackGram g (Ψ τ) e x₀).det)
      (-2 * u (e.symm x₀) * localMeanCurv g φ N e κ x₀ *
        Real.sqrt (pullbackGram g φ e x₀).det) 0 := by
  let F : ℝ × Euc 2 → Euc 3 := fun r => κ (Ψ r.1 (e.symm r.2))
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hF_an : AnalyticAt ℝ F (0, x₀) := by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ω
        (fun r : ℝ × Euc 2 => (r.1, e.symm r.2)) (0, x₀) :=
      contMDiffAt_fst.prodMk ((contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas he) hx₀).comp _ contMDiffAt_snd)
    have h2 := (hΨ_cm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨h0δ, mem_univ (e.symm x₀)⟩)).comp (0, x₀) h1
    have hκc : ContMDiffAt (𝓡 3) 𝓘(ℝ, Euc 3) ω κ (Ψ 0 (e.symm x₀)) := by
      rw [hΨ0]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hκ) hφx₀
    have hFc : ContMDiffAt 𝓘(ℝ, ℝ × Euc 2) 𝓘(ℝ, Euc 3) ω F (0, x₀) :=
      contMDiffAt_prod_dom (ContMDiffAt.comp (0, x₀) hκc h2)
    exact hFc.contDiffAt.analyticAt
  let Φ : Euc 2 → Euc 3 := κ ∘ φ ∘ e.symm
  let ν : Euc 2 → Euc 3 := fun x => mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (φ (e.symm x)) (N (e.symm x))
  let ue : Euc 2 → ℝ := u ∘ e.symm
  have hν_an : AnalyticAt ℝ ν x₀ := analyticAt_normal_chart g hφ.1 hN he hκ hx₀ hφx₀
  have hue_an : AnalyticAt ℝ ue x₀ :=
    ((hu (e.symm x₀)).comp x₀ (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he) hx₀)).contDiffAt.analyticAt
  have hΦ_an : AnalyticAt ℝ Φ x₀ := by
    have : Φ = fun x => F (0, x) := by ext x; simp [F, Φ, hΨ0]
    rw [this]; exact hF_an.comp (analyticAt_const.prod analyticAt_id)
  -- Time derivative `∂_τ F(0, x) = ue x • ν x` near `x₀`.
  have hdF_τ : ∀ᶠ x in 𝓝 x₀, HasDerivAt (fun τ => F (τ, x)) (ue x • ν x) 0 := by
    have hcont_φe : ContinuousAt (φ ∘ e.symm) x₀ :=
      hφ.1.continuous.continuousAt.comp
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx₀))
    filter_upwards [e.open_target.mem_nhds hx₀,
      hcont_φe.preimage_mem_nhds (κ.open_source.mem_nhds hφx₀)] with x _ hxκ
    have hdΨ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => Ψ τ (e.symm x)) 0 :=
      ((hΨ_cm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨h0δ, mem_univ (e.symm x)⟩)).comp (0 : ℝ)
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt omega_ne_zero
    have hdκ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Euc 3) κ (Ψ 0 (e.symm x)) := by
      rw [hΨ0]; exact (contMDiffAt_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas hκ) hxκ).mdifferentiableAt omega_ne_zero
    have hc : fderiv ℝ (fun τ => F (τ, x)) 0 (1 : ℝ) =
        mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (Ψ 0 (e.symm x))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => Ψ τ (e.symm x)) 0 (1 : ℝ)) := by
      have h0 := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hdκ hdΨ) (1 : ℝ)
      rwa [mfderiv_eq_fderiv] at h0
    rw [hΨv (e.symm x), hΨ0, map_smul] at hc
    have hdiff : DifferentiableAt ℝ (fun τ => F (τ, x)) 0 :=
      (hdκ.comp (0 : ℝ) hdΨ).differentiableAt
    exact (hdiff.hasFDerivAt.hasDerivAt).congr_deriv hc
  -- Mixed second derivative `∂_τ (∂_i F^a)(0, x₀) = ∂_i (ue * ν^a)(x₀)` via `isSymmSndFDerivAt`.
  let dF (τ : ℝ) (x : Euc 2) (i : Fin 2) (a : Fin 3) : ℝ :=
    (fderiv ℝ (fun z => F (τ, z)) x (EuclideanSpace.single i 1)).ofLp a
  let dΦ (x : Euc 2) (i : Fin 2) (a : Fin 3) : ℝ :=
    fderiv ℝ (fun z => (Φ z).ofLp a) x (EuclideanSpace.single i 1)
  have hdΦ_eq : ∀ x, AnalyticAt ℝ Φ x → ∀ i a,
      dΦ x i a = (fderiv ℝ Φ x (EuclideanSpace.single i 1)).ofLp a := fun x han i a => by
    let pr : Euc 3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj a).comp (eucToVec 3).toContinuousLinearMap
    exact DFunLike.congr_fun (pr.hasFDerivAt.comp x han.differentiableAt.hasFDerivAt).fderiv
      (EuclideanSpace.single i 1)
  have hmixed : ∀ (i : Fin 2) (a : Fin 3),
      HasDerivAt (fun τ => dF τ x₀ i a)
        (fderiv ℝ ue x₀ (EuclideanSpace.single i 1) * (ν x₀).ofLp a +
          ue x₀ * fderiv ℝ (fun z => (ν z).ofLp a) x₀ (EuclideanSpace.single i 1)) 0 := by
    intro i a
    let pr : Euc 3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj a).comp (eucToVec 3).toContinuousLinearMap
    let Fa : ℝ × Euc 2 → ℝ := pr ∘ F
    have hFa_an : AnalyticAt ℝ Fa (0, x₀) := (pr.analyticAt _).comp hF_an
    have hsym := hFa_an.contDiffAt.isSymmSndFDerivAt_of_omega
    let ei : ℝ × Euc 2 := (0, EuclideanSpace.single i 1)
    let et : ℝ × Euc 2 := (1, 0)
    have h1 : HasDerivAt (fun τ => fderiv ℝ Fa (τ, x₀) ei)
        (fderiv ℝ (fderiv ℝ Fa) (0, x₀) et ei) 0 := by
      have hap := (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp (0, x₀)
        hFa_an.fderiv.differentiableAt.hasFDerivAt
      exact hap.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x₀))
    have hev1 : (fun τ => dF τ x₀ i a) =ᶠ[𝓝 0] fun τ => fderiv ℝ Fa (τ, x₀) ei := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
        hF_an.eventually_analyticAt] with τ hτ
      have hfa : AnalyticAt ℝ Fa (τ, x₀) := (pr.analyticAt _).comp hτ
      have hc1 := (hfa.differentiableAt.hasFDerivAt.comp x₀
        (hasFDerivAt_prodMk_right τ x₀)).fderiv
      have hFx_fd : HasFDerivAt (fun z : Euc 2 => F (τ, z))
          ((fderiv ℝ F (τ, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Euc 2))) x₀ :=
        hτ.differentiableAt.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right τ x₀)
      have hc2 := (HasFDerivAt.comp (g := pr) x₀ pr.hasFDerivAt
        hFx_fd.differentiableAt.hasFDerivAt).fderiv
      have heq_i := DFunLike.congr_fun (hc2.symm.trans hc1) (EuclideanSpace.single i 1)
      simpa only [dF, ei, pr, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, eucToVec_apply,
        ContinuousLinearMap.inr_apply] using heq_i
    have h2 : fderiv ℝ (fderiv ℝ Fa) (0, x₀) ei et =
        fderiv ℝ (fun x => ue x * (ν x).ofLp a) x₀ (EuclideanSpace.single i 1) := by
      have hev2 : (fun x => fderiv ℝ Fa (0, x) et) =ᶠ[𝓝 x₀] fun x => ue x * (ν x).ofLp a := by
        filter_upwards [hdF_τ, (continuous_const.prodMk continuous_id).continuousAt.eventually
          hFa_an.eventually_analyticAt] with x hdx hxa
        have hda : HasDerivAt (fun τ => Fa (τ, x)) (ue x * (ν x).ofLp a) 0 :=
          pr.hasFDerivAt.comp_hasDerivAt 0 hdx
        have hdb : HasDerivAt (fun τ => Fa (τ, x)) (fderiv ℝ Fa (0, x) et) 0 :=
          hxa.differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
        exact hdb.unique hda
      have hfd_et := ((ContinuousLinearMap.apply ℝ ℝ et).hasFDerivAt.comp (0, x₀)
        hFa_an.fderiv.differentiableAt.hasFDerivAt).comp x₀ (hasFDerivAt_prodMk_right 0 x₀)
      have := DFunLike.congr_fun (hfd_et.fderiv.symm.trans hev2.fderiv_eq)
        (EuclideanSpace.single i 1)
      exact this
    have hνa_d : DifferentiableAt ℝ (fun z => (ν z).ofLp a) x₀ :=
      ((pr.analyticAt _).comp hν_an).differentiableAt
    have hprod := DFunLike.congr_fun
      (hue_an.differentiableAt.hasFDerivAt.mul hνa_d.hasFDerivAt).fderiv
      (EuclideanSpace.single i 1)
    simp only [add_apply, smul_apply, smul_eq_mul] at hprod
    have hprod' : fderiv ℝ (fun x => ue x * (ν x).ofLp a) x₀ (EuclideanSpace.single i 1) = _ :=
      hprod
    refine (h1.congr_of_eventuallyEq hev1).congr_deriv ?_
    rw [hsym.eq et ei, h2, hprod']; ring
  -- Orthogonality `∑ a b, g_{ab}(Φ x) (ν x)^a dΦ_j^b(x) = 0` near `x₀` and its `∂_i`-derivative.
  have horth_loc : ∀ᶠ x in 𝓝 x₀, ∀ j : Fin 2,
      (∑ a : Fin 3, ∑ b : Fin 3, metricMatrix g κ (Φ x) a b * (ν x).ofLp a * dΦ x j b) = 0 := by
    have hcont_φe : ContinuousAt (φ ∘ e.symm) x₀ :=
      hφ.1.continuous.continuousAt.comp
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx₀))
    filter_upwards [e.open_target.mem_nhds hx₀,
      hcont_φe.preimage_mem_nhds (κ.open_source.mem_nhds hφx₀),
      hΦ_an.eventually_analyticAt] with x hx hxκ hΦx j
    have heq := inner_eq_metricMatrix g hκ (κ.map_source hxκ) (ν x)
      (fderiv ℝ Φ x (EuclideanSpace.single j 1))
    have h1 := mfderiv_symm_comp_chart hκ hxκ (N (e.symm x))
    have hd_φe : MDifferentiableAt 𝓘(ℝ, Euc 2) (𝓡 3) (φ ∘ e.symm) x :=
      (hφ.1.mdifferentiable omega_ne_zero _).comp x ((contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas he) hx).mdifferentiableAt omega_ne_zero)
    have hd_κ := (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓡 3) hκ) hxκ).mdifferentiableAt omega_ne_zero
    have hc := DFunLike.congr_fun (mfderiv_comp x hd_κ hd_φe) (EuclideanSpace.single j 1)
    rw [mfderiv_eq_fderiv] at hc
    have h2 : mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm (Φ x)
          (fderiv ℝ Φ x (EuclideanSpace.single j 1)) =
        mfderiv (𝓡 2) (𝓡 3) φ (e.symm x)
          (mfderiv 𝓘(ℝ, Euc 2) (𝓡 2) e.symm x (EuclideanSpace.single j 1)) := by
      have hc' : fderiv ℝ Φ x (EuclideanSpace.single j 1) =
          mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (φ (e.symm x))
            (mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (φ ∘ e.symm) x (EuclideanSpace.single j 1)) := hc
      refine (congrArg (mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm (Φ x)) hc').trans
        ((mfderiv_symm_comp_chart hκ hxκ _).trans ?_)
      exact DFunLike.congr_fun
        (mfderiv_comp x (hφ.1.mdifferentiable omega_ne_zero _)
          ((contMDiffAt_symm_of_mem_maximalAtlas
            (IsManifold.subset_maximalAtlas (I := 𝓡 2) he) hx).mdifferentiableAt omega_ne_zero))
        (EuclideanSpace.single j 1)
    have hsum_eq : (∑ a : Fin 3, ∑ b : Fin 3,
        metricMatrix g κ (Φ x) a b * (ν x).ofLp a * dΦ x j b) =
        g.inner (κ.symm (Φ x)) (mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm (Φ x) (ν x))
          (mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm (Φ x)
            (fderiv ℝ Φ x (EuclideanSpace.single j 1))) :=
      (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hdΦ_eq x hΦx j b]; rfl).trans heq.symm
    have h1' : mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm (Φ x) (ν x) = N (e.symm x) := h1
    rw [hsum_eq, h1', h2]
    have hpt : ∀ {m₁ m₂ : M}, m₁ = m₂ → ∀ (u1 u2 : Euc 3),
        g.inner m₁ u1 u2 = g.inner m₂ u1 u2 := by
      rintro m₁ _ rfl _ _; rfl
    exact (hpt (κ.left_inv hxκ) (N (e.symm x)) _).trans (hN.2.2 (e.symm x) _)
  have horth0 : ∀ j : Fin 2,
      (∑ a : Fin 3, ∑ b : Fin 3, metricMatrix g κ (Φ x₀) a b * (ν x₀).ofLp a * dΦ x₀ j b) = 0 :=
    horth_loc.self_of_nhds
  have horth_der : ∀ i j : Fin 2,
      (∑ a : Fin 3, ∑ b : Fin 3,
        metricMatrix g κ (Φ x₀) a b *
          fderiv ℝ (fun z => (ν z).ofLp a) x₀ (EuclideanSpace.single i 1) * dΦ x₀ j b) =
      -(∑ a : Fin 3, ∑ b : Fin 3,
          ((∑ c : Fin 3, fderiv ℝ (fun w => metricMatrix g κ w a b) (Φ x₀)
              (EuclideanSpace.single c 1) * dΦ x₀ i c) * (ν x₀).ofLp a * dΦ x₀ j b +
            metricMatrix g κ (Φ x₀) a b * (ν x₀).ofLp a *
              fderiv ℝ (fun z => dΦ z j b) x₀ (EuclideanSpace.single i 1))) := by
    intro i j
    have h0_fd : fderiv ℝ (fun x => ∑ a : Fin 3, ∑ b : Fin 3,
        metricMatrix g κ (Φ x) a b * (ν x).ofLp a * dΦ x j b) x₀
          (EuclideanSpace.single i 1) = 0 := by
      have hev : (fun x => ∑ a : Fin 3, ∑ b : Fin 3,
          metricMatrix g κ (Φ x) a b * (ν x).ofLp a * dΦ x j b) =ᶠ[𝓝 x₀] fun _ => (0 : ℝ) := by
        filter_upwards [horth_loc] with x hx using hx j
      rw [hev.fderiv_eq]; simp
    have hpr_an : ∀ a : Fin 3, AnalyticAt ℝ (fun z => (ν z).ofLp a) x₀ := fun a =>
      (((ContinuousLinearMap.proj a).comp
        (eucToVec 3).toContinuousLinearMap).analyticAt _).comp hν_an
    have hdΦ_an : ∀ b : Fin 3, AnalyticAt ℝ (fun z => dΦ z j b) x₀ := fun b =>
      analyticAt_fderiv_dir
        ((((ContinuousLinearMap.proj b).comp (eucToVec 3).toContinuousLinearMap).analyticAt _).comp
          hΦ_an) (EuclideanSpace.single j 1)
    have hg_fd : ∀ a b : Fin 3, HasFDerivAt (fun z => metricMatrix g κ (Φ z) a b)
        ((fderiv ℝ (fun w => metricMatrix g κ w a b) (Φ x₀)).comp (fderiv ℝ Φ x₀)) x₀ :=
      fun a b => HasFDerivAt.comp (g := fun w => metricMatrix g κ w a b) x₀
        (analyticAt_metricMatrix g hκ (κ.map_source hφx₀) a b).differentiableAt.hasFDerivAt
        hΦ_an.differentiableAt.hasFDerivAt
    have hsum_fd := HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
      HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
        ((hg_fd a b).mul (hpr_an a).differentiableAt.hasFDerivAt).mul
          (hdΦ_an b).differentiableAt.hasFDerivAt
    have hsum_eq : fderiv ℝ (fun x => ∑ a : Fin 3, ∑ b : Fin 3,
        metricMatrix g κ (Φ x) a b * (ν x).ofLp a * dΦ x j b) x₀ = _ := hsum_fd.fderiv
    rw [hsum_eq] at h0_fd
    simp only [sum_apply, add_apply, Pi.mul_apply,
      smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul] at h0_fd
    have hchn : ∀ a b : Fin 3,
        fderiv ℝ (fun w => metricMatrix g κ w a b) (Φ x₀)
          (fderiv ℝ Φ x₀ (EuclideanSpace.single i 1)) =
        ∑ c : Fin 3, fderiv ℝ (fun w => metricMatrix g κ w a b) (Φ x₀)
          (EuclideanSpace.single c 1) * dΦ x₀ i c := fun a b => by
      conv_lhs => rw [euc_expand (fderiv ℝ Φ x₀ (EuclideanSpace.single i 1))]
      simp [map_sum, map_smul, hdΦ_eq x₀ hΦ_an i, mul_comm]
    simp_rw [hchn] at h0_fd
    have hsp : (∑ a : Fin 3, ∑ b : Fin 3,
        (dΦ x₀ j b * ((ν x₀).ofLp a * ∑ c, fderiv ℝ (fun w => metricMatrix g κ w a b) (Φ x₀)
            (EuclideanSpace.single c 1) * dΦ x₀ i c +
          metricMatrix g κ (Φ x₀) a b * fderiv ℝ (fun z => (ν z).ofLp a) x₀
            (EuclideanSpace.single i 1)) +
          metricMatrix g κ (Φ x₀) a b * (ν x₀).ofLp a *
            fderiv ℝ (fun z => dΦ z j b) x₀ (EuclideanSpace.single i 1))) =
      (∑ a, ∑ b, metricMatrix g κ (Φ x₀) a b *
          fderiv ℝ (fun z => (ν z).ofLp a) x₀ (EuclideanSpace.single i 1) * dΦ x₀ j b) +
        ∑ a, ∑ b, (((∑ c, fderiv ℝ (fun w => metricMatrix g κ w a b) (Φ x₀)
            (EuclideanSpace.single c 1) * dΦ x₀ i c) * (ν x₀).ofLp a * dΦ x₀ j b) +
          metricMatrix g κ (Φ x₀) a b * (ν x₀).ofLp a *
            fderiv ℝ (fun z => dΦ z j b) x₀ (EuclideanSpace.single i 1)) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h0_eq : (∑ a : Fin 3, ∑ b : Fin 3,
        (dΦ x₀ j b * ((ν x₀).ofLp a * ∑ c, fderiv ℝ (fun w => metricMatrix g κ w a b) (Φ x₀)
            (EuclideanSpace.single c 1) * dΦ x₀ i c +
          metricMatrix g κ (Φ x₀) a b * fderiv ℝ (fun z => (ν z).ofLp a) x₀
            (EuclideanSpace.single i 1)) +
          metricMatrix g κ (Φ x₀) a b * (ν x₀).ofLp a *
            fderiv ℝ (fun z => dΦ z j b) x₀ (EuclideanSpace.single i 1))) = 0 := by
      rw [← h0_fd]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsp] at h0_eq; linarith
  -- Compute `d/dτ|_0 (pullbackGram g (Ψ τ) e x₀ i j) = -2 * ue x₀ * secondFundForm i j`.
  have hII_sym : ∀ i j : Fin 2,
      secondFundForm g φ N e κ x₀ i j = secondFundForm g φ N e κ x₀ j i := fun i j => by
    have hdd_sym : ∀ c : Fin 3,
        fderiv ℝ (fun z => dΦ z j c) x₀ (EuclideanSpace.single i 1) =
          fderiv ℝ (fun z => dΦ z i c) x₀ (EuclideanSpace.single j 1) := fun c => by
      let pr : Euc 3 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj c).comp (eucToVec 3).toContinuousLinearMap
      have hca : AnalyticAt ℝ (pr ∘ Φ) x₀ := (pr.analyticAt _).comp hΦ_an
      have hsym := hca.contDiffAt.isSymmSndFDerivAt_of_omega
      have heq : ∀ k l : Fin 2, fderiv ℝ (fun z => dΦ z k c) x₀ (EuclideanSpace.single l 1) =
          fderiv ℝ (fderiv ℝ (pr ∘ Φ)) x₀ (EuclideanSpace.single l 1)
            (EuclideanSpace.single k 1) := fun k l => by
        let evk : (Euc 2 →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)
        exact DFunLike.congr_fun
          ((HasFDerivAt.comp (g := evk) x₀ evk.hasFDerivAt
            hca.fderiv.differentiableAt.hasFDerivAt).fderiv) (EuclideanSpace.single l 1)
      rw [heq j i, heq i j]; exact hsym.eq _ _
    have hchr_sym : ∀ c a b : Fin 3,
        christoffel g κ (Φ x₀) c a b = christoffel g κ (Φ x₀) c b a := fun c a b => by
      unfold christoffel; congr 1; refine Finset.sum_congr rfl fun d _ => ?_
      have : (fun z => metricMatrix g κ z a b) = fun z => metricMatrix g κ z b a :=
        funext fun z => metricMatrix_symm g κ z a b
      rw [this]; ring
    simp only [secondFundForm, Matrix.of_apply]
    change (∑ c, ∑ d, metricMatrix g κ (Φ x₀) c d *
        (fderiv ℝ (fun z => dΦ z j c) x₀ (EuclideanSpace.single i 1) +
          ∑ a, ∑ b, christoffel g κ (Φ x₀) c a b * dΦ x₀ i a * dΦ x₀ j b) * (ν x₀).ofLp d) = _
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hdd_sym c]; congr 2; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hchr_sym c b a]; ring
  have hdG : ∀ i j : Fin 2,
      HasDerivAt (fun τ => pullbackGram g (Ψ τ) e x₀ i j)
        (-2 * ue x₀ * secondFundForm g φ N e κ x₀ i j) 0 := fun i j => by
    have hev : (fun τ => pullbackGram g (Ψ τ) e x₀ i j) =ᶠ[𝓝 0] fun τ =>
        ∑ a : Fin 3, ∑ b : Fin 3,
          metricMatrix g κ (F (τ, x₀)) a b * dF τ x₀ i a * dF τ x₀ j b := by
      have hcΨ : ContinuousAt (fun τ => Ψ τ (e.symm x₀)) 0 :=
        (hΨ_cm.continuousOn.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
          ⟨h0δ, mem_univ _⟩)).comp (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [isOpen_Ioo.mem_nhds h0δ,
        hcΨ.preimage_mem_nhds (κ.open_source.mem_nhds (by rwa [hΨ0]))] with τ hτ hτκ
      have hmd : MDifferentiable (𝓡 2) (𝓡 3) (Ψ τ) := fun q =>
        ((hΨ_cm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hτ, mem_univ q⟩)).comp q
          (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt omega_ne_zero
      exact pullbackGram_eq_in_chart g hmd he hκ hx₀ hτκ i j
    have hdg_τ : ∀ a b : Fin 3, HasDerivAt (fun τ => metricMatrix g κ (F (τ, x₀)) a b)
        (ue x₀ * ∑ c : Fin 3, fderiv ℝ (fun w => metricMatrix g κ w a b) (Φ x₀)
          (EuclideanSpace.single c 1) * (ν x₀).ofLp c) 0 := fun a b => by
      have hf0 : F (0, x₀) = Φ x₀ := by simp [F, Φ, hΨ0]
      refine ((analyticAt_metricMatrix g hκ (by rw [hf0]; exact κ.map_source hφx₀)
        a b).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hdF_τ.self_of_nhds).congr_deriv ?_
      rw [hf0, map_smul, smul_eq_mul]; congr 1
      conv_lhs => rw [euc_expand (ν x₀)]
      simp [map_sum, map_smul, mul_comm]
    have hdF0 : ∀ k a, dF 0 x₀ k a = dΦ x₀ k a := fun k a => by
      have : (fun z => F (0, z)) = Φ := by ext z; simp [F, Φ, hΨ0]
      simp [dF, this, hdΦ_eq x₀ hΦ_an k a]
    have hsum := HasDerivAt.sum fun a (_ : a ∈ Finset.univ) =>
      HasDerivAt.sum fun b (_ : b ∈ Finset.univ) =>
        ((hdg_τ a b).mul (hmixed i a)).mul (hmixed j b)
    refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
    have hf0 : F (0, x₀) = Φ x₀ := by simp [F, Φ, hΨ0]
    simp only [Pi.mul_apply, hdF0, hf0]
    -- Use `horth0` to drop `∂ ue` terms and `covariant_first_var_algebra` to obtain `-2 ue II`.
    have horth0_sym : ∀ k : Fin 2,
        (∑ a : Fin 3, ∑ b : Fin 3,
          metricMatrix g κ (Φ x₀) a b * dΦ x₀ k a * (ν x₀).ofLp b) = 0 := by
      intro k; rw [← horth0 k, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [metricMatrix_symm g κ (Φ x₀) b a]; ring
    have hII_exp : ∀ k l : Fin 2, secondFundForm g φ N e κ x₀ k l =
        (∑ a : Fin 3, ∑ b : Fin 3, metricMatrix g κ (Φ x₀) a b * (ν x₀).ofLp a *
            fderiv ℝ (fun z => dΦ z l b) x₀ (EuclideanSpace.single k 1)) +
          (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            (fderiv ℝ (fun w => metricMatrix g κ w b c) (Φ x₀) (EuclideanSpace.single a 1) +
              fderiv ℝ (fun w => metricMatrix g κ w a c) (Φ x₀) (EuclideanSpace.single b 1) -
              fderiv ℝ (fun w => metricMatrix g κ w a b) (Φ x₀) (EuclideanSpace.single c 1)) *
            dΦ x₀ k a * dΦ x₀ l b * (ν x₀).ofLp c := fun k l => by
      simp only [secondFundForm, Matrix.of_apply]
      change (∑ b, ∑ a, metricMatrix g κ (Φ x₀) b a *
          (fderiv ℝ (fun z => dΦ z l b) x₀ (EuclideanSpace.single k 1) +
            ∑ p, ∑ q, christoffel g κ (Φ x₀) b p q * dΦ x₀ k p * dΦ x₀ l q) * (ν x₀).ofLp a) = _
      have hsplit : ∀ b a : Fin 3,
          metricMatrix g κ (Φ x₀) b a *
            (fderiv ℝ (fun z => dΦ z l b) x₀ (EuclideanSpace.single k 1) +
              ∑ p, ∑ q, christoffel g κ (Φ x₀) b p q * dΦ x₀ k p * dΦ x₀ l q) * (ν x₀).ofLp a =
          metricMatrix g κ (Φ x₀) a b * (ν x₀).ofLp a *
              fderiv ℝ (fun z => dΦ z l b) x₀ (EuclideanSpace.single k 1) +
            ∑ p, ∑ q, (metricMatrix g κ (Φ x₀) a b * christoffel g κ (Φ x₀) b p q) *
              dΦ x₀ k p * dΦ x₀ l q * (ν x₀).ofLp a := fun b a => by
        rw [metricMatrix_symm g κ (Φ x₀) b a, mul_add, add_mul]
        congr 1
        · ring
        · rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun q _ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
      · calc (∑ b, ∑ c, ∑ p, ∑ q,
              metricMatrix g κ (Φ x₀) c b * christoffel g κ (Φ x₀) b p q *
                dΦ x₀ k p * dΦ x₀ l q * (ν x₀).ofLp c)
            = ∑ p, ∑ q, ∑ c,
                (∑ b, metricMatrix g κ (Φ x₀) c b * christoffel g κ (Φ x₀) b p q) *
                dΦ x₀ k p * dΦ x₀ l q * (ν x₀).ofLp c := by
              simp_rw [Finset.sum_mul]
              trans ∑ c, ∑ p, ∑ q, ∑ b,
                  metricMatrix g κ (Φ x₀) c b * christoffel g κ (Φ x₀) b p q *
                    dΦ x₀ k p * dΦ x₀ l q * (ν x₀).ofLp c
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_comm]
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_comm]
            _ = _ := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
                Finset.sum_congr rfl fun c _ => ?_
              have hcm := sum_metric_mul_christoffel g hκ (κ.map_source hφx₀) c p q
              change (∑ b, metricMatrix g κ (Φ x₀) c b * christoffel g κ (Φ x₀) b p q) = _ at hcm
              rw [hcm]; dsimp only [Φ, Function.comp_apply]; ring
    have hkey := covariant_first_var_algebra
      (metricMatrix g κ (Φ x₀)) (metricMatrix_symm g κ (Φ x₀))
      (fun a b c => fderiv ℝ (fun w => metricMatrix g κ w a b) (Φ x₀)
        (EuclideanSpace.single c 1))
      (fun a b c => congrArg (fun fn => fderiv ℝ fn (Φ x₀) (EuclideanSpace.single c 1))
        (funext fun w => metricMatrix_symm g κ w a b))
      (fun a => (ν x₀).ofLp a) (dΦ x₀)
      (fun k a => fderiv ℝ (fun z => (ν z).ofLp a) x₀ (EuclideanSpace.single k 1))
      (fun k l b => fderiv ℝ (fun z => dΦ z l b) x₀ (EuclideanSpace.single k 1))
      (secondFundForm g φ N e κ x₀)
      (fun k l => by simpa only [Finset.sum_add_distrib] using horth_der k l)
      hII_exp i j
    have hexpand :
        (∑ a : Fin 3, ∑ b : Fin 3,
          (((ue x₀ * ∑ c, fderiv ℝ (fun w => metricMatrix g κ w a b) (Φ x₀)
                (EuclideanSpace.single c 1) * (ν x₀).ofLp c) * dΦ x₀ i a +
              metricMatrix g κ (Φ x₀) a b *
                (fderiv ℝ ue x₀ (EuclideanSpace.single i 1) * (ν x₀).ofLp a +
                  ue x₀ * fderiv ℝ (fun z => (ν z).ofLp a) x₀ (EuclideanSpace.single i 1))) *
              dΦ x₀ j b +
            metricMatrix g κ (Φ x₀) a b * dΦ x₀ i a *
              (fderiv ℝ ue x₀ (EuclideanSpace.single j 1) * (ν x₀).ofLp b +
                ue x₀ * fderiv ℝ (fun z => (ν z).ofLp b) x₀ (EuclideanSpace.single j 1)))) =
        fderiv ℝ ue x₀ (EuclideanSpace.single i 1) *
            (∑ a, ∑ b, metricMatrix g κ (Φ x₀) a b * (ν x₀).ofLp a * dΦ x₀ j b) +
          fderiv ℝ ue x₀ (EuclideanSpace.single j 1) *
            (∑ a, ∑ b, metricMatrix g κ (Φ x₀) a b * dΦ x₀ i a * (ν x₀).ofLp b) +
          ue x₀ *
            ((∑ a, ∑ b, (∑ c, fderiv ℝ (fun w => metricMatrix g κ w a b) (Φ x₀)
                (EuclideanSpace.single c 1) * (ν x₀).ofLp c) * dΦ x₀ i a * dΦ x₀ j b) +
              (∑ a, ∑ b, metricMatrix g κ (Φ x₀) a b *
                fderiv ℝ (fun z => (ν z).ofLp a) x₀ (EuclideanSpace.single i 1) * dΦ x₀ j b) +
              (∑ a, ∑ b, metricMatrix g κ (Φ x₀) a b * dΦ x₀ i a *
                fderiv ℝ (fun z => (ν z).ofLp b) x₀ (EuclideanSpace.single j 1))) := by
      have h2mul : ∀ (r : ℝ) (fn : Fin 3 → Fin 3 → ℝ),
          r * (∑ a, ∑ b, fn a b) = ∑ a, ∑ b, r * fn a b := fun r fn => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      rw [mul_add, mul_add, h2mul, h2mul, h2mul, h2mul, h2mul]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    refine hexpand.trans ?_
    rw [horth0 j, horth0_sym i, hkey, hII_sym j i]; ring
  have hpos : 0 < (pullbackGram g (Ψ 0) e x₀).det := by
    have : Ψ 0 = φ := funext hΨ0
    rw [this]; exact pullbackGram_det_pos g (hφ.1.mdifferentiable omega_ne_zero) hφ.2.2 he hx₀
  have h0_eq : pullbackGram g (Ψ 0) e x₀ = pullbackGram g φ e x₀ := by
    rw [show Ψ 0 = φ from funext hΨ0]
  refine (hasDerivAt_sqrt_det_fin2 hpos (pullbackGram_symm g (Ψ 0) e x₀ 1 0) hdG).congr_deriv ?_
  rw [h0_eq]; unfold localMeanCurv; dsimp only [ue, Function.comp_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Chart-independence and global real-analyticity of `meanCurvature g φ N`. -/
private lemma contMDiff_meanCurvature
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {φ : S → M} (hφ : IsAnalyticEmbedding φ)
    {N : ∀ p : S, TangentSpace (𝓡 3) (φ p)} (hN : IsUnitNormalField g φ N) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ω (meanCurvature g φ N) := by
  obtain ⟨δ, ψ, hδ, hψ_cm, hψ0, hψv, hψ_emb⟩ :=
    exists_two_param_variation g hφ hN (u := fun _ => (1 : ℝ)) (w := fun _ => (0 : ℝ))
      contMDiff_const contMDiff_const
  let Ψ : ℝ → S → M := fun τ p => ψ τ 0 p
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hΨ_cm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ω (Function.uncurry Ψ)
      (Ioo (-δ) δ ×ˢ univ) := fun r hr =>
    (hψ_cm.contMDiffAt (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
      ⟨⟨hr.1, h0δ⟩, mem_univ r.2⟩)).comp r
      ((contMDiffAt_fst.prodMk contMDiffAt_const).prodMk contMDiffAt_snd)
      |>.contMDiffWithinAt
  have hΨv : ∀ p : S, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => Ψ τ p) 0 (1 : ℝ) = (1 : ℝ) • N p :=
    fun p => by
      simpa using hψv p rfl rfl (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  -- Chart-independence: `localMeanCurv g φ N e κ (e q) = meanCurvature g φ N q`.
  have hchart_indep : ∀ (e : OpenPartialHomeomorph S (Euc 2)), e ∈ atlas (Euc 2) S →
      ∀ (κ : OpenPartialHomeomorph M (Euc 3)), κ ∈ atlas (Euc 3) M →
      ∀ q ∈ e.source, φ q ∈ κ.source →
        localMeanCurv g φ N e κ (e q) = meanCurvature g φ N q := by
    intro e he κ hκ q hq hφq
    let e₀ := chartAt (Euc 2) q
    let κ₀ := chartAt (Euc 3) (φ q)
    have hd1 := hasDerivAt_area_density g hφ hN contMDiff_const hδ hΨ_cm hψ0 hΨv he hκ
      (e.map_source hq) (by rwa [e.left_inv hq])
    have hd0 := hasDerivAt_area_density g hφ hN contMDiff_const hδ hΨ_cm hψ0 hΨv
      (chart_mem_atlas (Euc 2) q) (chart_mem_atlas (Euc 3) (φ q))
      (e₀.map_source (mem_chart_source _ q))
      (by rw [e₀.left_inv (mem_chart_source _ q)]; exact mem_chart_source _ (φ q))
    set cJ : ℝ := |(fderiv ℝ (e₀ ∘ e.symm) (e q)).det|
    have hrel : ∀ᶠ τ in 𝓝 (0 : ℝ),
        Real.sqrt (pullbackGram g (Ψ τ) e (e q)).det =
          cJ * Real.sqrt (pullbackGram g (Ψ τ) e₀ (e₀ q)).det := by
      filter_upwards [isOpen_Ioo.mem_nhds h0δ] with τ hτ
      have hmd := (hψ_emb τ hτ 0 h0δ).1.mdifferentiable omega_ne_zero
      have hch := pullbackGram_change g hmd he (chart_mem_atlas _ q) (e.map_source hq)
        (by rw [e.left_inv hq]; exact mem_chart_source _ q)
      rw [e.left_inv hq] at hch
      rw [hch, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have heq := hd1.unique ((hd0.const_mul cJ).congr_of_eventuallyEq hrel)
    have hpos1 : 0 < Real.sqrt (pullbackGram g φ e (e q)).det :=
      Real.sqrt_pos.mpr (pullbackGram_det_pos g (hφ.1.mdifferentiable omega_ne_zero) hφ.2.2 he
        (e.map_source hq))
    have hrel0 : Real.sqrt (pullbackGram g φ e (e q)).det =
        cJ * Real.sqrt (pullbackGram g φ e₀ (e₀ q)).det := by
      simpa [Ψ, show Ψ 0 = φ from funext hψ0] using hrel.self_of_nhds
    simp only [mul_one] at heq
    rw [show cJ * (-2 * localMeanCurv g φ N e₀ κ₀ (e₀ q) *
          Real.sqrt (pullbackGram g φ e₀ (e₀ q)).det) =
        -2 * localMeanCurv g φ N e₀ κ₀ (e₀ q) *
          (cJ * Real.sqrt (pullbackGram g φ e₀ (e₀ q)).det) by ring, ← hrel0] at heq
    have hlc : localMeanCurv g φ N e κ (e q) = localMeanCurv g φ N e₀ κ₀ (e₀ q) := by
      have : (-2 * Real.sqrt (pullbackGram g φ e (e q)).det) ≠ 0 := by linarith
      apply mul_left_cancel₀ this; linarith
    exact hlc
  -- Real-analyticity of `localMeanCurv g φ N e κ` at `e p₀` gives `ContMDiffAt` at every `p₀ : S`.
  intro p₀
  let e := chartAt (Euc 2) p₀
  let κ := chartAt (Euc 3) (φ p₀)
  have he : e ∈ atlas (Euc 2) S := chart_mem_atlas _ p₀
  have hκ : κ ∈ atlas (Euc 3) M := chart_mem_atlas _ (φ p₀)
  set x₀ : Euc 2 := e p₀
  have hx₀ : x₀ ∈ e.target := e.map_source (mem_chart_source _ p₀)
  have hφx₀ : φ (e.symm x₀) ∈ κ.source := by
    rw [e.left_inv (mem_chart_source _ p₀)]; exact mem_chart_source _ (φ p₀)
  have hgram_an : ∀ i j : Fin 2, AnalyticAt ℝ (fun x => pullbackGram g φ e x i j) x₀ := by
    intro i j
    have hφe : ContMDiffAt 𝓘(ℝ, Euc 2) (𝓡 3) ω (φ ∘ e.symm) x₀ :=
      (hφ.1 _).comp x₀
        (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hx₀)
    exact contMDiffAt_inner_metric g
      (contMDiffAt_mfderiv_vec hφe (EuclideanSpace.single i 1))
      (contMDiffAt_mfderiv_vec hφe (EuclideanSpace.single j 1))
  have hdet0 : (pullbackGram g φ e x₀).det ≠ 0 :=
    (pullbackGram_det_pos g (hφ.1.mdifferentiable omega_ne_zero) hφ.2.2 he hx₀).ne'
  let Φ : Euc 2 → Euc 3 := κ ∘ φ ∘ e.symm
  have hΦ_an : AnalyticAt ℝ Φ x₀ :=
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hκ) hφx₀).comp x₀
      ((hφ.1 _).comp x₀ (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas he) hx₀))).contDiffAt.analyticAt
  have hΦc_an : ∀ c : Fin 3, AnalyticAt ℝ (fun z => ((κ ∘ φ ∘ e.symm) z).ofLp c) x₀ := fun c =>
    (((ContinuousLinearMap.proj c).comp (eucToVec 3).toContinuousLinearMap).analyticAt _).comp hΦ_an
  have hν_an := analyticAt_normal_chart g hφ.1 hN he hκ hx₀ hφx₀
  have hII_an : ∀ i j : Fin 2, AnalyticAt ℝ (fun x => secondFundForm g φ N e κ x i j) x₀ := by
    intro i j; unfold secondFundForm; simp only [Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun c _ => Finset.analyticAt_fun_sum _ fun d _ => ?_
    have hgm := AnalyticAt.comp (g := fun w => metricMatrix g κ w c d) (f := Φ)
      (analyticAt_metricMatrix g hκ (κ.map_source hφx₀) c d) hΦ_an
    have hdd := analyticAt_fderiv_dir
      (analyticAt_fderiv_dir (hΦc_an c) (EuclideanSpace.single j 1))
      (EuclideanSpace.single i 1)
    have hch := Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      ((AnalyticAt.comp (g := fun w => christoffel g κ w c a b) (f := Φ)
        (analyticAt_christoffel g hκ (κ.map_source hφx₀) c a b) hΦ_an).mul
        (analyticAt_fderiv_dir (hΦc_an a) (EuclideanSpace.single i 1))).mul
        (analyticAt_fderiv_dir (hΦc_an b) (EuclideanSpace.single j 1))
    have hνd := (((ContinuousLinearMap.proj d).comp
      (eucToVec 3).toContinuousLinearMap).analyticAt _).comp hν_an
    exact (hgm.mul (hdd.add hch)).mul hνd
  have hloc_an : AnalyticAt ℝ (localMeanCurv g φ N e κ) x₀ :=
    analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
      Finset.analyticAt_fun_sum _ fun j _ =>
        (analyticAt_matrix_inv hgram_an hdet0 i j).mul (hII_an i j))
  have hcm : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ω (fun q => localMeanCurv g φ N e κ (e q)) p₀ :=
    hloc_an.contDiffAt.contMDiffAt.comp p₀
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) (mem_chart_source _ p₀))
  refine hcm.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (mem_chart_source _ p₀),
    hφ.1.continuous.continuousAt.preimage_mem_nhds
      (κ.open_source.mem_nhds (mem_chart_source _ (φ p₀)))] with q hq hφq
  exact (hchart_indep e he κ hκ q hq hφq).symm

/-! ## Section 6: Induced area measure gluing, partition of unity, and final IFT argument -/

private lemma measurableSet_symm_preimage
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (e : OpenPartialHomeomorph S (Euc 2)) {A : Set S} (hA : MeasurableSet A) :
    MeasurableSet (e.symm ⁻¹' A ∩ e.target) := by
  have hm : Measurable (e.target.domRestrict e.symm) :=
    e.continuousOn_symm.domRestrict.measurable
  have hsub : MeasurableSet ((e.target.domRestrict e.symm) ⁻¹' A) := hm hA
  have himg : ((↑) : e.target → Euc 2) '' ((e.target.domRestrict e.symm) ⁻¹' A) =
      e.symm ⁻¹' A ∩ e.target := by
    ext x; constructor
    · rintro ⟨⟨y, hy⟩, hyA, rfl⟩; exact ⟨hyA, hy⟩
    · rintro ⟨hxA, hx⟩; exact ⟨⟨x, hx⟩, hxA, rfl⟩
  rw [← himg]
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr hsub

private lemma aemeasurable_chart_symm
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (e : OpenPartialHomeomorph S (Euc 2)) :
    AEMeasurable e.symm (volume.restrict e.target) := by
  classical
  by_cases hne : Nonempty S
  · obtain ⟨p₀⟩ := hne
    let f : Euc 2 → S := fun x => if x ∈ e.target then e.symm x else p₀
    have hf : Measurable f := fun A hA => by
      have heq : f ⁻¹' A = (e.symm ⁻¹' A ∩ e.target) ∪
          (if p₀ ∈ A then e.targetᶜ else ∅) := by
        ext x; by_cases hx : x ∈ e.target <;> simp [f, hx]
      rw [heq]
      refine (measurableSet_symm_preimage e hA).union ?_
      by_cases hp : p₀ ∈ A <;> simp [hp, e.open_target.measurableSet.compl]
    exact hf.aemeasurable.congr
      ((ae_restrict_iff' e.open_target.measurableSet).mpr
        (ae_of_all _ fun x hx => by simp [f, hx]))
  · have hemp : e.target = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hne ⟨e.symm x⟩
    simp [hemp]

private lemma chartAreaMeasure_apply
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [ChartedSpace (Euc 2) S]
    (ψ : S → M) (e : OpenPartialHomeomorph S (Euc 2)) {A : Set S} (hA : MeasurableSet A) :
    chartAreaMeasure g ψ e A =
      ∫⁻ x in e.target ∩ e.symm ⁻¹' A,
        ENNReal.ofReal (Real.sqrt (pullbackGram g ψ e x).det) := by
  unfold chartAreaMeasure
  have hae : AEMeasurable e.symm
      ((volume.restrict e.target).withDensity
        fun x => ENNReal.ofReal (Real.sqrt (pullbackGram g ψ e x).det)) :=
    (aemeasurable_chart_symm e).mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)
  rw [Measure.map_apply_of_aemeasurable hae hA]
  have hm : MeasurableSet (e.symm ⁻¹' A ∩ e.target) := measurableSet_symm_preimage e hA
  have h1 : ((volume.restrict e.target).withDensity
      (fun x => ENNReal.ofReal (Real.sqrt (pullbackGram g ψ e x).det))) (e.symm ⁻¹' A) =
      ((volume.restrict e.target).withDensity
        (fun x => ENNReal.ofReal (Real.sqrt (pullbackGram g ψ e x).det)))
        (e.symm ⁻¹' A ∩ e.target) := by
    have hnull : ((volume.restrict e.target).withDensity
        (fun x => ENNReal.ofReal (Real.sqrt (pullbackGram g ψ e x).det))) (e.targetᶜ) = 0 := by
      rw [withDensity_apply _ e.open_target.measurableSet.compl,
        Measure.restrict_restrict e.open_target.measurableSet.compl,
        Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
    have hsub : e.symm ⁻¹' A ⊆ (e.symm ⁻¹' A ∩ e.target) ∪ e.targetᶜ := fun x hx => by
      by_cases h : x ∈ e.target
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    exact le_antisymm
      ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero])))
      (measure_mono inter_subset_left)
  rw [h1, withDensity_apply _ hm, Measure.restrict_restrict_of_subset inter_subset_right,
    inter_comm]

private lemma chartAreaMeasure_compat
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {ψ : S → M} (hψ : MDifferentiable (𝓡 2) (𝓡 3) ψ)
    {e₁ e₂ : OpenPartialHomeomorph S (Euc 2)}
    (he₁ : e₁ ∈ atlas (Euc 2) S) (he₂ : e₂ ∈ atlas (Euc 2) S)
    {A : Set S} (hA : MeasurableSet A) (hsub : A ⊆ e₁.source ∩ e₂.source) :
    chartAreaMeasure g ψ e₁ A = chartAreaMeasure g ψ e₂ A := by
  rw [chartAreaMeasure_apply g ψ e₁ hA, chartAreaMeasure_apply g ψ e₂ hA]
  let U₁ : Set (Euc 2) := e₁.target ∩ e₁.symm ⁻¹' A
  let U₂ : Set (Euc 2) := e₂.target ∩ e₂.symm ⁻¹' A
  let τ : Euc 2 → Euc 2 := e₂ ∘ e₁.symm
  have hU₁_meas : MeasurableSet U₁ := by
    change MeasurableSet (e₁.target ∩ e₁.symm ⁻¹' A)
    rw [inter_comm]; exact measurableSet_symm_preimage e₁ hA
  have himg : τ '' U₁ = U₂ := by
    ext y; constructor
    · rintro ⟨x, ⟨hx1, hxA⟩, rfl⟩
      exact ⟨e₂.map_source (hsub hxA).2, by simpa [τ, e₂.left_inv (hsub hxA).2] using hxA⟩
    · rintro ⟨hy2, hyA⟩
      refine ⟨e₁ (e₂.symm y), ⟨e₁.map_source (hsub hyA).1,
        by simpa [e₁.left_inv (hsub hyA).1] using hyA⟩, ?_⟩
      simp [τ, e₁.left_inv (hsub hyA).1, e₂.right_inv hy2]
  have hinj : Set.InjOn τ U₁ := fun x₁ hx₁ x₂ hx₂ h12 => by
    have h1 := congrArg e₂.symm h12
    simp only [τ, Function.comp_apply, e₂.left_inv (hsub hx₁.2).2,
      e₂.left_inv (hsub hx₂.2).2] at h1
    exact e₁.symm.injOn hx₁.1 hx₂.1 h1
  have hfd : ∀ x ∈ U₁, HasFDerivWithinAt τ (fderiv ℝ τ x) U₁ x := fun x hx =>
    ((analyticOn_chart_transition he₁ he₂ hx.1
      (hsub hx.2).2).differentiableAt).hasFDerivAt.hasFDerivWithinAt
  rw [show e₂.target ∩ e₂.symm ⁻¹' A = τ '' U₁ from himg.symm,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU₁_meas hfd hinj]
  refine setLIntegral_congr_fun hU₁_meas fun x hx => ?_
  rw [pullbackGram_change g hψ he₁ he₂ hx.1 (hsub hx.2).2,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

private lemma inducedAreaMeasure_restrict_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {ψ : S → M} (hψ : MDifferentiable (𝓡 2) (𝓡 3) ψ)
    {e : OpenPartialHomeomorph S (Euc 2)} (he : e ∈ atlas (Euc 2) S) :
    (inducedAreaMeasure g ψ).restrict e.source = chartAreaMeasure g ψ e := by
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun p : S => (chartAt (Euc 2) p).source) (fun p => (chartAt (Euc 2) p).open_source)
    fun p _ => mem_iUnion.mpr ⟨p, mem_chart_source (Euc 2) p⟩
  let eqF : Fin F.card ≃ F := F.equivFin.symm
  let ek (k : Fin F.card) : OpenPartialHomeomorph S (Euc 2) := chartAt (Euc 2) (eqF k).1
  let Vk (k : Fin F.card) : Set S :=
    (ek k).source \ ⋃ j ∈ Finset.univ.filter (· < k), (ek j).source
  have hVk_meas : ∀ k, MeasurableSet (Vk k) := fun k =>
    (ek k).open_source.measurableSet.diff
      (MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => (ek j).open_source.measurableSet)
  have hVk_disj : Pairwise fun k₁ k₂ => Disjoint (Vk k₁) (Vk k₂) := fun k₁ k₂ hne => by
    dsimp only; rw [Set.disjoint_left]; intro q h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2 (mem_iUnion₂.mpr ⟨k₁, by simp [hlt], h1.1⟩)
    · exact h1.2 (mem_iUnion₂.mpr ⟨k₂, by simp [hgt], h2.1⟩)
  have hVk_union : (⋃ k : Fin F.card, Vk k) = univ := by
    ext q; simp only [mem_iUnion, mem_univ, iff_true]
    classical
    obtain ⟨p, hpF, hqp⟩ := mem_iUnion₂.mp (hF_cov (mem_univ q))
    let S_hit : Finset (Fin F.card) := Finset.univ.filter fun k => q ∈ (ek k).source
    have hne : S_hit.Nonempty := ⟨eqF.symm ⟨p, hpF⟩, by simp [S_hit, ek, hqp]⟩
    refine ⟨S_hit.min' hne, (Finset.mem_filter.mp (Finset.min'_mem S_hit hne)).2, ?_⟩
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro j hlt hqj
    exact not_le.mpr hlt (Finset.min'_le S_hit j (by simp [S_hit, hqj]))
  let μ₀ : Measure S := ∑ k : Fin F.card, (chartAreaMeasure g ψ (ek k)).restrict (Vk k)
  have hμ₀_chart : ∀ (e' : OpenPartialHomeomorph S (Euc 2)), e' ∈ atlas (Euc 2) S →
      ∀ {A : Set S}, MeasurableSet A → μ₀ (A ∩ e'.source) = chartAreaMeasure g ψ e' A := by
    intro e' he' A hA
    have hsup : chartAreaMeasure g ψ e' A = chartAreaMeasure g ψ e' (A ∩ e'.source) := by
      rw [chartAreaMeasure_apply g ψ e' hA,
        chartAreaMeasure_apply g ψ e' (hA.inter e'.open_source.measurableSet)]
      have hset_eq : e'.target ∩ e'.symm ⁻¹' A =
          e'.target ∩ e'.symm ⁻¹' (A ∩ e'.source) := by
        ext x; exact ⟨fun ⟨hx, h⟩ => ⟨hx, h, e'.map_target hx⟩, fun ⟨hx, h, _⟩ => ⟨hx, h⟩⟩
      rw [hset_eq]
    rw [hsup]
    have hpart : A ∩ e'.source = ⋃ k : Fin F.card, A ∩ e'.source ∩ Vk k := by
      rw [← inter_iUnion, hVk_union, inter_univ]
    calc μ₀ (A ∩ e'.source)
        = ∑ k : Fin F.card, chartAreaMeasure g ψ (ek k) (A ∩ e'.source ∩ Vk k) := by
          simp [μ₀, Measure.restrict_apply (hA.inter e'.open_source.measurableSet), inter_assoc]
      _ = ∑ k : Fin F.card, chartAreaMeasure g ψ e' (A ∩ e'.source ∩ Vk k) :=
          Finset.sum_congr rfl fun k _ =>
            chartAreaMeasure_compat g hψ (chart_mem_atlas _ _) he'
              ((hA.inter e'.open_source.measurableSet).inter (hVk_meas k))
              fun q hq => ⟨hq.2.1, hq.1.2⟩
      _ = chartAreaMeasure g ψ e' (A ∩ e'.source) := by
          conv_rhs => rw [hpart]
          rw [measure_iUnion
            (fun i j h => (hVk_disj h).mono inter_subset_right inter_subset_right)
            (fun k => (hA.inter e'.open_source.measurableSet).inter (hVk_meas k)),
            tsum_fintype]
  have hle1 : inducedAreaMeasure g ψ ≤ μ₀ :=
    iSup₂_le fun e' he' => Measure.le_iff.mpr fun A hA => by
      rw [← hμ₀_chart e' he' hA]; exact measure_mono inter_subset_left
  have hle2 : μ₀ ≤ inducedAreaMeasure g ψ := Measure.le_iff.mpr fun A hA => by
    have hpart : A = ⋃ k : Fin F.card, A ∩ Vk k := by
      rw [← inter_iUnion, hVk_union, inter_univ]
    have hstep : ∀ k : Fin F.card,
        chartAreaMeasure g ψ (ek k) (A ∩ Vk k) ≤ inducedAreaMeasure g ψ (A ∩ Vk k) := fun k =>
      Measure.le_iff'.mp
        (le_iSup₂ (f := fun e (_ : e ∈ atlas (Euc 2) S) => chartAreaMeasure g ψ e)
          (ek k) (chart_mem_atlas (Euc 2) (eqF k).1)) (A ∩ Vk k)
    calc μ₀ A = ∑ k : Fin F.card, chartAreaMeasure g ψ (ek k) (A ∩ Vk k) := by
          simp [μ₀, Measure.restrict_apply hA]
      _ ≤ ∑ k : Fin F.card, inducedAreaMeasure g ψ (A ∩ Vk k) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = inducedAreaMeasure g ψ A := by
          conv_rhs => rw [hpart]
          rw [measure_iUnion
            (fun i j h => (hVk_disj h).mono inter_subset_right inter_subset_right)
            (fun k => hA.inter (hVk_meas k)), tsum_fintype]
  rw [le_antisymm hle1 hle2]
  exact Measure.ext fun A hA => by
    rw [Measure.restrict_apply hA, hμ₀_chart e he hA]

private lemma integral_chart_partition
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {ψ : S → M} (hψ : ContMDiff (𝓡 2) (𝓡 3) ω ψ)
    {e : OpenPartialHomeomorph S (Euc 2)} (he : e ∈ atlas (Euc 2) S)
    {ρ u : S → ℝ} (hρ_c : Continuous ρ) (hρ_supp : tsupport ρ ⊆ e.source) (hu_c : Continuous u) :
    Integrable (fun p => ρ p * u p) (inducedAreaMeasure g ψ) ∧
      (∫ p, ρ p * u p ∂(inducedAreaMeasure g ψ)) =
        ∫ x in e.target,
          ρ (e.symm x) * u (e.symm x) * Real.sqrt (pullbackGram g ψ e x).det := by
  let K : Set (Euc 2) := e '' tsupport ρ
  have hK : IsCompact K :=
    isClosed_tsupport ρ |>.isCompact.image_of_continuousOn (e.continuousOn.mono hρ_supp)
  have hK_sub : K ⊆ e.target := by rintro _ ⟨p, hp, rfl⟩; exact e.map_source (hρ_supp hp)
  have hJ_cont : ContinuousOn (fun x => Real.sqrt (pullbackGram g ψ e x).det) e.target := by
    intro x₀ hx₀
    have hψe : ContMDiffAt 𝓘(ℝ, Euc 2) (𝓡 3) ω (ψ ∘ e.symm) x₀ :=
      (hψ _).comp x₀ (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hx₀)
    have hij : ∀ i j : Fin 2, ContinuousAt (fun x => pullbackGram g ψ e x i j) x₀ := fun i j =>
      (contMDiffAt_inner_metric g
        (contMDiffAt_mfderiv_vec hψe (EuclideanSpace.single i 1))
        (contMDiffAt_mfderiv_vec hψe (EuclideanSpace.single j 1))).continuousAt
    simp_rw [det_fin2]
    exact (((hij 0 0).mul (hij 1 1)).sub ((hij 0 1).mul (hij 1 0))).sqrt.continuousWithinAt
  have hJ_meas : AEMeasurable
      (fun x => ENNReal.ofReal (Real.sqrt (pullbackGram g ψ e x).det))
      (volume.restrict e.target) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hJ_cont.aestronglyMeasurable e.open_target.measurableSet).aemeasurable
  have hfin_K : (chartAreaMeasure g ψ e) (tsupport ρ) < ⊤ := by
    rw [chartAreaMeasure_apply g ψ e (isClosed_tsupport ρ).measurableSet]
    have hset : e.target ∩ e.symm ⁻¹' tsupport ρ = K := by
      ext x; constructor
      · rintro ⟨hx, hxs⟩; exact ⟨e.symm x, hxs, e.right_inv hx⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨e.map_source (hρ_supp hp),
          by change e.symm (e p) ∈ tsupport ρ; rwa [e.left_inv (hρ_supp hp)]⟩
    rw [hset]
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn (hJ_cont.mono hK_sub)).isBounded.subset_closedBall 0
    refine (setLIntegral_mono' hK.measurableSet fun x hx =>
      ENNReal.ofReal_le_ofReal (q := max B 0) ?_).trans_lt ?_
    · have h0 : ‖Real.sqrt (pullbackGram g ψ e x).det‖ ≤ B :=
        mem_closedBall_zero_iff.mp (hB ⟨x, hx, rfl⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h0
      exact h0.trans (le_max_left B 0)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  -- Reduce integration on `S` to `e.source`, then pull back through `chartAreaMeasure`.
  have hzero_out : ∀ p ∉ e.source, ρ p * u p = 0 := fun p hp => by
    have : ρ p = 0 := by
      by_contra hne; exact hp (hρ_supp (subset_tsupport ρ (Function.mem_support.mpr hne)))
    simp [this]
  have hint_src : IntegrableOn (fun p => ρ p * u p) e.source (inducedAreaMeasure g ψ) := by
    rw [IntegrableOn, inducedAreaMeasure_restrict_chart g (hψ.mdifferentiable omega_ne_zero) he]
    obtain ⟨C, hC⟩ := (isCompact_univ.image (hρ_c.mul hu_c)).isBounded.subset_closedBall 0
    refine Integrable.mono'
      ((integrableOn_const (C := max C 1) hfin_K.ne).integrable_indicator
        (isClosed_tsupport ρ).measurableSet)
      (hρ_c.mul hu_c).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ tsupport ρ
    · rw [indicator_of_mem hp]
      exact (show ‖ρ p * u p‖ ≤ C by simpa using hC ⟨p, mem_univ p, rfl⟩).trans (le_max_left C 1)
    · have : ρ p = 0 := image_eq_zero_of_notMem_tsupport hp
      simp [this, indicator_of_notMem hp]
  have hint_all : Integrable (fun p => ρ p * u p) (inducedAreaMeasure g ψ) := by
    have heq : (fun p => ρ p * u p) = e.source.indicator (fun p => ρ p * u p) := by
      ext p; by_cases hp : p ∈ e.source
      · simp [hp]
      · simp [hp, hzero_out p hp]
    rw [heq]; exact (integrable_indicator_iff e.open_source.measurableSet).mpr hint_src
  refine ⟨hint_all, ?_⟩
  have h1 : (∫ p, ρ p * u p ∂(inducedAreaMeasure g ψ)) =
      ∫ p in e.source, ρ p * u p ∂(inducedAreaMeasure g ψ) := by
    conv_lhs => rw [show (fun p => ρ p * u p) = e.source.indicator (fun p => ρ p * u p) by
      ext p; by_cases hp : p ∈ e.source <;> simp [hp, hzero_out p]]
    rw [integral_indicator e.open_source.measurableSet]
  rw [h1, inducedAreaMeasure_restrict_chart g (hψ.mdifferentiable omega_ne_zero) he]
  unfold chartAreaMeasure
  have hae_sym : AEMeasurable e.symm
      ((volume.restrict e.target).withDensity
        fun x => ENNReal.ofReal (Real.sqrt (pullbackGram g ψ e x).det)) :=
    (aemeasurable_chart_symm e).mono_ac (withDensity_absolutelyContinuous _ _)
  have hρu_m : AEStronglyMeasurable (fun p => ρ p * u p) (chartAreaMeasure g ψ e) :=
    (hρ_c.mul hu_c).aestronglyMeasurable
  rw [integral_map hae_sym hρu_m,
    integral_withDensity_eq_integral_toReal_smul₀ hJ_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun e.open_target.measurableSet fun x _ => ?_
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]; ring

/-- Uniform local holomorphic extension of `(t, s) ↦ √(det(pullbackGram g (ψ t s) e x))` over a
compact subset `K ⊆ e.target`. -/
private lemma complexify_area_density_at
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {δ : ℝ} (hδ : 0 < δ) {ψ : ℝ → ℝ → S → M}
    (hψ_cm : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 3) ω
      (fun q : (ℝ × ℝ) × S => ψ q.1.1 q.1.2 q.2)
      ((Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ×ˢ univ))
    (hψ_emb : ∀ t ∈ Ioo (-δ) δ, ∀ s ∈ Ioo (-δ) δ, IsAnalyticEmbedding (ψ t s))
    {e : OpenPartialHomeomorph S (Euc 2)} (he : e ∈ atlas (Euc 2) S)
    {K : Set (Euc 2)} (hK_sub : K ⊆ e.target) :
    ∀ x₀ ∈ K, ∃ (rx Mx : ℝ) (Jx : (Fin 2 → ℂ) → Euc 2 → ℂ),
      0 < rx ∧ rx < δ ∧ 0 < Mx ∧
      ContinuousOn (fun p : (Fin 2 → ℂ) × Euc 2 => Jx p.1 p.2)
        (ball (0 : Fin 2 → ℂ) rx ×ˢ ball x₀ rx) ∧
      (∀ x ∈ ball x₀ rx, DifferentiableOn ℂ (fun z => Jx z x) (ball (0 : Fin 2 → ℂ) rx)) ∧
      (∀ z ∈ ball (0 : Fin 2 → ℂ) rx, ∀ x ∈ ball x₀ rx, ‖Jx z x‖ ≤ Mx) ∧
      ∀ x ∈ ball x₀ rx, ∀ t ∈ Ioo (-rx) rx, ∀ s ∈ Ioo (-rx) rx,
        Jx (ofRealVec ![t, s]) x = (Real.sqrt (pullbackGram g (ψ t s) e x).det : ℂ) := by
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  let detFn : (Fin 4 → ℝ) → ℝ := fun v =>
    (pullbackGram g (ψ (v 0) (v 1)) e ((eucToVec 2).symm ![v 2, v 3])).det
  intro x₀ hx₀
  let v₀ : Fin 4 → ℝ := ![0, 0, x₀.ofLp 0, x₀.ofLp 1]
  have hx₀_eq : (eucToVec 2).symm ![v₀ 2, v₀ 3] = x₀ := by
    apply (eucToVec 2).injective; ext i; fin_cases i <;> rfl
  have hdet_an : AnalyticAt ℝ detFn v₀ := by
    let mapQ : (Fin 4 → ℝ) → (ℝ × ℝ) × Euc 2 :=
      fun v => ((v 0, v 1), (eucToVec 2).symm ![v 2, v 3])
    have hmapQ : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Euc 2)) ω
        mapQ v₀ := by
      have hc : ∀ k : Fin 4, ContDiffAt ℝ ω (fun v : Fin 4 → ℝ => v k) v₀ :=
        fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).contDiff.contDiffAt
      have h23 : ContDiffAt ℝ ω (fun v : Fin 4 → ℝ => (eucToVec 2).symm ![v 2, v 3]) v₀ :=
        (eucToVec 2).symm.contDiff.contDiffAt.comp v₀
          (contDiffAt_pi.mpr fun i => by fin_cases i <;> [exact hc 2; exact hc 3])
      exact ((hc 0).contMDiffAt.prodMk (hc 1).contMDiffAt).prodMk h23.contMDiffAt
    let Φall : ((ℝ × ℝ) × Euc 2) → M := fun q => ψ q.1.1 q.1.2 (e.symm q.2)
    have hΦall : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Euc 2)) (𝓡 3) ω
        Φall ((0, 0), x₀) :=
      (hψ_cm.contMDiffAt (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
        ⟨⟨h0δ, h0δ⟩, mem_univ _⟩)).comp _
        (contMDiffAt_fst.prodMk ((contMDiffAt_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas he) (hK_sub hx₀)).comp _ contMDiffAt_snd))
    have hij : ∀ i j : Fin 2, AnalyticAt ℝ
        (fun q : (ℝ × ℝ) × Euc 2 => pullbackGram g (ψ q.1.1 q.1.2) e q.2 i j) ((0, 0), x₀) := by
      intro i j
      have hvec : ∀ l : Fin 2,
          ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × Euc 2) ((𝓡 3).prod 𝓘(ℝ, Euc 3)) ω
            (fun q : (ℝ × ℝ) × Euc 2 => Bundle.TotalSpace.mk' (Euc 3) (Φall q)
              (mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ q.1.1 q.1.2 ∘ e.symm) q.2
                (EuclideanSpace.single l 1))) ((0, 0), x₀) := fun l => by
        have hΦall' : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × Euc 2) (𝓡 3) ω Φall ((0, 0), x₀) := by
          rw [contMDiffAt_iff] at hΦall ⊢
          refine ⟨hΦall.1, ?_⟩
          simpa only [extChartAt_prod, extChartAt_model_space_eq_id,
            PartialEquiv.refl_prod_refl, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
            Function.comp_id, ModelWithCorners.range_prod, modelWithCornersSelf_coe,
            Set.range_id, Set.univ_prod_univ] using hΦall.2
        have h1 := contMDiffAt_mfderiv_vec hΦall'
          (((0 : ℝ), (0 : ℝ)), EuclideanSpace.single l (1 : ℝ))
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [((isOpen_Ioo.prod isOpen_Ioo).prod e.open_target).mem_nhds
          ⟨⟨h0δ, h0δ⟩, hK_sub hx₀⟩] with q hq
        congr 1
        have hΦq : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × Euc 2) (𝓡 3) Φall q := by
          have h0 : MDifferentiableAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Euc 2)) (𝓡 3) Φall q :=
            ((hψ_cm.contMDiffAt (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
              ⟨hq.1, mem_univ _⟩)).comp q
              (contMDiffAt_fst.prodMk ((contMDiffAt_symm_of_mem_maximalAtlas
                (IsManifold.subset_maximalAtlas he) hq.2).comp q
                contMDiffAt_snd))).mdifferentiableAt omega_ne_zero
          rw [mdifferentiableAt_iff] at h0 ⊢
          refine ⟨h0.1, ?_⟩
          simpa only [writtenInExtChartAt, extChartAt_prod, extChartAt_model_space_eq_id,
            PartialEquiv.refl_prod_refl, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
            Function.comp_id, ModelWithCorners.range_prod, modelWithCornersSelf_coe,
            Set.range_id, Set.univ_prod_univ] using h0.2
        have hinr : MDifferentiableAt 𝓘(ℝ, Euc 2) 𝓘(ℝ, (ℝ × ℝ) × Euc 2)
            (fun x : Euc 2 => (q.1, x)) q.2 :=
          (hasFDerivAt_prodMk_right q.1 q.2).differentiableAt.mdifferentiableAt
        have hc := DFunLike.congr_fun
          (mfderiv_comp (g := Φall) (f := fun x : Euc 2 => (q.1, x)) q.2 hΦq hinr)
          (EuclideanSpace.single l 1)
        change mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ q.1.1 q.1.2 ∘ e.symm) q.2
            (EuclideanSpace.single l 1) =
          mfderiv 𝓘(ℝ, (ℝ × ℝ) × Euc 2) (𝓡 3) Φall q
            (mfderiv 𝓘(ℝ, Euc 2) 𝓘(ℝ, (ℝ × ℝ) × Euc 2) (fun x : Euc 2 => (q.1, x)) q.2
              (EuclideanSpace.single l 1)) at hc
        rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_right q.1 q.2).fderiv] at hc
        exact hc
      exact contMDiffAt_inner_metric g (hvec i) (hvec j)
    have hdetQ : AnalyticAt ℝ
        (fun q : (ℝ × ℝ) × Euc 2 => (pullbackGram g (ψ q.1.1 q.1.2) e q.2).det) ((0, 0), x₀) := by
      simp_rw [det_fin2]
      exact ((hij 0 0).mul (hij 1 1)).sub ((hij 0 1).mul (hij 1 0))
    have hmq_an : AnalyticAt ℝ mapQ v₀ := by
      have hmapQ' : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, (ℝ × ℝ) × Euc 2) ω mapQ v₀ := by
        simp_rw +instances [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact hmapQ
      exact hmapQ'.contDiffAt.analyticAt
    have hmq0 : mapQ v₀ = ((0, 0), x₀) :=
      Prod.ext rfl (by dsimp only [mapQ, v₀]; exact hx₀_eq)
    exact (hmq0 ▸ hdetQ).comp hmq_an
  obtain ⟨R, M₁, cD, hR, hM₁, hcD_diff, hcD_bd, hcD_real⟩ := complexify_analyticAt hdet_an
  set d₀ : ℝ := detFn v₀
  have hd₀ : 0 < d₀ := by
    dsimp only [d₀, detFn, v₀]; rw [hx₀_eq]
    exact pullbackGram_det_pos g ((hψ_emb 0 h0δ 0 h0δ).1.mdifferentiable omega_ne_zero)
      (hψ_emb 0 h0δ 0 h0δ).2.2 he (hK_sub hx₀)
  have hcD0 : cD (ofRealVec v₀) = (d₀ : ℂ) := hcD_real v₀ (mem_ball_self hR)
  have hre_pos : ∀ᶠ w in 𝓝 (ofRealVec v₀), 0 < (cD w).re := by
    have hc : ContinuousAt (fun w => (cD w).re) (ofRealVec v₀) :=
      Complex.continuous_re.continuousAt.comp
        (hcD_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR)))
    exact hc.eventually (lt_mem_nhds (by change 0 < (cD (ofRealVec v₀)).re; simp [hcD0, hd₀]))
  obtain ⟨r₁, hr₁, hbr₁⟩ := Metric.eventually_nhds_iff.mp hre_pos
  set rx : ℝ := min (min R r₁) (δ / 2)
  have hrx : 0 < rx := lt_min (lt_min hR hr₁) (half_pos hδ)
  let emb (z : Fin 2 → ℂ) (x : Euc 2) : Fin 4 → ℂ := ![z 0, z 1, (x.ofLp 0 : ℂ), (x.ofLp 1 : ℂ)]
  have hemb_ball : ∀ z ∈ ball (0 : Fin 2 → ℂ) rx, ∀ x ∈ ball x₀ rx,
      emb z x ∈ ball (ofRealVec v₀) (min R r₁) := fun z hz x hx => by
    have hzn : ‖z‖ < rx := by simpa [mem_ball] using hz
    have hxn : ‖x - x₀‖ < rx := by simpa [mem_ball, dist_eq_norm] using hx
    have hle : rx ≤ min R r₁ := min_le_left _ _
    rw [mem_ball, dist_eq_norm, pi_norm_lt_iff (lt_min hR hr₁)]
    intro k; fin_cases k
    · simpa [emb, ofRealVec, v₀] using ((norm_le_pi_norm z 0).trans_lt hzn).trans_le hle
    · simpa [emb, ofRealVec, v₀] using ((norm_le_pi_norm z 1).trans_lt hzn).trans_le hle
    · simpa [emb, ofRealVec, v₀, ← Complex.ofReal_sub] using
        ((PiLp.norm_apply_le (x - x₀) 0).trans_lt hxn).trans_le hle
    · simpa [emb, ofRealVec, v₀, ← Complex.ofReal_sub] using
        ((PiLp.norm_apply_le (x - x₀) 1).trans_lt hxn).trans_le hle
  let Jx (z : Fin 2 → ℂ) (x : Euc 2) : ℂ := (cD (emb z x)) ^ ((1 / 2 : ℂ))
  have hemb_c : Continuous (fun p : (Fin 2 → ℂ) × Euc 2 => emb p.1 p.2) := by
    refine continuous_pi fun k => ?_; fin_cases k
    · exact (continuous_apply (0 : Fin 2)).comp continuous_fst
    · exact (continuous_apply (1 : Fin 2)).comp continuous_fst
    · exact Complex.continuous_ofReal.comp
        (((ContinuousLinearMap.proj 0).comp (eucToVec 2).toContinuousLinearMap).continuous.comp
          continuous_snd)
    · exact Complex.continuous_ofReal.comp
        (((ContinuousLinearMap.proj 1).comp (eucToVec 2).toContinuousLinearMap).continuous.comp
          continuous_snd)
  have hJx_c : ContinuousOn (fun p : (Fin 2 → ℂ) × Euc 2 => Jx p.1 p.2)
      (ball (0 : Fin 2 → ℂ) rx ×ˢ ball x₀ rx) := by
    intro p hp
    have hm := hemb_ball p.1 hp.1 p.2 hp.2
    have hre : 0 < (cD (emb p.1 p.2)).re :=
      hbr₁ (mem_ball.mp (ball_subset_ball (min_le_right _ _) hm))
    have hcD_at : ContinuousAt (fun q : (Fin 2 → ℂ) × Euc 2 => cD (emb q.1 q.2)) p :=
      ContinuousAt.comp (g := cD) (f := fun q : (Fin 2 → ℂ) × Euc 2 => emb q.1 q.2)
        (hcD_diff.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (ball_subset_ball (min_le_left _ _) hm))) hemb_c.continuousAt
    exact (hcD_at.cpow continuousAt_const (Or.inl hre)).continuousWithinAt
  have hJx_d : ∀ x ∈ ball x₀ rx,
      DifferentiableOn ℂ (fun z => Jx z x) (ball (0 : Fin 2 → ℂ) rx) := fun x hx z hz => by
    have hm := hemb_ball z hz x hx
    have hre : 0 < (cD (emb z x)).re := hbr₁ (mem_ball.mp (ball_subset_ball (min_le_right _ _) hm))
    have hemb_d : DifferentiableAt ℂ (fun w => emb w x) z := by
      rw [differentiableAt_pi]; intro k; fin_cases k
      · exact differentiable_apply 0 z
      · exact differentiable_apply 1 z
      · exact differentiableAt_const _
      · exact differentiableAt_const _
    have hd1 := (hcD_diff.differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball (min_le_left _ _) hm))).comp z hemb_d
    exact (hd1.cpow_const (Or.inl hre)).differentiableWithinAt
  set Mx : ℝ := Real.sqrt M₁ + 1
  have hJx_bd : ∀ z ∈ ball (0 : Fin 2 → ℂ) rx, ∀ x ∈ ball x₀ rx, ‖Jx z x‖ ≤ Mx :=
    fun z hz x hx => by
      have hm := hemb_ball z hz x hx
      have hre : 0 < (cD (emb z x)).re :=
        hbr₁ (mem_ball.mp (ball_subset_ball (min_le_right _ _) hm))
      have hne : cD (emb z x) ≠ 0 := fun h0 => by simp [h0] at hre
      have hbd1 : ‖cD (emb z x)‖ ≤ M₁ := hcD_bd _ (ball_subset_ball (min_le_left _ _) hm)
      have hnm : ‖Jx z x‖ = Real.sqrt ‖cD (emb z x)‖ := by
        dsimp only [Jx]
        rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp, Complex.mul_re, Complex.log_re,
          show ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) by norm_num,
          show ((1 / 2 : ℂ)).im = 0 by norm_num, mul_zero, sub_zero,
          ← Real.rpow_def_of_pos (norm_pos_iff.mpr hne), Real.sqrt_eq_rpow]
      rw [hnm]; dsimp only [Mx]; linarith [Real.sqrt_le_sqrt hbd1]
  -- Ensure `ball x₀ rx ⊆ e.target` by shrinking `rx` slightly.
  obtain ⟨re, hre_pos, hbre⟩ := Metric.isOpen_iff.mp e.open_target x₀ (hK_sub hx₀)
  set rx' : ℝ := min rx re
  have hrx' : 0 < rx' := lt_min hrx hre_pos
  have hle1 : rx' ≤ rx := min_le_left _ _
  refine ⟨rx', Mx, Jx, hrx', hle1.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ)),
    by dsimp only [Mx]; positivity,
    hJx_c.mono (Set.prod_mono (ball_subset_ball hle1) (ball_subset_ball hle1)),
    fun x hx => (hJx_d x (ball_subset_ball hle1 hx)).mono (ball_subset_ball hle1),
    fun z hz x hx => hJx_bd z (ball_subset_ball hle1 hz) x (ball_subset_ball hle1 hx),
    fun x hx t ht s hs => ?_⟩
  -- Direct computation of `Jx` at real `(t, s)` from `hbre`.
  let vr : Fin 4 → ℝ := ![t, s, x.ofLp 0, x.ofLp 1]
  have hz : ofRealVec ![t, s] ∈ ball (0 : Fin 2 → ℂ) rx := by
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff hrx]
    intro j; fin_cases j
    · simpa [ofRealVec] using (abs_lt.mpr ht).trans_le hle1
    · simpa [ofRealVec] using (abs_lt.mpr hs).trans_le hle1
  have hemb_eq : emb (ofRealVec ![t, s]) x = ofRealVec vr := by ext k; fin_cases k <;> rfl
  have hvr_ball : vr ∈ ball v₀ R := by
    have hm := ball_subset_ball (min_le_left _ _) (hemb_ball _ hz x (ball_subset_ball hle1 hx))
    rw [hemb_eq, mem_ball, dist_eq_norm, ← ofRealVec_sub, norm_ofRealVec] at hm
    rwa [mem_ball, dist_eq_norm]
  have hx_eq : (eucToVec 2).symm ![vr 2, vr 3] = x := by
    apply (eucToVec 2).injective; ext i; fin_cases i <;> rfl
  have hxd : 0 < detFn vr := by
    have hre_v := hbr₁ (mem_ball.mp (ball_subset_ball (min_le_right _ _)
      (hemb_ball _ hz x (ball_subset_ball hle1 hx))))
    rwa [hemb_eq, hcD_real vr hvr_ball, Complex.ofReal_re] at hre_v
  have hdv_eq : detFn vr = (pullbackGram g (ψ t s) e x).det := by
    dsimp only [detFn, vr, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hx_eq]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hdv_eq] at hxd
  dsimp only [Jx]
  rw [hemb_eq, hcD_real vr hvr_ball, hdv_eq, hhalf, ← Complex.ofReal_cpow hxd.le,
    Real.sqrt_eq_rpow]

private lemma complexify_area_density_on_compact
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {δ : ℝ} (hδ : 0 < δ) {ψ : ℝ → ℝ → S → M}
    (hψ_cm : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 3) ω
      (fun q : (ℝ × ℝ) × S => ψ q.1.1 q.1.2 q.2)
      ((Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ×ˢ univ))
    (hψ_emb : ∀ t ∈ Ioo (-δ) δ, ∀ s ∈ Ioo (-δ) δ, IsAnalyticEmbedding (ψ t s))
    {e : OpenPartialHomeomorph S (Euc 2)} (he : e ∈ atlas (Euc 2) S)
    {K : Set (Euc 2)} (hK : IsCompact K) (hK_sub : K ⊆ e.target) :
    ∃ (r M₀ : ℝ) (cJ : (Fin 2 → ℂ) → Euc 2 → ℂ),
      0 < r ∧ r < δ ∧ 0 < M₀ ∧
      (∀ x ∈ K, ContinuousOn (fun z => cJ z x) (ball (0 : Fin 2 → ℂ) r)) ∧
      (∀ x ∈ K, ∀ z ∈ ball (0 : Fin 2 → ℂ) r, ∀ j : Fin 2,
        DifferentiableAt ℂ (fun w : ℂ => cJ (Function.update z j w) x) (z j)) ∧
      (∀ z ∈ ball (0 : Fin 2 → ℂ) r, ContinuousOn (cJ z) K) ∧
      (∀ x ∈ K, ∀ z ∈ ball (0 : Fin 2 → ℂ) r, ‖cJ z x‖ ≤ M₀) ∧
      ∀ x ∈ K, ∀ t ∈ Ioo (-r) r, ∀ s ∈ Ioo (-r) r,
        cJ (ofRealVec ![t, s]) x =
          (Real.sqrt (pullbackGram g (ψ t s) e x).det : ℂ) := by
  by_cases hKne : K.Nonempty
  swap
  · refine ⟨δ / 2, 1, fun _ _ => 0, half_pos hδ, half_lt_self hδ, zero_lt_one,
      fun x hx => (hKne ⟨x, hx⟩).elim, fun x hx => (hKne ⟨x, hx⟩).elim,
      fun _ _ x hx => (hKne ⟨x, hx⟩).elim, fun x hx => (hKne ⟨x, hx⟩).elim,
      fun x hx => (hKne ⟨x, hx⟩).elim⟩
  have hloc := complexify_area_density_at g hδ hψ_cm hψ_emb he hK_sub
  choose rxf Mxf Jxf hrxf hrxf_lt hMxf hJxf_c hJxf_d hJxf_bd hJxf_real using hloc
  obtain ⟨Gsub, hGsub_cov⟩ := hK.elim_nhds_subcover' (fun x hx => ball x (rxf x hx))
    fun x hx => isOpen_ball.mem_nhds (mem_ball_self (hrxf x hx))
  let G : Finset (Euc 2) := Gsub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hG_sub : ∀ x ∈ G, x ∈ K := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  have hG_cov : K ⊆ ⋃ x, ⋃ (hx : x ∈ G), ball x (rxf x (hG_sub x hx)) := by
    intro y hy
    obtain ⟨x, hxG, hyx⟩ := mem_iUnion₂.mp (hGsub_cov hy)
    exact mem_iUnion₂.mpr ⟨x.1, Finset.mem_map.mpr ⟨x, hxG, rfl⟩, hyx⟩
  have hGne : G.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hG_cov hx₀)
    exact ⟨x, hx⟩
  obtain ⟨r, hr, hr_lt, hr_le⟩ :
      ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∀ x : {x // x ∈ G}, r ≤ rxf x.1 (hG_sub x.1 x.2) := by
    refine ⟨G.attach.inf' (Finset.attach_nonempty_iff.mpr hGne)
      fun x => rxf x.1 (hG_sub x.1 x.2),
      (Finset.lt_inf'_iff _).mpr fun x _ => hrxf x.1 (hG_sub x.1 x.2), ?_,
      fun x => Finset.inf'_le (fun y : {y // y ∈ G} => rxf y.1 (hG_sub y.1 y.2))
        (Finset.mem_attach G x)⟩
    obtain ⟨x₀, hx₀⟩ := hGne
    exact (Finset.inf'_le (fun y : {y // y ∈ G} => rxf y.1 (hG_sub y.1 y.2))
      (Finset.mem_attach G ⟨x₀, hx₀⟩)).trans_lt (hrxf_lt x₀ (hG_sub x₀ hx₀))
  obtain ⟨M₀, hM₀, hM₀_ge⟩ :
      ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ x : {x // x ∈ G}, Mxf x.1 (hG_sub x.1 x.2) ≤ M₀ := by
    refine ⟨G.attach.sup' (Finset.attach_nonempty_iff.mpr hGne)
      fun x => Mxf x.1 (hG_sub x.1 x.2), ?_,
      fun x => Finset.le_sup' (fun y : {y // y ∈ G} => Mxf y.1 (hG_sub y.1 y.2))
        (Finset.mem_attach G x)⟩
    obtain ⟨x₀, hx₀⟩ := hGne
    exact lt_of_lt_of_le (hMxf x₀ (hG_sub x₀ hx₀))
      (Finset.le_sup' (fun y : {y // y ∈ G} => Mxf y.1 (hG_sub y.1 y.2))
        (Finset.mem_attach G ⟨x₀, hx₀⟩))
  -- Identity theorem on `ball (0 : Fin 2 → ℂ) r`: two holomorphic extensions agreeing on `(-r, r)²`
  -- agree on all of `ball (0 : Fin 2 → ℂ) r`!
  have h1d_id : ∀ {g₁ g₂ : ℂ → ℂ},
      DifferentiableOn ℂ g₁ (ball 0 r) → DifferentiableOn ℂ g₂ (ball 0 r) →
      (∀ t ∈ Ioo (-r) r, g₁ (t : ℂ) = g₂ (t : ℂ)) →
      ∀ w ∈ ball (0 : ℂ) r, g₁ w = g₂ w := by
    intro g₁ g₂ hd₁ hd₂ hreal w hw
    have han₁ : AnalyticOnNhd ℂ g₁ (ball 0 r) :=
      fun u hu => hd₁.analyticAt (isOpen_ball.mem_nhds hu)
    have han₂ : AnalyticOnNhd ℂ g₂ (ball 0 r) :=
      fun u hu => hd₂.analyticAt (isOpen_ball.mem_nhds hu)
    have hfreq : ∃ᶠ u in 𝓝[≠] (0 : ℂ), g₁ u = g₂ u := by
      rw [Filter.frequently_iff]; intro V hV
      rw [mem_nhdsWithin] at hV
      obtain ⟨U, hUo, h0U, hUV⟩ := hV
      obtain ⟨η, hη, hbη⟩ := Metric.isOpen_iff.mp hUo 0 h0U
      set t : ℝ := min (η / 2) (r / 2)
      have ht : 0 < t := lt_min (half_pos hη) (half_pos hr)
      have htη : t < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
      refine ⟨(t : ℂ), hUV ⟨hbη (by simp [abs_of_pos ht, htη]),
        Complex.ofReal_ne_zero.mpr ht.ne'⟩,
        hreal t ⟨by linarith [min_le_right (η / 2) (r / 2)],
          lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)⟩⟩
    exact han₁.eqOn_of_preconnected_of_frequently_eq han₂ (convex_ball 0 r).isPreconnected
      (mem_ball_self hr) hfreq hw
  have hagree : ∀ (x₁ x₂ : {x // x ∈ G}) (x : Euc 2),
      x ∈ ball x₁.1 (rxf x₁.1 (hG_sub x₁.1 x₁.2)) →
      x ∈ ball x₂.1 (rxf x₂.1 (hG_sub x₂.1 x₂.2)) →
      ∀ z ∈ ball (0 : Fin 2 → ℂ) r,
        Jxf x₁.1 (hG_sub x₁.1 x₁.2) z x = Jxf x₂.1 (hG_sub x₂.1 x₂.2) z x := by
    intro x₁ x₂ x hx₁ hx₂ z hz
    have hr1 : r ≤ rxf x₁.1 (hG_sub x₁.1 x₁.2) := hr_le x₁
    have hr2 : r ≤ rxf x₂.1 (hG_sub x₂.1 x₂.2) := hr_le x₂
    have hd1 : DifferentiableOn ℂ (fun w => Jxf x₁.1 (hG_sub x₁.1 x₁.2) w x) (ball 0 r) :=
      (hJxf_d x₁.1 (hG_sub x₁.1 x₁.2) x hx₁).mono (ball_subset_ball hr1)
    have hd2 : DifferentiableOn ℂ (fun w => Jxf x₂.1 (hG_sub x₂.1 x₂.2) w x) (ball 0 r) :=
      (hJxf_d x₂.1 (hG_sub x₂.1 x₂.2) x hx₂).mono (ball_subset_ball hr2)
    have hzn : ∀ j : Fin 2, ‖z j‖ < r := fun j =>
      (norm_le_pi_norm z j).trans_lt (by simpa [mem_ball] using hz)
    have hlin_d : ∀ (a : ℂ) (k : Fin 2),
        Differentiable ℂ (fun u : ℂ => if k = 0 then (![u, a] : Fin 2 → ℂ) else ![a, u]) := by
      intro a k; fin_cases k
      · change Differentiable ℂ
          (fun u : ℂ => if (0 : Fin 2) = 0 then (![u, a] : Fin 2 → ℂ) else ![a, u])
        simp only [if_true]; rw [differentiable_pi]
        intro j; fin_cases j <;> simp [differentiable_const]
      · change Differentiable ℂ
          (fun u : ℂ => if (1 : Fin 2) = 0 then (![u, a] : Fin 2 → ℂ) else ![a, u])
        simp only [if_false, one_ne_zero]; rw [differentiable_pi]; intro j
        fin_cases j <;> simp [differentiable_const]
    have hstep1 : ∀ t ∈ Ioo (-r) r, ∀ w ∈ ball (0 : ℂ) r,
        Jxf x₁.1 (hG_sub x₁.1 x₁.2) ![(t : ℂ), w] x =
          Jxf x₂.1 (hG_sub x₂.1 x₂.2) ![(t : ℂ), w] x := fun t ht => by
      have hmap : MapsTo (fun u : ℂ => (![(t : ℂ), u] : Fin 2 → ℂ)) (ball 0 r) (ball 0 r) := by
        intro u hu; rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr]
        intro j; fin_cases j
        · simpa using abs_lt.mpr ht
        · simpa [mem_ball] using hu
      refine h1d_id (hd1.comp (by simpa using (hlin_d (t : ℂ) 1).differentiableOn) hmap)
        (hd2.comp (by simpa using (hlin_d (t : ℂ) 1).differentiableOn) hmap) fun s hs => ?_
      have heq_v : (![(t : ℂ), (s : ℂ)] : Fin 2 → ℂ) = ofRealVec ![t, s] := by
        ext j; fin_cases j <;> rfl
      change Jxf x₁.1 (hG_sub x₁.1 x₁.2) ![(t : ℂ), (s : ℂ)] x =
        Jxf x₂.1 (hG_sub x₂.1 x₂.2) ![(t : ℂ), (s : ℂ)] x
      rw [heq_v]
      rw [hJxf_real x₁.1 (hG_sub x₁.1 x₁.2) x hx₁ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          s ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        hJxf_real x₂.1 (hG_sub x₂.1 x₂.2) x hx₂ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    have hmap0 : MapsTo (fun u : ℂ => (![u, z 1] : Fin 2 → ℂ)) (ball 0 r) (ball 0 r) := by
      intro u hu; rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr]
      intro j; fin_cases j
      · simpa [mem_ball] using hu
      · simpa using hzn 1
    have hpair_z : (![z 0, z 1] : Fin 2 → ℂ) = z := by ext j; fin_cases j <;> rfl
    rw [← hpair_z]
    exact h1d_id (hd1.comp (by simpa using (hlin_d (z 1) 0).differentiableOn) hmap0)
      (hd2.comp (by simpa using (hlin_d (z 1) 0).differentiableOn) hmap0)
      (fun t ht => hstep1 t ht (z 1) (by simpa [mem_ball] using hzn 1))
      (z 0) (by simpa [mem_ball] using hzn 0)
  have hsel : ∀ x : Euc 2, x ∈ K → ∃ g₀ : {y // y ∈ G},
      x ∈ ball g₀.1 (rxf g₀.1 (hG_sub g₀.1 g₀.2)) := fun x hx => by
    obtain ⟨y, hyG, hxy⟩ := mem_iUnion₂.mp (hG_cov hx)
    exact ⟨⟨y, hyG⟩, hxy⟩
  classical
  let cJ (z : Fin 2 → ℂ) (x : Euc 2) : ℂ :=
    if hx : x ∈ K then
      let g₀ := Classical.choose (hsel x hx)
      Jxf g₀.1 (hG_sub g₀.1 g₀.2) z x
    else 0
  have hcJ_eq : ∀ (g₀ : {y // y ∈ G}) {x : Euc 2}, x ∈ K →
      x ∈ ball g₀.1 (rxf g₀.1 (hG_sub g₀.1 g₀.2)) →
      ∀ z ∈ ball (0 : Fin 2 → ℂ) r,
        cJ z x = Jxf g₀.1 (hG_sub g₀.1 g₀.2) z x := fun g₀ {x} hx hxg z hz => by
    dsimp only [cJ]; rw [dif_pos hx]
    exact hagree (Classical.choose (hsel x hx)) g₀ x (Classical.choose_spec (hsel x hx)) hxg z hz
  refine ⟨r, M₀, cJ, hr, hr_lt, hM₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    let g₀ := Classical.choose (hsel x hx)
    have hr0 : r ≤ rxf g₀.1 (hG_sub g₀.1 g₀.2) := hr_le g₀
    exact ((hJxf_d g₀.1 (hG_sub g₀.1 g₀.2) x
      (Classical.choose_spec (hsel x hx))).continuousOn.mono (ball_subset_ball hr0)).congr
      fun z _ => by dsimp only [cJ, g₀]; rw [dif_pos hx]
  · intro x hx z hz j
    let g₀ := Classical.choose (hsel x hx)
    have hr0 : r ≤ rxf g₀.1 (hG_sub g₀.1 g₀.2) := hr_le g₀
    have hupd_d : DifferentiableAt ℂ (fun w : ℂ => Function.update z j w) (z j) :=
      differentiableAt_pi.mpr fun i => by
        by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij, differentiableAt_const]
    have hd0 : DifferentiableAt ℂ (fun v => Jxf g₀.1 (hG_sub g₀.1 g₀.2) v x)
        (Function.update z j (z j)) := by
      rw [Function.update_eq_self]
      exact (hJxf_d g₀.1 (hG_sub g₀.1 g₀.2) x
        (Classical.choose_spec (hsel x hx))).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hr0 hz))
    have hd := hd0.comp (z j) hupd_d
    exact hd.congr_of_eventuallyEq (by
      have hzj : Function.update z j (z j) ∈ ball (0 : Fin 2 → ℂ) r := by
        rwa [Function.update_eq_self]
      filter_upwards [hupd_d.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hzj)] with w _
      dsimp only [cJ, g₀, Function.comp_apply]; rw [dif_pos hx])
  · intro z hz x hx
    let g₀ := Classical.choose (hsel x hx)
    have hxg := Classical.choose_spec (hsel x hx)
    have hr0 : r ≤ rxf g₀.1 (hG_sub g₀.1 g₀.2) := hr_le g₀
    have hpt : (z, x) ∈ ball (0 : Fin 2 → ℂ) (rxf g₀.1 (hG_sub g₀.1 g₀.2)) ×ˢ
        ball g₀.1 (rxf g₀.1 (hG_sub g₀.1 g₀.2)) := ⟨ball_subset_ball hr0 hz, hxg⟩
    have hc : ContinuousAt (fun y => Jxf g₀.1 (hG_sub g₀.1 g₀.2) z y) x :=
      ContinuousAt.comp (g := fun p : (Fin 2 → ℂ) × Euc 2 => Jxf g₀.1 (hG_sub g₀.1 g₀.2) p.1 p.2)
        ((hJxf_c g₀.1 (hG_sub g₀.1 g₀.2)).continuousAt
          ((isOpen_ball.prod isOpen_ball).mem_nhds hpt))
        (continuous_const.prodMk continuous_id').continuousAt
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (hcJ_eq g₀ hx hxg z hz)
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxg), self_mem_nhdsWithin]
      with y hyb hyK using hcJ_eq g₀ hyK hyb z hz
  · intro x hx z hz
    let g₀ := Classical.choose (hsel x hx)
    have hr0 : r ≤ rxf g₀.1 (hG_sub g₀.1 g₀.2) := hr_le g₀
    simp only [cJ, dif_pos hx]
    exact (hJxf_bd g₀.1 (hG_sub g₀.1 g₀.2) z (ball_subset_ball hr0 hz) x
      (Classical.choose_spec (hsel x hx))).trans (hM₀_ge g₀)
  · intro x hx t ht s hs
    let g₀ := Classical.choose (hsel x hx)
    have hr0 : r ≤ rxf g₀.1 (hG_sub g₀.1 g₀.2) := hr_le g₀
    simp only [cJ, dif_pos hx]
    exact hJxf_real g₀.1 (hG_sub g₀.1 g₀.2) x (Classical.choose_spec (hsel x hx))
      t ⟨by linarith [ht.1], by linarith [ht.2]⟩ s ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Proof of `OMA.S_mo_421824.main`. -/
private theorem exists_area_preserving_variation
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
    {φ : S → M} (hφ : IsAnalyticEmbedding φ)
    {N : ∀ p : S, TangentSpace (𝓡 3) (φ p)} (hN : IsUnitNormalField g φ N)
    (hreg : ¬ IsMinimalEmbedding g φ N)
    {f : S → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ω f)
    (horth : ∫ p, f p * meanCurvature g φ N p ∂(inducedAreaMeasure g φ) = 0) :
    ∃ (ε : ℝ) (Φ : ℝ → S → M),
      IsAnalyticAreaPreservingVariation g φ N f ε Φ := by
  let H : S → ℝ := meanCurvature g φ N
  have hH : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ω H := contMDiff_meanCurvature g hφ hN
  obtain ⟨p_nz, hp_nz⟩ : ∃ p : S, H p ≠ 0 := by
    unfold IsMinimalEmbedding at hreg; push Not at hreg; exact hreg
  -- Two-parameter real-analytic normal variation `ψ t s p = exp_{φ p}((t f p + s H p) N p)`.
  obtain ⟨δ, ψ, hδ, hψ_cm, hψ0, hψv, hψ_emb⟩ :=
    exists_two_param_variation g hφ hN hf hH
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  -- Finite smooth partition of unity on compact `S` subordinate to atlas charts.
  obtain ⟨pou, hpou_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source
    (I := 𝓡 2) (M := S)
  have hfin_supp : (Function.support fun i : S => (pou i : S → ℝ)).Finite := by
    have hlf := pou.locallyFinite
    choose U hU_nhds hU_fin using fun p : S => hlf p
    choose V hVU hVo hpV using fun p : S => mem_nhds_iff.mp (hU_nhds p)
    obtain ⟨C, hC_cov⟩ := isCompact_univ.elim_finite_subcover V hVo
      fun p _ => mem_iUnion.mpr ⟨p, hpV p⟩
    refine (C.finite_toSet.biUnion fun p _ => hU_fin p).subset ?_
    intro i hi
    obtain ⟨q, hqi⟩ : ∃ q : S, pou i q ≠ 0 := by
      by_contra h; push Not at h; exact hi (funext h)
    obtain ⟨p, hpC, hqV⟩ := mem_iUnion₂.mp (hC_cov (mem_univ q))
    exact mem_iUnion₂.mpr ⟨p, hpC, ⟨q, hqi, hVU p hqV⟩⟩
  let idxSet : Finset S := hfin_supp.toFinset
  have hsum_pou : ∀ q : S, (∑ i ∈ idxSet, pou i q) = 1 := fun q => by
    rw [← pou.sum_eq_one (mem_univ q), finsum_eq_sum_of_support_subset _ fun i hi => by
      exact hfin_supp.mem_toFinset.mpr fun h0 => hi (congrFun h0 q)]
  have hpou_c : ∀ i : S, Continuous (pou i) := fun i => (pou i).2.continuous
  have hpou_nn : ∀ (i q : S), 0 ≤ pou i q := fun i q => pou.nonneg i q
  have hpou_le1 : ∀ (i q : S), pou i q ≤ 1 := fun i q => pou.le_one i q
  have hpou_tsupp : ∀ i : S, tsupport (pou i) ⊆ (chartAt (Euc 2) i).source :=
    fun i => hpou_sub i
  -- Integral formula for `surfaceArea g (ψ t s)` and `∫ u dA_φ`.
  have hint_decomp : ∀ {ξ : S → M}, ContMDiff (𝓡 2) (𝓡 3) ω ξ →
      ∀ {v : S → ℝ}, Continuous v →
      Integrable v (inducedAreaMeasure g ξ) ∧
      (∫ q, v q ∂(inducedAreaMeasure g ξ)) =
        ∑ i ∈ idxSet, ∫ x in (chartAt (Euc 2) i).target,
          pou i ((chartAt (Euc 2) i).symm x) * v ((chartAt (Euc 2) i).symm x) *
            Real.sqrt (pullbackGram g ξ (chartAt (Euc 2) i) x).det := by
    intro ξ hξ v hv
    have hparts := fun i : S =>
      integral_chart_partition g hξ (chart_mem_atlas (Euc 2) i) (hpou_c i) (hpou_tsupp i) hv
    have hv_eq : v = fun q => ∑ i ∈ idxSet, pou i q * v q := by
      ext q; rw [← Finset.sum_mul, hsum_pou q, one_mul]
    refine ⟨?_, ?_⟩
    · rw [hv_eq]; exact integrable_finsetSum idxSet fun i _ => (hparts i).1
    · conv_lhs => rw [hv_eq]
      rw [integral_finsetSum idxSet fun i _ => (hparts i).1]
      exact Finset.sum_congr rfl fun i _ => (hparts i).2
  have harea_eq : ∀ {ξ : S → M}, ContMDiff (𝓡 2) (𝓡 3) ω ξ →
      surfaceArea g ξ =
        ∑ i ∈ idxSet, ∫ x in (chartAt (Euc 2) i).target,
          pou i ((chartAt (Euc 2) i).symm x) *
            Real.sqrt (pullbackGram g ξ (chartAt (Euc 2) i) x).det := by
    intro ξ hξ
    obtain ⟨hint1, heq1⟩ := hint_decomp hξ (continuous_const : Continuous fun _ : S => (1 : ℝ))
    have hfin : inducedAreaMeasure g ξ univ ≠ ⊤ := by
      rw [← integrableOn_univ, integrableOn_const_iff] at hint1
      exact (hint1.resolve_left (by simp)).ne
    have h1 : (∫ _ : S, (1 : ℝ) ∂(inducedAreaMeasure g ξ)) = surfaceArea g ξ := by
      unfold surfaceArea
      rw [← setIntegral_univ, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
    rw [← h1, heq1]
    exact Finset.sum_congr rfl fun i _ => by simp only [mul_one]
  -- Strict positivity `0 < ∫ q, (H q) ^ 2 ∂(inducedAreaMeasure g φ)`.
  have hH2_pos : 0 < ∫ q, (H q) ^ 2 ∂(inducedAreaMeasure g φ) := by
    obtain ⟨hintH2, _⟩ := hint_decomp hφ.1 (hH.continuous.pow 2)
    set cH : ℝ := (H p_nz) ^ 2 / 2
    have hcH : 0 < cH := by dsimp only [cH]; exact half_pos (sq_pos_of_ne_zero hp_nz)
    let e0 := chartAt (Euc 2) p_nz
    have hev : ∀ᶠ q in 𝓝 p_nz, cH ≤ (H q) ^ 2 :=
      ((hH.continuous.pow 2).continuousAt.eventually
        (lt_mem_nhds (show cH < H p_nz ^ 2 by
          have := sq_pos_of_ne_zero hp_nz; dsimp only [cH]; linarith))).mono fun _ h => h.le
    obtain ⟨W0, hW0_sub, hW0_op, hpW0⟩ := mem_nhds_iff.mp
      (inter_mem (e0.open_source.mem_nhds (mem_chart_source _ p_nz)) hev)
    obtain ⟨r0, hr0, hbr0⟩ := Metric.isOpen_iff.mp (e0.isOpen_inter_preimage_symm hW0_op)
      (e0 p_nz) ⟨e0.map_source (mem_chart_source _ p_nz),
        by change e0.symm (e0 p_nz) ∈ W0; rwa [e0.left_inv (mem_chart_source _ p_nz)]⟩
    let B0 : Set (Euc 2) := closedBall (e0 p_nz) (r0 / 2)
    have hB0_sub : B0 ⊆ e0.target ∩ e0.symm ⁻¹' W0 :=
      (closedBall_subset_ball (half_lt_self hr0)).trans hbr0
    have hJ0_pos : ∀ x ∈ B0, 0 < Real.sqrt (pullbackGram g φ e0 x).det := fun x hx =>
      Real.sqrt_pos.mpr (pullbackGram_det_pos g (hφ.1.mdifferentiable omega_ne_zero) hφ.2.2
        (chart_mem_atlas _ p_nz) (hB0_sub hx).1)
    have hJ0_c : ContinuousOn (fun x => Real.sqrt (pullbackGram g φ e0 x).det) B0 := by
      intro x hx
      have hφe : ContMDiffAt 𝓘(ℝ, Euc 2) (𝓡 3) ω (φ ∘ e0.symm) x :=
        (hφ.1 _).comp x (contMDiffAt_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (chart_mem_atlas _ p_nz)) (hB0_sub hx).1)
      have hij : ∀ i j, ContinuousAt (fun z => pullbackGram g φ e0 z i j) x := fun i j =>
        (contMDiffAt_inner_metric g
          (contMDiffAt_mfderiv_vec hφe (EuclideanSpace.single i 1))
          (contMDiffAt_mfderiv_vec hφe (EuclideanSpace.single j 1))).continuousAt
      simp_rw [det_fin2]
      exact (((hij 0 0).mul (hij 1 1)).sub ((hij 0 1).mul (hij 1 0))).sqrt.continuousWithinAt
    obtain ⟨xm, hxm, hminJ⟩ := (isCompact_closedBall (e0 p_nz) (r0 / 2)).exists_isMinOn
      ⟨e0 p_nz, mem_closedBall_self (half_pos hr0).le⟩ hJ0_c
    set jmin : ℝ := Real.sqrt (pullbackGram g φ e0 xm).det
    have hjmin : 0 < jmin := hJ0_pos xm hxm
    let U0 : Set S := e0.source ∩ e0 ⁻¹' ball (e0 p_nz) (r0 / 2)
    have hU0_op : IsOpen U0 := e0.isOpen_inter_preimage isOpen_ball
    have hμU0_pos : 0 < inducedAreaMeasure g φ U0 := by
      have h1 : inducedAreaMeasure g φ U0 = chartAreaMeasure g φ e0 U0 := by
        rw [← inducedAreaMeasure_restrict_chart g (hφ.1.mdifferentiable omega_ne_zero)
          (chart_mem_atlas _ p_nz), Measure.restrict_apply hU0_op.measurableSet,
          inter_eq_self_of_subset_left inter_subset_left]
      rw [h1, chartAreaMeasure_apply g φ e0 hU0_op.measurableSet]
      have hsub_b : ball (e0 p_nz) (r0 / 2) ⊆ e0.target ∩ e0.symm ⁻¹' U0 := fun x hx => by
        have hxB : x ∈ B0 := ball_subset_closedBall hx
        exact ⟨(hB0_sub hxB).1, e0.map_target (hB0_sub hxB).1,
          by change e0 (e0.symm x) ∈ ball (e0 p_nz) (r0 / 2)
             rwa [e0.right_inv (hB0_sub hxB).1]⟩
      calc (0 : ℝ≥0∞)
          < ENNReal.ofReal jmin * volume (ball (e0 p_nz) (r0 / 2)) :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hjmin).ne'
              (Metric.measure_ball_pos volume (e0 p_nz) (half_pos hr0)).ne'
        _ = ∫⁻ _ in ball (e0 p_nz) (r0 / 2), ENNReal.ofReal jmin := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in ball (e0 p_nz) (r0 / 2),
              ENNReal.ofReal (Real.sqrt (pullbackGram g φ e0 x).det) :=
            setLIntegral_mono' isOpen_ball.measurableSet fun x hx =>
              ENNReal.ofReal_le_ofReal (hminJ (ball_subset_closedBall hx))
        _ ≤ _ := lintegral_mono_set hsub_b
    have hμ_fin : inducedAreaMeasure g φ U0 ≠ ⊤ := by
      obtain ⟨hint1, _⟩ := hint_decomp hφ.1 (continuous_const : Continuous fun _ : S => (1 : ℝ))
      have hfin : inducedAreaMeasure g φ univ < ⊤ := by
        rw [← integrableOn_univ, integrableOn_const_iff] at hint1
        exact hint1.resolve_left (by simp)
      exact ((measure_mono (subset_univ U0)).trans_lt hfin).ne
    have hval_ge : ∀ q ∈ U0, cH ≤ (H q) ^ 2 := fun q hq => by
      have hxB : e0 q ∈ B0 := ball_subset_closedBall hq.2
      have hqW : q ∈ W0 := by simpa [e0.left_inv hq.1] using (hB0_sub hxB).2
      exact (hW0_sub hqW).2
    calc (0 : ℝ) < cH * (inducedAreaMeasure g φ U0).toReal :=
          mul_pos hcH (ENNReal.toReal_pos hμU0_pos.ne' hμ_fin)
      _ = ∫ _ in U0, cH ∂(inducedAreaMeasure g φ) := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      _ ≤ ∫ q in U0, (H q) ^ 2 ∂(inducedAreaMeasure g φ) :=
          setIntegral_mono_on (integrableOn_const hμ_fin) hintH2.integrableOn
            hU0_op.measurableSet hval_ge
      _ ≤ ∫ q, (H q) ^ 2 ∂(inducedAreaMeasure g φ) := by
          conv_rhs => rw [← setIntegral_univ]
          exact setIntegral_mono_set hintH2.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
            (subset_univ U0).eventuallyLE
  -- Real-analyticity of `areaFn (q : ℝ × ℝ) := surfaceArea g (ψ q.1 q.2)` at `(0, 0)`.
  let areaFn : ℝ × ℝ → ℝ := fun q => surfaceArea g (ψ q.1 q.2)
  have harea_part_an : ∀ i ∈ idxSet,
      AnalyticAt ℝ (fun v : Fin 2 → ℝ =>
        ∫ x in (chartAt (Euc 2) i).target,
          pou i ((chartAt (Euc 2) i).symm x) *
            Real.sqrt (pullbackGram g (ψ (v 0) (v 1)) (chartAt (Euc 2) i) x).det) 0 := by
    intro i _
    let e := chartAt (Euc 2) i
    let K : Set (Euc 2) := e '' tsupport (pou i)
    have hK : IsCompact K :=
      (isClosed_tsupport (pou i)).isCompact.image_of_continuousOn
        (e.continuousOn.mono (hpou_tsupp i))
    have hK_sub : K ⊆ e.target := by rintro _ ⟨q, hq, rfl⟩; exact e.map_source (hpou_tsupp i hq)
    obtain ⟨r, M₀, cJ, hr, hr_lt, hM₀, hcJ_cz, hcJ_dz, hcJ_cx, hcJ_bd, hcJ_real⟩ :=
      complexify_area_density_on_compact g hδ hψ_cm hψ_emb (chart_mem_atlas _ i) hK hK_sub
    let cF : (Fin 2 → ℂ) → ℂ := fun z =>
      ∫ x in K, (pou i (e.symm x) : ℂ) * cJ z x
    set r₂ : ℝ := r / 2
    have hr₂ : 0 < r₂ := half_pos hr
    have hρK_c : ContinuousOn (fun x => pou i (e.symm x)) K :=
      (hpou_c i).comp_continuousOn (e.continuousOn_symm.mono hK_sub)
    have hρK_bd : ∀ x ∈ K, ‖(pou i (e.symm x) : ℂ)‖ ≤ 1 := fun x _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpou_nn i _)]
      exact hpou_le1 i _
    have hpoly_sub : oPolydisk (ofRealVec (0 : Fin 2 → ℝ)) r₂ ⊆ ball (0 : Fin 2 → ℂ) r₂ := by
      have h0v : ofRealVec (0 : Fin 2 → ℝ) = 0 := by ext j; simp [ofRealVec]
      rw [oPolydisk_eq_ball _ hr₂, h0v]
    have hball_sub : ball (0 : Fin 2 → ℂ) r₂ ⊆ ball (0 : Fin 2 → ℂ) r :=
      ball_subset_ball (by dsimp only [r₂]; linarith)
    -- Cauchy derivative bound and Lipschitz bound in each coordinate on `ball 0 r₂`.
    have h1d_der_bd : ∀ x ∈ K, ∀ z ∈ ball (0 : Fin 2 → ℂ) r₂, ∀ j : Fin 2,
        DifferentiableAt ℂ (fun w : ℂ => cJ (Function.update z j w) x) (z j) ∧
        ‖deriv (fun w : ℂ => cJ (Function.update z j w) x) (z j)‖ ≤ 4 * M₀ / r := by
      intro x hx z hz j
      set ρc : ℝ := r / 4
      have hρc : 0 < ρc := by dsimp only [ρc]; positivity
      have hmap : ∀ w ∈ closedBall (z j) ρc, Function.update z j w ∈ ball (0 : Fin 2 → ℂ) r := by
        intro w hw
        have hzn : ‖z‖ < r / 2 := by simpa [mem_ball, r₂] using hz
        have hwn : ‖w - z j‖ ≤ r / 4 := by simpa [mem_closedBall, dist_eq_norm, ρc] using hw
        rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr]; intro l
        by_cases hlj : l = j
        · subst hlj; simp only [Function.update_self]
          have h1 := norm_add_le (w - z l) (z l)
          simp only [sub_add_cancel] at h1
          linarith [(norm_le_pi_norm z l).trans_lt hzn]
        · simp only [Function.update_of_ne hlj]
          exact ((norm_le_pi_norm z l).trans_lt hzn).trans (by linarith)
      have hdo : DifferentiableOn ℂ (fun w => cJ (Function.update z j w) x)
          (closedBall (z j) ρc) := fun w hw => by
        have h1 := hcJ_dz x hx (Function.update z j w) (hmap w hw) j
        simpa [Function.update_self, Function.update_idem] using h1.differentiableWithinAt
      have hgc : DiffContOnCl ℂ (fun w => cJ (Function.update z j w) x) (ball (z j) ρc) :=
        (hdo.mono closure_ball_subset_closedBall).diffContOnCl
      have hcau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρc hgc
        fun w hw => hcJ_bd x hx _ (hmap w (sphere_subset_closedBall hw))
      exact ⟨hcJ_dz x hx z (hball_sub hz) j,
        hcau.trans_eq (by dsimp only [ρc]; field_simp [hr.ne'])⟩
    have hcF_cont : ContinuousOn cF (oPolydisk (ofRealVec (0 : Fin 2 → ℝ)) r₂) := by
      intro z₀ hz₀
      have hz₀b : z₀ ∈ ball (0 : Fin 2 → ℂ) r₂ := hpoly_sub hz₀
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      set C_vol : ℝ := (volume K).toReal + 1
      have hCv : 0 < C_vol := by
        dsimp only [C_vol]; linarith [ENNReal.toReal_nonneg (a := volume K)]
      set Lc : ℝ := 8 * M₀ / r
      have hLc : 0 < Lc := by dsimp only [Lc]; positivity
      refine ⟨min (r / 8) (ε / (2 * Lc * C_vol)), lt_min (by positivity) (by positivity), ?_⟩
      intro z hz hzd
      have hzb : z ∈ ball (0 : Fin 2 → ℂ) r₂ := hpoly_sub hz
      have hpt_lip : ∀ x ∈ K, ‖cJ z x - cJ z₀ x‖ ≤ Lc * ‖z - z₀‖ := fun x hx => by
        let z_mid : Fin 2 → ℂ := ![z 0, z₀ 1]
        have hmid_b : z_mid ∈ ball (0 : Fin 2 → ℂ) r₂ := by
          rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr₂]; intro j; fin_cases j
          · exact (norm_le_pi_norm z 0).trans_lt (by simpa [mem_ball] using hzb)
          · exact (norm_le_pi_norm z₀ 1).trans_lt (by simpa [mem_ball] using hz₀b)
        have hstep0 : ‖cJ z_mid x - cJ z₀ x‖ ≤ (4 * M₀ / r) * ‖z 0 - z₀ 0‖ := by
          have hseg : ∀ u ∈ segment ℝ (z₀ 0) (z 0),
              Function.update z₀ 0 u ∈ ball (0 : Fin 2 → ℂ) r₂ := fun u hu => by
            have hub : u ∈ ball (0 : ℂ) r₂ := (convex_ball (0 : ℂ) r₂).segment_subset
              (by simpa [mem_ball] using
                (norm_le_pi_norm z₀ 0).trans_lt (by simpa [mem_ball] using hz₀b))
              (by simpa [mem_ball] using
                (norm_le_pi_norm z 0).trans_lt (by simpa [mem_ball] using hzb)) hu
            rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr₂]; intro j; fin_cases j
            · simpa [mem_ball] using hub
            · exact (norm_le_pi_norm z₀ 1).trans_lt (by simpa [mem_ball] using hz₀b)
          let g0 : ℂ → ℂ := fun u => cJ (Function.update z₀ 0 u) x
          have hgd : ∀ t ∈ Icc (0 : ℝ) 1,
              HasDerivWithinAt (fun s : ℝ => g0 ((1 - s) • z₀ 0 + s • z 0))
                (deriv g0 ((1 - t) • z₀ 0 + t • z 0) * (z 0 - z₀ 0)) (Icc 0 1) t := by
            intro t ht
            have hmem : (1 - t) • z₀ 0 + t • z 0 ∈ segment ℝ (z₀ 0) (z 0) :=
              ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
            have hd := (h1d_der_bd x hx _ (hseg _ hmem) 0).1
            have hd' : HasDerivAt g0 (deriv g0 ((1 - t) • z₀ 0 + t • z 0))
                ((1 - t) • z₀ 0 + t • z 0) := by
              simpa [g0, Function.update_self, Function.update_idem] using hd.hasDerivAt
            have hlin : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ) * z₀ 0 + (s : ℂ) * z 0)
                (z 0 - z₀ 0) t := by
              have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
              have hc1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).mul_const (z₀ 0)
              have hc2 := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z 0)
              exact (hc1.add hc2).congr_deriv (by simp; ring)
            exact (hd'.comp t hlin).hasDerivWithinAt
          have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hgd fun t ht => by
            have hmem : (1 - t) • z₀ 0 + t • z 0 ∈ segment ℝ (z₀ 0) (z 0) :=
              ⟨1 - t, t, sub_nonneg.mpr ht.2.le, ht.1, by ring, rfl⟩
            have hbd := (h1d_der_bd x hx _ (hseg _ hmem) 0).2
            have heq_d : deriv g0 ((1 - t) • z₀ 0 + t • z 0) =
                deriv (fun w => cJ (Function.update
                  (Function.update z₀ 0 ((1 - t) • z₀ 0 + t • z 0)) 0 w) x)
                  ((1 - t) • z₀ 0 + t • z 0) := by
              simp [g0, Function.update_idem]
            rw [norm_mul, heq_d]
            exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
          have heq1 : Function.update z₀ 0 (z 0) = z_mid := by ext j; fin_cases j <;> rfl
          have heq0 : Function.update z₀ 0 (z₀ 0) = z₀ := Function.update_eq_self 0 z₀
          simpa [g0, heq1, heq0] using hmvt
        have hstep1 : ‖cJ z x - cJ z_mid x‖ ≤ (4 * M₀ / r) * ‖z 1 - z₀ 1‖ := by
          have hseg : ∀ u ∈ segment ℝ (z₀ 1) (z 1),
              Function.update z_mid 1 u ∈ ball (0 : Fin 2 → ℂ) r₂ := fun u hu => by
            have hub : u ∈ ball (0 : ℂ) r₂ := (convex_ball (0 : ℂ) r₂).segment_subset
              (by simpa [mem_ball] using
                (norm_le_pi_norm z₀ 1).trans_lt (by simpa [mem_ball] using hz₀b))
              (by simpa [mem_ball] using
                (norm_le_pi_norm z 1).trans_lt (by simpa [mem_ball] using hzb)) hu
            rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr₂]; intro j; fin_cases j
            · exact (norm_le_pi_norm z 0).trans_lt (by simpa [mem_ball] using hzb)
            · simpa [mem_ball] using hub
          let g1 : ℂ → ℂ := fun u => cJ (Function.update z_mid 1 u) x
          have hgd : ∀ t ∈ Icc (0 : ℝ) 1,
              HasDerivWithinAt (fun s : ℝ => g1 ((1 - s) • z₀ 1 + s • z 1))
                (deriv g1 ((1 - t) • z₀ 1 + t • z 1) * (z 1 - z₀ 1)) (Icc 0 1) t := by
            intro t ht
            have hmem : (1 - t) • z₀ 1 + t • z 1 ∈ segment ℝ (z₀ 1) (z 1) :=
              ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
            have hd := (h1d_der_bd x hx _ (hseg _ hmem) 1).1
            have hd' : HasDerivAt g1 (deriv g1 ((1 - t) • z₀ 1 + t • z 1))
                ((1 - t) • z₀ 1 + t • z 1) := by
              simpa [g1, Function.update_self, Function.update_idem] using hd.hasDerivAt
            have hlin : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ) * z₀ 1 + (s : ℂ) * z 1)
                (z 1 - z₀ 1) t := by
              have h1 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
              have hc1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).mul_const (z₀ 1)
              have hc2 := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z 1)
              exact (hc1.add hc2).congr_deriv (by simp; ring)
            exact (hd'.comp t hlin).hasDerivWithinAt
          have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hgd fun t ht => by
            have hmem : (1 - t) • z₀ 1 + t • z 1 ∈ segment ℝ (z₀ 1) (z 1) :=
              ⟨1 - t, t, sub_nonneg.mpr ht.2.le, ht.1, by ring, rfl⟩
            have hbd := (h1d_der_bd x hx _ (hseg _ hmem) 1).2
            have heq_d : deriv g1 ((1 - t) • z₀ 1 + t • z 1) =
                deriv (fun w => cJ (Function.update
                  (Function.update z_mid 1 ((1 - t) • z₀ 1 + t • z 1)) 1 w) x)
                  ((1 - t) • z₀ 1 + t • z 1) := by simp [g1, Function.update_idem]
            rw [norm_mul, heq_d]; exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
          have heq1 : Function.update z_mid 1 (z 1) = z := by ext j; fin_cases j <;> rfl
          have heq0 : Function.update z_mid 1 (z₀ 1) = z_mid := by ext j; fin_cases j <;> rfl
          simpa [g1, heq1, heq0] using hmvt
        have htri : ‖cJ z x - cJ z₀ x‖ ≤ ‖cJ z x - cJ z_mid x‖ + ‖cJ z_mid x - cJ z₀ x‖ := by
          simpa using norm_add_le (cJ z x - cJ z_mid x) (cJ z_mid x - cJ z₀ x)
        have hn0 := mul_le_mul_of_nonneg_left (norm_le_pi_norm (z - z₀) 0)
          (show 0 ≤ 4 * M₀ / r by positivity)
        have hn1 := mul_le_mul_of_nonneg_left (norm_le_pi_norm (z - z₀) 1)
          (show 0 ≤ 4 * M₀ / r by positivity)
        dsimp only [Lc]; simp only [Pi.sub_apply] at hn0 hn1
        have : (4 * M₀ / r) * ‖z - z₀‖ + (4 * M₀ / r) * ‖z - z₀‖ = (8 * M₀ / r) * ‖z - z₀‖ := by
          ring
        linarith
      have hint_z : ∀ w ∈ ball (0 : Fin 2 → ℂ) r₂,
          IntegrableOn (fun x => (pou i (e.symm x) : ℂ) * cJ w x) K := fun w hw =>
        ((Complex.continuous_ofReal.comp_continuousOn hρK_c).mul
          (hcJ_cx w (hball_sub hw))).integrableOn_compact hK
      rw [dist_eq_norm]; dsimp only [cF]
      rw [← integral_sub (hint_z z hzb) (hint_z z₀ hz₀b)]
      have hnb : ‖∫ x in K, ((pou i (e.symm x) : ℂ) * cJ z x -
          (pou i (e.symm x) : ℂ) * cJ z₀ x)‖ ≤ (Lc * ‖z - z₀‖) * (volume K).toReal := by
        refine (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun x hx => ?_).trans_eq
          (by rw [Measure.real_def])
        rw [← mul_sub, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hρK_bd x hx)).trans (hpt_lip x hx)
      refine hnb.trans_lt ?_
      have hlt : ‖z - z₀‖ < ε / (2 * Lc * C_vol) :=
        (dist_eq_norm z z₀ ▸ hzd).trans_le (min_le_right _ _)
      calc (Lc * ‖z - z₀‖) * (volume K).toReal
          ≤ Lc * ‖z - z₀‖ * C_vol := mul_le_mul_of_nonneg_left
              (by dsimp only [C_vol]; linarith) (by positivity)
        _ < Lc * (ε / (2 * Lc * C_vol)) * C_vol :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hLc) hCv
        _ = ε / 2 := by field_simp [hLc.ne', hCv.ne']
        _ < ε := half_lt_self hε
    have hcF_bd : ∀ z ∈ oPolydisk (ofRealVec (0 : Fin 2 → ℝ)) r₂,
        ‖cF z‖ ≤ M₀ * (volume K).toReal := fun z hz => by
      refine (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun x hx => ?_).trans_eq
        (by rw [Measure.real_def])
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hρK_bd x hx)).trans
        (hcJ_bd x hx z (hball_sub (hpoly_sub hz)))
    have hcF_sep : ∀ z ∈ oPolydisk (ofRealVec (0 : Fin 2 → ℝ)) r₂, ∀ j : Fin 2,
        DifferentiableAt ℂ (fun w : ℂ => cF (Function.update z j w)) (z j) := by
      intro z hz j
      have hzb := hpoly_sub hz
      have hupd_c : Continuous (fun w : ℂ => Function.update z j w) :=
        continuous_pi fun l => by
          by_cases hlj : l = j
          · subst hlj; simp [continuous_id']
          · simp [Function.update_of_ne hlj, continuous_const]
      obtain ⟨η, hη, hbη⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hupd_c) (z j)
        (by change Function.update z j (z j) ∈ ball (0 : Fin 2 → ℂ) r₂
            rwa [Function.update_eq_self])
      let Fp : ℂ → Euc 2 → ℂ := fun w x =>
        (pou i (e.symm x) : ℂ) * cJ (Function.update z j w) x
      let Fp' : ℂ → Euc 2 → ℂ := fun w x =>
        (pou i (e.symm x) : ℂ) *
          deriv (fun u => cJ (Function.update z j u) x) w
      have h1 : ∀ᶠ w in 𝓝 (z j), AEStronglyMeasurable (Fp w) (volume.restrict K) := by
        filter_upwards [ball_mem_nhds (z j) hη] with w hw
        exact ((Complex.continuous_ofReal.comp_continuousOn hρK_c).mul
          (hcJ_cx _ (hball_sub (hbη hw)))).aestronglyMeasurable hK.measurableSet
      have h2 : Integrable (Fp (z j)) (volume.restrict K) := by
        have hc0 : ContinuousOn (Fp (z j)) K :=
          ((Complex.continuous_ofReal.comp_continuousOn hρK_c).mul
            (hcJ_cx z (hball_sub hzb))).congr fun x _ => by simp [Fp]
        exact hc0.integrableOn_compact hK
      have h3 : AEStronglyMeasurable (Fp' (z j)) (volume.restrict K) := by
        -- `Fp' (z j)` is the pointwise limit on `K` of finite differences!
        have hseq_m : ∀ n : ℕ, AEStronglyMeasurable
            (fun x => (((n + 1 : ℕ) : ℝ) / (η / 2) : ℂ) *
              (Fp (z j + ((η / 2) / ((n + 1 : ℕ) : ℝ) : ℂ)) x - Fp (z j) x))
            (volume.restrict K) := fun n => by
          have hw : z j + ((η / 2) / ((n + 1 : ℕ) : ℝ) : ℂ) ∈ ball (z j) η := by
            have hcast : (((η : ℂ) / 2) / (((n + 1 : ℕ) : ℝ) : ℂ)) =
                (((η / 2) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hcast, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by positivity)]
            exact (div_le_self (half_pos hη).le (by exact_mod_cast Nat.succ_pos n)).trans_lt
              (half_lt_self hη)
          have hcw : ContinuousOn (Fp (z j + ((η / 2) / ((n + 1 : ℕ) : ℝ) : ℂ))) K :=
            (Complex.continuous_ofReal.comp_continuousOn hρK_c).mul (hcJ_cx _ (hball_sub (hbη hw)))
          have hc0 : ContinuousOn (Fp (z j)) K :=
            ((Complex.continuous_ofReal.comp_continuousOn hρK_c).mul
              (hcJ_cx z (hball_sub hzb))).congr fun x _ => by simp [Fp]
          exact ((hcw.sub hc0).const_mul _).aestronglyMeasurable hK.measurableSet
        refine aestronglyMeasurable_of_tendsto_ae atTop hseq_m ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        have hd : HasDerivAt (fun w => Fp w x) (Fp' (z j) x) (z j) :=
          ((h1d_der_bd x hx z hzb j).1.hasDerivAt).const_mul (pou i (e.symm x) : ℂ)
        have htend : Tendsto (fun n : ℕ => ((η / 2) / ((n + 1 : ℕ) : ℝ) : ℂ)) atTop
            (𝓝[≠] (0 : ℂ)) := by
          rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun n => ?_⟩
          · have hr0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (η / 2)
            have hc0 := (Complex.continuous_ofReal.tendsto 0).comp (by simpa using hr0)
            refine hc0.congr fun n => ?_
            dsimp only [Function.comp_apply]; push_cast; ring
          · have h1 : ((η : ℂ) / 2) ≠ 0 :=
              div_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne') (by norm_num)
            have h2 : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
            exact div_ne_zero h1 h2
        have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp htend
        refine hslope.congr fun n => ?_
        dsimp only [Function.comp_apply]; rw [smul_eq_mul, inv_div]
      have h4 : ∀ᵐ x ∂(volume.restrict K),
          ∀ w ∈ ball (z j) η, ‖Fp' w x‖ ≤ 4 * M₀ / r := by
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx w hw
        dsimp only [Fp']; rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hρK_bd x hx)).trans ?_
        have hbd := (h1d_der_bd x hx _ (hbη hw) j).2
        simpa [Function.update_idem] using hbd
      have h5 : Integrable (fun _ : Euc 2 => 4 * M₀ / r) (volume.restrict K) :=
        integrableOn_const hK.measure_lt_top.ne
      have h6 : ∀ᵐ x ∂(volume.restrict K), ∀ w ∈ ball (z j) η,
          HasDerivAt (fun u => Fp u x) (Fp' w x) w := by
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx w hw
        have hd := (h1d_der_bd x hx _ (hbη hw) j).1.hasDerivAt
        have hd' : HasDerivAt (fun u => cJ (Function.update z j u) x)
            (deriv (fun u => cJ (Function.update z j u) x) w) w := by
          simpa [Function.update_self, Function.update_idem] using hd
        exact hd'.const_mul (pou i (e.symm x) : ℂ)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (z j) hη)
        h1 h2 h3 h4 h5 h6).2.differentiableAt
    have han := analyticAt_re_of_sep_holomorphic hr₂ (by positivity) hcF_cont hcF_bd hcF_sep
    refine han.congr ?_
    filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) hr₂] with v hv
    have hvn : ∀ j : Fin 2, |v j| < r := fun j => by
      have hvj : |v j| < r₂ := by
        simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm v j).trans_lt (by simpa [mem_ball] using hv)
      exact hvj.trans (by dsimp only [r₂]; linarith)
    have hveq : (![v 0, v 1] : Fin 2 → ℝ) = v := by ext j; fin_cases j <;> rfl
    have hcF_val : (cF (ofRealVec v)).re =
        ∫ x in K, pou i (e.symm x) * Real.sqrt (pullbackGram g (ψ (v 0) (v 1)) e x).det := by
      have hcongr : ∫ x in K, (pou i (e.symm x) : ℂ) * cJ (ofRealVec v) x =
          ∫ x in K, ((pou i (e.symm x) *
            Real.sqrt (pullbackGram g (ψ (v 0) (v 1)) e x).det : ℝ) : ℂ) := by
        refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
        conv_lhs => rw [← hveq]
        rw [hcJ_real x hx (v 0) (abs_lt.mp (hvn 0)) (v 1) (abs_lt.mp (hvn 1)),
          Complex.ofReal_mul]
      dsimp only [cF]; rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]
    rw [hcF_val]
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      e.open_target.measurableSet.nullMeasurableSet hK_sub
      (ae_of_all _ fun x hx => ?_)
    have hnot : e.symm x ∉ tsupport (pou i) := fun hs =>
      hx.2 ⟨e.symm x, hs, e.right_inv hx.1⟩
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have harea_an : AnalyticAt ℝ areaFn (0, 0) := by
    let p2v : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      ContinuousLinearMap.pi fun j =>
        if j = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
    have hsum_an : AnalyticAt ℝ (fun q : ℝ × ℝ =>
        ∑ i ∈ idxSet, ∫ x in (chartAt (Euc 2) i).target,
          pou i ((chartAt (Euc 2) i).symm x) *
            Real.sqrt (pullbackGram g (ψ (p2v q 0) (p2v q 1)) (chartAt (Euc 2) i) x).det)
        (0, 0) :=
      Finset.analyticAt_fun_sum _ fun i hi => by
        let gi : (Fin 2 → ℝ) → ℝ := fun v => ∫ x in (chartAt (Euc 2) i).target,
          pou i ((chartAt (Euc 2) i).symm x) *
            Real.sqrt (pullbackGram g (ψ (v 0) (v 1)) (chartAt (Euc 2) i) x).det
        have hp0 : p2v (0, 0) = 0 := by ext j; fin_cases j <;> rfl
        have hgi : AnalyticAt ℝ gi (p2v (0, 0)) := by rw [hp0]; exact harea_part_an i hi
        exact hgi.comp (p2v.analyticAt (0, 0))
    refine hsum_an.congr ?_
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨h0δ, h0δ⟩] with q hq
    exact (harea_eq (hψ_emb q.1 hq.1 q.2 hq.2).1).symm
  -- First variation along a 1-parameter slice `Ψ τ p` with velocity `u p • N p`.
  have hfirst_var : ∀ (u : S → ℝ) (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ω u)
      (Ψ : ℝ → S → M)
      (hΨ_cm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ω (Function.uncurry Ψ)
        (Ioo (-δ) δ ×ˢ univ))
      (hΨ0 : ∀ p, Ψ 0 p = φ p)
      (hΨv : ∀ p, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => Ψ τ p) 0 (1 : ℝ) = u p • N p)
      (hΨ_emb : ∀ τ ∈ Ioo (-δ) δ, IsAnalyticEmbedding (Ψ τ)),
      HasDerivAt (fun τ => surfaceArea g (Ψ τ))
        (-2 * ∫ q, u q * H q ∂(inducedAreaMeasure g φ)) 0 := by
    intro u hu Ψ hΨ_cm hΨ0 hΨv hΨ_emb
    have hpart_d : ∀ i ∈ idxSet,
        HasDerivAt (fun τ => ∫ x in (chartAt (Euc 2) i).target,
          pou i ((chartAt (Euc 2) i).symm x) *
            Real.sqrt (pullbackGram g (Ψ τ) (chartAt (Euc 2) i) x).det)
          (∫ x in (chartAt (Euc 2) i).target,
            pou i ((chartAt (Euc 2) i).symm x) *
              (-2 * u ((chartAt (Euc 2) i).symm x) * H ((chartAt (Euc 2) i).symm x)) *
              Real.sqrt (pullbackGram g φ (chartAt (Euc 2) i) x).det) 0 := by
      intro i _
      let e := chartAt (Euc 2) i
      let K : Set (Euc 2) := e '' tsupport (pou i)
      have hK : IsCompact K :=
        (isClosed_tsupport (pou i)).isCompact.image_of_continuousOn
          (e.continuousOn.mono (hpou_tsupp i))
      have hK_sub : K ⊆ e.target := by rintro _ ⟨q, hq, rfl⟩; exact e.map_source (hpou_tsupp i hq)
      set δ₂ : ℝ := δ / 2
      have hδ₂ : 0 < δ₂ := half_pos hδ
      let J : ℝ → Euc 2 → ℝ := fun τ x => Real.sqrt (pullbackGram g (Ψ τ) e x).det
      let J' : ℝ → Euc 2 → ℝ := fun τ x => deriv (fun s => J s x) τ
      -- Joint `C¹` regularity of `(τ, x) ↦ J τ x` on `Icc (-δ₂) δ₂ ×ˢ K` bounds `|J'|`.
      have hJ_c1 : ∀ τ₀ ∈ Ioo (-δ) δ, ∀ x₀ ∈ e.target,
          ContDiffAt ℝ 1 (fun p : ℝ × Euc 2 => J p.1 p.2) (τ₀, x₀) := fun τ₀ hτ₀ x₀ hx₀ => by
        let Φ1 : ℝ × Euc 2 → M := fun p => Ψ p.1 (e.symm p.2)
        have hΦ1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc 2)) (𝓡 3) ω Φ1 (τ₀, x₀) :=
          (hΨ_cm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hτ₀, mem_univ _⟩)).comp _
            (contMDiffAt_fst.prodMk ((contMDiffAt_symm_of_mem_maximalAtlas
              (IsManifold.subset_maximalAtlas (chart_mem_atlas _ i)) hx₀).comp _ contMDiffAt_snd))
        have hij : ∀ a b : Fin 2, AnalyticAt ℝ
            (fun p : ℝ × Euc 2 => pullbackGram g (Ψ p.1) e p.2 a b) (τ₀, x₀) := fun a b => by
          have hΦ1' : ContMDiffAt 𝓘(ℝ, ℝ × Euc 2) (𝓡 3) ω Φ1 (τ₀, x₀) :=
            contMDiffAt_prod_dom hΦ1
          have hv : ∀ l : Fin 2,
              ContMDiffAt 𝓘(ℝ, ℝ × Euc 2) ((𝓡 3).prod 𝓘(ℝ, Euc 3)) ω
                (fun p : ℝ × Euc 2 => Bundle.TotalSpace.mk' (Euc 3) (Φ1 p)
                  (mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (Ψ p.1 ∘ e.symm) p.2
                    (EuclideanSpace.single l 1))) (τ₀, x₀) := fun l => by
            refine (contMDiffAt_mfderiv_vec hΦ1'
              ((0 : ℝ), EuclideanSpace.single l (1 : ℝ))).congr_of_eventuallyEq ?_
            filter_upwards [(isOpen_Ioo.prod e.open_target).mem_nhds ⟨hτ₀, hx₀⟩] with p hp
            congr 1
            have hΦp : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc 2)) (𝓡 3) Φ1 p :=
              ((hΨ_cm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
                ⟨hp.1, mem_univ _⟩)).comp p
                (contMDiffAt_fst.prodMk ((contMDiffAt_symm_of_mem_maximalAtlas
                  (IsManifold.subset_maximalAtlas (chart_mem_atlas _ i)) hp.2).comp p
                  contMDiffAt_snd))).mdifferentiableAt omega_ne_zero
            have hinr : MDifferentiableAt 𝓘(ℝ, Euc 2) 𝓘(ℝ, ℝ × Euc 2)
                (fun x : Euc 2 => (p.1, x)) p.2 :=
              (hasFDerivAt_prodMk_right p.1 p.2).differentiableAt.mdifferentiableAt
            have hΦp' : MDifferentiableAt 𝓘(ℝ, ℝ × Euc 2) (𝓡 3) Φ1 p :=
              mdifferentiableAt_prod_dom hΦp
            have hc := DFunLike.congr_fun
              (mfderiv_comp (g := Φ1) (f := fun x : Euc 2 => (p.1, x)) p.2 hΦp' hinr)
              (EuclideanSpace.single l 1)
            change mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (Ψ p.1 ∘ e.symm) p.2 (EuclideanSpace.single l 1) =
              mfderiv 𝓘(ℝ, ℝ × Euc 2) (𝓡 3) Φ1 p
                (mfderiv 𝓘(ℝ, Euc 2) 𝓘(ℝ, ℝ × Euc 2) (fun x : Euc 2 => (p.1, x)) p.2
                  (EuclideanSpace.single l 1)) at hc
            rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_right p.1 p.2).fderiv] at hc
            exact hc
          exact contMDiffAt_inner_metric g (hv a) (hv b)
        have hdet_c1 : ContDiffAt ℝ 1
            (fun p : ℝ × Euc 2 => (pullbackGram g (Ψ p.1) e p.2).det) (τ₀, x₀) := by
          simp_rw [det_fin2]
          exact (((hij 0 0).mul (hij 1 1)).sub ((hij 0 1).mul (hij 1 0))).contDiffAt
        have hpos : (pullbackGram g (Ψ τ₀) e x₀).det ≠ 0 :=
          (pullbackGram_det_pos g ((hΨ_emb τ₀ hτ₀).1.mdifferentiable omega_ne_zero)
            (hΨ_emb τ₀ hτ₀).2.2 (chart_mem_atlas _ i) hx₀).ne'
        exact hdet_c1.sqrt hpos
      have hJ'_eq : ∀ τ ∈ Ioo (-δ) δ, ∀ x ∈ e.target,
          HasDerivAt (fun s => J s x) (J' τ x) τ ∧
          J' τ x = fderiv ℝ (fun p : ℝ × Euc 2 => J p.1 p.2) (τ, x) (1, 0) := fun τ hτ x hx => by
        have hd0 := ((hJ_c1 τ hτ x hx).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt τ
          ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ x))
        have hd : HasDerivAt (fun s => J s x)
            (fderiv ℝ (fun p : ℝ × Euc 2 => J p.1 p.2) (τ, x) (1, 0)) τ := hd0
        exact ⟨by simpa only [J', hd.deriv] using hd, hd.deriv⟩
      have hJ'_c : ContinuousOn (fun p : ℝ × Euc 2 => J' p.1 p.2) (Icc (-δ₂) δ₂ ×ˢ K) := by
        intro p hp
        have hτ : p.1 ∈ Ioo (-δ) δ :=
          ⟨by dsimp only [δ₂] at hp; linarith [hp.1.1], by dsimp only [δ₂] at hp; linarith [hp.1.2]⟩
        have hc : ContinuousWithinAt
            (fun q : ℝ × Euc 2 => fderiv ℝ (fun r : ℝ × Euc 2 => J r.1 r.2) q (1, 0))
            (Icc (-δ₂) δ₂ ×ˢ K) p :=
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Euc 2))).continuous.continuousAt.comp
            ((hJ_c1 p.1 hτ p.2 (hK_sub hp.2)).continuousAt_fderiv one_ne_zero)).continuousWithinAt
        exact hc.congr (fun q hq => (hJ'_eq q.1
          ⟨by dsimp only [δ₂] at hq; linarith [hq.1.1], by dsimp only [δ₂] at hq; linarith [hq.1.2]⟩
          q.2 (hK_sub hq.2)).2) (hJ'_eq p.1 hτ p.2 (hK_sub hp.2)).2
      obtain ⟨B, hB⟩ :=
        ((isCompact_Icc.prod hK).image_of_continuousOn hJ'_c).isBounded.subset_closedBall 0
      set B₁ : ℝ := max B 1
      have hJ'0 : ∀ x ∈ K, J' 0 x = -2 * u (e.symm x) * H (e.symm x) *
          Real.sqrt (pullbackGram g φ e x).det := fun x hx => by
        set q := e.symm x
        let e₀ := chartAt (Euc 2) q
        let κ₀ := chartAt (Euc 3) (φ q)
        have hq0 : q ∈ e₀.source := mem_chart_source _ q
        have hd0 := hasDerivAt_area_density g hφ hN hu hδ hΨ_cm hΨ0 hΨv
          (chart_mem_atlas _ q) (chart_mem_atlas _ (φ q)) (e₀.map_source hq0)
          (by rw [e₀.left_inv hq0]; exact mem_chart_source _ (φ q))
        set cJ0 : ℝ := |(fderiv ℝ (e₀ ∘ e.symm) x).det|
        have hrel : ∀ᶠ τ in 𝓝 (0 : ℝ),
            J τ x = cJ0 * Real.sqrt (pullbackGram g (Ψ τ) e₀ (e₀ q)).det := by
          filter_upwards [isOpen_Ioo.mem_nhds h0δ] with τ hτ
          dsimp only [J]
          rw [pullbackGram_change g ((hΨ_emb τ hτ).1.mdifferentiable omega_ne_zero)
            (chart_mem_atlas _ i) (chart_mem_atlas _ q) (hK_sub hx) hq0,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
        have hrel0 : Real.sqrt (pullbackGram g φ e x).det =
            cJ0 * Real.sqrt (pullbackGram g φ e₀ (e₀ q)).det := by
          simpa [J, show Ψ 0 = φ from funext hΨ0] using hrel.self_of_nhds
        have hd_x := (hd0.const_mul cJ0).congr_of_eventuallyEq hrel
        rw [(hJ'_eq 0 h0δ x (hK_sub hx)).1.unique hd_x, e₀.left_inv hq0]
        change cJ0 * (-2 * u q * H q * Real.sqrt (pullbackGram g φ e₀ (e₀ q)).det) = _
        rw [show cJ0 * (-2 * u q * H q * Real.sqrt (pullbackGram g φ e₀ (e₀ q)).det) =
          -2 * u q * H q * (cJ0 * Real.sqrt (pullbackGram g φ e₀ (e₀ q)).det) by ring, ← hrel0]
      let Fp : ℝ → Euc 2 → ℝ := fun τ x => pou i (e.symm x) * J τ x
      let Fp' : ℝ → Euc 2 → ℝ := fun τ x => pou i (e.symm x) * J' τ x
      have hρK_c : ContinuousOn (fun x => pou i (e.symm x)) K :=
        (hpou_c i).comp_continuousOn (e.continuousOn_symm.mono hK_sub)
      have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), AEStronglyMeasurable (Fp τ) (volume.restrict K) := by
        filter_upwards [ball_mem_nhds (0 : ℝ) hδ₂] with τ hτ
        have hτI : τ ∈ Ioo (-δ) δ := by
          have : |τ| < δ / 2 := by simpa [mem_ball, Real.dist_eq, δ₂] using hτ
          rw [abs_lt] at this; exact ⟨by linarith, by linarith⟩
        have hJc : ContinuousOn (J τ) K := fun x hx =>
          ((hJ_c1 τ hτI x (hK_sub hx)).continuousAt.comp
            (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
        exact (hρK_c.mul hJc).aestronglyMeasurable hK.measurableSet
      have h2 : Integrable (Fp 0) (volume.restrict K) := by
        have hJc : ContinuousOn (J 0) K := fun x hx =>
          ((hJ_c1 0 h0δ x (hK_sub hx)).continuousAt.comp
            (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
        exact (hρK_c.mul hJc).integrableOn_compact hK
      have h3 : AEStronglyMeasurable (Fp' 0) (volume.restrict K) :=
        (hρK_c.mul (hJ'_c.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx => ⟨⟨by linarith, hδ₂.le⟩, hx⟩)).aestronglyMeasurable hK.measurableSet
      have h4 : ∀ᵐ x ∂(volume.restrict K), ∀ τ ∈ ball (0 : ℝ) δ₂, ‖Fp' τ x‖ ≤ B₁ := by
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx τ hτ
        have hτc : τ ∈ Icc (-δ₂) δ₂ := by
          have : |τ| < δ₂ := by simpa [mem_ball, Real.dist_eq] using hτ
          exact ⟨(abs_lt.mp this).1.le, (abs_lt.mp this).2.le⟩
        dsimp only [Fp']; rw [norm_mul, Real.norm_eq_abs (pou i _), abs_of_nonneg (hpou_nn i _)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hpou_le1 i _)).trans ?_
        exact (show ‖J' τ x‖ ≤ B by simpa using hB ⟨(τ, x), ⟨hτc, hx⟩, rfl⟩).trans (le_max_left B 1)
      have h5 : Integrable (fun _ : Euc 2 => B₁) (volume.restrict K) :=
        integrableOn_const hK.measure_lt_top.ne
      have h6 : ∀ᵐ x ∂(volume.restrict K), ∀ τ ∈ ball (0 : ℝ) δ₂,
          HasDerivAt (fun s => Fp s x) (Fp' τ x) τ := by
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx τ hτ
        have hτI : τ ∈ Ioo (-δ) δ := by
          have : |τ| < δ / 2 := by simpa [mem_ball, Real.dist_eq, δ₂] using hτ
          exact ⟨by linarith [(abs_lt.mp this).1], by linarith [(abs_lt.mp this).2]⟩
        exact ((hJ'_eq τ hτI x (hK_sub hx)).1).const_mul (pou i (e.symm x))
      have hd_K := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 hδ₂)
        h1 h2 h3 h4 h5 h6).2
      have hsupp_eq : ∀ {h : Euc 2 → ℝ},
          (∫ x in e.target, pou i (e.symm x) * h x) = ∫ x in K, pou i (e.symm x) * h x := by
        intro h
        exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          e.open_target.measurableSet.nullMeasurableSet hK_sub
          (ae_of_all _ fun x hx => by
            have hnot : e.symm x ∉ tsupport (pou i) := fun hs =>
              hx.2 ⟨e.symm x, hs, e.right_inv hx.1⟩
            rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul])
      have hd_tgt : HasDerivAt (fun τ => ∫ x in e.target, pou i (e.symm x) * J τ x)
          (∫ x in K, Fp' 0 x) 0 := by simpa only [Fp, hsupp_eq] using hd_K
      refine hd_tgt.congr_deriv ?_
      have heq_rhs : (∫ x in K, Fp' 0 x) =
          ∫ x in K, pou i (e.symm x) *
            ((-2 * u (e.symm x) * H (e.symm x)) * Real.sqrt (pullbackGram g φ e x).det) :=
        setIntegral_congr_fun hK.measurableSet fun x hx => by simp [Fp', hJ'0 x hx]
      rw [heq_rhs, ← hsupp_eq]
      exact setIntegral_congr_fun e.open_target.measurableSet fun _ _ => by ring
    have hsum_d := HasDerivAt.fun_sum fun i (hi : i ∈ idxSet) => hpart_d i hi
    have hev_area : (fun τ => surfaceArea g (Ψ τ)) =ᶠ[𝓝 0] fun τ =>
        ∑ i ∈ idxSet, ∫ x in (chartAt (Euc 2) i).target,
          pou i ((chartAt (Euc 2) i).symm x) *
            Real.sqrt (pullbackGram g (Ψ τ) (chartAt (Euc 2) i) x).det := by
      filter_upwards [isOpen_Ioo.mem_nhds h0δ] with τ hτ
      exact harea_eq (hΨ_emb τ hτ).1
    refine (hsum_d.congr_of_eventuallyEq hev_area).congr_deriv ?_
    obtain ⟨_, hint_eq⟩ := hint_decomp hφ.1 ((hu.continuous.mul hH.continuous).const_mul (-2))
    have hint_eq' : ∫ q, (-2 : ℝ) * (u q * H q) ∂(inducedAreaMeasure g φ) =
        ∑ i ∈ idxSet, ∫ x in (chartAt (Euc 2) i).target,
          pou i ((chartAt (Euc 2) i).symm x) *
            ((-2 : ℝ) * (u ((chartAt (Euc 2) i).symm x) * H ((chartAt (Euc 2) i).symm x))) *
            Real.sqrt (pullbackGram g φ (chartAt (Euc 2) i) x).det := hint_eq
    rw [← integral_const_mul (-2 : ℝ) (fun q => u q * H q), hint_eq']
    exact Finset.sum_congr rfl fun i _ =>
      setIntegral_congr_fun (chartAt (Euc 2) i).open_target.measurableSet fun _ _ => by ring
  -- Apply `hfirst_var` to `(t ↦ ψ t 0)` and `(s ↦ ψ 0 s)`.
  have hdt : HasDerivAt (fun t => areaFn (t, 0)) 0 0 := by
    have hd := hfirst_var f hf (fun t p => ψ t 0 p)
      (fun r hr => ((hψ_cm.contMDiffAt (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
        ⟨⟨hr.1, h0δ⟩, mem_univ r.2⟩)).comp r
        ((contMDiffAt_fst.prodMk contMDiffAt_const).prodMk contMDiffAt_snd)).contMDiffWithinAt)
      hψ0
      (fun p => by simpa using hψv p rfl rfl (hasDerivAt_id 0) (hasDerivAt_const 0 0))
      (fun t ht => hψ_emb t ht 0 h0δ)
    simpa [areaFn, H, horth] using hd
  set c_s : ℝ := -2 * ∫ q, (H q) ^ 2 ∂(inducedAreaMeasure g φ)
  have hcs_ne : c_s ≠ 0 := by dsimp only [c_s]; linarith
  have hds : HasDerivAt (fun s => areaFn (0, s)) c_s 0 := by
    have hd := hfirst_var H hH (fun s p => ψ 0 s p)
      (fun r hr => ((hψ_cm.contMDiffAt (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
        ⟨⟨h0δ, hr.1⟩, mem_univ r.2⟩)).comp r
        ((contMDiffAt_const.prodMk contMDiffAt_fst).prodMk contMDiffAt_snd)).contMDiffWithinAt)
      hψ0
      (fun p => by simpa using hψv p rfl rfl (hasDerivAt_const 0 0) (hasDerivAt_id 0))
      (fun s hs => hψ_emb 0 h0δ s hs)
    simpa [areaFn, c_s, sq] using hd
  -- Solve `areaFn (t, σ t) = areaFn (0, 0)` real-analytically via `analytic_implicit_1d`!
  obtain ⟨ε₀, σ, hε₀, hσ_an, hσ0, hσd, hσ_area⟩ :=
    analytic_implicit_1d harea_an hdt hcs_ne hds
  have hev_σ : ∀ᶠ t in 𝓝 (0 : ℝ), σ t ∈ Ioo (-δ) δ :=
    hσd.continuousAt.eventually (hσ0.symm ▸ isOpen_Ioo.mem_nhds h0δ)
  obtain ⟨ε₁, hε₁, hε₁_prop⟩ := Metric.eventually_nhds_iff.mp hev_σ
  set ε : ℝ := min (min ε₀ ε₁) δ
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) hδ
  have ht_in : ∀ t ∈ Ioo (-ε) ε,
      t ∈ Ioo (-ε₀) ε₀ ∧ t ∈ Ioo (-δ) δ ∧ σ t ∈ Ioo (-δ) δ := fun t ht => by
    have h1 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : ε ≤ δ := min_le_right _ _
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      hε₁_prop (by rw [Real.dist_eq, sub_zero]; exact (abs_lt.mpr ht).trans_le h2)⟩
  let Φ : ℝ → S → M := fun t p => ψ t (σ t) p
  refine ⟨ε, Φ, hε, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, p⟩ ⟨ht, _⟩
    obtain ⟨ht0, htδ, hσδ⟩ := ht_in t ht
    have hσ_cm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω σ t := (hσ_an t ht0).contDiffAt.contMDiffAt
    have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) ω
        (fun q : ℝ × S => ((q.1, σ q.1), q.2)) (t, p) :=
      (contMDiffAt_fst.prodMk (hσ_cm.comp _ contMDiffAt_fst)).prodMk contMDiffAt_snd
    exact ((hψ_cm.contMDiffAt (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
      ⟨⟨htδ, hσδ⟩, mem_univ p⟩)).comp (t, p) hmap).contMDiffWithinAt
  · intro p; simp [Φ, hσ0, hψ0]
  · intro t ht
    obtain ⟨_, htδ, hσδ⟩ := ht_in t ht
    exact hψ_emb t htδ (σ t) hσδ
  · intro t ht
    obtain ⟨ht0, _, _⟩ := ht_in t ht
    have h0 : areaFn (0, 0) = surfaceArea g φ := by
      simp only [areaFn, show ψ 0 0 = φ from funext hψ0]
    exact (hσ_area t ht0).trans h0
  · intro p
    simpa [Φ] using hψv p rfl hσ0 (hasDerivAt_id (0 : ℝ)) hσd

end MO421824Proof

theorem OMA.solution : type_of% @OMA.S_mo_421824.main :=
  @MO421824Proof.exists_area_preserving_variation
