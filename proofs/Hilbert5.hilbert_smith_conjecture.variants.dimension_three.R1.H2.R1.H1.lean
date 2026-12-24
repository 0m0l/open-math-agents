import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H2_R1
import Mathlib

/-!
# Newman's Local Small-Orbit Theorem in Three Dimensions

Self-contained proof of `OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H2_R1.H1`:
a prime-period homeomorphism of a chart neighborhood in `ℝ³` moving every point of `closedBall a (2*r)`
by less than `r / 4` fixes `ball a r` pointwise.

Proof outline:
1. Analytic Heinz degree `heinzDeg` on `R3 := Fin 3 → ℝ` via iterated `intervalIntegral` with an even
   product smooth bump `Phi` and explicit `3 × 3` cofactors + Piola identity, yielding homotopy
   invariance, Poincaré lemma on cubes (scale/bump independence), normalization, excision/additivity,
   and invertible-linear left-composition `heinzDeg (A ∘ g) = sgn(det A) * heinzDeg g`.
2. Kuhn piecewise-linear triangulation approximation on cubes and a cubic moment-curve shift avoiding
   finitely many proper affine subspaces to obtain finitely many non-degenerate affine zeros.
3. Rescaling a hypothetical non-fixed point `y₀ ∈ ball a r` to `0` (`r = 1`), forming the orbit-average
   map `fbar(x) = (1 / p) ∑_{i < p} f^i(x)` on the invariant compact set `Y`, perturbing `fbar`
   equivariantly across finitely many free-orbit charts to an invariant map `F` with finite free orbits
   of invertible-affine zeros, and comparing the global degree (`1`) against the sum of local degrees
   (`p * m`), yielding `p ∣ 1`, contradiction.
-/

namespace OMA.P_Hilbert5_dim3_R1_H2_R1_H1

open Set Filter Topology Metric Finset
open scoped BigOperators Classical Matrix

noncomputable section

abbrev R3 := Fin 3 → ℝ

def basisVec (j : Fin 3) : R3 := Pi.single j 1

lemma update_eq_add_smul (x : R3) (j : Fin 3) (t : ℝ) :
    Function.update x j t = x + (t - x j) • basisVec j := by
  ext i
  by_cases h : i = j
  · subst h; simp [basisVec]
  · simp [Function.update_of_ne h, basisVec, Pi.single_eq_of_ne h]

lemma vec3_eq (x : R3) : ![x 0, x 1, x 2] = x := by
  ext i; fin_cases i <;> rfl

lemma continuous_vec3 : Continuous (fun p : ℝ × ℝ × ℝ => (![p.1, p.2.1, p.2.2] : R3)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

/- ### Section 1: Iterated Box Integral on `[-R, R]^3` -/

def boxInt (R : ℝ) (f : R3 → ℝ) : ℝ :=
  ∫ x0 in (-R)..R, ∫ x1 in (-R)..R, ∫ x2 in (-R)..R, f ![x0, x1, x2]

def boxSet (R : ℝ) : Set R3 := Set.pi univ (fun _ : Fin 3 => Icc (-R) R)

lemma mem_boxSet_iff {R : ℝ} {x : R3} : x ∈ boxSet R ↔ ∀ i : Fin 3, -R ≤ x i ∧ x i ≤ R := by
  simp only [boxSet, Set.mem_univ_pi, Set.mem_Icc]

lemma mem_boxSet_iff_norm {R : ℝ} (hR : 0 ≤ R) {x : R3} : x ∈ boxSet R ↔ ‖x‖ ≤ R := by
  rw [mem_boxSet_iff, pi_norm_le_iff_of_nonneg hR]
  simp [Real.norm_eq_abs, abs_le]

lemma isCompact_boxSet (R : ℝ) : IsCompact (boxSet R) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma intervalIntegral_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply MeasureTheory.integral_integral_swap
  change MeasureTheory.Integrable (fun p : ℝ × ℝ => f p.1 p.2)
    ((MeasureTheory.volume.restrict (Ioc a b)).prod (MeasureTheory.volume.restrict (Ioc c d)))
  rw [MeasureTheory.Measure.prod_restrict]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

lemma continuousOn_param_integral {α : Type*} [MetricSpace α] {K : Set α} (hK : IsCompact K)
    {a b : ℝ} (hab : a ≤ b) {f : α → ℝ → ℝ}
    (hf : ContinuousOn (fun p : α × ℝ => f p.1 p.2) (K ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ t in a..b, f x t) K := by
  have hu := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / (b - a + 1)) (by positivity)
  refine ⟨δ, hδpos, fun y hy hdist => ?_⟩
  have hiy : IntervalIntegrable (fun t => f y t) MeasureTheory.volume a b :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hy, ht⟩)).intervalIntegrable_of_Icc hab
  have hix : IntervalIntegrable (fun t => f x t) MeasureTheory.volume a b :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hx, ht⟩)).intervalIntegrable_of_Icc hab
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hiy hix]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => f y t - f x t) (C := ε / (b - a + 1)) fun t ht => by
    rw [Set.uIoc_of_le hab] at ht
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hδ (y, t) ⟨hy, ht'⟩ (x, t) ⟨hx, ht'⟩
      (by simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist)).le
  rw [Real.norm_eq_abs, show |b - a| = b - a from abs_of_nonneg (by linarith)] at hle
  have hlt : ε / (b - a + 1) * (b - a) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  exact lt_of_le_of_lt hle hlt

lemma continuous_param_integral {α : Type*} [MetricSpace α] [LocallyCompactSpace α]
    {a b : ℝ} (hab : a ≤ b) {f : α → ℝ → ℝ}
    (hf : Continuous (fun p : α × ℝ => f p.1 p.2)) :
    Continuous (fun x => ∫ t in a..b, f x t) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
  exact (continuousOn_param_integral hKc hab hf.continuousOn).continuousAt hKx

lemma continuousOn_slice2' {R : ℝ} {f : R3 → ℝ} (hf : ContinuousOn f (boxSet R))
    {x0 x1 : ℝ} (h0 : x0 ∈ Icc (-R) R) (h1 : x1 ∈ Icc (-R) R) :
    ContinuousOn (fun x2 => f ![x0, x1, x2]) (Icc (-R) R) := by
  refine hf.comp (continuous_vec3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn ?_
  intro x2 h2 i _; fin_cases i <;> assumption

lemma continuousOn_int2 {R : ℝ} (hR : 0 ≤ R) {f : R3 → ℝ} (hf : ContinuousOn f (boxSet R)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ x2 in (-R)..R, f ![p.1, p.2, x2]) (Icc (-R) R ×ˢ Icc (-R) R) := by
  refine continuousOn_param_integral (isCompact_Icc.prod isCompact_Icc) (by linarith) ?_
  refine hf.comp (continuous_vec3.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).continuousOn ?_
  rintro ⟨⟨a, b⟩, c⟩ ⟨⟨ha, hb⟩, hc⟩ i _; fin_cases i <;> assumption

lemma continuousOn_int12 {R : ℝ} (hR : 0 ≤ R) {f : R3 → ℝ} (hf : ContinuousOn f (boxSet R)) :
    ContinuousOn (fun x0 : ℝ => ∫ x1 in (-R)..R, ∫ x2 in (-R)..R, f ![x0, x1, x2]) (Icc (-R) R) :=
  continuousOn_param_integral isCompact_Icc (by linarith) (continuousOn_int2 hR hf)

lemma boxInt_zero (R : ℝ) : boxInt R (fun _ => 0) = 0 := by
  simp [boxInt]

lemma boxInt_add {R : ℝ} (hR : 0 ≤ R) {f g : R3 → ℝ}
    (hf : ContinuousOn f (boxSet R)) (hg : ContinuousOn g (boxSet R)) :
    boxInt R (fun x => f x + g x) = boxInt R f + boxInt R g := by
  unfold boxInt
  have h2 : ∀ x0 ∈ Icc (-R) R, ∀ x1 ∈ Icc (-R) R,
      (∫ x2 in (-R)..R, (f ![x0, x1, x2] + g ![x0, x1, x2])) =
      (∫ x2 in (-R)..R, f ![x0, x1, x2]) + ∫ x2 in (-R)..R, g ![x0, x1, x2] := fun x0 h0 x1 h1 =>
    intervalIntegral.integral_add
      ((continuousOn_slice2' hf h0 h1).intervalIntegrable_of_Icc (by linarith))
      ((continuousOn_slice2' hg h0 h1).intervalIntegrable_of_Icc (by linarith))
  have h1 : ∀ x0 ∈ Icc (-R) R,
      (∫ x1 in (-R)..R, ∫ x2 in (-R)..R, (f ![x0, x1, x2] + g ![x0, x1, x2])) =
      (∫ x1 in (-R)..R, ∫ x2 in (-R)..R, f ![x0, x1, x2]) +
      (∫ x1 in (-R)..R, ∫ x2 in (-R)..R, g ![x0, x1, x2]) := by
    intro x0 h0
    rw [intervalIntegral.integral_congr (fun x1 hx1 => h2 x0 h0 x1 (by rwa [Set.uIcc_of_le (by linarith)] at hx1))]
    exact intervalIntegral.integral_add
      (((continuousOn_int2 hR hf).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x1 hx1 => ⟨h0, hx1⟩)).intervalIntegrable_of_Icc (by linarith))
      (((continuousOn_int2 hR hg).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x1 hx1 => ⟨h0, hx1⟩)).intervalIntegrable_of_Icc (by linarith))
  rw [intervalIntegral.integral_congr (fun x0 hx0 => h1 x0 (by rwa [Set.uIcc_of_le (by linarith)] at hx0))]
  exact intervalIntegral.integral_add
    ((continuousOn_int12 hR hf).intervalIntegrable_of_Icc (by linarith))
    ((continuousOn_int12 hR hg).intervalIntegrable_of_Icc (by linarith))

lemma boxInt_smul (R c : ℝ) (f : R3 → ℝ) :
    boxInt R (fun x => c * f x) = c * boxInt R f := by
  simp [boxInt, intervalIntegral.integral_const_mul]

lemma boxInt_congr {R : ℝ} (hR : 0 ≤ R) {f g : R3 → ℝ}
    (hfg : ∀ x ∈ boxSet R, f x = g x) : boxInt R f = boxInt R g := by
  unfold boxInt
  apply intervalIntegral.integral_congr; intro x0 hx0
  rw [Set.uIcc_of_le (by linarith)] at hx0
  apply intervalIntegral.integral_congr; intro x1 hx1
  rw [Set.uIcc_of_le (by linarith)] at hx1
  apply intervalIntegral.integral_congr; intro x2 hx2
  rw [Set.uIcc_of_le (by linarith)] at hx2
  exact hfg ![x0, x1, x2] (fun i _ => by fin_cases i <;> assumption)

lemma boxInt_prod (R : ℝ) (f0 f1 f2 : ℝ → ℝ) :
    boxInt R (fun x => f0 (x 0) * f1 (x 1) * f2 (x 2)) =
      (∫ t in (-R)..R, f0 t) * (∫ t in (-R)..R, f1 t) * (∫ t in (-R)..R, f2 t) := by
  unfold boxInt
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

lemma boxInt_nonneg {R : ℝ} (hR : 0 ≤ R) {f : R3 → ℝ} (hf : ∀ x ∈ boxSet R, 0 ≤ f x) :
    0 ≤ boxInt R f := by
  unfold boxInt
  refine intervalIntegral.integral_nonneg (by linarith) fun x0 h0 => ?_
  refine intervalIntegral.integral_nonneg (by linarith) fun x1 h1 => ?_
  refine intervalIntegral.integral_nonneg (by linarith) fun x2 h2 => ?_
  exact hf ![x0, x1, x2] (fun i _ => by fin_cases i <;> assumption)

lemma boxInt_le_boxInt {R : ℝ} (hR : 0 ≤ R) {f g : R3 → ℝ}
    (hf : ContinuousOn f (boxSet R)) (hg : ContinuousOn g (boxSet R))
    (hfg : ∀ x ∈ boxSet R, f x ≤ g x) : boxInt R f ≤ boxInt R g := by
  have h0 : 0 ≤ boxInt R (fun x => g x + (-1) * f x) :=
    boxInt_nonneg hR (fun x hx => by linarith [hfg x hx])
  have hf' : ContinuousOn (fun x => (-1 : ℝ) * f x) (boxSet R) := continuousOn_const.mul hf
  rw [boxInt_add hR hg hf', boxInt_smul] at h0
  linarith

lemma boxInt_finset_sum {ι : Type*} {s : Finset ι} {R : ℝ} (hR : 0 ≤ R)
    {f : ι → R3 → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) (boxSet R)) :
    boxInt R (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, boxInt R (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [boxInt]
  | insert a s ha ih =>
    have hfa : ContinuousOn (f a) (boxSet R) := hf a (mem_insert_self a s)
    have hfs : ContinuousOn (fun x => ∑ i ∈ s, f i x) (boxSet R) :=
      continuousOn_finsetSum s (fun i hi => hf i (mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [boxInt_add hR hfa hfs, ih (fun i hi => hf i (mem_insert_of_mem hi))]

lemma boxInt_swap12 {R : ℝ} (hR : 0 ≤ R) {f : R3 → ℝ} (hf : ContinuousOn f (boxSet R)) :
    boxInt R f = ∫ x0 in (-R)..R, ∫ x2 in (-R)..R, ∫ x1 in (-R)..R, f ![x0, x1, x2] := by
  unfold boxInt
  apply intervalIntegral.integral_congr; intro x0 hx0
  rw [Set.uIcc_of_le (by linarith)] at hx0
  refine intervalIntegral_swap (by linarith) (by linarith) ?_
  refine hf.comp (continuous_vec3.comp (continuous_const.prodMk continuous_id)).continuousOn ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩ i _; fin_cases i <;> assumption

lemma boxInt_swap01 {R : ℝ} (hR : 0 ≤ R) {f : R3 → ℝ} (hf : ContinuousOn f (boxSet R)) :
    boxInt R f = ∫ x1 in (-R)..R, ∫ x0 in (-R)..R, ∫ x2 in (-R)..R, f ![x0, x1, x2] :=
  intervalIntegral_swap (by linarith) (by linarith) (continuousOn_int2 hR hf)

/- ### Section 2: Partial Derivatives, Divergence Theorem on Boxes, and Leibniz Rule -/

def pd (j : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x j t)) (x j)

lemma pd_eq_fderiv {j : Fin 3} {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) :
    pd j f x = fderiv ℝ f x (basisVec j) := by
  have h1 : HasDerivAt (fun t : ℝ => Function.update x j t) (basisVec j) (x j) := by
    have hfun : (fun t : ℝ => Function.update x j t) = (fun t : ℝ => x + (t - x j) • basisVec j) :=
      funext (update_eq_add_smul x j)
    rw [hfun]
    simpa using ((hasDerivAt_id (x j)).sub_const (x j)).smul_const (basisVec j) |>.const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x j) h1).deriv

lemma pd_add {j : Fin 3} {f g : R3 → ℝ} {x : R3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd j (fun y => f y + g y) x = pd j f x + pd j g x := by
  rw [pd_eq_fderiv (hf.fun_add hg), pd_eq_fderiv hf, pd_eq_fderiv hg, fderiv_fun_add hf hg]
  rfl

lemma pd_mul {j : Fin 3} {f g : R3 → ℝ} {x : R3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd j (fun y => f y * g y) x = pd j f x * g x + f x * pd j g x := by
  rw [pd_eq_fderiv (hf.fun_mul hg), pd_eq_fderiv hf, pd_eq_fderiv hg, fderiv_fun_mul hf hg]
  simp [mul_comm, add_comm]

lemma pd_sub {j : Fin 3} {f g : R3 → ℝ} {x : R3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd j (fun y => f y - g y) x = pd j f x - pd j g x := by
  rw [pd_eq_fderiv (hf.fun_sub hg), pd_eq_fderiv hf, pd_eq_fderiv hg, fderiv_fun_sub hf hg]
  rfl

lemma pd_const_mul {j : Fin 3} {c : ℝ} {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) :
    pd j (fun y => c * f y) x = c * pd j f x := by
  rw [pd_eq_fderiv (hf.const_mul c), pd_eq_fderiv hf, fderiv_const_mul hf]
  rfl

lemma pd_comm {i j : Fin 3} {f : R3 → ℝ} {x : R3} (hf : ContDiffAt ℝ 2 f x) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    filter_upwards [hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with y hy
    exact hy.differentiableAt (by decide)
  have heq : pd j f =ᶠ[𝓝 x] fun y => fderiv ℝ f y (basisVec j) :=
    hev.mono fun y hy => pd_eq_fderiv hy
  have heq' : pd i f =ᶠ[𝓝 x] fun y => fderiv ℝ f y (basisVec i) :=
    hev.mono fun y hy => pd_eq_fderiv hy
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have h1 : pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (basisVec i) (basisVec j) := by
    have hcomp : HasFDerivAt (fun y => fderiv ℝ f y (basisVec j))
        ((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec j)).hasFDerivAt.comp x hd_fderiv.hasFDerivAt
    have hd2 : DifferentiableAt ℝ (pd j f) x := hcomp.differentiableAt.congr_of_eventuallyEq heq
    rw [pd_eq_fderiv hd2, heq.fderiv_eq, hcomp.fderiv]; rfl
  have h2 : pd j (pd i f) x = fderiv ℝ (fderiv ℝ f) x (basisVec j) (basisVec i) := by
    have hcomp : HasFDerivAt (fun y => fderiv ℝ f y (basisVec i))
        ((ContinuousLinearMap.apply ℝ ℝ (basisVec i)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).hasFDerivAt.comp x hd_fderiv.hasFDerivAt
    have hd2 : DifferentiableAt ℝ (pd i f) x := hcomp.differentiableAt.congr_of_eventuallyEq heq'
    rw [pd_eq_fderiv hd2, heq'.fderiv_eq, hcomp.fderiv]; rfl
  rw [h1, h2]
  exact hf.isSymmSndFDerivAt (by norm_num) (basisVec i) (basisVec j)

lemma pd_comp {j : Fin 3} {φ : R3 → ℝ} {G : R3 → R3} {x : R3}
    (hφ : DifferentiableAt ℝ φ (G x)) (hG : DifferentiableAt ℝ G x) :
    pd j (fun y => φ (G y)) x = ∑ k : Fin 3, pd k φ (G x) * pd j (fun y => G y k) x := by
  have hcomp : HasFDerivAt (fun y => φ (G y)) ((fderiv ℝ φ (G x)).comp (fderiv ℝ G x)) x :=
    hφ.hasFDerivAt.comp x hG.hasFDerivAt
  rw [pd_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hv : fderiv ℝ G x (basisVec j) = ∑ k : Fin 3, (pd j (fun y => G y k) x) • basisVec k := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hc : HasFDerivAt (fun y => G y i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ G x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x hG.hasFDerivAt
    rw [pd_eq_fderiv hc.differentiableAt, hc.fderiv]; rfl
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, pd_eq_fderiv hφ, mul_comm]

lemma boxInt_pd_eq_zero {R : ℝ} (hR : 0 ≤ R) (j : Fin 3) {f : R3 → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hbd : ∀ x ∈ boxSet R, |x j| = R → f x = 0) :
    boxInt R (pd j f) = 0 := by
  have hcont_pd : Continuous (pd j f) := by
    have heq : pd j f = fun x => fderiv ℝ f x (basisVec j) :=
      funext fun x => pd_eq_fderiv (hf.differentiable (by decide) x)
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec j)).continuous.comp (hf.continuous_fderiv (by decide))
  have hftc : ∀ (x : R3), (∀ i : Fin 3, i ≠ j → x i ∈ Icc (-R) R) →
      (∫ t in (-R)..R, pd j f (Function.update x j t)) = 0 := by
    intro x hx
    have hda : ∀ t ∈ Set.uIcc (-R) R, HasDerivAt (fun s => f (Function.update x j s))
        (pd j f (Function.update x j t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => Function.update x j s) (basisVec j) t := by
        have hfun : (fun s : ℝ => Function.update x j s) =
            (fun s : ℝ => Function.update x j t + (s - t) • basisVec j) := by
          ext s i; by_cases h : i = j
          · subst h; simp [basisVec]
          · simp [Function.update_of_ne h, basisVec, Pi.single_eq_of_ne h]
        rw [hfun]
        simpa using (((hasDerivAt_id t).sub_const t).smul_const (basisVec j)).const_add (Function.update x j t)
      have hd := (hf.differentiable (by decide) (Function.update x j t)).hasFDerivAt.comp_hasDerivAt t h1
      rw [pd_eq_fderiv (hf.differentiable (by decide) (Function.update x j t))]
      exact hd
    have hint : IntervalIntegrable (fun t => pd j f (Function.update x j t)) MeasureTheory.volume (-R) R := by
      have hupd : Continuous (fun t : ℝ => Function.update x j t) := by
        have hfun : (fun t : ℝ => Function.update x j t) = fun t => x + (t - x j) • basisVec j :=
          funext (update_eq_add_smul x j)
        rw [hfun]; fun_prop
      exact (hcont_pd.comp hupd).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hda hint]
    have hR1 : f (Function.update x j R) = 0 := by
      refine hbd _ (fun i _ => ?_) (by simp [abs_of_nonneg hR])
      by_cases hij : i = j
      · subst hij; simp [neg_le_self hR]
      · simpa [Function.update_of_ne hij] using hx i hij
    have hR2 : f (Function.update x j (-R)) = 0 := by
      refine hbd _ (fun i _ => ?_) (by simp [abs_of_nonneg hR])
      by_cases hij : i = j
      · subst hij; simp [neg_le_self hR]
      · simpa [Function.update_of_ne hij] using hx i hij
    rw [hR1, hR2, sub_self]
  match j with
  | 0 =>
    rw [boxInt_swap01 hR hcont_pd.continuousOn]
    have hswap : (∫ x1 in (-R)..R, ∫ x0 in (-R)..R, ∫ x2 in (-R)..R, pd 0 f ![x0, x1, x2]) =
        ∫ x1 in (-R)..R, ∫ x2 in (-R)..R, ∫ x0 in (-R)..R, pd 0 f ![x0, x1, x2] := by
      apply intervalIntegral.integral_congr; intro x1 _
      refine intervalIntegral_swap (by linarith) (by linarith) ?_
      exact (hcont_pd.comp (continuous_vec3.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))).continuousOn
    rw [hswap]
    have hinner : ∀ x1 ∈ Set.uIcc (-R) R, ∀ x2 ∈ Set.uIcc (-R) R,
        (∫ x0 in (-R)..R, pd 0 f ![x0, x1, x2]) = 0 := by
      intro x1 h1 x2 h2
      rw [Set.uIcc_of_le (by linarith)] at h1 h2
      have := hftc ![0, x1, x2] (fun i hi => by fin_cases i <;> simp_all)
      simpa [show ∀ t : ℝ, Function.update (![0, x1, x2] : R3) 0 t = ![t, x1, x2] from
        fun t => by ext i; fin_cases i <;> simp] using this
    rw [intervalIntegral.integral_congr (fun x1 h1 =>
      intervalIntegral.integral_congr (fun x2 h2 => hinner x1 h1 x2 h2))]
    simp
  | 1 =>
    rw [boxInt_swap12 hR hcont_pd.continuousOn]
    have hinner : ∀ x0 ∈ Set.uIcc (-R) R, ∀ x2 ∈ Set.uIcc (-R) R,
        (∫ x1 in (-R)..R, pd 1 f ![x0, x1, x2]) = 0 := by
      intro x0 h0 x2 h2
      rw [Set.uIcc_of_le (by linarith)] at h0 h2
      have := hftc ![x0, 0, x2] (fun i hi => by fin_cases i <;> simp_all)
      simpa [show ∀ t : ℝ, Function.update (![x0, 0, x2] : R3) 1 t = ![x0, t, x2] from
        fun t => by ext i; fin_cases i <;> simp] using this
    rw [intervalIntegral.integral_congr (fun x0 h0 =>
      intervalIntegral.integral_congr (fun x2 h2 => hinner x0 h0 x2 h2))]
    simp
  | 2 =>
    unfold boxInt
    have hinner : ∀ x0 ∈ Set.uIcc (-R) R, ∀ x1 ∈ Set.uIcc (-R) R,
        (∫ x2 in (-R)..R, pd 2 f ![x0, x1, x2]) = 0 := by
      intro x0 h0 x1 h1
      rw [Set.uIcc_of_le (by linarith)] at h0 h1
      have := hftc ![x0, x1, 0] (fun i hi => by fin_cases i <;> simp_all)
      simpa [show ∀ t : ℝ, Function.update (![x0, x1, 0] : R3) 2 t = ![x0, x1, t] from
        fun t => by ext i; fin_cases i <;> simp] using this
    rw [intervalIntegral.integral_congr (fun x0 h0 =>
      intervalIntegral.integral_congr (fun x1 h1 => hinner x0 h0 x1 h1))]
    simp

/-- 1D Leibniz rule on a compact interval with continuous parameter derivative. -/
lemma hasDerivAt_intervalIntegral_of_continuous {a b t0 : ℝ} (hab : a ≤ b)
    {F dF : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hdF : Continuous (fun p : ℝ × ℝ => dF p.1 p.2))
    (hderiv : ∀ t x, HasDerivAt (fun s => F s x) (dF t x) t) :
    HasDerivAt (fun t => ∫ x in a..b, F t x) (∫ x in a..b, dF t0 x) t0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t0 - 1) (b := t0 + 1) |>.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hdF.continuousOn
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (x₀ := t0) (a := a) (b := b) (F := F) (F' := dF)
    (bound := fun _ => max C 0) (s := ball t0 1) (Metric.ball_mem_nhds t0 zero_lt_one)
    (Filter.Eventually.of_forall fun t => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hdF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx t ht => by
      rw [Set.uIoc_of_le hab] at hx
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have hp : (t, x) ∈ Icc (t0 - 1) (t0 + 1) ×ˢ Icc a b := ⟨⟨by linarith, by linarith⟩, ⟨hx.1.le, hx.2⟩⟩
      exact le_trans (hC (t, x) hp) (le_max_left C 0))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ t _ => hderiv t x)
  exact hdom.2

lemma hasDerivAt_boxInt {R t0 : ℝ} (hR : 0 ≤ R) {F dF : ℝ → R3 → ℝ}
    (hF : Continuous (fun p : ℝ × R3 => F p.1 p.2))
    (hdF : Continuous (fun p : ℝ × R3 => dF p.1 p.2))
    (hderiv : ∀ t x, HasDerivAt (fun s => F s x) (dF t x) t) :
    HasDerivAt (fun t => boxInt R (F t)) (boxInt R (dF t0)) t0 := by
  have h1 : ∀ x0 x1 t, HasDerivAt (fun s => ∫ x2 in (-R)..R, F s ![x0, x1, x2])
      (∫ x2 in (-R)..R, dF t ![x0, x1, x2]) t := fun x0 x1 t =>
    hasDerivAt_intervalIntegral_of_continuous (by linarith)
      (hF.comp (continuous_fst.prodMk (continuous_vec3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))))
      (hdF.comp (continuous_fst.prodMk (continuous_vec3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))))
      (fun s x2 => hderiv s ![x0, x1, x2])
  have hcF1 : Continuous (fun p : ℝ × ℝ × ℝ => ∫ x2 in (-R)..R, F p.1 ![p.2.1, p.2.2, x2]) :=
    continuous_param_integral (by linarith)
      (hF.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_vec3.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))))
  have hcdF1 : Continuous (fun p : ℝ × ℝ × ℝ => ∫ x2 in (-R)..R, dF p.1 ![p.2.1, p.2.2, x2]) :=
    continuous_param_integral (by linarith)
      (hdF.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_vec3.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))))
  have h2 : ∀ x0 t, HasDerivAt (fun s => ∫ x1 in (-R)..R, ∫ x2 in (-R)..R, F s ![x0, x1, x2])
      (∫ x1 in (-R)..R, ∫ x2 in (-R)..R, dF t ![x0, x1, x2]) t := fun x0 t =>
    hasDerivAt_intervalIntegral_of_continuous (by linarith)
      (hcF1.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      (hcdF1.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      (fun s x1 => h1 x0 x1 s)
  have hcF2 : Continuous (fun p : ℝ × ℝ => ∫ x1 in (-R)..R, ∫ x2 in (-R)..R, F p.1 ![p.2, x1, x2]) :=
    continuous_param_integral (by linarith)
      (hcF1.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hcdF2 : Continuous (fun p : ℝ × ℝ => ∫ x1 in (-R)..R, ∫ x2 in (-R)..R, dF p.1 ![p.2, x1, x2]) :=
    continuous_param_integral (by linarith)
      (hcdF1.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  exact hasDerivAt_intervalIntegral_of_continuous (by linarith) hcF2 hcdF2 (fun s x0 => h2 x0 s)

/- ### Section 3: Explicit `3 × 3` Jacobian, Cofactors, Piola Identity, and Heinz Divergence -/

def jacMat (G : R3 → R3) (x : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => pd j (fun y => G y i) x

def jacDet (G : R3 → R3) (x : R3) : ℝ := (jacMat G x).det

def cofMat (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => A 1 1 * A 2 2 - A 1 2 * A 2 1
  | 0, 1 => -(A 1 0 * A 2 2 - A 1 2 * A 2 0)
  | 0, 2 => A 1 0 * A 2 1 - A 1 1 * A 2 0
  | 1, 0 => -(A 0 1 * A 2 2 - A 0 2 * A 2 1)
  | 1, 1 => A 0 0 * A 2 2 - A 0 2 * A 2 0
  | 1, 2 => -(A 0 0 * A 2 1 - A 0 1 * A 2 0)
  | 2, 0 => A 0 1 * A 1 2 - A 0 2 * A 1 1
  | 2, 1 => -(A 0 0 * A 1 2 - A 0 2 * A 1 0)
  | 2, 2 => A 0 0 * A 1 1 - A 0 1 * A 1 0

lemma cofMat_mul_row (A : Matrix (Fin 3) (Fin 3) ℝ) (i k : Fin 3) :
    ∑ j : Fin 3, cofMat A i j * A k j = if i = k then A.det else 0 := by
  fin_cases i <;> fin_cases k <;>
    simp [cofMat, Fin.sum_univ_three, Matrix.det_fin_three] <;> ring

lemma det_fin_three_deriv {A dA : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (dA t i j) t) :
    HasDerivAt (fun s => (A s).det) (∑ i : Fin 3, ∑ j : Fin 3, cofMat (A t) i j * dA t i j) t := by
  have heq : (fun s => (A s).det) = fun s =>
      A s 0 0 * (A s 1 1 * A s 2 2 - A s 1 2 * A s 2 1) -
      A s 0 1 * (A s 1 0 * A s 2 2 - A s 1 2 * A s 2 0) +
      A s 0 2 * (A s 1 0 * A s 2 1 - A s 1 1 * A s 2 0) := by
    ext s; simp [Matrix.det_fin_three]; ring
  rw [heq]
  have hd :=
    ((hA 0 0).mul (((hA 1 1).mul (hA 2 2)).sub ((hA 1 2).mul (hA 2 1)))).sub
    ((hA 0 1).mul (((hA 1 0).mul (hA 2 2)).sub ((hA 1 2).mul (hA 2 0)))) |>.add
    ((hA 0 2).mul (((hA 1 0).mul (hA 2 1)).sub ((hA 1 1).mul (hA 2 0))))
  refine hd.congr_deriv ?_
  simp only [Fin.sum_univ_three, cofMat, Pi.mul_apply, Pi.sub_apply]
  ring

lemma piola_identity {G : R3 → R3} (hG : ContDiff ℝ 2 G) (i : Fin 3) (x : R3) :
    ∑ j : Fin 3, pd j (fun y => cofMat (jacMat G y) i j) x = 0 := by
  have hGi : ∀ k : Fin 3, ContDiff ℝ 2 (fun y => G y k) := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff.comp hG
  have hd_pd : ∀ k l : Fin 3, DifferentiableAt ℝ (pd l (fun y => G y k)) x := fun k l => by
    have heq : pd l (fun y => G y k) = fun y => fderiv ℝ (fun z => G z k) y (basisVec l) :=
      funext fun y => pd_eq_fderiv ((hGi k).differentiable (by decide) y)
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec l)).differentiableAt.comp x
      (((hGi k).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide))
  have hsymm : ∀ k a b : Fin 3, pd a (pd b (fun y => G y k)) x = pd b (pd a (fun y => G y k)) x :=
    fun k a b => pd_comm (hGi k).contDiffAt
  have hneg : ∀ (f : R3 → ℝ) (j : Fin 3), DifferentiableAt ℝ f x → pd j (fun y => -f y) x = -pd j f x := by
    intro f j hf; simpa using pd_const_mul (c := -1) (j := j) hf
  have hmin : ∀ (a b c d : Fin 3) (j : Fin 3),
      pd j (fun y => pd b (fun z => G z a) y * pd d (fun z => G z c) y -
                     pd d (fun z => G z a) y * pd b (fun z => G z c) y) x =
      (pd j (pd b (fun z => G z a)) x * pd d (fun z => G z c) x +
       pd b (fun z => G z a) x * pd j (pd d (fun z => G z c)) x) -
      (pd j (pd d (fun z => G z a)) x * pd b (fun z => G z c) x +
       pd d (fun z => G z a) x * pd j (pd b (fun z => G z c)) x) := fun a b c d j => by
    rw [pd_sub ((hd_pd a b).fun_mul (hd_pd c d)) ((hd_pd a d).fun_mul (hd_pd c b)),
        pd_mul (hd_pd a b) (hd_pd c d), pd_mul (hd_pd a d) (hd_pd c b)]
  match i with
  | 0 =>
    simp only [Fin.sum_univ_three, cofMat, jacMat]
    rw [hneg _ 1 (((hd_pd 1 0).fun_mul (hd_pd 2 2)).fun_sub ((hd_pd 1 2).fun_mul (hd_pd 2 0))),
        hmin 1 1 2 2 0, hmin 1 0 2 2 1, hmin 1 0 2 1 2]
    rw [hsymm 1 0 1, hsymm 1 0 2, hsymm 1 1 2, hsymm 2 0 1, hsymm 2 0 2, hsymm 2 1 2]
    ring
  | 1 =>
    simp only [Fin.sum_univ_three, cofMat, jacMat]
    rw [hneg _ 0 (((hd_pd 0 1).fun_mul (hd_pd 2 2)).fun_sub ((hd_pd 0 2).fun_mul (hd_pd 2 1))),
        hneg _ 2 (((hd_pd 0 0).fun_mul (hd_pd 2 1)).fun_sub ((hd_pd 0 1).fun_mul (hd_pd 2 0))),
        hmin 0 1 2 2 0, hmin 0 0 2 2 1, hmin 0 0 2 1 2]
    rw [hsymm 0 0 1, hsymm 0 0 2, hsymm 0 1 2, hsymm 2 0 1, hsymm 2 0 2, hsymm 2 1 2]
    ring
  | 2 =>
    simp only [Fin.sum_univ_three, cofMat, jacMat]
    rw [hneg _ 1 (((hd_pd 0 0).fun_mul (hd_pd 1 2)).fun_sub ((hd_pd 0 2).fun_mul (hd_pd 1 0))),
        hmin 0 1 1 2 0, hmin 0 0 1 2 1, hmin 0 0 1 1 2]
    rw [hsymm 0 0 1, hsymm 0 0 2, hsymm 0 1 2, hsymm 1 0 1, hsymm 1 0 2, hsymm 1 1 2]
    ring

lemma contDiff_pd_comp {G : R3 → R3} (hG : ContDiff ℝ 2 G) (k l : Fin 3) :
    ContDiff ℝ 1 (pd l (fun y => G y k)) := by
  have hGk : ContDiff ℝ 2 (fun y => G y k) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff.comp hG
  have heq : pd l (fun y => G y k) = fun y => fderiv ℝ (fun z => G z k) y (basisVec l) :=
    funext fun y => pd_eq_fderiv (hGk.differentiable (by decide) y)
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec l)).contDiff.comp (hGk.fderiv_right (m := 1) (by norm_num))

lemma contDiff_cofMat {G : R3 → R3} (hG : ContDiff ℝ 2 G) (i j : Fin 3) :
    ContDiff ℝ 1 (fun y => cofMat (jacMat G y) i j) := by
  have h := contDiff_pd_comp hG
  match i, j with
  | 0, 0 => exact ((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1))
  | 0, 1 => exact (((h 1 0).mul (h 2 2)).sub ((h 1 2).mul (h 2 0))).neg
  | 0, 2 => exact ((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0))
  | 1, 0 => exact (((h 0 1).mul (h 2 2)).sub ((h 0 2).mul (h 2 1))).neg
  | 1, 1 => exact ((h 0 0).mul (h 2 2)).sub ((h 0 2).mul (h 2 0))
  | 1, 2 => exact (((h 0 0).mul (h 2 1)).sub ((h 0 1).mul (h 2 0))).neg
  | 2, 0 => exact ((h 0 1).mul (h 1 2)).sub ((h 0 2).mul (h 1 1))
  | 2, 1 => exact (((h 0 0).mul (h 1 2)).sub ((h 0 2).mul (h 1 0))).neg
  | 2, 2 => exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

lemma contDiff_jacDet {G : R3 → R3} (hG : ContDiff ℝ 2 G) :
    ContDiff ℝ 1 (jacDet G) := by
  have h := contDiff_pd_comp hG
  have heq : jacDet G = fun y =>
      pd 0 (fun z => G z 0) y * (pd 1 (fun z => G z 1) y * pd 2 (fun z => G z 2) y -
                                 pd 2 (fun z => G z 1) y * pd 1 (fun z => G z 2) y) -
      pd 1 (fun z => G z 0) y * (pd 0 (fun z => G z 1) y * pd 2 (fun z => G z 2) y -
                                 pd 2 (fun z => G z 1) y * pd 0 (fun z => G z 2) y) +
      pd 2 (fun z => G z 0) y * (pd 0 (fun z => G z 1) y * pd 1 (fun z => G z 2) y -
                                 pd 1 (fun z => G z 1) y * pd 0 (fun z => G z 2) y) := by
    ext y; simp [jacDet, jacMat, Matrix.det_fin_three]; ring
  rw [heq]
  exact (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).sub
         ((h 0 1).mul (((h 1 0).mul (h 2 2)).sub ((h 1 2).mul (h 2 0))))).add
         ((h 0 2).mul (((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0))))

/-- Key Heinz divergence identity: for any `C¹` vector field `W : R3 → R3` and `C²` map `G : R3 → R3`,
`(div W)(G x) * det(DG x) = div_x (cof(DG x)^T · W(G x))`. -/
lemma heinz_div_identity {G : R3 → R3} {W : R3 → R3} (hG : ContDiff ℝ 2 G) (hW : ContDiff ℝ 1 W)
    (x : R3) :
    (∑ k : Fin 3, pd k (fun z => W z k) (G x)) * jacDet G x =
      ∑ j : Fin 3, pd j (fun y => ∑ i : Fin 3, cofMat (jacMat G y) i j * W (G y) i) x := by
  have hWi : ∀ i : Fin 3, ContDiff ℝ 1 (fun z => W z i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hW
  have hcof_cd := contDiff_cofMat hG
  have hWG_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => W (G y) i) x := fun i =>
    ((hWi i).differentiable (by decide) (G x)).comp x (hG.differentiable (by decide) x)
  have hstep : ∀ j : Fin 3,
      pd j (fun y => ∑ i : Fin 3, cofMat (jacMat G y) i j * W (G y) i) x =
      ∑ i : Fin 3, (pd j (fun y => cofMat (jacMat G y) i j) x * W (G x) i +
        cofMat (jacMat G x) i j * ∑ k : Fin 3, pd k (fun z => W z i) (G x) * jacMat G x k j) := by
    intro j
    have hsum : ∀ (f0 f1 f2 : R3 → ℝ), DifferentiableAt ℝ f0 x → DifferentiableAt ℝ f1 x → DifferentiableAt ℝ f2 x →
        pd j (fun y => f0 y + f1 y + f2 y) x = pd j f0 x + pd j f1 x + pd j f2 x := fun f0 f1 f2 h0 h1 h2 => by
      rw [pd_add (h0.fun_add h1) h2, pd_add h0 h1]
    simp only [Fin.sum_univ_three]
    rw [hsum _ _ _
      (((hcof_cd 0 j).differentiable (by decide) x).fun_mul (hWG_d 0))
      (((hcof_cd 1 j).differentiable (by decide) x).fun_mul (hWG_d 1))
      (((hcof_cd 2 j).differentiable (by decide) x).fun_mul (hWG_d 2))]
    repeat rw [pd_mul ((hcof_cd _ j).differentiable (by decide) x) (hWG_d _)]
    repeat rw [pd_comp ((hWi _).differentiable (by decide) (G x)) (hG.differentiable (by decide) x)]
    simp only [jacMat, Fin.sum_univ_three]
  simp_rw [hstep]
  calc
    (∑ k : Fin 3, pd k (fun z => W z k) (G x)) * jacDet G x
      = ∑ i : Fin 3, ∑ k : Fin 3, pd k (fun z => W z i) (G x) * (if i = k then (jacMat G x).det else 0) := by
        simp [jacDet, Fin.sum_univ_three]; ring
    _ = ∑ i : Fin 3, ∑ k : Fin 3, pd k (fun z => W z i) (G x) * ∑ j : Fin 3, cofMat (jacMat G x) i j * jacMat G x k j := by
        simp_rw [cofMat_mul_row]
    _ = (∑ i : Fin 3, (∑ j : Fin 3, pd j (fun y => cofMat (jacMat G y) i j) x) * W (G x) i) +
        ∑ j : Fin 3, ∑ i : Fin 3, cofMat (jacMat G x) i j * ∑ k : Fin 3, pd k (fun z => W z i) (G x) * jacMat G x k j := by
        simp_rw [piola_identity hG, zero_mul, Finset.sum_const_zero, zero_add]
        simp [Fin.sum_univ_three]; ring
    _ = ∑ j : Fin 3, ∑ i : Fin 3, (pd j (fun y => cofMat (jacMat G y) i j) x * W (G x) i +
        cofMat (jacMat G x) i j * ∑ k : Fin 3, pd k (fun z => W z i) (G x) * jacMat G x k j) := by
        simp [Fin.sum_univ_three]; ring

/- ### Section 4: Even Product Smooth Bump `Phi`, Smooth Heinz Homotopy & Scale Invariance -/

def bump1 (t : ℝ) : ℝ := Real.smoothTransition (1 + t) * Real.smoothTransition (1 - t)

lemma bump1_contDiff : ContDiff ℝ (⊤ : ℕ∞) bump1 :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

lemma bump1_nonneg (t : ℝ) : 0 ≤ bump1 t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma bump1_even (t : ℝ) : bump1 (-t) = bump1 t := by
  simp only [bump1, sub_neg_eq_add, ← sub_eq_add_neg]; ring

lemma bump1_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : bump1 t = 0 := by
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    simp [bump1, Real.smoothTransition.zero_of_nonpos (show 1 - t ≤ 0 by linarith)]
  · rw [abs_of_neg h0] at ht
    simp [bump1, Real.smoothTransition.zero_of_nonpos (show 1 + t ≤ 0 by linarith)]

lemma bump1_pos_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : 0 < bump1 t := by
  rw [abs_lt] at ht
  exact mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
    (Real.smoothTransition.pos_of_pos (by linarith))

def bump1Mass : ℝ := ∫ t in (-1 : ℝ)..1, bump1 t

lemma bump1Mass_pos : 0 < bump1Mass := by
  unfold bump1Mass
  have hcont : Continuous bump1 := bump1_contDiff.continuous
  exact intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hcont.continuousOn
    (fun x _ => bump1_nonneg x) ⟨0, ⟨by norm_num, by norm_num⟩, bump1_pos_of_abs_lt_one (by norm_num)⟩

def normBump1 (t : ℝ) : ℝ := bump1 t / bump1Mass

lemma normBump1_contDiff : ContDiff ℝ (⊤ : ℕ∞) normBump1 :=
  bump1_contDiff.div_const bump1Mass

lemma normBump1_nonneg (t : ℝ) : 0 ≤ normBump1 t :=
  div_nonneg (bump1_nonneg t) bump1Mass_pos.le

lemma normBump1_even (t : ℝ) : normBump1 (-t) = normBump1 t := by
  simp [normBump1, bump1_even]

lemma normBump1_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : normBump1 t = 0 := by
  simp [normBump1, bump1_eq_zero_of_one_le ht]

lemma normBump1_integral_eq_one {R : ℝ} (hR : 1 ≤ R) :
    (∫ t in (-R)..R, normBump1 t) = 1 := by
  have hcont : Continuous normBump1 := normBump1_contDiff.continuous
  have h1 : (∫ t in (-R)..(-1 : ℝ), normBump1 t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact normBump1_eq_zero (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
  have h2 : (∫ t in (1 : ℝ)..R, normBump1 t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact normBump1_eq_zero (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable (-R) (-1)) (hcont.intervalIntegrable (-1) 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable (-R) 1) (hcont.intervalIntegrable 1 R)
  rw [← hsplit2, ← hsplit1, h1, h2, zero_add, add_zero]
  simp only [normBump1, intervalIntegral.integral_div, bump1Mass]
  exact div_self bump1Mass_pos.ne'

def normBump1S (δ : ℝ) (t : ℝ) : ℝ := δ⁻¹ * normBump1 (t / δ)

lemma normBump1S_integral_eq_one {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) :
    (∫ t in (-R)..R, normBump1S δ t) = 1 := by
  unfold normBump1S
  rw [intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_div (f := normBump1) (a := -R) (b := R) hδ.ne'
  rw [hsub]
  have hle : 1 ≤ R / δ := (one_le_div hδ).mpr hδR
  rw [neg_div, normBump1_integral_eq_one hle, smul_eq_mul, mul_one, inv_mul_cancel₀ hδ.ne']

lemma normBump1S_integral_shift_eq_one {δ R c : ℝ} (hδ : 0 < δ) (hlo : -R ≤ c - δ) (hhi : c + δ ≤ R) :
    (∫ t in (-R)..R, normBump1S δ (t - c)) = 1 := by
  rw [intervalIntegral.integral_comp_sub_right (fun s => normBump1S δ s) c]
  have hcont : Continuous (normBump1S δ) :=
    continuous_const.mul (normBump1_contDiff.continuous.comp (continuous_id.div_const δ))
  have hz : ∀ t : ℝ, δ ≤ |t| → normBump1S δ t = 0 := fun t ht => by
    simp only [normBump1S, mul_eq_zero]; right
    exact normBump1_eq_zero (by rw [abs_div, abs_of_pos hδ]; exact (one_le_div hδ).mpr ht)
  have h1 : (∫ t in (-R - c)..(-δ), normBump1S δ t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
      exact hz t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
  have h2 : (∫ t in δ..(R - c), normBump1S δ t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
      exact hz t (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable (-R - c) (-δ)) (hcont.intervalIntegrable (-δ) δ)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable (-R - c) δ) (hcont.intervalIntegrable δ (R - c))
  rw [← hs2, ← hs1, h1, h2, zero_add, add_zero, normBump1S_integral_eq_one hδ le_rfl]

def Phi (δ : ℝ) (x : R3) : ℝ :=
  normBump1S δ (x 0) * normBump1S δ (x 1) * normBump1S δ (x 2)

lemma Phi_contDiff {δ : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (Phi δ) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => normBump1S δ (x i)) := fun i =>
    contDiff_const.mul (normBump1_contDiff.comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff).div_const δ))
  exact ((hc 0).mul (hc 1)).mul (hc 2)

lemma Phi_nonneg {δ : ℝ} (hδ : 0 < δ) (x : R3) : 0 ≤ Phi δ x := by
  have h : ∀ i : Fin 3, 0 ≤ normBump1S δ (x i) := fun i =>
    mul_nonneg (inv_nonneg.mpr hδ.le) (normBump1_nonneg _)
  exact mul_nonneg (mul_nonneg (h 0) (h 1)) (h 2)

lemma Phi_eq_zero_of_norm_ge {δ : ℝ} (hδ : 0 < δ) {x : R3} (hx : δ ≤ ‖x‖) : Phi δ x = 0 := by
  have hlt : ∃ i : Fin 3, δ ≤ |x i| := by
    by_contra! h
    have hle : ‖x‖ < δ := by
      rw [pi_norm_lt_iff hδ]; intro i; simpa [Real.norm_eq_abs] using h i
    linarith
  obtain ⟨i, hi⟩ := hlt
  have h0 : normBump1S δ (x i) = 0 := by
    simp only [normBump1S, mul_eq_zero]; right
    exact normBump1_eq_zero (by rw [abs_div, abs_of_pos hδ]; exact (one_le_div hδ).mpr hi)
  match i with
  | 0 => simp [Phi, h0]
  | 1 => simp [Phi, h0]
  | 2 => simp [Phi, h0]

lemma Phi_neg0 (δ : ℝ) (x : R3) : Phi δ ![-x 0, x 1, x 2] = Phi δ x := by
  simp only [Phi, normBump1S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    neg_div, normBump1_even]

lemma boxInt_Phi_shift {δ R : ℝ} {y0 : R3} (hδ : 0 < δ) (hy : ∀ i : Fin 3, -R ≤ y0 i - δ ∧ y0 i + δ ≤ R) :
    boxInt R (fun x => Phi δ (x - y0)) = 1 := by
  have heq : (fun x : R3 => Phi δ (x - y0)) =
      fun x => (fun t => normBump1S δ (t - y0 0)) (x 0) *
               (fun t => normBump1S δ (t - y0 1)) (x 1) *
               (fun t => normBump1S δ (t - y0 2)) (x 2) := by
    ext x; rfl
  rw [heq]
  exact (boxInt_prod R (fun t => normBump1S δ (t - y0 0))
    (fun t => normBump1S δ (t - y0 1)) (fun t => normBump1S δ (t - y0 2))).trans (by
      rw [normBump1S_integral_shift_eq_one hδ (hy 0).1 (hy 0).2,
          normBump1S_integral_shift_eq_one hδ (hy 1).1 (hy 1).2,
          normBump1S_integral_shift_eq_one hδ (hy 2).1 (hy 2).2]
      norm_num)

/-- Mixed partial symmetry between time `t : ℝ` and space `x : R3` for a `C²` homotopy `H : ℝ × R3 → R3`. -/
lemma homotopy_pd_deriv_comm {H : ℝ × R3 → R3} (hH : ContDiff ℝ 2 H) (i j : Fin 3) (t : ℝ) (x : R3) :
    HasDerivAt (fun s => pd j (fun y => H (s, y) i) x)
      (pd j (fun y => deriv (fun r => H (r, y) i) t) x) t := by
  have hHi : ContDiff ℝ 2 (fun p : ℝ × R3 => H p i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hH
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × R3 => H p i)) (t, x) :=
    (hHi.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have heq_s : (fun s => pd j (fun y => H (s, y) i) x) =
      fun s => fderiv ℝ (fun p : ℝ × R3 => H p i) (s, x) (0, basisVec j) := by
    ext s
    have h1 : HasFDerivAt (fun y : R3 => ((s, y) : ℝ × R3)) (ContinuousLinearMap.inr ℝ ℝ R3) x :=
      (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    have hcomp : HasFDerivAt (fun y : R3 => H (s, y) i)
        ((fderiv ℝ (fun p : ℝ × R3 => H p i) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ R3)) x :=
      (hHi.differentiable (by decide) (s, x)).hasFDerivAt.comp x h1
    rw [pd_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]; rfl
  have heq_y : (fun y => deriv (fun r => H (r, y) i) t) =
      fun y => fderiv ℝ (fun p : ℝ × R3 => H p i) (t, y) (1, 0) := by
    ext y
    have h1 : HasDerivAt (fun r : ℝ => ((r, y) : ℝ × R3)) ((1 : ℝ), (0 : R3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact ((hHi.differentiable (by decide) (t, y)).hasFDerivAt.comp_hasDerivAt t h1).deriv
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ (fun p : ℝ × R3 => H p i) (s, x) (0, basisVec j))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × R3 => H p i)) (t, x) (1, 0) (0, basisVec j)) t := by
    have hline : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × R3)) ((1 : ℝ), (0 : R3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec j)).hasFDerivAt.comp (t, x)
      hd_fderiv.hasFDerivAt).comp_hasDerivAt t hline
    exact hcomp
  have h2 : pd j (fun y => deriv (fun r => H (r, y) i) t) x =
      fderiv ℝ (fderiv ℝ (fun p : ℝ × R3 => H p i)) (t, x) (0, basisVec j) (1, 0) := by
    rw [heq_y]
    have hline : HasFDerivAt (fun y : R3 => ((t, y) : ℝ × R3)) (ContinuousLinearMap.inr ℝ ℝ R3) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp : HasFDerivAt (fun y : R3 => fderiv ℝ (fun p : ℝ × R3 => H p i) (t, y) (1, 0))
        (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : R3))).comp
          (fderiv ℝ (fderiv ℝ (fun p : ℝ × R3 => H p i)) (t, x))).comp (ContinuousLinearMap.inr ℝ ℝ R3)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : R3))).hasFDerivAt.comp (t, x)
        hd_fderiv.hasFDerivAt).comp x hline
    rw [pd_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]; rfl
  rw [heq_s, h2]
  have hsymm := (hHi.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by norm_num) ((1 : ℝ), (0 : R3)) ((0 : ℝ), basisVec j)
  rwa [← hsymm]

/-- Pointwise Heinz time-derivative identity for a `C²` homotopy `H : ℝ × R3 → R3`. -/
lemma heinz_homotopy_deriv_pt {H : ℝ × R3 → R3} (hH : ContDiff ℝ 2 H)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (t : ℝ) (x : R3) :
    HasDerivAt (fun s => φ (H (s, x)) * jacDet (fun y => H (s, y)) x)
      (∑ j : Fin 3, pd j (fun y => φ (H (t, y)) *
        ∑ i : Fin 3, cofMat (jacMat (fun z => H (t, z)) y) i j * deriv (fun r => H (r, y) i) t) x) t := by
  have hHt : ContDiff ℝ 2 (fun y => H (t, y)) := hH.comp (contDiff_const.prodMk contDiff_id)
  have hHi : ∀ i : Fin 3, ContDiff ℝ 2 (fun p : ℝ × R3 => H p i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hH
  have hv_cd : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => deriv (fun r => H (r, y) i) t) := fun i => by
    have heq : (fun y => deriv (fun r => H (r, y) i) t) =
        fun y => fderiv ℝ (fun p : ℝ × R3 => H p i) (t, y) (1, 0) := by
      ext y
      exact (((hHi i).differentiable (by decide) (t, y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : R3))).contDiff.comp
      (((hHi i).fderiv_right (m := 1) (by norm_num)).comp (contDiff_const.prodMk contDiff_id))
  have hd_H : HasDerivAt (fun s => H (s, x)) (fun i => deriv (fun r => H (r, x) i) t) t := by
    rw [hasDerivAt_pi]
    intro i
    exact (((hHi i).differentiable (by decide) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).differentiableAt.hasDerivAt
  have hd_φ : HasDerivAt (fun s => φ (H (s, x)))
      (∑ k : Fin 3, pd k φ (H (t, x)) * deriv (fun r => H (r, x) k) t) t := by
    have hc := (hφ.differentiable (by decide) (H (t, x))).hasFDerivAt.comp_hasDerivAt t hd_H
    refine hc.congr_deriv ?_
    have hvec : (fun i => deriv (fun r => H (r, x) i) t) =
        ∑ k : Fin 3, deriv (fun r => H (r, x) k) t • basisVec k := by
      ext i; simp [basisVec, Pi.single_apply, Finset.sum_ite_eq]
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, pd_eq_fderiv (hφ.differentiable (by decide) (H (t, x))), mul_comm]
  have hd_det : HasDerivAt (fun s => jacDet (fun y => H (s, y)) x)
      (∑ i : Fin 3, ∑ j : Fin 3, cofMat (jacMat (fun z => H (t, z)) x) i j *
        pd j (fun y => deriv (fun r => H (r, y) i) t) x) t :=
    det_fin_three_deriv (A := fun s => jacMat (fun y => H (s, y)) x)
      (dA := fun _ i j => pd j (fun y => deriv (fun r => H (r, y) i) t) x)
      (fun i j => homotopy_pd_deriv_comm hH i j t x)
  have hprod := hd_φ.mul hd_det
  refine hprod.congr_deriv ?_
  have hcof_cd := contDiff_cofMat hHt
  have hφH_d : DifferentiableAt ℝ (fun y => φ (H (t, y))) x :=
    (hφ.differentiable (by decide) (H (t, x))).comp x (hHt.differentiable (by decide) x)
  have hterm_d : ∀ j i : Fin 3,
      DifferentiableAt ℝ (fun y => cofMat (jacMat (fun z => H (t, z)) y) i j * deriv (fun r => H (r, y) i) t) x :=
    fun j i => ((hcof_cd i j).differentiable (by decide) x).fun_mul ((hv_cd i).differentiable (by decide) x)
  have hstep : ∀ j : Fin 3,
      pd j (fun y => φ (H (t, y)) * ∑ i : Fin 3, cofMat (jacMat (fun z => H (t, z)) y) i j * deriv (fun r => H (r, y) i) t) x =
      (∑ k : Fin 3, pd k φ (H (t, x)) * jacMat (fun z => H (t, z)) x k j) *
        (∑ i : Fin 3, cofMat (jacMat (fun z => H (t, z)) x) i j * deriv (fun r => H (r, x) i) t) +
      φ (H (t, x)) * ∑ i : Fin 3,
        (pd j (fun y => cofMat (jacMat (fun z => H (t, z)) y) i j) x * deriv (fun r => H (r, x) i) t +
         cofMat (jacMat (fun z => H (t, z)) x) i j * pd j (fun y => deriv (fun r => H (r, y) i) t) x) := by
    intro j
    have hsum_d : DifferentiableAt ℝ (fun y => ∑ i : Fin 3, cofMat (jacMat (fun z => H (t, z)) y) i j * deriv (fun r => H (r, y) i) t) x := by
      simp only [Fin.sum_univ_three]
      exact ((hterm_d j 0).fun_add (hterm_d j 1)).fun_add (hterm_d j 2)
    rw [pd_mul hφH_d hsum_d, pd_comp (hφ.differentiable (by decide) (H (t, x))) (hHt.differentiable (by decide) x)]
    congr 1
    simp only [Fin.sum_univ_three]
    rw [pd_add ((hterm_d j 0).fun_add (hterm_d j 1)) (hterm_d j 2),
        pd_add (hterm_d j 0) (hterm_d j 1),
        pd_mul ((hcof_cd 0 j).differentiable (by decide) x) ((hv_cd 0).differentiable (by decide) x),
        pd_mul ((hcof_cd 1 j).differentiable (by decide) x) ((hv_cd 1).differentiable (by decide) x),
        pd_mul ((hcof_cd 2 j).differentiable (by decide) x) ((hv_cd 2).differentiable (by decide) x)]
  simp_rw [hstep]
  have hcof_eq : ∀ i k : Fin 3,
      ∑ j : Fin 3, cofMat (jacMat (fun z => H (t, z)) x) i j * jacMat (fun z => H (t, z)) x k j =
        if i = k then jacDet (fun z => H (t, z)) x else 0 := fun i k =>
    cofMat_mul_row (jacMat (fun z => H (t, z)) x) i k
  have hpiola : ∀ i : Fin 3,
      ∑ j : Fin 3, pd j (fun y => cofMat (jacMat (fun z => H (t, z)) y) i j) x = 0 :=
    fun i => piola_identity hHt i x
  calc
    (∑ k : Fin 3, pd k φ (H (t, x)) * deriv (fun r => H (r, x) k) t) * jacDet (fun y => H (t, y)) x +
      φ (H (t, x)) * ∑ i : Fin 3, ∑ j : Fin 3, cofMat (jacMat (fun z => H (t, z)) x) i j *
        pd j (fun y => deriv (fun r => H (r, y) i) t) x
      = (∑ i : Fin 3, ∑ k : Fin 3, pd k φ (H (t, x)) * deriv (fun r => H (r, x) i) t *
          (if i = k then jacDet (fun z => H (t, z)) x else 0)) +
        φ (H (t, x)) * (∑ i : Fin 3, (∑ j : Fin 3, pd j (fun y => cofMat (jacMat (fun z => H (t, z)) y) i j) x) *
          deriv (fun r => H (r, x) i) t +
          ∑ i : Fin 3, ∑ j : Fin 3, cofMat (jacMat (fun z => H (t, z)) x) i j *
            pd j (fun y => deriv (fun r => H (r, y) i) t) x) := by
        simp_rw [hpiola, zero_mul, Finset.sum_const_zero, zero_add]
        simp [Fin.sum_univ_three]; ring
    _ = (∑ i : Fin 3, ∑ k : Fin 3, pd k φ (H (t, x)) * deriv (fun r => H (r, x) i) t *
          ∑ j : Fin 3, cofMat (jacMat (fun z => H (t, z)) x) i j * jacMat (fun z => H (t, z)) x k j) +
        φ (H (t, x)) * (∑ i : Fin 3, (∑ j : Fin 3, pd j (fun y => cofMat (jacMat (fun z => H (t, z)) y) i j) x) *
          deriv (fun r => H (r, x) i) t +
          ∑ i : Fin 3, ∑ j : Fin 3, cofMat (jacMat (fun z => H (t, z)) x) i j *
            pd j (fun y => deriv (fun r => H (r, y) i) t) x) := by
        simp_rw [hcof_eq]
    _ = _ := by simp [Fin.sum_univ_three]; ring

def smoothDeg (U : Set R3) (G : R3 → R3) (y0 : R3) (δ : ℝ) : ℝ :=
  boxInt 1 (fun x => if x ∈ U then Phi δ (G x - y0) * jacDet G x else 0)

/-- Smooth Heinz homotopy invariance on an open `U ⊆ {x | ‖x‖ < 1}`. -/
lemma heinz_smooth_homotopy {U : Set R3} (hUo : IsOpen U) (hUsub : ∀ x ∈ U, ‖x‖ < 1)
    {H : ℝ × R3 → R3} (hH : ContDiff ℝ 2 H) {y0 : R3} {δ : ℝ} (hδ : 0 < δ)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, δ < ‖H (t, x) - y0‖) :
    smoothDeg U (fun x => H (0, x)) y0 δ = smoothDeg U (fun x => H (1, x)) y0 δ := by
  let H' : ℝ × R3 → R3 := fun p => H (Real.smoothTransition p.1, p.2)
  have hH' : ContDiff ℝ 2 H' :=
    hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hbd' : ∀ t : ℝ, ∀ x ∈ frontier U, δ < ‖H' (t, x) - y0‖ := fun t x hx =>
    hbd (Real.smoothTransition t) ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩ x hx
  let rawF : ℝ → R3 → ℝ := fun t x => Phi δ (H' (t, x) - y0) * jacDet (fun y => H' (t, y)) x
  let rawV : Fin 3 → ℝ → R3 → ℝ := fun j t x =>
    Phi δ (H' (t, x) - y0) * ∑ i : Fin 3, cofMat (jacMat (fun z => H' (t, z)) x) i j *
      deriv (fun r => H' (r, x) i) t
  let F : ℝ → R3 → ℝ := fun t x => if x ∈ U then rawF t x else 0
  let V : Fin 3 → ℝ → R3 → ℝ := fun j t x => if x ∈ U then rawV j t x else 0
  let dF : ℝ → R3 → ℝ := fun t x => ∑ j : Fin 3, pd j (V j t) x
  have hH'i : ∀ i : Fin 3, ContDiff ℝ 2 (fun p : ℝ × R3 => H' p i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hH'
  have hpd_joint : ∀ i l : Fin 3, Continuous (fun p : ℝ × R3 => pd l (fun y => H' (p.1, y) i) p.2) := fun i l => by
    have heq : (fun p : ℝ × R3 => pd l (fun y => H' (p.1, y) i) p.2) =
        fun p => fderiv ℝ (fun q : ℝ × R3 => H' q i) p (0, basisVec l) := by
      ext ⟨t, x⟩
      have h1 : HasFDerivAt (fun y : R3 => ((t, y) : ℝ × R3)) (ContinuousLinearMap.inr ℝ ℝ R3) x :=
        (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
      have hc : HasFDerivAt (fun y : R3 => H' (t, y) i)
          ((fderiv ℝ (fun q : ℝ × R3 => H' q i) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ R3)) x :=
        ((hH'i i).differentiable (by decide) (t, x)).hasFDerivAt.comp x h1
      rw [pd_eq_fderiv hc.differentiableAt, hc.fderiv]; rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec l)).continuous.comp
      ((hH'i i).continuous_fderiv (by decide))
  have hdt_joint : ∀ i : Fin 3, Continuous (fun p : ℝ × R3 => deriv (fun r => H' (r, p.2) i) p.1) := fun i => by
    have heq : (fun p : ℝ × R3 => deriv (fun r => H' (r, p.2) i) p.1) =
        fun p => fderiv ℝ (fun q : ℝ × R3 => H' q i) p (1, 0) := by
      ext ⟨t, x⟩
      exact (((hH'i i).differentiable (by decide) (t, x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : R3))).continuous.comp
      ((hH'i i).continuous_fderiv (by decide))
  have hrawF_cont : Continuous (fun p : ℝ × R3 => rawF p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × R3 => Phi δ (H' p - y0)) :=
      Phi_contDiff.continuous.comp (hH'.continuous.sub continuous_const)
    have h2 : Continuous (fun p : ℝ × R3 => jacDet (fun y => H' (p.1, y)) p.2) := by
      have heq : (fun p : ℝ × R3 => jacDet (fun y => H' (p.1, y)) p.2) = fun p =>
          pd 0 (fun y => H' (p.1, y) 0) p.2 * (pd 1 (fun y => H' (p.1, y) 1) p.2 * pd 2 (fun y => H' (p.1, y) 2) p.2 -
            pd 2 (fun y => H' (p.1, y) 1) p.2 * pd 1 (fun y => H' (p.1, y) 2) p.2) -
          pd 1 (fun y => H' (p.1, y) 0) p.2 * (pd 0 (fun y => H' (p.1, y) 1) p.2 * pd 2 (fun y => H' (p.1, y) 2) p.2 -
            pd 2 (fun y => H' (p.1, y) 1) p.2 * pd 0 (fun y => H' (p.1, y) 2) p.2) +
          pd 2 (fun y => H' (p.1, y) 0) p.2 * (pd 0 (fun y => H' (p.1, y) 1) p.2 * pd 1 (fun y => H' (p.1, y) 2) p.2 -
            pd 1 (fun y => H' (p.1, y) 1) p.2 * pd 0 (fun y => H' (p.1, y) 2) p.2) := by
        ext p; simp [jacDet, jacMat, Matrix.det_fin_three]; ring
      rw [heq]
      exact (((hpd_joint 0 0).mul (((hpd_joint 1 1).mul (hpd_joint 2 2)).sub ((hpd_joint 1 2).mul (hpd_joint 2 1)))).sub
        ((hpd_joint 0 1).mul (((hpd_joint 1 0).mul (hpd_joint 2 2)).sub ((hpd_joint 1 2).mul (hpd_joint 2 0))))).add
        ((hpd_joint 0 2).mul (((hpd_joint 1 0).mul (hpd_joint 2 1)).sub ((hpd_joint 1 1).mul (hpd_joint 2 0))))
    exact h1.mul h2
  have hrawV_cd : ∀ j t, ContDiff ℝ 1 (rawV j t) := fun j t => by
    have hHt : ContDiff ℝ 2 (fun y => H' (t, y)) := hH'.comp (contDiff_const.prodMk contDiff_id)
    have h1 : ContDiff ℝ 1 (fun y => Phi δ (H' (t, y) - y0)) :=
      (Phi_contDiff.of_le (by decide)).comp ((hHt.of_le (by decide)).sub contDiff_const)
    have h2 : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => deriv (fun r => H' (r, y) i) t) := fun i => by
      have heq : (fun y => deriv (fun r => H' (r, y) i) t) =
          fun y => fderiv ℝ (fun q : ℝ × R3 => H' q i) (t, y) (1, 0) := by
        ext y
        exact (((hH'i i).differentiable (by decide) (t, y)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : R3))).contDiff.comp
        (((hH'i i).fderiv_right (m := 1) (by norm_num)).comp (contDiff_const.prodMk contDiff_id))
    exact h1.mul (ContDiff.sum fun i _ => (contDiff_cofMat hHt i j).mul (h2 i))
  -- Joint continuity of `pd j (rawV j t) x` via `hH'` being `C²`
  have hraw_dF_cont : Continuous (fun p : ℝ × R3 => ∑ j : Fin 3, pd j (rawV j p.1) p.2) := by
    have hpd_dt : ∀ i l : Fin 3, Continuous (fun p : ℝ × R3 => pd l (fun y => deriv (fun r => H' (r, y) i) p.1) p.2) := fun i l => by
      have heq : (fun p : ℝ × R3 => pd l (fun y => deriv (fun r => H' (r, y) i) p.1) p.2) =
          fun p => fderiv ℝ (fderiv ℝ (fun q : ℝ × R3 => H' q i)) p (0, basisVec l) (1, 0) := by
        ext ⟨t, x⟩
        have heq_y : (fun y => deriv (fun r => H' (r, y) i) t) =
            fun y => fderiv ℝ (fun q : ℝ × R3 => H' q i) (t, y) (1, 0) := by
          ext y
          exact (((hH'i i).differentiable (by decide) (t, y)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
        rw [heq_y]
        have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun q : ℝ × R3 => H' q i)) (t, x) :=
          ((hH'i i).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
        have hline : HasFDerivAt (fun y : R3 => ((t, y) : ℝ × R3)) (ContinuousLinearMap.inr ℝ ℝ R3) x :=
          (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
        have hc : HasFDerivAt (fun y : R3 => fderiv ℝ (fun q : ℝ × R3 => H' q i) (t, y) (1, 0))
            (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : R3))).comp
              (fderiv ℝ (fderiv ℝ (fun q : ℝ × R3 => H' q i)) (t, x))).comp (ContinuousLinearMap.inr ℝ ℝ R3)) x :=
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : R3))).hasFDerivAt.comp (t, x) hd2.hasFDerivAt).comp x hline
        rw [pd_eq_fderiv hc.differentiableAt, hc.fderiv]; rfl
      rw [heq]
      have hcd2 : Continuous (fderiv ℝ (fderiv ℝ (fun q : ℝ × R3 => H' q i))) :=
        ((hH'i i).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide)
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : R3))).continuous.comp
        ((ContinuousLinearMap.apply ℝ ((ℝ × R3) →L[ℝ] ℝ) ((0 : ℝ), basisVec l)).continuous.comp hcd2)
    have heq_raw : (fun p : ℝ × R3 => ∑ j : Fin 3, pd j (rawV j p.1) p.2) =
        fun p => (∑ k : Fin 3, pd k (fun z => Phi δ (z - y0)) (H' p) * deriv (fun r => H' (r, p.2) k) p.1) *
            jacDet (fun y => H' (p.1, y)) p.2 +
          Phi δ (H' p - y0) * ∑ i : Fin 3, ∑ j : Fin 3, cofMat (jacMat (fun z => H' (p.1, z)) p.2) i j *
            pd j (fun y => deriv (fun r => H' (r, y) i) p.1) p.2 := by
      ext ⟨t, x⟩
      have hφ1 : ContDiff ℝ 1 (fun z => Phi δ (z - y0)) :=
        (Phi_contDiff.comp (contDiff_id.sub contDiff_const)).of_le (by decide)
      have h1 := heinz_homotopy_deriv_pt hH' hφ1 t x
      have hHi : ∀ i : Fin 3, ContDiff ℝ 2 (fun p : ℝ × R3 => H' p i) := hH'i
      have hd_H : HasDerivAt (fun s => H' (s, x)) (fun i => deriv (fun r => H' (r, x) i) t) t := by
        rw [hasDerivAt_pi]; intro i
        exact (((hHi i).differentiable (by decide) (t, x)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).differentiableAt.hasDerivAt
      have hd_φ : HasDerivAt (fun s => Phi δ (H' (s, x) - y0))
          (∑ k : Fin 3, pd k (fun z => Phi δ (z - y0)) (H' (t, x)) * deriv (fun r => H' (r, x) k) t) t := by
        have hc := (hφ1.differentiable (by decide) (H' (t, x))).hasFDerivAt.comp_hasDerivAt t hd_H
        refine hc.congr_deriv ?_
        have hvec : (fun i => deriv (fun r => H' (r, x) i) t) =
            ∑ k : Fin 3, deriv (fun r => H' (r, x) k) t • basisVec k := by
          ext i; simp [basisVec, Pi.single_apply, Finset.sum_ite_eq]
        rw [hvec, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, pd_eq_fderiv (hφ1.differentiable (by decide) (H' (t, x))), mul_comm]
      have hd_det : HasDerivAt (fun s => jacDet (fun y => H' (s, y)) x)
          (∑ i : Fin 3, ∑ j : Fin 3, cofMat (jacMat (fun z => H' (t, z)) x) i j *
            pd j (fun y => deriv (fun r => H' (r, y) i) t) x) t :=
        det_fin_three_deriv (A := fun s => jacMat (fun y => H' (s, y)) x)
          (dA := fun _ i j => pd j (fun y => deriv (fun r => H' (r, y) i) t) x)
          (fun i j => homotopy_pd_deriv_comm hH' i j t x)
      exact h1.unique (hd_φ.mul hd_det)
    rw [heq_raw]
    have hpdφ : ∀ k : Fin 3, Continuous (fun p : ℝ × R3 => pd k (fun z => Phi δ (z - y0)) (H' p)) := fun k => by
      have hφ1 : ContDiff ℝ 1 (fun z => Phi δ (z - y0)) :=
        (Phi_contDiff.comp (contDiff_id.sub contDiff_const)).of_le (by decide)
      have heq : pd k (fun z => Phi δ (z - y0)) = fun z => fderiv ℝ (fun w => Phi δ (w - y0)) z (basisVec k) :=
        funext fun z => pd_eq_fderiv (hφ1.differentiable (by decide) z)
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec k)).continuous.comp (hφ1.continuous_fderiv (by decide))).comp hH'.continuous
    have hcof_joint : ∀ i j : Fin 3, Continuous (fun p : ℝ × R3 => cofMat (jacMat (fun z => H' (p.1, z)) p.2) i j) := fun i j => by
      match i, j with
      | 0, 0 => exact ((hpd_joint 1 1).mul (hpd_joint 2 2)).sub ((hpd_joint 1 2).mul (hpd_joint 2 1))
      | 0, 1 => exact (((hpd_joint 1 0).mul (hpd_joint 2 2)).sub ((hpd_joint 1 2).mul (hpd_joint 2 0))).neg
      | 0, 2 => exact ((hpd_joint 1 0).mul (hpd_joint 2 1)).sub ((hpd_joint 1 1).mul (hpd_joint 2 0))
      | 1, 0 => exact (((hpd_joint 0 1).mul (hpd_joint 2 2)).sub ((hpd_joint 0 2).mul (hpd_joint 2 1))).neg
      | 1, 1 => exact ((hpd_joint 0 0).mul (hpd_joint 2 2)).sub ((hpd_joint 0 2).mul (hpd_joint 2 0))
      | 1, 2 => exact (((hpd_joint 0 0).mul (hpd_joint 2 1)).sub ((hpd_joint 0 1).mul (hpd_joint 2 0))).neg
      | 2, 0 => exact ((hpd_joint 0 1).mul (hpd_joint 1 2)).sub ((hpd_joint 0 2).mul (hpd_joint 1 1))
      | 2, 1 => exact (((hpd_joint 0 0).mul (hpd_joint 1 2)).sub ((hpd_joint 0 2).mul (hpd_joint 1 0))).neg
      | 2, 2 => exact ((hpd_joint 0 0).mul (hpd_joint 1 1)).sub ((hpd_joint 0 1).mul (hpd_joint 1 0))
    have hdet_joint : Continuous (fun p : ℝ × R3 => jacDet (fun y => H' (p.1, y)) p.2) := by
      have heq : (fun p : ℝ × R3 => jacDet (fun y => H' (p.1, y)) p.2) = fun p =>
          pd 0 (fun y => H' (p.1, y) 0) p.2 * (pd 1 (fun y => H' (p.1, y) 1) p.2 * pd 2 (fun y => H' (p.1, y) 2) p.2 -
            pd 2 (fun y => H' (p.1, y) 1) p.2 * pd 1 (fun y => H' (p.1, y) 2) p.2) -
          pd 1 (fun y => H' (p.1, y) 0) p.2 * (pd 0 (fun y => H' (p.1, y) 1) p.2 * pd 2 (fun y => H' (p.1, y) 2) p.2 -
            pd 2 (fun y => H' (p.1, y) 1) p.2 * pd 0 (fun y => H' (p.1, y) 2) p.2) +
          pd 2 (fun y => H' (p.1, y) 0) p.2 * (pd 0 (fun y => H' (p.1, y) 1) p.2 * pd 1 (fun y => H' (p.1, y) 2) p.2 -
            pd 1 (fun y => H' (p.1, y) 1) p.2 * pd 0 (fun y => H' (p.1, y) 2) p.2) := by
        ext p; simp [jacDet, jacMat, Matrix.det_fin_three]; ring
      rw [heq]
      exact (((hpd_joint 0 0).mul (((hpd_joint 1 1).mul (hpd_joint 2 2)).sub ((hpd_joint 1 2).mul (hpd_joint 2 1)))).sub
        ((hpd_joint 0 1).mul (((hpd_joint 1 0).mul (hpd_joint 2 2)).sub ((hpd_joint 1 2).mul (hpd_joint 2 0))))).add
        ((hpd_joint 0 2).mul (((hpd_joint 1 0).mul (hpd_joint 2 1)).sub ((hpd_joint 1 1).mul (hpd_joint 2 0))))
    exact ((continuous_finsetSum _ fun k _ => (hpdφ k).mul (hdt_joint k)).mul hdet_joint).add
      ((Phi_contDiff.continuous.comp (hH'.continuous.sub continuous_const)).mul
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hcof_joint i j).mul (hpd_dt i j)))
  -- Local behavior of `F`, `V`, `dF` around every `(t, x) : ℝ × R3`
  have hloc_zero : ∀ t x, x ∉ U → ∃ W ∈ 𝓝 (t, x), ∀ q ∈ W,
      F q.1 q.2 = 0 ∧ (∀ j, V j q.1 q.2 = 0) := by
    intro t x hxU
    by_cases hcl : x ∈ closure U
    · have hfr : x ∈ frontier U := ⟨hcl, by rwa [hUo.interior_eq]⟩
      have hgt : δ < ‖H' (t, x) - y0‖ := hbd' t x hfr
      have hop : IsOpen {q : ℝ × R3 | δ < ‖H' q - y0‖} :=
        isOpen_lt continuous_const (hH'.continuous.sub continuous_const).norm
      refine ⟨_, hop.mem_nhds hgt, fun q hq => ?_⟩
      have hφ0 : Phi δ (H' q - y0) = 0 := Phi_eq_zero_of_norm_ge hδ hq.le
      refine ⟨by dsimp [F, rawF]; split_ifs <;> simp [hφ0], fun j => by dsimp [V, rawV]; split_ifs <;> simp [hφ0]⟩
    · refine ⟨Set.univ ×ˢ (closure U)ᶜ, (isOpen_univ.prod isClosed_closure.isOpen_compl).mem_nhds ⟨trivial, hcl⟩,
        fun q hq => ?_⟩
      have hqU : q.2 ∉ U := fun h => hq.2 (subset_closure h)
      exact ⟨by simp [F, hqU], fun j => by simp [V, hqU]⟩
  have hV_cd : ∀ j t, ContDiff ℝ 1 (V j t) := fun j t => by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hxU : x ∈ U
    · exact ((hrawV_cd j t).contDiffAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUo.mem_nhds hxU) fun y hy => by simp [V, hy])
    · obtain ⟨W, hW, hWz⟩ := hloc_zero t x hxU
      have hWx : {y : R3 | (t, y) ∈ W} ∈ 𝓝 x :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hW
      exact contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hWx fun y hy => (hWz (t, y) hy).2 j)
  have hF_cont : Continuous (fun p : ℝ × R3 => F p.1 p.2) := by
    rw [continuous_iff_continuousAt]; intro ⟨t, x⟩
    by_cases hxU : x ∈ U
    · exact hrawF_cont.continuousAt.congr
        (Filter.eventually_of_mem ((isOpen_univ.prod hUo).mem_nhds ⟨trivial, hxU⟩) fun q hq => by simp [F, hq.2])
    · obtain ⟨W, hW, hWz⟩ := hloc_zero t x hxU
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ × R3 => (0 : ℝ)) (t, x)).congr
        (Filter.eventually_of_mem hW fun q hq => (hWz q hq).1.symm)
  have hdF_eq_U : ∀ t x, x ∈ U → dF t x = ∑ j : Fin 3, pd j (rawV j t) x := fun t x hxU => by
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : V j t =ᶠ[𝓝 x] rawV j t :=
      Filter.eventually_of_mem (hUo.mem_nhds hxU) fun y hy => by simp [V, hy]
    rw [pd_eq_fderiv ((hV_cd j t).differentiable (by decide) x),
        pd_eq_fderiv ((hrawV_cd j t).differentiable (by decide) x), heq.fderiv_eq]
  have hdF_cont : Continuous (fun p : ℝ × R3 => dF p.1 p.2) := by
    rw [continuous_iff_continuousAt]; intro ⟨t, x⟩
    by_cases hxU : x ∈ U
    · exact hraw_dF_cont.continuousAt.congr
        (Filter.eventually_of_mem ((isOpen_univ.prod hUo).mem_nhds ⟨trivial, hxU⟩) fun q hq => (hdF_eq_U q.1 q.2 hq.2).symm)
    · obtain ⟨W, hW, hWz⟩ := hloc_zero t x hxU
      obtain ⟨W1, W2, hW1o, hW2o, ht1, hx2, hWsub⟩ := isOpen_prod_iff.mp (isOpen_interior) t x (mem_interior_iff_mem_nhds.mpr hW)
      refine (continuousAt_const : ContinuousAt (fun _ : ℝ × R3 => (0 : ℝ)) (t, x)).congr
        (Filter.eventually_of_mem ((hW1o.prod hW2o).mem_nhds ⟨ht1, hx2⟩) fun q hq => ?_)
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have heq0 : V j q.1 =ᶠ[𝓝 q.2] fun _ => 0 :=
        Filter.eventually_of_mem (hW2o.mem_nhds hq.2) fun y hy => (hWz (q.1, y) (interior_subset (hWsub ⟨hq.1, hy⟩))).2 j
      rw [pd_eq_fderiv ((hV_cd j q.1).differentiable (by decide) q.2), heq0.fderiv_eq]; simp
  have hderiv : ∀ t x, HasDerivAt (fun s => F s x) (dF t x) t := fun t x => by
    by_cases hxU : x ∈ U
    · rw [hdF_eq_U t x hxU]
      have hφ1 : ContDiff ℝ 1 (fun z => Phi δ (z - y0)) :=
        (Phi_contDiff.comp (contDiff_id.sub contDiff_const)).of_le (by decide)
      have hpt := heinz_homotopy_deriv_pt hH' hφ1 t x
      refine hpt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [F, rawF, hxU])
    · obtain ⟨W, hW, hWz⟩ := hloc_zero t x hxU
      obtain ⟨W1, W2, hW1o, hW2o, ht1, hx2, hWsub⟩ := isOpen_prod_iff.mp isOpen_interior t x (mem_interior_iff_mem_nhds.mpr hW)
      have hd0 : dF t x = 0 := Finset.sum_eq_zero fun j _ => by
        have heq0 : V j t =ᶠ[𝓝 x] fun _ => 0 :=
          Filter.eventually_of_mem (hW2o.mem_nhds hx2) fun y hy => (hWz (t, y) (interior_subset (hWsub ⟨ht1, hy⟩))).2 j
        rw [pd_eq_fderiv ((hV_cd j t).differentiable (by decide) x), heq0.fderiv_eq]; simp
      rw [hd0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW1o.mem_nhds ht1) fun s hs => (hWz (s, x) (interior_subset (hWsub ⟨hs, hx2⟩))).1)
  have hI_deriv : ∀ t : ℝ, HasDerivAt (fun s => boxInt 1 (F s)) 0 t := fun t => by
    have hd := hasDerivAt_boxInt (R := 1) (t0 := t) zero_le_one hF_cont hdF_cont hderiv
    refine hd.congr_deriv ?_
    have hpd_c : ∀ j : Fin 3, ContinuousOn (pd j (V j t)) (boxSet 1) := fun j => by
      have heq : pd j (V j t) = fun x => fderiv ℝ (V j t) x (basisVec j) :=
        funext fun x => pd_eq_fderiv ((hV_cd j t).differentiable (by decide) x)
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).continuous.comp ((hV_cd j t).continuous_fderiv (by decide))).continuousOn
    rw [boxInt_finset_sum zero_le_one (fun j _ => hpd_c j)]
    refine Finset.sum_eq_zero fun j _ => boxInt_pd_eq_zero zero_le_one j (hV_cd j t) fun x hx hxj => ?_
    have hxU : x ∉ U := fun h => by
      have h1 := hUsub x h
      have hle : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
      linarith
    simp [V, hxU]
  have hmvt := exists_hasDerivAt_eq_slope (fun s => boxInt 1 (F s)) (fun _ => 0) (by norm_num : (0 : ℝ) < 1)
    (fun s _ => (hI_deriv s).continuousAt.continuousWithinAt) (fun s _ => hI_deriv s)
  obtain ⟨c, _, hslope⟩ := hmvt
  have heq01 : boxInt 1 (F 0) = boxInt 1 (F 1) := by linarith
  have hF0 : F 0 = fun x => if x ∈ U then Phi δ (H (0, x) - y0) * jacDet (fun y => H (0, y)) x else 0 := by
    ext x; simp [F, rawF, H', Real.smoothTransition.zero_of_nonpos le_rfl]
  have hF1 : F 1 = fun x => if x ∈ U then Phi δ (H (1, x) - y0) * jacDet (fun y => H (1, y)) x else 0 := by
    ext x; simp [F, rawF, H', Real.smoothTransition.one_of_one_le le_rfl]
  unfold smoothDeg
  rw [← hF0, ← hF1, heq01]

/-- Smooth Heinz scale invariance: `smoothDeg U G y0 δ₁ = smoothDeg U G y0 δ₂` for `0 < δ₁ ≤ δ₂`. -/
lemma heinz_smooth_scale {U : Set R3} (hUo : IsOpen U) (hUsub : ∀ x ∈ U, ‖x‖ < 1)
    {G : R3 → R3} (hG : ContDiff ℝ 2 G) {y0 : R3} {δ1 δ2 : ℝ}
    (hδ1 : 0 < δ1) (h12 : δ1 ≤ δ2)
    (hbd : ∀ x ∈ frontier U, δ2 < ‖G x - y0‖) :
    smoothDeg U G y0 δ1 = smoothDeg U G y0 δ2 := by
  let δ : ℝ → ℝ := fun s => δ1 + (δ2 - δ1) * Real.smoothTransition s
  have hδ_pos : ∀ s, 0 < δ s := fun s => by
    dsimp [δ]; nlinarith [Real.smoothTransition.nonneg s]
  have hδ_le : ∀ s, δ s ≤ δ2 := fun s => by
    dsimp [δ]; nlinarith [Real.smoothTransition.le_one s]
  have hδ_cd : ContDiff ℝ (⊤ : ℕ∞) δ :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hPhi_scale_deriv : ∀ (d : ℝ) (z : R3), 0 < d →
      HasDerivAt (fun r => Phi r z) (-d⁻¹ * ∑ k : Fin 3, pd k (fun w => w k * Phi d w) z) d := by
    intro d z hd
    have hd1 : ∀ k : Fin 3, HasDerivAt (fun r => normBump1S r (z k))
        (-d⁻¹ * deriv (fun u => u * normBump1S d u) (z k)) d := fun k => by
      have hinv : HasDerivAt (fun r : ℝ => r⁻¹) (-(d ^ 2)⁻¹) d := hasDerivAt_inv hd.ne'
      have hdiv : HasDerivAt (fun r : ℝ => z k / r) (-(z k) / d ^ 2) d := by
        have h := (hasDerivAt_inv hd.ne').const_mul (z k)
        refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by rw [div_eq_mul_inv])).congr_deriv ?_
        field_simp [hd.ne']
      have hcomp := ((normBump1_contDiff.differentiable (by decide) (z k / d)).hasDerivAt.comp d hdiv)
      have hprod : HasDerivAt (fun r => normBump1S r (z k))
          (-(d ^ 2)⁻¹ * normBump1 (z k / d) + d⁻¹ * (deriv normBump1 (z k / d) * (-(z k) / d ^ 2))) d :=
        hinv.mul hcomp
      have hdu : HasDerivAt (fun u : ℝ => u * normBump1S d u)
          (1 * normBump1S d (z k) + z k * (d⁻¹ * (deriv normBump1 (z k / d) * d⁻¹))) (z k) := by
        have h1 : HasDerivAt (fun u : ℝ => normBump1S d u) (d⁻¹ * (deriv normBump1 (z k / d) * d⁻¹)) (z k) := by
          have hdiv' : HasDerivAt (fun u : ℝ => u / d) d⁻¹ (z k) := by
            have h := (hasDerivAt_id (z k)).mul_const d⁻¹
            refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [div_eq_mul_inv])).congr_deriv ?_
            simp
          exact ((normBump1_contDiff.differentiable (by decide) (z k / d)).hasDerivAt.comp (z k) hdiv').const_mul d⁻¹
        exact (hasDerivAt_id (z k)).mul h1
      refine hprod.congr_deriv ?_
      rw [hdu.deriv]
      simp only [normBump1S]
      field_simp [hd.ne']
      ring
    have hpd_k : ∀ k : Fin 3, pd k (fun w => w k * Phi d w) z =
        match k with
        | 0 => deriv (fun u => u * normBump1S d u) (z 0) * normBump1S d (z 1) * normBump1S d (z 2)
        | 1 => normBump1S d (z 0) * deriv (fun u => u * normBump1S d u) (z 1) * normBump1S d (z 2)
        | 2 => normBump1S d (z 0) * normBump1S d (z 1) * deriv (fun u => u * normBump1S d u) (z 2) := by
      intro k
      have hdu : ∀ i : Fin 3, HasDerivAt (fun u : ℝ => u * normBump1S d u) (deriv (fun u => u * normBump1S d u) (z i)) (z i) :=
        fun i => ((contDiff_id.mul (contDiff_const.mul (normBump1_contDiff.comp (contDiff_id.div_const d)))).differentiable (by decide) (z i)).hasDerivAt
      match k with
      | 0 =>
        have heq : (fun t : ℝ => Function.update z 0 t 0 * Phi d (Function.update z 0 t)) =
            fun t => (t * normBump1S d t) * normBump1S d (z 1) * normBump1S d (z 2) := by
          ext t; simp [Phi]; ring
        unfold pd; rw [heq]
        exact (((hdu 0).mul_const (normBump1S d (z 1))).mul_const (normBump1S d (z 2))).deriv
      | 1 =>
        have heq : (fun t : ℝ => Function.update z 1 t 1 * Phi d (Function.update z 1 t)) =
            fun t => normBump1S d (z 0) * (t * normBump1S d t) * normBump1S d (z 2) := by
          ext t; simp [Phi]; ring
        unfold pd; rw [heq]
        exact (((hdu 1).const_mul (normBump1S d (z 0))).mul_const (normBump1S d (z 2))).deriv
      | 2 =>
        have heq : (fun t : ℝ => Function.update z 2 t 2 * Phi d (Function.update z 2 t)) =
            fun t => normBump1S d (z 0) * normBump1S d (z 1) * (t * normBump1S d t) := by
          ext t; simp [Phi]; ring
        unfold pd; rw [heq]
        exact ((hdu 2).const_mul (normBump1S d (z 0) * normBump1S d (z 1))).deriv
    have hp := ((hd1 0).mul (hd1 1)).mul (hd1 2)
    refine hp.congr_deriv ?_
    simp only [Fin.sum_univ_three, hpd_k, Pi.mul_apply]
    ring
  let W : ℝ → R3 → R3 := fun s z i => -(deriv δ s / δ s) * (z i * Phi (δ s) z)
  let rawV : Fin 3 → ℝ → R3 → ℝ := fun j s x =>
    ∑ i : Fin 3, cofMat (jacMat G x) i j * W s (G x - y0) i
  let F : ℝ → R3 → ℝ := fun s x => if x ∈ U then Phi (δ s) (G x - y0) * jacDet G x else 0
  let V : Fin 3 → ℝ → R3 → ℝ := fun j s x => if x ∈ U then rawV j s x else 0
  let dF : ℝ → R3 → ℝ := fun s x => ∑ j : Fin 3, pd j (V j s) x
  have hW_cd : ∀ s, ContDiff ℝ 1 (W s) := fun s =>
    contDiff_pi.mpr fun i =>
      contDiff_const.mul (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.of_le le_top).mul
        (Phi_contDiff.of_le (by decide)))
  have hrawV_cd : ∀ j s, ContDiff ℝ 1 (rawV j s) := fun j s =>
    ContDiff.sum fun i _ => (contDiff_cofMat hG i j).mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.of_le le_top).comp
        ((hW_cd s).comp ((hG.of_le (by decide)).sub contDiff_const)))
  have hPhi_joint : Continuous (fun p : ℝ × R3 => Phi (δ p.1) (G p.2 - y0)) := by
    have hc : ∀ i : Fin 3, Continuous (fun p : ℝ × R3 => normBump1S (δ p.1) (G p.2 i - y0 i)) := fun i =>
      ((hδ_cd.continuous.comp continuous_fst).inv₀ (fun p => (hδ_pos p.1).ne')).mul
        (normBump1_contDiff.continuous.comp
          ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).continuous.comp (hG.continuous.comp continuous_snd)).sub continuous_const).div
            (hδ_cd.continuous.comp continuous_fst) (fun p => (hδ_pos p.1).ne')))
    exact ((hc 0).mul (hc 1)).mul (hc 2)
  have hloc_zero : ∀ s x, x ∉ U → ∃ O ∈ 𝓝 (s, x), ∀ q ∈ O,
      F q.1 q.2 = 0 ∧ (∀ j, V j q.1 q.2 = 0) := by
    intro s x hxU
    by_cases hcl : x ∈ closure U
    · have hfr : x ∈ frontier U := ⟨hcl, by rwa [hUo.interior_eq]⟩
      have hgt : δ2 < ‖G x - y0‖ := hbd x hfr
      have hop : IsOpen {q : ℝ × R3 | δ2 < ‖G q.2 - y0‖} :=
        isOpen_lt continuous_const ((hG.continuous.comp continuous_snd).sub continuous_const).norm
      refine ⟨_, hop.mem_nhds hgt, fun q hq => ?_⟩
      have hφ0 : Phi (δ q.1) (G q.2 - y0) = 0 :=
        Phi_eq_zero_of_norm_ge (hδ_pos q.1) (le_trans (hδ_le q.1) hq.le)
      refine ⟨by dsimp [F]; split_ifs <;> simp [hφ0],
        fun j => by dsimp [V, rawV, W]; split_ifs <;> simp [hφ0]⟩
    · refine ⟨Set.univ ×ˢ (closure U)ᶜ, (isOpen_univ.prod isClosed_closure.isOpen_compl).mem_nhds ⟨trivial, hcl⟩,
        fun q hq => ?_⟩
      have hqU : q.2 ∉ U := fun h => hq.2 (subset_closure h)
      exact ⟨by simp [F, hqU], fun j => by simp [V, hqU]⟩
  have hV_cd : ∀ j s, ContDiff ℝ 1 (V j s) := fun j s => by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hxU : x ∈ U
    · exact ((hrawV_cd j s).contDiffAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUo.mem_nhds hxU) fun y hy => by simp [V, hy])
    · obtain ⟨O, hO, hOz⟩ := hloc_zero s x hxU
      have hOx : {y : R3 | (s, y) ∈ O} ∈ 𝓝 x :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hO
      exact contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hOx fun y hy => (hOz (s, y) hy).2 j)
  have hF_cont : Continuous (fun p : ℝ × R3 => F p.1 p.2) := by
    rw [continuous_iff_continuousAt]; intro ⟨s, x⟩
    by_cases hxU : x ∈ U
    · exact (hPhi_joint.mul ((contDiff_jacDet hG).continuous.comp continuous_snd)).continuousAt.congr
        (Filter.eventually_of_mem ((isOpen_univ.prod hUo).mem_nhds ⟨trivial, hxU⟩) fun q hq => by simp [F, hq.2])
    · obtain ⟨O, hO, hOz⟩ := hloc_zero s x hxU
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ × R3 => (0 : ℝ)) (s, x)).congr
        (Filter.eventually_of_mem hO fun q hq => (hOz q hq).1.symm)
  have hdiv_eq : ∀ s x,
      (∑ j : Fin 3, pd j (rawV j s) x) =
      (-(deriv δ s / δ s) * ∑ k : Fin 3, pd k (fun w => w k * Phi (δ s) w) (G x - y0)) * jacDet G x := by
    intro s x
    have hGs : ContDiff ℝ 2 (fun y => G y - y0) := hG.sub contDiff_const
    have hjac_eq : jacMat (fun y => G y - y0) = jacMat G := by
      ext y i j
      change pd j (fun z => G z i - y0 i) y = pd j (fun z => G z i) y
      exact pd_sub (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hG).differentiable (by decide) y)
        (differentiableAt_const _) |>.trans (by simp [pd, deriv_const])
    have hid := heinz_div_identity hGs (hW_cd s) x
    simp only [jacDet, hjac_eq] at hid
    rw [← hid]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiff : DifferentiableAt ℝ (fun w : R3 => w k * Phi (δ s) w) (G x - y0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).differentiableAt).fun_mul
        (Phi_contDiff.differentiable (by decide) _)
    exact pd_const_mul (c := -(deriv δ s / δ s)) hdiff
  have hdF_eq_U : ∀ s x, x ∈ U → dF s x = ∑ j : Fin 3, pd j (rawV j s) x := fun s x hxU => by
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : V j s =ᶠ[𝓝 x] rawV j s :=
      Filter.eventually_of_mem (hUo.mem_nhds hxU) fun y hy => by simp [V, hy]
    rw [pd_eq_fderiv ((hV_cd j s).differentiable (by decide) x),
        pd_eq_fderiv ((hrawV_cd j s).differentiable (by decide) x), heq.fderiv_eq]
  have hdF_cont : Continuous (fun p : ℝ × R3 => dF p.1 p.2) := by
    have hraw_cont : Continuous (fun p : ℝ × R3 => ∑ j : Fin 3, pd j (rawV j p.1) p.2) := by
      simp_rw [hdiv_eq]
      have hderiv_δ : Continuous (deriv δ) := hδ_cd.continuous_deriv (by decide)
      have hpd_k : ∀ k : Fin 3, Continuous (fun p : ℝ × R3 => pd k (fun w => w k * Phi (δ p.1) w) (G p.2 - y0)) := fun k => by
        have hdu_c : Continuous (fun p : ℝ × ℝ => deriv (fun u => u * normBump1S (δ p.1) u) p.2) := by
          have heq : (fun p : ℝ × ℝ => deriv (fun u => u * normBump1S (δ p.1) u) p.2) =
              fun p => normBump1S (δ p.1) p.2 + p.2 * ((δ p.1)⁻¹ * (deriv normBump1 (p.2 / δ p.1) * (δ p.1)⁻¹)) := by
            ext ⟨s, u⟩
            have h1 : HasDerivAt (fun v : ℝ => normBump1S (δ s) v)
                ((δ s)⁻¹ * (deriv normBump1 (u / δ s) * (δ s)⁻¹)) u := by
              have hdiv' : HasDerivAt (fun v : ℝ => v / δ s) (δ s)⁻¹ u := by
                have h := (hasDerivAt_id u).mul_const (δ s)⁻¹
                refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by simp [div_eq_mul_inv])).congr_deriv ?_
                simp
              exact ((normBump1_contDiff.differentiable (by decide) (u / δ s)).hasDerivAt.comp u hdiv').const_mul (δ s)⁻¹
            have hdu : HasDerivAt (fun v : ℝ => v * normBump1S (δ s) v)
                (1 * normBump1S (δ s) u + u * ((δ s)⁻¹ * (deriv normBump1 (u / δ s) * (δ s)⁻¹))) u :=
              (hasDerivAt_id u).mul h1
            simpa [one_mul] using hdu.deriv
          rw [heq]
          have hd_c : Continuous (fun p : ℝ × ℝ => δ p.1) := hδ_cd.continuous.comp continuous_fst
          have hd_ne : ∀ p : ℝ × ℝ, δ p.1 ≠ 0 := fun p => (hδ_pos p.1).ne'
          have hinv : Continuous (fun p : ℝ × ℝ => (δ p.1)⁻¹) := hd_c.inv₀ hd_ne
          have hq : Continuous (fun p : ℝ × ℝ => p.2 / δ p.1) := continuous_snd.div hd_c hd_ne
          exact (hinv.mul (normBump1_contDiff.continuous.comp hq)).add
            (continuous_snd.mul (hinv.mul (((normBump1_contDiff.continuous_deriv (by decide)).comp hq).mul hinv)))
        have hns : ∀ i : Fin 3, Continuous (fun p : ℝ × R3 => normBump1S (δ p.1) (G p.2 i - y0 i)) := fun i =>
          ((hδ_cd.continuous.comp continuous_fst).inv₀ (fun p => (hδ_pos p.1).ne')).mul
            (normBump1_contDiff.continuous.comp
              ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).continuous.comp (hG.continuous.comp continuous_snd)).sub continuous_const).div
                (hδ_cd.continuous.comp continuous_fst) (fun p => (hδ_pos p.1).ne')))
        have hdu_i : ∀ i : Fin 3, Continuous (fun p : ℝ × R3 => deriv (fun u => u * normBump1S (δ p.1) u) (G p.2 i - y0 i)) := fun i =>
          hdu_c.comp (continuous_fst.prodMk
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).continuous.comp (hG.continuous.comp continuous_snd)).sub continuous_const))
        have hpd_formula : ∀ s z, pd k (fun w => w k * Phi (δ s) w) z =
            match k with
            | 0 => deriv (fun u => u * normBump1S (δ s) u) (z 0) * normBump1S (δ s) (z 1) * normBump1S (δ s) (z 2)
            | 1 => normBump1S (δ s) (z 0) * deriv (fun u => u * normBump1S (δ s) u) (z 1) * normBump1S (δ s) (z 2)
            | 2 => normBump1S (δ s) (z 0) * normBump1S (δ s) (z 1) * deriv (fun u => u * normBump1S (δ s) u) (z 2) := fun s z => by
          have hdu : ∀ i : Fin 3, HasDerivAt (fun u : ℝ => u * normBump1S (δ s) u) (deriv (fun u => u * normBump1S (δ s) u) (z i)) (z i) :=
            fun i => ((contDiff_id.mul (contDiff_const.mul (normBump1_contDiff.comp (contDiff_id.div_const (δ s))))).differentiable (by decide) (z i)).hasDerivAt
          match k with
          | 0 =>
            have heq : (fun t : ℝ => Function.update z 0 t 0 * Phi (δ s) (Function.update z 0 t)) =
                fun t => (t * normBump1S (δ s) t) * normBump1S (δ s) (z 1) * normBump1S (δ s) (z 2) := by ext t; simp [Phi]; ring
            unfold pd; rw [heq]; exact (((hdu 0).mul_const _).mul_const _).deriv
          | 1 =>
            have heq : (fun t : ℝ => Function.update z 1 t 1 * Phi (δ s) (Function.update z 1 t)) =
                fun t => normBump1S (δ s) (z 0) * (t * normBump1S (δ s) t) * normBump1S (δ s) (z 2) := by ext t; simp [Phi]; ring
            unfold pd; rw [heq]; exact (((hdu 1).const_mul _).mul_const _).deriv
          | 2 =>
            have heq : (fun t : ℝ => Function.update z 2 t 2 * Phi (δ s) (Function.update z 2 t)) =
                fun t => normBump1S (δ s) (z 0) * normBump1S (δ s) (z 1) * (t * normBump1S (δ s) t) := by ext t; simp [Phi]; ring
            unfold pd; rw [heq]; exact ((hdu 2).const_mul _).deriv
        simp_rw [hpd_formula]
        match k with
        | 0 => exact ((hdu_i 0).mul (hns 1)).mul (hns 2)
        | 1 => exact ((hns 0).mul (hdu_i 1)).mul (hns 2)
        | 2 => exact ((hns 0).mul (hns 1)).mul (hdu_i 2)
      exact (((hderiv_δ.comp continuous_fst).div (hδ_cd.continuous.comp continuous_fst) (fun p => (hδ_pos p.1).ne') |>.neg).mul
        (continuous_finsetSum _ fun k _ => hpd_k k)).mul ((contDiff_jacDet hG).continuous.comp continuous_snd)
    rw [continuous_iff_continuousAt]; intro ⟨s, x⟩
    by_cases hxU : x ∈ U
    · exact hraw_cont.continuousAt.congr
        (Filter.eventually_of_mem ((isOpen_univ.prod hUo).mem_nhds ⟨trivial, hxU⟩) fun q hq => (hdF_eq_U q.1 q.2 hq.2).symm)
    · obtain ⟨O, hO, hOz⟩ := hloc_zero s x hxU
      obtain ⟨W1, W2, hW1o, hW2o, ht1, hx2, hWsub⟩ := isOpen_prod_iff.mp isOpen_interior s x (mem_interior_iff_mem_nhds.mpr hO)
      refine (continuousAt_const : ContinuousAt (fun _ : ℝ × R3 => (0 : ℝ)) (s, x)).congr
        (Filter.eventually_of_mem ((hW1o.prod hW2o).mem_nhds ⟨ht1, hx2⟩) fun q hq => ?_)
      symm; refine Finset.sum_eq_zero fun j _ => ?_
      have heq0 : V j q.1 =ᶠ[𝓝 q.2] fun _ => 0 :=
        Filter.eventually_of_mem (hW2o.mem_nhds hq.2) fun y hy => (hOz (q.1, y) (interior_subset (hWsub ⟨hq.1, hy⟩))).2 j
      rw [pd_eq_fderiv ((hV_cd j q.1).differentiable (by decide) q.2), heq0.fderiv_eq]; simp
  have hderiv : ∀ s x, HasDerivAt (fun r => F r x) (dF s x) s := fun s x => by
    by_cases hxU : x ∈ U
    · rw [hdF_eq_U s x hxU, hdiv_eq s x]
      have h1 := (hPhi_scale_deriv (δ s) (G x - y0) (hδ_pos s)).comp s ((hδ_cd.differentiable (by decide) s).hasDerivAt)
      have h2 := h1.mul_const (jacDet G x)
      refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by simp [F, hxU])).congr_deriv ?_
      ring
    · obtain ⟨O, hO, hOz⟩ := hloc_zero s x hxU
      obtain ⟨W1, W2, hW1o, hW2o, ht1, hx2, hWsub⟩ := isOpen_prod_iff.mp isOpen_interior s x (mem_interior_iff_mem_nhds.mpr hO)
      have hd0 : dF s x = 0 := Finset.sum_eq_zero fun j _ => by
        have heq0 : V j s =ᶠ[𝓝 x] fun _ => 0 :=
          Filter.eventually_of_mem (hW2o.mem_nhds hx2) fun y hy => (hOz (s, y) (interior_subset (hWsub ⟨ht1, hy⟩))).2 j
        rw [pd_eq_fderiv ((hV_cd j s).differentiable (by decide) x), heq0.fderiv_eq]; simp
      rw [hd0]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW1o.mem_nhds ht1) fun r hr => (hOz (r, x) (interior_subset (hWsub ⟨hr, hx2⟩))).1)
  have hI_deriv : ∀ s : ℝ, HasDerivAt (fun r => boxInt 1 (F r)) 0 s := fun s => by
    have hd := hasDerivAt_boxInt (R := 1) (t0 := s) zero_le_one hF_cont hdF_cont hderiv
    refine hd.congr_deriv ?_
    have hpd_c : ∀ j : Fin 3, ContinuousOn (pd j (V j s)) (boxSet 1) := fun j => by
      have heq : pd j (V j s) = fun x => fderiv ℝ (V j s) x (basisVec j) :=
        funext fun x => pd_eq_fderiv ((hV_cd j s).differentiable (by decide) x)
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).continuous.comp ((hV_cd j s).continuous_fderiv (by decide))).continuousOn
    rw [boxInt_finset_sum zero_le_one (fun j _ => hpd_c j)]
    refine Finset.sum_eq_zero fun j _ => boxInt_pd_eq_zero zero_le_one j (hV_cd j s) fun x _ hxj => ?_
    have hxU : x ∉ U := fun h => by
      have h1 := hUsub x h
      have hle : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
      linarith
    simp [V, hxU]
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => boxInt 1 (F r)) (fun _ => 0)
    (by norm_num : (0 : ℝ) < 1)
    (fun s _ => (hI_deriv s).continuousAt.continuousWithinAt) (fun s _ => hI_deriv s)
  have heq01 : boxInt 1 (F 0) = boxInt 1 (F 1) := by linarith
  have hF0 : F 0 = fun x => if x ∈ U then Phi δ1 (G x - y0) * jacDet G x else 0 := by
    ext x; simp [F, δ, Real.smoothTransition.zero_of_nonpos le_rfl]
  have hF1 : F 1 = fun x => if x ∈ U then Phi δ2 (G x - y0) * jacDet G x else 0 := by
    ext x; simp [F, δ, Real.smoothTransition.one_of_one_le le_rfl]
  unfold smoothDeg
  rw [← hF0, ← hF1, heq01]

/- ### Section 5: 3D Bernstein Smooth Approximation and Continuous Heinz Degree -/

def bernW (N : ℕ) (k : Fin (N + 1)) (t : ℝ) : ℝ :=
  (Nat.choose N k.val : ℝ) * t ^ k.val * (1 - t) ^ (N - k.val)

lemma bernW_nonneg {N : ℕ} (k : Fin (N + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ bernW N k t := by
  have h1 : 0 ≤ t := ht.1
  have h2 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  unfold bernW; positivity

lemma bernW_sum_one (N : ℕ) (t : ℝ) : ∑ k : Fin (N + 1), bernW N k t = 1 := by
  unfold bernW
  rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose N k : ℝ) * t ^ k * (1 - t) ^ (N - k))]
  have h := add_pow t (1 - t) N
  rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun k _ => by ring).trans h.symm

lemma choose_mul_succ_id (n k : ℕ) : (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => norm_num
    | succ j => simp [Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ j =>
      have h1 := ih j
      have h2 := ih (j + 1)
      have h3 : (m + 1).choose (j + 1) = m.choose j + m.choose (j + 1) := Nat.choose_succ_succ m j
      rw [Nat.choose_succ_succ (m + 1) (j + 1)]
      calc (j + 1 + 1) * ((m + 1).choose (j + 1) + (m + 1).choose (j + 1 + 1))
          = (j + 1) * (m + 1).choose (j + 1) + (m + 1).choose (j + 1) + (j + 1 + 1) * (m + 1).choose (j + 1 + 1) := by ring
        _ = (m + 1) * m.choose j + (m + 1).choose (j + 1) + (m + 1) * m.choose (j + 1) := by rw [h1, h2]
        _ = (m + 1) * (m.choose j + m.choose (j + 1)) + (m + 1).choose (j + 1) := by ring
        _ = (m + 1 + 1) * (m + 1).choose (j + 1) := by rw [← h3]; ring

lemma bernW_var (N : ℕ) (hN : 0 < N) (t : ℝ) :
    ∑ k : Fin (N + 1), ((k.val : ℝ) - N * t) ^ 2 * bernW N k t = N * t * (1 - t) := by
  have h0 : ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * t ^ k * (1 - t) ^ (N - k) = 1 := by
    have hs := bernW_sum_one N t
    unfold bernW at hs
    rwa [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose N k : ℝ) * t ^ k * (1 - t) ^ (N - k))] at hs
  have h1 : ∑ k ∈ Finset.range (N + 1), (k : ℝ) * ((Nat.choose N k : ℝ) * t ^ k * (1 - t) ^ (N - k)) = N * t := by
    cases N with
    | zero => omega
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ k ∈ Finset.range (M + 1),
          ((k + 1 : ℕ) : ℝ) * ((Nat.choose (M + 1) (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ (M + 1 - (k + 1))) =
          ((M + 1 : ℕ) : ℝ) * t * ((Nat.choose M k : ℝ) * t ^ k * (1 - t) ^ (M - k)) := fun k _ => by
        have hc : (k + 1) * Nat.choose (M + 1) (k + 1) = (M + 1) * Nat.choose M k := choose_mul_succ_id M k
        have hcr : ((k + 1 : ℕ) : ℝ) * (Nat.choose (M + 1) (k + 1) : ℝ) = ((M + 1 : ℕ) : ℝ) * (Nat.choose M k : ℝ) := by
          exact_mod_cast hc
        rw [Nat.succ_sub_succ, pow_succ]
        calc
          ((k + 1 : ℕ) : ℝ) * ((Nat.choose (M + 1) (k + 1) : ℝ) * (t ^ k * t) * (1 - t) ^ (M - k))
            = (((k + 1 : ℕ) : ℝ) * (Nat.choose (M + 1) (k + 1) : ℝ)) * t * (t ^ k * (1 - t) ^ (M - k)) := by ring
          _ = (((M + 1 : ℕ) : ℝ) * (Nat.choose M k : ℝ)) * t * (t ^ k * (1 - t) ^ (M - k)) := by rw [hcr]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum : ∑ k ∈ Finset.range (M + 1), (Nat.choose M k : ℝ) * t ^ k * (1 - t) ^ (M - k) = 1 := by
        have hb := add_pow t (1 - t) M
        rw [add_sub_cancel, one_pow] at hb
        exact (Finset.sum_congr rfl fun k _ => by ring).trans hb.symm
      rw [hsum, mul_one]
  have h2 : ∑ k ∈ Finset.range (N + 1), (k : ℝ) * ((k : ℝ) - 1) * ((Nat.choose N k : ℝ) * t ^ k * (1 - t) ^ (N - k)) =
      (N : ℝ) * ((N : ℝ) - 1) * t ^ 2 := by
    cases N with
    | zero => omega
    | succ M =>
      cases M with
      | zero => simp [Finset.sum_range_succ]
      | succ K =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hterm0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * ((Nat.choose (K + 2) 0 : ℝ) * t ^ 0 * (1 - t) ^ (K + 2 - 0)) = 0 := by norm_num
        have hterm1 : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) * ((Nat.choose (K + 2) 1 : ℝ) * t ^ 1 * (1 - t) ^ (K + 2 - 1)) = 0 := by norm_num
        rw [hterm0, hterm1, add_zero, add_zero]
        have hterm : ∀ k ∈ Finset.range (K + 1),
            ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
              ((Nat.choose (K + 2) (k + 1 + 1) : ℝ) * t ^ (k + 1 + 1) * (1 - t) ^ (K + 2 - (k + 1 + 1))) =
            ((K + 2 : ℕ) : ℝ) * (((K + 2 : ℕ) : ℝ) - 1) * t ^ 2 *
              ((Nat.choose K k : ℝ) * t ^ k * (1 - t) ^ (K - k)) := fun k _ => by
          have hc1 : (k + 2) * Nat.choose (K + 2) (k + 2) = (K + 2) * Nat.choose (K + 1) (k + 1) :=
            choose_mul_succ_id (K + 1) (k + 1)
          have hc2 : (k + 1) * Nat.choose (K + 1) (k + 1) = (K + 1) * Nat.choose K k :=
            choose_mul_succ_id K k
          have hc : (k + 2) * (k + 1) * Nat.choose (K + 2) (k + 2) = (K + 2) * (K + 1) * Nat.choose K k := by
            calc (k + 2) * (k + 1) * Nat.choose (K + 2) (k + 2)
                = (k + 1) * ((k + 2) * Nat.choose (K + 2) (k + 2)) := by ring
              _ = (k + 1) * ((K + 2) * Nat.choose (K + 1) (k + 1)) := by rw [hc1]
              _ = (K + 2) * ((k + 1) * Nat.choose (K + 1) (k + 1)) := by ring
              _ = (K + 2) * ((K + 1) * Nat.choose K k) := by rw [hc2]
              _ = _ := by ring
          have hcr : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.choose (K + 2) (k + 2) : ℝ) =
              ((K + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * (Nat.choose K k : ℝ) := by exact_mod_cast hc
          have hs1 : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          have hs2 : ((K + 2 : ℕ) : ℝ) - 1 = ((K + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [show k + 1 + 1 = k + 2 by omega, hs1, hs2, show K + 2 - (k + 2) = K - k by omega, pow_add]
          calc ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((Nat.choose (K + 2) (k + 2) : ℝ) * (t ^ k * t ^ 2) * (1 - t) ^ (K - k))
              = (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.choose (K + 2) (k + 2) : ℝ)) * t ^ 2 * (t ^ k * (1 - t) ^ (K - k)) := by ring
            _ = (((K + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * (Nat.choose K k : ℝ)) * t ^ 2 * (t ^ k * (1 - t) ^ (K - k)) := by rw [hcr]
            _ = _ := by ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hsum : ∑ k ∈ Finset.range (K + 1), (Nat.choose K k : ℝ) * t ^ k * (1 - t) ^ (K - k) = 1 := by
          have hb := add_pow t (1 - t) K
          rw [add_sub_cancel, one_pow] at hb
          exact (Finset.sum_congr rfl fun k _ => by ring).trans hb.symm
        rw [hsum, mul_one]
  unfold bernW
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) - N * t) ^ 2 * ((Nat.choose N k : ℝ) * t ^ k * (1 - t) ^ (N - k)))]
  have hexp : ∀ k : ℕ, ((k : ℝ) - N * t) ^ 2 * ((Nat.choose N k : ℝ) * t ^ k * (1 - t) ^ (N - k)) =
      (k : ℝ) * ((k : ℝ) - 1) * ((Nat.choose N k : ℝ) * t ^ k * (1 - t) ^ (N - k)) +
      (1 - 2 * N * t) * ((k : ℝ) * ((Nat.choose N k : ℝ) * t ^ k * (1 - t) ^ (N - k))) +
      (N * t) ^ 2 * ((Nat.choose N k : ℝ) * t ^ k * (1 - t) ^ (N - k)) := fun k => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h2, h1, h0]; ring

lemma exists_smooth_approx_boxSet {F : R3 → R3} (hF : ContinuousOn F (boxSet 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : R3 → R3, ContDiff ℝ 2 G ∧ ∀ x ∈ boxSet 1, ‖G x - F x‖ < ε := by
  have hu : UniformContinuousOn F (boxSet 1) :=
    (isCompact_boxSet 1).uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := (isCompact_boxSet 1).exists_bound_of_continuousOn hF
  have hMnn : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (48 * max M 1 / (ε * δ ^ 2)))
  have hNpos : 0 < N := by
    have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast (lt_trans zero_lt_one this)
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let pt (k : Fin (N + 1)) : ℝ := 2 * (k.val : ℝ) / N - 1
  let B (x : R3) : R3 := fun i =>
    ∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1),
      F ![pt k0, pt k1, pt k2] i *
        (bernW N k0 ((x 0 + 1) / 2) * bernW N k1 ((x 1 + 1) / 2) * bernW N k2 ((x 2 + 1) / 2))
  refine ⟨B, ?_, ?_⟩
  · refine contDiff_pi.mpr fun i => ContDiff.sum fun k0 _ => ContDiff.sum fun k1 _ => ContDiff.sum fun k2 _ => ?_
    have hbw : ∀ (k : Fin (N + 1)) (j : Fin 3), ContDiff ℝ 2 (fun x : R3 => bernW N k ((x j + 1) / 2)) := fun k j => by
      have ht : ContDiff ℝ 2 (fun x : R3 => (x j + 1) / 2) :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.of_le le_top).add contDiff_const).div_const 2
      exact (contDiff_const.mul (ht.pow k.val)).mul ((contDiff_const.sub ht).pow (N - k.val))
    exact contDiff_const.mul (((hbw k0 0).mul (hbw k1 1)).mul (hbw k2 2))
  · intro x hx
    have htx : ∀ j : Fin 3, (x j + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun j => by
      have hj := (mem_boxSet_iff.mp hx) j; constructor <;> linarith
    have hpt_box : ∀ k0 k1 k2 : Fin (N + 1), (![pt k0, pt k1, pt k2] : R3) ∈ boxSet 1 := fun k0 k1 k2 => by
      rw [mem_boxSet_iff]; intro j
      have hb : ∀ k : Fin (N + 1), -1 ≤ pt k ∧ pt k ≤ 1 := fun k => by
        have hk : (k.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
        have h0 : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
        dsimp [pt]; constructor
        · have : 0 ≤ 2 * (k.val : ℝ) / N := by positivity
          linarith
        · rw [sub_le_iff_le_add, show (1 : ℝ) + 1 = 2 by norm_num, div_le_iff₀ hNr]; linarith
      fin_cases j <;> simpa using hb _
    let W (k0 k1 k2 : Fin (N + 1)) : ℝ :=
      bernW N k0 ((x 0 + 1) / 2) * bernW N k1 ((x 1 + 1) / 2) * bernW N k2 ((x 2 + 1) / 2)
    have hWnn : ∀ k0 k1 k2, 0 ≤ W k0 k1 k2 := fun k0 k1 k2 =>
      mul_nonneg (mul_nonneg (bernW_nonneg k0 (htx 0)) (bernW_nonneg k1 (htx 1))) (bernW_nonneg k2 (htx 2))
    have hWsum : ∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1), W k0 k1 k2 = 1 := by
      dsimp only [W]
      simp_rw [← Finset.mul_sum, bernW_sum_one, mul_one]
      simp_rw [← Finset.mul_sum, bernW_sum_one, mul_one]
      exact bernW_sum_one N _
    have hvar : ∀ j : Fin 3,
        ∑ k : Fin (N + 1), (pt k - x j) ^ 2 * bernW N k ((x j + 1) / 2) ≤ 1 / N := fun j => by
      have hscale : ∀ k : Fin (N + 1), (pt k - x j) ^ 2 = (2 / N) ^ 2 * ((k.val : ℝ) - N * ((x j + 1) / 2)) ^ 2 := fun k => by
        dsimp [pt]; field_simp [hNr.ne']; ring
      simp_rw [hscale, mul_assoc, ← Finset.mul_sum, bernW_var N hNpos]
      have h14 : ((x j + 1) / 2) * (1 - (x j + 1) / 2) ≤ 1 / 4 := by
        nlinarith [sq_nonneg ((x j + 1) / 2 - 1 / 2)]
      calc (2 / (N : ℝ)) ^ 2 * ((N : ℝ) * ((x j + 1) / 2) * (1 - (x j + 1) / 2))
          = (4 / N) * (((x j + 1) / 2) * (1 - (x j + 1) / 2)) := by field_simp [hNr.ne']; ring
        _ ≤ (4 / N) * (1 / 4) := mul_le_mul_of_nonneg_left h14 (by positivity)
        _ = 1 / N := by ring
    have hdist_sq : ∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1),
        ((pt k0 - x 0) ^ 2 + (pt k1 - x 1) ^ 2 + (pt k2 - x 2) ^ 2) * W k0 k1 k2 ≤ 3 / N := by
      have hsplit : ∀ k0 k1 k2,
          ((pt k0 - x 0) ^ 2 + (pt k1 - x 1) ^ 2 + (pt k2 - x 2) ^ 2) * W k0 k1 k2 =
          (pt k0 - x 0) ^ 2 * W k0 k1 k2 + (pt k1 - x 1) ^ 2 * W k0 k1 k2 + (pt k2 - x 2) ^ 2 * W k0 k1 k2 := fun _ _ _ => by ring
      have s0 : ∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1), (pt k0 - x 0) ^ 2 * W k0 k1 k2 ≤ 1 / N := by
        have heq : ∀ k0 k1 k2, (pt k0 - x 0) ^ 2 * W k0 k1 k2 =
            ((pt k0 - x 0) ^ 2 * bernW N k0 ((x 0 + 1) / 2)) * bernW N k1 ((x 1 + 1) / 2) * bernW N k2 ((x 2 + 1) / 2) := fun _ _ _ => by
          dsimp [W]; ring
        simp_rw [heq, ← Finset.mul_sum, bernW_sum_one, mul_one]
        simp_rw [← Finset.mul_sum, bernW_sum_one, mul_one]
        exact hvar 0
      have s1 : ∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1), (pt k1 - x 1) ^ 2 * W k0 k1 k2 ≤ 1 / N := by
        have heq : ∀ k0 k1 k2, (pt k1 - x 1) ^ 2 * W k0 k1 k2 =
            bernW N k0 ((x 0 + 1) / 2) * ((pt k1 - x 1) ^ 2 * bernW N k1 ((x 1 + 1) / 2)) * bernW N k2 ((x 2 + 1) / 2) := fun _ _ _ => by
          dsimp [W]; ring
        simp_rw [heq, ← Finset.mul_sum, bernW_sum_one, mul_one]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, bernW_sum_one, one_mul]
        exact hvar 1
      have s2 : ∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1), (pt k2 - x 2) ^ 2 * W k0 k1 k2 ≤ 1 / N := by
        have heq : ∀ k0 k1 k2, (pt k2 - x 2) ^ 2 * W k0 k1 k2 =
            bernW N k0 ((x 0 + 1) / 2) * (bernW N k1 ((x 1 + 1) / 2) * ((pt k2 - x 2) ^ 2 * bernW N k2 ((x 2 + 1) / 2))) := fun _ _ _ => by
          dsimp [W]; ring
        simp_rw [heq, ← Finset.mul_sum]
        rw [← Finset.sum_mul, bernW_sum_one, one_mul, ← Finset.sum_mul, bernW_sum_one, one_mul]
        exact hvar 2
      simp_rw [hsplit]
      simp only [Finset.sum_add_distrib]
      exact (add_le_add (add_le_add s0 s1) s2).trans_eq (by ring)
    rw [pi_norm_lt_iff hε]
    intro i
    rw [Real.norm_eq_abs]
    have hdiff_eq : B x i - F x i =
        ∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1),
          (F ![pt k0, pt k1, pt k2] i - F x i) * W k0 k1 k2 := by
      have hFx : ∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1), F x i * W k0 k1 k2 = F x i := by
        simp_rw [← Finset.mul_sum]
        rw [hWsum, mul_one]
      have hBx : B x i = ∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1), F ![pt k0, pt k1, pt k2] i * W k0 k1 k2 := rfl
      conv_lhs => rw [hBx, ← hFx]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k0 _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k2 _ => by ring
    change |B x i - F x i| < ε
    rw [hdiff_eq]
    have hterm_le : ∀ k0 k1 k2 : Fin (N + 1),
        |(F ![pt k0, pt k1, pt k2] i - F x i) * W k0 k1 k2| ≤
          (ε / 2 + (2 * max M 1 / δ ^ 2) * ((pt k0 - x 0) ^ 2 + (pt k1 - x 1) ^ 2 + (pt k2 - x 2) ^ 2)) * W k0 k1 k2 := fun k0 k1 k2 => by
      rw [abs_mul, abs_of_nonneg (hWnn k0 k1 k2)]
      refine mul_le_mul_of_nonneg_right ?_ (hWnn k0 k1 k2)
      by_cases hnear : dist (![pt k0, pt k1, pt k2] : R3) x < δ
      · have h1 := hδ ![pt k0, pt k1, pt k2] (hpt_box k0 k1 k2) x hx hnear
        have h2 : |F ![pt k0, pt k1, pt k2] i - F x i| ≤ dist (F ![pt k0, pt k1, pt k2]) (F x) := by
          rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using norm_le_pi_norm (F ![pt k0, pt k1, pt k2] - F x) i
        have hnn : 0 ≤ (2 * max M 1 / δ ^ 2) * ((pt k0 - x 0) ^ 2 + (pt k1 - x 1) ^ 2 + (pt k2 - x 2) ^ 2) := by positivity
        linarith
      · push Not at hnear
        have hsq : δ ^ 2 ≤ (pt k0 - x 0) ^ 2 + (pt k1 - x 1) ^ 2 + (pt k2 - x 2) ^ 2 := by
          rw [dist_eq_norm] at hnear
          have hsome : ∃ j : Fin 3, δ ≤ |(![pt k0, pt k1, pt k2] : R3) j - x j| := by
            by_contra! hlt
            have : ‖(![pt k0, pt k1, pt k2] : R3) - x‖ < δ := by
              rw [pi_norm_lt_iff hδpos]; intro j; simpa [Real.norm_eq_abs] using hlt j
            linarith
          obtain ⟨j, hj⟩ := hsome
          have hj2 : δ ^ 2 ≤ ((![pt k0, pt k1, pt k2] : R3) j - x j) ^ 2 := by
            nlinarith [sq_abs ((![pt k0, pt k1, pt k2] : R3) j - x j)]
          fin_cases j <;> simp at hj2 <;> nlinarith [sq_nonneg (pt k0 - x 0), sq_nonneg (pt k1 - x 1), sq_nonneg (pt k2 - x 2)]
        have h1 : |F ![pt k0, pt k1, pt k2] i| ≤ max M 1 :=
          le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (F ![pt k0, pt k1, pt k2]) i)
            (le_trans (hM _ (hpt_box k0 k1 k2)) (le_max_left M 1))
        have h2 : |F x i| ≤ max M 1 :=
          le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (F x) i)
            (le_trans (hM x hx) (le_max_left M 1))
        have h3 : |F ![pt k0, pt k1, pt k2] i - F x i| ≤ 2 * max M 1 := by
          linarith [abs_sub (F ![pt k0, pt k1, pt k2] i) (F x i)]
        have h4 : 2 * max M 1 ≤ (2 * max M 1 / δ ^ 2) * ((pt k0 - x 0) ^ 2 + (pt k1 - x 1) ^ 2 + (pt k2 - x 2) ^ 2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδpos)]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
        linarith
    calc |∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1), (F ![pt k0, pt k1, pt k2] i - F x i) * W k0 k1 k2|
        ≤ ∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1), |(F ![pt k0, pt k1, pt k2] i - F x i) * W k0 k1 k2| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k0 _ => ?_)
          exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k1 _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1),
            (ε / 2 + (2 * max M 1 / δ ^ 2) * ((pt k0 - x 0) ^ 2 + (pt k1 - x 1) ^ 2 + (pt k2 - x 2) ^ 2)) * W k0 k1 k2 :=
          Finset.sum_le_sum fun k0 _ => Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => hterm_le k0 k1 k2
      _ = ε / 2 * (∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1), W k0 k1 k2) +
          (2 * max M 1 / δ ^ 2) * (∑ k0 : Fin (N + 1), ∑ k1 : Fin (N + 1), ∑ k2 : Fin (N + 1),
            ((pt k0 - x 0) ^ 2 + (pt k1 - x 1) ^ 2 + (pt k2 - x 2) ^ 2) * W k0 k1 k2) := by
          have hsp : ∀ k0 k1 k2,
              (ε / 2 + (2 * max M 1 / δ ^ 2) * ((pt k0 - x 0) ^ 2 + (pt k1 - x 1) ^ 2 + (pt k2 - x 2) ^ 2)) * W k0 k1 k2 =
              ε / 2 * W k0 k1 k2 + (2 * max M 1 / δ ^ 2) * (((pt k0 - x 0) ^ 2 + (pt k1 - x 1) ^ 2 + (pt k2 - x 2) ^ 2) * W k0 k1 k2) :=
            fun _ _ _ => by ring
          simp_rw [hsp]
          simp only [Finset.sum_add_distrib]
          congr 1 <;> simp_rw [← Finset.mul_sum]
      _ ≤ ε / 2 * 1 + (2 * max M 1 / δ ^ 2) * (3 / N) := by
          rw [hWsum]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist_sq (by positivity))
      _ < ε := by
          have hNbig : 48 * max M 1 / (ε * δ ^ 2) < N := lt_of_le_of_lt (le_max_right _ _) hN
          have hmul : 48 * max M 1 < (N : ℝ) * (ε * δ ^ 2) := (div_lt_iff₀ (by positivity)).mp hNbig
          have hterm : (2 * max M 1 / δ ^ 2) * (3 / N) < ε / 2 := by
            rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
            nlinarith
          linarith

/-- Well-definedness of `smoothDeg` for all close `C²` approximations of a continuous map `F`. -/
lemma smoothDeg_eq_of_close {U : Set R3} (hUo : IsOpen U) (hUsub : ∀ x ∈ U, ‖x‖ < 1)
    {F : R3 → R3} {y0 : R3} {d0 : ℝ} (_hd0 : 0 < d0)
    (hFbd : ∀ x ∈ frontier U, d0 ≤ ‖F x - y0‖)
    {G1 G2 : R3 → R3} (hG1 : ContDiff ℝ 2 G1) (hG2 : ContDiff ℝ 2 G2)
    (h1 : ∀ x ∈ boxSet 1, ‖G1 x - F x‖ < d0 / 4)
    (h2 : ∀ x ∈ boxSet 1, ‖G2 x - F x‖ < d0 / 4)
    {δ1 δ2 : ℝ} (hδ1 : 0 < δ1) (hδ1_lt : δ1 < d0 / 4) (hδ2 : 0 < δ2) (hδ2_lt : δ2 < d0 / 4) :
    smoothDeg U G1 y0 δ1 = smoothDeg U G2 y0 δ2 := by
  have hfr_box : ∀ x ∈ frontier U, x ∈ boxSet 1 := fun x hx =>
    (isCompact_boxSet 1).isClosed.closure_subset_iff.mpr
      (fun y hy => (mem_boxSet_iff_norm zero_le_one).mpr (hUsub y hy).le) hx.1
  let δm := min δ1 δ2
  have hδm_pos : 0 < δm := lt_min hδ1 hδ2
  have hG1_bd : ∀ x ∈ frontier U, δ1 < ‖G1 x - y0‖ := fun x hx => by
    have hbx := hfr_box x hx
    have htri : ‖F x - y0‖ ≤ ‖G1 x - F x‖ + ‖G1 x - y0‖ := by
      have : F x - y0 = (G1 x - y0) - (G1 x - F x) := by abel
      rw [this]; linarith [norm_sub_le (G1 x - y0) (G1 x - F x)]
    linarith [hFbd x hx, h1 x hbx]
  have hG2_bd : ∀ x ∈ frontier U, δ2 < ‖G2 x - y0‖ := fun x hx => by
    have hbx := hfr_box x hx
    have htri : ‖F x - y0‖ ≤ ‖G2 x - F x‖ + ‖G2 x - y0‖ := by
      have : F x - y0 = (G2 x - y0) - (G2 x - F x) := by abel
      rw [this]; linarith [norm_sub_le (G2 x - y0) (G2 x - F x)]
    linarith [hFbd x hx, h2 x hbx]
  have hs1 : smoothDeg U G1 y0 δm = smoothDeg U G1 y0 δ1 :=
    heinz_smooth_scale hUo hUsub hG1 hδm_pos (min_le_left _ _) hG1_bd
  have hs2 : smoothDeg U G2 y0 δm = smoothDeg U G2 y0 δ2 :=
    heinz_smooth_scale hUo hUsub hG2 hδm_pos (min_le_right _ _) hG2_bd
  rw [← hs1, ← hs2]
  let H : ℝ × R3 → R3 := fun p => (1 - p.1) • G1 p.2 + p.1 • G2 p.2
  have hH : ContDiff ℝ 2 H :=
    ((contDiff_const.sub contDiff_fst).smul (hG1.comp contDiff_snd)).add
      (contDiff_fst.smul (hG2.comp contDiff_snd))
  have hHbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, δm < ‖H (t, x) - y0‖ := fun t ht x hx => by
    have hbx := hfr_box x hx
    have hdiff : H (t, x) - F x = (1 - t) • (G1 x - F x) + t • (G2 x - F x) := by
      dsimp [H]; ext i; simp; ring
    have hnd : ‖H (t, x) - F x‖ ≤ d0 / 4 := by
      rw [hdiff]
      calc ‖(1 - t) • (G1 x - F x) + t • (G2 x - F x)‖
          ≤ ‖(1 - t) • (G1 x - F x)‖ + ‖t • (G2 x - F x)‖ := norm_add_le _ _
        _ = (1 - t) * ‖G1 x - F x‖ + t * ‖G2 x - F x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * (d0 / 4) + t * (d0 / 4) :=
            add_le_add (mul_le_mul_of_nonneg_left (h1 x hbx).le (by linarith [ht.2]))
              (mul_le_mul_of_nonneg_left (h2 x hbx).le ht.1)
        _ = d0 / 4 := by ring
    have htri : ‖F x - y0‖ ≤ ‖H (t, x) - F x‖ + ‖H (t, x) - y0‖ := by
      have : F x - y0 = (H (t, x) - y0) - (H (t, x) - F x) := by abel
      rw [this]; linarith [norm_sub_le (H (t, x) - y0) (H (t, x) - F x)]
    have hδm_lt : δm < d0 / 4 := lt_of_le_of_lt (min_le_left _ _) hδ1_lt
    linarith [hFbd x hx]
  have hhom := heinz_smooth_homotopy hUo hUsub hH hδm_pos hHbd
  simpa [H] using hhom

/-- Positive boundary margin `d0 > 0` for continuous `F` avoiding `y0` on `frontier U`. -/
lemma exists_frontier_margin {U : Set R3} (hUsub : ∀ x ∈ U, ‖x‖ < 1)
    {F : R3 → R3} (hF : ContinuousOn F (boxSet 1)) {y0 : R3}
    (havoid : ∀ x ∈ frontier U, F x ≠ y0) :
    ∃ d0 : ℝ, 0 < d0 ∧ ∀ x ∈ frontier U, d0 ≤ ‖F x - y0‖ := by
  have hfr_sub : frontier U ⊆ boxSet 1 := fun x hx =>
    (isCompact_boxSet 1).isClosed.closure_subset_iff.mpr
      (fun y hy => (mem_boxSet_iff_norm zero_le_one).mpr (hUsub y hy).le) hx.1
  have hfr_comp : IsCompact (frontier U) :=
    (isCompact_boxSet 1).of_isClosed_subset isClosed_frontier hfr_sub
  by_cases hne : (frontier U).Nonempty
  · have hc : ContinuousOn (fun x => ‖F x - y0‖) (frontier U) :=
      ((hF.mono hfr_sub).sub continuousOn_const).norm
    obtain ⟨x0, hx0, hmin⟩ := hfr_comp.exists_isMinOn hne hc
    exact ⟨‖F x0 - y0‖, norm_pos_iff.mpr (sub_ne_zero.mpr (havoid x0 hx0)), fun x hx => hmin hx⟩
  · refine ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩

/-- Continuous Heinz degree on bounded open `U ⊆ {x | ‖x‖ < 1}` for continuous `F` on `boxSet 1`
avoiding `y0` on `frontier U`. -/
def heinzDeg (U : Set R3) (F : R3 → R3) (y0 : R3) : ℝ :=
  if h : IsOpen U ∧ (∀ x ∈ U, ‖x‖ < 1) ∧ ContinuousOn F (boxSet 1) ∧ (∀ x ∈ frontier U, F x ≠ y0) then
    let hd := exists_frontier_margin h.2.1 h.2.2.1 h.2.2.2
    let d0 := Classical.choose hd
    let hd0 := (Classical.choose_spec hd).1
    let hG := exists_smooth_approx_boxSet h.2.2.1 (show 0 < d0 / 4 by linarith)
    smoothDeg U (Classical.choose hG) y0 (d0 / 8)
  else 0

lemma heinzDeg_eq_smoothDeg {U : Set R3} (hUo : IsOpen U) (hUsub : ∀ x ∈ U, ‖x‖ < 1)
    {F : R3 → R3} (hF : ContinuousOn F (boxSet 1)) {y0 : R3}
    {d0 : ℝ} (hd0 : 0 < d0) (hFbd : ∀ x ∈ frontier U, d0 ≤ ‖F x - y0‖)
    {G : R3 → R3} (hG : ContDiff ℝ 2 G) (hGF : ∀ x ∈ boxSet 1, ‖G x - F x‖ < d0 / 4)
    {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < d0 / 4) :
    heinzDeg U F y0 = smoothDeg U G y0 δ := by
  have havoid : ∀ x ∈ frontier U, F x ≠ y0 := fun x hx hEq => by
    have := hFbd x hx; rw [hEq, sub_self, norm_zero] at this; linarith
  have hcond : IsOpen U ∧ (∀ x ∈ U, ‖x‖ < 1) ∧ ContinuousOn F (boxSet 1) ∧ (∀ x ∈ frontier U, F x ≠ y0) :=
    ⟨hUo, hUsub, hF, havoid⟩
  unfold heinzDeg
  rw [dif_pos hcond]
  set hd := exists_frontier_margin hUsub hF havoid
  set d1 := Classical.choose hd
  have hd1 : 0 < d1 := (Classical.choose_spec hd).1
  have hFbd1 : ∀ x ∈ frontier U, d1 ≤ ‖F x - y0‖ := (Classical.choose_spec hd).2
  set hG1 := exists_smooth_approx_boxSet hF (show 0 < d1 / 4 by linarith)
  set G1 := Classical.choose hG1
  have hG1_cd : ContDiff ℝ 2 G1 := (Classical.choose_spec hG1).1
  have hG1_cl : ∀ x ∈ boxSet 1, ‖G1 x - F x‖ < d1 / 4 := (Classical.choose_spec hG1).2
  let dm := min d0 d1
  have hdm_pos : 0 < dm := lt_min hd0 hd1
  have hFbdm : ∀ x ∈ frontier U, dm ≤ ‖F x - y0‖ := fun x hx => le_trans (min_le_left _ _) (hFbd x hx)
  obtain ⟨G3, hG3_cd, hG3_cl⟩ := exists_smooth_approx_boxSet hF (show 0 < dm / 4 by linarith)
  have h13 : smoothDeg U G1 y0 (d1 / 8) = smoothDeg U G3 y0 (dm / 8) :=
    smoothDeg_eq_of_close hUo hUsub hd1 hFbd1 hG1_cd hG3_cd hG1_cl
      (fun x hx => lt_of_lt_of_le (hG3_cl x hx) (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
      (by linarith) (by linarith) (by linarith)
      (lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) (by linarith))
  have h32 : smoothDeg U G3 y0 (dm / 8) = smoothDeg U G y0 δ :=
    smoothDeg_eq_of_close hUo hUsub hd0 hFbd hG3_cd hG
      (fun x hx => lt_of_lt_of_le (hG3_cl x hx) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
      hGF (by linarith)
      (lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (by linarith))
      hδ hδlt
  exact h13.trans h32

lemma heinzDeg_congr {U : Set R3} (hUo : IsOpen U) (hUsub : ∀ x ∈ U, ‖x‖ < 1)
    {F1 F2 : R3 → R3} (hF1 : ContinuousOn F1 (boxSet 1)) (hF2 : ContinuousOn F2 (boxSet 1))
    {y0 : R3} (havoid : ∀ x ∈ frontier U, F1 x ≠ y0)
    (heq : ∀ x ∈ closure U, F1 x = F2 x) :
    heinzDeg U F1 y0 = heinzDeg U F2 y0 := by
  have havoid2 : ∀ x ∈ frontier U, F2 x ≠ y0 := fun x hx => by rw [← heq x hx.1]; exact havoid x hx
  obtain ⟨d0, hd0, hbd1⟩ := exists_frontier_margin hUsub hF1 havoid
  have hbd2 : ∀ x ∈ frontier U, d0 ≤ ‖F2 x - y0‖ := fun x hx => by rw [← heq x hx.1]; exact hbd1 x hx
  obtain ⟨G1, hG1, hcl1⟩ := exists_smooth_approx_boxSet hF1 (show 0 < d0 / 4 by linarith)
  obtain ⟨G2, hG2, hcl2⟩ := exists_smooth_approx_boxSet hF2 (show 0 < d0 / 4 by linarith)
  rw [heinzDeg_eq_smoothDeg hUo hUsub hF1 hd0 hbd1 hG1 hcl1 (by linarith : 0 < d0 / 8) (by linarith),
      heinzDeg_eq_smoothDeg hUo hUsub hF2 hd0 hbd2 hG2 hcl2 (by linarith : 0 < d0 / 8) (by linarith)]
  let H : ℝ × R3 → R3 := fun p => (1 - p.1) • G1 p.2 + p.1 • G2 p.2
  have hH : ContDiff ℝ 2 H :=
    ((contDiff_const.sub contDiff_fst).smul (hG1.comp contDiff_snd)).add
      (contDiff_fst.smul (hG2.comp contDiff_snd))
  have hfr_box : ∀ x ∈ frontier U, x ∈ boxSet 1 := fun x hx =>
    (isCompact_boxSet 1).isClosed.closure_subset_iff.mpr
      (fun y hy => (mem_boxSet_iff_norm zero_le_one).mpr (hUsub y hy).le) hx.1
  have hHbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, d0 / 8 < ‖H (t, x) - y0‖ := fun t ht x hx => by
    have hbx := hfr_box x hx
    have hdiff : H (t, x) - F1 x = (1 - t) • (G1 x - F1 x) + t • (G2 x - F2 x) := by
      rw [heq x hx.1]; dsimp [H]; ext i; simp; ring
    have hnd : ‖H (t, x) - F1 x‖ ≤ d0 / 4 := by
      rw [hdiff]
      calc ‖(1 - t) • (G1 x - F1 x) + t • (G2 x - F2 x)‖
          ≤ ‖(1 - t) • (G1 x - F1 x)‖ + ‖t • (G2 x - F2 x)‖ := norm_add_le _ _
        _ = (1 - t) * ‖G1 x - F1 x‖ + t * ‖G2 x - F2 x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * (d0 / 4) + t * (d0 / 4) :=
            add_le_add (mul_le_mul_of_nonneg_left (hcl1 x hbx).le (by linarith [ht.2]))
              (mul_le_mul_of_nonneg_left (hcl2 x hbx).le ht.1)
        _ = d0 / 4 := by ring
    have htri : ‖F1 x - y0‖ ≤ ‖H (t, x) - F1 x‖ + ‖H (t, x) - y0‖ := by
      have : F1 x - y0 = (H (t, x) - y0) - (H (t, x) - F1 x) := by abel
      rw [this]; linarith [norm_sub_le (H (t, x) - y0) (H (t, x) - F1 x)]
    linarith [hbd1 x hx]
  simpa [H] using heinz_smooth_homotopy hUo hUsub hH (by linarith : 0 < d0 / 8) hHbd

/-- Normalization: `heinzDeg U id y0 = 1` when `y0 ∈ U`. -/
lemma heinzDeg_id {U : Set R3} (hUo : IsOpen U) (hUsub : ∀ x ∈ U, ‖x‖ < 1)
    {y0 : R3} (hy0 : y0 ∈ U) : heinzDeg U id y0 = 1 := by
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUo y0 hy0
  have h1 : ‖y0‖ < 1 := hUsub y0 hy0
  let d0 := min r (1 - ‖y0‖)
  have hd0 : 0 < d0 := lt_min hrpos (by linarith)
  have hbd : ∀ x ∈ frontier U, d0 ≤ ‖id x - y0‖ := fun x hx => by
    have hxU : x ∉ U := by intro h; exact hx.2 (by rwa [hUo.interior_eq])
    have : r ≤ dist x y0 := by by_contra! hlt; exact hxU (hrball hlt)
    rw [dist_eq_norm] at this
    exact le_trans (min_le_left _ _) this
  rw [heinzDeg_eq_smoothDeg hUo hUsub continuousOn_id hd0 hbd contDiff_id
    (fun x _ => by simp; linarith) (show 0 < d0 / 8 by linarith) (by linarith)]
  unfold smoothDeg
  have hjac : ∀ x, jacDet id x = 1 := fun x => by
    have hm : jacMat id x = 1 := by
      ext i j; simp only [jacMat, id_eq, Matrix.one_apply]
      have hpr : HasFDerivAt (fun y : R3 => y i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
      rw [pd_eq_fderiv hpr.differentiableAt, hpr.fderiv]
      simp [basisVec, Pi.single_apply]
    simp [jacDet, hm]
  have hcongr : ∀ x ∈ boxSet 1,
      (if x ∈ U then Phi (d0 / 8) (id x - y0) * jacDet id x else 0) = Phi (d0 / 8) (x - y0) := fun x _ => by
    rw [hjac x, mul_one, id_eq]
    split_ifs with hxU
    · rfl
    · symm; apply Phi_eq_zero_of_norm_ge (by linarith)
      have : r ≤ dist x y0 := by by_contra! hlt; exact hxU (hrball hlt)
      rw [dist_eq_norm] at this
      have : d0 ≤ ‖x - y0‖ := le_trans (min_le_left _ _) this
      linarith
  rw [boxInt_congr zero_le_one hcongr]
  refine boxInt_Phi_shift (by linarith) fun i => ?_
  have hyi : |y0 i| ≤ ‖y0‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y0 i
  rw [abs_le] at hyi
  have hdle : d0 ≤ 1 - ‖y0‖ := min_le_right _ _
  constructor <;> linarith

/-- Continuous homotopy invariance of `heinzDeg`. -/
lemma heinzDeg_homotopy {U : Set R3} (hUo : IsOpen U) (hUsub : ∀ x ∈ U, ‖x‖ < 1)
    {H : ℝ × R3 → R3} (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ boxSet 1)) {y0 : R3}
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H (t, x) ≠ y0) :
    heinzDeg U (fun x => H (0, x)) y0 = heinzDeg U (fun x => H (1, x)) y0 := by
  have hfr_sub : frontier U ⊆ boxSet 1 := fun x hx =>
    (isCompact_boxSet 1).isClosed.closure_subset_iff.mpr
      (fun y hy => (mem_boxSet_iff_norm zero_le_one).mpr (hUsub y hy).le) hx.1
  have hfr_comp : IsCompact (frontier U) :=
    (isCompact_boxSet 1).of_isClosed_subset isClosed_frontier hfr_sub
  obtain ⟨d0, hd0, hbd⟩ : ∃ d0 : ℝ, 0 < d0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, d0 ≤ ‖H (t, x) - y0‖ := by
    by_cases hne : (frontier U).Nonempty
    · have hc : ContinuousOn (fun p : ℝ × R3 => ‖H p - y0‖) (Icc (0 : ℝ) 1 ×ˢ frontier U) :=
        ((hH.mono (Set.prod_mono subset_rfl hfr_sub)).sub continuousOn_const).norm
      obtain ⟨⟨t0, x0⟩, ⟨ht0, hx0⟩, hmin⟩ := (isCompact_Icc.prod hfr_comp).exists_isMinOn
        (Set.nonempty_Icc.mpr zero_le_one |>.prod hne) hc
      exact ⟨‖H (t0, x0) - y0‖, norm_pos_iff.mpr (sub_ne_zero.mpr (havoid t0 ht0 x0 hx0)),
        fun t ht x hx => hmin ⟨ht, hx⟩⟩
    · exact ⟨1, zero_lt_one, fun _ _ x hx => (hne ⟨x, hx⟩).elim⟩
  have hu := (isCompact_Icc.prod (isCompact_boxSet 1)).uniformContinuousOn_of_continuous hH
  obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.mp hu (d0 / 8) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  have hstep : ∀ k : ℕ, k < N →
      heinzDeg U (fun x => H ((k : ℝ) / N, x)) y0 = heinzDeg U (fun x => H (((k + 1 : ℕ) : ℝ) / N, x)) y0 := by
    intro k hk
    set t1 : ℝ := (k : ℝ) / N
    set t2 : ℝ := ((k + 1 : ℕ) : ℝ) / N
    have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have ht1 : t1 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast hk.le)⟩
    have ht2 : t2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast hk)⟩
    have hc1 : ContinuousOn (fun x => H (t1, x)) (boxSet 1) :=
      hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht1, hx⟩)
    have hc2 : ContinuousOn (fun x => H (t2, x)) (boxSet 1) :=
      hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht2, hx⟩)
    obtain ⟨G, hG_cd, hG_cl⟩ := exists_smooth_approx_boxSet hc1 (show 0 < d0 / 8 by linarith)
    have hG_cl2 : ∀ x ∈ boxSet 1, ‖G x - H (t2, x)‖ < d0 / 4 := fun x hx => by
      have hd12 : dist (t1, x) (t2, x) < η := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have hdiff : t1 - t2 = -(1 / (N : ℝ)) := by dsimp [t1, t2]; push_cast; ring
        rw [hdiff, abs_neg, abs_of_pos (by positivity)]
        exact (div_lt_iff₀ hNr).mpr ((div_lt_iff₀ hηpos).mp hN |>.trans_eq (mul_comm _ _))
      have hH12 : ‖H (t1, x) - H (t2, x)‖ < d0 / 8 := by
        simpa [dist_eq_norm] using hη (t1, x) ⟨ht1, hx⟩ (t2, x) ⟨ht2, hx⟩ hd12
      calc ‖G x - H (t2, x)‖ = ‖(G x - H (t1, x)) + (H (t1, x) - H (t2, x))‖ := by congr 1; abel
        _ ≤ ‖G x - H (t1, x)‖ + ‖H (t1, x) - H (t2, x)‖ := norm_add_le _ _
        _ < d0 / 8 + d0 / 8 := add_lt_add (hG_cl x hx) hH12
        _ = d0 / 4 := by ring
    rw [heinzDeg_eq_smoothDeg hUo hUsub hc1 hd0 (hbd t1 ht1) hG_cd
          (fun x hx => lt_trans (hG_cl x hx) (by linarith)) (show 0 < d0 / 8 by linarith) (by linarith),
        heinzDeg_eq_smoothDeg hUo hUsub hc2 hd0 (hbd t2 ht2) hG_cd hG_cl2
          (show 0 < d0 / 8 by linarith) (by linarith)]
  have hind : ∀ k : ℕ, k ≤ N →
      heinzDeg U (fun x => H (0, x)) y0 = heinzDeg U (fun x => H ((k : ℝ) / N, x)) y0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih => intro hk; exact (ih (by omega)).trans (hstep k (by omega))
  have hN_eq : ((N : ℝ) / N) = 1 := div_self (Nat.cast_ne_zero.mpr hNpos.ne')
  simpa [hN_eq] using hind N le_rfl

/-- Finite disjoint additivity / excision of `heinzDeg`. -/
lemma heinzDeg_disjoint_sum {ι : Type*} (s : Finset ι) {U : Set R3} (hUo : IsOpen U)
    (hUsub : ∀ x ∈ U, ‖x‖ < 1) {V : ι → Set R3}
    (hVo : ∀ i ∈ s, IsOpen (V i)) (hVsub : ∀ i ∈ s, V i ⊆ U)
    (hdisj : Set.Pairwise (s : Set ι) fun i j => Disjoint (V i) (V j))
    {F : R3 → R3} (hF : ContinuousOn F (boxSet 1)) {y0 : R3}
    (hzeros : ∀ x ∈ closure U, F x = y0 → ∃ i ∈ s, x ∈ V i) :
    heinzDeg U F y0 = ∑ i ∈ s, heinzDeg (V i) F y0 := by
  let K : Set R3 := closure U \ ⋃ i ∈ s, V i
  have hcl_sub : closure U ⊆ boxSet 1 :=
    (isCompact_boxSet 1).isClosed.closure_subset_iff.mpr
      (fun y hy => (mem_boxSet_iff_norm zero_le_one).mpr (hUsub y hy).le)
  have hK_comp : IsCompact K :=
    (isCompact_boxSet 1).of_isClosed_subset
      (isClosed_closure.inter (isOpen_biUnion fun i hi => hVo i hi).isClosed_compl) (Set.sdiff_subset.trans hcl_sub)
  have hK_avoid : ∀ x ∈ K, F x ≠ y0 := fun x ⟨hxcl, hxV⟩ hEq => by
    obtain ⟨i, hi, hxi⟩ := hzeros x hxcl hEq
    exact hxV (Set.mem_biUnion hi hxi)
  obtain ⟨d0, hd0, hKbd⟩ : ∃ d0 : ℝ, 0 < d0 ∧ ∀ x ∈ K, d0 ≤ ‖F x - y0‖ := by
    by_cases hne : K.Nonempty
    · have hc : ContinuousOn (fun x => ‖F x - y0‖) K :=
        ((hF.mono (Set.sdiff_subset.trans hcl_sub)).sub continuousOn_const).norm
      obtain ⟨x0, hx0, hmin⟩ := hK_comp.exists_isMinOn hne hc
      exact ⟨‖F x0 - y0‖, norm_pos_iff.mpr (sub_ne_zero.mpr (hK_avoid x0 hx0)), fun x hx => hmin hx⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
  have hfrU_K : frontier U ⊆ K := fun x hx => ⟨hx.1, fun hV => by
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hV
    exact hx.2 (by rw [hUo.interior_eq]; exact hVsub i hi hxi)⟩
  have hfrV_K : ∀ i ∈ s, frontier (V i) ⊆ K := fun i hi x hx =>
    ⟨closure_mono (hVsub i hi) hx.1, fun hV => by
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hV
      by_cases hij : i = j
      · subst hij; exact hx.2 (by rwa [(hVo i hi).interior_eq])
      · have hopen_disj : V j ⊆ (V i)ᶜ := (hdisj hi hj hij).symm.subset_compl_right
        have hnotcl : x ∉ closure (V i) := fun hxcl => by
          obtain ⟨z, hzj, hzi⟩ := mem_closure_iff_nhds.mp hxcl (V j) ((hVo j hj).mem_nhds hxj)
          exact hopen_disj hzj hzi
        exact hnotcl hx.1⟩
  obtain ⟨G, hG_cd, hG_cl⟩ := exists_smooth_approx_boxSet hF (show 0 < d0 / 4 by linarith)
  rw [heinzDeg_eq_smoothDeg hUo hUsub hF hd0 (fun x hx => hKbd x (hfrU_K hx)) hG_cd hG_cl
        (show 0 < d0 / 8 by linarith) (by linarith)]
  have hVi_eq : ∀ i ∈ s, heinzDeg (V i) F y0 = smoothDeg (V i) G y0 (d0 / 8) := fun i hi =>
    heinzDeg_eq_smoothDeg (hVo i hi) (fun x hx => hUsub x (hVsub i hi hx)) hF hd0
      (fun x hx => hKbd x (hfrV_K i hi hx)) hG_cd hG_cl (show 0 < d0 / 8 by linarith) (by linarith)
  rw [Finset.sum_congr rfl hVi_eq]
  unfold smoothDeg
  have hc_term : ∀ i ∈ s, ContinuousOn (fun x => if x ∈ V i then Phi (d0 / 8) (G x - y0) * jacDet G x else 0) (boxSet 1) := by
    intro i hi
    have hcont : Continuous (fun x => if x ∈ V i then Phi (d0 / 8) (G x - y0) * jacDet G x else 0) := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hxV : x ∈ V i
      · exact ((Phi_contDiff.continuous.comp (hG_cd.continuous.sub continuous_const)).mul
          (contDiff_jacDet hG_cd).continuous).continuousAt.congr
          (Filter.eventually_of_mem ((hVo i hi).mem_nhds hxV) fun y hy => (if_pos hy).symm)
      · by_cases hcl : x ∈ closure (V i)
        · have hfr : x ∈ frontier (V i) := ⟨hcl, by rwa [(hVo i hi).interior_eq]⟩
          have hK := hfrV_K i hi hfr
          have hbx : x ∈ boxSet 1 := hcl_sub hK.1
          have hgt : d0 / 8 < ‖G x - y0‖ := by
            have htri : ‖F x - y0‖ ≤ ‖G x - F x‖ + ‖G x - y0‖ := by
              have : F x - y0 = (G x - y0) - (G x - F x) := by abel
              rw [this]; linarith [norm_sub_le (G x - y0) (G x - F x)]
            linarith [hKbd x hK, hG_cl x hbx]
          have hop : IsOpen {y : R3 | d0 / 8 < ‖G y - y0‖} :=
            isOpen_lt continuous_const (hG_cd.continuous.sub continuous_const).norm
          exact (continuousAt_const : ContinuousAt (fun _ : R3 => (0 : ℝ)) x).congr
            (Filter.eventually_of_mem (hop.mem_nhds hgt) fun y hy => by
              have hφ0 := Phi_eq_zero_of_norm_ge (by linarith : (0 : ℝ) < d0 / 8) hy.le
              symm; dsimp only; split_ifs <;> simp [hφ0])
        · exact (continuousAt_const : ContinuousAt (fun _ : R3 => (0 : ℝ)) x).congr
            (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hcl) fun y hy => by
              have hyV : y ∉ V i := fun h => hy (subset_closure h)
              exact (if_neg hyV).symm)
    exact hcont.continuousOn
  rw [← boxInt_finset_sum zero_le_one hc_term]
  refine boxInt_congr zero_le_one fun x hx => ?_
  by_cases hmem : ∃ i ∈ s, x ∈ V i
  · obtain ⟨i, hi, hxi⟩ := hmem
    have hxU : x ∈ U := hVsub i hi hxi
    rw [if_pos hxU]
    symm
    rw [Finset.sum_eq_single i]
    · simp [hxi]
    · intro j hj hji
      have hxj : x ∉ V j := fun h => (Set.disjoint_left.mp (hdisj hi hj hji.symm)) hxi h
      simp [hxj]
    · intro hni; exact (hni hi).elim
  · push Not at hmem
    have hrhs : ∑ i ∈ s, (if x ∈ V i then Phi (d0 / 8) (G x - y0) * jacDet G x else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hmem i hi]
    rw [hrhs]
    split_ifs with hxU
    · have hxK : x ∈ K := ⟨subset_closure hxU, fun hV => by
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hV; exact hmem i hi hxi⟩
      have hgt : d0 / 8 < ‖G x - y0‖ := by
        have htri : ‖F x - y0‖ ≤ ‖G x - F x‖ + ‖G x - y0‖ := by
          have : F x - y0 = (G x - y0) - (G x - F x) := by abel
          rw [this]; linarith [norm_sub_le (G x - y0) (G x - F x)]
        linarith [hKbd x hxK, hG_cl x hx]
      rw [Phi_eq_zero_of_norm_ge (by linarith) hgt.le, zero_mul]
    · rfl

lemma heinzDeg_excision {U V : Set R3} (hUo : IsOpen U) (hUsub : ∀ x ∈ U, ‖x‖ < 1)
    (hVo : IsOpen V) (hVsub : V ⊆ U)
    {F : R3 → R3} (hF : ContinuousOn F (boxSet 1)) {y0 : R3}
    (hzeros : ∀ x ∈ closure U, F x = y0 → x ∈ V) :
    heinzDeg U F y0 = heinzDeg V F y0 := by
  have h := heinzDeg_disjoint_sum ({()} : Finset Unit) hUo hUsub (V := fun _ => V)
    (fun _ _ => hVo) (fun _ _ => hVsub) (by simp) hF (fun x hx hEq => ⟨(), by simp, hzeros x hx hEq⟩)
  simpa using h

/- ### Section 6: Linear Left-Composition Formula (`heinzDeg_linear_comp`) -/

lemma heinzDeg_shift {U : Set R3} (hUo : IsOpen U) (hUsub : ∀ x ∈ U, ‖x‖ < 1)
    {g : R3 → R3} (hg : ContinuousOn g (boxSet 1)) {x0 : R3}
    (havoid : ∀ x ∈ frontier U, g x ≠ x0) :
    heinzDeg U (fun x => g x - x0) 0 = heinzDeg U g x0 := by
  obtain ⟨d0, hd0, hbd⟩ := exists_frontier_margin hUsub hg havoid
  obtain ⟨G, hG_cd, hG_cl⟩ := exists_smooth_approx_boxSet hg (show 0 < d0 / 4 by linarith)
  have hg' : ContinuousOn (fun x => g x - x0) (boxSet 1) := hg.sub continuousOn_const
  have hbd' : ∀ x ∈ frontier U, d0 ≤ ‖(g x - x0) - 0‖ := fun x hx => by
    simpa [sub_zero] using hbd x hx
  have hG'_cd : ContDiff ℝ 2 (fun x => G x - x0) := hG_cd.sub contDiff_const
  have hG'_cl : ∀ x ∈ boxSet 1, ‖(G x - x0) - (g x - x0)‖ < d0 / 4 := fun x hx => by
    have : (G x - x0) - (g x - x0) = G x - g x := by abel
    rw [this]; exact hG_cl x hx
  rw [heinzDeg_eq_smoothDeg hUo hUsub hg' hd0 hbd' hG'_cd hG'_cl (show 0 < d0 / 8 by linarith) (by linarith),
      heinzDeg_eq_smoothDeg hUo hUsub hg hd0 hbd hG_cd hG_cl (show 0 < d0 / 8 by linarith) (by linarith)]
  unfold smoothDeg
  have hjac : ∀ x, jacDet (fun y => G y - x0) x = jacDet G x := fun x => by
    have hm : jacMat (fun y => G y - x0) x = jacMat G x := by
      ext i j
      change pd j (fun z => G z i - x0 i) x = pd j (fun z => G z i) x
      exact pd_sub (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hG_cd).differentiable (by decide) x)
        (differentiableAt_const _) |>.trans (by simp [pd, deriv_const])
    simp [jacDet, hm]
  refine boxInt_congr zero_le_one fun x _ => ?_
  simp [hjac x]

def neg0 (v : R3) : R3 := ![-v 0, v 1, v 2]

lemma norm_neg0 (v : R3) : ‖neg0 v‖ = ‖v‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro i; fin_cases i
    · simpa [neg0, Real.norm_eq_abs] using norm_le_pi_norm v 0
    · simpa [neg0, Real.norm_eq_abs] using norm_le_pi_norm v 1
    · simpa [neg0, Real.norm_eq_abs] using norm_le_pi_norm v 2
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (neg0 v))]
    intro i; fin_cases i
    · simpa [neg0, Real.norm_eq_abs] using norm_le_pi_norm (neg0 v) 0
    · simpa [neg0, Real.norm_eq_abs] using norm_le_pi_norm (neg0 v) 1
    · simpa [neg0, Real.norm_eq_abs] using norm_le_pi_norm (neg0 v) 2

lemma neg0_sub (v w : R3) : neg0 (v - w) = neg0 v - neg0 w := by
  ext i; match i with
  | 0 => simp [neg0]; ring
  | 1 => simp [neg0]
  | 2 => simp [neg0]

lemma neg0_contDiff : ContDiff ℝ 2 neg0 := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.of_le le_top).neg
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.of_le le_top
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.of_le le_top

lemma heinzDeg_neg0 {U : Set R3} (hUo : IsOpen U) (hUsub : ∀ x ∈ U, ‖x‖ < 1)
    {g : R3 → R3} (hg : ContinuousOn g (boxSet 1))
    (havoid : ∀ x ∈ frontier U, g x ≠ 0) :
    heinzDeg U (fun x => neg0 (g x)) 0 = -heinzDeg U g 0 := by
  obtain ⟨d0, hd0, hbd⟩ := exists_frontier_margin hUsub hg havoid
  obtain ⟨G, hG_cd, hG_cl⟩ := exists_smooth_approx_boxSet hg (show 0 < d0 / 4 by linarith)
  have hg' : ContinuousOn (fun x => neg0 (g x)) (boxSet 1) :=
    neg0_contDiff.continuous.comp_continuousOn hg
  have hbd' : ∀ x ∈ frontier U, d0 ≤ ‖neg0 (g x) - 0‖ := fun x hx => by
    simpa [sub_zero, norm_neg0] using hbd x hx
  have hG'_cd : ContDiff ℝ 2 (fun x => neg0 (G x)) := neg0_contDiff.comp hG_cd
  have hG'_cl : ∀ x ∈ boxSet 1, ‖neg0 (G x) - neg0 (g x)‖ < d0 / 4 := fun x hx => by
    rw [← neg0_sub, norm_neg0]; exact hG_cl x hx
  rw [heinzDeg_eq_smoothDeg hUo hUsub hg' hd0 hbd' hG'_cd hG'_cl (show 0 < d0 / 8 by linarith) (by linarith),
      heinzDeg_eq_smoothDeg hUo hUsub hg hd0 hbd hG_cd hG_cl (show 0 < d0 / 8 by linarith) (by linarith)]
  unfold smoothDeg
  have hjac : ∀ x, jacDet (fun y => neg0 (G y)) x = -jacDet G x := fun x => by
    have h0 : ∀ j : Fin 3, pd j (fun y => neg0 (G y) 0) x = -pd j (fun y => G y 0) x := fun j => by
      have hd : DifferentiableAt ℝ (fun y => G y 0) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.comp hG_cd).differentiable (by decide) x
      have heq : (fun y => neg0 (G y) 0) = fun y => (-1 : ℝ) * G y 0 := funext fun y => by simp [neg0]
      rw [heq, pd_const_mul hd]; ring
    have h1 : ∀ j : Fin 3, pd j (fun y => neg0 (G y) 1) x = pd j (fun y => G y 1) x := fun j => rfl
    have h2 : ∀ j : Fin 3, pd j (fun y => neg0 (G y) 2) x = pd j (fun y => G y 2) x := fun j => rfl
    simp only [jacDet, jacMat, Matrix.det_fin_three, h0, h1, h2]
    ring
  have hcongr : ∀ x ∈ boxSet 1,
      (if x ∈ U then Phi (d0 / 8) (neg0 (G x) - 0) * jacDet (fun y => neg0 (G y)) x else 0) =
      (-1 : ℝ) * (if x ∈ U then Phi (d0 / 8) (G x - 0) * jacDet G x else 0) := fun x _ => by
    split_ifs with hxU
    · rw [sub_zero, sub_zero, hjac x]; unfold neg0; rw [Phi_neg0]; ring
    · ring
  rw [boxInt_congr zero_le_one hcongr, boxInt_smul]; ring

def dot3 (u v : R3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma dot3_nonneg (u : R3) : 0 ≤ dot3 u u := by
  unfold dot3; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

lemma dot3_pos_of_ne_zero {u : R3} (hu : u ≠ 0) : 0 < dot3 u u := by
  by_contra hle
  push Not at hle
  have h0 : dot3 u u = 0 := le_antisymm hle (dot3_nonneg u)
  apply hu; ext i
  unfold dot3 at h0
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

lemma exists_angle_unit {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  let θ0 := Real.arccos a
  have hcos : Real.cos θ0 = a := Real.cos_arccos ha1 ha2
  have hsin : Real.sin θ0 = Real.sqrt (1 - a ^ 2) := Real.sin_arccos a
  have h1a : 1 - a ^ 2 = b ^ 2 := by linarith
  rw [h1a, Real.sqrt_sq_eq_abs] at hsin
  by_cases hb : 0 ≤ b
  · exact ⟨θ0, hcos, by rwa [abs_of_nonneg hb] at hsin⟩
  · push Not at hb
    refine ⟨-θ0, by rwa [Real.cos_neg], ?_⟩
    rw [Real.sin_neg, hsin, abs_of_neg hb, neg_neg]

def rot12 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![0, Real.cos θ, -Real.sin θ], ![0, Real.sin θ, Real.cos θ]]

def rot01 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]]

def Dneg : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

lemma rot12_det (θ : ℝ) : (rot12 θ).det = 1 := by
  rw [Matrix.det_fin_three]; simp [rot12]
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma rot01_det (θ : ℝ) : (rot01 θ).det = 1 := by
  rw [Matrix.det_fin_three]; simp [rot01]
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma rot12_orth (θ : ℝ) : (rot12 θ)ᵀ * rot12 θ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [rot12] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

lemma rot01_orth (θ : ℝ) : (rot01 θ)ᵀ * rot01 θ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [rot01] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

lemma Dneg_det : Dneg.det = -1 := by
  rw [Matrix.det_fin_three]; simp [Dneg]

lemma Dneg_mul_Dneg : Dneg * Dneg = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [Dneg]

lemma Dneg_orth : Dnegᵀ * Dneg = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [Dneg]

lemma continuous_matrix_iff {γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} :
    Continuous γ ↔ ∀ i j : Fin 3, Continuous (fun t => γ t i j) := by
  constructor
  · intro h i j
    exact (continuous_apply j).comp ((continuous_apply i).comp h)
  · intro h
    exact continuous_pi fun i => continuous_pi fun j => h i j

lemma rot12_continuous : Continuous rot12 := by
  rw [continuous_matrix_iff]; intro i j
  fin_cases i <;> fin_cases j <;> simp [rot12] <;> fun_prop

lemma rot01_continuous : Continuous rot01 := by
  rw [continuous_matrix_iff]; intro i j
  fin_cases i <;> fin_cases j <;> simp [rot01] <;> fun_prop

lemma gl3_path_trans {A B C : Matrix (Fin 3) (Fin 3) ℝ}
    (h1 : ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Continuous γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) ∧ γ 0 = A ∧ γ 1 = B)
    (h2 : ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Continuous γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) ∧ γ 0 = B ∧ γ 1 = C) :
    ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Continuous γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) ∧ γ 0 = A ∧ γ 1 = C := by
  obtain ⟨γ1, hc1, hd1, h10, h11⟩ := h1
  obtain ⟨γ2, hc2, hd2, h20, h21⟩ := h2
  let γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t => if t ≤ 1 / 2 then γ1 (2 * t) else γ2 (2 * t - 1)
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le (hc1.comp (continuous_const.mul continuous_id))
      (hc2.comp ((continuous_const.mul continuous_id).sub continuous_const))
      continuous_id continuous_const fun t ht => ?_
    have h2t : 2 * t = 1 := by linarith
    have h2t1 : 2 * t - 1 = 0 := by linarith
    rw [h2t1, h2t, h11, h20]
  · intro t ht
    dsimp only [γ]
    split_ifs with hle
    · exact hd1 (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · exact hd2 (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  · dsimp only [γ]; rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]; simpa using h10
  · dsimp only [γ]; rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
    have h21' : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [h21', h21]

lemma so3_path_to_one {Q : Matrix (Fin 3) (Fin 3) ℝ} (horth : Qᵀ * Q = 1) (hdet : Q.det = 1) :
    ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Continuous γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) ∧ γ 0 = Q ∧ γ 1 = 1 := by
  have hcol0 : Q 0 0 ^ 2 + Q 1 0 ^ 2 + Q 2 0 ^ 2 = 1 := by
    have h := congr_fun (congr_fun horth 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three, ↓reduceIte] at h
    nlinarith
  -- Step 1: rotate column 0 so entry (2, 0) becomes 0 and entry (1, 0) ≥ 0
  let r := Real.sqrt (Q 1 0 ^ 2 + Q 2 0 ^ 2)
  have hr_sq : r ^ 2 = Q 1 0 ^ 2 + Q 2 0 ^ 2 := Real.sq_sqrt (by positivity)
  have hθ1 : ∃ θ1 : ℝ, Real.cos θ1 * Q 1 0 - Real.sin θ1 * Q 2 0 = r ∧
      Real.sin θ1 * Q 1 0 + Real.cos θ1 * Q 2 0 = 0 := by
    by_cases hr0 : r = 0
    · have h10 : Q 1 0 = 0 := by nlinarith [sq_nonneg (Q 1 0), sq_nonneg (Q 2 0)]
      have h20 : Q 2 0 = 0 := by nlinarith [sq_nonneg (Q 1 0), sq_nonneg (Q 2 0)]
      exact ⟨0, by simp [h10, h20, hr0], by simp [h10, h20]⟩
    · have hrp : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      have hunit : (Q 1 0 / r) ^ 2 + (-Q 2 0 / r) ^ 2 = 1 := by field_simp [hrp.ne']; linarith
      obtain ⟨θ1, hc1, hs1⟩ := exists_angle_unit hunit
      refine ⟨θ1, ?_, ?_⟩
      · rw [hc1, hs1]; field_simp [hrp.ne']; linarith
      · rw [hc1, hs1]; field_simp [hrp.ne']; ring
  obtain ⟨θ1, hθ1a, hθ1b⟩ := hθ1
  let Q1 := rot12 θ1 * Q
  have hpath1 : ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Continuous γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) ∧ γ 0 = Q ∧ γ 1 = Q1 := by
    refine ⟨fun t => rot12 (t * θ1) * Q, ?_, ?_, ?_, ?_⟩
    · exact (rot12_continuous.comp (continuous_id.mul continuous_const)).mul continuous_const
    · intro t _; rw [Matrix.det_mul, rot12_det, hdet]; norm_num
    · have h0 : rot12 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rot12]
      simp [h0]
    · simp [Q1]
  have hQ1_orth : Q1ᵀ * Q1 = 1 := by
    dsimp [Q1]; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rot12 θ1)ᵀ, rot12_orth, Matrix.one_mul, horth]
  have hQ1_det : Q1.det = 1 := by dsimp [Q1]; rw [Matrix.det_mul, rot12_det, hdet, one_mul]
  have hQ1_00 : Q1 0 0 = Q 0 0 := by
    dsimp only [Q1]; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [rot12]
  have hQ1_10 : Q1 1 0 = r := by
    dsimp only [Q1]; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [rot12]; linarith
  have hQ1_20 : Q1 2 0 = 0 := by
    dsimp only [Q1]; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [rot12]; linarith
  -- Step 2: rotate column 0 of Q1 in (0, 1)-plane to ![1, 0, 0]
  have hunit2 : Q 0 0 ^ 2 + (-r) ^ 2 = 1 := by linarith
  obtain ⟨θ2, hc2, hs2⟩ := exists_angle_unit hunit2
  let Q2 := rot01 θ2 * Q1
  have hpath2 : ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Continuous γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) ∧ γ 0 = Q1 ∧ γ 1 = Q2 := by
    refine ⟨fun t => rot01 (t * θ2) * Q1, ?_, ?_, ?_, ?_⟩
    · exact (rot01_continuous.comp (continuous_id.mul continuous_const)).mul continuous_const
    · intro t _; rw [Matrix.det_mul, rot01_det, hQ1_det]; norm_num
    · have h0 : rot01 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rot01]
      simp [h0]
    · simp [Q2]
  have hQ2_orth : Q2ᵀ * Q2 = 1 := by
    dsimp [Q2]; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rot01 θ2)ᵀ, rot01_orth, Matrix.one_mul, hQ1_orth]
  have hQ2_det : Q2.det = 1 := by dsimp [Q2]; rw [Matrix.det_mul, rot01_det, hQ1_det, one_mul]
  have hQ2_00 : Q2 0 0 = 1 := by
    dsimp only [Q2]; rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [rot01, hQ1_00, hQ1_10, hQ1_20, hc2, hs2]; nlinarith
  have hQ2_10 : Q2 1 0 = 0 := by
    dsimp only [Q2]; rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [rot01, hQ1_00, hQ1_10, hQ1_20, hc2, hs2]; ring
  have hQ2_20 : Q2 2 0 = 0 := by
    dsimp only [Q2]; rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [rot01, hQ1_00, hQ1_10, hQ1_20]
  have hQ2_01 : Q2 0 1 = 0 := by
    have h := congr_fun (congr_fun hQ2_orth 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three, hQ2_00, hQ2_10, hQ2_20] at h
    simpa using h
  have hQ2_02 : Q2 0 2 = 0 := by
    have h := congr_fun (congr_fun hQ2_orth 0) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three, hQ2_00, hQ2_10, hQ2_20] at h
    simpa using h
  have hc11 : Q2 1 1 ^ 2 + Q2 2 1 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hQ2_orth 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three, hQ2_01, ↓reduceIte] at h
    nlinarith
  have hc22 : Q2 1 2 ^ 2 + Q2 2 2 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hQ2_orth 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three, hQ2_02, ↓reduceIte] at h
    nlinarith
  have hdet2 : Q2 1 1 * Q2 2 2 - Q2 1 2 * Q2 2 1 = 1 := by
    simp only [Matrix.det_fin_three, hQ2_00, hQ2_01, hQ2_02, hQ2_10, hQ2_20] at hQ2_det
    linarith
  have hsum_sq : (Q2 1 1 - Q2 2 2) ^ 2 + (Q2 1 2 + Q2 2 1) ^ 2 = 0 := by
    have hid : (Q2 1 1 - Q2 2 2) ^ 2 + (Q2 1 2 + Q2 2 1) ^ 2 =
        (Q2 1 1 ^ 2 + Q2 2 1 ^ 2) + (Q2 1 2 ^ 2 + Q2 2 2 ^ 2) - 2 * (Q2 1 1 * Q2 2 2 - Q2 1 2 * Q2 2 1) := by ring
    linarith [hid, hc11, hc22, hdet2]
  have h22 : Q2 2 2 = Q2 1 1 := by
    have h0 : (Q2 1 1 - Q2 2 2) ^ 2 = 0 := by linarith [sq_nonneg (Q2 1 1 - Q2 2 2), sq_nonneg (Q2 1 2 + Q2 2 1)]
    have := sq_eq_zero_iff.mp h0; linarith
  have h12 : Q2 1 2 = -Q2 2 1 := by
    have h0 : (Q2 1 2 + Q2 2 1) ^ 2 = 0 := by linarith [sq_nonneg (Q2 1 1 - Q2 2 2), sq_nonneg (Q2 1 2 + Q2 2 1)]
    have := sq_eq_zero_iff.mp h0; linarith
  obtain ⟨θ3, hc3, hs3⟩ := exists_angle_unit hc11
  have hQ2_eq : Q2 = rot12 θ3 := by
    ext i j
    match i, j with
    | 0, 0 => simp [rot12, hQ2_00]
    | 0, 1 => simp [rot12, hQ2_01]
    | 0, 2 => simp [rot12, hQ2_02]
    | 1, 0 => simp [rot12, hQ2_10]
    | 1, 1 => simp [rot12, hc3]
    | 1, 2 => simp [rot12, h12, hs3]
    | 2, 0 => simp [rot12, hQ2_20]
    | 2, 1 => simp [rot12, hs3]
    | 2, 2 => simp [rot12, h22, hc3]
  have hpath3 : ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Continuous γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) ∧ γ 0 = Q2 ∧ γ 1 = 1 := by
    refine ⟨fun t => rot12 ((1 - t) * θ3), ?_, ?_, ?_, ?_⟩
    · exact rot12_continuous.comp ((continuous_const.sub continuous_id).mul continuous_const)
    · intro t _; rw [rot12_det]; norm_num
    · simp [hQ2_eq]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [rot12]
  exact gl3_path_trans (gl3_path_trans hpath1 hpath2) hpath3

def colMat (q0 q1 q2 : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => match j with | 0 => q0 i | 1 => q1 i | 2 => q2 i

lemma colMat_orth {q0 q1 q2 : R3}
    (h00 : dot3 q0 q0 = 1) (h01 : dot3 q0 q1 = 0) (h02 : dot3 q0 q2 = 0)
    (h11 : dot3 q1 q1 = 1) (h12 : dot3 q1 q2 = 0) (h22 : dot3 q2 q2 = 1) :
    (colMat q0 q1 q2)ᵀ * colMat q0 q1 q2 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply]
  match i, j with
  | 0, 0 => simpa [colMat, dot3] using h00
  | 0, 1 => simpa [colMat, dot3] using h01
  | 0, 2 => simpa [colMat, dot3] using h02
  | 1, 0 => simpa [colMat, dot3, mul_comm] using h01
  | 1, 1 => simpa [colMat, dot3] using h11
  | 1, 2 => simpa [colMat, dot3] using h12
  | 2, 0 => simpa [colMat, dot3, mul_comm] using h02
  | 2, 1 => simpa [colMat, dot3, mul_comm] using h12
  | 2, 2 => simpa [colMat, dot3] using h22

lemma gl3_path (A : Matrix (Fin 3) (Fin 3) ℝ) (hdet : A.det ≠ 0) :
    ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      Continuous γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) ∧
      γ 0 = A ∧ γ 1 = if 0 < A.det then 1 else Dneg := by
  let c0 : R3 := fun i => A i 0
  let c1 : R3 := fun i => A i 1
  let c2 : R3 := fun i => A i 2
  have hc0_ne : c0 ≠ 0 := by
    intro h0; apply hdet
    have hcol : ∀ i : Fin 3, A i 0 = 0 := fun i => congr_fun h0 i
    simp [Matrix.det_fin_three, hcol]
  let r00 := Real.sqrt (dot3 c0 c0)
  have hr00_pos : 0 < r00 := Real.sqrt_pos.mpr (dot3_pos_of_ne_zero hc0_ne)
  have hr00_sq : r00 ^ 2 = dot3 c0 c0 := Real.sq_sqrt (dot3_nonneg c0)
  let q0 : R3 := fun i => c0 i / r00
  have hq00 : dot3 q0 q0 = 1 := by
    dsimp [dot3, q0]; field_simp [hr00_pos.ne']
    have : c0 0 ^ 2 + c0 1 ^ 2 + c0 2 ^ 2 = dot3 c0 c0 := by dsimp [dot3]; ring
    nlinarith
  let r01 := dot3 q0 c1
  let u1 : R3 := fun i => c1 i - r01 * q0 i
  have hu1_ne : u1 ≠ 0 := by
    intro h0; apply hdet
    have hc1 : ∀ i : Fin 3, A i 1 = (r01 / r00) * A i 0 := fun i => by
      have hi := congr_fun h0 i
      dsimp [u1, q0, c0, c1] at hi
      field_simp [hr00_pos.ne'] at hi ⊢; linarith
    simp [Matrix.det_fin_three, hc1]; ring
  let r11 := Real.sqrt (dot3 u1 u1)
  have hr11_pos : 0 < r11 := Real.sqrt_pos.mpr (dot3_pos_of_ne_zero hu1_ne)
  have hr11_sq : r11 ^ 2 = dot3 u1 u1 := Real.sq_sqrt (dot3_nonneg u1)
  let q1 : R3 := fun i => u1 i / r11
  have hq01 : dot3 q0 q1 = 0 := by
    have hq0u1 : dot3 q0 u1 = 0 := by
      have heq : dot3 q0 u1 = r01 - r01 * dot3 q0 q0 := by dsimp [dot3, u1, r01]; ring
      rw [heq, hq00]; ring
    dsimp [dot3, q1]
    field_simp [hr11_pos.ne']
    dsimp [dot3] at hq0u1; linarith
  have hq11 : dot3 q1 q1 = 1 := by
    dsimp [dot3, q1]; field_simp [hr11_pos.ne']
    have : u1 0 ^ 2 + u1 1 ^ 2 + u1 2 ^ 2 = dot3 u1 u1 := by dsimp [dot3]; ring
    nlinarith
  let r02 := dot3 q0 c2
  let r12 := dot3 q1 c2
  let u2 : R3 := fun i => c2 i - r02 * q0 i - r12 * q1 i
  have hu2_ne : u2 ≠ 0 := by
    intro h0; apply hdet
    have hc2 : ∀ i : Fin 3, A i 2 = (r02 / r00 - r12 * r01 / (r11 * r00)) * A i 0 + (r12 / r11) * A i 1 := fun i => by
      have hi := congr_fun h0 i
      dsimp [u2, q1, u1, q0, c0, c1, c2] at hi
      field_simp [hr00_pos.ne', hr11_pos.ne'] at hi ⊢; linarith
    simp [Matrix.det_fin_three, hc2]; ring
  let r22 := Real.sqrt (dot3 u2 u2)
  have hr22_pos : 0 < r22 := Real.sqrt_pos.mpr (dot3_pos_of_ne_zero hu2_ne)
  have hr22_sq : r22 ^ 2 = dot3 u2 u2 := Real.sq_sqrt (dot3_nonneg u2)
  let q2 : R3 := fun i => u2 i / r22
  have hq02 : dot3 q0 q2 = 0 := by
    have hq0u2 : dot3 q0 u2 = 0 := by
      have heq : dot3 q0 u2 = r02 - r02 * dot3 q0 q0 - r12 * dot3 q0 q1 := by dsimp [dot3, u2, r02]; ring
      rw [heq, hq00, hq01]; ring
    dsimp [dot3, q2]; field_simp [hr22_pos.ne']; dsimp [dot3] at hq0u2; linarith
  have hq12 : dot3 q1 q2 = 0 := by
    have hq1u2 : dot3 q1 u2 = 0 := by
      have heq : dot3 q1 u2 = r12 - r02 * dot3 q0 q1 - r12 * dot3 q1 q1 := by dsimp [dot3, u2, r12]; ring
      rw [heq, hq01, hq11]; ring
    dsimp [dot3, q2]; field_simp [hr22_pos.ne']; dsimp [dot3] at hq1u2; linarith
  have hq22 : dot3 q2 q2 = 1 := by
    dsimp [dot3, q2]; field_simp [hr22_pos.ne']
    have : u2 0 ^ 2 + u2 1 ^ 2 + u2 2 ^ 2 = dot3 u2 u2 := by dsimp [dot3]; ring
    nlinarith
  let Q : Matrix (Fin 3) (Fin 3) ℝ := colMat q0 q1 q2
  let R : Matrix (Fin 3) (Fin 3) ℝ := ![![r00, r01, r02], ![0, r11, r12], ![0, 0, r22]]
  have hQR : Q * R = A := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; match j with
    | 0 =>
      change q0 i * r00 + q1 i * 0 + q2 i * 0 = A i 0
      dsimp only [q0, c0]; field_simp [hr00_pos.ne']; ring
    | 1 =>
      change q0 i * r01 + q1 i * r11 + q2 i * 0 = A i 1
      dsimp only [q1, u1, c1]; field_simp [hr11_pos.ne']; ring
    | 2 =>
      change q0 i * r02 + q1 i * r12 + q2 i * r22 = A i 2
      dsimp only [q2, u2, c2]; field_simp [hr22_pos.ne']; ring
  have hQ_orth : Qᵀ * Q = 1 := colMat_orth hq00 hq01 hq02 hq11 hq12 hq22
  have hQ_det_sq : Q.det ^ 2 = 1 := by
    have h := congr_arg Matrix.det hQ_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith [sq Q.det]
  have hR_det : R.det = r00 * r11 * r22 := by
    rw [Matrix.det_fin_three]; simp [R]
  have hR_pos : 0 < R.det := by rw [hR_det]; positivity
  have hA_det : A.det = Q.det * R.det := by rw [← hQR, Matrix.det_mul]
  have hpathR : ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Continuous γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) ∧ γ 0 = A ∧ γ 1 = Q := by
    refine ⟨fun t => Q * ((1 - t) • R + t • (1 : Matrix (Fin 3) (Fin 3) ℝ)), ?_, ?_, ?_, ?_⟩
    · refine continuous_const.mul ?_
      exact ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    · intro t ht
      rw [Matrix.det_mul]
      have hRt_det : ((1 - t) • R + t • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
          ((1 - t) * r00 + t) * ((1 - t) * r11 + t) * ((1 - t) * r22 + t) := by
        rw [Matrix.det_fin_three]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        simp [R]
      rw [hRt_det]
      have hQne : Q.det ≠ 0 := by intro h0; rw [h0] at hQ_det_sq; norm_num at hQ_det_sq
      have hp0 : 0 < (1 - t) * r00 + t := by
        by_cases ht0 : t = 0
        · subst ht0; linarith
        · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          nlinarith [ht.2]
      have hp1 : 0 < (1 - t) * r11 + t := by
        by_cases ht0 : t = 0
        · subst ht0; linarith
        · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          nlinarith [ht.2]
      have hp2 : 0 < (1 - t) * r22 + t := by
        by_cases ht0 : t = 0
        · subst ht0; linarith
        · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          nlinarith [ht.2]
      exact mul_ne_zero hQne (by positivity)
    · simp [hQR]
    · simp
  have hQ_pm : Q.det = 1 ∨ Q.det = -1 := sq_eq_one_iff.mp hQ_det_sq
  by_cases hpos : 0 < A.det
  · rw [if_pos hpos]
    have hQd : Q.det = 1 := hQ_pm.resolve_right fun hm1 => by
      rw [hm1] at hA_det; linarith
    exact gl3_path_trans hpathR (so3_path_to_one hQ_orth hQd)
  · rw [if_neg hpos]
    have hQd : Q.det = -1 := hQ_pm.resolve_left fun hp1 => by
      rw [hp1, one_mul] at hA_det; exact hpos (hA_det ▸ hR_pos)
    let Q' := Dneg * Q
    have hQ'_orth : Q'ᵀ * Q' = 1 := by
      dsimp [Q']; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dnegᵀ, Dneg_orth, Matrix.one_mul, hQ_orth]
    have hQ'_det : Q'.det = 1 := by dsimp [Q']; rw [Matrix.det_mul, Dneg_det, hQd]; norm_num
    obtain ⟨γ', hc', hd', h0', h1'⟩ := so3_path_to_one hQ'_orth hQ'_det
    have hpathQ : ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Continuous γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) ∧ γ 0 = Q ∧ γ 1 = Dneg := by
      refine ⟨fun t => Dneg * γ' t, continuous_const.mul hc', ?_, ?_, ?_⟩
      · intro t ht; rw [Matrix.det_mul, Dneg_det]; exact mul_ne_zero (by norm_num) (hd' t ht)
      · dsimp only; rw [h0']; dsimp [Q']; rw [← Matrix.mul_assoc, Dneg_mul_Dneg, Matrix.one_mul]
      · dsimp only; rw [h1', Matrix.mul_one]
    exact gl3_path_trans hpathR hpathQ

lemma continuous_mulVec_prod {γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hγ : Continuous γ)
    {g : R3 → R3} (hg : ContinuousOn g (boxSet 1)) :
    ContinuousOn (fun p : ℝ × R3 => (γ p.1).mulVec (g p.2)) (Icc (0 : ℝ) 1 ×ˢ boxSet 1) := by
  refine continuousOn_pi.mpr fun i => ?_
  have heq : (fun p : ℝ × R3 => (γ p.1).mulVec (g p.2) i) =
      fun p => ∑ j : Fin 3, γ p.1 i j * g p.2 j := by
    ext p; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  refine continuousOn_finsetSum Finset.univ fun j _ => ?_
  have h1 : ContinuousOn (fun p : ℝ × R3 => γ p.1 i j) (Icc (0 : ℝ) 1 ×ˢ boxSet 1) :=
    ((continuous_matrix_iff.mp hγ i j).comp continuous_fst).continuousOn
  have h2 : ContinuousOn (fun p : ℝ × R3 => g p.2 j) (Icc (0 : ℝ) 1 ×ˢ boxSet 1) :=
    ((continuous_apply j).comp_continuousOn hg).comp continuousOn_snd (fun p hp => hp.2)
  exact h1.mul h2

lemma mulVec_ne_zero_of_det_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : M.det ≠ 0)
    {v : R3} (hv : v ≠ 0) : M.mulVec v ≠ 0 := by
  intro h0
  apply hv
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have h1 := congr_arg (M⁻¹.mulVec) h0
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact h1

/-- Linear left-composition formula for `heinzDeg`. -/
lemma heinzDeg_linear_comp {U : Set R3} (hUo : IsOpen U) (hUsub : ∀ x ∈ U, ‖x‖ < 1)
    {g : R3 → R3} (hg : ContinuousOn g (boxSet 1)) {x0 : R3}
    (havoid : ∀ x ∈ frontier U, g x ≠ x0)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hdet : A.det ≠ 0) :
    heinzDeg U (fun x => A.mulVec (g x - x0)) 0 =
      (if 0 < A.det then (1 : ℝ) else -1) * heinzDeg U g x0 := by
  obtain ⟨γ, hγc, hγdet, hγ0, hγ1⟩ := gl3_path A hdet
  let g0 : R3 → R3 := fun x => g x - x0
  have hg0 : ContinuousOn g0 (boxSet 1) := hg.sub continuousOn_const
  have hav0 : ∀ x ∈ frontier U, g0 x ≠ 0 := fun x hx => sub_ne_zero.mpr (havoid x hx)
  let H : ℝ × R3 → R3 := fun p => (γ p.1).mulVec (g0 p.2)
  have hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ boxSet 1) := continuous_mulVec_prod hγc hg0
  have hHav : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H (t, x) ≠ 0 := fun t ht x hx =>
    mulVec_ne_zero_of_det_ne_zero (hγdet t ht) (hav0 x hx)
  have hhom := heinzDeg_homotopy hUo hUsub hH hHav
  have hH0 : (fun x => H (0, x)) = fun x => A.mulVec (g x - x0) := by ext x i; simp [H, g0, hγ0]
  rw [hH0] at hhom
  rw [hhom]
  by_cases hpos : 0 < A.det
  · rw [if_pos hpos, one_mul]
    have hH1 : (fun x => H (1, x)) = g0 := by ext x i; simp [H, hγ1, if_pos hpos]
    rw [hH1]
    exact heinzDeg_shift hUo hUsub hg havoid
  · rw [if_neg hpos]
    have hH1 : (fun x => H (1, x)) = fun x => neg0 (g0 x) := by
      ext x i
      dsimp only [H]
      rw [hγ1, if_neg hpos, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      match i with
      | 0 => simp [Dneg, neg0]
      | 1 => simp [Dneg, neg0]
      | 2 => simp [Dneg, neg0]
    rw [hH1, heinzDeg_neg0 hUo hUsub hg0 hav0, heinzDeg_shift hUo hUsub hg havoid]
    ring

/- ### Section 7: Kuhn PL Triangulation and Cubic Moment-Curve Perturbation -/

def cross3 (u v : R3) : R3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma dot3_cross3_left (u v : R3) : dot3 (cross3 u v) u = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_cross3_right (u v : R3) : dot3 (cross3 u v) v = 0 := by
  simp [dot3, cross3]; ring

lemma exists_nonzero_perp_one (u : R3) : ∃ n : R3, n ≠ 0 ∧ dot3 n u = 0 := by
  by_cases h01 : u 0 = 0 ∧ u 1 = 0
  · refine ⟨![1, 0, 0], ?_, by simp [dot3, h01.1]⟩
    intro h; have := congr_fun h 0; norm_num at this
  · refine ⟨![-u 1, u 0, 0], ?_, by simp [dot3]; ring⟩
    intro h; apply h01
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp at h0 h1
    exact ⟨h1, h0⟩

lemma col_proportional_of_cross3_eq_zero {u v : R3} (hu : u ≠ 0) (hc : cross3 u v = 0) :
    ∃ c : ℝ, ∀ i : Fin 3, v i = c * u i := by
  have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [cross3] using congr_fun hc 0
  have hc1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [cross3] using congr_fun hc 1
  have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [cross3] using congr_fun hc 2
  by_cases h0 : u 0 ≠ 0
  · refine ⟨v 0 / u 0, fun i => ?_⟩
    match i with
    | 0 => field_simp [h0]
    | 1 => field_simp [h0]; linarith
    | 2 => field_simp [h0]; linarith
  · push Not at h0
    by_cases h1 : u 1 ≠ 0
    · refine ⟨v 1 / u 1, fun i => ?_⟩
      match i with
      | 0 =>
        have hv0 : v 0 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul, zero_sub] at hc2; linarith)).resolve_left h1
        simp [h0, hv0]
      | 1 => field_simp [h1]
      | 2 => field_simp [h1]; linarith
    · push Not at h1
      have h2 : u 2 ≠ 0 := by
        intro h2; apply hu; ext i; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
      refine ⟨v 2 / u 2, fun i => ?_⟩
      match i with
      | 0 =>
        have hv0 : v 0 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul, sub_zero] at hc1; exact hc1)).resolve_left h2
        simp [h0, hv0]
      | 1 =>
        have hv1 : v 1 = 0 := (mul_eq_zero.mp (by rw [h1, zero_mul, zero_sub] at hc0; linarith)).resolve_left h2
        simp [h1, hv1]
      | 2 => field_simp [h2]

lemma exists_nonzero_perp_two (u v : R3) : ∃ n : R3, n ≠ 0 ∧ dot3 n u = 0 ∧ dot3 n v = 0 := by
  by_cases hc : cross3 u v ≠ 0
  · exact ⟨cross3 u v, hc, dot3_cross3_left u v, dot3_cross3_right u v⟩
  · push Not at hc
    by_cases hu : u = 0
    · obtain ⟨n, hn, hnv⟩ := exists_nonzero_perp_one v
      exact ⟨n, hn, by simp [hu, dot3], hnv⟩
    · obtain ⟨c, hcv⟩ := col_proportional_of_cross3_eq_zero hu hc
      obtain ⟨n, hn, hnu⟩ := exists_nonzero_perp_one u
      refine ⟨n, hn, hnu, ?_⟩
      have heq : dot3 n v = c * dot3 n u := by simp [dot3, hcv]; ring
      rw [heq, hnu, mul_zero]

lemma exists_nonzero_perp_of_det_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hdet : A.det = 0) :
    ∃ n : R3, n ≠ 0 ∧ ∀ j : Fin 3, dot3 n (fun i => A i j) = 0 := by
  let c0 : R3 := fun i => A i 0
  let c1 : R3 := fun i => A i 1
  let c2 : R3 := fun i => A i 2
  by_cases h01 : cross3 c0 c1 ≠ 0
  · refine ⟨cross3 c0 c1, h01, fun j => ?_⟩
    match j with
    | 0 => exact dot3_cross3_left c0 c1
    | 1 => exact dot3_cross3_right c0 c1
    | 2 =>
      have : dot3 (cross3 c0 c1) c2 = A.det := by
        simp [dot3, cross3, c0, c1, c2, Matrix.det_fin_three]; ring
      rw [this, hdet]
  · push Not at h01
    by_cases h02 : cross3 c0 c2 ≠ 0
    · refine ⟨cross3 c0 c2, h02, fun j => ?_⟩
      match j with
      | 0 => exact dot3_cross3_left c0 c2
      | 1 =>
        have : dot3 (cross3 c0 c2) c1 = -A.det := by
          simp [dot3, cross3, c0, c1, c2, Matrix.det_fin_three]; ring
        rw [this, hdet, neg_zero]
      | 2 => exact dot3_cross3_right c0 c2
    · push Not at h02
      by_cases h12 : cross3 c1 c2 ≠ 0
      · refine ⟨cross3 c1 c2, h12, fun j => ?_⟩
        match j with
        | 0 =>
          have : dot3 (cross3 c1 c2) c0 = A.det := by
            simp [dot3, cross3, c0, c1, c2, Matrix.det_fin_three]; ring
          rw [this, hdet]
        | 1 => exact dot3_cross3_left c1 c2
        | 2 => exact dot3_cross3_right c1 c2
      · push Not at h12
        by_cases hc0 : c0 ≠ 0
        · obtain ⟨k1, hk1⟩ := col_proportional_of_cross3_eq_zero hc0 h01
          obtain ⟨k2, hk2⟩ := col_proportional_of_cross3_eq_zero hc0 h02
          obtain ⟨n, hn, hnc0⟩ := exists_nonzero_perp_one c0
          refine ⟨n, hn, fun j => ?_⟩
          match j with
          | 0 => exact hnc0
          | 1 =>
            have : dot3 n c1 = k1 * dot3 n c0 := by simp [dot3, hk1]; ring
            rw [this, hnc0, mul_zero]
          | 2 =>
            have : dot3 n c2 = k2 * dot3 n c0 := by simp [dot3, hk2]; ring
            rw [this, hnc0, mul_zero]
        · push Not at hc0
          by_cases hc1 : c1 ≠ 0
          · obtain ⟨k2, hk2⟩ := col_proportional_of_cross3_eq_zero hc1 h12
            obtain ⟨n, hn, hnc1⟩ := exists_nonzero_perp_one c1
            refine ⟨n, hn, fun j => ?_⟩
            match j with
            | 0 => change dot3 n c0 = 0; simp [hc0, dot3]
            | 1 => exact hnc1
            | 2 =>
              have : dot3 n c2 = k2 * dot3 n c1 := by simp [dot3, hk2]; ring
              rw [this, hnc1, mul_zero]
          · push Not at hc1
            obtain ⟨n, hn, hnc2⟩ := exists_nonzero_perp_one c2
            refine ⟨n, hn, fun j => ?_⟩
            match j with
            | 0 => change dot3 n c0 = 0; simp [hc0, dot3]
            | 1 => change dot3 n c1 = 0; simp [hc1, dot3]
            | 2 => exact hnc2

lemma linear_roots_card_le_one {c d : ℝ} (hc : c ≠ 0) (S : Finset ℝ)
    (h : ∀ t ∈ S, c * t + d = 0) : S.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun t1 ht1 t2 ht2 => ?_
  have h1 := h t1 ht1
  have h2 := h t2 ht2
  have hsub : c * (t1 - t2) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with hc0 | hdiff
  · exact (hc hc0).elim
  · linarith

lemma quad_roots_card_le_two {b c d : ℝ} (hbc : b ≠ 0 ∨ c ≠ 0) (S : Finset ℝ)
    (h : ∀ t ∈ S, b * t ^ 2 + c * t + d = 0) : S.card ≤ 2 := by
  by_cases hb : b = 0
  · have hc : c ≠ 0 := hbc.resolve_left (not_not.mpr hb)
    exact le_trans (linear_roots_card_le_one hc S fun t ht => by simpa [hb] using h t ht) (by norm_num)
  · by_cases hne : S.Nonempty
    · obtain ⟨r, hr⟩ := hne
      have hsub : ∀ t ∈ S.erase r, b * t + (b * r + c) = 0 := fun t ht => by
        have hne_tr : t - r ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht).1
        have h1 := h t (Finset.mem_erase.mp ht).2
        have h2 := h r hr
        have hfac : (t - r) * (b * t + (b * r + c)) = 0 := by linarith [show (t - r) * (b * t + (b * r + c)) = (b * t ^ 2 + c * t + d) - (b * r ^ 2 + c * r + d) by ring]
        exact (mul_eq_zero.mp hfac).resolve_left hne_tr
      have hcard := linear_roots_card_le_one hb (S.erase r) hsub
      have hadd := Finset.card_erase_add_one hr
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; norm_num

lemma cubic_roots_card_le_three {a b c d : ℝ} (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (S : Finset ℝ)
    (h : ∀ t ∈ S, a * t ^ 3 + b * t ^ 2 + c * t + d = 0) : S.card ≤ 3 := by
  by_cases ha : a = 0
  · have hbc : b ≠ 0 ∨ c ≠ 0 := habc.resolve_left (not_not.mpr ha)
    exact le_trans (quad_roots_card_le_two hbc S fun t ht => by simpa [ha] using h t ht) (by norm_num)
  · by_cases hne : S.Nonempty
    · obtain ⟨r, hr⟩ := hne
      have hsub : ∀ t ∈ S.erase r, a * t ^ 2 + (a * r + b) * t + (a * r ^ 2 + b * r + c) = 0 := fun t ht => by
        have hne_tr : t - r ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht).1
        have h1 := h t (Finset.mem_erase.mp ht).2
        have h2 := h r hr
        have hfac : (t - r) * (a * t ^ 2 + (a * r + b) * t + (a * r ^ 2 + b * r + c)) = 0 := by
          linarith [show (t - r) * (a * t ^ 2 + (a * r + b) * t + (a * r ^ 2 + b * r + c)) =
            (a * t ^ 3 + b * t ^ 2 + c * t + d) - (a * r ^ 3 + b * r ^ 2 + c * r + d) by ring]
        exact (mul_eq_zero.mp hfac).resolve_left hne_tr
      have hcard := quad_roots_card_le_two (Or.inl ha) (S.erase r) hsub
      have hadd := Finset.card_erase_add_one hr
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; norm_num

lemma exists_moment_avoid {ι : Type*} (I : Finset ι) (n : ι → R3) (c : ι → ℝ)
    (hne : ∀ i ∈ I, n i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : R3, ‖v‖ < ε ∧ ∀ i ∈ I, dot3 (n i) v ≠ c i := by
  let δ := min (ε / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_1 : δ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  let M : ℕ := 3 * I.card + 1
  have hMr : (0 : ℝ) < M := by positivity
  let f : ℕ → ℝ := fun k => δ * ((k : ℝ) + 1) / (M : ℝ)
  have hfinj : Function.Injective f := fun k1 k2 heq => by
    dsimp [f] at heq
    have h1 : δ * ((k1 : ℝ) + 1) = δ * ((k2 : ℝ) + 1) := by
      have := congr_arg (· * (M : ℝ)) heq
      rwa [div_mul_cancel₀ _ hMr.ne', div_mul_cancel₀ _ hMr.ne'] at this
    have h2 : (k1 : ℝ) + 1 = (k2 : ℝ) + 1 := mul_left_cancel₀ hδpos.ne' h1
    exact_mod_cast (by linarith : (k1 : ℝ) = (k2 : ℝ))
  let S : Finset ℝ := (Finset.range M).image f
  have hScard : S.card = M := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range]
  let B : ι → Finset ℝ := fun i => S.filter (fun t => dot3 (n i) ![t, t ^ 2, t ^ 3] = c i)
  have hBcard : ∀ i ∈ I, (B i).card ≤ 3 := fun i hi => by
    have hnz : n i 2 ≠ 0 ∨ n i 1 ≠ 0 ∨ n i 0 ≠ 0 := by
      by_contra h; push Not at h
      apply hne i hi; ext j; match j with | 0 => exact h.2.2 | 1 => exact h.2.1 | 2 => exact h.1
    refine cubic_roots_card_le_three (a := n i 2) (b := n i 1) (c := n i 0) (d := -c i) hnz (B i) fun t ht => ?_
    have hmem := (Finset.mem_filter.mp ht).2
    simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmem
    linarith
  have hUcard : (I.biUnion B).card < S.card := by
    calc (I.biUnion B).card ≤ ∑ i ∈ I, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I, 3 := Finset.sum_le_sum hBcard
      _ = 3 * I.card := by simp [mul_comm]
      _ < M := by omega
      _ = S.card := hScard.symm
  obtain ⟨t, htS, htU⟩ := Finset.exists_mem_notMem_of_card_lt_card hUcard
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp htS
  have hk_lt : k < M := Finset.mem_range.mp hk
  have ht_pos : 0 < f k := by dsimp [f]; positivity
  have ht_le : f k ≤ δ := by
    dsimp [f]
    have hkm : ((k : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hk_lt
    rw [div_le_iff₀ hMr]; nlinarith
  refine ⟨![f k, (f k) ^ 2, (f k) ^ 3], ?_, ?_⟩
  · rw [pi_norm_lt_iff hε]; intro j
    rw [Real.norm_eq_abs]
    have ht1 : f k ≤ 1 := le_trans ht_le hδ_le_1
    have ht_lt : f k < ε := lt_of_le_of_lt ht_le hδ_lt_ε
    match j with
    | 0 => simp [abs_of_pos ht_pos, ht_lt]
    | 1 => simp [abs_of_pos (pow_pos ht_pos 2)]; nlinarith
    | 2 => simp [abs_of_pos (pow_pos ht_pos 3)]; nlinarith [sq_nonneg (f k)]
  · intro i hi hEq
    exact htU (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨htS, hEq⟩⟩)

lemma intervalIntegrable_const_on_Ioo {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ioo a b, f s = c) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hae : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioc a b), f s = c := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ s ∂MeasureTheory.volume, s ≠ b :=
      MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne] with s hsb hsIoc
    exact hf s ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsb⟩
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => c) (Ioc a b) MeasureTheory.volume :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ => c) (Icc a b)).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  exact hconst.congr_fun_ae (hae.mono fun _ h => h.symm)

lemma intervalIntegral_const_on_Ioo {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ioo a b, f s = c) :
    (∫ s in a..b, f s) = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hf]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

def kuhnInterp (M : ℕ) (F : R3 → R3) (x : R3) (i : Fin 3) : ℝ :=
  ∫ s in (0 : ℝ)..1, F (fun j => ((⌊(M : ℝ) * x j + s⌋ : ℤ) : ℝ) / (M : ℝ)) i

def kuhnVert (M : ℕ) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) (r : Fin 4) : R3 :=
  match r with
  | 0 => fun j => (k j : ℝ) / (M : ℝ)
  | 1 => fun j => ((k j + if j = σ 0 then 1 else 0 : ℤ) : ℝ) / (M : ℝ)
  | 2 => fun j => ((k j + if j = σ 0 ∨ j = σ 1 then 1 else 0 : ℤ) : ℝ) / (M : ℝ)
  | 3 => fun j => ((k j + 1 : ℤ) : ℝ) / (M : ℝ)

def kuhnSimplex (M : ℕ) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) : Set R3 :=
  { x : R3 |
    (∀ j : Fin 3, (k j : ℝ) ≤ (M : ℝ) * x j ∧ (M : ℝ) * x j ≤ (k j : ℝ) + 1) ∧
    (M : ℝ) * x (σ 2) - (k (σ 2) : ℝ) ≤ (M : ℝ) * x (σ 1) - (k (σ 1) : ℝ) ∧
    (M : ℝ) * x (σ 1) - (k (σ 1) : ℝ) ≤ (M : ℝ) * x (σ 0) - (k (σ 0) : ℝ) }

def kuhnOpenSimplex (M : ℕ) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) : Set R3 :=
  { x : R3 |
    0 < (M : ℝ) * x (σ 2) - (k (σ 2) : ℝ) ∧
    (M : ℝ) * x (σ 2) - (k (σ 2) : ℝ) < (M : ℝ) * x (σ 1) - (k (σ 1) : ℝ) ∧
    (M : ℝ) * x (σ 1) - (k (σ 1) : ℝ) < (M : ℝ) * x (σ 0) - (k (σ 0) : ℝ) ∧
    (M : ℝ) * x (σ 0) - (k (σ 0) : ℝ) < 1 }

lemma isClosed_kuhnSimplex (M : ℕ) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) :
    IsClosed (kuhnSimplex M k σ) := by
  have hc : ∀ j : Fin 3, Continuous (fun x : R3 => (M : ℝ) * x j - (k j : ℝ)) := fun j =>
    (continuous_const.mul (continuous_apply j)).sub continuous_const
  have h1 : IsClosed {x : R3 | ∀ j : Fin 3, (k j : ℝ) ≤ (M : ℝ) * x j ∧ (M : ℝ) * x j ≤ (k j : ℝ) + 1} := by
    have heq : {x : R3 | ∀ j : Fin 3, (k j : ℝ) ≤ (M : ℝ) * x j ∧ (M : ℝ) * x j ≤ (k j : ℝ) + 1} =
        ⋂ j : Fin 3, ({x : R3 | (k j : ℝ) ≤ (M : ℝ) * x j} ∩ {x : R3 | (M : ℝ) * x j ≤ (k j : ℝ) + 1}) := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun j => (isClosed_le continuous_const (continuous_const.mul (continuous_apply j))).inter
      (isClosed_le (continuous_const.mul (continuous_apply j)) continuous_const)
  exact h1.inter ((isClosed_le (hc (σ 2)) (hc (σ 1))).inter (isClosed_le (hc (σ 1)) (hc (σ 0))))

lemma isOpen_kuhnOpenSimplex (M : ℕ) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) :
    IsOpen (kuhnOpenSimplex M k σ) := by
  have hc : ∀ j : Fin 3, Continuous (fun x : R3 => (M : ℝ) * x j - (k j : ℝ)) := fun j =>
    (continuous_const.mul (continuous_apply j)).sub continuous_const
  exact (isOpen_lt continuous_const (hc (σ 2))).inter
    ((isOpen_lt (hc (σ 2)) (hc (σ 1))).inter
      ((isOpen_lt (hc (σ 1)) (hc (σ 0))).inter (isOpen_lt (hc (σ 0)) continuous_const)))

lemma kuhnOpenSimplex_subset (M : ℕ) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) :
    kuhnOpenSimplex M k σ ⊆ kuhnSimplex M k σ := by
  intro x ⟨h0, h1, h2, h3⟩
  refine ⟨fun j => ?_, h1.le, h2.le⟩
  have hσ : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
  rw [hσ]
  match σ.symm j with
  | 0 => constructor <;> linarith
  | 1 => constructor <;> linarith
  | 2 => constructor <;> linarith

def kuhnAffine (M : ℕ) (F : R3 → R3) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) (x : R3) : R3 :=
  let u0 := (M : ℝ) * x (σ 0) - (k (σ 0) : ℝ)
  let u1 := (M : ℝ) * x (σ 1) - (k (σ 1) : ℝ)
  let u2 := (M : ℝ) * x (σ 2) - (k (σ 2) : ℝ)
  (1 - u0) • F (kuhnVert M k σ 0) + (u0 - u1) • F (kuhnVert M k σ 1) +
  (u1 - u2) • F (kuhnVert M k σ 2) + u2 • F (kuhnVert M k σ 3)

lemma continuous_kuhnAffine (M : ℕ) (F : R3 → R3) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) :
    Continuous (kuhnAffine M F k σ) := by
  have hu : ∀ r : Fin 3, Continuous (fun x : R3 => (M : ℝ) * x (σ r) - (k (σ r) : ℝ)) := fun r =>
    (continuous_const.mul (continuous_apply (σ r))).sub continuous_const
  unfold kuhnAffine
  exact ((((continuous_const.sub (hu 0)).smul continuous_const).add
    (((hu 0).sub (hu 1)).smul continuous_const)).add
    (((hu 1).sub (hu 2)).smul continuous_const)).add ((hu 2).smul continuous_const)

def kuhnMat (M : ℕ) (F : R3 → R3) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    match σ.symm j with
    | 0 => (M : ℝ) * (F (kuhnVert M k σ 1) i - F (kuhnVert M k σ 0) i)
    | 1 => (M : ℝ) * (F (kuhnVert M k σ 2) i - F (kuhnVert M k σ 1) i)
    | 2 => (M : ℝ) * (F (kuhnVert M k σ 3) i - F (kuhnVert M k σ 2) i)

lemma kuhnAffine_sub (M : ℕ) (F : R3 → R3) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) (x y : R3) :
    kuhnAffine M F k σ x - kuhnAffine M F k σ y = (kuhnMat M F k σ).mulVec (x - y) := by
  ext i
  change kuhnAffine M F k σ x i - kuhnAffine M F k σ y i = ∑ j : Fin 3, kuhnMat M F k σ i j * (x j - y j)
  have hsum : ∑ j : Fin 3, kuhnMat M F k σ i j * (x j - y j) =
      ∑ r : Fin 3, kuhnMat M F k σ i (σ r) * (x (σ r) - y (σ r)) :=
    (Equiv.sum_comp σ (fun j => kuhnMat M F k σ i j * (x j - y j))).symm
  rw [hsum, Fin.sum_univ_three]
  have hm0 : kuhnMat M F k σ i (σ 0) = (M : ℝ) * (F (kuhnVert M k σ 1) i - F (kuhnVert M k σ 0) i) := by
    simp [kuhnMat]
  have hm1 : kuhnMat M F k σ i (σ 1) = (M : ℝ) * (F (kuhnVert M k σ 2) i - F (kuhnVert M k σ 1) i) := by
    simp [kuhnMat]
  have hm2 : kuhnMat M F k σ i (σ 2) = (M : ℝ) * (F (kuhnVert M k σ 3) i - F (kuhnVert M k σ 2) i) := by
    simp [kuhnMat]
  rw [hm0, hm1, hm2]
  simp only [kuhnAffine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma kuhnInterp_eq_affine {M : ℕ} {F : R3 → R3} {k : Fin 3 → ℤ} {σ : Equiv.Perm (Fin 3)}
    {x : R3} (hx : x ∈ kuhnSimplex M k σ) :
    kuhnInterp M F x = kuhnAffine M F k σ x := by
  rcases hx with ⟨hbox, h21, h10⟩
  set u0 := (M : ℝ) * x (σ 0) - (k (σ 0) : ℝ)
  set u1 := (M : ℝ) * x (σ 1) - (k (σ 1) : ℝ)
  set u2 := (M : ℝ) * x (σ 2) - (k (σ 2) : ℝ)
  have hu0_le : u0 ≤ 1 := by linarith [(hbox (σ 0)).2]
  have hu2_ge : 0 ≤ u2 := by linarith [(hbox (σ 2)).1]
  have ha0 : (0 : ℝ) ≤ 1 - u0 := by linarith
  have ha1 : 1 - u0 ≤ 1 - u1 := by linarith
  have ha2 : 1 - u1 ≤ 1 - u2 := by linarith
  have ha3 : 1 - u2 ≤ 1 := by linarith
  have hfloor : ∀ (j : Fin 3) (s : ℝ),
      (0 < s ∧ (M : ℝ) * x j - (k j : ℝ) + s < 1 → ⌊(M : ℝ) * x j + s⌋ = k j) ∧
      (1 < (M : ℝ) * x j - (k j : ℝ) + s ∧ s < 1 → ⌊(M : ℝ) * x j + s⌋ = k j + 1) := fun j s => by
    constructor
    · intro ⟨hs, hlt⟩
      rw [Int.floor_eq_iff]
      exact ⟨by linarith [(hbox j).1], by linarith⟩
    · intro ⟨hgt, hs⟩
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith [(hbox j).2]⟩
  have hσ_cases : ∀ j : Fin 3, j = σ 0 ∨ j = σ 1 ∨ j = σ 2 := fun j => by
    have h := (σ.apply_symm_apply j).symm
    match hidx : σ.symm j with
    | 0 => left; rwa [hidx] at h
    | 1 => right; left; rwa [hidx] at h
    | 2 => right; right; rwa [hidx] at h
  have hσ_ne01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have hσ_ne02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have hσ_ne12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  ext i
  let g : ℝ → ℝ := fun s => F (fun j => ((⌊(M : ℝ) * x j + s⌋ : ℤ) : ℝ) / (M : ℝ)) i
  have hg0 : ∀ s ∈ Ioo (0 : ℝ) (1 - u0), g s = F (kuhnVert M k σ 0) i := fun s ⟨hs1, hs2⟩ => by
    dsimp [g]; congr 1; ext j
    have hfl : ⌊(M : ℝ) * x j + s⌋ = k j := (hfloor j s).1 ⟨hs1, by
      rcases hσ_cases j with rfl | rfl | rfl <;> linarith⟩
    simp [kuhnVert, hfl]
  have hg1 : ∀ s ∈ Ioo (1 - u0) (1 - u1), g s = F (kuhnVert M k σ 1) i := fun s ⟨hs1, hs2⟩ => by
    dsimp [g]; congr 1; ext j
    rcases hσ_cases j with rfl | rfl | rfl
    · have hfl := (hfloor (σ 0) s).2 ⟨by linarith, by linarith⟩
      simp [kuhnVert, hfl]
    · have hfl := (hfloor (σ 1) s).1 ⟨by linarith, by linarith⟩
      simp [kuhnVert, hfl, hσ_ne01.symm]
    · have hfl := (hfloor (σ 2) s).1 ⟨by linarith, by linarith⟩
      simp [kuhnVert, hfl, hσ_ne02.symm]
  have hg2 : ∀ s ∈ Ioo (1 - u1) (1 - u2), g s = F (kuhnVert M k σ 2) i := fun s ⟨hs1, hs2⟩ => by
    dsimp [g]; congr 1; ext j
    rcases hσ_cases j with rfl | rfl | rfl
    · have hfl := (hfloor (σ 0) s).2 ⟨by linarith, by linarith⟩
      simp [kuhnVert, hfl]
    · have hfl := (hfloor (σ 1) s).2 ⟨by linarith, by linarith⟩
      simp [kuhnVert, hfl]
    · have hfl := (hfloor (σ 2) s).1 ⟨by linarith, by linarith⟩
      simp [kuhnVert, hfl, hσ_ne02.symm, hσ_ne12.symm]
  have hg3 : ∀ s ∈ Ioo (1 - u2) 1, g s = F (kuhnVert M k σ 3) i := fun s ⟨hs1, hs2⟩ => by
    dsimp [g]; congr 1; ext j
    have hfl : ⌊(M : ℝ) * x j + s⌋ = k j + 1 := (hfloor j s).2 ⟨by
      rcases hσ_cases j with rfl | rfl | rfl <;> linarith, hs2⟩
    simp [kuhnVert, hfl]
  have hi0 := intervalIntegrable_const_on_Ioo ha0 hg0
  have hi1 := intervalIntegrable_const_on_Ioo ha1 hg1
  have hi2 := intervalIntegrable_const_on_Ioo ha2 hg2
  have hi3 := intervalIntegrable_const_on_Ioo ha3 hg3
  have hs01 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) hi0 hi1
  have hs02 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) (hi0.trans hi1) hi2
  have hs03 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) ((hi0.trans hi1).trans hi2) hi3
  change (∫ s in (0 : ℝ)..1, g s) = kuhnAffine M F k σ x i
  rw [← hs03, ← hs02, ← hs01,
      intervalIntegral_const_on_Ioo ha0 hg0,
      intervalIntegral_const_on_Ioo ha1 hg1,
      intervalIntegral_const_on_Ioo ha2 hg2,
      intervalIntegral_const_on_Ioo ha3 hg3]
  simp only [kuhnAffine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma exists_perm_sort3 (u : R3) :
    ∃ σ : Equiv.Perm (Fin 3), u (σ 2) ≤ u (σ 1) ∧ u (σ 1) ≤ u (σ 0) := by
  by_cases h01 : u 1 ≤ u 0
  · by_cases h12 : u 2 ≤ u 1
    · exact ⟨1, by simpa using h12, by simpa using h01⟩
    · by_cases h02 : u 2 ≤ u 0
      · exact ⟨Equiv.swap 1 2, by simp; linarith, by simp [Equiv.swap_apply_def]; linarith⟩
      · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), ?_, ?_⟩ <;>
          simp [Equiv.trans_apply, Equiv.swap_apply_def] <;> linarith
  · by_cases h02 : u 2 ≤ u 0
    · exact ⟨Equiv.swap 0 1, by simp [Equiv.swap_apply_def]; linarith, by simp; linarith⟩
    · by_cases h12 : u 2 ≤ u 1
      · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), ?_, ?_⟩ <;>
          simp [Equiv.trans_apply, Equiv.swap_apply_def] <;> linarith
      · exact ⟨Equiv.swap 0 2, by simp [Equiv.swap_apply_def]; linarith, by simp [Equiv.swap_apply_def]; linarith⟩

def gridIdx (M : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)

lemma kuhnVert_mem_boxSet {M : ℕ} (hM : 0 < M) {k : Fin 3 → ℤ} (hk : k ∈ gridIdx M)
    (σ : Equiv.Perm (Fin 3)) (r : Fin 4) :
    kuhnVert M k σ r ∈ boxSet 1 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [mem_boxSet_iff]; intro j
  have hkj : -(M : ℤ) ≤ k j ∧ k j ≤ (M : ℤ) - 1 := by
    have := Fintype.mem_piFinset.mp hk j
    exact Finset.mem_Icc.mp this
  have hlo : -(M : ℝ) ≤ (k j : ℝ) := by exact_mod_cast hkj.1
  have hhi : (k j : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast hkj.2
  have hdiv : ∀ a : ℝ, -(M : ℝ) ≤ a → a ≤ (M : ℝ) → -1 ≤ a / (M : ℝ) ∧ a / (M : ℝ) ≤ 1 := fun a ha1 ha2 => by
    constructor
    · rw [le_div_iff₀ hMr]; linarith
    · rw [div_le_iff₀ hMr]; linarith
  match r with
  | 0 => exact hdiv (k j : ℝ) hlo (by linarith)
  | 1 =>
    dsimp [kuhnVert]; split_ifs
    · push_cast; exact hdiv ((k j : ℝ) + 1) (by linarith) (by linarith)
    · push_cast; rw [add_zero]; exact hdiv (k j : ℝ) hlo (by linarith)
  | 2 =>
    dsimp [kuhnVert]; split_ifs
    · push_cast; exact hdiv ((k j : ℝ) + 1) (by linarith) (by linarith)
    · push_cast; rw [add_zero]; exact hdiv (k j : ℝ) hlo (by linarith)
  | 3 =>
    dsimp [kuhnVert]; push_cast; exact hdiv ((k j : ℝ) + 1) (by linarith) (by linarith)

lemma kuhnSimplex_cover_boxSet {M : ℕ} (hM : 0 < M) {x : R3} (hx : x ∈ boxSet 1) :
    ∃ k ∈ gridIdx M, ∃ σ : Equiv.Perm (Fin 3), x ∈ kuhnSimplex M k σ := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let k : Fin 3 → ℤ := fun j => if x j = 1 then (M : ℤ) - 1 else ⌊(M : ℝ) * x j⌋
  have hk_mem : k ∈ gridIdx M := by
    rw [gridIdx, Fintype.mem_piFinset]; intro j
    rw [Finset.mem_Icc]
    have hj := mem_boxSet_iff.mp hx j
    dsimp only [k]; split_ifs with h1
    · omega
    · have hlt : x j < 1 := lt_of_le_of_ne hj.2 h1
      have hlo : ((-(M : ℤ) : ℤ) : ℝ) ≤ (M : ℝ) * x j := by push_cast; nlinarith
      have hhi : (M : ℝ) * x j < ((M : ℤ) : ℝ) := by push_cast; nlinarith
      have hfl_lt : ⌊(M : ℝ) * x j⌋ < (M : ℤ) := by
        by_contra hge; push Not at hge
        have h1 : ((M : ℤ) : ℝ) ≤ (⌊(M : ℝ) * x j⌋ : ℝ) := by exact_mod_cast hge
        linarith [Int.floor_le ((M : ℝ) * x j)]
      exact ⟨Int.le_floor.mpr hlo, by omega⟩
  have hbox : ∀ j : Fin 3, (k j : ℝ) ≤ (M : ℝ) * x j ∧ (M : ℝ) * x j ≤ (k j : ℝ) + 1 := fun j => by
    dsimp only [k]; split_ifs with h1
    · push_cast; rw [h1]; constructor <;> linarith
    · exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  obtain ⟨σ, h21, h10⟩ := exists_perm_sort3 (fun j => (M : ℝ) * x j - (k j : ℝ))
  exact ⟨k, hk_mem, σ, hbox, h21, h10⟩

lemma continuousOn_kuhnInterp {M : ℕ} (hM : 0 < M) (F : R3 → R3) :
    ContinuousOn (kuhnInterp M F) (boxSet 1) := by
  let P : Finset ((Fin 3 → ℤ) × Equiv.Perm (Fin 3)) := gridIdx M ×ˢ Finset.univ
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  let Bad := P.filter (fun p => x ∉ kuhnSimplex M p.1 p.2)
  let Good := P.filter (fun p => x ∈ kuhnSimplex M p.1 p.2)
  have hBad_closed : IsClosed (⋃ p ∈ Bad, kuhnSimplex M p.1 p.2) :=
    Bad.finite_toSet.isClosed_biUnion fun p _ => isClosed_kuhnSimplex M p.1 p.2
  have hx_notBad : x ∉ ⋃ p ∈ Bad, kuhnSimplex M p.1 p.2 := by
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro p hp; exact (Finset.mem_filter.mp hp).2
  obtain ⟨δ0, hδ0pos, hδ0⟩ := Metric.isOpen_iff.mp hBad_closed.isOpen_compl x hx_notBad
  have hGood_δ : ∀ p ∈ Good, ∃ δ > 0, ∀ y, dist y x < δ →
      dist (kuhnAffine M F p.1 p.2 y) (kuhnAffine M F p.1 p.2 x) < ε := fun p _ =>
    Metric.continuousAt_iff.mp (continuous_kuhnAffine M F p.1 p.2).continuousAt ε hε
  choose δp hδp_pos hδp using fun p : {p // p ∈ Good} => hGood_δ p.1 p.2
  let δ := min δ0 (Finset.univ.inf' (by
    obtain ⟨k, hk, σ, hxs⟩ := kuhnSimplex_cover_boxSet hM hx
    exact ⟨⟨(k, σ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩, hxs⟩⟩, Finset.mem_univ _⟩)
    (fun p : {p // p ∈ Good} => δp p))
  have hδpos : 0 < δ := lt_min hδ0pos ((Finset.lt_inf'_iff _).mpr fun p _ => hδp_pos p)
  refine ⟨δ, hδpos, fun y hy hdist => ?_⟩
  obtain ⟨k, hk, σ, hys⟩ := kuhnSimplex_cover_boxSet hM hy
  have hpP : (k, σ) ∈ P := Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩
  have hxs : x ∈ kuhnSimplex M k σ := by
    by_contra hnot
    have hmemBad : (k, σ) ∈ Bad := Finset.mem_filter.mpr ⟨hpP, hnot⟩
    have hyU : y ∉ ⋃ p ∈ Bad, kuhnSimplex M p.1 p.2 :=
      hδ0 (lt_of_lt_of_le hdist (min_le_left _ _))
    exact hyU (Set.mem_biUnion hmemBad hys)
  have hpGood : (k, σ) ∈ Good := Finset.mem_filter.mpr ⟨hpP, hxs⟩
  rw [kuhnInterp_eq_affine hys, kuhnInterp_eq_affine hxs]
  have hle_p : δ ≤ δp ⟨(k, σ), hpGood⟩ :=
    le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ _))
  exact hδp ⟨(k, σ), hpGood⟩ y (lt_of_lt_of_le hdist hle_p)

lemma kuhnInterp_approx {F : R3 → R3} (hF : ContinuousOn F (boxSet 1)) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ boxSet 1, ‖kuhnInterp M F x - F x‖ < η := by
  have hu := (isCompact_boxSet 1).uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := lt_trans (by positivity) hM
    exact_mod_cast this
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  refine ⟨M, hMpos, fun x hx => ?_⟩
  obtain ⟨k, hk, σ, hxs⟩ := kuhnSimplex_cover_boxSet hMpos hx
  rw [kuhnInterp_eq_affine hxs]
  rcases hxs with ⟨hbox, h21, h10⟩
  set u0 := (M : ℝ) * x (σ 0) - (k (σ 0) : ℝ)
  set u1 := (M : ℝ) * x (σ 1) - (k (σ 1) : ℝ)
  set u2 := (M : ℝ) * x (σ 2) - (k (σ 2) : ℝ)
  have hl0 : 0 ≤ 1 - u0 := by linarith [(hbox (σ 0)).2]
  have hl1 : 0 ≤ u0 - u1 := by linarith
  have hl2 : 0 ≤ u1 - u2 := by linarith
  have hl3 : 0 ≤ u2 := by linarith [(hbox (σ 2)).1]
  have hv_dist : ∀ r : Fin 4, ‖F (kuhnVert M k σ r) - F x‖ < η := fun r => by
    have hvr : dist (kuhnVert M k σ r) x < δ := by
      rw [dist_eq_norm, pi_norm_lt_iff hδpos]; intro j
      rw [Real.norm_eq_abs]
      have h1M : (1 : ℝ) / (M : ℝ) < δ := by
        rw [div_lt_iff₀ hMr]
        have := (div_lt_iff₀ hδpos).mp hM
        linarith
      have hkj := hbox j
      have hdiff : |(kuhnVert M k σ r) j - x j| ≤ 1 / (M : ℝ) := by
        rw [abs_le]
        have hcase : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
            -(1 / (M : ℝ)) ≤ ((k j : ℝ) + c) / (M : ℝ) - x j ∧ ((k j : ℝ) + c) / (M : ℝ) - x j ≤ 1 / (M : ℝ) := fun c hc0 hc1 => by
          constructor
          · have h1 : -(1 : ℝ) ≤ (k j : ℝ) + c - (M : ℝ) * x j := by linarith
            have h2 := (div_le_div_iff_of_pos_right hMr).mpr h1
            have heq : ((k j : ℝ) + c - (M : ℝ) * x j) / (M : ℝ) = ((k j : ℝ) + c) / (M : ℝ) - x j := by
              field_simp [hMr.ne']
            have hneg : -(1 : ℝ) / (M : ℝ) = -(1 / (M : ℝ)) := neg_div (M : ℝ) 1
            linarith
          · have : (k j : ℝ) + c - (M : ℝ) * x j ≤ 1 := by linarith
            have := (div_le_div_iff_of_pos_right hMr).mpr this
            have heq : ((k j : ℝ) + c - (M : ℝ) * x j) / (M : ℝ) = ((k j : ℝ) + c) / (M : ℝ) - x j := by
              field_simp [hMr.ne']
            linarith
        match r with
        | 0 => simpa [kuhnVert] using hcase 0 le_rfl zero_le_one
        | 1 =>
          dsimp [kuhnVert]; split_ifs
          · push_cast; exact hcase 1 zero_le_one le_rfl
          · push_cast; simpa using hcase 0 le_rfl zero_le_one
        | 2 =>
          dsimp [kuhnVert]; split_ifs
          · push_cast; exact hcase 1 zero_le_one le_rfl
          · push_cast; simpa using hcase 0 le_rfl zero_le_one
        | 3 => dsimp [kuhnVert]; push_cast; exact hcase 1 zero_le_one le_rfl
      exact lt_of_le_of_lt hdiff h1M
    simpa [dist_eq_norm] using hδ (kuhnVert M k σ r) (kuhnVert_mem_boxSet hMpos hk σ r) x hx hvr
  have hcomb : kuhnAffine M F k σ x - F x =
      (1 - u0) • (F (kuhnVert M k σ 0) - F x) + (u0 - u1) • (F (kuhnVert M k σ 1) - F x) +
      (u1 - u2) • (F (kuhnVert M k σ 2) - F x) + u2 • (F (kuhnVert M k σ 3) - F x) := by
    ext i; simp only [kuhnAffine, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcomb]
  have hlt_max : max (max ‖F (kuhnVert M k σ 0) - F x‖ ‖F (kuhnVert M k σ 1) - F x‖)
      (max ‖F (kuhnVert M k σ 2) - F x‖ ‖F (kuhnVert M k σ 3) - F x‖) < η :=
    max_lt (max_lt (hv_dist 0) (hv_dist 1)) (max_lt (hv_dist 2) (hv_dist 3))
  set m := max (max ‖F (kuhnVert M k σ 0) - F x‖ ‖F (kuhnVert M k σ 1) - F x‖)
      (max ‖F (kuhnVert M k σ 2) - F x‖ ‖F (kuhnVert M k σ 3) - F x‖)
  have hm0 : ‖F (kuhnVert M k σ 0) - F x‖ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm1 : ‖F (kuhnVert M k σ 1) - F x‖ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm2 : ‖F (kuhnVert M k σ 2) - F x‖ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm3 : ‖F (kuhnVert M k σ 3) - F x‖ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  calc ‖(1 - u0) • (F (kuhnVert M k σ 0) - F x) + (u0 - u1) • (F (kuhnVert M k σ 1) - F x) +
        (u1 - u2) • (F (kuhnVert M k σ 2) - F x) + u2 • (F (kuhnVert M k σ 3) - F x)‖
      ≤ ‖(1 - u0) • (F (kuhnVert M k σ 0) - F x)‖ + ‖(u0 - u1) • (F (kuhnVert M k σ 1) - F x)‖ +
        ‖(u1 - u2) • (F (kuhnVert M k σ 2) - F x)‖ + ‖u2 • (F (kuhnVert M k σ 3) - F x)‖ := by
        linarith [norm_add_le ((1 - u0) • (F (kuhnVert M k σ 0) - F x) + (u0 - u1) • (F (kuhnVert M k σ 1) - F x) +
            (u1 - u2) • (F (kuhnVert M k σ 2) - F x)) (u2 • (F (kuhnVert M k σ 3) - F x)),
          norm_add_le ((1 - u0) • (F (kuhnVert M k σ 0) - F x) + (u0 - u1) • (F (kuhnVert M k σ 1) - F x))
            ((u1 - u2) • (F (kuhnVert M k σ 2) - F x)),
          norm_add_le ((1 - u0) • (F (kuhnVert M k σ 0) - F x)) ((u0 - u1) • (F (kuhnVert M k σ 1) - F x))]
    _ = (1 - u0) * ‖F (kuhnVert M k σ 0) - F x‖ + (u0 - u1) * ‖F (kuhnVert M k σ 1) - F x‖ +
        (u1 - u2) * ‖F (kuhnVert M k σ 2) - F x‖ + u2 * ‖F (kuhnVert M k σ 3) - F x‖ := by
        rw [norm_smul, norm_smul, norm_smul, norm_smul,
            Real.norm_of_nonneg hl0, Real.norm_of_nonneg hl1, Real.norm_of_nonneg hl2, Real.norm_of_nonneg hl3]
    _ ≤ (1 - u0) * m + (u0 - u1) * m + (u1 - u2) * m + u2 * m := by
        linarith [mul_le_mul_of_nonneg_left hm0 hl0, mul_le_mul_of_nonneg_left hm1 hl1,
          mul_le_mul_of_nonneg_left hm2 hl2, mul_le_mul_of_nonneg_left hm3 hl3]
    _ = m := by ring
    _ < η := hlt_max

/-- PL perturbation on `boxSet 1`: approximates `F` within `η` with finitely many non-degenerate
invertible-affine zeros, all lying in open Kuhn simplices. -/
lemma exists_pl_perturbation {F : R3 → R3} (hF : ContinuousOn F (boxSet 1))
    {η : ℝ} (hη : 0 < η) :
    ∃ h : R3 → R3,
      ContinuousOn h (boxSet 1) ∧
      (∀ x ∈ boxSet 1, ‖h x - F x‖ < η) ∧
      Set.Finite {x ∈ boxSet 1 | h x = 0} ∧
      (∀ z ∈ boxSet 1, h z = 0 →
        ∃ r > 0, ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧
          ∀ x ∈ Metric.ball z r, h x = A.mulVec (x - z)) := by
  obtain ⟨M, hMpos, hMapprox⟩ := kuhnInterp_approx hF (show 0 < η / 2 by linarith)
  let P : Finset ((Fin 3 → ℤ) × Equiv.Perm (Fin 3)) := gridIdx M ×ˢ Finset.univ
  -- For each simplex p = (k, σ) and each of the 4 faces r : Fin 4, pick a nonzero normal to the face image
  have hface_norm : ∀ (p : (Fin 3 → ℤ) × Equiv.Perm (Fin 3)) (r : Fin 4),
      ∃ n : R3, ∃ c : ℝ, n ≠ 0 ∧
        ∀ x ∈ kuhnSimplex M p.1 p.2,
          (match r with
           | 0 => (M : ℝ) * x (p.2 0) - (p.1 (p.2 0) : ℝ) = 1
           | 1 => (M : ℝ) * x (p.2 0) - (p.1 (p.2 0) : ℝ) = (M : ℝ) * x (p.2 1) - (p.1 (p.2 1) : ℝ)
           | 2 => (M : ℝ) * x (p.2 1) - (p.1 (p.2 1) : ℝ) = (M : ℝ) * x (p.2 2) - (p.1 (p.2 2) : ℝ)
           | 3 => (M : ℝ) * x (p.2 2) - (p.1 (p.2 2) : ℝ) = 0) →
          dot3 n (kuhnAffine M F p.1 p.2 x) = c := by
    intro ⟨k, σ⟩ r
    let y0 := F (kuhnVert M k σ 0)
    let y1 := F (kuhnVert M k σ 1)
    let y2 := F (kuhnVert M k σ 2)
    let y3 := F (kuhnVert M k σ 3)
    match r with
    | 0 =>
      obtain ⟨n, hn, h1, h2⟩ := exists_nonzero_perp_two (y2 - y1) (y3 - y1)
      refine ⟨n, dot3 n y1, hn, fun x _ hEq => ?_⟩
      have hlin : dot3 n (kuhnAffine M F k σ x) - dot3 n y1 =
          ((M : ℝ) * x (σ 1) - (k (σ 1) : ℝ) - ((M : ℝ) * x (σ 2) - (k (σ 2) : ℝ))) * dot3 n (y2 - y1) +
          ((M : ℝ) * x (σ 2) - (k (σ 2) : ℝ)) * dot3 n (y3 - y1) +
          (1 - ((M : ℝ) * x (σ 0) - (k (σ 0) : ℝ))) * dot3 n (y0 - y1) := by
        simp only [dot3, kuhnAffine, y0, y1, y2, y3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, h2, hEq] at hlin; linarith
    | 1 =>
      obtain ⟨n, hn, h1, h2⟩ := exists_nonzero_perp_two (y2 - y0) (y3 - y0)
      refine ⟨n, dot3 n y0, hn, fun x _ hEq => ?_⟩
      have hlin : dot3 n (kuhnAffine M F k σ x) - dot3 n y0 =
          ((M : ℝ) * x (σ 0) - (k (σ 0) : ℝ) - ((M : ℝ) * x (σ 1) - (k (σ 1) : ℝ))) * dot3 n (y1 - y0) +
          ((M : ℝ) * x (σ 1) - (k (σ 1) : ℝ) - ((M : ℝ) * x (σ 2) - (k (σ 2) : ℝ))) * dot3 n (y2 - y0) +
          ((M : ℝ) * x (σ 2) - (k (σ 2) : ℝ)) * dot3 n (y3 - y0) := by
        simp only [dot3, kuhnAffine, y0, y1, y2, y3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, h2, hEq] at hlin; linarith
    | 2 =>
      obtain ⟨n, hn, h1, h2⟩ := exists_nonzero_perp_two (y1 - y0) (y3 - y0)
      refine ⟨n, dot3 n y0, hn, fun x _ hEq => ?_⟩
      have hlin : dot3 n (kuhnAffine M F k σ x) - dot3 n y0 =
          ((M : ℝ) * x (σ 0) - (k (σ 0) : ℝ) - ((M : ℝ) * x (σ 1) - (k (σ 1) : ℝ))) * dot3 n (y1 - y0) +
          ((M : ℝ) * x (σ 1) - (k (σ 1) : ℝ) - ((M : ℝ) * x (σ 2) - (k (σ 2) : ℝ))) * dot3 n (y2 - y0) +
          ((M : ℝ) * x (σ 2) - (k (σ 2) : ℝ)) * dot3 n (y3 - y0) := by
        simp only [dot3, kuhnAffine, y0, y1, y2, y3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, h2, hEq] at hlin; linarith
    | 3 =>
      obtain ⟨n, hn, h1, h2⟩ := exists_nonzero_perp_two (y1 - y0) (y2 - y0)
      refine ⟨n, dot3 n y0, hn, fun x _ hEq => ?_⟩
      have hlin : dot3 n (kuhnAffine M F k σ x) - dot3 n y0 =
          ((M : ℝ) * x (σ 0) - (k (σ 0) : ℝ) - ((M : ℝ) * x (σ 1) - (k (σ 1) : ℝ))) * dot3 n (y1 - y0) +
          ((M : ℝ) * x (σ 1) - (k (σ 1) : ℝ) - ((M : ℝ) * x (σ 2) - (k (σ 2) : ℝ))) * dot3 n (y2 - y0) +
          ((M : ℝ) * x (σ 2) - (k (σ 2) : ℝ)) * dot3 n (y3 - y0) := by
        simp only [dot3, kuhnAffine, y0, y1, y2, y3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, h2, hEq] at hlin; linarith
  -- For each degenerate simplex (det = 0), pick a nonzero normal to its entire affine image
  have hdeg_norm : ∀ p : (Fin 3 → ℤ) × Equiv.Perm (Fin 3),
      ∃ n : R3, ∃ c : ℝ, n ≠ 0 ∧
        ((kuhnMat M F p.1 p.2).det = 0 → ∀ x : R3, dot3 n (kuhnAffine M F p.1 p.2 x) = c) := by
    intro ⟨k, σ⟩
    by_cases hd : (kuhnMat M F k σ).det = 0
    · obtain ⟨n, hn, hperp⟩ := exists_nonzero_perp_of_det_zero hd
      refine ⟨n, dot3 n (kuhnAffine M F k σ 0), hn, fun _ x => ?_⟩
      have hsub := kuhnAffine_sub M F k σ x 0
      rw [sub_zero] at hsub
      have hdot : dot3 n (kuhnAffine M F k σ x) - dot3 n (kuhnAffine M F k σ 0) =
          dot3 n ((kuhnMat M F k σ).mulVec x) := by
        have := congr_arg (dot3 n) hsub
        simp only [dot3, Pi.sub_apply] at this ⊢; linarith
      have hzero : dot3 n ((kuhnMat M F k σ).mulVec x) =
          x 0 * dot3 n (fun i => kuhnMat M F k σ i 0) +
          x 1 * dot3 n (fun i => kuhnMat M F k σ i 1) +
          x 2 * dot3 n (fun i => kuhnMat M F k σ i 2) := by
        simp [dot3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [hperp 0, hperp 1, hperp 2] at hzero
      linarith
    · refine ⟨![1, 0, 0], 0, fun h => by have := congr_fun h 0; norm_num at this, fun h0 => (hd h0).elim⟩
  choose nf cf hnf_ne hface_eq using hface_norm
  choose nd cd hnd_ne hdeg_eq using hdeg_norm
  let I : Finset (((Fin 3 → ℤ) × Equiv.Perm (Fin 3)) × Option (Fin 4)) := P ×ˢ Finset.univ
  let nAll : (((Fin 3 → ℤ) × Equiv.Perm (Fin 3)) × Option (Fin 4)) → R3 := fun q =>
    match q.2 with | some r => nf q.1 r | none => nd q.1
  let cAll : (((Fin 3 → ℤ) × Equiv.Perm (Fin 3)) × Option (Fin 4)) → ℝ := fun q =>
    match q.2 with | some r => cf q.1 r | none => cd q.1
  have hnAll_ne : ∀ q ∈ I, nAll q ≠ 0 := by
    intro q _
    cases hq : q.2 with
    | none => simp [nAll, hq]; exact hnd_ne q.1
    | some r => simp [nAll, hq]; exact hnf_ne q.1 r
  obtain ⟨v, hv_norm, hv_avoid⟩ := exists_moment_avoid I nAll cAll hnAll_ne (show 0 < η / 2 by linarith)
  let h : R3 → R3 := fun x => kuhnInterp M F x - v
  have hcell : ∀ z ∈ boxSet 1, h z = 0 →
      ∃ p ∈ P, z ∈ kuhnOpenSimplex M p.1 p.2 ∧ (kuhnMat M F p.1 p.2).det ≠ 0 := by
    intro z hz hzh
    obtain ⟨k, hk, σ, hzs⟩ := kuhnSimplex_cover_boxSet hMpos hz
    have hpP : (k, σ) ∈ P := Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩
    have haff : kuhnAffine M F k σ z = v := by
      have h1 : kuhnInterp M F z = v := sub_eq_zero.mp hzh
      rwa [kuhnInterp_eq_affine hzs] at h1
    rcases hzs with ⟨hbox, h21, h10⟩
    have hlt0 : (M : ℝ) * z (σ 0) - (k (σ 0) : ℝ) < 1 := lt_of_le_of_ne (by linarith [(hbox (σ 0)).2]) fun hEq => by
      have hc := hface_eq (k, σ) 0 z ⟨hbox, h21, h10⟩ hEq
      rw [haff] at hc
      exact hv_avoid ((k, σ), some 0) (Finset.mem_product.mpr ⟨hpP, Finset.mem_univ _⟩) hc
    have hlt1 : (M : ℝ) * z (σ 1) - (k (σ 1) : ℝ) < (M : ℝ) * z (σ 0) - (k (σ 0) : ℝ) := lt_of_le_of_ne h10 fun hEq => by
      have hc := hface_eq (k, σ) 1 z ⟨hbox, h21, h10⟩ hEq.symm
      rw [haff] at hc
      exact hv_avoid ((k, σ), some 1) (Finset.mem_product.mpr ⟨hpP, Finset.mem_univ _⟩) hc
    have hlt2 : (M : ℝ) * z (σ 2) - (k (σ 2) : ℝ) < (M : ℝ) * z (σ 1) - (k (σ 1) : ℝ) := lt_of_le_of_ne h21 fun hEq => by
      have hc := hface_eq (k, σ) 2 z ⟨hbox, h21, h10⟩ hEq.symm
      rw [haff] at hc
      exact hv_avoid ((k, σ), some 2) (Finset.mem_product.mpr ⟨hpP, Finset.mem_univ _⟩) hc
    have hlt3 : 0 < (M : ℝ) * z (σ 2) - (k (σ 2) : ℝ) := lt_of_le_of_ne (by linarith [(hbox (σ 2)).1]) fun hEq => by
      have hc := hface_eq (k, σ) 3 z ⟨hbox, h21, h10⟩ hEq.symm
      rw [haff] at hc
      exact hv_avoid ((k, σ), some 3) (Finset.mem_product.mpr ⟨hpP, Finset.mem_univ _⟩) hc
    have hdet : (kuhnMat M F k σ).det ≠ 0 := fun h0 => by
      have hc := hdeg_eq (k, σ) h0 z
      rw [haff] at hc
      exact hv_avoid ((k, σ), none) (Finset.mem_product.mpr ⟨hpP, Finset.mem_univ _⟩) hc
    exact ⟨(k, σ), hpP, ⟨hlt3, hlt2, hlt1, hlt0⟩, hdet⟩
  refine ⟨h, (continuousOn_kuhnInterp hMpos F).sub continuousOn_const, ?_, ?_, ?_⟩
  · intro x hx
    have h1 := hMapprox x hx
    have hdiff : h x - F x = (kuhnInterp M F x - F x) - v := by dsimp [h]; abel
    rw [hdiff]
    linarith [norm_sub_le (kuhnInterp M F x - F x) v]
  · -- At most one zero per simplex p ∈ P
    have hsub : {x ∈ boxSet 1 | h x = 0} ⊆ ⋃ p ∈ P, {x ∈ kuhnSimplex M p.1 p.2 | h x = 0 ∧ (kuhnMat M F p.1 p.2).det ≠ 0} := by
      intro z ⟨hz, hzh⟩
      obtain ⟨p, hpP, hzopen, hdet⟩ := hcell z hz hzh
      exact Set.mem_biUnion hpP ⟨kuhnOpenSimplex_subset M p.1 p.2 hzopen, hzh, hdet⟩
    refine Set.Finite.subset (P.finite_toSet.biUnion fun p _ => ?_) hsub
    refine Set.Subsingleton.finite fun x ⟨hxs, hxh, hdet⟩ y ⟨hys, hyh, _⟩ => ?_
    have hdiff : kuhnAffine M F p.1 p.2 x - kuhnAffine M F p.1 p.2 y = 0 := by
      rw [← kuhnInterp_eq_affine hxs, ← kuhnInterp_eq_affine hys]
      have hx1 : kuhnInterp M F x = v := sub_eq_zero.mp hxh
      have hy1 : kuhnInterp M F y = v := sub_eq_zero.mp hyh
      rw [hx1, hy1, sub_self]
    rw [kuhnAffine_sub] at hdiff
    by_contra hne
    exact mulVec_ne_zero_of_det_ne_zero hdet (sub_ne_zero.mpr hne) hdiff
  · intro z hz hzh
    obtain ⟨⟨k, σ⟩, _, hzopen, hdet⟩ := hcell z hz hzh
    obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp (isOpen_kuhnOpenSimplex M k σ) z hzopen
    refine ⟨r, hrpos, kuhnMat M F k σ, hdet, fun x hx => ?_⟩
    have hxs := kuhnOpenSimplex_subset M k σ (hrball hx)
    have hzs := kuhnOpenSimplex_subset M k σ hzopen
    have heq : h x = h x - h z := by rw [hzh, sub_zero]
    rw [heq]
    have hsub : h x - h z = kuhnInterp M F x - kuhnInterp M F z := by dsimp [h]; abel
    rw [hsub, kuhnInterp_eq_affine hxs, kuhnInterp_eq_affine hzs, kuhnAffine_sub]

/- ### Section 8: Equivariant Free-Orbit Perturbation and Orbit-Sum Divisibility -/

lemma exists_cutoff_compact_open {L V : Set R3} (hLc : IsCompact L) (hVo : IsOpen V)
    (hLV : L ⊆ V) (hVc : Vᶜ.Nonempty) :
    ∃ χ : R3 → ℝ, Continuous χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ L, χ x = 1) ∧ (∀ x ∉ V, χ x = 0) := by
  by_cases hLne : L.Nonempty
  · let dL : R3 → ℝ := fun x => Metric.infDist x L
    let dV : R3 → ℝ := fun x => Metric.infDist x Vᶜ
    have hdL_c : Continuous dL := Metric.continuous_infDist_pt L
    have hdV_c : Continuous dV := Metric.continuous_infDist_pt Vᶜ
    have hden_pos : ∀ x : R3, 0 < dV x + dL x := fun x => by
      by_cases hxV : x ∈ V
      · have h1 : 0 < dV x := (hVo.isClosed_compl.notMem_iff_infDist_pos hVc).mp (by simpa using hxV)
        have h2 : 0 ≤ dL x := Metric.infDist_nonneg
        linarith
      · have hxL : x ∉ L := fun h => hxV (hLV h)
        have h1 : 0 ≤ dV x := Metric.infDist_nonneg
        have h2 : 0 < dL x := (hLc.isClosed.notMem_iff_infDist_pos hLne).mp hxL
        linarith
    refine ⟨fun x => dV x / (dV x + dL x), hdV_c.div (hdV_c.add hdL_c) fun x => (hden_pos x).ne', ?_, ?_, ?_⟩
    · intro x
      have h1 : 0 ≤ dV x := Metric.infDist_nonneg
      have h2 : 0 ≤ dL x := Metric.infDist_nonneg
      have hd := hden_pos x
      exact ⟨div_nonneg h1 hd.le, (div_le_one hd).mpr (by linarith)⟩
    · intro x hxL
      have h0 : dL x = 0 := Metric.infDist_zero_of_mem hxL
      have hd := hden_pos x
      dsimp only; rw [h0, add_zero, div_self (by linarith)]
    · intro x hxV
      have h0 : dV x = 0 := Metric.infDist_zero_of_mem hxV
      dsimp only; rw [h0, zero_div]
  · rw [Set.not_nonempty_iff_eq_empty] at hLne
    exact ⟨fun _ => 0, continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ hx => by simp [hLne] at hx, fun _ _ => rfl⟩

lemma fi_mod_period {p : ℕ} (_hp : 0 < p) {Fi : ℕ → R3 → R3} {S : Set R3}
    (_hSinv : ∀ x ∈ S, ∀ i, Fi i x ∈ S)
    (hper : ∀ x ∈ S, ∀ i, Fi (i + p) x = Fi i x)
    {x : R3} (hx : x ∈ S) (n : ℕ) : Fi n x = Fi (n % p) x := by
  have hmul : ∀ q r : ℕ, Fi (r + p * q) x = Fi r x := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have heq : r + p * (q + 1) = (r + p * q) + p := by ring
      rw [heq, hper x hx, ih r]
  have hdiv : n = n % p + p * (n / p) := by
    have := Nat.div_add_mod n p
    linarith
  conv_lhs => rw [hdiv]
  exact hmul (n / p) (n % p)

lemma dvd_sum_of_free_orbit {p : ℕ} (hp : 0 < p) {Fi : ℕ → R3 → R3} {σ : R3 → ℤ}
    {Z : Finset R3}
    (h0 : ∀ x ∈ Z, Fi 0 x = x)
    (hadd : ∀ x ∈ Z, ∀ i j, Fi i (Fi j x) = Fi (i + j) x)
    (hper : ∀ x ∈ Z, ∀ i, Fi (i + p) x = Fi i x)
    (hZinv : ∀ x ∈ Z, ∀ i, Fi i x ∈ Z)
    (hfree : ∀ x ∈ Z, ∀ i < p, ∀ j < p, Fi i x = Fi j x → i = j)
    (hσ : ∀ x ∈ Z, ∀ i, σ (Fi i x) = σ x) :
    ∃ m : ℤ, ∑ z ∈ Z, σ z = (p : ℤ) * m := by
  suffices h : ∀ n : ℕ, ∀ Z : Finset R3, Z.card ≤ n →
      (∀ x ∈ Z, Fi 0 x = x) →
      (∀ x ∈ Z, ∀ i j, Fi i (Fi j x) = Fi (i + j) x) →
      (∀ x ∈ Z, ∀ i, Fi (i + p) x = Fi i x) →
      (∀ x ∈ Z, ∀ i, Fi i x ∈ Z) →
      (∀ x ∈ Z, ∀ i < p, ∀ j < p, Fi i x = Fi j x → i = j) →
      (∀ x ∈ Z, ∀ i, σ (Fi i x) = σ x) →
      ∃ m : ℤ, ∑ z ∈ Z, σ z = (p : ℤ) * m from
    h Z.card Z le_rfl h0 hadd hper hZinv hfree hσ
  intro n
  induction n with
  | zero =>
    intro Z hcard _ _ _ _ _ _
    have hZ0 : Z = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hZ0; exact ⟨0, by simp⟩
  | succ n ih =>
    intro Z hcard h0 hadd hper hZinv hfree hσ
    by_cases hne : Z.Nonempty
    · obtain ⟨z0, hz0⟩ := hne
      let Orb : Finset R3 := (Finset.range p).image (fun i => Fi i z0)
      have hOrb_sub : Orb ⊆ Z := by
        intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact hZinv z0 hz0 i
      have hOrb_sum : ∑ z ∈ Orb, σ z = (p : ℤ) * σ z0 := by
        rw [Finset.sum_image (fun i hi j hj heq =>
          hfree z0 hz0 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq)]
        have hconst : ∀ i ∈ Finset.range p, σ (Fi i z0) = σ z0 := fun i _ => hσ z0 hz0 i
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hz0_Orb : z0 ∈ Orb := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, h0 z0 hz0⟩
      let Z' : Finset R3 := Z \ Orb
      have hZ'_card : Z'.card ≤ n := by
        have hlt : Z'.card < Z.card := by
          have hsub : Z' ⊂ Z := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.sdiff_subset, fun hEq => (Finset.mem_sdiff.mp (hEq ▸ hz0)).2 hz0_Orb⟩
          exact Finset.card_lt_card hsub
        omega
      have hZ'_inv : ∀ x ∈ Z', ∀ i, Fi i x ∈ Z' := by
        intro x hx i
        rcases Finset.mem_sdiff.mp hx with ⟨hxZ, hxO⟩
        refine Finset.mem_sdiff.mpr ⟨hZinv x hxZ i, fun hiO => hxO ?_⟩
        obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hiO
        have hmod_x : Fi i x = Fi (i % p) x :=
          fi_mod_period hp (S := (Z : Set R3)) hZinv hper hxZ i
        let j := p - i % p
        have hsum_eq : Fi j (Fi (i % p) x) = Fi j (Fi k z0) := by rw [← hmod_x, ← heq]
        rw [hadd x hxZ, hadd z0 hz0] at hsum_eq
        have hj_add : j + i % p = 0 + p := by
          have := Nat.mod_lt i hp
          omega
        rw [hj_add, hper x hxZ, h0 x hxZ] at hsum_eq
        rw [hsum_eq, fi_mod_period hp (S := (Z : Set R3)) hZinv hper hz0 (j + k)]
        exact Finset.mem_image.mpr ⟨(j + k) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩
      have hsub_Z : ∀ x ∈ Z', x ∈ Z := fun x hx => (Finset.mem_sdiff.mp hx).1
      obtain ⟨m', hm'⟩ := ih Z' hZ'_card (fun x hx => h0 x (hsub_Z x hx))
        (fun x hx => hadd x (hsub_Z x hx)) (fun x hx => hper x (hsub_Z x hx))
        hZ'_inv (fun x hx => hfree x (hsub_Z x hx)) (fun x hx => hσ x (hsub_Z x hx))
      refine ⟨σ z0 + m', ?_⟩
      have hunion : Orb ∪ Z' = Z := Finset.union_sdiff_of_subset hOrb_sub
      have hdisj : Disjoint Orb Z' := disjoint_sdiff_self_right
      rw [← hunion, Finset.sum_union hdisj, hOrb_sum, hm']
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨0, by simp⟩

lemma fi_inv_right {p : ℕ} (_hp : 0 < p) {Fi : ℕ → R3 → R3} {W : Set R3}
    (_hW_inv : ∀ x ∈ W, ∀ i, Fi i x ∈ W)
    (h0 : ∀ x ∈ W, Fi 0 x = x)
    (hadd : ∀ x ∈ W, ∀ i j, Fi i (Fi j x) = Fi (i + j) x)
    (hper : ∀ x ∈ W, ∀ i, Fi (i + p) x = Fi i x)
    {x : R3} (hx : x ∈ W) {i : ℕ} (hi : i < p) :
    Fi (p - i) (Fi i x) = x := by
  rw [hadd x hx, show p - i + i = 0 + p by omega, hper x hx, h0 x hx]

lemma fi_inv_left {p : ℕ} (_hp : 0 < p) {Fi : ℕ → R3 → R3} {W : Set R3}
    (_hW_inv : ∀ x ∈ W, ∀ i, Fi i x ∈ W)
    (h0 : ∀ x ∈ W, Fi 0 x = x)
    (hadd : ∀ x ∈ W, ∀ i j, Fi i (Fi j x) = Fi (i + j) x)
    (hper : ∀ x ∈ W, ∀ i, Fi (i + p) x = Fi i x)
    {x : R3} (hx : x ∈ W) {i : ℕ} (hi : i < p) :
    Fi i (Fi (p - i) x) = x := by
  rw [hadd x hx, show i + (p - i) = 0 + p by omega, hper x hx, h0 x hx]

lemma isOpen_fi_image {p : ℕ} (hp : 0 < p) {Fi : ℕ → R3 → R3} {W U : Set R3}
    (hFi_cont : ∀ i, Continuous (Fi i)) (hWo : IsOpen W)
    (hW_inv : ∀ x ∈ W, ∀ i, Fi i x ∈ W)
    (h0 : ∀ x ∈ W, Fi 0 x = x)
    (hadd : ∀ x ∈ W, ∀ i j, Fi i (Fi j x) = Fi (i + j) x)
    (hper : ∀ x ∈ W, ∀ i, Fi (i + p) x = Fi i x)
    (hUo : IsOpen U) (hUW : U ⊆ W) {i : ℕ} (hi : i < p) :
    IsOpen (Fi i '' U) := by
  have heq : Fi i '' U = W ∩ Fi (p - i) ⁻¹' U := by
    ext y; constructor
    · rintro ⟨x, hxU, rfl⟩
      refine ⟨hW_inv x (hUW hxU) i, ?_⟩
      change Fi (p - i) (Fi i x) ∈ U
      rwa [fi_inv_right hp hW_inv h0 hadd hper (hUW hxU) hi]
    · rintro ⟨hyW, hyU⟩
      exact ⟨Fi (p - i) y, hyU, fi_inv_left hp hW_inv h0 hadd hper hyW hi⟩
  rw [heq]
  exact hWo.inter (hUo.preimage (hFi_cont (p - i)))

/-- Equivariant free-orbit PL perturbation of `fbar` on `W` inside `closure Q = boxSet (2/5)`. -/
lemma exists_equivariant_perturbation {p : ℕ} (hp : p.Prime)
    {Fi : ℕ → R3 → R3} (hFi_cont : ∀ i, Continuous (Fi i))
    {W : Set R3} (hWo : IsOpen W) (hWsub : ∀ x ∈ W, ‖x‖ < 26 / 100)
    (hW_inv : ∀ x ∈ W, ∀ i, Fi i x ∈ W)
    (h0 : ∀ x ∈ W, Fi 0 x = x)
    (hadd : ∀ x ∈ W, ∀ i j, Fi i (Fi j x) = Fi (i + j) x)
    (hper : ∀ x ∈ W, ∀ i, Fi (i + p) x = Fi i x)
    (hfree : ∀ x ∈ W, ∀ i < p, ∀ j < p, Fi i x = Fi j x → i = j)
    {fbar : R3 → R3} (hfbar_cont : Continuous fbar)
    (hfbar_inv : ∀ x ∈ W, ∀ i, fbar (Fi i x) = fbar x)
    (hfbar_zeros : ∀ x ∈ boxSet (2 / 5 : ℝ), fbar x = 0 → x ∈ W) :
    ∃ F : R3 → R3, ∃ Z : Finset R3, ∃ σ : R3 → ℤ,
      ContinuousOn F (boxSet 1) ∧
      (∀ x ∈ boxSet 1, x ∉ W → F x = fbar x) ∧
      (∀ x ∈ boxSet (2 / 5 : ℝ), F x = 0 ↔ x ∈ Z) ∧
      (∀ z ∈ Z, z ∈ W) ∧
      (∀ z ∈ Z, ∀ i, Fi i z ∈ Z) ∧
      (∀ z ∈ Z, ∀ i, σ (Fi i z) = σ z) ∧
      (∀ z ∈ Z, ∃ ρ > 0, ∃ l < p, ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
        A.det ≠ 0 ∧ (if 0 < A.det then (1 : ℤ) else -1) = σ z ∧
        Metric.ball z ρ ⊆ W ∧ ∀ x ∈ Metric.ball z ρ, F x = A.mulVec (Fi l x - Fi l z)) := by
  have hp0 : 0 < p := hp.pos
  have hW_box1 : ∀ x ∈ W, x ∈ boxSet 1 := fun x hx =>
    (mem_boxSet_iff_norm zero_le_one).mpr (by linarith [hWsub x hx])
  -- Step 1: Compact zero set K0 ⊆ W and finite free-orbit ball cover
  let K0 : Set R3 := {x ∈ boxSet (2 / 5 : ℝ) | fbar x = 0}
  have hK0_comp : IsCompact K0 :=
    (isCompact_boxSet (2 / 5 : ℝ)).of_isClosed_subset
      ((isCompact_boxSet (2 / 5 : ℝ)).isClosed.inter (isClosed_singleton.preimage hfbar_cont))
      (fun _ hx => hx.1)
  have hchart : ∀ x ∈ K0, ∃ r > 0,
      Metric.closedBall x (2 * r) ⊆ W ∧
      ∀ i < p, ∀ j < p, i ≠ j →
        Disjoint (Fi i '' Metric.closedBall x (2 * r)) (Fi j '' Metric.closedBall x (2 * r)) := by
    intro x hx
    have hxW : x ∈ W := hfbar_zeros x hx.1 hx.2
    obtain ⟨r0, hr0pos, hr0⟩ := Metric.isOpen_iff.mp hWo x hxW
    have hpair : ∀ q : Fin p × Fin p, ∃ δ > 0,
        q.1 ≠ q.2 → Disjoint (Fi q.1.val '' Metric.closedBall x δ) (Fi q.2.val '' Metric.closedBall x δ) := by
      intro ⟨i, j⟩
      by_cases hij : i = j
      · exact ⟨1, zero_lt_one, fun h => (h hij).elim⟩
      · have hne : Fi i.val x ≠ Fi j.val x := fun hEq => hij (Fin.ext (hfree x hxW i.val i.isLt j.val j.isLt hEq))
        let d := dist (Fi i.val x) (Fi j.val x)
        have hdpos : 0 < d := dist_pos.mpr hne
        obtain ⟨δ1, hδ1p, hδ1⟩ := Metric.continuousAt_iff.mp (hFi_cont i.val).continuousAt (d / 3) (by linarith)
        obtain ⟨δ2, hδ2p, hδ2⟩ := Metric.continuousAt_iff.mp (hFi_cont j.val).continuousAt (d / 3) (by linarith)
        refine ⟨min δ1 δ2 / 2, by positivity, fun _ => Set.disjoint_left.mpr ?_⟩
        rintro y ⟨u1, hu1, rfl⟩ ⟨u2, hu2, hEq⟩
        have h1 : dist (Fi i.val u1) (Fi i.val x) < d / 3 :=
          hδ1 (lt_of_le_of_lt (Metric.mem_closedBall.mp hu1) (by linarith [min_le_left δ1 δ2]))
        have h2 : dist (Fi j.val u2) (Fi j.val x) < d / 3 :=
          hδ2 (lt_of_le_of_lt (Metric.mem_closedBall.mp hu2) (by linarith [min_le_right δ1 δ2]))
        rw [← hEq] at h1
        have htri := dist_triangle (Fi i.val x) (Fi j.val u2) (Fi j.val x)
        rw [dist_comm (Fi i.val x) (Fi j.val u2)] at htri
        linarith
    choose δq hδqp hδq using hpair
    have huniv_ne : (Finset.univ : Finset (Fin p × Fin p)).Nonempty :=
      ⟨(⟨0, hp0⟩, ⟨0, hp0⟩), Finset.mem_univ _⟩
    let δmin := (Finset.univ : Finset (Fin p × Fin p)).inf' huniv_ne δq
    have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff huniv_ne).mpr fun q _ => hδqp q
    let r := min (r0 / 4) (δmin / 4)
    have hrpos : 0 < r := lt_min (by linarith) (by linarith)
    refine ⟨r, hrpos, ?_, ?_⟩
    · intro y hy
      exact hr0 (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith [min_le_left (r0 / 4) (δmin / 4)]))
    · intro i hi j hj hij
      let q : Fin p × Fin p := (⟨i, hi⟩, ⟨j, hj⟩)
      have hle : 2 * r ≤ δq q := by
        have h1 : 2 * r ≤ δmin / 2 := by linarith [min_le_right (r0 / 4) (δmin / 4)]
        have h2 : δmin ≤ δq q := Finset.inf'_le δq (Finset.mem_univ q)
        linarith
      exact (hδq q (fun h => hij (congr_arg Fin.val h))).mono
        (Set.image_mono (Metric.closedBall_subset_closedBall hle))
        (Set.image_mono (Metric.closedBall_subset_closedBall hle))
  choose rx hrx_pos hrx_W hrx_disj using fun x : {x // x ∈ K0} => hchart x.1 x.2
  have hcov : K0 ⊆ ⋃ x : {x // x ∈ K0}, Metric.ball x.1 (rx x) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrx_pos ⟨x, hx⟩)⟩
  obtain ⟨tfin, htfin⟩ := hK0_comp.elim_finite_subcover (fun x : {x // x ∈ K0} => Metric.ball x.1 (rx x))
    (fun _ => isOpen_ball) hcov
  -- Convert finite subcover to an indexed list Fin m
  let m := tfin.card
  let efin : Fin m ≃ tfin := (Fintype.equivFinOfCardEq (Fintype.card_coe tfin)).symm
  let centers : Fin m → R3 := fun j => (efin j).1.1
  let radii : Fin m → ℝ := fun j => rx (efin j).1
  have hradii_pos : ∀ j : Fin m, 0 < radii j := fun j => hrx_pos (efin j).1
  have hchart_W : ∀ j : Fin m, Metric.closedBall (centers j) (2 * radii j) ⊆ W := fun j => hrx_W (efin j).1
  have hchart_disj : ∀ j : Fin m, ∀ i1 < p, ∀ i2 < p, i1 ≠ i2 →
      Disjoint (Fi i1 '' Metric.closedBall (centers j) (2 * radii j))
               (Fi i2 '' Metric.closedBall (centers j) (2 * radii j)) :=
    fun j => hrx_disj (efin j).1
  have hK0_cov : K0 ⊆ ⋃ j : Fin m, Metric.ball (centers j) (radii j) := by
    intro x hx
    have hmem := htfin hx
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨y, hy, hxy⟩ := hmem
    exact Set.mem_iUnion.mpr ⟨efin.symm ⟨y, hy⟩, by simpa [centers, radii] using hxy⟩
  -- Margin outside the open cover of K0 inside boxSet (2/5)
  let Kout : Set R3 := boxSet (2 / 5 : ℝ) \ ⋃ j : Fin m, Metric.ball (centers j) (radii j)
  have hKout_comp : IsCompact Kout :=
    (isCompact_boxSet (2 / 5 : ℝ)).of_isClosed_subset
      ((isCompact_boxSet (2 / 5 : ℝ)).isClosed.inter (isOpen_iUnion fun _ => isOpen_ball).isClosed_compl)
      Set.sdiff_subset
  obtain ⟨m_out, hm_out_pos, hm_out⟩ : ∃ m_out > 0, ∀ x ∈ Kout, m_out ≤ ‖fbar x‖ := by
    by_cases hne : Kout.Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := hKout_comp.exists_isMinOn hne hfbar_cont.norm.continuousOn
      have hne0 : fbar x0 ≠ 0 := fun hEq => hx0.2 (hK0_cov ⟨hx0.1, hEq⟩)
      exact ⟨‖fbar x0‖, norm_pos_iff.mpr hne0, fun x hx => hmin hx⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
  let stepBud : ℝ := m_out / (2 * ((m : ℝ) + 1))
  have hstepBud_pos : 0 < stepBud := by dsimp [stepBud]; positivity
  -- Saturated compact set after k charts
  let S : ℕ → Set R3 := fun k =>
    ⋃ j : Fin m, if j.val < k then ⋃ i ∈ Finset.range p, Fi i '' Metric.closedBall (centers j) (radii j) else ∅
  have hS_sub_W : ∀ k, S k ⊆ W := by
    intro k x hx
    rw [Set.mem_iUnion] at hx; obtain ⟨j, hj⟩ := hx
    by_cases hjk : j.val < k
    · rw [if_pos hjk, Set.mem_iUnion₂] at hj
      obtain ⟨i, _, u, hu, rfl⟩ := hj
      exact hW_inv u (hchart_W j (Metric.closedBall_subset_closedBall (by linarith [hradii_pos j]) hu)) i
    · rw [if_neg hjk] at hj; exact hj.elim
  have hS_comp : ∀ k, IsCompact (S k) := fun k => by
    refine isCompact_iUnion fun j => ?_
    by_cases hjk : j.val < k
    · rw [if_pos hjk]
      exact (Finset.range p).isCompact_biUnion fun i _ =>
        (isCompact_closedBall (centers j) (radii j)).image (hFi_cont i)
    · rw [if_neg hjk]; exact isCompact_empty
  have hS_inv : ∀ k, ∀ x ∈ S k, ∀ t : ℕ, Fi t x ∈ S k := by
    intro k x hx t
    rw [Set.mem_iUnion] at hx ⊢; obtain ⟨j, hj⟩ := hx
    refine ⟨j, ?_⟩
    by_cases hjk : j.val < k
    · rw [if_pos hjk] at hj ⊢
      rw [Set.mem_iUnion₂] at hj ⊢
      obtain ⟨i, _, u, hu, rfl⟩ := hj
      have huW : u ∈ W := hchart_W j (Metric.closedBall_subset_closedBall (by linarith [hradii_pos j]) hu)
      refine ⟨(t + i) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp0), u, hu, ?_⟩
      rw [hadd u huW, fi_mod_period hp0 hW_inv hper huW (t + i)]
    · rw [if_neg hjk] at hj; exact hj.elim
  -- Step 2: Inductive perturbation across k = 0 .. m
  have hind : ∀ k : ℕ, k ≤ m →
      ∃ F : R3 → R3, ∃ Z : Finset R3, ∃ σ : R3 → ℤ,
        ContinuousOn F (boxSet 1) ∧
        (∀ x ∈ boxSet 1, x ∉ W → F x = fbar x) ∧
        (∀ x ∈ boxSet 1, ‖F x - fbar x‖ ≤ (k : ℝ) * stepBud) ∧
        (∀ x ∈ W, ∀ i, F (Fi i x) = F x) ∧
        (∀ z ∈ Z, z ∈ S k) ∧
        (∀ x ∈ S k, F x = 0 ↔ x ∈ Z) ∧
        (∀ z ∈ Z, ∀ i, Fi i z ∈ Z) ∧
        (∀ z ∈ Z, ∀ i, σ (Fi i z) = σ z) ∧
        (∀ z ∈ Z, ∃ ρ > 0, ∃ l < p, ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
          A.det ≠ 0 ∧ (if 0 < A.det then (1 : ℤ) else -1) = σ z ∧
          Metric.ball z ρ ⊆ W ∧ ∀ x ∈ Metric.ball z ρ, F x = A.mulVec (Fi l x - Fi l z)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fbar, ∅, fun _ => 1, hfbar_cont.continuousOn, fun _ _ _ => rfl,
        fun _ _ => by simp, hfbar_inv, by simp, ?_, by simp, by simp, by simp⟩
      intro x hx; rw [Set.mem_iUnion] at hx; obtain ⟨j, hj⟩ := hx
      simp at hj
    | succ k ih =>
      intro hkm
      obtain ⟨F, Z, σ, hFc, hFout, hFbud, hFinv, hZS, hZiff, hZinv, hσinv, hZloc⟩ := ih (by omega)
      let j0 : Fin m := ⟨k, hkm⟩
      let c := centers j0
      let r := radii j0
      have hrp : 0 < r := hradii_pos j0
      have hU2_W : Metric.closedBall c (2 * r) ⊆ W := hchart_W j0
      have hU2_disj := hchart_disj j0
      -- Extract local invertible-affine data for each z ∈ Z
      choose ρz hρz_pos lz hlz_lt Az hAz_det hAz_sgn hBz_W hFz_lin using fun z : {z // z ∈ Z} => hZloc z.1 z.2
      -- Choose orbit-compatible nested radii δz for each z ∈ Z
      have hδz_ex : ∀ z : {z // z ∈ Z}, ∃ δ > 0,
          Metric.closedBall z.1 (4 * δ) ⊆ Metric.ball z.1 (ρz z) ∧
          ∀ i < p, Fi i '' Metric.closedBall z.1 (4 * δ) ⊆ Metric.ball (Fi i z.1) (ρz ⟨Fi i z.1, hZinv z.1 z.2 i⟩ / 2) := by
        intro z
        have hi_ex : ∀ i : Fin p, ∃ δ > 0,
            Fi i.val '' Metric.closedBall z.1 (4 * δ) ⊆ Metric.ball (Fi i.val z.1) (ρz ⟨Fi i.val z.1, hZinv z.1 z.2 i.val⟩ / 2) := by
          intro i
          have hr_pos : 0 < ρz ⟨Fi i.val z.1, hZinv z.1 z.2 i.val⟩ / 2 := by linarith [hρz_pos ⟨Fi i.val z.1, hZinv z.1 z.2 i.val⟩]
          obtain ⟨δi, hδip, hδi⟩ := Metric.continuousAt_iff.mp (hFi_cont i.val).continuousAt _ hr_pos
          refine ⟨δi / 5, by linarith, ?_⟩
          rintro y ⟨u, hu, rfl⟩
          exact Metric.mem_ball.mpr (hδi (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (by linarith)))
        choose δi hδip hδi using hi_ex
        have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp0⟩, Finset.mem_univ _⟩
        let δ := min (ρz z / 5) (Finset.univ.inf' hne δi)
        have hδp : 0 < δ := lt_min (by linarith [hρz_pos z]) ((Finset.lt_inf'_iff hne).mpr fun i _ => hδip i)
        refine ⟨δ, hδp, ?_, fun i hi => ?_⟩
        · intro x hx
          exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith [min_le_left (ρz z / 5) (Finset.univ.inf' hne δi), hρz_pos z]))
        · have hle : 4 * δ ≤ 4 * δi ⟨i, hi⟩ := by
            have h1 : δ ≤ Finset.univ.inf' hne δi := min_le_right _ _
            have h2 : Finset.univ.inf' hne δi ≤ δi ⟨i, hi⟩ := Finset.inf'_le δi (Finset.mem_univ (⟨i, hi⟩ : Fin p))
            linarith
          exact (Set.image_mono (Metric.closedBall_subset_closedBall hle)).trans (hδi ⟨i, hi⟩)
      choose δz hδz_pos hδz_ball hδz_sub using hδz_ex
      have hδz_W : ∀ z : {z // z ∈ Z}, Metric.closedBall z.1 (4 * δz z) ⊆ W := fun z =>
        (hδz_ball z).trans (hBz_W z)
      -- 3 nested Fi-invariant neighborhoods around Z
      let O1 : Set R3 := ⋃ z : {z // z ∈ Z}, ⋃ i ∈ Finset.range p, Fi i '' Metric.ball z.1 (δz z)
      let C1 : Set R3 := ⋃ z : {z // z ∈ Z}, ⋃ i ∈ Finset.range p, Fi i '' Metric.closedBall z.1 (δz z)
      let O2 : Set R3 := ⋃ z : {z // z ∈ Z}, ⋃ i ∈ Finset.range p, Fi i '' Metric.ball z.1 (2 * δz z)
      let C2 : Set R3 := ⋃ z : {z // z ∈ Z}, ⋃ i ∈ Finset.range p, Fi i '' Metric.closedBall z.1 (2 * δz z)
      let C3 : Set R3 := ⋃ z : {z // z ∈ Z}, ⋃ i ∈ Finset.range p, Fi i '' Metric.closedBall z.1 (3 * δz z)
      have hO1_open : IsOpen O1 := isOpen_iUnion fun z => isOpen_biUnion fun i hi =>
        isOpen_fi_image hp0 hFi_cont hWo hW_inv h0 hadd hper isOpen_ball
          ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hδz_pos z]))).trans (hδz_W z))
          (Finset.mem_range.mp hi)
      have hO2_open : IsOpen O2 := isOpen_iUnion fun z => isOpen_biUnion fun i hi =>
        isOpen_fi_image hp0 hFi_cont hWo hW_inv h0 hadd hper isOpen_ball
          ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hδz_pos z]))).trans (hδz_W z))
          (Finset.mem_range.mp hi)
      have hC1_comp : IsCompact C1 := isCompact_iUnion fun z => (Finset.range p).isCompact_biUnion fun i _ =>
        (isCompact_closedBall z.1 (δz z)).image (hFi_cont i)
      have hC2_comp : IsCompact C2 := isCompact_iUnion fun z => (Finset.range p).isCompact_biUnion fun i _ =>
        (isCompact_closedBall z.1 (2 * δz z)).image (hFi_cont i)
      have hC3_comp : IsCompact C3 := isCompact_iUnion fun z => (Finset.range p).isCompact_biUnion fun i _ =>
        (isCompact_closedBall z.1 (3 * δz z)).image (hFi_cont i)
      have hO1_C1 : O1 ⊆ C1 := Set.iUnion_mono fun z => Set.iUnion₂_mono fun i _ =>
        Set.image_mono Metric.ball_subset_closedBall
      have hC1_O2 : C1 ⊆ O2 := Set.iUnion_mono fun z => Set.iUnion₂_mono fun i _ =>
        Set.image_mono (Metric.closedBall_subset_ball (by linarith [hδz_pos z]))
      have hO2_C2 : O2 ⊆ C2 := Set.iUnion_mono fun z => Set.iUnion₂_mono fun i _ =>
        Set.image_mono Metric.ball_subset_closedBall
      have hC2_C3 : C2 ⊆ C3 := Set.iUnion_mono fun z => Set.iUnion₂_mono fun i _ =>
        Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hδz_pos z]))
      have hC3_W : C3 ⊆ W := by
        intro x hx
        rw [Set.mem_iUnion] at hx; obtain ⟨z, hz⟩ := hx
        rw [Set.mem_iUnion₂] at hz; obtain ⟨i, _, u, hu, rfl⟩ := hz
        exact hW_inv u (hδz_W z (Metric.closedBall_subset_closedBall (by linarith [hδz_pos z]) hu)) i
      have hZ_O1 : ∀ z ∈ Z, z ∈ O1 := fun z hz => by
        rw [Set.mem_iUnion]; refine ⟨⟨z, hz⟩, ?_⟩
        rw [Set.mem_iUnion₂]; refine ⟨0, Finset.mem_range.mpr hp0, z, Metric.mem_ball_self (hδz_pos ⟨z, hz⟩), ?_⟩
        exact h0 z (hS_sub_W k (hZS z hz))
      have hO1_inv : ∀ x ∈ O1, ∀ t : ℕ, Fi t x ∈ O1 := fun x hx t => by
        rw [Set.mem_iUnion] at hx ⊢; obtain ⟨z, hz⟩ := hx; refine ⟨z, ?_⟩
        rw [Set.mem_iUnion₂] at hz ⊢; obtain ⟨i, _, u, hu, rfl⟩ := hz
        have huW : u ∈ W := hδz_W z (Metric.closedBall_subset_closedBall (by linarith [hδz_pos z]) (Metric.ball_subset_closedBall hu))
        refine ⟨(t + i) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp0), u, hu, ?_⟩
        rw [hadd u huW, fi_mod_period hp0 hW_inv hper huW (t + i)]
      have hC2_inv : ∀ x ∈ C2, ∀ t : ℕ, Fi t x ∈ C2 := fun x hx t => by
        rw [Set.mem_iUnion] at hx ⊢; obtain ⟨z, hz⟩ := hx; refine ⟨z, ?_⟩
        rw [Set.mem_iUnion₂] at hz ⊢; obtain ⟨i, _, u, hu, rfl⟩ := hz
        have huW : u ∈ W := hδz_W z (Metric.closedBall_subset_closedBall (by linarith [hδz_pos z]) hu)
        refine ⟨(t + i) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp0), u, hu, ?_⟩
        rw [hadd u huW, fi_mod_period hp0 hW_inv hper huW (t + i)]
      have hC3_inv : ∀ x ∈ C3, ∀ t : ℕ, Fi t x ∈ C3 := fun x hx t => by
        rw [Set.mem_iUnion] at hx ⊢; obtain ⟨z, hz⟩ := hx; refine ⟨z, ?_⟩
        rw [Set.mem_iUnion₂] at hz ⊢; obtain ⟨i, _, u, hu, rfl⟩ := hz
        have huW : u ∈ W := hδz_W z (Metric.closedBall_subset_closedBall (by linarith [hδz_pos z]) hu)
        refine ⟨(t + i) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp0), u, hu, ?_⟩
        rw [hadd u huW, fi_mod_period hp0 hW_inv hper huW (t + i)]
      have hC3_zero : ∀ x ∈ C3, F x = 0 → x ∈ Z := by
        intro x hx hFx
        rw [Set.mem_iUnion] at hx; obtain ⟨z, hz⟩ := hx
        rw [Set.mem_iUnion₂] at hz; obtain ⟨i, hi, u, hu, rfl⟩ := hz
        have hi_lt : i < p := Finset.mem_range.mp hi
        let w : {w // w ∈ Z} := ⟨Fi i z.1, hZinv z.1 z.2 i⟩
        have hmem_ball : Fi i u ∈ Metric.ball w.1 (ρz w) :=
          Metric.ball_subset_ball (by linarith [hρz_pos w])
            (hδz_sub z i hi_lt ⟨u, Metric.closedBall_subset_closedBall (by linarith [hδz_pos z]) hu, rfl⟩)
        have hlin := hFz_lin w (Fi i u) hmem_ball
        rw [hFx] at hlin
        have hdiff0 : Fi (lz w) (Fi i u) - Fi (lz w) w.1 = 0 := by
          by_contra hne
          exact mulVec_ne_zero_of_det_ne_zero (hAz_det w) hne hlin.symm
        have heq_l : Fi (lz w) (Fi i u) = Fi (lz w) w.1 := sub_eq_zero.mp hdiff0
        have hxW : Fi i u ∈ W := hBz_W w hmem_ball
        have hwW : w.1 ∈ W := hS_sub_W k (hZS w.1 w.2)
        have heq : Fi i u = w.1 := by
          have := congr_arg (Fi (p - lz w)) heq_l
          rwa [fi_inv_right hp0 hW_inv h0 hadd hper hxW (hlz_lt w),
               fi_inv_right hp0 hW_inv h0 hadd hper hwW (hlz_lt w)] at this
        rw [heq]; exact w.2
      -- Margin of F on compact (S k ∪ C3) \ O1
      let Mset : Set R3 := (S k ∪ C3) \ O1
      have hMset_comp : IsCompact Mset :=
        ((hS_comp k).union hC3_comp).of_isClosed_subset
          ((((hS_comp k).union hC3_comp).isClosed).inter hO1_open.isClosed_compl) Set.sdiff_subset
      have hMset_W : Mset ⊆ W := fun x hx => hx.1.elim (fun h => hS_sub_W k h) (fun h => hC3_W h)
      have hMset_nz : ∀ x ∈ Mset, F x ≠ 0 := fun x ⟨hxU, hxO1⟩ hFx => by
        have hxZ : x ∈ Z := hxU.elim (fun h => (hZiff x h).mp hFx) (fun h => hC3_zero x h hFx)
        exact hxO1 (hZ_O1 x hxZ)
      obtain ⟨m_bar, hm_bar_pos, hm_bar⟩ : ∃ m_bar > 0, ∀ x ∈ Mset, m_bar ≤ ‖F x‖ := by
        by_cases hne : Mset.Nonempty
        · have hc : ContinuousOn (fun x => ‖F x‖) Mset :=
            (hFc.mono (fun x hx => hW_box1 x (hMset_W hx))).norm
          obtain ⟨x0, hx0, hmin⟩ := hMset_comp.exists_isMinOn hne hc
          exact ⟨‖F x0‖, norm_pos_iff.mpr (hMset_nz x0 hx0), fun x hx => hmin hx⟩
        · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
      let η := min stepBud (m_bar / 2)
      have hηpos : 0 < η := lt_min hstepBud_pos (by linarith)
      -- Cutoff χ: 1 on L = closedBall c (5/4 r) \ O2, 0 outside V = ball c (3/2 r) \ C1
      let L : Set R3 := Metric.closedBall c (5 / 4 * r) \ O2
      let V : Set R3 := Metric.ball c (3 / 2 * r) \ C1
      have hL_comp : IsCompact L :=
        (isCompact_closedBall c (5 / 4 * r)).of_isClosed_subset
          ((isCompact_closedBall c (5 / 4 * r)).isClosed.inter hO2_open.isClosed_compl) Set.sdiff_subset
      have hV_open : IsOpen V := isOpen_ball.sdiff hC1_comp.isClosed
      have hLV : L ⊆ V := fun x ⟨hx1, hx2⟩ =>
        ⟨Metric.closedBall_subset_ball (by linarith) hx1, fun hC1 => hx2 (hC1_O2 hC1)⟩
      have hVc_ne : Vᶜ.Nonempty := by
        refine ⟨c + ![2 * r, 0, 0], fun hV => ?_⟩
        have hdist : dist (c + ![2 * r, 0, 0]) c < 3 / 2 * r := Metric.mem_ball.mp hV.1
        rw [dist_eq_norm, add_sub_cancel_left] at hdist
        have hge : 2 * r ≤ ‖(![2 * r, 0, 0] : R3)‖ := by
          have := norm_le_pi_norm (![2 * r, 0, 0] : R3) 0
          simp only [Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * r)] at this
          exact this
        linarith
      obtain ⟨χ, hχc, hχ01, hχL, hχV⟩ := exists_cutoff_compact_open hL_comp hV_open hLV hVc_ne
      -- PL perturbation h of F on boxSet 1 within η
      obtain ⟨h, hh_cont, hh_close, hh_fin, hh_loc⟩ := exists_pl_perturbation hFc hηpos
      -- Equivariant glued map F'
      let U2 : ℕ → Set R3 := fun i => Fi i '' Metric.ball c (2 * r)
      have hU2_open : ∀ i < p, IsOpen (U2 i) := fun i hi =>
        isOpen_fi_image hp0 hFi_cont hWo hW_inv h0 hadd hper isOpen_ball
          (Metric.ball_subset_closedBall.trans hU2_W) hi
      let F' : R3 → R3 := fun x =>
        if hx : ∃ i < p, x ∈ U2 i then
          let i := Classical.choose hx
          let u := Fi (p - i) x
          (1 - χ u) • F u + χ u • h u
        else F x
      have hF'_on_Ui : ∀ i < p, ∀ x ∈ U2 i,
          F' x = (1 - χ (Fi (p - i) x)) • F (Fi (p - i) x) + χ (Fi (p - i) x) • h (Fi (p - i) x) := by
        intro i hi x hx
        have hex : ∃ j < p, x ∈ U2 j := ⟨i, hi, hx⟩
        dsimp only [F']; rw [dif_pos hex]
        set j := Classical.choose hex
        have hjlt : j < p := (Classical.choose_spec hex).1
        have hxj : x ∈ U2 j := (Classical.choose_spec hex).2
        have hji : j = i := by
          by_contra hne
          have hdis := hU2_disj j hjlt i hi hne
          exact Set.disjoint_left.mp hdis
            (Set.image_mono Metric.ball_subset_closedBall hxj)
            (Set.image_mono Metric.ball_subset_closedBall hx)
        rw [hji]
      have hF'_eq_F_of_not_V : ∀ x, (∀ i < p, x ∉ Fi i '' V) → F' x = F x := by
        intro x hnotV
        by_cases hex : ∃ i < p, x ∈ U2 i
        · obtain ⟨i, hi, hxi⟩ := hex
          rw [hF'_on_Ui i hi x hxi]
          rcases hxi with ⟨u, hu, rfl⟩
          have huW : u ∈ W := hU2_W (Metric.ball_subset_closedBall hu)
          have hinv : Fi (p - i) (Fi i u) = u := fi_inv_right hp0 hW_inv h0 hadd hper huW hi
          rw [hinv]
          have hu_notV : u ∉ V := fun huV => hnotV i hi ⟨u, huV, rfl⟩
          rw [hχV u hu_notV, sub_zero, one_smul, zero_smul, add_zero, hFinv u huW i]
        · dsimp only [F']; rw [dif_neg hex]
      -- Continuity of F' on boxSet 1
      have hF'_cont : ContinuousOn F' (boxSet 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        rw [continuous_iff_continuousAt]
        rintro ⟨x, hx⟩
        by_cases hex : ∃ i < p, x ∈ U2 i
        · obtain ⟨i, hi, hxi⟩ := hex
          let g_loc : R3 → R3 := fun y =>
            (1 - χ (Fi (p - i) y)) • F (Fi (p - i) y) + χ (Fi (p - i) y) • h (Fi (p - i) y)
          have hg_cont : ContinuousAt g_loc x := by
            have hFi_at : ContinuousAt (Fi (p - i)) x := (hFi_cont (p - i)).continuousAt
            rcases hxi with ⟨u, hu, rfl⟩
            have huW : u ∈ W := hU2_W (Metric.ball_subset_closedBall hu)
            have hinv : Fi (p - i) (Fi i u) = u := fi_inv_right hp0 hW_inv h0 hadd hper huW hi
            have hu_int : boxSet 1 ∈ 𝓝 u := by
              have hball1 : Metric.ball u (1 / 2) ⊆ boxSet 1 := fun y hy => by
                rw [mem_boxSet_iff_norm zero_le_one]
                have h1 : ‖y - u‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
                have h2 : ‖u‖ < 26 / 100 := hWsub u huW
                have h3 : ‖y‖ ≤ ‖y - u‖ + ‖u‖ := by
                  calc ‖y‖ = ‖(y - u) + u‖ := by congr 1; abel
                    _ ≤ ‖y - u‖ + ‖u‖ := norm_add_le _ _
                linarith
              exact Filter.mem_of_superset (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))) hball1
            have hF_at : ContinuousAt F (Fi (p - i) (Fi i u)) := by
              rw [hinv]; exact hFc.continuousAt hu_int
            have hh_at : ContinuousAt h (Fi (p - i) (Fi i u)) := by
              rw [hinv]; exact hh_cont.continuousAt hu_int
            have hχ_at : ContinuousAt (fun y => χ (Fi (p - i) y)) (Fi i u) :=
              hχc.continuousAt.comp hFi_at
            exact ((continuousAt_const.sub hχ_at).smul (hF_at.comp hFi_at)).add (hχ_at.smul (hh_at.comp hFi_at))
          have hnhds : {y : boxSet 1 | y.1 ∈ U2 i} ∈ 𝓝 (⟨x, hx⟩ : boxSet 1) :=
            ((hU2_open i hi).preimage continuous_subtype_val).mem_nhds hxi
          have hcomp_g : ContinuousAt (fun y : boxSet 1 => g_loc y.1) ⟨x, hx⟩ :=
            ContinuousAt.comp (g := g_loc) (f := Subtype.val) hg_cont continuous_subtype_val.continuousAt
          exact hcomp_g.congr (Filter.eventually_of_mem hnhds fun y hy => (hF'_on_Ui i hi y.1 hy).symm)
        · let Ccut : Set R3 := ⋃ i ∈ Finset.range p, Fi i '' Metric.closedBall c (3 / 2 * r)
          have hCcut_comp : IsCompact Ccut :=
            (Finset.range p).isCompact_biUnion fun i _ =>
              (isCompact_closedBall c (3 / 2 * r)).image (hFi_cont i)
          have hx_notCcut : x ∉ Ccut := by
            intro hxC; rw [Set.mem_iUnion₂] at hxC
            obtain ⟨i, hi, u, hu, rfl⟩ := hxC
            exact hex ⟨i, Finset.mem_range.mp hi, u, Metric.closedBall_subset_ball (by linarith) hu, rfl⟩
          have hnhds : {y : boxSet 1 | y.1 ∈ Ccutᶜ} ∈ 𝓝 (⟨x, hx⟩ : boxSet 1) :=
            (hCcut_comp.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hx_notCcut
          have hFc_at : ContinuousAt (fun y : boxSet 1 => F y.1) ⟨x, hx⟩ :=
            (continuousOn_iff_continuous_domRestrict.mp hFc).continuousAt
          exact hFc_at.congr (Filter.eventually_of_mem hnhds fun y hy => by
            symm; refine hF'_eq_F_of_not_V y.1 fun i hi ⟨u, huV, heq⟩ => hy ?_
            exact Set.mem_biUnion (Finset.mem_range.mpr hi) ⟨u, Metric.ball_subset_closedBall huV.1, heq⟩)
      -- F' agrees with fbar outside W
      have hF'_out : ∀ x ∈ boxSet 1, x ∉ W → F' x = fbar x := fun x hx hxW => by
        rw [hF'_eq_F_of_not_V x (fun i _ ⟨u, huV, heq⟩ => hxW (by
          rw [← heq]
          exact hW_inv u (hU2_W (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall huV.1))) i))]
        exact hFout x hx hxW
      -- Perturbation bound ‖F' x - F x‖ < η everywhere on boxSet 1
      have hF'_diff : ∀ x ∈ boxSet 1, ‖F' x - F x‖ < η := fun x _ => by
        by_cases hex : ∃ i < p, x ∈ U2 i
        · obtain ⟨i, hi, hxi⟩ := hex
          rw [hF'_on_Ui i hi x hxi]
          rcases hxi with ⟨u, hu, rfl⟩
          have huW : u ∈ W := hU2_W (Metric.ball_subset_closedBall hu)
          have hinv : Fi (p - i) (Fi i u) = u := fi_inv_right hp0 hW_inv h0 hadd hper huW hi
          rw [hinv, hFinv u huW i]
          have heq : (1 - χ u) • F u + χ u • h u - F u = χ u • (h u - F u) := by
            ext l; simp; ring
          rw [heq, norm_smul, Real.norm_of_nonneg (hχ01 u).1]
          have hhu : ‖h u - F u‖ < η := hh_close u (hW_box1 u huW)
          calc χ u * ‖h u - F u‖ ≤ 1 * ‖h u - F u‖ := mul_le_mul_of_nonneg_right (hχ01 u).2 (norm_nonneg _)
            _ = ‖h u - F u‖ := one_mul _
            _ < η := hhu
        · dsimp only [F']; rw [dif_neg hex, sub_self, norm_zero]; exact hηpos
      have hF'_bud : ∀ x ∈ boxSet 1, ‖F' x - fbar x‖ ≤ ((k + 1 : ℕ) : ℝ) * stepBud := fun x hx => by
        have h1 : ‖F' x - F x‖ ≤ stepBud := le_trans (hF'_diff x hx).le (min_le_left _ _)
        have h2 : ‖F x - fbar x‖ ≤ (k : ℝ) * stepBud := hFbud x hx
        have htri : ‖F' x - fbar x‖ ≤ ‖F' x - F x‖ + ‖F x - fbar x‖ := by
          have : F' x - fbar x = (F' x - F x) + (F x - fbar x) := by abel
          rw [this]; exact norm_add_le _ _
        push_cast; linarith
      -- Fi-invariance of F' on W
      have hF'_inv : ∀ x ∈ W, ∀ t : ℕ, F' (Fi t x) = F' x := fun x hxW t => by
        by_cases hex : ∃ i < p, x ∈ U2 i
        · obtain ⟨i, hi, u, hu, rfl⟩ := hex
          have huW : u ∈ W := hU2_W (Metric.ball_subset_closedBall hu)
          let i' := (t + i) % p
          have hi'_lt : i' < p := Nat.mod_lt _ hp0
          have htx : Fi t (Fi i u) = Fi i' u := by
            rw [hadd u huW, fi_mod_period hp0 hW_inv hper huW (t + i)]
          have h1 : Fi i' u ∈ U2 i' := ⟨u, hu, rfl⟩
          have h2 : Fi i u ∈ U2 i := ⟨u, hu, rfl⟩
          rw [htx, hF'_on_Ui i' hi'_lt (Fi i' u) h1, hF'_on_Ui i hi (Fi i u) h2,
              fi_inv_right hp0 hW_inv h0 hadd hper huW hi'_lt,
              fi_inv_right hp0 hW_inv h0 hadd hper huW hi]
        · have hex_t : ¬ ∃ i < p, Fi t x ∈ U2 i := by
            rintro ⟨i, hi, u, hu, hEq⟩
            have huW : u ∈ W := hU2_W (Metric.ball_subset_closedBall hu)
            let j := (p - t % p + i) % p
            have htx : Fi (p - t % p) (Fi t x) = x := by
              rw [fi_mod_period hp0 hW_inv hper hxW t, fi_inv_right hp0 hW_inv h0 hadd hper hxW (Nat.mod_lt t hp0)]
            have hx_eq : x = Fi j u := by
              rw [← htx, ← hEq, hadd u huW, fi_mod_period hp0 hW_inv hper huW (p - t % p + i)]
            exact hex ⟨j, Nat.mod_lt _ hp0, u, hu, hx_eq.symm⟩
          dsimp only [F']
          rw [dif_neg hex_t, dif_neg hex, hFinv x hxW t]
      -- F' = F on O1
      have hF'_O1 : ∀ x ∈ O1, F' x = F x := fun x hxO1 =>
        hF'_eq_F_of_not_V x fun i hi ⟨u, huV, heq⟩ => by
          have huO1 : u ∈ O1 := by
            have huW : u ∈ W := hU2_W (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall huV.1))
            have : Fi (p - i) x = u := by rw [← heq]; exact fi_inv_right hp0 hW_inv h0 hadd hper huW hi
            rw [← this]; exact hO1_inv x hxO1 (p - i)
          exact huV.2 (hO1_C1 huO1)
      -- F' = h ∘ Fi (p - i) on Fi i '' (ball c (5/4 r) \ C2)
      let Gopen : Set R3 := Metric.ball c (5 / 4 * r) \ C2
      have hGopen_open : IsOpen Gopen := isOpen_ball.sdiff hC2_comp.isClosed
      have hGopen_W : Gopen ⊆ W := fun u hu => hU2_W (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hu.1))
      have hF'_Gopen : ∀ i < p, ∀ x ∈ Fi i '' Gopen, F' x = h (Fi (p - i) x) := fun i hi x hx => by
        rcases hx with ⟨u, hu, rfl⟩
        have huU2 : Fi i u ∈ U2 i := ⟨u, Metric.ball_subset_ball (by linarith) hu.1, rfl⟩
        rw [hF'_on_Ui i hi (Fi i u) huU2]
        have huW : u ∈ W := hGopen_W hu
        rw [fi_inv_right hp0 hW_inv h0 hadd hper huW hi]
        have huL : u ∈ L := ⟨Metric.ball_subset_closedBall hu.1, fun hO2 => hu.2 (hO2_C2 hO2)⟩
        rw [hχL u huL]; simp
      -- New zeros in chart k: Zbase = {u ∈ boxSet 1 | h u = 0 ∧ u ∈ closedBall c r \ C3}
      let ZbaseSet : Set R3 := {u ∈ boxSet 1 | h u = 0 ∧ u ∈ Metric.closedBall c r \ C3}
      have hZbase_fin : ZbaseSet.Finite := hh_fin.subset fun u hu => ⟨hu.1, hu.2.1⟩
      let Zbase : Finset R3 := hZbase_fin.toFinset
      have hmem_Zbase : ∀ u, u ∈ Zbase ↔ u ∈ boxSet 1 ∧ h u = 0 ∧ u ∈ Metric.closedBall c r ∧ u ∉ C3 := fun u => by
        constructor
        · intro hu; rw [Set.Finite.mem_toFinset] at hu; exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2⟩
        · rintro ⟨h1, h2, h3, h4⟩; rw [Set.Finite.mem_toFinset]; exact ⟨h1, h2, h3, h4⟩
      let Znew : Finset R3 := (Zbase ×ˢ Finset.range p).image (fun q => Fi q.2 q.1)
      let Z' : Finset R3 := Z ∪ Znew
      -- Disjointness of Z and Znew
      have hZ_Znew_disj : ∀ z ∈ Z, z ∉ Znew := by
        intro z hz hmem
        obtain ⟨⟨u, i⟩, hq, rfl⟩ := Finset.mem_image.mp hmem
        have hu := (hmem_Zbase u).mp (Finset.mem_product.mp hq).1
        have hi := Finset.mem_range.mp (Finset.mem_product.mp hq).2
        have hzC3 : Fi i u ∈ C3 := hC2_C3 (hO2_C2 (hC1_O2 (hO1_C1 (hZ_O1 (Fi i u) hz))))
        have huW : u ∈ W := hU2_W (Metric.closedBall_subset_closedBall (by linarith) hu.2.2.1)
        have huC3 : u ∈ C3 := by
          have := hC3_inv (Fi i u) hzC3 (p - i)
          rwa [fi_inv_right hp0 hW_inv h0 hadd hper huW hi] at this
        exact hu.2.2.2 huC3
      -- Local affine data for each u ∈ Zbase
      choose ru hru_pos Au hAu_det hAu_lin using fun u : {u // u ∈ Zbase} =>
        hh_loc u.1 ((hmem_Zbase u.1).mp u.2).1 ((hmem_Zbase u.1).mp u.2).2.1
      -- Helper to recover unique base u ∈ Zbase for any z ∈ Znew
      have hZnew_uniq : ∀ {i1 i2 : ℕ} {u1 u2 : R3},
          i1 < p → i2 < p → u1 ∈ Zbase → u2 ∈ Zbase → Fi i1 u1 = Fi i2 u2 → i1 = i2 ∧ u1 = u2 := by
        intro i1 i2 u1 u2 hi1 hi2 hu1 hu2 hEq
        have hu1r : u1 ∈ Metric.closedBall c (2 * r) :=
          Metric.closedBall_subset_closedBall (by linarith) ((hmem_Zbase u1).mp hu1).2.2.1
        have hu2r : u2 ∈ Metric.closedBall c (2 * r) :=
          Metric.closedBall_subset_closedBall (by linarith) ((hmem_Zbase u2).mp hu2).2.2.1
        have hi_eq : i1 = i2 := by
          by_contra hne
          exact Set.disjoint_left.mp (hU2_disj i1 hi1 i2 hi2 hne) ⟨u1, hu1r, rfl⟩ ⟨u2, hu2r, hEq.symm⟩
        subst hi_eq
        have hu1W : u1 ∈ W := hU2_W hu1r
        have hu2W : u2 ∈ W := hU2_W hu2r
        have hu_eq : u1 = u2 := by
          have := congr_arg (Fi (p - i1)) hEq
          rwa [fi_inv_right hp0 hW_inv h0 hadd hper hu1W hi1,
               fi_inv_right hp0 hW_inv h0 hadd hper hu2W hi1] at this
        exact ⟨rfl, hu_eq⟩
      let σ' : R3 → ℤ := fun x =>
        if x ∈ Z then σ x
        else if hx : ∃ u ∈ Zbase, ∃ i < p, x = Fi i u then
          let u := Classical.choose hx
          let hu : u ∈ Zbase := (Classical.choose_spec hx).1
          if 0 < (Au ⟨u, hu⟩).det then 1 else -1
        else 1
      have hσ'_Z : ∀ z ∈ Z, σ' z = σ z := fun z hz => by dsimp only [σ']; rw [if_pos hz]
      have hσ'_new : ∀ u (hu : u ∈ Zbase), ∀ i < p,
          σ' (Fi i u) = if 0 < (Au ⟨u, hu⟩).det then 1 else -1 := by
        intro u hu i hi
        have hnotZ : Fi i u ∉ Z := fun hZ => hZ_Znew_disj (Fi i u) hZ
          (Finset.mem_image.mpr ⟨(u, i), Finset.mem_product.mpr ⟨hu, Finset.mem_range.mpr hi⟩, rfl⟩)
        have hex : ∃ u' ∈ Zbase, ∃ i' < p, Fi i u = Fi i' u' := ⟨u, hu, i, hi, rfl⟩
        dsimp only [σ']; rw [if_neg hnotZ, dif_pos hex]
        set u' := Classical.choose hex
        have hu' : u' ∈ Zbase := (Classical.choose_spec hex).1
        obtain ⟨i', hi', hEq⟩ := (Classical.choose_spec hex).2
        have heq_u : u' = u := ((hZnew_uniq hi hi' hu hu' hEq).2).symm
        have hsub : (⟨u', hu'⟩ : {u // u ∈ Zbase}) = ⟨u, hu⟩ := Subtype.ext heq_u
        rw [hsub]
      -- S (k + 1) decomposition
      have hSk1_eq : ∀ x, x ∈ S (k + 1) ↔ x ∈ S k ∨ ∃ i < p, x ∈ Fi i '' Metric.closedBall c r := fun x => by
        simp only [S, Set.mem_iUnion]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hjk : j.val < k
          · left; refine ⟨j, ?_⟩
            rw [if_pos (by omega : j.val < k + 1)] at hj
            rwa [if_pos hjk]
          · by_cases hjeq : j.val = k
            · right
              have hj0 : j = j0 := Fin.ext hjeq
              rw [if_pos (by omega : j.val < k + 1), hj0, Set.mem_iUnion₂] at hj
              obtain ⟨i, hi, hxi⟩ := hj
              exact ⟨i, Finset.mem_range.mp hi, hxi⟩
            · rw [if_neg (by omega : ¬ j.val < k + 1)] at hj; exact hj.elim
        · rintro (⟨j, hj⟩ | ⟨i, hi, hxi⟩)
          · refine ⟨j, ?_⟩
            by_cases hjk : j.val < k
            · rw [if_pos hjk] at hj; rwa [if_pos (by omega : j.val < k + 1)]
            · rw [if_neg hjk] at hj; exact hj.elim
          · refine ⟨j0, ?_⟩
            rw [if_pos (by simp [j0] : j0.val < k + 1)]
            exact Set.mem_biUnion (Finset.mem_range.mpr hi) hxi
      refine ⟨F', Z', σ', hF'_cont, hF'_out, hF'_bud, hF'_inv, ?_, ?_, ?_, ?_, ?_⟩
      · -- Z' ⊆ S (k + 1)
        intro z hz
        rcases Finset.mem_union.mp hz with hzZ | hzN
        · exact (hSk1_eq z).mpr (Or.inl (hZS z hzZ))
        · obtain ⟨⟨u, i⟩, hq, rfl⟩ := Finset.mem_image.mp hzN
          have hu := (hmem_Zbase u).mp (Finset.mem_product.mp hq).1
          have hi := Finset.mem_range.mp (Finset.mem_product.mp hq).2
          exact (hSk1_eq (Fi i u)).mpr (Or.inr ⟨i, hi, u, hu.2.2.1, rfl⟩)
      · -- ∀ x ∈ S (k + 1), F' x = 0 ↔ x ∈ Z'
        intro x hxS
        constructor
        · intro hF'0
          by_cases hxO1 : x ∈ O1
          · rw [hF'_O1 x hxO1] at hF'0
            have hxZ : x ∈ Z := hC3_zero x (hC2_C3 (hO2_C2 (hC1_O2 (hO1_C1 hxO1)))) hF'0
            exact Finset.mem_union_left _ hxZ
          · by_cases hxSC3 : x ∈ S k ∪ C3
            · have hxM : x ∈ Mset := ⟨hxSC3, hxO1⟩
              have hge : m_bar ≤ ‖F x‖ := hm_bar x hxM
              have hlt : ‖F' x - F x‖ < η := hF'_diff x (hW_box1 x (hS_sub_W (k + 1) hxS))
              rw [hF'0, zero_sub, norm_neg] at hlt
              have hηle : η ≤ m_bar / 2 := min_le_right _ _
              linarith
            · have hxNotSk : x ∉ S k := fun h => hxSC3 (Or.inl h)
              have hxNotC3 : x ∉ C3 := fun h => hxSC3 (Or.inr h)
              rcases (hSk1_eq x).mp hxS with hSk | ⟨i, hi, u, hur, rfl⟩
              · exact (hxNotSk hSk).elim
              · have huW : u ∈ W := hU2_W (Metric.closedBall_subset_closedBall (by linarith) hur)
                have huNotC3 : u ∉ C3 := fun huC3 => hxNotC3 (hC3_inv u huC3 i)
                have huG : u ∈ Gopen := ⟨Metric.closedBall_subset_ball (by linarith) hur, fun huC2 => huNotC3 (hC2_C3 huC2)⟩
                have hFiG : Fi i u ∈ Fi i '' Gopen := ⟨u, huG, rfl⟩
                rw [hF'_Gopen i hi (Fi i u) hFiG, fi_inv_right hp0 hW_inv h0 hadd hper huW hi] at hF'0
                have huZb : u ∈ Zbase := (hmem_Zbase u).mpr ⟨hW_box1 u huW, hF'0, hur, huNotC3⟩
                exact Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨(u, i), Finset.mem_product.mpr ⟨huZb, Finset.mem_range.mpr hi⟩, rfl⟩)
        · intro hxZ'
          rcases Finset.mem_union.mp hxZ' with hzZ | hzN
          · rw [hF'_O1 x (hZ_O1 x hzZ)]
            exact (hZiff x (hZS x hzZ)).mpr hzZ
          · obtain ⟨⟨u, i⟩, hq, rfl⟩ := Finset.mem_image.mp hzN
            have hu := (hmem_Zbase u).mp (Finset.mem_product.mp hq).1
            have hi := Finset.mem_range.mp (Finset.mem_product.mp hq).2
            have huW : u ∈ W := hU2_W (Metric.closedBall_subset_closedBall (by linarith) hu.2.2.1)
            have huG : u ∈ Gopen := ⟨Metric.closedBall_subset_ball (by linarith) hu.2.2.1, fun huC2 => hu.2.2.2 (hC2_C3 huC2)⟩
            rw [hF'_Gopen i hi (Fi i u) ⟨u, huG, rfl⟩, fi_inv_right hp0 hW_inv h0 hadd hper huW hi]
            exact hu.2.1
      · -- Fi-invariance of Z'
        intro z hz t
        rcases Finset.mem_union.mp hz with hzZ | hzN
        · exact Finset.mem_union_left _ (hZinv z hzZ t)
        · obtain ⟨⟨u, i⟩, hq, rfl⟩ := Finset.mem_image.mp hzN
          have huZb := (Finset.mem_product.mp hq).1
          have hu := (hmem_Zbase u).mp huZb
          have huW : u ∈ W := hU2_W (Metric.closedBall_subset_closedBall (by linarith) hu.2.2.1)
          rw [hadd u huW, fi_mod_period hp0 hW_inv hper huW (t + i)]
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(u, (t + i) % p), Finset.mem_product.mpr ⟨huZb, Finset.mem_range.mpr (Nat.mod_lt _ hp0)⟩, rfl⟩)
      · -- Fi-invariance of σ' on Z'
        intro z hz t
        rcases Finset.mem_union.mp hz with hzZ | hzN
        · rw [hσ'_Z (Fi t z) (hZinv z hzZ t), hσ'_Z z hzZ, hσinv z hzZ t]
        · obtain ⟨⟨u, i⟩, hq, rfl⟩ := Finset.mem_image.mp hzN
          have huZb := (Finset.mem_product.mp hq).1
          have hi := Finset.mem_range.mp (Finset.mem_product.mp hq).2
          have hu := (hmem_Zbase u).mp huZb
          have huW : u ∈ W := hU2_W (Metric.closedBall_subset_closedBall (by linarith) hu.2.2.1)
          rw [hadd u huW, fi_mod_period hp0 hW_inv hper huW (t + i),
              hσ'_new u huZb ((t + i) % p) (Nat.mod_lt _ hp0), hσ'_new u huZb i hi]
      · -- Local invertible-affine form of F' around every z ∈ Z'
        intro z hz
        rcases Finset.mem_union.mp hz with hzZ | hzN
        · have hzO1 : z ∈ O1 := hZ_O1 z hzZ
          obtain ⟨r1, hr1p, hr1⟩ := Metric.isOpen_iff.mp hO1_open z hzO1
          let ρ' := min (ρz ⟨z, hzZ⟩) r1
          refine ⟨ρ', lt_min (hρz_pos ⟨z, hzZ⟩) hr1p, lz ⟨z, hzZ⟩, hlz_lt ⟨z, hzZ⟩,
            Az ⟨z, hzZ⟩, hAz_det ⟨z, hzZ⟩, by rw [hσ'_Z z hzZ]; exact hAz_sgn ⟨z, hzZ⟩,
            (Metric.ball_subset_ball (min_le_left _ _)).trans (hBz_W ⟨z, hzZ⟩), fun x hx => ?_⟩
          rw [hF'_O1 x (hr1 (Metric.ball_subset_ball (min_le_right _ _) hx))]
          exact hFz_lin ⟨z, hzZ⟩ x (Metric.ball_subset_ball (min_le_left _ _) hx)
        · obtain ⟨⟨u, i⟩, hq, rfl⟩ := Finset.mem_image.mp hzN
          have huZb := (Finset.mem_product.mp hq).1
          have hi := Finset.mem_range.mp (Finset.mem_product.mp hq).2
          have hu := (hmem_Zbase u).mp huZb
          have huW : u ∈ W := hU2_W (Metric.closedBall_subset_closedBall (by linarith) hu.2.2.1)
          have huG : u ∈ Gopen := ⟨Metric.closedBall_subset_ball (by linarith) hu.2.2.1, fun huC2 => hu.2.2.2 (hC2_C3 huC2)⟩
          let l := (p - i) % p
          have hl_lt : l < p := Nat.mod_lt _ hp0
          have hFl_eq : ∀ y ∈ W, Fi l y = Fi (p - i) y := fun y hy =>
            (fi_mod_period hp0 hW_inv hper hy (p - i)).symm
          let Uloc : Set R3 := (Fi i '' Gopen) ∩ (Fi (p - i) ⁻¹' Metric.ball u (ru ⟨u, huZb⟩)) ∩ W
          have hUloc_open : IsOpen Uloc :=
            ((isOpen_fi_image hp0 hFi_cont hWo hW_inv h0 hadd hper hGopen_open hGopen_W hi).inter
              (isOpen_ball.preimage (hFi_cont (p - i)))).inter hWo
          have hz_Uloc : Fi i u ∈ Uloc := ⟨⟨⟨u, huG, rfl⟩, by
            change Fi (p - i) (Fi i u) ∈ Metric.ball u (ru ⟨u, huZb⟩)
            rw [fi_inv_right hp0 hW_inv h0 hadd hper huW hi]
            exact Metric.mem_ball_self (hru_pos ⟨u, huZb⟩)⟩, hW_inv u huW i⟩
          obtain ⟨ρ', hρ'p, hρ'⟩ := Metric.isOpen_iff.mp hUloc_open (Fi i u) hz_Uloc
          refine ⟨ρ', hρ'p, l, hl_lt, Au ⟨u, huZb⟩, hAu_det ⟨u, huZb⟩,
            (hσ'_new u huZb i hi).symm, fun x hx => (hρ' hx).2, fun x hx => ?_⟩
          have hxloc := hρ' hx
          rw [hF'_Gopen i hi x hxloc.1.1]
          rw [hAu_lin ⟨u, huZb⟩ (Fi (p - i) x) hxloc.1.2]
          rw [hFl_eq x hxloc.2, hFl_eq (Fi i u) (hW_inv u huW i),
              fi_inv_right hp0 hW_inv h0 hadd hper huW hi]
  -- Extract step m result and verify all zeros in boxSet (2/5) lie in S m
  obtain ⟨F, Z, σ, hFc, hFout, hFbud, hFinv, hZS, hZiff, hZinv, hσinv, hZloc⟩ := hind m le_rfl
  refine ⟨F, Z, σ, hFc, hFout, ?_, fun z hz => hS_sub_W m (hZS z hz), hZinv, hσinv, hZloc⟩
  intro x hx25
  by_cases hxSm : x ∈ S m
  · exact hZiff x hxSm
  · constructor
    · intro hFx0
      have hx_not_cov : x ∉ ⋃ j : Fin m, Metric.ball (centers j) (radii j) := by
        intro hmem; rw [Set.mem_iUnion] at hmem; obtain ⟨j, hj⟩ := hmem
        apply hxSm
        rw [Set.mem_iUnion]; refine ⟨j, ?_⟩
        rw [if_pos j.isLt, Set.mem_iUnion₂]
        refine ⟨0, Finset.mem_range.mpr hp0, x, Metric.ball_subset_closedBall hj, ?_⟩
        exact h0 x (hchart_W j (Metric.closedBall_subset_closedBall (by linarith [hradii_pos j]) (Metric.ball_subset_closedBall hj)))
      have hxKout : x ∈ Kout := ⟨hx25, hx_not_cov⟩
      have hge : m_out ≤ ‖fbar x‖ := hm_out x hxKout
      have hx1 : x ∈ boxSet 1 := (mem_boxSet_iff_norm zero_le_one).mpr
        (le_trans ((mem_boxSet_iff_norm (by norm_num : (0 : ℝ) ≤ 2 / 5)).mp hx25) (by norm_num))
      have hle : ‖F x - fbar x‖ ≤ (m : ℝ) * stepBud := hFbud x hx1
      rw [hFx0, zero_sub, norm_neg] at hle
      have hlt : (m : ℝ) * stepBud < m_out := by
        dsimp [stepBud]
        have h1 : (m : ℝ) < 2 * ((m : ℝ) + 1) := by linarith
        have hpos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hpos]; nlinarith
      linarith
    · intro hxZ; exact (hxSm (hZS x hxZ)).elim

/- ### Section 9: Main Proof of Newman's Local Small-Orbit Theorem in Dimension 3 -/

def openBox (R : ℝ) : Set R3 := {x : R3 | ∀ j : Fin 3, -R < x j ∧ x j < R}

lemma isOpen_openBox (R : ℝ) : IsOpen (openBox R) := by
  have heq : openBox R = ⋂ j : Fin 3, ({x : R3 | -R < x j} ∩ {x : R3 | x j < R}) := by
    ext x; simp [openBox]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_lt continuous_const (continuous_apply j)).inter (isOpen_lt (continuous_apply j) continuous_const)

lemma mem_openBox_iff_norm {R : ℝ} (hR : 0 < R) {x : R3} : x ∈ openBox R ↔ ‖x‖ < R := by
  rw [pi_norm_lt_iff hR]
  simp only [openBox, Set.mem_ofPred_eq, Real.norm_eq_abs, abs_lt]

lemma closure_openBox {R : ℝ} (hR : 0 < R) : closure (openBox R) = boxSet R := by
  apply Set.Subset.antisymm
  · exact (isCompact_boxSet R).isClosed.closure_subset_iff.mpr fun x hx =>
      (mem_boxSet_iff_norm hR.le).mpr ((mem_openBox_iff_norm hR).mp hx).le
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t := max (0 : ℝ) (1 - ε / (2 * R))
    have ht0 : 0 ≤ t := le_max_left _ _
    have hεR : 0 < ε / (2 * R) := div_pos hε (by linarith)
    have ht1 : t < 1 := max_lt zero_lt_one (by linarith)
    refine ⟨t • x, ?_, ?_⟩
    · rw [mem_openBox_iff_norm hR, norm_smul, Real.norm_of_nonneg ht0]
      have hxR : ‖x‖ ≤ R := (mem_boxSet_iff_norm hR.le).mp hx
      nlinarith [norm_nonneg x]
    · rw [dist_eq_norm]
      have hdiff : x - t • x = (1 - t) • x := by ext j; simp; ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith)]
      have h1t : 1 - t ≤ ε / (2 * R) := by
        have : 1 - ε / (2 * R) ≤ t := le_max_right _ _
        linarith
      have hxR : ‖x‖ ≤ R := (mem_boxSet_iff_norm hR.le).mp hx
      have h2 : (1 - t) * ‖x‖ ≤ (ε / (2 * R)) * R :=
        mul_le_mul h1t hxR (norm_nonneg x) (by positivity)
      have h3 : (ε / (2 * R)) * R = ε / 2 := by field_simp [hR.ne']
      linarith

lemma frontier_openBox_norm {R : ℝ} (hR : 0 < R) {x : R3} (hx : x ∈ frontier (openBox R)) :
    ‖x‖ = R := by
  have hle : ‖x‖ ≤ R := (mem_boxSet_iff_norm hR.le).mp ((closure_openBox hR) ▸ hx.1)
  have hnot : ¬ ‖x‖ < R := fun hlt => hx.2 (by rw [(isOpen_openBox R).interior_eq]; exact (mem_openBox_iff_norm hR).mpr hlt)
  linarith

def radProj (x : R3) : R3 := (Real.sqrt (max 1 (dot3 x x)))⁻¹ • x

lemma continuous_radProj : Continuous radProj := by
  have hdot : Continuous (fun x : R3 => dot3 x x) := by
    unfold dot3
    exact (((continuous_apply 0).mul (continuous_apply 0)).add ((continuous_apply 1).mul (continuous_apply 1))).add
      ((continuous_apply 2).mul (continuous_apply 2))
  have hpos : ∀ x : R3, Real.sqrt (max 1 (dot3 x x)) ≠ 0 := fun x =>
    (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 (dot3 x x)))).ne'
  exact ((Real.continuous_sqrt.comp (continuous_const.max hdot)).inv₀ hpos).smul continuous_id

lemma radProj_eq_self {x : R3} (hx : dot3 x x ≤ 1) : radProj x = x := by
  simp [radProj, max_eq_left hx]

lemma dot3_radProj_le_one (x : R3) : dot3 (radProj x) (radProj x) ≤ 1 := by
  have hpos : 0 < max 1 (dot3 x x) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (dot3 x x))
  have hsq : (Real.sqrt (max 1 (dot3 x x))) ^ 2 = max 1 (dot3 x x) := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (max 1 (dot3 x x)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have heq : dot3 (radProj x) (radProj x) = dot3 x x / max 1 (dot3 x x) := by
    have h1 : dot3 (radProj x) (radProj x) = (Real.sqrt (max 1 (dot3 x x)))⁻¹ ^ 2 * dot3 x x := by
      dsimp only [dot3, radProj, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, inv_pow, hsq, inv_mul_eq_div]
  rw [heq, div_le_one hpos]
  exact le_max_right 1 (dot3 x x)

lemma norm_le_sqrt_dot3 (v : R3) : ‖v‖ ≤ Real.sqrt (dot3 v v) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold dot3
  match i with
  | 0 => nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  | 1 => nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  | 2 => nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

lemma sqrt_dot3_add_le (u v : R3) :
    Real.sqrt (dot3 (u + v) (u + v)) ≤ Real.sqrt (dot3 u u) + Real.sqrt (dot3 v v) := by
  have hu : 0 ≤ dot3 u u := dot3_nonneg u
  have hv : 0 ≤ dot3 v v := dot3_nonneg v
  have hcs : dot3 u v ≤ Real.sqrt (dot3 u u) * Real.sqrt (dot3 v v) := by
    have hsq_le : (dot3 u v) ^ 2 ≤ dot3 u u * dot3 v v := by
      unfold dot3
      nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
        sq_nonneg (u 1 * v 2 - u 2 * v 1)]
    have h1 : dot3 u v ≤ Real.sqrt ((dot3 u v) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
    have h2 : Real.sqrt ((dot3 u v) ^ 2) ≤ Real.sqrt (dot3 u u * dot3 v v) := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_mul hu] at h2
    linarith
  have hsq : dot3 (u + v) (u + v) ≤ (Real.sqrt (dot3 u u) + Real.sqrt (dot3 v v)) ^ 2 := by
    have hexp : dot3 (u + v) (u + v) = dot3 u u + 2 * dot3 u v + dot3 v v := by
      unfold dot3; simp only [Pi.add_apply]; ring
    have hsq_r : (Real.sqrt (dot3 u u) + Real.sqrt (dot3 v v)) ^ 2 =
        dot3 u u + 2 * (Real.sqrt (dot3 u u) * Real.sqrt (dot3 v v)) + dot3 v v := by
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith
  calc Real.sqrt (dot3 (u + v) (u + v))
      ≤ Real.sqrt ((Real.sqrt (dot3 u u) + Real.sqrt (dot3 v v)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (dot3 u u) + Real.sqrt (dot3 v v) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma perm_pow_mod {X : Type*} {p : ℕ} (_hp : 0 < p) {g : Equiv.Perm X} (hgp : g ^ p = 1) (n : ℕ) :
    g ^ n = g ^ (n % p) := by
  have hdiv : n = n % p + p * (n / p) := by have := Nat.div_add_mod n p; linarith
  conv_lhs => rw [hdiv, pow_add, pow_mul, hgp, one_pow, mul_one]

lemma continuousOn_mulVec_const (A : Matrix (Fin 3) (Fin 3) ℝ) {g : R3 → R3} (hg : Continuous g) :
    ContinuousOn (fun x => A.mulVec (g x)) (boxSet 1) := by
  refine (continuous_pi fun i => ?_).continuousOn
  have heq : (fun x => A.mulVec (g x) i) = fun x => ∑ j : Fin 3, A i j * g x j := by
    ext x; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul ((continuous_apply j).comp hg)

lemma local_deg_linear_fi {F Fi_l : R3 → R3} (hFc : ContinuousOn F (boxSet 1))
    (hFi_c : Continuous Fi_l) {z : R3} {rZ ρz : ℝ} (hrZp : 0 < rZ)
    {W B2 : Set R3} {A : Matrix (Fin 3) (Fin 3) ℝ} (hAdet : A.det ≠ 0)
    {σz : ℤ} (hAsgn : (if 0 < A.det then (1 : ℤ) else -1) = σz)
    (hBz_subW : Metric.ball z rZ ⊆ W) (hcl_sub_ρ : closure (Metric.ball z rZ) ⊆ Metric.ball z ρz)
    (hBρ_W : Metric.ball z ρz ⊆ W) (hW_B2 : W ⊆ B2)
    (hW_norm : ∀ x ∈ W, ‖x‖ < 26 / 100) (hzW : z ∈ W) (hFizW : Fi_l z ∈ W)
    (hFz_lin : ∀ x ∈ Metric.ball z ρz, F x = A.mulVec (Fi_l x - Fi_l z))
    (hFi_inj : Set.InjOn Fi_l B2)
    (hFi_small : ∀ x ∈ B2, ‖Fi_l x - x‖ < 1 / 4)
    (hQbig_B2 : ∀ x ∈ closure (openBox (11 / 20 : ℝ)), x ∈ B2) :
    heinzDeg (Metric.ball z rZ) F 0 = (σz : ℝ) := by
  let Qbig : Set R3 := openBox (11 / 20 : ℝ)
  have hQbig_o : IsOpen Qbig := isOpen_openBox (11 / 20 : ℝ)
  have hQbig_sub : ∀ x ∈ Qbig, ‖x‖ < 1 := fun x hx => lt_trans ((mem_openBox_iff_norm (by norm_num)).mp hx) (by norm_num)
  have hBz_open : IsOpen (Metric.ball z rZ) := isOpen_ball
  have hBz_sub1 : ∀ x ∈ Metric.ball z rZ, ‖x‖ < 1 := fun x hx =>
    lt_trans (hW_norm x (hBz_subW hx)) (by norm_num)
  have hlin_cont : ContinuousOn (fun x => A.mulVec (Fi_l x - Fi_l z)) (boxSet 1) :=
    continuousOn_mulVec_const A (hFi_c.sub continuous_const)
  have hfr_av_Fi : ∀ x ∈ frontier (Metric.ball z rZ), Fi_l x ≠ Fi_l z := fun x hx hEq => by
    have hxcl : x ∈ Metric.ball z ρz := hcl_sub_ρ hx.1
    have hxz : x = z := hFi_inj (hW_B2 (hBρ_W hxcl)) (hW_B2 hzW) hEq
    subst hxz
    exact hx.2 (by rw [isOpen_ball.interior_eq]; exact Metric.mem_ball_self hrZp)
  have hfr_av_F : ∀ x ∈ frontier (Metric.ball z rZ), F x ≠ 0 := fun x hx => by
    rw [hFz_lin x (hcl_sub_ρ hx.1)]
    exact mulVec_ne_zero_of_det_ne_zero hAdet (sub_ne_zero.mpr (hfr_av_Fi x hx))
  have hcongr := heinzDeg_congr hBz_open hBz_sub1 hFc hlin_cont hfr_av_F
    (fun x hx => hFz_lin x (hcl_sub_ρ hx))
  rw [hcongr, heinzDeg_linear_comp hBz_open hBz_sub1 hFi_c.continuousOn hfr_av_Fi A hAdet]
  have hBz_Qbig : Metric.ball z rZ ⊆ Qbig := fun x hx =>
    (mem_openBox_iff_norm (by norm_num)).mpr (lt_trans (hW_norm x (hBz_subW hx)) (by norm_num))
  have hexc : heinzDeg Qbig Fi_l (Fi_l z) = heinzDeg (Metric.ball z rZ) Fi_l (Fi_l z) :=
    heinzDeg_excision hQbig_o hQbig_sub hBz_open hBz_Qbig hFi_c.continuousOn fun x hx hEq => by
      have hxz : x = z := hFi_inj (hQbig_B2 x hx) (hW_B2 hzW) hEq
      subst hxz; exact Metric.mem_ball_self hrZp
  rw [← hexc]
  let Hz : ℝ × R3 → R3 := fun q => (1 - q.1) • q.2 + q.1 • Fi_l q.2
  have hHz_c : ContinuousOn Hz (Icc (0 : ℝ) 1 ×ˢ boxSet 1) :=
    (((continuous_const.sub continuous_fst).smul continuous_snd).add
      (continuous_fst.smul (hFi_c.comp continuous_snd))).continuousOn
  have hHz_av : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Qbig, Hz (t, x) ≠ Fi_l z := fun t ht x hx hEq => by
    have hxnorm : ‖x‖ = 11 / 20 := frontier_openBox_norm (by norm_num) hx
    have hsm : ‖Fi_l x - x‖ < 1 / 4 := hFi_small x (hQbig_B2 x hx.1)
    have hz_img : ‖Fi_l z‖ < 26 / 100 := hW_norm _ hFizW
    have hdiff : Hz (t, x) - x = t • (Fi_l x - x) := by dsimp [Hz]; ext j; simp; ring
    have hnd : ‖Hz (t, x) - x‖ < 1 / 4 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg (Fi_l x - x)]
    have htri : ‖x‖ ≤ ‖Hz (t, x) - x‖ + ‖Hz (t, x)‖ := by
      calc ‖x‖ = ‖Hz (t, x) - (Hz (t, x) - x)‖ := by congr 1; abel
        _ ≤ ‖Hz (t, x)‖ + ‖Hz (t, x) - x‖ := norm_sub_le _ _
        _ = ‖Hz (t, x) - x‖ + ‖Hz (t, x)‖ := add_comm _ _
    rw [hEq] at hnd htri
    linarith
  have hhom_z := heinzDeg_homotopy hQbig_o hQbig_sub hHz_c hHz_av
  have hHz0 : (fun x => Hz (0, x)) = id := by ext x j; simp [Hz]
  have hHz1 : (fun x => Hz (1, x)) = Fi_l := by ext x j; simp [Hz]
  rw [hHz0, hHz1] at hhom_z
  have hz_in_Qbig : Fi_l z ∈ Qbig :=
    (mem_openBox_iff_norm (by norm_num)).mpr (lt_trans (hW_norm _ hFizW) (by norm_num))
  rw [← hhom_z, heinzDeg_id hQbig_o hQbig_sub hz_in_Qbig, mul_one]
  by_cases hpos : 0 < A.det
  · rw [if_pos hpos] at hAsgn ⊢; rw [← hAsgn]; norm_num
  · rw [if_neg hpos] at hAsgn ⊢; rw [← hAsgn]; norm_num

theorem newman_local_dim3 :
    OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H2_R1.H1 := by
  intro X _ _ e a r hr hball p g hp hgp hcont hsmall y0 hy0
  by_contra hne_y0
  have hp0 : 0 < p := hp.pos
  have hpr : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hy0_src : y0 ∈ e.source := hy0.1
  have hy0_ball : dist (e y0) a < r := Metric.mem_ball.mp hy0.2
  have hcont_all : ∀ i : ℕ, Continuous ((g ^ i : Equiv.Perm X) : X → X) := fun i => by
    rw [perm_pow_mod hp0 hgp i]
    exact hcont (i % p) (Nat.mod_lt i hp0)
  have hsmall_all : ∀ i : ℕ, ∀ y ∈ e.symm '' closedBall a (2 * r),
      (g ^ i) y ∈ e.source ∧ dist (e ((g ^ i) y)) (e y) < r / 4 := fun i y hy => by
    rw [perm_pow_mod hp0 hgp i]
    exact hsmall (i % p) (Nat.mod_lt i hp0) y hy
  -- Coordinate rescale between R3 (sup norm) and EuclideanSpace ℝ (Fin 3)
  let eqE := EuclideanSpace.equiv (Fin 3) ℝ
  let toE : R3 → EuclideanSpace ℝ (Fin 3) := fun x => eqE.symm (fun i => e y0 i + r * x i)
  let fromE : EuclideanSpace ℝ (Fin 3) → R3 := fun w i => (w i - e y0 i) / r
  have htoE_cont : Continuous toE :=
    eqE.symm.continuous.comp (continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_apply i)))
  have hfromE_cont : Continuous fromE :=
    continuous_pi fun i => (((continuous_apply i).comp eqE.continuous).sub continuous_const).div_const r
  have hfrom_to : ∀ x : R3, fromE (toE x) = x := fun x => by
    ext i
    have h1 : toE x i = e y0 i + r * x i := congr_fun (eqE.apply_symm_apply (fun j => e y0 j + r * x j)) i
    change (toE x i - e y0 i) / r = x i
    rw [h1]; field_simp [hr.ne']; ring
  have hto_from : ∀ w : EuclideanSpace ℝ (Fin 3), toE (fromE w) = w := fun w => by
    apply eqE.injective; ext i; dsimp [fromE, toE, eqE]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    change (e y0 i + r * ((w i - e y0 i) / r)) = w i
    field_simp [hr.ne']; ring
  have hdist_toE : ∀ x y : R3, dist (toE x) (toE y) = r * Real.sqrt (dot3 (x - y) (x - y)) := fun x y => by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖(toE x - toE y) i‖ ^ 2 = r ^ 2 * dot3 (x - y) (x - y) := by
      rw [Fin.sum_univ_three]
      have hc : ∀ i : Fin 3, ‖(toE x - toE y) i‖ ^ 2 = (r * (x i - y i)) ^ 2 := fun i => by
        rw [Real.norm_eq_abs, sq_abs]
        have h1 : (toE x - toE y) i = toE x i - toE y i := rfl
        rw [h1]
        have hx : toE x i = e y0 i + r * x i := by simp [toE, eqE]
        have hy : toE y i = e y0 i + r * y i := by simp [toE, eqE]
        rw [hx, hy]; ring
      rw [hc 0, hc 1, hc 2]
      unfold dot3; simp only [Pi.sub_apply]; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have htoE_0 : toE 0 = e y0 := by
    apply eqE.injective; ext i
    simp [toE, eqE]
  -- Closed Euclidean unit ball B2 ⊆ boxSet 1
  let B2 : Set R3 := {x : R3 | dot3 x x ≤ 1}
  have htoE_B2 : ∀ x ∈ B2, toE x ∈ closedBall a (2 * r) := fun x hx => by
    rw [Metric.mem_closedBall]
    have h1 : dist (toE x) (e y0) ≤ r := by
      rw [← htoE_0, hdist_toE, sub_zero]
      have hsq : Real.sqrt (dot3 x x) ≤ 1 := by
        calc Real.sqrt (dot3 x x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx
          _ = 1 := Real.sqrt_one
      nlinarith
    linarith [dist_triangle (toE x) (e y0) a]
  have hsymm_B2 : ∀ x ∈ B2, e.symm (toE x) ∈ e.symm '' closedBall a (2 * r) := fun x hx =>
    ⟨toE x, htoE_B2 x hx, rfl⟩
  -- Globally continuous rescaled iterates Fi i : R3 → R3
  let Fi : ℕ → R3 → R3 := fun i x => fromE (e ((g ^ i) (e.symm (toE (radProj x)))))
  have hFi_cont : ∀ i : ℕ, Continuous (Fi i) := fun i => by
    refine hfromE_cont.comp ?_
    rw [continuous_iff_continuousAt]; intro x
    have hrx : radProj x ∈ B2 := dot3_radProj_le_one x
    have htarg : toE (radProj x) ∈ e.target := hball (htoE_B2 _ hrx)
    have hsrc : (g ^ i) (e.symm (toE (radProj x))) ∈ e.source := (hsmall_all i _ (hsymm_B2 _ hrx)).1
    have h1 : ContinuousAt (fun y => toE (radProj y)) x := (htoE_cont.comp continuous_radProj).continuousAt
    have h2 : ContinuousAt (fun y => e.symm (toE (radProj y))) x :=
      ContinuousAt.comp (g := e.symm) (f := fun y => toE (radProj y)) (e.symm.continuousAt htarg) h1
    have h3 : ContinuousAt (fun y => (g ^ i) (e.symm (toE (radProj y)))) x :=
      ContinuousAt.comp (g := fun z => (g ^ i) z) (f := fun y => e.symm (toE (radProj y))) (hcont_all i).continuousAt h2
    exact ContinuousAt.comp (g := e) (f := fun y => (g ^ i) (e.symm (toE (radProj y)))) (e.continuousAt hsrc) h3
  have hFi_small_dot : ∀ i : ℕ, ∀ x ∈ B2, Real.sqrt (dot3 (Fi i x - x) (Fi i x - x)) < 1 / 4 := fun i x hx => by
    have hrx : radProj x = x := radProj_eq_self hx
    have hsm := hsmall_all i (e.symm (toE x)) (hsymm_B2 x hx)
    have htarg : toE x ∈ e.target := hball (htoE_B2 x hx)
    have hleft : e (e.symm (toE x)) = toE x := e.right_inv htarg
    have htoFi : toE (Fi i x) = e ((g ^ i) (e.symm (toE x))) := by
      dsimp only [Fi]; rw [hrx, hto_from]
    have hd : dist (toE (Fi i x)) (toE x) < r / 4 := by
      have hsm2 := hsm.2
      rw [hleft, ← htoFi] at hsm2
      exact hsm2
    rw [hdist_toE] at hd
    nlinarith
  have hFi_small : ∀ i : ℕ, ∀ x ∈ B2, ‖Fi i x - x‖ < 1 / 4 := fun i x hx =>
    lt_of_le_of_lt (norm_le_sqrt_dot3 (Fi i x - x)) (hFi_small_dot i x hx)
  have hFi_0 : ∀ x ∈ B2, Fi 0 x = x := fun x hx => by
    dsimp only [Fi]; rw [radProj_eq_self hx, pow_zero, Equiv.Perm.one_apply, e.right_inv (hball (htoE_B2 x hx)), hfrom_to]
  have hFi_per : ∀ x ∈ B2, ∀ i : ℕ, Fi (i + p) x = Fi i x := fun x _ i => by
    dsimp only [Fi]; rw [pow_add, hgp, mul_one]
  have hFi_add : ∀ x ∈ B2, ∀ i j : ℕ, Fi j x ∈ B2 → Fi i (Fi j x) = Fi (i + j) x := fun x hx i j hjB2 => by
    have hsrc : (g ^ j) (e.symm (toE x)) ∈ e.source := (hsmall_all j _ (hsymm_B2 x hx)).1
    have hstep1 : Fi i (Fi j x) = fromE (e ((g ^ i) (e.symm (toE (Fi j x))))) := by
      dsimp only [Fi]; rw [radProj_eq_self hjB2]
    rw [hstep1]
    dsimp only [Fi]
    rw [radProj_eq_self hx, hto_from, e.left_inv hsrc, pow_add]
    rfl
  have hFi_inj : ∀ i : ℕ, Set.InjOn (Fi i) B2 := fun i x hx y hy hEq => by
    have hsrcx : (g ^ i) (e.symm (toE x)) ∈ e.source := (hsmall_all i _ (hsymm_B2 x hx)).1
    have hsrcy : (g ^ i) (e.symm (toE y)) ∈ e.source := (hsmall_all i _ (hsymm_B2 y hy)).1
    have htargx : toE x ∈ e.target := hball (htoE_B2 x hx)
    have htargy : toE y ∈ e.target := hball (htoE_B2 y hy)
    have h1 : toE (Fi i x) = toE (Fi i y) := congr_arg toE hEq
    dsimp only [Fi] at h1
    rw [radProj_eq_self hx, radProj_eq_self hy, hto_from, hto_from] at h1
    have h2 : (g ^ i) (e.symm (toE x)) = (g ^ i) (e.symm (toE y)) := e.injOn hsrcx hsrcy h1
    have h3 : e.symm (toE x) = e.symm (toE y) := (g ^ i).injective h2
    have h4 : toE x = toE y := e.symm.injOn htargx htargy h3
    have h5 := congr_arg fromE h4
    rwa [hfrom_to, hfrom_to] at h5
  have h0_B2 : (0 : R3) ∈ B2 := by simp [B2, dot3]
  have hFi1_0_ne : Fi 1 0 ≠ 0 := by
    intro hEq
    have h1 := congr_arg toE hEq
    dsimp only [Fi] at h1
    rw [radProj_eq_self h0_B2, hto_from, htoE_0, pow_one, e.left_inv hy0_src] at h1
    have hsrc1 : g y0 ∈ e.source := by
      have h := (hsmall_all 1 (e.symm (toE 0)) (hsymm_B2 0 h0_B2)).1
      rwa [htoE_0, e.left_inv hy0_src, pow_one] at h
    exact hne_y0 (e.injOn hsrc1 hy0_src h1)
  -- Open box Q = (-2/5, 2/5)^3 and compact Fi-invariant saturation Y ⊆ B2
  let Q : Set R3 := openBox (2 / 5 : ℝ)
  have hQo : IsOpen Q := isOpen_openBox (2 / 5 : ℝ)
  have hQsub : ∀ x ∈ Q, ‖x‖ < 1 := fun x hx => lt_trans ((mem_openBox_iff_norm (by norm_num)).mp hx) (by norm_num)
  have hclQ : closure Q = boxSet (2 / 5 : ℝ) := closure_openBox (by norm_num)
  have hbox25_B2 : ∀ x ∈ boxSet (2 / 5 : ℝ), x ∈ B2 := fun x hx => by
    have hxn : ‖x‖ ≤ 2 / 5 := (mem_boxSet_iff_norm (by norm_num)).mp hx
    have hc : ∀ j : Fin 3, x j ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := fun j => by
      have h1 : |x j| ≤ 2 / 5 := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) hxn
      nlinarith [sq_abs (x j), abs_nonneg (x j)]
    change dot3 x x ≤ 1; unfold dot3
    nlinarith [hc 0, hc 1, hc 2]
  have hFi_box25_B2 : ∀ i : ℕ, ∀ x ∈ boxSet (2 / 5 : ℝ), Fi i x ∈ B2 := fun i x hx => by
    have hxB2 : x ∈ B2 := hbox25_B2 x hx
    have hxn : ‖x‖ ≤ 2 / 5 := (mem_boxSet_iff_norm (by norm_num)).mp hx
    have hdx : dot3 x x ≤ 48 / 100 := by
      have hc : ∀ j : Fin 3, x j ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := fun j => by
        have h1 : |x j| ≤ 2 / 5 := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) hxn
        nlinarith [sq_abs (x j), abs_nonneg (x j)]
      unfold dot3; nlinarith [hc 0, hc 1, hc 2]
    have hsqx : Real.sqrt (dot3 x x) ≤ 7 / 10 := by
      calc Real.sqrt (dot3 x x) ≤ Real.sqrt ((7 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 7 / 10 := Real.sqrt_sq (by norm_num)
    have hsqd : Real.sqrt (dot3 (Fi i x - x) (Fi i x - x)) < 1 / 4 := hFi_small_dot i x hxB2
    have hsqf : Real.sqrt (dot3 (Fi i x) (Fi i x)) < 1 := by
      have heq : Fi i x = x + (Fi i x - x) := by abel
      rw [heq]
      linarith [sqrt_dot3_add_le x (Fi i x - x)]
    change dot3 (Fi i x) (Fi i x) ≤ 1
    nlinarith [Real.sq_sqrt (dot3_nonneg (Fi i x)), Real.sqrt_nonneg (dot3 (Fi i x) (Fi i x))]
  let Y : Set R3 := ⋃ i ∈ Finset.range p, Fi i '' boxSet (2 / 5 : ℝ)
  have hY_comp : IsCompact Y :=
    (Finset.range p).isCompact_biUnion fun i _ => (isCompact_boxSet (2 / 5 : ℝ)).image (hFi_cont i)
  have hY_B2 : Y ⊆ B2 := by
    intro y hy; rw [Set.mem_iUnion₂] at hy
    obtain ⟨i, _, x, hx, rfl⟩ := hy
    exact hFi_box25_B2 i x hx
  have hbox25_Y : boxSet (2 / 5 : ℝ) ⊆ Y := fun x hx =>
    Set.mem_biUnion (Finset.mem_range.mpr hp0) ⟨x, hx, hFi_0 x (hbox25_B2 x hx)⟩
  have hY_inv : ∀ y ∈ Y, ∀ t : ℕ, Fi t y ∈ Y := by
    intro y hy t; rw [Set.mem_iUnion₂] at hy
    obtain ⟨i, _, x, hx, rfl⟩ := hy
    have hixB2 : Fi i x ∈ B2 := hFi_box25_B2 i x hx
    rw [hFi_add x (hbox25_B2 x hx) t i hixB2, fi_mod_period hp0
      (S := Y) (fun z hz k => by
        rw [Set.mem_iUnion₂] at hz; obtain ⟨j, _, u, hu, rfl⟩ := hz
        rw [hFi_add u (hbox25_B2 u hu) k j (hFi_box25_B2 j u hu)]
        have hmod : Fi (k + j) u = Fi ((k + j) % p) u := by
          dsimp only [Fi]; rw [perm_pow_mod hp0 hgp (k + j)]
        rw [hmod]
        exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.mod_lt _ hp0)) ⟨u, hu, rfl⟩)
      (fun z hz k => hFi_per z (hY_B2 hz) k) (hbox25_Y hx) (t + i)]
    exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.mod_lt _ hp0)) ⟨x, hx, rfl⟩
  -- Orbit average fbar
  let fbar : R3 → R3 := fun x => (1 / (p : ℝ)) • ∑ i ∈ Finset.range p, Fi i x
  have hfbar_cont : Continuous fbar := by
    refine continuous_pi fun j => ?_
    have heq : (fun x => fbar x j) = fun x => (1 / (p : ℝ)) * ∑ i ∈ Finset.range p, Fi i x j := by
      ext x; simp [fbar]
    rw [heq]
    exact continuous_const.mul (continuous_finsetSum (Finset.range p) fun i _ => (continuous_apply j).comp (hFi_cont i))
  have hfbar_close : ∀ x ∈ B2, ‖fbar x - x‖ < 1 / 4 := fun x hx => by
    have hdiff : fbar x - x = (1 / (p : ℝ)) • ∑ i ∈ Finset.range p, (Fi i x - x) := by
      dsimp only [fbar]
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hpr.ne']
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum_lt : ‖∑ i ∈ Finset.range p, (Fi i x - x)‖ < (p : ℝ) * (1 / 4) := by
      calc ‖∑ i ∈ Finset.range p, (Fi i x - x)‖
          ≤ ∑ i ∈ Finset.range p, ‖Fi i x - x‖ := norm_sum_le _ _
        _ < ∑ _i ∈ Finset.range p, (1 / 4 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hp0.ne') fun i _ => hFi_small i x hx
        _ = (p : ℝ) * (1 / 4) := by simp
    calc (1 / (p : ℝ)) * ‖∑ i ∈ Finset.range p, (Fi i x - x)‖
        < (1 / (p : ℝ)) * ((p : ℝ) * (1 / 4)) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = 1 / 4 := by field_simp [hpr.ne']
  have hfbar_inv : ∀ y ∈ Y, ∀ t : ℕ, fbar (Fi t y) = fbar y := fun y hy t => by
    dsimp only [fbar]; congr 1
    have hterm : ∀ i ∈ Finset.range p, Fi i (Fi t y) = Fi ((i + t) % p) y := fun i _ => by
      rw [hFi_add y (hY_B2 hy) i t (hY_B2 (hY_inv y hy t))]
      dsimp only [Fi]; rw [perm_pow_mod hp0 hgp (i + t)]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun i _ => (i + t) % p) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hp0)) ?_ ?_ (fun _ _ => rfl)
    · intro i1 hi1 i2 hi2 hEq
      have h1 := Finset.mem_range.mp hi1
      have h2 := Finset.mem_range.mp hi2
      have hmod1 : (i1 + t) % p = (i2 + t) % p := hEq
      have hmod2 : ((i1 + t) % p + (p - t % p)) % p = ((i2 + t) % p + (p - t % p)) % p := by rw [hmod1]
      have hred : ∀ a < p, ((a + t) % p + (p - t % p)) % p = a := fun a ha => by
        rw [Nat.mod_add_mod]
        have hlt : t % p < p := Nat.mod_lt t hp0
        have heq : a + t + (p - t % p) = a + p * (t / p + 1) := by
          have hdiv := Nat.div_add_mod t p
          rw [mul_add, mul_one]; omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      rwa [hred i1 h1, hred i2 h2] at hmod2
    · intro k hk
      have hklt := Finset.mem_range.mp hk
      let i := (k + (p - t % p)) % p
      refine ⟨i, Finset.mem_range.mpr (Nat.mod_lt _ hp0), ?_⟩
      dsimp only [i]
      rw [Nat.mod_add_mod]
      have hlt : t % p < p := Nat.mod_lt t hp0
      have heq : k + (p - t % p) + t = k + p * (t / p + 1) := by
        have hdiv := Nat.div_add_mod t p
        rw [mul_add, mul_one]; omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hklt]
  -- Global degree of fbar on Q is 1
  have hdeg_fbar : heinzDeg Q fbar 0 = 1 := by
    let H : ℝ × R3 → R3 := fun q => (1 - q.1) • q.2 + q.1 • fbar q.2
    have hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ boxSet 1) :=
      (((continuous_const.sub continuous_fst).smul continuous_snd).add
        (continuous_fst.smul (hfbar_cont.comp continuous_snd))).continuousOn
    have hHav : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Q, H (t, x) ≠ 0 := fun t ht x hx hEq => by
      have hxnorm : ‖x‖ = 2 / 5 := frontier_openBox_norm (by norm_num) hx
      have hxB2 : x ∈ B2 := hbox25_B2 x (hclQ ▸ hx.1)
      have hcl : ‖fbar x - x‖ < 1 / 4 := hfbar_close x hxB2
      have hdiff : H (t, x) - x = t • (fbar x - x) := by dsimp [H]; ext j; simp; ring
      have hnd : ‖H (t, x) - x‖ < 1 / 4 := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg (fbar x - x)]
      rw [hEq, zero_sub, norm_neg, hxnorm] at hnd
      linarith
    have hhom := heinzDeg_homotopy hQo hQsub hH hHav
    have hH0 : (fun x => H (0, x)) = id := by ext x j; simp [H]
    have hH1 : (fun x => H (1, x)) = fbar := by ext x j; simp [H]
    rw [hH0, hH1] at hhom
    rw [← hhom]
    exact heinzDeg_id hQo hQsub (by rw [mem_openBox_iff_norm (by norm_num)]; norm_num)
  -- Fixed-point set Fix ⊆ Y and free-action open invariant set W ⊆ Q
  let Fix : Set R3 := {y ∈ Y | Fi 1 y = y}
  have hFix_comp : IsCompact Fix :=
    hY_comp.of_isClosed_subset
      (hY_comp.isClosed.inter (isClosed_eq (hFi_cont 1) continuous_id))
      (fun _ hy => hy.1)
  have hFix_all : ∀ y ∈ Fix, ∀ i : ℕ, Fi i y = y := fun y hy i => by
    induction i with
    | zero => exact hFi_0 y (hY_B2 hy.1)
    | succ k ih =>
      rw [show k + 1 = 1 + k by omega, ← hFi_add y (hY_B2 hy.1) 1 k (hY_B2 (hY_inv y hy.1 k)), ih, hy.2]
  have hFix_fbar : ∀ y ∈ Fix, fbar y = y := fun y hy => by
    dsimp only [fbar]
    have hsum : ∑ i ∈ Finset.range p, Fi i y = ∑ _i ∈ Finset.range p, y :=
      Finset.sum_congr rfl fun i _ => hFix_all y hy i
    rw [hsum, Finset.sum_const, Finset.card_range]
    ext j; simp; field_simp [hpr.ne']
  have h0_notFix : (0 : R3) ∉ Fix := fun h => hFi1_0_ne h.2
  obtain ⟨dfix, hdfix_pos, hdfix⟩ : ∃ dfix > 0, ∀ y ∈ Fix, dfix ≤ ‖y‖ := by
    by_cases hne : Fix.Nonempty
    · obtain ⟨y1, hy1, hmin⟩ := hFix_comp.exists_isMinOn hne continuous_norm.continuousOn
      have hne0 : y1 ≠ 0 := fun h0 => h0_notFix (h0 ▸ hy1)
      exact ⟨‖y1‖, norm_pos_iff.mpr hne0, fun y hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun y hy => (hne ⟨y, hy⟩).elim⟩
  let ε := min (1 / 100 : ℝ) (dfix / 2)
  have hεpos : 0 < ε := lt_min (by norm_num) (by linarith)
  let W : Set R3 := {x ∈ Q | ‖fbar x‖ < ε}
  have hWo : IsOpen W := hQo.inter (isOpen_lt hfbar_cont.norm continuous_const)
  have hW_sub_Q : W ⊆ Q := fun _ hx => hx.1
  have hW_sub_Y : W ⊆ Y := fun x hx => hbox25_Y ((mem_boxSet_iff_norm (by norm_num)).mpr ((mem_openBox_iff_norm (by norm_num)).mp hx.1).le)
  have hW_norm : ∀ x ∈ W, ‖x‖ < 26 / 100 := fun x hx => by
    have h1 : ‖fbar x - x‖ < 1 / 4 := hfbar_close x (hY_B2 (hW_sub_Y hx))
    have h2 : ‖fbar x‖ < 1 / 100 := lt_of_lt_of_le hx.2 (min_le_left _ _)
    have htri : ‖x‖ ≤ ‖fbar x‖ + ‖fbar x - x‖ := by
      calc ‖x‖ = ‖fbar x - (fbar x - x)‖ := by congr 1; abel
        _ ≤ ‖fbar x‖ + ‖fbar x - x‖ := norm_sub_le _ _
    linarith
  have hW_inv : ∀ x ∈ W, ∀ i : ℕ, Fi i x ∈ W := fun x hx i => by
    have hixY : Fi i x ∈ Y := hY_inv x (hW_sub_Y hx) i
    have hfb : fbar (Fi i x) = fbar x := hfbar_inv x (hW_sub_Y hx) i
    have hfb_lt : ‖fbar (Fi i x)‖ < ε := by rw [hfb]; exact hx.2
    have h1 : ‖fbar (Fi i x) - Fi i x‖ < 1 / 4 := hfbar_close (Fi i x) (hY_B2 hixY)
    have h2 : ‖fbar (Fi i x)‖ < 1 / 100 := lt_of_lt_of_le hfb_lt (min_le_left _ _)
    have htri : ‖Fi i x‖ ≤ ‖fbar (Fi i x)‖ + ‖fbar (Fi i x) - Fi i x‖ := by
      calc ‖Fi i x‖ = ‖fbar (Fi i x) - (fbar (Fi i x) - Fi i x)‖ := by congr 1; abel
        _ ≤ ‖fbar (Fi i x)‖ + ‖fbar (Fi i x) - Fi i x‖ := norm_sub_le _ _
    refine ⟨(mem_openBox_iff_norm (by norm_num)).mpr (by linarith), hfb_lt⟩
  have hW_free : ∀ x ∈ W, ∀ i < p, ∀ j < p, Fi i x = Fi j x → i = j := by
    intro x hx i hi j hj hEq
    by_contra hne
    have hnotFix : Fi 1 x ≠ x := by
      intro hfix
      have hxFix : x ∈ Fix := ⟨hW_sub_Y hx, hfix⟩
      have hge := hdfix x hxFix
      have hlt : ‖x‖ < dfix / 2 := by
        rw [← hFix_fbar x hxFix]; exact lt_of_lt_of_le hx.2 (min_le_right _ _)
      linarith
    -- From Fi i x = Fi j x with i ≠ j < p, deduce Fi d x = x for 0 < d < p, then Fi 1 x = x via prime p
    have hd_ex : ∃ d, 0 < d ∧ d < p ∧ Fi d x = x := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨j - i, by omega, by omega, ?_⟩
        have h1 := congr_arg (Fi (p - i)) hEq
        have hW0 : ∀ y ∈ W, Fi 0 y = y := fun y hy => hFi_0 y (hY_B2 (hW_sub_Y hy))
        have hWadd : ∀ y ∈ W, ∀ a b, Fi a (Fi b y) = Fi (a + b) y := fun y hy a b =>
          hFi_add y (hY_B2 (hW_sub_Y hy)) a b (hY_B2 (hW_sub_Y (hW_inv y hy b)))
        have hWper : ∀ y ∈ W, ∀ a, Fi (a + p) y = Fi a y := fun y hy a => hFi_per y (hY_B2 (hW_sub_Y hy)) a
        rw [fi_inv_right hp0 hW_inv hW0 hWadd hWper hx hi, hWadd x hx (p - i) j,
            show p - i + j = (j - i) + p by omega, hWper x hx] at h1
        exact h1.symm
      · refine ⟨i - j, by omega, by omega, ?_⟩
        have h1 := congr_arg (Fi (p - j)) hEq
        have hW0 : ∀ y ∈ W, Fi 0 y = y := fun y hy => hFi_0 y (hY_B2 (hW_sub_Y hy))
        have hWadd : ∀ y ∈ W, ∀ a b, Fi a (Fi b y) = Fi (a + b) y := fun y hy a b =>
          hFi_add y (hY_B2 (hW_sub_Y hy)) a b (hY_B2 (hW_sub_Y (hW_inv y hy b)))
        have hWper : ∀ y ∈ W, ∀ a, Fi (a + p) y = Fi a y := fun y hy a => hFi_per y (hY_B2 (hW_sub_Y hy)) a
        rw [fi_inv_right hp0 hW_inv hW0 hWadd hWper hx hj, hWadd x hx (p - j) i,
            show p - j + i = (i - j) + p by omega, hWper x hx] at h1
        exact h1
    obtain ⟨d, hd0, hdp, hFd⟩ := hd_ex
    have hmul_fix : ∀ k : ℕ, Fi (k * d) x = x := by
      intro k
      induction k with
      | zero => simpa using hFi_0 x (hY_B2 (hW_sub_Y hx))
      | succ k ih =>
        rw [Nat.succ_mul, add_comm, ← hFi_add x (hY_B2 (hW_sub_Y hx)) d (k * d) (hY_B2 (hW_sub_Y (hW_inv x hx (k * d)))), ih, hFd]
    have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd0 hdp)).symm
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k * d) % p = 1 := by
      -- Since gcd(d, p) = 1, ZMod.unitOfCoprime or Nat.exists_mul_emod_eq_one_of_coprime
      exact ⟨(Nat.gcdA d p % (p : ℤ)).toNat, by
        have hbez : (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p = 1 := by
          have h := Nat.gcd_eq_gcd_ab d p; rw [hcop.gcd_eq_one] at h; push_cast at h; linarith
        have hnn : 0 ≤ Nat.gcdA d p % (p : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hp0.ne')
        have hcast : (((Nat.gcdA d p % (p : ℤ)).toNat : ℕ) : ℤ) = Nat.gcdA d p % (p : ℤ) :=
          Int.toNat_of_nonneg hnn
        have hmodZ : (((Nat.gcdA d p % (p : ℤ)).toNat * d : ℕ) : ℤ) % (p : ℤ) = 1 % (p : ℤ) := by
          push_cast; rw [hcast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm]
          have h1 : (d : ℤ) * Nat.gcdA d p = 1 + (p : ℤ) * (-Nat.gcdB d p) := by linarith
          rw [h1, Int.add_mul_emod_self_left]
        have h1mod : (1 : ℤ) % (p : ℤ) = (1 : ℤ) := Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp.one_lt)
        rw [h1mod] at hmodZ
        exact_mod_cast hmodZ⟩
    have h1 : Fi (k * d) x = Fi 1 x := by
      rw [fi_mod_period hp0 hW_inv (fun y hy a => hFi_per y (hY_B2 (hW_sub_Y hy)) a) hx (k * d), hk]
    exact hnotFix (h1.symm.trans (hmul_fix k))
  have hfbar_zeros : ∀ x ∈ boxSet (2 / 5 : ℝ), fbar x = 0 → x ∈ W := fun x hx h0x => by
    have hcl : ‖fbar x - x‖ < 1 / 4 := hfbar_close x (hbox25_B2 x hx)
    rw [h0x, zero_sub, norm_neg] at hcl
    refine ⟨(mem_openBox_iff_norm (by norm_num)).mpr (by linarith), ?_⟩
    rw [h0x, norm_zero]; exact hεpos
  -- Apply Section 8 equivariant perturbation
  obtain ⟨F, Z, σ, hFc, hFout, hFzeros, hZW, hZinv, hσinv, hZloc⟩ :=
    exists_equivariant_perturbation hp hFi_cont hWo hW_norm hW_inv
      (fun x hx => hFi_0 x (hY_B2 (hW_sub_Y hx)))
      (fun x hx i j => hFi_add x (hY_B2 (hW_sub_Y hx)) i j (hY_B2 (hW_sub_Y (hW_inv x hx j))))
      (fun x hx i => hFi_per x (hY_B2 (hW_sub_Y hx)) i)
      hW_free hfbar_cont (fun x hx i => hfbar_inv x (hW_sub_Y hx) i) hfbar_zeros
  -- Global degree of F on Q is still 1 (F = fbar on frontier Q)
  have hdeg_F : heinzDeg Q F 0 = 1 := by
    have hfr_notW : ∀ x ∈ frontier Q, x ∉ W := fun x hx hxW =>
      hx.2 (by rw [hQo.interior_eq]; exact hW_sub_Q hxW)
    have hfr_eq : ∀ x ∈ frontier Q, F x = fbar x := fun x hx =>
      hFout x ((mem_boxSet_iff_norm zero_le_one).mpr (by rw [frontier_openBox_norm (by norm_num) hx]; norm_num)) (hfr_notW x hx)
    let H : ℝ × R3 → R3 := fun q => (1 - q.1) • fbar q.2 + q.1 • F q.2
    have hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ boxSet 1) :=
      (((continuous_const.sub continuous_fst).continuousOn.smul (hfbar_cont.comp continuous_snd).continuousOn).add
        (continuous_fst.continuousOn.smul (hFc.comp continuousOn_snd (fun p hp => hp.2))))
    have hHav : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Q, H (t, x) ≠ 0 := fun t _ x hx hEq => by
      have h1 : H (t, x) = fbar x := by
        dsimp [H]; rw [hfr_eq x hx]; ext j; simp; ring
      rw [h1] at hEq
      exact hfr_notW x hx (hfbar_zeros x (hclQ ▸ hx.1) hEq)
    have hhom := heinzDeg_homotopy hQo hQsub hH hHav
    have hH0 : (fun x => H (0, x)) = fbar := by ext x j; simp [H]
    have hH1 : (fun x => H (1, x)) = F := by ext x j; simp [H]
    rw [hH0, hH1] at hhom
    rw [← hhom, hdeg_fbar]
  -- Local degree at each z ∈ Z equals (σ z : ℝ)
  choose ρz hρz_pos lz hlz_lt Az hAz_det hAz_sgn hBz_W hFz_lin using fun z : {z // z ∈ Z} => hZloc z.1 z.2
  -- Cleanly pick uniform separation radius dZ across Z × Z
  have hrad_Z : ∃ rZ : {z // z ∈ Z} → ℝ,
      (∀ z, 0 < rZ z) ∧
      (∀ z, Metric.closedBall z.1 (rZ z) ⊆ Metric.ball z.1 (ρz z)) ∧
      (∀ z1 z2 : {z // z ∈ Z}, z1 ≠ z2 → Disjoint (Metric.ball z1.1 (rZ z1)) (Metric.ball z2.1 (rZ z2))) := by
    have hpw : ∀ q : {z // z ∈ Z} × {z // z ∈ Z}, ∃ d > 0, q.1 ≠ q.2 → 2 * d < dist q.1.1 q.2.1 := fun ⟨z1, z2⟩ => by
      by_cases h : z1 = z2
      · exact ⟨1, zero_lt_one, fun hne => (hne h).elim⟩
      · have hpos : 0 < dist z1.1 z2.1 := dist_pos.mpr fun hEq => h (Subtype.ext hEq)
        exact ⟨dist z1.1 z2.1 / 3, by linarith, fun _ => by linarith⟩
    choose dq hdqp hdq using hpw
    let dmin := if hne : (Finset.univ : Finset ({z // z ∈ Z} × {z // z ∈ Z})).Nonempty then
      (Finset.univ : Finset ({z // z ∈ Z} × {z // z ∈ Z})).inf' hne dq else 1
    have hdmin_pos : 0 < dmin := by
      dsimp only [dmin]; split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun q _ => hdqp q
      · exact zero_lt_one
    refine ⟨fun z => min (ρz z / 2) dmin, fun z => lt_min (by linarith [hρz_pos z]) hdmin_pos,
      fun z => Metric.closedBall_subset_ball (by linarith [min_le_left (ρz z / 2) dmin, hρz_pos z]), ?_⟩
    intro z1 z2 hne
    refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
    have h1 : dist y z1.1 < dmin := lt_of_lt_of_le (Metric.mem_ball.mp hy1) (min_le_right _ _)
    have h2 : dist y z2.1 < dmin := lt_of_lt_of_le (Metric.mem_ball.mp hy2) (min_le_right _ _)
    have hneU : (Finset.univ : Finset ({z // z ∈ Z} × {z // z ∈ Z})).Nonempty := ⟨(z1, z2), Finset.mem_univ _⟩
    have hdle : dmin ≤ dq (z1, z2) := by
      dsimp only [dmin]; rw [dif_pos hneU]; exact Finset.inf'_le dq (Finset.mem_univ (z1, z2))
    have hgt : 2 * dq (z1, z2) < dist z1.1 z2.1 := hdq (z1, z2) hne
    have htri := dist_triangle z1.1 y z2.1
    rw [dist_comm z1.1 y] at htri
    linarith
  obtain ⟨rZ, hrZ_pos, hrZ_sub, hrZ_disj⟩ := hrad_Z
  -- Big open box Qbig = (-11/20, 11/20)^3 with closure Qbig = boxSet (11/20) ⊆ B2
  let Qbig : Set R3 := openBox (11 / 20 : ℝ)
  have hQbig_o : IsOpen Qbig := isOpen_openBox (11 / 20 : ℝ)
  have hQbig_sub : ∀ x ∈ Qbig, ‖x‖ < 1 := fun x hx => lt_trans ((mem_openBox_iff_norm (by norm_num)).mp hx) (by norm_num)
  have hclQbig : closure Qbig = boxSet (11 / 20 : ℝ) := closure_openBox (by norm_num)
  have hQbig_B2 : ∀ x ∈ closure Qbig, x ∈ B2 := fun x hx => by
    rw [hclQbig] at hx
    have hxn : ‖x‖ ≤ 11 / 20 := (mem_boxSet_iff_norm (by norm_num)).mp hx
    have hc : ∀ j : Fin 3, x j ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := fun j => by
      have h1 : |x j| ≤ 11 / 20 := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) hxn
      nlinarith [sq_abs (x j), abs_nonneg (x j)]
    change dot3 x x ≤ 1; unfold dot3
    nlinarith [hc 0, hc 1, hc 2]
  -- Compute local degree on B z = ball z (rZ z) for every z ∈ Z
  have hloc_deg : ∀ z : {z // z ∈ Z}, heinzDeg (Metric.ball z.1 (rZ z)) F 0 = (σ z.1 : ℝ) := fun z =>
    local_deg_linear_fi hFc (hFi_cont (lz z)) (hrZ_pos z) (hAz_det z) (hAz_sgn z)
      ((Metric.ball_subset_closedBall.trans (hrZ_sub z)).trans (hBz_W z))
      (Metric.closure_ball_subset_closedBall.trans (hrZ_sub z))
      (hBz_W z) (hW_sub_Y.trans hY_B2) hW_norm (hZW z.1 z.2)
      (hW_inv z.1 (hZW z.1 z.2) (lz z)) (hFz_lin z) (hFi_inj (lz z)) (hFi_small (lz z)) hQbig_B2
  -- Sum local degrees over all z ∈ Z
  have hsum_deg : heinzDeg Q F 0 = ∑ z : {z // z ∈ Z}, (σ z.1 : ℝ) := by
    have hdisj := heinzDeg_disjoint_sum (Finset.univ : Finset {z // z ∈ Z}) hQo hQsub
      (V := fun z => Metric.ball z.1 (rZ z))
      (fun _ _ => isOpen_ball)
      (fun z _ => ((Metric.ball_subset_closedBall.trans (hrZ_sub z)).trans (hBz_W z)).trans hW_sub_Q)
      (fun z1 _ z2 _ hne => hrZ_disj z1 z2 hne)
      hFc
      (fun x hx hFx0 => by
        have hxZ : x ∈ Z := (hFzeros x (hclQ ▸ hx)).mp hFx0
        exact ⟨⟨x, hxZ⟩, Finset.mem_univ _, Metric.mem_ball_self (hrZ_pos ⟨x, hxZ⟩)⟩)
    rw [hdisj]
    exact Finset.sum_congr rfl fun z _ => hloc_deg z
  have hsum_eq : (∑ z : {z // z ∈ Z}, (σ z.1 : ℝ)) = ((∑ z ∈ Z, σ z : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    exact Finset.sum_coe_sort Z (fun z => (σ z : ℝ))
  -- Apply orbit-sum divisibility: p ∣ ∑ z ∈ Z, σ z
  obtain ⟨m_orb, hm_orb⟩ := dvd_sum_of_free_orbit hp0
    (fun z hz => hFi_0 z (hY_B2 (hW_sub_Y (hZW z hz))))
    (fun z hz i j => hFi_add z (hY_B2 (hW_sub_Y (hZW z hz))) i j (hY_B2 (hW_sub_Y (hW_inv z (hZW z hz) j))))
    (fun z hz i => hFi_per z (hY_B2 (hW_sub_Y (hZW z hz))) i)
    hZinv
    (fun z hz => hW_free z (hZW z hz))
    hσinv
  have h1_eq : (1 : ℝ) = (((p : ℤ) * m_orb : ℤ) : ℝ) := by
    rw [← hm_orb, ← hsum_eq, ← hsum_deg, hdeg_F]
  have h1_int : (1 : ℤ) = (p : ℤ) * m_orb := by exact_mod_cast h1_eq
  have hdvdZ : (p : ℤ) ∣ (1 : ℤ) := ⟨m_orb, h1_int⟩
  have hdvdN : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hdvdZ)
  exact hp.ne_one (Nat.dvd_one.mp hdvdN)

end

end OMA.P_Hilbert5_dim3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H2_R1.H1 :=
  OMA.P_Hilbert5_dim3_R1_H2_R1_H1.newman_local_dim3
