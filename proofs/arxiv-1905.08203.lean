import OMAStatements.S_arxiv_1905_08203

namespace OMA.S_arxiv_1905_08203

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable def dualPower (n : ℕ) : ℝ := (criticalPower n + 1) / criticalPower n

noncomputable def lpSize {n : ℕ} (r : ℝ) (u : Space n → ℝ) : ℝ :=
  (eLpNorm u (ENNReal.ofReal r) volume).toReal

noncomputable def dirichlet {n : ℕ} (g h : Space n → Space n) : ℝ :=
  ∫ x, ∑ j, g x j * h x j

noncomputable def sourceTerm {n : ℕ} (u : Space n → ℝ) (x : Space n) : ℝ :=
  u x * Real.rpow |u x| (criticalPower n - 1)

noncomputable def dilationCoord {n : ℕ} (z : Space n) (s : ℝ) (x : Space n) : ℝ :=
  (s ^ 2 * squaredDistance x z - 1) / (1 + s ^ 2 * squaredDistance x z)

noncomputable def tangentMode {n : ℕ} (z : Space n) (s : ℝ) (b : Space n) (t : ℝ)
    (x : Space n) : ℝ :=
  bubble z s x * ((∑ j, b j * (2 * s * (x j - z j) /
    (1 + s ^ 2 * squaredDistance x z))) + t * dilationCoord z s x)

noncomputable def modeSize {n : ℕ} (b : Space n) (t : ℝ) : ℝ :=
  Real.sqrt ((∑ j, (b j) ^ 2) + t ^ 2)

noncomputable def potential {n : ℕ} (z : Space n) (s : ℝ)
    (w v : Space n → ℝ) : ℝ :=
  ∫ x, Real.rpow (bubble z s x) (criticalPower n - 1) * w x * v x

def NormalAt {n : ℕ} (z : Space n) (s : ℝ) (h : Space n → Space n) : Prop :=
  ∀ (b : Space n) (t : ℝ), dirichlet h (partialDeriv (tangentMode z s b t)) = 0

def ProbeBound {n : ℕ} (z : Space n) (s : ℝ) (w : Space n → ℝ)
    (h : Space n → Space n) (A : ℝ) : Prop :=
  ∀ (v : Space n → ℝ) (k : Space n → Space n), HasWeakGradient v k →
    gradientNorm k ≤ 1 → (∀ x, |v x| ≤ bubble z s x) →
    |dirichlet h k - criticalPower n * potential z s w v| ≤ A

noncomputable def pairSize {n : ℕ} (z y : Space n) (s t : ℝ) : ℝ :=
  Real.rpow (s / t + t / s + s * t * squaredDistance z y) (-((n : ℝ) - 2) / 2)

noncomputable def pairMass {n : ℕ} (z y : Space n) (s t : ℝ) : ℝ :=
  ∫ x, Real.rpow (bubble z s x) (criticalPower n) * bubble y t x

noncomputable def pairMoment {n : ℕ} (z y : Space n) (s t : ℝ) : ℝ :=
  ∫ x, Real.rpow (bubble z s x) (criticalPower n) * bubble y t x * dilationCoord z s x

noncomputable def overlap {n : ℕ} (z y : Space n) (s t : ℝ) (x : Space n) : ℝ :=
  Real.rpow (bubble z s x) (criticalPower n - 1) * bubble y t x

noncomputable def interactionWeight {n m : ℕ} (z : Fin m → Space n)
    (s : Fin m → ℝ) (i j : Fin m) : ℝ :=
  if i = j then 0 else pairSize (z i) (z j) (s i) (s j)

noncomputable def interactionMoment {n m : ℕ} (z : Fin m → Space n)
    (s : Fin m → ℝ) (i j : Fin m) : ℝ :=
  if i = j then 0 else pairMoment (z i) (z j) (s i) (s j)

noncomputable def totalWeight {n m : ℕ} (z : Fin m → Space n) (s : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, interactionWeight z s i j

noncomputable def remainderFun {n m : ℕ} (u : Space n → ℝ) (z : Fin m → Space n)
    (s : Fin m → ℝ) (x : Space n) : ℝ :=
  u x - ∑ i, bubble (z i) (s i) x

noncomputable def remainderGrad {n m : ℕ} (g : Space n → Space n) (z : Fin m → Space n)
    (s : Fin m → ℝ) (x : Space n) (j : Fin n) : ℝ :=
  g x j - ∑ i, bubbleGradient (z i) (s i) x j

def EnergyEstimates (n : ℕ) : Prop :=
  ∃ S : ℝ, 0 < S ∧
    ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
      (∀ ε : ℝ, 0 < ε → ∃ φ : Space n → ℝ, IsTest φ ∧
        lpSize (criticalPower n + 1) (u - φ) < ε ∧ gradientNorm (g - partialDeriv φ) < ε) ∧
      lpSize (criticalPower n + 1) u ≤ S * gradientNorm g ∧
      0 ≤ residualNorm u g ∧
      ∀ (v : Space n → ℝ) (k : Space n → Space n), HasWeakGradient v k →
        |dirichlet g k - ∫ x, sourceTerm u x * v x| ≤ residualNorm u g * gradientNorm k

def ProfileEstimates (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (z : Space n) (s : ℝ), 0 < s →
      HasWeakGradient (bubble z s) (bubbleGradient z s) ∧
      lpSize (criticalPower n + 1) (bubble z s) ≤ C ∧
      (∀ (v : Space n → ℝ) (k : Space n → Space n), HasWeakGradient v k →
        dirichlet (bubbleGradient z s) k =
          ∫ x, Real.rpow (bubble z s x) (criticalPower n) * v x) ∧
      ∀ (b : Space n) (t : ℝ),
        let T := tangentMode z s b t
        HasWeakGradient T (partialDeriv T) ∧
        (∀ x, |T x| ≤ C * modeSize b t * bubble z s x) ∧
        gradientNorm (partialDeriv T) ≤ C * modeSize b t ∧
        modeSize b t ≤ C * gradientNorm (partialDeriv T) ∧
        ∀ (v : Space n → ℝ) (k : Space n → Space n), HasWeakGradient v k →
          dirichlet k (partialDeriv T) = criticalPower n * potential z s v T

def SpectralEstimate (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
    ∀ (z : Space n) (s : ℝ), 0 < s →
    ∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h → NormalAt z s h →
    ∀ A : ℝ, 0 ≤ A → ProbeBound z s w h A →
      potential z s w w ≤ L * A ^ 2 + ε * gradientNorm h ^ 2

def PairEstimates (n : ℕ) : Prop :=
  ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
    ∀ (z y : Space n) (s t : ℝ), 0 < s → 0 < t →
      let q := pairSize z y s t
      b * q ≤ pairMass z y s t ∧ pairMass z y s t ≤ B * q ∧
      MemLp (overlap z y s t) (ENNReal.ofReal (dualPower n)) volume ∧
      lpSize (dualPower n) (overlap z y s t) ≤ B * q ∧
      -(B * q) ≤ pairMoment z y s t ∧
      (t ≤ s → q ≤ b → b * q ≤ pairMoment z y s t)

section
open Filter Topology
open scoped ENNReal NNReal

variable {n : ℕ}

-- Exponents and smooth compact tests.
private theorem enCrit (hn : 3 ≤ n) : 1 < criticalPower n := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold criticalPower
  rw [lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 2)]
  linarith

private theorem enExp (hn : 3 ≤ n) :
    1 ≤ ENNReal.ofReal (criticalPower n + 1) := by
  exact ENNReal.one_le_ofReal.mpr (by linarith [enCrit hn])

private theorem enPos (hn : 3 ≤ n) : 0 < criticalPower n + 1 := by
  linarith [enCrit hn]

private theorem enDim (hn : 3 ≤ n) :
    1 / (criticalPower n + 1) = 1 / (2 : ℝ) - 1 / (n : ℝ) := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h2 : (n : ℝ) ≠ 0 := by linarith
  have hc := enPos hn
  unfold criticalPower at *
  have hh : (n : ℝ) + 2 + ((n : ℝ) - 2) ≠ 0 := by linarith
  field_simp
  ring

private theorem enAnyPartial {f : Space n → ℝ} (hf : IsTest f) (i : Fin n)
    (p : ℝ≥0∞) :
    MemLp (fun x => partialDeriv f x i) p volume := by
  let e : Space n := fun j => if j = i then 1 else 0
  have hc : Continuous (fun x => fderiv ℝ f x e) :=
    (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact hc.memLp_of_hasCompactSupport (hf.2.fderiv_apply ℝ e)

private theorem enPartial {f : Space n → ℝ} (hf : IsTest f) (i : Fin n) :
    MemLp (fun x => partialDeriv f x i) 2 volume :=
  enAnyPartial hf i 2

private theorem enScale {f : Space n → ℝ} (hf : IsTest f) (c : ℝ) :
    IsTest (fun x => c * f x) ∧ partialDeriv (fun x => c * f x) =
      fun x i => c * partialDeriv f x i := by
  refine ⟨⟨contDiff_const.mul hf.1, hf.2.mul_left⟩, ?_⟩
  funext x i
  unfold partialDeriv
  have hd := (hf.1.differentiable (by simp) x).hasFDerivAt.const_mul c
  rw [show fderiv ℝ (fun y => c * f y) x = _ from hd.fderiv]
  simp

private theorem enScaleGrad (k : Space n → Space n) {c : ℝ} (hc : 0 ≤ c) :
    gradientNorm (fun x i => c * k x i) = c * gradientNorm k := by
  unfold gradientNorm
  simp only [mul_pow, ← Finset.mul_sum, integral_const_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem enResNN (u : Space n → ℝ) (g : Space n → Space n) :
    0 ≤ residualNorm u g := by
  apply Real.sSup_nonneg
  rintro r ⟨φ, -, -, rfl⟩
  exact abs_nonneg _

-- The domain of the derivative carries the sup norm. Expand its argument in coordinates.
private theorem enOp (f : Space n → ℝ) (x : Space n) :
    ‖fderiv ℝ f x‖ ≤ ∑ i, |partialDeriv f x i| := by
  let e := fun i : Fin n => fun j : Fin n => if j = i then (1 : ℝ) else 0
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _)
  intro y
  have hy : ∑ i, y i • e i = y := by
    ext j
    simp [Finset.sum_apply, e]
  calc
    _ = ‖fderiv ℝ f x (∑ i, y i • e i)‖ := by rw [hy]
    _ ≤ ∑ i, ‖y i • fderiv ℝ f x (e i)‖ := by
      rw [map_sum]
      simp only [map_smul]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (norm_nonneg _)

-- Use MemLp before converting the extended norm in an estimate.
private noncomputable def enSize (p : ℝ≥0∞) (u : Space n → ℝ) : ℝ :=
  (eLpNorm u p volume).toReal

private theorem enNN {p : ℝ≥0∞} (u : Space n → ℝ) : 0 ≤ enSize p u :=
  ENNReal.toReal_nonneg

private theorem enTriangle {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u v : Space n → ℝ} (hu : MemLp u p volume) (hv : MemLp v p volume) :
    enSize p (u + v) ≤ enSize p u + enSize p v := by
  unfold enSize
  have a := hu.eLpNorm_ne_top
  have b := hv.eLpNorm_ne_top
  rw [← ENNReal.toReal_add a b]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨a,b⟩)
    (eLpNorm_add_le hu.1 hv.1 hp)

private theorem enNormLim {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : Space n → ℝ} {v : ℕ → Space n → ℝ} (hu : MemLp u p volume)
    (hv : ∀ l, MemLp (v l) p volume)
    (hd : Tendsto (fun l => enSize p (u - v l)) atTop (𝓝 0)) :
    Tendsto (fun l => enSize p (v l)) atTop (𝓝 (enSize p u)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hd
  intro l
  have h₁ := enTriangle hp (hu.sub (hv l)) (hv l)
  have h₂ := enTriangle hp (hv l |>.sub hu) hu
  have he : enSize p (v l - u) = enSize p (u - v l) := by
    unfold enSize
    rw [← neg_sub, eLpNorm_neg]
  rw [sub_add_cancel] at h₁
  rw [sub_add_cancel, he] at h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private theorem enSizeLp {p : ℝ≥0∞} {f : Space n → ℝ} (h : MemLp f p volume) :
    enSize p f = lpNorm f p volume := by
  simp [enSize, lpNorm, h.1]

set_option maxHeartbeats 1200000 in
private theorem enMul {p q r : ℝ≥0∞} [ENNReal.HolderTriple q p r]
    {u v : Space n → ℝ} (hu : MemLp u q volume) (hv : MemLp v p volume) :
    enSize r (u * v) ≤ enSize q u * enSize p v := by
  unfold enSize
  rw [← ENNReal.toReal_mul]
  have ht := eLpNorm_smul_le_mul_eLpNorm (r := r) (p := q) (q := p)
    (f := v) (φ := u) hv.1 hu.1
  have hmul : u • v = u * v := by
    funext x
    exact smul_eq_mul (u x) (v x)
  rw [hmul] at ht
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top hv.eLpNorm_ne_top) ht

private theorem enPair {p q : ℝ≥0∞} [ENNReal.HolderTriple q p 1]
    {u v : Space n → ℝ} (hu : MemLp u q volume) (hv : MemLp v p volume) :
    |∫ x, u x * v x| ≤ enSize q u * enSize p v := by
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi : AEStronglyMeasurable (fun x => u x * v x) volume :=
    (hu.integrable_mul hv).aestronglyMeasurable
  rw [integral_norm_eq_lintegral_enorm hi]
  have h := enMul (r := 1) hu hv
  unfold enSize at h
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  exact h

private theorem enPairLim {p q : ℝ≥0∞} [ENNReal.HolderTriple q p 1]
    {u v : Space n → ℝ} {w : ℕ → Space n → ℝ} (hu : MemLp u q volume)
    (hv : MemLp v p volume) (hw : ∀ l, MemLp (w l) p volume)
    (hd : Tendsto (fun l => enSize p (v - w l)) atTop (𝓝 0)) :
    Tendsto (fun l => ∫ x, u x * w l x) atTop (𝓝 (∫ x, u x * v x)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h := hd.const_mul (enSize q u)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) h
  have h1 := enPair hu (hv.sub (hw l))
  have hi : Integrable (fun x => u x * v x) volume := hu.integrable_mul hv
  have hj : Integrable (fun x => u x * w l x) volume := hu.integrable_mul (hw l)
  simp only [Pi.sub_apply, mul_sub, integral_sub hi hj] at h1
  rw [norm_sub_rev, Real.norm_eq_abs]
  exact h1

-- The exact finite sum of squared coordinate norms preserves the residual coefficient.
private theorem enGradForm {g : Space n → Space n}
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume) :
    gradientNorm g = Real.sqrt (∑ i, enSize 2 (fun x => g x i) ^ 2) := by
  unfold gradientNorm
  rw [integral_finsetSum _ (fun i _ => (hg i).integrable_sq)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : 0 ≤ ∫ x, (g x i) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [enSizeLp (hg i), lpNorm_eq_integral_norm_rpow_toReal (by norm_num)
    (by norm_num) (hg i).1]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have hes : (∫ x, (g x i) ^ 2) = (Real.sqrt (∫ x, (g x i) ^ 2)) ^ 2 :=
    (Real.sq_sqrt he).symm
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow, one_div] using hes

private theorem enCoord {g : Space n → Space n}
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (i : Fin n) :
    enSize 2 (fun x => g x i) ≤ gradientNorm g := by
  rw [enGradForm hg]
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun j => enSize 2 (fun x => g x j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem enGradLim {g : Space n → Space n} {k : ℕ → Space n → Space n}
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (hk : ∀ l i, MemLp (fun x => k l x i) 2 volume)
    (hd : ∀ i, Tendsto (fun l => enSize 2 (fun x => g x i - k l x i)) atTop (𝓝 0)) :
    Tendsto (fun l => gradientNorm (k l)) atTop (𝓝 (gradientNorm g)) ∧
    Tendsto (fun l => gradientNorm (g - k l)) atTop (𝓝 0) := by
  constructor
  · simp only [enGradForm hg, enGradForm (hk _)]
    exact (tendsto_finsetSum _ fun i _ =>
      (enNormLim (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hg i) (fun l => hk l i) (hd i)).pow 2).sqrt
  · have ht := (tendsto_finsetSum Finset.univ fun i _ => (hd i).pow 2).sqrt
    have hm (l i) : MemLp (fun x => (g - k l) x i) 2 volume := (hg i).sub (hk l i)
    simpa only [enGradForm (hm _), Pi.sub_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, Real.sqrt_zero] using ht

private theorem enIntGrad {g k : Space n → Space n}
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (hk : ∀ i, MemLp (fun x => k x i) 2 volume) :
    Integrable (fun x => ∑ i, g x i * k x i) volume := by
  exact integrable_finsetSum _ fun i _ => (hg i).integrable_mul (hk i)

private theorem enDirForm {g k : Space n → Space n}
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (hk : ∀ i, MemLp (fun x => k x i) 2 volume) :
    dirichlet g k = ∑ i, ∫ x, g x i * k x i :=
  integral_finsetSum _ fun i _ => (hg i).integrable_mul (hk i)

private theorem enDirLe {g k : Space n → Space n}
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (hk : ∀ i, MemLp (fun x => k x i) 2 volume) :
    |dirichlet g k| ≤ (∑ i, enSize 2 (fun x => g x i)) * gradientNorm k := by
  rw [enDirForm hg hk, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  exact (enPair (hg i) (hk i)).trans
    (mul_le_mul_of_nonneg_left (enCoord hk i) (enNN _))

private noncomputable def enVal (u : Space n → ℝ) (g : Space n → Space n)
    (φ : Space n → ℝ) : ℝ :=
  |dirichlet g (partialDeriv φ) - ∫ x, sourceTerm u x * φ x|

private theorem enValScale (u : Space n → ℝ) (g : Space n → Space n)
    {φ : Space n → ℝ} (hφ : IsTest φ) {c : ℝ} (hc : 0 ≤ c) :
    enVal u g (fun x => c * φ x) = c * enVal u g φ := by
  unfold enVal dirichlet
  rw [(enScale hφ c).2]
  simp only [mul_left_comm (g _ _) c, mul_left_comm (sourceTerm u _) c,
    ← Finset.mul_sum, integral_const_mul, ← mul_sub, abs_mul, abs_of_nonneg hc]

private def enValues (u : Space n → ℝ) (g : Space n → Space n) : Set ℝ :=
  {r | ∃ φ : Space n → ℝ, IsTest φ ∧
    gradientNorm (partialDeriv φ) ≤ 1 ∧ r = |∫ x,
      -(∑ i, g x i * partialDeriv φ x i) +
        u x * Real.rpow (|u x|) (criticalPower n - 1) * φ x|}

private theorem enValEq {q : ℝ≥0∞}
    [ENNReal.HolderTriple q (ENNReal.ofReal (criticalPower n + 1)) 1]
    {u : Space n → ℝ} {g : Space n → Space n} (hu : HasWeakGradient u g)
    (hs : MemLp (sourceTerm u) q volume) {φ : Space n → ℝ} (hφ : IsTest φ) :
    |∫ x, -(∑ i, g x i * partialDeriv φ x i) +
        u x * Real.rpow (|u x|) (criticalPower n - 1) * φ x| = enVal u g φ := by
  have hp : MemLp φ (ENNReal.ofReal (criticalPower n + 1)) volume :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have hi : Integrable (fun x => sourceTerm u x * φ x) volume := hs.integrable_mul hp
  have hj : Integrable (fun x => -(∑ i, g x i * partialDeriv φ x i)) volume :=
    (enIntGrad hu.2.1 (enPartial hφ)).neg
  change |∫ x, -(∑ i, g x i * partialDeriv φ x i) + sourceTerm u x * φ x| = _
  unfold enVal dirichlet
  rw [integral_add hj hi, integral_neg, neg_add_eq_sub, abs_sub_comm]

private theorem enBdd {q : ℝ≥0∞}
    [ENNReal.HolderTriple q (ENNReal.ofReal (criticalPower n + 1)) 1]
    {u : Space n → ℝ} {g : Space n → Space n} (hu : HasWeakGradient u g)
    (hs : MemLp (sourceTerm u) q volume) {S : ℝ} (hS : 0 < S)
    (hsob : ∀ φ : Space n → ℝ, IsTest φ →
      lpSize (criticalPower n + 1) φ ≤ S * gradientNorm (partialDeriv φ)) :
    BddAbove (enValues u g) := by
  refine ⟨(∑ i, enSize 2 (fun x => g x i)) + enSize q (sourceTerm u) * S, ?_⟩
  rintro r ⟨φ, hφ, hk, rfl⟩
  rw [enValEq hu hs hφ]
  unfold enVal
  apply (abs_sub _ _).trans
  apply add_le_add
  · exact (enDirLe hu.2.1 (enPartial hφ)).trans
      (mul_le_of_le_one_right (Finset.sum_nonneg fun i _ => enNN _) hk)
  · have hp : MemLp φ (ENNReal.ofReal (criticalPower n + 1)) volume :=
      hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
    exact (enPair hs hp).trans (mul_le_mul_of_nonneg_left
      ((hsob φ hφ).trans (mul_le_of_le_one_right hS.le hk)) (enNN _))

-- Divide by any t strictly above the gradient norm, then take the right limit.
private theorem enTestBound {q : ℝ≥0∞}
    [ENNReal.HolderTriple q (ENNReal.ofReal (criticalPower n + 1)) 1]
    {u : Space n → ℝ} {g : Space n → Space n} (hu : HasWeakGradient u g)
    (hs : MemLp (sourceTerm u) q volume) (hb : BddAbove (enValues u g))
    {φ : Space n → ℝ} (hφ : IsTest φ) :
    enVal u g φ ≤ residualNorm u g * gradientNorm (partialDeriv φ) := by
  let G := gradientNorm (partialDeriv φ)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have h (t : ℝ) (ht : G < t) : enVal u g φ ≤ residualNorm u g * t := by
    have ht' := hG.trans_lt ht
    have hc := (inv_pos.mpr ht').le
    rw [mul_comm _ t, ← inv_mul_le_iff₀ ht']
    rw [← enValScale u g hφ hc]
    apply le_csSup hb
    refine ⟨fun x => t⁻¹ * φ x, (enScale hφ _).1, ?_, (enValEq hu hs (enScale hφ _).1).symm⟩
    rw [(enScale hφ _).2, enScaleGrad _ hc, inv_mul_le_iff₀ ht', mul_one]
    exact ht.le
  have ht : Tendsto (fun t : ℝ => residualNorm u g * t) (𝓝[>] G)
      (𝓝 (residualNorm u g * G)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t htt => h t htt)

-- Componentwise approximation suffices for all four conclusions.
private def enApprox (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  ∃ φ : ℕ → Space n → ℝ, (∀ l, IsTest (φ l)) ∧
    Tendsto (fun l => enSize (ENNReal.ofReal (criticalPower n + 1)) (u - φ l)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun l => enSize 2 (fun x => g x i - partialDeriv (φ l) x i)) atTop (𝓝 0)

private theorem enFromApprox (hn : 3 ≤ n)
    {q : ℝ≥0∞} [ENNReal.HolderTriple q (ENNReal.ofReal (criticalPower n + 1)) 1]
    (hsource : ∀ u : Space n → ℝ, MemLp u (ENNReal.ofReal (criticalPower n + 1)) volume →
      MemLp (sourceTerm u) q volume)
    {S : ℝ} (hS : 0 < S)
    (hsob : ∀ φ : Space n → ℝ, IsTest φ →
      lpSize (criticalPower n + 1) φ ≤ S * gradientNorm (partialDeriv φ))
    (ha : ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g → enApprox u g) :
    EnergyEstimates n := by
  refine ⟨S, hS, ?_⟩
  intro u g hu
  obtain ⟨φ, hφ, hv, hk⟩ := ha u g hu
  have hgm := enGradLim (k := fun l => partialDeriv (φ l)) hu.2.1
    (fun l => enPartial (hφ l)) hk
  refine ⟨?_, ?_, enResNN u g, ?_⟩
  · intro ε hε
    obtain ⟨l, hl, hl'⟩ := ((hv.eventually (gt_mem_nhds hε)).and
      (hgm.2.eventually (gt_mem_nhds hε))).exists
    exact ⟨φ l, hφ l, hl, hl'⟩
  · have hm := enNormLim (enExp hn) hu.1 (v := φ)
      (fun l => (hφ l).1.continuous.memLp_of_hasCompactSupport (hφ l).2) hv
    exact le_of_tendsto_of_tendsto hm (hgm.1.const_mul S)
      (Eventually.of_forall fun l => hsob _ (hφ l))
  · intro v k hvk
    obtain ⟨ψ, hψ, hw, hj⟩ := ha v k hvk
    have hs := hsource u hu.1
    have hb := enBdd hu hs hS hsob
    have hpm (l) := enPartial (hψ l)
    have hmk := enGradLim (k := fun l => partialDeriv (ψ l)) hvk.2.1 hpm hj
    have hpair := enPairLim hs hvk.1 (w := ψ)
      (fun l => (hψ l).1.continuous.memLp_of_hasCompactSupport (hψ l).2) hw
    have hdir : Tendsto (fun l => dirichlet g (partialDeriv (ψ l))) atTop
        (𝓝 (dirichlet g k)) := by
      simp only [enDirForm hu.2.1 hvk.2.1, enDirForm hu.2.1 (hpm _)]
      exact tendsto_finsetSum _ fun i _ => enPairLim (hu.2.1 i) (hvk.2.1 i)
        (w := fun l x => partialDeriv (ψ l) x i) (fun l => hpm l i) (hj i)
    exact le_of_tendsto_of_tendsto (hdir.sub hpair).abs (hmk.1.const_mul _)
      (Eventually.of_forall fun l => enTestBound hu hs hb (hψ l))

-- Approximate first by a smooth function and then by one of compact support.
private def enSpace (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  MemLp u (ENNReal.ofReal (criticalPower n + 1)) volume ∧
    ∀ i, MemLp (fun x => g x i) 2 volume

private def enNear (u v : Space n → ℝ) (g k : Space n → Space n) (ε : ℝ) : Prop :=
  enSize (ENNReal.ofReal (criticalPower n + 1)) (u - v) < ε ∧
    ∀ i, enSize 2 (fun x => g x i - k x i) < ε

private theorem enNearTri (hn : 3 ≤ n) {u v w : Space n → ℝ} {g k j : Space n → Space n}
    (hu : enSpace u g) (hv : enSpace v k) (hw : enSpace w j) {ε : ℝ}
    (h₁ : enNear u v g k (ε / 2)) (h₂ : enNear v w k j (ε / 2)) :
    enNear u w g j ε := by
  have aux {p : ℝ≥0∞} (hp : 1 ≤ p) {a b c : Space n → ℝ}
      (ha : MemLp a p volume) (hb : MemLp b p volume) (hc : MemLp c p volume)
      (h : enSize p (a - b) < ε / 2) (h' : enSize p (b - c) < ε / 2) :
      enSize p (a - c) < ε := by
    have ht := enTriangle hp (ha.sub hb) (hb.sub hc)
    rw [sub_add_sub_cancel] at ht
    exact lt_of_le_of_lt ht ((add_lt_add h h').trans_eq (add_halves _))
  exact ⟨aux (enExp hn) hu.1 hv.1 hw.1 h₁.1 h₂.1,
    fun i => aux (by norm_num) (hu.2 i) (hv.2 i) (hw.2 i) (h₁.2 i) (h₂.2 i)⟩

private theorem enBuild (hn : 3 ≤ n) {u : Space n → ℝ} {g : Space n → Space n}
    (hu : HasWeakGradient u g)
    (hmoll : ∀ ε : ℝ, 0 < ε → ∃ f : Space n → ℝ, ContDiff ℝ ∞ f ∧
      enSpace f (partialDeriv f) ∧ enNear u f g (partialDeriv f) ε)
    (hcut : ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → enSpace f (partialDeriv f) →
      ∀ ε : ℝ, 0 < ε → ∃ φ : Space n → ℝ, IsTest φ ∧
        enNear f φ (partialDeriv f) (partialDeriv φ) ε) :
    enApprox u g := by
  have h (l : ℕ) : ∃ φ : Space n → ℝ, IsTest φ ∧
      enNear u φ g (partialDeriv φ) (1 / ((l : ℝ) + 1)) := by
    have hpos : 0 < 1 / ((l : ℝ) + 1) / 2 := by positivity
    obtain ⟨f, hf, hfm, hnear⟩ := hmoll _ hpos
    obtain ⟨φ, hφ, hd⟩ := hcut f hf hfm _ hpos
    have hp : enSpace φ (partialDeriv φ) :=
      ⟨hφ.1.continuous.memLp_of_hasCompactSupport hφ.2, enPartial hφ⟩
    exact ⟨φ, hφ, enNearTri hn ⟨hu.1, hu.2.1⟩ hfm hp hnear hd⟩
  choose φ hφ hnear using h
  have ht : Tendsto (fun l : ℕ => (1 : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨φ, hφ, squeeze_zero (fun _ => enNN _) (fun l => (hnear l).1.le) ht,
    fun i => squeeze_zero (fun _ => enNN _) (fun l => ((hnear l).2 i).le) ht⟩

-- Convert the two real exponent identities to the HolderTriple instances.
private theorem enTriple {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (he : 1 / p + 1 / q = 1 / r) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) := by
  apply ENNReal.HolderTriple.of_toReal
  rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hr.le]
  have h := Real.HolderTriple.of_pos hp hq
  simp only [one_div] at he
  rw [he, inv_inv] at h
  exact h

private theorem enDualPos (hn : 3 ≤ n) : 0 < dualPower n :=
  div_pos (enPos hn) (lt_trans zero_lt_one (enCrit hn))

private theorem enDual (hn : 3 ≤ n) :
    ENNReal.HolderTriple (ENNReal.ofReal (dualPower n))
      (ENNReal.ofReal (criticalPower n + 1)) 1 := by
  have h := enCrit hn
  have he : 1 / dualPower n + 1 / (criticalPower n + 1) = 1 / 1 := by
    have hp : 0 < criticalPower n := by linarith
    unfold dualPower
    rw [one_div, inv_div, ← add_div, div_self (enPos hn).ne', div_one]
  simpa using enTriple (enDualPos hn) (enPos hn) zero_lt_one he

private theorem enCutTriple (hn : 3 ≤ n) :
    ENNReal.HolderTriple (ENNReal.ofReal (n : ℝ))
      (ENNReal.ofReal (criticalPower n + 1)) 2 := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 1 / (n : ℝ) + 1 / (criticalPower n + 1) = 1 / (2 : ℝ) := by
    rw [enDim hn]
    ring
  simpa using enTriple (by linarith : 0 < (n : ℝ)) (enPos hn) (by norm_num) he

private theorem enSourceNorm (hn : 3 ≤ n) (u : Space n → ℝ) (x : Space n) :
    ‖sourceTerm u x‖ = ‖u x‖ ^ criticalPower n := by
  change ‖u x * |u x| ^ (criticalPower n - 1)‖ = _
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rcases eq_or_lt_of_le (abs_nonneg (u x)) with hz|hz
  · rw [← hz, zero_mul, Real.zero_rpow (by linarith [enCrit hn] : criticalPower n ≠ 0)]
  · calc
      _ = |u x| ^ (1 : ℝ) * |u x| ^ (criticalPower n - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hz, show 1 + (criticalPower n - 1) = criticalPower n by ring]

private theorem enSourceLp (hn : 3 ≤ n) (u : Space n → ℝ)
    (hu : MemLp u (ENNReal.ofReal (criticalPower n + 1)) volume) :
    MemLp (sourceTerm u) (ENNReal.ofReal (dualPower n)) volume := by
  have hm : AEStronglyMeasurable (sourceTerm u) volume := by
    have h := hu.1.aemeasurable
    change AEStronglyMeasurable (fun x => u x * |u x| ^ (criticalPower n - 1)) volume
    exact (h.mul (h.norm.pow_const (criticalPower n - 1))).aestronglyMeasurable
  have hc : 0 < criticalPower n := lt_trans zero_lt_one (enCrit hn)
  have h := hu.norm_rpow_div (ENNReal.ofReal (criticalPower n))
  rw [ENNReal.toReal_ofReal hc.le, ← ENNReal.ofReal_div_of_pos hc] at h
  exact h.mono' hm (Eventually.of_forall fun x => (enSourceNorm hn u x).le)

-- Dilation, product and reflection identities for the specified partial derivatives.
private theorem enScaleTest {χ : Space n → ℝ} (hχ : IsTest χ)
    {t : ℝ} (ht : 0 < t) :
    IsTest (fun x : Space n => χ (t • x)) ∧
    ∀ x i, partialDeriv (fun y : Space n => χ (t • y)) x i =
      t * partialDeriv χ (t • x) i := by
  let L : Space n →L[ℝ] Space n := t • ContinuousLinearMap.id ℝ (Space n)
  have hL (x : Space n) : HasFDerivAt (fun y : Space n => t • y) L x :=
    L.hasFDerivAt
  refine ⟨⟨hχ.1.comp L.contDiff, ?_⟩, ?_⟩
  · have hh : IsCompact ((fun x : Space n => t⁻¹ • x) '' tsupport χ) :=
      (show IsCompact (tsupport χ) from hχ.2).image (by fun_prop)
    unfold HasCompactSupport
    apply hh.of_isClosed_subset (isClosed_tsupport _)
    unfold tsupport
    refine closure_minimal ?_ hh.isClosed
    intro x hx
    exact ⟨t • x, (show Function.support χ ⊆ tsupport χ from subset_closure) hx, inv_smul_smul₀ ht.ne' x⟩
  · intro x i
    have h := (hχ.1.differentiable (by simp) (t • x)).hasFDerivAt.comp x (hL x)
    unfold partialDeriv
    rw [show fderiv ℝ (fun y : Space n => χ (t • y)) x = _ from h.fderiv]
    simp [L]

private theorem enProduct {χ f : Space n → ℝ} (hχ : IsTest χ)
    (hf : ContDiff ℝ ∞ f) :
    IsTest (fun x => χ x * f x) ∧
      ∀ x i, partialDeriv (fun y => χ y * f y) x i =
        χ x * partialDeriv f x i + partialDeriv χ x i * f x := by
  refine ⟨⟨hχ.1.mul hf, hχ.2.mul_right⟩, ?_⟩
  intro x i
  have h := (hχ.1.differentiable (by simp) x).hasFDerivAt.mul
    (hf.differentiable (by simp) x).hasFDerivAt
  unfold partialDeriv
  rw [show fderiv ℝ (fun y => χ y * f y) x = _ from h.fderiv]
  simp [mul_comm]

private theorem enKernelTest {χ : Space n → ℝ} (hχ : IsTest χ) (x : Space n) :
    IsTest (fun y => χ (x - y)) ∧ ∀ y i,
      partialDeriv (fun z => χ (x - z)) y i = -partialDeriv χ (x - y) i := by
  refine ⟨⟨hχ.1.comp (contDiff_const.sub contDiff_id), ?_⟩, ?_⟩
  · have hh : IsCompact ((fun y => x - y) '' tsupport χ) :=
      (show IsCompact (tsupport χ) from hχ.2).image (continuous_const.sub continuous_id)
    unfold HasCompactSupport
    apply hh.of_isClosed_subset (isClosed_tsupport _)
    unfold tsupport
    refine closure_minimal ?_ hh.isClosed
    intro y hy
    exact ⟨x - y, (show Function.support χ ⊆ tsupport χ from subset_closure) hy, sub_sub_cancel x y⟩
  · intro y i
    have hc : HasFDerivAt (fun _ : Space n => x) (0 : Space n →L[ℝ] Space n) y := by
      exact hasFDerivAt_const x y
    have hg : HasFDerivAt (fun z : Space n => x - z)
        (0 - ContinuousLinearMap.id ℝ (Space n)) y :=
      hc.sub (ContinuousLinearMap.id ℝ (Space n)).hasFDerivAt
    have h := (hχ.1.differentiable (by simp) (x - y)).hasFDerivAt.comp y hg
    unfold partialDeriv
    rw [show fderiv ℝ (fun z => χ (x - z)) y = _ from h.fderiv]
    simp

private theorem enKernelGrad {u : Space n → ℝ} {g : Space n → Space n}
    (hu : HasWeakGradient u g) {χ : Space n → ℝ} (hχ : IsTest χ) (x : Space n)
    (i : Fin n) :
    (∫ y, u y * partialDeriv χ (x - y) i) = ∫ y, g y i * χ (x - y) := by
  obtain ⟨ht, hd⟩ := enKernelTest hχ x
  have he := hu.2.2 _ ht i
  simp only [hd, mul_neg, integral_neg, neg_inj] at he
  exact he

-- The L² norm of the derivative is at most n times gradientNorm.
private theorem enOpLp {φ : Space n → ℝ} (hφ : IsTest φ) :
    (eLpNorm (fderiv ℝ φ) 2 volume).toReal ≤ (n : ℝ) * gradientNorm (partialDeriv φ) := by
  classical
  let f := fun i : Fin n => fun x => |partialDeriv φ x i|
  have hm (i) : MemLp (f i) 2 volume := (enPartial hφ i).abs
  have hp (s : Finset (Fin n)) : MemLp (∑ i ∈ s, f i) 2 volume ∧
      enSize 2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, enSize 2 (f i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨MemLp.zero, by simp [enSize]⟩
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨(hm a).add ih.1, (enTriangle (by norm_num) (hm a) ih.1).trans
        (add_le_add le_rfl ih.2)⟩
  refine le_trans (b := enSize 2 (∑ i, f i)) ?_ ?_
  · apply ENNReal.toReal_mono (hp Finset.univ).1.eLpNorm_ne_top
    apply eLpNorm_mono
    intro x
    rw [Finset.sum_apply, Real.norm_eq_abs, abs_of_nonneg
      (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact enOp _ _
  · apply (hp Finset.univ).2.trans
    calc
      _ ≤ ∑ _i : Fin n, gradientNorm (partialDeriv φ) := by
        apply Finset.sum_le_sum
        intro i _
        have he : enSize 2 (f i) = enSize 2 (fun x => partialDeriv φ x i) := by
          unfold enSize
          have hd : f i = fun x => ‖partialDeriv φ x i‖ := by simp [f]
          rw [hd, eLpNorm_norm]
        rw [he]
        exact enCoord (enPartial hφ) i
      _ = _ := by simp

private theorem enSmooth (hn : 3 ≤ n) :
    ∃ S : ℝ, 0 < S ∧ ∀ φ : Space n → ℝ, IsTest φ →
      lpSize (criticalPower n + 1) φ ≤ S * gradientNorm (partialDeriv φ) := by
  let μ : Measure (Space n) := volume
  let C := SNormLESNormFDerivOfEqConst ℝ μ (2 : ℝ≥0)
  have hC : 0 ≤ (C : ℝ) := by positivity
  refine ⟨(C : ℝ) * n + 1, by positivity, ?_⟩
  intro φ hφ
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hpos : 0 < Module.finrank ℝ (Space n) := by rw [hdim]; omega
  let r : ℝ≥0 := ⟨criticalPower n + 1, (enPos hn).le⟩
  have hr : ENNReal.ofReal (criticalPower n + 1) = (r : ℝ≥0∞) := by
    change ENNReal.ofReal (r : ℝ) = _
    simp
  have he : eLpNorm φ r μ ≤ (C : ℝ≥0∞) * eLpNorm (fderiv ℝ φ) 2 μ := by
    have h := eLpNorm_le_eLpNorm_fderiv_of_eq μ (hφ.1.of_le (by simp)) hφ.2
      (p := 2) (p' := r) (by norm_num) hpos (by
        have hr' : (r : ℝ) = criticalPower n + 1 := rfl
        rw [hr']
        simpa [hdim, one_div] using enDim hn)
    simpa [C] using h
  have hm : MemLp (fderiv ℝ φ) 2 μ :=
    (hφ.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hφ.2.fderiv ℝ)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hm.eLpNorm_ne_top) he
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
  unfold lpSize
  rw [hr]
  apply h.trans
  have hk := mul_le_mul_of_nonneg_left (enOpLp hφ) hC
  rw [← mul_assoc] at hk
  exact hk.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.sqrt_nonneg _))

private theorem enReduce (hn : 3 ≤ n)
    (ha : ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g → enApprox u g) :
    EnergyEstimates n := by
  obtain ⟨S, hS, h⟩ := enSmooth hn
  let _ := enDual hn
  exact enFromApprox hn (enSourceLp hn) hS h ha

-- Reflect the smooth kernel in the weak gradient identity.
private noncomputable def enConv (u χ : Space n → ℝ) : Space n → ℝ :=
  convolution u χ (ContinuousLinearMap.mul ℝ ℝ) volume

private theorem enMollGrad (hn : 3 ≤ n) {u : Space n → ℝ} {g : Space n → Space n}
    (hu : HasWeakGradient u g) {χ : Space n → ℝ} (hχ : IsTest χ) :
    ContDiff ℝ ∞ (enConv u χ) ∧
      partialDeriv (enConv u χ) = fun x i => enConv (fun y => g y i) χ x := by
  have hl := hu.1.locallyIntegrable (enExp hn)
  let M := ContinuousLinearMap.mul ℝ ℝ
  have hχ' : ContDiff ℝ 1 χ := hχ.1.of_le (by simp)
  refine ⟨hχ.2.contDiff_convolution_right M hl hχ.1, ?_⟩
  funext x i
  have hf := hχ.2.hasFDerivAt_convolution_right M hl hχ' x
  unfold enConv partialDeriv
  rw [hf.fderiv, convolution_precompR_apply M hl (hχ.2.fderiv ℝ)
    (hχ.1.continuous_fderiv (by simp))]
  exact enKernelGrad hu hχ x i

private def enSmoothing (n : ℕ) : Prop :=
  ∃ χ : ℕ → Space n → ℝ, (∀ l, IsTest (χ l)) ∧
    ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
    ∀ a : Space n → ℝ, MemLp a p volume →
      (∀ l, MemLp (enConv a (χ l)) p volume) ∧
      Tendsto (fun l => enSize p (a - enConv a (χ l))) atTop (𝓝 0)

private theorem enMoll (hn : 3 ≤ n) (hs : enSmoothing n)
    {u : Space n → ℝ} {g : Space n → Space n}
    (hu : HasWeakGradient u g) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : Space n → ℝ, ContDiff ℝ ∞ f ∧
      enSpace f (partialDeriv f) ∧ enNear u f g (partialDeriv f) ε := by
  obtain ⟨χ, hχ, ha⟩ := hs
  have hr := ha _ (enExp hn) ENNReal.ofReal_ne_top u hu.1
  have hg (i : Fin n) := ha 2 (by norm_num) (by norm_num) (fun x => g x i) (hu.2.1 i)
  have h : ∀ᶠ l in atTop, ∀ i, enSize 2 ((fun y => g y i) -
      enConv (fun y => g y i) (χ l)) < ε :=
    eventually_all.mpr fun i => (hg i).2.eventually (gt_mem_nhds hε)
  obtain ⟨l, hl, hl'⟩ := ((hr.2.eventually (gt_mem_nhds hε)).and h).exists
  obtain ⟨hf, he⟩ := enMollGrad hn hu (hχ l)
  refine ⟨enConv u (χ l), hf, ?_⟩
  rw [he]
  exact ⟨⟨hr.1 l, fun i => (hg i).1 l⟩, hl, hl'⟩

-- A bound on each derivative in Lⁿ is invariant under dilation.
private def enCutoffs (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : Set (Space n), IsCompact K →
    ∃ χ : Space n → ℝ, IsTest χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ K, χ x = 1 ∧ ∀ i, partialDeriv χ x i = 0) ∧
      ∀ i, MemLp (fun x => partialDeriv χ x i) (ENNReal.ofReal (n : ℝ)) volume ∧
        enSize (ENNReal.ofReal (n : ℝ)) (fun x => partialDeriv χ x i) ≤ C

private theorem enTrunc {p : ℝ≥0∞} (hp : p ≠ ⊤) {f : Space n → ℝ}
    (hf : MemLp f p volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Space n → ℝ, HasCompactSupport a ∧ MemLp (f - a) p volume ∧ enSize p (f - a) ≤ δ := by
  obtain ⟨a, ha, he, _, hm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp
    (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨a, ha, hf.sub hm, ?_⟩
  simpa only [enSize, ENNReal.toReal_ofReal hδ.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top he

private theorem enTail {p : ℝ≥0∞} {f a χ : Space n → ℝ}
    (hf : MemLp f p volume) (hfa : MemLp (f - a) p volume)
    (hχ : IsTest χ) (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (h : ∀ x ∈ tsupport a, χ x = 1) :
    MemLp (f - χ * f) p volume ∧ enSize p (f - χ * f) ≤ enSize p (f - a) := by
  have hb (x : Space n) : ‖(f - χ * f) x‖ ≤ ‖(f - a) x‖ := by
    simp only [Pi.sub_apply, Pi.mul_apply, Real.norm_eq_abs]
    by_cases hx : a x = 0
    · rw [hx, sub_zero, ← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχb x).2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hχb x).1)
    · have hm : x ∈ tsupport a := (show Function.support a ⊆ tsupport a from subset_closure) hx
      rw [h x hm, one_mul, sub_self, abs_zero]
      exact abs_nonneg _
  have hm : AEStronglyMeasurable (f - χ * f) volume :=
    hf.1.sub (hχ.1.continuous.aestronglyMeasurable.mul hf.1)
  exact ⟨hfa.mono hm (Eventually.of_forall hb),
    ENNReal.toReal_mono hfa.eLpNorm_ne_top (eLpNorm_mono hb)⟩

private theorem enCut (hn : 3 ≤ n) (hcut : enCutoffs n) (f : Space n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hm : enSpace f (partialDeriv f)) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : Space n → ℝ, IsTest φ ∧ enNear f φ (partialDeriv f) (partialDeriv φ) ε := by
  obtain ⟨C, hC, hχs⟩ := hcut
  let δ := ε / (C + 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ + C * δ < ε := by
    have hi : (C + 2) * δ = ε := by unfold δ; field_simp
    nlinarith
  obtain ⟨a, ha, hm₁, ha'⟩ := enTrunc ENNReal.ofReal_ne_top hm.1 hδ
  choose b hb hm₂ hb' using fun i => enTrunc (by norm_num) (hm.2 i) hδ
  have hk : IsCompact (tsupport a ∪ ⋃ i, tsupport (b i)) :=
    IsCompact.union ha (isCompact_iUnion (fun i => hb i))
  obtain ⟨χ, ht, hχb, hχ, hs⟩ := hχs _ hk
  obtain ⟨hw, hd⟩ := enProduct ht hf
  refine ⟨fun x => χ x * f x, hw, ?_, ?_⟩
  · have ht' := (enTail hm.1 hm₁ ht hχb fun x hx => (hχ x (Or.inl hx)).1).2
    exact ht'.trans_lt (ha'.trans_lt (lt_of_le_of_lt
      (le_add_of_nonneg_right (mul_nonneg hC.le hδ.le)) he))
  · intro i
    let k := fun x => partialDeriv f x i
    let d := fun x => partialDeriv χ x i
    have htail := enTail (hm.2 i) (hm₂ i) ht hχb
      (fun x hx => (hχ x (Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩))).1)
    have hw' : (fun x => partialDeriv f x i -
        partialDeriv (fun y => χ y * f y) x i) = (k - χ * k) + d * (a - f) := by
      funext x
      simp only [hd, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, d, k]
      by_cases hx : a x = 0
      · rw [hx]; ring
      · have hx' : x ∈ tsupport a := (show Function.support a ⊆ tsupport a from subset_closure) hx
        rw [(hχ x (Or.inl hx')).2 i]; ring
    let _ := enCutTriple hn
    have hm₃ : MemLp (a - f) (ENNReal.ofReal (criticalPower n + 1)) volume := by
      rw [← neg_sub]
      exact hm₁.neg
    have h₃ : enSize (ENNReal.ofReal (criticalPower n + 1)) (a - f) ≤ δ := by
      unfold enSize
      rw [← neg_sub, eLpNorm_neg]
      exact ha'
    rw [hw']
    have hmul : MemLp (d * (a - f)) 2 volume := hm₃.mul (hs i).1
    refine lt_of_le_of_lt (enTriangle (by norm_num) htail.1 hmul) ?_
    apply lt_of_le_of_lt _ he
    apply add_le_add (htail.2.trans (hb' i))
    exact (enMul (r := 2) (hs i).1 hm₃).trans
      (mul_le_mul (hs i).2 h₃ (enNN _) hC.le)

private theorem enTwoInputs (hn : 3 ≤ n) (hcut : enCutoffs n) (hs : enSmoothing n) :
    EnergyEstimates n := by
  exact enReduce hn fun _ _ hu => enBuild hn hu (enMoll hn hs hu) (enCut hn hcut)

-- Push forward volume by the dilation to cancel the nth power of the chain rule factor.
private theorem enScaleInt (a : Space n → ℝ) (ha : Continuous a)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : Space n, ‖t * a (t • x)‖ ^ n) = ∫ x, ‖a x‖ ^ n := by
  let L := fun x : Space n => t • x
  let μ : Measure (Space n) := volume
  have hl : Measurable L := by
    have hh : Continuous L := by unfold L; fun_prop
    exact hh.measurable
  have he : Measure.map L μ = ENNReal.ofReal (t⁻¹ ^ n) • μ := by
    ext s hs
    rw [Measure.map_apply hl hs, Measure.smul_apply, smul_eq_mul]
    have hpre : L ⁻¹' s = (fun x : Space n => t⁻¹ • x) '' s := by
      ext x
      constructor
      · intro hx
        exact ⟨L x, hx, inv_smul_smul₀ ht.ne' x⟩
      · rintro ⟨y, hy, rfl⟩
        change t • (t⁻¹ • y) ∈ s
        rwa [smul_inv_smul₀ ht.ne']
    rw [hpre]
    have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
    have hh := Measure.addHaar_smul μ t⁻¹ s
    rw [hdim, abs_of_pos (by positivity : 0 < t⁻¹ ^ n)] at hh
    exact hh
  let F := fun x => ‖a x‖ ^ n
  have hF : Continuous F := ha.norm.pow _
  have hm : (∫ x, F (L x) ∂μ) = (t⁻¹ ^ n) * (∫ x, F x ∂μ) := by
    rw [← integral_map hl.aemeasurable hF.aestronglyMeasurable, he, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp only [norm_mul, Real.norm_eq_abs t, abs_of_pos ht, mul_pow, integral_const_mul]
  change t ^ n * (∫ x, F (L x) ∂μ) = ∫ x, F x ∂μ
  rw [hm, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero n ht.ne'), one_mul]

private theorem enScaleSize (hn : 3 ≤ n) {χ : Space n → ℝ} (hχ : IsTest χ)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    enSize (ENNReal.ofReal (n : ℝ))
      (fun x => partialDeriv (fun y => χ (t • y)) x i) =
      enSize (ENNReal.ofReal (n : ℝ)) (fun x => partialDeriv χ x i) := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have hp := (ENNReal.ofReal_pos.mpr hn').ne'
  have hm := enAnyPartial hχ i (ENNReal.ofReal (n : ℝ))
  have hs := enAnyPartial (enScaleTest hχ ht).1 i (ENNReal.ofReal (n : ℝ))
  have hc : Continuous (fun x => partialDeriv χ x i) :=
    (hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [enSizeLp hs, enSizeLp hm, lpNorm_eq_integral_norm_rpow_toReal hp
    ENNReal.ofReal_ne_top hs.1, lpNorm_eq_integral_norm_rpow_toReal hp
    ENNReal.ofReal_ne_top hm.1]
  simp only [ENNReal.toReal_ofReal hn'.le, Real.rpow_natCast, (enScaleTest hχ ht).2]
  exact congrArg (fun z : ℝ => z ^ (n : ℝ)⁻¹) (enScaleInt _ hc ht)

private theorem enCutExists (hn : 3 ≤ n) : enCutoffs n := by
  let χ : ContDiffBump (0 : Space n) := ⟨1, 2, by norm_num, by norm_num⟩
  have ht : IsTest (χ : Space n → ℝ) := ⟨χ.contDiff, χ.hasCompactSupport⟩
  let A := fun i => enSize (ENNReal.ofReal (n : ℝ)) (fun x => partialDeriv χ x i)
  have ha (i) : 0 ≤ A i := enNN _
  have hp : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => ha i
  refine ⟨(∑ i, A i) + 1, by positivity, ?_⟩
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let t := (|R| + 1)⁻¹
  have htp : 0 < t := by unfold t; positivity
  obtain ⟨hs, hd⟩ := enScaleTest ht htp
  refine ⟨_, hs, ?_, ?_, ?_⟩
  · intro x
    exact ⟨χ.nonneg, χ.le_one⟩
  · intro x hx
    have hball : t • x ∈ Metric.ball (0 : Space n) χ.rIn := by
      change dist (t • x) 0 < 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos htp]
      unfold t
      rw [inv_mul_lt_iff₀ (by positivity : 0 < |R| + 1), mul_one]
      exact lt_of_le_of_lt ((hR x hx).trans (le_abs_self _)) (lt_add_one _)
    have he : (χ : Space n → ℝ) =ᶠ[𝓝 (t • x)] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
      exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    refine ⟨he.eq_of_nhds, ?_⟩
    intro i
    rw [hd]
    unfold partialDeriv
    rw [he.fderiv_eq]
    simp
  · intro i
    refine ⟨enAnyPartial hs i _, ?_⟩
    rw [enScaleSize hn ht htp]
    exact le_trans (Finset.single_le_sum (f := A) (fun j _ => ha j) (Finset.mem_univ i))
      (le_add_of_nonneg_right zero_le_one)

private theorem enOnlySmoothing (hn : 3 ≤ n) (hs : enSmoothing n) :
    EnergyEstimates n :=
  enTwoInputs hn (enCutExists hn) hs

-- Integrate m^(p-1) a ≤ m^p + a^p with m half the norm of the average.
set_option maxHeartbeats 1200000 in
private theorem enAvgPow {p : ℝ} (hp : 1 ≤ p)
    {χ u : Space n → ℝ} (hχ : IsTest χ) (hpos : ∀ y, 0 ≤ χ y)
    (hmass : (∫ y, χ y) = 1) (hu : MemLp (fun y => ‖u y‖ ^ p) 1 volume)
    (x : Space n) :
    (‖enConv u χ x‖ / 2) ^ p ≤ enConv (fun y => ‖u y‖ ^ p) χ x := by
  let w := fun y => χ (x - y)
  have hw (y) : 0 ≤ w y := hpos _
  have hw' : (∫ y, w y) = 1 := by
    have he : enConv (fun _ => 1) χ x = ∫ y, w y := by
      simp [enConv, convolution_mul, w]
    rw [← he, enConv, convolution_mul_swap]
    simpa using hmass
  have hm : MemLp w ⊤ volume :=
    (enKernelTest hχ x).1.1.continuous.memLp_of_hasCompactSupport (enKernelTest hχ x).1.2
  have hi : Integrable w volume :=
    (enKernelTest hχ x).1.1.continuous.integrable_of_hasCompactSupport (enKernelTest hχ x).1.2
  have hi' : Integrable (fun y => ‖u y‖ ^ p * w y) volume := hu.integrable_mul hm
  unfold enConv
  rw [convolution_mul, convolution_mul]
  change (‖∫ y, u y * w y‖ / 2) ^ p ≤ ∫ y, ‖u y‖ ^ p * w y
  by_cases ht : Integrable (fun y => u y * w y) volume
  · let m := ‖∫ y, u y * w y‖ / 2
    have hm0 : 0 ≤ m := by unfold m; positivity
    have hp0 : 0 < p := by linarith
    have hpow (a : ℝ) (ha : 0 ≤ a) : a ^ p = a ^ (p - 1) * a := by
      rcases ha.eq_or_lt with hz|hz
      · rw [← hz, Real.zero_rpow hp0.ne', mul_zero]
      · calc
          _ = a ^ ((p - 1) + 1) := by rw [sub_add_cancel]
          _ = _ := by rw [Real.rpow_add hz, Real.rpow_one]
    have hy (a : ℝ) (ha : 0 ≤ a) : m ^ (p - 1) * a ≤ m ^ p + a ^ p := by
      rcases le_total a m with ham|ham
      · apply le_add_of_le_of_nonneg _ (Real.rpow_nonneg ha _)
        rw [hpow m hm0]
        exact mul_le_mul_of_nonneg_left ham (Real.rpow_nonneg hm0 _)
      · apply le_add_of_nonneg_of_le (Real.rpow_nonneg hm0 _) _
        rw [hpow a ha]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm0 ham (by linarith)) ha
    have hb : m ^ (p - 1) * ‖∫ y, u y * w y‖ ≤ m ^ p + ∫ y, ‖u y‖ ^ p * w y := by
      calc
        _ ≤ m ^ (p - 1) * ∫ y, ‖u y * w y‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (Real.rpow_nonneg hm0 _)
        _ = ∫ y, m ^ (p - 1) * ‖u y * w y‖ := (integral_const_mul _ _).symm
        _ ≤ ∫ y, m ^ p * w y + ‖u y‖ ^ p * w y := by
          have hleft : Integrable (fun y => m ^ (p - 1) * ‖u y * w y‖) volume :=
            ht.norm.const_mul _
          have hright : Integrable (fun y => m ^ p * w y + ‖u y‖ ^ p * w y) volume :=
            (hi.const_mul (m ^ p)).add hi'
          apply integral_mono hleft hright
          intro y
          change m ^ (p - 1) * ‖u y * w y‖ ≤ m ^ p * w y + ‖u y‖ ^ p * w y
          rw [norm_mul, Real.norm_of_nonneg (hw y), ← mul_assoc, ← add_mul]
          exact mul_le_mul_of_nonneg_right (hy _ (norm_nonneg _)) (hw y)
        _ = _ := by
          have h1 : Integrable (fun y => m ^ p * w y) volume := hi.const_mul _
          rw [integral_add h1 hi', integral_const_mul, hw', mul_one]
    have hm2 : ‖∫ y, u y * w y‖ = 2 * m := by unfold m; ring
    rw [hm2, hpow m hm0] at hb
    change m ^ p ≤ _
    rw [hpow m hm0]
    linarith only [hb]
  · rw [integral_undef ht, norm_zero, zero_div, Real.zero_rpow (by linarith : p ≠ 0)]
    exact integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw y)

-- Subtract the moving bound and add its limit. This preserves the integral.
-- The positive part is dominated by a fixed integrable function.
set_option maxHeartbeats 1200000 in
private theorem enDomLimit {α : Type} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} {c d : ℕ → α → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : ∀ l, Integrable (c l) μ) (hd : ∀ l, Integrable (d l) μ)
    (hnn : ∀ x, 0 ≤ a x + b x) (h0 : ∀ l x, 0 ≤ d l x)
    (hle : ∀ l x, d l x ≤ a x + c l x)
    (he : ∀ l, (∫ x, c l x ∂μ) = ∫ x, b x ∂μ)
    (htc : ∀ᵐ x ∂μ, Tendsto (fun l => c l x) atTop (𝓝 (b x)))
    (htd : ∀ᵐ x ∂μ, Tendsto (fun l => d l x) atTop (𝓝 0)) :
    Tendsto (fun l => ∫ x, d l x ∂μ) atTop (𝓝 0) := by
  let H := fun l x => max (d l x + b x - c l x) 0
  have hm (l) : AEStronglyMeasurable (H l) μ := by
    have h := (((hd l).1.add hb.1).sub (hc l).1)
    exact h.sup aestronglyMeasurable_const
  have hu (l) : ∀ᵐ x ∂μ, ‖H l x‖ ≤ a x + b x := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ H l x from le_max_right _ _)]
    exact max_le (by linarith only [hle l x]) (hnn x)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun l => H l x) atTop (𝓝 ((fun _ => (0 : ℝ)) x)) := by
    filter_upwards [htc, htd] with x hx hy
    have h₁ : Tendsto (fun _ : ℕ => b x) atTop (𝓝 (b x)) := tendsto_const_nhds
    have h₂ : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    simpa [H] using (((hy.add h₁).sub hx).max h₂)
  have hl := tendsto_integral_of_dominated_convergence (F := H) (f := fun _ => 0)
    (fun x => a x + b x) hm (ha.add hb) hu ht
  simp only [integral_zero] at hl
  refine squeeze_zero (fun l => integral_nonneg (h0 l)) (fun l => ?_) hl
  have hi : Integrable (H l) μ := (ha.add hb).mono' (hm l) (hu l)
  have h1 : Integrable (fun x => d l x + b x) μ := (hd l).add hb
  calc
    _ = ∫ x, d l x + b x - c l x ∂μ := by
      rw [integral_sub h1 (hc l), integral_add (hd l) hb, he, add_sub_cancel_right]
    _ ≤ _ := integral_mono (h1.sub (hc l)) hi (fun x => le_max_left _ _)

-- The same sequence of bumps gives a.e. convergence for each locally integrable function.
set_option maxHeartbeats 1200000 in
private theorem enKernelSeq (n : ℕ) :
    ∃ χ : ℕ → Space n → ℝ, (∀ l, IsTest (χ l)) ∧
      (∀ l x, 0 ≤ χ l x) ∧ (∀ l, (∫ y, χ l y) = 1) ∧
      ∀ f : Space n → ℝ, LocallyIntegrable f volume →
        ∀ᵐ x, Tendsto (fun l => enConv f (χ l) x) atTop (𝓝 (f x)) := by
  let t := fun l : ℕ => 1 / ((l : ℝ) + 1)
  have ht (l) : 0 < t l := by unfold t; positivity
  let ψ := fun l => (⟨t l, 2 * t l, ht l, by linarith [ht l]⟩ : ContDiffBump (0 : Space n))
  let χ := fun l => (ψ l).normed volume
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · intro l
    exact ⟨(ψ l).contDiff_normed, (ψ l).hasCompactSupport_normed⟩
  · intro l x
    exact (ψ l).nonneg_normed x
  · intro l
    exact (ψ l).integral_normed
  · intro f hf
    have hl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hψ : Tendsto (fun l => (ψ l).rOut) atTop (𝓝 0) := by
      simpa only [mul_zero] using hl.const_mul 2
    have hb : ∀ᶠ l in atTop, (ψ l).rOut ≤ 2 * (ψ l).rIn :=
      Eventually.of_forall fun _ => le_rfl
    have he := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := ψ) hψ hb hf
    have hfun (x : Space n) : (fun l => enConv f (χ l) x) =
        (fun l => convolution ((ψ l).normed volume) f
          (ContinuousLinearMap.lsmul ℝ ℝ) volume x) := by
      funext l
      calc
        _ = ∫ y, f (x - y) * χ l y := convolution_mul_swap
        _ = ∫ y, χ l y • f (x - y) :=
          integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
        _ = _ := convolution_lsmul.symm
    filter_upwards [he] with x hx
    rw [hfun x]
    exact hx

set_option maxHeartbeats 1200000 in
private theorem enAvgMem {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {χ u : Space n → ℝ} (hχ : IsTest χ) (hpos : ∀ y, 0 ≤ χ y)
    (hmass : (∫ y, χ y) = 1) (hu : MemLp u p volume) :
    MemLp (enConv u χ) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp' hp
  have hpr : 0 < p.toReal := zero_lt_one.trans_le hp1
  let F := fun x => ‖u x‖ ^ p.toReal
  have hF : MemLp F 1 volume := hu.norm_rpow hp0 hp'
  have hχi : Integrable χ volume := hχ.1.continuous.integrable_of_hasCompactSupport hχ.2
  have hi : Integrable (enConv F χ) volume :=
    (hu.integrable_norm_rpow hp0 hp').integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hχi
  have h1 : MemLp (enConv F χ) 1 volume := memLp_one_iff_integrable.mpr hi
  have h2 := (h1.norm_rpow_div p⁻¹).const_mul (2 : ℝ)
  rw [one_div, inv_inv, ENNReal.toReal_inv] at h2
  have hc : ContDiff ℝ ∞ (enConv u χ) :=
    hχ.2.contDiff_convolution_right (n := ⊤) (ContinuousLinearMap.mul ℝ ℝ)
      (hu.locallyIntegrable hp) hχ.1
  apply h2.mono' hc.continuous.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  have he : (‖enConv u χ x‖ / 2) ^ p.toReal ≤ enConv F χ x :=
    enAvgPow (u := u) hp1 hχ hpos hmass hF x
  have hz : 0 ≤ ‖enConv u χ x‖ / 2 := by positivity
  have hm := Real.rpow_le_rpow (Real.rpow_nonneg hz _)
    (he.trans (le_abs_self _)) (inv_nonneg.mpr hpr.le)
  rw [← Real.rpow_mul hz, mul_inv_cancel₀ hpr.ne', Real.rpow_one] at hm
  change ‖enConv u χ x‖ ≤ 2 * ‖enConv F χ x‖ ^ p.toReal⁻¹
  rw [Real.norm_eq_abs (enConv F χ x)]
  linarith only [hm]

set_option maxHeartbeats 1200000 in
private theorem enDiffPow {p : ℝ} (hp : 0 ≤ p) {a b c : ℝ}
    (h : (‖b‖ / 2) ^ p ≤ c) :
    ‖a - b‖ ^ p ≤ (2 : ℝ) ^ p * ‖a‖ ^ p + ((2 : ℝ) ^ p * 2 ^ p) * c := by
  have h2 := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p
  have hb : ‖b‖ ^ p ≤ (2 : ℝ) ^ p * c := by
    have he := mul_le_mul_of_nonneg_left h h2
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ ‖b‖ / 2),
      show 2 * (‖b‖ / 2) = ‖b‖ by ring] at he
    exact he
  have he : ‖a - b‖ ≤ 2 * max ‖a‖ ‖b‖ := by
    apply (norm_sub_le _ _).trans
    linarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]
  rw [mul_assoc, ← mul_add]
  apply (Real.rpow_le_rpow (norm_nonneg _) he hp).trans
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ max ‖a‖ ‖b‖)]
  apply mul_le_mul_of_nonneg_left _ h2
  rcases le_total ‖a‖ ‖b‖ with h'|h'
  · rw [max_eq_right h']
    exact hb.trans (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
  · rw [max_eq_left h']
    exact le_add_of_nonneg_right ((Real.rpow_nonneg (norm_nonneg _) _).trans hb)

set_option maxHeartbeats 1200000 in
private theorem enPowZero {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 0))
    {p : ℝ} (hp : 0 < p) : Tendsto (fun l => z l ^ p) atTop (𝓝 0) := by
  have h : Tendsto (fun l => z l ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) := by
    exact (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hz
  rwa [Real.zero_rpow hp.ne'] at h

-- Apply the almost everywhere theorem both to u and to its integrable power.
set_option maxHeartbeats 1200000 in
private theorem enSmoothSeq (_hn : 3 ≤ n) : enSmoothing n := by
  obtain ⟨χ, ht, hpos, hmass, he⟩ := enKernelSeq n
  refine ⟨χ, ht, ?_⟩
  intro p hp hp' u hu
  have hv (l) := enAvgMem hp hp' (ht l) (hpos l) (hmass l) hu
  refine ⟨hv, ?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hpr := zero_lt_one.trans_le hp1
  let F := fun x => ‖u x‖ ^ p.toReal
  let G := fun l => enConv F (χ l)
  let D := fun l x => ‖(u - enConv u (χ l)) x‖ ^ p.toReal
  let K := (2 : ℝ) ^ p.toReal
  have hK : 0 ≤ K := Real.rpow_nonneg (by norm_num) _
  have hF : Integrable F volume := hu.integrable_norm_rpow hp0 hp'
  have hχi (l) : Integrable (χ l) volume :=
    (ht l).1.continuous.integrable_of_hasCompactSupport (ht l).2
  have hG (l) : Integrable (G l) volume :=
    hF.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (hχi l)
  have hD (l) : Integrable (D l) volume :=
    (hu.sub (hv l)).integrable_norm_rpow hp0 hp'
  have hlim : Tendsto (fun l => ∫ x, D l x) atTop (𝓝 0) := by
    refine enDomLimit (a := fun x => K * F x) (b := fun x => K * K * F x)
      (c := fun l x => K * K * G l x) (d := D)
      (hF.const_mul _) (hF.const_mul _) (fun l => (hG l).const_mul _) hD ?_ ?_ ?_ ?_ ?_ ?_
    · intro x
      have hf : 0 ≤ F x := Real.rpow_nonneg (norm_nonneg _) _
      exact add_nonneg (mul_nonneg hK hf) (mul_nonneg (mul_nonneg hK hK) hf)
    · intro l x
      exact Real.rpow_nonneg (norm_nonneg _) _
    · intro l x
      exact enDiffPow (a := u x) (b := enConv u (χ l) x) hpr.le
        (enAvgPow (u := u) hp1 (ht l) (hpos l) (hmass l) (hu.norm_rpow hp0 hp') x)
    · intro l
      have hi : (∫ x, G l x) = ∫ x, F x := by
        unfold G enConv
        rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hF (hχi l), hmass]
        change (∫ x, F x) * 1 = _
        exact mul_one _
      rw [integral_const_mul, integral_const_mul, hi]
    · filter_upwards [he F hF.locallyIntegrable] with x hx
      exact hx.const_mul _
    · filter_upwards [he u (hu.locallyIntegrable hp)] with x hx
      have hz : Tendsto (fun l => ‖u x - enConv u (χ l) x‖) atTop (𝓝 0) := by
        have hu' : Tendsto (fun _ : ℕ => u x) atTop (𝓝 (u x)) := tendsto_const_nhds
        simpa only [sub_self, norm_zero] using (hu'.sub hx).norm
      exact enPowZero hz hpr
  have hs (l : ℕ) : enSize p (u - enConv u (χ l)) = (∫ x, D l x) ^ p.toReal⁻¹ := by
    rw [enSizeLp (hu.sub (hv l)), lpNorm_eq_integral_norm_rpow_toReal hp0 hp'
      (hu.sub (hv l)).1]
  simp only [hs]
  exact enPowZero hlim (inv_pos.mpr hpr)

end

theorem energyEstimates (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) :
    EnergyEstimates n := by
  exact enOnlySmoothing hn (enSmoothSeq hn)

section BubbleCalculus

variable {n : ℕ}

private def obE (i : Fin n) : Space n := fun j => if j = i then 1 else 0

private def ObD (x : Space n) (i : Fin n) (f : Space n → ℝ) (v : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ HasDerivAt (fun r : ℝ => f (x + r • obE i)) v 0

variable {x : Space n} {i : Fin n} {f g : Space n → ℝ} {u v : ℝ}

private theorem ObD.val (hf : ObD x i f u) : partialDeriv f x i = u := by
  have hv : HasDerivAt (fun r : ℝ => x + r • obE i) (obE i) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (obE i)).const_add x)
  have hd : HasFDerivAt f (fderiv ℝ f x) ((fun r : ℝ => x + r • obE i) 0) := by
    simpa using hf.1.hasFDerivAt
  exact (hd.comp_hasDerivAt (0 : ℝ) hv).unique hf.2

private theorem obConst (x : Space n) (i : Fin n) (c : ℝ) :
    ObD x i (fun _ => c) 0 :=
  ⟨differentiableAt_const _, hasDerivAt_const _ _⟩

private theorem obVar (x : Space n) (i j : Fin n) :
    ObD x i (fun w => w j) (if j = i then 1 else 0) := by
  refine ⟨by fun_prop, ?_⟩
  simpa [obE, smul_eq_mul] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const (obE i j)).const_add (x j))

private theorem ObD.plus (a : ObD x i f u) (b : ObD x i g v) :
    ObD x i (fun w => f w + g w) (u + v) :=
  ⟨a.1.add b.1, a.2.add b.2⟩

private theorem ObD.minus (a : ObD x i f u) (b : ObD x i g v) :
    ObD x i (fun w => f w - g w) (u - v) :=
  ⟨a.1.sub b.1, a.2.sub b.2⟩

private theorem ObD.prod (a : ObD x i f u) (b : ObD x i g v) :
    ObD x i (fun w => f w * g w) (u * g x + f x * v) := by
  refine ⟨a.1.mul b.1, ?_⟩
  simpa using! a.2.mul b.2

private theorem ObD.quot (a : ObD x i f u) (b : ObD x i g v) (h : g x ≠ 0) :
    ObD x i (fun w => f w / g w) ((u * g x - f x * v) / g x ^ 2) := by
  refine ⟨?_, ?_⟩
  · simp only [div_eq_mul_inv]
    exact a.1.mul ((hasDerivAt_inv h).differentiableAt.comp x b.1)
  simpa using! a.2.div b.2 (by simpa using h)

private theorem ObD.pow (a : ObD x i f u) (k : ℕ) :
    ObD x i (fun w => f w ^ k) ((k : ℝ) * f x ^ (k - 1) * u) := by
  refine ⟨a.1.pow k, ?_⟩
  simpa using! a.2.pow k

private theorem ObD.rpow (a : ObD x i f u) (e : ℝ) (h : 0 < f x) :
    ObD x i (fun w => (f w) ^ e) (u * e * (f x) ^ (e - 1)) := by
  refine ⟨a.1.rpow_const (Or.inl h.ne'), ?_⟩
  simpa [mul_assoc, mul_comm, mul_left_comm] using!
    a.2.rpow_const (p := e) (Or.inl (by simpa using h.ne'))

private theorem obSum {F : Fin n → Space n → ℝ} {V : Fin n → ℝ}
    (h : ∀ j, ObD x i (F j) (V j)) :
    ObD x i (fun w => ∑ j, F j w) (∑ j, V j) := by
  classical
  suffices ∀ S : Finset (Fin n), ObD x i (fun w => ∑ j ∈ S, F j w) (∑ j ∈ S, V j) from
    this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using obConst x i 0
  | @insert a S ha ih => simpa [ha] using (h a).plus ih

private noncomputable def obY (z : Space n) (s : ℝ) (j : Fin n) (x : Space n) : ℝ :=
  s * (x j - z j)

private noncomputable def obR (z : Space n) (s : ℝ) (x : Space n) : ℝ :=
  ∑ j, obY z s j x ^ 2

private noncomputable def obD (z : Space n) (s : ℝ) (x : Space n) : ℝ :=
  s / (1 + obR z s x)

private noncomputable def obQ (z : Space n) (s : ℝ) (b : Space n) (t : ℝ)
    (x : Space n) : ℝ := (∑ j, b j * obY z s j x) - t

private noncomputable def obX (z : Space n) (s : ℝ) (b : Space n) (t : ℝ)
    (x : Space n) : ℝ := t + 2 / s * obD z s x * obQ z s b t x

private noncomputable def obB (z : Space n) (s : ℝ) (b : Space n) (t : ℝ)
    (j : Fin n) (x : Space n) : ℝ :=
  b j - obY z s j x * (obX z s b t x - t)

variable {z : Space n} {s : ℝ} {b : Space n} {t : ℝ}

private theorem obR_val : obR z s x = s ^ 2 * squaredDistance x z := by
  simp only [obR, obY, squaredDistance, mul_pow, Finset.mul_sum]

private theorem obRp (z x : Space n) (s : ℝ) : 0 < 1 + obR z s x :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem obDp (hs : 0 < s) (z x : Space n) : 0 < obD z s x :=
  div_pos hs (obRp z x s)

private theorem obYd (z x : Space n) (s : ℝ) (i j : Fin n) :
    ObD x i (obY z s j) (if j = i then s else 0) := by
  simpa [obY, mul_ite] using!
    (obConst x i s).prod ((obVar x i j).minus (obConst x i (z j)))

private theorem obRd (z x : Space n) (s : ℝ) (i : Fin n) :
    ObD x i (obR z s) (2 * obY z s i x * s) := by
  simpa [obR, mul_ite] using! obSum (fun j => (obYd z x s i j).pow 2)

private theorem obDd (z x : Space n) (s : ℝ) (i : Fin n) :
    ObD x i (obD z s) (-2 * obY z s i x * obD z s x ^ 2) := by
  convert (obConst x i s).quot ((obConst x i 1).plus (obRd z x s i)) (obRp z x s).ne' using 1
  · rfl
  · unfold obD
    have hp := obRp z x s
    field_simp
    ring

private theorem obXd (hs : 0 < s) (z x b : Space n) (t : ℝ) (i : Fin n) :
    ObD x i (obX z s b t) (2 * obD z s x * obB z s b t i x) := by
  have hq : ObD x i (obQ z s b t) (b i * s) := by
    simpa [obQ, mul_ite] using!
      (obSum (fun j => (obConst x i (b j)).prod (obYd z x s i j))).minus (obConst x i t)
  convert (obConst x i t).plus (((obConst x i (2 / s)).prod (obDd z x s i)).prod hq) using 1
  · rfl
  · unfold obB obX
    field_simp
    ring

private theorem obBd (hs : 0 < s) (z x b : Space n) (t : ℝ) (i : Fin n) :
    ObD x i (obB z s b t i)
      (-(s * (obX z s b t x - t) + obY z s i x * (2 * obD z s x * obB z s b t i x))) := by
  simpa [obB] using! (obConst x i (b i)).minus
    ((obYd z x s i i).prod ((obXd hs z x b t i).minus (obConst x i t)))

private noncomputable def obC (n : ℕ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 2)) ^ (((n : ℝ) - 2) / 4)

private theorem obN (hn : 3 ≤ n) : 0 < (n : ℝ) - 2 := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private theorem obCp (hn : 3 ≤ n) : 0 < obC n :=
  Real.rpow_pos_of_pos (mul_pos (by exact_mod_cast (show 0 < n by omega)) (obN hn)) _

private theorem obU_val (z x : Space n) (s : ℝ) :
    bubble z s x = obC n * (obD z s x) ^ (((n : ℝ) - 2) / 2) := by
  rw [obD, obR_val]
  rfl

private theorem obUp (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) :
    0 < bubble z s x := by
  rw [obU_val]
  exact mul_pos (obCp hn) (Real.rpow_pos_of_pos (obDp hs z x) _)

private theorem obWeight (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) :
    (bubble z s x) ^ (criticalPower n - 1) =
      (n : ℝ) * ((n : ℝ) - 2) * obD z s x ^ 2 := by
  have hp := obN hn
  have hd := obDp hs z x
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [obU_val, Real.mul_rpow (obCp hn).le (Real.rpow_nonneg hd.le _), obC,
    ← Real.rpow_mul (mul_pos hn0 hp).le, ← Real.rpow_mul hd.le]
  have he : ((n : ℝ) - 2) / 4 * (criticalPower n - 1) = 1 := by
    unfold criticalPower
    field_simp
    ring
  rw [he, Real.rpow_one, show ((n : ℝ) - 2) / 2 * (criticalPower n - 1) = 2 by
    linear_combination 2 * he]
  norm_num [Real.rpow_two]

private theorem obUd (hs : 0 < s) (z x : Space n) (i : Fin n) :
    ObD x i (bubble z s) (-((n : ℝ) - 2) * obY z s i x * obD z s x * bubble z s x) := by
  have hd := obDp hs z x
  have hf : bubble z s = fun w => obC n * (obD z s w) ^ (((n : ℝ) - 2) / 2) :=
    funext fun w => obU_val z w s
  rw [hf]
  convert (obConst x i (obC n)).prod
    ((obDd z x s i).rpow (((n : ℝ) - 2) / 2) hd) using 1
  rw [Real.rpow_sub_one hd.ne']
  field_simp
  ring

private theorem obGrad (hs : 0 < s) (z : Space n) :
    partialDeriv (bubble z s) = bubbleGradient z s := by
  funext x i
  rw [(obUd hs z x i).val, bubbleGradient, obY, obD, obR_val]
  ring

private theorem obXid (hs : 0 < s) (z x b : Space n) (t : ℝ) :
    (1 + obR z s x) * (obX z s b t x - t) = 2 * obQ z s b t x := by
  have hp := obRp z x s
  unfold obX obD
  field_simp
  ring

private theorem obTan (hs : 0 < s) (z b : Space n) (t : ℝ) :
    tangentMode z s b t = fun x => bubble z s x * obX z s b t x := by
  funext x
  unfold tangentMode dilationCoord
  rw [← obR_val]
  congr 1
  have hp := obRp z x s
  have h := obXid hs z x b t
  unfold obQ obY at h
  have he : (∑ j, b j * (2 * s * (x j - z j) / (1 + obR z s x))) =
      2 * (∑ j, b j * (s * (x j - z j))) / (1 + obR z s x) := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he, ← mul_div_assoc, ← add_div, div_eq_iff hp.ne']
  linear_combination -h

private theorem obM2 (b : Space n) (t : ℝ) :
    modeSize b t ^ 2 = (∑ j, b j ^ 2) + t ^ 2 :=
  Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

private theorem obB2 (hs : 0 < s) (z x b : Space n) (t : ℝ) :
    (∑ j, obB z s b t j x ^ 2) = modeSize b t ^ 2 - obX z s b t x ^ 2 := by
  have he : ∀ j, obB z s b t j x ^ 2 = b j ^ 2 -
      b j * obY z s j x * (2 * (obX z s b t x - t)) +
      obY z s j x ^ 2 * (obX z s b t x - t) ^ 2 := fun j => by unfold obB; ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, obM2]
  have h := obXid hs z x b t
  unfold obR obQ at h
  linear_combination (obX z s b t x - t) * h

private theorem obYB (hs : 0 < s) (z x b : Space n) (t : ℝ) :
    2 * (∑ j, obY z s j x * obB z s b t j x) =
      2 * t + (1 - obR z s x) * (obX z s b t x - t) := by
  have he : ∀ j, obY z s j x * obB z s b t j x = b j * obY z s j x -
      obY z s j x ^ 2 * (obX z s b t x - t) := fun j => by unfold obB; ring
  simp only [he, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h := obXid hs z x b t
  unfold obR obQ at *
  linear_combination -h

private theorem obXle (hs : 0 < s) (z x b : Space n) (t : ℝ) :
    |obX z s b t x| ≤ modeSize b t := by
  have hu : 0 ≤ ∑ j, obB z s b t j x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [obB2 hs] at hu
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs]
  exact sub_nonneg.mp hu

private theorem obTle (hn : 3 ≤ n) (hs : 0 < s) (z x b : Space n) (t : ℝ) :
    |tangentMode z s b t x| ≤ modeSize b t * bubble z s x := by
  rw [obTan hs, abs_mul, abs_of_pos (obUp hn hs z x), mul_comm]
  exact mul_le_mul_of_nonneg_right (obXle hs z x b t) (obUp hn hs z x).le

private theorem ObD.comp {F : ℝ → ℝ} (a : ObD x i f u) (b : HasDerivAt F v (f x)) :
    ObD x i (fun w => F (f w)) (v * u) := by
  refine ⟨b.differentiableAt.comp x a.1, ?_⟩
  have h : HasDerivAt F v ((fun r : ℝ => f (x + r • obE i)) 0) := by simpa using b
  exact h.comp 0 a.2

private noncomputable def obLift (z : Space n) (s : ℝ) (b : Space n) (t : ℝ)
    (F : ℝ → ℝ) (x : Space n) : ℝ := bubble z s x * F (obX z s b t x)

private noncomputable def obG (z : Space n) (s : ℝ) (b : Space n) (t : ℝ)
    (F G : ℝ → ℝ) (i : Fin n) (x : Space n) : ℝ :=
  bubble z s x * obD z s x * (-((n : ℝ) - 2) * obY z s i x * F (obX z s b t x) +
    2 * obB z s b t i x * G (obX z s b t x))

private noncomputable def obH (z : Space n) (s : ℝ) (b : Space n) (t : ℝ)
    (F G H : ℝ → ℝ) (i : Fin n) (x : Space n) : ℝ :=
  bubble z s x * obD z s x ^ 2 *
    (((n : ℝ) - 2) * ((n : ℝ) * obY z s i x ^ 2 - (1 + obR z s x)) * F (obX z s b t x) -
      2 * ((1 + obR z s x) * (obX z s b t x - t) +
        2 * (n : ℝ) * (obY z s i x * obB z s b t i x)) * G (obX z s b t x) +
      4 * obB z s b t i x ^ 2 * H (obX z s b t x))

private noncomputable def obL (n : ℕ) (M : ℝ) (F G H : ℝ → ℝ) (r : ℝ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 2) * F r + 4 * (n : ℝ) * r * G r - 4 * (M ^ 2 - r ^ 2) * H r

variable {F G H : ℝ → ℝ}

private theorem obLiftD (hs : 0 < s) (z x b : Space n) (t : ℝ) (i : Fin n)
    (hF : ∀ r, HasDerivAt F (G r) r) :
    ObD x i (obLift z s b t F) (obG z s b t F G i x) := by
  convert (obUd hs z x i).prod ((obXd hs z x b t i).comp (hF _)) using 1
  · rfl
  · unfold obG
    ring

set_option maxHeartbeats 800000 in
private theorem obGD (hs : 0 < s) (z x b : Space n) (t : ℝ) (i : Fin n)
    (hF : ∀ r, HasDerivAt F (G r) r) (hG : ∀ r, HasDerivAt G (H r) r) :
    ObD x i (obG z s b t F G i) (obH z s b t F G H i x) := by
  have hy : ObD x i (obY z s i) s := by simpa using obYd z x s i i
  have h1 := ((obConst x i (-((n : ℝ) - 2))).prod hy).prod
    ((obXd hs z x b t i).comp (hF _))
  have h2 := ((obConst x i 2).prod (obBd hs z x b t i)).prod
    ((obXd hs z x b t i).comp (hG _))
  convert ((obUd hs z x i).prod (obDd z x s i)).prod (h1.plus h2) using 1
  · rfl
  unfold obH
  have hd : (1 + obR z s x) * obD z s x = s :=
    by unfold obD; have := obRp z x s; field_simp
  linear_combination (bubble z s x * obD z s x *
    (-((n : ℝ) - 2) * F (obX z s b t x) - 2 * (obX z s b t x - t) * G (obX z s b t x))) * hd

set_option maxHeartbeats 500000 in
private theorem obLap (hs : 0 < s) (z x b : Space n) (t : ℝ) (F G H : ℝ → ℝ) :
    (∑ i, obH z s b t F G H i x) =
      -(bubble z s x * obD z s x ^ 2 * obL n (modeSize b t) F G H (obX z s b t x)) := by
  have h := obYB hs z x b t
  unfold obH obL
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [obB2 hs]
  have hr : (∑ j, obY z s j x ^ 2) = obR z s x := rfl
  rw [hr]
  linear_combination (-2 * (n : ℝ) * bubble z s x * obD z s x ^ 2 * G (obX z s b t x)) * h

private theorem obXc (_hs : 0 < s) (z b : Space n) (t : ℝ) :
    Continuous (obX z s b t) := by
  unfold obX obQ obD obR obY
  have he : ∀ x : Space n, 1 + (∑ j, (s * (x j - z j)) ^ 2) ≠ 0 :=
    fun x => (obRp z x s).ne'
  fun_prop (disch := first | exact _hs.ne' | apply he)

private theorem obUc (_hn : 3 ≤ n) (hs : 0 < s) (z : Space n) : Continuous (bubble z s) := by
  have hc : Continuous (obD z s) :=
    continuous_const.div (by unfold obR obY; fun_prop) fun x => (obRp z x s).ne'
  rw [show bubble z s = _ from funext (fun x => obU_val z x s)]
  exact continuous_const.mul (hc.rpow_const (fun x => Or.inl (obDp hs z x).ne'))

private theorem obDc (z : Space n) (s : ℝ) : Continuous (obD z s) := by
  exact continuous_const.div (by unfold obR obY; fun_prop) fun x => (obRp z x s).ne'

private theorem obHc (hn : 3 ≤ n) (hs : 0 < s) (z b : Space n) (t : ℝ)
    (i : Fin n) (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    Continuous (obH z s b t F G H i) := by
  have hx := obXc hs z b t
  have hu := obUc hn hs z
  have hd := obDc z s
  unfold obH obB obR obY
  fun_prop

private theorem obPp (hn : 3 ≤ n) : 1 < criticalPower n := by
  rw [criticalPower, lt_div_iff₀ (obN hn)]
  linarith

private theorem obExp (hn : 3 ≤ n) :
    ((n : ℝ) - 2) / 2 * (criticalPower n + 1) = n := by
  unfold criticalPower
  have hp := obN hn
  field_simp
  ring

private noncomputable def obMass (n : ℕ) : ℝ :=
  ∫ x : Space n, (bubble 0 1 x) ^ (criticalPower n + 1)

private theorem obPower (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) :
    (bubble z s x) ^ (criticalPower n + 1) =
      (obC n) ^ (criticalPower n + 1) * obD z s x ^ n := by
  have hd := obDp hs z x
  rw [obU_val, Real.mul_rpow (obCp hn).le (Real.rpow_nonneg hd.le _),
    ← Real.rpow_mul hd.le, obExp hn, Real.rpow_natCast]

private theorem obKernel (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) :
    bubble z s x * obD z s x ^ 2 * bubble z s x =
      (bubble z s x) ^ (criticalPower n + 1) / ((n : ℝ) * ((n : ℝ) - 2)) := by
  have hu := obUp hn hs z x
  have hp := obN hn
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [show criticalPower n + 1 = criticalPower n - 1 + 2 by ring,
    Real.rpow_add hu, obWeight hn hs, Real.rpow_two]
  field_simp

private theorem obTransform (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) (a : ℝ) :
    (bubble z s x) ^ (criticalPower n + 1) * (a + obR z s x) =
      s ^ n * ((bubble (0 : Space n) 1 (s • (x - z))) ^ (criticalPower n + 1) *
        (a + obR 0 1 (s • (x - z)))) := by
  have h : obR (0 : Space n) 1 (s • (x - z)) = obR z s x := by
    simp [obR, obY, smul_eq_mul]
  rw [obPower hn hs, obPower hn one_pos]
  unfold obD
  rw [h, div_pow, div_pow, one_pow]
  ring

private theorem obRlarge (x : Space n) : ‖x‖ ^ 2 ≤ obR 0 1 x := by
  have h : 0 ≤ obR 0 1 x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg x) h]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) h, sq_abs]
  simpa [obR, obY] using (Finset.single_le_sum (f := fun j => obY 0 1 j x ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem obWeighted0 (hn : 3 ≤ n) :
    Integrable (fun x : Space n =>
      (bubble 0 1 x) ^ (criticalPower n + 1) * (1 + obR 0 1 x)) volume := by
  have hn0 := obN hn
  have hd : (Module.finrank ℝ (Space n) : ℝ) < 2 * ((n : ℝ) - 1) := by
    simp [Space]
    linarith
  have hu := obUc hn one_pos (0 : Space n)
  have hi := integrable_rpow_neg_one_add_norm_sq (E := Space n) (μ := volume) hd
  refine (hi.const_mul ((obC n) ^ (criticalPower n + 1))).mono' ?_ ?_
  · have hf : Continuous (fun x : Space n =>
        (bubble 0 1 x) ^ (criticalPower n + 1) * (1 + obR 0 1 x)) := by
      exact (hu.rpow_const (fun x => Or.inl (obUp hn one_pos 0 x).ne')).mul
        (by unfold obR obY; fun_prop)
    exact hf.aestronglyMeasurable
  · filter_upwards with x
    have hr := obRp 0 x 1
    have hu0 := obUp hn one_pos 0 x
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu0 _) hr), obPower hn one_pos,
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (obCp hn).le _)
    have he : obD 0 1 x ^ n * (1 + obR 0 1 x) =
        (1 + obR 0 1 x) ^ (-(2 * ((n : ℝ) - 1)) / 2) := by
      rw [show -(2 * ((n : ℝ) - 1)) / 2 = -(n : ℝ) + 1 by ring,
        Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_one, Real.rpow_natCast]
      simp [obD]
    rw [he]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add le_rfl (obRlarge x)) (by linarith)

private theorem obTestPd {φ : Space n → ℝ} (hφ : IsTest φ) (i : Fin n) :
    Continuous (fun x => partialDeriv φ x i) ∧ HasCompactSupport (fun x => partialDeriv φ x i) := by
  have hd := hφ.1.continuous_fderiv (by simp)
  exact ⟨hd.clm_apply continuous_const, hφ.2.fderiv_apply (𝕜 := ℝ) (obE i)⟩

private theorem obIBP {φ : Space n → ℝ} (hφ : IsTest φ) (i : Fin n)
    (hf : Differentiable ℝ f) (hg : Continuous g) (hfg : ∀ x, ObD x i f (g x)) :
    (∫ x, f x * partialDeriv φ x i) = -(∫ x, g x * φ x) := by
  have h1 : Integrable (fun x => f x * partialDeriv φ x i) volume :=
    (hf.continuous.mul (obTestPd hφ i).1).integrable_of_hasCompactSupport
      ((obTestPd hφ i).2.mul_left)
  have h2 : Integrable (fun x => g x * φ x) volume :=
    (hg.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
  have h3 : Integrable (fun x => f x * φ x) volume :=
    (hf.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
  have he : g = fun x => fderiv ℝ f x (obE i) := funext fun x => (hfg x).val.symm
  rw [he] at h2 ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := f) (g := φ) (v := obE i) h2 h1 h3
    (fun x _ => hf x) (fun x _ => hφ.1.differentiable (by simp) x)

private theorem obWeak (hn : 3 ≤ n)
    (hf : MemLp f (ENNReal.ofReal (criticalPower n + 1)) volume)
    {k : Space n → Space n} (hk : ∀ i, MemLp (fun x => k x i) 2 volume)
    (hc : ∀ i, Continuous (fun x => k x i)) (hd : ∀ x i, ObD x i f (k x i)) :
    HasWeakGradient f k := by
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ⟨hf, hk, fun _ hφ j => obIBP hφ j (fun x => (hd x i).1)
    (hc j) (fun x => hd x j)⟩

private theorem obGreenTest (hn : 3 ≤ n) (hs : 0 < s) (z b : Space n) (t : ℝ)
    (hF : ∀ r, HasDerivAt F (G r) r) (hG : ∀ r, HasDerivAt G (H r) r) (hH : Continuous H)
    {φ : Space n → ℝ} (hφ : IsTest φ) :
    dirichlet (partialDeriv (obLift z s b t F)) (partialDeriv φ) =
      ∫ x, (bubble z s x * obD z s x ^ 2 * obL n (modeSize b t) F G H (obX z s b t x)) * φ x := by
  have hg (i) : Differentiable ℝ (obG z s b t F G i) :=
    fun x => (obGD hs z x b t i hF hG).1
  have hh (i) := obHc hn hs z b t i
    (continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt) hH
  have hd : partialDeriv (obLift z s b t F) = fun x i => obG z s b t F G i x :=
    funext fun x => funext fun i => (obLiftD hs z x b t i hF).val
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x => obG z s b t F G i x * partialDeriv φ x i) volume :=
    ((hg i).continuous.mul (obTestPd hφ i).1).integrable_of_hasCompactSupport
      (obTestPd hφ i).2.mul_left
  have hj (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x => obH z s b t F G H i x * φ x) volume :=
    ((hh i).mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
  unfold dirichlet
  rw [hd, integral_finsetSum _ hi]
  have ht (i) := obIBP hφ i (hg i) (hh i) (fun x => obGD hs z x b t i hF hG)
  simp only [ht, Finset.sum_neg_distrib, ← integral_finsetSum _ hj, ← Finset.sum_mul,
    obLap hs, neg_mul, integral_neg, neg_neg]

private theorem obGsBound (hn : 3 ≤ n) (hs : 0 < s) (z b : Space n) (t : ℝ)
    (i : Fin n) (x : Space n) {C : ℝ}
    (hF : |F (obX z s b t x)| ≤ C) (hG : |G (obX z s b t x)| ≤ C) :
    obG z s b t F G i x ^ 2 ≤
      (2 * (((n : ℝ) - 2) ^ 2 + 4 * modeSize b t ^ 2) * C ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) *
      ((bubble z s x) ^ (criticalPower n + 1) * (1 + obR z s x)) := by
  have hy : obY z s i x ^ 2 ≤ obR z s x :=
    Finset.single_le_sum (f := fun j => obY z s j x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hr : 0 ≤ obR z s x := (sq_nonneg _).trans hy
  have hb : obB z s b t i x ^ 2 ≤ modeSize b t ^ 2 := by
    apply (Finset.single_le_sum (f := fun j => obB z s b t j x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
    rw [obB2 hs]
    exact sub_le_self _ (sq_nonneg _)
  have hf2 : F (obX z s b t x) ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hF 2
  have hg2 : G (obX z s b t x) ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hG 2
  let a := -((n : ℝ) - 2) * obY z s i x * F (obX z s b t x)
  let e := 2 * obB z s b t i x * G (obX z s b t x)
  have ha : a ^ 2 ≤ ((n : ℝ) - 2) ^ 2 * (1 + obR z s x) * C ^ 2 := by
    unfold a
    rw [mul_pow, mul_pow, neg_sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hy.trans (le_add_of_nonneg_left one_pos.le))
      (sq_nonneg _)) hf2 (sq_nonneg _) (by positivity)
  have he : e ^ 2 ≤ 4 * modeSize b t ^ 2 * (1 + obR z s x) * C ^ 2 := by
    unfold e
    rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 4)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))) hg2 (sq_nonneg _) (by positivity)
  have hadd : (a + e) ^ 2 ≤ 2 * (((n : ℝ) - 2) ^ 2 + 4 * modeSize b t ^ 2) * C ^ 2 *
      (1 + obR z s x) := by linear_combination 2 * ha + 2 * he + sq_nonneg (a - e)
  calc
    _ = (bubble z s x * obD z s x ^ 2 * bubble z s x) * (a + e) ^ 2 := by
      unfold obG a e
      ring
    _ ≤ (bubble z s x * obD z s x ^ 2 * bubble z s x) * _ :=
      mul_le_mul_of_nonneg_left hadd (by have := obUp hn hs z x; positivity)
    _ = _ := by rw [obKernel hn hs]; ring

private theorem obLiftWeak (hn : 3 ≤ n) (hs : 0 < s) (z b : Space n) (t : ℝ)
    (hF : ∀ r, HasDerivAt F (G r) r) (hG : ∀ r, HasDerivAt G (H r) r)
    (hu : MemLp (bubble z s) (ENNReal.ofReal (criticalPower n + 1)) volume)
    (hi : Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1) *
      (1 + obR z s x)) volume)
    {C : ℝ} (hf : ∀ r : ℝ, |r| ≤ modeSize b t → |F r| ≤ C)
    (hg : ∀ r : ℝ, |r| ≤ modeSize b t → |G r| ≤ C) :
    HasWeakGradient (obLift z s b t F) (partialDeriv (obLift z s b t F)) := by
  have hd : partialDeriv (obLift z s b t F) = fun x i => obG z s b t F G i x :=
    funext fun x => funext fun i => (obLiftD hs z x b t i hF).val
  rw [hd]
  have hgc (i) : Continuous (obG z s b t F G i) :=
    continuous_iff_continuousAt.mpr fun x => (obGD hs z x b t i hF hG).1.continuousAt
  obtain ⟨j⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hlc : Continuous (obLift z s b t F) :=
    continuous_iff_continuousAt.mpr fun x => (obLiftD hs z x b t j hF).1.continuousAt
  refine obWeak hn ?_ ?_ hgc (fun x i => obLiftD hs z x b t i hF)
  · refine (hu.const_mul C).mono' hlc.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, obLift, abs_mul, abs_of_pos (obUp hn hs z x), mul_comm]
    exact mul_le_mul_of_nonneg_right (hf _ (obXle hs z x b t)) (obUp hn hs z x).le
  · intro i
    rw [memLp_two_iff_integrable_sq (hgc i).aestronglyMeasurable]
    refine (hi.const_mul (2 * (((n : ℝ) - 2) ^ 2 + 4 * modeSize b t ^ 2) * C ^ 2 /
      ((n : ℝ) * ((n : ℝ) - 2)))).mono' ((hgc i).pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact obGsBound hn hs z b t i x (hf _ (obXle hs z x b t)) (hg _ (obXle hs z x b t))

private def ObLaw (z : Space n) (s : ℝ) (b : Space n) (t : ℝ) (F G H : ℝ → ℝ) : Prop :=
  let T := obLift z s b t F
  HasWeakGradient T (partialDeriv T) ∧
    ∀ (v : Space n → ℝ) (k : Space n → Space n), HasWeakGradient v k →
      dirichlet (partialDeriv T) k =
        ∫ x, (bubble z s x * obD z s x ^ 2 * obL n (modeSize b t) F G H (obX z s b t x)) * v x

private def ObLaws (n : ℕ) : Prop :=
  ∀ (z : Space n) (s : ℝ), 0 < s →
    partialDeriv (bubble z s) = bubbleGradient z s ∧
    ∀ (b : Space n) (t : ℝ),
    ObLaw z s b t (fun _ => 1) (fun _ => 0) (fun _ => 0) ∧
    ObLaw z s b t (fun r => r) (fun _ => 1) (fun _ => 0) ∧
    ObLaw z s b t (fun r => r ^ 2) (fun r => 2 * r) (fun _ => 2)

private theorem obDirSwap (g h : Space n → Space n) : dirichlet g h = dirichlet h g := by
  unfold dirichlet
  simp only [mul_comm]

private theorem obDirSelf (g : Space n → Space n) :
    gradientNorm g ^ 2 = dirichlet g g := by
  unfold gradientNorm dirichlet
  rw [Real.sq_sqrt (integral_nonneg (fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
  simp only [sq]

private theorem obUEq (hn : 3 ≤ n) (hl : ObLaws n) (hs : 0 < s) (z : Space n) :
    HasWeakGradient (bubble z s) (bubbleGradient z s) ∧
      ∀ (v : Space n → ℝ) (k : Space n → Space n), HasWeakGradient v k →
        dirichlet (bubbleGradient z s) k = ∫ x, (bubble z s x) ^ (criticalPower n) * v x := by
  have h := ((hl z s hs).2 0 0).1
  have hf : obLift z s 0 0 (fun _ => 1) = bubble z s := by
    funext x
    simp [obLift]
  dsimp only [ObLaw] at h
  rw [hf, (hl z s hs).1] at h
  refine ⟨h.1, fun v k hv => ?_⟩
  rw [h.2 v k hv]
  apply integral_congr_ae
  filter_upwards with x
  rw [show (bubble z s x) ^ (criticalPower n) =
    (bubble z s x) ^ (criticalPower n - 1) * bubble z s x by
      rw [← Real.rpow_add_one (obUp hn hs z x).ne', sub_add_cancel], obWeight hn hs]
  unfold obL
  ring

private theorem obPot (z : Space n) (s : ℝ) (w v : Space n → ℝ) :
    potential z s w v = ∫ x, (bubble z s x) ^ (criticalPower n - 1) * w x * v x := rfl

private theorem obTEq (hn : 3 ≤ n) (hl : ObLaws n) (hs : 0 < s) (z b : Space n) (t : ℝ) :
    let T := tangentMode z s b t
    HasWeakGradient T (partialDeriv T) ∧
      ∀ (v : Space n → ℝ) (k : Space n → Space n), HasWeakGradient v k →
        dirichlet k (partialDeriv T) = criticalPower n * potential z s v T := by
  have h := ((hl z s hs).2 b t).2.1
  have ht : tangentMode z s b t = obLift z s b t (fun r => r) := obTan hs z b t
  rw [ht]
  refine ⟨h.1, fun v k hv => ?_⟩
  rw [obDirSwap, h.2 v k hv, obPot, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [obWeight hn hs]
  have hp := obN hn
  unfold obL criticalPower obLift
  field_simp
  ring

private theorem obXsqInt (hn : 3 ≤ n) (hs : 0 < s) (z b : Space n) (t : ℝ)
    (hu : Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1)) volume) :
    Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1) * obX z s b t x ^ 2)
      volume := by
  refine (hu.mul_const (modeSize b t ^ 2)).mono'
    (hu.aestronglyMeasurable.mul ((obXc hs z b t).pow 2).aestronglyMeasurable) ?_
  filter_upwards with x
  have hp := Real.rpow_pos_of_pos (obUp hn hs z x) (criticalPower n + 1)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le (sq_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ hp.le
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (obXle hs z x b t) 2

private theorem obSecond (hn : 3 ≤ n) (hl : ObLaws n) (hs : 0 < s) (z b : Space n) (t : ℝ)
    (hu : Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1)) volume) :
    (∫ x, (bubble z s x) ^ (criticalPower n + 1) * obX z s b t x ^ 2) =
      (∫ x, (bubble z s x) ^ (criticalPower n + 1)) / ((n : ℝ) + 1) * modeSize b t ^ 2 := by
  let T := obLift z s b t (fun r => r ^ 2)
  let M := modeSize b t
  let D := (n : ℝ) * ((n : ℝ) - 2)
  let A := (D + 8 * ((n : ℝ) + 1)) / D
  let B := 8 * M ^ 2 / D
  let p := fun x => (bubble z s x) ^ (criticalPower n + 1)
  let r := fun x => p x * obX z s b t x ^ 2
  have hd : 0 < D := mul_pos (by exact_mod_cast (show 0 < n by omega)) (obN hn)
  have hq := ((hl z s hs).2 b t).2.2
  obtain ⟨hw, he⟩ := obUEq hn hl hs z
  have h1 : dirichlet (bubbleGradient z s) (partialDeriv T) = ∫ x, r x := by
    rw [he T _ hq.1]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [r, p, T, obLift]
    rw [Real.rpow_add_one (obUp hn hs z x).ne']
    ring
  have h2 : dirichlet (partialDeriv T) (bubbleGradient z s) =
      A * (∫ x, r x) - B * (∫ x, p x) := by
    rw [hq.2 _ _ hw, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((obXsqInt hn hs z b t hu).const_mul A) (hu.const_mul B)]
    apply integral_congr_ae
    filter_upwards with x
    rw [mul_right_comm _ _ (bubble z s x), obKernel hn hs]
    dsimp [A, B, r, p, M, D, obL]
    ring
  rw [obDirSwap, h1] at h2
  change (∫ x, r x) = (∫ x, p x) / ((n : ℝ) + 1) * M ^ 2
  dsimp only [A, B] at h2
  field_simp at h2
  field_simp
  linarith

private theorem obTnorm (hn : 3 ≤ n) (hl : ObLaws n) (hs : 0 < s) (z b : Space n) (t : ℝ)
    (hu : Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1)) volume) :
    gradientNorm (partialDeriv (tangentMode z s b t)) ^ 2 =
      (criticalPower n * ((∫ x, (bubble z s x) ^ (criticalPower n + 1)) /
        ((n : ℝ) + 1))) * modeSize b t ^ 2 := by
  obtain ⟨hw, he⟩ := obTEq hn hl hs z b t
  rw [obDirSelf, he _ _ hw, mul_assoc, ← obSecond hn hl hs z b t hu]
  congr 1
  rw [obPot]
  apply integral_congr_ae
  filter_upwards with x
  rw [obTan hs, show criticalPower n + 1 = criticalPower n - 1 + 2 by ring,
    Real.rpow_add (obUp hn hs z x), Real.rpow_two]
  ring

private theorem obProfile (hn : 3 ≤ n) (hl : ObLaws n)
    {m c : ℝ} (hm : 0 < m) (hmass : ∀ (z : Space n) (s : ℝ), 0 < s →
      Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1)) volume ∧
      (∫ x, (bubble z s x) ^ (criticalPower n + 1)) = m ∧
      lpSize (criticalPower n + 1) (bubble z s) ≤ c) :
    ProfileEstimates n := by
  let d := Real.sqrt (criticalPower n * (m / ((n : ℝ) + 1)))
  have hp : 0 < criticalPower n := zero_lt_one.trans (obPp hn)
  have hd : 0 < d := by unfold d; positivity
  let C := max (max c 1) (max d d⁻¹)
  have h1 : 1 ≤ C := le_max_of_le_left (le_max_right _ _)
  refine ⟨C, zero_lt_one.trans_le h1, ?_⟩
  intro z s hs
  obtain ⟨hw, he⟩ := obUEq hn hl hs z
  obtain ⟨hi, hm', hu⟩ := hmass z s hs
  refine ⟨hw, hu.trans (le_max_of_le_left (le_max_left _ _)), he, ?_⟩
  intro b t
  have hM : 0 ≤ modeSize b t := Real.sqrt_nonneg _
  obtain ⟨hw', he'⟩ := obTEq hn hl hs z b t
  have hg : gradientNorm (partialDeriv (tangentMode z s b t)) = d * modeSize b t := by
    have h := obTnorm hn hl hs z b t hi
    rw [hm'] at h
    apply_fun Real.sqrt at h
    rwa [Real.sqrt_sq (show 0 ≤ gradientNorm _ from Real.sqrt_nonneg _),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hM] at h
  refine ⟨hw', fun x => (obTle hn hs z x b t).trans ?_, ?_, ?_, he'⟩
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM h1) (obUp hn hs z x).le
  · rw [hg]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hM
  · rw [hg, ← mul_assoc]
    apply le_mul_of_one_le_left hM
    rw [← div_le_iff₀ hd, one_div]
    exact le_max_of_le_right (le_max_right _ _)

/- The spectral reduction uses tests normalized in the potential pairing.
   The upper bounds c on tests need not be uniform in the degree. -/
private noncomputable def obMu (n j : ℕ) : ℝ :=
  1 + 4 / ((n : ℝ) * (n - 2)) * ((j : ℝ) * (j + n - 1))

private theorem obMuOne (hn : 3 ≤ n) : obMu n 1 = criticalPower n := by
  have h := obN hn
  have h0 : 0 < (n : ℝ) := by linarith
  unfold criticalPower obMu
  push_cast
  field_simp
  ring

private theorem obMuInc (hn : 3 ≤ n) : StrictMono (obMu n) := by
  have h := obN hn
  have h0 : 0 < (n : ℝ) := by linarith
  intro a b hab
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  unfold obMu
  apply add_lt_add_of_le_of_lt (le_refl _)
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hab' (by linarith)
    (by linarith) (by linarith)

private theorem obMuPos (hn : 3 ≤ n) (j : ℕ) : 0 < obMu n j := by
  have h := (obMuInc hn).monotone (Nat.zero_le j)
  simpa [obMu] using (show 0 < obMu n 0 by simp [obMu]).trans_le h

private theorem obCut (hn : 3 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ j, N ≤ j → 1 ≤ ε * obMu n j := by
  have hp := obN hn
  have h0 : 0 < (n : ℝ) := by linarith
  let a := 4 / ((n : ℝ) * (n - 2))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / (ε * a))
  refine ⟨N, fun j hj => ?_⟩
  have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
  have hl : (j : ℝ) ≤ j * ((j : ℝ) + n - 1) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have h := (div_le_iff₀ (mul_pos he ha)).mp (hN.trans (hj'.trans hl))
  change 1 ≤ ε * (1 + a * _)
  linear_combination h + he

private def ObFrame (n : ℕ) : Prop :=
  ∃ (d : ℕ → ℕ) (c : ∀ j, Fin (d j) → ℝ),
    (∀ j i, 0 < c j i) ∧
    ∀ (z : Space n) (s : ℝ), 0 < s →
      ∃ V : ∀ j, Fin (d j) → Space n → ℝ,
        (∀ j i, HasWeakGradient (V j i) (partialDeriv (V j i)) ∧
          (∀ x, |V j i x| ≤ c j i * bubble z s x) ∧
          gradientNorm (partialDeriv (V j i)) ≤ c j i) ∧
        (∀ i, ∃ b t, V 1 i = tangentMode z s b t) ∧
        (∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
          ∀ j i, dirichlet h (partialDeriv (V j i)) =
            obMu n j * potential z s w (V j i)) ∧
        (∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
          (∀ N : ℕ, ∑ j ∈ Finset.range N, ∑ i, obMu n j * potential z s w (V j i) ^ 2 ≤
            gradientNorm h ^ 2) ∧
          ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
            potential z s w w ≤ (∑ j ∈ Finset.range N, ∑ i, potential z s w (V j i) ^ 2) + δ)

private theorem obSpecSum (hn : 3 ≤ n) {ε : ℝ} (he : 0 < ε) (d : ℕ → ℕ)
    (c : ∀ j, Fin (d j) → ℝ) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (a : ∀ j, Fin (d j) → ℝ) (A E P : ℝ),
        (∀ i, a 1 i = 0) →
        (∀ j i, |(obMu n j - criticalPower n) * a j i| ≤ c j i * A) →
        (∀ N : ℕ, ∑ j ∈ Finset.range N, ∑ i, obMu n j * a j i ^ 2 ≤ E) →
        (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, P ≤ (∑ j ∈ Finset.range N, ∑ i, a j i ^ 2) + δ) →
        P ≤ L * A ^ 2 + ε * E := by
  obtain ⟨K, hK⟩ := obCut hn he
  let B := fun j => ∑ i, (c j i / |obMu n j - criticalPower n|) ^ 2
  have hb (j) : 0 ≤ B j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let L := 1 + ∑ j ∈ Finset.range K, B j
  have hl : 0 < L := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => hb j)
  refine ⟨L, hl, ?_⟩
  intro a A E P hone htest henergy happrox
  have hlow (j : ℕ) : ∑ i, a j i ^ 2 ≤ B j * A ^ 2 := by
    unfold B
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    by_cases hj : j = 1
    · subst j
      rw [hone, zero_pow (by decide : 2 ≠ 0)]
      positivity
    have hne : obMu n j - criticalPower n ≠ 0 := by
      rw [← obMuOne hn]
      exact sub_ne_zero.mpr ((obMuInc hn).injective.ne hj)
    have hh := htest j i
    rw [abs_mul, mul_comm] at hh
    have hi := (le_div_iff₀ (abs_pos.mpr hne)).mpr hh
    rw [mul_div_right_comm] at hi
    rw [← mul_pow, ← sq_abs (a j i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  by_contra! h
  obtain ⟨N, hN⟩ := happrox ((P - (L * A ^ 2 + ε * E)) / 2) (by linarith)
  let lo := fun j => if j < K then B j else 0
  have hlo : ∑ j ∈ Finset.range N, lo j ≤ L := by
    have hsub : (Finset.range N).filter (· < K) ⊆ Finset.range K :=
      fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    unfold lo L
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hb j)).trans
      (le_add_of_nonneg_left one_pos.le)
  have hu : (∑ j ∈ Finset.range N, ∑ i, a j i ^ 2) ≤
      (∑ j ∈ Finset.range N, lo j) * A ^ 2 +
      ε * (∑ j ∈ Finset.range N, ∑ i, obMu n j * a j i ^ 2) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    unfold lo
    split
    · exact (hlow j).trans (le_add_of_nonneg_right (mul_nonneg he.le
        (Finset.sum_nonneg fun _ _ => mul_nonneg (obMuPos hn j).le (sq_nonneg _))))
    · rename_i hj
      rw [zero_mul, zero_add, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (hK j (by omega))
  linarith only [h, hN, hu, mul_le_mul_of_nonneg_right hlo (sq_nonneg A),
    mul_le_mul_of_nonneg_left (henergy N) he.le]

private theorem obScaleWeak {w : Space n → ℝ} {h : Space n → Space n}
    (hw : HasWeakGradient w h) (a : ℝ) :
    HasWeakGradient (fun x => a * w x) (fun x i => a * h x i) := by
  refine ⟨hw.1.const_mul a, fun i => (hw.2.1 i).const_mul a, ?_⟩
  intro φ hφ i
  simp only [mul_assoc, integral_const_mul, hw.2.2 φ hφ i, mul_neg]

private theorem obScaleGrad (h : Space n → Space n) {a : ℝ} (ha : 0 ≤ a) :
    gradientNorm (fun x i => a * h x i) = a * gradientNorm h := by
  simp only [gradientNorm, mul_pow, ← Finset.mul_sum, integral_const_mul,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private theorem obProbe {z : Space n} {s A : ℝ} {w v : Space n → ℝ}
    {h k : Space n → Space n} (hp : ProbeBound z s w h A)
    {c : ℝ} (hc : 0 < c) (hv : HasWeakGradient v k) (hk : gradientNorm k ≤ c)
    (hle : ∀ x, |v x| ≤ c * bubble z s x) :
    |dirichlet h k - criticalPower n * potential z s w v| ≤ c * A := by
  have hg : gradientNorm (fun x i => c⁻¹ * k x i) ≤ 1 := by
    rw [obScaleGrad k (inv_pos.mpr hc).le, inv_mul_le_iff₀ hc, mul_one]
    exact hk
  have ht (x) : |c⁻¹ * v x| ≤ bubble z s x := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
    exact hle x
  have ha := hp _ _ (obScaleWeak hv c⁻¹) hg ht
  have hd : dirichlet h (fun x i => c⁻¹ * k x i) = c⁻¹ * dirichlet h k := by
    unfold dirichlet
    simp only [mul_left_comm _ c⁻¹, ← Finset.mul_sum, integral_const_mul]
  have he : potential z s w (fun x => c⁻¹ * v x) = c⁻¹ * potential z s w v := by
    unfold potential
    simp only [mul_left_comm _ c⁻¹, integral_const_mul]
  rw [hd, he, mul_left_comm (criticalPower n), ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc] at ha
  exact ha

private theorem obSpectral (hn : 3 ≤ n) (hf : ObFrame n) : SpectralEstimate n := by
  obtain ⟨d, c, hc, hf⟩ := hf
  intro ε he
  obtain ⟨L, hl, hsum⟩ := obSpecSum hn he d c
  refine ⟨L, hl, ?_⟩
  intro z s hs w h hw ho A _ hp
  obtain ⟨V, hv, ht, heq, hb⟩ := hf z s hs
  obtain ⟨hen, happ⟩ := hb w h hw
  refine hsum (fun j i => potential z s w (V j i)) A (gradientNorm h ^ 2)
    (potential z s w w) ?_ ?_ hen happ
  · intro i
    have hz : dirichlet h (partialDeriv (V 1 i)) = 0 := by
      obtain ⟨b, t, hbt⟩ := ht i
      rw [hbt]
      exact ho b t
    rw [heq w h hw 1 i] at hz
    exact (mul_eq_zero.mp hz).resolve_left (obMuPos hn _).ne'
  · intro j i
    obtain ⟨hvi, hpt, hgr⟩ := hv j i
    rw [sub_mul, ← heq w h hw j i]
    exact obProbe hp (hc j i) hvi hgr hpt


private theorem obDirInt {g h : Space n → Space n}
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (hh : ∀ i, MemLp (fun x => h x i) 2 volume) :
    Integrable (fun x => ∑ i, g x i * h x i) volume :=
  integrable_finsetSum _ fun i _ => (hg i).integrable_mul (hh i)

private theorem obDirSub {g h k : Space n → Space n}
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (hh : ∀ i, MemLp (fun x => h x i) 2 volume)
    (hk : ∀ i, MemLp (fun x => k x i) 2 volume) :
    dirichlet g (h - k) = dirichlet g h - dirichlet g k := by
  simp only [dirichlet, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [integral_sub (obDirInt hg hh) (obDirInt hg hk)]

private theorem obDirCS {g h : Space n → Space n}
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (hh : ∀ i, MemLp (fun x => h x i) 2 volume) :
    |dirichlet g h| ≤ gradientNorm g * gradientNorm h := by
  have hquad (a : ℝ) : 0 ≤ gradientNorm g ^ 2 - (2 * a) * dirichlet g h +
      a ^ 2 * gradientNorm h ^ 2 := by
    have hsub : Integrable (fun x => (∑ i, g x i * g x i) - 2 * a * (∑ i, g x i * h x i)) volume :=
      (obDirInt hg hg).sub ((obDirInt hg hh).const_mul (2 * a))
    rw [obDirSelf, obDirSelf, dirichlet, dirichlet, dirichlet, ← integral_const_mul,
      ← integral_const_mul, ← integral_sub (obDirInt hg hg) ((obDirInt hg hh).const_mul _),
      ← integral_add hsub
        ((obDirInt hh hh).const_mul _)]
    refine integral_nonneg fun x => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ => by linear_combination sq_nonneg (g x i - a * h x i)
  have hg0 : 0 ≤ gradientNorm g := Real.sqrt_nonneg _
  have hh0 : 0 ≤ gradientNorm h := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hg0 hh0)
  rw [sq_abs, mul_pow]
  by_cases hz : gradientNorm h = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
    by_cases hz' : dirichlet g h = 0
    · simp [hz']
    have he := hquad ((gradientNorm g ^ 2 + 1) / dirichlet g h)
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
      mul_assoc (2 : ℝ), div_mul_cancel₀ _ hz'] at he
    nlinarith [sq_nonneg (gradientNorm g)]
  · have hp := sq_pos_of_ne_zero hz
    have he := hquad (dirichlet g h / gradientNorm h ^ 2)
    field_simp at he
    linarith

private theorem obTestLp {φ : Space n → ℝ} (hφ : IsTest φ) (i : Fin n) :
    MemLp (fun x => partialDeriv φ x i) 2 volume :=
  (obTestPd hφ i).1.memLp_of_hasCompactSupport (obTestPd hφ i).2

private theorem obExtend (he : EnergyEstimates n) {g : Space n → Space n}
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (J : Space n → ℝ)
    (hj : ∃ c : ℝ, 0 ≤ c ∧ ∀ v : Space n → ℝ,
      MemLp v (ENNReal.ofReal (criticalPower n + 1)) volume →
        Integrable (fun x => J x * v x) volume ∧
        |∫ x, J x * v x| ≤ c * lpSize (criticalPower n + 1) v)
    (ht : ∀ φ : Space n → ℝ, IsTest φ →
      dirichlet g (partialDeriv φ) = ∫ x, J x * φ x)
    (w : Space n → ℝ) (h : Space n → Space n) (hw : HasWeakGradient w h) :
    dirichlet g h = ∫ x, J x * w x := by
  obtain ⟨S, hS, he⟩ := he
  obtain ⟨c, hc, hj⟩ := hj
  let R := dirichlet g h - ∫ x, J x * w x
  suffices |R| = 0 from sub_eq_zero.mp (abs_eq_zero.mp this)
  have hg0 : 0 ≤ gradientNorm g := Real.sqrt_nonneg _
  by_contra hh
  have hr := lt_of_le_of_ne (abs_nonneg R) (Ne.symm hh)
  let ε := |R| / (gradientNorm g + c + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨φ, hφ, hl, hk⟩ := (he w h hw).1 ε hε
  have hm : MemLp φ (ENNReal.ofReal (criticalPower n + 1)) volume :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have hd := obDirCS hg (h := h - partialDeriv φ) (fun i => (hw.2.1 i).sub (obTestLp hφ i))
  rw [obDirSub hg hw.2.1 (obTestLp hφ), ht φ hφ] at hd
  have hu := (hj _ (hw.1.sub hm)).2
  simp only [Pi.sub_apply, mul_sub] at hu
  rw [integral_sub (hj _ hw.1).1 (hj _ hm).1] at hu
  have hq : |R| ≤ gradientNorm g * ε + c * ε := by
    have hr' : R = (dirichlet g h - ∫ x, J x * φ x) -
        ((∫ x, J x * w x) - ∫ x, J x * φ x) := by unfold R; ring
    rw [hr']
    exact (abs_sub _ _).trans (add_le_add
      (hd.trans (mul_le_mul_of_nonneg_left hk.le hg0))
      (hu.trans (mul_le_mul_of_nonneg_left hl.le hc)))
  have hq' : ε * (gradientNorm g + c + 1) = |R| :=
    div_mul_cancel₀ _ (by positivity)
  linarith

private theorem obMem {p : ℝ} (hp : 0 < p)
    (hf : AEStronglyMeasurable f volume) (hi : Integrable (fun x => ‖f x‖ ^ p) volume) :
    MemLp f (ENNReal.ofReal p) volume := by
  have he := (ENNReal.ofReal_pos.mpr hp).ne'
  apply (memLp_norm_rpow_iff (p := ENNReal.ofReal p) hf he ENNReal.ofReal_ne_top).mp
  rw [ENNReal.div_self he ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le, memLp_one_iff_integrable]
  exact hi

private theorem obLpEq {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    lpSize p f = (∫ x, ‖f x‖ ^ p) ^ (1 / p) := by
  have he := (ENNReal.ofReal_pos.mpr hp).ne'
  have hi := hf.integrable_norm_rpow he ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hi
  rw [lpSize, eLpNorm_eq_lintegral_rpow_enorm_toReal he ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
      (fun x => Real.rpow_nonneg (norm_nonneg (f x)) p)) hi.aestronglyMeasurable]
  have hn (x : Space n) : ENNReal.ofReal (‖f x‖ ^ p) = ‖f x‖ₑ ^ p := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) hp.le]
    have hz : ENNReal.ofReal ‖f x‖ = ‖f x‖ₑ := by
      first
      | (simp; done)
      | change ENNReal.ofReal (↑‖f x‖₊ : ℝ) = (↑‖f x‖₊ : ENNReal)
        simp only [ENNReal.ofReal_coe_nnreal]
    rw [hz]
  simp only [hn]

private theorem obHolder (hn : 3 ≤ n) {J : Space n → ℝ}
    (hj : MemLp J (ENNReal.ofReal (dualPower n)) volume) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v : Space n → ℝ,
      MemLp v (ENNReal.ofReal (criticalPower n + 1)) volume →
        Integrable (fun x => J x * v x) volume ∧
        |∫ x, J x * v x| ≤ c * lpSize (criticalPower n + 1) v := by
  have hp := obPp hn
  have hp0 : 0 < criticalPower n := by linarith
  have hq : 0 < dualPower n := by unfold dualPower; positivity
  have hr : Real.HolderConjugate (dualPower n) (criticalPower n + 1) := by
    rw [Real.holderConjugate_iff]
    constructor
    · unfold dualPower
      rw [lt_div_iff₀ hp0]
      linarith
    · unfold dualPower
      field_simp
  have : ENNReal.HolderTriple (ENNReal.ofReal (dualPower n))
      (ENNReal.ofReal (criticalPower n + 1)) 1 := hr.ennrealOfReal
  refine ⟨lpSize (dualPower n) J, ENNReal.toReal_nonneg, ?_⟩
  intro v hv
  refine ⟨hj.integrable_mul hv, ?_⟩
  rw [← Real.norm_eq_abs, obLpEq hq hj, obLpEq (by positivity) hv]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul]
  exact integral_mul_norm_le_Lp_mul_Lq hr hj hv
private theorem obSource (hn : 3 ≤ n) (hs : 0 < s) (z b : Space n) (t : ℝ)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    (hu : Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1)) volume) :
    let J := fun x => bubble z s x * obD z s x ^ 2 * obL n (modeSize b t) F G H (obX z s b t x)
    MemLp J (ENNReal.ofReal (dualPower n)) volume := by
  intro J
  let q := dualPower n
  let D := (n : ℝ) * ((n : ℝ) - 2)
  have hd : 0 < D := mul_pos (by exact_mod_cast (show 0 < n by omega)) (obN hn)
  have hp := obPp hn
  have hp0 : 0 < criticalPower n := by linarith
  have hq : 0 < q := by unfold q dualPower; positivity
  have hpq : criticalPower n * q = criticalPower n + 1 := by unfold q dualPower; field_simp
  have hL : Continuous (obL n (modeSize b t) F G H) := by unfold obL; fun_prop
  have hc : Continuous J :=
    ((obUc hn hs z).mul ((obDc z s).pow 2)).mul (hL.comp (obXc hs z b t))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -modeSize b t) (b := modeSize b t)).exists_bound_of_continuousOn
    hL.continuousOn
  have powMem : MemLp (fun x => (bubble z s x) ^ (criticalPower n))
      (ENNReal.ofReal q) volume := by
    have hc' : Continuous (fun x => (bubble z s x) ^ (criticalPower n)) :=
      (obUc hn hs z).rpow_const (fun x => Or.inl (obUp hn hs z x).ne')
    apply obMem hq hc'.aestronglyMeasurable
    refine hu.congr ?_
    filter_upwards with x
    have hx := obUp hn hs z x
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _), ← Real.rpow_mul hx.le, hpq]
  refine (powMem.const_mul (C / D)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  have h := hC (obX z s b t x) (abs_le.mp (obXle hs z x b t))
  have hu' := obUp hn hs z x
  have hd' := obDp hs z x
  rw [Real.norm_eq_abs] at h
  dsimp only [J]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < bubble z s x * obD z s x ^ 2)]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  rw [show (bubble z s x) ^ (criticalPower n) =
    (bubble z s x) ^ (criticalPower n - 1) * bubble z s x by
      rw [← Real.rpow_add_one hu'.ne', sub_add_cancel], obWeight hn hs]
  change _ = C / D * (D * _ * _)
  field_simp

private theorem obAnyLaw (hn : 3 ≤ n) (he : EnergyEstimates n)
    (hm : ∀ (z : Space n) (s : ℝ), 0 < s →
      MemLp (bubble z s) (ENNReal.ofReal (criticalPower n + 1)) volume ∧
      Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1)) volume ∧
      Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1) * (1 + obR z s x)) volume) :
    ∀ (z : Space n) (s : ℝ), 0 < s → ∀ (b : Space n) (t : ℝ)
      (F G H : ℝ → ℝ), (∀ r, HasDerivAt F (G r) r) →
        (∀ r, HasDerivAt G (H r) r) → Continuous H → ObLaw z s b t F G H := by
  intro z s hs b t F G H hf hg hh
  obtain ⟨hu, hi, hw⟩ := hm z s hs
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hd : Continuous G := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -modeSize b t) (b := modeSize b t)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -modeSize b t) (b := modeSize b t)).exists_bound_of_continuousOn
    hd.continuousOn
  have hv := obLiftWeak hn hs z b t hf hg hu hw (C := max C D)
    (fun r hr => (hC r (abs_le.mp hr)).trans (le_max_left _ _))
    (fun r hr => (hD r (abs_le.mp hr)).trans (le_max_right _ _))
  refine ⟨hv, ?_⟩
  exact obExtend he hv.2.1 _ (obHolder hn (obSource hn hs z b t hc hd hh hi))
    (fun _ hφ => obGreenTest hn hs z b t hf hg hh hφ)

private theorem obLawsOfEnergy (hn : 3 ≤ n) (he : EnergyEstimates n)
    (hm : ∀ (z : Space n) (s : ℝ), 0 < s →
      MemLp (bubble z s) (ENNReal.ofReal (criticalPower n + 1)) volume ∧
      Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1)) volume ∧
      Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1) * (1 + obR z s x)) volume) :
    ObLaws n := by
  intro z s hs
  refine ⟨obGrad hs z, ?_⟩
  intro b t
  have h := obAnyLaw hn he hm z s hs b t
  refine ⟨h _ _ _ (fun x => hasDerivAt_const x _) (fun x => hasDerivAt_const x _) continuous_const,
    h _ _ _ (fun x => hasDerivAt_id' x) (fun x => hasDerivAt_const x _) continuous_const,
    h _ _ _ ?_ ?_ continuous_const⟩
  · intro x
    have hh := (hasDerivAt_id' x).pow 2
    simp at hh
    exact hh
  · intro x
    simpa using (hasDerivAt_id' x).const_mul 2

private theorem obMassTransfer (hs : 0 < s) (z : Space n) (f : Space n → ℝ) :
    (∫ x, s ^ n * f (s • (x - z))) = ∫ x, f x := by
  rw [integral_const_mul]
  simp only [sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun x : Space n => f (s • x)) (-z),
    Measure.integral_comp_smul_of_nonneg volume f s (hR := hs.le)]
  simp only [Space, Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
  field_simp

private theorem obMassMove (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    (∫ x, (bubble z s x) ^ (criticalPower n + 1)) = obMass n := by
  have hf (x : Space n) : (bubble z s x) ^ (criticalPower n + 1) =
      s ^ n * (bubble (0 : Space n) 1 (s • (x - z))) ^ (criticalPower n + 1) := by
    have h := obTransform hn hs z x 1
    have h' := obTransform hn hs z x 0
    linear_combination h - h'
  rw [funext hf]
  exact obMassTransfer hs z (fun x => (bubble 0 1 x) ^ (criticalPower n + 1))

private theorem obMass0 (hn : 3 ≤ n) :
    Integrable (fun x : Space n => (bubble 0 1 x) ^ (criticalPower n + 1)) volume ∧
      0 < obMass n := by
  have hc : Continuous (fun x : Space n => (bubble 0 1 x) ^ (criticalPower n + 1)) :=
    (obUc hn one_pos 0).rpow_const (fun x => Or.inl (obUp hn one_pos 0 x).ne')
  have hp (x : Space n) := Real.rpow_pos_of_pos (obUp hn one_pos 0 x) (criticalPower n + 1)
  have hi : Integrable (fun x : Space n => (bubble 0 1 x) ^ (criticalPower n + 1)) volume := by
    refine (obWeighted0 hn).mono' hc.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (hp x)]
    exact le_mul_of_one_le_right (hp x).le
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine ⟨hi, ?_⟩
  exact integral_pos_of_integrable_nonneg_nonzero hc hi (fun x => (hp x).le) (hp 0).ne'

private theorem obData (hn : 3 ≤ n) (z : Space n) (s : ℝ) (hs : 0 < s) :
    MemLp (bubble z s) (ENNReal.ofReal (criticalPower n + 1)) volume ∧
    Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1)) volume ∧
    Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1) * (1 + obR z s x)) volume := by
  obtain ⟨hi, hp⟩ := obMass0 hn
  have hu : Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1)) volume := by
    by_contra h
    exact hp.ne' ((obMassMove hn hs z).symm.trans (integral_undef h))
  refine ⟨?_, hu, ?_⟩
  · have h : 0 < criticalPower n + 1 := by linarith [obPp hn]
    apply obMem h (obUc hn hs z).aestronglyMeasurable
    refine hu.congr ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (obUp hn hs z x)]
  · by_contra h
    have hm := integral_undef h
    rw [show (fun x => (bubble z s x) ^ (criticalPower n + 1) * (1 + obR z s x)) = _ from
      funext (fun x => obTransform hn hs z x 1)] at hm
    have he := obMassTransfer hs z (fun x => (bubble 0 1 x) ^ (criticalPower n + 1) *
      (1 + obR 0 1 x))
    rw [he] at hm
    apply hp.not_ge
    rw [← hm]
    refine integral_mono hi (obWeighted0 hn) fun x => ?_
    exact le_mul_of_one_le_right (Real.rpow_nonneg (obUp hn one_pos 0 x).le _)
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem obFromLaw (hn : 3 ≤ n) (he : EnergyEstimates n) (hl : ObLaws n) :
    ProfileEstimates n := by
  obtain ⟨S, hS, hsobo⟩ := he
  have hi (z : Space n) (s : ℝ) (hs : 0 < s) :
      Integrable (fun x => (bubble z s x) ^ (criticalPower n + 1)) volume := by
    have hp : 0 < criticalPower n + 1 := by linarith [obPp hn]
    have hi' := (obUEq hn hl hs z).1.1.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at hi'
    refine hi'.congr ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (obUp hn hs z x)]
  have hm : 0 < obMass n := by
    have hc : Continuous (fun x : Space n => (bubble 0 1 x) ^ (criticalPower n + 1)) :=
      (obUc hn one_pos 0).rpow_const (fun x => Or.inl (obUp hn one_pos 0 x).ne')
    exact integral_pos_of_integrable_nonneg_nonzero hc (hi 0 1 one_pos)
      (fun x => Real.rpow_nonneg (obUp hn one_pos 0 x).le _)
      (Real.rpow_pos_of_pos (obUp hn one_pos 0 0) _).ne'
  refine obProfile hn hl hm (c := S * Real.sqrt (obMass n)) ?_
  intro z s hs
  refine ⟨hi z s hs, obMassMove hn hs z, ?_⟩
  obtain ⟨hw, heq⟩ := obUEq hn hl hs z
  have hg : gradientNorm (bubbleGradient z s) ^ 2 = obMass n := by
    rw [obDirSelf, heq _ _ hw, ← obMassMove hn hs z]
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.rpow_add_one (obUp hn hs z x).ne']
  rw [← hg, Real.sqrt_sq (show 0 ≤ gradientNorm _ from Real.sqrt_nonneg _)]
  exact (hsobo _ _ hw).2.1

private theorem obAllProfile (hn : 3 ≤ n) (he : EnergyEstimates n) : ProfileEstimates n :=
  obFromLaw hn he (obLawsOfEnergy hn he (obData hn))
private theorem obDirScale (g h : Space n → Space n) (a : ℝ) :
    dirichlet g (fun x i => a * h x i) = a * dirichlet g h := by
  unfold dirichlet
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem obBessel {ι : Type} (I : Finset ι)
    (V : ι → Space n → Space n) (μ a : ι → ℝ)
    (hv : ∀ j i, MemLp (fun x => V j x i) 2 volume)
    (hμ : ∀ j, dirichlet (V j) (V j) = μ j)
    (ho : ∀ j k, j ≠ k → dirichlet (V j) (V k) = 0)
    (g : Space n → Space n) (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (ha : ∀ j ∈ I, dirichlet g (V j) = μ j * a j) :
    ∑ j ∈ I, μ j * a j ^ 2 ≤ gradientNorm g ^ 2 := by
  classical
  induction I using Finset.induction_on generalizing g with
  | empty => simpa using sq_nonneg (gradientNorm g)
  | @insert j I hj ih =>
    let k := fun x i => a j * V j x i
    have hk (i) : MemLp (fun x => k x i) 2 volume := (hv j i).const_mul _
    have hr (i) : MemLp (fun x => (g - k) x i) 2 volume := (hg i).sub (hk i)
    have hk' (h : Space n → Space n) : dirichlet h k = a j * dirichlet h (V j) :=
      obDirScale h (V j) _
    have he (i) (hi : i ∈ I) : dirichlet (g - k) (V i) = μ i * a i := by
      have hne : i ≠ j := by rintro rfl; contradiction
      rw [obDirSwap, obDirSub (hv i) hg hk, hk', ho i j hne, mul_zero, sub_zero, obDirSwap]
      exact ha i (Finset.mem_insert_of_mem hi)
    have hi := ih (g - k) hr he
    have hd : gradientNorm (g - k) ^ 2 = gradientNorm g ^ 2 - μ j * a j ^ 2 := by
      rw [obDirSelf, obDirSelf, obDirSub hr hg hk, obDirSwap (g - k) g, obDirSub hg hg hk,
        obDirSwap (g - k) k, obDirSub hk hg hk, obDirSwap k g, hk', hk', obDirSwap k (V j),
        hk', hμ, ha j (Finset.mem_insert_self _ _)]
      ring
    rw [Finset.sum_insert hj]
    linarith

private def ObModes (n : ℕ) : Prop :=
  ∃ (d : ℕ → ℕ) (c : ∀ j, Fin (d j) → ℝ),
    (∀ j i, 0 < c j i) ∧
    ∀ (z : Space n) (s : ℝ), 0 < s →
      ∃ V : ∀ j, Fin (d j) → Space n → ℝ,
        (∀ j i, HasWeakGradient (V j i) (partialDeriv (V j i)) ∧
          (∀ x, |V j i x| ≤ c j i * bubble z s x)) ∧
        (∀ i, ∃ b t, V 1 i = tangentMode z s b t) ∧
        (∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
          ∀ j i, dirichlet h (partialDeriv (V j i)) =
            obMu n j * potential z s w (V j i)) ∧
        (∀ j i, potential z s (V j i) (V j i) = 1) ∧
        (∀ a b : (Σ j, Fin (d j)), a ≠ b →
          potential z s (V a.1 a.2) (V b.1 b.2) = 0) ∧
        (∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
          ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
            potential z s w w ≤ (∑ j ∈ Finset.range N, ∑ i, potential z s w (V j i) ^ 2) + δ)

private theorem obMakeFrame (hf : ObModes n) : ObFrame n := by
  obtain ⟨d, c, hc, hf⟩ := hf
  refine ⟨d, fun j i => max (c j i) (Real.sqrt (obMu n j)),
    fun j i => lt_max_of_lt_left (hc j i), ?_⟩
  intro z s hs
  obtain ⟨V, hv, ht, heq, hdiag, hoff, happ⟩ := hf z s hs
  have hμ (j i) : dirichlet (partialDeriv (V j i)) (partialDeriv (V j i)) = obMu n j := by
    rw [heq _ _ (hv j i).1, hdiag, mul_one]
  refine ⟨V, ?_, ht, heq, ?_⟩
  · intro j i
    refine ⟨(hv j i).1, fun x => ?_, ?_⟩
    · have h0 : 0 ≤ bubble z s x := by
        have h := (abs_nonneg _).trans ((hv j i).2 x)
        exact nonneg_of_mul_nonneg_right h (hc j i)
      exact ((hv j i).2 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
    · apply le_max_of_le_right
      have hm := hμ j i
      rw [← obDirSelf] at hm
      rw [← hm, Real.sqrt_sq (show 0 ≤ gradientNorm _ from Real.sqrt_nonneg _)]
  · intro w h hw
    refine ⟨?_, happ w h hw⟩
    intro N
    let T := fun a : (Σ j, Fin (d j)) => V a.1 a.2
    let I := (Finset.range N).sigma (fun j => (Finset.univ : Finset (Fin (d j))))
    have hi := obBessel I (fun a => partialDeriv (T a)) (fun a => obMu n a.1)
      (fun a => potential z s w (T a)) (fun a => (hv a.1 a.2).1.2.1)
      (fun a => hμ a.1 a.2)
      (fun a b hab => by
        dsimp only [T]
        rw [heq _ _ (hv a.1 a.2).1, hoff a b hab, mul_zero])
      h hw.2.1 (fun a _ => heq w h hw _ _)
    simpa only [I, T, Finset.sum_sigma] using hi

private theorem obPowerOp (hn : 3 ≤ n) (M r : ℝ) (j : ℕ) :
    obL n M (fun u => u ^ j) (fun u => (j : ℝ) * u ^ (j - 1))
        (fun u => (j : ℝ) * ((j - 1 : ℕ) : ℝ) * u ^ (j - 2)) r =
      (n : ℝ) * ((n : ℝ) - 2) * obMu n j * r ^ j -
        4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * M ^ 2 * r ^ (j - 2) := by
  have h := obN hn
  have hn0 : 0 < (n : ℝ) := by linarith
  unfold obL obMu
  match j with
  | 0 => simp
  | 1 => norm_num; field_simp
  | k + 2 =>
    rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel]
    push_cast
    rw [pow_succ r (k + 1), pow_succ r k]
    field_simp
    ring

private theorem obPolynomial (hn : 3 ≤ n) (he : EnergyEstimates n) (hs : 0 < s)
    (z b : Space n) (t : ℝ) (j : ℕ) :
    let X := obX z s b t
    let T := fun x => bubble z s x * X x ^ j
    HasWeakGradient T (partialDeriv T) ∧
      ∀ (v : Space n → ℝ) (k : Space n → Space n), HasWeakGradient v k →
      dirichlet (partialDeriv T) k =
        ∫ x, bubble z s x * obD z s x ^ 2 *
          ((n : ℝ) * ((n : ℝ) - 2) * obMu n j * X x ^ j -
            4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * modeSize b t ^ 2 * X x ^ (j - 2)) * v x := by
  have hf (r : ℝ) : HasDerivAt (fun u : ℝ => u ^ j) ((j : ℝ) * r ^ (j - 1)) r := by
    have h := (hasDerivAt_id' r).pow j
    simp only [mul_one] at h
    exact h
  have hg (r : ℝ) : HasDerivAt (fun u : ℝ => (j : ℝ) * u ^ (j - 1))
      ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * r ^ (j - 2)) r := by
    have h := ((hasDerivAt_id' r).pow (j - 1)).const_mul (j : ℝ)
    simp only [mul_one, ← mul_assoc, Nat.sub_sub] at h
    exact h
  have hl := obAnyLaw hn he (obData hn) z s hs b t (fun u => u ^ j)
    (fun u => (j : ℝ) * u ^ (j - 1))
    (fun u => (j : ℝ) * ((j - 1 : ℕ) : ℝ) * u ^ (j - 2)) hf hg (by fun_prop)
  refine ⟨hl.1, fun v k hv => ?_⟩
  change dirichlet (partialDeriv (obLift z s b t (fun u => u ^ j))) k = _
  rw [hl.2 v k hv]
  apply integral_congr_ae
  filter_upwards with x
  rw [obPowerOp hn]

/- Symmetry turns a triangular system of weak identities in any orthonormal
   polynomial basis into exact eigen-identities. -/
private theorem obTriangular (z : Space n) (s : ℝ) (d : ℕ → ℕ)
    (V : ∀ j, Fin (d j) → Space n → ℝ)
    (hv : ∀ j i, HasWeakGradient (V j i) (partialDeriv (V j i)))
    (hd : ∀ j i, potential z s (V j i) (V j i) = 1)
    (ho : ∀ a b : (Σ j, Fin (d j)), a ≠ b →
      potential z s (V a.1 a.2) (V b.1 b.2) = 0)
    (ht : ∀ j i, ∃ c : ∀ k, Fin (d k) → ℝ,
      ∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
        dirichlet h (partialDeriv (V j i)) = obMu n j * potential z s w (V j i) +
          ∑ k ∈ Finset.range j, ∑ l, c k l * potential z s w (V k l)) :
    ∀ j i, ∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
      dirichlet h (partialDeriv (V j i)) = obMu n j * potential z s w (V j i) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro i w h hw
    obtain ⟨c, hc⟩ := ht j i
    rw [hc _ _ hw, add_eq_left]
    refine Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (fun l _ => ?_))
    have hkj := Finset.mem_range.mp hk
    have hne : (⟨k,l⟩ : Σ a, Fin (d a)) ≠ ⟨j,i⟩ :=
      fun e => hkj.ne (congrArg Sigma.fst e)
    have hk0 := ih k hkj l _ _ (hv j i)
    rw [obDirSwap, ho ⟨j,i⟩ ⟨k,l⟩ (Ne.symm hne), mul_zero] at hk0
    have hrow := hc _ _ (hv k l)
    rw [hk0, ho ⟨k,l⟩ ⟨j,i⟩ hne, mul_zero, zero_add] at hrow
    have he : (∑ a ∈ Finset.range j, ∑ b, c a b * potential z s (V k l) (V a b)) = c k l := by
      rw [Finset.sum_eq_single_of_mem k hk]
      · rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
        · rw [hd k l, mul_one]
        · intro b _ hb
          have hne' : (⟨k,l⟩ : Σ a, Fin (d a)) ≠ ⟨k,b⟩ := by
            intro e
            cases e
            exact hb rfl
          rw [ho ⟨k,l⟩ ⟨k,b⟩ hne', mul_zero]
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne' : (⟨k,l⟩ : Σ a, Fin (d a)) ≠ ⟨a,b⟩ :=
          fun e => ha (congrArg Sigma.fst e).symm
        rw [ho ⟨k,l⟩ ⟨a,b⟩ hne', mul_zero]
    rw [← hrow.trans he, zero_mul]


private def ObPolyBasis (n : ℕ) : Prop :=
  ∃ (d : ℕ → ℕ) (c : ∀ j, Fin (d j) → ℝ),
    (∀ j i, 0 < c j i) ∧
    ∀ (z : Space n) (s : ℝ), 0 < s →
      ∃ V : ∀ j, Fin (d j) → Space n → ℝ,
        (∀ j i, HasWeakGradient (V j i) (partialDeriv (V j i)) ∧
          (∀ x, |V j i x| ≤ c j i * bubble z s x)) ∧
        (∀ i, ∃ b t, V 1 i = tangentMode z s b t) ∧
        (∀ j i, ∃ c : ∀ k, Fin (d k) → ℝ,
          ∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
            dirichlet h (partialDeriv (V j i)) = obMu n j * potential z s w (V j i) +
              ∑ k ∈ Finset.range j, ∑ l, c k l * potential z s w (V k l)) ∧
        (∀ j i, potential z s (V j i) (V j i) = 1) ∧
        (∀ a b : (Σ j, Fin (d j)), a ≠ b →
          potential z s (V a.1 a.2) (V b.1 b.2) = 0) ∧
        (∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
          ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
            potential z s w w ≤ (∑ j ∈ Finset.range N, ∑ i, potential z s w (V j i) ^ 2) + δ)

private theorem obModesOfBasis (hb : ObPolyBasis n) : ObModes n := by
  obtain ⟨d,c,hc,hb⟩ := hb
  refine ⟨d, c, hc, ?_⟩
  intro z s hs
  obtain ⟨V,hv,ht,htr,hd,ho,hp⟩ := hb z s hs
  refine ⟨V, hv, ht, ?_, hd, ho, hp⟩
  intro w h hw j i
  exact obTriangular z s d V (fun a b => (hv a b).1) hd ho htr j i w h hw

private def ObInt (z : Space n) (s : ℝ) (u v : Space n → ℝ) : Prop :=
  Integrable (fun x => Real.rpow (bubble z s x) (criticalPower n - 1) * u x * v x) volume

private theorem obSwapP (z : Space n) (s : ℝ) (u v : Space n → ℝ) :
    potential z s u v = potential z s v u := by
  unfold potential
  apply integral_congr_ae
  filter_upwards with x
  ring

private theorem obSymInt {u v : Space n → ℝ} (h : ObInt z s u v) : ObInt z s v u := by
  unfold ObInt at *
  refine h.congr ?_
  filter_upwards with x
  ring

private theorem obLin {ι : Type} (I : Finset ι) (V : ι → Space n → ℝ)
    (c : ι → ℝ) {w : Space n → ℝ} (hi : ∀ i, ObInt z s w (V i)) :
    let W := fun x => ∑ i ∈ I, c i * V i x
    ObInt z s w W ∧ potential z s w W = ∑ i ∈ I, c i * potential z s w (V i) := by
  unfold ObInt at hi
  let A := fun x => Real.rpow (bubble z s x) (criticalPower n - 1)
  have hd : (fun x => A x * w x * (∑ i ∈ I, c i * V i x)) =
      fun x => ∑ i ∈ I, c i * (A x * w x * V i x) := by
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hm (i) (_ : i ∈ I) :
      Integrable (fun x => c i * (A x * w x * V i x)) volume :=
    (hi i).const_mul (c i)
  dsimp only [ObInt, potential]
  unfold A at hd hm
  rw [hd]
  refine ⟨integrable_finsetSum _ hm, ?_⟩
  rw [integral_finsetSum _ hm]
  simp only [integral_const_mul]

private theorem obResidual {w v : Space n → ℝ} (hw : ObInt z s w w)
    (hv : ObInt z s v v) (hi : ObInt z s w v) :
    potential z s (w - v) (w - v) =
      potential z s w w - 2 * potential z s w v + potential z s v v := by
  let A := fun x => Real.rpow (bubble z s x) (criticalPower n - 1)
  unfold ObInt at hw hv hi
  have hs' : Integrable (fun x => A x * w x * w x - 2 * (A x * w x * v x)) volume :=
    hw.sub (hi.const_mul 2)
  unfold potential
  unfold A at hs'
  rw [← integral_const_mul, ← integral_sub hw (hi.const_mul 2), ← integral_add hs' hv]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply]
  ring

private theorem obApprox {ι : Type} (I : Finset ι) (V : ι → Space n → ℝ) (c : ι → ℝ)
    {w : Space n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ i, ObInt z s w (V i)) (hv : ∀ i j, ObInt z s (V i) (V j))
    (hd : ∀ i, potential z s (V i) (V i) = 1)
    (ho : ∀ i j, i ≠ j → potential z s (V i) (V j) = 0)
    (ha : let W := fun x => ∑ i ∈ I, c i * V i x
          potential z s (w - W) (w - W) ≤ δ) :
    potential z s w w ≤ (∑ i ∈ I, potential z s w (V i) ^ 2) + δ := by
  classical
  by_cases hw' : ObInt z s w w
  · let W := fun x => ∑ i ∈ I, c i * V i x
    have hwi (i) : ObInt z s W (V i) := obSymInt (obLin I V c (hv i)).1
    have hww : ObInt z s W W := (obLin I V c hwi).1
    have hdiag (i) (hi : i ∈ I) : potential z s W (V i) = c i := by
      rw [obSwapP, (obLin I V c (hv i)).2, Finset.sum_eq_single_of_mem i hi]
      · rw [hd, mul_one]
      · intro j _ hji
        rw [ho i j (Ne.symm hji), mul_zero]
    have hu : 2 * potential z s w W - potential z s W W ≤
        ∑ i ∈ I, potential z s w (V i) ^ 2 := by
      rw [(obLin I V c hw).2, (obLin I V c hwi).2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [hdiag i hi]
      linear_combination sq_nonneg (potential z s w (V i) - c i)
    change potential z s (w - W) (w - W) ≤ δ at ha
    rw [obResidual hw' hww (obLin I V c hw).1] at ha
    linarith
  · unfold ObInt at hw'
    rw [potential, integral_undef hw']
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hδ.le

private theorem obModeInt (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)
    {w v : Space n → ℝ} {g k : Space n → Space n}
    (hw : HasWeakGradient w g) (hv : HasWeakGradient v k) {c : ℝ}
    (hle : ∀ x, |v x| ≤ c * bubble z s x) : ObInt z s w v := by
  have hi := obSource hn hs z 0 0 (F := fun _ => 1) (G := fun _ => 0) (H := fun _ => 0)
    continuous_const continuous_const continuous_const (obData hn z s hs).2.1
  obtain ⟨C,hC,hj⟩ := obHolder hn hi
  have h := (hj w hw.1).1
  have hc : Continuous (fun x => Real.rpow (bubble z s x) (criticalPower n - 1)) :=
    (obUc hn hs z).rpow_const (fun x => Or.inl (obUp hn hs z x).ne')
  unfold ObInt
  refine (h.norm.const_mul c).mono' ((hc.aestronglyMeasurable.mul hw.1.aestronglyMeasurable).mul
    hv.1.aestronglyMeasurable) ?_
  filter_upwards with x
  let D := (n : ℝ) * ((n : ℝ) - 2)
  have hp : 0 < D := mul_pos (by exact_mod_cast (show 0 < n by omega)) (obN hn)
  have hu := obUp hn hs z x
  have hL : obL n (modeSize (0 : Space n) 0) (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (obX z s 0 0 x) = D := by unfold obL D; ring
  have he : Real.rpow (bubble z s x) (criticalPower n - 1) = D * obD z s x ^ 2 :=
    obWeight hn hs z x
  rw [he, hL]
  simp only [Real.norm_eq_abs, abs_mul _ (v x), abs_mul _ (w x)]
  rw [abs_of_nonneg (show 0 ≤ D * obD z s x ^ 2 by positivity),
    abs_of_nonneg (show 0 ≤ bubble z s x * obD z s x ^ 2 * D by positivity)]
  exact (mul_le_mul_of_nonneg_left (hle x)
    (show 0 ≤ D * obD z s x ^ 2 * |w x| by positivity)).trans_eq (by ring)


private def ObDense (n : ℕ) : Prop :=
  ∃ (d : ℕ → ℕ) (c : ∀ j, Fin (d j) → ℝ),
    (∀ j i, 0 < c j i) ∧
    ∀ (z : Space n) (s : ℝ), 0 < s →
      ∃ V : ∀ j, Fin (d j) → Space n → ℝ,
        (∀ j i, HasWeakGradient (V j i) (partialDeriv (V j i)) ∧
          (∀ x, |V j i x| ≤ c j i * bubble z s x)) ∧
        (∀ i, ∃ b t, V 1 i = tangentMode z s b t) ∧
        (∀ j i, ∃ c : ∀ k, Fin (d k) → ℝ,
          ∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
            dirichlet h (partialDeriv (V j i)) = obMu n j * potential z s w (V j i) +
              ∑ k ∈ Finset.range j, ∑ l, c k l * potential z s w (V k l)) ∧
        (∀ j i, potential z s (V j i) (V j i) = 1) ∧
        (∀ a b : (Σ j, Fin (d j)), a ≠ b →
          potential z s (V a.1 a.2) (V b.1 b.2) = 0) ∧
        (∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
          ∀ δ : ℝ, 0 < δ → ∃ (N : ℕ) (a : ∀ j, Fin (d j) → ℝ),
            let W := fun x => ∑ j ∈ Finset.range N, ∑ i, a j i * V j i x
            potential z s (w - W) (w - W) ≤ δ)

private theorem obDenseBasis (hn : 3 ≤ n) (hb : ObDense n) : ObPolyBasis n := by
  obtain ⟨d,c,hc,hb⟩ := hb
  refine ⟨d, c, hc, ?_⟩
  intro z s hs
  obtain ⟨V,hv,ht,htr,hd,ho,hp⟩ := hb z s hs
  refine ⟨V, hv, ht, htr, hd, ho, ?_⟩
  intro w h hw δ hδ
  obtain ⟨N,a,ha⟩ := hp w h hw δ hδ
  refine ⟨N, ?_⟩
  let I := (Finset.range N).sigma (fun j => (Finset.univ : Finset (Fin (d j))))
  let T := fun i : (Σ j, Fin (d j)) => V i.1 i.2
  let b := fun i : (Σ j, Fin (d j)) => a i.1 i.2
  have hi (i : Σ j, Fin (d j)) : ObInt z s w (T i) :=
    obModeInt hn hs z hw (hv i.1 i.2).1 (hv i.1 i.2).2
  have hj (i j : Σ k, Fin (d k)) : ObInt z s (T i) (T j) :=
    obModeInt hn hs z (hv i.1 i.2).1 (hv j.1 j.2).1 (hv j.1 j.2).2
  have he := obApprox I T b hδ hi hj (fun i => hd i.1 i.2) ho
  simp only [I, T, b, Finset.sum_sigma] at he
  exact he ha
private theorem obPointError {U a b e p : ℝ} (hU : 0 < U) (hp : 1 < p)
    (he : 0 < e) (hb : |b| ≤ e * U) :
    U ^ (p - 1) * (a + b) ^ 2 ≤
      4 * e ^ 2 * U ^ (p + 1) + 4 / e ^ (p - 1) * |a| ^ (p + 1) := by
  have hsq : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by linear_combination sq_nonneg (a - b)
  have hpp := Real.rpow_pos_of_pos hU (p - 1)
  have hep := Real.rpow_pos_of_pos he (p - 1)
  have h1 (x : ℝ) (hx : |x| ≤ e * U) :
      U ^ (p - 1) * x ^ 2 ≤ e ^ 2 * U ^ (p + 1) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at h
    rw [show p + 1 = (p - 1) + 2 by ring, Real.rpow_add hU, Real.rpow_two]
    exact (mul_le_mul_of_nonneg_left h hpp.le).trans_eq (by ring)
  have hx := mul_le_mul_of_nonneg_left hsq hpp.le
  have hy := h1 b hb
  rcases le_or_gt |a| (e * U) with ha | ha
  · have hn : 0 ≤ 4 / e ^ (p - 1) * |a| ^ (p + 1) := by positivity
    linear_combination hx + 2 * h1 a ha + 2 * hy + hn
  · have h2 : U ^ (p - 1) * a ^ 2 ≤ |a| ^ (p + 1) / e ^ (p - 1) := by
      rw [le_div_iff₀ hep, show p + 1 = (p - 1) + 2 by ring,
        Real.rpow_add ((mul_pos he hU).trans ha), Real.rpow_two, sq_abs]
      have h := Real.rpow_le_rpow (mul_pos he hU).le ha.le (sub_nonneg.mpr hp.le)
      rw [Real.mul_rpow he.le hU.le] at h
      calc
        _ = e ^ (p - 1) * U ^ (p - 1) * a ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg a)
    have hm : 0 ≤ e ^ 2 * U ^ (p + 1) := by positivity
    have hn : 0 ≤ |a| ^ (p + 1) / e ^ (p - 1) := by positivity
    linear_combination hx + 2 * h2 + 2 * hy + 2 * hm + 2 * hn

private theorem obLpPower {p : ℝ} (hp : 0 < p)
    {w : Space n → ℝ} (hw : MemLp w (ENNReal.ofReal p) volume)
    {e : ℝ} (_he : 0 < e) (hl : lpSize p w < e) :
    Integrable (fun x => |w x| ^ p) volume ∧ (∫ x, |w x| ^ p) ≤ e ^ p := by
  have hi := hw.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hi
  rw [obLpEq hp hw] at hl
  simp only [Real.norm_eq_abs] at hi hl
  refine ⟨hi, ?_⟩
  have hn : 0 ≤ ∫ x, |w x| ^ p :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have ht := Real.rpow_le_rpow (Real.rpow_nonneg hn _) hl.le hp.le
  rwa [← Real.rpow_mul hn, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one] at ht

private theorem obPass (hn : 3 ≤ n) (he : EnergyEstimates n) {z : Space n} (hs : 0 < s)
    (d : ℕ → ℕ) (V : ∀ j, Fin (d j) → Space n → ℝ)
    (ht : ∀ φ : Space n → ℝ, IsTest φ → ∀ e : ℝ, 0 < e →
      ∃ (N : ℕ) (a : ∀ j, Fin (d j) → ℝ), ∀ x,
        |φ x - ∑ j ∈ Finset.range N, ∑ i, a j i * V j i x| ≤ e * bubble z s x)
    (w : Space n → ℝ) (h : Space n → Space n) (hw : HasWeakGradient w h)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (a : ∀ j, Fin (d j) → ℝ),
      let W := fun x => ∑ j ∈ Finset.range N, ∑ i, a j i * V j i x
      potential z s (w - W) (w - W) ≤ δ := by
  let p := criticalPower n
  have hp : 1 < p := obPp hn
  have hm := (obMass0 hn).2
  let e := Real.sqrt (δ / (4 * (obMass n + 1)))
  have he0 : 0 < e := by unfold e; positivity
  obtain ⟨S, hS, ha⟩ := he
  obtain ⟨φ, hφ, hl, _⟩ := (ha w h hw).1 e he0
  obtain ⟨N,a,hb⟩ := ht φ hφ e he0
  let W := fun x => ∑ j ∈ Finset.range N, ∑ i, a j i * V j i x
  refine ⟨N, a, ?_⟩
  have hφ' : MemLp φ (ENNReal.ofReal (p + 1)) volume :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have hp' : 0 < p + 1 := by linarith
  obtain ⟨hi, hi'⟩ := obLpPower hp' (hw.1.sub hφ') he0 hl
  have hu := (obData hn z s hs).2.1
  let C := 4 / e ^ (p - 1)
  have hc : 0 < C := by unfold C; positivity
  have hbound : potential z s (w - W) (w - W) ≤
      ∫ x, 4 * e ^ 2 * (bubble z s x) ^ (p + 1) + C * |(w - φ) x| ^ (p + 1) := by
    unfold potential
    refine integral_mono_of_nonneg ?_ ((hu.const_mul (4 * e ^ 2)).add (hi.const_mul C)) ?_
    · filter_upwards with x
      rw [mul_assoc]
      exact mul_nonneg (Real.rpow_nonneg (obUp hn hs z x).le _) (mul_self_nonneg _)
    · filter_upwards with x
      change (bubble z s x) ^ (p - 1) * (w x - W x) * (w x - W x) ≤ _
      rw [mul_assoc, ← sq, show w x - W x = (w x - φ x) + (φ x - W x) by ring]
      exact obPointError (a := w x - φ x) (obUp hn hs z x) hp he0 (hb x)
  have hsum : Integrable (fun x => 4 * e ^ 2 * (bubble z s x) ^ (p + 1)) volume :=
    hu.const_mul _
  rw [integral_add hsum (hi.const_mul C), integral_const_mul, integral_const_mul,
    obMassMove hn hs z] at hbound
  apply hbound.trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi' hc.le)).trans
  have heq : C * e ^ (p + 1) = 4 * e ^ 2 := by
    unfold C
    rw [show p + 1 = p - 1 + 2 by ring, Real.rpow_add he0, Real.rpow_two]
    have hpos := Real.rpow_pos_of_pos he0 (p - 1)
    field_simp
  rw [heq]
  have hs' : e ^ 2 = δ / (4 * (obMass n + 1)) := Real.sq_sqrt (by positivity)
  rw [hs']
  field_simp
  linarith


private def ObUniform (n : ℕ) : Prop :=
  ∃ (d : ℕ → ℕ) (c : ∀ j, Fin (d j) → ℝ),
    (∀ j i, 0 < c j i) ∧
    ∀ (z : Space n) (s : ℝ), 0 < s →
      ∃ V : ∀ j, Fin (d j) → Space n → ℝ,
        (∀ j i, HasWeakGradient (V j i) (partialDeriv (V j i)) ∧
          (∀ x, |V j i x| ≤ c j i * bubble z s x)) ∧
        (∀ i, ∃ b t, V 1 i = tangentMode z s b t) ∧
        (∀ j i, ∃ c : ∀ k, Fin (d k) → ℝ,
          ∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
            dirichlet h (partialDeriv (V j i)) = obMu n j * potential z s w (V j i) +
              ∑ k ∈ Finset.range j, ∑ l, c k l * potential z s w (V k l)) ∧
        (∀ j i, potential z s (V j i) (V j i) = 1) ∧
        (∀ a b : (Σ j, Fin (d j)), a ≠ b →
          potential z s (V a.1 a.2) (V b.1 b.2) = 0) ∧
        (∀ φ : Space n → ℝ, IsTest φ → ∀ e : ℝ, 0 < e →
          ∃ (N : ℕ) (a : ∀ j, Fin (d j) → ℝ), ∀ x,
            |φ x - ∑ j ∈ Finset.range N, ∑ i, a j i * V j i x| ≤ e * bubble z s x)

private theorem obUniformDense (hn : 3 ≤ n) (he : EnergyEstimates n) (hb : ObUniform n) :
    ObDense n := by
  obtain ⟨d,c,hc,hb⟩ := hb
  refine ⟨d, c, hc, ?_⟩
  intro z s hs
  obtain ⟨V,hv,ht,htr,hd,ho,hp⟩ := hb z s hs
  exact ⟨V, hv, ht, htr, hd, ho, obPass hn he hs d V hp⟩

private def ObAlgebra (n : ℕ) : Prop :=
  ∃ (d : ℕ → ℕ) (c : ∀ j, Fin (d j) → ℝ),
    (∀ j i, 0 < c j i) ∧
    ∀ (z : Space n) (s : ℝ), 0 < s →
      ∃ V : ∀ j, Fin (d j) → Space n → ℝ,
        (∀ j i, HasWeakGradient (V j i) (partialDeriv (V j i)) ∧
          (∀ x, |V j i x| ≤ c j i * bubble z s x)) ∧
        (∀ i, ∃ b t, V 1 i = tangentMode z s b t) ∧
        (∀ j i, ∃ c : ∀ k, Fin (d k) → ℝ,
          ∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
            dirichlet h (partialDeriv (V j i)) = obMu n j * potential z s w (V j i) +
              ∑ k ∈ Finset.range j, ∑ l, c k l * potential z s w (V k l)) ∧
        (∀ j i, potential z s (V j i) (V j i) = 1) ∧
        (∀ a b : (Σ j, Fin (d j)), a ≠ b →
          potential z s (V a.1 a.2) (V b.1 b.2) = 0) ∧
        (∃ A : Subalgebra ℝ C(OnePoint (Space n), ℝ), A.SeparatesPoints ∧
          ∀ f ∈ A, ∃ (N : ℕ) (a : ∀ j, Fin (d j) → ℝ), ∀ x : Space n,
            bubble z s x * f (x : OnePoint (Space n)) = ∑ j ∈ Finset.range N, ∑ i, a j i * V j i x)

private theorem obAlgebraUniform (hn : 3 ≤ n) (hb : ObAlgebra n) : ObUniform n := by
  obtain ⟨d,c,hc,hb⟩ := hb
  refine ⟨d, c, hc, ?_⟩
  intro z s hs
  obtain ⟨V,hv,ht,htr,hd,ho,A,hsep,hspan⟩ := hb z s hs
  refine ⟨V, hv, ht, htr, hd, ho, ?_⟩
  intro φ hφ e he
  have hf : Continuous (fun x => φ x / bubble z s x) :=
    hφ.1.continuous.div (obUc hn hs z) fun x => (obUp hn hs z x).ne'
  let f : OnePoint (Space n) → ℝ :=
    OnePoint.rec (C := fun _ => ℝ) 0 (fun x => φ x / bubble z s x)
  have hcompact : IsCompact (tsupport φ) := hφ.2
  have hcont : Continuous f := by
    refine (OnePoint.continuous_iff f).mpr ⟨?_, hf⟩
    change Filter.Tendsto (fun x => φ x / bubble z s x) (Filter.coclosedCompact (Space n))
      (nhds (0 : ℝ))
    have hc : (tsupport φ)ᶜ ∈ Filter.coclosedCompact (Space n) := by
      rw [Filter.coclosedCompact_eq_cocompact]
      exact hcompact.compl_mem_cocompact
    have ht : Filter.Tendsto (fun _ : Space n => (0 : ℝ))
        (Filter.coclosedCompact (Space n)) (nhds (0 : ℝ)) := tendsto_const_nhds
    refine ht.congr' ?_
    filter_upwards [hc] with x hx
    have hx0 : φ x = 0 := by
      by_contra h
      exact hx (subset_tsupport φ h)
    simp [hx0]
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A hsep f hcont e he
  obtain ⟨N, a, ha⟩ := hspan g.val g.property
  refine ⟨N, a, fun x => ?_⟩
  have hx := hg (x : OnePoint (Space n))
  change ‖g.val (x : OnePoint (Space n)) - φ x / bubble z s x‖ < e at hx
  rw [Real.norm_eq_abs, abs_sub_comm] at hx
  have hu := obUp hn hs z x
  rw [← ha]
  have heq : φ x - bubble z s x * g.val (x : OnePoint (Space n)) =
      (φ x / bubble z s x - g.val (x : OnePoint (Space n))) * bubble z s x := by
    rw [sub_mul, div_mul_cancel₀ _ hu.ne', mul_comm (bubble z s x)]
  rw [heq, abs_mul, abs_of_pos hu]
  exact mul_le_mul_of_nonneg_right hx.le hu.le



/- Work in the unscaled chart y = s • (x - z). Its linear spherical
   coordinates form a finite-dimensional subspace of all real functions.
   Polarization here uses pointwise limits inside a closed finite span. -/
private noncomputable def obCoord (n : ℕ) :
    (Space n × ℝ) →ₗ[ℝ] (Space n → ℝ) where
  toFun p := obX 0 1 p.1 p.2
  map_add' p q := by
    funext x
    simp only [obX, obQ, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' a p := by
    funext x
    simp only [obX, obQ, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    ring

private noncomputable def obBox (n j : ℕ) : Submodule ℝ (Space n → ℝ) :=
  (1 ⊔ (obCoord n).range) ^ j

private theorem obBoxFG (n j : ℕ) : (obBox n j).FG := by
  have h : (1 : Submodule ℝ (Space n → ℝ)).FG := by
    simpa using (Submodule.fg_range (obCoord n)).pow 0
  exact (h.sup (Submodule.fg_range _)).pow j

private theorem obBoxMono (n : ℕ) : Monotone (obBox n) := by
  intro a b hab
  exact pow_le_pow_right' le_sup_left hab

private theorem obBoxPow (hf : f ∈ (obCoord n).range) (j : ℕ) : f ^ j ∈ obBox n j :=
  Submodule.pow_mem_pow _ (show f ∈ 1 ⊔ (obCoord n).range from
    (le_sup_right : (obCoord n).range ≤ 1 ⊔ (obCoord n).range) hf) j

private noncomputable def obPowers (n : ℕ) : Submodule ℝ (Space n → ℝ) :=
  Submodule.span ℝ {u | ∃ f ∈ (obCoord n).range, ∃ j : ℕ, f ^ j = u}

private theorem obInPowers (hf : f ∈ (obCoord n).range) (j : ℕ) :
    f ^ j ∈ obPowers n := Submodule.subset_span ⟨f,hf,j,rfl⟩

private theorem obPolar (hf : f ∈ (obCoord n).range) (hg : g ∈ (obCoord n).range)
    (j : ℕ) : f ^ j * g ∈ obPowers n := by
  let M := obBox n (j+1) ⊓ obPowers n
  have : FiniteDimensional ℝ M := Module.Finite.of_fg
    ((obBoxFG n (j+1)).of_le inf_le_left)
  have hm (r : ℝ) : (f + r • g) ^ (j+1) ∈ M := by
    have h := (obCoord n).range.add_mem hf ((obCoord n).range.smul_mem r hg)
    exact ⟨obBoxPow h _, obInPowers h _⟩
  let F := fun r : ℝ => (f + r • g) ^ (j+1)
  have ht : Filter.Tendsto (fun r : ℝ => r⁻¹ • (F (0 + r) - F 0))
      (nhdsWithin 0 {0}ᶜ) (nhds (((j+1 : ℕ) : ℝ) • (f ^ j * g))) := by
    refine tendsto_pi_nhds.mpr fun x => ?_
    have hd := ((((hasDerivAt_id' (0 : ℝ)).mul_const (g x)).const_add (f x)).pow
      (j+1)).tendsto_slope_zero
    simpa [F, smul_eq_mul, mul_assoc] using hd
  have hmem := M.closed_of_finiteDimensional.mem_of_tendsto ht
    (Filter.Eventually.of_forall fun r => M.smul_mem r⁻¹ (M.sub_mem (hm _) (hm _)))
  have hne : ((j+1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact ((M.smul_mem_iff hne).mp hmem).2

private theorem obPowLinear (hf : f ∈ obPowers n) (hg : g ∈ (obCoord n).range) :
    f * g ∈ obPowers n := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v,hv,j,rfl⟩ := hu
    exact obPolar hv hg j
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact (obPowers n).add_mem hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact (obPowers n).smul_mem a hx

private theorem obPowMul (hf : f ∈ obPowers n) (hg : g ∈ obPowers n) :
    f * g ∈ obPowers n := by
  induction hg using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v,hv,j,rfl⟩ := hu
    induction j with
    | zero => simpa using hf
    | succ k ih => rw [pow_succ, ← mul_assoc]; exact obPowLinear ih hv
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact (obPowers n).add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact (obPowers n).smul_mem a hx

private theorem obPowConst (n : ℕ) (r : ℝ) :
    (fun _ : Space n => r) ∈ obPowers n := by
  have h : (1 : Space n → ℝ) ∈ obPowers n := by
    simpa using obInPowers (obCoord n).range.zero_mem 0
  simpa [show (1 : Space n → ℝ) = fun _ => 1 from rfl, Pi.smul_def, smul_eq_mul]
    using (obPowers n).smul_mem r h


private noncomputable def obAlg (z : Space n) (s : ℝ) :
    Subalgebra ℝ C(OnePoint (Space n), ℝ) where
  carrier := {F | ∃ f ∈ obPowers n, ∀ x : Space n,
    F (x : OnePoint (Space n)) = f (s • (x - z))}
  add_mem' := by
    rintro F G ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨f + g, (obPowers n).add_mem hf hg, fun x => congrArg₂ (· + ·) (ef x) (eg x)⟩
  mul_mem' := by
    rintro F G ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨f * g, obPowMul hf hg, fun x => congrArg₂ (· * ·) (ef x) (eg x)⟩
  zero_mem' := ⟨_, obPowConst n 0, fun _ => rfl⟩
  one_mem' := ⟨_, obPowConst n 1, fun _ => rfl⟩
  algebraMap_mem' r := ⟨_, obPowConst n r, fun _ => rfl⟩

private theorem obChartD (n : ℕ) : obD (0 : Space n) 1 ∈ obPowers n := by
  have h := obInPowers (show obX (0 : Space n) 1 0 1 ∈ (obCoord n).range from
    ⟨(0,1),rfl⟩) 1
  rw [pow_one] at h
  have heq : obD (0 : Space n) 1 =
      (2 : ℝ)⁻¹ • ((fun _ => (1 : ℝ)) - obX 0 1 0 1) := by
    funext x
    simp [obX, obQ, smul_eq_mul]
  rw [heq]
  exact (obPowers n).smul_mem _ ((obPowers n).sub_mem (obPowConst n 1) h)

private theorem obChartB (i : Fin n) :
    (fun y : Space n => obD 0 1 y * y i) ∈ obPowers n := by
  have h := obInPowers (show obX 0 1 (obE i) 0 ∈ (obCoord n).range from
    ⟨(obE i,0),rfl⟩) 1
  rw [pow_one] at h
  have heq : (fun y : Space n => obD 0 1 y * y i) =
      (2 : ℝ)⁻¹ • obX 0 1 (obE i) 0 := by
    funext x
    simp [obX, obQ, obE, obY, smul_eq_mul]
    ring
  rw [heq]
  exact (obPowers n).smul_mem _ h


private theorem obChartLimit (hs : 0 < s) (z : Space n) :
    Filter.Tendsto (fun x => obD 0 1 (s • (x - z))) (Filter.coclosedCompact (Space n))
      (nhds (0 : ℝ)) := by
  rw [Filter.coclosedCompact_eq_cocompact]
  have ht : Filter.Tendsto (fun x => 1 + obR 0 1 (s • (x - z)))
      (Filter.cocompact (Space n)) Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro r
    have h := (tendsto_norm_cocompact_atTop (E := Space n)).eventually
      (Filter.eventually_ge_atTop (r / s + ‖z‖))
    filter_upwards [h] with x hx
    have hy : r ≤ ‖s • (x - z)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_comm, ← div_le_iff₀ hs]
      linarith [norm_sub_norm_le x z]
    nlinarith [obRlarge (s • (x - z)), sq_nonneg (‖s • (x - z)‖ - 1)]
  exact tendsto_const_nhds.div_atTop ht

private theorem obChartLimitB (hs : 0 < s) (z : Space n) (i : Fin n) :
    Filter.Tendsto (fun x => obD 0 1 (s • (x - z)) * (s • (x - z)) i)
      (Filter.coclosedCompact (Space n)) (nhds (0 : ℝ)) := by
  have ht := (obChartLimit hs z).sqrt
  rw [Real.sqrt_zero] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun x => norm_nonneg _) ?_)
  intro x
  let y := s • (x - z)
  change ‖obD 0 1 y * y i‖ ≤ Real.sqrt (obD 0 1 y)
  have h : y i ^ 2 ≤ obR 0 1 y := by
    simpa [obR, obY] using (Finset.single_le_sum (f := fun j => obY 0 1 j y ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) (obDp one_pos 0 y).le, sq_abs, mul_pow]
  unfold obD
  have hp := obRp 0 y 1
  field_simp
  linarith

private theorem obChartMember (z : Space n) (s : ℝ)
    (hf : f ∈ obPowers n) (hc : Continuous f)
    (ht : Filter.Tendsto (fun x => f (s • (x - z))) (Filter.coclosedCompact (Space n))
      (nhds (0 : ℝ))) :
    ∃ F ∈ obAlg z s, F OnePoint.infty = 0 ∧ ∀ x : Space n,
      F (x : OnePoint (Space n)) = f (s • (x - z)) := by
  let F := OnePoint.rec (X := Space n) (C := fun _ => ℝ) 0 (fun x => f (s • (x - z)))
  have hF : Continuous F := (OnePoint.continuous_iff F).mpr
    ⟨ht, hc.comp (show Continuous (fun x => s • (x - z)) by fun_prop)⟩
  exact ⟨⟨F,hF⟩, ⟨_,hf,fun _ => rfl⟩, rfl, fun _ => rfl⟩

private theorem obSeparate (hs : 0 < s) (z : Space n) : (obAlg z s).SeparatesPoints := by
  obtain ⟨D,hD,hD0,hD'⟩ := obChartMember z s (obChartD n) (obDc 0 1) (obChartLimit hs z)
  intro x y hxy
  by_contra h
  have he (F : C(OnePoint (Space n), ℝ)) (hF : F ∈ obAlg z s) : F x = F y := by
    by_contra hne
    exact h ⟨F, ⟨F,hF,rfl⟩, hne⟩
  apply hxy
  clear h hxy
  revert he
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · exact fun _ => rfl
  · intro he
    have hh := he D hD
    rw [hD0, hD'] at hh
    exact ((obDp one_pos 0 _).ne hh).elim
  · intro he
    have hh := he D hD
    rw [hD0, hD'] at hh
    exact ((obDp one_pos 0 _).ne' hh).elim
  · rename_i x y
    intro he
    have hd := he D hD
    rw [hD',hD'] at hd
    suffices x = y by rw [this]
    funext i
    obtain ⟨B,hB,_,hB'⟩ := obChartMember z s (obChartB i)
      ((obDc 0 1).mul (continuous_apply i)) (obChartLimitB hs z i)
    have hb := he B hB
    rw [hB', hB', hd] at hb
    have hv := mul_left_cancel₀ (obDp one_pos 0 _).ne' hb
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hv
    linarith only [mul_left_cancel₀ hs.ne' hv]


/- Lift chart functions and keep the regularity needed for linearity
   of both pairings. -/
private noncomputable def obV (z : Space n) (s : ℝ) (f : Space n → ℝ) (x : Space n) : ℝ :=
  bubble z s x * f (s • (x - z))

private theorem obVadd (z : Space n) (s : ℝ) (f g : Space n → ℝ) :
    obV z s (f + g) = obV z s f + obV z s g := by
  funext x
  simp [obV, mul_add]

private theorem obVsmul (z : Space n) (s : ℝ) (a : ℝ) (f : Space n → ℝ) :
    obV z s (a • f) = a • obV z s f := by
  funext x
  simp [obV, smul_eq_mul, mul_left_comm]

private theorem obVzero (z : Space n) (s : ℝ) : obV z s 0 = 0 := by
  funext x
  simp [obV]

private theorem obPdAdd (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    partialDeriv (f + g) = partialDeriv f + partialDeriv g := by
  funext x i
  rw [partialDeriv, fderiv_add (hf x) (hg x)]
  rfl

private theorem obPdSmul (hf : Differentiable ℝ f) (a : ℝ) :
    partialDeriv (a • f) = fun x i => a * partialDeriv f x i := by
  funext x i
  rw [partialDeriv, fderiv_const_smul (hf x)]
  rfl

private theorem obWeakAdd (df : Differentiable ℝ f) (dg : Differentiable ℝ g)
    (hf : HasWeakGradient f (partialDeriv f)) (hg : HasWeakGradient g (partialDeriv g)) :
    HasWeakGradient (f + g) (partialDeriv (f + g)) := by
  rw [obPdAdd df dg]
  refine ⟨hf.1.add hg.1, fun i => (hf.2.1 i).add (hg.2.1 i), ?_⟩
  intro φ hφ i
  have h1 : Integrable (fun x => f x * partialDeriv φ x i) volume :=
    (df.continuous.mul (obTestPd hφ i).1).integrable_of_hasCompactSupport
      (obTestPd hφ i).2.mul_left
  have h2 : Integrable (fun x => g x * partialDeriv φ x i) volume :=
    (dg.continuous.mul (obTestPd hφ i).1).integrable_of_hasCompactSupport
      (obTestPd hφ i).2.mul_left
  have h3 : MemLp φ 2 volume :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have h4 : Integrable (fun x => partialDeriv f x i * φ x) volume :=
    (hf.2.1 i).integrable_mul h3
  have h5 : Integrable (fun x => partialDeriv g x i * φ x) volume :=
    (hg.2.1 i).integrable_mul h3
  simp only [Pi.add_apply, add_mul]
  rw [integral_add h1 h2, integral_add h4 h5, hf.2.2 _ hφ, hg.2.2 _ hφ]
  ring

private def ObNice (f : Space n → ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ x, |f x| ≤ C) ∧
  ∀ (z : Space n) (s : ℝ), 0 < s → Differentiable ℝ (obV z s f) ∧
    HasWeakGradient (obV z s f) (partialDeriv (obV z s f))

private theorem ObNice.add' (hf : ObNice f) (hg : ObNice g) : ObNice (f + g) := by
  constructor
  · obtain ⟨c,hc,hcf⟩ := hf.1
    obtain ⟨d,hd,hdg⟩ := hg.1
    exact ⟨_, add_pos hc hd, fun x => (abs_add_le _ _).trans (add_le_add (hcf x) (hdg x))⟩
  intro z s hs
  obtain ⟨df,hf'⟩ := hf.2 z s hs
  obtain ⟨dg,hg'⟩ := hg.2 z s hs
  rw [obVadd]
  exact ⟨df.add dg, obWeakAdd df dg hf' hg'⟩

private theorem ObNice.scale (hf : ObNice f) (a : ℝ) : ObNice (a • f) := by
  constructor
  · obtain ⟨c,hc,hcf⟩ := hf.1
    refine ⟨|a| * c + 1, by positivity, fun x => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hcf x) (abs_nonneg a)).trans (by linarith)
  intro z s hs
  obtain ⟨df,hf'⟩ := hf.2 z s hs
  rw [obVsmul, obPdSmul df]
  exact ⟨df.const_smul _, obScaleWeak hf' _⟩

private theorem obNiceZero (n : ℕ) : ObNice (0 : Space n → ℝ) := by
  refine ⟨⟨1,one_pos,by simp⟩, fun z s hs => ?_⟩
  rw [obVzero]
  have hd : partialDeriv (0 : Space n → ℝ) = 0 := by
    funext x i
    simp [partialDeriv]
  rw [hd]
  exact ⟨differentiable_const _, by simp, fun _ => by simp, by simp⟩

private theorem obVbound (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)
    {c : ℝ} (hf : ∀ x, |f x| ≤ c) (x : Space n) :
    |obV z s f x| ≤ c * bubble z s x := by
  rw [obV, abs_mul, abs_of_pos (obUp hn hs z x), mul_comm]
  exact mul_le_mul_of_nonneg_right (hf _) (obUp hn hs z x).le

private theorem obVint (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)
    (hf : ObNice f) {w : Space n → ℝ} {h : Space n → Space n} (hw : HasWeakGradient w h) :
    ObInt z s w (obV z s f) := by
  obtain ⟨_,_,hc⟩ := hf.1
  exact obModeInt hn hs z hw (hf.2 z s hs).2 (obVbound hn hs z hc)


private theorem obVaddP (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)
    (hf : ObNice f) (hg : ObNice g) {w : Space n → ℝ} {h : Space n → Space n}
    (hw : HasWeakGradient w h) :
    potential z s w (obV z s (f + g)) =
      potential z s w (obV z s f) + potential z s w (obV z s g) := by
  rw [obVadd]
  simp only [potential, Pi.add_apply, mul_add]
  exact integral_add (obVint hn hs z hf hw) (obVint hn hs z hg hw)

private theorem obVsmulP (z : Space n) (s : ℝ) (w f : Space n → ℝ) (a : ℝ) :
    potential z s w (obV z s (a • f)) = a * potential z s w (obV z s f) := by
  rw [obVsmul, obPot, obPot, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_left_comm _ _ _

private theorem obVzeroP (z : Space n) (s : ℝ) (w : Space n → ℝ) :
    potential z s w (obV z s 0) = 0 := by simp [obVzero, potential]

private theorem obVaddD (hs : 0 < s) (z : Space n)
    (hf : ObNice f) (hg : ObNice g) {w : Space n → ℝ} {h : Space n → Space n}
    (hw : HasWeakGradient w h) :
    dirichlet h (partialDeriv (obV z s (f + g))) =
      dirichlet h (partialDeriv (obV z s f)) + dirichlet h (partialDeriv (obV z s g)) := by
  obtain ⟨df,hf'⟩ := hf.2 z s hs
  obtain ⟨dg,hg'⟩ := hg.2 z s hs
  rw [obVadd, obPdAdd df dg]
  simp only [dirichlet, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  exact integral_add (obDirInt hw.2.1 hf'.2.1) (obDirInt hw.2.1 hg'.2.1)

/- The second argument on the right of the weak equation is a
   lower-degree correction. All charts use the same correction. -/
private def ObRel (j : ℕ) (f r : Space n → ℝ) : Prop :=
  ObNice f ∧ ObNice r ∧
    ∀ (z : Space n) (s : ℝ), 0 < s →
    ∀ (w : Space n → ℝ) (h : Space n → Space n), HasWeakGradient w h →
      dirichlet h (partialDeriv (obV z s f)) =
        obMu n j * potential z s w (obV z s f) + potential z s w (obV z s r)

variable {j k : ℕ} {r q : Space n → ℝ}

private theorem ObRel.add' (hf : ObRel j f r) (hg : ObRel j g q) (hn : 3 ≤ n) :
    ObRel j (f + g) (r + q) := by
  refine ⟨hf.1.add' hg.1, hf.2.1.add' hg.2.1, fun z s hs w h hw => ?_⟩
  rw [obVaddD hs z hf.1 hg.1 hw, obVaddP hn hs z hf.1 hg.1 hw,
    obVaddP hn hs z hf.2.1 hg.2.1 hw, hf.2.2 z s hs w h hw, hg.2.2 z s hs w h hw]
  ring

private theorem ObRel.scale (hf : ObRel j f r) (a : ℝ) :
    ObRel j (a • f) (a • r) := by
  refine ⟨hf.1.scale a, hf.2.1.scale a, fun z s hs w h hw => ?_⟩
  rw [obVsmulP, obVsmulP, obVsmul, obPdSmul (hf.1.2 z s hs).1, obDirScale,
    hf.2.2 z s hs w h hw]
  ring

private theorem obRelZero (n j : ℕ) : ObRel j (0 : Space n → ℝ) 0 := by
  refine ⟨obNiceZero n, obNiceZero n, fun z s hs w h hw => ?_⟩
  simp [obVzero, potential, dirichlet, partialDeriv]

private theorem obVpow (hs : 0 < s) (z b : Space n) (t : ℝ) (j : ℕ) :
    obV z s (obX 0 1 b t ^ j) = fun x => bubble z s x * obX z s b t x ^ j := by
  funext x
  have he : obX 0 1 b t (s • (x - z)) = obX z s b t x := by
    simp [obX, obD, obR, obQ, obY, smul_eq_mul]
    field_simp
    simp
  simp only [obV, Pi.pow_apply, he]

private theorem obNicePow (hn : 3 ≤ n) (he : EnergyEstimates n)
    (b : Space n) (t : ℝ) (j : ℕ) : ObNice (obX 0 1 b t ^ j) := by
  constructor
  · have hm : 0 ≤ modeSize b t := Real.sqrt_nonneg _
    refine ⟨modeSize b t ^ j + 1, by positivity, fun x => ?_⟩
    rw [Pi.pow_apply, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (obXle one_pos 0 x b t) j).trans (by linarith)
  intro z s hs
  rw [obVpow hs]
  refine ⟨fun x => ?_, (obPolynomial hn he hs z b t j).1⟩
  let i : Fin n := ⟨0, by omega⟩
  exact (obUd hs z x i).1.mul ((obXd hs z x b t i).1.pow j)

private noncomputable def obCoeff (b : Space n) (t : ℝ) (j : ℕ) : ℝ :=
  -(4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * modeSize b t ^ 2) /
    ((n : ℝ) * ((n : ℝ) - 2))

private theorem obRelPow (hn : 3 ≤ n) (he : EnergyEstimates n) (b : Space n)
    (t : ℝ) (j : ℕ) : ObRel j (obX 0 1 b t ^ j)
      (obCoeff b t j • (obX 0 1 b t ^ (j - 2))) := by
  have hf := obNicePow hn he b t j
  have hg := obNicePow hn he b t (j - 2)
  refine ⟨hf, hg.scale _, fun z s hs w h hw => ?_⟩
  have hi := obVint hn hs z hf hw
  have hj := obVint hn hs z hg hw
  unfold ObInt at hi hj
  rw [obVsmulP, obPot, obPot, ← integral_const_mul, ← integral_const_mul]
  erw [← integral_add (hi.const_mul (obMu n j)) (hj.const_mul (obCoeff b t j))]
  rw [obVpow hs, obVpow hs, obDirSwap, (obPolynomial hn he hs z b t j).2 w h hw]
  apply integral_congr_ae
  filter_upwards with x
  have heq : Real.rpow (bubble z s x) (criticalPower n - 1) =
      (n : ℝ) * ((n : ℝ) - 2) * obD z s x ^ 2 := obWeight hn hs z x
  rw [heq]
  have hp := obN hn
  have hn' : 0 < (n : ℝ) := by linarith
  unfold obCoeff
  field_simp
  ring


/- Inside the degree bound select exactly the modes satisfying the
   desired equation in every chart. At degree one restrict to tangents. -/
private noncomputable def obEig (hn : 3 ≤ n) (j : ℕ) :
    Submodule ℝ (Space n → ℝ) where
  carrier := {f | f ∈ obBox n j ∧ (j = 1 → f ∈ (obCoord n).range) ∧ ObRel j f 0}
  zero_mem' := ⟨(obBox n j).zero_mem, fun _ => (obCoord n).range.zero_mem, obRelZero _ _⟩
  add_mem' := by
    rintro f g ⟨h1,h2,h3⟩ ⟨h4,h5,h6⟩
    exact ⟨(obBox n j).add_mem h1 h4, fun hj => (obCoord n).range.add_mem (h2 hj) (h5 hj),
      by simpa using h3.add' h6 hn⟩
  smul_mem' := by
    rintro a f ⟨h1,h2,h3⟩
    exact ⟨(obBox n j).smul_mem a h1, fun hj => (obCoord n).range.smul_mem a (h2 hj),
      by simpa using h3.scale a⟩

private theorem obEigNice {hn : 3 ≤ n} (hf : f ∈ obEig hn j) : ObNice f := hf.2.2.1

private theorem obEigEq {hn : 3 ≤ n} (hf : f ∈ obEig hn j)
    (hs : 0 < s) (z : Space n) {w : Space n → ℝ} {h : Space n → Space n}
    (hw : HasWeakGradient w h) :
    dirichlet h (partialDeriv (obV z s f)) = obMu n j * potential z s w (obV z s f) := by
  have hrel : ObRel j f 0 := hf.2.2
  rw [hrel.2.2 z s hs w h hw, obVzeroP, add_zero]

private theorem obEigTan {hn : 3 ≤ n} (hf : f ∈ obEig hn 1) (hs : 0 < s) (z : Space n) :
    ∃ b t, obV z s f = tangentMode z s b t := by
  obtain ⟨⟨b,t⟩,rfl⟩ := (show f ∈ (obCoord n).range from hf.2.1 rfl)
  refine ⟨b,t,?_⟩
  simpa only [pow_one, obTan hs] using! obVpow hs z b t 1

private noncomputable def obLow (hn : 3 ≤ n) : ℕ → Submodule ℝ (Space n → ℝ)
  | 0 => ⊥
  | j+1 => obLow hn j ⊔ obEig hn j

private theorem obLowMono (hn : 3 ≤ n) : Monotone (obLow hn) :=
  monotone_nat_of_le_succ fun j => by rw [obLow]; exact le_sup_left

private theorem obLowBox (hn : 3 ≤ n) (j : ℕ) : obLow hn j ≤ obBox n j := by
  induction j with
  | zero => rw [obLow]; exact bot_le
  | succ j ih =>
    rw [obLow]
    exact (sup_le ih (show obEig hn j ≤ obBox n j from fun _ h => h.1)).trans
      (obBoxMono n (Nat.le_succ j))

private theorem obSolveEig (hn : 3 ≤ n) (hkj : k < j) (hf : f ∈ obEig hn k) :
    ∃ g ∈ obEig hn k, ObRel j g f := by
  have hne : obMu n k - obMu n j ≠ 0 := sub_ne_zero.mpr ((obMuInc hn) hkj).ne
  let a := (obMu n k - obMu n j)⁻¹
  refine ⟨a • f, (obEig hn k).smul_mem a hf, (obEigNice hf).scale a, obEigNice hf, ?_⟩
  intro z s hs w h hw
  rw [obVsmulP, obVsmul, obPdSmul ((obEigNice hf).2 z s hs).1, obDirScale, obEigEq hf hs z hw]
  unfold a
  field_simp
  ring

private theorem obSolve (hn : 3 ≤ n) (hkj : k ≤ j) (hf : f ∈ obLow hn k) :
    ∃ g ∈ obLow hn k, ObRel j g f := by
  induction k generalizing f with
  | zero =>
    rw [obLow, Submodule.mem_bot] at hf
    subst f
    exact ⟨0, (obLow hn 0).zero_mem, obRelZero _ _⟩
  | succ k ih =>
    rw [obLow] at hf ⊢
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨a,ha,hua⟩ := ih (by omega) hu
    obtain ⟨b,hb,hvb⟩ := obSolveEig hn hkj hv
    exact ⟨_, Submodule.mem_sup.mpr ⟨a,ha,b,hb,rfl⟩, hua.add' hvb hn⟩

private theorem obLowPow (hn : 3 ≤ n) (he : EnergyEstimates n) (b : Space n) (t : ℝ)
    (j : ℕ) : obX 0 1 b t ^ j ∈ obLow hn (j+1) := by
  have hx : obX 0 1 b t ∈ (obCoord n).range := ⟨(b,t),rfl⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hr := obRelPow hn he b t j
    rw [obLow]
    by_cases hj : j ≤ 1
    · have hc : obCoeff b t j = 0 := by
        interval_cases j <;> simp [obCoeff]
      rw [hc, zero_smul] at hr
      apply (le_sup_right : obEig hn j ≤ obLow hn j ⊔ obEig hn j)
      exact ⟨obBoxPow hx j, by rintro rfl; simpa using hx, hr⟩
    · have hu := obLowMono hn (show j - 2 + 1 ≤ j by omega) (ih (j-2) (by omega))
      obtain ⟨g,hg,hgr⟩ := obSolve hn (le_refl j) ((obLow hn j).smul_mem (obCoeff b t j) hu)
      have heig : obX 0 1 b t ^ j + (-1 : ℝ) • g ∈ obEig hn j := by
        refine ⟨(obBox n j).add_mem (obBoxPow hx j)
          ((obBox n j).smul_mem _ (obLowBox hn j hg)), by omega, ?_⟩
        simpa using hr.add' (hgr.scale (-1)) hn
      exact Submodule.mem_sup.mpr ⟨g,hg,_,heig,by simp⟩


private theorem obCovered (hn : 3 ≤ n) (he : EnergyEstimates n)
    (hf : f ∈ obPowers n) : ∃ j, f ∈ obLow hn j := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨_,⟨⟨b,t⟩,rfl⟩,j,rfl⟩ := hu
    exact ⟨_, obLowPow hn he b t j⟩
  | zero => exact ⟨0, (obLow hn 0).zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨j,hj⟩ := hx
    obtain ⟨k,hk⟩ := hy
    exact ⟨max j k, (obLow hn _).add_mem (obLowMono hn (le_max_left j k) hj)
      (obLowMono hn (le_max_right j k) hk)⟩
  | smul a u _ hu =>
    obtain ⟨j,hj⟩ := hu
    exact ⟨j, (obLow hn j).smul_mem a hj⟩

private theorem obPairChart (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)
    (f g : Space n → ℝ) :
    potential z s (obV z s f) (obV z s g) =
      ∫ x, (bubble 0 1 x) ^ (criticalPower n + 1) * f x * g x := by
  rw [obPot, ← obMassTransfer hs z (fun x =>
    (bubble 0 1 x) ^ (criticalPower n + 1) * f x * g x)]
  apply integral_congr_ae
  filter_upwards with x
  have hm : (bubble z s x) ^ (criticalPower n + 1) =
      s ^ n * (bubble (0 : Space n) 1 (s • (x - z))) ^ (criticalPower n + 1) := by
    linear_combination obTransform hn hs z x 1 - obTransform hn hs z x 0
  rw [← mul_assoc, ← mul_assoc, ← hm, show criticalPower n + 1 = criticalPower n - 1 + 2 by ring,
    Real.rpow_add (obUp hn hs z x), Real.rpow_two]
  unfold obV
  ring

private theorem obPairPos (hn : 3 ≤ n) (hf : ObNice f) (h0 : f ≠ 0) :
    0 < potential 0 1 (obV 0 1 f) (obV 0 1 f) := by
  have hv := hf.2 0 1 one_pos
  have hi := obVint hn one_pos 0 hf hv.2
  have hc : Continuous (fun x : Space n => Real.rpow (bubble 0 1 x) (criticalPower n - 1)) :=
    (obUc hn one_pos 0).rpow_const (fun x => Or.inl (obUp hn one_pos 0 x).ne')
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h0
  change f x ≠ 0 at hx
  have hp (y : Space n) := Real.rpow_pos_of_pos (obUp hn one_pos 0 y) (criticalPower n - 1)
  have hx' : obV 0 1 f x ≠ 0 := by
    simpa [obV] using mul_ne_zero (obUp hn one_pos 0 x).ne' hx
  refine integral_pos_of_integrable_nonneg_nonzero
    ((hc.mul hv.1.continuous).mul hv.1.continuous) hi ?_
    (mul_ne_zero (mul_ne_zero (hp x).ne' hx') hx')
  intro y
  change 0 ≤ Real.rpow (bubble 0 1 y) (criticalPower n - 1) * obV 0 1 f y * obV 0 1 f y
  rw [mul_assoc, ← sq]
  exact mul_nonneg (hp y).le (sq_nonneg _)

/- Choose an orthonormal basis with respect to the potential in the
   reference chart. The transport identity is valid even before choosing
   bases, and makes the choice independent of center and scale. -/
private theorem obBasis (hn : 3 ≤ n) (j : ℕ) :
    ∃ (d : ℕ) (B : Fin d → Space n → ℝ),
      (∀ i, B i ∈ obEig hn j) ∧
      (∀ i l, potential 0 1 (obV 0 1 (B i)) (obV 0 1 (B l)) = if i = l then 1 else 0) ∧
      ∀ f ∈ obEig hn j, ∃ a : Fin d → ℝ, f = ∑ i, a i • B i := by
  let E := obEig hn j
  have : FiniteDimensional ℝ E := Module.Finite.of_fg
    ((obBoxFG n j).of_le (show E ≤ obBox n j from fun _ hf => hf.1))
  let P := fun f g : E => potential 0 1 (obV 0 1 f.val) (obV 0 1 g.val)
  have hp (f : E) (hf : f ≠ 0) : 0 < P f f :=
    obPairPos hn (obEigNice f.property) (fun e => hf (Subtype.ext e))
  let core : InnerProductSpace.Core ℝ E := {
    inner := P
    conj_inner_symm := fun x y => by rw [RCLike.conj_to_real]; exact obSwapP _ _ _ _
    re_inner_nonneg := fun x => by
      rw [RCLike.re_to_real]
      by_cases h : x = 0
      · subst x
        change 0 ≤ potential 0 1 (obV 0 1 (0 : Space n → ℝ)) (obV 0 1 0)
        rw [obVzeroP]
      · exact (hp x h).le
    add_left := fun x y z => by
      change potential 0 1 (obV 0 1 (x.val + y.val)) (obV 0 1 z.val) =
        potential 0 1 (obV 0 1 x.val) (obV 0 1 z.val) + potential 0 1 (obV 0 1 y.val) (obV 0 1 z.val)
      rw [obSwapP, obVaddP hn one_pos _ (obEigNice x.property) (obEigNice y.property)
        ((obEigNice z.property).2 0 1 one_pos).2, obSwapP _ _ _ (obV _ _ x.val),
        obSwapP _ _ _ (obV _ _ y.val)]
    smul_left := fun x y a => by
      rw [RCLike.conj_to_real]
      change potential 0 1 (obV 0 1 (a • x.val)) (obV 0 1 y.val) =
        a * potential 0 1 (obV 0 1 x.val) (obV 0 1 y.val)
      rw [obSwapP, obVsmulP, obSwapP]
    definite := fun x hx => by
      by_contra h
      exact (hp x h).ne' hx }
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore core.toCore
  let B := stdOrthonormalBasis ℝ E
  refine ⟨_,fun i => (B i).val, fun i => (B i).property, ?_, ?_⟩
  · exact orthonormal_iff_ite.mp B.orthonormal
  intro f hf
  let x : E := ⟨f,hf⟩
  refine ⟨fun i => B.repr x i, ?_⟩
  have he := congrArg E.subtype (B.sum_repr x).symm
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he


private theorem obExpand (hn : 3 ≤ n) (d : ℕ → ℕ) (B : ∀ j, Fin (d j) → Space n → ℝ)
    (hb : ∀ j, ∀ f ∈ obEig hn j, ∃ a : Fin (d j) → ℝ, f = ∑ i, a i • B j i)
    (hf : f ∈ obLow hn j) :
    ∃ a : ∀ k, Fin (d k) → ℝ, f = ∑ k ∈ Finset.range j, ∑ i, a k i • B k i := by
  induction j generalizing f with
  | zero =>
    rw [obLow, Submodule.mem_bot] at hf
    exact ⟨0, by simp [hf]⟩
  | succ j ih =>
    rw [obLow] at hf
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨a,ha⟩ := ih hu
    obtain ⟨b,hb'⟩ := hb j v hv
    refine ⟨Function.update a j b, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self, ha, hb']
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_range.mp hk).ne]

private theorem obCross (hn : 3 ≤ n) (hj : j ≠ k)
    (hf : f ∈ obEig hn j) (hg : g ∈ obEig hn k) (hs : 0 < s) (z : Space n) :
    potential z s (obV z s f) (obV z s g) = 0 := by
  have ha := obEigEq hf hs z ((obEigNice hg).2 z s hs).2
  have hb := obEigEq hg hs z ((obEigNice hf).2 z s hs).2
  rw [obDirSwap, obSwapP, hb] at ha
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr ha))).resolve_left
    (sub_ne_zero.mpr ((obMuInc hn).injective.ne hj.symm))

private theorem obConstruct (hn : 3 ≤ n) (he : EnergyEstimates n) : ObAlgebra n := by
  choose d B hmem hunit hspan using obBasis hn
  choose c hc hbound using fun j i => (obEigNice (hmem j i)).1
  refine ⟨d, c, hc, ?_⟩
  intro z s hs
  let V := fun j i => obV z s (B j i)
  have hpair (j i l) : potential z s (V j i) (V j l) = if i = l then 1 else 0 := by
    dsimp only [V]
    rw [obPairChart hn hs, ← obPairChart hn one_pos 0]
    exact hunit j i l
  refine ⟨V, ?_, fun i => obEigTan (hmem 1 i) hs z, ?_,
    fun j i => by simpa using hpair j i i, ?_, obAlg z s, obSeparate hs z, ?_⟩
  · intro j i
    exact ⟨((obEigNice (hmem j i)).2 z s hs).2, obVbound hn hs z (hbound j i)⟩
  · intro j i
    refine ⟨0, fun w h hw => ?_⟩
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using
      obEigEq (hmem j i) hs z hw
  · rintro ⟨j,i⟩ ⟨k,l⟩ hne
    by_cases hj : j = k
    · subst k
      have hi : i ≠ l := by rintro rfl; exact hne rfl
      exact (hpair j i l).trans (if_neg hi)
    · exact obCross hn hj (hmem j i) (hmem k l) hs z
  · rintro F ⟨f,hf,hF⟩
    obtain ⟨j,hj⟩ := obCovered hn he hf
    obtain ⟨a,ha⟩ := obExpand hn d B hspan hj
    refine ⟨j,a,fun x => ?_⟩
    rw [hF,ha]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, V, obV]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end BubbleCalculus

theorem oneBubble (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) (he : EnergyEstimates n) :
    ProfileEstimates n ∧ SpectralEstimate n := by
  have hb := obAlgebraUniform hn (obConstruct hn he)
  have hd := obDenseBasis hn (obUniformDense hn he hb)
  exact ⟨obAllProfile hn he, obSpectral hn (obMakeFrame (obModesOfBasis hd))⟩

private def pbN {n : ℕ} (x : Space n) : ℝ := ∑ i, (x i)^2
private def pbL {n : ℕ} (x : Space n) : ℝ := 1 + pbN x
private def pbD {n : ℕ} (h : ℝ) (d : Space n) : ℝ := h^2 + pbL d
private def pbR {n : ℕ} (h : ℝ) (d x : Space n) : ℝ := h^2 + pbN (x+d)
private noncomputable def pbT {n : ℕ} (x : Space n) : ℝ := (pbN x - 1) / pbL x
private noncomputable def pbK {n : ℕ} (v : ℝ) (x : Space n) : ℝ := (pbL x)^(-v)
private noncomputable def pbF {n : ℕ} (v w h : ℝ) (d x : Space n) : ℝ :=
  pbK v x * (pbD h d / pbR h d x)^w
private noncomputable def pbI (n : ℕ) (v : ℝ) : ℝ := ∫ x : Space n, pbK v x

private theorem pbN_nn {n : ℕ} (x : Space n) : 0 ≤ pbN x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private theorem pbL_ge {n : ℕ} (x : Space n) : 1 ≤ pbL x :=
  le_add_of_nonneg_right (pbN_nn x)

private theorem pbL_pos {n : ℕ} (x : Space n) : 0 < pbL x :=
  zero_lt_one.trans_le (pbL_ge x)

private theorem pbD_pos {n : ℕ} (h : ℝ) (d : Space n) : 0 < pbD h d :=
  add_pos_of_nonneg_of_pos (sq_nonneg h) (pbL_pos d)

private theorem pbR_pos {n : ℕ} {h : ℝ} (hh : 0 < h) (d x : Space n) :
    0 < pbR h d x :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (pbN_nn _)

private theorem pbK_pos {n : ℕ} (v : ℝ) (x : Space n) : 0 < pbK v x :=
  Real.rpow_pos_of_pos (pbL_pos x) _

private theorem pbF_pos {n : ℕ} (v w : ℝ) {h : ℝ} (hh : 0 < h) (d x : Space n) :
    0 < pbF v w h d x :=
  mul_pos (pbK_pos _ _) (Real.rpow_pos_of_pos (div_pos (pbD_pos h d) (pbR_pos hh d x)) _)

private theorem pbT_bd {n : ℕ} (x : Space n) : |pbT x| ≤ 1 := by
  rw [pbT, abs_div, abs_of_pos (pbL_pos x), div_le_iff₀ (pbL_pos x), one_mul, abs_le]
  unfold pbL
  constructor <;> linarith [pbN_nn x]

private theorem pbN_smul {n : ℕ} (s : ℝ) (x : Space n) :
    pbN (s • x) = s^2 * pbN x := by
  simp only [pbN, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem pbN_dist {n : ℕ} (s : ℝ) (x z : Space n) :
    pbN (s • (x-z)) = s^2 * squaredDistance x z := by
  rw [pbN_smul]
  rfl

private theorem pbN_cont {n : ℕ} : Continuous (pbN (n := n)) := by
  unfold pbN
  fun_prop

private theorem pbL_cont {n : ℕ} : Continuous (pbL (n := n)) :=
  continuous_const.add pbN_cont

private theorem pbT_cont {n : ℕ} : Continuous (pbT (n := n)) :=
  (pbN_cont.sub continuous_const).div pbL_cont fun x => (pbL_pos x).ne'

private theorem pbK_cont {n : ℕ} (v : ℝ) : Continuous (pbK (n := n) v) :=
  pbL_cont.rpow_const fun x => Or.inl (pbL_pos x).ne'

private theorem pbF_cont {n : ℕ} (v w : ℝ) {h : ℝ} (hh : 0 < h) (d : Space n) :
    Continuous (pbF v w h d) := by
  have hR : Continuous (pbR h d) :=
    continuous_const.add (pbN_cont.comp (continuous_id.add continuous_const))
  exact (pbK_cont v).mul ((continuous_const.div hR fun x =>
    (pbR_pos hh d x).ne').rpow_const fun x =>
      Or.inl (div_pos (pbD_pos h d) (pbR_pos hh d x)).ne')

private theorem pbN_ge {n : ℕ} (x : Space n) : ‖x‖^2 ≤ pbN x := by
  have h : ‖x‖ ≤ Real.sqrt (pbN x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (pbN_nn _))

private theorem pbK_int {n : ℕ} {v : ℝ} (hv : (n : ℝ) < 2*v) :
    Integrable (pbK (n := n) v) volume := by
  have hv' : 0 < v := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd : (Module.finrank ℝ (Space n) : ℝ) < 2*v := by
    simpa [Space, Module.finrank_pi] using hv
  have hi := integrable_rpow_neg_one_add_norm_sq hd (μ := (volume : Measure (Space n)))
  refine hi.mono' (pbK_cont v).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (pbK_pos v x)]
  change pbK v x ≤ (1 + ‖x‖^2 : ℝ)^(-(2*v)/2)
  rw [show -(2*v)/2 = -v by ring]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add le_rfl (pbN_ge x)) (by linarith)

private theorem pbI_pos {n : ℕ} {v : ℝ} (hv : (n : ℝ) < 2*v) : 0 < pbI n v := by
  exact integral_pos_of_integrable_nonneg_nonzero (pbK_cont v) (pbK_int hv)
    (fun x => (pbK_pos v x).le) (pbK_pos v (0 : Space n)).ne'

private theorem pbT_int {n : ℕ} {f : Space n → ℝ}
    (hf : Integrable f volume) : Integrable (fun x => f x * pbT x) volume := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul pbT_cont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (pbT x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (pbT_bd _)

private theorem pbR_est {n : ℕ} (h : ℝ) (d x : Space n) :
    pbR h d x ≤ 2 * pbD h d * pbL x ∧ pbD h d ≤ 2 * (pbR h d x + pbL x) := by
  have h₁ : pbN (x+d) ≤ 2 * pbN x + 2 * pbN d := by
    unfold pbN
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (x i - d i)]
  have h₂ : pbN d ≤ 2 * pbN (x+d) + 2 * pbN x := by
    unfold pbN
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (2*x i + d i)]
  unfold pbR pbD pbL
  constructor
  · nlinarith only [h₁, sq_nonneg h, mul_nonneg (sq_nonneg h) (pbN_nn x),
      mul_nonneg (pbN_nn d) (pbN_nn x)]
  · linarith only [h₂, sq_nonneg h]

private theorem pbF_low {n : ℕ} (v : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (d x : Space n) : (2 : ℝ)^(-w) * pbK (v+w) x ≤ pbF v w h d x := by
  have hl : (2 * pbL x)⁻¹ ≤ pbD h d / pbR h d x := by
    rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos (by norm_num) (pbL_pos x)) (pbR_pos hh d x)]
    linarith only [(pbR_est h d x).1]
  calc
    _ = pbK v x * ((2 * pbL x)⁻¹)^w := by
      unfold pbK
      rw [Real.inv_rpow (mul_pos (by norm_num : (0:ℝ)<2) (pbL_pos x)).le,
        ← Real.rpow_neg (mul_pos (by norm_num : (0:ℝ)<2) (pbL_pos x)).le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (pbL_pos x).le, neg_add,
        Real.rpow_add (pbL_pos x)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (inv_nonneg.mpr (mul_nonneg (by norm_num) (pbL_pos x).le))
        hl hw.le) (pbK_pos _ _).le

private theorem pbScale {n : ℕ} (f : Space n → ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ x, f (k • x)) = (k^n)⁻¹ * ∫ x, f x := by
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n)) f k (hR := hk.le)]
  simp [Space, Module.finrank_pi, smul_eq_mul]


private noncomputable def pbG {n : ℕ} (w h : ℝ) (x : Space n) : ℝ :=
  max ((h^2 + pbN x)^(-w) - 1) 0

private theorem pbG_nn {n : ℕ} (w h : ℝ) (x : Space n) : 0 ≤ pbG w h x :=
  le_max_right _ _

private theorem pbG_add {n : ℕ} (w h : ℝ) (x : Space n) :
    (h^2 + pbN x)^(-w) ≤ 1 + pbG w h x := by
  unfold pbG
  linarith only [le_max_left ((h^2 + pbN x)^(-w) - 1) 0]

private theorem pbG_zero {n : ℕ} {w h : ℝ} (hw : 0 < w) (x : Space n)
    (hx : 1 ≤ h^2 + pbN x) : pbG w h x = 0 := by
  have he := Real.rpow_le_rpow_of_nonpos zero_lt_one hx (neg_nonpos.mpr hw.le)
  rw [Real.one_rpow] at he
  exact max_eq_right (sub_nonpos.mpr he)

private theorem pbK_near {n : ℕ} {v : ℝ} (hv : 0 < v) (x : Space n)
    (hx : pbN x ≤ 1) : 1 ≤ (2:ℝ)^v * pbK v x := by
  have hl := pbL_pos x
  rw [pbK, Real.rpow_neg hl.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hl v)]
  exact Real.rpow_le_rpow hl.le (by unfold pbL; linarith) hv.le

private theorem pbG_int {n : ℕ} {v w h : ℝ} (hv : (n:ℝ) < 2*v) (hw : 0 < w) (hh : 0 < h) :
    Integrable (pbG (n := n) w h) volume := by
  have hm : Continuous (pbG (n := n) w h) := by
    have hc : Continuous (fun x : Space n => h^2 + pbN x) := continuous_const.add pbN_cont
    have hr : Continuous (fun x : Space n => (h^2 + pbN x)^(-w)) :=
      hc.rpow_const fun x => Or.inl
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (pbN_nn x)).ne'
    exact (hr.sub continuous_const).max continuous_const
  have hp : 0 < v := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (((pbK_int hv).const_mul ((2:ℝ)^v)).const_mul ((h^2)^(-w))).mono_nonneg
    hm.aestronglyMeasurable (Filter.Eventually.of_forall (pbG_nn w h))
    (Filter.Eventually.of_forall fun x => ?_)
  have hu := pbK_pos v x
  have hs : 0 < h^2 := by positivity
  change pbG w h x ≤ (h^2)^(-w) * ((2:ℝ)^v * pbK v x)
  rcases le_total 1 (h^2 + pbN x) with hx | hx
  · rw [pbG_zero hw x hx]
    positivity
  · have he := Real.rpow_le_rpow_of_nonpos hs (le_add_of_nonneg_right (pbN_nn x))
      (neg_nonpos.mpr hw.le)
    apply le_trans _ (le_mul_of_one_le_right (Real.rpow_nonneg hs.le (-w))
      (pbK_near hp x (by linarith only [hx,hs])))
    unfold pbG
    exact max_le (by linarith only [he]) (Real.rpow_nonneg hs.le _)

private theorem pbG_step {n : ℕ} {v w h : ℝ} (hv : 0 < v) (hw : 0 < w) (hh : 0 < h)
    (x : Space n) :
    pbG w h x ≤ (2:ℝ)^(2*w) * ((2:ℝ)^v * pbK v x + pbG w h ((2:ℝ) • x)) := by
  have hK := pbK_pos v x
  have hg := pbG_nn w h ((2:ℝ) • x)
  have hu : 0 ≤ (2:ℝ)^(2*w) * ((2:ℝ)^v * pbK v x + pbG w h ((2:ℝ) • x)) := by positivity
  rcases le_total 1 (h^2 + pbN x) with hx | hx
  · rwa [pbG_zero hw x hx]
  have hY := add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (pbN_nn ((2:ℝ) • x))
  have he : (h^2 + pbN ((2:ℝ) • x)) / (2:ℝ)^2 ≤ h^2 + pbN x := by
    rw [pbN_smul, div_le_iff₀ (by norm_num : (0:ℝ)<2^2)]
    nlinarith only [sq_nonneg h]
  have hc : ((2:ℝ)^2)^w = (2:ℝ)^(2*w) := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_two]
  change max ((h^2 + pbN x)^(-w) - 1) 0 ≤ _
  refine max_le ?_ hu
  calc
    _ ≤ (h^2 + pbN x)^(-w) := sub_le_self _ zero_le_one
    _ ≤ ((h^2 + pbN ((2:ℝ) • x)) / (2:ℝ)^2)^(-w) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) he (neg_nonpos.mpr hw.le)
    _ = (2:ℝ)^(2*w) * (h^2 + pbN ((2:ℝ) • x))^(-w) := by
      rw [Real.div_rpow hY.le (by norm_num),
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2^2), div_inv_eq_mul, hc, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((pbG_add w h ((2:ℝ) • x)).trans
      (add_le_add (pbK_near hv x (by linarith only [hx,sq_nonneg h])) le_rfl)) (by positivity)

private theorem pbG_uniform {n : ℕ} {v w : ℝ} (hv : (n:ℝ) < 2*v) (hw : 0 < w)
    (hw' : 2*w < (n:ℝ)) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → (∫ x : Space n, pbG w h x) ≤ C := by
  let b := (2:ℝ)^(2*w)
  let k := ((2:ℝ)^n)⁻¹
  have h₂ : (1:ℝ) < 2 := by norm_num
  have ht : b < (2:ℝ)^n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt h₂ hw'
  have hk : 0 < 1 - b*k := by
    unfold k
    rw [← div_eq_mul_inv]
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr ht)
  refine ⟨b * ((2:ℝ)^v * pbI n v) / (1 - b*k), ?_⟩
  intro h hh
  have hg := pbG_int hv hw hh
  have hv' : 0 < v := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi := (pbK_int hv).const_mul ((2:ℝ)^v)
  have hs := hg.comp_smul (by norm_num : (2:ℝ) ≠ 0)
  have H : (∫ x : Space n, pbG w h x) ≤
      ∫ x : Space n, b * ((2:ℝ)^v * pbK v x + pbG w h ((2:ℝ) • x)) :=
    integral_mono hg ((hi.add hs).const_mul b) (fun x => pbG_step hv' hw hh x)
  rw [integral_const_mul, integral_add hi hs, integral_const_mul,
    pbScale (pbG (n := n) w h) (by norm_num : (0:ℝ)<2)] at H
  rw [le_div_iff₀ hk]
  unfold pbI k
  linear_combination H

private noncomputable def pbU {n : ℕ} (v w h : ℝ) (x : Space n) : ℝ :=
  (2 : ℝ)^v * pbK v x + pbG w h x

private theorem pbU_int {n : ℕ} {v w h : ℝ} (hv : (n : ℝ) < 2*v) (hw : 0 < w) (hh : 0 < h) :
    Integrable (pbU (n := n) v w h) volume :=
  ((pbK_int hv).const_mul _).add (pbG_int hv hw hh)

private theorem pbF_high {n : ℕ} {v w h : ℝ} (hw : 0 < w) (hwv : w ≤ v) (hh : 0 < h)
    (d x : Space n) :
    pbF v w h d x ≤ (4 : ℝ)^w * (pbK v x + pbU v w h (x+d)) := by
  have hL := pbL_pos x
  have hD := pbD_pos h d
  have hR := pbR_pos hh d x
  have hA := div_pos hD hR
  have hv := hw.trans_le hwv
  have hU := mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) v) (pbK_pos v (x+d))
  rcases le_total (pbL x) (pbR h d x) with hl | hl
  · have he : pbD h d / pbR h d x ≤ 4 :=
      (div_le_iff₀ hR).mpr (by linarith only [hl, (pbR_est h d x).2])
    calc
      _ ≤ pbK v x * (4:ℝ)^w :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA.le he hw.le) (pbK_pos _ _).le
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (add_nonneg hU.le (pbG_nn _ _ _))) (by positivity)
  have he : pbD h d / pbR h d x ≤ 4 * pbL x / pbR h d x :=
    div_le_div_of_nonneg_right (by linarith only [hl, (pbR_est h d x).2]) hR.le
  calc
    _ ≤ pbK v x * (4 * pbL x / pbR h d x)^w :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA.le he hw.le) (pbK_pos _ _).le
    _ = (4:ℝ)^w * ((pbL x)^(w-v) * (pbR h d x)^(-w)) := by
      rw [Real.div_rpow (by positivity) hR.le, Real.mul_rpow (by norm_num) hL.le,
        Real.rpow_neg hR.le, sub_eq_add_neg, Real.rpow_add hL]
      unfold pbK
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 4^w)
      refine le_trans ?_ (le_add_of_nonneg_left (pbK_pos v x).le)
      rcases le_total (pbR h d x) 1 with hb | hb
      · have hm : (pbL x)^(w-v) ≤ 1 := by
          have ht := Real.rpow_le_rpow_of_nonpos zero_lt_one (pbL_ge x) (sub_nonpos.mpr hwv)
          rwa [Real.one_rpow] at ht
        have hn : pbN (x+d) ≤ 1 :=
          (le_add_of_nonneg_left (sq_nonneg h)).trans hb
        exact (mul_le_of_le_one_left (Real.rpow_nonneg hR.le _) hm).trans
          ((pbG_add w h (x+d)).trans (add_le_add (pbK_near hv _ hn) le_rfl))
      · refine le_trans ?_ (le_add_of_nonneg_right (pbG_nn w h (x+d)))
        have he' : pbL (x+d) / 2 ≤ pbR h d x := by
          unfold pbR at hb ⊢
          unfold pbL
          linarith only [hb, sq_nonneg h]
        calc
          _ ≤ (pbR h d x)^(w-v) * (pbR h d x)^(-w) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR hl (sub_nonpos.mpr hwv))
              (Real.rpow_nonneg hR.le _)
          _ = (pbR h d x)^(-v) := by rw [← Real.rpow_add hR]; congr 1; ring
          _ ≤ (pbL (x+d)/2)^(-v) :=
            Real.rpow_le_rpow_of_nonpos (half_pos (pbL_pos _)) he' (by linarith)
          _ = _ := by
            rw [Real.div_rpow (pbL_pos _).le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
            unfold pbK
            rw [div_inv_eq_mul, mul_comm]

private theorem pbBound {n : ℕ} {v w : ℝ} (hv : (n : ℝ) < 2*v) (hw : 0 < w)
    (hw' : 2*w < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ) (d : Space n), 0 < h →
      Integrable (pbF v w h d) volume ∧ (∫ x, pbF v w h d x) ≤ C := by
  obtain ⟨J,hJ⟩ := pbG_uniform hv hw hw'
  let C := (4 : ℝ)^w * (pbI n v + ((2:ℝ)^v * pbI n v + J))
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro h d hh
  have hi := pbK_int hv
  have hu := (pbU_int hv hw hh).comp_add_right d
  have hi' : Integrable (fun x => (4:ℝ)^w * (pbK v x + pbU v w h (x+d))) volume :=
    (hi.add hu).const_mul _
  have hle : ∀ᵐ x ∂volume, pbF v w h d x ≤ (4:ℝ)^w * (pbK v x + pbU v w h (x+d)) := by
    exact Filter.Eventually.of_forall (pbF_high hw (by linarith) hh d)
  have hiF : Integrable (pbF v w h d) volume := by
    apply hi'.mono' (pbF_cont v w hh d).aestronglyMeasurable
    filter_upwards [hle] with x hx
    rwa [Real.norm_eq_abs, abs_of_pos (pbF_pos v w hh d x)]
  refine ⟨hiF, (integral_mono_ae hiF hi' hle).trans (le_trans ?_ (le_max_right 1 C))⟩
  rw [integral_const_mul, integral_add hi hu, integral_add_right_eq_self]
  unfold C pbI pbU
  rw [integral_add (hi.const_mul _) (pbG_int hv hw hh), integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add le_rfl (hJ h hh))) (by positivity)

private theorem pbApprox {n : ℕ} (h : ℝ) (d x : Space n) {e : ℝ} (he : 0 < e)
    (heq : e^2 * pbD h d = pbL x) :
    (1-3*e)*pbD h d ≤ pbR h d x ∧ pbR h d x ≤ (1+e)^2*pbD h d := by
  have hlo : (e-e^2) * pbN d + (e-1) * pbN x ≤ e * pbN (x+d) := by
    unfold pbN
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply]
    nlinarith only [sq_nonneg (x i + e*d i)]
  have hhi : e * pbN (x+d) ≤ (e+e^2) * pbN d + (e+1) * pbN x := by
    unfold pbN
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply]
    nlinarith only [sq_nonneg (x i - e*d i)]
  have hg : 1 ≤ e * pbD h d := by
    have hd : 1 ≤ pbD h d := (pbL_ge d).trans (le_add_of_nonneg_left (sq_nonneg _))
    rcases le_total 1 e with h' | h'
    · exact one_le_mul_of_one_le_of_one_le h' hd
    · have he' : e^2 ≤ e := by nlinarith
      exact (pbL_ge x).trans (heq.symm.le.trans (mul_le_mul_of_nonneg_right he' (pbD_pos h d).le))
  have h₁ : pbN d + pbN x - 2*e*pbD h d ≤ pbN (x+d) := by
    apply le_of_mul_le_mul_left _ he
    unfold pbD pbL at *
    nlinarith only [hlo, heq, sq_nonneg e, sq_nonneg (e*h)]
  have h₂ : pbN (x+d) ≤ pbN d + pbN x + 2*e*pbD h d := by
    apply le_of_mul_le_mul_left _ he
    unfold pbD pbL at *
    nlinarith only [hhi, heq, sq_nonneg e, sq_nonneg (e*h)]
  unfold pbD pbL at heq hg h₁ h₂
  unfold pbR pbD pbL
  constructor
  · nlinarith only [h₁, hg, pbN_nn x]
  · nlinarith only [h₂, heq]

private theorem pbPow_low {D R e w : ℝ} (_hD : 0 < D) (hR : 0 < R) (he : 0 < e)
    (hw : 0 < w) (hw' : w ≤ 2) (hi : R ≤ (1+e)^2*D) : 1-4*e ≤ (D/R)^w := by
  have h₁ : 0 < (1+e)^2 := by positivity
  have h₂ : 1 / (1+e)^2 ≤ D/R := by
    rw [div_le_div_iff₀ h₁ hR]
    linarith
  calc
    _ ≤ (1 / (1+e)^2)^2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith only [he, sq_nonneg e, pow_pos he 3, pow_pos he 4, pow_pos he 5]
    _ = (1 / (1+e)^2 : ℝ)^(2:ℝ) := (Real.rpow_two _).symm
    _ ≤ (1 / (1+e)^2)^w := by
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
        ((div_le_one h₁).mpr (by nlinarith)) hw'
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h₂ hw.le

private theorem pbPow_high {D R e w : ℝ} (hD : 0 < D) (hR : 0 < R) (he : 0 < e)
    (hw : 0 < w) (hw' : w ≤ 2) (hs : 6*e ≤ 1) (hi : (1-3*e)*D ≤ R) :
    (D/R)^w ≤ 1+24*e := by
  have h₁ : 0 < 1-3*e := by linarith
  have h₂ : D/R ≤ 1/(1-3*e) := by
    rw [div_le_div_iff₀ hR h₁]
    linarith
  calc
    _ ≤ (1/(1-3*e))^w := Real.rpow_le_rpow (div_pos hD hR).le h₂ hw.le
    _ ≤ (1/(1-3*e) : ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le
      ((one_le_div h₁).mpr (by linarith)) hw'
    _ ≤ _ := by
      rw [Real.rpow_two, div_pow, div_le_iff₀ (by positivity)]
      have he' : 1/4 ≤ (1-3*e)^2 := by nlinarith
      nlinarith only [sq_nonneg e, mul_le_mul_of_nonneg_left he' he.le]

private theorem pbSigned {a b e T H : ℝ} (ha : 0 ≤ a) (he : 0 < e)
    (ht : |T| ≤ 1) (hl : 1-4*e ≤ H) (hu : T < 0 → H ≤ 1+24*e)
    (hb : b = a*e) : a*T - 24*b ≤ a*H*T := by
  subst b
  rw [mul_assoc a H, mul_left_comm (24:ℝ), ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ ha
  rcases le_or_gt 0 T with ht' | ht'
  · have hm := mul_le_mul_of_nonneg_right hl ht'
    have ht'' := mul_le_mul_of_nonneg_left (abs_le.mp ht).2 he.le
    linarith
  · have hm := mul_le_mul_of_nonpos_right (hu ht') ht'.le
    have ht'' := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 he.le
    linarith

private theorem pbMoment_pt {n : ℕ} (v : ℝ) {w h : ℝ} (hw : 0 < w) (hw' : w ≤ 2)
    (hh : 0 < h) (d x : Space n) (hd : 72 ≤ pbD h d) :
    pbK v x * pbT x - (24 / Real.sqrt (pbD h d)) * pbK (v-1/2) x ≤
      pbF v w h d x * pbT x := by
  let e := Real.sqrt (pbL x) / Real.sqrt (pbD h d)
  have hD := pbD_pos h d
  have hL := pbL_pos x
  have he : 0 < e := by unfold e; positivity
  have heq : e^2 * pbD h d = pbL x := by
    unfold e
    rw [div_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hD.le, div_mul_cancel₀ _ hD.ne']
  have hR := pbR_pos hh d x
  obtain ⟨hl, hu⟩ := pbApprox h d x he heq
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine pbSigned (pbK_pos _ _).le he (pbT_bd _) (pbPow_low hD hR he hw hw' hu) ?_ ?_
  · intro ht
    have ht' : pbL x ≤ 2 := by
      have hm : pbN x - 1 < 0 := by
        have hh' := (div_lt_iff₀ hL).mp ht
        simpa only [zero_mul] using hh'
      unfold pbL
      linarith
    apply pbPow_high hD hR he hw hw' _ hl
    apply le_of_sq_le_sq _ zero_le_one
    nlinarith only [heq, ht', mul_le_mul_of_nonneg_left hd (sq_nonneg e)]
  · unfold e pbK
    rw [show -(v-1/2) = -v + 1/2 by ring, Real.rpow_add hL, ← Real.sqrt_eq_rpow]
    ring
private theorem pbShiftScale {n : ℕ} (f : Space n → ℝ) {k : ℝ} (hk : 0 < k)
    (z : Space n) (c : ℝ) :
    (∫ x, k^n * c * f (k • (x-z))) = c * ∫ x, f x := by
  simp_rw [sub_eq_add_neg]
  rw [integral_const_mul, integral_add_right_eq_self (fun x => f (k • x)) (-z), pbScale f hk]
  field_simp

private theorem pbBern {n : ℕ} {v k : ℝ} (hv : 1 ≤ v) (_hk : 0 < k) (x : Space n) :
    2 * (pbK v x - pbK v (k • x)) ≤
    (v * (k^2-1)) * (pbK v x * pbT x + pbK v x) := by
  have hL := pbL_pos x
  have hM := pbL_pos (k • x)
  have hK := pbK_pos v x
  let r := pbL (k • x) / pbL x
  have hr : 0 < r := div_pos hM hL
  have h : 1 + (-v) * (r-1) ≤ r^(-v) := by
    rw [Real.rpow_def_of_pos hr]
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith only [mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos hr) (by linarith : -v ≤ 0)]
  have hm := mul_le_mul_of_nonneg_left h hK.le
  have heq : pbK v x * r^(-v) = pbK v (k • x) := by
    unfold r pbK
    have hn : (pbL x)^(-v) ≠ 0 := hK.ne'
    rw [Real.div_rpow hM.le hL.le]
    field_simp
  rw [heq] at hm
  have he : (k^2-1) * (pbT x + 1) = 2*(r-1) := by
    unfold r pbT
    field_simp
    unfold pbL
    rw [pbN_smul]
    ring
  linear_combination 2*hm - v * pbK v x * he

private theorem pbSign {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 5) {v : ℝ}
    (hv : v = ((n:ℝ)+2)/2) : 0 < ∫ x : Space n, pbK v x * pbT x := by
  let k : ℝ := 21/20
  have hk : 0 < k := by norm_num [k]
  have hv' : (n:ℝ) < 2*v := by linarith
  have hv1 : 1 ≤ v := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hI := pbI_pos hv'
  have hi := pbK_int hv'
  have hit := pbT_int hi
  have hi' := hi.comp_smul hk.ne'
  have hh := integral_mono ((hi.sub hi').const_mul 2)
    ((hit.add hi).const_mul (v * (k^2-1))) (fun x => pbBern hv1 hk x)
  simp only [Pi.sub_apply, Pi.add_apply, integral_const_mul, integral_sub hi hi',
    integral_add hit hi, pbScale _ hk] at hh
  have hcoef : v * (k^2-1) < 2 * (1 - (k^n)⁻¹) := by
    rw [hv]
    interval_cases n <;> norm_num [k]
  have hp : 0 < v * (k^2-1) := mul_pos (by linarith) (by norm_num [k])
  have hdiff := mul_lt_mul_of_pos_right hcoef hI
  unfold pbI at hdiff
  apply pos_of_mul_pos_right _ hp.le
  linear_combination hh + hdiff

private theorem pbNormal {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 5) {v w : ℝ}
    (hv : v = ((n:ℝ)+2)/2) (hw : 0 < w) (hw' : w ≤ 2) (hw'' : 2*w < (n:ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (h : ℝ) (d : Space n), 0 < h →
      c ≤ (∫ x, pbF v w h d x) ∧ (∫ x, pbF v w h d x) ≤ C ∧
      -C ≤ (∫ x, pbF v w h d x * pbT x) ∧
      (1 ≤ h → (pbD h d / h)^(-w) ≤ c → c ≤ ∫ x, pbF v w h d x * pbT x) := by
  have hv' : (n:ℝ) < 2*v := by linarith
  have hl : (n:ℝ) < 2*(v+w) := by linarith
  have he : (n:ℝ) < 2*(v-1/2) := by linarith
  let m := ∫ x : Space n, pbK v x * pbT x
  have hm : 0 < m := pbSign hn hn' hv
  let A := 48 * pbI n (v-1/2) / m
  have hA : 0 < A := div_pos (mul_pos (by norm_num) (pbI_pos he)) hm
  let M := max 72 (A^2)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0:ℝ)<72) (le_max_left _ _)
  let c := min ((2:ℝ)^(-w) * pbI n (v+w)) (min (m/2) (M^(-w)))
  have hc : 0 < c := lt_min (mul_pos (by positivity) (pbI_pos hl))
    (lt_min (half_pos hm) (Real.rpow_pos_of_pos hM _))
  obtain ⟨C,hC,hB⟩ := pbBound hv' hw hw''
  refine ⟨c,C,hc,hC,?_⟩
  intro h d hh
  obtain ⟨hi,hu⟩ := hB h d hh
  have hit := pbT_int hi
  refine ⟨?_,hu,?_,?_⟩
  · refine le_trans (min_le_left _ _) ?_
    unfold pbI
    rw [← integral_const_mul]
    exact integral_mono ((pbK_int hl).const_mul _) hi (pbF_low v hw hh d)
  · refine le_trans (neg_le_neg hu) ?_
    rw [← integral_neg]
    refine integral_mono hi.neg hit ?_
    intro x
    simp only [Pi.neg_apply]
    nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp (pbT_bd x)).1 (pbF_pos v w hh d x).le]
  · intro hh1 hsmall
    have hd := pbD_pos h d
    have hsmall' : (pbD h d / h)^(-w) ≤ M^(-w) :=
      hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hMD : M ≤ pbD h d := by
      have ht : M ≤ pbD h d / h := by
        by_contra! hlt
        exact (Real.rpow_lt_rpow_of_neg (div_pos hd hh) hlt (neg_lt_zero.mpr hw)).not_ge hsmall'
      exact ht.trans (div_le_self hd.le hh1)
    have hD : 72 ≤ pbD h d := (le_max_left _ _).trans hMD
    have hsq : A ≤ Real.sqrt (pbD h d) := by
      rw [← Real.sqrt_sq hA.le]
      exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hMD)
    have hE : 24 / Real.sqrt (pbD h d) * pbI n (v-1/2) ≤ m/2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr hd)]
      linarith only [(div_le_iff₀ hm).mp hsq]
    have hm' := integral_mono ((pbT_int (pbK_int hv')).sub
      ((pbK_int he).const_mul (24 / Real.sqrt (pbD h d)))) hit
      (fun x => pbMoment_pt v hw hw' hh d x hD)
    simp only [Pi.sub_apply, integral_sub (pbT_int (pbK_int hv')) ((pbK_int he).const_mul _),
      integral_const_mul] at hm'
    refine le_trans ((min_le_right _ _).trans (min_le_left _ _)) (le_trans ?_ hm')
    unfold m at *
    unfold pbI at hE
    linarith only [hE]

private noncomputable def pbC (n : ℕ) : ℝ :=
  ((n:ℝ) * ((n:ℝ)-2))^(((n:ℝ)-2)/4)

private theorem pbC_pos {n : ℕ} (hn : 3 ≤ n) : 0 < pbC n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold pbC
  exact Real.rpow_pos_of_pos (mul_pos (by linarith) (by linarith)) _

private theorem pbQ {n : ℕ} (z y : Space n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {a : ℝ} (ha : a = ((n:ℝ)-2)/2) :
    pairSize z y s t = (pbD (s/t) (s • (z-y)) / (s/t))^(-a) := by
  unfold pairSize pbD pbL
  rw [pbN_dist, ha, neg_div]
  congr 1
  field_simp
  ring

private theorem pbFirst {n : ℕ} (z x : Space n) {s : ℝ} (hs : 0 < s)
    {a : ℝ} (ha : a = ((n:ℝ)-2)/2) :
    bubble z s x = pbC n * (s^a * (pbL (s • (x-z)))^(-a)) := by
  change pbC n * (s / (1 + s^2*squaredDistance x z))^(((n:ℝ)-2)/2) = _
  rw [← ha, ← pbN_dist]
  change pbC n * (s / pbL (s • (x-z)))^a = _
  rw [Real.div_rpow hs.le (pbL_pos _).le, Real.rpow_neg (pbL_pos _).le, div_eq_mul_inv]

private theorem pbSecond {n : ℕ} (z y x : Space n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {a : ℝ} (ha : a = ((n:ℝ)-2)/2) :
    bubble y t x = pbC n * (s^a * pairSize z y s t *
      (pbD (s/t) (s • (z-y)) / pbR (s/t) (s • (z-y)) (s • (x-z)))^a) := by
  let d := s • (z-y)
  let X := s • (x-z)
  let h := s/t
  have hh := div_pos hs ht
  have hD := pbD_pos h d
  have hR := pbR_pos hh d X
  have hr : t / (1+t^2*squaredDistance x y) =
      s * (pbD h d / h)⁻¹ * (pbD h d / pbR h d X) := by
    rw [inv_div]
    have hc : s * (h / pbD h d) * (pbD h d / pbR h d X) = s*h / pbR h d X := by
      field_simp
    rw [hc]
    have hx : X+d = s • (x-y) := by unfold X d; rw [← smul_add]; congr 1; abel
    have hy : 0 < 1+t^2*squaredDistance x y := by
      rw [← pbN_dist]
      exact pbL_pos _
    rw [div_eq_div_iff hy.ne' hR.ne']
    unfold pbR
    rw [hx, pbN_dist]
    unfold h
    field_simp
  change pbC n * (t / (1+t^2*squaredDistance x y))^(((n:ℝ)-2)/2) = _
  rw [← ha, hr, pbQ z y hs ht ha, Real.rpow_neg (div_pos hD hh).le]
  rw [Real.mul_rpow (mul_pos hs (inv_pos.mpr (div_pos hD hh))).le (div_pos hD hR).le,
    Real.mul_rpow hs.le (inv_pos.mpr (div_pos hD hh)).le, Real.inv_rpow (div_pos hD hh).le]

private theorem pbProduct {n : ℕ} (hn : 3 ≤ n) (r : ℝ)
    (z y x : Space n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {a : ℝ} (ha : a = ((n:ℝ)-2)/2) :
    (bubble z s x)^r * bubble y t x =
      s^(a*(r+1)) * ((pbC n)^(r+1) * pairSize z y s t) *
      pbF (a*r) a (s/t) (s • (z-y)) (s • (x-z)) := by
  have hc := pbC_pos hn
  have hl := pbL_pos (s • (x-z))
  rw [pbFirst z x hs ha, pbSecond z y x hs ht ha,
    Real.mul_rpow hc.le (mul_pos (Real.rpow_pos_of_pos hs a)
      (Real.rpow_pos_of_pos hl (-a))).le,
    Real.mul_rpow (Real.rpow_pos_of_pos hs a).le (Real.rpow_pos_of_pos hl (-a)).le,
    ← Real.rpow_mul hs.le, ← Real.rpow_mul hl.le, neg_mul,
    mul_add a, mul_one, Real.rpow_add hs, Real.rpow_add_one hc.ne']
  unfold pbF pbK
  ring

private theorem pbMassId {n : ℕ} (hn : 3 ≤ n) (z y : Space n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {a v p : ℝ}
    (ha : a = ((n:ℝ)-2)/2) (hp : p = criticalPower n) (hv : v = a*p)
    (hap : a*(p+1) = (n:ℝ)) :
    let F := pbF v a (s/t) (s • (z-y))
    let c := (pbC n)^(p+1) * pairSize z y s t
    pairMass z y s t = c * (∫ x, F x) ∧
    pairMoment z y s t = c * (∫ x, F x * pbT x) := by
  intro F c
  have he (x : Space n) :
      Real.rpow (bubble z s x) (criticalPower n) * bubble y t x =
      s^n * c * F (s • (x-z)) := by
    change (bubble z s x)^(criticalPower n) * bubble y t x = _
    rw [← hp, pbProduct hn p z y x hs ht ha, hap, Real.rpow_natCast, ← hv]
  have hd (x : Space n) : dilationCoord z s x = pbT (s • (x-z)) := by
    unfold dilationCoord pbT pbL
    rw [pbN_dist]
  constructor
  · unfold pairMass
    simp_rw [he]
    exact pbShiftScale F hs z c
  · unfold pairMoment
    simp_rw [he, hd, mul_assoc (s^n * c)]
    exact pbShiftScale (fun X => F X * pbT X) hs z c

private theorem pbOverlapId {n : ℕ} (hn : 3 ≤ n) (z y x : Space n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {a p q : ℝ}
    (ha : a = ((n:ℝ)-2)/2) (hp : p = criticalPower n)
    (hap : a*(p+1) = (n:ℝ)) (hpq : p*q = p+1) (ha2 : a*(p-1) = 2) :
    ‖overlap z y s t x‖^q = s^n * ((pbC n)^(p+1) * (pairSize z y s t)^q) *
      pbF (2*q) (a*q) (s/t) (s • (z-y)) (s • (x-z)) := by
  have hc := pbC_pos hn
  have hh := div_pos hs ht
  have hl := pbL_pos (s • (x-z))
  have hD := pbD_pos (s/t) (s • (z-y))
  have hR := pbR_pos hh (s • (z-y)) (s • (x-z))
  have hQ : 0 < pairSize z y s t := by
    rw [pbQ z y hs ht ha]
    exact Real.rpow_pos_of_pos (div_pos hD hh) _
  change ‖(bubble z s x)^(criticalPower n - 1) * bubble y t x‖^q = _
  rw [← hp, pbProduct hn (p-1) z y x hs ht ha, sub_add_cancel, ha2]
  have hF := pbF_pos 2 a hh (s • (z-y)) (s • (x-z))
  have h₁ := Real.rpow_pos_of_pos hs (a*p)
  have h₂ := Real.rpow_pos_of_pos hc p
  have h₃ := mul_pos h₂ hQ
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos h₁ h₃) hF),
    Real.mul_rpow (mul_pos h₁ h₃).le hF.le, Real.mul_rpow h₁.le h₃.le,
    Real.mul_rpow h₂.le hQ.le, ← Real.rpow_mul hs.le, ← Real.rpow_mul hc.le,
    mul_assoc a p q, hpq, hap, Real.rpow_natCast]
  unfold pbF pbK
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hl (-(2:ℝ))).le (Real.rpow_pos_of_pos (div_pos hD hR) a).le,
    ← Real.rpow_mul hl.le, ← Real.rpow_mul (div_pos hD hR).le, neg_mul]

private theorem pbLp {n : ℕ} {q : ℝ} (hq : 0 < q)
    {f : Space n → ℝ} (hf : AEStronglyMeasurable f volume)
    (hpos : 0 < ∫ x, ‖f x‖^q) :
    MemLp f (ENNReal.ofReal q) volume ∧
      lpSize q f = (∫ x, ‖f x‖^q)^(1/q) := by
  have hi : Integrable (fun x => ‖f x‖^q) volume := by
    by_contra h
    exact hpos.ne' (integral_undef h)
  have h₀ : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have htop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : MemLp f (ENNReal.ofReal q) volume := by
    rw [← integrable_norm_rpow_iff hf h₀ htop, ENNReal.toReal_ofReal hq.le]
    exact hi
  refine ⟨hm,?_⟩
  unfold lpSize
  rw [MemLp.eLpNorm_eq_integral_rpow_norm h₀ htop hm, ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hpos.le _), one_div]

private theorem pbDual {n : ℕ} (hn : 3 ≤ n) {a p q : ℝ}
    (ha : a = ((n:ℝ)-2)/2) (hp : p = criticalPower n) (hq : 0 < q)
    (hap : a*(p+1) = (n:ℝ)) (hpq : p*q = p+1) (ha2 : a*(p-1) = 2)
    (ha' : 0 < a) (hq₁ : (n:ℝ) < 2*(2*q)) (hq₂ : 2*(a*q) < (n:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z y : Space n) (s t : ℝ), 0 < s → 0 < t →
      MemLp (overlap z y s t) (ENNReal.ofReal q) volume ∧
      lpSize q (overlap z y s t) ≤ C * pairSize z y s t := by
  obtain ⟨U,hU,hbd⟩ := pbBound hq₁ (mul_pos ha' hq) hq₂
  let c := (pbC n)^(p+1)
  have hc : 0 < c := Real.rpow_pos_of_pos (pbC_pos hn) _
  refine ⟨(c*U)^(1/q), by positivity, ?_⟩
  intro z y s t hs ht
  let F := pbF (2*q) (a*q) (s/t) (s • (z-y))
  let Q := pairSize z y s t
  have hh := div_pos hs ht
  have hQ : 0 < Q := by
    unfold Q
    rw [pbQ z y hs ht ha]
    exact Real.rpow_pos_of_pos (div_pos (pbD_pos _ _) hh) _
  have hQP := Real.rpow_pos_of_pos hQ q
  obtain ⟨hi,hu⟩ := hbd (s/t) (s • (z-y)) hh
  have he : (∫ x, ‖overlap z y s t x‖^q) = c * Q^q * ∫ x, F x := by
    simp_rw [fun x => pbOverlapId hn z y x hs ht ha hp hap hpq ha2]
    exact pbShiftScale F hs z (c*Q^q)
  have hi' : 0 < ∫ x, F x :=
    integral_pos_of_integrable_nonneg_nonzero (pbF_cont _ _ hh _) hi
      (fun x => (pbF_pos _ _ hh _ x).le) (pbF_pos (2*q) (a*q) hh (s • (z-y)) 0).ne'
  have hm : AEStronglyMeasurable (overlap z y s t) volume := by
    let r := criticalPower n - 1
    have heq : overlap z y s t = fun x =>
        s^(a*(r+1)) * ((pbC n)^(r+1) * pairSize z y s t) *
        pbF (a*r) a (s/t) (s • (z-y)) (s • (x-z)) :=
      funext fun x => pbProduct hn r z y x hs ht ha
    rw [heq]
    have hX : Continuous (fun x : Space n => s • (x-z)) := by fun_prop
    apply Continuous.aestronglyMeasurable
    exact continuous_const.mul ((pbF_cont _ _ hh _).comp hX)
  have hpos : 0 < ∫ x, ‖overlap z y s t x‖^q := by
    rw [he]
    exact mul_pos (mul_pos hc hQP) hi'
  obtain ⟨hm',hlp⟩ := pbLp hq hm hpos
  refine ⟨hm',?_⟩
  rw [hlp, he]
  calc
    _ ≤ (c * U * Q^q)^(1/q) := by
      apply Real.rpow_le_rpow (mul_pos (mul_pos hc hQP) hi').le _ (by positivity)
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hc.le) hQP.le
    _ = _ := by
      rw [Real.mul_rpow (mul_pos hc hU).le hQP.le, ← Real.rpow_mul hQ.le,
        mul_one_div_cancel hq.ne', Real.rpow_one]

private theorem pbExponents (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) :
    let a := ((n:ℝ)-2)/2
    let p := criticalPower n
    let q := dualPower n
    0 < a ∧ a ≤ 2 ∧ 2*a < (n:ℝ) ∧ 0 < q ∧ a*(p+1) = (n:ℝ) ∧ p*q = p+1 ∧
    a*(p-1) = 2 ∧ a*p = ((n:ℝ)+2)/2 ∧ (n:ℝ) < 2*(2*q) ∧ 2*(a*q) < (n:ℝ) := by
  interval_cases n <;> norm_num [dualPower, criticalPower]

theorem twoBubbles (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) :
    PairEstimates n := by
  let a := ((n:ℝ)-2)/2
  let p := criticalPower n
  let q := dualPower n
  obtain ⟨ha,ha',ha'',hq,hap,hpq,ha2,hv,hq₁,hq₂⟩ := pbExponents n hn hn'
  obtain ⟨C,hC,hdual⟩ := pbDual hn rfl rfl hq hap hpq ha2 ha hq₁ hq₂
  obtain ⟨c,U,hc,hU,hmain⟩ := pbNormal hn hn' hv ha ha' ha''
  let A := (pbC n)^(p+1)
  have hA : 0 < A := Real.rpow_pos_of_pos (pbC_pos hn) _
  let b := min c (A*c)
  let B := max C (A*U)
  have hb : 0 < b := lt_min hc (mul_pos hA hc)
  have hB : 0 < B := hC.trans_le (le_max_left _ _)
  refine ⟨b,B,hb,hB,?_⟩
  intro z y s t hs ht Q
  have hh := div_pos hs ht
  have he : Q = (pbD (s/t) (s • (z-y)) / (s/t))^(-a) := pbQ z y hs ht rfl
  have hQ : 0 < Q := by
    rw [he]
    exact Real.rpow_pos_of_pos (div_pos (pbD_pos _ _) hh) _
  obtain ⟨hmass,hmom⟩ := pbMassId hn z y hs ht (a := a) (p := p) (v := a*p)
    rfl rfl rfl hap
  obtain ⟨hl,hu,hl',hsign⟩ := hmain (s/t) (s • (z-y)) hh
  obtain ⟨hmem,hsize⟩ := hdual z y s t hs ht
  have hlo (r : ℝ) (h : c ≤ r) : b * Q ≤ A * Q * r := by
    rw [mul_right_comm A]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left h hA.le)) hQ.le
  rw [hmass,hmom]
  refine ⟨hlo _ hl,?_,hmem,hsize.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ.le),?_,?_⟩
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hu hA.le).trans
      (le_max_right _ _)) hQ.le
  · rw [mul_right_comm _ (pairSize z y s t), ← neg_mul]
    apply mul_le_mul_of_nonneg_right _ hQ.le
    refine (neg_le_neg (le_max_right C (A*U))).trans ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left hl' hA.le
  · intro hts hsmall
    apply hlo
    exact hsign ((one_le_div ht).mpr hts) (he.ge.trans (hsmall.trans (min_le_left _ _)))

section ParameterChoice

open Set Filter Topology
variable {n m : ℕ}

private abbrev CP (n : ℕ) := Space n × ℝ
private noncomputable abbrev cU (p : CP n) := bubble p.1 p.2
private noncomputable abbrev cG (p : CP n) := bubbleGradient p.1 p.2
private noncomputable abbrev cT (p : CP n) (b : Space n) (t : ℝ) :=
  tangentMode p.1 p.2 b t
private noncomputable abbrev cA (n : ℕ) : ℝ := ((n : ℝ) - 2) / 2
private noncomputable def cD (p q : CP n) : ℝ :=
  p.2 / q.2 + q.2 / p.2 + p.2 * q.2 * squaredDistance p.1 q.1

private structure CData (n : ℕ) where
  a : 0 < cA n
  p : 1 < criticalPower n
  b : ℝ
  B : ℝ
  C : ℝ
  hb : 0 < b
  hB : 0 < B
  hC : 0 < C
  weak : ∀ p : CP n, 0 < p.2 → HasWeakGradient (cU p) (cG p)
  test : ∀ p : CP n, 0 < p.2 → ∀ v k, HasWeakGradient v k →
    dirichlet (cG p) k = ∫ x, (cU p x) ^ criticalPower n * v x
  mode : ∀ p : CP n, 0 < p.2 → ∀ b t,
    HasWeakGradient (cT p b t) (partialDeriv (cT p b t)) ∧
    (∀ x, |cT p b t x| ≤ C * modeSize b t * cU p x) ∧
    ∀ v k, HasWeakGradient v k →
      dirichlet k (partialDeriv (cT p b t)) = criticalPower n * potential p.1 p.2 v (cT p b t)
  bounds : ∀ p q : CP n, 0 < p.2 → 0 < q.2 →
    b * (cD p q) ^ (-cA n) ≤ dirichlet (cG p) (cG q) ∧
    dirichlet (cG p) (cG q) ≤ B * (cD p q) ^ (-cA n)
  dual : ∀ p : CP n, 0 < p.2 →
    MemLp (fun x => cU p x ^ criticalPower n) (ENNReal.ofReal (dualPower n)) volume

private theorem cDistNN (x y : Space n) : 0 ≤ squaredDistance x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem cDen {s : ℝ} (x y : Space n) : 0 < 1 + s ^ 2 * squaredDistance x y :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (cDistNN x y))

private theorem cUP {p : CP n} (d : CData n) (hs : 0 < p.2) (x : Space n) :
    0 < cU p x := by
  have hn : 0 < (n : ℝ) - 2 := by
    have ha := d.a
    unfold cA at ha
    linarith
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos (by linarith : 0 < (n : ℝ)) hn) _)
    (Real.rpow_pos_of_pos (div_pos hs (cDen _ _)) _)

private theorem cExponent {x k : ℝ} (hx : 0 < x) : x ^ (k - 1) * x = x ^ k := by
  calc
    _ = x ^ (k - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

private theorem cMake (hn : 3 ≤ n) (hp : ProfileEstimates n) (hpairs : PairEstimates n) :
    Nonempty (CData n) := by
  obtain ⟨C, hC, h⟩ := hp
  obtain ⟨b, B, hb, hB, hpair⟩ := hpairs
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < cA n := by unfold cA; linarith
  have hpow : 1 < criticalPower n := by
    unfold criticalPower
    rw [lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 2)]
    linarith
  refine ⟨⟨ha, hpow, b, B, C, hb, hB, hC, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun p hs => (h p.1 _ hs).1
  · exact fun p hs => (h p.1 _ hs).2.2.1
  · intro p hs b t
    have h' := (h p.1 _ hs).2.2.2 b t
    exact ⟨h'.1, h'.2.1, h'.2.2.2.2⟩
  · intro p q hs ht
    rw [(h p.1 _ hs).2.2.1 _ _ (h q.1 _ ht).1]
    have h' := hpair p.1 q.1 _ _ hs ht
    rw [show -cA n = -((n : ℝ) - 2) / 2 by unfold cA; ring]
    exact ⟨h'.1, h'.2.1⟩
  · intro p hs
    have heq : (fun x => cU p x ^ criticalPower n) = overlap p.1 p.1 p.2 p.2 := by
      funext x
      have hpos : 0 < cU p x := by
        unfold cU bubble
        exact mul_pos (Real.rpow_pos_of_pos (by nlinarith) _)
          (Real.rpow_pos_of_pos (div_pos hs (cDen _ _)) _)
      exact (cExponent hpos).symm
    rw [heq]
    exact (hpair p.1 p.1 _ _ hs hs).2.2.1

private theorem cDSymm (p q : CP n) : cD p q = cD q p := by
  have h : squaredDistance p.1 q.1 = squaredDistance q.1 p.1 :=
    Finset.sum_congr rfl fun _ _ => by ring
  unfold cD
  rw [h, add_comm (p.2 / q.2), mul_comm p.2 q.2]

private theorem cDSelf {p : CP n} (hp : 0 < p.2) : cD p p = 2 := by
  simp [cD, squaredDistance, div_self hp.ne', one_add_one_eq_two]

private theorem cDParts {p q : CP n} (hp : 0 < p.2) (hq : 0 < q.2) :
    p.2 / q.2 ≤ cD p q ∧ q.2 / p.2 ≤ cD p q ∧
    p.2 * q.2 * squaredDistance p.1 q.1 ≤ cD p q := by
  have h := mul_nonneg (mul_pos hp hq).le (cDistNN p.1 q.1)
  have h1 := div_pos hp hq
  have h2 := div_pos hq hp
  unfold cD
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem cDP {p q : CP n} (hp : 0 < p.2) (hq : 0 < q.2) : 0 < cD p q :=
  (div_pos hp hq).trans_le (cDParts hp hq).1

private theorem cDistTri (x y z : Space n) :
    squaredDistance x z ≤ 2 * squaredDistance x y + 2 * squaredDistance y z := by
  unfold squaredDistance
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - 2 * y i + z i)]

private theorem cTri {p q r : CP n} (hp : 0 < p.2) (hq : 0 < q.2) (hr : 0 < r.2) :
    cD p r ≤ 6 * cD p q * cD q r := by
  obtain ⟨a,b,c⟩ := cDParts hp hq
  obtain ⟨e,f,g⟩ := cDParts hq hr
  have h := cDP hp hq
  have h1 : p.2 / r.2 ≤ cD p q * cD q r := by
    rw [show p.2 / r.2 = (p.2 / q.2) * (q.2 / r.2) by field_simp]
    exact mul_le_mul a e (by positivity) h.le
  have h2 : r.2 / p.2 ≤ cD p q * cD q r := by
    rw [show r.2 / p.2 = (q.2 / p.2) * (r.2 / q.2) by field_simp]
    exact mul_le_mul b f (by positivity) h.le
  have h3 : p.2 * r.2 * squaredDistance p.1 q.1 ≤ cD p q * cD q r := by
    rw [show p.2 * r.2 * squaredDistance p.1 q.1 =
      p.2 * q.2 * squaredDistance p.1 q.1 * (r.2 / q.2) by field_simp]
    exact mul_le_mul c f (by positivity) h.le
  have h4 : p.2 * r.2 * squaredDistance q.1 r.1 ≤ cD p q * cD q r := by
    rw [show p.2 * r.2 * squaredDistance q.1 r.1 =
      (p.2 / q.2) * (q.2 * r.2 * squaredDistance q.1 r.1) by field_simp]
    exact mul_le_mul a g (mul_nonneg (mul_pos hq hr).le (cDistNN _ _)) h.le
  have h5 := mul_le_mul_of_nonneg_left (cDistTri p.1 q.1 r.1) (mul_pos hp hr).le
  change p.2 / r.2 + r.2 / p.2 + p.2 * r.2 * squaredDistance p.1 r.1 ≤ 6 * cD p q * cD q r
  linarith only [h1,h2,h3,h4,h5]

private theorem cContD {p q : CP n} (hp : 0 < p.2) (hq : 0 < q.2) :
    ContinuousAt (cD p) q := by
  unfold cD squaredDistance
  fun_prop (disch := positivity)

private theorem cFromInteracting {z : Fin m → Space n} {s : Fin m → ℝ}
    {δ L : ℝ} (hs : ∀ i, 0 < s i) (hi : Interacting δ z s)
    (hd : 0 < δ) (hδ : δ * L ≤ 1) (i j : Fin m) (hij : i ≠ j) :
    L ≤ cD (z i, s i) (z j, s j) := by
  have h1 := hs i
  have h2 := hs j
  obtain ⟨a,b,c⟩ := cDParts (p := (z i,s i)) (q := (z j,s j)) h1 h2
  rcases hi i j hij with h | h | h
  · apply le_trans _ b
    change L ≤ s j / s i
    rw [le_div_iff₀ h1]
    apply le_of_mul_le_mul_left _ hd
    nlinarith only [h, mul_le_mul_of_nonneg_right hδ h1.le]
  · apply le_trans _ a
    change L ≤ s i / s j
    rw [le_div_iff₀ h2]
    apply le_of_mul_le_mul_left _ hd
    nlinarith only [h, mul_le_mul_of_nonneg_right hδ h2.le]
  · apply le_trans _ c
    apply le_of_mul_le_mul_left _ hd
    change δ * L ≤ δ * (s i * s j * squaredDistance (z i) (z j))
    linarith only [h, hδ]

private def cBox (P : Fin m → CP n) (R : ℝ) : Set (Fin m → CP n) :=
  {Q | ∀ i, 0 < (Q i).2 ∧ cD (P i) (Q i) ≤ R}

private theorem cClosed {P : Fin m → CP n} {R : ℝ}
    (h : ∀ i, 0 < (P i).2) (hr : 0 < R) : IsClosed (cBox P R) := by
  let F (p q : CP n) := p.2 ^ 2 + q.2 ^ 2 +
    (p.2 * q.2) ^ 2 * squaredDistance p.1 q.1
  have he : cBox P R =
      ⋂ i, {Q : Fin m → CP n | F (P i) (Q i) ≤ R * ((P i).2 * (Q i).2)} := by
    ext Q
    simp only [cBox, Set.mem_setOf_eq, Set.mem_iInter]
    apply forall_congr'
    intro i
    have hp := h i
    have hid (hq : 0 < (Q i).2) :
        F (P i) (Q i) = cD (P i) (Q i) * ((P i).2 * (Q i).2) := by
      unfold F cD
      field_simp
    constructor
    · rintro ⟨hq,hd⟩
      rw [hid hq]
      exact mul_le_mul_of_nonneg_right hd (mul_pos hp hq).le
    · intro hi
      have hpos : 0 < F (P i) (Q i) := by
        have := cDistNN (P i).1 (Q i).1
        unfold F
        positivity
      have hq : 0 < (Q i).2 := by
        by_contra! hneg
        exact (hpos.trans_le hi).not_ge
          (mul_nonpos_of_nonneg_of_nonpos hr.le (mul_nonpos_of_nonneg_of_nonpos hp.le hneg))
      rw [hid hq] at hi
      exact ⟨hq, le_of_mul_le_mul_right hi (mul_pos hp hq)⟩
  rw [he]
  apply isClosed_iInter
  intro i
  apply isClosed_le
  · unfold F squaredDistance
    fun_prop
  · fun_prop

private theorem cBoxBdd {p q : CP n} {R : ℝ} (hp : 0 < p.2) (hq : 0 < q.2)
    (h : cD p q ≤ R) :
    ((fun i => p.1 i - R / p.2), (0 : ℝ)) ≤ q ∧
    q ≤ ((fun i => p.1 i + R / p.2), R * p.2) := by
  obtain ⟨a,b,c⟩ := cDParts hp hq
  have hr := (cDP hp hq).trans_le h
  have hd : squaredDistance p.1 q.1 ≤ (R / p.2) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity : 0 < p.2 ^ 2)]
    calc
      _ = (p.2 / q.2) * (p.2 * q.2 * squaredDistance p.1 q.1) := by field_simp
      _ ≤ R * R := mul_le_mul (a.trans h) (c.trans h)
        (mul_nonneg (mul_pos hp hq).le (cDistNN _ _)) hr.le
      _ = _ := (sq _).symm
  have hi (i : Fin n) : |p.1 i - q.1 i| ≤ R / p.2 := by
    have hi' : (p.1 i - q.1 i) ^ 2 ≤ squaredDistance p.1 q.1 :=
      Finset.single_le_sum (f := fun j => (p.1 j - q.1 j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact le_of_sq_le_sq (by rw [sq_abs]; exact hi'.trans hd) (div_pos hr hp).le
  refine ⟨⟨?_, hq.le⟩, ⟨?_, (div_le_iff₀ hp).mp (b.trans h)⟩⟩
  · intro i
    change p.1 i - R / p.2 ≤ q.1 i
    linarith only [(abs_le.mp (hi i)).2]
  · intro i
    change q.1 i ≤ p.1 i + R / p.2
    linarith only [(abs_le.mp (hi i)).1]

private theorem cCompact {P : Fin m → CP n} {R : ℝ}
    (h : ∀ i, 0 < (P i).2) (hr : 0 < R) : IsCompact (cBox P R) := by
  let l : Fin m → CP n := fun j => (fun i => (P j).1 i - R / (P j).2, 0)
  let u : Fin m → CP n := fun j => (fun i => (P j).1 i + R / (P j).2, R * (P j).2)
  apply (isCompact_Icc (a := l) (b := u)).of_isClosed_subset (cClosed h hr)
  intro Q hQ
  have h' (i) := cBoxBdd (h i) (hQ i).1 (hQ i).2
  exact ⟨fun i => (h' i).1, fun i => (h' i).2⟩

private theorem cInterior {P Q : Fin m → CP n} {R : ℝ}
    (h : ∀ i, 0 < (P i).2) (k : ∀ i, 0 < (Q i).2)
    (hl : ∀ i, cD (P i) (Q i) < R) : cBox P R ∈ 𝓝 Q := by
  change ∀ᶠ T in 𝓝 Q, ∀ i, 0 < (T i).2 ∧ cD (P i) (T i) ≤ R
  rw [Filter.eventually_all]
  intro i
  have he : ContinuousAt (fun T : Fin m → CP n => T i) Q :=
    (continuous_apply i : Continuous (fun T : Fin m → CP n => T i)).continuousAt
  have hd : Tendsto (fun T : Fin m → CP n => cD (P i) (T i)) (𝓝 Q)
      (𝓝 (cD (P i) (Q i))) :=
    (cContD (h i) (k i)).tendsto.comp he.tendsto
  exact (he.snd.eventually (Ioi_mem_nhds (k i))).and
    ((hd.eventually (Iio_mem_nhds (hl i))).mono fun _ ht => le_of_lt ht)

private def cL (g : Space n → Space n) : Prop :=
  ∀ i, MemLp (fun x => g x i) 2 volume

private theorem cLSub {g h : Space n → Space n} (hg : cL g) (hh : cL h) :
    cL (g - h) := fun i => (hg i).sub (hh i)

private theorem cLScale {g : Space n → Space n} (hg : cL g) (r : ℝ) :
    cL (r • g) := fun i => (hg i).const_mul r

private theorem cLSum {s : Finset (Fin m)} {f : Fin m → Space n → Space n}
    (h : ∀ i, cL (f i)) : cL (∑ i ∈ s, f i) := by
  intro j
  simp only [Finset.sum_apply]
  exact memLp_finsetSum _ fun i _ => h i j

private theorem cInt {g h : Space n → Space n} (hg : cL g) (hh : cL h) :
    Integrable (fun x => ∑ j, g x j * h x j) volume :=
  integrable_finsetSum _ fun j _ => (hg j).integrable_mul (hh j)

private theorem cSymm (g h : Space n → Space n) :
    dirichlet g h = dirichlet h g := by
  unfold dirichlet
  simp only [mul_comm]

private theorem cSub {g h k : Space n → Space n} (hg : cL g) (hh : cL h) (hk : cL k) :
    dirichlet (g - h) k = dirichlet g k - dirichlet h k := by
  unfold dirichlet
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  exact integral_sub (cInt hg hk) (cInt hh hk)

private theorem cScale (r : ℝ) (g h : Space n → Space n) :
    dirichlet (r • g) h = r * dirichlet g h := by
  unfold dirichlet
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, integral_const_mul]

private theorem cSum {s : Finset (Fin m)} {f : Fin m → Space n → Space n}
    {k : Space n → Space n} (h : ∀ i, cL (f i)) (hk : cL k) :
    dirichlet (∑ i ∈ s, f i) k = ∑ i ∈ s, dirichlet (f i) k := by
  unfold dirichlet
  simp only [Finset.sum_apply, Finset.sum_mul]
  have hswap (x : Space n) : (∑ j, ∑ i ∈ s, f i x j * k x j) =
      ∑ i ∈ s, ∑ j, f i x j * k x j := Finset.sum_comm
  simp_rw [hswap]
  exact integral_finsetSum _ fun i _ => cInt (h i) hk

private theorem cNN (g : Space n → Space n) : 0 ≤ dirichlet g g :=
  integral_nonneg fun x => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem cSq (g : Space n → Space n) : gradientNorm g ^ 2 = dirichlet g g := by
  unfold gradientNorm
  have he (x : Space n) (j : Fin n) : (g x j) ^ 2 = g x j * g x j := sq _
  simp_rw [he]
  exact Real.sq_sqrt (cNN g)

private theorem cExpand {g h : Space n → Space n} (hg : cL g) (hh : cL h) :
    dirichlet (g - h) (g - h) =
      dirichlet g g - 2 * dirichlet h g + dirichlet h h := by
  rw [cSub hg hh (cLSub hg hh), cSymm g, cSymm h (g - h),
    cSub hg hh hg, cSub hg hh hh, cSymm g h]
  ring

private theorem cSmall {g k : Space n → Space n} {δ : ℝ} (hg : cL g) (hk : cL k)
    (hd : 0 < δ) (h : dirichlet g g ≤ δ ^ 2) :
    |dirichlet g k| ≤ δ * (1 + dirichlet k k) := by
  have hx (r : ℝ) : 0 ≤ dirichlet g g - 2 * (r * dirichlet g k) +
      r * (r * dirichlet k k) := by
    have H := cNN (g - r • k)
    rw [cExpand hg (cLScale hk r), cScale, cScale, cSymm k (r • k),
      cScale, cSymm k g] at H
    exact H
  have hv : 0 ≤ δ ^ 2 * (1 + dirichlet k k) :=
    mul_nonneg (sq_nonneg δ) (add_nonneg zero_le_one (cNN _))
  apply le_of_mul_le_mul_left _ hd
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, abs_le]
  constructor
  · linarith only [hx (-δ), h, hv]
  · linarith only [hx δ, h, hv]

private noncomputable def cRem (g : Space n → Space n) (P : Fin m → CP n) :=
  g - ∑ i, cG (P i)

private noncomputable def cCost (g : Space n → Space n) (P : Fin m → CP n) :=
  dirichlet (cRem g P) (cRem g P)

private theorem cRemEq (g : Space n → Space n) (P : Fin m → CP n) :
    cRem g P = remainderGrad g (fun i => (P i).1) (fun i => (P i).2) := by
  funext x j
  simp only [cRem, remainderGrad, Pi.sub_apply, Finset.sum_apply, cG]

private theorem cErr (g : Space n → Space n) (P : Fin m → CP n) :
    cCost g P = gradientError g (fun i => (P i).1) (fun i => (P i).2) ^ 2 := by
  rw [cCost, ← cSq, cRemEq]
  rfl

private theorem cLG (d : CData n) {p : CP n} (h : 0 < p.2) :
    cL (cG p) := (d.weak p h).2.1

private theorem cRemL (d : CData n) {g : Space n → Space n} {P : Fin m → CP n}
    (hg : cL g) (h : ∀ i, 0 < (P i).2) : cL (cRem g P) :=
  cLSub hg (cLSum fun i => cLG d (h i))

private theorem cTestRem (d : CData n) {g : Space n → Space n} {P : Fin m → CP n}
    {k : Space n → Space n} (hg : cL g) (h : ∀ i, 0 < (P i).2) (hk : cL k) :
    dirichlet (cRem g P) k = dirichlet g k - ∑ i, dirichlet (cG (P i)) k := by
  unfold cRem
  rw [cSub hg (cLSum fun i => cLG d (h i)) hk, cSum (fun i => cLG d (h i)) hk]

private theorem cFar {p q r : CP n} {R T : ℝ} (hp : 0 < p.2) (hq : 0 < q.2)
    (hr : 0 < r.2) (hR : 0 < R) (h : cD q r ≤ R) (hf : 6 * R * T ≤ cD p q) :
    T ≤ cD p r := by
  apply le_of_mul_le_mul_left _ (show 0 < 6 * R by positivity)
  calc
    _ ≤ cD p q := hf
    _ ≤ 6 * cD p r * cD r q := cTri hp hr hq
    _ ≤ 6 * cD p r * R := by
      rw [cDSymm r q]
      exact mul_le_mul_of_nonneg_left h (mul_pos (by norm_num) (cDP hp hr)).le
    _ = _ := by ring

private theorem cInteriorBound (d : CData n) {g : Space n → Space n} {P Q : Fin m → CP n}
    {δ R : ℝ} (hg : cL g) (hP : ∀ i, 0 < (P i).2) (hQ : Q ∈ cBox P R)
    (hd : 0 < δ) (hr : 0 < R)
    (hsep : ∀ i j, i ≠ j → 6 * R * R ≤ cD (P i) (P j))
    (hlim : (m : ℝ) * (d.B * R ^ (-cA n)) + 2 * δ * (1 + d.B * (2 : ℝ) ^ (-cA n))
      < d.b * (2 : ℝ) ^ (-cA n))
    (hp : cCost g P ≤ δ ^ 2) (hq : cCost g Q ≤ δ ^ 2) :
    ∀ i, cD (P i) (Q i) < R := by
  intro i
  by_contra! hbad
  have ht (j) := (hQ j).1
  have hk := cLG d (hP i)
  have H := d.bounds (P i) (P i) (hP i) (hP i)
  rw [cDSelf (hP i)] at H
  have hlo : d.b * (2 : ℝ) ^ (-cA n) ≤ ∑ j, dirichlet (cG (P j)) (cG (P i)) := by
    refine H.1.trans (Finset.single_le_sum
      (f := fun j => dirichlet (cG (P j)) (cG (P i))) ?_ (Finset.mem_univ i))
    intro j _
    exact (mul_nonneg d.hb.le (Real.rpow_nonneg (cDP (hP j) (hP i)).le _)).trans
      (d.bounds _ _ (hP j) (hP i)).1
  have hhi : ∑ j, dirichlet (cG (Q j)) (cG (P i)) ≤ (m : ℝ) * (d.B * R ^ (-cA n)) := by
    calc
      _ ≤ ∑ _j : Fin m, d.B * R ^ (-cA n) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hfar : R ≤ cD (P i) (Q j) := by
          by_cases hij : i = j
          · subst j
            exact hbad
          · exact cFar (hP i) (hP j) (ht j) hr (hQ j).2 (hsep i j hij)
        rw [cSymm]
        exact (d.bounds _ _ (hP i) (ht j)).2.trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr hfar (neg_nonpos.mpr d.a.le)) d.hB.le)
      _ = _ := by simp
  have e1 := cSmall (cRemL d hg hP) hk hd hp
  have e2 := cSmall (cRemL d hg ht) hk hd hq
  rw [cTestRem d hg hP hk] at e1
  rw [cTestRem d hg ht hk] at e2
  linarith only [hlo,hhi,hlim,(abs_le.mp e1).1,(abs_le.mp e2).2,
    mul_le_mul_of_nonneg_left H.2 hd.le]

private theorem cWeightBound (d : CData n) {P Q : Fin m → CP n} {R T ε : ℝ}
    (hP : ∀ i, 0 < (P i).2) (hQ : Q ∈ cBox P R) (hr : 0 < R) (ht : 0 < T)
    (hsep : ∀ i j, i ≠ j → 6 * R * (6 * R * T) ≤ cD (P i) (P j))
    (he : (m : ℝ) * ((m : ℝ) * T ^ (-cA n)) ≤ ε) :
    totalWeight (fun i => (Q i).1) (fun i => (Q i).2) ≤ ε := by
  have hq (i) := (hQ i).1
  unfold totalWeight
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, T ^ (-cA n) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      unfold interactionWeight
      split
      · exact Real.rpow_nonneg ht.le _
      · next hij =>
          have h1 := cFar (hP i) (hP j) (hq j) hr (hQ j).2 (hsep i j hij)
          rw [cDSymm] at h1
          have h2 := cFar (hq j) (hP i) (hq i) hr (hQ i).2 h1
          rw [cDSymm] at h2
          unfold pairSize
          rw [neg_div]
          exact Real.rpow_le_rpow_of_nonpos ht h2 (neg_nonpos.mpr d.a.le)
    _ = (m : ℝ) * ((m : ℝ) * T ^ (-cA n)) := by simp
    _ ≤ _ := he

private theorem cConstants (d : CData n) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R T δ : ℝ, 2 < R ∧ 0 < T ∧ 0 < δ ∧ δ ≤ ε ∧
      δ * (6 * R * R) ≤ 1 ∧ δ * (6 * R * (6 * R * T)) ≤ 1 ∧
      (m : ℝ) * ((m : ℝ) * T ^ (-cA n)) ≤ ε ∧
      (m : ℝ) * (d.B * R ^ (-cA n)) + 2 * δ * (1 + d.B * (2 : ℝ) ^ (-cA n))
        < d.b * (2 : ℝ) ^ (-cA n) := by
  have hb := d.hb
  have h0 : 0 < d.b * (2 : ℝ) ^ (-cA n) := by positivity
  have hp : Tendsto (fun x : ℝ => x ^ (-cA n)) atTop (𝓝 0) :=
    by
      first
      | exact tendsto_rpow_neg_atTop d.a
      | apply tendsto_order.2
        constructor
        · intro y hy
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          exact hy.trans (Real.rpow_pos_of_pos hx _)
        · intro y hy
          filter_upwards [eventually_gt_atTop (y ^ (-cA n)⁻¹)] with x hx
          have hh := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hy _) hx (neg_lt_zero.mpr d.a)
          rw [← Real.rpow_mul hy.le, inv_mul_cancel₀ (neg_ne_zero.mpr d.a.ne'), Real.rpow_one] at hh
          exact hh
  have hT : Tendsto (fun x : ℝ => (m : ℝ) * ((m : ℝ) * x ^ (-cA n))) atTop (𝓝 0) := by
    simpa using (hp.const_mul (m : ℝ)).const_mul (m : ℝ)
  have hR : Tendsto (fun x : ℝ => (m : ℝ) * (d.B * x ^ (-cA n))) atTop (𝓝 0) := by
    simpa using (hp.const_mul d.B).const_mul (m : ℝ)
  obtain ⟨T, ht, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hT.eventually (Iio_mem_nhds hε))).exists
  obtain ⟨R, hr, hsmall⟩ := ((eventually_gt_atTop (2 : ℝ)).and
    (hR.eventually (Iio_mem_nhds h0))).exists
  have hcont : Continuous (fun x : ℝ => (m : ℝ) * (d.B * R ^ (-cA n)) +
      2 * x * (1 + d.B * (2 : ℝ) ^ (-cA n))) := by fun_prop
  have h1 : Continuous (fun x : ℝ => x * (6 * R * R)) := by fun_prop
  have h2 : Continuous (fun x : ℝ => x * (6 * R * (6 * R * T))) := by fun_prop
  have hevent : ∀ᶠ x : ℝ in 𝓝[>] 0, x < ε ∧ x * (6 * R * R) < 1 ∧
      x * (6 * R * (6 * R * T)) < 1 ∧
      (m : ℝ) * (d.B * R ^ (-cA n)) + 2 * x * (1 + d.B * (2 : ℝ) ^ (-cA n))
        < d.b * (2 : ℝ) ^ (-cA n) := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    refine (eventually_lt_nhds hε).and (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · exact (h1.continuousAt (x := 0)).eventually (Iio_mem_nhds (by simp))
    · exact (h2.continuousAt (x := 0)).eventually (Iio_mem_nhds (by simp))
    · exact (hcont.continuousAt (x := 0)).eventually
        (Iio_mem_nhds (by simpa using (show (m : ℝ) * (d.B * R ^ (-cA n)) <
          d.b * (2 : ℝ) ^ (-cA n) from hsmall)))
  obtain ⟨δ, hd, h3, h4, h5, h6⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and hevent).exists
  exact ⟨R,T,δ,hr,ht,hd,h3.le,h4.le,h5.le,le_of_lt he,h6⟩

private theorem cChoose (d : CData n)
    (continuity : ∀ (u : Space n → ℝ) g, HasWeakGradient u g → ∀ P : Fin m → CP n,
      (∀ i, 0 < (P i).2) → ContinuousAt (cCost g) P)
    (stationary : ∀ (u : Space n → ℝ) g, HasWeakGradient u g → ∀ P : Fin m → CP n,
      (∀ i, 0 < (P i).2) → IsLocalMin (cCost g) P →
        ∀ i, NormalAt (P i).1 (P i).2 (cRem g P)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
      ∀ (z : Fin m → Space n) (s : Fin m → ℝ), (∀ i, 0 < s i) →
        Interacting δ z s → gradientError g z s ≤ δ →
        ∃ (y : Fin m → Space n) (t : Fin m → ℝ), (∀ i, 0 < t i) ∧
          gradientError g y t ≤ ε ∧ totalWeight y t ≤ ε ∧
          ∀ i, NormalAt (y i) (t i) (remainderGrad g y t) := by
  intro ε hε
  obtain ⟨R,T,δ,hR,hT,hd,hδε,h1,h2,h3,h4⟩ := cConstants d m hε
  have hr : 0 < R := by linarith
  refine ⟨δ, hd, ?_⟩
  intro u g hu z s hs hi he
  let P : Fin m → CP n := fun i => (z i, s i)
  have hP : ∀ i, 0 < (P i).2 := hs
  have hin : P ∈ cBox P R := fun i => ⟨hP i, (cDSelf (hP i)).le.trans hR.le⟩
  obtain ⟨Q,hQ,hmin⟩ := (cCompact hP hr).exists_isMinOn ⟨P, hin⟩
    (f := cCost g) (fun Q hQ => (continuity u g hu Q fun i => (hQ i).1).continuousWithinAt)
  have hq (i) := (hQ i).1
  have hp : cCost g P ≤ δ ^ 2 := by
    rw [cErr]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  have hcost : cCost g Q ≤ δ ^ 2 := (hmin hin).trans hp
  have hint := cInteriorBound d hu.2.1 hP hQ hd hr (cFromInteracting hs hi hd h1) h4 hp hcost
  have hstat := stationary u g hu Q hq (hmin.isLocalMin (cInterior hP hq hint))
  rw [cRemEq] at hstat
  refine ⟨fun i => (Q i).1, fun i => (Q i).2, hq, ?_,
    cWeightBound d hP hQ hr hT (cFromInteracting hs hi hd h2) h3, hstat⟩
  rw [cErr] at hcost
  exact (le_of_sq_le_sq hcost hd.le).trans hδε

private theorem cRatio (d : CData n) {p q : CP n} (hp : 0 < p.2)
    (hq : 0 < q.2) (h : cD p q ≤ 3) (x : Space n) :
    cU q x ≤ (9 : ℝ) ^ cA n * cU p x := by
  obtain ⟨e,f,g⟩ := cDParts hp hq
  have h1 : q.2 ≤ 3 * p.2 := (div_le_iff₀ hp).mp (f.trans h)
  have h2 : p.2 ≤ 3 * q.2 := (div_le_iff₀ hq).mp (e.trans h)
  have h3 := mul_le_mul_of_nonneg_left (cDistTri x q.1 p.1)
    (show 0 ≤ q.2 * p.2 ^ 2 by positivity)
  have h4 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ q.2 * p.2 * squaredDistance x q.1 from
      mul_nonneg (mul_pos hq hp).le (cDistNN _ _))
  have h5 := mul_le_mul_of_nonneg_left (g.trans h) hp.le
  have h6 := mul_nonneg (show 0 ≤ p.2 * q.2 ^ 2 by positivity) (cDistNN x q.1)
  have hsym : squaredDistance q.1 p.1 = squaredDistance p.1 q.1 :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hsym] at h3
  have hratio : q.2 / (1 + q.2 ^ 2 * squaredDistance x q.1) ≤
      9 * (p.2 / (1 + p.2 ^ 2 * squaredDistance x p.1)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (cDen _ _) (cDen _ _)]
    linarith only [h1,h3,h4,h5,h6]
  have hpow := Real.rpow_le_rpow (div_pos hq (cDen _ _)).le hratio d.a.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) (div_pos hp (cDen _ _)).le] at hpow
  have hn : 0 < (n : ℝ) - 2 := by
    have ha := d.a
    unfold cA at ha
    linarith
  unfold cU bubble
  rw [mul_left_comm ((9 : ℝ) ^ cA n)]
  exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by positivity) _)

private theorem cUCont (d : CData n) {p : CP n} (hp : 0 < p.2) (x : Space n) :
    ContinuousAt (fun q => cU q x) p := by
  let K := Real.rpow ((n : ℝ) * ((n : ℝ) - 2)) (((n : ℝ) - 2) / 4)
  have hk : ContinuousAt (fun _ : CP n => K) p := continuousAt_const
  have hc : ContinuousAt (fun q : CP n => q.2 / (1 + q.2 ^ 2 * squaredDistance x q.1)) p := by
    have h := cDen (s := p.2) x p.1
    unfold squaredDistance at h ⊢
    fun_prop (disch := positivity)
  exact hk.mul (hc.rpow_const (p := cA n) (Or.inr d.a.le))

private theorem cUx (d : CData n) {p : CP n} (hp : 0 < p.2) :
    Continuous (cU p) := by
  let K := Real.rpow ((n : ℝ) * ((n : ℝ) - 2)) (((n : ℝ) - 2) / 4)
  have hk : Continuous (fun _ : Space n => K) := continuous_const
  have hc : Continuous (fun x => p.2 / (1 + p.2 ^ 2 * squaredDistance x p.1)) := by
    have hden : Continuous (fun x => 1 + p.2 ^ 2 * squaredDistance x p.1) := by
      unfold squaredDistance
      fun_prop
    exact continuous_const.div hden (fun x => (cDen x p.1).ne')
  have hpow : Continuous (fun x => (p.2 / (1 + p.2 ^ 2 * squaredDistance x p.1)) ^ cA n) :=
    hc.rpow_const (fun _ => Or.inr d.a.le)
  exact hk.mul hpow

private theorem cProdInt (d : CData n) {p : CP n} (hp : 0 < p.2)
    {u : Space n → ℝ} {g : Space n → Space n} (hu : HasWeakGradient u g) :
    Integrable (fun x => cU p x ^ criticalPower n * u x) volume := by
  have hk := d.p
  have hk' : 0 < criticalPower n := by linarith
  have hconj : (dualPower n).HolderConjugate (criticalPower n + 1) := by
    unfold dualPower
    rw [Real.holderConjugate_iff]
    constructor
    · rw [lt_div_iff₀ hk']
      linarith
    · field_simp
      <;> ring
  letI := hconj.ennrealOfReal
  exact (d.dual p hp).integrable_mul hu.1

private theorem cNear {α : Type*} [TopologicalSpace α] {P : α → CP n} {a : α}
    (hc : ContinuousAt P a) (hp : 0 < (P a).2) :
    ∀ᶠ r in 𝓝 a, 0 < (P r).2 ∧ cD (P a) (P r) ≤ 3 := by
  have hf := (cContD hp hp).comp hc
  exact (hc.snd.eventually (Ioi_mem_nhds hp)).and
    ((hf.eventually (Iio_mem_nhds (show cD (P a) (P a) < 3 by rw [cDSelf hp]; norm_num))).mono
      fun _ hx => le_of_lt hx)

private theorem cContinuousJ (d : CData n) {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {P : α → CP n} {a : α}
    (hc : ContinuousAt P a) (hp : 0 < (P a).2)
    {v : α → Space n → ℝ} {k : α → Space n → Space n}
    (hw : HasWeakGradient (v a) (k a))
    (hv : ∀ x, ContinuousAt (fun r => v r x) a)
    (hdom : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r in 𝓝 a,
      HasWeakGradient (v r) (k r) ∧ ∀ x, |v r x| ≤ M * |v a x|) :
    ContinuousAt (fun r => dirichlet (cG (P r)) (k r)) a := by
  obtain ⟨M,hM,hb⟩ := hdom
  let K := (9 : ℝ) ^ cA n
  let F := fun (r : α) (x : Space n) => cU (P r) x ^ criticalPower n * v r x
  have hd := (cNear hc hp).and hb
  have hK : 0 < K := by unfold K; positivity
  have heq : (fun r => dirichlet (cG (P r)) (k r)) =ᶠ[𝓝 a]
      fun r => ∫ x, F r x := by
    filter_upwards [hd] with r hr
    exact d.test _ hr.1.1 _ _ hr.2.1
  rw [ContinuousAt]
  simp only [d.test _ hp _ _ hw]
  apply Filter.Tendsto.congr' heq.symm
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => (K ^ criticalPower n * M) * ‖F a x‖)
  · filter_upwards [hd] with r hr
    exact (cProdInt d hr.1.1 hr.2.1).aestronglyMeasurable
  · filter_upwards [hd] with r hr
    refine Filter.Eventually.of_forall fun x => ?_
    have hu := cUP d hp x
    have hu' := cUP d hr.1.1 x
    have hb' := Real.rpow_le_rpow hu'.le
      (cRatio d hp hr.1.1 hr.1.2 x) (zero_le_one.trans d.p.le)
    rw [Real.mul_rpow hK.le hu.le] at hb'
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu (criticalPower n)),
      abs_of_pos (Real.rpow_pos_of_pos hu' (criticalPower n))]
    exact (mul_le_mul hb' (hr.2.2 x) (abs_nonneg _) (by positivity)).trans_eq (by unfold K; ring)
  · exact (cProdInt d hp hw).norm.const_mul _
  · refine Filter.Eventually.of_forall fun x => ?_
    have hU : ContinuousAt (fun r => cU (P r) x) a := (cUCont d hp x).comp hc
    exact (hU.rpow_const (Or.inl (cUP d hp x).ne')).mul (hv x)

private theorem cFS {α : Type*} [TopologicalSpace α] {a : α}
    {f : Fin m → α → ℝ} (s : Finset (Fin m)) (h : ∀ i, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) a := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem cContinuous (d : CData n) (u : Space n → ℝ) (g : Space n → Space n)
    (hu : HasWeakGradient u g) (P : Fin m → CP n) (hp : ∀ i, 0 < (P i).2) :
    ContinuousAt (cCost g) P := by
  have hg : cL g := hu.2.1
  have hc (i) : ContinuousAt (fun Q : Fin m → CP n => Q i) P :=
    (continuous_apply i : Continuous (fun Q : Fin m → CP n => Q i)).continuousAt
  have ha (i) : ContinuousAt (fun Q : Fin m → CP n => dirichlet (cG (Q i)) g) P := by
    refine cContinuousJ d (hc i) (hp i) (v := fun _ => u) (k := fun _ => g)
      hu (fun _ => continuousAt_const) ⟨1, zero_le_one, ?_⟩
    exact Filter.Eventually.of_forall fun _ => ⟨hu, fun _ => by simp⟩
  have hb (i j) : ContinuousAt (fun Q : Fin m → CP n =>
      dirichlet (cG (Q j)) (cG (Q i))) P := by
    refine cContinuousJ d (hc j) (hp j) (v := fun Q => cU (Q i)) (k := fun Q => cG (Q i))
      (d.weak _ (hp i)) (fun x => (cUCont d (hp i) x).tendsto.comp (hc i).tendsto)
      ⟨(9 : ℝ) ^ cA n, by positivity, ?_⟩
    filter_upwards [cNear (hc i) (hp i)] with Q hQ
    refine ⟨d.weak _ hQ.1, fun x => ?_⟩
    rw [abs_of_pos (cUP d hQ.1 x), abs_of_pos (cUP d (hp i) x)]
    exact cRatio d (hp i) hQ.1 hQ.2 x
  let f (Q : Fin m → CP n) := dirichlet g g - 2 * (∑ i, dirichlet (cG (Q i)) g) +
    ∑ i, ∑ j, dirichlet (cG (Q j)) (cG (Q i))
  have hf : ContinuousAt f P := by
    have h1 : ContinuousAt (fun Q : Fin m → CP n => ∑ i, dirichlet (cG (Q i)) g) P :=
      cFS (f := fun i (Q : Fin m → CP n) => dirichlet (cG (Q i)) g) Finset.univ ha
    have h2 : ContinuousAt (fun Q : Fin m → CP n =>
        ∑ i, ∑ j, dirichlet (cG (Q j)) (cG (Q i))) P :=
      cFS (f := fun i (Q : Fin m → CP n) => ∑ j, dirichlet (cG (Q j)) (cG (Q i)))
        Finset.univ fun i => cFS (f := fun j (Q : Fin m → CP n) =>
          dirichlet (cG (Q j)) (cG (Q i))) Finset.univ (hb i)
    exact (continuousAt_const.sub (continuousAt_const.mul h1)).add h2
  apply hf.congr_of_eventuallyEq
  have hpos : ∀ᶠ Q : Fin m → CP n in 𝓝 P, ∀ i, 0 < (Q i).2 :=
    Filter.eventually_all.mpr fun i => (hc i).snd.eventually (Ioi_mem_nhds (hp i))
  filter_upwards [hpos] with Q hQ
  have hL (i) := cLG d (hQ i)
  unfold cCost cRem f
  rw [cExpand hg (cLSum hL), cSum hL hg, cSum hL (cLSum hL)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [cSymm, cSum hL (hL i)]

private noncomputable def cLine (p : CP n) (v : Space n) (l r : ℝ) : CP n :=
  (fun i => p.1 i + r * v i, p.2 + r * l)

private theorem cLineZero (p : CP n) (v : Space n) (l : ℝ) : cLine p v l 0 = p := by
  simp [cLine]

private theorem cLineCont (p : CP n) (v : Space n) (l : ℝ) : Continuous (cLine p v l) := by
  unfold cLine
  fun_prop

private noncomputable def cVel (q : CP n) (v : Space n) (l : ℝ) :=
  cT q (fun i => q.2 * v i) (-l / q.2)

private noncomputable def cDot (x z v : Space n) := ∑ i, v i * (x i - z i)

private theorem cDerDist (p : CP n) (v : Space n) (l r : ℝ) (x : Space n) :
    HasDerivAt (fun t => squaredDistance x (cLine p v l t).1)
      (-2 * cDot x (cLine p v l r).1 v) r := by
  unfold squaredDistance cDot
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hi : HasDerivAt (fun t : ℝ => x i - (p.1 i + t * v i)) (-v i) r := by
    simpa using (((hasDerivAt_id' r).mul_const (v i)).const_add (p.1 i)).const_sub (x i)
  refine (hi.fun_pow 2).congr_deriv ?_
  norm_num [cLine] <;> ring

private theorem cVelId (q : CP n) (v : Space n) (l : ℝ) (x : Space n) :
    cVel q v l x = cU q x *
      (2 * q.2 ^ 2 * cDot x q.1 v / (1 + q.2 ^ 2 * squaredDistance x q.1) +
      -l / q.2 * ((q.2 ^ 2 * squaredDistance x q.1 - 1) /
        (1 + q.2 ^ 2 * squaredDistance x q.1))) := by
  unfold cVel cT tangentMode dilationCoord cU cDot
  rw [Finset.mul_sum, Finset.sum_div]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem cDerFraction {s : ℝ} (hs : 0 < s) (u w l : ℝ) (h : 0 < 1 + s ^ 2 * u) :
    (l * (1 + s ^ 2 * u) -
      s * ((2 * s * l) * u + s ^ 2 * (-2 * w))) / (1 + s ^ 2 * u) ^ 2 =
    s / (1 + s ^ 2 * u) *
      (2 * s ^ 2 * w / (1 + s ^ 2 * u) +
       -l / s * ((s ^ 2 * u - 1) / (1 + s ^ 2 * u))) := by
  field_simp
  <;> ring

private theorem cDerPower {f : ℝ → ℝ} {r y : ℝ}
    (hf : HasDerivAt f (f r * y) r) (h : 0 < f r) (a : ℝ) :
    HasDerivAt (fun t => f t ^ a) (a * (f r ^ a * y)) r := by
  convert hf.rpow_const (p := a) (Or.inl h.ne') using 1
  linear_combination -a * y * cExponent (k := a) h

set_option maxHeartbeats 800000 in
private theorem cDerBubble (p : CP n) (v : Space n) (l r : ℝ)
    (hs : 0 < (cLine p v l r).2) (x : Space n) :
    HasDerivAt (fun t => cU (cLine p v l t) x)
      (cA n * cVel (cLine p v l r) v l x) r := by
  let P := cLine p v l
  let s := fun t => (P t).2
  let D := fun t => squaredDistance x (P t).1
  let f := fun t => s t / (1 + s t ^ 2 * D t)
  let w := cDot x (P r).1 v
  let y := 2 * s r ^ 2 * w / (1 + s r ^ 2 * D r) +
    -l / s r * ((s r ^ 2 * D r - 1) / (1 + s r ^ 2 * D r))
  have hden : 0 < 1 + s r ^ 2 * D r := cDen _ _
  have hD : HasDerivAt D (-2 * w) r := cDerDist p v l r x
  have hS : HasDerivAt s l r := by
    simpa [s, P, cLine] using ((hasDerivAt_id' r).mul_const l).const_add p.2
  have hS2 : HasDerivAt (fun t => s t ^ 2) (2 * s r * l) r := by
    exact (hS.fun_pow 2).congr_deriv (by norm_num)
  have hf : HasDerivAt f (f r * y) r := by
    change HasDerivAt f (s r / (1 + s r ^ 2 * D r) * _) r
    unfold y
    rw [← cDerFraction (s := s r) hs (D r) w l hden]
    exact hS.div (((hS2.mul hD).const_add 1)) hden.ne'
  have hf' := cDerPower hf (div_pos hs hden) (cA n)
  let k := Real.rpow ((n : ℝ) * ((n : ℝ) - 2)) (((n : ℝ) - 2) / 4)
  rw [cVelId]
  change HasDerivAt (fun t => k * f t ^ cA n) (cA n * (k * f r ^ cA n * y)) r
  refine (hf'.const_mul k).congr_deriv ?_
  ring

private theorem cDerIntegrand (d : CData n) (p : CP n) (v : Space n) (l r : ℝ)
    (hs : 0 < (cLine p v l r).2) (x : Space n) (k a : ℝ) :
    HasDerivAt (fun t => cU (cLine p v l t) x ^ k * a)
      (cA n * k * (cU (cLine p v l r) x ^ (k - 1) * a * cVel (cLine p v l r) v l x)) r := by
  have h := cDerBubble p v l r hs x
  refine ((h.rpow_const (p := k) (Or.inl (cUP d hs x).ne')).mul_const a).congr_deriv ?_
  ring

private theorem cDerBound (d : CData n) {p q : CP n} (hp : 0 < p.2) (hq : 0 < q.2)
    (hne : cD p q ≤ 3) {v : Space n} {l M k : ℝ}
    (hm : modeSize (fun i => q.2 * v i) (-l / q.2) ≤ M)
    (hk : 0 < k) (x : Space n) (a : ℝ) :
    ‖cA n * k * (cU q x ^ (k - 1) * a * cVel q v l x)‖ ≤
    (cA n * k * (d.C * M) * ((9 : ℝ) ^ cA n) ^ k) * ‖cU p x ^ k * a‖ := by
  have hu := cUP d hp x
  have hu' := cUP d hq x
  have hb : |cVel q v l x| ≤ d.C * M * cU q x :=
    ((d.mode q hq _ _).2.1 x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm d.hC.le) hu'.le)
  have hK : 0 < (9 : ℝ) ^ cA n := by positivity
  have hpow := Real.rpow_le_rpow hu'.le (cRatio d hp hq hne x) hk.le
  rw [Real.mul_rpow hK.le hu.le] at hpow
  have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans hm
  have ha := d.a
  have hC := d.hC
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos ha, abs_of_pos hk,
    abs_of_pos (Real.rpow_pos_of_pos hu' (k - 1)), abs_of_pos (Real.rpow_pos_of_pos hu k)]
  calc
    _ ≤ cA n * k * (cU q x ^ (k - 1) * |a| * (d.C * M * cU q x)) := by
      gcongr
    _ = (cA n * k * (d.C * M) * |a|) * (cU q x ^ (k - 1) * cU q x) := by ring
    _ ≤ (cA n * k * (d.C * M) * |a|) * (((9 : ℝ) ^ cA n) ^ k * cU p x ^ k) := by
      rw [cExponent hu']
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

private theorem cDerInt (d : CData n) {p : CP n} (hp : 0 < p.2) (v : Space n) (l : ℝ)
    {k : ℝ} (hk : 0 < k) (u : Space n → ℝ) (hu : AEStronglyMeasurable u volume)
    (hi : Integrable (fun x => cU p x ^ k * u x) volume) :
    HasDerivAt (fun r => ∫ x, cU (cLine p v l r) x ^ k * u x)
      (cA n * k * ∫ x, cU p x ^ (k - 1) * u x * cVel p v l x) 0 := by
  let P := cLine p v l
  let F := fun r x => cU (P r) x ^ k * u x
  let G := fun r x => cA n * k * (cU (P r) x ^ (k - 1) * u x * cVel (P r) v l x)
  have hz : P 0 = p := cLineZero _ _ _
  have hp0 : 0 < (P 0).2 := by rw [hz]; exact hp
  let N := fun r => modeSize (fun i => (P r).2 * v i) (-l / (P r).2)
  have hc : ContinuousAt P 0 := (cLineCont _ _ _).continuousAt
  have hN : ContinuousAt N 0 := by
    unfold N modeSize
    fun_prop (disch := positivity)
  let M := N 0 + 1
  let s := {r : ℝ | (0 < (P r).2 ∧ cD p (P r) ≤ 3) ∧ N r < M}
  have hs : s ∈ 𝓝 (0 : ℝ) := by
    have hn := cNear hc hp0
    rw [hz] at hn
    exact hn.and (hN.eventually (Iio_mem_nhds (show N 0 < M by unfold M; linarith)))
  let B := fun x => (cA n * k * (d.C * M) * ((9 : ℝ) ^ cA n) ^ k) * ‖cU p x ^ k * u x‖
  have hB : Integrable B volume := hi.norm.const_mul _
  have hF : ∀ᶠ r in 𝓝 (0 : ℝ), AEStronglyMeasurable (F r) volume := by
    filter_upwards [hs] with r hr
    have h : Continuous (fun x => cU (P r) x ^ k) :=
      (cUx d hr.1.1).rpow_const (fun x => Or.inl (cUP d hr.1.1 x).ne')
    exact h.aestronglyMeasurable.mul hu
  have hI : Integrable (F 0) volume := by unfold F; rw [hz]; exact hi
  have hG : AEStronglyMeasurable (G 0) volume := by
    have h : Continuous (fun x => cU (P 0) x ^ (k - 1)) :=
      (cUx d hp0).rpow_const (fun x => Or.inl (cUP d hp0 x).ne')
    have ht : AEStronglyMeasurable (cVel (P 0) v l) volume := (d.mode _ hp0 _ _).1.1.1
    exact (((h.aestronglyMeasurable.mul hu).mul ht).const_mul _)
  have hb : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ r ∈ s, ‖G r x‖ ≤ B x :=
    Filter.Eventually.of_forall fun x r hr => cDerBound d hp hr.1.1 hr.1.2 hr.2.le hk x (u x)
  have hd : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ r ∈ s,
      HasDerivAt (fun t => F t x) (G r x) r :=
    Filter.Eventually.of_forall fun x r hr => cDerIntegrand d p v l r hr.1.1 x k (u x)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF hI hG hb hB hd).2
  unfold G at h
  rw [hz, integral_const_mul] at h
  exact h

private theorem cDerFixed (d : CData n) {p : CP n} (hp : 0 < p.2) (v : Space n) (l : ℝ)
    {u : Space n → ℝ} {g : Space n → Space n} (hu : HasWeakGradient u g) :
    HasDerivAt (fun r => dirichlet (cG (cLine p v l r)) g)
      (cA n * dirichlet g (partialDeriv (cVel p v l))) 0 := by
  have h := cDerInt d hp v l (zero_lt_one.trans d.p) u hu.1.1 (cProdInt d hp hu)
  rw [show dirichlet g (partialDeriv (cVel p v l)) =
    criticalPower n * potential p.1 p.2 u (cVel p v l) from (d.mode p hp _ _).2.2 u g hu,
    ← mul_assoc]
  apply h.congr_of_eventuallyEq
  have h0 : 0 < (cLine p v l 0).2 := by rw [cLineZero]; exact hp
  filter_upwards [((cLineCont p v l).continuousAt (x := 0)).snd.eventually
    (Ioi_mem_nhds h0)] with r hr
  exact d.test _ hr u g hu

private theorem cPV (d : CData n) {p : CP n} (hp : 0 < p.2) (v : Space n) (l : ℝ) :
    dirichlet (cG p) (partialDeriv (cVel p v l)) = 0 := by
  have ht : HasWeakGradient (cVel p v l) (partialDeriv (cVel p v l)) :=
    (d.mode _ hp _ _).1
  have he : potential p.1 p.2 (cU p) (cVel p v l) =
      dirichlet (cG p) (partialDeriv (cVel p v l)) := by
    rw [d.test _ hp _ _ ht]
    unfold potential
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x =>
      congrArg (fun y => y * cVel p v l x) (cExponent (k := criticalPower n) (cUP d hp x))
  have hf : dirichlet (cG p) (partialDeriv (cVel p v l)) =
      criticalPower n * potential p.1 p.2 (cU p) (cVel p v l) :=
    (d.mode p hp _ _).2.2 _ _ (d.weak _ hp)
  rw [he] at hf
  apply (mul_eq_zero.mp (show (criticalPower n - 1) *
      dirichlet (cG p) (partialDeriv (cVel p v l)) = 0 by linarith only [hf])).resolve_left
  exact (sub_pos.mpr d.p).ne'

private theorem cDerSelf (d : CData n) {p : CP n} (hp : 0 < p.2) (v : Space n) (l : ℝ) :
    HasDerivAt (fun r => dirichlet (cG (cLine p v l r)) (cG (cLine p v l r))) 0 0 := by
  have hk : 0 < criticalPower n + 1 := by linarith [d.p]
  have he (q : CP n) (hq : 0 < q.2) (x : Space n) :
      cU q x ^ (criticalPower n + 1) * 1 = cU q x ^ criticalPower n * cU q x := by
    rw [mul_one, Real.rpow_add (cUP d hq x), Real.rpow_one]
  have hi : Integrable (fun x => cU p x ^ (criticalPower n + 1) * 1) volume := by
    simp_rw [he p hp]
    exact cProdInt d hp (d.weak _ hp)
  have h := cDerInt d hp v l hk (fun _ => 1) aestronglyMeasurable_const hi
  have ht : HasWeakGradient (cVel p v l) (partialDeriv (cVel p v l)) :=
    (d.mode p hp _ _).1
  simp only [add_sub_cancel_right, mul_one] at h
  rw [← d.test _ hp _ _ ht, cPV d hp, mul_zero] at h
  apply h.congr_of_eventuallyEq
  have h0 : 0 < (cLine p v l 0).2 := by rw [cLineZero]; exact hp
  filter_upwards [((cLineCont p v l).continuousAt (x := 0)).snd.eventually
    (Ioi_mem_nhds h0)] with r hr
  rw [d.test _ hr _ _ (d.weak _ hr)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simpa only [mul_one] using (he _ hr x).symm)

private noncomputable def cPath (P : Fin m → CP n) (i : Fin m) (v : Space n) (l r : ℝ) :
    Fin m → CP n := fun j => if j = i then cLine (P i) v l r else P j

private theorem cSplit (P : Fin m → CP n) (i : Fin m) (v : Space n) (l r : ℝ) :
    ∑ j, cG (cPath P i v l r j) =
      (∑ j ∈ Finset.univ.erase i, cG (P j)) + cG (cLine (P i) v l r) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp [cPath, (Finset.mem_erase.mp hj).1]
  · simp [cPath]

private theorem cStationary (d : CData n) (u : Space n → ℝ) (g : Space n → Space n)
    (hu : HasWeakGradient u g) (P : Fin m → CP n) (hp : ∀ i, 0 < (P i).2)
    (hmin : IsLocalMin (cCost g) P) :
    ∀ i, NormalAt (P i).1 (P i).2 (cRem g P) := by
  intro i b t
  have hs := hp i
  let v := fun j => b j / (P i).2
  let l := -(t * (P i).2)
  let V := partialDeriv (cVel (P i) v l)
  let F := cPath P i v l
  let A := Finset.univ.erase i
  let k := g - ∑ j ∈ A, cG (P j)
  have hV : cL V := (d.mode _ hs _ _).1.2.1
  have hg : cL g := hu.2.1
  have hj (j) := cLG d (hp j)
  have hk : cL k := cLSub hg (cLSum hj)
  have hz : F 0 = P := by
    funext j
    by_cases h : j = i
    · subst j
      simp [F,cPath,cLineZero]
    · simp [F,cPath,h]
  have hc : ContinuousAt F 0 := by
    apply continuousAt_pi.mpr
    intro j
    by_cases h : j = i
    · subst j
      simpa only [F,cPath,if_true] using (cLineCont (P i) v l).continuousAt (x := 0)
    · simp only [F,cPath,if_neg h]
      exact continuousAt_const
  have hlocal : IsLocalMin (fun r => cCost g (F r)) 0 := by
    have hh : ∀ᶠ Q in 𝓝 P, cCost g P ≤ cCost g Q := hmin
    change ∀ᶠ r in 𝓝 (0 : ℝ), cCost g (F 0) ≤ cCost g (F r)
    rw [hz]
    have ht : Tendsto F (𝓝 0) (𝓝 P) := by rw [← hz]; exact hc
    exact ht.eventually hh
  let G := fun r => cG (cLine (P i) v l r)
  have h0 : 0 < (cLine (P i) v l 0).2 := by rw [cLineZero]; exact hs
  have hpos : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < (cLine (P i) v l r).2 :=
    ((cLineCont (P i) v l).continuousAt (x := 0)).snd.eventually (Ioi_mem_nhds h0)
  have hrem (r) : cRem g (F r) = k - G r := by
    unfold cRem F k G A
    rw [cSplit, sub_add_eq_sub_sub]
  have hd : HasDerivAt (fun r => dirichlet (G r) k) (cA n * dirichlet k V) 0 := by
    have hsum : HasDerivAt (fun r => ∑ j ∈ A, dirichlet (G r) (cG (P j)))
        (∑ j ∈ A, cA n * dirichlet (cG (P j)) V) 0 := by
      apply HasDerivAt.fun_sum
      intro j _
      exact cDerFixed d hs v l (d.weak _ (hp j))
    unfold k
    rw [cSub hg (cLSum hj) hV, cSum hj hV, mul_sub, Finset.mul_sum]
    apply ((cDerFixed d hs v l hu).sub hsum).congr_of_eventuallyEq
    filter_upwards [hpos] with r hr
    change dirichlet (G r) (g - ∑ j ∈ A, cG (P j)) =
      dirichlet (G r) g - ∑ j ∈ A, dirichlet (G r) (cG (P j))
    rw [cSymm, cSub hg (cLSum hj) (cLG d hr), cSum hj (cLG d hr), cSymm g]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => cSymm _ _
  have hd' : HasDerivAt (fun r => cCost g (F r))
      (0 - 2 * (cA n * dirichlet k V) + 0) 0 := by
    apply (((hasDerivAt_const (0 : ℝ) (dirichlet k k)).sub (hd.const_mul 2)).add
      (cDerSelf d hs v l)).congr_of_eventuallyEq
    filter_upwards [hpos] with r hr
    unfold cCost
    rw [hrem]
    exact cExpand hk (cLG d hr)
  have hzero := hlocal.hasDerivAt_eq_zero hd'
  have horth : dirichlet k V = 0 := by
    have hone : cA n * dirichlet k V = 0 := by linarith only [hzero]
    exact (mul_eq_zero.mp hone).resolve_left d.a.ne'
  have hv : cVel (P i) v l = cT (P i) b t := by
    have hb : (fun j => (P i).2 * v j) = b := by
      funext j
      unfold v
      field_simp
    have ht : -l / (P i).2 = t := by unfold l; field_simp
    unfold cVel
    rw [hb, ht]
  have hrem0 := hrem 0
  unfold G at hrem0
  rw [hz, cLineZero] at hrem0
  change dirichlet (cRem g P) (partialDeriv (cT (P i) b t)) = 0
  rw [← hv, hrem0, cSub hk (hj i) hV, cPV d hs, sub_zero]
  exact horth

end ParameterChoice

theorem chooseParameters (n m : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) (hm : 0 < m)
    (he : EnergyEstimates n) (hp : ProfileEstimates n) (hpairs : PairEstimates n) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
      ∀ (z : Fin m → Space n) (s : Fin m → ℝ), (∀ i, 0 < s i) →
        Interacting δ z s → gradientError g z s ≤ δ →
        ∃ (y : Fin m → Space n) (t : Fin m → ℝ), (∀ i, 0 < t i) ∧
          gradientError g y t ≤ ε ∧ totalWeight y t ≤ ε ∧
          ∀ i, NormalAt (y i) (t i) (remainderGrad g y t) := by
  obtain ⟨d⟩ := cMake hn hp hpairs
  exact cChoose d (cContinuous d) (cStationary d)

private theorem fcPower {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) :
    x ^ p = x ^ (p - 1) * x := by
  simpa using Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hp) (show (0:ℝ) ≤ 1 by norm_num)

private theorem fcSlope {x y p : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (h : x ≤ y) :
    p * x ^ (p - 1) * (y - x) ≤ y ^ p - x ^ p ∧
    y ^ p - x ^ p ≤ p * y ^ (p - 1) * (y - x) := by
  rcases h.eq_or_lt with h | h
  · subst y
    simp
  have hd (z : ℝ) : HasDerivAt (fun t : ℝ => t ^ p) (p * z ^ (p - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inr hp.le)
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ p)
    (fun t => p * t ^ (p - 1)) h (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => hd t)
  have he' : p * z ^ (p - 1) * (y - x) = y ^ p - x ^ p :=
    (eq_div_iff (sub_pos.mpr h).ne').mp he
  rw [← he']
  have hq := sub_nonneg.mpr hp.le
  have hp0 : 0 ≤ p := by linarith
  constructor
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hz.1.le hq) hp0) (sub_pos.mpr h).le
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx.trans hz.1.le) hz.2.le hq) hp0)
      (sub_pos.mpr h).le

private theorem fcDiff {x y p : ℝ} (hp : 2 < p) (hx : 0 ≤ x) (h : x ≤ y) :
    y ^ (p - 1) - x ^ (p - 1) ≤ (p - 1) * y ^ (p - 2) * (y - x) := by
  simpa only [show p - 1 - 1 = p - 2 by ring] using
    (fcSlope (p := p - 1) (by linarith) hx h).2

private theorem fcTaylor {x y p : ℝ} (hp : 2 < p) (hx : 0 ≤ x) :
    |y * |y| ^ (p - 1) - x ^ p - p * x ^ (p - 1) * (y - x)| ≤
      (p * (p - 1) + p + 2) * (x + |y - x|) ^ (p - 2) * |y - x| ^ 2 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hq : 0 ≤ p - 2 := by linarith
  have hr : 0 ≤ p - 1 := by linarith
  have hc : p * (p - 1) ≤ p * (p - 1) + p + 2 := by linarith
  have grow (z : ℝ) (hz : 0 ≤ z) (hle : z ≤ x + |y-x|) :
      p * (p - 1) * z ^ (p - 2) * (y - x) ^ 2 ≤
      (p * (p - 1) + p + 2) * (x + |y-x|) ^ (p - 2) * |y - x| ^ 2 := by
    rw [sq_abs]
    gcongr
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, mul_comm y, ← fcPower hy hp1.le]
    rcases le_total x y with h | h
    · have h1 := fcSlope hp1 hx h
      rw [abs_of_nonneg (sub_nonneg.mpr h1.1)]
      refine le_trans ?_ (grow y hy (by linarith [le_abs_self (y-x)]))
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (fcDiff hp hx h) hp0) (sub_nonneg.mpr h)
      linear_combination h1.2 + hh
    · have h1 := fcSlope hp1 hy h
      rw [abs_of_nonneg (by linarith only [h1.2] :
        0 ≤ y ^ p - x ^ p - p * x ^ (p - 1) * (y - x))]
      refine le_trans ?_ (grow x hx (le_add_of_nonneg_right (abs_nonneg _)))
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (fcDiff hp hy h) hp0) (sub_nonneg.mpr h)
      linear_combination h1.1 + hh
  · let t := |y - x|
    have ht : 0 ≤ t := abs_nonneg _
    have he : t = x - y := by dsimp [t]; rw [abs_of_nonpos (by linarith)]; ring
    have ht1 : x ≤ t := by linarith
    have ht2 : |y| ≤ t := by rw [abs_of_nonpos hy]; linarith
    have hb : |y * |y| ^ (p - 1) - x ^ p - p * x ^ (p - 1) * (y - x)| ≤
        (2 + p) * (t ^ (p - 1) * t) := by
      calc
        _ ≤ |y * |y| ^ (p - 1)| + |x ^ p| + |p * x ^ (p - 1) * (y-x)| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ t * t ^ (p - 1) + t ^ p + p * t ^ (p - 1) * t := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            abs_of_nonneg (Real.rpow_nonneg hx _), abs_mul,
            abs_of_nonneg (mul_nonneg hp0 (Real.rpow_nonneg hx _))]
          change _ + _ + _ * t ≤ _
          gcongr
        _ = _ := by rw [fcPower ht hp1.le]; ring
    refine hb.trans ?_
    have hpow : t ^ (p - 1) = t ^ (p - 2) * t := by
      simpa only [show p - 1 - 1 = p - 2 by ring] using
        (fcPower ht (show 1 ≤ p - 1 by linarith))
    rw [hpow, show (2+p) * (t ^ (p-2) * t * t) = (2+p) * t ^ (p-2) * t^2 by ring]
    have hc' : 2 + p ≤ p * (p - 1) + p + 2 := by linarith [mul_nonneg hp0 hr]
    change _ ≤ _ * (x + t) ^ (p - 2) * t ^ 2
    have ht3 : t ≤ x + t := le_add_of_nonneg_left hx
    gcongr

private noncomputable def fcCross {m : ℕ} (p : ℝ) (a : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else a i ^ (p - 1) * a j

private theorem fcCrossGe {m : ℕ} (p : ℝ) {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i)
    (i : Fin m) :
    a i ^ (p - 1) * ((∑ j, a j) - a i) ≤ fcCross p a := by
  let f (k j : Fin m) := if k = j then 0 else a k ^ (p - 1) * a j
  have hf (k j) : 0 ≤ f k j := by
    unfold f
    split
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (ha k) _) (ha j)
  have hid (j) : f i j = a i ^ (p - 1) * a j -
      (if i = j then a i ^ (p - 1) * a i else 0) := by
    by_cases h : i = j <;> simp [f, h]
  calc
    _ = ∑ j, f i j := by simp [hid, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
    _ ≤ _ := Finset.single_le_sum (f := fun k => ∑ j, f k j)
      (fun k _ => Finset.sum_nonneg fun j _ => hf k j) (Finset.mem_univ i)

private theorem fcSumPower {m : ℕ} {p : ℝ} (hp : 1 ≤ p) {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (s : Finset (Fin m)) :
    ∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p := by
  have hs := Finset.sum_nonneg (s := s) fun i _ => ha i
  rw [fcPower hs hp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [fcPower (ha i) hp]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (ha i) (Finset.single_le_sum (fun j _ => ha j) hi)
      (sub_nonneg.mpr hp)) (ha i)

private theorem fcOther {m : ℕ} {p : ℝ} (hp : 1 ≤ p) {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (i : Fin m) :
    (∑ j, a j ^ p) - a i ^ p ≤ ((∑ j, a j) - a i) ^ p := by
  have he (f : Fin m → ℝ) : (∑ j, f j) - f i = ∑ j ∈ Finset.univ.erase i, f j :=
    sub_eq_of_eq_add (Finset.sum_erase_add _ f (Finset.mem_univ i)).symm
  rw [he (fun j => a j ^ p), he a]
  exact fcSumPower hp ha _

private theorem fcArray {m : ℕ} {p : ℝ} (hp : 2 < p) {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (i : Fin m) :
    let S := ∑ j, a j
    let A := a i
    let O := fcCross p a
    let G := S ^ p - ∑ j, a j ^ p
    let M := (m : ℝ) ^ (p - 1)
    0 ≤ G ∧ G ≤ p * M * O ∧
    (S ^ (p-1) - A ^ (p-1)) * A ≤ (p-1) * M * O ∧
    S ^ (p-1) ≤ M * ∑ j, a j ^ (p-1) := by
  intro S A O G M
  have hp1 : 1 < p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hr : 0 ≤ p-1 := by linarith
  have hM : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have leS (j) : a j ≤ S := Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ j)
  have hs : 0 ≤ S := (ha i).trans (leS i)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ a ⟨i, Finset.mem_univ _⟩
  have htop : S ^ (p - 1) ≤ M * a k ^ (p - 1) := by
    have hmax : S ≤ (m : ℝ) * a k := by
      calc
        _ ≤ ∑ _j : Fin m, a k := Finset.sum_le_sum hk
        _ = _ := by simp
    dsimp [M]
    rw [← Real.mul_rpow (by positivity) (ha k)]
    exact Real.rpow_le_rpow hs hmax hr
  have hkey : S ^ (p-1) * (S - a k) ≤ M * O := by
    refine (mul_le_mul_of_nonneg_right htop (sub_nonneg.mpr (leS k))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (fcCrossGe p ha k) hM
  refine ⟨sub_nonneg.mpr (fcSumPower hp1.le ha _), ?_, ?_, ?_⟩
  · have hlo : a k ^ p ≤ ∑ j, a j ^ p :=
      Finset.single_le_sum (fun j _ => Real.rpow_nonneg (ha j) p) (Finset.mem_univ k)
    calc
      G ≤ S ^ p - a k ^ p := sub_le_sub_left hlo _
      _ ≤ p * S ^ (p - 1) * (S - a k) := (fcSlope hp1 (ha k) (leS k)).2
      _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hkey hp0
  · have hb : (S-A) * A ≤ S * (S - a k) := by
      by_cases h : i = k
      · subst k
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (leS i) (sub_nonneg.mpr (leS i))
      · have hi : A ≤ S - a k := by
          have he := Finset.sum_erase_add Finset.univ a (Finset.mem_univ k)
          have hl : a i ≤ ∑ j ∈ Finset.univ.erase k, a j :=
            Finset.single_le_sum (fun j _ => ha j)
              (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
          exact le_sub_iff_add_le.mpr ((add_le_add hl le_rfl).trans he.le)
        exact mul_le_mul (sub_le_self _ (ha i)) hi (ha i) hs
    calc
      _ ≤ (p-1) * S ^ (p-2) * (S-A) * A :=
        mul_le_mul_of_nonneg_right (fcDiff hp (ha i) (leS i)) (ha i)
      _ = (p-1) * S ^ (p-2) * ((S-A) * A) := by ring
      _ ≤ (p-1) * S ^ (p-2) * (S * (S - a k)) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg hr (Real.rpow_nonneg hs _))
      _ = (p-1) * (S ^ (p-1) * (S - a k)) := by
        have he := fcPower hs (show 1 ≤ p-1 by linarith)
        rw [show p-1-1 = p-2 by ring] at he
        rw [he]; ring
      _ ≤ _ := by rw [mul_assoc (p-1) M]; exact mul_le_mul_of_nonneg_left hkey hr
  · exact htop.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (ha j) (p-1))
        (Finset.mem_univ k)) hM)

private theorem fcTiny {t O p : ℝ} (hp : 2 < p) (ht : 0 ≤ t) (hO : 0 ≤ O)
    (h : t ^ p ≤ O) : O * t ≤ O ^ ((p + 1) / p) := by
  have hp0 : 0 < p := by linarith
  have he : (p + 1) / p = 1 / p + 1 := by field_simp; ring
  rw [he, fcPower hO (by linarith [one_div_pos.mpr hp0]), add_sub_cancel_right, mul_comm O]
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ht _) h (one_div_pos.mpr hp0).le
  rw [← Real.rpow_mul ht, mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  exact mul_le_mul_of_nonneg_right h1 hO

set_option maxHeartbeats 800000 in
private theorem fcDilate {m : ℕ} {p : ℝ} (hp : 2 < p) {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (i : Fin m) :
    let S := ∑ j, a j
    let A := a i
    let O := fcCross p a
    let G := S ^ p - ∑ j, a j ^ p
    let M := (m : ℝ) ^ (p - 1)
    |G - p * (A ^ (p-1) * (S-A))| * A ≤
      (1 + p * (p-1) * M + p * M + p) * O ^ ((p+1)/p) := by
  intro S A O G M
  let B := S - A
  have hA : 0 ≤ A := ha i
  have hle : A ≤ S := Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ i)
  have hB : 0 ≤ B := sub_nonneg.mpr hle
  have hp1 : 1 < p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hr : 0 ≤ p-1 := by linarith
  have hM : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hL : A ^ (p-1) * B ≤ O := fcCrossGe p ha i
  have hL0 := mul_nonneg (Real.rpow_nonneg hA (p-1)) hB
  have ho : 0 ≤ O := hL0.trans hL
  obtain ⟨hg, hG, hD, _⟩ := fcArray hp ha i
  change 0 ≤ G at hg
  change G ≤ p * M * O at hG
  change (S ^ (p-1) - A ^ (p-1)) * A ≤ (p-1) * M * O at hD
  let K := 1 + p * (p-1) * M + p * M + p
  have hk : 0 ≤ K := by dsimp [K]; positivity
  change |G - p * (A ^ (p-1) * B)| * A ≤ K * _
  rcases le_total B A with h | h
  · have hbb : B ^ p ≤ A ^ (p-1) * B := by
      rw [fcPower hB hp1.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB h hr) hB
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fcTiny hp hB ho (hbb.trans hL)) hk)
    rw [show |G - p * (A ^ (p-1) * B)| * A = |(G - p * (A ^ (p-1) * B)) * A| by rw [abs_mul, abs_of_nonneg hA]]
    apply abs_le.mpr
    constructor
    · have ht : p * A ^ (p-1) * B ≤ S ^ p - A ^ p := (fcSlope hp1 hA hle).1
      have hlow : -(B ^ p) ≤ G - p * (A ^ (p-1) * B) := by
        have he : (∑ j, a j ^ p) - A ^ p ≤ B ^ p := fcOther hp1.le ha i
        dsimp only [G]
        linarith only [ht, he]
      have hbp : B ^ p * A ≤ O * B := by
        have haux : B ^ (p-1) * A ≤ A ^ (p-1) * B := by
          have he (x : ℝ) (hx : 0 ≤ x) : x ^ (p-1) = x ^ (p-2) * x := by
            simpa only [show p-1-1 = p-2 by ring] using
              fcPower hx (show 1 ≤ p-1 by linarith)
          rw [he B hB, he A hA, mul_right_comm _ B A]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hB h (by linarith : 0 ≤ p-2)) hA) hB
        rw [fcPower hB hp1.le, mul_right_comm _ B A]
        exact mul_le_mul_of_nonneg_right (haux.trans hL) hB
      have hk1 : 1 ≤ K := by
        dsimp [K]
        linarith only [mul_nonneg (mul_nonneg hp0 hr) hM, mul_nonneg hp0 hM, hp0]
      have hb1 := le_mul_of_one_le_left (mul_nonneg ho hB) hk1
      linear_combination hbp + hb1 + mul_le_mul_of_nonneg_right hlow hA
    · have ht : S ^ p - A ^ p ≤ p * S ^ (p-1) * B := (fcSlope hp1 hA hle).2
      have ha' : A ^ p ≤ ∑ j, a j ^ p :=
        Finset.single_le_sum (fun j _ => Real.rpow_nonneg (ha j) p) (Finset.mem_univ i)
      have hhi : G - p * (A ^ (p-1) * B) ≤
          p * ((S ^ (p-1) - A ^ (p-1)) * B) := by
        dsimp only [G]
        linarith only [ht, ha']
      have hk' : p * (p-1) * M ≤ K := by
        dsimp [K]
        linarith only [mul_nonneg hp0 hM, hp0]
      linear_combination mul_le_mul_of_nonneg_right hhi hA +
        mul_le_mul_of_nonneg_left hD (mul_nonneg hp0 hB) +
        mul_le_mul_of_nonneg_right hk' (mul_nonneg ho hB)
  · have haa : A ^ p ≤ O := by
      rw [fcPower hA hp1.le]
      exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hA _)).trans hL
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fcTiny hp hA ho haa) hk)
    have hk' : p * M + p ≤ K := by
      dsimp [K]
      linarith only [mul_nonneg (mul_nonneg hp0 hr) hM]
    rw [← mul_assoc K]
    refine mul_le_mul_of_nonneg_right ?_ hA
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hg, abs_of_nonneg (mul_nonneg hp0 hL0)]
    linear_combination hG + mul_le_mul_of_nonneg_left hL hp0 +
      mul_le_mul_of_nonneg_right hk' ho

private noncomputable def fcT (p : ℝ) := p * (p - 1) + p + 2

private noncomputable def fcD (p M : ℝ) := 1 + p * (p-1) * M + p * M + p

private theorem fcProbePt {m : ℕ} {p : ℝ} (hp : 2 < p) {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (i : Fin m) (u v L J : ℝ)
    (hv : |v| ≤ a i) (hj : |((∑ j, a j) ^ p - ∑ j, a j ^ p) - L| * |v| ≤ J) :
    let S := ∑ j, a j
    let w := u - S
    let O := fcCross p a
    let M := (m : ℝ) ^ (p - 1)
    |u * |u| ^ (p-1) * v - (∑ j, a j ^ p) * v -
      (p * (a i ^ (p-1) * w * v) + L * v)| ≤
      fcT p * ((S + |w|) ^ (p - 2) * |w| ^ 2 * |v|) +
        p * ((p-1) * M) * (O * |w|) + J := by
  intro S w O M
  have hs : 0 ≤ S := Finset.sum_nonneg fun j _ => ha j
  have hp0 : 0 ≤ p := by linarith
  let G := S ^ p - ∑ j, a j ^ p
  let E := u * |u| ^ (p-1) - S ^ p - p * S ^ (p-1) * w
  let D := S ^ (p-1) - a i ^ (p-1)
  have hd : 0 ≤ D := sub_nonneg.mpr (Real.rpow_le_rpow (ha i)
    (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)) (by linarith))
  have hd' : D * a i ≤ (p-1) * M * O := (fcArray hp ha i).2.2.1
  have h1 : |E| ≤ fcT p * (S + |w|) ^ (p - 2) * |w| ^ 2 := fcTaylor hp hs
  have h2 : |p * (D * v) * w| ≤ p * ((p-1) * M) * (O * |w|) := by
    simp only [abs_mul, abs_of_nonneg hd, abs_of_nonneg hp0]
    rw [← mul_assoc _ O, mul_assoc p _ O]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hv hd).trans hd') hp0) (abs_nonneg _)
  calc
    _ = |E * v + p * (D * v) * w + (G - L) * v| := by
      congr 1
      dsimp only [E, D, G]
      ring
    _ ≤ |E * v| + |p * (D * v) * w| + |(G-L) * v| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul E, abs_mul (G-L)]
      refine add_le_add (add_le_add ?_ h2) hj
      linear_combination mul_le_mul_of_nonneg_right h1 (abs_nonneg v)

private theorem fcEnergyPt {m : ℕ} {p : ℝ} (hp : 2 < p) {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (i : Fin m) (u : ℝ) :
    let S := ∑ j, a j
    let w := u - S
    let O := fcCross p a
    let M := (m : ℝ) ^ (p - 1)
    |u * |u| ^ (p-1) * w - (∑ j, a j ^ p) * w - 0| ≤
      fcT p * ((S + |w|) ^ (p - 2) * |w| ^ 2 * |w|) +
        p * M * (O * |w|) + p * M * (∑ j, a j ^ (p-1) * w * w) := by
  intro S w O M
  have hs : 0 ≤ S := Finset.sum_nonneg fun j _ => ha j
  have hp0 : 0 ≤ p := by linarith
  let G := S ^ p - ∑ j, a j ^ p
  let E := u * |u| ^ (p-1) - S ^ p - p * S ^ (p-1) * w
  have h1 : |E| ≤ fcT p * (S + |w|) ^ (p - 2) * |w| ^ 2 := fcTaylor hp hs
  obtain ⟨hg, hG, _, hS⟩ := fcArray hp ha i
  change 0 ≤ G at hg
  change G ≤ p * M * O at hG
  change S ^ (p-1) ≤ M * ∑ j, a j ^ (p-1) at hS
  calc
    _ = |E * w + G * w + p * S ^ (p-1) * w ^ 2| := by
      congr 1
      dsimp only [E, G]
      ring
    _ ≤ |E * w| + |G * w| + |p * S ^ (p-1) * w ^ 2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul E, abs_mul G, abs_of_nonneg hg, abs_of_nonneg
        (mul_nonneg (mul_nonneg hp0 (Real.rpow_nonneg hs _)) (sq_nonneg w)),
        ← Finset.sum_mul, ← Finset.sum_mul]
      linear_combination mul_le_mul_of_nonneg_right h1 (abs_nonneg w) +
        mul_le_mul_of_nonneg_right hG (abs_nonneg w) +
        mul_le_mul_of_nonneg_right hS (mul_nonneg hp0 (sq_nonneg w))

private theorem fcCrit {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 5) : 2 < criticalPower n := by
  have ha : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (n:ℝ) ≤ 5 := by exact_mod_cast hn'
  unfold criticalPower
  exact (lt_div_iff₀ (by linarith : 0 < (n:ℝ) - 2)).mpr (by linarith)

private theorem fcBpos {n : ℕ} (z : Space n) {s : ℝ} (hs : 0 < s) (x : Space n)
    (hn : 3 ≤ n) : 0 < bubble z s x := by
  have ha : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 < (n:ℝ) - 2 := by linarith
  have hd : 0 ≤ squaredDistance x z := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold bubble
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos (by linarith : 0 < (n:ℝ)) hb) _)
    (Real.rpow_pos_of_pos (div_pos hs (by positivity)) _)

private theorem fcConj {p : ℝ} (hp : 2 < p) :
    Real.HolderConjugate ((p+1)/p) (p+1) := by
  have hp0 : 0 < p := by linarith
  rw [Real.holderConjugate_iff]
  refine ⟨(lt_div_iff₀ hp0).mpr (by linarith), ?_⟩
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
private theorem fcWeak {n m : ℕ} (hp : 2 < criticalPower n)
    {u : Space n → ℝ} {g : Space n → Space n} (hu : HasWeakGradient u g)
    {z : Fin m → Space n} {s : Fin m → ℝ}
    (hb : ∀ i, HasWeakGradient (bubble (z i) (s i)) (bubbleGradient (z i) (s i))) :
    HasWeakGradient (remainderFun u z s) (remainderGrad g z s) := by
  refine ⟨hu.1.sub (memLp_finsetSum _ fun i _ => (hb i).1), ?_, ?_⟩
  · intro j
    exact (hu.2.1 j).sub (memLp_finsetSum _ fun i _ => (hb i).2.1 j)
  intro φ hφ j
  haveI := (fcConj hp).symm.ennrealOfReal
  have hd : MemLp (fun x => partialDeriv φ x j) (ENNReal.ofReal ((criticalPower n + 1) / criticalPower n)) volume := by
    let e : Space n := fun k => if k = j then 1 else 0
    have hc : Continuous (fun x => fderiv ℝ φ x e) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hc.memLp_of_hasCompactSupport (hφ.2.fderiv_apply ℝ e)
  have hf : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  unfold remainderFun remainderGrad
  simp only [sub_mul, Finset.sum_mul]
  have hl (i) : Integrable (fun x => bubble (z i) (s i) x * partialDeriv φ x j) :=
    (hb i).1.integrable_mul hd
  have hr (i) : Integrable (fun x => bubbleGradient (z i) (s i) x j * φ x) :=
    ((hb i).2.1 j).integrable_mul hf
  have hl' : Integrable (fun x => u x * partialDeriv φ x j) := hu.1.integrable_mul hd
  have hr' : Integrable (fun x => g x j * φ x) := (hu.2.1 j).integrable_mul hf
  rw [integral_sub hl' (integrable_finsetSum Finset.univ fun i _ => hl i),
    integral_sub hr' (integrable_finsetSum Finset.univ fun i _ => hr i),
    integral_finsetSum Finset.univ (fun i _ => hl i),
    integral_finsetSum Finset.univ (fun i _ => hr i),
    hu.2.2 φ hφ j]
  have h (i) := (hb i).2.2 φ hφ j
  simp only [h, Finset.sum_neg_distrib] <;> ring

private theorem fcDir {n m : ℕ} {u v : Space n → ℝ} {g k : Space n → Space n}
    (hu : HasWeakGradient u g) (hv : HasWeakGradient v k)
    {z : Fin m → Space n} {s : Fin m → ℝ}
    (hb : ∀ i, HasWeakGradient (bubble (z i) (s i)) (bubbleGradient (z i) (s i))) :
    dirichlet (remainderGrad g z s) k =
      dirichlet g k - ∑ i, dirichlet (bubbleGradient (z i) (s i)) k := by
  have hi (i) : Integrable (fun x => ∑ j, bubbleGradient (z i) (s i) x j * k x j) :=
    integrable_finsetSum _ fun j _ => ((hb i).2.1 j).integrable_mul (hv.2.1 j)
  have hg : Integrable (fun x => ∑ j, g x j * k x j) :=
    integrable_finsetSum _ fun j _ => (hu.2.1 j).integrable_mul (hv.2.1 j)
  unfold dirichlet remainderGrad
  simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [← integral_finsetSum _ (fun i _ => hi i),
    ← integral_sub hg (integrable_finsetSum _ fun i _ => hi i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (∑ j, g x j * k x j) -
    (∑ j, ∑ i, bubbleGradient (z i) (s i) x j * k x j) = _
  rw [Finset.sum_comm]

private theorem fcSquare {n : ℕ} (h : Space n → Space n) :
    gradientNorm h ^ 2 = dirichlet h h := by
  unfold gradientNorm dirichlet
  rw [Real.sq_sqrt (integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _)]
  simp only [sq]

private def fcCost {n : ℕ} (f : Space n → ℝ) (c : ℝ) : Prop :=
  Integrable f ∧ (∫ x, f x) ≤ c

private theorem fcCostAdd {n : ℕ} {f g : Space n → ℝ} {a b : ℝ}
    (hf : fcCost f a) (hg : fcCost g b) :
    fcCost (fun x => f x + g x) (a+b) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1]
  exact add_le_add hf.2 hg.2

private theorem fcCostSc {n : ℕ} {f : Space n → ℝ} {a c : ℝ}
    (hc : 0 ≤ c) (hf : fcCost f a) :
    fcCost (fun x => c * f x) (c*a) := by
  refine ⟨hf.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.2 hc

private theorem fcCostSum {n m : ℕ} {f : Fin m → Space n → ℝ} {a : Fin m → ℝ}
    (hf : ∀ i, fcCost (f i) (a i)) :
    fcCost (fun x => ∑ i, f i x) (∑ i, a i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (hf i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hf i).1)]
  exact Finset.sum_le_sum fun i _ => (hf i).2

set_option maxHeartbeats 800000 in
private theorem fcCompare {n m : ℕ} {u v J D : Space n → ℝ} {g k : Space n → Space n}
    {z : Fin m → Space n} {s : Fin m → ℝ} {c r d : ℝ}
    (hu : HasWeakGradient u g) (hv : HasWeakGradient v k)
    (hb : ∀ i, HasWeakGradient (bubble (z i) (s i)) (bubbleGradient (z i) (s i)))
    (he : ∀ i, dirichlet (bubbleGradient (z i) (s i)) k =
      ∫ x, bubble (z i) (s i) x ^ criticalPower n * v x)
    (hr : |dirichlet g k - ∫ x, sourceTerm u x * v x| ≤ r)
    (h0 : Integrable (fun x => sourceTerm u x * v x))
    (hi : ∀ i, Integrable (fun x => bubble (z i) (s i) x ^ criticalPower n * v x))
    (hD : Integrable D) (hd : (∫ x, D x) = d)
    (hJ : fcCost J c)
    (h : ∀ x, |sourceTerm u x * v x -
      (∑ i, bubble (z i) (s i) x ^ criticalPower n) * v x - D x| ≤ J x) :
    |dirichlet (remainderGrad g z s) k - d| ≤ r + c := by
  rw [fcDir hu hv hb, ← hd]
  simp only [he]
  let f := fun x => sourceTerm u x * v x
  let b := fun x => ∑ i, bubble (z i) (s i) x ^ criticalPower n * v x
  have hb' : Integrable b := integrable_finsetSum _ (fun i _ => hi i)
  have hf : Integrable f := h0
  have hfb : Integrable (fun x => f x - b x) := hf.sub hb'
  have ha : |∫ x, f x - b x - D x| ≤ c := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hJ.1 ?_).trans hJ.2
    refine Filter.Eventually.of_forall fun x => ?_
    change ‖f x - b x - D x‖ ≤ J x
    rw [Real.norm_eq_abs]
    simpa only [f, b, Finset.sum_mul] using h x
  rw [integral_sub hfb hD, integral_sub hf hb'] at ha
  dsimp only [b, f] at ha
  rw [integral_finsetSum _ (fun i _ => hi i)] at ha
  rw [abs_le] at ha hr ⊢
  constructor <;> linarith only [ha.1, ha.2, hr.1, hr.2]

private def fcLp {n : ℕ} (p : ℝ) (f : Space n → ℝ) (a : ℝ) : Prop :=
  MemLp f (ENNReal.ofReal p) volume ∧ lpSize p f ≤ a

private theorem fcLpNonneg {n : ℕ} {p a : ℝ} {f : Space n → ℝ}
    (hf : fcLp p f a) : 0 ≤ a := ENNReal.toReal_nonneg.trans hf.2

private theorem fcLpAbs {n : ℕ} {p a : ℝ} {f : Space n → ℝ}
    (hf : fcLp p f a) : fcLp p (fun x => |f x|) a := by
  refine ⟨hf.1.abs, ?_⟩
  simpa only [lpSize, ← Real.norm_eq_abs, eLpNorm_norm] using hf.2

private theorem fcLpAdd {n : ℕ} {p a b : ℝ} {f g : Space n → ℝ}
    (hp : 1 ≤ p) (hf : fcLp p f a) (hg : fcLp p g b) :
    fcLp p (fun x => f x + g x) (a+b) := by
  have hp' : 1 ≤ ENNReal.ofReal p := by exact_mod_cast ENNReal.one_le_ofReal.mpr hp
  refine ⟨hf.1.add hg.1, ?_⟩
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.1.eLpNorm_ne_top, hg.1.eLpNorm_ne_top⟩)
      (eLpNorm_add_le hf.1.1 hg.1.1 hp')).trans ?_
  rw [ENNReal.toReal_add hf.1.eLpNorm_ne_top hg.1.eLpNorm_ne_top]
  exact add_le_add hf.2 hg.2

private theorem fcLpSum {n m : ℕ} {p : ℝ} {a : Fin m → ℝ} {f : Fin m → Space n → ℝ}
    (hp : 1 ≤ p) (hf : ∀ i, fcLp p (f i) (a i)) :
    fcLp p (fun x => ∑ i, f i x) (∑ i, a i) := by
  suffices ∀ s : Finset (Fin m), fcLp p (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [fcLp, lpSize]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact fcLpAdd hp (hf i) ih

set_option maxHeartbeats 800000 in
private theorem fcLpPow {n : ℕ} {p a t : ℝ} {f : Space n → ℝ}
    (ht : 0 < t) (hf : fcLp p f a) :
    fcLp (p/t) (fun x => |f x| ^ t) (a ^ t) := by
  rw [fcLp, lpSize, ENNReal.ofReal_div_of_pos ht]
  simp only [← Real.norm_eq_abs]
  have h := hf.1.norm_rpow_div (ENNReal.ofReal t)
  rw [ENNReal.toReal_ofReal ht.le] at h
  refine ⟨h, ?_⟩
  rw [eLpNorm_norm_rpow _ ht, ← ENNReal.ofReal_div_of_pos ht,
    mul_comm (ENNReal.ofReal (p/t)), ← ENNReal.ofReal_mul ht.le,
    show t * (p / t) = p by field_simp, ← ENNReal.toReal_rpow]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg hf.2 ht.le


set_option maxHeartbeats 800000 in
private theorem fcMass {n : ℕ} {p : ℝ} {f : Space n → ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    (∫ x, ‖f x‖ ^ p) = lpSize p f ^ p := by
  have hi := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hi
  have h : (∫ x, ‖(‖f x‖ ^ p : ℝ)‖) =
      (eLpNorm (fun x => ‖f x‖ ^ p) 1 volume).toReal := by
    rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm]
  rw [eLpNorm_norm_rpow _ hp, one_mul, ← ENNReal.toReal_rpow] at h
  have he (x) : ‖(‖f x‖ ^ p : ℝ)‖ = ‖f x‖ ^ p := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (f x)) p)]
  simpa only [he, lpSize] using h

private theorem fcRoot {n : ℕ} {p : ℝ} {f : Space n → ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    (∫ x, ‖f x‖ ^ p) ^ (1/p) = lpSize p f := by
  have ha : 0 ≤ lpSize p f := ENNReal.toReal_nonneg
  rw [fcMass hp hf, ← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one]

set_option maxHeartbeats 800000 in
private theorem fcHolder {n : ℕ} {p q a b : ℝ} {f g : Space n → ℝ}
    (hr : Real.HolderConjugate p q) (hf : fcLp p f a) (hg : fcLp q g b) :
    fcCost (fun x => f x * g x) (a*b) := by
  haveI := hr.ennrealOfReal
  have hi : Integrable (fun x => f x * g x) := hf.1.integrable_mul hg.1
  have hh := integral_mul_norm_le_Lp_mul_Lq hr hf.1 hg.1
  have hp : 0 < p := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hr).1
  have hq : 0 < q := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hr.symm).1
  rw [fcRoot hp hf.1, fcRoot hq hg.1] at hh
  refine ⟨hi, ?_⟩
  refine le_trans ?_ (hh.trans (mul_le_mul hf.2 hg.2 ENNReal.toReal_nonneg (fcLpNonneg hf)))
  have h : (∫ x, f x * g x) ≤ ∫ x, ‖f x * g x‖ :=
    integral_mono hi hi.norm fun x => by
      change f x * g x ≤ ‖f x * g x‖
      rw [Real.norm_eq_abs]
      exact le_abs_self _
  simpa only [norm_mul] using h

private theorem fcPowCost {n : ℕ} {p a : ℝ} {f : Space n → ℝ}
    (hp : 0 < p) (hf : fcLp p f a) : fcCost (fun x => |f x| ^ p) (a ^ p) := by
  have hi := hf.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hi
  simp only [← Real.norm_eq_abs]
  refine ⟨hi, ?_⟩
  rw [fcMass hp hf.1]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg hf.2 hp.le

set_option maxHeartbeats 800000 in
private theorem fcLpMul {n : ℕ} {p q r a b : ℝ} {f g : Space n → ℝ}
    (hr : Real.HolderTriple p q r) (hr0 : 0 < r)
    (hc : Real.HolderConjugate (p/r) (q/r)) (hf : fcLp p f a) (hg : fcLp q g b) :
    fcLp r (fun x => f x * g x) (a*b) := by
  haveI := hr.ennrealOfReal
  have hm : MemLp (fun x => f x * g x) (ENNReal.ofReal r) volume := hg.1.mul hf.1
  have hl : 0 ≤ lpSize r (fun x => f x * g x) := ENNReal.toReal_nonneg
  refine ⟨hm, (Real.rpow_le_rpow_iff hl
    (mul_nonneg (fcLpNonneg hf) (fcLpNonneg hg)) hr0).mp ?_⟩
  rw [← fcMass hr0 hm, Real.mul_rpow (fcLpNonneg hf) (fcLpNonneg hg)]
  have he (x) : ‖f x * g x‖ ^ r = |f x| ^ r * |g x| ^ r := by
    rw [norm_mul, Real.mul_rpow (norm_nonneg (f x)) (norm_nonneg (g x)),
      Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [he]
  exact (fcHolder hc (fcLpPow hr0 hf) (fcLpPow hr0 hg)).2

set_option maxHeartbeats 800000 in
private theorem fcProd {n : ℕ} {p a b : ℝ} {f g : Space n → ℝ}
    (hp : 2 < p) (hf : fcLp (p+1) f a) (hg : fcLp (p+1) g b) :
    fcLp ((p+1)/p) (fun x => |f x| ^ (p-1) * g x) (a ^ (p-1) * b) := by
  have hp0 : 0 < p := by linarith
  have ht : 0 < p - 1 := by linarith
  have hr : 0 < (p+1)/p := by positivity
  refine fcLpMul ?_ hr ?_ (fcLpPow ht hf) hg
  · rw [Real.holderTriple_iff]
    refine ⟨?_, by positivity, by positivity⟩
    field_simp
    <;> ring
  · rw [Real.holderConjugate_iff, lt_div_iff₀ hr, one_mul]
    constructor
    · gcongr <;> linarith
    · field_simp
      <;> ring

set_option maxHeartbeats 800000 in
private theorem fcProdSq {n : ℕ} {p a b : ℝ} {f g : Space n → ℝ}
    (hp : 2 < p) (hf : fcLp (p+1) f a) (hg : fcLp (p+1) g b)
    (hf' : ∀ x, 0 ≤ f x) :
    fcLp ((p+1)/p) (fun x => f x ^ (p-2) * |g x| ^ 2) (a ^ (p-2) * b ^ 2) := by
  have hp0 : 0 < p := by linarith
  have ht : 0 < p - 2 := by linarith
  have h : Real.HolderTriple ((p+1)/(p-2)) ((p+1)/2) ((p+1)/p) := by
    rw [Real.holderTriple_iff]
    refine ⟨?_, by positivity, by positivity⟩
    field_simp
    <;> ring
  have hr : 0 < (p+1)/p := by positivity
  have hc : Real.HolderConjugate (((p+1)/(p-2))/((p+1)/p)) (((p+1)/2)/((p+1)/p)) := by
    rw [Real.holderConjugate_iff, lt_div_iff₀ hr, one_mul]
    constructor
    · gcongr <;> linarith
    · field_simp
      <;> ring
  have he (x) : |f x| = f x := abs_of_nonneg (hf' x)
  simpa only [he, Real.rpow_two] using
    fcLpMul h hr hc (fcLpPow ht hf) (fcLpPow (show (0:ℝ) < 2 by norm_num) hg)

private theorem fcPowerLp {n : ℕ} {p a : ℝ} {f : Space n → ℝ}
    (hp : 2 < p) (hf : fcLp (p+1) f a) (hf' : ∀ x, 0 ≤ f x) :
    fcLp ((p+1)/p) (fun x => f x ^ p) (a ^ p) := by
  have he (x) : |f x| = f x := abs_of_nonneg (hf' x)
  simpa only [he] using fcLpPow (show 0 < p by linarith) hf

private theorem fcSourceInt {n : ℕ} {u v : Space n → ℝ} (hp : 2 < criticalPower n)
    (hu : MemLp u (ENNReal.ofReal (criticalPower n + 1)) volume)
    (hv : MemLp v (ENNReal.ofReal (criticalPower n + 1)) volume) :
    Integrable (fun x => sourceTerm u x * v x) := by
  haveI := (fcConj hp).ennrealOfReal
  have hu' : fcLp (criticalPower n + 1) u (lpSize (criticalPower n + 1) u) := ⟨hu, le_rfl⟩
  have h : Integrable (fun x => |u x| ^ (criticalPower n - 1) * u x * v x) :=
    (fcProd hp hu' hu').1.integrable_mul hv
  have he (x) : sourceTerm u x = |u x| ^ (criticalPower n-1) * u x := mul_comm (u x) (|u x| ^ (criticalPower n - 1))
  simpa only [he] using h

private theorem fcOverlap {n m : ℕ} {z : Fin m → Space n} {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) {B : ℝ}
    (hq : 1 ≤ dualPower n)
    (hh : ∀ i j, fcLp (dualPower n) (overlap (z i) (z j) (s i) (s j))
      (B * pairSize (z i) (z j) (s i) (s j))) :
    fcLp (dualPower n) (fun x => fcCross (criticalPower n) (fun j => bubble (z j) (s j) x))
      (B * totalWeight z s) := by
  unfold totalWeight fcCross
  simp only [Finset.mul_sum]
  apply fcLpSum hq
  intro i
  apply fcLpSum hq
  intro j
  by_cases h : i = j
  · simp [h, fcLp, lpSize, interactionWeight]
  · simp only [interactionWeight, if_neg h]
    exact hh i j

private theorem fcMPos {n m : ℕ} {z : Fin m → Space n} {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) : 0 ≤ totalWeight z s := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  unfold interactionWeight
  split
  · exact le_rfl
  · have hi := hs i
    have hj := hs j
    have hd : 0 ≤ squaredDistance (z i) (z j) :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    unfold pairSize
    apply Real.rpow_nonneg
    positivity

private theorem fcPot {n : ℕ} {z : Space n} {s C a : ℝ} {w v : Space n → ℝ}
    (hp : 2 < criticalPower n)
    (hb : fcLp (criticalPower n + 1) (bubble z s) C)
    (hb' : ∀ x, 0 ≤ bubble z s x)
    (hw : fcLp (criticalPower n + 1) w a)
    (hv : MemLp v (ENNReal.ofReal (criticalPower n + 1)) volume) :
    Integrable (fun x => bubble z s x ^ (criticalPower n - 1) * w x * v x) := by
  haveI := (fcConj hp).ennrealOfReal
  have hi : Integrable (fun x => |bubble z s x| ^ (criticalPower n - 1) * w x * v x) :=
    (fcProd hp hb hw).1.integrable_mul hv
  have he (x) : |bubble z s x| = bubble z s x := abs_of_nonneg (hb' x)
  simpa only [he] using hi

private theorem fcTangent {n : ℕ} (z : Space n) (s : ℝ) (x : Space n) :
    tangentMode z s 0 1 x = bubble z s x * dilationCoord z s x := by
  simp [tangentMode]

private theorem fcTBound {n : ℕ} (z : Space n) (s : ℝ) (x : Space n)
    (h : 0 ≤ bubble z s x) : |tangentMode z s 0 1 x| ≤ bubble z s x := by
  rw [fcTangent, abs_mul, abs_of_nonneg h]
  refine mul_le_of_le_one_right h ?_
  have hd : 0 ≤ squaredDistance x z := Finset.sum_nonneg fun k _ => sq_nonneg _
  have ht : 0 ≤ s ^ 2 * squaredDistance x z := by positivity
  unfold dilationCoord
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + s ^ 2 * squaredDistance x z),
    div_le_iff₀ (by positivity)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
private theorem fcMoment {n m : ℕ} {z : Fin m → Space n} {s : Fin m → ℝ}
    (hp : 2 < criticalPower n)
    (hb' : ∀ i x, 0 ≤ bubble (z i) (s i) x)
    (i : Fin m)
    (hi : ∀ j, Integrable (fun x =>
      bubble (z i) (s i) x ^ (criticalPower n-1) * bubble (z j) (s j) x *
      tangentMode (z i) (s i) 0 1 x)) :
    let p := criticalPower n
    let A := bubble (z i) (s i)
    let v := tangentMode (z i) (s i) 0 1
    let f := fun x => p * (A x ^ (p-1) * ((∑ j, bubble (z j) (s j) x) - A x)) * v x
    Integrable f ∧ (∫ x, f x) = p * ∑ j, interactionMoment z s i j := by
  intro p A v f
  let F := fun j x => A x ^ (p-1) * bubble (z j) (s j) x * v x
  let e := Finset.univ.erase i
  have he : f = fun x => p * ∑ j ∈ e, F j x := by
    funext x
    have h : (∑ j, bubble (z j) (s j) x) - A x = ∑ j ∈ e, bubble (z j) (s j) x :=
      sub_eq_of_eq_add (Finset.sum_erase_add _ (fun j => bubble (z j) (s j) x)
        (Finset.mem_univ i)).symm
    dsimp only [f, F]
    rw [h, mul_assoc p]
    simp only [Finset.mul_sum, Finset.sum_mul]
  rw [he]
  refine ⟨(integrable_finsetSum e (fun j _ => hi j)).const_mul p, ?_⟩
  rw [integral_const_mul, integral_finsetSum e (fun j _ => hi j)]
  congr 1
  have hm : ∑ j, interactionMoment z s i j = ∑ j ∈ e, interactionMoment z s i j := by
    have h := Finset.sum_erase_add Finset.univ (interactionMoment z s i) (Finset.mem_univ i)
    rw [show interactionMoment z s i i = 0 by simp [interactionMoment], add_zero] at h
    exact h.symm
  rw [hm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij := (Finset.mem_erase.mp hj).1.symm
  rw [interactionMoment, if_neg hij, pairMoment]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [F, A, p, v]
  have hpow : Real.rpow (bubble (z i) (s i) x) (criticalPower n) =
      bubble (z i) (s i) x ^ (criticalPower n-1) * bubble (z i) (s i) x :=
    fcPower (hb' i x) (by linarith : 1 ≤ criticalPower n)
  rw [fcTangent, hpow]
  ring

private theorem fcSmall {q H η : ℝ} (hq : 1 < q) (hH : 0 < H) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ H * (d + d ^ (q-1)) ≤ η := by
  have ht := sub_pos.mpr hq
  let t := η / (2 * H)
  have ht0 : 0 < t := by dsimp [t]; positivity
  let d := min 1 (min t (t ^ (1/(q-1))))
  have hd : 0 < d := by dsimp [d]; positivity
  have h1 : d ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : d ≤ t ^ (1/(q-1)) := (min_le_right _ _).trans (min_le_right _ _)
  have h3 := Real.rpow_le_rpow hd.le h2 ht.le
  rw [← Real.rpow_mul ht0.le, one_div_mul_cancel ht.ne', Real.rpow_one] at h3
  refine ⟨d, hd, min_le_left _ _, ?_⟩
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h3) hH.le).trans_eq ?_
  dsimp [t]
  field_simp
  <;> ring

set_option maxHeartbeats 1400000 in
private theorem fcConstants {q T N S X Y D B Z : ℝ} (hq : 1 < q)
    (ht : 0 ≤ T) (hn : 0 ≤ N) (hs : 0 ≤ S) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (hz : 0 ≤ Z) :
    ∃ H : ℝ, 0 < H ∧ ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ ρ W Q : ℝ, 0 ≤ ρ → 0 ≤ W → 0 ≤ Q → W ≤ d → Q ≤ d →
      ρ * Z + (T * (N * (S*W)^2 * Z) + X * (B*Q * (S*W)) + Y * (B*Q * Z))
        ≤ H * (ρ + W^2 + Q) ∧
      (∀ P : ℝ, 0 ≤ P →
        ρ * W + (T * (N * (S*W)^2 * (S*W)) + Y * (B*Q * (S*W)) + Y * P)
          ≤ H * (ρ + W^2 + Q) * W + H * P) ∧
      ρ * Z + (T * (N * (S*W)^2 * Z) + X * (B*Q * (S*W)) + D * (B*Q)^q)
        ≤ H * (ρ + W^2) + η * Q := by
  let a := T * N * S^2 * Z
  let b := X * B * S
  let c := Y * B * Z
  let e := T * N * S^2 * S
  let f := Y * B * S
  let g := D * B^q
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hbb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hg : 0 ≤ g := by dsimp [g]; positivity
  let H := 1 + Z + a + b + c + e + f + g + Y
  have hH : 0 < H := by unfold H; positivity
  have h1 : 1 ≤ H := by unfold H; linarith
  have h2 : Z ≤ H := by unfold H; linarith
  have h3 : T * N * S^2 * Z ≤ H := by change a ≤ H; unfold H; linarith
  have h4 : X * B * S + Y * B * Z ≤ H := by change b + c ≤ H; unfold H; linarith
  have h5 : T * N * S^2 * S ≤ H := by change e ≤ H; unfold H; linarith
  have h6 : Y * B * S ≤ H := by change f ≤ H; unfold H; linarith
  have h7 : Y ≤ H := by unfold H; linarith
  have h8 : X * B * S ≤ H := by change b ≤ H; unfold H; linarith
  have h9 : D * B^q ≤ H := by change g ≤ H; unfold H; linarith
  refine ⟨H, hH, ?_⟩
  intro η hη
  obtain ⟨d, hd0, hd1, hsmall⟩ := fcSmall hq hH hη
  refine ⟨d, hd0, hd1, ?_⟩
  intro ρ W Q hr hw ho hw' ho'
  have hρ := mul_le_mul_of_nonneg_right h2 hr
  have hw2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg W)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hρ + hw2 + mul_le_mul_of_nonneg_right h4 ho +
      mul_le_mul_of_nonneg_right (hw'.trans hd1) (mul_nonneg (mul_nonneg (mul_nonneg hx hb) hs) ho)
  · intro P hP
    linear_combination mul_le_mul_of_nonneg_right h1 (mul_nonneg hr hw) +
      mul_le_mul_of_nonneg_right h5 (mul_nonneg (sq_nonneg W) hw) +
      mul_le_mul_of_nonneg_right h6 (mul_nonneg ho hw) +
      mul_le_mul_of_nonneg_right h7 hP
  · rw [Real.mul_rpow hb ho, fcPower ho hq.le]
    have hpow := Real.rpow_le_rpow ho ho' (sub_nonneg.mpr hq.le)
    linear_combination hρ + hw2 + mul_le_mul_of_nonneg_right hsmall ho +
      mul_le_mul_of_nonneg_right h8 (mul_nonneg ho hw) +
      mul_le_mul_of_nonneg_right hw' (mul_nonneg hH.le ho) +
      mul_le_mul_of_nonneg_right h9 (mul_nonneg (Real.rpow_nonneg ho (q-1)) ho) +
      mul_le_mul_of_nonneg_right hpow (mul_nonneg hH.le ho)

set_option maxHeartbeats 1000000 in
private theorem fcPairTest {n m : ℕ} {z : Fin m → Space n} {s : Fin m → ℝ}
    {u v L J : Space n → ℝ} {g k : Space n → Space n} {C N Z V A b d r : ℝ}
    (hp : 2 < criticalPower n)
    (hu : HasWeakGradient u g) (hv : HasWeakGradient v k)
    (hb : ∀ i, HasWeakGradient (bubble (z i) (s i)) (bubbleGradient (z i) (s i)))
    (he : ∀ i, dirichlet (bubbleGradient (z i) (s i)) k =
      ∫ x, bubble (z i) (s i) x ^ criticalPower n * v x)
    (hr : |dirichlet g k - ∫ x, sourceTerm u x * v x| ≤ r)
    (hU : ∀ i x, 0 ≤ bubble (z i) (s i) x)
    (hC : ∀ i, fcLp (criticalPower n + 1) (bubble (z i) (s i)) C)
    (hW : fcLp (criticalPower n + 1) (remainderFun u z s) V)
    (hZ : fcLp (criticalPower n + 1) v Z)
    (hO : fcLp (dualPower n)
      (fun x => fcCross (criticalPower n) (fun j => bubble (z j) (s j) x)) A)
    (hE : fcLp (dualPower n)
      (fun x => ((∑ j, bubble (z j) (s j) x) + |remainderFun u z s x|) ^ (criticalPower n - 2) *
        |remainderFun u z s x| ^ 2) (N * V^2))
    (i : Fin m) (hi : ∀ x, |v x| ≤ bubble (z i) (s i) x)
    (hl : Integrable (fun x => L x * v x)) (hl' : (∫ x, L x * v x) = d)
    (hJ : fcCost J b)
    (hj : ∀ x, |((∑ j, bubble (z j) (s j) x) ^ criticalPower n -
      ∑ j, bubble (z j) (s j) x ^ criticalPower n) - L x| * |v x| ≤ J x) :
    let p := criticalPower n
    let M := (m : ℝ) ^ (p-1)
    |dirichlet (remainderGrad g z s) k -
      (p * potential (z i) (s i) (remainderFun u z s) v + d)| ≤
      r + (fcT p * (N * V^2 * Z) + p * ((p-1)*M) * (A * V) + b) := by
  intro p M
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : 0 ≤ p - 1 := by dsimp [p]; linarith
  have hT : 0 ≤ fcT p := by unfold fcT; positivity
  have hM : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hX : 0 ≤ p * ((p-1)*M) := by positivity
  have hc := fcCostAdd (fcCostAdd (fcCostSc hT (fcHolder (fcConj hp) hE (fcLpAbs hZ)))
    (fcCostSc hX (fcHolder (fcConj hp) hO (fcLpAbs hW)))) hJ
  have hpot := fcPot hp (hC i) (hU i) hW hv.1
  refine fcCompare hu hv hb he hr (fcSourceInt hp hu.1 hv.1)
    (fun j => (fcHolder (fcConj hp) (fcPowerLp hp (hC j) (hU j)) hZ).1)
    ((hpot.const_mul p).add hl) ?_ hc ?_
  · simp only [Pi.add_apply]
    rw [integral_add (hpot.const_mul p) hl, integral_const_mul, hl'] <;> rfl
  · intro x
    exact fcProbePt hp (fun j => hU j x) i (u x) (v x) (L x) (J x) (hi x) (hj x)

set_option maxHeartbeats 1000000 in
private theorem fcEnergyTest {n m : ℕ} {z : Fin m → Space n} {s : Fin m → ℝ}
    {u : Space n → ℝ} {g : Space n → Space n} {C N V A r : ℝ}
    (hp : 2 < criticalPower n) (hm : 0 < m)
    (hu : HasWeakGradient u g) (hw : HasWeakGradient (remainderFun u z s) (remainderGrad g z s))
    (hb : ∀ i, HasWeakGradient (bubble (z i) (s i)) (bubbleGradient (z i) (s i)))
    (he : ∀ i, dirichlet (bubbleGradient (z i) (s i)) (remainderGrad g z s) =
      ∫ x, bubble (z i) (s i) x ^ criticalPower n * remainderFun u z s x)
    (hr : |dirichlet g (remainderGrad g z s) - ∫ x, sourceTerm u x * remainderFun u z s x| ≤ r)
    (hU : ∀ i x, 0 ≤ bubble (z i) (s i) x)
    (hC : ∀ i, fcLp (criticalPower n + 1) (bubble (z i) (s i)) C)
    (hW : fcLp (criticalPower n + 1) (remainderFun u z s) V)
    (hO : fcLp (dualPower n)
      (fun x => fcCross (criticalPower n) (fun j => bubble (z j) (s j) x)) A)
    (hE : fcLp (dualPower n)
      (fun x => ((∑ j, bubble (z j) (s j) x) + |remainderFun u z s x|) ^ (criticalPower n - 2) *
        |remainderFun u z s x| ^ 2) (N * V^2)) :
    let p := criticalPower n
    let M := (m : ℝ) ^ (p-1)
    let w := remainderFun u z s
    gradientError g z s ^ 2 ≤
      r + (fcT p * (N * V^2 * V) + p * M * (A * V) +
        p * M * ∑ i, potential (z i) (s i) w w) := by
  intro p M w
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : 0 ≤ p - 1 := by dsimp [p]; linarith
  have hT : 0 ≤ fcT p := by unfold fcT; positivity
  have hM : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hY : 0 ≤ p * M := by positivity
  have hc := fcCostAdd (fcCostAdd (fcCostSc hT (fcHolder (fcConj hp) hE (fcLpAbs hW)))
    (fcCostSc hY (fcHolder (fcConj hp) hO (fcLpAbs hW))))
      (fcCostSc hY (fcCostSum
        (f := fun i x => bubble (z i) (s i) x ^ (p-1) * w x * w x)
        (a := fun i => potential (z i) (s i) w w)
        (fun i => ⟨fcPot hp (hC i) (hU i) hW hw.1, le_rfl⟩)))
  have h := fcCompare hu hw hb he hr (fcSourceInt hp hu.1 hw.1)
    (fun j => (fcHolder (fcConj hp) (fcPowerLp hp (hC j) (hU j)) hW).1)
    (D := fun _ => 0) (d := 0) (by simp) (by simp) hc
    (fun x => fcEnergyPt hp (fun j => hU j x) ⟨0, hm⟩ (u x))
  rw [sub_zero] at h
  rw [show gradientError g z s = gradientNorm (remainderGrad g z s) from rfl, fcSquare]
  exact (le_abs_self _).trans h

set_option maxHeartbeats 4000000 in

theorem forcingEstimates (n m : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) (hm : 0 < m)
    (he : EnergyEstimates n) (hp : ProfileEstimates n) (hpairs : PairEstimates n) :
    ∃ H : ℝ, 0 < H ∧ ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧
      ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
      ∀ (z : Fin m → Space n) (s : Fin m → ℝ), (∀ i, 0 < s i) →
        gradientError g z s ≤ d → totalWeight z s ≤ d →
        let w := remainderFun u z s
        let h := remainderGrad g z s
        let W := gradientError g z s
        let Q := totalWeight z s
        let R := residualNorm u g + W ^ 2
        HasWeakGradient w h ∧
        (∀ i, ProbeBound (z i) (s i) w h (H * (R + Q))) ∧
        W ^ 2 ≤ H * (R + Q) * W + H * ∑ i, potential (z i) (s i) w w ∧
        ∀ i, ∑ j, interactionMoment z s i j ≤ H * R + η * Q := by
  have hcrit := fcCrit hn hn'
  let p := criticalPower n
  let q := dualPower n
  have hp2 : 2 < p := hcrit
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq : 1 < q := (lt_div_iff₀ hp0).mpr (by linarith)
  obtain ⟨S, hS, energy⟩ := he
  obtain ⟨C, hC, profile⟩ := hp
  obtain ⟨b, B, hb, hB, pairs⟩ := hpairs
  let Z := 1 + C + S + S * C
  let M := (m : ℝ) ^ (p-1)
  let N := ((m : ℝ) * C + S) ^ (p-2)
  have hM : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hN : 0 ≤ N := Real.rpow_nonneg (by positivity) _
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hT : 0 ≤ fcT p := by unfold fcT; positivity
  have hD : 0 ≤ fcD p M := by unfold fcD; positivity
  have hY : 0 ≤ p * M := by positivity
  have hX : 0 ≤ p * ((p-1)*M) := by positivity
  obtain ⟨H, hH, hc⟩ := fcConstants hq hT hN hS.le hX hY hD hB.le hZ
  refine ⟨H, hH, ?_⟩
  intro η hη
  obtain ⟨d, hd, hd1, hbound⟩ := hc η hη
  refine ⟨d, hd, ?_⟩
  intro u g hu z s hs hw' hq'
  let U := fun i => bubble (z i) (s i)
  let w := remainderFun u z s
  let h := remainderGrad g z s
  let W := gradientError g z s
  let Q := totalWeight z s
  let ρ := residualNorm u g
  let O := fun x => fcCross p (fun j => U j x)
  have hρ : 0 ≤ ρ := (energy u g hu).2.2.1
  have hw : 0 ≤ W := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := fcMPos hs
  obtain ⟨hprobe, hen, hrow⟩ := hbound ρ W Q hρ hw hQ hw' hq'
  have hU (i x) : 0 ≤ U i x := (fcBpos (z i) (hs i) x hn).le
  have hbub (i) : HasWeakGradient (U i) (bubbleGradient (z i) (s i)) :=
    (profile (z i) (s i) (hs i)).1
  have hC' (i) : fcLp (p+1) (U i) C :=
    ⟨(hbub i).1, (profile (z i) (s i) (hs i)).2.1⟩
  have heq (v k) (hv : HasWeakGradient v k) (i) :
      dirichlet (bubbleGradient (z i) (s i)) k = ∫ x, (U i x) ^ p * v x :=
    (profile (z i) (s i) (hs i)).2.2.1 v k hv
  have hrem : HasWeakGradient w h := fcWeak hcrit hu hbub
  have hW : fcLp (p+1) w (S * W) := ⟨hrem.1, (energy w h hrem).2.1⟩
  have hO : fcLp q O (B*Q) := by
    apply fcOverlap hs hq.le
    intro i j
    have hij := pairs (z i) (z j) (s i) (s j) (hs i) (hs j)
    exact ⟨hij.2.2.1, hij.2.2.2.1⟩
  have hSum : fcLp (p+1) (fun x => ∑ i, U i x) ((m:ℝ) * C) := by
    simpa using fcLpSum (by linarith : 1 ≤ p+1) (f := U) (a := fun _ => C) hC'
  have hSum' : fcLp (p+1) (fun x => (∑ i, U i x) + |w x|) ((m:ℝ)*C+S) := by
    have hh := fcLpAdd (by linarith : 1 ≤ p+1) hSum (fcLpAbs hW)
    exact ⟨hh.1, hh.2.trans (add_le_add le_rfl (mul_le_of_le_one_right hS.le (hw'.trans hd1)))⟩
  have hE := fcProdSq hp2 hSum' hW
    (fun x => add_nonneg (Finset.sum_nonneg fun i _ => hU i x) (abs_nonneg _))
  have hres := (energy u g hu).2.2.2
  have hres' (v k) (hv : HasWeakGradient v k) (hk : gradientNorm k ≤ Z) :
      |dirichlet g k - ∫ x, sourceTerm u x * v x| ≤ ρ * Z :=
    (hres v k hv).trans (mul_le_mul_of_nonneg_left hk hρ)
  refine ⟨hrem, ?_, ?_, ?_⟩
  · intro i v k hv hk hi
    have hk' : gradientNorm k ≤ Z := hk.trans (by dsimp [Z]; linarith [mul_pos hS hC])
    have hv' : fcLp (p+1) v Z :=
      ⟨hv.1, (energy v k hv).2.1.trans
        ((mul_le_of_le_one_right hS.le hk).trans (by dsimp [Z]; linarith [mul_pos hS hC]))⟩
    have hJ := fcCostSc hY (fcHolder (fcConj hp2) hO (fcLpAbs hv'))
    have hh := fcPairTest hcrit hu hv hbub (heq v k hv) (hres' v k hv hk')
      hU hC' hW hv' hO hE i hi (L := fun _ => 0) (d := 0)
      (by simp) (by simp) hJ (by
        intro x
        obtain ⟨h0, h1, _⟩ := fcArray hp2 (fun j => hU j x) i
        rw [sub_zero, abs_of_nonneg h0, ← mul_assoc (p*M)]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    simpa only [add_zero] using hh.trans hprobe
  · have hP : 0 ≤ ∑ i, potential (z i) (s i) w w := by
      refine Finset.sum_nonneg fun i _ => integral_nonneg fun x => ?_
      rw [mul_assoc, ← sq]
      exact mul_nonneg (Real.rpow_nonneg (hU i x) _) (sq_nonneg _)
    exact (fcEnergyTest hcrit hm hu hrem hbub (heq w h hrem) (hres w h hrem)
      hU hC' hW hO hE).trans (hen _ hP)
  · intro i
    let v := tangentMode (z i) (s i) 0 1
    let k := partialDeriv v
    obtain ⟨hv, _, hk, _, heig⟩ := (profile (z i) (s i) (hs i)).2.2.2 0 1
    have hk' : gradientNorm k ≤ C := by simpa [modeSize, k, v] using hk
    have hk'' : gradientNorm k ≤ Z := hk'.trans (by dsimp [Z]; linarith [mul_pos hS hC])
    have hi (x) : |v x| ≤ U i x := fcTBound _ _ _ (hU i x)
    have hv' : fcLp (p+1) v Z := by
      refine ⟨hv.1, ?_⟩
      exact (energy v k hv).2.1.trans
        ((mul_le_mul_of_nonneg_left hk' hS.le).trans (by dsimp [Z]; linarith))
    obtain ⟨hl, hl'⟩ := fcMoment hcrit hU i
      (fun j => fcPot hcrit (hC' i) (hU i) (hC' j) hv.1)
    have hJ := fcCostSc hD (fcPowCost (by linarith : 0 < q) hO)
    have hh := fcPairTest hcrit hu hv hbub (heq v k hv) (hres' v k hv hk'')
      hU hC' hW hv' hO hE i hi
      (L := fun x => p * (U i x ^ (p-1) * ((∑ j, U j x) - U i x)))
      hl hl' hJ (by
        intro x
        have h0 : 0 ≤ O x := by
          have hh' : U i x ≤ ∑ j, U j x :=
            Finset.single_le_sum (fun j _ => hU j x) (Finset.mem_univ i)
          exact (mul_nonneg (Real.rpow_nonneg (hU i x) (p-1))
            (sub_nonneg.mpr hh')).trans (fcCrossGe p (fun j => hU j x) i)
        rw [abs_of_nonneg h0]
        exact (mul_le_mul_of_nonneg_left (hi x) (abs_nonneg _)).trans
          (fcDilate hp2 (fun j => hU j x) i))
    have hid : dirichlet h k = p * potential (z i) (s i) w v := heig w h hrem
    have hfinal : |dirichlet h k - (p * potential (z i) (s i) w v +
        p * ∑ j, interactionMoment z s i j)| ≤ H * (ρ + W^2) + η * Q := hh.trans hrow
    rw [hid, sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos hp0] at hfinal
    exact ((le_abs_self _).trans
      (le_mul_of_one_le_left (abs_nonneg _) (by linarith : 1 ≤ p))).trans hfinal

private noncomputable def scaleRank {m : ℕ} (s : Fin m → ℝ) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j => s i < s j).card

private theorem scaleRank_lt {m : ℕ} {s : Fin m → ℝ} {i j : Fin m}
    (h : s j < s i) : scaleRank s i < scaleRank s j := by
  unfold scaleRank
  apply Finset.card_lt_card
  constructor
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp hk).2⟩
  · intro hs
    exact lt_irrefl (s i) (Finset.mem_filter.mp
      (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))).2

private theorem weightedPair {m : ℕ} {s d : Fin m → ℝ} {b B a : ℝ}
    {q f : Fin m → Fin m → ℝ}
    (hb : 0 < b) (ha : 0 < a)
    (hd : ∀ i, a ≤ d i)
    (hstep : ∀ i j, s j < s i → d j * B ≤ d i * (b / 2))
    (hq : ∀ i j, 0 ≤ q i j) (hs : ∀ i j, q i j = q j i)
    (hlo : ∀ i j, -(B * q i j) ≤ f i j)
    (hhi : ∀ i j, s j ≤ s i → b * q i j ≤ f i j)
    (i j : Fin m) (h : s j ≤ s i) :
    a * (b / 2) * q i j ≤ d i * f i j + d j * f j i := by
  have hi := (ha.le.trans (hd i))
  have hj := (ha.le.trans (hd j))
  have hl := mul_le_mul_of_nonneg_left (hhi i j h) hi
  have hbase := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hd i) (half_pos hb).le) (hq i j)
  rcases lt_or_eq_of_le h with hlt | heq
  · have hr := mul_le_mul_of_nonneg_left (hlo j i) hj
    rw [hs j i] at hr
    have hcut := mul_le_mul_of_nonneg_right (hstep i j hlt) (hq i j)
    linear_combination hbase + hl + hr + hcut
  · have hr := mul_nonneg hj ((mul_nonneg hb.le (hq j i)).trans (hhi j i heq.ge))
    have hpos := mul_nonneg hi (mul_nonneg hb.le (hq i j))
    linear_combination hbase + hl + hr + hpos / 2

theorem controlRows (m : ℕ) (b B : ℝ) (hb : 0 < b) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (s : Fin m → ℝ) (q f : Fin m → Fin m → ℝ) (A : ℝ), 0 ≤ A →
        (∀ i j, 0 ≤ q i j) → (∀ i j, q i j = q j i) →
        (∀ i j, -(B * q i j) ≤ f i j) →
        (∀ i j, s j ≤ s i → b * q i j ≤ f i j) →
        (∀ i, ∑ j, f i j ≤ A) →
        ∑ i, ∑ j, q i j ≤ K * A := by
  let θ := min (1 : ℝ) ((b / 2) / B)
  have hθ : 0 < θ := lt_min zero_lt_one (div_pos (half_pos hb) hB)
  have h1 : θ ≤ 1 := min_le_left _ _
  have hθB : θ * B ≤ b / 2 := (le_div_iff₀ hB).mp (min_le_right _ _)
  let a := θ ^ m
  have ha : 0 < a := pow_pos hθ m
  let c := a * (b / 2)
  have hc : 0 < c := mul_pos ha (half_pos hb)
  refine ⟨(2 * (m : ℝ) + 1) / c, by positivity, ?_⟩
  intro s q f A hA hq hs hlo hhi hrow
  let d := fun i => θ ^ scaleRank s i
  have hd (i) : a ≤ d i := by
    have hr : scaleRank s i ≤ m := by
      unfold scaleRank
      simpa using Finset.card_le_card
        (Finset.filter_subset (fun j => s i < s j) Finset.univ)
    exact pow_le_pow_of_le_one hθ.le h1 hr
  have hstep (i j) (h : s j < s i) : d j * B ≤ d i * (b / 2) := by
    have hpow : d j ≤ d i * θ := by
      dsimp [d]
      rw [← pow_succ]
      exact pow_le_pow_of_le_one hθ.le h1 (scaleRank_lt h)
    calc
      d j * B ≤ d i * θ * B := mul_le_mul_of_nonneg_right hpow hB.le
      _ = d i * (θ * B) := mul_assoc _ _ _
      _ ≤ d i * (b / 2) := mul_le_mul_of_nonneg_left hθB (ha.le.trans (hd i))
  have hp (i j) : c * q i j ≤ d i * f i j + d j * f j i := by
    rcases le_total (s j) (s i) with h | h
    · exact weightedPair hb ha hd hstep hq hs hlo hhi i j h
    · rw [hs i j, add_comm]
      exact weightedPair hb ha hd hstep hq hs hlo hhi j i h
  have hu : ∑ i, ∑ j, d i * f i j ≤ (m : ℝ) * A := by
    calc
      _ ≤ ∑ _i : Fin m, A := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hrow i) (ha.le.trans (hd i))).trans
          (mul_le_of_le_one_left hA (pow_le_one₀ hθ.le h1))
      _ = _ := by simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
  calc
    _ = ∑ i, ∑ j, c * q i j := by simp only [Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, (d i * f i j + d j * f j i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j
    _ = (∑ i, ∑ j, d i * f i j) + ∑ j, ∑ i, d i * f i j := by
      simp only [Finset.sum_add_distrib]
    _ ≤ (2 * (m : ℝ) + 1) * A := by
      have hv : ∑ j, ∑ i, d i * f i j ≤ (m : ℝ) * A := by
        rw [Finset.sum_comm]
        exact hu
      linear_combination hu + hv + hA

private theorem weight_nonneg {n m : ℕ} {z : Fin m → Space n} {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) (i j : Fin m) : 0 ≤ interactionWeight z s i j := by
  unfold interactionWeight
  split
  · exact le_rfl
  · unfold pairSize
    apply Real.rpow_nonneg
    have hi := hs i
    have hj := hs j
    have hdist : 0 ≤ squaredDistance (z i) (z j) :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    positivity

private theorem weight_symm {n m : ℕ} (z : Fin m → Space n) (s : Fin m → ℝ)
    (i j : Fin m) : interactionWeight z s i j = interactionWeight z s j i := by
  have hd : squaredDistance (z i) (z j) = squaredDistance (z j) (z i) := by
    unfold squaredDistance
    exact Finset.sum_congr rfl fun k _ => by ring
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [interactionWeight, if_neg hij, if_neg (Ne.symm hij), pairSize]
    rw [hd, add_comm (s i / s j), mul_comm (s i) (s j)]

private theorem entry_le_total {n m : ℕ} {z : Fin m → Space n} {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) (i j : Fin m) : interactionWeight z s i j ≤ totalWeight z s := by
  have hq : ∀ i j, 0 ≤ interactionWeight z s i j := weight_nonneg hs
  exact (Finset.single_le_sum (f := interactionWeight z s i)
    (fun k _ => hq i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, interactionWeight z s k l)
        (fun k _ => Finset.sum_nonneg fun l _ => hq k l) (Finset.mem_univ i))

private theorem halfFactor {a : ℝ} (ha : 0 < a) : ∃ t : ℝ, 0 < t ∧ a * t = 1 / 2 := by
  refine ⟨(1 / 2) / a, by positivity, ?_⟩
  field_simp

private theorem energyBound {W A P L ε : ℝ} (hA : 0 ≤ A)
    (hP : 0 < P) (hL : 0 < L) (he : P * ε = 1 / 2)
    (h : W ^ 2 ≤ A * W + P * (L * A ^ 2 + ε * W ^ 2)) :
    W ≤ (2 * (1 + P * L)) * A := by
  rw [mul_add P, ← mul_assoc P ε, he, ← mul_assoc P L] at h
  rcases le_or_gt W A with hwa | hwa
  · exact hwa.trans (le_mul_of_one_le_left hA (by nlinarith only [mul_pos hP hL]))
  · have hs := mul_le_mul_of_nonneg_left hwa.le hA
    have hm := mul_le_mul_of_nonneg_left hs (mul_pos hP hL).le
    apply le_of_mul_le_mul_right _ (hA.trans_lt hwa)
    rw [← sq]
    rw [← sq] at hm
    linear_combination 2 * hm + 2 * h

private theorem closeEstimates {W Q ρ B D E ζ : ℝ}
    (hW : 0 ≤ W) (hQ : 0 ≤ Q) (hB : 0 < B) (hD : 0 < D) (hE : 0 < E)
    (hz : (E * (1 + D) + B * D) * ζ = 1 / 2) (hw : W ≤ ζ)
    (hq : Q ≤ D * (ρ + W ^ 2)) (he : W ≤ E * ((ρ + W ^ 2) + Q)) :
    W + B * Q ≤ 2 * (E * (1 + D) + B * D) * ρ := by
  let J := E * (1 + D) + B * D
  have hJ : 0 < J := by unfold J; positivity
  have h1 : W + B * Q ≤ J * (ρ + W ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left hq hB.le
    have h3 := mul_le_mul_of_nonneg_left hq hE.le
    unfold J
    linear_combination he + h2 + h3
  have h4 : J * W ^ 2 ≤ 1 / 2 * W := by
    rw [sq, ← mul_assoc, ← hz]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hJ.le) hW
  change W + B * Q ≤ 2 * J * ρ
  have hbq := mul_nonneg hB.le hQ
  linear_combination 2 * h1 + 2 * h4 + hbq

set_option maxHeartbeats 800000 in
theorem main_proof : type_of% @OMA.S_arxiv_1905_08203.main := by
  intro n m hn hn' hm
  have he := energyEstimates n hn hn'
  obtain ⟨hp, hspec⟩ := oneBubble n hn hn' he
  have hpair := twoBubbles n hn hn'
  have hchoose := chooseParameters n m hn hn' hm he hp hpair
  obtain ⟨H, hH, hforce⟩ := forcingEstimates n m hn hn' hm he hp hpair
  obtain ⟨b, B, hb, hB, hpairs⟩ := hpair
  obtain ⟨K, hK, hrows⟩ := controlRows m b B hb hB
  obtain ⟨η, hη, hKη⟩ := halfFactor hK
  obtain ⟨d, hd, htests⟩ := hforce η hη
  let P := H * (m : ℝ)
  have hP : 0 < P := mul_pos hH (by exact_mod_cast hm)
  obtain ⟨ε, hε, hPε⟩ := halfFactor hP
  obtain ⟨L, hL, hlow⟩ := hspec ε hε
  let D := 2 * K * H
  let E := 2 * (1 + P * L) * H
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := by unfold E; positivity
  have hJ : 0 < E * (1 + D) + B * D := by positivity
  obtain ⟨ζ, hζ, hJζ⟩ := halfFactor hJ
  obtain ⟨δ, hδ, select⟩ := hchoose (min d (min b ζ)) (lt_min hd (lt_min hb hζ))
  refine ⟨δ, 2 * (E * (1 + D) + B * D), hδ, by positivity, ?_⟩
  intro u g hu z₀ s₀ hs₀ hi hsmall
  obtain ⟨z, s, hs, hw, hq, horth⟩ := select u g hu z₀ s₀ hs₀ hi hsmall
  obtain ⟨S, _, hres⟩ := he
  have hρ := (hres u g hu).2.2.1
  let W := gradientError g z s
  let Q := totalWeight z s
  let R := residualNorm u g + W ^ 2
  let A := H * (R + Q)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hnon : ∀ i j, 0 ≤ interactionWeight z s i j := weight_nonneg hs
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnon i j
  have hR : 0 ≤ R := add_nonneg hρ (sq_nonneg _)
  have hA : 0 ≤ A := mul_nonneg hH.le (add_nonneg hR hQ)
  obtain ⟨hrem, hprobe, hen, hdil⟩ := htests u g hu z s hs
    (hw.trans (min_le_left _ _)) (hq.trans (min_le_left _ _))
  have hqb : Q ≤ b := hq.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrow : Q ≤ K * (H * R + η * Q) := by
    refine hrows s (interactionWeight z s) (interactionMoment z s) (H * R + η * Q) (by positivity)
      hnon (weight_symm z s) ?_ ?_ hdil
    · intro i j
      by_cases hij : i = j
      · simp [interactionWeight, interactionMoment, hij]
      · simp only [interactionWeight, interactionMoment, if_neg hij]
        exact (hpairs (z i) (z j) (s i) (s j) (hs i) (hs j)).2.2.2.2.1
    · intro i j hij
      by_cases h : i = j
      · simp [interactionWeight, interactionMoment, h]
      · have hsmallij := (entry_le_total (z := z) hs i j).trans hqb
        simp only [interactionWeight, interactionMoment, if_neg h] at hsmallij ⊢
        exact (hpairs (z i) (z j) (s i) (s j) (hs i) (hs j)).2.2.2.2.2 hij hsmallij
  have hQbound : Q ≤ D * R := by
    rw [mul_add, ← mul_assoc K η, hKη] at hrow
    unfold D
    linear_combination 2 * hrow
  let w := remainderFun u z s
  have hpot : ∑ i, potential (z i) (s i) w w ≤ (m : ℝ) * (L * A ^ 2 + ε * W ^ 2) := by
    calc
      _ ≤ ∑ _i : Fin m, (L * A ^ 2 + ε * W ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact hlow (z i) (s i) (hs i) w (remainderGrad g z s) hrem (horth i) A hA (hprobe i)
      _ = _ := by simp [mul_add]
  have hWbound : W ≤ E * (R + Q) := by
    have hsq : W ^ 2 ≤ A * W + P * (L * A ^ 2 + ε * W ^ 2) := by
      unfold P
      rw [mul_assoc H (m : ℝ)]
      exact hen.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpot hH.le))
    unfold E
    rw [mul_assoc _ H]
    exact energyBound hA hP hL hPε hsq
  have hwζ : W ≤ ζ := hw.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hall := closeEstimates hW hQ hB hD hE hJζ hwζ hQbound hWbound
  refine ⟨z, s, hs, (le_add_of_nonneg_right (mul_nonneg hB.le hQ)).trans hall, ?_⟩
  intro i j hij
  have hentry := entry_le_total (z := z) hs i j
  simp only [interactionWeight, if_neg hij] at hentry
  exact (hpairs (z i) (z j) (s i) (s j) (hs i) (hs j)).2.1.trans
    ((mul_le_mul_of_nonneg_left hentry hB.le).trans ((le_add_of_nonneg_left hW).trans hall))

end OMA.S_arxiv_1905_08203
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08203.main := OMA.S_arxiv_1905_08203.main_proof
