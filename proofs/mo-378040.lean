import OMAStatements.S_mo_378040
import Mathlib

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

namespace OMA378040

open OMA.S_mo_378040

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

abbrev pp (s : SignedMeasure X) : Measure X := s.toJordanDecomposition.posPart
abbrev nn (s : SignedMeasure X) : Measure X := s.toJordanDecomposition.negPart

lemma jd (s : SignedMeasure X) : (pp s).toSignedMeasure - (nn s).toSignedMeasure = s :=
  s.toSignedMeasure_toJordanDecomposition

lemma sI_def (s : SignedMeasure X) (φ : Tests X) :
    signedIntegral s φ = (∫ x, φ x ∂(pp s)) - ∫ x, φ x ∂(nn s) := rfl

lemma rep (s : SignedMeasure X) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : s = μ.toSignedMeasure - ν.toSignedMeasure) (φ : Tests X) :
    signedIntegral s φ = (∫ x, φ x ∂μ) - ∫ x, φ x ∂ν := by
  have h2 : (μ + nn s).toSignedMeasure = (pp s + ν).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    have h1 := (jd s).trans h
    rw [sub_eq_sub_iff_add_eq_add] at h1
    exact h1.symm
  have h3 : μ + nn s = pp s + ν := Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 h2
  have h4 : ∫ x, φ x ∂(μ + nn s) = ∫ x, φ x ∂(pp s + ν) := by rw [h3]
  rw [integral_add_measure (φ.integrable _) (φ.integrable _),
    integral_add_measure (φ.integrable _) (φ.integrable _)] at h4
  rw [sI_def]
  linarith

def N (s : SignedMeasure X) : ℝ := (s.totalVariation univ).toReal

lemma N_eq (s : SignedMeasure X) : N s = (pp s).real univ + (nn s).real univ := by
  unfold N SignedMeasure.totalVariation
  exact measureReal_add_apply

lemma N_nonneg (s : SignedMeasure X) : 0 ≤ N s := ENNReal.toReal_nonneg

def Jfun (s : SignedMeasure X) : Tests X →ₗ[ℝ] ℝ where
  toFun φ := signedIntegral s φ
  map_add' φ ψ := by
    rw [sI_def, sI_def, sI_def]
    have h1 : ∀ μ : Measure X, IsFiniteMeasure μ →
        ∫ x, (φ + ψ) x ∂μ = (∫ x, φ x ∂μ) + ∫ x, ψ x ∂μ := by
      intro μ _
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      exact integral_add (φ.integrable _) (ψ.integrable _)
    rw [h1 _ inferInstance, h1 _ inferInstance]
    ring
  map_smul' c φ := by
    rw [sI_def, sI_def]
    have h1 : ∀ μ : Measure X, ∫ x, (c • φ) x ∂μ = c * ∫ x, φ x ∂μ := by
      intro μ
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]
      exact integral_const_mul c _
    rw [h1, h1]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

lemma Jfun_apply (s : SignedMeasure X) (φ : Tests X) : Jfun s φ = signedIntegral s φ := rfl

lemma Jfun_bound (s : SignedMeasure X) (φ : Tests X) : ‖Jfun s φ‖ ≤ N s * ‖φ‖ := by
  have h1 : ‖∫ x, φ x ∂(pp s)‖ ≤ ‖φ‖ * (pp s).real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => φ.norm_coe_le_norm x)
  have h2 : ‖∫ x, φ x ∂(nn s)‖ ≤ ‖φ‖ * (nn s).real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => φ.norm_coe_le_norm x)
  rw [Jfun_apply, sI_def, N_eq]
  calc ‖(∫ x, φ x ∂(pp s)) - ∫ x, φ x ∂(nn s)‖
      ≤ ‖∫ x, φ x ∂(pp s)‖ + ‖∫ x, φ x ∂(nn s)‖ := norm_sub_le _ _
    _ ≤ ‖φ‖ * (pp s).real univ + ‖φ‖ * (nn s).real univ := add_le_add h1 h2
    _ = ((pp s).real univ + (nn s).real univ) * ‖φ‖ := by ring

def Jc (s : SignedMeasure X) : Tests X →L[ℝ] ℝ := (Jfun s).mkContinuous (N s) (Jfun_bound s)

lemma Jc_apply (s : SignedMeasure X) (φ : Tests X) : Jc s φ = signedIntegral s φ := rfl

lemma Jc_norm_le (s : SignedMeasure X) : ‖Jc s‖ ≤ N s :=
  LinearMap.mkContinuous_norm_le _ (N_nonneg s) _

lemma sI_add (s t : SignedMeasure X) (φ : Tests X) :
    signedIntegral (s + t) φ = signedIntegral s φ + signedIntegral t φ := by
  have h : s + t = (pp s + pp t).toSignedMeasure - (nn s + nn t).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    calc s + t = ((pp s).toSignedMeasure - (nn s).toSignedMeasure)
          + ((pp t).toSignedMeasure - (nn t).toSignedMeasure) := by rw [jd s, jd t]
      _ = _ := by abel
  rw [rep (s + t) _ _ h φ, integral_add_measure (φ.integrable _) (φ.integrable _),
    integral_add_measure (φ.integrable _) (φ.integrable _), sI_def, sI_def]
  ring

lemma sI_neg (s : SignedMeasure X) (φ : Tests X) :
    signedIntegral (-s) φ = -signedIntegral s φ := by
  have h : -s = (nn s).toSignedMeasure - (pp s).toSignedMeasure := by
    calc -s = -((pp s).toSignedMeasure - (nn s).toSignedMeasure) := by rw [jd s]
      _ = _ := by abel
  rw [rep (-s) _ _ h φ, sI_def]
  ring

lemma toSM_smul (r : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ] :
    (r • μ).toSignedMeasure = (r : ℝ) • μ.toSignedMeasure := by
  ext i hi
  rw [Measure.toSignedMeasure_apply_measurable hi, _root_.smul_apply,
    Measure.toSignedMeasure_apply_measurable hi, measureReal_nnreal_smul_apply]
  rfl

lemma sI_smul_nn (r : ℝ≥0) (s : SignedMeasure X) (φ : Tests X) :
    signedIntegral ((r : ℝ) • s) φ = (r : ℝ) * signedIntegral s φ := by
  have h : (r : ℝ) • s = (r • pp s).toSignedMeasure - (r • nn s).toSignedMeasure := by
    ext i hi
    have h0 := congrArg (fun v : SignedMeasure X => v i) (jd s)
    simp only [_root_.sub_apply] at h0
    rw [toSM_smul, toSM_smul, _root_.sub_apply, _root_.smul_apply, _root_.smul_apply,
      _root_.smul_apply, ← h0, smul_sub]
  rw [rep ((r : ℝ) • s) _ _ h φ, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    sI_def, NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]
  ring

lemma sI_smul (c : ℝ) (s : SignedMeasure X) (φ : Tests X) :
    signedIntegral (c • s) φ = c * signedIntegral s φ := by
  rcases le_or_gt 0 c with hc | hc
  · have h := sI_smul_nn ⟨c, hc⟩ s φ
    exact h
  · obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ) = -c := ⟨⟨-c, by linarith⟩, rfl⟩
    have h := sI_smul_nn r s φ
    have h2 : c • s = -((r : ℝ) • s) := by
      rw [hr]
      ext i hi
      simp
    rw [h2, sI_neg, h, hr]
    ring

def J : SignedMeasure X →ₗ[ℝ] TestDual X where
  toFun := Jc
  map_add' s t := by
    ext φ
    exact sI_add s t φ
  map_smul' c s := by
    ext φ
    exact sI_smul c s φ

lemma J_apply (s : SignedMeasure X) (φ : Tests X) : J s φ = signedIntegral s φ := rfl

lemma J_norm_le (s : SignedMeasure X) : ‖J s‖ ≤ N s := Jc_norm_le s

lemma hahn (s : SignedMeasure X) : ∃ A, MeasurableSet A ∧ pp s Aᶜ = 0 ∧ nn s A = 0 := by
  obtain ⟨Z, hZ, hpZ, hnZ⟩ := s.toJordanDecomposition.mutuallySingular
  exact ⟨Zᶜ, hZ.compl, by rw [compl_compl]; exact hpZ, hnZ⟩

lemma real_zero {μ : Measure X} {B : Set X} (h : μ B = 0) : μ.real B = 0 := by
  simp [Measure.real, h]

lemma N_hahn (s : SignedMeasure X) : ∃ A, MeasurableSet A ∧ N s = s A - s Aᶜ := by
  obtain ⟨A, hA, hpA, hnA⟩ := hahn s
  refine ⟨A, hA, ?_⟩
  rw [s.apply_eq_posPart_real_sub_negPart_real hA,
    s.apply_eq_posPart_real_sub_negPart_real hA.compl, N_eq]
  have h1 := measureReal_add_measureReal_compl (μ := pp s) hA
  have h2 := measureReal_add_measureReal_compl (μ := nn s) hA
  have h3 : (pp s).real Aᶜ = 0 := real_zero hpA
  have h4 : (nn s).real A = 0 := real_zero hnA
  show (pp s).real univ + (nn s).real univ
    = (pp s).real A - (nn s).real A - ((pp s).real Aᶜ - (nn s).real Aᶜ)
  linarith

lemma abs_apply_le (s : SignedMeasure X) {B : Set X} (hB : MeasurableSet B) :
    |s B| ≤ (s.totalVariation).real B := by
  rw [s.apply_eq_posPart_real_sub_negPart_real hB]
  have h1 : (s.totalVariation).real B = (pp s).real B + (nn s).real B := by
    unfold SignedMeasure.totalVariation
    exact measureReal_add_apply
  rw [h1, abs_le]
  have h2 : 0 ≤ (pp s).real B := measureReal_nonneg
  have h3 : 0 ≤ (nn s).real B := measureReal_nonneg
  constructor <;> linarith

lemma two_abs_le (s : SignedMeasure X) {B : Set X} (hB : MeasurableSet B) :
    |s B| + |s Bᶜ| ≤ N s := by
  have h1 := abs_apply_le s hB
  have h2 := abs_apply_le s hB.compl
  have h3 := measureReal_add_measureReal_compl (μ := s.totalVariation) hB
  have h4 : N s = (s.totalVariation).real univ := rfl
  linarith

lemma sum_abs_le (s : SignedMeasure X) (f : ℕ → Set X) (hm : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) (F : Finset ℕ) :
    ∑ i ∈ F, |s (f i)| ≤ N s := by
  calc ∑ i ∈ F, |s (f i)| ≤ ∑ i ∈ F, (s.totalVariation).real (f i) :=
        Finset.sum_le_sum fun i _ => abs_apply_le s (hm i)
    _ = (s.totalVariation).real (⋃ i ∈ F, f i) :=
        (measureReal_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hm i)).symm
    _ ≤ (s.totalVariation).real univ := measureReal_mono (subset_univ _)
    _ = N s := rfl

lemma int_lower (μ : Measure X) [IsFiniteMeasure μ] (φ : Tests X) (F : Set X)
    (hF : MeasurableSet F) (h1 : ∀ x ∈ F, φ x = 1) (hb : ∀ x, -1 ≤ φ x) :
    μ.real F - μ.real Fᶜ ≤ ∫ x, φ x ∂μ := by
  rw [← integral_add_compl hF (φ.integrable μ)]
  have e1 : ∫ x in F, φ x ∂μ = μ.real F := by
    rw [setIntegral_congr_fun hF (fun x hx => h1 x hx)]
    simp
  have e2 : -μ.real Fᶜ ≤ ∫ x in Fᶜ, φ x ∂μ := by
    have h := setIntegral_mono_on (μ := μ) (s := Fᶜ) (f := fun _ => (-1 : ℝ)) (g := fun x => φ x)
      (integrableOn_const (by finiteness)) (φ.integrable μ).integrableOn hF.compl
      (fun x _ => hb x)
    simpa using h
  linarith

lemma int_upper (μ : Measure X) [IsFiniteMeasure μ] (φ : Tests X) (G : Set X)
    (hG : MeasurableSet G) (h1 : ∀ x ∈ G, φ x = -1) (hb : ∀ x, φ x ≤ 1) :
    ∫ x, φ x ∂μ ≤ -(μ.real G - μ.real Gᶜ) := by
  have h := int_lower μ (-φ) G hG (fun x hx => by simp [h1 x hx])
    (fun x => by simpa using hb x)
  have h2 : ∫ x, (-φ) x ∂μ = -∫ x, φ x ∂μ := by
    simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply]
    exact integral_neg _
  rw [h2] at h
  linarith

lemma reg (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hAc : μ Aᶜ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F, F ⊆ A ∧ IsClosed F ∧ μ.real univ < μ.real F + δ ∧ μ.real Fᶜ < δ := by
  obtain ⟨F, hFA, hFc, hF⟩ := hA.exists_isClosed_lt_add (μ := μ) (measure_ne_top _ _)
    (ε := ENNReal.ofReal δ) (by simpa using hδ)
  have h1 := ENNReal.toReal_strict_mono (by finiteness) hF
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le] at h1
  have h2 := measureReal_add_measureReal_compl (μ := μ) hA
  have h3 : μ.real Aᶜ = 0 := real_zero hAc
  have h4 := measureReal_compl (μ := μ) hFc.measurableSet
  have h5 : μ.real A < μ.real F + δ := h1
  exact ⟨F, hFA, hFc, by linarith, by linarith⟩

lemma N_le_norm (s : SignedMeasure X) : N s ≤ ‖J s‖ := by
  obtain ⟨A, hA, hpA, hnA⟩ := hahn s
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨F, hFA, hFc, hF1, hF2⟩ := reg (pp s) hA hpA hδ
  obtain ⟨G, hGA, hGc, hG1, hG2⟩ := reg (nn s) hA.compl (by rw [compl_compl]; exact hnA) hδ
  have hdisj : Disjoint G F := Set.disjoint_left.2 fun x hxG hxF => hGA hxG (hFA hxF)
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed hGc hFc hdisj
  obtain ⟨φ, hφ⟩ : ∃ φ : Tests X, ∀ x, φ x = 2 * f x - 1 :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x => 2 * f x - 1) (by fun_prop) 1
      (fun x => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(hf01 x).1, (hf01 x).2]), fun x => rfl⟩
  have hφn : ‖φ‖ ≤ 1 := by
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro x
    rw [hφ, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hf01 x).1, (hf01 x).2]
  have hφF : ∀ x ∈ F, φ x = 1 := fun x hx => by
    rw [hφ, hf1 hx]; simp; norm_num
  have hφG : ∀ x ∈ G, φ x = -1 := fun x hx => by
    rw [hφ, hf0 hx]; simp
  have hlo : ∀ x, -1 ≤ φ x := fun x => by rw [hφ]; linarith [(hf01 x).1]
  have hhi : ∀ x, φ x ≤ 1 := fun x => by rw [hφ]; linarith [(hf01 x).2]
  have hP := int_lower (pp s) φ F hFc.measurableSet hφF hlo
  have hQ := int_upper (nn s) φ G hGc.measurableSet hφG hhi
  have hJ : J s φ = (∫ x, φ x ∂(pp s)) - ∫ x, φ x ∂(nn s) := rfl
  have h1 : J s φ ≤ ‖J s‖ := by
    calc J s φ ≤ ‖J s φ‖ := le_abs_self _
      _ ≤ ‖J s‖ * ‖φ‖ := (J s).le_opNorm φ
      _ ≤ ‖J s‖ * 1 := mul_le_mul_of_nonneg_left hφn (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖J s‖ := mul_one _
  rw [N_eq]
  linarith

lemma J_norm (s : SignedMeasure X) : ‖J s‖ = N s := le_antisymm (J_norm_le s) (N_le_norm s)


lemma abs_le_N (s : SignedMeasure X) {B : Set X} (hB : MeasurableSet B) : |s B| ≤ N s := by
  have h := two_abs_le s hB
  have h2 := abs_nonneg (s Bᶜ)
  linarith

section lim

variable (u : ℕ → SignedMeasure X)
  (hC : ∀ ε : ℝ, 0 < ε → ∃ n0, ∀ n, n0 ≤ n → ∀ k, n0 ≤ k → N (u n - u k) ≤ ε)

include hC in
lemma conv {B : Set X} (hB : MeasurableSet B) :
    ∃ l, Tendsto (fun n => u n B) atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨n0, h0⟩ := hC (ε / 2) (by positivity)
  refine ⟨n0, fun n hn => ?_⟩
  have h1 := abs_le_N (u n - u n0) hB
  have h2 := h0 n hn n0 le_rfl
  rw [Real.dist_eq]
  have h3 : (u n - u n0) B = u n B - u n0 B := rfl
  rw [h3] at h1
  linarith

open Classical in
def mlim (B : Set X) : ℝ :=
  if h : MeasurableSet B ∧ ∃ l, Tendsto (fun n => u n B) atTop (𝓝 l) then h.2.choose else 0

include hC in
lemma mlim_tend {B : Set X} (hB : MeasurableSet B) :
    Tendsto (fun n => u n B) atTop (𝓝 (mlim u B)) := by
  have h : MeasurableSet B ∧ ∃ l, Tendsto (fun n => u n B) atTop (𝓝 l) := ⟨hB, conv u hC hB⟩
  unfold mlim
  rw [dif_pos h]
  exact h.2.choose_spec

include hC in
lemma mlim_close {ε : ℝ} {n0 : ℕ}
    (h0 : ∀ n, n0 ≤ n → ∀ k, n0 ≤ k → N (u n - u k) ≤ ε) {n : ℕ} (hn : n0 ≤ n)
    (f : ℕ → Set X) (hm : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) (F : Finset ℕ) :
    ∑ i ∈ F, |u n (f i) - mlim u (f i)| ≤ ε := by
  have ht : Tendsto (fun k => ∑ i ∈ F, |u n (f i) - u k (f i)|) atTop
      (𝓝 (∑ i ∈ F, |u n (f i) - mlim u (f i)|)) := by
    apply tendsto_finset_sum
    intro i _
    exact ((mlim_tend u hC (hm i)).const_sub _).abs
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop n0] with k hk
  exact (sum_abs_le (u n - u k) f hm hd F).trans (h0 n hn k hk)

include hC in
lemma mlim_close1 {ε : ℝ} {n0 : ℕ}
    (h0 : ∀ n, n0 ≤ n → ∀ k, n0 ≤ k → N (u n - u k) ≤ ε) {n : ℕ} (hn : n0 ≤ n)
    {B : Set X} (hB : MeasurableSet B) :
    |u n B - mlim u B| + |u n Bᶜ - mlim u Bᶜ| ≤ ε := by
  have ht : Tendsto (fun k => |u n B - u k B| + |u n Bᶜ - u k Bᶜ|) atTop
      (𝓝 (|u n B - mlim u B| + |u n Bᶜ - mlim u Bᶜ|)) :=
    (((mlim_tend u hC hB).const_sub _).abs).add (((mlim_tend u hC hB.compl).const_sub _).abs)
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop n0] with k hk
  exact (two_abs_le (u n - u k) hB).trans (h0 n hn k hk)

include hC in
lemma mlim_hasSum (f : ℕ → Set X) (hm : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    HasSum (fun i => mlim u (f i)) (mlim u (⋃ i, f i)) := by
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n0, h0⟩ := hC (ε / 4) (by positivity)
  have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hm
  have hs : HasSum (fun i => u n0 (f i)) (u n0 (⋃ i, f i)) := (u n0).m_iUnion hm hd
  rw [HasSum, Metric.tendsto_nhds] at hs
  filter_upwards [hs (ε / 4) (by positivity)] with F hF
  rw [Real.dist_eq] at hF ⊢
  have h1 := mlim_close u hC h0 le_rfl f hm hd F
  have h2 := mlim_close1 u hC h0 le_rfl hU
  have h3 := abs_nonneg (u n0 (⋃ i, f i)ᶜ - mlim u (⋃ i, f i)ᶜ)
  have h4 : |∑ i ∈ F, (u n0 (f i) - mlim u (f i))| ≤ ∑ i ∈ F, |u n0 (f i) - mlim u (f i)| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [Finset.sum_sub_distrib] at h4
  rw [abs_lt] at hF ⊢
  rw [abs_le] at h4
  have h5 := abs_le.1 (le_trans (le_add_of_nonneg_right h3) h2)
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, hF.1, hF.2]

include hC in
lemma exists_lim : ∃ s : SignedMeasure X, ∀ B, MeasurableSet B →
    Tendsto (fun n => u n B) atTop (𝓝 (s B)) := by
  refine ⟨{ measureOf' := mlim u
            empty' := ?_
            not_measurable' := ?_
            m_iUnion' := fun f hm hd => mlim_hasSum u hC f hm hd }, fun B hB => mlim_tend u hC hB⟩
  · have h := mlim_tend u hC (B := ∅) MeasurableSet.empty
    have h2 : (fun n => u n ∅) = fun _ => (0 : ℝ) := by
      funext n; exact (u n).empty
    rw [h2] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro B hB
    unfold mlim
    rw [dif_neg (fun h => hB h.1)]

include hC in
lemma exists_J_lim : ∃ s : SignedMeasure X, ∀ ε : ℝ, 0 < ε →
    ∃ n0, ∀ n, n0 ≤ n → ‖J (u n) - J s‖ ≤ ε := by
  obtain ⟨s, hs⟩ := exists_lim u hC
  refine ⟨s, ?_⟩
  intro ε hε
  obtain ⟨n0, h0⟩ := hC ε hε
  refine ⟨n0, fun n hn => ?_⟩
  have e0 : J (u n) - J s = J (u n - s) := (map_sub J (u n) s).symm
  rw [e0, J_norm]
  obtain ⟨A, hA, hNA⟩ := N_hahn (u n - s)
  have ht : Tendsto (fun k => |u n A - u k A| + |u n Aᶜ - u k Aᶜ|) atTop
      (𝓝 (|u n A - s A| + |u n Aᶜ - s Aᶜ|)) :=
    (((hs A hA).const_sub _).abs).add (((hs Aᶜ hA.compl).const_sub _).abs)
  have hle : |u n A - s A| + |u n Aᶜ - s Aᶜ| ≤ ε := by
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop n0] with k hk
    exact (two_abs_le (u n - u k) hA).trans (h0 n hn k hk)
  have e1 : (u n - s) A = u n A - s A := rfl
  have e2 : (u n - s) Aᶜ = u n Aᶜ - s Aᶜ := rfl
  rw [hNA, e1, e2]
  have a1 := le_abs_self (u n A - s A)
  have a2 := neg_abs_le (u n Aᶜ - s Aᶜ)
  linarith

end lim

lemma closed_range : IsClosed (Set.range (J : SignedMeasure X →ₗ[ℝ] TestDual X)) := by
  apply isClosed_of_closure_subset
  intro L hL
  have hL' := (Metric.mem_closure_iff (α := TestDual X)).1 hL
  have hw : ∀ n : ℕ, ∃ s : SignedMeasure X, ‖L - J s‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨b, ⟨s, rfl⟩, hb⟩ := hL' (1 / ((n : ℝ) + 1)) (by positivity)
    have e0 : dist L (J s) = ‖L - J s‖ := dist_eq_norm L (J s)
    rw [e0] at hb
    exact ⟨s, hb⟩
  choose u hu using hw
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n, n0 ≤ n → ‖L - J (u n)‖ ≤ ε := by
    intro ε hε
    obtain ⟨n0, h0⟩ := exists_nat_one_div_lt hε
    refine ⟨n0, fun n hn => ?_⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n0 : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (n0 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith [hu n]
  have hC : ∀ ε : ℝ, 0 < ε → ∃ n0, ∀ n, n0 ≤ n → ∀ k, n0 ≤ k → N (u n - u k) ≤ ε := by
    intro ε hε
    obtain ⟨n0, h0⟩ := hsmall (ε / 2) (by positivity)
    refine ⟨n0, fun n hn k hk => ?_⟩
    rw [← J_norm, map_sub]
    have e : J (u n) - J (u k) = (L - J (u k)) - (L - J (u n)) := by abel
    rw [e]
    have := norm_sub_le (L - J (u k)) (L - J (u n))
    linarith [h0 n hn, h0 k hk]
  obtain ⟨s, hs⟩ := exists_J_lim u hC
  refine ⟨s, ?_⟩
  have hz : ‖L - J s‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n1, h1⟩ := hsmall (ε / 2) (by positivity)
    obtain ⟨n2, h2⟩ := hs (ε / 2) (by positivity)
    have a := h1 (max n1 n2) (le_max_left _ _)
    have b := h2 (max n1 n2) (le_max_right _ _)
    have e : L - J s = (L - J (u (max n1 n2))) + (J (u (max n1 n2)) - J s) := by abel
    rw [e]
    have := norm_add_le (L - J (u (max n1 n2))) (J (u (max n1 n2)) - J s)
    linarith
  have h0 : L - J s = 0 :=
    (ContinuousLinearMap.opNorm_zero_iff (f := L - J s)).1 (le_antisymm hz (norm_nonneg _))
  exact (sub_eq_zero.1 h0).symm

section gen

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma deriv_gen (g : E → F) (y : E) (D : E →L[ℝ] F) (hD : HasFDerivAt g D y) (v : E) :
    HasDerivAt (fun t : ℝ => g (y + t • v)) (D v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    simpa using h
  have hD' : HasFDerivAt g D (y + (0 : ℝ) • v) := by simpa using hD
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hD' hline

lemma slope_mem (g : E → F) (y : E) (D : E →L[ℝ] F) (hD : HasFDerivAt g D y) (v : E)
    (K : Set F) (hK : IsClosed K) (hm : ∀ t : ℝ, t⁻¹ • (g (y + t • v) - g y) ∈ K) :
    D v ∈ K := by
  have ht := (deriv_gen g y D hD v).tendsto_slope_zero
  refine hK.mem_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  have := hm t
  simpa using this

lemma eval_gen (c : ℝ → F) (L : F) (e : F →L[ℝ] ℝ) (hc : HasDerivAt c L 0) :
    HasDerivAt (fun t : ℝ => e (c t)) (e L) 0 :=
  e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc

lemma least_gen (D : E →L[ℝ] F) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ v : E, ‖D v‖ ≤ C * ‖v‖}
      (sSup {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ r = ‖D v‖}) := by
  have h1 : {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ r = ‖D v‖} = (fun x => ‖D x‖) '' Metric.closedBall 0 1 := by
    ext r
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, mem_closedBall_zero_iff.1 hv, rfl⟩
  rw [h1, D.sSup_unitClosedBall_eq_norm]
  exact D.isLeast_opNorm

lemma least_gen2 (D : E →L[ℝ] F) (nrm : E → ℝ) (h : ∀ v, nrm v = ‖D v‖) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ v : E, nrm v ≤ C * ‖v‖}
      (sSup {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ r = nrm v}) := by
  obtain rfl : nrm = fun v => ‖D v‖ := funext h
  exact least_gen D

lemma props_gen (D : E →L[ℝ] F) :
    (∀ v : E, 0 ≤ ‖D v‖) ∧ (∀ (c : ℝ) (v : E), ‖D (c • v)‖ = |c| * ‖D v‖) ∧
      ∃ K : ℝ, ∀ v : E, ‖D v‖ ≤ K * ‖v‖ := by
  refine ⟨fun v => norm_nonneg _, fun c v => ?_, ‖D‖, D.le_opNorm⟩
  rw [map_smul, norm_smul, Real.norm_eq_abs]

lemma least_fun (nrm : E → ℝ) (h0 : ∀ v : E, 0 ≤ nrm v)
    (hs : ∀ (c : ℝ) (v : E), nrm (c • v) = |c| * nrm v)
    (hb : ∃ K : ℝ, ∀ v : E, nrm v ≤ K * ‖v‖) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ v : E, nrm v ≤ C * ‖v‖}
      (sSup {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ r = nrm v}) := by
  obtain ⟨K, hK⟩ := hb
  have hbdd : BddAbove {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ r = nrm v} := by
    refine ⟨|K|, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    calc nrm v ≤ K * ‖v‖ := hK v
      _ ≤ |K| * ‖v‖ := mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg v)
      _ ≤ |K| * 1 := mul_le_mul_of_nonneg_left hv (abs_nonneg K)
      _ = |K| := mul_one _
  have hM0 : 0 ≤ sSup {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ r = nrm v} :=
    le_csSup_of_le hbdd ⟨0, by simp, rfl⟩ (h0 0)
  refine ⟨⟨hM0, fun v => ?_⟩, ?_⟩
  · by_cases hv : ‖v‖ = 0
    · have := hK v
      rw [hv, mul_zero] at this ⊢
      exact this
    · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      have hmem : nrm (‖v‖⁻¹ • v) ≤ sSup {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ r = nrm v} := by
        apply le_csSup hbdd
        refine ⟨‖v‖⁻¹ • v, ?_, rfl⟩
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]
      rw [hs, abs_of_pos (inv_pos.2 hpos)] at hmem
      have h2 : nrm v = ‖v‖ * (‖v‖⁻¹ * nrm v) := by
        rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul]
      rw [h2, mul_comm]
      exact mul_le_mul_of_nonneg_right hmem hpos.le
  · rintro C ⟨hC0, hC⟩
    have hne : {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ r = nrm v}.Nonempty := ⟨nrm 0, 0, by simp, rfl⟩
    apply csSup_le hne
    rintro r ⟨v, hv, rfl⟩
    calc nrm v ≤ C * ‖v‖ := hC v
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hv hC0
      _ = C := mul_one _

end gen

lemma deriv_part {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E → SignedMeasure X) (y : E) (D : E →L[ℝ] TestDual X)
    (hD : HasFDerivAt (fun z => J (S z)) D y) (v : E) :
    ∃ s : SignedMeasure X, J s = D v ∧
      ∀ φ : Tests X, HasDerivAt (fun t : ℝ => J (S (y + t • v)) φ) (signedIntegral s φ) 0 := by
  have hc : HasDerivAt (fun t : ℝ => J (S (y + t • v))) (D v) 0 :=
    deriv_gen (F := TestDual X) (fun z => J (S z)) y D hD v
  have hmem : D v ∈ Set.range (J : SignedMeasure X →ₗ[ℝ] TestDual X) := by
    refine slope_mem (F := TestDual X) (fun z => J (S z)) y D hD v _ closed_range ?_
    intro t
    refine ⟨t⁻¹ • (S (y + t • v) - S y), ?_⟩
    have e1 : J (t⁻¹ • (S (y + t • v) - S y)) = t⁻¹ • J (S (y + t • v) - S y) := map_smul J _ _
    have e2 : J (S (y + t • v) - S y) = J (S (y + t • v)) - J (S y) := map_sub J _ _
    rw [e1, e2]
  obtain ⟨s, hs⟩ := hmem
  refine ⟨s, hs, fun φ => ?_⟩
  have he : HasDerivAt (fun t : ℝ => (J (S (y + t • v))) φ) ((D v) φ) 0 :=
    eval_gen (F := TestDual X) (fun t : ℝ => J (S (y + t • v))) (D v)
      (ContinuousLinearMap.apply ℝ ℝ φ) hc
  rw [← hs] at he
  exact he

end OMA378040

theorem OMA.solution : type_of% @OMA.S_mo_378040.main := by
  intro X _ _ _ _ _
  refine ⟨OMA378040.J, ?_, ?_, ?_, ?_⟩
  · exact OMA378040.closed_range
  · intro s
    exact OMA378040.J_norm s
  · intro s φ
    exact OMA378040.J_apply s φ
  · intro E _ _ S y D hD
    refine ⟨?_, ?_⟩
    · intro v
      exact OMA378040.deriv_part S y D hD v
    · have h := OMA378040.props_gen (F := OMA.S_mo_378040.TestDual X) D
      obtain ⟨h0, hs, hb⟩ := h
      exact OMA378040.least_fun (fun v => ‖D v‖) h0 hs hb
