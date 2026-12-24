import OMAStatements.S_mo_387170
import Mathlib
-- Credit: @pankajarm

open scoped InnerProductSpace
open MeasureTheory OMA.S_mo_387170

namespace OMA.X125W5

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Set ℝ → (H →L[ℂ] H)}

lemma E_idem (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) (x : H) :
    E S (E S x) = E S x := by
  have h := congrArg (· x) (hE.proj S hS).isIdempotentElem
  simpa [ContinuousLinearMap.mul_def] using h

lemma E_symm (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) (x y : H) :
    ⟪E S x, y⟫_ℂ = ⟪x, E S y⟫_ℂ := by
  have h2 : (E S).adjoint = E S := (hE.proj S hS).isSelfAdjoint
  rw [← ContinuousLinearMap.adjoint_inner_right, h2]

lemma E_inter (hE : IsSpectralMeasure E) {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (x : H) : E S (E T x) = E (S ∩ T) x := by
  rw [hE.inter S T hS hT]; rfl

lemma E_union (hE : IsSpectralMeasure E) {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hST : Disjoint S T) (x : H) : E (S ∪ T) x = E S x + E T x := by
  classical
  let f : ℕ → Set ℝ := fun n => if n = 0 then S else if n = 1 then T else ∅
  have hf : ∀ n, MeasurableSet (f n) := by
    intro n; simp only [f]; split_ifs <;> simp [hS, hT]
  have hd : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    simp only [Function.onFun, f]
    split_ifs <;> first | omega | simp | exact hST | exact hST.symm
  have hU : (⋃ n, f n) = S ∪ T := by
    ext t; simp only [Set.mem_iUnion, Set.mem_union, f]
    constructor
    · rintro ⟨n, hn⟩; split_ifs at hn <;> simp_all
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
  have h := hE.countAdd f hf hd x
  rw [hU] at h
  have h2 : HasSum (fun n => E (f n) x) (∑ n ∈ Finset.range 2, E (f n) x) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp only [f]
    rw [if_neg (by omega), if_neg (by omega), hE.empty]; rfl
  rw [h.unique h2]
  simp [Finset.sum_range_succ, f]

lemma E_compl (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) (x : H) :
    E Sᶜ x = x - E S x := by
  have h := E_union hE hS hS.compl disjoint_compl_right x
  rw [Set.union_compl_self, hE.univ] at h
  simp only [one_apply_eq_self] at h
  rw [eq_sub_iff_add_eq']; exact h.symm

lemma sm_apply (hE : IsSpectralMeasure E) (x : H) {U : Set ℝ} (hU : MeasurableSet U) :
    spectralMeasure hE x U = ENNReal.ofReal (‖E U x‖ ^ 2) := by
  unfold spectralMeasure
  rw [Measure.ofMeasurable_apply _ hU]

lemma sm_finite (hE : IsSpectralMeasure E) (x : H) : IsFiniteMeasure (spectralMeasure hE x) :=
  ⟨by rw [sm_apply hE x MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

lemma sm_real_univ (hE : IsSpectralMeasure E) (x : H) :
    (spectralMeasure hE x).real Set.univ = ‖x‖ ^ 2 := by
  rw [measureReal_def, sm_apply hE x MeasurableSet.univ, hE.univ,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

lemma sm_E (hE : IsSpectralMeasure E) {T : Set ℝ} (hT : MeasurableSet T) (x : H) :
    spectralMeasure hE (E T x) = (spectralMeasure hE x).restrict T := by
  ext U hU
  rw [sm_apply hE _ hU, Measure.restrict_apply hU, sm_apply hE _ (hU.inter hT),
    E_inter hE hU hT]

lemma sm_null (hE : IsSpectralMeasure E) (x : H) {U : Set ℝ} (hU : MeasurableSet U) :
    spectralMeasure hE x U = 0 ↔ E U x = 0 := by
  rw [sm_apply hE x hU, ENNReal.ofReal_eq_zero]
  constructor
  · intro h; have : ‖E U x‖ = 0 := by nlinarith [norm_nonneg (E U x)]
    exact norm_eq_zero.mp this
  · intro h; simp [h]


lemma int_t (hE : IsSpectralMeasure E) (x : H)
    (h : Integrable (fun t : ℝ => t ^ 2) (spectralMeasure hE x)) :
    Integrable (fun t : ℝ => t) (spectralMeasure hE x) := by
  have := sm_finite hE x
  refine (h.add (integrable_const (1 : ℝ))).mono' measurable_id.aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [abs_nonneg t, sq_abs t, sq_nonneg (|t| - 1)]

lemma int_tC (hE : IsSpectralMeasure E) (x : H)
    (h : Integrable (fun t : ℝ => t ^ 2) (spectralMeasure hE x)) :
    Integrable (fun t : ℝ => (t : ℂ)) (spectralMeasure hE x) :=
  (int_t hE x h).ofReal

variable {A : H →ₗ.[ℂ] H}

lemma dom_E (hR : IsSpectralResolution E A) {T : Set ℝ} (hT : MeasurableSet T) {x : H}
    (hx : x ∈ A.domain) : E T x ∈ A.domain := by
  rw [hR.mem_domain_iff, sm_E hR.measure hT] at *
  exact hx.restrict

lemma dom_bdd (hR : IsSpectralResolution E A) {S : Set ℝ} (hS : MeasurableSet S) {a b : ℝ}
    (hab : S ⊆ Set.Icc a b) (x : H) : E S x ∈ A.domain := by
  rw [hR.mem_domain_iff, sm_E hR.measure hS]
  have := sm_finite hR.measure x
  refine (integrable_const (a ^ 2 + b ^ 2)).mono' (by fun_prop)
    ((ae_restrict_mem hS).mono fun t ht => ?_)
  obtain ⟨h1, h2⟩ := hab ht
  simp only [Real.norm_eq_abs, abs_pow]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

open Classical in
noncomputable def Af (A : H →ₗ.[ℂ] H) (x : H) : H := if h : x ∈ A.domain then A ⟨x, h⟩ else 0

lemma Af_eq {x : H} (hx : x ∈ A.domain) : Af A x = A ⟨x, hx⟩ := dif_pos hx

lemma Af_add_smul {x y : H} (hx : x ∈ A.domain) (hy : y ∈ A.domain) (c : ℂ) :
    Af A (x + c • y) = Af A x + c • Af A y := by
  rw [Af_eq hx, Af_eq hy, Af_eq (A.domain.add_mem hx (A.domain.smul_mem c hy))]
  have h := A.map_add ⟨x, hx⟩ (c • ⟨y, hy⟩)
  rw [A.map_smul] at h
  exact h

lemma Af_smul {y : H} (hy : y ∈ A.domain) (c : ℂ) : Af A (c • y) = c • Af A y := by
  have h := Af_add_smul (A.domain.zero_mem) hy c
  rw [zero_add] at h
  rw [h, Af_eq A.domain.zero_mem]
  have : A ⟨0, A.domain.zero_mem⟩ = 0 := A.map_zero
  rw [this, zero_add]

lemma Af_inner (hR : IsSpectralResolution E A) {x : H} (hx : x ∈ A.domain) :
    ⟪x, Af A x⟫_ℂ = ∫ t : ℝ, (t : ℂ) ∂spectralMeasure hR.measure x := by
  rw [Af_eq hx]; exact hR.inner_apply_eq ⟨x, hx⟩

lemma sm_add (hE : IsSpectralMeasure E) {T : Set ℝ} (hT : MeasurableSet T) {u w : H}
    (hu : E T u = u) (hw : E T w = 0) :
    spectralMeasure hE (u + w) = spectralMeasure hE u + spectralMeasure hE w := by
  ext U hU
  rw [Measure.add_apply, sm_apply hE _ hU, sm_apply hE _ hU, sm_apply hE _ hU,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have horth : ⟪E U u, E U w⟫_ℂ = 0 := by
    rw [E_symm hE hU, E_idem hE hU, ← hu, E_symm hE hT, E_inter hE hT hU, Set.inter_comm,
      ← E_inter hE hU hT, hw, map_zero, inner_zero_right]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [map_add]
  nlinarith [this]

lemma inner_cross (hR : IsSpectralResolution E A) {T : Set ℝ} (hT : MeasurableSet T) {u w : H}
    (hu' : u ∈ A.domain) (hw' : w ∈ A.domain) (hu : E T u = u) (hw : E T w = 0) :
    ⟪u, Af A w⟫_ℂ = 0 := by
  have hE := hR.measure
  have key : ∀ c : ℂ, c * ⟪u, Af A w⟫_ℂ + (starRingEnd ℂ c) * ⟪w, Af A u⟫_ℂ = 0 := by
    intro c
    have hcw : E T (c • w) = 0 := by rw [map_smul, hw, smul_zero]
    have hdom : u + c • w ∈ A.domain := A.domain.add_mem hu' (A.domain.smul_mem c hw')
    have h1 := Af_inner hR hdom
    rw [sm_add hE hT hu hcw, integral_add_measure (int_tC hE _ ((hR.mem_domain_iff _).mp hu'))
      (int_tC hE _ ((hR.mem_domain_iff _).mp (A.domain.smul_mem c hw'))),
      ← Af_inner hR hu', ← Af_inner hR (A.domain.smul_mem c hw'), Af_add_smul hu' hw' c,
      Af_smul hw' c] at h1
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right] at h1
    linear_combination h1
  have k1 := key 1
  have k2 := key Complex.I
  simp only [map_one, one_mul, Complex.conj_I] at k1 k2
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (k1 - Complex.I * k2) / 2 + (⟪u, Af A w⟫_ℂ - ⟪w, Af A u⟫_ℂ) / 2 * hI

lemma E_Af_zero (hR : IsSpectralResolution E A) (hA : IsSelfAdjoint A) {T : Set ℝ}
    (hT : MeasurableSet T) {w : H} (hw' : w ∈ A.domain) (hw : E T w = 0) :
    E T (Af A w) = 0 := by
  have hE := hR.measure
  have hdense := hA.dense_domain
  have hall : (fun h => ⟪E T h, Af A w⟫_ℂ) = fun _ => 0 := by
    refine Continuous.ext_on hdense (by fun_prop) continuous_const ?_
    intro d hd
    exact inner_cross hR hT (dom_E hR hT hd) hw' (E_idem hE hT d) hw
  have h := congrFun hall (E T (Af A w))
  rw [E_symm hE hT] at h
  exact inner_self_eq_zero.mp h

lemma Af_comm (hR : IsSpectralResolution E A) (hA : IsSelfAdjoint A) {T : Set ℝ}
    (hT : MeasurableSet T) {x : H} (hx : x ∈ A.domain) : Af A (E T x) = E T (Af A x) := by
  have hE := hR.measure
  set u := E T x with hu_def
  have hu' : u ∈ A.domain := dom_E hR hT hx
  have hw' : x - u ∈ A.domain := A.domain.sub_mem hx hu'
  have hw : E T (x - u) = 0 := by rw [map_sub, hu_def, E_idem hE hT, sub_self]
  have hu0 : E Tᶜ u = 0 := by rw [E_compl hE hT, hu_def, E_idem hE hT, sub_self]
  have h1 := E_Af_zero hR hA hT hw' hw
  have h2 := E_Af_zero hR hA hT.compl hu' hu0
  rw [E_compl hE hT, sub_eq_zero] at h2
  have hx' : x = u + (1 : ℂ) • (x - u) := by rw [one_smul]; abel
  rw [hx', Af_add_smul hu' hw', one_smul, map_add, h1, add_zero, ← h2]

lemma Af_symm (hA : IsSelfAdjoint A) {x y : H} (hx : x ∈ A.domain) (hy : y ∈ A.domain) :
    ⟪Af A x, y⟫_ℂ = ⟪x, Af A y⟫_ℂ := by
  have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain (T := A)
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
  rw [Af_eq hx, Af_eq hy]
  exact h ⟨x, hx⟩ ⟨y, hy⟩


lemma qbound (hR : IsSpectralResolution E A) {S : Set ℝ} (hS : MeasurableSet S) {a b : ℝ}
    (hab : S ⊆ Set.Icc a b) {x : H} (hx : E S x = x) :
    x ∈ A.domain ∧ a * ‖x‖ ^ 2 ≤ (⟪x, Af A x⟫_ℂ).re ∧ (⟪x, Af A x⟫_ℂ).re ≤ b * ‖x‖ ^ 2 := by
  have hE := hR.measure
  have hd : x ∈ A.domain := by rw [← hx]; exact dom_bdd hR hS hab x
  have := sm_finite hE x
  have h0 : spectralMeasure hE x Sᶜ = 0 := by
    rw [sm_null hE x hS.compl, E_compl hE hS, hx, sub_self]
  have hae : ∀ᵐ t ∂spectralMeasure hE x, t ∈ S := mem_ae_iff.mpr h0
  have hi := int_t hE x ((hR.mem_domain_iff x).mp hd)
  refine ⟨hd, ?_, ?_⟩
  · rw [Af_inner hR hd, integral_complex_ofReal (f := fun t : ℝ => t), Complex.ofReal_re]
    have := integral_mono_ae (integrable_const a) hi (hae.mono fun t ht => (hab ht).1)
    rw [integral_const, smul_eq_mul, sm_real_univ] at this
    linarith
  · rw [Af_inner hR hd, integral_complex_ofReal (f := fun t : ℝ => t), Complex.ofReal_re]
    have := integral_mono_ae hi (integrable_const b) (hae.mono fun t ht => (hab ht).2)
    rw [integral_const, smul_eq_mul, sm_real_univ] at this
    linarith

omit [CompleteSpace H] in
lemma re_expand (v w p q : H) (s : ℝ) :
    (⟪v - (s : ℂ) • w, p - (s : ℂ) • q⟫_ℂ).re =
      (⟪v, p⟫_ℂ).re - s * (⟪v, q⟫_ℂ).re - s * (⟪w, p⟫_ℂ).re + s ^ 2 * (⟪w, q⟫_ℂ).re := by
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul]
  ring

omit [CompleteSpace H] in
lemma re_self (w : H) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast

omit [CompleteSpace H] in
lemma norm_upper {g : H → H} {V : Set H} (m : ℝ) (hm : 0 ≤ m)
    (hV : ∀ x ∈ V, ∀ y ∈ V, ∀ s : ℝ, x - (s : ℂ) • y ∈ V) (hg : ∀ x ∈ V, g x ∈ V)
    (hlin : ∀ x ∈ V, ∀ y ∈ V, ∀ s : ℝ, g (x - (s : ℂ) • y) = g x - (s : ℂ) • g y)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, (⟪g x, y⟫_ℂ).re = (⟪x, g y⟫_ℂ).re)
    (hq : ∀ x ∈ V, 0 ≤ (⟪x, g x⟫_ℂ).re ∧ (⟪x, g x⟫_ℂ).re ≤ m * ‖x‖ ^ 2) :
    ∀ v ∈ V, ‖g v‖ ≤ m * ‖v‖ := by
  intro v hv
  have hw := hg v hv
  have key : ∀ s : ℝ, 0 ≤ (⟪v, g v⟫_ℂ).re - 2 * s * ‖g v‖ ^ 2 + s ^ 2 * (⟪g v, g (g v)⟫_ℂ).re := by
    intro s
    have h := (hq _ (hV v hv (g v) hw s)).1
    rw [hlin v hv (g v) hw s, re_expand, ← hsym v hv (g v) hw, re_self] at h
    linarith
  have hqv := (hq v hv).2
  have hqw := (hq (g v) hw).2
  rcases hm.lt_or_eq with hm' | hm'
  · have h := key (1 / m)
    have h2 : ‖g v‖ ^ 2 ≤ m ^ 2 * ‖v‖ ^ 2 := by
      have e1 : (1 / m) ^ 2 * (⟪g v, g (g v)⟫_ℂ).re ≤ (1 / m) ^ 2 * (m * ‖g v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hqw (by positivity)
      have e2 : (1 / m) ^ 2 * (m * ‖g v‖ ^ 2) = ‖g v‖ ^ 2 / m := by field_simp
      have e3 : 2 * (1 / m) * ‖g v‖ ^ 2 = 2 * (‖g v‖ ^ 2 / m) := by ring
      have h4 : ‖g v‖ ^ 2 / m ≤ m * ‖v‖ ^ 2 := by linarith
      rw [div_le_iff₀ hm'] at h4
      nlinarith
    nlinarith [norm_nonneg (g v), norm_nonneg v, mul_nonneg hm (norm_nonneg v)]
  · subst hm'
    have h := key 1
    have : ‖g v‖ ^ 2 ≤ 0 := by nlinarith
    have : ‖g v‖ = 0 := by nlinarith [norm_nonneg (g v)]
    rw [this]; simp

omit [CompleteSpace H] in
lemma norm_lower {g : H → H} (M : ℝ) {x : H} (hq : M * ‖x‖ ^ 2 ≤ (⟪x, g x⟫_ℂ).re) :
    M * ‖x‖ ≤ ‖g x‖ := by
  have h1 : (⟪x, g x⟫_ℂ).re ≤ ‖x‖ * ‖g x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg x).lt_or_eq with hx | hx
  · by_contra hc
    push Not at hc
    nlinarith [norm_nonneg (g x)]
  · rw [← hx]; simp

omit [CompleteSpace H] in
lemma core_abs {g : H → H} {VS VU : Set H} (K : H →L[ℂ] H) (m M : ℝ) (hm : 0 ≤ m)
    (hmM : m < M) (hS : ∀ x ∈ VS, g x ∈ VS ∧ ‖g x‖ ≤ m * ‖x‖)
    (hU : ∀ x ∈ VU, g x ∈ VU ∧ M * ‖x‖ ≤ ‖g x‖)
    (hcomm : ∀ x ∈ VS, K (g x) = g (K x)) (hKU : ∀ x ∈ VS, K x ∈ VU) :
    ∀ x ∈ VS, K x = 0 := by
  intro x hx
  have hS' : ∀ n : ℕ, g^[n] x ∈ VS ∧ K (g^[n] x) = g^[n] (K x) ∧ ‖g^[n] x‖ ≤ m ^ n * ‖x‖ := by
    intro n
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm _ h1, h2]
      refine ⟨(hS _ h1).1, rfl, ?_⟩
      calc ‖g (g^[n] x)‖ ≤ m * ‖g^[n] x‖ := (hS _ h1).2
        _ ≤ m * (m ^ n * ‖x‖) := mul_le_mul_of_nonneg_left h3 hm
        _ = m ^ (n + 1) * ‖x‖ := by ring
  have hU' : ∀ n : ℕ, g^[n] (K x) ∈ VU ∧ M ^ n * ‖K x‖ ≤ ‖g^[n] (K x)‖ := by
    intro n
    induction n with
    | zero => simp [hKU x hx]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨(hU _ h1).1, ?_⟩
      have hM : 0 ≤ M := by linarith
      calc M ^ (n + 1) * ‖K x‖ = M * (M ^ n * ‖K x‖) := by ring
        _ ≤ M * ‖g^[n] (K x)‖ := mul_le_mul_of_nonneg_left h2 hM
        _ ≤ ‖g (g^[n] (K x))‖ := (hU _ h1).2
  have hMpos : 0 < M := by linarith
  have bound : ∀ n : ℕ, ‖K x‖ ≤ ‖K‖ * ‖x‖ * (m / M) ^ n := by
    intro n
    have e1 := (hU' n).2
    rw [← (hS' n).2.1] at e1
    have e2 := K.le_opNorm (g^[n] x)
    have e3 : ‖K‖ * ‖g^[n] x‖ ≤ ‖K‖ * (m ^ n * ‖x‖) :=
      mul_le_mul_of_nonneg_left (hS' n).2.2 (norm_nonneg _)
    have hMn : 0 < M ^ n := pow_pos hMpos n
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hMn]
    nlinarith
  have ht : Filter.Tendsto (fun n : ℕ => ‖K‖ * ‖x‖ * (m / M) ^ n) Filter.atTop
      (nhds (‖K‖ * ‖x‖ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hm hMpos.le)
      ((div_lt_one hMpos).mpr hmM)).const_mul _
  have := ge_of_tendsto' ht bound
  rw [mul_zero] at this
  exact norm_le_zero_iff.mp this


lemma core_gen (hR : IsSpectralResolution E A) (hA : IsSelfAdjoint A) (B : H →L[ℂ] H)
    (hB : ∀ x ∈ A.domain, B x ∈ A.domain ∧ Af A (B x) = B (Af A x))
    {S U : Set ℝ} (hS : MeasurableSet S) (hU : MeasurableSet U) {a b c d : ℝ}
    (hSab : S ⊆ Set.Icc a b) (hUcd : U ⊆ Set.Icc c d) (σ τ m M : ℝ) (hm : 0 ≤ m) (hmM : m < M)
    (hqS : ∀ x : H, E S x = x →
      0 ≤ σ * (⟪x, Af A x⟫_ℂ).re + τ * ‖x‖ ^ 2 ∧ σ * (⟪x, Af A x⟫_ℂ).re + τ * ‖x‖ ^ 2 ≤ m * ‖x‖ ^ 2)
    (hqU : ∀ x : H, E U x = x → M * ‖x‖ ^ 2 ≤ σ * (⟪x, Af A x⟫_ℂ).re + τ * ‖x‖ ^ 2)
    (h : H) : E U (B (E S h)) = 0 := by
  have hE := hR.measure
  let g : H → H := fun x => (σ : ℂ) • Af A x + (τ : ℂ) • x
  have gq : ∀ x, (⟪x, g x⟫_ℂ).re = σ * (⟪x, Af A x⟫_ℂ).re + τ * ‖x‖ ^ 2 := by
    intro x
    simp only [g, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
      re_self]
  have gmem : ∀ {W : Set ℝ}, MeasurableSet W → ∀ x, x ∈ A.domain → E W x = x →
      E W (g x) = g x := by
    intro W hW x hx hWx
    simp only [g, map_add, map_smul, ← Af_comm hR hA hW hx, hWx]
  have Vsub : ∀ {W : Set ℝ}, ∀ x y : H, E W x = x → E W y = y → ∀ s : ℝ,
      E W (x - (s : ℂ) • y) = x - (s : ℂ) • y := by
    intro W x y hx hy s
    rw [map_sub, map_smul, hx, hy]
  have glin : ∀ x y : H, x ∈ A.domain → y ∈ A.domain → ∀ s : ℝ,
      g (x - (s : ℂ) • y) = g x - (s : ℂ) • g y := by
    intro x y hx hy s
    have : x - (s : ℂ) • y = x + (-(s : ℂ)) • y := by rw [neg_smul, sub_eq_add_neg]
    simp only [g]
    rw [this, Af_add_smul hx hy]
    module
  have gsym : ∀ x y : H, x ∈ A.domain → y ∈ A.domain →
      (⟪g x, y⟫_ℂ).re = (⟪x, g y⟫_ℂ).re := by
    intro x y hx hy
    simp only [g, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Af_symm hA hx hy]
  have hSdom : ∀ x, E S x = x → x ∈ A.domain := fun x hx => (qbound hR hS hSab hx).1
  have hUdom : ∀ x, E U x = x → x ∈ A.domain := fun x hx => (qbound hR hU hUcd hx).1
  have hup := norm_upper (g := g) (V := {x | E S x = x}) m hm
    (fun x hx y hy s => Vsub x y hx hy s)
    (fun x hx => gmem hS x (hSdom x hx) hx)
    (fun x hx y hy s => glin x y (hSdom x hx) (hSdom y hy) s)
    (fun x hx y hy => gsym x y (hSdom x hx) (hSdom y hy))
    (fun x hx => by rw [gq]; exact hqS x hx)
  have key := core_abs (g := g) (VS := {x | E S x = x}) (VU := {x | E U x = x})
    ((E U).comp B) m M hm hmM
    (fun x hx => ⟨gmem hS x (hSdom x hx) hx, hup x hx⟩)
    (fun x hx => ⟨gmem hU x (hUdom x hx) hx, norm_lower M (by rw [gq]; exact hqU x hx)⟩)
    (fun x hx => by
      have hx' := hSdom x hx
      obtain ⟨hBx, hBA⟩ := hB x hx'
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, g, map_add, map_smul]
      rw [Af_comm hR hA hU hBx, hBA])
    (fun x hx => by
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, Set.mem_setOf_eq]
      exact E_idem hE hU _)
  exact key (E S h) (E_idem hE hS h)

lemma core (hR : IsSpectralResolution E A) (hA : IsSelfAdjoint A) (B : H →L[ℂ] H)
    (hB : ∀ x ∈ A.domain, B x ∈ A.domain ∧ Af A (B x) = B (Af A x))
    {S U : Set ℝ} (hS : MeasurableSet S) (hU : MeasurableSet U) {a b c d : ℝ} (hab : a ≤ b)
    (hSab : S ⊆ Set.Icc a b) (hUcd : U ⊆ Set.Icc c d) (hsep : b < c ∨ d < a)
    (h : H) : E U (B (E S h)) = 0 := by
  rcases hsep with hbc | hda
  · refine core_gen hR hA B hB hS hU hSab hUcd 1 (-a) (b - a) (c - a) (by linarith)
      (by linarith) ?_ ?_ h
    · intro x hx
      obtain ⟨-, h1, h2⟩ := qbound hR hS hSab hx
      constructor <;> nlinarith
    · intro x hx
      obtain ⟨-, h1, h2⟩ := qbound hR hU hUcd hx
      nlinarith
  · refine core_gen hR hA B hB hS hU hSab hUcd (-1) b (b - a) (b - d) (by linarith)
      (by linarith) ?_ ?_ h
    · intro x hx
      obtain ⟨-, h1, h2⟩ := qbound hR hS hSab hx
      constructor <;> nlinarith
    · intro x hx
      obtain ⟨-, h1, h2⟩ := qbound hR hU hUcd hx
      nlinarith

lemma alpha (hR : IsSpectralResolution E A) (hA : IsSelfAdjoint A) (B : H →L[ℂ] H)
    (hB : ∀ x ∈ A.domain, B x ∈ A.domain ∧ Af A (B x) = B (Af A x))
    {a b : ℝ} (hab : a ≤ b) (h : H) : E (Set.Icc a b)ᶜ (B (E (Set.Icc a b) h)) = 0 := by
  have hE := hR.measure
  set z := B (E (Set.Icc a b) h)
  rw [← sm_null hE z measurableSet_Icc.compl]
  let P : ℕ → Set ℝ := fun n => Set.Icc (b + 1 / ((n : ℝ) + 1)) (b + n + 1)
  let Q : ℕ → Set ℝ := fun n => Set.Icc (a - n - 1) (a - 1 / ((n : ℝ) + 1))
  have hcov : (Set.Icc a b)ᶜ ⊆ ⋃ n, (P n ∪ Q n) := by
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
    simp only [Set.mem_iUnion, Set.mem_union, P, Q, Set.mem_Icc]
    rcases ht with ht | ht
    · obtain ⟨n1, hn1⟩ := exists_nat_gt (1 / (a - t))
      obtain ⟨n2, hn2⟩ := exists_nat_gt (a - t)
      refine ⟨max n1 n2, Or.inr ⟨?_, ?_⟩⟩
      · have : (n2 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_right n1 n2
        linarith
      · have h1 : (n1 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_left n1 n2
        have hpos : 0 < a - t := by linarith
        have : 1 / ((max n1 n2 : ℕ) + 1 : ℝ) ≤ a - t := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_lt_iff₀ hpos] at hn1
          nlinarith
        linarith
    · obtain ⟨n1, hn1⟩ := exists_nat_gt (1 / (t - b))
      obtain ⟨n2, hn2⟩ := exists_nat_gt (t - b)
      refine ⟨max n1 n2, Or.inl ⟨?_, ?_⟩⟩
      · have h1 : (n1 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_left n1 n2
        have hpos : 0 < t - b := by linarith
        have : 1 / ((max n1 n2 : ℕ) + 1 : ℝ) ≤ t - b := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_lt_iff₀ hpos] at hn1
          nlinarith
        linarith
      · have : (n2 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_right n1 n2
        linarith
  refine measure_mono_null hcov (measure_iUnion_null fun n => measure_union_null ?_ ?_)
  · rw [sm_null hE z measurableSet_Icc]
    exact core hR hA B hB measurableSet_Icc measurableSet_Icc hab le_rfl le_rfl
      (Or.inl (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                  linarith)) h
  · rw [sm_null hE z measurableSet_Icc]
    exact core hR hA B hB measurableSet_Icc measurableSet_Icc hab le_rfl le_rfl
      (Or.inr (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                  linarith)) h


lemma adj_hyp (hA : IsSelfAdjoint A) (B : H →L[ℂ] H)
    (hB : ∀ x ∈ A.domain, B x ∈ A.domain ∧ Af A (B x) = B (Af A x)) :
    ∀ x ∈ A.domain, B.adjoint x ∈ A.domain ∧ Af A (B.adjoint x) = B.adjoint (Af A x) := by
  intro x hx
  have hdense := hA.dense_domain
  have hAA : LinearPMap.adjoint A = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hrel : ∀ z : A.domain, ⟪B.adjoint (Af A x), (z : H)⟫_ℂ = ⟪B.adjoint x, A z⟫_ℂ := by
    intro z
    obtain ⟨hBz, hBAz⟩ := hB z z.2
    rw [ContinuousLinearMap.adjoint_inner_left, Af_symm hA hx hBz, hBAz,
      ← ContinuousLinearMap.adjoint_inner_left, Af_eq z.2]
  have hy : B.adjoint x ∈ (LinearPMap.adjoint A).domain := LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, hrel⟩
  have hval := LinearPMap.adjoint_apply_eq hdense ⟨B.adjoint x, hy⟩ hrel
  have key : ∀ (T : H →ₗ.[ℂ] H) (hT : T = A) (h1 : B.adjoint x ∈ T.domain),
      B.adjoint x ∈ A.domain ∧ T ⟨B.adjoint x, h1⟩ = Af A (B.adjoint x) := by
    rintro T rfl h1
    exact ⟨h1, (Af_eq h1).symm⟩
  obtain ⟨h1, h2⟩ := key _ hAA hy
  exact ⟨h1, by rw [← h2, hval]⟩

lemma comm_Icc (hR : IsSpectralResolution E A) (hA : IsSelfAdjoint A) (B : H →L[ℂ] H)
    (hB : ∀ x ∈ A.domain, B x ∈ A.domain ∧ Af A (B x) = B (Af A x))
    {a b : ℝ} (hab : a ≤ b) : B * E (Set.Icc a b) = E (Set.Icc a b) * B := by
  have hE := hR.measure
  set I := Set.Icc a b
  have hI : MeasurableSet I := measurableSet_Icc
  have h1 := alpha hR hA B hB hab
  have h2 := alpha hR hA B.adjoint (adj_hyp hA B hB) hab
  have h3 : ∀ h, E I (B (E Iᶜ h)) = 0 := by
    intro h
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have e : ∀ k : H, ⟪E I (B (E Iᶜ h)), k⟫_ℂ = 0 := by
      intro k
      rw [E_symm hE hI, ← ContinuousLinearMap.adjoint_inner_right, E_symm hE hI.compl, h2,
        inner_zero_right]
    exact e _
  have split : ∀ v, v = E I v + E Iᶜ v := by
    intro v; rw [E_compl hE hI]; abel
  ext h
  simp only [ContinuousLinearMap.mul_apply]
  have e1 : B (E I h) = E I (B (E I h)) := by
    conv_lhs => rw [split (B (E I h))]
    rw [h1, add_zero]
  have e2 : E I (B h) = E I (B (E I h)) := by
    conv_lhs => rw [split h]
    rw [map_add, map_add, h3, add_zero]
  rw [e1, e2]

end OMA.X125W5

open OMA.X125W5 in
theorem OMA.solution : type_of% @OMA.S_mo_387170.main := by
  intro H _ _ _ A E B hA hR hBA S hS
  have hE := hR.measure
  have hB : ∀ x ∈ A.domain, B x ∈ A.domain ∧ Af A (B x) = B (Af A x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBA ⟨x, hx⟩
    exact ⟨h1, by rw [Af_eq hx, Af_eq h1]; exact h2.symm⟩
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => B * E S = E S * B)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Icc ℝ)) (isPiSystem_Icc id id)
    ?_ ?_ ?_ ?_ S hS
  · simp [hE.empty]
  · rintro t ⟨l, u, hlu, rfl⟩
    exact comm_Icc hR hA B hB hlu
  · intro t ht hC
    ext x
    have hC' := congrArg (· x) hC
    simp only [ContinuousLinearMap.mul_apply] at hC' ⊢
    rw [E_compl hE ht, E_compl hE ht, map_sub, hC']
  · intro f hd hfm hC
    ext x
    simp only [ContinuousLinearMap.mul_apply]
    have h1 := hE.countAdd f hfm hd x
    have h2 := hE.countAdd f hfm hd (B x)
    have h3 := h1.mapL B
    refine h3.unique ?_
    refine h2.congr_fun fun n => ?_
    have := congrArg (· x) (hC n)
    simpa only [ContinuousLinearMap.mul_apply] using this
