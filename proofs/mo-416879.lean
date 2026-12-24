import OMAStatements.S_mo_416879
open OMA.S_mo_416879
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open scoped BigOperators

namespace Mo416879

abbrev E := Domain 1
abbrev M := ModeratelyIncreasing 1

instance : TopologicalSpace M := moderateTopology 1

noncomputable def coord : E →L[ℝ] ℝ := EuclideanSpace.proj 0

noncomputable def point (x : ℝ) : E := EuclideanSpace.single 0 x

@[simp] lemma coord_point (x : ℝ) : coord (point x) = x := by
  simp [coord, point, EuclideanSpace.proj]

lemma coord_norm (x : E) : ‖coord x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  change ‖x.ofLp 0‖ = |‖x.ofLp 0‖|
  exact (abs_of_nonneg (norm_nonneg _)).symm

@[simp] lemma point_norm (x : ℝ) : ‖point x‖ = ‖x‖ := by
  rw [← coord_norm, coord_point]

noncomputable def D (k : ℕ) (f : E → ℝ) (x : E) : ℝ :=
  partialDerivative (fun _ => k) f x

@[simp] lemma indices_length (k : ℕ) : (coordinateIndices (d := 1) (fun _ => k)).length = k := by
  simp [coordinateIndices, List.finRange_succ]

lemma D_comp (k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : E) :
    D k (f ∘ coord) x = iteratedDeriv k f (coord x) := by
  unfold D partialDerivative
  dsimp only
  have hl := indices_length k
  generalize he : coordinateIndices (d := 1) (fun _ => k) = l at hl ⊢
  rw [coord.iteratedFDeriv_comp_right hf x (by exact_mod_cast (le_top : (l.length : ℕ∞) ≤ ⊤)), iteratedDeriv_eq_iteratedFDeriv]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h : (fun i : Fin l.length =>
      coord (EuclideanSpace.single (l.get i) 1)) =
      fun _ => 1 := by
    funext i
    rw [Subsingleton.elim (l.get i) (0 : Fin 1)]
    exact coord_point 1
  rw [h]
  subst k
  rfl

lemma D_sub (k : ℕ) {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    D k (f - g) x = D k f x - D k g x := by
  unfold D partialDerivative
  dsimp only
  rw [iteratedFDeriv_sub (hf.of_le (by exact_mod_cast (le_top : ((coordinateIndices (d := 1) (fun _ => k)).length : ℕ∞) ≤ ⊤))) (hg.of_le (by exact_mod_cast (le_top : ((coordinateIndices (d := 1) (fun _ => k)).length : ℕ∞) ≤ ⊤)))]
  rfl

lemma D_cont (k : ℕ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (D k f) := by
  unfold D partialDerivative
  dsimp only
  have hc := hf.continuous_iteratedFDeriv (m := (coordinateIndices (d := 1) (fun _ => k)).length) (by exact_mod_cast (le_top : ((coordinateIndices (d := 1) (fun _ => k)).length : ℕ∞) ≤ ⊤))
  fun_prop

@[simp] lemma D_zero_order (f : E → ℝ) (x : E) : D 0 f x = f x := by
  have h : coordinateIndices (d := 1) (fun _ => 0) = [] := by simp [coordinateIndices, List.finRange_succ]
  unfold D partialDerivative
  rw [h]
  exact iteratedFDeriv_zero_apply _

lemma alpha_eq (α : Fin 1 → ℕ) : α = fun _ => α 0 := by
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]

lemma pointwise_le {f : E → ℝ} (h : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hb : eLpNorm f ⊤ volume ≤ ENNReal.ofReal C) (x : E) : ‖f x‖ ≤ C := by
  rw [eLpNorm_exponent_top] at hb
  have ha : ∀ᵐ y ∂(volume : Measure E), ‖f y‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with y hy
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp (by rw [ofReal_norm]; exact hy.trans hb)
  by_contra! hxn
  have hm : {y : E | C < ‖f y‖} ∈ 𝓝 x :=
    (isOpen_lt continuous_const h.norm).mem_nhds hxn
  rw [ae_iff] at ha
  have hp := (volume : Measure E).measure_pos_of_mem_nhds hm
  exact hp.ne' (by simpa only [not_le] using ha)

lemma eLp_bound {f : E → ℝ} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
    eLpNorm f ⊤ volume ≤ ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall h)

noncomputable def bracket (x : E) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

lemma bracket_cont : Continuous bracket := by
  unfold bracket
  fun_prop

lemma bracket_one (x : E) : 1 ≤ bracket x := by
  unfold bracket
  have h := Real.sq_sqrt (show 0 ≤ 1 + ‖x‖ ^ 2 by positivity)
  have := Real.sqrt_nonneg (1 + ‖x‖ ^ 2)
  nlinarith [sq_nonneg ‖x‖]

lemma norm_bracket (x : E) : ‖x‖ ≤ bracket x := by
  unfold bracket
  have h := Real.sq_sqrt (show 0 ≤ 1 + ‖x‖ ^ 2 by positivity)
  have := Real.sqrt_nonneg (1 + ‖x‖ ^ 2)
  nlinarith [norm_nonneg x]

lemma bracket_upper (x : E) : bracket x ≤ 1 + ‖x‖ := by
  unfold bracket
  have h := Real.sq_sqrt (show 0 ≤ 1 + ‖x‖ ^ 2 by positivity)
  have := Real.sqrt_nonneg (1 + ‖x‖ ^ 2)
  nlinarith [norm_nonneg x]

noncomputable def freq (n : ℕ) : ℝ := (n : ℝ) + 1

lemma freq_one (n : ℕ) : 1 ≤ freq n := by
  unfold freq
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma freq_pos (n : ℕ) : 0 < freq n := by linarith [freq_one n]

noncomputable def polynomialPart (m n : ℕ) (x : ℝ) : ℝ := (freq n)⁻¹ * x ^ m

noncomputable def wave (m n : ℕ) (x : ℝ) : ℝ :=
  (freq n ^ m)⁻¹ * Real.cos (freq n * x)

noncomputable def profile (m n : ℕ) : ℝ → ℝ :=
  polynomialPart m n + wave m n

lemma polynomial_smooth (m n : ℕ) : ContDiff ℝ ∞ (polynomialPart m n) := by
  unfold polynomialPart
  fun_prop

lemma wave_smooth (m n : ℕ) : ContDiff ℝ ∞ (wave m n) := by
  unfold wave
  fun_prop

lemma profile_smooth (m n : ℕ) : ContDiff ℝ ∞ (profile m n) :=
  (polynomial_smooth m n).add (wave_smooth m n)

lemma cosine_bound (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k Real.cos x‖ ≤ 1 ∧ ‖iteratedDeriv k Real.sin x‖ ≤ 1 := by
  induction k with
  | zero => simpa [Real.norm_eq_abs] using And.intro (Real.abs_cos_le_one x) (Real.abs_sin_le_one x)
  | succ k ih =>
    have h : deriv Real.cos = -Real.sin := by funext x; exact Real.deriv_cos
    rw [iteratedDeriv_succ', iteratedDeriv_succ', h, Real.deriv_sin, iteratedDeriv_neg, norm_neg]
    exact ⟨ih.2, ih.1⟩

lemma cosine_even (k : ℕ) : ‖iteratedDeriv (2 * k) Real.cos 0‖ = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : deriv Real.cos = -Real.sin := by funext x; exact Real.deriv_cos
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, iteratedDeriv_succ', h,
      iteratedDeriv_neg, norm_neg, iteratedDeriv_succ', Real.deriv_sin, ih]

lemma deriv_polynomial (m n k : ℕ) (x : ℝ) :
    iteratedDeriv k (polynomialPart m n) x =
      (freq n)⁻¹ * ((m.descFactorial k : ℝ) * x ^ (m - k)) := by
  unfold polynomialPart
  rw [iteratedDeriv_const_mul, iteratedDeriv_pow]
  fun_prop

lemma deriv_wave (m n k : ℕ) (x : ℝ) :
    iteratedDeriv k (wave m n) x =
      (freq n ^ m)⁻¹ * (freq n ^ k * iteratedDeriv k Real.cos (freq n * x)) := by
  unfold wave
  rw [iteratedDeriv_const_mul, iteratedDeriv_comp_const_mul Real.contDiff_cos]
  fun_prop

lemma deriv_profile (m n k : ℕ) (x : ℝ) :
    iteratedDeriv k (profile m n) x =
      iteratedDeriv k (polynomialPart m n) x + iteratedDeriv k (wave m n) x := by
  exact iteratedDeriv_add
    ((polynomial_smooth m n).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt
    ((wave_smooth m n).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt

lemma wave_bound (m n k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (wave m n) x‖ ≤ (freq n ^ m)⁻¹ * freq n ^ k := by
  have hp := freq_pos n
  rw [deriv_wave, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (freq n ^ m)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ freq n ^ k)]
  have := (cosine_bound k (freq n * x)).1
  calc
    _ ≤ (freq n ^ m)⁻¹ * (freq n ^ k * 1) := by gcongr
    _ = _ := by ring

lemma wave_small (m n k : ℕ) (hk : k < m) (x : ℝ) :
    ‖iteratedDeriv k (wave m n) x‖ ≤ (freq n)⁻¹ := by
  have hp : 0 < freq n := freq_pos n
  apply (wave_bound m n k x).trans
  rw [← div_eq_inv_mul, div_le_iff₀ (pow_pos hp _), le_inv_mul_iff₀ hp, ← pow_succ']
  exact pow_le_pow_right₀ (freq_one n) (by omega)

lemma polynomial_bound (m n k : ℕ) (x : E) :
    ‖iteratedDeriv k (polynomialPart m n) (coord x)‖ ≤
      (freq n)⁻¹ * (m.descFactorial k : ℝ) * bracket x ^ m := by
  have hp0 := freq_pos n
  rw [deriv_polynomial, norm_mul, norm_mul, norm_pow, coord_norm,
    Real.norm_of_nonneg (by positivity : 0 ≤ (freq n)⁻¹), Real.norm_natCast, mul_assoc]
  have hp := (pow_le_pow_left₀ (norm_nonneg x) (norm_bracket x) (m-k)).trans
    (pow_le_pow_right₀ (bracket_one x) (Nat.sub_le m k))
  gcongr

lemma zero_smooth : ContDiff ℝ ∞ (0 : E → ℝ) := contDiff_const

lemma D_zero (k : ℕ) (x : E) : D k (0 : E → ℝ) x = 0 := by
  change D k ((fun _ : ℝ => (0 : ℝ)) ∘ coord) x = 0
  rw [D_comp _ _ contDiff_const]
  simp

noncomputable def origin : M := ⟨0, zero_smooth, by
  intro α
  rw [alpha_eq α]
  refine ⟨0, ?_⟩
  change eLpNorm (fun x => (bracket x)⁻¹ ^ 0 * D (α 0) 0 x) ⊤ volume < ⊤
  simp only [D_zero, mul_zero]
  exact eLpNorm_zero.trans_lt (by simp)⟩

noncomputable def exampleFun (m n : ℕ) : M := ⟨profile m n ∘ coord,
  (profile_smooth m n).comp coord.contDiff, by
  intro α
  rw [alpha_eq α]
  let k := α 0
  let A : ℝ := (freq n)⁻¹ * (m.descFactorial k : ℝ)
  let B : ℝ := (freq n ^ m)⁻¹ * freq n ^ k
  have hn := freq_pos n
  refine ⟨m, (eLp_bound (C := A + B) ?_).trans_lt ENNReal.ofReal_lt_top⟩
  intro x
  change ‖(bracket x)⁻¹ ^ m * D k (profile m n ∘ coord) x‖ ≤ A + B
  have hpos : 0 < bracket x := zero_lt_one.trans_le (bracket_one x)
  have hpow : 0 < bracket x ^ m := pow_pos hpos _
  rw [D_comp _ _ (profile_smooth m n), deriv_profile, norm_mul, norm_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_pow, ← div_eq_inv_mul]
  apply (div_le_iff₀ hpow).mpr
  calc
    _ ≤ A * bracket x ^ m + B :=
      (norm_add_le _ _).trans (add_le_add (polynomial_bound m n k x) (wave_bound m n k _))
    _ ≤ (A+B) * bracket x ^ m := by
      rw [add_mul]
      have hB : 0 ≤ B := by dsimp [B]; positivity
      have hh := one_le_pow₀ (bracket_one x) (n := m)
      linarith [mul_le_mul_of_nonneg_left hh hB]⟩

lemma example_D (m n k : ℕ) (x : E) :
    D k (exampleFun m n).val x = iteratedDeriv k (profile m n) (coord x) :=
  D_comp k _ (profile_smooth m n) x

lemma origin_D (k : ℕ) (x : E) : D k origin.val x = 0 := by
  exact D_zero k x

lemma row_large (m n : ℕ) :
    freq n ≤ ‖D (2 * (m + 1)) (exampleFun m n).val 0‖ := by
  let k := 2 * (m + 1)
  have hmk : m < k := by dsimp [k]; omega
  have hpow := Nat.descFactorial_eq_zero_iff_lt.mpr hmk
  have hpos : 0 < freq n := freq_pos n
  change freq n ≤ ‖D k (exampleFun m n).val 0‖
  rw [example_D, deriv_profile, deriv_polynomial, hpow, Nat.cast_zero, zero_mul,
    mul_zero, zero_add, deriv_wave, map_zero, mul_zero, norm_mul, norm_mul,
    cosine_even (m + 1), mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ (freq n ^ m)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ freq n ^ k), ← div_eq_inv_mul]
  apply (le_div_iff₀ (pow_pos hpos _)).mpr
  rw [← pow_succ']
  exact pow_le_pow_right₀ (freq_one n) (by omega)

lemma point_large (m n : ℕ) (t : ℝ) :
    (freq n)⁻¹ * t ^ m - 1 ≤ ‖(exampleFun m n).val (point t)‖ := by
  change _ ≤ ‖profile m n (coord (point t))‖
  rw [coord_point]
  have hb := wave_bound m n 0 t
  rw [iteratedDeriv_zero, pow_zero, mul_one] at hb
  have hi : (freq n ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (freq_one n))
  have hs := neg_le_of_abs_le (hb.trans hi)
  have hp := le_abs_self (profile m n t)
  change _ ≤ |profile m n t|
  change -(1 : ℝ) ≤ wave m n t at hs
  change polynomialPart m n t + wave m n t ≤ _ at hp
  unfold polynomialPart at hp
  linarith


noncomputable def bump (x : E) : ContDiffBump x := ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def bumpSchwartz (x : E) : SchwartzMap E ℝ :=
  (bump x).hasCompactSupport.toSchwartzMap (bump x).contDiff

@[simp] lemma bump_center (x : E) : bumpSchwartz x x = 1 := by
  exact (bump x).one_of_mem_closedBall (by simp [bump])

lemma weight_bound (φ : SchwartzMap E ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖φ x‖ * bracket x ^ N ≤ C := by
  obtain ⟨A, hA, hAz⟩ := φ.decay 0 0
  obtain ⟨B, hB, hBz⟩ := φ.decay N 0
  refine ⟨(2 : ℝ)^N * (A+B), by positivity, fun x => ?_⟩
  have ha : ‖φ x‖ ≤ A := by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hAz x
  have hb : ‖x‖^N * ‖φ x‖ ≤ B := by simpa only [norm_iteratedFDeriv_zero] using hBz x
  have hp := bracket_one x
  by_cases hx : ‖x‖ ≤ 1
  · have hh : bracket x ≤ 2 := by linarith [bracket_upper x]
    calc
      _ ≤ A * (2 : ℝ)^N := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (2 : ℝ)^N by positivity) hB.le]
  · have hh : bracket x ≤ 2 * ‖x‖ := by linarith [bracket_upper x]
    calc
      _ ≤ ‖φ x‖ * (2 * ‖x‖)^N := by gcongr
      _ = (2 : ℝ)^N * (‖x‖^N * ‖φ x‖) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; linarith

noncomputable def weighted (φ : SchwartzMap E ℝ) (k : ℕ) (f : E → ℝ) : E → ℝ :=
  fun x => φ x * D k f x

lemma weighted_cont (φ : SchwartzMap E ℝ) (k : ℕ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (weighted φ k f) :=
  φ.continuous.mul (D_cont k hf)

lemma moderate_pointwise (f : M) (k : ℕ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : E, ‖D k f.val x‖ ≤ C * bracket x ^ N := by
  obtain ⟨N, hN⟩ := f.property.2 (fun _ => k)
  let u := fun x : E => (bracket x)⁻¹ ^ N * D k f.val x
  change eLpNorm u ⊤ volume < ⊤ at hN
  let C := (eLpNorm u ⊤ volume).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  refine ⟨N, C, hC, fun x => ?_⟩
  have hc : Continuous u :=
    ((bracket_cont.inv₀ (fun y => (zero_lt_one.trans_le (bracket_one y)).ne')).pow N).mul
      (D_cont k f.property.1)
  have h := pointwise_le hc hC (le_of_eq (ENNReal.ofReal_toReal hN.ne).symm) x
  have hp : 0 < bracket x := zero_lt_one.trans_le (bracket_one x)
  dsimp only [u] at h
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    inv_pow, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hp _)] at h
  exact h

lemma weighted_finite (φ : SchwartzMap E ℝ) (k : ℕ) (f : M) :
    eLpNorm (weighted φ k f.val) ⊤ volume < ⊤ := by
  obtain ⟨N, C, hC, hbound⟩ := moderate_pointwise f k
  obtain ⟨B, hB, hb⟩ := weight_bound φ N
  refine (eLp_bound (C := C * B) ?_).trans_lt ENNReal.ofReal_lt_top
  intro x
  calc
    ‖weighted φ k f.val x‖ = ‖φ x‖ * ‖D k f.val x‖ := norm_mul _ _
    _ ≤ ‖φ x‖ * (C * bracket x ^ N) := mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)
    _ = C * (‖φ x‖ * bracket x ^ N) := by ring
    _ ≤ C * B := mul_le_mul_of_nonneg_left (hb x) hC

lemma ball_open (φ : SchwartzMap E ℝ) (α : Fin 1 → ℕ) (f : M) (r : ℝ) (hr : 0 < r) :
    IsOpen (seminormBall φ α f r) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨φ, α, f, r, hr, rfl⟩

lemma ball_origin (φ : SchwartzMap E ℝ) (k : ℕ) (f : M) (r : ℝ) :
    f ∈ seminormBall φ (fun _ => k) origin r ↔
      eLpNorm (weighted φ k f.val) ⊤ volume < ENNReal.ofReal r := by
  change eLpNorm (weighted φ k (f.val - origin.val)) ⊤ volume < ENNReal.ofReal r ↔ _
  change eLpNorm (weighted φ k (f.val - 0)) ⊤ volume < ENNReal.ofReal r ↔ _
  rw [sub_zero]

lemma compact_bound {K : Set M} (hK : IsCompact K) (φ : SchwartzMap E ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ f ∈ K, ∀ x : E, ‖weighted φ k f.val x‖ ≤ C := by
  classical
  let U := fun n : ℕ => seminormBall φ (fun _ => k) origin (freq n)
  have hcov : K ⊆ ⋃ n, U n := by
    intro f hf
    let r := eLpNorm (weighted φ k f.val) ⊤ volume
    obtain ⟨n, hn⟩ := exists_nat_gt r.toReal
    refine mem_iUnion.mpr ⟨n, (ball_origin φ k f _).mpr ?_⟩
    rw [← ENNReal.ofReal_toReal (weighted_finite φ k f).ne]
    apply (ENNReal.ofReal_lt_ofReal_iff (freq_pos n)).mpr
    change r.toReal < (n : ℝ) + 1
    linarith
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun n => ball_open _ _ _ _ (freq_pos n)) hcov
  refine ⟨freq (t.sup id), ?_⟩
  intro f hf x
  obtain ⟨n, hn, hfn⟩ := mem_iUnion₂.mp (ht hf)
  apply (pointwise_le (weighted_cont φ k f.property.1) (freq_pos n).le
    ((ball_origin φ k f _).mp hfn).le x).trans
  unfold freq
  have hh : n ≤ t.sup id := Finset.le_sup (f := id) hn
  exact add_le_add (by exact_mod_cast hh) le_rfl

instance : T1Space M where
  t1 f := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    have hg' : g ≠ f := by simpa using hg
    have hne : ¬ ∀ x : E, f.val x = g.val x := by
      intro he
      exact hg' ((Subtype.ext (funext he)).symm)
    obtain ⟨x, hx⟩ := not_forall.mp hne
    let φ := bumpSchwartz x
    let r := ‖f.val x - g.val x‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    apply mem_of_superset ((ball_open φ (fun _ => 0) g r hr).mem_nhds ?_) ?_
    · change eLpNorm (weighted φ 0 (g.val - g.val)) ⊤ volume < ENNReal.ofReal r
      rw [sub_self]
      have he : weighted φ 0 (0 : E → ℝ) = 0 := by
        funext x
        simp [weighted, D_zero]
      rw [he, eLpNorm_zero]
      exact ENNReal.ofReal_pos.mpr hr
    · intro u hu
      by_contra! huf
      have huf' : u = f := by simpa using huf
      subst u
      change eLpNorm (weighted φ 0 (f.val - g.val)) ⊤ volume < ENNReal.ofReal r at hu
      let q := eLpNorm (weighted φ 0 (f.val - g.val)) ⊤ volume
      have hq : q ≠ ⊤ := (hu.trans ENNReal.ofReal_lt_top).ne
      have hb := pointwise_le (weighted_cont φ 0 (f.property.1.sub g.property.1))
        ENNReal.toReal_nonneg (le_of_eq (ENNReal.ofReal_toReal hq).symm) x
      have hlt : q.toReal < r := by
        apply (ENNReal.ofReal_lt_ofReal_iff hr).mp
        simpa only [ENNReal.ofReal_toReal hq] using hu
      have he : ‖weighted φ 0 (f.val - g.val) x‖ = r := by
        simp [weighted, φ, r]
      change ‖weighted φ 0 (f.val - g.val) x‖ ≤ q.toReal at hb
      rw [he] at hb
      exact (not_le_of_gt hlt) hb

lemma example_small (φ : SchwartzMap E ℝ) (m k : ℕ) (hk : k < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : E),
      ‖weighted φ k (exampleFun m n).val x‖ ≤ C / freq n := by
  obtain ⟨A, hA, ha⟩ := weight_bound φ m
  obtain ⟨B, hB, hb⟩ := weight_bound φ 0
  refine ⟨(m.descFactorial k : ℝ) * A + B, by positivity, ?_⟩
  intro n x
  have hpos := freq_pos n
  have hb' : ‖φ x‖ ≤ B := by simpa using hb x
  rw [weighted, norm_mul, example_D, deriv_profile]
  calc
    _ ≤ ‖φ x‖ * (‖iteratedDeriv k (polynomialPart m n) (coord x)‖ +
      ‖iteratedDeriv k (wave m n) (coord x)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ ‖φ x‖ * ((freq n)⁻¹ * (m.descFactorial k : ℝ) * bracket x ^ m + (freq n)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add (polynomial_bound m n k x) (wave_small m n k hk _))
        (norm_nonneg _)
    _ = ((m.descFactorial k : ℝ) * (‖φ x‖ * bracket x ^ m) + ‖φ x‖) / freq n := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := by gcongr; exact ha x

lemma eventually_ball (φ : SchwartzMap E ℝ) (k m : ℕ) (hk : k < m) (f : M) (r : ℝ)
    (hr : 0 < r) (hz : origin ∈ seminormBall φ (fun _ => k) f r) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, exampleFun m n ∈ seminormBall φ (fun _ => k) f r := by
  change eLpNorm (weighted φ k (origin.val - f.val)) ⊤ volume < ENNReal.ofReal r at hz
  let q := eLpNorm (weighted φ k (origin.val - f.val)) ⊤ volume
  have hq : q ≠ ⊤ := (hz.trans ENNReal.ofReal_lt_top).ne
  have hqr : q.toReal < r := by
    apply (ENNReal.ofReal_lt_ofReal_iff hr).mp
    simpa only [ENNReal.ofReal_toReal hq] using hz
  let δ := (r - q.toReal) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, hC, hsmall⟩ := example_small φ m k hk
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hfreq : (N : ℝ) < freq n := by
    have hnn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    unfold freq
    linarith
  have hCn : C / freq n ≤ δ := by
    apply (div_le_iff₀ (freq_pos n)).mpr
    have hh := (div_lt_iff₀ hδ).mp (hN.trans hfreq)
    linarith
  change eLpNorm (weighted φ k ((exampleFun m n).val - f.val)) ⊤ volume < ENNReal.ofReal r
  refine (eLp_bound (C := δ + q.toReal) ?_).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by dsimp [δ]; linarith))
  intro x
  have he : weighted φ k ((exampleFun m n).val - f.val) x =
      weighted φ k (exampleFun m n).val x + weighted φ k (origin.val - f.val) x := by
    unfold weighted
    rw [D_sub _ (exampleFun m n).property.1 f.property.1, D_sub _ origin.property.1 f.property.1,
      origin_D]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((hsmall n x).trans hCn) ?_)
  exact pointwise_le (weighted_cont φ k (origin.property.1.sub f.property.1)) ENNReal.toReal_nonneg
    (le_of_eq (ENNReal.ofReal_toReal hq).symm) x

def bad : Set M := Set.range (fun p : ℕ × ℕ => exampleFun p.1 p.2)

lemma origin_closure : origin ∈ closure bad := by
  classical
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨V, ⟨S, ⟨hS, hsub⟩, rfl⟩, hz, hVU⟩ :=
    (TopologicalSpace.isTopologicalBasis_of_subbasis (rfl :
      (inferInstance : TopologicalSpace M) = moderateTopology 1)).mem_nhds_iff.mp hU
  let : Fintype S := hS.fintype
  have hs : ∀ s : S, ∃ (φ : SchwartzMap E ℝ) (α : Fin 1 → ℕ) (f : M) (r : ℝ),
      0 < r ∧ s.val = seminormBall φ α f r := fun s => hsub s.property
  choose φ α f r hr he using hs
  let m := (Finset.univ.sup (fun s : S => α s 0)) + 1
  have hh : ∀ s : S, ∃ N : ℕ, ∀ n ≥ N, exampleFun m n ∈ s.val := by
    intro s
    have hm : α s 0 < m := Nat.lt_succ_of_le (Finset.le_sup (f := fun s : S => α s 0) (Finset.mem_univ s))
    have hz' : origin ∈ s.val := mem_sInter.mp hz _ s.property
    rw [he s, alpha_eq (α s)] at hz' ⊢
    exact eventually_ball _ _ _ hm _ _ (hr s) hz'
  choose N hN using hh
  let n := Finset.univ.sup N
  refine ⟨exampleFun m n, hVU (mem_sInter.mpr ?_), ⟨(m,n), rfl⟩⟩
  intro s hs
  exact hN ⟨s,hs⟩ n (Finset.le_sup (Finset.mem_univ _))

lemma origin_not_bad : origin ∉ bad := by
  rintro ⟨⟨m,n⟩, h⟩
  change exampleFun m n = origin at h
  have hy := row_large m n
  rw [h, origin_D, norm_zero] at hy
  exact (not_le_of_gt (freq_pos n)) hy


noncomputable def radius (i : ℕ) : ℝ := 4 * freq i

noncomputable def grid (i : ℕ) : E := point (radius i)

lemma radius_four (i : ℕ) : 4 ≤ radius i := by
  unfold radius
  linarith [freq_one i]

lemma radius_pos (i : ℕ) : 0 < radius i := by linarith [radius_four i]

lemma grid_separated {i j : ℕ} (h : i ≠ j) : 4 ≤ dist (grid i) (grid j) := by
  rw [dist_eq_norm, ← coord_norm, map_sub]
  simp only [grid, coord_point, Real.norm_eq_abs]
  unfold radius freq
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    linarith [neg_le_abs (4 * ((i : ℝ) + 1) - 4 * ((j : ℝ) + 1))]
  · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
    linarith [le_abs_self (4 * ((i : ℝ) + 1) - 4 * ((j : ℝ) + 1))]

noncomputable def gridTerm (w : ℕ → ℝ) (i : ℕ) (x : E) : ℝ :=
  w i * bumpSchwartz 0 (x + -grid i)

noncomputable def gridFun (w : ℕ → ℝ) (x : E) : ℝ :=
  ∑ᶠ i, gridTerm w i x

lemma term_zero (w : ℕ → ℝ) (i : ℕ) {x : E} (h : 1 ≤ dist x (grid i)) :
    gridTerm w i x = 0 := by
  have hb : bumpSchwartz 0 (x + -grid i) = 0 := by
    apply (bump 0).zero_of_le_dist
    simpa [bump, dist_eq_norm, sub_eq_add_neg] using h
  simp [gridTerm, hb]

lemma grid_near (w : ℕ → ℝ) {x : E} {i : ℕ} (hx : dist x (grid i) < 3/2) :
    gridFun w =ᶠ[𝓝 x] gridTerm w i := by
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨1/2, by norm_num, fun y hy => ?_⟩
  apply finsum_eq_single _ i
  intro j hj
  apply term_zero
  have h1 := dist_triangle (grid i) y (grid j)
  have h2 := dist_triangle y x (grid i)
  have h3 := grid_separated (Ne.symm hj)
  rw [dist_comm (grid i) y] at h1
  linarith

lemma grid_far (w : ℕ → ℝ) {x : E} (hx : ∀ i, 3/2 ≤ dist x (grid i)) :
    gridFun w =ᶠ[𝓝 x] (0 : E → ℝ) := by
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨1/2, by norm_num, fun y hy => ?_⟩
  apply finsum_eq_zero_of_forall_eq_zero
  intro i
  apply term_zero
  have h := dist_triangle x y (grid i)
  rw [dist_comm x y] at h
  linarith [hx i]

lemma term_smooth (w : ℕ → ℝ) (i : ℕ) : ContDiff ℝ ∞ (gridTerm w i) := by
  unfold gridTerm
  exact contDiff_const.mul ((bumpSchwartz 0).smooth'.comp (contDiff_id.add contDiff_const))

lemma grid_smooth (w : ℕ → ℝ) : ContDiff ℝ ∞ (gridFun w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : ∃ i, dist x (grid i) < 3/2
  · obtain ⟨i, hi⟩ := hx
    exact (term_smooth w i).contDiffAt.congr_of_eventuallyEq (grid_near w hi)
  · exact zero_smooth.contDiffAt.congr_of_eventuallyEq (grid_far w (fun i => le_of_not_gt (fun h => hx ⟨i,h⟩)))

lemma grid_value (w : ℕ → ℝ) (i : ℕ) : gridFun w (grid i) = w i := by
  rw [(grid_near w (i := i) (x := grid i) (by norm_num)).eq_of_nhds]
  simp [gridTerm]

lemma term_deriv (w : ℕ → ℝ) (i k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (gridTerm w i) x =
      w i • iteratedFDeriv ℝ k (bumpSchwartz 0 : E → ℝ) (x + -grid i) := by
  have hs : ContDiff ℝ ∞ (fun x : E => bumpSchwartz 0 (x + -grid i)) :=
    (bumpSchwartz 0).smooth'.comp (contDiff_id.add contDiff_const)
  change iteratedFDeriv ℝ k (w i • (fun x : E => bumpSchwartz 0 (x + -grid i))) x = _
  rw [iteratedFDeriv_const_smul_apply
    (hs.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt,
    iteratedFDeriv_comp_add_right]

noncomputable def gridSchwartz (w : ℕ → ℝ)
    (hw : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖w i‖ * radius i ^ k ≤ C) :
    SchwartzMap E ℝ := ⟨gridFun w, grid_smooth w, by
  intro k n
  obtain ⟨C, hC, hc⟩ := hw k
  obtain ⟨A, hA, ha⟩ := (bumpSchwartz 0).decay 0 n
  refine ⟨(2 : ℝ)^k * A * C, fun x => ?_⟩
  by_cases hx : ∃ i, dist x (grid i) < 3/2
  · obtain ⟨i, hi⟩ := hx
    rw [((grid_near w hi).iteratedFDeriv ℝ n).eq_of_nhds, term_deriv, norm_smul]
    have hn : ‖grid i‖ = radius i := by
      simp [grid, Real.norm_eq_abs, abs_of_pos (radius_pos i)]
    have hp := radius_pos i
    have hb : ‖x‖ ≤ 2 * radius i := by
      have hh := dist_triangle x (grid i) 0
      rw [dist_zero_right, dist_zero_right, hn] at hh
      linarith [radius_four i]
    have hda : ‖iteratedFDeriv ℝ n (bumpSchwartz 0 : E → ℝ) (x + -grid i)‖ ≤ A := by
      simpa only [pow_zero, one_mul] using ha (x + -grid i)
    calc
      _ ≤ (2 * radius i)^k * (‖w i‖ * A) := by gcongr
      _ = (2 : ℝ)^k * A * (‖w i‖ * radius i^k) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact hc i
  · rw [((grid_far w (x := x) (fun i => le_of_not_gt (fun h => hx ⟨i,h⟩))).iteratedFDeriv ℝ n).eq_of_nhds,
      iteratedFDeriv_zero]
    simp only [Pi.zero_apply, norm_zero, mul_zero]
    positivity⟩

@[simp] lemma gridSchwartz_value (w : ℕ → ℝ) (hw) (i : ℕ) :
    gridSchwartz w hw (grid i) = w i :=
  grid_value w i


def choiceIndex (n : ℕ → ℕ) : ℕ → ℕ
  | 0 => (n 0 + 1) * 2
  | j + 1 => choiceIndex n j + 1 + (n (j+1) + 1) * (j+3)

lemma choice_mono (n : ℕ → ℕ) : StrictMono (choiceIndex n) := by
  apply strictMono_nat_of_lt_succ
  intro j
  simp only [choiceIndex]
  omega

lemma choice_ge (n : ℕ → ℕ) (j : ℕ) :
    (n j + 1) * (j + 2) ≤ choiceIndex n j := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [choiceIndex, show j + 1 + 2 = j + 3 by omega]
    omega

noncomputable def choiceWeight (n : ℕ → ℕ) (i : ℕ) : ℝ := by
  classical
  exact if h : ∃ j, choiceIndex n j = i then (radius i ^ h.choose)⁻¹ else 0

lemma choiceWeight_value (n : ℕ → ℕ) (j : ℕ) :
    choiceWeight n (choiceIndex n j) = (radius (choiceIndex n j) ^ j)⁻¹ := by
  classical
  unfold choiceWeight
  let h : ∃ k, choiceIndex n k = choiceIndex n j := ⟨j, rfl⟩
  rw [dif_pos h, (choice_mono n).injective h.choose_spec]

lemma choiceWeight_decay (n : ℕ → ℕ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖choiceWeight n i‖ * radius i ^ k ≤ C := by
  classical
  let B := ∑ j ∈ Finset.range k, radius (choiceIndex n j) ^ k
  refine ⟨max 1 B, zero_le_one.trans (le_max_left _ _), fun i => ?_⟩
  have hp := radius_pos i
  have h1 : 1 ≤ radius i := by linarith [radius_four i]
  by_cases hi : ∃ j, choiceIndex n j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [choiceWeight_value, Real.norm_of_nonneg (by positivity : 0 ≤ (radius (choiceIndex n j) ^ j)⁻¹)]
    by_cases hk : k ≤ j
    · apply (le_max_left (1 : ℝ) B).trans'
      rw [← div_eq_inv_mul, div_le_one (pow_pos hp _)]
      exact pow_le_pow_right₀ h1 hk
    · have hwi : (radius (choiceIndex n j) ^ j)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ h1)
      calc
        _ ≤ 1 * radius (choiceIndex n j)^k :=
          mul_le_mul_of_nonneg_right hwi (pow_nonneg hp.le _)
        _ = radius (choiceIndex n j)^k := one_mul _
        _ ≤ B := Finset.single_le_sum (fun a _ => pow_nonneg (radius_pos _).le _) (Finset.mem_range.mpr (by omega))
        _ ≤ _ := le_max_right _ _
  · simp only [choiceWeight, dif_neg hi, norm_zero, zero_mul]
    exact zero_le_one.trans (le_max_left _ _)

lemma degree_bound {K : Set M} (hK : IsCompact K) :
    ∃ L : ℕ, ∀ m n : ℕ, exampleFun m n ∈ K → m < L := by
  classical
  by_contra! h
  have hh : ∀ j : ℕ, ∃ m n : ℕ, exampleFun m n ∈ K ∧ j + 1 ≤ m := by
    intro j
    obtain ⟨m, n, hm, hn⟩ := h (j+1)
    exact ⟨m, n, hm, hn⟩
  choose m n hmem hm using hh
  let φ := gridSchwartz (choiceWeight n) (choiceWeight_decay n)
  obtain ⟨C, hC⟩ := compact_bound hK φ 0
  obtain ⟨j, hj⟩ := exists_nat_gt C
  let i := choiceIndex n j
  let t := radius i
  have ht : 0 < t := radius_pos i
  have ht1 : 1 ≤ t := by linarith [radius_four i]
  have htn := freq_pos (n j)
  have hc : (freq (n j)) * ((j : ℝ) + 2) ≤ (i : ℝ) := by
    have hh : (((n j + 1) * (j + 2) : ℕ) : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast choice_ge n j
    push_cast at hh
    exact hh
  have ht' : freq (n j) * ((j : ℝ) + 2) ≤ t := by
    unfold t radius freq
    unfold freq at hc
    linarith
  have hp : (j : ℝ) + 2 ≤ t / freq (n j) := by
    apply (le_div_iff₀ htn).mpr
    linarith
  have hlarge : ((j : ℝ) + 2) * t ^ j ≤ t ^ (m j) / freq (n j) := by
    calc
      _ ≤ (t / freq (n j)) * t ^ j := mul_le_mul_of_nonneg_right hp (pow_nonneg ht.le _)
      _ = t ^ (j+1) / freq (n j) := by rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ ht1 (hm j)) htn.le
  have hl : (j : ℝ) * t^j ≤ (freq (n j))⁻¹ * t^(m j) - 1 := by
    rw [← div_eq_inv_mul]
    nlinarith [one_le_pow₀ ht1 (n := j)]
  have he := hC (exampleFun (m j) (n j)) (hmem j) (grid i)
  have he' : ‖weighted φ 0 (exampleFun (m j) (n j)).val (grid i)‖ =
      ‖(exampleFun (m j) (n j)).val (point t)‖ / t ^ j := by
    rw [weighted, D_zero_order, norm_mul]
    change ‖gridSchwartz (choiceWeight n) (choiceWeight_decay n) (grid i)‖ * _ = _
    rw [gridSchwartz_value, choiceWeight_value n j,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _)), ← div_eq_inv_mul]
    rfl
  rw [he'] at he
  have hlow : (j : ℝ) ≤ ‖(exampleFun (m j) (n j)).val (point t)‖ / t ^ j :=
    (le_div_iff₀ (pow_pos ht _)).mpr (hl.trans (point_large (m j) (n j) t))
  exact (not_le_of_gt hj) (hlow.trans he)

lemma row_bound {K : Set M} (hK : IsCompact K) (m : ℕ) :
    ∃ L : ℕ, ∀ n : ℕ, exampleFun m n ∈ K → n < L := by
  obtain ⟨C, hc⟩ := compact_bound hK (bumpSchwartz 0) (2 * (m + 1))
  obtain ⟨N, hN⟩ := exists_nat_gt C
  refine ⟨N, fun n hn => ?_⟩
  have hh := hc (exampleFun m n) hn 0
  rw [weighted, bump_center, one_mul] at hh
  have hle := (row_large m n).trans hh
  have h : (n : ℝ) < (N : ℝ) := by unfold freq at hle; linarith
  exact_mod_cast h

lemma finite_inter {K : Set M} (hK : IsCompact K) : (bad ∩ K).Finite := by
  classical
  obtain ⟨L, hL⟩ := degree_bound hK
  choose N hN using row_bound hK
  let T := (Finset.range L).product (Finset.range ((Finset.range L).sup N))
  refine (T.finite_toSet.image (fun p : ℕ × ℕ => exampleFun p.1 p.2)).subset ?_
  rintro f ⟨⟨⟨m,n⟩, rfl⟩, hf⟩
  have hm := Finset.mem_range.mpr (hL m n hf)
  have hn := (hN m n hf).trans_le (Finset.le_sup (f := N) hm)
  exact ⟨(m,n), Finset.mem_product.mpr ⟨hm, Finset.mem_range.mpr hn⟩, rfl⟩

end Mo416879

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416879.main) := by
  intro h
  let : CompactlyGeneratedSpace Mo416879.M := h 1
  have hc : IsClosed Mo416879.bad :=
    CompactlyGeneratedSpace.isClosed (fun _ hK => (Mo416879.finite_inter hK).isClosed)
  exact Mo416879.origin_not_bad (hc.closure_eq ▸ Mo416879.origin_closure)
