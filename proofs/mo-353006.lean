import OMAStatements.S_mo_353006

open MeasureTheory Set Metric Filter
open scoped Topology BigOperators ENNReal
open OMA.S_mo_353006 (R2 h1SqDiff)

namespace Stability353006

noncomputable section

private abbrev Dual := R2 →L[ℝ] ℝ

private def base : ContDiffBump (0 : R2) := ⟨1/2, 1, by norm_num, by norm_num⟩

private def scaled (q : R2) (t : ℝ) (z : R2) : ℝ := base (t • (z-q))

private theorem scaled_smooth (q : R2) (t : ℝ) : ContDiff ℝ 1 (scaled q t) := by
  change ContDiff ℝ 1 ((base : R2 → ℝ) ∘ fun z : R2 => t • (z-q))
  exact base.contDiff.comp (ContDiff.const_smul t (contDiff_id.sub (contDiff_const (c := q))))

private theorem scaled_deriv (q : R2) (t : ℝ) (z : R2) :
    fderiv ℝ (scaled q t) z = t • fderiv ℝ (base : R2 → ℝ) (t • (z-q)) := by
  have hh : HasFDerivAt (fun z : R2 => t • (z-q))
      (t • ContinuousLinearMap.id ℝ R2) z :=
    ((hasFDerivAt_id z).sub_const q).const_smul t
  have hb : ContDiff ℝ 1 (base : R2 → ℝ) := base.contDiff
  have h := ((hb.differentiable (by norm_num) _).hasFDerivAt).comp z hh
  change fderiv ℝ ((base : R2 → ℝ) ∘ fun z : R2 => t • (z-q)) z = _
  simpa only [ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply,
    ContinuousLinearMap.comp_id] using h.fderiv

private theorem scaled_zero {q z : R2} {t : ℝ} (ht : 0 < t) (hz : t⁻¹ ≤ dist z q) :
    scaled q t z = 0 := by
  change base (t • (z-q)) = 0
  apply Function.notMem_support.mp
  rw [base.support_eq]
  change ¬dist (t • (z-q)) 0 < 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm]
  simpa only [mul_comm] using not_lt_of_ge ((inv_le_iff_one_le_mul₀ ht).1 hz)

private theorem scaled_one {q z : R2} {t : ℝ} (ht : 0 < t) (hz : dist z q ≤ t⁻¹/2) :
    scaled q t z = 1 := by
  apply base.one_of_mem_closedBall
  change dist (t • (z-q)) 0 ≤ 1/2
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm]
  have h := mul_le_mul_of_nonneg_left hz ht.le
  rwa [← mul_div_assoc, mul_inv_cancel₀ ht.ne'] at h

private theorem scaled_support (q : R2) {t : ℝ} (ht : 0 < t) :
    tsupport (scaled q t) ⊆ closedBall q t⁻¹ :=
  closure_minimal (fun z hz => by
    by_contra hn
    exact (Function.mem_support.1 hz) (scaled_zero ht (le_of_not_ge hn)))
    isClosed_closedBall

private theorem scaled_deriv_support {q z : R2} {t : ℝ} (ht : 0 < t)
    (hz : fderiv ℝ (scaled q t) z ≠ 0) : t⁻¹/2 ≤ dist z q ∧ dist z q ≤ t⁻¹ := by
  refine ⟨?_, scaled_support q ht (support_fderiv_subset ℝ hz)⟩
  by_contra hn
  have he : scaled q t =ᶠ[𝓝 z] (fun _ => 1) := by
    have hh : ball q (t⁻¹ / 2) ∈ 𝓝 z := isOpen_ball.mem_nhds (lt_of_not_ge hn)
    filter_upwards [hh] with x hx
    exact scaled_one ht (mem_ball.1 hx).le
  exact hz (he.fderiv_eq.trans (fderiv_const_apply 1))

private def gradSq (f : R2 → ℝ) (z : R2) : ℝ := ‖fderiv ℝ f z‖ ^ 2
private def energy (f : R2 → ℝ) (z : R2) : ℝ := (f z)^2 + gradSq f z

private theorem gradSq_integrable {f : R2 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (gradSq f) := by
  have h : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  apply (h.norm.pow 2).integrable_of_hasCompactSupport
  apply (hc.fderiv (𝕜 := ℝ)).mono'
  intro z hz
  by_contra hzero
  have he : fderiv ℝ f z = 0 := Function.notMem_support.1 (fun hh => hzero (subset_closure hh))
  exact (Function.mem_support.1 hz) (by simp [he])

private theorem energy_integrable {f : R2 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (energy f) := by
  have hh : HasCompactSupport (fun z => f z ^ 2) := by
    apply hc.mono'
    intro z hz
    by_contra hzero
    exact (Function.mem_support.1 hz) (by simp [Function.notMem_support.1 (fun hh => hzero (subset_closure hh))])
  exact ((hf.continuous.pow 2).integrable_of_hasCompactSupport hh).add (gradSq_integrable hf hc)

private def baseEnergy : ℝ := ∫ z : R2, gradSq base z

private theorem gradSq_scaled (q : R2) {t : ℝ} (ht : 0 < t) :
    ∫ z : R2, gradSq (scaled q t) z = baseEnergy := by
  simp only [gradSq, scaled_deriv, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
  rw [integral_const_mul]
  change t^2 * (∫ z : R2, (fun x : R2 => ‖fderiv ℝ (base : R2 → ℝ) (t • x)‖^2) (z-q)) = _
  rw [integral_sub_right_eq_self (μ := volume) (fun x : R2 => ‖fderiv ℝ (base : R2 → ℝ) (t • x)‖^2) q,
    Measure.integral_comp_smul_of_nonneg (μ := volume) (fun z : R2 => ‖fderiv ℝ (base : R2 → ℝ) z‖^2) t (hR := ht.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]
  rfl

private theorem norm_sum_sq {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (v : ι → E)
    (h : ∀ i j, i ≠ j → v i = 0 ∨ v j = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  by_cases hn : ∃ i ∈ s, v i ≠ 0
  · obtain ⟨i,hi,hne⟩ := hn
    rw [Finset.sum_eq_single i (fun j _ hj => (h j i hj).resolve_right hne) (fun h => False.elim (h hi))]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [(h j i hj).resolve_right hne])
      (fun h => False.elim (h hi))]
  · have hh (i : ι) (hi : i ∈ s) : v i = 0 := by by_contra hne; exact hn ⟨i,hi,hne⟩
    rw [Finset.sum_eq_zero hh]
    symm
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      Finset.sum_eq_zero (s := s) (f := fun i => ‖v i‖ ^ 2) (fun i hi => by simp [hh i hi])

private def scaleFactor (r : ℝ) (j : ℕ) : ℝ := (4 : ℝ)^j / r

private theorem factor_pos {r : ℝ} (hr : 0 < r) (j : ℕ) : 0 < scaleFactor r j := by
  unfold scaleFactor
  positivity

private theorem factor_le {r : ℝ} (hr : 0 < r) {i j : ℕ} (h : i ≤ j) :
    scaleFactor r i ≤ scaleFactor r j := by
  unfold scaleFactor
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hr.le

private theorem grad_disjoint (q z : R2) {r : ℝ} (hr : 0 < r) (i j : ℕ) (hij : i ≠ j) :
    fderiv ℝ (scaled q (scaleFactor r i)) z = 0 ∨ fderiv ℝ (scaled q (scaleFactor r j)) z = 0 := by
  suffices hh : ∀ i j : ℕ, i < j → fderiv ℝ (scaled q (scaleFactor r i)) z ≠ 0 →
      fderiv ℝ (scaled q (scaleFactor r j)) z ≠ 0 → False by
    by_contra hn
    push Not at hn
    rcases lt_or_gt_of_ne hij with h | h
    · exact hh i j h hn.1 hn.2
    · exact hh j i h hn.2 hn.1
  intro i j h hi hj
  have hm := factor_le hr (show i+1 ≤ j by omega)
  have he : scaleFactor r (i+1) = 4*scaleFactor r i := by unfold scaleFactor; rw [pow_succ]; ring
  have hi' := (scaled_deriv_support (factor_pos hr i) hi).1
  have hj' := (scaled_deriv_support (factor_pos hr j) hj).2
  have hd : (scaleFactor r j)⁻¹ < (scaleFactor r i)⁻¹/2 := by
    rw [show (scaleFactor r i)⁻¹/2 = (2 * scaleFactor r i)⁻¹ by ring]
    have hi0 := factor_pos hr i
    apply (inv_lt_inv₀ (factor_pos hr j) (by positivity)).2
    rw [he] at hm
    linarith [factor_pos hr i]
  exact (not_lt_of_ge (hi'.trans hj')) hd

private def averageBumps (q : R2) (r : ℝ) (N : ℕ) : R2 → ℝ :=
  (N : ℝ)⁻¹ • fun z => ∑ j ∈ Finset.range N, scaled q (scaleFactor r j) z

private theorem average_smooth (q : R2) (r : ℝ) (N : ℕ) :
    ContDiff ℝ 1 (averageBumps q r N) := by
  have hh : ContDiff ℝ 1 (fun z : R2 => ∑ j ∈ Finset.range N, scaled q (scaleFactor r j) z) :=
    ContDiff.sum (fun j _ => scaled_smooth q (scaleFactor r j))
  exact ContDiff.const_smul ((N : ℝ)⁻¹) hh

private theorem average_energy (q : R2) {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N) :
    ∫ z : R2, gradSq (averageBumps q r N) z = baseEnergy / N := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hder (z : R2) : fderiv ℝ (averageBumps q r N) z =
      (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, fderiv ℝ (scaled q (scaleFactor r j)) z := by
    rw [averageBumps, fderiv_const_smul_field, Pi.smul_apply, fderiv_fun_sum]
    intro j _
    exact (scaled_smooth q (scaleFactor r j)).differentiable (by norm_num) z
  have hh (j : ℕ) : Integrable (gradSq (scaled q (scaleFactor r j))) :=
    gradSq_integrable (scaled_smooth q _) <|
      IsCompact.of_isClosed_subset (isCompact_closedBall _ _) isClosed_closure (scaled_support q (factor_pos hr j))
  simp only [gradSq, hder, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN'), mul_pow,
    norm_sum_sq _ _ (grad_disjoint q _ hr)]
  rw [integral_const_mul]
  change ((N : ℝ)⁻¹)^2 * (∫ z, ∑ j ∈ Finset.range N, gradSq (scaled q (scaleFactor r j)) z) = _
  rw [integral_finsetSum _ (fun j _ => hh j)]
  simp_rw [gradSq_scaled q (factor_pos hr _)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

private theorem average_zero (q : R2) {r : ℝ} (hr : 0 < r) (N : ℕ) {z : R2} (hz : r ≤ dist z q) :
    averageBumps q r N z = 0 := by
  have h0 : scaleFactor r 0 = r⁻¹ := by simp [scaleFactor, one_div]
  unfold averageBumps
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero, mul_zero]
  intro j _
  apply scaled_zero (factor_pos hr j)
  calc
    (scaleFactor r j)⁻¹ ≤ (scaleFactor r 0)⁻¹ := inv_anti₀ (factor_pos hr 0) (factor_le hr (Nat.zero_le j))
    _ = r := by rw [h0, inv_inv]
    _ ≤ dist z q := hz

private theorem average_one (q : R2) {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N)
    {z : R2} (hz : dist z q ≤ (scaleFactor r N)⁻¹/2) : averageBumps q r N z = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold averageBumps
  simp only [Pi.smul_apply, smul_eq_mul]
  have hh (j : ℕ) (hj : j ∈ Finset.range N) : scaled q (scaleFactor r j) z = 1 := by
    apply scaled_one (factor_pos hr j)
    apply hz.trans
    exact div_le_div_of_nonneg_right
      (inv_anti₀ (factor_pos hr j) (factor_le hr (Finset.mem_range.1 hj).le)) (by norm_num)
  rw [Finset.sum_congr rfl hh, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hN']

private theorem average_bounds (q : R2) (r : ℝ) {N : ℕ} (hN : 0 < N) (z : R2) :
    0 ≤ averageBumps q r N z ∧ averageBumps q r N z ≤ 1 := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold averageBumps
  simp only [Pi.smul_apply, smul_eq_mul]
  constructor
  · positivity [Finset.sum_nonneg (s := Finset.range N) (fun j _ => base.nonneg' (scaleFactor r j • (z-q)))]
  · have h : ∑ j ∈ Finset.range N, scaled q (scaleFactor r j) z ≤ (N : ℝ) := by
      simpa [scaled] using Finset.sum_le_sum (s := Finset.range N) (fun j (_ : j ∈ Finset.range N) =>
        base.le_one (x := scaleFactor r j • (z-q)))
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hN'.le)).trans_eq (inv_mul_cancel₀ hN'.ne')

private theorem small_cutoff (q : R2) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ (r : ℝ) (ψ : R2 → ℝ), 0 < r ∧ r < R ∧
      ContDiff ℝ 1 ψ ∧ tsupport ψ ⊆ closedBall q R ∧
      (∀ z ∈ closedBall q r, ψ z = 1) ∧ (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
      (∫ z : R2, energy ψ z) < ε := by
  let V := (volume : Measure R2).real (closedBall 0 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let s := min (R/2) (min 1 (ε/(4*(V+1))))
  have hs : 0 < s := by dsimp [s]; positivity
  have hsR : s < R := (min_le_left _ _).trans_lt (by linarith)
  have hs1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsε : s ≤ ε / (4*(V+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have harea : (volume : Measure R2).real (closedBall q s) < ε/2 := by
    rw [Measure.addHaar_real_closedBall' _ q hs.le, finrank_euclideanSpace_fin]
    change s^2 * V < ε/2
    have hh := (le_div_iff₀ (show 0 < 4*(V+1) by positivity)).1 hsε
    calc
      _ ≤ s * V := mul_le_mul_of_nonneg_right (by nlinarith) hV
      _ < ε/2 := by nlinarith
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (baseEnergy / (ε/2)))
  have hN' : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN.le)
  have hNN : 0 < N := by exact_mod_cast hN'
  let ψ := averageBumps q s N
  let r := (scaleFactor s N)⁻¹/2
  have hr : 0 < r := by dsimp [r]; positivity [factor_pos hs N]
  have hrs : r ≤ s := by
    have h := inv_anti₀ (factor_pos hs 0) (factor_le hs (Nat.zero_le N))
    have hh : scaleFactor s 0 = s⁻¹ := by simp [scaleFactor, one_div]
    rw [hh, inv_inv] at h
    dsimp [r]
    linarith
  have hψ := average_smooth q s N
  have hψsupp : tsupport ψ ⊆ closedBall q s :=
    closure_minimal (fun z hz => by
      by_contra hn
      exact (Function.mem_support.1 hz) (average_zero q hs N (le_of_not_ge hn)))
      isClosed_closedBall
  have hψcomp : HasCompactSupport ψ := IsCompact.of_isClosed_subset (isCompact_closedBall _ _) isClosed_closure hψsupp
  refine ⟨r,ψ,hr,hrs.trans_lt hsR,hψ,hψsupp.trans (closedBall_subset_closedBall hsR.le),
    fun z hz => average_one q hs hNN hz, average_bounds q s hNN,?_⟩
  have h₂ : (∫ z : R2, gradSq ψ z) < ε/2 := by
    rw [show (∫ z : R2, gradSq ψ z) = baseEnergy / N from average_energy q hs hNN]
    exact (div_lt_iff₀ hN').2 (by
      have hh := (div_lt_iff₀ (show 0 < ε/2 by positivity)).1 ((le_max_right _ _).trans_lt hN)
      linarith)
  have hint : Integrable (fun z => ψ z ^ 2) :=
    (hψ.continuous.pow 2).integrable_of_hasCompactSupport (hψcomp.mono' (fun z hz =>
      subset_closure (Function.mem_support.2 (fun h : ψ z = 0 => Function.mem_support.1 hz (by
        change ψ z ^ 2 = 0
        simp [h])))))
  have h₁ : (∫ z : R2, ψ z ^ 2) ≤ (volume : Measure R2).real (closedBall q s) := by
    have hh : Integrable ((closedBall q s).indicator (fun _ : R2 => (1 : ℝ))) :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).2
        (integrableOn_const (measure_closedBall_lt_top.ne))
    have hle (z : R2) : ψ z ^ 2 ≤ (closedBall q s).indicator (fun _ : R2 => (1 : ℝ)) z := by
      by_cases hz : z ∈ closedBall q s
      · rw [indicator_of_mem hz]
        simpa only [one_pow] using (sq_le_sq₀ (average_bounds q s hNN z).1 zero_le_one).2
          (average_bounds q s hNN z).2
      · rw [indicator_of_notMem hz, show ψ z = 0 from average_zero q hs N (le_of_not_ge hz)]
        norm_num
    have hh' := integral_mono hint hh hle
    simpa [integral_indicator isClosed_closedBall.measurableSet] using hh'
  change (∫ z : R2, ψ z ^ 2 + gradSq ψ z) < ε
  rw [integral_add hint (gradSq_integrable hψ hψcomp)]
  linarith

private def point (x y : ℝ) : R2 := WithLp.toLp 2 ![x,y]

@[local simp] private theorem point_zero_coord (x y : ℝ) : point x y 0 = x := rfl
@[local simp] private theorem point_one_coord (x y : ℝ) : point x y 1 = y := rfl

private theorem point_norm_sq (x y : ℝ) : ‖point x y‖^2 = x^2 + y^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private theorem point_sub (a b c d : ℝ) : point a b - point c d = point (a-c) (b-d) := by
  ext i
  fin_cases i <;> rfl

private theorem point_norm_le (x y : ℝ) : ‖point x y‖ ≤ |x| + |y| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [point_norm_sq]
  nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

private theorem coord_dist (x y : R2) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  change |(x-y) i| ≤ ‖x-y‖
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

private def coord (i : Fin 2) : R2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

@[local simp] private theorem coord_apply (i : Fin 2) (z : R2) : coord i z = z i := rfl

private def ordinate (n : ℕ) : ℝ :=
  max (-1/2) (min (1/2) (((Encodable.decode (α := ℚ) n.unpair.1).getD 0 : ℚ) : ℝ))

private theorem ordinate_bounds (n : ℕ) : |ordinate n| ≤ 1/2 := by
  rw [abs_le]
  unfold ordinate
  refine ⟨?_, max_le (by norm_num) (min_le_left _ _)⟩
  rw [show -(1/2 : ℝ) = -1/2 by ring]
  exact le_max_left _ _

private theorem ordinate_at (q : ℚ) (m : ℕ) (hq : (q : ℝ) ∈ Icc (-1/2 : ℝ) (1/2)) :
    ordinate (Nat.pair (Encodable.encode q) m) = (q : ℝ) := by
  simp only [ordinate, Nat.unpair_pair, Encodable.encodek, Option.getD_some]
  rw [min_eq_right hq.2, max_eq_right hq.1]

private def offset (n : ℕ) : ℝ := (1/8) * (1/4 : ℝ)^n
private def outer (n : ℕ) : ℝ := offset n / 4
private def center (n : ℕ) : R2 := point (offset n) (ordinate n)

private theorem offset_pos (n : ℕ) : 0 < offset n := by unfold offset; positivity

private theorem offset_le {i j : ℕ} (h : i ≤ j) : offset j ≤ offset i := by
  unfold offset
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    (by norm_num)

private theorem offset_succ (n : ℕ) : offset (n+1) = offset n / 4 := by
  unfold offset
  rw [pow_succ]
  ring

private theorem offset_small (n : ℕ) : offset n ≤ 1/8 := by simpa [offset] using offset_le (Nat.zero_le n)

private theorem offset_tendsto : Tendsto offset atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1/8 : ℝ) * (1/4 : ℝ)^n) atTop (𝓝 0)
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) < 1)).const_mul (1/8)

private theorem outer_pos (n : ℕ) : 0 < outer n := by unfold outer; positivity [offset_pos n]

private theorem strips {n : ℕ} {z : R2} (hz : z ∈ closedBall (center n) (outer n)) :
    offset n - outer n ≤ z 0 ∧ z 0 ≤ offset n + outer n := by
  have hh := (coord_dist z (center n) 0).trans (mem_closedBall.1 hz)
  change |z 0 - offset n| ≤ outer n at hh
  have he := abs_le.1 hh
  constructor <;> linarith [he.1,he.2]

private theorem ball_pos {n : ℕ} {z : R2} (hz : z ∈ closedBall (center n) (outer n)) :
    0 < z 0 := by
  have hh := (strips hz).1
  unfold outer at hh
  linarith [offset_pos n]

private theorem balls_disjoint {i j : ℕ} (hij : i ≠ j) {z : R2}
    (hi : z ∈ closedBall (center i) (outer i)) (hj : z ∈ closedBall (center j) (outer j)) : False := by
  suffices hh : ∀ i j : ℕ, i < j →
      z ∈ closedBall (center i) (outer i) → z ∈ closedBall (center j) (outer j) → False by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hh i j h hi hj
    · exact hh j i h hj hi
  intro i j h hi hj
  have h₁ := (strips hi).1
  have h₂ := (strips hj).2
  have he := offset_le (show i+1 ≤ j by omega)
  rw [offset_succ] at he
  unfold outer at h₁ h₂
  linarith [offset_pos i]

private theorem outer_inside (n : ℕ) : closedBall (center n) (outer n) ⊆ closedBall (0 : R2) 1 := by
  intro z hz
  have h := dist_triangle z (center n) 0
  simp only [dist_zero_right] at h
  have hc := (point_norm_le (offset n) (ordinate n)).trans
    (add_le_add (by rw [abs_of_pos (offset_pos n)]) (ordinate_bounds n))
  have hz' := mem_closedBall.1 hz
  unfold outer at hz'
  rw [mem_closedBall, dist_zero_right]
  change ‖center n‖ ≤ offset n + 1/2 at hc
  linarith [offset_small n]

private theorem limit_centers (y : ℝ) (hy : y ∈ Ioo (-1/2 : ℝ) (1/2)) :
    point 0 y ∈ closure (range center) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn
    (show max (y-ε/2) (-1/2) < y from max_lt (by linarith) hy.1)
  have hq : (q : ℝ) ∈ Icc (-1/2 : ℝ) (1/2) :=
    ⟨((le_max_right _ _).trans_lt hq₁).le, (hq₂.trans hy.2).le⟩
  have ht : ∀ᶠ n in atTop, offset n < ε/2 :=
    offset_tendsto.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨m,hm⟩ := eventually_atTop.1 ht
  let n := Nat.pair (Encodable.encode q) m
  have hn := hm n (Nat.right_le_pair _ _)
  have hbound : |y - (q : ℝ)| < ε/2 := by
    rw [abs_of_pos (sub_pos.2 hq₂)]
    linarith [(le_max_left (y-ε/2) (-1/2)).trans_lt hq₁]
  refine ⟨center n, mem_range_self n, ?_⟩
  rw [dist_eq_norm, center, point_sub, ordinate_at q m hq, zero_sub]
  have h := point_norm_le (-offset n) (y-(q : ℝ))
  rw [abs_neg, abs_of_pos (offset_pos n)] at h
  exact h.trans_lt (by linarith)

private def compactSet (r : ℕ → ℝ) : Set R2 := closedBall 0 2 \ ⋃ n, ball (center n) (r n)

private theorem compactSet_closed (r : ℕ → ℝ) : IsClosed (compactSet r) :=
  isClosed_closedBall.sdiff (isOpen_iUnion (fun _ => isOpen_ball))

private theorem compactSet_compact (r : ℕ → ℝ) : IsCompact (compactSet r) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (compactSet_closed r) sdiff_subset

private theorem center_excluded {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (i : ℕ) :
    center i ∉ compactSet r := by
  intro h
  exact h.2 (mem_iUnion.2 ⟨i, mem_ball_self (hr i)⟩)

private theorem slit_excluded {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) {y : ℝ}
    (hy : y ∈ Ioo (-1/2 : ℝ) (1/2)) : point 0 y ∉ interior (compactSet r) := by
  intro h
  have hcl : point 0 y ∈ closure ((compactSet r)ᶜ) :=
    closure_mono (range_subset_iff.2 (center_excluded hr)) (limit_centers y hy)
  exact (by simpa only [closure_compl, mem_compl_iff] using hcl : point 0 y ∉ interior (compactSet r)) h

private theorem frontier_null {r : ℕ → ℝ} (hr : ∀ i, r i ≤ outer i) :
    volume (frontier (compactSet r)) = 0 := by
  let line := (coord 0).ker
  have hline : volume (line : Set R2) = 0 := by
    apply Measure.addHaar_submodule _ _
    intro he
    have hh : point 1 0 ∈ line := he.symm ▸ Submodule.mem_top
    norm_num [line, coord_apply] at hh
  have hsubset : frontier (compactSet r) ⊆
      (sphere 0 2 ∪ (line : Set R2)) ∪ ⋃ n, sphere (center n) (r n) := by
    intro z hz
    by_contra hn
    rw [frontier, (compactSet_closed r).closure_eq] at hz
    have hb : ∀ n : ℕ, r n < dist z (center n) := by
      intro n
      have h := hz.1.2
      have h₁ : r n ≤ dist z (center n) := by
        by_contra he
        exact h (mem_iUnion.2 ⟨n, mem_ball.2 (lt_of_not_ge he)⟩)
      have h₂ : dist z (center n) ≠ r n := fun he =>
        hn (Or.inr (mem_iUnion.2 ⟨n, mem_sphere.2 he⟩))
      exact h₁.lt_of_ne h₂.symm
    have hz0 : z 0 ≠ 0 := fun h => hn (Or.inl (Or.inr h))
    have hzR : dist z (0 : R2) < 2 :=
      (mem_closedBall.1 hz.1.1).lt_of_ne (fun he => hn (Or.inl (Or.inl (mem_sphere.2 he))))
    have hlim : Tendsto (fun n => offset n + outer n) atTop (𝓝 0) := by
      have ht := offset_tendsto.add (offset_tendsto.div_const 4)
      simpa [outer] using ht
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (hlim.eventually (Iio_mem_nhds (half_pos (abs_pos.2 hz0))))
    have hloc : ∀ᶠ x in 𝓝 z, |z 0|/2 < |x 0| := by
      apply ((coord 0).continuous.abs.continuousAt).eventually
      simp only [coord_apply]
      exact Ioi_mem_nhds (half_lt_self (abs_pos.2 hz0))
    have hfin : ∀ᶠ x in 𝓝 z, ∀ n ∈ Finset.range N, x ∉ closedBall (center n) (r n) := by
      rw [eventually_all_finset]
      intro n _
      exact isClosed_closedBall.isOpen_compl.mem_nhds (fun hh => (not_le_of_gt (hb n)) (mem_closedBall.1 hh))
    apply hz.2
    apply mem_interior_iff_mem_nhds.2
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hzR),hloc,hfin] with x hx hloc hfin
    refine ⟨ball_subset_closedBall hx, ?_⟩
    intro hh
    obtain ⟨n,hn'⟩ := mem_iUnion.1 hh
    by_cases hlt : n < N
    · exact hfin n (Finset.mem_range.2 hlt) (ball_subset_closedBall hn')
    · have hsmall := hN n (le_of_not_gt hlt)
      have hstrip := strips ((closedBall_subset_closedBall (hr n)) (ball_subset_closedBall hn'))
      have hpos := ball_pos ((closedBall_subset_closedBall (hr n)) (ball_subset_closedBall hn'))
      rw [abs_of_pos hpos] at hloc
      exact (not_lt_of_ge hstrip.2) (hsmall.trans hloc)
  exact measure_mono_null hsubset (measure_union_null
    (measure_union_null (Measure.addHaar_sphere _ _ _) hline)
    (measure_iUnion_null (fun _ => Measure.addHaar_sphere _ _ _)))

private def eta : ContDiffBump (0 : R2) := ⟨1,2,by norm_num,by norm_num⟩

private theorem eta_smooth : ContDiff ℝ 1 (eta : R2 → ℝ) := eta.contDiff

private theorem eta_on_unit {z : R2} (hz : z ∈ closedBall (0 : R2) 1) : eta z = 1 :=
  eta.one_of_mem_closedBall hz

private theorem eta_off_disk {z : R2} (hz : z ∉ closedBall (0 : R2) 2) : eta z = 0 := by
  apply Function.notMem_support.1
  intro hh
  apply hz
  change z ∈ closedBall 0 eta.rOut
  rw [← eta.tsupport_eq]
  exact subset_closure hh

private theorem eta_deriv_zero {z : R2} (hz : z ∈ ball (0 : R2) 1) :
    fderiv ℝ (eta : R2 → ℝ) z = 0 := by
  have he : (eta : R2 → ℝ) =ᶠ[𝓝 z] (fun _ => 1) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact eta_on_unit (ball_subset_closedBall hy)
  exact he.fderiv_eq.trans (fderiv_const_apply 1)

private theorem norm_sub_sq_le {V : Type*} [NormedAddCommGroup V] (a b : V) :
    ‖a - b‖^2 ≤ 2*‖a‖^2 + 2*‖b‖^2 := by
  have h := (sq_le_sq₀ (norm_nonneg (a-b)) (add_nonneg (norm_nonneg a) (norm_nonneg b))).2
    (norm_sub_le a b)
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

private theorem value_deriv_zero {ψ : ℕ → R2 → ℝ}
    (hs : ∀ i, tsupport (ψ i) ⊆ closedBall (center i) (outer i))
    {i : ℕ} {z : R2} (hz : z ∉ closedBall (center i) (outer i)) :
    ψ i z = 0 ∧ fderiv ℝ (ψ i) z = 0 :=
  ⟨Function.notMem_support.1 (fun h => hz (hs i (subset_closure h))),
    Function.notMem_support.1 (fun h => hz (hs i (support_fderiv_subset ℝ h)))⟩

private theorem value_deriv_unique {ψ : ℕ → R2 → ℝ}
    (hs : ∀ i, tsupport (ψ i) ⊆ closedBall (center i) (outer i)) (z : R2) :
    ∃ i : ℕ, ∀ j ≠ i, ψ j z = 0 ∧ fderiv ℝ (ψ j) z = 0 := by
  classical
  by_cases h : ∃ i, z ∈ closedBall (center i) (outer i)
  · obtain ⟨i,hi⟩ := h
    exact ⟨i, fun j hj => value_deriv_zero hs (fun hz => balls_disjoint hj hz hi)⟩
  · exact ⟨0, fun j _ => value_deriv_zero hs (fun hz => h ⟨j,hz⟩)⟩

private def limitValue (ψ : ℕ → R2 → ℝ) (z : R2) : ℝ := eta z - ∑' i, ψ i z

private def limitGrad (ψ : ℕ → R2 → ℝ) (z : R2) : Dual :=
  fderiv ℝ (eta : R2 → ℝ) z - ∑' i, fderiv ℝ (ψ i) z

private def stage (ψ : ℕ → R2 → ℝ) (n : ℕ) (z : R2) : ℝ :=
  eta z - ∑ i ∈ Finset.range n, ψ i z

private theorem stage_smooth {ψ : ℕ → R2 → ℝ} (h : ∀ i, ContDiff ℝ 1 (ψ i)) (n : ℕ) :
    ContDiff ℝ 1 (stage ψ n) := eta_smooth.sub (ContDiff.sum (fun i _ => h i))

private theorem stage_deriv {ψ : ℕ → R2 → ℝ} (h : ∀ i, ContDiff ℝ 1 (ψ i)) (n : ℕ) (z : R2) :
    fderiv ℝ (stage ψ n) z = fderiv ℝ (eta : R2 → ℝ) z - ∑ i ∈ Finset.range n, fderiv ℝ (ψ i) z := by
  have hs : ContDiff ℝ 1 (fun z : R2 => ∑ i ∈ Finset.range n, ψ i z) :=
    ContDiff.sum (fun i _ => h i)
  unfold stage
  rw [fderiv_fun_sub (eta_smooth.differentiable (by norm_num) _) (hs.differentiable (by norm_num) _),
    fderiv_fun_sum]
  exact fun i _ => (h i).differentiable (by norm_num) _

private theorem stage_compact {ψ : ℕ → R2 → ℝ}
    (h : ∀ i, tsupport (ψ i) ⊆ closedBall (center i) (outer i)) (n : ℕ) :
    HasCompactSupport (stage ψ n) := by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) 2) isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  apply Function.mem_support.1 hz
  have hψ (i : ℕ) : ψ i z = 0 := (value_deriv_zero h (fun hi =>
    hn ((closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)) (outer_inside i hi)))).1
  simp [stage, eta_off_disk hn, hψ]

private theorem limit_support {r : ℕ → ℝ} {ψ : ℕ → R2 → ℝ}
    (hs : ∀ i, tsupport (ψ i) ⊆ closedBall (center i) (outer i))
    (hr : ∀ i, r i ≤ outer i)
    (h1 : ∀ i z, z ∈ closedBall (center i) (r i) → ψ i z = 1) :
    ∀ z, z ∉ compactSet r → limitValue ψ z = 0 := by
  intro z hz
  by_cases hh : z ∈ closedBall (0 : R2) 2
  · have hh' : z ∈ ⋃ i, ball (center i) (r i) := by by_contra hn; exact hz ⟨hh,hn⟩
    obtain ⟨i,hi⟩ := mem_iUnion.1 hh'
    have hball : z ∈ closedBall (center i) (outer i) :=
      closedBall_subset_closedBall (hr i) (ball_subset_closedBall hi)
    have hzero (j : ℕ) (hj : j ≠ i) : ψ j z = 0 :=
      (value_deriv_zero hs (fun he => balls_disjoint hj he hball)).1
    unfold limitValue
    rw [tsum_eq_single i hzero, h1 i z (ball_subset_closedBall hi), eta_on_unit (outer_inside i hball), sub_self]
  · have hzero (i : ℕ) : ψ i z = 0 := (value_deriv_zero hs (fun hi =>
      hh ((closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)) (outer_inside i hi)))).1
    simp [limitValue, eta_off_disk hh, hzero]

private theorem on_left {ψ : ℕ → R2 → ℝ}
    (hs : ∀ i, tsupport (ψ i) ⊆ closedBall (center i) (outer i))
    {z : R2} (hx : z 0 ≤ 0) (hz : z ∈ ball (0 : R2) 1) :
    limitValue ψ z = 1 ∧ limitGrad ψ z = 0 := by
  have h (i : ℕ) := value_deriv_zero hs (i := i) (z := z) (fun hh => (not_lt_of_ge hx) (ball_pos hh))
  simp [limitValue, limitGrad, fun i => (h i).1, fun i => (h i).2,
    eta_on_unit (ball_subset_closedBall hz), eta_deriv_zero hz]

private theorem limit_measurable {ψ : ℕ → R2 → ℝ} (h : ∀ i, ContDiff ℝ 1 (ψ i)) :
    AEStronglyMeasurable (limitValue ψ) volume ∧ AEStronglyMeasurable (limitGrad ψ) volume := by
  have hm : Measurable (fun z => ∑' i, ψ i z) := Measurable.tsum (fun i => (h i).continuous.measurable)
  have hg (i : ℕ) : Continuous (fderiv ℝ (ψ i)) := (h i).continuous_fderiv (by norm_num)
  have hη : Continuous (fderiv ℝ (eta : R2 → ℝ)) := eta_smooth.continuous_fderiv (by norm_num)
  have hgm : Measurable (fun z => ∑' i, fderiv ℝ (ψ i) z) := Measurable.tsum (fun i => (hg i).measurable)
  exact ⟨(eta.continuous.measurable.sub hm).aestronglyMeasurable,
    (hη.measurable.sub hgm).aestronglyMeasurable⟩

private theorem total_integrable {ψ : ℕ → R2 → ℝ}
    (hs : ∀ i, tsupport (ψ i) ⊆ closedBall (center i) (outer i)) (h : ∀ i, ContDiff ℝ 1 (ψ i))
    (he : Summable (fun i => ∫ z : R2, energy (ψ i) z)) :
    Integrable (fun z => ∑' i, energy (ψ i) z) := by
  have hEi (i : ℕ) : Integrable (energy (ψ i)) :=
    energy_integrable (h i) (IsCompact.of_isClosed_subset (isCompact_closedBall _ _) isClosed_closure (hs i))
  have hnn (i : ℕ) (z : R2) : 0 ≤ energy (ψ i) z := by unfold energy gradSq; positivity
  have hsummable (z : R2) : Summable (fun i => energy (ψ i) z) := by
    obtain ⟨i, hi⟩ := value_deriv_unique hs z
    apply summable_of_ne_finset_zero (s := {i})
    intro j hj
    have hh := hi j (Finset.notMem_singleton.1 hj)
    simp [energy, gradSq, hh.1, hh.2]
  refine ⟨(AEMeasurable.tsum (fun i => (hEi i).aemeasurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [Real.enorm_eq_ofReal (tsum_nonneg (fun i => hnn i _)), ENNReal.ofReal_tsum_of_nonneg
    (fun i => hnn i _) (hsummable _)]
  rw [lintegral_tsum (fun i => (hEi i).aemeasurable.ennreal_ofReal)]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hEi _) (ae_of_all _ (hnn _))]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hnn i)) he]
  exact ENNReal.ofReal_lt_top

private theorem limit_integrable {ψ : ℕ → R2 → ℝ}
    (hs : ∀ i, tsupport (ψ i) ⊆ closedBall (center i) (outer i)) (h : ∀ i, ContDiff ℝ 1 (ψ i))
    (hint : Integrable (fun z => ∑' i, energy (ψ i) z)) :
    Integrable (fun z => (limitValue ψ z)^2 + ‖limitGrad ψ z‖^2) := by
  have hm := limit_measurable h
  have hdom := ((energy_integrable eta_smooth eta.hasCompactSupport).const_mul (2 : ℝ)).add (hint.const_mul 2)
  apply hdom.mono' ((hm.1.pow 2).add (hm.2.norm.pow 2))
  refine ae_of_all _ (fun z => ?_)
  obtain ⟨i,hi⟩ := value_deriv_unique hs z
  have hsum : (∑' j, energy (ψ j) z) = energy (ψ i) z := by
    apply tsum_eq_single i
    intro j hj
    simp [energy, gradSq, (hi j hj).1, (hi j hj).2]
  have h₁ : ∑' j, ψ j z = ψ i z := tsum_eq_single i (fun j hj => (hi j hj).1)
  have h₂ : ∑' j, fderiv ℝ (ψ j) z = fderiv ℝ (ψ i) z := tsum_eq_single i (fun j hj => (hi j hj).2)
  change |(limitValue ψ z)^2 + ‖limitGrad ψ z‖^2| ≤ 2 * energy eta z + 2 * ∑' j, energy (ψ j) z
  rw [abs_of_nonneg (by positivity), hsum, limitValue, limitGrad, h₁, h₂]
  unfold energy gradSq
  nlinarith [norm_sub_sq_le (fderiv ℝ (eta : R2 → ℝ) z) (fderiv ℝ (ψ i) z), sq_nonneg (eta z + ψ i z)]

private theorem stages_converge {ψ : ℕ → R2 → ℝ}
    (hs : ∀ i, tsupport (ψ i) ⊆ closedBall (center i) (outer i)) (h : ∀ i, ContDiff ℝ 1 (ψ i))
    (hint : Integrable (fun z => ∑' i, energy (ψ i) z)) :
    Tendsto (fun n => h1SqDiff (stage ψ n) (fderiv ℝ (stage ψ n)) (limitValue ψ) (limitGrad ψ))
      atTop (𝓝 0) := by
  let F := fun (n : ℕ) (z : R2) => (stage ψ n z - limitValue ψ z)^2 +
    ‖fderiv ℝ (stage ψ n) z - limitGrad ψ z‖^2
  have hm := limit_measurable h
  have hF (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (((stage_smooth h n).continuous.aestronglyMeasurable.sub hm.1).pow 2).add
      ((((stage_smooth h n).continuous_fderiv (by norm_num)).aestronglyMeasurable.sub hm.2).norm.pow 2)
  have hpoint (z : R2) : ∃ i : ℕ, ∀ n : ℕ,
      F n z = if i < n then 0 else ∑' j, energy (ψ j) z := by
    obtain ⟨i,hi⟩ := value_deriv_unique hs z
    have hsv : (∑' j, ψ j z) = ψ i z := tsum_eq_single i (fun j hj => (hi j hj).1)
    have hsd : (∑' j, fderiv ℝ (ψ j) z) = fderiv ℝ (ψ i) z := tsum_eq_single i (fun j hj => (hi j hj).2)
    have he : (∑' j, energy (ψ j) z) = energy (ψ i) z := by
      apply tsum_eq_single i
      intro j hj
      simp [energy, gradSq, (hi j hj).1, (hi j hj).2]
    refine ⟨i,fun n => ?_⟩
    dsimp only [F]
    rw [stage_deriv h, limitValue, limitGrad, hsv, hsd, he]
    unfold stage
    by_cases hn : i < n
    · have hmem : i ∈ Finset.range n := Finset.mem_range.2 hn
      rw [Finset.sum_eq_single i (fun j _ hj => (hi j hj).1) (fun hn => False.elim (hn hmem)),
        Finset.sum_eq_single i (fun j _ hj => (hi j hj).2) (fun hn => False.elim (hn hmem))]
      simp [hn]
    · have hz (j : ℕ) (hj : j ∈ Finset.range n) : j ≠ i := fun he => hn (he ▸ Finset.mem_range.1 hj)
      rw [Finset.sum_eq_zero (fun j hj => (hi j (hz j hj)).1),
        Finset.sum_eq_zero (fun j hj => (hi j (hz j hj)).2)]
      simp [hn, energy, gradSq]
  have hb (n : ℕ) : ∀ᵐ z ∂volume, ‖F n z‖ ≤ ∑' i, energy (ψ i) z := by
    refine ae_of_all _ (fun z => ?_)
    obtain ⟨i,hi⟩ := hpoint z
    have hh : 0 ≤ ∑' i, energy (ψ i) z := tsum_nonneg (fun i => by unfold energy gradSq; positivity)
    rw [hi]
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg hh, hh]
  have hconv : ∀ᵐ z ∂volume, Tendsto (fun n => F n z) atTop (𝓝 ((fun _ : R2 => (0 : ℝ)) z)) := by
    refine ae_of_all _ (fun z => ?_)
    obtain ⟨i,hi⟩ := hpoint z
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [hi n, hn]
  have ht := tendsto_integral_of_dominated_convergence _ hF hint hb hconv
  simpa only [integral_zero, h1SqDiff, F] using ht

private theorem horizontal_deriv (y x : ℝ) : HasDerivAt (fun t => point t y) (point 1 0) x := by
  have hh (t : ℝ) : t • point 1 0 + point 0 y = point t y := by
    ext i
    fin_cases i <;> simp [point, PiLp.add_apply, PiLp.smul_apply]
  simpa only [one_smul, id_eq, hh] using
    (((hasDerivAt_id x).smul_const (point 1 0)).add_const (point 0 y))

private theorem horizontal_cont (y : ℝ) : Continuous (fun t => point t y) :=
  continuous_iff_continuousAt.2 (fun t => (horizontal_deriv y t).continuousAt)

private theorem horizontal_norm : ‖point 1 0‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  norm_num [point_norm_sq]

private theorem left_rectangle {y t : ℝ} (hy : y ∈ Icc (-1/2 : ℝ) (1/2))
    (ht : t ∈ Icc (-1/2 : ℝ) 0) : point t y ∈ ball (0 : R2) 1 := by
  rw [mem_ball, dist_zero_right]
  apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1
  rw [point_norm_sq]
  have h₁ := mul_nonneg (show 0 ≤ t+1/2 by linarith [ht.1]) (show 0 ≤ 1/2-t by linarith [ht.2])
  have h₂ := mul_nonneg (show 0 ≤ y+1/2 by linarith [hy.1]) (show 0 ≤ 1/2-y by linarith [hy.2])
  nlinarith

private theorem trace_slice (φ : R2 → ℝ) (hφ : ContDiff ℝ 1 φ) (y : ℝ) (hy : φ (point 0 y) = 0) :
    (1/3 : ℝ) ≤ ∫ t in (-1/2 : ℝ)..0, (1 - φ (point t y))^2 + gradSq φ (point t y) := by
  let v := fun t => 1 - φ (point t y)
  let d := fun t => -fderiv ℝ φ (point t y) (point 1 0)
  let W := fun t => v t^2 + gradSq φ (point t y)
  have hv : Continuous v := continuous_const.sub (hφ.continuous.comp (horizontal_cont y))
  have hφ' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hd : Continuous d := ((hφ'.comp (horizontal_cont y)).clm_apply continuous_const).neg
  have hW : Continuous W := (hv.pow 2).add ((hφ'.comp (horizontal_cont y)).norm.pow 2)
  have hN (t : ℝ) : 0 ≤ W t := by unfold W gradSq; positivity
  have hvd (t : ℝ) : HasDerivAt v (d t) t := by
    have hh := ((hφ.differentiable (by norm_num) (point t y)).hasFDerivAt).comp_hasDerivAt t
      (horizontal_deriv y t)
    convert! hh.const_sub 1 using 1
  have hv0 : v 0 = 1 := by simp [v,hy]
  have H (t : ℝ) (ht : t ∈ Icc (-1/2 : ℝ) 0) :
      1 ≤ v t^2 + ∫ s in (-1/2 : ℝ)..0, W s := by
    have hFTC : ∫ s in t..0, 2 * v s * d s = 1 - v t^2 := by
      have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := t) (b := 0) (f := fun s => v s^2) (f' := fun s => 2 * v s * d s)
        (fun s _ => by convert! (hvd s).pow 2 using 1; ring)
        (((continuous_const.mul hv).mul hd).intervalIntegrable t 0)
      simpa only [hv0, one_pow] using hh
    have hmono : (∫ s in t..0, 2 * v s * d s) ≤ ∫ s in t..0, W s := by
      refine intervalIntegral.integral_mono_on ht.2 (((continuous_const.mul hv).mul hd).intervalIntegrable t 0)
        (hW.intervalIntegrable t 0) (fun s _ => ?_)
      have hop := (fderiv ℝ φ (point s y)).le_opNorm (point 1 0)
      rw [horizontal_norm, mul_one, Real.norm_eq_abs] at hop
      have habs : |d s| ≤ ‖fderiv ℝ φ (point s y)‖ := by simpa [d] using hop
      have hsq := (sq_le_sq₀ (abs_nonneg (d s)) (norm_nonneg (fderiv ℝ φ (point s y)))).2 habs
      rw [sq_abs] at hsq
      unfold W gradSq
      nlinarith [sq_nonneg (v s - d s)]
    have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hW.intervalIntegrable (-1/2) t) (hW.intervalIntegrable t 0)
    have hzero := intervalIntegral.integral_nonneg_of_forall (μ := volume) ht.1 hN
    linarith
  have hInt : (∫ _ in (-1/2 : ℝ)..0, (1 : ℝ)) ≤
      ∫ t in (-1/2 : ℝ)..0, v t^2 + ∫ s in (-1/2 : ℝ)..0, W s := by
    apply intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _)
      (((hv.pow 2).add continuous_const).intervalIntegrable _ _) H
  have hInt' : (∫ t in (-1/2 : ℝ)..0, v t^2) ≤ ∫ t in (-1/2 : ℝ)..0, W t := by
    apply intervalIntegral.integral_mono_on (by norm_num) ((hv.pow 2).intervalIntegrable _ _)
      (hW.intervalIntegrable _ _)
    intro t _
    exact le_add_of_nonneg_right (by unfold gradSq; positivity)
  have hvI : IntervalIntegrable (fun t => v t^2) volume (-1/2) 0 :=
    (hv.pow 2).intervalIntegrable _ _
  have hcI : IntervalIntegrable (fun _ : ℝ => ∫ s in (-1/2 : ℝ)..0, W s) volume (-1/2) 0 :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hvI hcI, intervalIntegral.integral_const,
    intervalIntegral.integral_const] at hInt
  simp only [smul_eq_mul] at hInt
  change (1/3 : ℝ) ≤ ∫ t in (-1/2 : ℝ)..0, W t
  linarith

private def swapCoords : (ℝ × ℝ) ≃ᵐ R2 :=
  (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)).trans
    ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem swapCoords_apply (p : ℝ × ℝ) : swapCoords p = point p.2 p.1 := rfl

private theorem volume_swapCoords : MeasurePreserving swapCoords (volume : Measure (ℝ × ℝ)) volume := by
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).trans
    ((volume_preserving_piFinTwo (fun _ => ℝ)).symm.trans (PiLp.volume_preserving_toLp (Fin 2)))

private theorem trace_gap {ψ : ℕ → R2 → ℝ}
    (hs : ∀ i, tsupport (ψ i) ⊆ closedBall (center i) (outer i))
    (hψ : ∀ i, ContDiff ℝ 1 (ψ i))
    (hu : Integrable (fun z => (limitValue ψ z)^2 + ‖limitGrad ψ z‖^2))
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (φ : R2 → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ interior (compactSet r)) :
    (1/3 : ℝ) ≤ h1SqDiff (limitValue ψ) (limitGrad ψ) φ (fderiv ℝ φ) := by
  let u := limitValue ψ
  let g := limitGrad ψ
  let F := fun z : R2 => (u z - φ z)^2 + ‖g z - fderiv ℝ φ z‖^2
  have hF0 (z : R2) : 0 ≤ F z := by dsimp [F]; positivity
  have hφ' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hmeas := limit_measurable hψ
  have hdom := (hu.const_mul (2 : ℝ)).add ((energy_integrable hφ hc).const_mul 2)
  have hF : Integrable F := by
    apply hdom.mono' (((hmeas.1.sub hφ.continuous.aestronglyMeasurable).pow 2).add
      ((hmeas.2.sub hφ'.aestronglyMeasurable).norm.pow 2))
    apply ae_of_all
    intro z
    change ‖F z‖ ≤ 2*((u z)^2 + ‖g z‖^2) + 2*energy φ z
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 z)]
    unfold F energy gradSq
    nlinarith [sq_nonneg (u z + φ z), norm_sub_sq_le (g z) (fderiv ℝ φ z)]
  let A := Ioo (-1/2 : ℝ) (1/2)
  let B := Ioc (-1/2 : ℝ) 0
  let G : ℝ × ℝ → ℝ := F ∘ swapCoords
  have hG : Integrable G ((volume : Measure ℝ).prod volume) := by
    have hh := (volume_swapCoords.integrable_comp_emb swapCoords.measurableEmbedding).2 hF
    exact hh
  have hAB : IntegrableOn G (A ×ˢ B) ((volume : Measure ℝ).prod volume) := hG.integrableOn
  have hslice (y : ℝ) (hy : y ∈ A) : (1/3 : ℝ) ≤ ∫ t in B, G (y,t) := by
    have hy0 : φ (point 0 y) = 0 :=
      Function.notMem_support.1 (fun hh => slit_excluded hr hy (hsub (subset_closure hh)))
    have hEq : ∫ t in B, G (y,t) = ∫ t in (-1/2 : ℝ)..0, (1 - φ (point t y))^2 + gradSq φ (point t y) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1/2 : ℝ) ≤ 0)]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have ht' : t ∈ Icc (-1/2 : ℝ) 0 := Ioc_subset_Icc_self ht
      have hpt := on_left hs (z := point t y) (by simpa using ht'.2)
        (left_rectangle (Ioo_subset_Icc_self hy) ht')
      change (u (point t y) - φ (point t y))^2 + ‖g (point t y) - fderiv ℝ φ (point t y)‖^2 = _
      rw [show u (point t y) = 1 from hpt.1, show g (point t y) = 0 from hpt.2, zero_sub, norm_neg]
      rfl
    rw [hEq]
    exact trace_slice φ hφ y hy0
  have hInt : IntegrableOn (fun y => ∫ t in B, G (y,t)) A := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hAB
    exact hAB.integral_prod_left
  calc
    (1/3 : ℝ) = ∫ _ in A, (1/3 : ℝ) := by
      norm_num [A, setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal]
    _ ≤ ∫ y in A, ∫ t in B, G (y,t) :=
      setIntegral_mono_on (integrableOn_const (by simp [A] : volume A ≠ ⊤)) hInt measurableSet_Ioo hslice
    _ = ∫ z in A ×ˢ B, G z ∂((volume : Measure ℝ).prod volume) := (setIntegral_prod G hAB).symm
    _ ≤ ∫ z, G z ∂((volume : Measure ℝ).prod volume) :=
      setIntegral_le_integral hG (ae_of_all _ (fun p => hF0 (point p.2 p.1)))
    _ = h1SqDiff u g φ (fderiv ℝ φ) := by
      rw [← Measure.volume_eq_prod]
      exact volume_swapCoords.integral_comp' F

private theorem stability : type_of% @OMA.S_mo_353006.main := by
  classical
  have hcut (i : ℕ) := small_cutoff (center i) (outer_pos i) (show (0 : ℝ) < (1/2 : ℝ)^i by positivity)
  choose r ψ hr hro hψ hs h1 _ hE using hcut
  have hsum : Summable (fun i => ∫ z : R2, energy (ψ i) z) :=
    summable_geometric_two.of_nonneg_of_le
      (fun i => integral_nonneg (fun z => by unfold energy gradSq; positivity)) (fun i => (hE i).le)
  have htotal := total_integrable hs hψ hsum
  have hint := limit_integrable hs hψ htotal
  exact ⟨compactSet r, limitValue ψ, limitGrad ψ, 1/3, compactSet_compact r,
    frontier_null (fun i => (hro i).le), by norm_num, hint,
    limit_support hs (fun i => (hro i).le) h1,
    ⟨stage ψ, fun n => ⟨stage_smooth hψ n, stage_compact hs n⟩,
      stages_converge hs hψ htotal⟩,
    trace_gap hs hψ hint hr⟩

end
end Stability353006

theorem OMA.solution : type_of% @OMA.S_mo_353006.main := Stability353006.stability
