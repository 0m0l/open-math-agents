import OMAStatements.S_mo_182325
import Mathlib

namespace OMA.P_mo_182325

open Filter Topology MeasureTheory Polynomial Set
open scoped BoundedContinuousFunction NNReal

/-! Construction: `F` is the fixed point of `F x = ∫ (F (4 t + 2) - F (4 t - 2))` (Banach fixed point on
bounded continuous functions that are 0 left of -2/3 and 1 right of 2/3); `f = F'` is a smooth bump with
`f' x = 4 (f (4 x + 2) - f (4 x - 2))`, so the n-th derivative lives on 2^n intervals of total length
(4/3) 2^(-n), and off the resulting null Cantor set all high derivatives vanish. -/

section bump

lemma int_zero {D : ℝ → ℝ} (p q : ℝ) (h : ∀ u ∈ uIcc p q, D u = 0) : ∫ u in p..q, D u = 0 := by
  have h' : EqOn D (fun _ => (0 : ℝ)) (uIcc p q) := h
  rw [intervalIntegral.integral_congr h']
  simp

lemma int_bound {D : ℝ → ℝ} (hD : Continuous D) {δ : ℝ} (hδ : ∀ u, |D u| ≤ δ)
    (h0 : ∀ u, u ≤ -(2 / 3) → D u = 0) (h1 : ∀ u, 2 / 3 ≤ u → D u = 0) (a y : ℝ)
    (ha : a ≤ -(2 / 3)) : |∫ u in a..y, D u| ≤ 4 / 3 * δ := by
  have hi : ∀ p q, IntervalIntegrable D volume p q := fun p q => hD.intervalIntegrable p q
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0)
  have z1 : ∫ u in a..(-(2 / 3)), D u = 0 := by
    apply int_zero
    intro u hu
    rw [uIcc_of_le ha] at hu
    exact h0 u hu.2
  have bI : ∀ y : ℝ, -(2 / 3) ≤ y → y ≤ 2 / 3 → |∫ u in (-(2 / 3))..y, D u| ≤ 4 / 3 * δ := by
    intro y hy1 hy2
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(2 / 3)) (b := y) (f := D)
      (C := δ) (fun u _ => by simpa using hδ u)
    have hab : |y - -(2 / 3)| = y + 2 / 3 := by
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [Real.norm_eq_abs, hab] at this
    nlinarith
  have key : |∫ u in (-(2 / 3))..y, D u| ≤ 4 / 3 * δ := by
    rcases le_total y (2 / 3) with h | h
    · rcases le_total (-(2 / 3)) y with h' | h'
      · exact bI y h' h
      · rw [int_zero]
        · simpa using by positivity
        · intro u hu
          rw [uIcc_of_ge h'] at hu
          exact h0 u hu.2
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (2 / 3)) (hi _ _),
        int_zero (2 / 3) y, add_zero]
      · exact bI _ (by norm_num) le_rfl
      · intro u hu
        rw [uIcc_of_le h] at hu
        exact h1 u hu.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (-(2 / 3))) (hi _ _), z1, zero_add]
  exact key

/-- the integrand -/
def phi (F : ℝ → ℝ) (t : ℝ) : ℝ := F (4 * t + 2) - F (4 * t - 2)

lemma phi_cont {F : ℝ → ℝ} (hF : Continuous F) : Continuous (phi F) := by
  unfold phi
  fun_prop

lemma phi_split {F : ℝ → ℝ} (hF : Continuous F) (c : ℝ) :
    ∫ t in (-(2 / 3))..c, phi F t =
      (4 : ℝ)⁻¹ * (∫ u in (4 * (-(2 / 3)) + 2)..(4 * c + 2), F u)
        - (4 : ℝ)⁻¹ * ∫ u in (4 * (-(2 / 3)) - 2)..(4 * c - 2), F u := by
  unfold phi
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_comp_mul_add (f := F) (by norm_num),
    intervalIntegral.integral_comp_mul_sub (f := F) (by norm_num)]
  · simp only [smul_eq_mul]
  · exact (by fun_prop : Continuous fun t : ℝ => F (4 * t + 2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t : ℝ => F (4 * t - 2)).intervalIntegrable _ _

lemma S_sub {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) {δ : ℝ}
    (hδ : ∀ u, |F u - G u| ≤ δ)
    (h0 : ∀ u, u ≤ -(2 / 3) → F u - G u = 0) (h1 : ∀ u, 2 / 3 ≤ u → F u - G u = 0) (c : ℝ) :
    |(∫ t in (-(2 / 3))..c, phi F t) - ∫ t in (-(2 / 3))..c, phi G t| ≤ 2 / 3 * δ := by
  have hD : Continuous (fun u => F u - G u) := hF.sub hG
  have e : (∫ t in (-(2 / 3))..c, phi F t) - ∫ t in (-(2 / 3))..c, phi G t
      = ∫ t in (-(2 / 3))..c, phi (fun u => F u - G u) t := by
    rw [← intervalIntegral.integral_sub ((phi_cont hF).intervalIntegrable _ _)
      ((phi_cont hG).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [phi]
    ring
  rw [e, phi_split hD]
  have b1 := int_bound hD hδ h0 h1 (4 * (-(2 / 3)) + 2) (4 * c + 2) (by norm_num)
  have b2 := int_bound hD hδ h0 h1 (4 * (-(2 / 3)) - 2) (4 * c - 2) (by norm_num)
  rw [abs_le] at *
  constructor <;> linarith

lemma S_one {F : ℝ → ℝ} (hF : Continuous F)
    (h0 : ∀ u, u ≤ -(2 / 3) → F u = 0) (h1 : ∀ u, 2 / 3 ≤ u → F u = 1) :
    ∫ t in (-(2 / 3))..(2 / 3), phi F t = 1 := by
  have hi : ∀ p q, IntervalIntegrable F volume p q := fun p q => hF.intervalIntegrable p q
  rw [phi_split hF]
  have e1 : (4 * (-(2 / 3)) + 2 : ℝ) = -(2 / 3) := by norm_num
  have e2 : (4 * (2 / 3) + 2 : ℝ) = 14 / 3 := by norm_num
  have e3 : (4 * (-(2 / 3)) - 2 : ℝ) = -(14 / 3) := by norm_num
  have e4 : (4 * (2 / 3) - 2 : ℝ) = 2 / 3 := by norm_num
  rw [e1, e2, e3, e4]
  have a1 : ∫ u in (2 / 3 : ℝ)..(14 / 3), F u = 4 := by
    have h' : EqOn F (fun _ => (1 : ℝ)) (uIcc (2 / 3) (14 / 3)) := by
      intro u hu
      rw [uIcc_of_le (by norm_num)] at hu
      exact h1 u hu.1
    rw [intervalIntegral.integral_congr h']
    simp
    norm_num
  have a2 : ∫ u in (-(14 / 3) : ℝ)..(-(2 / 3)), F u = 0 := by
    apply int_zero
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    exact h0 u hu.2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-(2 / 3)) (2 / 3)) (hi _ (14 / 3)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(14 / 3)) (-(2 / 3))) (hi _ (2 / 3)),
    a1, a2]
  ring

/-- clamp to the interval -/
noncomputable def clamp (x : ℝ) : ℝ := max (-(2 / 3)) (min x (2 / 3))

lemma clamp_cont : Continuous clamp := by
  unfold clamp
  fun_prop

lemma clamp_mem (x : ℝ) : -(2 / 3) ≤ clamp x ∧ clamp x ≤ 2 / 3 := by
  unfold clamp
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

lemma prim_cont {F : ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun x => ∫ t in (-(2 / 3))..x, phi F t) :=
  continuous_iff_continuousAt.2 fun x =>
    ((phi_cont hF).integral_hasStrictDerivAt (-(2 / 3)) x).hasDerivAt.continuousAt

/-- the operator -/
noncomputable def S (F : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ∫ t in (-(2 / 3))..(clamp x), phi F t)
    ((prim_cont F.continuous).comp clamp_cont) ((‖F‖ + ‖F‖) * (4 / 3)) (by
      intro x
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(2 / 3)) (b := clamp x)
        (f := phi F) (C := ‖F‖ + ‖F‖) (fun u _ => by
          unfold phi
          exact (norm_sub_le _ _).trans (add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _)))
      have hc := clamp_mem x
      rw [abs_of_nonneg (by linarith)] at this
      have hn : 0 ≤ ‖F‖ := norm_nonneg _
      nlinarith)

lemma S_apply (F : ℝ →ᵇ ℝ) (x : ℝ) : S F x = ∫ t in (-(2 / 3))..(clamp x), phi F t := rfl

/-- the constraint set -/
def A : Set (ℝ →ᵇ ℝ) := {F | (∀ u, u ≤ -(2 / 3) → F u = 0) ∧ (∀ u, 2 / 3 ≤ u → F u = 1)}

lemma A_closed : IsClosed A := by
  have : A = (⋂ u ∈ Iic (-(2 / 3) : ℝ), {F : ℝ →ᵇ ℝ | F u = 0}) ∩
      (⋂ u ∈ Ici (2 / 3 : ℝ), {F : ℝ →ᵇ ℝ | F u = 1}) := by
    ext F
    simp [A]
  rw [this]
  apply IsClosed.inter
  · exact isClosed_biInter fun u _ =>
      isClosed_eq ((continuous_apply u).comp BoundedContinuousFunction.continuous_coe) continuous_const
  · exact isClosed_biInter fun u _ =>
      isClosed_eq ((continuous_apply u).comp BoundedContinuousFunction.continuous_coe) continuous_const

lemma S_maps : MapsTo S A A := by
  intro F hF
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · rw [S_apply]
    have : clamp u = -(2 / 3) := by
      unfold clamp
      rw [min_eq_left (by linarith), max_eq_left hu]
    rw [this]
    simp
  · rw [S_apply]
    have : clamp u = 2 / 3 := by
      unfold clamp
      rw [min_eq_right hu, max_eq_right (by norm_num)]
    rw [this]
    exact S_one F.continuous hF.1 hF.2

lemma S_contr : ContractingWith (2 / 3 : ℝ≥0) (S_maps.restrict S A A) := by
  refine ⟨by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num, LipschitzWith.of_dist_le_mul fun F G => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  simp only [MapsTo.val_restrict_apply]
  have hF := F.2
  have hG := G.2
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro x
  rw [S_apply, S_apply, Real.dist_eq]
  have := S_sub (F := F.1) (G := G.1) F.1.continuous G.1.continuous (δ := dist F.1 G.1)
    (fun u => by
      rw [← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist u)
    (fun u hu => by rw [hF.1 u hu, hG.1 u hu, sub_zero])
    (fun u hu => by rw [hF.2 u hu, hG.2 u hu, sub_self]) (clamp x)
  push_cast
  exact this

/-- a member of the constraint set -/
noncomputable def ramp : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (clamp x + 2 / 3) * (3 / 4))
    (by have := clamp_cont; fun_prop) 1 (by
      intro x
      have hc := clamp_mem x
      rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
      nlinarith)

lemma ramp_mem : ramp ∈ A := by
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · show (clamp u + 2 / 3) * (3 / 4) = 0
    have : clamp u = -(2 / 3) := by
      unfold clamp
      rw [min_eq_left (by linarith), max_eq_left hu]
    rw [this]
    norm_num
  · show (clamp u + 2 / 3) * (3 / 4) = 1
    have : clamp u = 2 / 3 := by
      unfold clamp
      rw [min_eq_right hu, max_eq_right (by norm_num)]
    rw [this]
    norm_num

lemma exists_F : ∃ F : ℝ → ℝ, Continuous F ∧ (∀ u, u ≤ -(2 / 3) → F u = 0) ∧
    (∀ u, 2 / 3 ≤ u → F u = 1) ∧ ∀ x, HasDerivAt F (phi F x) x := by
  obtain ⟨F, hFA, hfix, -⟩ := S_contr.exists_fixedPoint' A_closed.isComplete S_maps ramp_mem
    (edist_ne_top _ _)
  refine ⟨F, F.continuous, hFA.1, hFA.2, ?_⟩
  have hfix' : ∀ x, F x = ∫ t in (-(2 / 3))..(clamp x), phi F t := fun x => by
    conv_lhs => rw [← hfix.eq]
    rfl
  have hphi0 : ∀ t, t ≤ -(2 / 3) → phi F t = 0 := by
    intro t ht
    unfold phi
    rw [hFA.1 _ (by linarith), hFA.1 _ (by linarith), sub_zero]
  have hphi1 : ∀ t, 2 / 3 ≤ t → phi F t = 0 := by
    intro t ht
    unfold phi
    rw [hFA.2 _ (by linarith), hFA.2 _ (by linarith), sub_self]
  have hi : ∀ p q, IntervalIntegrable (phi F) volume p q :=
    fun p q => (phi_cont F.continuous).intervalIntegrable p q
  have hF : (F : ℝ → ℝ) = fun x => ∫ t in (-(2 / 3))..x, phi F t := by
    funext x
    rcases le_total x (-(2 / 3)) with h | h
    · rw [hFA.1 x h, int_zero]
      intro u hu
      rw [uIcc_of_ge h] at hu
      exact hphi0 u hu.2
    · rcases le_total x (2 / 3) with h' | h'
      · rw [hfix' x]
        have : clamp x = x := by
          unfold clamp
          rw [min_eq_left h', max_eq_right h]
        rw [this]
      · rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (2 / 3)) (hi _ _),
          int_zero (2 / 3) x, add_zero, hFA.2 x h']
        · have h2 := hfix' (2 / 3)
          have : clamp (2 / 3) = 2 / 3 := by
            unfold clamp
            rw [min_self, max_eq_right (by norm_num)]
          rw [this, hFA.2 _ le_rfl] at h2
          exact h2
        · intro u hu
          rw [uIcc_of_le h'] at hu
          exact hphi1 u hu.1
  intro x
  have := ((phi_cont F.continuous).integral_hasStrictDerivAt (-(2 / 3)) x).hasDerivAt
  rw [← hF] at this
  exact this

lemma exists_bump : ∃ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
    (∀ x, 2 / 3 < |x| → f x = 0) ∧ f 0 = 1 ∧
    ∀ x, deriv f x = 4 * (f (4 * x + 2) - f (4 * x - 2)) := by
  obtain ⟨F, hFc, hF0, hF1, hFd⟩ := exists_F
  have hderiv : deriv F = phi F := funext fun x => (hFd x).deriv
  have hdiff : Differentiable ℝ F := fun x => (hFd x).differentiableAt
  have hn : ∀ n : ℕ, ContDiff ℝ n F := by
    intro n
    induction n with
    | zero => exact contDiff_zero.2 hFc
    | succ n ih =>
      have : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [this, contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => by simp at h, ?_⟩
      rw [hderiv]
      unfold phi
      exact (ih.comp (by fun_prop)).sub (ih.comp (by fun_prop))
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := contDiff_infty.2 hn
  refine ⟨phi F, ?_, ?_, ?_, ?_⟩
  · unfold phi
    exact (hF.comp (by fun_prop)).sub (hF.comp (by fun_prop))
  · intro x hx
    unfold phi
    rcases lt_or_ge x 0 with h | h
    · rw [abs_of_neg h] at hx
      rw [hF0 _ (by linarith), hF0 _ (by linarith), sub_zero]
    · rw [abs_of_nonneg h] at hx
      rw [hF1 _ (by linarith), hF1 _ (by linarith), sub_self]
  · unfold phi
    rw [hF1 _ (by norm_num), hF0 _ (by norm_num), sub_zero]
  · intro x
    have h1 : HasDerivAt (fun x : ℝ => F (4 * x + 2)) (phi F (4 * x + 2) * 4) x := by
      have := (hFd (4 * x + 2)).comp x (((hasDerivAt_id x).const_mul 4).add_const 2)
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt (fun x : ℝ => F (4 * x - 2)) (phi F (4 * x - 2) * 4) x := by
      have := (hFd (4 * x - 2)).comp x (((hasDerivAt_id x).const_mul 4).sub_const 2)
      simpa [Function.comp_def] using this
    have h3 : deriv (phi F) x = phi F (4 * x + 2) * 4 - phi F (4 * x - 2) * 4 := (h1.sub h2).deriv
    rw [h3]
    ring

end bump

/-- the nested closed sets carrying the n-th derivative -/
def K : ℕ → Set ℝ
  | 0 => Icc (-(2 / 3)) (2 / 3)
  | n + 1 => (fun x : ℝ => 4 * x + 2) ⁻¹' K n ∪ (fun x : ℝ => 4 * x - 2) ⁻¹' K n

lemma K_closed : ∀ n, IsClosed (K n)
  | 0 => isClosed_Icc
  | n + 1 => by
    have h := K_closed n
    exact (h.preimage (by fun_prop)).union (h.preimage (by fun_prop))

lemma vol_pre (s : Set ℝ) (c : ℝ) :
    volume ((fun x : ℝ => 4 * x + c) ⁻¹' s) = ENNReal.ofReal (1 / 4) * volume s := by
  have h1 : (fun x : ℝ => 4 * x + c) ⁻¹' s = (fun x : ℝ => 4 * x) ⁻¹' ((fun y : ℝ => y + c) ⁻¹' s) := rfl
  rw [h1, Real.volume_preimage_mul_left (by norm_num), measure_preimage_add_right]
  congr 2
  rw [abs_of_pos (by norm_num)]
  norm_num

lemma K_vol : ∀ n, volume (K n) ≤ ENNReal.ofReal ((4 / 3) * (1 / 2) ^ n)
  | 0 => by
    simp only [K, Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    norm_num
  | n + 1 => by
    have h := K_vol n
    have e : (fun x : ℝ => 4 * x - 2) = (fun x : ℝ => 4 * x + (-2)) := by
      funext x; ring
    calc volume (K (n + 1)) ≤ volume ((fun x : ℝ => 4 * x + 2) ⁻¹' K n)
          + volume ((fun x : ℝ => 4 * x - 2) ⁻¹' K n) := measure_union_le _ _
      _ = ENNReal.ofReal (1 / 4) * volume (K n) + ENNReal.ofReal (1 / 4) * volume (K n) := by
          rw [e, vol_pre, vol_pre]
      _ ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal ((4 / 3) * (1 / 2) ^ n)
          + ENNReal.ofReal (1 / 4) * ENNReal.ofReal ((4 / 3) * (1 / 2) ^ n) := by gcongr
      _ = ENNReal.ofReal ((4 / 3) * (1 / 2) ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

/-- the exceptional Cantor set -/
def C : Set ℝ := ⋂ n, K n

lemma C_closed : IsClosed C := isClosed_iInter K_closed

lemma C_null : volume C = 0 := by
  have h : ∀ n, volume C ≤ ENNReal.ofReal ((4 / 3) * (1 / 2) ^ n) := fun n =>
    (measure_mono (iInter_subset _ n)).trans (K_vol n)
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal ((4 / 3) * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (4 / 3 : ℝ)
    simpa using ENNReal.tendsto_ofReal this
  exact le_antisymm (ge_of_tendsto' ht h) bot_le

lemma C_compl_residual : Cᶜ ∈ residual ℝ := by
  apply residual_of_dense_open C_closed.isOpen_compl
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra hne
  have hpos := (isOpen_interior (s := C)).measure_pos volume (nonempty_iff_ne_empty.2 hne)
  have := measure_mono (μ := volume) (interior_subset (s := C))
  rw [C_null] at this
  exact absurd hpos (not_lt.2 this)

variable {f : ℝ → ℝ}

lemma deriv_formula (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hd : ∀ x, deriv f x = 4 * (f (4 * x + 2) - f (4 * x - 2))) :
    ∀ n : ℕ, ∃ c : ℝ, ∀ x, iteratedDeriv (n + 1) f x =
      c * (iteratedDeriv n f (4 * x + 2) - iteratedDeriv n f (4 * x - 2)) := by
  intro n
  induction n with
  | zero => exact ⟨4, fun x => by simpa [iteratedDeriv_succ] using hd x⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * 4, fun x => ?_⟩
    have hg : Differentiable ℝ (iteratedDeriv n f) :=
      hf.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _))
    have e : iteratedDeriv (n + 1) f = fun x =>
        c * (iteratedDeriv n f (4 * x + 2) - iteratedDeriv n f (4 * x - 2)) := funext hc
    have h1 : HasDerivAt (fun x : ℝ => iteratedDeriv n f (4 * x + 2))
        (deriv (iteratedDeriv n f) (4 * x + 2) * 4) x := by
      have := (hg (4 * x + 2)).hasDerivAt.comp x (((hasDerivAt_id x).const_mul 4).add_const 2)
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt (fun x : ℝ => iteratedDeriv n f (4 * x - 2))
        (deriv (iteratedDeriv n f) (4 * x - 2) * 4) x := by
      have := (hg (4 * x - 2)).hasDerivAt.comp x (((hasDerivAt_id x).const_mul 4).sub_const 2)
      simpa [Function.comp_def] using this
    have h3 : deriv (fun x => c * (iteratedDeriv n f (4 * x + 2) - iteratedDeriv n f (4 * x - 2))) x
        = c * (deriv (iteratedDeriv n f) (4 * x + 2) * 4 - deriv (iteratedDeriv n f) (4 * x - 2) * 4) :=
      ((h1.sub h2).const_mul c).deriv
    calc iteratedDeriv (n + 1 + 1) f x = deriv (iteratedDeriv (n + 1) f) x := by
          rw [iteratedDeriv_succ]
      _ = deriv (fun x => c * (iteratedDeriv n f (4 * x + 2) - iteratedDeriv n f (4 * x - 2))) x := by
          rw [e]
      _ = c * (deriv (iteratedDeriv n f) (4 * x + 2) * 4
            - deriv (iteratedDeriv n f) (4 * x - 2) * 4) := h3
      _ = _ := by
          rw [iteratedDeriv_succ]
          ring

lemma zero_far (h0 : ∀ x, 2 / 3 < |x| → f x = 0) :
    ∀ m : ℕ, ∀ x, 2 / 3 < |x| → iteratedDeriv m f x = 0 := by
  intro m
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have ho : IsOpen {y : ℝ | 2 / 3 < |y|} := isOpen_lt continuous_const continuous_abs
    have : iteratedDeriv m f =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (ho.mem_nhds hx) (fun y hy => ih y hy)
    rw [this.deriv_eq]
    simp

lemma zero_off_K (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (h0 : ∀ x, 2 / 3 < |x| → f x = 0)
    (hd : ∀ x, deriv f x = 4 * (f (4 * x + 2) - f (4 * x - 2))) :
    ∀ n : ℕ, ∀ x, x ∉ K n → ∀ m, n ≤ m → iteratedDeriv m f x = 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx m _
    apply zero_far h0 m x
    simp only [K, mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  | succ n ih =>
    intro x hx m hm
    simp only [K, mem_union, mem_preimage, not_or] at hx
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨c, hc⟩ := deriv_formula hf hd k
    rw [hc, ih _ hx.1 k (by omega), ih _ hx.2 k (by omega)]
    simp

lemma tendsto_off_C (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (h0 : ∀ x, 2 / 3 < |x| → f x = 0)
    (hd : ∀ x, deriv f x = 4 * (f (4 * x + 2) - f (4 * x - 2)))
    (a : ℕ → ℝ) {x : ℝ} (hx : x ∈ Cᶜ) :
    Tendsto (fun n => a n * iteratedDeriv n f x) atTop (𝓝 0) := by
  simp only [C, mem_compl_iff, mem_iInter, not_forall] at hx
  obtain ⟨n, hn⟩ := hx
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [zero_off_K hf h0 hd n x hn m hm, mul_zero]

lemma not_poly (h0 : ∀ x, 2 / 3 < |x| → f x = 0) (h1 : f 0 = 1) :
    ¬ OMA.S_mo_182325.IsPolynomialFun f := by
  rintro ⟨p, hp⟩
  have hz : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Ioi_infinite (1 : ℝ)).mono
    intro x hx
    have hx' : (1 : ℝ) < x := hx
    show p.eval x = 0
    rw [← hp, h0]
    rw [abs_of_pos (by linarith)]
    linarith
  have := hp 0
  rw [h1, hz] at this
  simp at this

end OMA.P_mo_182325

open OMA.P_mo_182325 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_182325.main := by
  obtain ⟨f, hf, h0, h1, hd⟩ := exists_bump
  refine ⟨⟨f, hf, fun a => ?_, not_poly h0 h1⟩, ⟨f, hf, fun a => ?_, not_poly h0 h1⟩⟩
  · have : Cᶜ ∈ ae (volume : Measure ℝ) := compl_mem_ae_iff.2 C_null
    exact Filter.eventually_of_mem this (fun x hx => tendsto_off_C hf h0 hd a hx)
  · exact Filter.eventually_of_mem C_compl_residual (fun x hx => tendsto_off_C hf h0 hd a hx)
