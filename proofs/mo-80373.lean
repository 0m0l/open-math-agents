import OMAStatements.S_mo_80373
import Mathlib

namespace OMA.P80373

open Filter Topology

noncomputable def p (m : ℕ) (y : ℝ) : ℝ := (max y 0) ^ (m + 1)

theorem hd (m : ℕ) (y : ℝ) : HasDerivAt (p (m + 1)) ((m + 2 : ℝ) * p m y) y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have he : p (m + 1) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      simp [p, max_eq_right (le_of_lt (Set.mem_Iio.mp hz))]
    have : p m y = 0 := by simp [p, max_eq_right hy.le]
    rw [this, mul_zero]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq he
  · subst hy
    have : p m 0 = 0 := by simp [p]
    rw [this, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have hp0 : p (m + 1) 0 = 0 := by simp [p]
    simp only [hp0, zero_add, sub_zero, smul_zero]
    have hO : (fun h : ℝ => p (m + 1) h) =O[𝓝 0] fun h => h ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      simp only [p, norm_pow, Real.norm_eq_abs, one_mul]
      have h1 : |max z 0| ≤ |z| := by
        rcases le_total z 0 with h | h
        · simp [max_eq_right h]
        · simp [max_eq_left h]
      have h2 : |max z 0| ≤ 1 := h1.trans hz.le
      calc |max z 0| ^ (m + 1 + 1) = |max z 0| ^ 2 * |max z 0| ^ m := by ring
        _ ≤ |max z 0| ^ 2 * 1 := by
          gcongr
          exact pow_le_one₀ (abs_nonneg _) h2
        _ ≤ |z| ^ 2 := by
          rw [mul_one]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))
  · have he : p (m + 1) =ᶠ[𝓝 y] fun z => z ^ (m + 2) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      simp [p, max_eq_left (le_of_lt (Set.mem_Ioi.mp hz))]
    have : p m y = y ^ (m + 1) := by simp [p, max_eq_left hy.le]
    rw [this]
    have h3 := hasDerivAt_pow (m + 2) y
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq he
    push_cast
    ring

theorem deriv_p (m : ℕ) : deriv (p (m + 1)) = fun y => (m + 2 : ℝ) * p m y :=
  funext fun y => (hd m y).deriv

theorem cd (m : ℕ) : ContDiff ℝ m (p m) := by
  induction m with
  | zero =>
    simp only [CharP.cast_eq_zero, contDiff_zero]
    exact (continuous_id.max continuous_const).pow 1
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hd m y).differentiableAt, by simp, ?_⟩
    rw [deriv_p]
    exact contDiff_const.mul ih

theorem not_diff0 : ¬ DifferentiableAt ℝ (p 0) 0 := by
  intro h
  have h2 : DifferentiableAt ℝ (fun y : ℝ => p 0 y + p 0 (-y)) 0 :=
    h.add (by
      have := (show DifferentiableAt ℝ (p 0) (-(0 : ℝ)) by simpa using h).comp (0 : ℝ)
        (differentiableAt_id.neg)
      simpa [Function.comp_def] using this)
  have h3 : (fun y : ℝ => p 0 y + p 0 (-y)) = fun y => |y| := by
    funext y
    simp only [p, zero_add, pow_one]
    rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy, max_eq_left (by linarith), abs_of_nonpos hy]; ring
    · rw [max_eq_left hy, max_eq_right (by linarith), abs_of_nonneg hy]; ring
  rw [h3] at h2
  exact not_differentiableAt_abs_zero h2

theorem ncd (m : ℕ) : ¬ ContDiff ℝ (m + 1 : ℕ) (p m) := by
  induction m with
  | zero =>
    intro h
    exact not_diff0 (h.differentiable (by norm_num) 0)
  | succ m ih =>
    intro h
    apply ih
    have h' : ContDiff ℝ ((m + 1 : ℕ) + 1) (p (m + 1)) := by exact_mod_cast h
    rw [contDiff_succ_iff_deriv, deriv_p] at h'
    have h2 := (contDiff_const (c := ((m + 2 : ℝ))⁻¹)).mul h'.2.2
    have : (m + 2 : ℝ) ≠ 0 := by positivity
    have e : p m = fun x => ((m + 2 : ℝ))⁻¹ * ((m + 2 : ℝ) * p m x) := by
      funext x; field_simp
    rw [e]; exact h2

theorem p_nonneg (m : ℕ) (y : ℝ) : 0 ≤ p m y := pow_nonneg (le_max_right _ _) _

/-- the vector field -/
noncomputable def Xf (k : ℕ) (y : ℝ) : ℝ := (1 + p k y)⁻¹

/-- the straightening map -/
noncomputable def hf (k : ℕ) (x : ℝ) : ℝ := x + p (k + 1) x / (k + 2)

theorem hf_deriv (k : ℕ) (x : ℝ) : HasDerivAt (hf k) (1 + p k x) x := by
  have h := (hasDerivAt_id x).add ((hd k x).div_const (k + 2 : ℝ))
  refine h.congr_deriv ?_
  have : (k + 2 : ℝ) ≠ 0 := by positivity
  field_simp

theorem hf_cd (k : ℕ) : ContDiff ℝ (k + 1 : ℕ) (hf k) :=
  contDiff_id.add ((cd (k + 1)).div_const _)

theorem hf_mono (k : ℕ) : StrictMono (hf k) :=
  strictMono_of_deriv_pos fun x => by
    rw [(hf_deriv k x).deriv]
    linarith [p_nonneg k x]

theorem hf_ge (k : ℕ) (x : ℝ) : x ≤ hf k x := by
  unfold hf
  have := p_nonneg (k + 1) x
  have : 0 ≤ p (k + 1) x / (k + 2) := by positivity
  linarith

theorem hf_neg (k : ℕ) (x : ℝ) (hx : x ≤ 0) : hf k x = x := by
  simp [hf, p, max_eq_right hx]

theorem hf_surj (k : ℕ) : Function.Surjective (hf k) := by
  apply Continuous.surjective (hf_cd k).continuous
  · exact tendsto_atTop_mono (hf_ge k) tendsto_id
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact (hf_neg k x hx).symm

noncomputable def H (k : ℕ) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (hf k) (hf_mono k) (hf_surj k)).toHomeomorph

theorem H_apply (k : ℕ) (x : ℝ) : H k x = hf k x := rfl

theorem Hsymm_cd (k : ℕ) : ContDiff ℝ (k + 1 : ℕ) ((H k).symm : ℝ → ℝ) :=
  (H k).contDiff_symm_deriv (f' := fun x => 1 + p k x)
    (fun x => by have := p_nonneg k x; positivity) (fun x => hf_deriv k x) (hf_cd k)

noncomputable def phi (k : ℕ) (t x : ℝ) : ℝ := (H k).symm (hf k x + t)

theorem part2 (k : ℕ) : ∃ (X : ℝ → ℝ) (φ : ℝ → ℝ → ℝ),
      (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ s (φ t x) = φ (s + t) x) ∧
      (∀ t x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) ∧
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ) ∧
      ContDiff ℝ (k : WithTop ℕ∞) X ∧
      ¬ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) X := by
  refine ⟨Xf k, phi k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [phi, add_zero]
    rw [← H_apply]
    exact (H k).symm_apply_apply x
  · intro s t x
    simp only [phi]
    rw [← H_apply k ((H k).symm _), (H k).apply_symm_apply]
    congr 1
    ring
  · intro t x
    set a := hf k x + t with ha
    have hc : ContinuousAt ((H k).symm) a := (H k).symm.continuous.continuousAt
    have hfd : HasDerivAt (hf k) (1 + p k ((H k).symm a)) ((H k).symm a) := hf_deriv k _
    have hne : (1 + p k ((H k).symm a)) ≠ 0 := by
      have := p_nonneg k ((H k).symm a); positivity
    have hinv : HasDerivAt ((H k).symm) (1 + p k ((H k).symm a))⁻¹ a :=
      HasDerivAt.of_local_left_inverse hc hfd hne
        (Eventually.of_forall fun y => by rw [← H_apply]; exact (H k).apply_symm_apply y)
    have hin : HasDerivAt (fun s : ℝ => hf k x + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (hf k x)
    have hcomp := hinv.comp t hin
    rw [mul_one] at hcomp
    exact hcomp
  · have : Function.uncurry (phi k) = fun z : ℝ × ℝ => (H k).symm (hf k z.2 + z.1) := by
      funext z; rfl
    rw [this]
    exact (Hsymm_cd k).comp (((hf_cd k).comp contDiff_snd).add contDiff_fst)
  · exact (contDiff_const.add (cd k)).inv fun y => by have := p_nonneg k y; positivity
  · intro h
    apply ncd k
    have h2 := h.inv fun y => by
      unfold Xf; have := p_nonneg k y; positivity
    have h3 := h2.sub (contDiff_const (c := (1 : ℝ)))
    have e : p k = fun y => (Xf k y)⁻¹ - 1 := by
      funext y; simp [Xf]
    rw [e]; exact h3

theorem part1 : ∀ (n k : ℕ) (ε : ℝ), 0 < ε →
      ∀ (X : (Fin n → ℝ) → (Fin n → ℝ)) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)),
        (∀ x, φ 0 x = x) →
        (∀ t ∈ Set.Ioo (-ε) ε, ∀ x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) →
        ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
          (Set.Ioo (-ε) ε ×ˢ Set.univ) →
        ContDiff ℝ (k : WithTop ℕ∞) X := by
  intro n k ε hε X φ h0 hder hc
  have hU : IsOpen (Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
    isOpen_Ioo.prod isOpen_univ
  have h0U : ∀ x : Fin n → ℝ, ((0 : ℝ), x) ∈ Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ)) :=
    fun x => ⟨⟨by linarith, hε⟩, trivial⟩
  have hX : X = fun x => fderiv ℝ (Function.uncurry φ) ((0 : ℝ), x) ((1 : ℝ), (0 : Fin n → ℝ)) := by
    funext x
    have hdiff : DifferentiableAt ℝ (Function.uncurry φ) ((0 : ℝ), x) :=
      (hc.differentiableOn (by norm_cast) _ (h0U x)).differentiableAt (hU.mem_nhds (h0U x))
    have hl : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × (Fin n → ℝ))) ((1 : ℝ), (0 : Fin n → ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
    have h1 := hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    have h2 := hder 0 ⟨by linarith, hε⟩ x
    rw [h0 x] at h2
    exact h2.unique h1
  rw [hX]
  have hfd : ContDiffOn ℝ (k : WithTop ℕ∞) (fderiv ℝ (Function.uncurry φ))
      (Set.Ioo (-ε) ε ×ˢ Set.univ) := hc.fderiv_of_isOpen hU (by norm_cast)
  have hin : ContDiff ℝ (k : WithTop ℕ∞) fun x : Fin n → ℝ => ((0 : ℝ), x) :=
    contDiff_const.prodMk contDiff_id
  have hcomp : ContDiff ℝ (k : WithTop ℕ∞) fun x : Fin n → ℝ =>
      fderiv ℝ (Function.uncurry φ) ((0 : ℝ), x) := by
    rw [← contDiffOn_univ]
    exact hfd.comp hin.contDiffOn (fun x _ => h0U x)
  exact hcomp.clm_apply contDiff_const

end OMA.P80373

theorem OMA.solution : type_of% @OMA.S_mo_80373.main :=
  ⟨OMA.P80373.part1, OMA.P80373.part2⟩
