import OMAReductions.R_wp_regularity_of_solutions_of_euler_equations_R1

/-!
# Scaling reduction for 3D Euler regularity (step H1)

We show: if every admissible initial velocity with sup-norm exactly `1` (attained) has a global
smooth finite-energy Euler solution, then every admissible initial velocity does.

Proof. If `u₀ = 0`, the zero velocity and zero pressure solve the problem. Otherwise the decay
bound `‖u₀ x‖ ≤ C / (1 + ‖x‖)` and the extreme value theorem give a point where `‖u₀‖` attains
its positive maximum `c`. The data `c⁻¹ • u₀` is still admissible and has unit sup-norm, so the
hypothesis gives a solution `(w, q)`. Then `v x t = c • w x (c t)` and `p x t = c² q x (c t)`
solve the problem for `u₀`: each term of the Euler equation picks up the factor `c²`, the
divergence picks up `c`, smoothness is preserved by composition, and the energy scales by `c²`.
-/

namespace EulerScalingH1

open OMA.S_wp_regularity_of_solutions_of_euler_equations MeasureTheory Set InnerProductSpace
open scoped ContDiff

lemma differentiableAt_coord (f : Vec → Vec) (x : Vec) (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) : DifferentiableAt ℝ (fun y => f y i) x := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).differentiableAt.comp x hf
  exact h

lemma divergence_smul (f : Vec → Vec) (x : Vec) (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    divergence (fun y => c • f y) x = c * divergence f x := by
  unfold divergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := differentiableAt_coord f x hf i
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [fderiv_const_mul hi]
  rfl

/-- Spatial slices of a solution are smooth. -/
lemma slice_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Vec → ℝ → F)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Set.Ici 0)) (s : ℝ) (hs : 0 ≤ s) :
    ContDiff ℝ ∞ (fun y => w y s) := by
  have h := hw.comp (f := fun y : Vec => (y, s)) (s := Set.univ)
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨Set.mem_univ _, hs⟩)
  exact contDiffOn_univ.mp h

/-- Time slices of a solution are smooth on `[0, ∞)`. -/
lemma slice_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Vec → ℝ → F)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Set.Ici 0)) (x : Vec) :
    ContDiffOn ℝ ∞ (fun s => w x s) (Set.Ici 0) :=
  hw.comp (f := fun s : ℝ => (x, s)) (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hs => ⟨Set.mem_univ _, hs⟩)

lemma rescale_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Vec → ℝ → F)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Set.Ici 0)) (c a : ℝ) (hc : 0 ≤ c) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun x t => a • w x (c * t))) (Set.univ ×ˢ Set.Ici 0) := by
  have hmap : ContDiff ℝ ∞ (fun z : Vec × ℝ => (z.1, c * z.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have h := hw.comp (s := Set.univ ×ˢ Set.Ici 0) hmap.contDiffOn
    (fun z hz => ⟨Set.mem_univ _, mul_nonneg hc (Set.mem_prod.mp hz).2⟩)
  exact h.const_smul a

lemma zero_solution (u₀ : Vec → Vec) (h0 : ∀ x, u₀ x = 0) :
    EulerGlobalSmoothSolution u₀ (fun _ _ => 0) (fun _ _ => 0) where
  euler x t _ := by simp [gradient]
  div_free x t _ := by simp [divergence]
  initial_condition x := (h0 x).symm
  velocity_smooth := contDiffOn_const
  pressure_smooth := contDiffOn_const
  integrable t _ := by simp
  globally_bounded_energy := ⟨1, fun t _ => by simp⟩

lemma scaled_solution (u₀ : Vec → Vec) (c : ℝ) (hc : 0 < c)
    (w : Vec → ℝ → Vec) (q : Vec → ℝ → ℝ)
    (hw : EulerGlobalSmoothSolution (fun x => c⁻¹ • u₀ x) w q) :
    EulerGlobalSmoothSolution u₀ (fun x t => c • w x (c * t)) (fun x t => c ^ 2 * q x (c * t)) where
  euler x t ht := by
    have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have hE := hw.euler x (c * t) hct
    -- time derivative
    have hdiff : DifferentiableWithinAt ℝ (fun s => w x s) (Set.Ici 0) (c * t) :=
      ((slice_time w hw.velocity_smooth x).differentiableOn (by simp)) _ hct
    have hg := hdiff.hasDerivWithinAt
    have hh : HasDerivWithinAt (fun s : ℝ => c * s) c (Set.Ici 0) t := by
      simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
    have hcomp := (hg.scomp t hh (fun s hs => mul_nonneg hc.le hs)).const_smul c
    have hD : derivWithin (fun s => c • w x (c * s)) (Set.Ici 0) t =
        c • c • derivWithin (fun s => w x s) (Set.Ici 0) (c * t) :=
      hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht)
    -- spatial derivative
    have hsp : DifferentiableAt ℝ (fun y => w y (c * t)) x :=
      ((slice_space w hw.velocity_smooth (c * t) hct).differentiable (by simp)) x
    have hF : fderiv ℝ (fun y => c • w y (c * t)) x (c • w x (c * t)) =
        c • c • fderiv ℝ (fun y => w y (c * t)) x (w x (c * t)) := by
      rw [show (fun y => c • w y (c * t)) = c • (fun y => w y (c * t)) from rfl,
        fderiv_const_smul hsp c, FunLike.coe_smul, Pi.smul_apply, map_smul]
    -- pressure gradient
    have hpp : DifferentiableAt ℝ (fun y => q y (c * t)) x :=
      ((slice_space q hw.pressure_smooth (c * t) hct).differentiable (by simp)) x
    have hG : gradient (fun y => c ^ 2 * q y (c * t)) x =
        (c ^ 2) • gradient (fun y => q y (c * t)) x := by
      unfold gradient
      rw [fderiv_const_mul hpp]
      simp
    rw [hD, hF, hG, ← smul_add, ← smul_add, hE, pow_two, mul_smul, smul_neg, smul_neg]
  div_free x t ht := by
    have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have hsp : DifferentiableAt ℝ (fun y => w y (c * t)) x :=
      ((slice_space w hw.velocity_smooth (c * t) hct).differentiable (by simp)) x
    rw [divergence_smul _ x hsp c, hw.div_free x (c * t) hct, mul_zero]
  initial_condition x := by
    simp only [mul_zero, hw.initial_condition x, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  velocity_smooth := rescale_smooth w hw.velocity_smooth c c hc.le
  pressure_smooth := by
    simpa [smul_eq_mul] using rescale_smooth q hw.pressure_smooth c (c ^ 2) hc.le
  integrable t ht := by
    have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have := (hw.integrable (c * t) hct).const_mul |c|
    simpa [norm_smul] using this
  globally_bounded_energy := by
    obtain ⟨E, hE⟩ := hw.globally_bounded_energy
    refine ⟨c ^ 2 * E, fun t ht => ?_⟩
    have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have heq : (fun x => ‖c • w x (c * t)‖ ^ 2) = fun x => c ^ 2 * ‖w x (c * t)‖ ^ 2 := by
      funext x
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [heq, integral_const_mul]
    exact mul_lt_mul_of_pos_left (hE (c * t) hct) (by positivity)

lemma scaled_data (u₀ : Vec → Vec) (hu : InitialVelocityConditionDecay u₀) (c : ℝ) :
    InitialVelocityConditionDecay (fun x => c⁻¹ • u₀ x) where
  div_free x := by
    rw [divergence_smul _ x ((hu.smooth.differentiable (by simp)) x), hu.div_free x, mul_zero]
  smooth := hu.smooth.const_smul c⁻¹
  decay m K := by
    obtain ⟨C, hC⟩ := hu.decay m K
    refine ⟨|c⁻¹| * C, fun x => ?_⟩
    have hcd : ContDiffAt ℝ m u₀ x := ((contDiff_infty.mp hu.smooth) m).contDiffAt
    rw [iteratedFDeriv_const_smul_apply' hcd, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

lemma exists_max (u₀ : Vec → Vec) (hu : InitialVelocityConditionDecay u₀) (x₀ : Vec)
    (hx₀ : u₀ x₀ ≠ 0) : ∃ x₁ : Vec, ∀ y, ‖u₀ y‖ ≤ ‖u₀ x₁‖ := by
  have hcont : Continuous fun x => ‖u₀ x‖ := hu.smooth.continuous.norm
  obtain ⟨C, hC⟩ := hu.decay 0 1
  have ha : 0 < ‖u₀ x₀‖ := norm_pos_iff.mpr hx₀
  refine hcont.exists_forall_ge' x₀ ?_
  refine Filter.mem_of_superset
    ((isCompact_closedBall (0 : Vec) (C / ‖u₀ x₀‖)).compl_mem_cocompact) fun x hx => ?_
  have hR : C / ‖u₀ x₀‖ < ‖x‖ := by
    simpa [mem_closedBall_zero_iff, not_le] using hx
  have hb := hC x
  rw [norm_iteratedFDeriv_zero, Real.rpow_one] at hb
  have h1 : C < ‖u₀ x₀‖ * ‖x‖ := by
    rw [div_lt_iff₀ ha] at hR
    linarith
  have hpos : 0 < 1 + ‖x‖ := by positivity
  have h2 : C / (1 + ‖x‖) ≤ ‖u₀ x₀‖ := by
    rw [div_le_iff₀ hpos]
    nlinarith [norm_nonneg x]
  show ‖u₀ x‖ ≤ ‖u₀ x₀‖
  linarith

end EulerScalingH1

open OMA.S_wp_regularity_of_solutions_of_euler_equations EulerScalingH1 in
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_euler_equations_R1.H1 := by
  intro H u₀ hu
  by_cases h0 : ∀ x, u₀ x = 0
  · exact ⟨_, _, zero_solution u₀ h0⟩
  obtain ⟨x₀, hx₀⟩ := not_forall.mp h0
  obtain ⟨x₁, hx₁⟩ := exists_max u₀ hu x₀ hx₀
  have hc : 0 < ‖u₀ x₁‖ := lt_of_lt_of_le (norm_pos_iff.mpr hx₀) (hx₁ x₀)
  set c := ‖u₀ x₁‖ with hcdef
  have hbound : ∀ y, ‖c⁻¹ • u₀ y‖ ≤ 1 := by
    intro y
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hc]
    exact inv_mul_le_one_of_le₀ (hx₁ y) hc.le
  have hattain : ‖c⁻¹ • u₀ x₁‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hc, ← hcdef, inv_mul_cancel₀ hc.ne']
  obtain ⟨w, q, hw⟩ := H (fun x => c⁻¹ • u₀ x) (scaled_data u₀ hu c) hbound ⟨x₁, hattain⟩
  exact ⟨_, _, scaled_solution u₀ c hc w q hw⟩
