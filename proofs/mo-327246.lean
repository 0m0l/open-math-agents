import OMAStatements.S_mo_327246
import Mathlib

-- Problem: mo-327246
-- Upstream: https://mathoverflow.net/questions/327246
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


namespace OMA.Aux_mo_327246
open Set ContDiff Real OMA.S_mo_327246
open scoped RealInnerProductSpace

lemma primitive (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = c ∧ ∀ s, HasDerivAt g (f s) s := by
  let g := fun s => (∫ t in (0 : ℝ)..s, f t) + c
  have hd (s : ℝ) : HasDerivAt g (f s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 s)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt).add_const c
  refine ⟨g, contDiff_infty_iff_deriv.mpr ⟨fun s => (hd s).differentiableAt, ?_⟩,
    by simp [g], hd⟩
  rwa [show deriv g = f from funext fun s => (hd s).deriv]

lemma build (δ L M : ℝ) (hp : 0 < δ) (hu : δ ≤ 1/2) (hl : 1 ≤ L) :
    profile δ L M := by
  let b := L + |M| / δ
  have hb : L ≤ b := le_add_of_nonneg_right (by positivity)
  have bp : 0 < b := by linarith
  let a := δ / b
  have ap : 0 < a := by unfold a; positivity
  have ab : a * b = δ := div_mul_cancel₀ _ bp.ne'
  have small : a ≤ δ := by nlinarith
  let θ := fun s : ℝ => a * cos (b*s)
  let κ := fun s : ℝ => δ * sin (b*s)
  have ht : ContDiff ℝ ∞ θ := by unfold θ; fun_prop
  obtain ⟨x, cx, _, dx⟩ := primitive _ ht.cos 0
  obtain ⟨r, cr, r0, dr⟩ := primitive _ ht.sin 1
  refine ⟨x, r, θ, κ, cx, cr, ht, r0, ?_, ?_⟩
  · have dk : HasDerivAt κ (δ*b) 0 := by
      simpa [κ] using (((hasDerivAt_id' (0 : ℝ)).const_mul b).sin.const_mul δ)
    rw [dk.deriv]
    unfold b
    rw [mul_add, mul_div_cancel₀ _ hp.ne']
    nlinarith [le_abs_self M]
  intro s hs
  have dt : HasDerivAt θ (-κ s) s := by
    have eq : a * (-sin (b*s) * (b*1)) = -κ s := by
      unfold κ
      rw [← ab]
      ring
    rw [← eq]
    exact ((hasDerivAt_id' s).const_mul b).cos.const_mul a
  have angle (y : ℝ) : |θ y| ≤ a := by
    unfold θ
    rw [abs_mul, abs_of_pos ap]
    exact mul_le_of_le_one_right ap.le (abs_cos_le_one _)
  have rad : |r s - 1| ≤ δ := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := r) (C := a) (fun y _ => (dr y).differentiableAt)
      (fun y _ => by
        rw [(dr y).deriv, Real.norm_eq_abs]
        exact abs_sin_le_abs.trans (angle y))
      convex_univ (mem_univ 0) (mem_univ s)
    rw [r0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hs.trans hb) ap.le).trans_eq ab)
  have co : |cos (θ s) - 1| ≤ δ := by
    simpa using (abs_cos_sub_cos_le (θ s) 0).trans (by
      rw [sub_zero]; exact (angle s).trans small)
  have rr := abs_le.mp rad
  have cc := abs_le.mp co
  have rp : 0 < r s := by linarith
  refine ⟨dx s, dr s, dt, by linarith, rp, rad, ?_, ?_, ?_⟩
  · unfold κ
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (abs_sin_le_one _)
  · rw [div_sub_one rp.ne', abs_div, abs_of_pos rp, div_le_iff₀ rp]
    have h : 2*δ ≤ 4*δ*r s := by nlinarith
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans h
  · intro F _ _ u v
    refine ⟨(dx s).prodMk ((dr s).smul_const u), ?_, ?_⟩
    · simpa [Prod.smul_mk, smul_eq_mul, mul_smul, mul_comm] using
        dt.sin.neg.prodMk (dt.cos.smul_const u)
    · rw [smul_smul, div_mul_cancel₀ _ rp.ne']

end OMA.Aux_mo_327246

open Set OMA.S_mo_327246 OMA.Aux_mo_327246
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_327246.main := by
  refine ⟨?_, build⟩
  intro E _ _ A k L s t hk hs ht
  have variation (ε : ℝ) (h : parallelBounds A k L ε) (j : ℕ) (hj : j < k) :
      ‖iteratedDeriv j A t - iteratedDeriv j A s‖ ≤ ε * |t-s| := by
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (h j hj x hx).1)
      (fun x hx => by rw [← iteratedDeriv_succ]; exact (h j hj x hx).2)
      (convex_Icc _ _) hs ht
  constructor
  · intro ε h
    refine ⟨variation ε h, ?_⟩
    rintro e ⟨he, ce⟩
    have se : dist (A s e) 0 ≤ ε := by
      simpa [real_inner_self_eq_norm_sq, he] using ce e he
    constructor
    · intro sphere
      have es : dist e (A s e) ≤ ε := by
        rw [dist_comm, dist_eq_norm]
        exact sphere e he
      simpa [he, two_mul] using
        (dist_triangle e (A s e) 0).trans (add_le_add es se)
    · rintro d ⟨_, cd⟩
      have op : ‖A t - A s‖ ≤ ε * |t-s| := by
        simpa using variation ε h 0 hk
      have ts : dist (A t e) (A s e) ≤ ε * |t-s| := by
        rw [dist_eq_norm, ← sub_apply]
        exact ((A t - A s).le_opNorm e).trans (by rw [he, mul_one]; exact op)
      have et : dist (e - ⟪d,e⟫ • d) (A t e) ≤ ε := by
        rw [dist_comm, dist_eq_norm]
        exact cd e he
      rw [← dist_zero_right]
      exact (dist_triangle _ (A t e) _).trans
        ((add_le_add et ((dist_triangle _ (A s e) _).trans
          (add_le_add ts se))).trans_eq (by ring))
  · intro all
    have zero : parallelBounds A k L 0 := by
      intro j hj x hx
      refine ⟨(all 1 one_pos j hj x hx).1, ?_⟩
      apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      exact (all ε hε j hj x hx).2
    simpa [sub_eq_zero] using variation 0 zero 0 hk
