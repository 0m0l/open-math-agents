import OMAStatements.S_mo_158857
import Mathlib

namespace OMA_H_S

noncomputable def phi (α u : ℝ) : ℝ := |u| ^ (α - 1) * u

lemma phi_nonneg (α : ℝ) (hα : 0 < α) (u : ℝ) (hu : 0 ≤ u) : phi α u = u ^ α := by
  unfold phi
  rcases hu.eq_or_lt with h | h
  · subst h; simp [Real.zero_rpow hα.ne']
  · rw [abs_of_pos h]
    conv_rhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add h, Real.rpow_one]

lemma phi_neg (α u : ℝ) : phi α (-u) = -phi α u := by
  unfold phi; rw [abs_neg]; ring

lemma phi_holder (α : ℝ) (hα : 0 < α) (h1 : α < 1) (a b : ℝ) :
    |phi α a - phi α b| ≤ 2 * |a - b| ^ α := by
  have key : ∀ a b : ℝ, b ≤ a → |phi α a - phi α b| ≤ 2 * |a - b| ^ α := by
    intro a b hab
    rw [abs_of_nonneg (show 0 ≤ a - b by linarith)]
    have hp : 0 ≤ (a - b) ^ α := Real.rpow_nonneg (by linarith) _
    have same : ∀ a b : ℝ, 0 ≤ b → b ≤ a → |phi α a - phi α b| ≤ (a - b) ^ α := by
      intro a b hb hab
      rw [phi_nonneg α hα a (hb.trans hab), phi_nonneg α hα b hb]
      have h2 := Real.rpow_le_rpow hb hab hα.le
      rw [abs_of_nonneg (by linarith)]
      have := Real.rpow_add_le_add_rpow (show 0 ≤ a - b by linarith) hb hα.le h1.le
      rw [sub_add_cancel] at this
      linarith
    rcases le_total 0 b with hb | hb
    · linarith [same a b hb hab]
    rcases le_total a 0 with ha | ha
    · have := same (-b) (-a) (by linarith) (by linarith)
      rw [phi_neg, phi_neg, show -b - -a = a - b by ring,
        show -phi α b - -phi α a = phi α a - phi α b by ring] at this
      linarith
    · have e : phi α b = -((-b) ^ α) := by
        have := phi_neg α (-b)
        rw [neg_neg, phi_nonneg α hα (-b) (by linarith)] at this
        exact this
      rw [phi_nonneg α hα a ha, e]
      have h2 := Real.rpow_le_rpow ha (show a ≤ a - b by linarith) hα.le
      have h3 := Real.rpow_le_rpow (show 0 ≤ -b by linarith) (show -b ≤ a - b by linarith) hα.le
      have h4 := Real.rpow_nonneg ha α
      have h5 := Real.rpow_nonneg (show 0 ≤ -b by linarith) α
      rw [abs_of_nonneg (by linarith)]
      linarith
  rcases le_total b a with h | h
  · exact key a b h
  · rw [abs_sub_comm, abs_sub_comm a]; exact key b a h

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_158857.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d A₀ hA
    have hc : Continuous (fun t : ℝ => (1 + t • A₀).det) :=
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
    have h0 : (1 + (0:ℝ) • A₀).det ≠ 0 := by simp
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_ne h0)
    have hu : ∀ t : ℝ, |t| < ε → IsUnit (1 + t • A₀).det := fun t ht =>
      isUnit_iff_ne_zero.2 (h (by simpa using ht))
    have hcomm : ∀ t : ℝ, |t| < ε → (1 + t • A₀)⁻¹ * A₀ = A₀ * (1 + t • A₀)⁻¹ := by
      intro t ht
      have e : A₀ * (1 + t • A₀) = (1 + t • A₀) * A₀ := by
        simp [mul_add, add_mul]
      calc (1 + t • A₀)⁻¹ * A₀ = (1 + t • A₀)⁻¹ * (A₀ * (1 + t • A₀)) * (1 + t • A₀)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hu t ht), Matrix.mul_one]
        _ = A₀ * (1 + t • A₀)⁻¹ := by
            rw [e, Matrix.nonsing_inv_mul_cancel_left _ _ (hu t ht)]
    refine ⟨ε, hε, ?_⟩
    intro A
    refine ⟨by simp [A], ?_, ?_⟩
    · intro t ht
      show Matrix.transpose (A t) = A t
      simp only [A]
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
        Matrix.transpose_one, Matrix.transpose_smul, hA.eq, hcomm t ht]
    · intro t ht i j
      have hd : ∀ i j : Fin d, DifferentiableAt ℝ (fun s => A s i j) t := by
        intro i j
        have hM : ∀ a b : Fin d, DifferentiableAt ℝ (fun s : ℝ => (1 + s • A₀) a b) t := by
          intro a b
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          fun_prop
        have hdet : ∀ M : ℝ → Matrix (Fin d) (Fin d) ℝ,
            (∀ a b, DifferentiableAt ℝ (fun s => M s a b) t) →
            DifferentiableAt ℝ (fun s => (M s).det) t := by
          intro M hM
          simp only [Matrix.det_apply']
          apply DifferentiableAt.fun_sum
          intro σ _
          apply DifferentiableAt.const_mul
          exact (HasFDerivAt.finset_prod (fun k _ => (hM (σ k) k).hasFDerivAt)).differentiableAt
        have hinv : ∀ a b : Fin d, DifferentiableAt ℝ (fun s : ℝ => (1 + s • A₀)⁻¹ a b) t := by
          intro a b
          simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
          apply DifferentiableAt.mul
          · exact (hdet _ hM).inv (hu t ht).ne_zero
          · simp only [Matrix.adjugate_apply]
            apply hdet
            intro x y
            simp only [Matrix.updateRow_apply]
            split
            · exact differentiableAt_const _
            · exact hM x y
        simp only [A, Matrix.mul_apply]
        apply DifferentiableAt.fun_sum
        intro k _
        exact (hinv k j).const_mul _
      let D : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => deriv (fun s => A s i j) t
      have hD : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t := fun i j => (hd i j).hasDerivAt
      have key : D * (1 + t • A₀) + A t * A₀ = 0 := by
        ext a b
        have h1 : HasDerivAt (fun s => ∑ k, A s a k * (1 + s • A₀) k b)
            (∑ k, (D a k * (1 + t • A₀) k b + A t a k * A₀ k b)) t := by
          apply HasDerivAt.fun_sum
          intro k _
          apply (hD a k).mul
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          simpa using ((hasDerivAt_id t).mul_const (A₀ k b)).const_add ((1 : Matrix (Fin d) (Fin d) ℝ) k b)
        have h2 : HasDerivAt (fun s => ∑ k, A s a k * (1 + s • A₀) k b) 0 t := by
          apply (hasDerivAt_const t (A₀ a b)).congr_of_eventuallyEq
          have : ∀ᶠ s in nhds t, |s| < ε :=
            (continuous_abs.continuousAt).eventually_lt_const ht
          filter_upwards [this] with s hs
          rw [← Matrix.mul_apply]
          simp only [A]
          rw [Matrix.nonsing_inv_mul_cancel_right _ _ (hu s hs)]
        have := h1.unique h2
        rw [Finset.sum_add_distrib] at this
        simpa [Matrix.mul_apply] using this
      have hDeq : D = -(A t * A t) := by
        have e1 : D * (1 + t • A₀) = -(A t * A₀) := eq_neg_of_add_eq_zero_left key
        have e2 := congrArg (fun M => M * (1 + t • A₀)⁻¹) e1
        rw [Matrix.mul_nonsing_inv_cancel_right _ _ (hu t ht), Matrix.neg_mul, Matrix.mul_assoc] at e2
        exact e2
      have := hD i j
      rw [hDeq] at this
      exact this
  · intro d κ
    have main : ∀ s c : ℝ → ℝ, s 0 = 0 → c 0 = 1 → (∀ r, HasDerivAt s (c r) r) →
        (∀ r, HasDerivAt c (-κ * s r) r) →
        ∃ s c : ℝ → ℝ, s 0 = 0 ∧ c 0 = 1 ∧ (∀ r : ℝ, HasDerivAt s (c r) r) ∧
        (∀ r : ℝ, HasDerivAt c (-κ * s r) r) ∧
        (∀ r : ℝ, s r ≠ 0 →
          let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun u => (c u / s u) • (1 : Matrix (Fin d) (Fin d) ℝ)
          ∀ i j : Fin d,
            HasDerivAt (fun u => A u i j) ((-(A r * A r) - κ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) r) := by
      intro s c h1 h2 h3 h4
      refine ⟨s, c, h1, h2, h3, h4, ?_⟩
      intro r hr A i j
      have := ((h4 r).div (h3 r) hr).mul_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
      simp only [A, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
      refine this.congr_deriv ?_
      field_simp
      ring
    rcases lt_trichotomy κ 0 with h | h | h
    · set w := Real.sqrt (-κ) with hw
      have hw0 : w ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      have hw2 : w ^ 2 = -κ := Real.sq_sqrt (by linarith)
      apply main (fun r => Real.sinh (w * r) / w) (fun r => Real.cosh (w * r))
      · simp
      · simp
      · intro r
        have := (((hasDerivAt_id r).const_mul w).sinh).div_const w
        refine this.congr_deriv ?_
        simp only [id]; field_simp
      · intro r
        have := ((hasDerivAt_id r).const_mul w).cosh
        refine this.congr_deriv ?_
        simp only [id]; rw [← hw2]; field_simp
    · apply main (fun r => r) (fun _ => 1)
      · rfl
      · rfl
      · intro r; exact hasDerivAt_id r
      · intro r; simpa [h] using hasDerivAt_const r (1:ℝ)
    · set w := Real.sqrt κ with hw
      have hw0 : w ≠ 0 := (Real.sqrt_pos.2 h).ne'
      have hw2 : w ^ 2 = κ := Real.sq_sqrt h.le
      apply main (fun r => Real.sin (w * r) / w) (fun r => Real.cos (w * r))
      · simp
      · simp
      · intro r
        have := (((hasDerivAt_id r).const_mul w).sin).div_const w
        refine this.congr_deriv ?_
        simp only [id]; field_simp
      · intro r
        have := ((hasDerivAt_id r).const_mul w).cos
        refine this.congr_deriv ?_
        simp only [id]; rw [← hw2]; field_simp
  · intro d A A₀ h0 hA hs hd
    refine ⟨Matrix.of (fun i j => deriv (fun t => A t i j) 0) + A₀ * A₀, ?_, ?_⟩
    · intro i j
      refine ⟨by simp [Matrix.add_apply], ?_⟩
      apply Matrix.IsSymm.add
      · apply Matrix.IsSymm.ext
        intro a b
        simp only [Matrix.of_apply]
        congr 1
        funext t
        exact (hs t).apply a b
      · show Matrix.transpose (A₀ * A₀) = A₀ * A₀
        rw [Matrix.transpose_mul, hA.eq]
    · intro B hB
      ext i j
      have := (hB i j).1
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply] at this ⊢
      linarith
  · intro α hα h1 g
    have hD : ∀ x, HasDerivAt g ((1 + α) / 2 * (OMA_H_S.phi α (Real.sin (x/2)) * Real.cos (x/2))) x := by
      intro x
      have hs : HasDerivAt (fun x : ℝ => Real.sin (x/2)) (Real.cos (x/2) * (1/2)) x :=
        ((hasDerivAt_id x).div_const 2).sin
      have := ((hasDerivAt_abs_rpow (Real.sin (x/2)) (show 1 < 1 + α by linarith)).comp x hs).const_add 2
      refine this.congr_deriv ?_
      unfold OMA_H_S.phi
      rw [show 1 + α - 2 = α - 1 by ring]
      ring
    have hde : ∀ x, deriv g x = (1 + α) / 2 * (OMA_H_S.phi α (Real.sin (x/2)) * Real.cos (x/2)) :=
      fun x => (hD x).deriv
    refine ⟨?_, ?_, fun x => (hD x).differentiableAt, ?_, ?_⟩
    · intro x
      simp only [g]
      rw [show (x + 2 * Real.pi) / 2 = x / 2 + Real.pi by ring, Real.sin_add_pi, abs_neg]
    · intro x
      have := Real.rpow_nonneg (abs_nonneg (Real.sin (x/2))) (1+α)
      simp only [g]; linarith
    · refine ⟨4, by norm_num, fun x y => ?_⟩
      rw [hde, hde, ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ (1+α)/2 by linarith)]
      have hp : 0 ≤ |x - y| ^ α := Real.rpow_nonneg (abs_nonneg _) _
      have hsin : |Real.sin (x/2) - Real.sin (y/2)| ≤ |x - y| := by
        have := Real.abs_sin_sub_sin_le (x/2) (y/2)
        rw [show x/2 - y/2 = (x-y)/2 by ring, abs_div, abs_two] at this
        linarith [abs_nonneg (x-y)]
      have hcos : |Real.cos (x/2) - Real.cos (y/2)| ≤ 2 * |x - y| ^ α := by
        rcases le_total (|x-y|) 1 with h | h
        · have := Real.abs_cos_sub_cos_le (x/2) (y/2)
          rw [show x/2 - y/2 = (x-y)/2 by ring, abs_div, abs_two] at this
          have h2 := Real.self_le_rpow_of_le_one (abs_nonneg (x-y)) h h1.le
          linarith [abs_nonneg (x-y)]
        · have h2 := Real.one_le_rpow h hα.le
          have := abs_sub (Real.cos (x/2)) (Real.cos (y/2))
          linarith [Real.abs_cos_le_one (x/2), Real.abs_cos_le_one (y/2)]
      have hphi : |OMA_H_S.phi α (Real.sin (x/2)) - OMA_H_S.phi α (Real.sin (y/2))| ≤ 2 * |x - y| ^ α :=
        (OMA_H_S.phi_holder α hα h1 _ _).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hsin hα.le) (by norm_num))
      have hb : |OMA_H_S.phi α (Real.sin (y/2))| ≤ 1 := by
        unfold OMA_H_S.phi
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have := OMA_H_S.phi_nonneg α hα _ (abs_nonneg (Real.sin (y/2)))
        unfold OMA_H_S.phi at this
        rw [abs_abs] at this
        rw [this]
        exact Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one _) hα.le
      set P := OMA_H_S.phi α (Real.sin (x/2))
      set Q := OMA_H_S.phi α (Real.sin (y/2))
      have : |P * Real.cos (x/2) - Q * Real.cos (y/2)| ≤ 4 * |x-y|^α := by
        rw [show P * Real.cos (x/2) - Q * Real.cos (y/2) =
          (P - Q) * Real.cos (x/2) + Q * (Real.cos (x/2) - Real.cos (y/2)) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have a := mul_le_mul hphi (Real.abs_cos_le_one (x/2)) (abs_nonneg _) (by positivity)
        have b := mul_le_mul hb hcos (abs_nonneg _) zero_le_one
        linarith
      have := mul_le_mul (show (1+α)/2 ≤ 1 by linarith) this (abs_nonneg _) zero_le_one
      linarith
    · rintro ⟨L, hL, δ, hδ, h⟩
      set K := (16 * L + 1) ^ (1 / (α - 1)) with hK
      have hK0 : 0 < K := Real.rpow_pos_of_pos (by linarith) _
      set x := min (δ/2) (min 1 K) with hx
      have hx0 : 0 < x := lt_min (by linarith) (lt_min one_pos hK0)
      have hx1 : x ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hxK : x ≤ K := (min_le_right _ _).trans (min_le_right _ _)
      have hxδ : x < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have h2 := h x 0 (by rwa [abs_of_pos hx0]) (by simpa using hδ)
      have d0 : deriv g 0 = 0 := by rw [hde]; simp [OMA_H_S.phi]
      rw [d0, sub_zero, sub_zero, abs_of_pos hx0, hde] at h2
      have hsin : x/4 ≤ Real.sin (x/2) := by
        have := Real.mul_le_sin (show 0 ≤ x/2 by linarith) (by linarith [Real.pi_gt_three])
        have e : (1:ℝ)/2 ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_lt_four]
        have := mul_le_mul_of_nonneg_right e (show 0 ≤ x/2 by linarith)
        linarith
      have hcos : 1/2 ≤ Real.cos (x/2) := by
        have := Real.one_sub_sq_div_two_le_cos (x := x/2)
        nlinarith
      have hsin0 : 0 ≤ Real.sin (x/2) := by linarith
      rw [OMA_H_S.phi_nonneg α hα _ hsin0] at h2
      have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx0 _
      have h3 : x^α / 4 ≤ Real.sin (x/2) ^ α := by
        have a := Real.rpow_le_rpow (by linarith) hsin hα.le
        rw [div_eq_mul_inv x, Real.mul_rpow hx0.le (by norm_num)] at a
        have b := Real.self_le_rpow_of_le_one (show (0:ℝ) ≤ 4⁻¹ by norm_num) (by norm_num) h1.le
        have := mul_le_mul_of_nonneg_left b hxa.le
        linarith
      have h4 : x^α / 16 ≤ L * x := by
        have a := mul_le_mul h3 hcos (by norm_num) (Real.rpow_nonneg hsin0 _)
        have b := mul_le_mul (show 1/2 ≤ (1+α)/2 by linarith) a (by positivity) (by linarith)
        have := (le_abs_self _).trans h2
        linarith
      have h5 : 16 * L + 1 ≤ x ^ (α - 1) := by
        have a := Real.rpow_le_rpow_of_nonpos hx0 hxK (show α - 1 ≤ 0 by linarith)
        rwa [hK, ← Real.rpow_mul (by linarith), one_div_mul_cancel (by linarith : α - 1 ≠ 0),
          Real.rpow_one] at a
      have h6 : x ^ α = x ^ (α - 1) * x := by
        conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hx0, Real.rpow_one]
      have := mul_le_mul_of_nonneg_right h5 hx0.le
      nlinarith
