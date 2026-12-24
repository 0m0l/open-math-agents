import OMAStatements.S_mo_383901
import Mathlib

theorem mo383901_dir {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × ℝ → E) (U : Set (ℝ × ℝ)) (hU : IsOpen U) (h0 : ((0:ℝ), (0:ℝ)) ∈ U)
    (hd : DifferentiableAt ℝ F (0, 0)) (v : ℝ × ℝ)
    (hz : ∀ t : ℝ, (t • v) ∈ U → F (t • v) = 0) : fderiv ℝ F (0, 0) v = 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const v
  have h1 : HasDerivAt (fun t : ℝ => F (t • v)) (fderiv ℝ F (0, 0) v) 0 := by
    have : ((0:ℝ) • v) = ((0:ℝ), (0:ℝ)) := by rw [zero_smul]; rfl
    have hd' : HasFDerivAt F (fderiv ℝ F (0, 0)) ((0:ℝ) • v) := by rw [this]; exact hd.hasFDerivAt
    exact hd'.comp_hasDerivAt 0 hline
  have hev : (fun t : ℝ => F (t • v)) =ᶠ[nhds 0] fun _ => 0 := by
    have hc : Continuous fun t : ℝ => t • v := continuous_id.smul continuous_const
    have : (fun t : ℝ => t • v) ⁻¹' U ∈ nhds (0:ℝ) := by
      apply hc.continuousAt.preimage_mem_nhds
      show U ∈ nhds ((0:ℝ) • v)
      rw [zero_smul]
      exact hU.mem_nhds h0
    filter_upwards [this] with t ht
    exact hz t ht
  have h2 : HasDerivAt (fun t : ℝ => F (t • v)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:E)).congr_of_eventuallyEq hev
  exact h1.unique h2

theorem OMA.solution : type_of% @OMA.S_mo_383901.main := by
  let φ : (ℝ × ℝ) ≃ (ℝ × ℝ) :=
    { toFun := fun q => (q.1, q.2 * Real.exp q.1)
      invFun := fun q => (q.1, q.2 * Real.exp (-q.1))
      left_inv := fun q => by
        simp only [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      right_inv := fun q => by
        simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] }
  have hfix : ∀ q : ℝ × ℝ, φ q = q ↔ q.1 = 0 ∨ q.2 = 0 := by
    rintro ⟨x, y⟩
    show (x, y * Real.exp x) = (x, y) ↔ _
    simp only [Prod.mk.injEq, true_and]
    constructor
    · intro h
      by_cases hy : y = 0
      · exact Or.inr hy
      · left
        have : Real.exp x = 1 := by
          have := mul_left_cancel₀ hy (h.trans (mul_one y).symm)
          exact this
        simpa using this
    · rintro (h | h) <;> simp [h]
  refine ⟨φ, ?_, ?_, (0, 0), (hfix _).mpr (Or.inl rfl), fun c => ?_⟩
  · show ContDiff ℝ _ fun q : ℝ × ℝ => (q.1, q.2 * Real.exp q.1)
    fun_prop
  · show ContDiff ℝ _ fun q : ℝ × ℝ => (q.1, q.2 * Real.exp (-q.1))
    fun_prop
  rintro ⟨U, hU, h0, F, hF, hsurj, hSU⟩
  have hS : ∀ q ∈ U, (q.1 = 0 ∨ q.2 = 0) → F q = 0 := by
    intro q hq hq'
    have : q ∈ {q | φ q = q} ∩ U := ⟨(hfix q).mpr hq', hq⟩
    rw [hSU] at this
    exact this.2
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ h0
    have hm : ((ε / 2 : ℝ), (ε / 2 : ℝ)) ∈ U := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      simp
      rw [abs_of_pos hε]; linarith
    have : ((ε / 2 : ℝ), (ε / 2 : ℝ)) ∈ {q | φ q = q} ∩ U := by
      rw [hSU]; exact ⟨hm, Subsingleton.elim _ _⟩
    have h1 := ((hfix _).mp this.1)
    simp only at h1
    rcases h1 with h1 | h1 <;> linarith
  · have hd : DifferentiableAt ℝ F (0, 0) :=
      (hF.contDiffAt (hU.mem_nhds h0)).differentiableAt (by norm_num)
    have hcomp : ∀ w : ℝ × ℝ, (∀ t : ℝ, t • w ∈ U → (t • w).1 = 0 ∨ (t • w).2 = 0) →
        fderiv ℝ F (0, 0) w = 0 := fun w hw =>
      mo383901_dir F U hU h0 hd w (fun t ht => hS _ ht (hw t ht))
    have e1 := hcomp (1, 0) (fun t _ => Or.inr (by simp))
    have e2 := hcomp (0, 1) (fun t _ => Or.inl (by simp))
    have hD : fderiv ℝ F (0, 0) = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hv : v = v.1 • ((1:ℝ), (0:ℝ)) + v.2 • ((0:ℝ), (1:ℝ)) := by
        ext <;> simp
      rw [hv, map_add, map_smul, map_smul, e1, e2]
      simp
    obtain ⟨w, hw⟩ := hsurj (Pi.single ⟨0, hc⟩ 1)
    rw [hD] at hw
    have := congrFun hw ⟨0, hc⟩
    simp at this
