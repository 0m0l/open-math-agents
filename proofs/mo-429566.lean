import OMAStatements.S_mo_429566

open Set OMA.S_mo_429566
noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_429566.main := by
  intro m h g q₁ q₂ v₁ v₂ hm hh p₁ p₂ hp₁ hp₂ δ a b J
  have hp₁' : -(Real.pi/2) < p₁ ∧ p₁ < Real.pi/2 := hp₁
  have hp₂' : -(Real.pi/2) < p₂ ∧ p₂ < Real.pi/2 := hp₂
  have hJ : h * J = m * δ := by
    dsimp [J]
    field_simp
  have hd : 0 ≤ δ := le_max_left _ _
  have hjnon : 0 ≤ J := div_nonneg (mul_nonneg hm.le hd) hh.le
  change contactStep m h p₁ p₂ (a,b,J) ∧ _
  have hp : b ≤ a := by dsimp [a,b]; linarith [le_max_right (0 : ℝ) ((p₂-p₁)/2)]
  have hcomp : J * (a-b) = 0 := by
    by_cases ho : p₂ ≤ p₁
    · have he : δ = 0 := max_eq_left (by linarith)
      simp [J, he]
    · have he : δ = (p₂-p₁)/2 := max_eq_right (by linarith)
      have hab : a = b := by dsimp [a,b]; linarith
      simp [hab]
  refine ⟨⟨by rw [hJ]; dsimp [a]; ring,
    by rw [hJ]; dsimp [b]; ring, hp, hjnon, hcomp⟩, ?_, ?_⟩
  · rintro ⟨u,w,j⟩ ⟨hu, hw, hwle, hj, hc⟩
    have hdel : h * j / m = δ := by
      have ha : u-p₁ = h*j/m := (eq_div_iff hm.ne').2 (by simpa [mul_comm] using hu)
      have hb : w-p₂ = -(h*j/m) := by
        rw [← neg_div]
        exact (eq_div_iff hm.ne').2 (by simpa [mul_comm] using hw)
      by_cases ho : p₂ ≤ p₁
      · have hzero : δ = 0 := max_eq_left (by linarith)
        rcases mul_eq_zero.mp hc with h0 | h0
        · simp [h0, hzero]
        · have hn : 0 ≤ h*j/m := by positivity
          linarith
      · have he : δ = (p₂-p₁)/2 := max_eq_right (by linarith)
        rcases mul_eq_zero.mp hc with h0 | h0
        · simp [h0] at ha hb
          linarith
        · linarith
    have hj' : j = J := by
      have htemp : h*j/m = h*J/m := by rw [hdel, hJ, mul_div_cancel_left₀ _ hm.ne']
      exact mul_left_cancel₀ hh.ne' ((div_left_inj' hm.ne').mp htemp)
    subst j
    have hu' : u = a := by nlinarith [show m*(a-p₁)=m*δ by dsimp [a]; ring]
    have hw' : w = b := by nlinarith [show m*(b-p₂)=-(m*δ) by dsimp [b]; ring]
    simp [hu', hw']
  · have hmema : a ∈ angleChart := by
      by_cases ho : p₂ ≤ p₁
      · have he : δ = 0 := max_eq_left (by linarith)
        simpa [a, he] using hp₁
      · have he : δ = (p₂-p₁)/2 := max_eq_right (by linarith)
        constructor <;> dsimp [a] <;> linarith [hp₁'.1,hp₁'.2,hp₂'.1,hp₂'.2]
    have hmemb : b ∈ angleChart := by
      by_cases ho : p₂ ≤ p₁
      · have he : δ = 0 := max_eq_left (by linarith)
        simpa [b, he] using hp₂
      · have he : δ = (p₂-p₁)/2 := max_eq_right (by linarith)
        constructor <;> dsimp [b] <;> linarith [hp₁'.1,hp₁'.2,hp₂'.1,hp₂'.2]
    refine ⟨hmema, hmemb, Real.sin_le_sin_of_le_of_le_pi_div_two hmemb.1.le hmema.2.le hp,
      ?_, ?_, ?_, ?_, Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b, ?_⟩
    · rcases mul_eq_zero.mp hcomp with hzero | heq
      · simp [hzero]
      · simp [sub_eq_zero.mp heq]
    · apply (mul_left_cancel₀ hh.ne' : ∀ {b c : ℝ}, h*b = h*c → b = c)
      rw [hJ]
      dsimp [a, p₁, freePredictor, approachVelocity]
      field_simp
      <;> ring
    · apply (mul_left_cancel₀ hh.ne' : ∀ {b c : ℝ}, h*b = h*c → b = c)
      rw [mul_neg, hJ]
      dsimp [b, p₂, freePredictor, approachVelocity]
      field_simp
      <;> ring
    · intro q
      simpa only [Pi.neg_def, mul_neg, neg_neg] using ((Real.hasDerivAt_cos q).const_mul (m*g)).neg
    · intro u w huw
      unfold kineticDistance
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hzero : δ*(a-b) = 0 := by
        by_cases ho : p₂ ≤ p₁
        · simp [show δ = 0 from max_eq_left (by linarith)]
        · have he : δ = (p₂-p₁)/2 := max_eq_right (by linarith)
          have hab : a = b := by dsimp [a,b]; linarith
          simp [hab]
      have hed :
          (u-p₁)^2 + (w-p₂)^2 - ((a-p₁)^2 + (b-p₂)^2) =
            (u-a)^2 + (w-b)^2 + 2*δ*(u-w) := by
        have heaux : (u-p₁)^2 + (w-p₂)^2 - ((a-p₁)^2 + (b-p₂)^2) =
            (u-a)^2 + (w-b)^2 + 2*δ*(u-w) - 2*(δ*(a-b)) := by dsimp [a,b]; ring
        simpa [hzero] using heaux
      have : 0 ≤ (u-a)^2 + (w-b)^2 + 2*δ*(u-w) := by positivity
      linarith
