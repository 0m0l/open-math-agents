import OMAStatements.S_mo_56913

open OMA.S_mo_56913 Filter Topology

private abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
private abbrev S4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

private lemma s2_sq_sum (x : S2) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have hx : ‖x.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.2
  have hsq : ‖x.1‖ ^ 2 = 1 := by rw [hx]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq

private lemma s4_sq_sum (w : S4) :
    w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 + w.1 3 ^ 2 + w.1 4 ^ 2 = 1 := by
  have hw : ‖w.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using w.2
  have hsq : ‖w.1‖ ^ 2 = 1 := by rw [hw]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [Fin.sum_univ_five, Real.norm_eq_abs, sq_abs] using hsq

private lemma mem_s2_of_sq_sum (x : EuclideanSpace ℝ (Fin 3))
    (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h
  nlinarith [norm_nonneg x]

private lemma mem_s4_of_sq_sum (w : EuclideanSpace ℝ (Fin 5))
    (h : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 = 1) :
    w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Fin.sum_univ_five, Real.norm_eq_abs, sq_abs] using h
  nlinarith [norm_nonneg w]

private noncomputable def alpha (a b : ℝ) : ℝ :=
  Real.sqrt (1 - a * b / (a + b))

private lemma alpha_sq_ge_half {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    1 / 2 ≤ 1 - a * b / (a + b) := by
  by_cases h : a + b = 0
  · rw [h, div_zero, sub_zero]; norm_num
  · have hpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm h)
    rw [le_sub_comm, div_le_iff₀ hpos]
    nlinarith

private lemma alpha_pos {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 < alpha a b :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (alpha_sq_ge_half ha0 ha1 hb0 hb1))

private lemma alpha_sq {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    alpha a b ^ 2 = 1 - a * b / (a + b) :=
  Real.sq_sqrt (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (alpha_sq_ge_half ha0 ha1 hb0 hb1))

private noncomputable def phiRaw (p : S2 × S2) : S4 :=
  let a := p.1.1 0 ^ 2 + p.1.1 1 ^ 2
  let b := p.2.1 0 ^ 2 + p.2.1 1 ^ 2
  let α := alpha a b
  let v : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 ![α * p.1.1 0, α * p.1.1 1, α * p.2.1 0, α * p.2.1 1, p.1.1 2 * p.2.1 2]
  ⟨v, mem_s4_of_sq_sum v (by
    have hx := s2_sq_sum p.1
    have hy := s2_sq_sum p.2
    have ha0 : 0 ≤ a := by dsimp only [a]; positivity
    have ha1 : a ≤ 1 := by dsimp only [a]; nlinarith
    have hb0 : 0 ≤ b := by dsimp only [b]; positivity
    have hb1 : b ≤ 1 := by dsimp only [b]; nlinarith
    have hα2 : α ^ 2 = 1 - a * b / (a + b) := alpha_sq ha0 ha1 hb0 hb1
    change (α * p.1.1 0) ^ 2 + (α * p.1.1 1) ^ 2 + (α * p.2.1 0) ^ 2 +
      (α * p.2.1 1) ^ 2 + (p.1.1 2 * p.2.1 2) ^ 2 = 1
    have h1 : (α * p.1.1 0) ^ 2 + (α * p.1.1 1) ^ 2 + (α * p.2.1 0) ^ 2 +
        (α * p.2.1 1) ^ 2 = α ^ 2 * (a + b) := by dsimp only [a, b]; ring
    rw [h1, hα2]
    have hzz : (p.1.1 2 * p.2.1 2) ^ 2 = (1 - a) * (1 - b) := by
      dsimp only [a, b]; nlinarith
    rw [hzz]
    by_cases hs : a + b = 0
    · have ha_z : a = 0 := by linarith
      have hb_z : b = 0 := by linarith
      rw [ha_z, hb_z]; norm_num
    · field_simp [hs]
      ring)⟩

private lemma phiRaw_respects : ∀ p q : S2 × S2, diagonalOrbits.r p q → phiRaw p = phiRaw q := by
  intro p q h
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [phiRaw, alpha, h10, h11, h12, h20, h21, h22]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma continuous_phiRaw : Continuous phiRaw := by
  have hcoord : ∀ (k : Fin 3), Continuous (fun p : S2 × S2 => p.1.1 k) := fun k =>
    (EuclideanSpace.proj k).continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hcoord2 : ∀ (k : Fin 3), Continuous (fun p : S2 × S2 => p.2.1 k) := fun k =>
    (EuclideanSpace.proj k).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have ha_cont : Continuous (fun p : S2 × S2 => p.1.1 0 ^ 2 + p.1.1 1 ^ 2) :=
    ((hcoord 0).pow 2).add ((hcoord 1).pow 2)
  have hb_cont : Continuous (fun p : S2 × S2 => p.2.1 0 ^ 2 + p.2.1 1 ^ 2) :=
    ((hcoord2 0).pow 2).add ((hcoord2 1).pow 2)
  have hfrac_cont : Continuous (fun p : S2 × S2 =>
      (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) * (p.2.1 0 ^ 2 + p.2.1 1 ^ 2) /
      ((p.1.1 0 ^ 2 + p.1.1 1 ^ 2) + (p.2.1 0 ^ 2 + p.2.1 1 ^ 2))) := by
    rw [continuous_iff_continuousAt]
    intro p
    set a := fun q : S2 × S2 => q.1.1 0 ^ 2 + q.1.1 1 ^ 2
    set b := fun q : S2 × S2 => q.2.1 0 ^ 2 + q.2.1 1 ^ 2
    by_cases hs : a p + b p = 0
    · have ha0 : a p = 0 := by
        have : 0 ≤ a p := by dsimp only [a]; positivity
        have : 0 ≤ b p := by dsimp only [b]; positivity
        linarith
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hlim_a : Tendsto a (𝓝 p) (𝓝 0) := by
        rw [← ha0]; exact ha_cont.continuousAt
      have hev := hlim_a.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
      filter_upwards [hev] with q hq
      rw [Real.dist_eq, sub_zero] at hq
      change dist (a q * b q / (a q + b q)) (a p * b p / (a p + b p)) < ε
      rw [hs, div_zero, Real.dist_eq, sub_zero]
      have haq : 0 ≤ a q := by dsimp only [a]; positivity
      have hbq : 0 ≤ b q := by dsimp only [b]; positivity
      have hnn : 0 ≤ a q * b q / (a q + b q) := div_nonneg (mul_nonneg haq hbq) (by linarith)
      have hle : a q * b q / (a q + b q) ≤ a q := by
        by_cases hq0 : a q + b q = 0
        · rw [hq0, div_zero]; exact haq
        · rw [div_le_iff₀ (lt_of_le_of_ne (by linarith) (Ne.symm hq0))]
          nlinarith
      rw [abs_of_nonneg hnn]
      rw [abs_of_nonneg haq] at hq
      linarith
    · exact ((ha_cont.continuousAt.mul hb_cont.continuousAt).div
        (ha_cont.continuousAt.add hb_cont.continuousAt) hs)
  have halpha_cont : Continuous (fun p : S2 × S2 =>
      alpha (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) (p.2.1 0 ^ 2 + p.2.1 1 ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub hfrac_cont)
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact halpha_cont.mul (hcoord 0)
  · exact halpha_cont.mul (hcoord 1)
  · exact halpha_cont.mul (hcoord2 0)
  · exact halpha_cont.mul (hcoord2 1)
  · exact (hcoord 2).mul (hcoord2 2)

private noncomputable def phi : Quotient diagonalOrbits → S4 :=
  Quotient.lift phiRaw phiRaw_respects

private lemma phi_injective : Function.Injective phi := by
  intro q₁ q₂ hEq
  refine Quotient.inductionOn₂ q₁ q₂ (fun p₁ p₂ h => ?_) hEq
  have h0 : (phiRaw p₁).1 0 = (phiRaw p₂).1 0 := congr_arg (fun z : S4 => z.1 0) h
  have h1 : (phiRaw p₁).1 1 = (phiRaw p₂).1 1 := congr_arg (fun z : S4 => z.1 1) h
  have h2 : (phiRaw p₁).1 2 = (phiRaw p₂).1 2 := congr_arg (fun z : S4 => z.1 2) h
  have h3 : (phiRaw p₁).1 3 = (phiRaw p₂).1 3 := congr_arg (fun z : S4 => z.1 3) h
  have h4 : (phiRaw p₁).1 4 = (phiRaw p₂).1 4 := congr_arg (fun z : S4 => z.1 4) h
  set a₁ := p₁.1.1 0 ^ 2 + p₁.1.1 1 ^ 2
  set b₁ := p₁.2.1 0 ^ 2 + p₁.2.1 1 ^ 2
  set a₂ := p₂.1.1 0 ^ 2 + p₂.1.1 1 ^ 2
  set b₂ := p₂.2.1 0 ^ 2 + p₂.2.1 1 ^ 2
  set α₁ := alpha a₁ b₁
  set α₂ := alpha a₂ b₂
  have ha1_0 : 0 ≤ a₁ := by positivity
  have ha1_1 : a₁ ≤ 1 := by linarith [s2_sq_sum p₁.1, sq_nonneg (p₁.1.1 2)]
  have hb1_0 : 0 ≤ b₁ := by positivity
  have hb1_1 : b₁ ≤ 1 := by linarith [s2_sq_sum p₁.2, sq_nonneg (p₁.2.1 2)]
  have ha2_0 : 0 ≤ a₂ := by positivity
  have ha2_1 : a₂ ≤ 1 := by linarith [s2_sq_sum p₂.1, sq_nonneg (p₂.1.1 2)]
  have hb2_0 : 0 ≤ b₂ := by positivity
  have hb2_1 : b₂ ≤ 1 := by linarith [s2_sq_sum p₂.2, sq_nonneg (p₂.2.1 2)]
  have hα1_pos : 0 < α₁ := alpha_pos ha1_0 ha1_1 hb1_0 hb1_1
  have hα2_pos : 0 < α₂ := alpha_pos ha2_0 ha2_1 hb2_0 hb2_1
  have hα1_sq : α₁ ^ 2 = 1 - a₁ * b₁ / (a₁ + b₁) := alpha_sq ha1_0 ha1_1 hb1_0 hb1_1
  have hα2_sq : α₂ ^ 2 = 1 - a₂ * b₂ / (a₂ + b₂) := alpha_sq ha2_0 ha2_1 hb2_0 hb2_1
  have hα1_ge : 1 / 2 ≤ α₁ ^ 2 := hα1_sq ▸ alpha_sq_ge_half ha1_0 ha1_1 hb1_0 hb1_1
  have hα2_ge : 1 / 2 ≤ α₂ ^ 2 := hα2_sq ▸ alpha_sq_ge_half ha2_0 ha2_1 hb2_0 hb2_1
  change α₁ * p₁.1.1 0 = α₂ * p₂.1.1 0 at h0
  change α₁ * p₁.1.1 1 = α₂ * p₂.1.1 1 at h1
  change α₁ * p₁.2.1 0 = α₂ * p₂.2.1 0 at h2
  change α₁ * p₁.2.1 1 = α₂ * p₂.2.1 1 at h3
  change p₁.1.1 2 * p₁.2.1 2 = p₂.1.1 2 * p₂.2.1 2 at h4
  set P := α₁ ^ 2 * a₁
  set Q := α₁ ^ 2 * b₁
  have hP_eq : α₂ ^ 2 * a₂ = P := by
    dsimp only [P, a₁, a₂]
    linear_combination -((α₁ * p₁.1.1 0 + α₂ * p₂.1.1 0) * h0) -
      ((α₁ * p₁.1.1 1 + α₂ * p₂.1.1 1) * h1)
  have hQ_eq : α₂ ^ 2 * b₂ = Q := by
    dsimp only [Q, b₁, b₂]
    linear_combination -((α₁ * p₁.2.1 0 + α₂ * p₂.2.1 0) * h2) -
      ((α₁ * p₁.2.1 1 + α₂ * p₂.2.1 1) * h3)
  have hα_eq : α₁ = α₂ := by
    by_cases hPQ : P + Q = 0
    · have hP0 : P = 0 := by linarith [mul_nonneg (sq_nonneg α₁) ha1_0, mul_nonneg (sq_nonneg α₁) hb1_0]
      have hQ0 : Q = 0 := by linarith
      have ha1_z : a₁ = 0 := (mul_eq_zero.mp hP0).resolve_left (sq_pos_of_pos hα1_pos).ne'
      have hb1_z : b₁ = 0 := (mul_eq_zero.mp hQ0).resolve_left (sq_pos_of_pos hα1_pos).ne'
      have ha2_z : a₂ = 0 := (mul_eq_zero.mp (hP_eq.trans hP0)).resolve_left (sq_pos_of_pos hα2_pos).ne'
      have hb2_z : b₂ = 0 := (mul_eq_zero.mp (hQ_eq.trans hQ0)).resolve_left (sq_pos_of_pos hα2_pos).ne'
      dsimp only [α₁, α₂, alpha]; rw [ha1_z, hb1_z, ha2_z, hb2_z]
    · have hPQ_pos : 0 < P + Q := lt_of_le_of_ne (by positivity) (Ne.symm hPQ)
      have hab1_pos : 0 < a₁ + b₁ := by
        have h1' : α₁ ^ 2 * (a₁ + b₁) = P + Q := by dsimp only [P, Q]; ring
        exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hα1_pos)).mp (h1'.symm ▸ hPQ_pos)
      have hab2_pos : 0 < a₂ + b₂ := by
        have h2' : α₂ ^ 2 * (a₂ + b₂) = P + Q := by rw [mul_add, hP_eq, hQ_eq]
        exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hα2_pos)).mp (h2'.symm ▸ hPQ_pos)
      have hquad1 : (P + Q) * (α₁ ^ 2) ^ 2 - (P + Q) * α₁ ^ 2 + P * Q = 0 := by
        have h1' : α₁ ^ 2 * (a₁ + b₁) = a₁ + b₁ - a₁ * b₁ := by
          rw [hα1_sq]; field_simp [hab1_pos.ne']
        have hP1 : P = α₁ ^ 2 * a₁ := rfl
        have hQ1 : Q = α₁ ^ 2 * b₁ := rfl
        rw [hP1, hQ1]
        linear_combination α₁ ^ 4 * h1'
      have hquad2 : (P + Q) * (α₂ ^ 2) ^ 2 - (P + Q) * α₂ ^ 2 + P * Q = 0 := by
        have h2' : α₂ ^ 2 * (a₂ + b₂) = a₂ + b₂ - a₂ * b₂ := by
          rw [hα2_sq]; field_simp [hab2_pos.ne']
        rw [← hP_eq, ← hQ_eq]
        linear_combination α₂ ^ 4 * h2'
      have hdiff : (P + Q) * (α₁ ^ 2 - α₂ ^ 2) * (α₁ ^ 2 + α₂ ^ 2 - 1) = 0 := by
        linear_combination hquad1 - hquad2
      have hsq_eq : α₁ ^ 2 = α₂ ^ 2 := by
        rcases mul_eq_zero.mp hdiff with hleft | hsum1
        · rcases mul_eq_zero.mp hleft with h0' | hsub
          · exact absurd h0' hPQ
          · linarith
        · linarith
      have hfac : (α₁ - α₂) * (α₁ + α₂) = 0 := by linear_combination hsq_eq
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · linarith
      · linarith
  rw [hα_eq] at h0 h1 h2 h3
  have hu0 : p₁.1.1 0 = p₂.1.1 0 := mul_left_cancel₀ hα2_pos.ne' h0
  have hu1 : p₁.1.1 1 = p₂.1.1 1 := mul_left_cancel₀ hα2_pos.ne' h1
  have hv0 : p₁.2.1 0 = p₂.2.1 0 := mul_left_cancel₀ hα2_pos.ne' h2
  have hv1 : p₁.2.1 1 = p₂.2.1 1 := mul_left_cancel₀ hα2_pos.ne' h3
  have hz1_sq : p₁.1.1 2 ^ 2 = p₂.1.1 2 ^ 2 := by
    have hx1 := s2_sq_sum p₁.1; have hx2 := s2_sq_sum p₂.1
    rw [hu0, hu1] at hx1; linarith
  have hz2_sq : p₁.2.1 2 ^ 2 = p₂.2.1 2 ^ 2 := by
    have hy1 := s2_sq_sum p₁.2; have hy2 := s2_sq_sum p₂.2
    rw [hv0, hv1] at hy1; linarith
  have hz1_or : p₂.1.1 2 = p₁.1.1 2 ∨ p₂.1.1 2 = -p₁.1.1 2 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hz1_sq.symm
  have hz2_or : p₂.2.1 2 = p₁.2.1 2 ∨ p₂.2.1 2 = -p₁.2.1 2 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hz2_sq.symm
  have heq_case : p₂.1.1 2 = p₁.1.1 2 → p₂.2.1 2 = p₁.2.1 2 →
      (⟦p₁⟧ : Quotient diagonalOrbits) = ⟦p₂⟧ := fun hz1 hz2 => by
    have hp : p₁ = p₂ := by
      ext i
      · fin_cases i
        · exact hu0
        · exact hu1
        · exact hz1.symm
      · fin_cases i
        · exact hv0
        · exact hv1
        · exact hz2.symm
    rw [hp]
  have hrefl_case : p₂.1.1 2 = -p₁.1.1 2 → p₂.2.1 2 = -p₁.2.1 2 →
      (⟦p₁⟧ : Quotient diagonalOrbits) = ⟦p₂⟧ := fun hz1 hz2 =>
    Quotient.sound (Relation.EqvGen.rel p₁ p₂ ⟨⟨hu0.symm, hu1.symm, hz1⟩, ⟨hv0.symm, hv1.symm, hz2⟩⟩)
  rcases hz1_or with hz1 | hz1 <;> rcases hz2_or with hz2 | hz2
  · exact heq_case hz1 hz2
  · by_cases h1z : p₁.1.1 2 = 0
    · exact hrefl_case (by linarith) hz2
    · by_cases h2z : p₁.2.1 2 = 0
      · exact heq_case hz1 (by linarith)
      · rw [hz1, hz2] at h4; exfalso; exact mul_ne_zero h1z h2z (by linarith)
  · by_cases h1z : p₁.1.1 2 = 0
    · exact heq_case (by linarith) hz2
    · by_cases h2z : p₁.2.1 2 = 0
      · exact hrefl_case hz1 (by linarith)
      · rw [hz1, hz2] at h4; exfalso; exact mul_ne_zero h1z h2z (by linarith)
  · exact hrefl_case hz1 hz2

private lemma surj_le_r {P Q D : ℝ} (hP : 0 ≤ P)
    (hPQ : 0 < P + Q) (hPQ1 : P + Q ≤ 1) (hD_nn : 0 ≤ D)
    (hD_sq : D ^ 2 = 1 - 4 * P * Q / (P + Q)) : P ≤ (1 + D) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  by_cases h2P : 2 * P ≤ 1
  · linarith
  · have hsq_le : (2 * P - 1) ^ 2 ≤ D ^ 2 := by
      rw [hD_sq]
      have hmul : (2 * P - 1) ^ 2 * (P + Q) ≤ (P + Q) - 4 * P * Q := by
        nlinarith [sq_nonneg (P - Q), mul_nonneg (sub_nonneg.mpr hPQ1) hP]
      have hdiv : (2 * P - 1) ^ 2 ≤ ((P + Q) - 4 * P * Q) / (P + Q) :=
        (le_div_iff₀ hPQ).mpr hmul
      have hrhs : ((P + Q) - 4 * P * Q) / (P + Q) = 1 - 4 * P * Q / (P + Q) := by
        rw [sub_div, div_self hPQ.ne']
      linarith
    nlinarith

private lemma phi_surjective : Function.Surjective phi := fun w => by
    set p0 := w.1 0
    set p1 := w.1 1
    set q0 := w.1 2
    set q1 := w.1 3
    set t := w.1 4
    have hw := s4_sq_sum w
    set P := p0 ^ 2 + p1 ^ 2
    set Q := q0 ^ 2 + q1 ^ 2
    have hP_nn : 0 ≤ P := by positivity
    have hQ_nn : 0 ≤ Q := by positivity
    have hPQt : P + Q + t ^ 2 = 1 := by dsimp only [P, Q]; linarith
    by_cases hPQ : P + Q = 0
    · have hP0 : P = 0 := by linarith
      have hQ0 : Q = 0 := by linarith
      have hp0 : p0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg p0, sq_nonneg p1, show p0 ^ 2 + p1 ^ 2 = 0 from hP0])
      have hp1 : p1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg p0, sq_nonneg p1, show p0 ^ 2 + p1 ^ 2 = 0 from hP0])
      have hq0 : q0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg q0, sq_nonneg q1, show q0 ^ 2 + q1 ^ 2 = 0 from hQ0])
      have hq1 : q1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg q0, sq_nonneg q1, show q0 ^ 2 + q1 ^ 2 = 0 from hQ0])
      have ht2 : t ^ 2 = 1 := by linarith
      let x : S2 := ⟨WithLp.toLp 2 ![0, 0, 1], mem_s2_of_sq_sum _ (by simp)⟩
      let y : S2 := ⟨WithLp.toLp 2 ![0, 0, t], mem_s2_of_sq_sum _ (by simp [ht2])⟩
      refine ⟨⟦(x, y)⟧, ?_⟩
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [phi, phiRaw, x, y, hp0, hp1, hq0, hq1, p0, p1, q0, q1, t]
    · have hPQ_pos : 0 < P + Q := lt_of_le_of_ne (by linarith) (Ne.symm hPQ)
      have hPQ_le1 : P + Q ≤ 1 := by linarith [sq_nonneg t]
      have hdisc_nn : 0 ≤ 1 - 4 * P * Q / (P + Q) := by
        rw [sub_nonneg, div_le_one hPQ_pos]
        have h1 : 4 * P * Q ≤ (P + Q) ^ 2 := by nlinarith [sq_nonneg (P - Q)]
        nlinarith
      let D : ℝ := Real.sqrt (1 - 4 * P * Q / (P + Q))
      have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
      have hD_sq : D ^ 2 = 1 - 4 * P * Q / (P + Q) := Real.sq_sqrt hdisc_nn
      have hD_le1 : D ≤ 1 := by
        have hpos : 0 ≤ 4 * P * Q / (P + Q) := by positivity
        have hsq : D ^ 2 ≤ 1 ^ 2 := by linarith [hD_sq, hpos]
        nlinarith
      let r : ℝ := (1 + D) / 2
      have hr_ge : 1 / 2 ≤ r := by dsimp only [r]; linarith
      have hr_le : r ≤ 1 := by dsimp only [r]; linarith
      have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_ge
      let α : ℝ := Real.sqrt r
      have hα_pos : 0 < α := Real.sqrt_pos.mpr hr_pos
      have hα_sq : α ^ 2 = r := Real.sq_sqrt hr_pos.le
      have hquad : (P + Q) * r ^ 2 - (P + Q) * r + P * Q = 0 := by
        have h1 : r ^ 2 - r = -(P * Q / (P + Q)) := by
          dsimp only [r]
          linear_combination (1 / 4 : ℝ) * hD_sq
        have h2 : (P + Q) * (r ^ 2 - r) = -(P * Q) := by
          rw [h1, mul_neg, mul_div_cancel₀ _ hPQ_pos.ne']
        linarith
      let a : ℝ := P / r
      let b : ℝ := Q / r
      have ha_nn : 0 ≤ a := div_nonneg hP_nn hr_pos.le
      have hb_nn : 0 ≤ b := div_nonneg hQ_nn hr_pos.le
      have ha_le1 : a ≤ 1 :=
        (div_le_one hr_pos).mpr (surj_le_r hP_nn hPQ_pos hPQ_le1 hD_nn hD_sq)
      have hb_le1 : b ≤ 1 := by
        have hD_sq' : D ^ 2 = 1 - 4 * Q * P / (Q + P) := by
          rw [hD_sq, mul_right_comm 4 P Q, add_comm P Q]
        exact (div_le_one hr_pos).mpr (surj_le_r hQ_nn (by linarith) (by linarith) hD_nn hD_sq')
      have hab_eq : a + b - a * b = P + Q := by
        dsimp only [a, b]
        field_simp [hr_pos.ne']
        linear_combination -hquad
      have hab_pos : 0 < a + b := by
        dsimp only [a, b]; rw [← add_div]; exact div_pos hPQ_pos hr_pos
      have halpha_ab : alpha a b = α := by
        have hsq : alpha a b ^ 2 = α ^ 2 := by
          rw [alpha_sq ha_nn ha_le1 hb_nn hb_le1, hα_sq]
          have h1 : a + b = (P + Q) / r := by dsimp only [a, b]; ring
          have h2 : a * b = P * Q / r ^ 2 := by dsimp only [a, b]; ring
          rw [h1, h2]
          field_simp [hr_pos.ne', hPQ_pos.ne']
          linear_combination -hquad
        nlinarith [alpha_pos ha_nn ha_le1 hb_nn hb_le1, hα_pos]
      let z1 : ℝ := Real.sqrt (1 - a)
      let z2 : ℝ := (if 0 ≤ t then 1 else -1) * Real.sqrt (1 - b)
      have hz1_sq : z1 ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
      have hz2_sq : z2 ^ 2 = 1 - b := by
        dsimp only [z2]
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        split_ifs <;> ring
      have hz1z2 : z1 * z2 = t := by
        have hprod_sq : (z1 * z2) ^ 2 = t ^ 2 := by
          rw [mul_pow, hz1_sq, hz2_sq]
          linarith [hab_eq, hPQt]
        have hsqrt_nn : 0 ≤ Real.sqrt (1 - a) * Real.sqrt (1 - b) := by positivity
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hpos | hneg
        · exact hpos
        · dsimp only [z1, z2] at hneg ⊢
          split_ifs at hneg ⊢ with ht0
          · have : 0 ≤ Real.sqrt (1 - a) * (1 * Real.sqrt (1 - b)) := by linarith
            linarith
          · push Not at ht0
            have : Real.sqrt (1 - a) * (-1 * Real.sqrt (1 - b)) ≤ 0 := by linarith
            linarith
      let x : S2 := ⟨WithLp.toLp 2 ![p0 / α, p1 / α, z1], mem_s2_of_sq_sum _ (by
        change (p0 / α) ^ 2 + (p1 / α) ^ 2 + z1 ^ 2 = 1
        rw [hz1_sq]
        dsimp only [a, P]
        rw [← hα_sq]
        field_simp [hα_pos.ne']
        ring)⟩
      let y : S2 := ⟨WithLp.toLp 2 ![q0 / α, q1 / α, z2], mem_s2_of_sq_sum _ (by
        change (q0 / α) ^ 2 + (q1 / α) ^ 2 + z2 ^ 2 = 1
        rw [hz2_sq]
        dsimp only [b, Q]
        rw [← hα_sq]
        field_simp [hα_pos.ne']
        ring)⟩
      refine ⟨⟦(x, y)⟧, ?_⟩
      have ha_x : x.1 0 ^ 2 + x.1 1 ^ 2 = a := by
        change (p0 / α) ^ 2 + (p1 / α) ^ 2 = P / r
        rw [← hα_sq]; dsimp only [P]; field_simp [hα_pos.ne']
      have hb_y : y.1 0 ^ 2 + y.1 1 ^ 2 = b := by
        change (q0 / α) ^ 2 + (q1 / α) ^ 2 = Q / r
        rw [← hα_sq]; dsimp only [Q]; field_simp [hα_pos.ne']
      apply Subtype.ext
      ext i
      fin_cases i
      · change alpha (x.1 0 ^ 2 + x.1 1 ^ 2) (y.1 0 ^ 2 + y.1 1 ^ 2) * (p0 / α) = p0
        rw [ha_x, hb_y, halpha_ab, mul_div_cancel₀ _ hα_pos.ne']
      · change alpha (x.1 0 ^ 2 + x.1 1 ^ 2) (y.1 0 ^ 2 + y.1 1 ^ 2) * (p1 / α) = p1
        rw [ha_x, hb_y, halpha_ab, mul_div_cancel₀ _ hα_pos.ne']
      · change alpha (x.1 0 ^ 2 + x.1 1 ^ 2) (y.1 0 ^ 2 + y.1 1 ^ 2) * (q0 / α) = q0
        rw [ha_x, hb_y, halpha_ab, mul_div_cancel₀ _ hα_pos.ne']
      · change alpha (x.1 0 ^ 2 + x.1 1 ^ 2) (y.1 0 ^ 2 + y.1 1 ^ 2) * (q1 / α) = q1
        rw [ha_x, hb_y, halpha_ab, mul_div_cancel₀ _ hα_pos.ne']
      · change z1 * z2 = t
        exact hz1z2

theorem OMA.solution : type_of% @OMA.S_mo_56913.main := by
  have hcont : Continuous phi := continuous_phiRaw.quotient_lift phiRaw_respects
  have : CompactSpace (Quotient diagonalOrbits) := Quotient.compactSpace
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective phi ⟨phi_injective, phi_surjective⟩)⟩
