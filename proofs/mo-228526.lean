import OMAStatements.S_mo_228526

open OMA.S_mo_228526

theorem loop_lift {G E : Type} [Group G] [Group E] (ι : Circle →* E)
    (s : G → E) (θ : G → G → Circle)
    (hθ : ∀ g h, s g * s h = ι (θ g h) * s (g * h)) :
    ∀ (l : List G) (P : G),
      s P * (l.map s).prod = ι (loopInt θ P l) * s (P * l.prod) := by
  intro l
  induction l with
  | nil => intro P; simp [loopInt]
  | cons g l ih =>
    intro P
    have h1 : s P * ((g :: l).map s).prod = (s P * s g) * (l.map s).prod := by
      simp [mul_assoc]
    rw [h1, hθ P g, mul_assoc, ih (P * g)]
    simp only [loopInt, map_mul, List.prod_cons, mul_assoc]

theorem gauge_loop {G : Type} [Group G] (θ : G → G → Circle) (ρ : G → Circle) :
    ∀ (l : List G) (P : G),
      loopInt (OMA.S_mo_228526.gauge θ ρ) P l = loopInt θ P l * ρ P * (l.map ρ).prod * (ρ (P * l.prod))⁻¹ := by
  intro l
  induction l with
  | nil => intro P; simp [loopInt]
  | cons g l ih =>
    intro P
    have e : P * (g :: l).prod = P * g * l.prod := by simp [mul_assoc]
    rw [e]
    simp only [loopInt, ih (P * g), OMA.S_mo_228526.gauge, List.map_cons, List.prod_cons]
    simp [mul_assoc, mul_comm, mul_left_comm]

theorem gauge_loop1 {G : Type} [Group G] (θ : G → G → Circle) (ρ : G → Circle)
    (l : List G) (hl : l.prod = 1) :
    loopInt (OMA.S_mo_228526.gauge θ ρ) 1 l = loopInt θ 1 l * (l.map ρ).prod := by
  rw [gauge_loop, hl]
  simp [mul_comm, mul_left_comm]

theorem OMA.solution : type_of% @OMA.S_mo_228526.main := by
  intro G E _ _ π _hπ ι _hι _hker hcent s _hs θ hθ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    have h := loop_lift ι s θ hθ l 1
    simp only [hl, mul_one] at h
    rw [hcent] at h
    exact (mul_left_cancel h)
  · intro g h hgh
    have h1 : s g * s h = ι (θ g h * (θ h g)⁻¹) * (s h * s g) := by
      rw [hθ g h, hθ h g, hgh, map_mul, map_inv]
      simp only [mul_assoc]
      rw [inv_mul_cancel_left]
    rw [h1]
    simp [mul_assoc]
  · intro ρ
    refine ⟨?_, fun l hl => ?_⟩
    · intro g h
      have e1 : (ι (ρ g) * s g) * (ι (ρ h) * s h) = ι (ρ g) * ι (ρ h) * (s g * s h) := by
        rw [mul_assoc, ← mul_assoc (s g), ← hcent (ρ h) (s g), mul_assoc, ← mul_assoc]
      rw [e1, hθ g h]
      have e2 : OMA.S_mo_228526.gauge θ ρ g h * ρ (g * h) = ρ g * ρ h * θ g h := by
        unfold OMA.S_mo_228526.gauge
        rw [inv_mul_cancel_right]
        ac_rfl
      have key : ι (OMA.S_mo_228526.gauge θ ρ g h) * ι (ρ (g * h)) = ι (ρ g * ρ h * θ g h) := by
        rw [← map_mul, e2]
      rw [← mul_assoc (ι (OMA.S_mo_228526.gauge θ ρ g h)), key]
      simp [mul_assoc]
    · exact gauge_loop1 θ ρ l hl
  · intro g h hgh
    have hl : ([g, h, g⁻¹, h⁻¹] : List G).prod = 1 := by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [← mul_assoc g h, hgh]
      simp [mul_assoc]
    refine ⟨fun _ => Circle.exp (Real.pi / 4), ?_⟩
    rw [gauge_loop1 θ _ _ hl]
    intro heq
    have h2 : ((([g, h, g⁻¹, h⁻¹] : List G).map (fun _ => Circle.exp (Real.pi / 4))).prod) = 1 := by
      simpa using heq
    apply Circle.exp_pi_ne_one
    have h3 : Circle.exp (((4 : ℕ) : ℝ) * (Real.pi / 4)) = Circle.exp (Real.pi / 4) ^ 4 :=
      Circle.exp_natCast_mul _ _
    have h4 : ((4 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi := by push_cast; ring
    rw [h4] at h3
    rw [h3]
    simpa [pow_succ, mul_assoc] using h2
