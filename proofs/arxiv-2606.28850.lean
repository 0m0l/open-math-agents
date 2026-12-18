import OMAStatements.S_arxiv_2606_28850

open OMA.S_arxiv_2606_28850

lemma OMA.aux_split (p k : ℝ) (hk : 0 < k) : k ^ p = k ^ (2:ℕ) * k ^ (p - 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hk]; norm_num

lemma OMA.aux_small (p t : ℝ) (hp : 4 ≤ p) (ht : 0 < t) (ht1 : t ≤ 1) : t ^ p ≤ t ^ (4:ℕ) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num; linarith)

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28850.main := by
  intro ω c b p hb hp hcase
  intro a
  have ha : 0 ≤ a := by rcases hcase with h | ⟨h, -⟩ <;> simp only [a] <;> linarith
  set β := 2 * b / (p + 2) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hcont : Continuous (fun t => turning a b c p t) := by
    unfold turning
    have := Real.continuous_rpow_const (q := p) (by linarith)
    fun_prop
  -- uniqueness
  have huniq : ∀ k1 k2, 0 < k1 → 0 < k2 → turning a b c p k1 = 0 → turning a b c p k2 = 0 → k1 < k2 → False := by
    intro k1 k2 h1 h2 e1 e2 hlt
    unfold turning at e1 e2
    rw [OMA.aux_split p k1 h1] at e1
    rw [OMA.aux_split p k2 h2] at e2
    have hq : k1 ^ (p - 2) ≤ k2 ^ (p - 2) :=
      Real.rpow_le_rpow h1.le hlt.le (by linarith)
    set q1 := k1 ^ (p - 2)
    set q2 := k2 ^ (p - 2)
    set u1 := k1 ^ (2:ℕ) with hu1
    set u2 := k2 ^ (2:ℕ) with hu2
    have hu : u1 < u2 := by rw [hu1, hu2]; nlinarith
    have u1p : 0 < u1 := by positivity
    have e1' : -a - c/4*u1 + u1^2/16 + β * (u1 * q1) = 0 := by
      rw [← e1, hu1]; ring
    have e2' : -a - c/4*u2 + u2^2/16 + β * (u2 * q2) = 0 := by
      rw [← e2, hu2]; ring
    have key : a * (u2 - u1) + u1*u2*(u2-u1)/16 + β*u1*u2*(q2-q1) = 0 := by
      linear_combination u1 * e2' - u2 * e1'
    have t1 : 0 ≤ a * (u2 - u1) := mul_nonneg ha (by linarith)
    have t2 : 0 < u1*u2*(u2-u1) := by
      have := mul_pos u1p (by linarith : (0:ℝ) < u2); exact mul_pos this (by linarith)
    have t3 : 0 ≤ β*u1*u2*(q2-q1) := by
      have := mul_nonneg (mul_nonneg hβ0 u1p.le) (by linarith : (0:ℝ) ≤ u2)
      exact mul_nonneg this (by linarith)
    linarith
  refine ⟨?_, ?_⟩
  · -- existence
    obtain ⟨t1, ht1, ht11, hneg⟩ : ∃ t1, 0 < t1 ∧ t1 ≤ 1 ∧ turning a b c p t1 < 0 := by
      have hbound : ∀ t, 0 < t → t ≤ 1 → turning a b c p t ≤ -a - c/4*t^2 + (1/16 + β) * t^4 := by
        intro t ht ht1
        unfold turning
        have := OMA.aux_small p t hp ht ht1
        have := mul_le_mul_of_nonneg_left this hβ0
        rw [← hβ]; nlinarith
      rcases hcase with h | ⟨h, -, hc⟩
      · have ha' : 0 < a := h
        set K := |c|/4 + 1/16 + β
        have hK : 0 < K := by positivity
        refine ⟨min 1 (a / (2*K)), by positivity, min_le_left _ _, ?_⟩
        set t := min 1 (a / (2*K))
        have tp : 0 < t := by positivity
        have t1 : t ≤ 1 := min_le_left _ _
        have t2 : t ≤ a / (2*K) := min_le_right _ _
        have tK : t * K ≤ a / 2 := by
          rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*K)] at t2; nlinarith
        refine lt_of_le_of_lt (hbound t tp t1) ?_
        have hsq : t^2 ≤ t := by nlinarith
        have h4 : t^4 ≤ t := by nlinarith [pow_le_one₀ tp.le t1 (n := 3)]
        have hc' : -c/4*t^2 ≤ |c|/4 * t := by
          have := neg_abs_le c
          have : 0 ≤ t^2 := by positivity
          nlinarith [abs_nonneg c]
        have : (1/16 + β) * t^4 ≤ (1/16 + β) * t := mul_le_mul_of_nonneg_left h4 (by positivity)
        have hKe : t * K = |c|/4 * t + (1/16 + β) * t := by simp only [K]; ring
        linarith
      · have ha0 : a = 0 := h
        set L := 1/16 + β
        have hL : 0 < L := by positivity
        set s := min 1 (c / (8*L))
        have sp : 0 < s := by positivity
        have s1 : s ≤ 1 := min_le_left _ _
        have s2 : s ≤ c / (8*L) := min_le_right _ _
        have sL : s * L ≤ c / 8 := by
          rw [le_div_iff₀ (by positivity : (0:ℝ) < 8*L)] at s2; nlinarith
        refine ⟨Real.sqrt s, Real.sqrt_pos.2 sp, Real.sqrt_le_one.mpr s1, ?_⟩
        refine lt_of_le_of_lt (hbound _ (Real.sqrt_pos.2 sp) (Real.sqrt_le_one.mpr s1)) ?_
        have e2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt sp.le
        have e4 : Real.sqrt s ^ 4 = s^2 := by
          rw [show Real.sqrt s ^ 4 = (Real.sqrt s ^ 2) ^ 2 by ring, e2]
        rw [e2, e4, ha0]
        nlinarith
    obtain ⟨t2, ht2, hpos⟩ : ∃ t2, 1 ≤ t2 ∧ 0 < turning a b c p t2 := by
      set T := 2 * (1 + |c| + a)
      have hc0 := abs_nonneg c
      have T2 : 2 ≤ T := by simp only [T]; linarith
      refine ⟨T, by linarith, ?_⟩
      unfold turning
      have hP : 0 ≤ β * T ^ p := mul_nonneg hβ0 (Real.rpow_nonneg (by linarith) _)
      rw [← hβ]
      have hc' : c/4*T^2 ≤ |c|/4 * T^2 := by
        have : 0 ≤ T^2 := by positivity
        have := mul_le_mul_of_nonneg_right (le_abs_self c) this
        linarith
      have hT2 : T^2 ≥ 4 * (1 + |c| + a)^2 := by simp only [T]; nlinarith
      have hm : (1 + |c| + a)^2 ≥ 1 + |c| + a := by nlinarith
      have h4 : T^4/16 ≥ T^2 * (1 + |c| + a) / 4 := by
        have : T^4 = T^2 * T^2 := by ring
        rw [this]; nlinarith [sq_nonneg T]
      nlinarith
    obtain ⟨k, hk, hk0⟩ := intermediate_value_Icc (by linarith : t1 ≤ t2) hcont.continuousOn
      ⟨hneg.le, hpos.le⟩
    refine ⟨k, ⟨by linarith [hk.1], hk0⟩, ?_⟩
    rintro y ⟨hy, hy0⟩
    rcases lt_trichotomy y k with h | h | h
    · exact (huniq y k hy (by linarith [hk.1]) hy0 hk0 h).elim
    · exact h
    · exact (huniq k y (by linarith [hk.1]) hy hk0 hy0 h).elim
  · intro k hk e
    unfold turning at e
    unfold reaction
    have hP : 0 ≤ k ^ p := Real.rpow_nonneg hk.le _
    rw [Real.rpow_add_one hk.ne']
    have hX : 2 * (β * k ^ p) ≤ b * k ^ p := by
      rw [hβ]
      have : 2 * (2 * b / (p + 2)) ≤ b := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
      nlinarith
    have : 0 < -a - c / 2 * k ^ 2 + 3 / 16 * k ^ 4 + b * k ^ p := by
      have : 0 < k ^ 4 := by positivity
      nlinarith
    have := mul_pos hk this
    nlinarith
