import OMAStatements.S_arxiv_2501_05437

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437.main := by
  intro f f' ν a hν hder hlim
  have hν1 : 0 < ν - 1 := by linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = |a| + 1 := ⟨_, rfl⟩
  have hCpos : 0 < C := by rw [hC]; positivity
  have hbd : ∀ᶠ t in atTop, |t ^ ν * f' t| < C := by
    have h1 : Tendsto (fun t => |t ^ ν * f' t|) atTop (𝓝 |a|) := hlim.abs
    exact h1.eventually (gt_mem_nhds (by rw [hC]; linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((hder.and hbd).and (eventually_ge_atTop (1 : ℝ)))
  have hTd : ∀ t, T ≤ t → HasDerivAt f (f' t) t := fun t ht => (hT t ht).1.1
  have hTpos : ∀ t, T ≤ t → 0 < t := fun t ht => by linarith [(hT t ht).2]
  have hTb : ∀ t, T ≤ t → |f' t| ≤ C * t ^ (-ν) := by
    intro t ht
    have h1 := (hT t ht).1.2
    have ht0 := hTpos t ht
    have hp : 0 < t ^ ν := Real.rpow_pos_of_pos ht0 ν
    rw [abs_mul, abs_of_pos hp] at h1
    rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ hp]
    linarith [mul_comm (t ^ ν) |f' t|]
  -- p and its derivative
  have hp' : ∀ t, T ≤ t → HasDerivAt (fun x : ℝ => C / (ν - 1) * x ^ (1 - ν))
      (-(C * t ^ (-ν))) t := by
    intro t ht
    have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := 1 - ν) (Or.inl (hTpos t ht).ne')).const_mul
      (C / (ν - 1))
    have e : (1 - ν - 1 : ℝ) = -ν := by ring
    rw [e] at h1
    refine h1.congr_deriv ?_
    field_simp
    ring
  have hppos : ∀ t, T ≤ t → 0 ≤ C / (ν - 1) * t ^ (1 - ν) := by
    intro t ht
    have := Real.rpow_pos_of_pos (hTpos t ht) (1 - ν)
    positivity
  have hmono : MonotoneOn (fun x => f x - C / (ν - 1) * x ^ (1 - ν)) (Set.Ici T) := by
    have hd : ∀ t, T ≤ t → HasDerivAt (fun x => f x - C / (ν - 1) * x ^ (1 - ν))
        (f' t - -(C * t ^ (-ν))) t := fun t ht => (hTd t ht).sub (hp' t ht)
    apply monotoneOn_of_deriv_nonneg (convex_Ici T)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : T ≤ t := interior_subset ht
      rw [(hd t ht').deriv]
      have := abs_le.mp (hTb t ht')
      linarith [this.1]
  have hanti : AntitoneOn (fun x => f x + C / (ν - 1) * x ^ (1 - ν)) (Set.Ici T) := by
    have hd : ∀ t, T ≤ t → HasDerivAt (fun x => f x + C / (ν - 1) * x ^ (1 - ν))
        (f' t + -(C * t ^ (-ν))) t := fun t ht => (hTd t ht).add (hp' t ht)
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : T ≤ t := interior_subset ht
      rw [(hd t ht').deriv]
      have := abs_le.mp (hTb t ht')
      linarith [this.2]
  have hm2 : Monotone (fun x => f (max x T) - C / (ν - 1) * (max x T) ^ (1 - ν)) := by
    intro x y hxy
    exact hmono (Set.mem_Ici.mpr (le_max_right x T)) (Set.mem_Ici.mpr (le_max_right y T))
      (max_le_max hxy le_rfl)
  have hbdd : BddAbove (Set.range (fun x => f (max x T) - C / (ν - 1) * (max x T) ^ (1 - ν))) := by
    refine ⟨f T + C / (ν - 1) * T ^ (1 - ν), ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : T ≤ max x T := le_max_right x T
    have h1 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    have h2 := hppos _ hx
    simp only at h1 ⊢
    linarith
  have hconv := tendsto_atTop_ciSup hm2 hbdd
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ⨆ x, (f (max x T) - C / (ν - 1) * (max x T) ^ (1 - ν)) := ⟨_, rfl⟩
  rw [← hL] at hconv
  have hpow0 : Tendsto (fun x : ℝ => x ^ (1 - ν)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop hν1
    have e : (-(ν - 1) : ℝ) = 1 - ν := by ring
    rwa [e] at this
  have hp0 : Tendsto (fun x : ℝ => C / (ν - 1) * x ^ (1 - ν)) atTop (𝓝 0) := by
    simpa using hpow0.const_mul (C / (ν - 1))
  have hfL : Tendsto f atTop (𝓝 L) := by
    have h1 := hconv.add hp0
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop T] with x hx
    rw [max_eq_left hx]
    ring
  refine ⟨L, hfL, ?_⟩
  have hF0 : Tendsto (fun x => f x - L) atTop (𝓝 0) := by
    simpa using hfL.sub_const L
  have hFd : ∀ᶠ x in atTop, HasDerivAt (fun x => f x - L) (f' x) x := by
    filter_upwards [eventually_ge_atTop T] with x hx
    exact (hTd x hx).sub_const L
  have hgd : ∀ᶠ x in atTop, HasDerivAt (fun x : ℝ => x ^ (1 - ν)) ((1 - ν) * x ^ (-ν)) x := by
    filter_upwards [eventually_ge_atTop T] with x hx
    have h1 := Real.hasDerivAt_rpow_const (x := x) (p := 1 - ν) (Or.inl (hTpos x hx).ne')
    have e : (1 - ν - 1 : ℝ) = -ν := by ring
    rwa [e] at h1
  have hg0 : ∀ᶠ x in atTop, (1 - ν) * x ^ (-ν) ≠ 0 := by
    filter_upwards [eventually_ge_atTop T] with x hx
    have := Real.rpow_pos_of_pos (hTpos x hx) (-ν)
    have h2 : (1 - ν) ≠ 0 := by linarith
    positivity
  have hdiv : Tendsto (fun x => f' x / ((1 - ν) * x ^ (-ν))) atTop (𝓝 (a / (1 - ν))) := by
    have h1 := hlim.div_const (1 - ν)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop T] with x hx
    have hx0 := hTpos x hx
    have hp : 0 < x ^ ν := Real.rpow_pos_of_pos hx0 ν
    have h2 : (1 - ν) ≠ 0 := by linarith
    rw [Real.rpow_neg hx0.le]
    field_simp
  have key := HasDerivAt.lhopital_zero_atTop hFd hgd hg0 hF0 hpow0 hdiv
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop T] with x hx
  have hx0 := hTpos x hx
  have e : (1 - ν : ℝ) = -(ν - 1) := by ring
  rw [e, Real.rpow_neg hx0.le]
  have hp : 0 < x ^ (ν - 1) := Real.rpow_pos_of_pos hx0 _
  field_simp
