import OMAStatements.S_mo_389433

open OMA.S_mo_389433
open Set

theorem OMA.solution : type_of% @OMA.S_mo_389433.main := by
  intro X _ C H γ L hγ x t ht
  let f : ℝ → ℝ := fun s => dist x (γ s) ^ 2
  have hcγ : ContinuousOn γ (Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro b hb r hr
    obtain ⟨ε, hε, hloc⟩ := hγ b hb
    have hL : 0 < |L| + 1 := by positivity
    refine ⟨min ε (r / (|L| + 1)), lt_min hε (div_pos hr hL), ?_⟩
    intro a ha hab
    rw [Real.dist_eq] at hab
    have h1 := lt_of_lt_of_le hab (min_le_left _ _)
    have h2 := lt_of_lt_of_le hab (min_le_right _ _)
    rw [hloc a ha b hb h1 (by simpa using hε)]
    have h3 := (lt_div_iff₀ hL).mp h2
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg (a-b))
    nlinarith [abs_nonneg (a-b)]
  have hcf : ContinuousOn f (Icc 0 1) := by
    exact ((Continuous.dist continuous_const continuous_id).comp_continuousOn hcγ).pow 2
  change f t ≥ (1-t)*f 0 + t*f 1 - C*t*(1-t)*L^2
  by_contra! hf
  let δ : ℝ := ((1-t)*f 0 + t*f 1 - C*t*(1-t)*L^2 - f t)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let g : ℝ → ℝ := fun s =>
    f s - ((1-s)*f 0 + s*f 1) + (C*L^2 + δ)*s*(1-s)
  have hcg : ContinuousOn g (Icc 0 1) := by
    dsimp [g]
    exact (hcf.sub (((continuousOn_const.sub continuousOn_id).mul
      continuousOn_const).add (continuousOn_id.mul continuousOn_const))).add
      ((continuousOn_const.mul continuousOn_id).mul
        (continuousOn_const.sub continuousOn_id))
  have htneg : g t < 0 := by
    have hbound : t*(1-t) ≤ 1 := by nlinarith [sq_nonneg t, ht.2]
    have hmul := mul_le_mul_of_nonneg_left hbound hδ.le
    have heq : g t = -2*δ + δ*(t*(1-t)) := by
      dsimp [g, δ]
      ring
    linarith
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, ht⟩ hcg
  have hmneg : g m < 0 := lt_of_le_of_lt (hmin ht) htneg
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  have hm0 : 0 < m := by
    rcases hm.1.eq_or_lt with he | hl
    · rw [← he, hg0] at hmneg
      linarith
    · exact hl
  have hm1 : m < 1 := by
    rcases hm.2.eq_or_lt with he | hl
    · rw [he, hg1] at hmneg
      linarith
    · exact hl
  obtain ⟨ε, hε, hloc⟩ := hγ m hm
  let d := min (ε/2) (min (m/2) ((1-m)/2))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hdε : d < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdm : d ≤ m/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd1 : d ≤ (1-m)/2 := le_trans (min_le_right _ _) (min_le_right _ _)
  let a := m-d
  let b := m+d
  have hab : 0 ≤ b-a := by dsimp [a,b]; linarith
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hb : b ∈ Icc (0:ℝ) 1 := ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  let p : ℝ → ℝ := fun s => a + s*(b-a)
  have hp : ∀ s ∈ Icc (0:ℝ) 1, p s ∈ Icc (0:ℝ) 1 ∧ |p s-m| < ε := by
    intro s hs
    have hl : a ≤ p s := by
      dsimp [p]
      linarith [mul_nonneg hs.1 hab]
    have hu : p s ≤ b := by
      dsimp [p]
      linarith [mul_le_mul_of_nonneg_right hs.2 hab]
    refine ⟨⟨ha.1.trans hl, hu.trans hb.2⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
    · dsimp [a] at hl
      linarith
    · dsimp [b] at hu
      linarith
  let σ : ℝ → X := fun s => γ (p s)
  have hp0 : p 0 = a := by simp [p]
  have hp1 : p 1 = b := by simp [p]
  have hpm : p (1/2) = m := by dsimp [p,a,b]; ring
  have hend : dist (σ 0) (σ 1) = L*(b-a) := by
    dsimp [σ]
    rw [hloc _ (hp _ (by norm_num)).1 _ (hp _ (by norm_num)).1
      (hp _ (by norm_num)).2 (hp _ (by norm_num)).2, hp0, hp1]
    rw [abs_of_nonpos (by linarith : a-b ≤ 0)]
    ring
  have hσ : IsMinGeodesic σ := by
    intro s hs s' hs'
    change dist (γ (p s)) (γ (p s')) = _
    rw [hloc _ (hp s hs).1 _ (hp s' hs').1 (hp s hs).2 (hp s' hs').2, hend]
    have he : p s - p s' = (s-s')*(b-a) := by dsimp [p]; ring
    rw [he, abs_mul, abs_of_nonneg hab]
    ring
  have hh := H x σ hσ (1/2) (by norm_num)
  rw [hend] at hh
  change f (p (1/2)) ≥ (1-1/2)*f (p 0) + (1/2)*f (p 1)
    - C*(1/2)*(1-1/2)*(L*(b-a))^2 at hh
  rw [hpm,hp0,hp1] at hh
  have he : g m - (g a + g b)/2 =
      f m - ((1-1/2)*f a + (1/2)*f b - C*(1/2)*(1-1/2)*(L*(b-a))^2)
      + δ*d^2 := by
    dsimp [g,a,b]
    ring
  have hpos : 0 < δ*d^2 := mul_pos hδ (sq_pos_of_pos hd)
  have hma : g m ≤ g a := hmin ha
  have hmb : g m ≤ g b := hmin hb
  linarith
