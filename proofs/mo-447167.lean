import OMAStatements.S_mo_447167

open Filter OMA.S_mo_447167
open scoped Topology

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_447167.main := by
  intro c p q hp hq
  by_contra hne
  let L (t : ℝ) := p + t • (q - p)
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hL₀ : L 0 = p := by simp [L]
  have hL₁ : L 1 = q := by simp [L, add_sub_cancel]
  have hLin : Function.Injective L := by
    intro s t h
    have h' : (s - t) • (q - p) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel h
    rcases smul_eq_zero.1 h' with he | he
    · exact sub_eq_zero.1 he
    · exact (hne (sub_eq_zero.1 he).symm).elim
  let g (t : ℝ) := cubic c (L t)
  obtain ⟨ep, hep, hp⟩ := hp
  obtain ⟨eq, heq, hq⟩ := hq
  have hnear (t : ℝ) (e : ℝ) (he : 0 < e) :
      ∀ᶠ s in 𝓝 t, dist (L s) (L t) < e :=
    (hL.continuousAt (x := t)).eventually (Metric.ball_mem_nhds _ he)
  have hstrict₀ : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → g 0 < g s := by
    filter_upwards [hnear 0 ep hep] with s hs hne'
    rw [hL₀] at hs
    have hs' : L s ≠ p := fun h => hne' (hLin (h.trans hL₀.symm))
    simpa only [g, hL₀] using hp (L s) hs' hs
  have hstrict₁ : ∀ᶠ s in 𝓝 (1 : ℝ), s ≠ 1 → g 1 < g s := by
    filter_upwards [hnear 1 eq heq] with s hs hne'
    rw [hL₁] at hs
    have hs' : L s ≠ q := fun h => hne' (hLin (h.trans hL₁.symm))
    simpa only [g, hL₁] using hq (L s) hs' hs
  have hmin₀ : IsLocalMin g 0 := by
    filter_upwards [hstrict₀] with s hs
    by_cases h : s = 0
    · simp [h]
    · exact (hs h).le
  have hmin₁ : IsLocalMin g 1 := by
    filter_upwards [hstrict₁] with s hs
    by_cases h : s = 1
    · simp [h]
    · exact (hs h).le
  let b := (g 1 + g (-1) - 2 * g 0) / 2
  let l := (g 1 - g (-1)) / 2
  let a := (g 2 - g 0 - 2 * l - 4 * b) / 6
  let d := l - a
  have hLfst (t : ℝ) : (L t).1 = p.1 + t * (q.1 - p.1) := rfl
  have hLsnd (t : ℝ) : (L t).2 = p.2 + t * (q.2 - p.2) := rfl
  have hpoly (t : ℝ) : g t = g 0 + d * t + b * t ^ 2 + a * t ^ 3 := by
    simp only [g, a, b, d, l, cubic, hLfst, hLsnd]
    ring
  have hd (t : ℝ) : HasDerivAt g (d + 2 * b * t + 3 * a * t ^ 2) t := by
    have hD := (((hasDerivAt_const t (g 0)).add ((hasDerivAt_id t).const_mul d)).add
      ((hasDerivAt_pow 2 t).const_mul b)).add ((hasDerivAt_pow 3 t).const_mul a)
    have hfun : (fun s : ℝ => g 0 + d * id s + b * s ^ 2 + a * s ^ 3) = g :=
      (funext hpoly).symm
    change HasDerivAt (fun s : ℝ => g 0 + d * id s + b * s ^ 2 + a * s ^ 3) _ t at hD
    rw [hfun] at hD
    convert hD using 1 <;> norm_num <;> ring
  have hd₀ := hmin₀.hasDerivAt_eq_zero (hd 0)
  have hd₁ := hmin₁.hasDerivAt_eq_zero (hd 1)
  have hsymm (t : ℝ) : g t + g (1 - t) = g 0 + g 1 := by
    rw [hpoly t, hpoly (1 - t), hpoly 1]
    norm_num at hd₀ hd₁
    linear_combination t * (t - 1) * hd₁ - t * (t - 1) * hd₀
  have ht : Tendsto (fun t : ℝ => 1 - t) (𝓝 0) (𝓝 1) := by
    have h : Continuous (fun t : ℝ => 1 - t) := by fun_prop
    have hc : Tendsto (fun t : ℝ => 1 - t) (𝓝 0) (𝓝 (1 - (0 : ℝ))) := h.continuousAt
    simpa only [sub_zero] using hc
  obtain ⟨e, he, hsmall⟩ := Metric.eventually_nhds_iff.1 (hstrict₀.and (ht.eventually hstrict₁))
  have he' : 0 < e / 2 := by positivity
  have hdist : dist (e / 2) (0 : ℝ) < e := by rw [Real.dist_eq, sub_zero, abs_of_pos he']; linarith
  obtain ⟨hleft, hright⟩ := hsmall hdist
  have hl := hleft he'.ne'
  have hr := hright (by linarith)
  linarith [hsymm (e / 2)]
