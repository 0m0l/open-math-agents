import OMAStatements.S_mo_373344

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_373344 Real Set

noncomputable section

private def energy (p : ℝ) := p - sin p
private def flow (t : ℝ) (x : Phase) : Phase := (x.1 + t * (1 - cos x.2), x.2)
private def momentum (k : ℕ) : ℝ := k * (2 * π)

private theorem fixed_point (t : ℝ) (k : ℕ) : flow t (0, momentum k) = (0, momentum k) := by
  simp [flow, momentum, cos_nat_mul_two_pi]

private theorem hits (k : ℕ) : (0, momentum k) ∈ ends flow :=
  ⟨⟨(0, momentum k), rfl, fixed_point 1 k⟩, rfl⟩

private theorem unbounded_momentum (b : ℝ) : ∃ k, b < momentum k := by
  obtain ⟨k, hk⟩ := exists_nat_gt (b / (2 * π))
  exact ⟨k, (div_lt_iff₀ (by positivity)).mp hk⟩

private theorem action_value (k : ℕ) : action energy flow (0, momentum k) = -momentum k := by
  have hs : sin (momentum k) = 0 := by simpa [momentum] using sin_nat_mul_two_pi_sub 0 k
  simp [action, fixed_point, energy, hs]

theorem OMA.solution : type_of% @OMA.S_mo_373344.main := by
  refine ⟨energy, flow, by unfold energy; fun_prop, by unfold flow; fun_prop,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [flow]
  · intro s t x
    ext <;> simp [flow] <;> ring
  · intro t x
    have hE : HasDerivAt energy (1 - cos x.2) x.2 :=
      (hasDerivAt_id x.2).sub (hasDerivAt_sin x.2)
    change HasDerivAt (fun s => (x.1 + s * (1 - cos x.2), x.2)) (deriv energy x.2, 0) t
    rw [hE.deriv]
    exact ((hasDerivAt_id t).mul_const (1 - cos x.2) |>.const_add x.1).prodMk
      (hasDerivAt_const t x.2) |>.congr_deriv (by simp)
  · intro hc
    obtain ⟨b, hb⟩ := hc.bddAbove_image (f := Prod.snd) continuous_snd.continuousOn
    obtain ⟨k, hk⟩ := unbounded_momentum b
    exact hk.not_ge (hb ⟨_, hits k, rfl⟩)
  · intro hc
    obtain ⟨b, hb⟩ := hc.bddBelow
    obtain ⟨k, hk⟩ := unbounded_momentum (-b)
    have hh := hb (mem_image_of_mem (action energy flow) (hits k))
    rw [action_value] at hh
    linarith
