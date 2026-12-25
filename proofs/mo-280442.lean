import OMAStatements.S_mo_280442

open OMA.S_mo_280442

theorem OMA.solution : type_of% @OMA.S_mo_280442.main := by
  have sinDeriv (c : ℝ) : deriv (fun t : ℝ => Real.sin t - c * t) =
      fun t => Real.cos t - c := by
    funext t
    exact ((Real.hasDerivAt_sin t).sub
      ((hasDerivAt_id t).const_mul c)).deriv.trans (by simp)
  have sinSecond (c t : ℝ) :
      deriv (deriv (fun t : ℝ => Real.sin t - c * t)) t = -Real.sin t := by
    rw [sinDeriv]
    exact ((Real.hasDerivAt_cos t).sub_const c).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g c hc hg hp
    dsimp only
    have periodic : Function.Periodic g (2 * Real.pi) := hp
    have shift (x : ℝ) (k : ℤ) :
        g (x + 2 * Real.pi * k) - c * (x + 2 * Real.pi * k) =
          g x - c * x - 2 * Real.pi * c * k := by
      rw [mul_comm (2 * Real.pi) (k : ℝ), ← zsmul_eq_mul, periodic.zsmul k x]
      ring
    have hA : 0 < 2 * Real.pi * c := by positivity
    refine ⟨shift, ?_, ?_, ?_⟩
    · intro x B
      obtain ⟨k, hk⟩ := exists_int_gt ((g x - c * x - B) / (2 * Real.pi * c))
      refine ⟨k, ?_⟩
      rw [shift]
      have h := (div_lt_iff₀ hA).mp hk
      linarith
    · intro x B
      obtain ⟨k, hk⟩ := exists_int_lt ((g x - c * x - B) / (2 * Real.pi * c))
      refine ⟨k, ?_⟩
      rw [shift]
      have h := (lt_div_iff₀ hA).mp hk
      linarith
    · intro x
      have hfun : (fun y : ℝ => g (y + 2 * Real.pi)) = g := funext hp
      have hperiod : deriv g (x + 2 * Real.pi) = deriv g x := by
        have h := (hg (x + 2 * Real.pi)).hasDerivAt.comp x
          ((hasDerivAt_id x).add_const (2 * Real.pi))
        have he := h.deriv
        simpa [Function.comp_def, hfun] using he.symm
      have hf (y : ℝ) : deriv (fun t : ℝ => g t - c * t) y = deriv g y - c := by
        exact (((hg y).hasDerivAt).sub ((hasDerivAt_id y).const_mul c)).deriv.trans
          (by simp)
      rw [hf, hf, hperiod]
  · intro c hc hc1
    dsimp only
    intro k
    rw [sinSecond, sinSecond, sinDeriv]
    rw [mul_comm (2 * Real.pi) (k : ℝ)]
    simp only [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_neg, Real.sin_neg, neg_neg]
    have hcos := Real.cos_arccos (show -1 ≤ c by linarith) hc1.le
    have hsin := Real.sin_arccos c
    have hpos : 0 < Real.sqrt (1 - c ^ 2) := by
      apply Real.sqrt_pos.2
      nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < 1 + c by linarith)]
    rw [hcos, hsin]
    simp [hpos]
  · intro c hc x
    rw [sinDeriv]
    linarith [Real.cos_le_one x]
  · intro f γ t hf hγ
    have he : deriv f (γ t) * (-deriv f (γ t)) = -(deriv f (γ t)) ^ 2 := by ring
    have hd := hf.hasDerivAt.comp t hγ
    rw [he] at hd
    exact ⟨hd, neg_nonpos.mpr (sq_nonneg _), by simp⟩
  · intro a b m ha hb
    have hfin := ha 0
    obtain ⟨N, hN⟩ := hfin.bddBelow
    refine ⟨⟨min 0 N, ?_⟩, ?_, ?_⟩
    · intro k hk
      by_contra h
      have hk0 : k ≤ 0 := (hk.trans_le (min_le_left _ _)).le
      have hkN : k < N := hk.trans_le (min_le_right _ _)
      exact hkN.not_ge (hN (show k ∈ {k : ℤ | k ≤ 0 ∧ a k ≠ 0} from ⟨hk0, h⟩))
    · intro M
      apply ((ha M).union (hb M)).subset
      intro k hk
      change k ≤ M ∧ a k + b k ≠ 0 at hk
      by_cases h : a k = 0
      · exact Or.inr ⟨hk.1, by simpa [h] using hk.2⟩
      · exact Or.inl ⟨hk.1, h⟩
    · intro M
      apply ((ha (M - m)).image (fun k : ℤ => k + m)).subset
      intro k hk
      change k ≤ M ∧ a (k - m) ≠ 0 at hk
      exact ⟨k - m, ⟨by omega, hk.2⟩, by dsimp; omega⟩
