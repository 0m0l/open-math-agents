import OMAStatements.S_mo_423661

namespace E13M423661

noncomputable def F (s : ℂ) (p : ℤ × ℤ) : ℂ := ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s)

theorem cpow_nat_mul (c : ℕ) (n : ℤ) (hn : 0 ≤ n) (s : ℂ) :
    (((c : ℤ) * n : ℤ) : ℂ) ^ s = (c : ℂ) ^ s * ((n : ℤ) : ℂ) ^ s := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  push_cast
  exact Complex.natCast_mul_natCast_cpow c m s

theorem F_bound (s : ℂ) (hs : 1 < s.re) (p : ℤ × ℤ) :
    ‖F s p‖ ≤ ‖(finTwoArrowEquiv ℤ).symm p‖ ^ (-(2 * s.re)) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := by simpa using h
    rw [this, Complex.zero_re] at hs
    linarith
  rw [EisensteinSeries.norm_eq_max_natAbs]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hp : p = 0
  · subst hp
    simp [F, Complex.zero_cpow hs0]
    positivity
  · have hpos : (0 : ℝ) < (p.1 ^ 2 + p.2 ^ 2 : ℤ) := by
      have : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hp (Prod.ext h.1 h.2)
      have : (0 : ℤ) < p.1 ^ 2 + p.2 ^ 2 := by
        rcases this with h | h
        · have := pow_pos (abs_pos.mpr h) 2
          rw [sq_abs] at this
          nlinarith [sq_nonneg p.2]
        · have := pow_pos (abs_pos.mpr h) 2
          rw [sq_abs] at this
          nlinarith [sq_nonneg p.1]
      exact_mod_cast this
    have hF : F s p = (((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) : ℂ) ^ (-s) := by
      simp [F]
    rw [hF, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    set m : ℝ := ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) with hm
    have hm0 : 0 < m := by
      rw [hm]
      have : 0 < max p.1.natAbs p.2.natAbs := by
        by_contra h
        push Not at h
        have h1 : p.1.natAbs = 0 := by omega
        have h2 : p.2.natAbs = 0 := by omega
        exact hp (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
      exact_mod_cast this
    have hle : m ^ (2 : ℝ) ≤ ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) := by
      rw [Real.rpow_two, hm]
      push_cast
      rcases le_total p.1.natAbs p.2.natAbs with h | h
      · rw [max_eq_right (Nat.cast_le.mpr h)]
        have : ((p.2.natAbs : ℕ) : ℝ) ^ 2 = (p.2 : ℝ) ^ 2 := by
          rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
        rw [this]
        nlinarith [sq_nonneg (p.1 : ℝ)]
      · rw [max_eq_left (Nat.cast_le.mpr h)]
        have : ((p.1.natAbs : ℕ) : ℝ) ^ 2 = (p.1 : ℝ) ^ 2 := by
          rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
        rw [this]
        nlinarith [sq_nonneg (p.2 : ℝ)]
    have h2 : m ^ (-(2 * s.re)) = (m ^ (2 : ℝ)) ^ (-s).re := by
      rw [← Real.rpow_mul hm0.le]
      congr 1
      simp
    rw [h2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by simp; linarith)

theorem F_summable (s : ℂ) (hs : 1 < s.re) : Summable (F s) := by
  have h := EisensteinSeries.summable_one_div_norm_rpow (k := 2 * s.re) (by linarith)
  have h' : Summable (fun p : ℤ × ℤ => ‖(finTwoArrowEquiv ℤ).symm p‖ ^ (-(2 * s.re))) :=
    (finTwoArrowEquiv ℤ).symm.summable_iff.mpr h
  exact Summable.of_norm_bounded h' (F_bound s hs)


theorem F_double (s : ℂ) (c : ℕ) (p : ℤ × ℤ) (a b : ℤ)
    (h : a ^ 2 + b ^ 2 = (c : ℤ) * (p.1 ^ 2 + p.2 ^ 2)) :
    F s (a, b) = (c : ℂ) ^ (-s) * F s p := by
  simp only [F]
  rw [h, cpow_nat_mul c _ (by positivity)]

theorem main_aux (s : ℂ) (hs : 1 < s.re) :
    ∑' p : ℤ × ℤ, (if p = 0 then (0 : ℂ) else ((4 * p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) =
      (1 - (2 : ℂ) ^ (-s) + (2 : ℂ) ^ (1 - 2 * s)) / 2 *
        ∑' p : ℤ × ℤ, (if p = 0 then (0 : ℂ) else ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := by simpa using h
    rw [this, Complex.zero_re] at hs
    linarith
  have hL : (fun p : ℤ × ℤ => if p = 0 then (0 : ℂ) else ((4 * p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s))
      = fun p => F s (2 * p.1, p.2) := by
    funext p
    split_ifs with hp
    · subst hp
      simp [F, Complex.zero_cpow hs0]
    · simp only [F]
      rw [show (4 * p.1 ^ 2 + p.2 ^ 2 : ℤ) = (2 * p.1) ^ 2 + p.2 ^ 2 by ring]
  have hR : (fun p : ℤ × ℤ => if p = 0 then (0 : ℂ) else ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s))
      = F s := by
    funext p
    split_ifs with hp
    · subst hp
      simp [F, Complex.zero_cpow hs0]
    · rfl
  rw [hL, hR]
  have hF := F_summable s hs
  set E1 : Set (ℤ × ℤ) := {q | Even q.1} with hE1
  set E2 : Set (ℤ × ℤ) := {q | Even q.2} with hE2
  set E3 : Set (ℤ × ℤ) := {q | Even (q.1 + q.2)} with hE3
  set E4 : Set (ℤ × ℤ) := {q | Even q.1 ∧ Even q.2} with hE4
  have h1 : ∑' p : ℤ × ℤ, F s (2 * p.1, p.2) = ∑' q, E1.indicator (F s) q := by
    have hinj : Function.Injective (fun p : ℤ × ℤ => (2 * p.1, p.2)) := by
      intro a b h
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    rw [← hinj.tsum_eq (f := E1.indicator (F s))]
    · refine tsum_congr fun p => ?_
      rw [Set.indicator_of_mem]
      simp [hE1]
    · intro q hq
      have hq' : q ∈ E1 := Set.mem_of_indicator_ne_zero hq
      obtain ⟨k, hk⟩ := hq'
      exact ⟨(k, q.2), by ext <;> simp <;> omega⟩
  have h2 : ∑' q, E2.indicator (F s) q = ∑' q, E1.indicator (F s) q := by
    rw [← (Equiv.prodComm ℤ ℤ).tsum_eq (E1.indicator (F s))]
    refine tsum_congr fun q => ?_
    simp only [Set.indicator_apply, hE1, hE2, Set.mem_setOf_eq, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap, F]
    split_ifs <;> first | rfl | (congr 2; ring)
  have h3 : ∑' q, E3.indicator (F s) q = (2 : ℂ) ^ (-s) * ∑' q, F s q := by
    have hinj : Function.Injective (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) := by
      intro a b h
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    rw [← hinj.tsum_eq (f := E3.indicator (F s)), ← tsum_mul_left]
    · refine tsum_congr fun p => ?_
      rw [Set.indicator_of_mem (by simp [hE3])]
      have := F_double s 2 p (p.1 + p.2) (p.1 - p.2) (by push_cast; ring)
      simpa using this
    · intro q hq
      have hq' : q ∈ E3 := Set.mem_of_indicator_ne_zero hq
      obtain ⟨k, hk⟩ := hq'
      exact ⟨(k, q.1 - k), by ext <;> simp <;> omega⟩
  have h4 : ∑' q, E4.indicator (F s) q = (4 : ℂ) ^ (-s) * ∑' q, F s q := by
    have hinj : Function.Injective (fun p : ℤ × ℤ => (2 * p.1, 2 * p.2)) := by
      intro a b h
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    rw [← hinj.tsum_eq (f := E4.indicator (F s)), ← tsum_mul_left]
    · refine tsum_congr fun p => ?_
      rw [Set.indicator_of_mem (by simp [hE4])]
      have := F_double s 4 p (2 * p.1) (2 * p.2) (by push_cast; ring)
      simpa using this
    · intro q hq
      have hq' : q ∈ E4 := Set.mem_of_indicator_ne_zero hq
      obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := hq'
      exact ⟨(k, l), by ext <;> simp <;> omega⟩
  have hpt : ∀ q, E1.indicator (F s) q + E2.indicator (F s) q + E3.indicator (F s) q
      = F s q + 2 * E4.indicator (F s) q := by
    intro q
    simp only [Set.indicator_apply, hE1, hE2, hE3, hE4, Set.mem_setOf_eq, Int.even_add]
    rcases Int.even_or_odd q.1 with ha | ha <;> rcases Int.even_or_odd q.2 with hb | hb
    · simp [ha, hb]; ring
    · have hb' : ¬ Even q.2 := Int.not_even_iff_odd.mpr hb
      simp [ha, hb']
    · have ha' : ¬ Even q.1 := Int.not_even_iff_odd.mpr ha
      simp [ha', hb]
    · have ha' : ¬ Even q.1 := Int.not_even_iff_odd.mpr ha
      have hb' : ¬ Even q.2 := Int.not_even_iff_odd.mpr hb
      simp [ha', hb']
  have s1 := hF.indicator E1
  have s2 := hF.indicator E2
  have s3 := hF.indicator E3
  have s4 := hF.indicator E4
  have hsum : ∑' q, (E1.indicator (F s) q + E2.indicator (F s) q + E3.indicator (F s) q)
      = ∑' q, (F s q + 2 * E4.indicator (F s) q) := tsum_congr hpt
  rw [Summable.tsum_add (s1.add s2) s3, Summable.tsum_add s1 s2,
    Summable.tsum_add hF (s4.mul_left 2), tsum_mul_left, h2, h3, h4] at hsum
  have h44 : (4 : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (2 : ℂ) ^ (-s) := by
    have := Complex.natCast_mul_natCast_cpow 2 2 (-s)
    norm_num at this
    exact this
  have h12 : (2 : ℂ) ^ (1 - 2 * s) = 2 * ((2 : ℂ) ^ (-s) * (2 : ℂ) ^ (-s)) := by
    rw [show 1 - 2 * s = 1 + (-s + -s) by ring, Complex.cpow_add _ _ two_ne_zero,
      Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  rw [h1, h12]
  rw [h44] at hsum
  linear_combination (1 / 2 : ℂ) * hsum

end E13M423661

theorem OMA.solution : type_of% @OMA.S_mo_423661.main := fun s hs => E13M423661.main_aux s hs
