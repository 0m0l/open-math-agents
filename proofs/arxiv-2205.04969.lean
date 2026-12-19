import OMAStatements.S_arxiv_2205_04969
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_04969.main := by
  intro a b q ha hb hq
  have hq2 : 0 < q - 2 := by linarith
  have hq0 : 0 < q := by linarith
  set c := 2 * a / (q * b) with hc
  have hc0 : 0 < c := by positivity
  set T := c ^ (1 / (q - 2)) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hc0 _
  have hTc : T ^ (q - 2) = c := by
    rw [hT, ← Real.rpow_mul hc0.le, one_div, inv_mul_cancel₀ hq2.ne', Real.rpow_one]
  have hqbc : q * b * c = 2 * a := by
    rw [hc]; field_simp
  have hderiv : ∀ t : ℝ, 0 < t →
      deriv (fun s : ℝ => a * s ^ 2 - b * s ^ q) t = t * (2 * a - q * b * t ^ (q - 2)) := by
    intro t ht
    have h1 := ((hasDerivAt_pow 2 t).const_mul a).sub
      ((Real.hasDerivAt_rpow_const (p := q) (Or.inl ht.ne')).const_mul b)
    have h2 : HasDerivAt (fun s : ℝ => a * s ^ 2 - b * s ^ q)
        (a * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) - b * (q * t ^ (q - 1))) t := h1
    rw [h2.deriv]
    have : t ^ (q - 1) = t ^ (q - 2) * t := by
      rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add_one ht.ne']
    rw [this]
    norm_num
    ring
  have key : T ^ q = T ^ 2 * c := by
    rw [← hTc, ← Real.rpow_two, ← Real.rpow_add hT0]
    ring_nf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htT
    rw [hderiv t ht]
    have hlt : t ^ (q - 2) < T ^ (q - 2) := Real.rpow_lt_rpow ht.le htT hq2
    rw [hTc] at hlt
    have : q * b * t ^ (q - 2) < q * b * c := mul_lt_mul_of_pos_left hlt (by positivity)
    exact mul_pos ht (by linarith)
  · intro t htT
    have ht : 0 < t := lt_trans hT0 htT
    rw [hderiv t ht]
    have hlt : T ^ (q - 2) < t ^ (q - 2) := Real.rpow_lt_rpow hT0.le htT hq2
    rw [hTc] at hlt
    have : q * b * c < q * b * t ^ (q - 2) := mul_lt_mul_of_pos_left hlt (by positivity)
    exact mul_neg_of_pos_of_neg ht (by linarith)
  · intro t ht htT
    have hY0 : 0 < T ^ 2 := by positivity
    have hs1 : -1 ≤ t ^ 2 / T ^ 2 - 1 := by
      have : 0 ≤ t ^ 2 / T ^ 2 := by positivity
      linarith
    have hs0 : t ^ 2 / T ^ 2 - 1 ≠ 0 := by
      intro h
      have h' : t ^ 2 = T ^ 2 := by
        field_simp at h
        linarith
      exact htT ((pow_left_inj₀ ht.le hT0.le (by norm_num)).mp h')
    have bern := one_add_mul_self_lt_rpow_one_add hs1 hs0 (p := q / 2) (by linarith)
    have hpow : (1 + (t ^ 2 / T ^ 2 - 1)) ^ (q / 2) = t ^ q / T ^ q := by
      rw [add_sub_cancel, ← div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [show ((2 : ℕ) : ℝ) * (q / 2) = q by push_cast; ring]
      exact Real.div_rpow ht.le hT0.le q
    rw [hpow, key, lt_div_iff₀ (by positivity)] at bern
    have eq : b * ((1 + q / 2 * (t ^ 2 / T ^ 2 - 1)) * (T ^ 2 * c))
        = b * (T ^ 2 * c) + a * (t ^ 2 - T ^ 2) := by
      have hX : t ^ 2 / T ^ 2 * T ^ 2 = t ^ 2 := div_mul_cancel₀ _ hY0.ne'
      linear_combination ((t ^ 2 - T ^ 2) / 2) * hqbc + (b * q * c / 2) * hX
    have := mul_lt_mul_of_pos_left bern hb
    rw [key]
    linarith
  · set e := 2 / (q - 2) with he
    have hY : T ^ 2 = (2 / q) ^ e * a ^ e / b ^ e := by
      rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
      rw [show 1 / (q - 2) * ((2 : ℕ) : ℝ) = e by rw [he]; push_cast; ring]
      rw [hc, show 2 * a / (q * b) = (2 / q) * (a / b) by field_simp,
        Real.mul_rpow (by positivity) (by positivity), Real.div_rpow ha.le hb.le]
      ring
    have hq1 : (2 / q) ^ (q / (q - 2)) = (2 / q) * (2 / q) ^ e := by
      rw [show q / (q - 2) = 1 + e by rw [he]; field_simp; ring,
        Real.rpow_add (by positivity), Real.rpow_one]
    have ha1 : a ^ (q / (q - 2)) = a * a ^ e := by
      rw [show q / (q - 2) = 1 + e by rw [he]; field_simp; ring, Real.rpow_add ha, Real.rpow_one]
    have hb1 : b ^ (-2 / (q - 2)) = (b ^ e)⁻¹ := by
      rw [neg_div, Real.rpow_neg hb.le]
    have hbc : b * c = 2 * a / q := by
      field_simp
      linear_combination hqbc
    rw [key, hq1, ha1, hb1]
    have : a * T ^ 2 - b * (T ^ 2 * c) = T ^ 2 * (a - b * c) := by ring
    rw [this, hbc, hY]
    have hbe : 0 < b ^ e := Real.rpow_pos_of_pos hb _
    field_simp
