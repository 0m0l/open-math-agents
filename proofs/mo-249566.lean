import OMAStatements.S_mo_249566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249566.main := by
  constructor
  · intro x y F G hx hy hF hG
    have hf : OMA.S_mo_249566.fSol (x, y) = x * (x + Real.sqrt (x ^ 2 + y ^ 2)) := rfl
    rw [hf]
    have hs : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hlt : x < Real.sqrt (x ^ 2 + y ^ 2) := by
      apply Real.lt_sqrt_of_sq_lt
      have hy2 := pow_pos hy 2
      linarith
    generalize Real.sqrt (x ^ 2 + y ^ 2) = s at hs hlt ⊢
    constructor
    · rintro ⟨h1, h2⟩
      have hGy : G = y ^ 2 := by
        have h : G * (G - y ^ 2) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h hG.ne'
        · linear_combination h
      refine ⟨hGy, ?_⟩
      rw [hGy] at h1
      have h : (F - x ^ 2 - x * s) * (F - x ^ 2 + x * s) = 0 := by
        linear_combination h1 - x ^ 2 * hs
      rcases mul_eq_zero.mp h with h | h
      · linear_combination h
      · exfalso
        have hpos := mul_pos hx (sub_pos.mpr hlt)
        nlinarith
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      constructor
      · linear_combination x ^ 2 * hs
      · ring
  · intro hq
    have hc := hq 24
    have hP : ((3:ℝ), (4:ℝ)) ∈ {p ∈ Set.Ioi (0:ℝ) ×ˢ Set.Ioi (0:ℝ) |
        (24:ℝ) ≤ OMA.S_mo_249566.fSol p} := by
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      show (24:ℝ) ≤ 3 * (3 + Real.sqrt (3 ^ 2 + 4 ^ 2))
      have h5 : (5:ℝ) ≤ Real.sqrt (3 ^ 2 + 4 ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        norm_num
      linarith
    have hQ : ((7/2:ℝ), (1/2:ℝ)) ∈ {p ∈ Set.Ioi (0:ℝ) ×ˢ Set.Ioi (0:ℝ) |
        (24:ℝ) ≤ OMA.S_mo_249566.fSol p} := by
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      show (24:ℝ) ≤ 7/2 * (7/2 + Real.sqrt ((7/2) ^ 2 + (1/2) ^ 2))
      have h5 : (7/2:ℝ) ≤ Real.sqrt ((7/2) ^ 2 + (1/2) ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        norm_num
      linarith
    have hmid := hc hP hQ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) + 1/2 = 1)
    have e : (1/2:ℝ) • ((3:ℝ), (4:ℝ)) + (1/2:ℝ) • ((7/2:ℝ), (1/2:ℝ)) =
        ((13/4:ℝ), (9/4:ℝ)) := by
      ext <;> simp <;> norm_num
    rw [e] at hmid
    have h24 : (24:ℝ) ≤ 13/4 * (13/4 + Real.sqrt ((13/4) ^ 2 + (9/4) ^ 2)) := hmid.2
    have hlt4 : Real.sqrt ((13/4:ℝ) ^ 2 + (9/4) ^ 2) < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
