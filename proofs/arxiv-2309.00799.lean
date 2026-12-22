import OMAStatements.S_arxiv_2309_00799

open OMA.S_arxiv_2309_00799

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_00799.main := by
  intro w hw
  have hw1 : w - 1 ≠ 0 := by
    intro h
    apply hw
    have : w = 1 := sub_eq_zero.mp h
    rw [this]
    norm_num
  have hw2 : w + 1 ≠ 0 := by
    intro h
    apply hw
    have : w = -1 := eq_neg_of_add_eq_zero_left h
    rw [this]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨h41, h12⟩
        simp only [line41, line12] at h41 h12
        have hx : (w - 1) * (p.1 + 1) = 0 := by linear_combination h41 - h12
        have hp1 : p.1 = -1 := by
          rcases mul_eq_zero.mp hx with h | h
          · exact absurd h hw1
          · linear_combination h
        have hp2 : p.2 = 1 + w := by linear_combination h12 - hp1
        exact Prod.ext hp1 hp2
      · rintro rfl
        simp only [line41, line12]
        constructor <;> ring
    · constructor
      · rintro ⟨h12, h23⟩
        simp only [line12, line23] at h12 h23
        have hx : (w + 1) * (p.1 - 1) = 0 := by linear_combination h12 - h23
        have hp1 : p.1 = 1 := by
          rcases mul_eq_zero.mp hx with h | h
          · exact absurd h hw2
          · linear_combination h
        have hp2 : p.2 = w - 1 := by linear_combination h12 - hp1
        exact Prod.ext hp1 hp2
      · rintro rfl
        simp only [line12, line23]
        constructor <;> ring
    · constructor
      · rintro ⟨h23, h34⟩
        simp only [line23, line34] at h23 h34
        have hx : (w - 1) * (p.1 + 1) = 0 := by linear_combination h34 - h23
        have hp1 : p.1 = -1 := by
          rcases mul_eq_zero.mp hx with h | h
          · exact absurd h hw1
          · linear_combination h
        have hp2 : p.2 = -w - 1 := by linear_combination h34 + hp1
        exact Prod.ext hp1 hp2
      · rintro rfl
        simp only [line23, line34]
        constructor <;> ring
    · constructor
      · rintro ⟨h34, h41⟩
        simp only [line34, line41] at h34 h41
        have hx : (w + 1) * (p.1 - 1) = 0 := by linear_combination h41 - h34
        have hp1 : p.1 = 1 := by
          rcases mul_eq_zero.mp hx with h | h
          · exact absurd h hw2
          · linear_combination h
        have hp2 : p.2 = 1 - w := by linear_combination h34 + hp1
        exact Prod.ext hp1 hp2
      · rintro rfl
        simp only [line34, line41]
        constructor <;> ring
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
      simp only [forwardDen, forwardNumZ, forwardNumU] <;> ring
  · intro p q hstep hden hdp hdq
    rcases hstep with ⟨hs1, hs2⟩
    have hq1_mul : forwardDen w p * q.1 = forwardNumZ w p := by
      simp only [forwardDen, forwardNumZ]
      linear_combination hs1 + p.1 * hs2
    have hq2_mul : forwardDen w p * q.2 = forwardNumU w p := by
      simp only [forwardDen, forwardNumU]
      linear_combination (1 - p.2) * hs2 - (w - 2 * p.1) * hs1
    have hq1 : q.1 = forwardNumZ w p / forwardDen w p :=
      eq_div_of_mul_eq hden (by rw [mul_comm]; exact hq1_mul)
    have hq2 : q.2 = forwardNumU w p / forwardDen w p :=
      eq_div_of_mul_eq hden (by rw [mul_comm]; exact hq2_mul)
    simp only [lineRatio]
    rw [div_eq_div_iff hdq hdp]
    simp only [line12, line34, lineDen, line23, line41, hq1, hq2]
    field_simp [hden]
    simp only [forwardDen, forwardNumZ, forwardNumU]
    ring
  · refine ⟨(0, 0), (0, 2), ?_, ?_, ?_⟩
    · simp only [lineDen, line23, line41]
      norm_num
    · simp only [lineDen, line23, line41]
      norm_num
    · simp only [lineRatio, line12, line34, lineDen, line23, line41]
      intro h
      apply hw
      have h' : 4 * w ^ 2 = 4 := by
        linear_combination 3 * h
      linear_combination h' / 4
