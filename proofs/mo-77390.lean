import OMAStatements.S_mo_77390
import Mathlib

open Matrix OMA.S_mo_77390

theorem OMA.qpos_77390 (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    0 < 60*a^2+36*b^2+30*c^2+52*a*b+74*a*c+58*b*c := by
  rcases h with h | h | h
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (30*c + 29*b + 37*a), sq_nonneg (b*(30*36-29*29) + a*(30*26-29*37))]
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (60*a + 26*b + 37*c), sq_nonneg (c*(60*30-37*37) + b*(60*29-37*26))]
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (60*a + 26*b + 37*c), sq_nonneg (b*(60*36-26*26) + c*(60*29-26*37))]

theorem OMA.solution : type_of% @OMA.S_mo_77390.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n M q z _ hS
    obtain ⟨hz, -, hr⟩ := hS
    have hr' : residual M q z = 0 := funext fun i => hr i (Finset.notMem_empty i)
    refine ⟨hz, fun i => by rw [hr']; simp, ?_⟩
    rw [hr', dotProduct_zero]
  · refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [exampleMatrix]
    · intro x hx
      have h : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hx
        funext i
        fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2]
      have := OMA.qpos_77390 (x 0) (x 1) (x 2) h
      simp [dotProduct, mulVec, exampleMatrix, Fin.sum_univ_three]
      nlinarith
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [examplePrimal]
    · intro i
      fin_cases i <;> norm_num [OMA.S_mo_77390.residual, exampleMatrix, examplePrimal, exampleOffset, mulVec,
        dotProduct, Fin.sum_univ_three]
    · norm_num [Fin.sum_univ_succ, OMA.S_mo_77390.residual, exampleMatrix, examplePrimal, exampleOffset, mulVec,
        dotProduct, Fin.sum_univ_three]
  · rintro ⟨z, hz, -, hr⟩
    have h0 := hr 0 (Finset.notMem_empty _)
    have h1 := hr 1 (Finset.notMem_empty _)
    have h2 := hr 2 (Finset.notMem_empty _)
    have hz0 := hz 0
    simp [OMA.S_mo_77390.residual, exampleMatrix, exampleOffset, mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    linarith
