import OMAStatements.S_arxiv_1905_06602
import Mathlib

theorem OMA.xy_eqs (xC xD yC yD d x y : ℝ) (hd0 : d ≠ 0)
    (hd : d = 1 - (xC - xD) * (yC - yD))
    (hx : x = (xD + (xC - xD) * yD) / d) (hy : y = (yD + (yC - yD) * xD) / d) :
    x = xC * y + xD * (1 - y) ∧ y = yC * x + yD * (1 - x) := by
  have hxd : x * d = xD + (xC - xD) * yD := by rw [hx]; field_simp
  have hyd : y * d = yD + (yC - yD) * xD := by rw [hy]; field_simp
  have a1 : (x - (xC * y + xD * (1 - y))) * d = 0 := by
    linear_combination hxd - (xC - xD) * hyd - xD * hd
  have a2 : (y - (yC * x + yD * (1 - x))) * d = 0 := by
    linear_combination hyd - (yC - yD) * hxd - yD * hd
  constructor
  · rcases mul_eq_zero.1 a1 with h | h
    · linarith
    · exact absurd h hd0
  · rcases mul_eq_zero.1 a2 with h | h
    · linarith
    · exact absurd h hd0

theorem OMA.fwd (xC xD yC yD d x y : ℝ) (p : Fin 4 → ℝ) (hd0 : d ≠ 0)
    (hd : d = 1 - (xC - xD) * (yC - yD))
    (Ex : x = xC * y + xD * (1 - y)) (Ey : y = yC * x + yD * (1 - x))
    (hs : p 0 + p 1 + p 2 + p 3 = 1)
    (h0 : xC * yC * p 0 + xD * yC * p 1 + xC * yD * p 2 + xD * yD * p 3 = p 0)
    (h1 : xC * (1 - yC) * p 0 + xD * (1 - yC) * p 1 + xC * (1 - yD) * p 2 + xD * (1 - yD) * p 3 = p 1)
    (h2 : (1 - xC) * yC * p 0 + (1 - xD) * yC * p 1 + (1 - xC) * yD * p 2 + (1 - xD) * yD * p 3 = p 2) :
    p 0 = x * y ∧ p 1 = x * (1 - y) ∧ p 2 = (1 - x) * y ∧ p 3 = (1 - x) * (1 - y) := by
  have E1 : p 0 + p 1 = xC * (p 0 + p 2) + xD * (1 - (p 0 + p 2)) := by
    linear_combination -h0 - h1 + xD * hs
  have E2 : p 0 + p 2 = yC * (p 0 + p 1) + yD * (1 - (p 0 + p 1)) := by
    linear_combination -h0 - h2 + yD * hs
  have hA0 : (p 0 + p 1 - x) * d = 0 := by
    linear_combination (E1 - Ex) + (xC - xD) * (E2 - Ey) + (p 0 + p 1 - x) * hd
  have hA : p 0 + p 1 = x := by
    rcases mul_eq_zero.1 hA0 with h | h
    · linarith
    · exact absurd h hd0
  have hB : p 0 + p 2 = y := by
    have := E2; rw [hA] at this; linarith
  have hp0 : p 0 * d = xD * yC * x + xC * yD * y + xD * yD * (1 - x - y) := by
    linear_combination p 0 * hd - h0 + xD * yC * hA + xC * yD * hB - xD * yD * (hA + hB - hs)
  have hk : x * y * d = xD * yC * x + xC * yD * y + xD * yD * (1 - x - y) := by
    linear_combination x * y * hd + y * Ex + (xC * y + xD * (1 - y)) * Ey
  have hq0 : (p 0 - x * y) * d = 0 := by linear_combination hp0 - hk
  have e0 : p 0 = x * y := by
    rcases mul_eq_zero.1 hq0 with h | h
    · linarith
    · exact absurd h hd0
  refine ⟨e0, ?_, ?_, ?_⟩
  · linear_combination hA - e0
  · linear_combination hB - e0
  · linear_combination hs - hA - hB + e0

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_06602.main := by
  intro xC xD yC yD hxC hxD hyC hyD p
  obtain ⟨hxC0, hxC1⟩ := hxC
  obtain ⟨hxD0, hxD1⟩ := hxD
  obtain ⟨hyC0, hyC1⟩ := hyC
  obtain ⟨hyD0, hyD1⟩ := hyD
  have q1 : 0 < (1 - (xC - xD)) * (1 + (yC - yD)) := mul_pos (by linarith) (by linarith)
  have q2 : 0 < (1 + (xC - xD)) * (1 - (yC - yD)) := mul_pos (by linarith) (by linarith)
  have hdpos : 0 < 1 - (xC - xD) * (yC - yD) := by nlinarith
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - (xC - xD) * (yC - yD) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (xD + (xC - xD) * yD) / d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (yD + (yC - yD) * xD) / d := ⟨_, rfl⟩
  have hdp : 0 < d := hd ▸ hdpos
  have heq : OMA.S_arxiv_1905_06602.equilibrium xC xD yC yD
      = ![x * y, x * (1 - y), (1 - x) * y, (1 - x) * (1 - y)] := by
    subst hx hy hd; rfl
  obtain ⟨Ex, Ey⟩ := OMA.xy_eqs xC xD yC yD d x y hdp.ne' hd hx hy
  rw [heq]
  constructor
  · rintro ⟨-, hs, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [OMA.S_arxiv_1905_06602.transition, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2
    rw [Fin.sum_univ_four] at hs
    obtain ⟨e0, e1, e2, e3⟩ := OMA.fwd xC xD yC yD d x y p hdp.ne' hd Ex Ey hs h0 h1 h2
    funext i
    fin_cases i
    · simpa using e0
    · simpa using e1
    · simpa using e2
    · simpa using e3
  · rintro rfl
    have hx0 : 0 < x := by
      rw [hx]; apply div_pos _ hdp; nlinarith
    have hx1 : x < 1 := by
      rw [hx, div_lt_one hdp, hd]; nlinarith
    have hy0 : 0 < y := by
      rw [hy]; apply div_pos _ hdp; nlinarith
    have hy1 : y < 1 := by
      rw [hy, div_lt_one hdp, hd]; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> nlinarith
    · rw [Fin.sum_univ_four]; simp; ring
    · funext i
      fin_cases i <;>
        simp [OMA.S_arxiv_1905_06602.transition, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · linear_combination -(y * Ex) - (xC * y + xD * (1 - y)) * Ey
      · linear_combination -(1 - (yC * x + yD * (1 - x))) * Ex + x * Ey
      · linear_combination (yC * x + yD * (1 - x)) * Ex - (1 - x) * Ey
      · linear_combination (1 - (yC * x + yD * (1 - x))) * Ex + (1 - x) * Ey
