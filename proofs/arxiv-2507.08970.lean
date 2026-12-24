import OMAStatements.S_arxiv_2507_08970

open OMA.S_arxiv_2507_08970

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_08970.main := by
  intro l M hl hM
  rw [Matrix.det_fin_two] at hM
  obtain ⟨p', hp⟩ := Int.gcd_dvd_left (M 0 0) (M 1 0)
  obtain ⟨r', hr⟩ := Int.gcd_dvd_right (M 0 0) (M 1 0)
  have hab := Int.gcd_eq_gcd_ab (M 0 0) (M 1 0)
  set g : ℤ := ((M 0 0).gcd (M 1 0) : ℤ) with hgdef
  set x := Int.gcdA (M 0 0) (M 1 0)
  set y := Int.gcdB (M 0 0) (M 1 0)
  have hg0 : g ≠ 0 := by
    intro h
    rw [h] at hp hr
    simp at hp hr
    rw [hp, hr] at hM
    simp at hM
    omega
  have hgpos : 0 < g := by
    have : (0 : ℤ) ≤ g := by rw [hgdef]; exact Int.natCast_nonneg _
    omega
  have h1 : p' * x + r' * y = 1 := by
    apply mul_left_cancel₀ hg0
    linear_combination -hab - x * hp - y * hr
  refine ⟨!![x, y; -r', p'], ?_, g, x * M 0 1 + y * M 1 1, -r' * M 0 1 + p' * M 1 1,
    hgpos, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination h1
  · linear_combination hM - M 1 1 * hp + M 0 1 * hr
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -hab
    · linear_combination (-r') * hp + p' * hr
