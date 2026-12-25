import OMAStatements.S_mo_155850

/-!
Source: https://mathoverflow.net/questions/155850
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the case n = 2 only, worked out exactly (the general n compactification
is not constructed). A real symmetric 2x2 matrix [[a, b], [b, c]] has distinct
eigenvalues iff a != c or b != 0. We prove that modulo the orientation
preserving affine transformations A -> s A + t I (s > 0) every such matrix has
a unique normal form [[x, y], [y, -x]] with x^2 + y^2 = 1. So the quotient is
exactly the unit circle: it is already compact and smooth, carries the SO(2)
action by rotation at double speed, and the diagonal matrices (y = 0) give the
two points x = 1 and x = -1 exchanged by S_2, i.e. the single point of the
moduli space of three marked points after dividing by all affine maps.
-/

open OMA.S_mo_155850

theorem OMA.solution : type_of% @OMA.S_mo_155850.main := by
  intro a b c h
  have hD : 0 < ((a - c) / 2) ^ 2 + b ^ 2 := by
    rcases h with h | h
    · have : a - c ≠ 0 := sub_ne_zero.2 h
      positivity
    · positivity
  set D := ((a - c) / 2) ^ 2 + b ^ 2 with hDdef
  have hs0 : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  set w := (Real.sqrt D)⁻¹ with hw
  have hw0 : 0 < w := inv_pos.2 hs0
  have hwD : w ^ 2 * D = 1 := by
    have hne : Real.sqrt D ≠ 0 := hs0.ne.symm
    calc w ^ 2 * D = w ^ 2 * Real.sqrt D ^ 2 := by rw [hsq]
      _ = 1 := by rw [hw]; field_simp
  refine ⟨(w * ((a - c) / 2), w * b), ⟨?_, w, -(w * ((a + c) / 2)), hw0, ?_⟩, ?_⟩
  · simp only
    nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · rintro ⟨x, y⟩ ⟨hxy, s, t, hs, hm⟩
    simp only at hxy hm
    have h00 := congrFun (congrFun hm 0) 0
    have h01 := congrFun (congrFun hm 0) 1
    have h11 := congrFun (congrFun hm 1) 1
    simp at h00 h01 h11
    have hx : x = s * ((a - c) / 2) := by linarith
    have hy : y = s * b := by linarith
    have hsD : s ^ 2 * D = 1 := by
      rw [hDdef]
      rw [hx, hy] at hxy
      nlinarith
    have hsw : s = w := by
      have h2 : s ^ 2 = w ^ 2 := by
        have : (s ^ 2 - w ^ 2) * D = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
      nlinarith
    rw [hx, hy, hsw]
