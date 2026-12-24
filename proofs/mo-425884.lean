import OMAStatements.S_mo_425884
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_425884.main := by
  refine ⟨⟨?h1a, ?h1b⟩, ⟨?h2a, ?h2b, rfl, rfl⟩, ?h3, ?h4⟩
  case h1a =>
    intro d ω11 ω12 ω21 ω22 z m1 n1 n2
    simp only [OMA.S_mo_425884.thetaExp, OMA.S_mo_425884.latticeShift,
      OMA.S_mo_425884.bilin2, OMA.S_mo_425884.dot2]
    ring
  case h1b =>
    intro d ω11 ω12 ω21 ω22 hd
    constructor
    · intro h
      have h0 := h (0, 0) (0, 0) (1, 0) (0, 1)
      simp only [OMA.S_mo_425884.thetaExp, OMA.S_mo_425884.latticeShift,
        OMA.S_mo_425884.bilin2, OMA.S_mo_425884.dot2] at h0
      have h1 : d * (ω12 - ω21) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h' | h'
      · exact absurd h' hd
      · exact sub_eq_zero.mp h'
    · intro h z m1 n1 n2
      subst h
      simp only [OMA.S_mo_425884.thetaExp, OMA.S_mo_425884.latticeShift,
        OMA.S_mo_425884.bilin2, OMA.S_mo_425884.dot2]
      ring
  case h2a =>
    intro g
    exact Nat.one_pow g
  case h2b =>
    intro d g hd hg
    exact le_trans hd (Nat.le_self_pow (by omega) d)
  case h3 =>
    intro ell sp g h
    omega
  case h4 =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
