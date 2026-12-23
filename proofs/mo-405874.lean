import OMAStatements.S_mo_405874
import Mathlib

namespace OMA.P_mo_405874
open OMA.S_mo_405874

theorem mul_eq (a b c d e f g h : Int) :
    mat2Mul (a, b, c, d) (e, f, g, h) = (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h) :=
  rfl

theorem scale_eq (k a b c d : Int) : mat2Scale k (a, b, c, d) = (k * a, k * b, k * c, k * d) := rfl

theorem core (p D a b c d e f g h : Int) (hp : p > 0) (hD : D > 0)
    (hI : mat2Mul (a, b, c, d) (a, b, c, d) = mat2Id (-(D * D)))
    (hJ : mat2Mul (e, f, g, h) (e, f, g, h) = mat2Id (-(p * (D * D))))
    (hIJ : mat2Mul (a, b, c, d) (e, f, g, h) = mat2Scale (-1) (mat2Mul (e, f, g, h) (a, b, c, d))) :
    False := by
  simp only [mul_eq, scale_eq, mat2Id, Prod.mk.injEq] at hI hJ hIJ
  obtain ⟨i1, i2, i3, i4⟩ := hI
  obtain ⟨j1, j2, j3, j4⟩ := hJ
  obtain ⟨k1, k2, k3, k4⟩ := hIJ
  have hb : b ≠ 0 := by
    rintro rfl; nlinarith [sq_nonneg a]
  have hf : f ≠ 0 := by
    rintro rfl; nlinarith [sq_nonneg e, mul_pos hp (mul_pos hD hD)]
  have had : d = -a := by
    have : b * (a + d) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hb
    · linarith
  have heh : h = -e := by
    have : f * (e + h) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hf
    · linarith
  subst had; subst heh
  have key : (b * g + c * f) ^ 2 = (b * g - c * f) ^ 2 + 4 * (b * c) * (f * g) := by ring
  have hbc : b * c = -(D * D + a * a) := by linarith
  have hfg : f * g = -(p * (D * D) + e * e) := by linarith
  have hs : b * g + c * f = -(2 * a * e) := by linarith
  rw [hbc, hfg, hs] at key
  nlinarith [sq_nonneg (b * g - c * f), mul_pos hp (pow_pos hD 4), sq_nonneg (D * e),
    mul_nonneg hp.le (sq_nonneg (a * D))]

end OMA.P_mo_405874

open OMA.S_mo_405874 OMA.P_mo_405874 in
/-- Traceless reduction and reverse Cauchy-Schwarz for the indefinite trace form; Q8 case reduces to Z = -D; explicit Z[i] and Z^4 matrices. -/
theorem OMA.solution : type_of% @OMA.S_mo_405874.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p D ⟨a, b, c, d⟩ ⟨e, f, g, h⟩ hp hD hI hJ hIJ
    exact core p D a b c d e f g h hp hD hI hJ hIJ
  · rintro D ⟨a, b, c, d⟩ ⟨e, f, g, h⟩ ⟨z1, z2, z3, z4⟩ hD hZ hZne hI hJ hIJ
    have hZeq : z1 = -D ∧ z2 = 0 ∧ z3 = 0 ∧ z4 = -D := by
      simp only [mul_eq, scale_eq, mat2Id, Prod.mk.injEq] at hZ hI hZne
      obtain ⟨y1, y2, y3, y4⟩ := hZ
      obtain ⟨i1, i2, i3, i4⟩ := hI
      by_cases hs : z1 + z4 = 0
      · exfalso
        have z4e : z4 = -z1 := by linarith
        subst z4e
        have id1 : (a * a + b * c) * (c * b + d * d) - (a * b + b * d) * (c * a + d * c)
            = (a * d - b * c) ^ 2 := by ring
        rw [i1, i2, i3, i4] at id1
        nlinarith [sq_nonneg (a * d - b * c), pow_pos hD 4]
      · have hz2 : z2 = 0 := by
          have : z2 * (z1 + z4) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right hs
        have hz3 : z3 = 0 := by
          have : z3 * (z1 + z4) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right hs
        subst hz2; subst hz3
        have h14 : z1 = z4 := by
          have : (z1 - z4) * (z1 + z4) = 0 := by linarith
          have := (mul_eq_zero.mp this).resolve_right hs
          linarith
        subst h14
        have : (z1 - D) * (z1 + D) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exfalso
          have : z1 = D := by linarith
          subst this
          simp at hZne
        · exact ⟨by linarith, rfl, rfl, by linarith⟩
    obtain ⟨r1, r2, r3, r4⟩ := hZeq
    subst r1; subst r2; subst r3; subst r4
    apply core 1 D a b c d e f g h one_pos hD
    · simpa [mat2Id, mul_eq, scale_eq, Prod.mk.injEq, mul_comm, mul_neg] using hI
    · simpa [mat2Id, mul_eq, scale_eq, Prod.mk.injEq, mul_comm, mul_neg] using hJ
    · simp only [mul_eq, scale_eq, Prod.mk.injEq] at hIJ ⊢
      obtain ⟨k1, k2, k3, k4⟩ := hIJ
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply mul_left_cancel₀ hD.ne'; linarith
      · apply mul_left_cancel₀ hD.ne'; linarith
      · apply mul_left_cancel₀ hD.ne'; linarith
      · apply mul_left_cancel₀ hD.ne'; linarith
  · exact ⟨((0, 1), (0, 0), (0, 0), (0, -1)), ((0, 0), (1, 0), (-1, 0), (0, 0)), by decide⟩
  · intro p
    refine ⟨fun v => (-v.2.1, v.1, -v.2.2.2, v.2.2.1),
      fun v => (-p * v.2.2.1, p * v.2.2.2, v.1, -v.2.1), ?_, ?_, ?_⟩ <;>
    · rintro ⟨x0, x1, x2, x3⟩
      simp only [vec4Scale, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
