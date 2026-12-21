import OMAStatements.S_mo_405874
import Mathlib.Tactic

open OMA.S_mo_405874

namespace OMA.P_mo_405874

theorem core (p D a b c d e f g h : Int) (hp : 0 < p) (hD : 0 < D)
    (h1 : a * a + b * c = -(D * D)) (h2 : a * b + b * d = 0) (h3 : c * a + d * c = 0)
    (j1 : e * e + f * g = -(p * (D * D))) (j2 : e * f + f * h = 0) (j3 : g * e + h * g = 0)
    (k1 : a * e + b * g = -1 * (e * a + f * c)) (k4 : c * f + d * h = -1 * (g * b + h * d)) :
    False := by
  have hDD : 0 < D * D := mul_pos hD hD
  have hb : b ≠ 0 := by
    intro hb0
    subst hb0
    nlinarith [mul_self_nonneg a]
  have hc : c ≠ 0 := by
    intro hc0
    subst hc0
    nlinarith [mul_self_nonneg a]
  have hf : f ≠ 0 := by
    intro hf0
    subst hf0
    nlinarith [mul_self_nonneg e, mul_pos hp hDD]
  have had : a + d = 0 := by
    have : b * (a + d) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left hb
  have heh : e + h = 0 := by
    have : f * (e + h) = 0 := by linear_combination j2
    exact (mul_eq_zero.mp this).resolve_left hf
  have hdd : d = -a := by linarith
  have hhh : h = -e := by linarith
  subst hdd
  subst hhh
  have k : 2 * (a * e) + b * g + c * f = 0 := by linear_combination k1
  have key : (f * a - b * e) * (f * a - b * e) = -(D * D) * (f * f + p * (b * b)) := by
    linear_combination f * f * h1 + b * b * j1 - f * b * k
  have hbb : 0 < b * b := mul_self_pos.mpr hb
  nlinarith [mul_self_nonneg (f * a - b * e), mul_pos hDD (mul_pos hp hbb),
    mul_nonneg hDD.le (mul_self_nonneg f)]

end OMA.P_mo_405874

open OMA.P_mo_405874 in
theorem OMA.solution : type_of% @OMA.S_mo_405874.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p D I J hp hD hI hJ hIJ
    obtain ⟨a, b, c, d⟩ := I
    obtain ⟨e, f, g, h⟩ := J
    simp only [mat2Mul, mat2Id, mat2Scale, Prod.mk.injEq] at hI hJ hIJ
    obtain ⟨h1, h2, h3, h4⟩ := hI
    obtain ⟨j1, j2, j3, j4⟩ := hJ
    obtain ⟨k1, k2, k3, k4⟩ := hIJ
    exact core p D a b c d e f g h hp hD h1 h2 h3 j1 j2 j3 k1 k4
  · intro D I J Z hD hZ hZne hI hJ hIJ
    obtain ⟨a, b, c, d⟩ := I
    obtain ⟨e, f, g, h⟩ := J
    obtain ⟨z1, z2, z3, z4⟩ := Z
    simp only [mat2Mul, mat2Id, mat2Scale, Prod.mk.injEq, ne_eq] at hZ hZne hI hJ hIJ
    obtain ⟨zz1, zz2, zz3, zz4⟩ := hZ
    obtain ⟨i1, i2, i3, i4⟩ := hI
    obtain ⟨j1, j2, j3, j4⟩ := hJ
    obtain ⟨m1, m2, m3, m4⟩ := hIJ
    have hDD : 0 < D * D := mul_pos hD hD
    by_cases hs : z1 + z4 = 0
    · have hz4 : z4 = -z1 := by linarith
      subst hz4
      have key : (a * d - b * c) * (a * d - b * c) = -(D * D) * (D * D) := by
        linear_combination (c * b + d * d) * i1 + D * z1 * i4 - (c * a + d * c) * i2
          - D * z2 * i3 - D * D * zz1
      nlinarith [mul_self_nonneg (a * d - b * c), mul_pos hDD hDD]
    · have hz2 : z2 = 0 := by
        have : z2 * (z1 + z4) = 0 := by linear_combination zz2
        exact (mul_eq_zero.mp this).resolve_right hs
      have hz3 : z3 = 0 := by
        have : z3 * (z1 + z4) = 0 := by linear_combination zz3
        exact (mul_eq_zero.mp this).resolve_right hs
      subst hz2
      subst hz3
      have e1 : (z1 - D) * (z1 + D) = 0 := by linear_combination zz1
      have e4 : (z4 - D) * (z4 + D) = 0 := by linear_combination zz4
      rcases mul_eq_zero.mp e1 with e1 | e1 <;> rcases mul_eq_zero.mp e4 with e4 | e4
      · exact hZne ⟨by linarith, rfl, rfl, by linarith⟩
      · exact hs (by linarith)
      · exact hs (by linarith)
      · have hz1 : z1 = -D := by linarith
        have hz4 : z4 = -D := by linarith
        subst hz1
        subst hz4
        have hD0 : D ≠ 0 := ne_of_gt hD
        refine core 1 D a b c d e f g h one_pos hD (by linear_combination i1)
          (by linear_combination i2) (by linear_combination i3) (by linear_combination j1)
          (by linear_combination j2) (by linear_combination j3) ?_ ?_
        · exact mul_left_cancel₀ hD0 (by linear_combination m1)
        · exact mul_left_cancel₀ hD0 (by linear_combination m4)
  · refine ⟨((0, 1), (0, 0), (0, 0), (0, -1)), ((0, 0), (1, 0), (-1, 0), (0, 0)), ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · intro p
    refine ⟨fun v => (-v.2.1, v.1, -v.2.2.2, v.2.2.1),
      fun v => (-p * v.2.2.1, p * v.2.2.2, v.1, -v.2.1), ?_, ?_, ?_⟩
    · intro v
      obtain ⟨x0, x1, x2, x3⟩ := v
      dsimp only [vec4Scale]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> ring
    · intro v
      obtain ⟨x0, x1, x2, x3⟩ := v
      dsimp only [vec4Scale]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> ring
    · intro v
      obtain ⟨x0, x1, x2, x3⟩ := v
      dsimp only [vec4Scale]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> ring
