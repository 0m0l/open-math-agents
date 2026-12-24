import OMAStatements.S_mo_257607
import Mathlib

namespace OMA.P_mo_257607
open OMA.S_mo_257607

theorem sq8 (a1 a2 a3 a4 a5 a6 a7 a8 : ℚ)
    (h : a1^2+a2^2+a3^2+a4^2+a5^2+a6^2+a7^2+a8^2 = 0) :
    a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 0 ∧ a8 = 0 := by
  have p1 := sq_nonneg a1; have p2 := sq_nonneg a2; have p3 := sq_nonneg a3
  have p4 := sq_nonneg a4; have p5 := sq_nonneg a5; have p6 := sq_nonneg a6
  have p7 := sq_nonneg a7; have p8 := sq_nonneg a8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply pow_eq_zero_iff (n := 2) (by norm_num) |>.1 <;>
    linarith

set_option maxHeartbeats 1000000 in
theorem part4 : ∀ v w : ℚ × ℚ × Oct ℚ,
      cayleyQuad (-1) (-1) (-1) v = 0 →
      cayleyQuad (-1) (-1) (-1) w = 0 →
      cayleyPolar (-1) (-1) (-1) v w = 0 →
      ∃ s t : ℚ, (s ≠ 0 ∨ t ≠ 0) ∧ vecAdd (vecSmul s v) (vecSmul t w) = (0, 0, octZero) := by
  rintro ⟨v1, v2, ⟨⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩, ⟨⟨x5, x6⟩, ⟨x7, x8⟩⟩⟩⟩
    ⟨w1, w2, ⟨⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩, ⟨⟨y5, y6⟩, ⟨y7, y8⟩⟩⟩⟩ hv hw hp
  simp only [cayleyPolar, cayleyQuad, vecAdd, octAdd, octNorm, quatNorm, quatAdd, quadNorm,
    quadAdd] at hv hw hp
  have hv' : v1 * v2 = x1^2+x2^2+x3^2+x4^2+x5^2+x6^2+x7^2+x8^2 := by linear_combination hv
  have hw' : w1 * w2 = y1^2+y2^2+y3^2+y4^2+y5^2+y6^2+y7^2+y8^2 := by linear_combination hw
  have hp' : v1 * w2 + w1 * v2 = 2 * (x1*y1+x2*y2+x3*y3+x4*y4+x5*y5+x6*y6+x7*y7+x8*y8) := by
    linear_combination hp
  simp only [vecAdd, vecSmul, octAdd, octSmul, quatAdd, quatSmul, quadAdd, quadSmul, octZero,
    Prod.mk.injEq, Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq]
  by_cases h0 : v1 = 0 ∧ w1 = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have hx := sq8 x1 x2 x3 x4 x5 x6 x7 x8 (by linear_combination -hv')
    have hy := sq8 y1 y2 y3 y4 y5 y6 y7 y8 (by linear_combination -hw')
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hy
    by_cases h2 : v2 = 0 ∧ w2 = 0
    · obtain ⟨rfl, rfl⟩ := h2
      exact ⟨1, 0, Or.inl one_ne_zero, by simp⟩
    · refine ⟨w2, -v2, ?_, by simp; ring⟩
      by_contra hc
      simp only [not_or, not_not, neg_eq_zero] at hc
      exact h2 ⟨hc.2, hc.1⟩
  · have hsq : (w1*x1 - v1*y1)^2 + (w1*x2 - v1*y2)^2 + (w1*x3 - v1*y3)^2 + (w1*x4 - v1*y4)^2 +
        (w1*x5 - v1*y5)^2 + (w1*x6 - v1*y6)^2 + (w1*x7 - v1*y7)^2 + (w1*x8 - v1*y8)^2 = 0 := by
      linear_combination (-w1^2) * hv' + (-v1^2) * hw' + (v1 * w1) * hp'
    obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := sq8 _ _ _ _ _ _ _ _ hsq
    have hu1 : v1 * (w1 * v2 - v1 * w2) = 0 := by
      linear_combination 2 * w1 * hv' - v1 * hp' + 2*x1*z1 + 2*x2*z2 + 2*x3*z3 + 2*x4*z4 +
        2*x5*z5 + 2*x6*z6 + 2*x7*z7 + 2*x8*z8
    have hu2 : w1 * (w1 * v2 - v1 * w2) = 0 := by
      linear_combination -2 * v1 * hw' + w1 * hp' + 2*y1*z1 + 2*y2*z2 + 2*y3*z3 + 2*y4*z4 +
        2*y5*z5 + 2*y6*z6 + 2*y7*z7 + 2*y8*z8
    have hu : w1 * v2 - v1 * w2 = 0 := by
      rcases not_and_or.1 h0 with h | h
      · exact (mul_eq_zero.1 hu1).resolve_left h
      · exact (mul_eq_zero.1 hu2).resolve_left h
    refine ⟨w1, -v1, ?_, ?_⟩
    · rcases not_and_or.1 h0 with h | h
      · exact Or.inr (neg_ne_zero.2 h)
      · exact Or.inl h
    · refine ⟨by ring, by linear_combination hu, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩⟩
      · linear_combination z1
      · linear_combination z2
      · linear_combination z3
      · linear_combination z4
      · linear_combination z5
      · linear_combination z6
      · linear_combination z7
      · linear_combination z8

end OMA.P_mo_257607

open OMA.S_mo_257607 OMA.P_mo_257607 in
/-- Everything is coordinatewise algebra: Cayley-Dickson identities by ring, Pfister kernel via right alternativity, the anisotropic case via vanishing of a sum of squares, and an explicit split totally isotropic 5-frame. -/
theorem OMA.solution : type_of% @OMA.S_mo_257607.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ a b c ξ₁ ξ₂
    simp only [cayleyQuad, octNorm, quatNorm, quadNorm, octZero]
    constructor <;> ring
  · intro F _ a b c x y
    obtain ⟨⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩, ⟨⟨x5, x6⟩, ⟨x7, x8⟩⟩⟩ := x
    obtain ⟨⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩, ⟨⟨y5, y6⟩, ⟨y7, y8⟩⟩⟩ := y
    simp only [octSmul, octConj, octMul, octNorm, quatNorm, quatAdd, quatSmul, quatNeg,
      quatConj, quatMul, quadNorm, quadAdd, quadSmul, quadNeg, quadConj, quadMul,
      Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq]
    refine ⟨by ring, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩⟩ <;> ring
  · intro F _ a b c u hu hN
    have mult : ∀ x y : Oct F, octNorm a b c (octMul a b c x y) = octNorm a b c x * octNorm a b c y := by
      intro x y
      obtain ⟨⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩, ⟨⟨x5, x6⟩, ⟨x7, x8⟩⟩⟩ := x
      obtain ⟨⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩, ⟨⟨y5, y6⟩, ⟨y7, y8⟩⟩⟩ := y
      simp only [octMul, octNorm, quatNorm, quatAdd, quatSmul, quatNeg,
        quatConj, quatMul, quadNorm, quadAdd, quadSmul, quadNeg, quadConj, quadMul]
      ring
    have ralt : ∀ x y : Oct F, octMul a b c (octMul a b c y x) (octConj x) = octSmul (octNorm a b c x) y := by
      intro x y
      obtain ⟨⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩, ⟨⟨x5, x6⟩, ⟨x7, x8⟩⟩⟩ := x
      obtain ⟨⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩, ⟨⟨y5, y6⟩, ⟨y7, y8⟩⟩⟩ := y
      simp only [octSmul, octConj, octMul, octNorm, quatNorm, quatAdd, quatSmul, quatNeg,
        quatConj, quatMul, quadNorm, quadAdd, quadSmul, quadNeg, quadConj, quadMul,
        Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
    refine ⟨fun x => by rw [mult, hN, zero_mul], fun z hz => ?_⟩
    have h := ralt z u
    rw [hz] at h
    by_contra hn
    apply hu
    obtain ⟨⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩, ⟨⟨u5, u6⟩, ⟨u7, u8⟩⟩⟩ := u
    obtain ⟨⟨⟨z1, z2⟩, ⟨z3, z4⟩⟩, ⟨⟨z5, z6⟩, ⟨z7, z8⟩⟩⟩ := z
    simp only [octZero, octSmul, octConj, octMul, quatAdd, quatSmul, quatNeg,
      quatConj, quatMul, quadAdd, quadSmul, quadNeg, quadConj, quadMul,
      Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq] at h ⊢
    simp only [mul_zero, zero_mul, add_zero, neg_zero, zero_add] at h
    simp only [eq_comm (a := (0 : F)), mul_eq_zero, hn, false_or] at h
    simp [h]
  · exact part4
  · intro F _ a b
    refine ⟨![(1, 0, octZero),
      (0, 0, ⟨⟨⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩⟩⟩),
      (0, 0, ⟨⟨⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 1⟩, ⟨0, 0⟩⟩⟩),
      (0, 0, ⟨⟨⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩⟩⟩),
      (0, 0, ⟨⟨⟨0, 0⟩, ⟨0, 1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 1⟩⟩⟩)], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [cayleyQuad, octNorm, quatNorm, quadNorm, octZero]
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [cayleyPolar, cayleyQuad, vecAdd, octAdd, quatAdd, quadAdd, octNorm, quatNorm,
          quadNorm, octZero] <;> ring
    · intro s hs
      simp [vecAdd, vecSmul, octAdd, octSmul, quatAdd, quatSmul, quadAdd, quadSmul, octZero] at hs
      intro i
      fin_cases i <;> simp [hs]
