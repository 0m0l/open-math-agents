import OMAStatements.S_mo_257607
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open OMA.S_mo_257607

namespace CayleyProof

variable {F : Type} [Field F]

private lemma assoc (a b : F) (p q r : Quat F) :
    quatMul a b (quatMul a b p q) r = quatMul a b p (quatMul a b q r) := by
  simp only [quatMul, quadAdd, quadMul, quadSmul, quadConj]
  congr 1 <;> congr 1 <;> ring

private lemma conj_mul (a b : F) (p q : Quat F) :
    quatConj (quatMul a b p q) = quatMul a b (quatConj q) (quatConj p) := by
  simp only [quatConj, quatMul, quadAdd, quadMul, quadSmul, quadConj, quadNeg]
  congr 1 <;> congr 1 <;> ring

private lemma conj_conj (p : Quat F) : quatConj (quatConj p) = p := by
  simp only [quatConj, quadConj, quadNeg, neg_neg]

private lemma norm_mul (a b : F) (p q : Quat F) :
    quatNorm a b (quatMul a b p q) = quatNorm a b p * quatNorm a b q := by
  simp only [quatNorm, quadNorm, quatMul, quadAdd, quadMul, quadSmul, quadConj]
  ring

private lemma norm_conj (a b : F) (p : Quat F) :
    quatNorm a b (quatConj p) = quatNorm a b p := by
  simp only [quatNorm, quadNorm, quatConj, quadConj, quadNeg]
  ring

private lemma norm_smul (a b s : F) (p : Quat F) :
    quatNorm a b (quatSmul s p) = s * s * quatNorm a b p := by
  simp only [quatNorm, quadNorm, quatSmul, quadSmul]
  ring

private lemma norm_add (a b : F) (p q : Quat F) :
    quatNorm a b (quatAdd p q) =
      quatNorm a b p + quatNorm a b q + 2 * (quatMul a b p (quatConj q)).fst.re := by
  simp only [quatNorm, quadNorm, quatAdd, quadAdd, quatMul, quadMul, quadSmul,
    quatConj, quadConj, quadNeg]
  ring

private lemma re_comm (a b : F) (p q : Quat F) :
    (quatMul a b p q).fst.re = (quatMul a b q p).fst.re := by
  simp only [quatMul, quadAdd, quadMul, quadSmul, quadConj]
  ring

private lemma re_scale (a b s : F) (p q : Quat F) :
    (quatMul a b p (quatConj (quatSmul s q))).fst.re =
      s * (quatMul a b p (quatConj q)).fst.re := by
  simp only [quatMul, quatConj, quatSmul, quadAdd, quadMul, quadSmul, quadConj, quadNeg]
  ring

private lemma composition (a b c : F) (x y : Oct F) :
    octNorm a b c (octMul a b c x y) = octNorm a b c x * octNorm a b c y := by
  have cross :
      (quatMul a b (quatMul a b x.fst y.fst)
        (quatConj (quatMul a b (quatConj y.snd) x.snd))).fst.re =
      (quatMul a b (quatMul a b y.snd x.fst)
        (quatConj (quatMul a b x.snd (quatConj y.fst)))).fst.re := by
    rw [conj_mul, conj_conj, conj_mul, conj_conj]
    rw [← assoc, re_comm, assoc, assoc]
  simp only [octNorm, octMul, norm_add, norm_mul, norm_smul, norm_conj, re_scale, cross]
  ring

set_option maxHeartbeats 3000000 in
private lemma right_alt (a b c : F) (x y : Oct F) :
    octMul a b c (octMul a b c y x) (octConj x) = octSmul (octNorm a b c x) y := by
  simp only [octMul, octConj, octSmul, octNorm, quatMul, quatConj, quatSmul, quatNorm,
    quatAdd, quatNeg, quadMul, quadConj, quadSmul, quadNorm, quadAdd, quadNeg,
    Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq]
  constructor <;> constructor <;> constructor <;> ring

private lemma zero_mul_oct (a b c : F) (x : Oct F) :
    octMul a b c octZero x = octZero := by
  simp [octMul, octZero, quatAdd, quatMul, quatSmul, quatConj, quadAdd,
    quadMul, quadSmul, quadConj, quadNeg]

private lemma smul_zero_imp (s : F) (u : Oct F)
    (hu : u ≠ octZero) (h : octSmul s u = octZero) : s = 0 := by
  by_contra hs
  apply hu
  rcases u with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
  simpa only [octSmul, octZero, quatSmul, quadSmul, Oct.mk.injEq, Quat.mk.injEq,
    Quad.mk.injEq, mul_eq_zero, hs, false_or] using h

private lemma positive_norm (u : Oct ℚ) :
    0 ≤ octNorm (-1) (-1) (-1) u ∧
    (octNorm (-1) (-1) (-1) u = 0 ↔ u = octZero) := by
  have two (x y : ℚ) : x * x + y * y = 0 ↔ x = 0 ∧ y = 0 := by
    rw [add_eq_zero_iff_of_nonneg (mul_self_nonneg x) (mul_self_nonneg y),
      mul_self_eq_zero, mul_self_eq_zero]
  have pair (x y : ℚ) : 0 ≤ x * x + y * y :=
    add_nonneg (mul_self_nonneg x) (mul_self_nonneg y)
  have four (x y z w : ℚ) : 0 ≤ x * x + y * y + (z * z + w * w) :=
    add_nonneg (pair x y) (pair z w)
  rcases u with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
  simp only [octNorm, quatNorm, quadNorm, neg_one_mul, sub_neg_eq_add, octZero,
    Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq]
  constructor
  · exact add_nonneg (four ..) (four ..)
  · simp only [add_eq_zero_iff_of_nonneg (four ..) (four ..),
      add_eq_zero_iff_of_nonneg (pair ..) (pair ..), two]

private lemma vanishing (v : ℚ × ℚ × Oct ℚ)
    (h : cayleyQuad (-1) (-1) (-1) v = 0) (hs : v.1 + v.2.1 = 0) :
    v = (0, 0, octZero) := by
  obtain ⟨x, y, u⟩ := v
  change x + y = 0 at hs
  have hy : y = -x := eq_neg_of_add_eq_zero_right hs
  subst y
  change x * -x - octNorm (-1) (-1) (-1) u = 0 at h
  rw [mul_neg, sub_eq_add_neg, ← neg_add, neg_eq_zero,
    add_eq_zero_iff_of_nonneg (mul_self_nonneg x) (positive_norm u).1,
    mul_self_eq_zero, (positive_norm u).2] at h
  simp [h.1, h.2]

set_option maxHeartbeats 1000000 in
private lemma combination (s t : ℚ) (v w : ℚ × ℚ × Oct ℚ) :
    cayleyQuad (-1) (-1) (-1) (vecAdd (vecSmul s v) (vecSmul t w)) =
      s * s * cayleyQuad (-1) (-1) (-1) v + s * t * cayleyPolar (-1) (-1) (-1) v w +
      t * t * cayleyQuad (-1) (-1) (-1) w := by
  simp only [cayleyPolar, cayleyQuad, vecAdd, vecSmul, octAdd, octSmul, quatAdd,
    quatSmul, quadAdd, quadSmul, octNorm, quatNorm, quadNorm]
  ring

private lemma dependent (v w : ℚ × ℚ × Oct ℚ)
    (hv : cayleyQuad (-1) (-1) (-1) v = 0)
    (hw : cayleyQuad (-1) (-1) (-1) w = 0)
    (hp : cayleyPolar (-1) (-1) (-1) v w = 0) :
    ∃ s t : ℚ, (s ≠ 0 ∨ t ≠ 0) ∧ vecAdd (vecSmul s v) (vecSmul t w) = (0, 0, octZero) := by
  have aux (s t : ℚ) (hs : s * (v.1 + v.2.1) + t * (w.1 + w.2.1) = 0) :
      vecAdd (vecSmul s v) (vecSmul t w) = (0, 0, octZero) := by
    apply vanishing
    · rw [combination, hv, hw, hp]
      ring
    · simp only [vecAdd, vecSmul]
      rw [← hs]
      ring
  by_cases h : v.1 + v.2.1 = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, aux 1 0 (by simp [h])⟩
  · exact ⟨w.1 + w.2.1, -(v.1 + v.2.1), Or.inr (neg_ne_zero.mpr h), aux _ _ (by ring)⟩

private def basis (i : Fin 5) : F × F × Oct F :=
  let p : Quat F := ⟨⟨if i = 1 then 1 else 0, if i = 2 then 1 else 0⟩,
                     ⟨if i = 3 then 1 else 0, if i = 4 then 1 else 0⟩⟩
  (if i = 0 then 1 else 0, 0, ⟨p, p⟩)

private lemma independent (s : Fin 5 → F)
    (h : vecAdd (vecSmul (s 0) (basis 0))
      (vecAdd (vecSmul (s 1) (basis 1))
        (vecAdd (vecSmul (s 2) (basis 2))
          (vecAdd (vecSmul (s 3) (basis 3)) (vecSmul (s 4) (basis 4))))) = (0, 0, octZero)) :
    ∀ i : Fin 5, s i = 0 := by
  simp +decide only [basis, vecAdd, vecSmul, octAdd, octSmul, octZero, quatAdd, quatSmul,
    quadAdd, quadSmul, if_true, if_false, mul_one, mul_zero, add_zero,
    zero_add, Prod.mk.injEq, Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq] at h
  rcases h with ⟨h0, _, ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, _⟩⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end CayleyProof

open CayleyProof

theorem OMA.solution : type_of% @OMA.S_mo_257607.main := by
  refine ⟨?_, ?_, ?_, dependent, ?_⟩
  · intro F _ a b c ξ₁ ξ₂
    simp [cayleyQuad, octZero, octNorm, quatNorm, quadNorm]
  · intro F _ a b c x y
    exact ⟨composition a b c x y, right_alt a b c x y⟩
  · intro F _ a b c u hu hn
    constructor
    · intro x
      rw [composition, hn, zero_mul]
    · intro z hz
      have h := right_alt a b c z u
      rw [hz, zero_mul_oct] at h
      exact smul_zero_imp _ u hu h.symm
  · intro F _ a b
    refine ⟨basis, ?_, ?_, independent⟩
    · intro i
      simp [basis, cayleyQuad, octNorm]
    · intro i j
      simp [basis, cayleyPolar, cayleyQuad, vecAdd, octAdd, octNorm]
