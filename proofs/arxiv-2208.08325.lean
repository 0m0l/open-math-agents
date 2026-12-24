import OMAStatements.S_arxiv_2208_08325
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2208_08325

lemma vanish {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b c : K) :
    evalConic (humbertCoeffs a b c) (qPt a b) = 0 ∧
    evalConic (humbertCoeffs a b c) (qPt b c) = 0 ∧
    evalConic (humbertCoeffs a b c) (qPt c 0) = 0 ∧
    evalConic (humbertCoeffs a b c) (qPt 0 1) = 0 ∧
    evalConic (humbertCoeffs a b c) (qPt 1 a) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [evalConic, qPt, humbertCoeffs] <;> ring

/-- A conic through the five points with zero first coefficient is zero. -/
lemma zero_of {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b c : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (e : Fin 6 → K) (e0 : e 0 = 0)
    (h1 : evalConic e (qPt a b) = 0) (h2' : evalConic e (qPt b c) = 0)
    (h3 : evalConic e (qPt c 0) = 0) (h4 : evalConic e (qPt 0 1) = 0)
    (h5 : evalConic e (qPt 1 a) = 0) : ∀ j, e j = 0 := by
  simp only [evalConic, qPt, e0] at h1 h2' h3 h4 h5
  have e4 : e 4 = 0 := by
    have : (2 * (c - 1)) * e 4 = 0 := by linear_combination h4 - h3
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 (sub_ne_zero.mpr hc1))
  have e2 : e 2 = 0 := by
    have : (2 * 2) * e 2 = 0 := by linear_combination h4 + 2 * e4
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 h2)
  rw [e4, e2] at h1 h2' h5
  have k1 : 2 * (a * b) * e 1 - (a + b) * e 3 + 2 * e 5 = 0 := by
    have : (2 * (a * b)) * (2 * (a * b) * e 1 - (a + b) * e 3 + 2 * e 5) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 (mul_ne_zero ha hb))
  have k2 : 2 * (b * c) * e 1 - (b + c) * e 3 + 2 * e 5 = 0 := by
    have : (2 * (b * c)) * (2 * (b * c) * e 1 - (b + c) * e 3 + 2 * e 5) = 0 := by
      linear_combination h2'
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 (mul_ne_zero hb hc))
  have k3 : 2 * a * e 1 - (1 + a) * e 3 + 2 * e 5 = 0 := by
    have : (2 * a) * (2 * a * e 1 - (1 + a) * e 3 + 2 * e 5) = 0 := by
      linear_combination h5
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 ha)
  have m1 : 2 * b * e 1 - e 3 = 0 := by
    have : (a - c) * (2 * b * e 1 - e 3) = 0 := by linear_combination k1 - k2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hac)
  have m2 : 2 * a * e 1 - e 3 = 0 := by
    have : (b - 1) * (2 * a * e 1 - e 3) = 0 := by linear_combination k1 - k3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hb1)
  have e1 : e 1 = 0 := by
    have : (2 * (a - b)) * e 1 = 0 := by linear_combination m2 - m1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 (sub_ne_zero.mpr hab))
  have e3 : e 3 = 0 := by linear_combination 2 * a * e1 - m2
  have e5 : e 5 = 0 := by
    have : 2 * e 5 = 0 := by linear_combination k3 - 2 * a * e1 + (1 + a) * e3
    exact (mul_eq_zero.mp this).resolve_left h2
  intro j
  fin_cases j <;> assumption

lemma comb {K : Type*} [Field K] (p c : Fin 6 → K) (u v : K) (q : K × K × K)
    (hp : evalConic p q = 0) (hc : evalConic c q = 0) :
    evalConic (fun j => u * c j - v * p j) q = 0 := by
  simp only [evalConic] at *
  linear_combination u * hc - v * hp

end OMA_Helpers

open OMA.S_arxiv_2208_08325 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_08325.main := by
  intro K _ h2 a₁ a₂ a₃
  refine ⟨?_, ?_, ?_, vanish h2 a₁ a₂ a₃, ?_, ?_⟩
  · intro a
    refine ⟨by simp only [tanLine]; ring, by ring, ?_⟩
    intro x y z h
    simp only [tanLine] at h
    linear_combination z * h
  · intro a b hab
    refine ⟨by simp only [tanLine, qPt]; ring, by simp only [tanLine, qPt]; ring, ?_⟩
    intro x y z h h'
    simp only [tanLine] at h h'
    have hx : 2 * x + (a + b) * z = 0 := by
      have : (a - b) * (2 * x + (a + b) * z) = 0 := by linear_combination h - h'
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)
    have hz : z / 2 * 2 = z := div_mul_cancel₀ z h2
    refine ⟨z / 2, ?_⟩
    simp only [qPt, Prod.mk.injEq]
    refine ⟨?_, ?_, hz.symm⟩
    · apply mul_left_cancel₀ h2
      linear_combination hx + (a + b) * hz
    · linear_combination h - a * hx - a * b * hz
  · intro a x y z h hz
    simp only [tanLine] at h
    simp only [Prod.mk.injEq]
    refine ⟨by ring, by linear_combination h - a ^ 2 * hz, by rw [hz]; ring⟩
  · intro ha hb hc _ hb1 hc1 hab _ hac
    have p0 : humbertCoeffs a₁ a₂ a₃ 0 ≠ 0 := by
      have h4 : (4 : K) ≠ 0 := by
        have := mul_ne_zero h2 h2
        norm_num at this ⊢
        exact this
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 ha) hb) hc)
        (sub_ne_zero.mpr hab)
    obtain ⟨v1, v2, v3, v4, v5⟩ := vanish h2 a₁ a₂ a₃
    generalize humbertCoeffs a₁ a₂ a₃ = p at *
    refine ⟨p0, ?_, ?_, ?_⟩
    · intro c h1 h2' h3 h4 h5
      have key := zero_of h2 a₁ a₂ a₃ ha hb hc hb1 hc1 hab hac
        (fun j => p 0 * c j - c 0 * p j) (by ring)
        (comb _ _ _ _ _ v1 h1) (comb _ _ _ _ _ v2 h2') (comb _ _ _ _ _ v3 h3)
        (comb _ _ _ _ _ v4 h4) (comb _ _ _ _ _ v5 h5)
      refine ⟨c 0 / p 0, fun j => ?_⟩
      have := key j
      field_simp
      linear_combination this
    · rintro ⟨t, ht⟩
      have t1 := ht 0 1
      have t2 := ht 1 1
      have t3 := ht 1 0
      simp only [evalConic] at t1 t2 t3
      have q1 : p 1 = p 0 * t ^ 2 := by linear_combination t1
      have q3 : p 3 = 2 * p 0 * t := by linear_combination t2 - t1
      rw [q1, q3]; ring
    · intro h
      refine ⟨p 3 / (2 * p 0), fun x y => ?_⟩
      simp only [evalConic]
      field_simp
      linear_combination (-y ^ 2) * h
  · simp only [evalConic, qPt, printedCoeffs]
    norm_num
