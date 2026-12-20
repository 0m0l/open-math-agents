import OMAStatements.S_mo_456836
import Mathlib

namespace OMA.MO456836

open OMA.S_mo_456836

open OMA.S_mo_456836

theorem main' : 
    (∀ (A : SymMat2) (k : ℤ) (x y : ℤ × ℤ),
      det2 (handleSlide12 k A) = det2 A ∧
      linkingNum2 (handleSlide12 k A) (x.1, k * x.1 + x.2) (y.1, k * y.1 + y.2) =
        linkingNum2 A x y) ∧
    (∀ (m eps x y : ℤ), eps * eps = 1 →
      det2 (blowUp1 m eps) = eps * m ∧
      eps * det2 (blowUp1 m eps) = m ∧
      linkingNum2 (blowUp1 m eps) (x, 0) (y, 0) = eps * (x * y) ∧
      eps * linkingNum2 (blowUp1 m eps) (x, 0) (y, 0) = x * y) ∧
    (∀ (p q1 q2 : ℤ), lensHomeoEquiv p q1 q2 → lensHomotopyEquiv p q1 q2) ∧
    (∀ (p q1 q2 q3 u : ℤ),
      lensHomotopyEquiv p q1 q1 ∧
      (lensHomotopyEquiv p q1 q2 → lensHomotopyEquiv p q2 q1) ∧
      ((q2 * u - 1) % p = 0 →
        lensHomotopyEquiv p q1 q2 → lensHomotopyEquiv p q2 q3 →
          lensHomotopyEquiv p q1 q3)) ∧
    (lensHomotopyEquiv 7 1 2 ∧
      ¬ lensHomeoEquiv 7 1 2 ∧
      det2 (chain2 4 2) = 7 ∧
      ∀ x y : ℤ, ((3 * x) * (3 * y) - linkingNum2 (chain2 4 2) (x, 0) (y, 0)) % 7 = 0) ∧
    (det2 (chain2 3 2) = 5 ∧ ¬ lensHomotopyEquiv 5 1 2)
    := by
  have dv1 : ∀ {p W X : ℤ} (c : ℤ), W = c * X → X % p = 0 → W % p = 0 := by
    intro p W X c e hX
    rw [e]
    exact Int.emod_eq_zero_of_dvd (Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero hX) _)
  have dv3 : ∀ {p W X Y Z : ℤ} (c1 c2 c3 : ℤ), W = c1 * Z + c2 * X + c3 * Y →
      Z % p = 0 → X % p = 0 → Y % p = 0 → W % p = 0 := by
    intro p W X Y Z c1 c2 c3 e hZ hX hY
    rw [e]
    exact Int.emod_eq_zero_of_dvd (dvd_add (dvd_add
      (Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero hZ) _)
      (Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero hX) _))
      (Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero hY) _))
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro A k x y
    constructor
    · simp only [OMA.S_mo_456836.det2, OMA.S_mo_456836.handleSlide12]
      ring
    · simp only [OMA.S_mo_456836.linkingNum2, OMA.S_mo_456836.handleSlide12]
      ring
  · intro m eps x y h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [OMA.S_mo_456836.det2, OMA.S_mo_456836.blowUp1]
      ring
    · simp only [OMA.S_mo_456836.det2, OMA.S_mo_456836.blowUp1]
      linear_combination m * h
    · simp only [OMA.S_mo_456836.linkingNum2, OMA.S_mo_456836.blowUp1]
      ring
    · simp only [OMA.S_mo_456836.linkingNum2, OMA.S_mo_456836.blowUp1]
      linear_combination (x * y) * h
  · rintro p q1 q2 (h | h | h | h)
    · exact Exists.intro q1 (Or.inl (dv1 (-q1) (by ring) h))
    · exact Exists.intro q1 (Or.inr (dv1 q1 (by ring) h))
    · exact Exists.intro 1 (Or.inl (dv1 1 (by ring) h))
    · exact Exists.intro 1 (Or.inr (dv1 1 (by ring) h))
  · intro p q1 q2 q3 u
    refine ⟨Exists.intro q1 (Or.inl (by simp)), ?_, ?_⟩
    · rintro ⟨k, h⟩
      refine Exists.intro k ?_
      rw [mul_comm q2 q1]
      exact h
    · rintro hu ⟨k, h12 | h12⟩ ⟨l, h23 | h23⟩
      · exact Exists.intro (k * l * u) (Or.inl (dv3 (-(q1 * q3 * (q2 * u + 1)))
          (u * u * (q2 * q3)) (u * u * (k * k)) (by ring) hu h12 h23))
      · exact Exists.intro (k * l * u) (Or.inr (dv3 (-(q1 * q3 * (q2 * u + 1)))
          (u * u * (q2 * q3)) (u * u * (k * k)) (by ring) hu h12 h23))
      · exact Exists.intro (k * l * u) (Or.inr (dv3 (-(q1 * q3 * (q2 * u + 1)))
          (u * u * (q2 * q3)) (-(u * u * (k * k))) (by ring) hu h12 h23))
      · exact Exists.intro (k * l * u) (Or.inl (dv3 (-(q1 * q3 * (q2 * u + 1)))
          (u * u * (q2 * q3)) (-(u * u * (k * k))) (by ring) hu h12 h23))
  · exact Exists.intro 3 (Or.inl (by decide))
  · unfold OMA.S_mo_456836.lensHomeoEquiv
    decide
  · decide
  · intro x y
    show ((3 * x) * (3 * y) - (x * (2 * y - 1 * 0) + 0 * (-1 * y + 4 * 0))) % 7 = 0
    exact Int.emod_eq_zero_of_dvd (Dvd.intro (x * y) (by ring))
  · decide
  · rintro ⟨k, h⟩
    have h5 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    have hk : (k * k) % 5 = 0 ∨ (k * k) % 5 = 1 ∨ (k * k) % 5 = 4 := by
      rcases h5 with h5 | h5 | h5 | h5 | h5 <;> simp [Int.mul_emod, h5]
    omega

end OMA.MO456836

theorem OMA.solution : type_of% @OMA.S_mo_456836.main := by
  exact OMA.MO456836.main'
