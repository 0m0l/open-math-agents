import OMAStatements.S_mo_394516
import Mathlib

namespace OMA.MO394516

open OMA.S_mo_394516

open OMA.S_mo_394516

theorem main' : 
    (∀ (R : Type) [CommRing R] (A U : Mat4 R), isUnitUpper U → ∀ i₁ i₂ : Fin 4,
      flagMinor2 (matMul A U) i₁ i₂ = flagMinor2 A i₁ i₂) ∧
    (∀ (R : Type) [CommRing R] (A : Mat4 R) (t : Fin 4 → R) (i₁ i₂ : Fin 4),
      flagMinor2 (matMul A (diagMat t)) i₁ i₂ = (t 0 * t 1) * flagMinor2 A i₁ i₂) ∧
    (∀ (R : Type) [CommRing R] (A B : Mat4 R) (i₁ i₂ : Fin 4),
      flagMinor2 (matMul A B) i₁ i₂ =
        minor2 A i₁ i₂ 0 1 * flagMinor2 B 0 1 +
        minor2 A i₁ i₂ 0 2 * flagMinor2 B 0 2 +
        minor2 A i₁ i₂ 0 3 * flagMinor2 B 0 3 +
        minor2 A i₁ i₂ 1 2 * flagMinor2 B 1 2 +
        minor2 A i₁ i₂ 1 3 * flagMinor2 B 1 3 +
        minor2 A i₁ i₂ 2 3 * flagMinor2 B 2 3) ∧
    (∀ (R : Type) [CommRing R] (A : Mat4 R),
      flagMinor2 A 0 1 * flagMinor2 A 2 3 -
      flagMinor2 A 0 2 * flagMinor2 A 1 3 +
      flagMinor2 A 0 3 * flagMinor2 A 1 2 = 0) ∧
    (∀ (R : Type) [CommRing R] (c01 c02 c03 c12 c13 c23 : R),
      (∀ A : Mat4 R,
        c01 * flagMinor2 A 0 1 + c02 * flagMinor2 A 0 2 + c03 * flagMinor2 A 0 3 +
        c12 * flagMinor2 A 1 2 + c13 * flagMinor2 A 1 3 + c23 * flagMinor2 A 2 3 = 0) →
      c01 = 0 ∧ c02 = 0 ∧ c03 = 0 ∧ c12 = 0 ∧ c13 = 0 ∧ c23 = 0)
    := by
  have cb : ∀ (R : Type) [CommRing R] (A B : OMA.S_mo_394516.Mat4 R) (i₁ i₂ : Fin 4),
      OMA.S_mo_394516.flagMinor2 (OMA.S_mo_394516.matMul A B) i₁ i₂ =
        OMA.S_mo_394516.minor2 A i₁ i₂ 0 1 * OMA.S_mo_394516.flagMinor2 B 0 1 +
        OMA.S_mo_394516.minor2 A i₁ i₂ 0 2 * OMA.S_mo_394516.flagMinor2 B 0 2 +
        OMA.S_mo_394516.minor2 A i₁ i₂ 0 3 * OMA.S_mo_394516.flagMinor2 B 0 3 +
        OMA.S_mo_394516.minor2 A i₁ i₂ 1 2 * OMA.S_mo_394516.flagMinor2 B 1 2 +
        OMA.S_mo_394516.minor2 A i₁ i₂ 1 3 * OMA.S_mo_394516.flagMinor2 B 1 3 +
        OMA.S_mo_394516.minor2 A i₁ i₂ 2 3 * OMA.S_mo_394516.flagMinor2 B 2 3 := by
    intro R _ A B i₁ i₂
    simp only [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2, OMA.S_mo_394516.matMul]
    ring
  refine ⟨?_, ?_, cb, ?_, ?_⟩
  · intro R _ A U hU i₁ i₂
    obtain ⟨hd, hl⟩ := hU
    simp only [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2, OMA.S_mo_394516.matMul]
    rw [hd 0, hd 1, hl 1 0 (by decide), hl 2 0 (by decide), hl 3 0 (by decide),
      hl 2 1 (by decide), hl 3 1 (by decide)]
    ring
  · intro R _ A t i₁ i₂
    rw [cb R A (OMA.S_mo_394516.diagMat t) i₁ i₂]
    have d01 : OMA.S_mo_394516.flagMinor2 (OMA.S_mo_394516.diagMat t) 0 1 = t 0 * t 1 := by
      simp [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2, OMA.S_mo_394516.diagMat]
    have d02 : OMA.S_mo_394516.flagMinor2 (OMA.S_mo_394516.diagMat t) 0 2 = 0 := by
      simp [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2, OMA.S_mo_394516.diagMat]
    have d03 : OMA.S_mo_394516.flagMinor2 (OMA.S_mo_394516.diagMat t) 0 3 = 0 := by
      simp [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2, OMA.S_mo_394516.diagMat]
    have d12 : OMA.S_mo_394516.flagMinor2 (OMA.S_mo_394516.diagMat t) 1 2 = 0 := by
      simp [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2, OMA.S_mo_394516.diagMat]
    have d13 : OMA.S_mo_394516.flagMinor2 (OMA.S_mo_394516.diagMat t) 1 3 = 0 := by
      simp [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2, OMA.S_mo_394516.diagMat]
    have d23 : OMA.S_mo_394516.flagMinor2 (OMA.S_mo_394516.diagMat t) 2 3 = 0 := by
      simp [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2, OMA.S_mo_394516.diagMat]
    rw [d01, d02, d03, d12, d13, d23]
    simp only [OMA.S_mo_394516.flagMinor2]
    ring
  · intro R _ A
    simp only [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2]
    ring
  · intro R _ c01 c02 c03 c12 c13 c23 h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2] using
        h (fun i j => if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0)
    · simpa [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2] using
        h (fun i j => if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0)
    · simpa [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2] using
        h (fun i j => if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0)
    · simpa [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2] using
        h (fun i j => if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0)
    · simpa [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2] using
        h (fun i j => if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0)
    · simpa [OMA.S_mo_394516.flagMinor2, OMA.S_mo_394516.minor2] using
        h (fun i j => if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0)

end OMA.MO394516

theorem OMA.solution : type_of% @OMA.S_mo_394516.main := by
  exact OMA.MO394516.main'
