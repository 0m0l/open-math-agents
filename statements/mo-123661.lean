import Mathlib

namespace OMA.S_mo_123661

/-!
MathOverflow 123661: Outer automorphisms of Borel subgroup
https://mathoverflow.net/questions/123661

Let `B(2, F)` be the Borel subgroup of upper triangular matrices in `SL₂(F)` over a field `F`.
Every unit `c : Fˣ` induces a diagonal conjugation automorphism `diagAuto c` of `B(2, F)`
mapping `!![a, b; 0, d]` to `!![a, c * b; 0, d]`.
We prove:
1. For every field `F` and every `c : Fˣ`, `diagAuto c` is an inner automorphism of `B(2, F)`
   if and only if `c` is a square in `Fˣ` (`∃ u : Fˣ, u ^ 2 = c`).
2. In particular, over the finite field `𝔽₃ = ZMod 3`, `diagAuto (-1)` is an outer automorphism
   of `B(2, 𝔽₃)` (not an inner automorphism).
-/

def borelSL2 (F : Type*) [Field F] : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F) where
  carrier := { M | M.1 1 0 = 0 }
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB
    change A.1 1 0 = 0 at hA
    change B.1 1 0 = 0 at hB
    change (A.1 * B.1) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
    ring
  inv_mem' := by
    intro A hA
    change A.1 1 0 = 0 at hA
    change (A⁻¹).1 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [hA]

def diagAuto (F : Type*) [Field F] (c : Fˣ) : borelSL2 F ≃* borelSL2 F where
  toFun M :=
    ⟨⟨!![M.1.1 0 0, (c : F) * M.1.1 0 1; 0, M.1.1 1 1], by
      have hdet : M.1.1.det = 1 := M.1.2
      rw [Matrix.det_fin_two] at hdet
      have h0 : M.1.1 1 0 = 0 := M.2
      rw [Matrix.det_fin_two]
      simpa [h0] using hdet⟩, by
      change (!![M.1.1 0 0, (c : F) * M.1.1 0 1; 0, M.1.1 1 1] : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
      simp⟩
  invFun M :=
    ⟨⟨!![M.1.1 0 0, (c⁻¹ : Fˣ) * M.1.1 0 1; 0, M.1.1 1 1], by
      have hdet : M.1.1.det = 1 := M.1.2
      rw [Matrix.det_fin_two] at hdet
      have h0 : M.1.1 1 0 = 0 := M.2
      rw [Matrix.det_fin_two]
      simpa [h0] using hdet⟩, by
      change (!![M.1.1 0 0, (c⁻¹ : Fˣ) * M.1.1 0 1; 0, M.1.1 1 1] : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
      simp⟩
  left_inv M := by
    ext i j
    have h0 : M.1.1 1 0 = 0 := M.2
    fin_cases i <;> fin_cases j <;> simp [h0]
  right_inv M := by
    ext i j
    have h0 : M.1.1 1 0 = 0 := M.2
    fin_cases i <;> fin_cases j <;> simp [h0]
  map_mul' A B := by
    ext i j
    have hA : A.1.1 1 0 = 0 := A.2
    have hB : B.1.1 1 0 = 0 := B.2
    change (!![(A.1.1 * B.1.1) 0 0, (c : F) * (A.1.1 * B.1.1) 0 1; 0, (A.1.1 * B.1.1) 1 1] :
      Matrix (Fin 2) (Fin 2) F) i j =
      ((!![A.1.1 0 0, (c : F) * A.1.1 0 1; 0, A.1.1 1 1] : Matrix (Fin 2) (Fin 2) F) *
       (!![B.1.1 0 0, (c : F) * B.1.1 0 1; 0, B.1.1 1 1] : Matrix (Fin 2) (Fin 2) F)) i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB] <;> ring

theorem main :
    (∀ (F : Type*) [Field F] (c : Fˣ),
      (∃ P : borelSL2 F, ∀ M : borelSL2 F, diagAuto F c M = P * M * P⁻¹) ↔
        ∃ u : Fˣ, u ^ 2 = c) ∧
    (¬ ∃ P : borelSL2 (ZMod 3),
      ∀ M : borelSL2 (ZMod 3), diagAuto (ZMod 3) (-1 : (ZMod 3)ˣ) M = P * M * P⁻¹) := by
  sorry

end OMA.S_mo_123661
