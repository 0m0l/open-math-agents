import OMAStatements.S_arxiv_2505_21373
import Mathlib

namespace OMA.P_arxiv_2505_21373

open OMA.S_arxiv_2505_21373

lemma move1_eq (B : Matrix (Fin 2) (Fin 2) ℤ) (n k : ℤ) :
    DbNeg n * B * DaPow k = !![B 0 0, B 0 0 * k + B 0 1;
      n * B 0 0 + B 1 0, (n * B 0 0 + B 1 0) * k + (n * B 0 1 + B 1 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

lemma jmove_eq (B : Matrix (Fin 2) (Fin 2) ℤ) (h : B.det = 1) :
    J * B⁻¹ * J = !![B 0 0, -B 1 0; -B 0 1, B 1 1] := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two]

lemma det_entries (B : Matrix (Fin 2) (Fin 2) ℤ) (h : B.det = 1) :
    B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
  rw [Matrix.det_fin_two] at h
  exact h

lemma move1_det (B : Matrix (Fin 2) (Fin 2) ℤ) (n k : ℤ) (h : B.det = 1) :
    (DbNeg n * B * DaPow k).det = 1 := by
  have := det_entries B h
  rw [move1_eq, Matrix.det_fin_two_of]
  linear_combination this

lemma jmove_det (B : Matrix (Fin 2) (Fin 2) ℤ) (h : B.det = 1) :
    (J * B⁻¹ * J).det = 1 := by
  have := det_entries B h
  rw [jmove_eq B h, Matrix.det_fin_two_of]
  linear_combination this

lemma step_same (B C : Matrix (Fin 2) (Fin 2) ℤ) (hB : B.det = 1) (hC : C.det = 1)
    (h0 : B 0 0 = C 0 0) (h1 : Int.ModEq (B 0 0) (B 1 0) (C 1 0)) : OneStep B C := by
  have dB := det_entries B hB
  have dC := det_entries C hC
  rw [← h0] at dC
  obtain ⟨n, hn⟩ := h1.dvd
  left
  refine ⟨n, (n * B 0 1 + B 1 1) * C 0 1 - B 0 1 * C 1 1, ?_⟩
  rw [move1_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · exact h0.symm
  · linear_combination -(C 0 1 * dB - B 0 1 * dC - B 0 1 * C 0 1 * hn)
  · linear_combination hn
  · linear_combination (n * B 0 1 + B 1 1) * dC - C 1 1 * dB + C 0 1 * (n * B 0 1 + B 1 1) * hn

lemma invariant (A B C : Matrix (Fin 2) (Fin 2) ℤ)
    (hB : B.det = 1 ∧ B 0 0 = A 0 0 ∧
      (Int.ModEq (A 0 0) (A 1 0) (B 1 0) ∨ Int.ModEq (A 0 0) (A 1 0 * B 1 0) 1))
    (hs : OneStep B C) :
    C.det = 1 ∧ C 0 0 = A 0 0 ∧
      (Int.ModEq (A 0 0) (A 1 0) (C 1 0) ∨ Int.ModEq (A 0 0) (A 1 0 * C 1 0) 1) := by
  obtain ⟨hdet, hp, hq⟩ := hB
  rcases hs with ⟨n, k, rfl⟩ | rfl
  · refine ⟨move1_det B n k hdet, ?_, ?_⟩
    · rw [move1_eq]; simpa using hp
    · have e : (DbNeg n * B * DaPow k) 1 0 = B 1 0 + A 0 0 * n := by
        rw [move1_eq]; simp; rw [hp]; ring
      have hm : Int.ModEq (A 0 0) (B 1 0) (B 1 0 + A 0 0 * n) := by
        unfold Int.ModEq
        rw [Int.add_mul_emod_self_left]
      rw [e]
      rcases hq with h | h
      · exact Or.inl (h.trans hm)
      · exact Or.inr ((hm.mul_left _).symm.trans h)
  · have dB := det_entries B hdet
    refine ⟨jmove_det B hdet, ?_, ?_⟩
    · rw [jmove_eq B hdet]; simpa using hp
    · have e : (J * B⁻¹ * J) 1 0 = -B 0 1 := by
        rw [jmove_eq B hdet]; simp
      have key : Int.ModEq (A 0 0) (B 1 0 * -B 0 1) 1 := by
        rw [Int.modEq_iff_dvd]
        exact ⟨B 1 1, by rw [← hp]; linear_combination -dB⟩
      rw [e]
      rcases hq with h | h
      · exact Or.inr ((h.mul_right _).trans key)
      · left
        calc A 1 0 = A 1 0 * 1 := by ring
          _ ≡ A 1 0 * (B 1 0 * -B 0 1) [ZMOD A 0 0] := (key.symm.mul_left _)
          _ = (A 1 0 * B 1 0) * -B 0 1 := by ring
          _ ≡ 1 * -B 0 1 [ZMOD A 0 0] := h.mul_right _
          _ = -B 0 1 := by ring

theorem solution_main : type_of% @OMA.S_arxiv_2505_21373.main := by
  intro A A' hA hA' hp hp'
  constructor
  · intro h
    clear hA' hp'
    have P : A'.det = 1 ∧ A' 0 0 = A 0 0 ∧
        (Int.ModEq (A 0 0) (A 1 0) (A' 1 0) ∨ Int.ModEq (A 0 0) (A 1 0 * A' 1 0) 1) := by
      induction h with
      | refl => exact ⟨hA, rfl, Or.inl rfl⟩
      | tail _ hs ih => exact invariant A _ _ ih hs
    exact ⟨P.2.1.symm, P.2.2⟩
  · rintro ⟨h0, h | h⟩
    · exact Relation.ReflTransGen.single (step_same A A' hA hA' h0 h)
    · have dA := det_entries A hA
      have hC0 : (J * A⁻¹ * J) 0 0 = A 0 0 := by rw [jmove_eq A hA]; simp
      have hC1 : (J * A⁻¹ * J) 1 0 = -A 0 1 := by rw [jmove_eq A hA]; simp
      have key : Int.ModEq (A 0 0) (A 1 0 * -A 0 1) 1 := by
        rw [Int.modEq_iff_dvd]
        exact ⟨A 1 1, by linear_combination -dA⟩
      have hm : Int.ModEq (A 0 0) (-A 0 1) (A' 1 0) := by
        calc -A 0 1 = -A 0 1 * 1 := by ring
          _ ≡ -A 0 1 * (A 1 0 * A' 1 0) [ZMOD A 0 0] := (h.symm.mul_left _)
          _ = (A 1 0 * -A 0 1) * A' 1 0 := by ring
          _ ≡ 1 * A' 1 0 [ZMOD A 0 0] := key.mul_right _
          _ = A' 1 0 := by ring
      refine Relation.ReflTransGen.head (Or.inr rfl) ?_
      refine Relation.ReflTransGen.single (step_same _ A' (jmove_det A hA) hA' ?_ ?_)
      · rw [hC0, h0]
      · rw [hC0, hC1]; exact hm

end OMA.P_arxiv_2505_21373

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21373.main :=
  OMA.P_arxiv_2505_21373.solution_main
