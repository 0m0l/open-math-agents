import OMAStatements.S_arxiv_2505_21373
import Mathlib

-- Following the paper. A step D_b^{-n} A D_a^k keeps p and changes q by n p; a step J A⁻¹ J
-- keeps p and sends q to -r, and det = 1 gives q (-r) ≡ 1 (mod p). Along a chain the invariant
-- "p' = p and (q' ≡ q or q q' ≡ 1)" is preserved. Conversely q' = q + n p is one step with
-- k = (s + n r) r' - s' r, and q q' = 1 + p m goes through B = [[p, -q'], [q, -m]] and J B⁻¹ J.

namespace OMA.Proof_arxiv_2505_21373

open OMA.S_arxiv_2505_21373

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

theorem step1 (A : M) (n k : ℤ) :
    (DbNeg n * A * DaPow k) 0 0 = A 0 0 ∧
      (DbNeg n * A * DaPow k) 1 0 = A 1 0 + n * A 0 0 ∧
      (DbNeg n * A * DaPow k).det = A.det := by
  refine ⟨?_, ?_, ?_⟩
  · simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  · simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]; ring
  · rw [Matrix.det_mul, Matrix.det_mul]
    simp [DbNeg, DaPow, Matrix.det_fin_two]

theorem inv_eq (A : M) (h : A.det = 1) : A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul]

theorem step2 (A : M) (h : A.det = 1) :
    (J * A⁻¹ * J) 0 0 = A 0 0 ∧ (J * A⁻¹ * J) 1 0 = -A 0 1 ∧ (J * A⁻¹ * J).det = 1 := by
  rw [inv_eq A h, Matrix.adjugate_fin_two]
  refine ⟨?_, ?_, ?_⟩
  · simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  · simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  · rw [Matrix.det_mul, Matrix.det_mul]
    rw [Matrix.det_fin_two] at h
    simp [J, Matrix.det_fin_two]
    linear_combination h

theorem same (A A' : M) (hA : A.det = 1) (hA' : A'.det = 1) (h00 : A 0 0 = A' 0 0)
    (hd : A 0 0 ∣ A' 1 0 - A 1 0) : OneStep A A' := by
  obtain ⟨n, hn⟩ := hd
  left
  refine ⟨n, (A 1 1 + n * A 0 1) * A' 0 1 - A' 1 1 * A 0 1, ?_⟩
  rw [Matrix.det_fin_two] at hA hA'
  rw [← h00] at hA'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
    try simp only [← h00]
  · linear_combination (-(A' 0 1)) * hA + (A 0 1) * hA' + (A 0 1 * A' 0 1) * hn
  · linear_combination hn
  · linear_combination (A 1 1 + n * A 0 1) * hA' + ((A 1 1 + n * A 0 1) * A' 0 1) * hn -
      (A' 1 1) * hA

theorem main_proof : ∀ A A' : Matrix (Fin 2) (Fin 2) ℤ, A.det = 1 → A'.det = 1 →
    0 ≤ A 0 0 → 0 ≤ A' 0 0 →
    (Relation.ReflTransGen OneStep A A' ↔
      A 0 0 = A' 0 0 ∧
        (Int.ModEq (A 0 0) (A 1 0) (A' 1 0) ∨ Int.ModEq (A 0 0) (A 1 0 * A' 1 0) 1)) := by
  intro A A' hA hA' _ hA'0
  simp only [Int.modEq_iff_dvd]
  constructor
  · intro h
    clear hA' hA'0
    suffices H : A'.det = 1 ∧ A' 0 0 = A 0 0 ∧
        (A 0 0 ∣ A' 1 0 - A 1 0 ∨ A 0 0 ∣ 1 - A 1 0 * A' 1 0) from
      ⟨H.2.1.symm, H.2.2⟩
    induction h with
    | refl => exact ⟨hA, rfl, Or.inl (by simp)⟩
    | tail _ hst ih =>
      rename_i B C _
      obtain ⟨hB, hB0, hBq⟩ := ih
      rcases hst with ⟨n, k, rfl⟩ | rfl
      · obtain ⟨e0, e1, ed⟩ := step1 B n k
        refine ⟨ed.trans hB, e0.trans hB0, ?_⟩
        rw [e1, hB0]
        rcases hBq with ⟨c, hc⟩ | ⟨c, hc⟩
        · exact Or.inl ⟨c + n, by linear_combination hc⟩
        · exact Or.inr ⟨c - A 1 0 * n, by linear_combination hc⟩
      · obtain ⟨e0, e1, ed⟩ := step2 B hB
        refine ⟨ed, e0.trans hB0, ?_⟩
        rw [e1]
        have hdet := hB
        rw [Matrix.det_fin_two, hB0] at hdet
        rcases hBq with ⟨c, hc⟩ | ⟨c, hc⟩
        · refine Or.inr ⟨B 1 1 - c * B 0 1, ?_⟩
          linear_combination -hdet - (B 0 1) * hc
        · refine Or.inl ⟨-(B 0 1) * c - A 1 0 * B 1 1, ?_⟩
          linear_combination (-(B 0 1)) * hc + A 1 0 * hdet
  · rintro ⟨h00, hq | ⟨c, hc⟩⟩
    · exact Relation.ReflTransGen.single (same A A' hA hA' h00 hq)
    · set p := A 0 0
      set q := A 1 0
      set q' := A' 1 0
      let B : M := !![p, -q'; q, c]
      have hBdet : B.det = 1 := by
        simp only [B, Matrix.det_fin_two_of]
        linear_combination -hc
      have hAB : OneStep A B := same A B hA hBdet (by simp [B, p]) (by simp [B, q])
      have hC := step2 B hBdet
      have hBC : OneStep B (J * B⁻¹ * J) := Or.inr rfl
      have hCA : OneStep (J * B⁻¹ * J) A' := by
        refine same _ A' hC.2.2 hA' ?_ ?_
        · rw [hC.1]; simp [B, h00]
        · rw [hC.2.1]; simp [B, q']
      exact (Relation.ReflTransGen.single hAB).tail hBC |>.tail hCA

end OMA.Proof_arxiv_2505_21373

open OMA.Proof_arxiv_2505_21373 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21373.main := main_proof
