import OMAStatements.S_mo_362613
import Mathlib.Tactic

open OMA.S_mo_362613

namespace OMA_mo_362613

private lemma mat2_ext {M N : Mat2} (ha : M.a = N.a) (hb : M.b = N.b)
    (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp only [Mat2.mk.injEq]; exact ⟨ha, hb, hc, hd⟩

private lemma mat2_mul_assoc (A B C : Mat2) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  apply mat2_ext <;> simp [Mat2.mul] <;> ring

private lemma mat2_mul_id (A : Mat2) : Mat2.mul A Mat2.id = A := by
  apply mat2_ext <;> simp [Mat2.mul, Mat2.id]

private lemma mat2_id_mul (A : Mat2) : Mat2.mul Mat2.id A = A := by
  apply mat2_ext <;> simp [Mat2.mul, Mat2.id]

private lemma mat2_trace_mul_comm (A B : Mat2) :
    (Mat2.mul A B).trace = (Mat2.mul B A).trace := by
  simp [Mat2.trace, Mat2.mul]; ring

private lemma mat2_det_mul (A B : Mat2) :
    (Mat2.mul A B).det = A.det * B.det := by
  simp [Mat2.det, Mat2.mul]; ring

private lemma mat2_sq_zero_of_wt1 {Θ : Mat2} (h : HasHodgeTateSenWeights Θ 1) :
    Mat2.mul Θ Θ = Mat2.zero := by
  rcases h with ⟨htr, hdet⟩
  simp only [Mat2.trace, Mat2.det, Nat.cast_one, sub_self] at htr hdet
  apply mat2_ext <;> simp only [Mat2.mul, Mat2.zero]
  · linear_combination Θ.a * htr - hdet
  · linear_combination Θ.b * htr
  · linear_combination Θ.c * htr
  · linear_combination Θ.d * htr - hdet

private lemma mat2_pow_one_add {Θ : Mat2} (hsq : Mat2.mul Θ Θ = Mat2.zero) (m : ℕ) :
    Mat2.pow (Mat2.add Mat2.id Θ) m =
      ⟨1 + (m : ℚ) * Θ.a, (m : ℚ) * Θ.b, (m : ℚ) * Θ.c, 1 + (m : ℚ) * Θ.d⟩ := by
  induction m with
  | zero =>
    apply mat2_ext <;> simp [Mat2.pow, Mat2.id]
  | succ m ih =>
    have ha : Θ.a * Θ.a + Θ.b * Θ.c = 0 := congrArg Mat2.a hsq
    have hb : Θ.a * Θ.b + Θ.b * Θ.d = 0 := congrArg Mat2.b hsq
    have hc : Θ.c * Θ.a + Θ.d * Θ.c = 0 := congrArg Mat2.c hsq
    have hd : Θ.c * Θ.b + Θ.d * Θ.d = 0 := congrArg Mat2.d hsq
    rw [Mat2.pow, ih]
    apply mat2_ext <;> simp only [Mat2.mul, Mat2.add, Mat2.id, Nat.cast_add, Nat.cast_one]
    · linear_combination (m : ℚ) * ha
    · linear_combination (m : ℚ) * hb
    · linear_combination (m : ℚ) * hc
    · linear_combination (m : ℚ) * hd

private lemma part1 (k : ℕ) (Θ : Mat2) (hk : 1 < k) (h : HasHodgeTateSenWeights Θ k) :
    IsHodgeTate Θ := by
  rcases h with ⟨htr, hdet⟩
  simp only [Mat2.trace, Mat2.det] at htr hdet
  set lam : ℚ := (k : ℚ) - 1
  have hlam : lam ≠ 0 := by
    have hk' : (1 : ℚ) < (k : ℚ) := by exact_mod_cast hk
    linarith
  by_cases ha : Θ.a ≠ 0
  · set Δ : ℚ := -(Θ.a * lam)
    have hΔ : Δ ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha hlam)
    have hΔeq : Δ = -Θ.b * Θ.c - Θ.a * Θ.a := by grind
    refine ⟨⟨-Θ.b, Θ.a, Θ.a, Θ.c⟩, ⟨Θ.c / Δ, -Θ.a / Δ, -Θ.a / Δ, -Θ.b / Δ⟩, 0, (k : ℤ) - 1,
      ?_, ?_, ?_⟩
    · apply mat2_ext <;> simp only [Mat2.mul, Mat2.id] <;> field_simp <;> grind
    · apply mat2_ext <;> simp only [Mat2.mul, Mat2.id] <;> field_simp <;> grind
    · apply mat2_ext <;> simp only [Mat2.mul, Mat2.diag, Int.cast_zero, Int.cast_sub,
        Int.cast_natCast, Int.cast_one] <;> field_simp <;> grind
  · push Not at ha
    have hd : Θ.d = lam := by linarith
    have hbc : Θ.b * Θ.c = 0 := by
      rw [ha, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet
    rcases mul_eq_zero.mp hbc with hb | hc
    · refine ⟨⟨lam, 0, -Θ.c, 1⟩, ⟨lam⁻¹, 0, Θ.c * lam⁻¹, 1⟩, 0, (k : ℤ) - 1, ?_, ?_, ?_⟩
      · apply mat2_ext <;> simp only [Mat2.mul, Mat2.id] <;> field_simp <;> ring
      · apply mat2_ext <;> simp only [Mat2.mul, Mat2.id] <;> field_simp <;> ring
      · apply mat2_ext <;> simp only [Mat2.mul, Mat2.diag, Int.cast_zero, Int.cast_sub,
          Int.cast_natCast, Int.cast_one, ha, hb, hd] <;> field_simp <;> dsimp only [lam] <;> ring
    · refine ⟨⟨1, Θ.b, 0, lam⟩, ⟨1, -Θ.b * lam⁻¹, 0, lam⁻¹⟩, 0, (k : ℤ) - 1, ?_, ?_, ?_⟩
      · apply mat2_ext <;> simp only [Mat2.mul, Mat2.id] <;> field_simp <;> ring
      · apply mat2_ext <;> simp only [Mat2.mul, Mat2.id] <;> field_simp <;> ring
      · apply mat2_ext <;> simp only [Mat2.mul, Mat2.diag, Int.cast_zero, Int.cast_sub,
          Int.cast_natCast, Int.cast_one, ha, hc, hd] <;> field_simp <;> dsimp only [lam] <;> ring

private lemma part3 (Θ : Mat2) (h : HasHodgeTateSenWeights Θ 1) :
    IsHodgeTate Θ ↔ Θ = Mat2.zero := by
  constructor
  · rintro ⟨P, Q, w₁, w₂, hPQ, hQP, hdiag⟩
    have htr : (w₁ : ℚ) + (w₂ : ℚ) = 0 := by
      have h1 : (Mat2.mul (Mat2.mul Q Θ) P).trace = Θ.trace := by
        rw [mat2_trace_mul_comm, ← mat2_mul_assoc, hPQ, mat2_id_mul]
      rw [hdiag, h.1] at h1
      simpa [Mat2.diag, Mat2.trace] using h1
    have hdet : (w₁ : ℚ) * (w₂ : ℚ) = 0 := by
      have h1 : (Mat2.mul (Mat2.mul Q Θ) P).det = Θ.det := by
        rw [mat2_det_mul, mat2_det_mul]
        have hPQdet : P.det * Q.det = 1 := by
          have := congrArg Mat2.det hPQ
          rw [mat2_det_mul] at this
          simpa [Mat2.det, Mat2.id] using this
        calc Q.det * Θ.det * P.det = Θ.det * (P.det * Q.det) := by ring
          _ = Θ.det := by rw [hPQdet, mul_one]
      rw [hdiag, h.2] at h1
      have h1' : (w₁ : ℚ) * (w₂ : ℚ) - 0 * 0 = 0 := h1
      linarith
    have hw1 : (w₁ : ℚ) = 0 := by
      rcases mul_eq_zero.mp hdet with h1 | h2
      · exact h1
      · linarith
    have hw2 : (w₂ : ℚ) = 0 := by linarith
    have hzero : Mat2.mul (Mat2.mul Q Θ) P = Mat2.zero := by
      rw [hdiag, hw1, hw2]; rfl
    have hΘ : Θ = Mat2.mul (Mat2.mul P (Mat2.mul (Mat2.mul Q Θ) P)) Q := by
      calc Θ = Mat2.mul (Mat2.mul Mat2.id Θ) Mat2.id := by rw [mat2_id_mul, mat2_mul_id]
        _ = Mat2.mul (Mat2.mul (Mat2.mul P Q) Θ) (Mat2.mul P Q) := by rw [hPQ]
        _ = Mat2.mul (Mat2.mul P (Mat2.mul (Mat2.mul Q Θ) P)) Q := by
            simp only [mat2_mul_assoc]
    rw [hΘ, hzero]
    apply mat2_ext <;> simp [Mat2.mul, Mat2.zero]
  · intro h0
    subst h0
    refine ⟨Mat2.id, Mat2.id, 0, 0, ?_, ?_, ?_⟩ <;>
      apply mat2_ext <;> simp [Mat2.mul, Mat2.id, Mat2.zero, Mat2.diag]

private lemma part2 (Θ : Mat2) (h : HasHodgeTateSenWeights Θ 1) (hm : HasFiniteMonodromy Θ) :
    IsHodgeTate Θ := by
  rw [part3 Θ h]
  rcases hm with ⟨m, hmpos, hpow⟩
  rw [mat2_pow_one_add (mat2_sq_zero_of_wt1 h) m] at hpow
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hmpos)
  have ha : 1 + (m : ℚ) * Θ.a = 1 := congrArg Mat2.a hpow
  have hb : (m : ℚ) * Θ.b = 0 := congrArg Mat2.b hpow
  have hc : (m : ℚ) * Θ.c = 0 := congrArg Mat2.c hpow
  have hd : 1 + (m : ℚ) * Θ.d = 1 := congrArg Mat2.d hpow
  apply mat2_ext
  · exact (mul_eq_zero.mp (by linarith : (m : ℚ) * Θ.a = 0)).resolve_left hm0
  · exact (mul_eq_zero.mp hb).resolve_left hm0
  · exact (mul_eq_zero.mp hc).resolve_left hm0
  · exact (mul_eq_zero.mp (by linarith : (m : ℚ) * Θ.d = 0)).resolve_left hm0

private lemma part4 :
    ¬ (∀ Θ : Mat2, HasHodgeTateSenWeights Θ 1 → IsTriangulineWeight1 Θ → IsHodgeTate Θ) := by
  intro hall
  let Θ : Mat2 := ⟨0, 1, 0, 0⟩
  have hwt : HasHodgeTateSenWeights Θ 1 := by
    simp [HasHodgeTateSenWeights, Mat2.trace, Mat2.det, Θ]
  have htri : IsTriangulineWeight1 Θ := by
    simp [IsTriangulineWeight1, Θ]
  have hHT := hall Θ hwt htri
  have h0 := (part3 Θ hwt).mp hHT
  have h1 : (1 : ℚ) = 0 := congrArg Mat2.b h0
  norm_num at h1

end OMA_mo_362613

theorem OMA.solution : type_of% @OMA.S_mo_362613.main :=
  ⟨OMA_mo_362613.part1, OMA_mo_362613.part2, OMA_mo_362613.part3, OMA_mo_362613.part4⟩
