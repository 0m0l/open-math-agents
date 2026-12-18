import OMAStatements.S_mo_296890
import Mathlib
-- Credit: @pankajarm

namespace OMA.X209w7A

theorem skew_form {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]
    (Ω : Matrix (Fin 4) (Fin 4) F) (h : Ω.transpose = -Ω) :
    Ω = !![0, Ω 0 1, Ω 0 2, Ω 0 3;
           -Ω 0 1, 0, Ω 1 2, Ω 1 3;
           -Ω 0 2, -Ω 1 2, 0, Ω 2 3;
           -Ω 0 3, -Ω 1 3, -Ω 2 3, 0] := by
  have hs : ∀ i j, Ω j i = -Ω i j := fun i j => by
    have := congrFun (congrFun h i) j
    simpa [Matrix.transpose_apply] using this
  have hd : ∀ i, Ω i i = 0 := fun i => by
    have := hs i i
    have h2 : (2 : F) * Ω i i = 0 := by linarith
    simpa using h2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd] <;> exact hs _ _

theorem pf_det {F : Type*} [CommRing F] (a b c d e f : F) :
    Matrix.det !![(0:F), a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]
      = (a * f - b * e + c * d) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

theorem pf_equiv {F : Type*} [CommRing F] (a b c d e f : F) (Q : Matrix (Fin 4) (Fin 4) F) :
    let M := Q.transpose * !![(0:F), a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] * Q
    M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 = Q.det * (a * f - b * e + c * d) := by
  intro M
  rw [Matrix.det_succ_row_zero]
  simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.det_fin_three]
  simp [Matrix.submatrix, Fin.succAbove]
  ring

theorem dsum {F : Type*} [Field F] (n : ℕ) (κ : Fin n → F) :
    ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2
      = 2 * (n : F) * ∑ i : Fin n, κ i ^ 2 - 2 * (∑ i : Fin n, κ i) ^ 2 := by
  have h1 : ∀ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2
      = (n : F) * κ i ^ 2 - 2 * κ i * ∑ j : Fin n, κ j + ∑ j : Fin n, κ j ^ 2 := by
    intro i
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem part3 {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F] (n : ℕ) (κ : Fin n → F) :
    let c₁ : F := ∑ i : Fin n, κ i
    let c₂ : F := (c₁ ^ 2 - ∑ i : Fin n, (κ i) ^ 2) / 2
    2 * (((n : F) - 1) * c₁ ^ 2 - 2 * (n : F) * c₂) =
      ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 ∧
    2 * (n : F) * c₂ ≤ ((n : F) - 1) * c₁ ^ 2 ∧
    (2 * (n : F) * c₂ = ((n : F) - 1) * c₁ ^ 2 ↔ ∀ i j : Fin n, κ i = κ j) := by
  intro c₁ c₂
  have hid : 2 * (((n : F) - 1) * c₁ ^ 2 - 2 * (n : F) * c₂) =
      ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 := by
    rw [dsum]
    simp only [c₂, c₁]
    ring
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  refine ⟨hid, by linarith, ?_⟩
  constructor
  · intro heq
    have h0 : ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 = 0 := by rw [← hid, heq]; ring
    intro i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => sq_nonneg (κ i - κ j)))).1 h0 i (Finset.mem_univ _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      sq_nonneg (κ i - κ j))).1 hi j (Finset.mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hij
    exact sub_eq_zero.1 this
  · intro hall
    have h0 : ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 = 0 := by
      exact Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => by rw [hall i j]; ring))
    linarith

theorem part2 {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F] :
      ((∀ (wPos wNeg rho s : F), 0 ≤ wPos → 0 ≤ wNeg →
          let rSq : F := wPos + wNeg + 2 * rho + s ^ 2 / 6
          let ricSq : F := rho + s ^ 2 / 4
          let gb : F := rSq - 4 * ricSq + s ^ 2
          gb = wPos + wNeg - 2 * rho + s ^ 2 / 6 ∧
          (rho = 0 →
            0 ≤ gb ∧
            (gb = 0 ↔ wPos = 0 ∧ wNeg = 0 ∧ s = 0) ∧
            |wPos - wNeg| ≤ gb ∧
            (|wPos - wNeg| = gb ↔ s = 0 ∧ (wPos = 0 ∨ wNeg = 0)))) ∧
       (∃ (wPos wNeg rho s : F),
          0 ≤ wPos ∧ 0 ≤ wNeg ∧ 0 < rho ∧ s ≠ 0 ∧
          (wPos + wNeg + 2 * rho + s ^ 2 / 6) - 4 * (rho + s ^ 2 / 4) + s ^ 2 = 0) ∧
       (∀ c : F, 0 < c →
          ∃ (wPos wNeg rho s : F),
            0 ≤ wPos ∧ 0 ≤ wNeg ∧ 0 < rho ∧
            (wPos + wNeg + 2 * rho + s ^ 2 / 6) - 4 * (rho + s ^ 2 / 4) + s ^ 2 = c)) := by
  refine ⟨?_, ⟨11 / 6, 0, 1, 1, by norm_num, le_refl _, one_pos, one_ne_zero, by ring⟩,
    fun c hc => ⟨c + 2, 0, 1, 0, by linarith, le_refl _, one_pos, by ring⟩⟩
  intro wPos wNeg rho s h1 h2 rSq ricSq gb
  refine ⟨by simp only [gb, rSq, ricSq]; ring, fun hr => ?_⟩
  have hgb : gb = wPos + wNeg + s ^ 2 / 6 := by simp only [gb, rSq, ricSq]; rw [hr]; ring
  rw [hgb]
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  refine ⟨by positivity, ⟨fun h => ?_, fun ⟨a, b, c⟩ => by rw [a, b, c]; ring⟩,
    abs_le.2 ⟨by linarith, by linarith⟩, ⟨fun h => ?_, fun ⟨hs, hw⟩ => ?_⟩⟩
  · have hs0 : s ^ 2 = 0 := by linarith
    exact ⟨by linarith, by linarith, pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hs0⟩
  · rcases le_total wNeg wPos with hle | hle
    · rw [abs_of_nonneg (by linarith)] at h
      have hs0 : s ^ 2 = 0 := by linarith
      exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hs0, Or.inr (by linarith)⟩
    · rw [abs_of_nonpos (by linarith)] at h
      have hs0 : s ^ 2 = 0 := by linarith
      exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hs0, Or.inl (by linarith)⟩
  · subst hs
    rcases hw with hw | hw
    · subst hw; rw [abs_of_nonpos (by linarith)]; ring
    · subst hw; rw [abs_of_nonneg (by linarith)]; ring

theorem sol_aux : type_of% @OMA.S_mo_296890.main := by
  intro F _ _ _
  refine ⟨?_, part2, fun n κ => part3 n κ, fun r q s => by ring,
    ⟨4, 1, 0, by norm_num, by norm_num⟩⟩
  intro Ω h pf
  have key := pf_det (Ω 0 1) (Ω 0 2) (Ω 0 3) (Ω 1 2) (Ω 1 3) (Ω 2 3)
  rw [← skew_form Ω h] at key
  refine ⟨key, fun Q => ?_⟩
  have key2 := pf_equiv (Ω 0 1) (Ω 0 2) (Ω 0 3) (Ω 1 2) (Ω 1 3) (Ω 2 3) Q
  rw [← skew_form Ω h] at key2
  exact key2

end OMA.X209w7A

theorem OMA.solution : type_of% @OMA.S_mo_296890.main := OMA.X209w7A.sol_aux
