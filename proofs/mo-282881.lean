import OMAStatements.S_mo_282881
import Mathlib

namespace MO282881

open Matrix OMA.S_mo_282881
open scoped Matrix.Norms.Frobenius

lemma card_lt (n m : ℕ) (h : m ≤ n) :
    (Finset.univ.filter (fun j : Fin n => j.val < m)).card = m := by
  by_cases hm : m < n
  · change (Finset.univ.filter (fun j : Fin n => j < ⟨m, hm⟩)).card = m
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  · have : m = n := by omega
    subst m
    simp

lemma sum_eq_numOnes {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∑ i, ∑ j, A i j = (numOnes A : ℝ) := by
  unfold numOnes
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases h01 i j with h | h <;> simp [h]

theorem part1 (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hk : numOnes A = k) (z : ℂ) (hz : IsEigenvalue A z) : ‖z‖ ≤ Real.sqrt k := by
  set B : Matrix (Fin n) (Fin n) ℂ := A.map (fun x : ℝ => (x : ℂ)) with hB
  rw [IsEigenvalue, eval_charpoly] at hz
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hz
  have hBv : B *ᵥ v = z • v := by
    rw [sub_mulVec] at hv
    simpa [mulVec_diagonal] using (sub_eq_zero.mp hv).symm
  have hnorm : ‖B‖ = Real.sqrt k := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    calc (∑ i, ∑ j, ‖B i j‖ ^ (2 : ℝ)) = ∑ i, ∑ j, A i j := by
           apply Finset.sum_congr rfl
           intro i _
           apply Finset.sum_congr rfl
           intro j _
           rcases h01 i j with h | h <;> simp [hB, h]
         _ = k := by rw [sum_eq_numOnes A h01, hk]
  have h := frobenius_norm_mul B (replicateCol Unit v)
  rw [← replicateCol_mulVec, hBv, replicateCol_smul, norm_smul, hnorm] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr (by simpa using hv0))

theorem part2 (n k m : ℕ) (hm0 : 0 < m) (hmn : m ≤ n) (hk : k = m ^ 2) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, A i j = 0 ∨ A i j = 1) ∧ numOnes A = k ∧
      IsEigenvalue A (m : ℂ) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin n) (Fin n) ℝ,
      ∀ i j, A i j = if i.val < m ∧ j.val < m then 1 else 0 :=
    ⟨Matrix.of fun i j => if i.val < m ∧ j.val < m then 1 else 0, fun i j => rfl⟩
  have h01 : ∀ i j, A i j = 0 ∨ A i j = 1 := by
    intro i j
    rw [hA]
    by_cases h : i.val < m ∧ j.val < m <;> simp [h]
  have hrowsum : ∀ i : Fin n, ∑ j : Fin n, (if j.val < m then (1 : ℝ) else 0) = m := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, card_lt n m hmn]
    simp
  refine ⟨A, h01, ?_, ?_⟩
  · have h := sum_eq_numOnes A h01
    have : ∑ i, ∑ j, A i j = ((m : ℝ) * m) := by
      have e : ∀ i : Fin n, ∑ j, A i j = if i.val < m then (m : ℝ) else 0 := by
        intro i
        by_cases hi : i.val < m
        · simp only [hA, hi, true_and, if_true]
          exact hrowsum i
        · simp [hA, hi]
      simp_rw [e]
      rw [← Finset.sum_filter, Finset.sum_const, card_lt n m hmn]
      simp
    rw [this] at h
    have h' : ((numOnes A : ℕ) : ℝ) = ((m ^ 2 : ℕ) : ℝ) := by rw [← h]; push_cast; ring
    rw [hk]; exact_mod_cast h'
  · rw [IsEigenvalue, eval_charpoly]
    apply exists_mulVec_eq_zero_iff.mp
    have hrowC : ∑ j : Fin n, (if j.val < m then (1 : ℂ) else 0) = m := by
      rw [← Finset.sum_filter, Finset.sum_const, card_lt n m hmn]
      simp
    set v : Fin n → ℂ := fun j => if j.val < m then 1 else 0 with hv
    have e' : ∀ j : Fin n, (((if j.val < m then (1 : ℝ) else 0 : ℝ)) : ℂ) *
        (if j.val < m then (1 : ℂ) else 0) = if j.val < m then (1 : ℂ) else 0 := by
      intro j; by_cases hj : j.val < m <;> simp [hj]
    have hBv : (A.map (fun x : ℝ => (x : ℂ))) *ᵥ v = (m : ℂ) • v := by
      funext i
      simp only [mulVec, dotProduct, map_apply, hA, Pi.smul_apply, smul_eq_mul, hv]
      by_cases hi : i.val < m
      · simp only [hi, true_and, ↓reduceIte, mul_one]
        rw [Finset.sum_congr rfl (fun j _ => e' j), hrowC]
      · simp [hi]
    refine ⟨v, ?_, ?_⟩
    · intro h
      have := congrFun h ⟨0, by omega⟩
      simp [hv, hm0] at this
    · rw [sub_mulVec, hBv]
      funext i
      simp

theorem sol : type_of% @OMA.S_mo_282881.main := by
  intro n k
  exact ⟨fun A h01 hk z hz => part1 n k A h01 hk z hz,
    fun m hm0 hmn hk => part2 n k m hm0 hmn hk⟩

end MO282881

theorem OMA.solution : type_of% @OMA.S_mo_282881.main := MO282881.sol
