import OMAStatements.S_mo_26339
import Mathlib

namespace OMA_H_S
open OMA.S_mo_26339

lemma weyl (K : Type) [Field K] (n : ℕ) (t : K) (ht : t ≠ 0) :
    (t - t⁻¹) * sl2Char n t = t ^ ((n : ℤ) + 1) - t ^ (-((n : ℤ) + 1)) := by
  unfold sl2Char
  rw [Finset.mul_sum]
  have h : ∀ j : ℕ, (t - t⁻¹) * t ^ ((n:ℤ) - 2 * (j:ℤ)) =
      (fun j : ℕ => t ^ ((n:ℤ) + 1 - 2 * (j:ℤ))) j - (fun j : ℕ => t ^ ((n:ℤ) + 1 - 2 * (j:ℤ))) (j+1) := by
    intro j
    have e1 : (n:ℤ) + 1 - 2 * (j:ℤ) = ((n:ℤ) - 2 * (j:ℤ)) + 1 := by ring
    have e2 : (n:ℤ) + 1 - 2 * ((j+1 : ℕ):ℤ) = ((n:ℤ) - 2 * (j:ℤ)) - 1 := by push_cast; ring
    simp only [e1, e2]
    rw [zpow_add_one₀ ht, zpow_sub_one₀ ht]
    ring
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_range_sub']
  have e3 : (n:ℤ) + 1 - 2 * ((0:ℕ):ℤ) = (n:ℤ) + 1 := by simp
  have e4 : (n:ℤ) + 1 - 2 * ((n+1:ℕ):ℤ) = -((n:ℤ) + 1) := by push_cast; ring
  simp only [e3, e4]

lemma cg (K : Type) [Field K] (m n : ℕ) (t : K) (ht : t ≠ 0) (h : t - t⁻¹ ≠ 0) (hmn : m ≤ n) :
    sl2Char m t * sl2Char n t = ∑ k ∈ Finset.range (m + 1), sl2Char (n + m - 2 * k) t := by
  apply mul_left_cancel₀ h
  rw [mul_left_comm, weyl K n t ht, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k _ => weyl K (n + m - 2 * k) t ht), Finset.sum_sub_distrib]
  unfold sl2Char
  rw [mul_sub, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [← zpow_add₀ ht]
    congr 1
    have : 2 * k ≤ n + m := by omega
    push_cast [this]; ring
  · rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [← zpow_add₀ ht]
    congr 1
    have h1 : 2 * k ≤ n + m := by omega
    have h2 : m + 1 - 1 - k = m - k := by omega
    have h3 : k ≤ m := by omega
    rw [h2]
    push_cast [h1, h3]; ring

lemma finA (n : ℕ) (hn : 1 ≤ n) (v : Fin n → ℚ) :
      let q : ℚ := (∑ i : Fin n, v i ^ 2) -
        ∑ i : Fin (n - 1), v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩
      0 ≤ q ∧ (q = 0 ↔ v = 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro q
  have key : 2 * q = v 0 ^ 2 + (∑ i : Fin m, (v i.castSucc - v i.succ) ^ 2) + v (Fin.last m) ^ 2 := by
    have hc : q = (∑ i : Fin (m+1), v i ^ 2) - ∑ i : Fin m, v i.castSucc * v i.succ := rfl
    have a := Fin.sum_univ_castSucc (fun i => v i ^ 2)
    have b := Fin.sum_univ_succ (fun i => v i ^ 2)
    have c : (∑ i : Fin m, (v i.castSucc - v i.succ) ^ 2) =
        (∑ i : Fin m, v i.castSucc ^ 2) + (∑ i : Fin m, v i.succ ^ 2)
          - 2 * ∑ i : Fin m, v i.castSucc * v i.succ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hc, c]
    linarith
  have s0 : 0 ≤ ∑ i : Fin m, (v i.castSucc - v i.succ) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  refine ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v (Fin.last m))], fun h => ?_, fun h => ?_⟩
  · have h0 : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v (Fin.last m))]
    have hs : (∑ i : Fin m, (v i.castSucc - v i.succ) ^ 2) = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v (Fin.last m))]
    have hd := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 hs
    funext i
    induction i using Fin.induction with
    | zero => exact pow_eq_zero_iff (two_ne_zero) |>.1 h0
    | succ i ih =>
      have := pow_eq_zero_iff (two_ne_zero) |>.1 (hd i (Finset.mem_univ _))
      simp only [Pi.zero_apply] at ih ⊢
      linarith
  · simp [q, h]

lemma affA (n : ℕ) (hn : 2 ≤ n) (v : Fin n → ℚ) :
      let q : ℚ := (∑ i : Fin n, v i ^ 2) -
        ∑ i : Fin n, v i * v ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      0 ≤ q ∧ (q = 0 ↔ ∀ i j : Fin n, v i = v j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro q
  have hs : ∀ i : Fin (m+1), (⟨(i.1 + 1) % (m+1), Nat.mod_lt _ (by omega)⟩ : Fin (m+1)) = i + 1 := by
    intro i
    apply Fin.ext
    simp [Fin.val_add]
  have hq : q = (∑ i : Fin (m+1), v i ^ 2) - ∑ i : Fin (m+1), v i * v (i+1) := by
    simp only [q, hs]
  have hr : (∑ i : Fin (m+1), v (i+1) ^ 2) = ∑ i : Fin (m+1), v i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (m+1))) (fun i => v i ^ 2)
  have key : 2 * q = ∑ i : Fin (m+1), (v i - v (i+1)) ^ 2 := by
    have c : (∑ i : Fin (m+1), (v i - v (i+1)) ^ 2) =
        (∑ i : Fin (m+1), v i ^ 2) + (∑ i : Fin (m+1), v (i+1) ^ 2)
          - 2 * ∑ i : Fin (m+1), v i * v (i+1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hq, c, hr]; ring
  have s0 : 0 ≤ ∑ i : Fin (m+1), (v i - v (i+1)) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  refine ⟨by linarith, fun h => ?_, fun h => ?_⟩
  · have hz : (∑ i : Fin (m+1), (v i - v (i+1)) ^ 2) = 0 := by linarith
    have hd := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 hz
    have h0 : ∀ i : Fin (m+1), v i = v 0 := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have := pow_eq_zero_iff (two_ne_zero) |>.1 (hd i.castSucc (Finset.mem_univ _))
        rw [Fin.coeSucc_eq_succ] at this
        linarith
    intro i j
    rw [h0 i, h0 j]
  · have : (∑ i : Fin (m+1), (v i - v (i+1)) ^ 2) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [h i (i+1)]; ring)
    linarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_26339.main := by
  refine ⟨OMA_H_S.weyl, OMA_H_S.cg, fun a b => ?_, OMA_H_S.finA, OMA_H_S.affA⟩
  rw [← even_iff_two_dvd]
  simp only [Nat.even_mul, Nat.even_add_one, Nat.even_add]
  tauto
