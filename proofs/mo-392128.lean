import OMAStatements.S_mo_392128
import Mathlib

namespace OMA_H_S
open OMA.S_mo_392128

lemma weak (n : ℕ) (μ ν φ : Fin n → ℝ) (d w : Fin n → Fin n → ℝ) (h : ∀ i j, |φ i - φ j| ≤ d i j) (hw : ∀ i, discDiv n w i = μ i - ν i) : ∑ i, φ i * (μ i - ν i) ≤ beckCost n d w := by
  have e : ∑ i, φ i * (μ i - ν i) = ∑ i, ∑ j, w i j * (φ i - φ j) := by
    simp_rw [← hw, discDiv, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  unfold beckCost
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

lemma tele (n : ℕ) (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    ∑ k : Fin n, (if i.val ≤ k.val then x k.succ - x k.castSucc else 0) = x (Fin.last n) - x i := by
  let f : ℕ → ℝ := fun m => x ⟨min m n, by omega⟩
  have hi : i.val ≤ n := by omega
  have h1 : ∀ k : Fin n, (if i.val ≤ k.val then x k.succ - x k.castSucc else 0) = (fun m => if i.val ≤ m then f (m+1) - f m else 0) k.val := by
    intro k
    have a : f (k.val+1) = x k.succ := by
      exact congrArg x (Fin.ext (by simp [Fin.last] <;> omega))
    have b : f k.val = x k.castSucc := by
      exact congrArg x (Fin.ext (by simp [Fin.last] <;> omega))
    simp only [a, b]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Fin.sum_univ_eq_sum_range (fun m => if i.val ≤ m then f (m+1) - f m else 0), ← Finset.sum_filter]
  have h2 : (Finset.range n).filter (fun m => i.val ≤ m) = Finset.Ico i.val n := by
    ext m; simp; omega
  rw [h2, Finset.sum_Ico_sub f hi]
  have a : f n = x (Fin.last n) := by
    exact congrArg x (Fin.ext (by simp [Fin.last] <;> omega))
  have b : f i.val = x i := by
    exact congrArg x (Fin.ext (by simp [Fin.last] <;> omega))
  rw [a, b]

end OMA_H_S

open OMA.S_mo_392128 in
theorem OMA.solution : type_of% @OMA.S_mo_392128.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n μ ν d γ h0 h1 h2
    refine ⟨fun i => ?_, ?_⟩
    · simp only [discDiv, Finset.sum_sub_distrib, h1, h2]
    · unfold beckCost
      simp_rw [abs_of_nonneg (h0 _ _)]
  · exact OMA_H_S.weak
  · intro n μ ν x hx hs
    have h0 : cumFlux n μ ν ⟨n, Nat.lt_succ_self n⟩ = 0 := by
      unfold cumFlux
      rw [Finset.filter_true_of_mem (fun i _ => by simp; omega), Finset.sum_sub_distrib, hs, sub_self]
    have hsum : ∑ k : Fin n, cumFlux n μ ν k.castSucc * (x k.succ - x k.castSucc) = ∑ i : Fin (n + 1), (ν i - μ i) * x i := by
      have e : ∀ k : Fin n, cumFlux n μ ν k.castSucc * (x k.succ - x k.castSucc) = ∑ i : Fin (n+1), (μ i - ν i) * (if i.val ≤ k.val then x k.succ - x k.castSucc else 0) := by
        intro k
        unfold cumFlux
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_ite]
      simp_rw [e]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, OMA_H_S.tele]
      have z : ∑ i, (μ i - ν i) = 0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, z, zero_mul, zero_sub, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨h0, hsum, ?_, ?_⟩
    · intro hp w hw
      simp_rw [abs_of_nonneg (hp _)]
      rw [hsum]
      have := OMA_H_S.weak (n+1) μ ν (fun i => - x i) (fun i j => |x i - x j|) w (fun i j => by
        rw [neg_sub_neg, abs_sub_comm]) hw
      refine le_trans (le_of_eq ?_) this
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro hp w hw
      simp_rw [abs_of_nonpos (hp _), neg_mul]
      rw [Finset.sum_neg_distrib, hsum, ← Finset.sum_neg_distrib]
      have := OMA_H_S.weak (n+1) μ ν x (fun i j => |x i - x j|) w (fun i j => le_rfl) hw
      refine le_trans (le_of_eq ?_) this
      exact Finset.sum_congr rfl fun i _ => by ring
  · intro w₀ w₁ x₀ x₁ x₂ h0 h1 _ _ a b c
    have ha : 0 ≤ a := le_min h0 h1
    have hb : 0 ≤ b := sub_nonneg.2 (min_le_left _ _)
    have hc : 0 ≤ c := sub_nonneg.2 (min_le_right _ _)
    refine ⟨ha, hb, hc, ?_, ?_, ?_, ?_⟩ <;> simp only [b, c] <;> ring
