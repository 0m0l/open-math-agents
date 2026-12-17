import OMAStatements.S_arxiv_2607_20765
import Mathlib

namespace OMA.W276

open OMA.S_arxiv_2607_20765

def cls (c : ZMod 3) : Finset (ZMod 333) := Finset.univ.filter (fun j => reduce j = c)

def S (a : ZMod 333 → ℤ) (c : ZMod 3) : ℤ := ∑ j ∈ cls c, a j

lemma mem_cls (c : ZMod 3) (j : ZMod 333) : j ∈ cls c ↔ reduce j = c := by
  simp [cls]

lemma card_cls (c : ZMod 3) : (cls c).card = 111 := by
  fin_cases c <;> decide

lemma shift_sum (a : ZMod 333 → ℤ) (c : ZMod 3) (j : ZMod 333) :
    ∑ s ∈ cls c, a (j + s) = S a (reduce j + c) := by
  unfold S
  refine Finset.sum_nbij' (fun s => j + s) (fun t => t - j) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_cls] at hs ⊢
    rw [map_add, hs]
  · intro t ht
    simp only [mem_cls] at ht ⊢
    rw [map_sub, ht]; ring
  · intro s _; simp
  · intro t _; simp
  · intro s _; rfl

lemma L1 (a : ZMod 333 → ℤ) (c : ZMod 3) :
    ∑ s ∈ cls c, autocorrelation a s = ∑ d : ZMod 3, S a d * S a (d + c) := by
  unfold autocorrelation
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, shift_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun j => reduce j) (fun j => a j * S a (reduce j + c))]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  unfold S
  rw [Finset.sum_mul]
  refine Finset.sum_congr ?_ (fun j hj => ?_)
  · rfl
  · rw [(mem_cls d j).mp hj]

lemma sum3 (f : ZMod 3 → ℤ) : ∑ d : ZMod 3, f d = f 0 + f 1 + f 2 := by
  exact Fin.sum_univ_three f

lemma sq_mod16 : ∀ x y : ZMod 16, x ^ 2 + y ^ 2 ≠ 668 := by decide

end OMA.W276

open OMA.W276 OMA.S_arxiv_2607_20765 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_20765.main := by
  intro a b u hpm hpaf hinv
  by_contra hne
  have hu0 : reduce (u : ZMod 333) * reduce ((u⁻¹ : (ZMod 333)ˣ) : ZMod 333) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hu2 : reduce (u : ZMod 333) = 2 := by
    generalize reduce (u : ZMod 333) = r at hu0 hne
    generalize reduce ((u⁻¹ : (ZMod 333)ˣ) : ZMod 333) = r' at hu0
    revert r r'; decide
  have hui : reduce ((u⁻¹ : (ZMod 333)ˣ) : ZMod 333) = 2 := by
    rw [hu2] at hu0
    generalize reduce ((u⁻¹ : (ZMod 333)ˣ) : ZMod 333) = r' at hu0
    revert r'; decide
  have hS12 : ∀ f : ZMod 333 → ℤ, (∀ j, f ((u : ZMod 333) * j) = f j) → S f 1 = S f 2 := by
    intro f hf
    unfold S
    calc ∑ j ∈ cls 1, f j = ∑ j ∈ cls 1, f ((u : ZMod 333) * j) :=
          Finset.sum_congr rfl (fun j _ => (hf j).symm)
      _ = ∑ t ∈ cls 2, f t := by
        refine Finset.sum_nbij' (fun s => (u : ZMod 333) * s)
          (fun t => ((u⁻¹ : (ZMod 333)ˣ) : ZMod 333) * t) ?_ ?_ ?_ ?_ ?_
        · intro s hs
          simp only [mem_cls] at hs ⊢
          rw [map_mul, hs, hu2]; decide
        · intro t ht
          simp only [mem_cls] at ht ⊢
          rw [map_mul, ht, hui]; decide
        · intro s _; simp [← mul_assoc]
        · intro t _; simp [← mul_assoc]
        · intro s _; rfl
  have ha := hS12 a (fun j => (hinv j).1)
  have hb := hS12 b (fun j => (hinv j).2)
  -- class 1 equation
  have e1 : ∑ s ∈ cls 1, (autocorrelation a s + autocorrelation b s) = -222 := by
    rw [Finset.sum_congr rfl (g := fun _ => (-2 : ℤ))]
    · simp [card_cls]
    · intro s hs
      apply hpaf
      rintro rfl
      simp [mem_cls] at hs
  have hsq : ∀ f : ZMod 333 → ℤ, (∀ j, f j = 1 ∨ f j = -1) → autocorrelation f 0 = 333 := by
    intro f hf
    unfold autocorrelation
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
    · simp
    · intro j _
      rcases hf j with h | h <;> simp [h]
  have e0 : ∑ s ∈ cls 0, (autocorrelation a s + autocorrelation b s) = 446 := by
    have h0 : (0 : ZMod 333) ∈ cls 0 := by simp [mem_cls]
    rw [← Finset.add_sum_erase _ _ h0]
    rw [Finset.sum_congr rfl (g := fun _ => (-2 : ℤ))]
    · rw [hsq a (fun j => (hpm j).1), hsq b (fun j => (hpm j).2)]
      simp [Finset.card_erase_of_mem h0, card_cls]
    · intro s hs
      apply hpaf
      exact (Finset.mem_erase.mp hs).1
  rw [Finset.sum_add_distrib, L1, L1, sum3, sum3] at e1 e0
  simp only [zero_add, add_zero] at e1 e0
  have e1' : S a 0 * S a 1 + S a 1 * S a 2 + S a 2 * S a 0 +
      (S b 0 * S b 1 + S b 1 * S b 2 + S b 2 * S b 0) = -222 := by
    have h11 : (1 : ZMod 3) + 1 = 2 := by decide
    have h21 : (2 : ZMod 3) + 1 = 0 := by decide
    rw [h11, h21] at e1
    exact e1
  rw [← ha] at e1' e0
  rw [← hb] at e1' e0
  have key : (S a 1 - S a 0) ^ 2 + (S b 1 - S b 0) ^ 2 = 668 := by
    linear_combination e0 - e1'
  have := congrArg (fun z : ℤ => (z : ZMod 16)) key
  push_cast at this
  exact sq_mod16 _ _ this
