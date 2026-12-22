import OMAStatements.S_arxiv_2304_08346
import Mathlib

open scoped BigOperators
open Finset

private def D {n : ℕ} (k : Fin n → ℝ) (a b : Fin n) := (k a - k b)^2

private def W {n : ℕ} (k : Fin n → ℝ) (a b c d : Fin n) := if a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then D k a b * D k c d else 0

private lemma expandW {n : ℕ} (k : Fin n → ℝ) (a b c d : Fin n) : W k a b c d = D k a b * D k c d - (if c = a then D k a b * D k a d else 0) - (if d = a then D k a b * D k a c else 0) - (if c = b then D k a b * D k b d else 0) - (if d = b then D k a b * D k b c else 0) + (if c = a then if d = b then D k a b ^ 2 else 0 else 0) + (if d = a then if c = b then D k a b ^ 2 else 0 else 0) := by
  unfold W D
  split_ifs <;> simp_all <;> ring
  by_contra h_c; push_neg at h_c
  grind

private lemma calcW {n : ℕ} (k : Fin n → ℝ) (hs : ∑ i, k i = 0) : (∑ a, ∑ b, ∑ c, ∑ d, W k a b c d) = 4*((n:ℝ)^2-3*n+3)*(∑ i, k i^2)^2 - 4*n*(n-1)*(∑ i, k i^4) := by
  let S := ∑ i, k i^2
  have row (a : Fin n) : ∑ b, D k a b = n*k a^2 + S := by
    simp [D, sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs, S]
  have col (b : Fin n) : ∑ a, D k a b = n*k b^2 + S := by
    convert row b using 1
    apply sum_congr rfl; intro i hi; unfold D; ring
  have total : ∑ i, ((n:ℝ)*k i^2 + S) = 2*n*S := by simp [sum_add_distrib, ← mul_sum, S]; ring
  have square : ∑ a, ∑ b, D k a b ^ 2 = 2*n*(∑ i, k i^4)+6*S^2 := by
    have e (a b : Fin n) : D k a b ^ 2 = k a^4 - 4*k a^3*k b + 6*k a^2*k b^2 - (4*k b^3)*k a + k b^4 := by unfold D; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hs, mul_zero, zero_mul, sub_zero, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, S]; ring
  have diagrow : ∑ a, ((n:ℝ)*k a^2+S)^2 = n^2*(∑ i, k i^4)+3*n*S^2 := by
    have e (i : Fin n) : ((n:ℝ)*k i^2+S)^2 = n^2*k i^4 + (2*n*S)*k i^2 + S^2 := by ring
    simp [e, sum_add_distrib, ← mul_sum, S]; ring
  simp only [expandW, sum_add_distrib, sum_sub_distrib, sum_ite_irrel, sum_ite_eq', mem_univ, if_true, sum_const_zero, ← mul_sum, row, total, square]
  have right : (∑ a, ∑ b, D k a b * ((n:ℝ)*k b^2+S)) = n^2*(∑ i, k i^4)+3*n*S^2 := by
    rw [sum_comm]; simpa only [← sum_mul, col, ← sq] using diagrow
  rw [right]
  simp only [← sum_mul, row, ← sq, diagrow, total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [S]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08346.main := by
  intro n hn k hs
  classical
  by_cases hn3 : n = 3
  · subst n
    have e : OMA.S_arxiv_2304_08346.invariant k = -(6*((k 0-k 1)^2*(k 1-k 2)^2*(k 2-k 0)^2)) := by simp [OMA.S_arxiv_2304_08346.invariant, Fin.sum_univ_three]; ring
    rw [e]
    constructor
    · apply neg_nonpos.mpr; positivity
    · simp only [neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, pow_eq_zero_iff, sub_eq_zero]
      constructor
      · rintro ((h|h)|h)
        · refine ⟨2,k 0,?_⟩; intro j; fin_cases j <;> simp_all <;> linarith
        · refine ⟨0,k 1,?_⟩; intro j; fin_cases j <;> simp_all <;> linarith
        · refine ⟨1,k 0,?_⟩; intro j; fin_cases j <;> simp_all <;> linarith
      · rintro ⟨i,c,h⟩; fin_cases i <;> simp_all [Fin.forall_fin_succ]
  have h := calcW k hs
  have hh : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n*((n:ℝ)-1) := mul_pos (by linarith) (by linarith)
  have id : (∑ a, ∑ b, ∑ c, ∑ d, W k a b c d) = -(4*(n*((n:ℝ)-1)))*OMA.S_arxiv_2304_08346.invariant k := by
    rw [h]; simp only [OMA.S_arxiv_2304_08346.invariant, if_neg hn3]; field_simp [show (n:ℝ) ≠ 0 by linarith, show (n:ℝ)-1 ≠ 0 by linarith]; ring
  have wn (a b c d : Fin n) : 0 ≤ W k a b c d := by unfold W D; split <;> positivity
  have sn : 0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, W k a b c d := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => wn _ _ _ _))))
  constructor
  · by_contra! bad; nlinarith [mul_pos pos bad]
  · constructor
    · intro hz
      rw [hz, mul_zero] at id

      have allz (a b c d : Fin n) : W k a b c d = 0 := by
        have le (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (i : Fin n) : f i ≤ ∑ j,f j := single_le_sum (fun j _ => hf j) (mem_univ i)
        apply le_antisymm _ (wn _ _ _ _)
        calc W k a b c d ≤ _ := le _ (wn a b c) d
             _ ≤ _ := le (fun u => ∑ v, W k a b u v) (fun _ => sum_nonneg (fun _ _ => wn _ _ _ _)) c
             _ ≤ _ := le (fun t => ∑ u, ∑ v, W k a t u v) (fun _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => wn _ _ _ _))) b
             _ ≤ _ := le (fun s => ∑ t, ∑ u, ∑ v, W k s t u v) (fun _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => wn _ _ _ _)))) a
             _ = 0 := id
      have fresh (a b c : Fin n) : ∃ d : Fin n, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
        by_contra! h
        have hh (i : Fin n) : i = a ∨ i = b ∨ i = c := by specialize h i; tauto
        have := hh ⟨0,by omega⟩; have := hh ⟨1,by omega⟩; have := hh ⟨2,by omega⟩; have := hh ⟨3,by omega⟩; grind
      have pair {a b c d : Fin n} (hab : k a ≠ k b) (q : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) : k c = k d := by simpa [W,D,q,hab,sub_eq_zero] using allz a b c d
      let i : Fin n := ⟨0,by omega⟩
      by_cases hc : ∀ j, k j = k i
      · exact ⟨i,k i,fun j _ => hc j⟩
      push_neg at hc
      obtain ⟨b,hb⟩ := hc
      obtain ⟨c,hci,hcb,_⟩ := fresh i b b
      obtain ⟨d,hdi,hdb,hdc⟩ := fresh i b c
      have out (j : Fin n) (hj : j ≠ i) (hj' : j ≠ b) : k j = k c := pair hb ⟨hj'.symm,hcb.symm,hj.symm,hci.symm⟩
      by_cases hi : k i = k c
      · exact ⟨b,k c,fun j hj => by by_cases t : j=i; simpa [t] using hi; exact out j t hj⟩
      have hb' := pair hi (show i ≠ b ∧ i ≠ d ∧ c ≠ b ∧ c ≠ d from ⟨fun t => hb (congrArg k t.symm),hdi.symm,hcb,hdc.symm⟩)
      exact ⟨i,k c,fun j hj => by by_cases t : j=b; simpa [t] using hb'.trans (out d hdi hdb); exact out j hj t⟩
    · rintro ⟨i,x,hx⟩
      have z (a b c d : Fin n) : W k a b c d = 0 := by
        unfold W D; split_ifs with q
        · by_cases u : a=i <;> by_cases v : b=i <;> simp_all [sub_eq_zero] <;> grind
        · rfl
      simp only [z,sum_const_zero] at id
      rcases mul_eq_zero.mp id.symm with h0|h0
      · nlinarith
      · exact h0
