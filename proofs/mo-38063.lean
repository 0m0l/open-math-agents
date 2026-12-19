import OMAStatements.S_mo_38063
import Mathlib

theorem OMA.dig : ∀ (n : ℕ) (c : Fin n → ℤ) (M : ℤ), (∀ i, -4 ≤ c i ∧ c i ≤ 4) →
    (∑ i, c i * (5:ℤ)^i.val) + 5^n * M = 0 → (∀ i, c i = 0) ∧ M = 0 := by
  intro n
  induction n with
  | zero => intro c M _ h; simp at h; exact ⟨fun i => i.elim0, h⟩
  | succ n ih =>
    intro c M hb h
    rw [Fin.sum_univ_succ] at h
    have hs : ∑ i : Fin n, c i.succ * (5:ℤ)^(i.succ.val) = 5 * ∑ i : Fin n, c i.succ * (5:ℤ)^i.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro i _; simp [Fin.val_succ, pow_succ]; ring
    rw [hs] at h
    have h2 : c 0 + 5 * ((∑ i : Fin n, c i.succ * (5:ℤ)^i.val) + 5^n * M) = 0 := by
      rw [pow_succ] at h; simp at h; linarith
    generalize hS : (∑ i : Fin n, c i.succ * (5:ℤ)^i.val) + 5^n * M = S at h2
    have := hb 0
    have hc0 : c 0 = 0 := by omega
    have hS0 : S = 0 := by omega
    rw [hS0] at hS
    obtain ⟨h1, h3⟩ := ih (fun i => c i.succ) M (fun i => hb _) hS
    refine ⟨fun i => ?_, h3⟩
    refine Fin.cases hc0 (fun j => h1 j) i

theorem OMA.solution : type_of% @OMA.S_mo_38063.main := by
  intro n a T
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨1, fun i => if b i then -1 else 1, fun i => if b i then 1 else 0, by norm_num, ?_, Or.inl one_ne_zero, ?_⟩
    · intro i; rcases Bool.eq_false_or_eq_true (b i) with hb2 | hb2 <;> simp [hb2]
    · rw [← hb]
      have key : ∑ i : Fin n, (-((5:ℤ)^i.val) - (if b i then a i else 0) * 5^n
          + (if b i then -1 else 1) * (5:ℤ)^i.val
          + (if b i then 1 else 0) * (2 * (5:ℤ)^i.val + a i * 5^n)) = 0 := by
        apply Finset.sum_eq_zero; intro i _; cases b i <;> simp <;> ring
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_mul] at key ⊢
      linarith
  · rintro ⟨t, x, y, ht, hxy, hnz, hrel⟩
    have hdig : (∑ i, (x i + 2 * y i - t) * (5:ℤ)^i.val) + 5^n * ((∑ i, y i * a i) - t * T) = 0 := by
      rw [← hrel]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, sub_mul, mul_sub, mul_neg, neg_mul, Finset.sum_neg_distrib]
      ring_nf
    obtain ⟨hc, hM⟩ := OMA.dig n _ _ (fun i => by have := hxy i; constructor <;> omega) hdig
    have ht3 : t = -1 ∨ t = 0 ∨ t = 1 := by omega
    rcases ht3 with h | h | h <;> subst h
    · refine ⟨fun i => decide (y i = -1), ?_⟩
      have e : ∑ i, y i * a i = ∑ i, -(if decide (y i = -1) then a i else 0) := by
        refine Finset.sum_congr rfl ?_; intro i _
        have := hc i; have := hxy i
        have hy : y i = 0 ∨ y i = -1 := by omega
        rcases hy with hy | hy <;> simp [hy]
      rw [Finset.sum_neg_distrib] at e
      linarith
    · exfalso
      rcases hnz with h | ⟨i, hi⟩
      · exact h rfl
      · have := hc i; have := hxy i; omega
    · refine ⟨fun i => decide (y i = 1), ?_⟩
      have e : ∑ i, y i * a i = ∑ i, (if decide (y i = 1) then a i else 0) := by
        refine Finset.sum_congr rfl ?_; intro i _
        have := hc i; have := hxy i
        have hy : y i = 0 ∨ y i = 1 := by omega
        rcases hy with hy | hy <;> simp [hy]
      linarith
