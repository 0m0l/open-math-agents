import OMAReductions.R_oeis_a238444_R1

-- Step oeis-a238444.R1.H1: hypothesis H1 of reduction oeis-a238444.R1
-- Credit: @koolkao
-- H1 := ∀ p : ℕ, p.Prime → 5 ≤ p → count p = 2 + ((Finset.Icc 2 (p - 3)).filter (fun i => (i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1)).card
--
-- Proof. Write x = i! and q = (p-1)!/i! in ZMod p. Then q * x = (p-1)! = -1 (Wilson), so x + q = 0 holds exactly
-- when x^2 = 1, that is x = 1 or x = -1 (ZMod p is a field). The indices i = 1 (1! = 1) and i = p - 2
-- ((p-2)! = 1, again by Wilson) always count; the rest of [1, p-2] is [2, p-3].

open OMA.S_oeis_a238444

theorem OMA.solution : OMA.R_oeis_a238444_R1.H1 := by
  intro p hp h5
  have : Fact p.Prime := ⟨hp⟩
  have hw : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
  have key : ∀ i ∈ Finset.Icc 1 (p - 2), (p ∣ i.factorial + (p - 1).factorial / i.factorial ↔
      ((i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hdvd : i.factorial ∣ (p - 1).factorial := Nat.factorial_dvd_factorial (by omega)
    have hmul : (((p - 1).factorial / i.factorial : ℕ) : ZMod p) * (i.factorial : ZMod p) = -1 := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd, hw]
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    generalize (((p - 1).factorial / i.factorial : ℕ) : ZMod p) = q at hmul ⊢
    generalize (i.factorial : ZMod p) = x at hmul ⊢
    constructor
    · intro h
      have hq : q = -x := by linear_combination h
      rw [hq] at hmul
      have h1 : (x - 1) * (x + 1) = 0 := by linear_combination -hmul
      rcases mul_eq_zero.mp h1 with h | h
      · left
        linear_combination h
      · right
        linear_combination h
    · rintro (h | h)
      · rw [h] at hmul ⊢
        linear_combination hmul
      · rw [h] at hmul ⊢
        linear_combination -hmul
  have hsplit : Finset.Icc 1 (p - 2) = insert 1 (insert (p - 2) (Finset.Icc 2 (p - 3))) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1 : ((Nat.factorial 1 : ℕ) : ZMod p) = 1 := by simp
  have hlast : (((p - 2).factorial : ℕ) : ZMod p) = 1 := by
    have e : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
      have h3 : p - 1 = (p - 2) + 1 := by omega
      rw [h3, Nat.factorial_succ]
    have e2 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.one_lt.le, ZMod.natCast_self]
      simp
    rw [e, Nat.cast_mul, e2] at hw
    linear_combination -hw
  have hn1 : (1 : ℕ) ∉ insert (p - 2) ((Finset.Icc 2 (p - 3)).filter
      (fun i => (i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1)) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hn2 : (p - 2) ∉ (Finset.Icc 2 (p - 3)).filter
      (fun i => (i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  unfold OMA.S_oeis_a238444.count
  rw [Finset.filter_congr key, hsplit, Finset.filter_insert, if_pos (Or.inl h1),
    Finset.filter_insert, if_pos (Or.inl hlast), Finset.card_insert_of_notMem hn1,
    Finset.card_insert_of_notMem hn2]
  omega
