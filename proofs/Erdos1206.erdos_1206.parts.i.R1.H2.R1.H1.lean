import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1
import Mathlib

/-- With both pairs sorted, the ordered no-nested-coincidence condition forces equal pairs. -/
theorem OMA.cube_sorted {A : Finset ℕ}
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a < c → c ≤ d → d < b → a ^ 3 + b ^ 3 ≠ c ^ 3 + d ^ 3)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≤ b) (hcd : c ≤ d) (h : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) : a = c ∧ b = d := by
  rcases lt_trichotomy a c with hac | hac | hac
  · exfalso
    have h1 : a ^ 3 < c ^ 3 := Nat.pow_lt_pow_left hac (by norm_num)
    have hdb : d < b := by
      by_contra hcon
      have h2 : b ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left (not_lt.mp hcon) 3
      linarith
    exact hA a ha b hb c hc d hd hac hcd hdb h
  · subst hac
    refine ⟨rfl, ?_⟩
    have h3 : b ^ 3 = d ^ 3 := by linarith
    exact Nat.pow_left_injective (by norm_num : (3 : ℕ) ≠ 0) h3
  · exfalso
    have h1 : c ^ 3 < a ^ 3 := Nat.pow_lt_pow_left hac (by norm_num)
    have hbd : b < d := by
      by_contra hcon
      have h2 : d ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (not_lt.mp hcon) 3
      linarith
    exact hA c hc d hd a ha b hb hac hab hbd h.symm

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1.H1 := by
  rintro ⟨K, hK, h⟩
  refine ⟨2 * K, by omega, fun N hN => ?_⟩
  obtain ⟨A, hsub, hA, hcard⟩ := h (Nat.log 2 N)
  have hle : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  refine ⟨A, fun x hx => ?_, ?_, ?_⟩
  · have hx' := Finset.mem_Icc.mp (hsub hx)
    exact Finset.mem_Icc.mpr ⟨hx'.1, hx'.2.trans hle⟩
  · intro a ha b hb c hc d hd heq
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · exact Or.inl (OMA.cube_sorted hA ha hb hc hd hab hcd heq)
    · have h' := OMA.cube_sorted hA ha hb hd hc hab hcd (by linarith)
      exact Or.inr ⟨h'.1, h'.2⟩
    · have h' := OMA.cube_sorted hA hb ha hc hd hab hcd (by linarith)
      exact Or.inr ⟨h'.2, h'.1⟩
    · have h' := OMA.cube_sorted hA hb ha hd hc hab hcd (by linarith)
      exact Or.inl ⟨h'.2, h'.1⟩
  · have hpow : 2 ^ (Nat.log 2 N + 1) = 2 * 2 ^ Nat.log 2 N := by ring
    rw [hpow] at hlt
    rw [mul_assoc]
    linarith
