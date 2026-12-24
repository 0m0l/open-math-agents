import OMAReductions.R_oeis_a375889_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a375889_R1.H2 := by
  have hsum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
    intro l
    induction l with
    | nil => intro x hx; simp at hx
    | cons y t ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with h | h
      · omega
      · have := ih x h
        omega
  have hbit : ∀ K L : ℕ, L < 2 ^ K → (2 ^ K * L + L) &&& L = L := by
    intro K L h
    first
      | (rw [Nat.two_pow_add_eq_or_of_lt h L]
         apply Nat.eq_of_testBit_eq
         intro i
         simp only [Nat.testBit_and, Nat.testBit_or]
         cases (2 ^ K * L).testBit i <;> cases L.testBit i <;> rfl)
      | (apply Nat.eq_of_testBit_eq
         intro i
         rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add L h i]
         by_cases hi : i < K
         · rw [if_pos hi]
           cases L.testBit i <;> rfl
         · rw [if_neg hi]
           have hL : L < 2 ^ i := lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))
           rw [Nat.testBit_lt_two_pow hL]
           cases L.testBit (i - K) <;> rfl)
  have hlt2 : ∀ t : ℕ, t < 2 ^ t := by
    intro t
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.lt_two_pow t
      | exact Nat.lt_pow_self (by norm_num) t
      | exact Nat.lt_pow_self (by norm_num)
  have hne : ∀ l : List ℕ, l.getLastD 0 ≠ 1 →
      ({m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 0) ∧
        m &&& l.getLastD 0 = min m (l.getLastD 0)} : Set ℕ).Nonempty := by
    intro l hL1
    revert hL1
    generalize l.getLastD 0 = L
    intro hL1
    by_cases hL0 : L = 0
    · subst hL0
      refine ⟨l.sum + 2, ?_⟩
      simp only [Set.mem_setOf_eq]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro hm
        have := hsum l _ hm
        omega
      · rw [Nat.gcd_zero_right]
        omega
      · rw [Nat.and_zero, Nat.min_zero]
    · have hL2 : 2 ≤ L := by omega
      have hK := hlt2 (L + l.sum)
      have h1 : 2 ^ (L + l.sum) ≤ 2 ^ (L + l.sum) * L := by
        first
          | exact Nat.le_mul_of_pos_right _ (by omega)
          | exact Nat.le_mul_of_pos_right (by omega)
          | nlinarith
      refine ⟨2 ^ (L + l.sum) * L + L, ?_⟩
      simp only [Set.mem_setOf_eq]
      refine ⟨Nat.lt_of_lt_of_le (by omega : 0 < L) (Nat.le_add_left L _), ?_, ?_, ?_⟩
      · intro hm
        have h2 := hsum l _ hm
        revert h1 h2 hK
        generalize 2 ^ (L + l.sum) * L = X
        generalize 2 ^ (L + l.sum) = P
        intro h1 h2 hK
        omega
      · have hd : L ∣ 2 ^ (L + l.sum) * L + L := ⟨2 ^ (L + l.sum) + 1, by ring⟩
        rw [Nat.gcd_eq_right hd]
        omega
      · have hLK : L < 2 ^ (L + l.sum) := by
          revert hK
          generalize 2 ^ (L + l.sum) = P
          intro hK
          omega
        rw [hbit _ _ hLK, min_eq_right (Nat.le_add_left L _)]
  have hcat : ∀ (p : List ℕ) (x : ℕ), (p ++ [x]).getLastD 0 = x := by
    intro p x
    first
      | simp
      | simp [List.getLastD_eq_getLast?]
  have hsucc : ∀ n : ℕ, OMA.S_oeis_a375889.pre (n + 1) =
      OMA.S_oeis_a375889.pre n ++ [OMA.S_oeis_a375889.a n] := fun n => rfl
  have hlen : ∀ n : ℕ, (OMA.S_oeis_a375889.pre n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => rw [hsucc, List.length_append, ih, List.length_singleton]
  have hmem : ∀ k i : ℕ, i < k → OMA.S_oeis_a375889.a i ∈ OMA.S_oeis_a375889.pre k := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rw [hsucc]
      by_cases h : i < k
      · exact List.mem_append_left _ (ih i h)
      · have hik : i = k := by omega
        subst hik
        exact List.mem_append_right _ (List.mem_singleton_self _)
  have hp0 : OMA.S_oeis_a375889.pre 0 = [] := rfl
  have ha0 : OMA.S_oeis_a375889.a 0 = 1 := by
    show OMA.S_oeis_a375889.next (OMA.S_oeis_a375889.pre 0) = 1
    rw [hp0, OMA.S_oeis_a375889.next, if_pos rfl]
  have hp1 : OMA.S_oeis_a375889.pre 1 = [1] := by
    show OMA.S_oeis_a375889.pre 0 ++ [OMA.S_oeis_a375889.a 0] = [1]
    simp only [hp0, ha0, List.nil_append]
  have ha1 : OMA.S_oeis_a375889.a 1 = 3 := by
    show OMA.S_oeis_a375889.next (OMA.S_oeis_a375889.pre 1) = 3
    rw [hp1, OMA.S_oeis_a375889.next, if_neg (List.cons_ne_nil 1 []), if_pos rfl]
  have hnext3 : ∀ n : ℕ, 2 ≤ n → OMA.S_oeis_a375889.a n =
      sInf {m | 0 < m ∧ m ∉ OMA.S_oeis_a375889.pre n ∧
        1 < Nat.gcd m ((OMA.S_oeis_a375889.pre n).getLastD 0) ∧
        m &&& (OMA.S_oeis_a375889.pre n).getLastD 0 =
          min m ((OMA.S_oeis_a375889.pre n).getLastD 0)} := by
    intro n hn
    have h1 : OMA.S_oeis_a375889.pre n ≠ [] := by
      intro h
      have := hlen n
      rw [h] at this
      simp at this
      omega
    have h2 : OMA.S_oeis_a375889.pre n ≠ [1] := by
      intro h
      have := hlen n
      rw [h] at this
      simp at this
      omega
    show OMA.S_oeis_a375889.next (OMA.S_oeis_a375889.pre n) = _
    rw [OMA.S_oeis_a375889.next, if_neg h1, if_neg h2]
  have hne1 : ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a375889.a n ≠ 1 := by
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1
      rw [ha1]
      decide
    · rw [hnext3 n (by omega)]
      rcases Set.eq_empty_or_nonempty {m | 0 < m ∧ m ∉ OMA.S_oeis_a375889.pre n ∧
          1 < Nat.gcd m ((OMA.S_oeis_a375889.pre n).getLastD 0) ∧
          m &&& (OMA.S_oeis_a375889.pre n).getLastD 0 =
            min m ((OMA.S_oeis_a375889.pre n).getLastD 0)} with hS | hS
      · rw [hS, Nat.sInf_empty]
        decide
      · intro heq
        have hm := (Nat.sInf_mem hS).2.1
        rw [heq] at hm
        have h1mem := hmem n 0 (by omega)
        rw [ha0] at h1mem
        exact hm h1mem
  have hin : ∀ n : ℕ, 2 ≤ n → OMA.S_oeis_a375889.a n ∈
      {m | 0 < m ∧ m ∉ OMA.S_oeis_a375889.pre n ∧
        1 < Nat.gcd m ((OMA.S_oeis_a375889.pre n).getLastD 0) ∧
        m &&& (OMA.S_oeis_a375889.pre n).getLastD 0 =
          min m ((OMA.S_oeis_a375889.pre n).getLastD 0)} := by
    intro n hn
    have hlast : (OMA.S_oeis_a375889.pre n).getLastD 0 ≠ 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hsucc, hcat]
      exact hne1 k (by omega)
    rw [hnext3 n hn]
    exact Nat.sInf_mem (hne _ hlast)
  have hnot : ∀ n : ℕ, OMA.S_oeis_a375889.a n ∉ OMA.S_oeis_a375889.pre n := by
    intro n
    by_cases h0 : n = 0
    · subst h0
      rw [hp0]
      simp
    · by_cases h1 : n = 1
      · subst h1
        rw [hp1, ha1]
        decide
      · exact (hin n (by omega)).2.1
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · have h1 := hmem j i h
    rw [hij] at h1
    exact absurd h1 (hnot j)
  · exact h
  · have h1 := hmem i j h
    rw [← hij] at h1
    exact absurd h1 (hnot i)
