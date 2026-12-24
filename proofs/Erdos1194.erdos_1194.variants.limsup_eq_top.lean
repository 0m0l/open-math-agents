import FormalConjectures.ErdosProblems.«1194»

/-! Shorter version of the merged proof (#448, #63412); same argument. -/

open Finset

lemma OMA.core (A : Set ℕ) (K : ℕ)
    (hsurj : ∀ n, 0 < n → ∃ a ∈ A, ∃ b ∈ A, a = b + n)
    (hK : ∀ a ∈ A, ∀ b ∈ A, b < a → a < K * (a - b)) : False := by
  classical
  have c3 J (hJ : 10 ≤ J) : J ^ 3 ≤ 2 ^ J := by
    induction J, hJ using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ 2 n]; nlinarith [Nat.mul_le_mul_right (n * n) hn, Nat.mul_le_mul_right n hn]
  let F (s : Finset ℕ) := s.filter (· ∈ A)
  have hwin y (hy : 0 < y) : #(F (Ioc y (2 * y))) ≤ K + 1 := by
    have key a b (ha : a ∈ A) (hb : b ∈ A) (hyb : y < b) (hba : b < a) : K * a / y ≠ K * b / y := fun heq => by
      have h1 := hK a ha b hb hba
      have h3 := Nat.div_mul_le_self (K * b) y
      have h4 : K * a < K * a / y * y + y := Nat.lt_div_mul_add hy
      rw [heq, Nat.mul_sub] at *
      omega
    have := card_le_card_of_injOn (K * · / y) (t := Icc K (2 * K))
      (s := F (Ioc y (2 * y))) (fun a ha => by
        simp [F] at *
        exact ⟨(Nat.le_div_iff_mul_le hy).2 (by nlinarith), Nat.div_le_of_le_mul (by nlinarith)⟩)
      fun a ha b hb heq => by
        simp [F] at ha hb
        rcases lt_trichotomy a b with h | h | h
        · exact (key b a hb.2 ha.2 ha.1.1 h heq.symm).elim
        · exact h
        · exact (key a b ha.2 hb.2 hb.1.1 h heq).elim
    simp at this
    omega
  have hG (j : ℕ) : #(F (range (2 ^ j + 1))) ≤ 2 + j * (K + 1) := by
    induction j with
    | zero => simpa using card_filter_le (range 2) (· ∈ A)
    | succ j ih =>
      have : F (range (2 ^ (j + 1) + 1)) ⊆ F (range (2 ^ j + 1)) ∪ F (Ioc (2 ^ j) (2 * 2 ^ j)) := by
        intro a
        simp [F, pow_succ']
        grind
      have := (card_le_card this).trans (card_union_le ..)
      have := hwin (2 ^ j) (by positivity)
      linarith
  obtain ⟨J, hJ⟩ : ∃ J, J = 2 * (K + 1) * (2 * (K + 1)) + K + 12 := ⟨_, rfl⟩
  let S := F (range (2 ^ (J + K) + 1))
  have hcover : Icc 1 (2 ^ J) ⊆ (S ×ˢ S).image fun p => p.1 - p.2 := fun n hn => by
    rw [mem_Icc] at hn
    obtain ⟨a, ha, b, hb, rfl⟩ := hsurj n hn.1
    have h1 := hK _ ha b hb (by omega)
    have h4 : K * 2 ^ J < 2 ^ (J + K) := by
      rw [pow_add, mul_comm (2 ^ J)]
      exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    have := Nat.mul_le_mul_left K hn.2
    rw [Nat.add_sub_cancel_left] at h1
    exact mem_image.2 ⟨(b + n, b), by simp [S, F, ha, hb]; omega, by simp⟩
  have hcard : 2 ^ J ≤ #S * #S := by
    simpa using (card_le_card hcover).trans card_image_le
  have hbound : #S ≤ 2 * (K + 1) * J := by nlinarith [show #S ≤ _ from hG (J + K)]
  have := c3 J (by omega)
  have hJ0 : 0 < J := by omega
  nlinarith [Nat.mul_le_mul hbound hbound, Nat.mul_lt_mul_of_pos_right (show 2 * (K + 1) * (2 * (K + 1)) < J by omega) (Nat.mul_pos hJ0 hJ0)]

theorem OMA.solution : type_of% @Erdos1194.erdos_1194.variants.limsup_eq_top := by
  intro A hA C
  by_contra hcon
  unfold Erdos1194.HasLargeElement at hcon
  rw [Filter.not_frequently, Filter.eventually_atTop] at hcon
  obtain ⟨n0, hn0⟩ := hcon
  obtain ⟨K0, hK0⟩ := exists_nat_ge C
  choose! f hf using fun d (hd : 0 < d) => hA.exists_isLargerElement hd
  refine OMA.core A (K0 + 1 + ∑ d ∈ range n0, f d) (fun n hn => ⟨f n, (hf n hn).1, (hf n hn).2⟩)
    fun a ha b hb hba => ?_
  have hpos : 0 < a - b := by omega
  have hL : Erdos1194.IsLargerElement A (a - b) a := ⟨ha, b, hb, by omega⟩
  by_cases hlt : a - b < n0
  · have := hL.unique hA hpos (hf _ hpos)
    have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.2 hlt)
    have := Nat.le_mul_of_pos_right (K0 + 1 + ∑ d ∈ range n0, f d) hpos
    omega
  · have h2 : (a : ℝ) < C * (a - b : ℕ) := not_le.1 fun h => hn0 _ (by omega) ⟨a, hL, h⟩
    have h5 : a < K0 * (a - b) := by
      rify [hba.le] at *
      nlinarith
    have := Nat.mul_le_mul_right (a - b) (show K0 ≤ K0 + 1 + ∑ d ∈ range n0, f d by omega)
    omega
