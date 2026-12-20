import OMAStatements.S_oeis_a212495
import Mathlib

-- Problem: A212495 versus A033036 (base-11 numbers with only odd digits versus only even digits).
-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Proof sketch: counting. Writing n = d + 11m, the even-digit numbers below 11^k number at least 6^k
-- (injection from pairs (even digit, even-digit m)), while the odd-digit numbers below 11^k number
-- at most (5^(k+1) - 5)/4. Since 5^(k+2) <= 4*6^k for k >= 11, count odd x <= count even x for all
-- x >= 11^11. For i >= 11^11 the i-th odd-digit number o is at least i, and count odd (o+1) = i+1,
-- so i < count even (o+1), giving nth even i <= o by Nat.nth_lt_of_lt_count. Hence the set is finite.

open OMA.S_oeis_a212495 Finset Set Nat List

theorem a212495_digits_cons (d m : ℕ) (hd : d < 11) (h : d + 11 * m ≠ 0) :
    digits 11 (d + 11 * m) = d :: digits 11 m := by
  apply digits_add 11 (by norm_num) d m hd
  by_contra hc
  push_neg at hc
  apply h; rw [hc.1, hc.2]

theorem a212495_even_step (d m : ℕ) (hd : d < 11) (hde : Even d) (hm : evenDigits m) :
    evenDigits (d + 11 * m) := by
  intro x hx
  by_cases h : d + 11 * m = 0
  · rw [h] at hx; simp at hx
  · rw [a212495_digits_cons d m hd h] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hde
    · exact hm x hx

theorem a212495_odd_step (d m : ℕ) (hd : d < 11) (hdo : Odd d) (hm : m = 0 ∨ oddDigits m) :
    oddDigits (d + 11 * m) := by
  have h : d + 11 * m ≠ 0 := by
    intro h; have : d = 0 := by omega
    subst this; exact (not_odd_zero hdo)
  refine ⟨pos_of_ne_zero h, ?_⟩
  intro x hx
  rw [a212495_digits_cons d m hd h] at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hdo
  · rcases hm with rfl | hm
    · simp at hx
    · exact hm.2 x hx

open Classical in
theorem a212495_even_card (k : ℕ) : 6 ^ k ≤ #{x ∈ range (11 ^ k) | evenDigits x} := by
  induction k with
  | zero =>
    simp only [pow_zero]
    apply Finset.card_pos.2
    exact ⟨0, Finset.mem_filter.2 ⟨by simp, fun d hd => by simp at hd⟩⟩
  | succ k ih =>
    set E := ({x ∈ range (11 ^ k) | evenDigits x} : Finset ℕ)
    let D : Finset ℕ := {0, 2, 4, 6, 8, 10}
    have hD : #D = 6 := by decide
    have hinj : InjOn (fun p : ℕ × ℕ => p.1 + 11 * p.2) (D ×ˢ E : Finset (ℕ × ℕ)) := by
      rintro ⟨a, b⟩ ha ⟨c, e⟩ hc hEq
      simp only [coe_product, mem_prod, mem_coe] at ha hc
      have ha1 : a < 11 := by
        have := ha.1; simp [D] at this; omega
      have hc1 : c < 11 := by
        have := hc.1; simp [D] at this; omega
      simp only at hEq
      have h1 : a = c := by omega
      have h2 : b = e := by omega
      rw [h1, h2]
    have hmaps : ∀ p ∈ D ×ˢ E, (fun p : ℕ × ℕ => p.1 + 11 * p.2) p ∈
        ({x ∈ range (11 ^ (k + 1)) | evenDigits x} : Finset ℕ) := by
      rintro ⟨a, b⟩ hp
      rw [Finset.mem_product] at hp
      obtain ⟨ha, hb⟩ := hp
      simp [E] at hb
      have ha' : a < 11 ∧ Even a := by
        simp [D] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp
      refine ⟨?_, a212495_even_step a b ha'.1 ha'.2 hb.2⟩
      rw [pow_succ]; nlinarith [ha'.1, hb.1]
    have := card_le_card_of_injOn _ hmaps hinj
    rw [card_product, hD] at this
    rw [pow_succ]; nlinarith [ih, this]

open Classical in
theorem a212495_odd_card (k : ℕ) : 4 * #{x ∈ range (11 ^ k) | oddDigits x} + 5 ≤ 5 ^ (k + 1) := by
  induction k with
  | zero =>
    have : ({x ∈ range (11 ^ 0) | oddDigits x} : Finset ℕ) = ∅ := by
      ext x; simp [oddDigits]; omega
    rw [this]; simp
  | succ k ih =>
    set O := ({x ∈ range (11 ^ k) | oddDigits x} : Finset ℕ)
    let D : Finset ℕ := {1, 3, 5, 7, 9}
    have hD : #D = 5 := by decide
    have hsub : ({x ∈ range (11 ^ (k + 1)) | oddDigits x} : Finset ℕ) ⊆
        (D ×ˢ (insert 0 O)).image (fun p : ℕ × ℕ => p.1 + 11 * p.2) := by
      intro n hn
      simp at hn
      obtain ⟨hlt, hpos, hod⟩ := hn
      rw [Finset.mem_image]
      refine ⟨(n % 11, n / 11), ?_, by simp only; omega⟩
      rw [mem_product]
      have hdig := digits_def' (b := 11) (by norm_num) hpos
      have hodd : Odd (n % 11) := hod _ (by rw [hdig]; exact mem_cons_self)
      constructor
      · simp [D]
        have : n % 11 < 11 := mod_lt _ (by norm_num)
        obtain ⟨j, hj⟩ := hodd
        omega
      · rw [mem_insert]
        by_cases h0 : n / 11 = 0
        · left; exact h0
        · right
          simp [O]
          refine ⟨?_, pos_of_ne_zero h0, fun d hd => hod d ?_⟩
          · rw [pow_succ] at hlt; exact (div_lt_iff_lt_mul (by norm_num)).2 hlt
          · rw [hdig]; exact mem_cons_of_mem (n % 11) hd
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := D ×ˢ (insert 0 O)) (f := fun p : ℕ × ℕ => p.1 + 11 * p.2)
    rw [card_product, hD] at h2
    have h3 := card_insert_le 0 O
    rw [pow_succ 5 (k + 1)]
    nlinarith [h1, h2, h3, ih]

theorem a212495_ineq (k : ℕ) (hk : 11 ≤ k) : 5 ^ (k + 2) ≤ 4 * 6 ^ k := by
  induction k, hk using le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, pow_succ 6]
    calc 5 ^ (k + 2) * 5 ≤ 4 * 6 ^ k * 5 := mul_le_mul_right 5 ih
      _ ≤ 4 * (6 ^ k * 6) := by rw [← mul_assoc]; exact mul_le_mul_left _ (by norm_num)

open Classical in
theorem a212495_count (x : ℕ) (hx : 11 ^ 11 ≤ x) :
    count oddDigits x ≤ count evenDigits x := by
  set k := log 11 x with hk
  have hx0 : x ≠ 0 := by positivity
  have h1 : 11 ^ k ≤ x := pow_log_le_self 11 hx0
  have h2 : x < 11 ^ (k + 1) := lt_pow_succ_log_self (by norm_num) x
  have hk11 : 11 ≤ k := by
    rw [hk]; exact le_log_of_pow_le (by norm_num) hx
  have hE : count evenDigits (11 ^ k) ≤ count evenDigits x := count_monotone _ h1
  have hO : count oddDigits x ≤ count oddDigits (11 ^ (k + 1)) :=
    count_monotone _ h2.le
  rw [count_eq_card_filter_range] at hE hO
  rw [count_eq_card_filter_range] at hO
  have a := a212495_even_card k
  have b := a212495_odd_card (k + 1)
  have c := a212495_ineq k hk11
  rw [count_eq_card_filter_range] at hE ⊢
  rw [count_eq_card_filter_range]
  have : 5 ^ (k + 1 + 1) = 5 ^ (k + 2) := rfl
  omega

theorem a212495_odd_infinite : (ofPred oddDigits).Infinite := by
  let r : ℕ → ℕ := fun m => rec 1 (fun _ x => 1 + 11 * x) m
  have hr : ∀ m, oddDigits (r m) ∧ m < r m := by
    intro m
    induction m with
    | zero => exact ⟨by
        show oddDigits 1
        have := a212495_odd_step 1 0 (by norm_num) (by decide) (Or.inl rfl)
        simpa using this, by simp [r]⟩
    | succ m ih =>
      have e : r (m + 1) = 1 + 11 * r m := rfl
      rw [e]
      exact ⟨a212495_odd_step 1 (r m) (by norm_num) (by decide) (Or.inr ih.1), by omega⟩
  apply infinite_of_forall_exists_gt
  intro a
  exact ⟨r a, (hr a).1, (hr a).2⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a212495.main := by
  classical
  apply (finite_lt_nat (11 ^ 11)).subset
  intro i hi
  simp only [mem_setOf_eq] at hi ⊢
  by_contra hge
  push_neg at hge
  have hinf := a212495_odd_infinite
  have hle : i ≤ nth oddDigits i := le_nth (fun hf => absurd hf hinf)
  have hc : Nat.count oddDigits (nth oddDigits i + 1) = i + 1 := by
    rw [count_succ, count_nth_of_infinite hinf, if_pos (nth_mem_of_infinite hinf i)]
  have hcnt := a212495_count (nth oddDigits i + 1) (by omega)
  have hlt : nth evenDigits i < nth oddDigits i + 1 :=
    nth_lt_of_lt_count (by omega)
  omega
