import OMAStatements.S_oeis_a287877

-- Credit: @manolosake
-- OEIS A287877. Board notes #694801 and #893957 discuss the smooth image.
-- Here pairs of trailing zeroes can be removed in a descent argument:
-- an odd-length prefix gives zero, an even-length prefix gives the same image.

namespace OMA.R_oeis_a287877_R1
open OMA.S_oeis_a287877

private theorem pair : ∀ l : List ℕ, pt (l ++ [0, 0]) = 0 ∨ pt (l ++ [0, 0]) = pt l
  | [] => by decide
  | [_] => by simp [pt]
  | a :: b :: l => by
    rcases pair l with h | h
    · left; simp [pt, h]
    · right; simp [pt, h]

private theorem strip (m : ℕ) (hm : 0 < m) : f (100 * m) = 0 ∨ f (100 * m) = f m := by
  have hd := Nat.digits_base_pow_mul (k := 2) (show 1 < 10 by decide) hm
  change Nat.digits 10 (100 * m) = [0, 0] ++ Nat.digits 10 m at hd
  simp only [f, if_neg (Nat.ne_of_gt hm), if_neg (show 100 * m ≠ 0 by omega), hd,
    List.reverse_cons, List.append_assoc, List.nil_append, List.cons_append]
  exact pair _

private theorem small (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : a < 10) (hne : a ≠ 0)
    (hd : p ∣ a) : p ≤ 7 := by
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
  have h8 : p ≠ 8 := by rintro rfl; exact (by decide : ¬ Nat.Prime 8) hp
  have h9 : p ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
  omega

private theorem factors (p : ℕ) (hp : p.Prime) :
    ∀ l : List ℕ, (∀ a ∈ l, a < 10) → pt l ≠ 0 → p ∣ pt l → p ≤ 7
  | [], _, _, hd => (hp.not_dvd_one hd).elim
  | [a], h, hn, hd => small p hp a (h a (by simp)) hn hd
  | a :: b :: l, h, hn, hd => by
    rw [pt] at hn hd
    rcases hp.dvd_mul.mp hd with hab | hl
    · have ha := hp.dvd_of_dvd_pow hab
      by_cases hz : a = 0
      · subst a
        cases b with
        | zero => exact (hp.not_dvd_one (by simpa using hab)).elim
        | succ b => simp at hn
      exact small p hp a (h a (by simp)) hz ha
    · exact factors p hp l (fun d he => h d (by simp [he])) (right_ne_zero_of_mul hn) hl

private theorem image (x : ℕ) (hn : f x ≠ 0) (p : ℕ) (hp : p.Prime) (hd : p ∣ f x) :
    p ≤ 7 := by
  by_cases hx : x = 0
  · simp [hx, f] at hn
  rw [f, if_neg hx] at hn hd
  exact factors p hp _ (fun _ ha => Nat.digits_lt_base (by decide) (List.mem_reverse.mp ha)) hn hd

set_option maxRecDepth 4096 in
private theorem named (x : ℕ) (hx : x ≤ 9 ∨ x = 2592 ∨ x = 24547284284866560000000000) :
    f x = x := by
  rcases hx with h | rfl | rfl
  · interval_cases x <;> decide
  · decide
  · decide +kernel

/-- All one- and two-digit starts, including zero, reach a single digit. -/
def H1 : Prop := ∀ n : ℕ, n < 100 → ∃ k : ℕ, f^[k + 1] n ≤ 9

/-- Only smooth starts without a final pair of zeroes require a descent estimate.
The descent time need not be bounded uniformly. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 ≤ n → ¬ 100 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) →
    ∃ k : ℕ, f^[k + 1] n < n ∨ f^[k + 1] n = 2592 ∨
      f^[k + 1] n = 24547284284866560000000000

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a287877.main := by
  intro h₁ h₂
  have basin (n : ℕ)
      (hs : n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) :
      ∃ k : ℕ, f^[k + 1] n ≤ 9 ∨ f^[k + 1] n = 2592 ∨
        f^[k + 1] n = 24547284284866560000000000 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases ht : n < 100
      · obtain ⟨k, hk⟩ := h₁ n ht
        exact ⟨k, Or.inl hk⟩
      by_cases hd : 100 ∣ n
      · obtain ⟨m, rfl⟩ := hd
        rcases strip m (by omega) with hz | he
        · exact ⟨0, Or.inl (by change f (100 * m) ≤ 9; omega)⟩
        obtain ⟨k, hk⟩ := ih m (by omega)
          (fun _ p hp hpm => hs (by omega) p hp (dvd_mul_of_dvd_right hpm 100))
        refine ⟨k, ?_⟩
        simp only [Function.iterate_succ_apply, he] at hk ⊢
        exact hk
      obtain ⟨k, hk⟩ := h₂ n (by omega) hd (hs (by omega))
      rcases hk with hlt | hex
      · obtain ⟨j, hj⟩ := ih (f^[k + 1] n) hlt (by
          rw [Function.iterate_succ_apply']
          exact image _)
        refine ⟨j + 1 + k, ?_⟩
        rw [Nat.add_assoc (j + 1) k 1, Function.iterate_add_apply]
        exact hj
      exact ⟨k, Or.inr hex⟩
  
  have reaches (n : ℕ) : ∃ j : ℕ, f^[j] n ≤ 9 ∨ f^[j] n = 2592 ∨
      f^[j] n = 24547284284866560000000000 := by
    obtain ⟨k, hk⟩ := basin (f n) (image n)
    refine ⟨k + 1 + 1, ?_⟩
    rw [Function.iterate_succ_apply f (k + 1)]
    exact hk
  constructor
  · intro n
    obtain ⟨j, hj⟩ := reaches n
    exact ⟨j, named _ hj⟩
  intro x
  refine ⟨fun hx => ?_, named x⟩
  obtain ⟨j, hj⟩ := reaches x
  rwa [Function.iterate_fixed hx] at hj

end OMA.R_oeis_a287877_R1
