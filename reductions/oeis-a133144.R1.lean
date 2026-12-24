import OMAStatements.S_oeis_a133144

-- Credit: @manolosake
-- A133144. Board note #496006 searched smooth cores numerically.
-- Strip trailing zeroes before applying strong induction on those cores.

namespace OMA.R_oeis_a133144_R1
open OMA.S_oeis_a133144

private theorem strip (m : ℕ) (hm : 0 < m) : powerback (10 * m) = powerback m := by
  unfold powerback rev
  rw [Nat.digits_base_mul (by decide) hm, Nat.ofDigits_reverse_zero_cons]

private theorem small (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : a < 10) (hne : a ≠ 0)
    (hd : p ∣ a) : p ≤ 7 := by
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
  have h8 : p ≠ 8 := by rintro rfl; exact (by decide : ¬ Nat.Prime 8) hp
  have h9 : p ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
  omega

private theorem factors (p : ℕ) (hp : p.Prime) :
    ∀ l : List ℕ, (∀ a ∈ l, a < 10) → train l ≠ 0 → p ∣ train l → p ≤ 7
  | [], _, _, hd => (hp.not_dvd_one hd).elim
  | [a], h, hn, hd => small p hp a (h a (by simp)) hn hd
  | a :: b :: l, h, hn, hd => by
    rw [train] at hn hd
    rcases hp.dvd_mul.mp hd with hab | hl
    · have ha := hp.dvd_of_dvd_pow hab
      by_cases hz : a = 0
      · subst a
        cases b with
        | zero => exact (hp.not_dvd_one (by simpa using hab)).elim
        | succ b => simp at hn
      exact small p hp a (h a (by simp)) hz ha
    · exact factors p hp l (fun d he => h d (by simp [he])) (right_ne_zero_of_mul hn) hl

private theorem image (x : ℕ) (hn : powerback x ≠ 0) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ powerback x) : p ≤ 7 := by
  by_cases hx : rev x = 0
  · simp [powerback, powertrain, hx] at hn
  rw [powerback, powertrain, if_neg hx] at hn hd
  exact factors p hp _ (fun _ ha => Nat.digits_lt_base (by decide) (List.mem_reverse.mp ha)) hn hd

private theorem small_fixed (x : ℕ) (h : x ≤ 9 ∨ x = 25) : powerback x = x := by
  rcases h with h | rfl
  · interval_cases x <;> decide
  · decide

theorem cycle : powerback 175 = 78125 ∧ powerback 78125 = 175 := by decide

/-- The first hundred inputs have one of twelve explicit destinations. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 100 → ∃ k : ℕ, powerback^[k + 1] n ≤ 9 ∨
    powerback^[k + 1] n = 25 ∨ powerback^[k + 1] n = 78125

/-- Only the smallest point of the known nontrivial cycle needs an exception.
Every other nonfixed smooth core must eventually drop below its starting value. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 ≤ n → ¬ 10 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) →
    powerback n ≠ n → n ≠ 175 → ∃ k : ℕ, powerback^[k + 1] n < n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133144.main := by
  intro h₁ h₂
  have basin (n : ℕ) (hs : n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) :
      ∃ k : ℕ, powerback (powerback^[k + 1] n) = powerback^[k + 1] n ∨
        powerback^[k + 1] n = 175 ∨ powerback^[k + 1] n = 78125 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases ht : n < 100
      · obtain ⟨k, hk⟩ := h₁ n ht
        refine ⟨k, ?_⟩
        rcases hk with h | h | h
        · exact Or.inl (small_fixed _ (Or.inl h))
        · exact Or.inl (small_fixed _ (Or.inr h))
        · exact Or.inr (Or.inr h)
      by_cases hd : 10 ∣ n
      · obtain ⟨m, rfl⟩ := hd
        have he := strip m (by omega)
        obtain ⟨k, hk⟩ := ih m (by omega)
          (fun _ p hp hpm => hs (by omega) p hp (dvd_mul_of_dvd_right hpm 10))
        refine ⟨k, ?_⟩
        simp only [Function.iterate_succ_apply, he] at hk ⊢
        exact hk
      by_cases hf : powerback n = n
      · exact ⟨0, Or.inl (by change powerback (powerback n) = powerback n; rw [hf, hf])⟩
      by_cases hc : n = 175
      · subst n
        exact ⟨0, Or.inr (Or.inr cycle.1)⟩
      obtain ⟨k, hk⟩ := h₂ n (by omega) hd (hs (by omega)) hf hc
      obtain ⟨j, hj⟩ := ih (powerback^[k + 1] n) hk (by
        rw [Function.iterate_succ_apply']
        exact image _)
      refine ⟨j + 1 + k, ?_⟩
      rw [Nat.add_assoc (j + 1) k 1, Function.iterate_add_apply]
      exact hj
  intro n
  obtain ⟨k, hk⟩ := basin (powerback n) (image n)
  refine ⟨k + 1 + 1, ?_⟩
  rw [Function.iterate_succ_apply powerback (k + 1)]
  exact hk

end OMA.R_oeis_a133144_R1
