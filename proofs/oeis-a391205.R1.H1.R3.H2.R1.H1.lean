import OMAReductions.R_oeis_a391205_R1_H1_R3_H2_R1

-- Credit: @William7743
/-
Extend decimal suffixes one place at a time. A seven at the new place
survives every further extension, so that branch needs no more tests.
For c = 1 six digits suffice. For c = 2 we use eight. There is no
upper bound on the input to the resulting two theorems.
-/
namespace OMA.SevenWindow

def allowed (c r : ℕ) : Bool :=
  decide (c = 1 ∧ r % 2 = 1 ∨ c = 2 ∧ r % 10 ≠ 0)

def covers (c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, i, r => (List.range 10).all fun j =>
      let t := r + 10^i*j
      !allowed c t ||
      (List.range 14).any (fun k =>
        decide (t^(k+1)/10^i%10 = 7 ∨ (k+1)*c^k*t/10^i%10 = 7)) ||
      covers c n (i+1) t

def Wins (c r d : ℕ) : Prop :=
  ∃ k i : ℕ, k < 14 ∧ i < d ∧
    (r^(k+1)/10^i%10 = 7 ∨ (k+1)*c^k*r/10^i%10 = 7)

theorem digit {i a b : ℕ} (h : a ≡ b [MOD 10^(i+1)]) :
    a/10^i%10 = b/10^i%10 := by
  rw [pow_succ] at h
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b]
  exact congrArg (· / 10^i) h

theorem sound (c r : ℕ) (hr : allowed c r = true) (n i : ℕ)
    (cert : covers c n i (r % 10^i) = true) : Wins c r (i+n) := by
  induction n generalizing i with
  | zero => simp [covers] at cert
  | succ n ih =>
    rw [covers] at cert
    have step := List.all_eq_true.mp cert (r/10^i%10)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have ext : r%10^i + 10^i*(r/10^i%10) = r%10^(i+1) := by
      rw [pow_succ, Nat.mod_mul]
    have hd : 10 ∣ 10^(i+1) := by rw [pow_succ]; exact dvd_mul_left _ _
    have ok : allowed c (r%10^(i+1)) = true := by
      unfold allowed at *
      rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 2 ∣ 10) hd),
        Nat.mod_mod_of_dvd _ hd]
      exact hr
    simp only [ext, ok, Bool.not_true, Bool.false_or, Bool.or_eq_true] at step
    rcases step with hit | nextStep
    · obtain ⟨k, hk, hit⟩ := List.any_eq_true.mp hit
      refine ⟨k, i, List.mem_range.mp hk, by omega, ?_⟩
      have he : r ≡ r%10^(i+1) [MOD 10^(i+1)] := by simp [Nat.ModEq]
      rw [digit (he.pow (k+1)), digit (he.mul_left ((k+1)*c^k))]
      exact of_decide_eq_true hit
    · rw [show i + (n+1) = i+1+n by omega]
      exact ih (i+1) nextStep

set_option maxHeartbeats 4000000 in
theorem six (r : ℕ) (h : r%2 = 1) : Wins 1 r 6 := by
  have cert : covers 1 6 0 0 = true := by decide +kernel
  apply sound 1 r (by simp [allowed, h]) 6 0
  simpa [Nat.mod_one] using cert

set_option maxHeartbeats 12000000 in
theorem eight (r : ℕ) (h : r%10 ≠ 0) : Wins 2 r 8 := by
  have cert : covers 2 8 0 0 = true := by decide +kernel
  apply sound 2 r (by simp [allowed, h]) 8 0
  simpa [Nat.mod_one] using cert

/-- Neither window can be shortened while keeping the same fourteen tests. -/
theorem sharp :
    66665 % 2 = 1 ∧ ¬ Wins 1 66665 5 ∧
    3082625 % 10 ≠ 0 ∧ ¬ Wins 2 3082625 7 := by
  have miss₁ : ∀ k : Fin 14, ∀ i : Fin 5,
      ¬ (66665^(k.val+1)/10^i.val%10 = 7 ∨
        (k.val+1)*1^k.val*66665/10^i.val%10 = 7) := by decide +kernel
  have miss₂ : ∀ k : Fin 14, ∀ i : Fin 7,
      ¬ (3082625^(k.val+1)/10^i.val%10 = 7 ∨
        (k.val+1)*2^k.val*3082625/10^i.val%10 = 7) := by decide +kernel
  refine ⟨by decide, ?_, by decide, ?_⟩
  · rintro ⟨k, i, hk, hi, hit⟩
    exact miss₁ ⟨k, hk⟩ ⟨i, hi⟩ hit
  · rintro ⟨k, i, hk, hi, hit⟩
    exact miss₂ ⟨k, hk⟩ ⟨i, hi⟩ hit

end OMA.SevenWindow

theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R3_H2_R1.H1 := by
  intro c r h _
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨k, i, hk, hi, hit⟩ := OMA.SevenWindow.six r h
    exact ⟨k, i, hk, by omega, hit⟩
  · exact OMA.SevenWindow.eight r h
