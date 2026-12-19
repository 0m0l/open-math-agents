import OMAReductions.R_oeis_a214788_R1

/-!
# oeis-a214788.R1.H1

For `4 ≤ n ≤ 1000` the kernel checks that `n` is prime, or `n ∈ {6, 8}`, or `n ∤ F(n-4) + 5`.
The last rules out `b n = n - 3`, since `b n` satisfies its defining divisibility. For `n = 6`,
`k = 2` already works, so `b 6 ≤ 2`.
-/

namespace OMA.A214788R1H1

open OMA.S_oeis_a214788

/-- `allb n f` checks `f i` for every `i < n`. -/
def allb (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i r => r && f i) n

theorem allb_spec {n : ℕ} {f : ℕ → Bool} (h : allb n f = true) : ∀ a < n, f a = true := by
  induction n with
  | zero => intro a ha; omega
  | succ k ih =>
    intro a ha
    have h' : allb k f = true ∧ f k = true := by simpa [allb] using h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h1 | h1
    · exact ih h'.1 a h1
    · exact h1 ▸ h'.2

/-- Trial division by odd numbers: `td p fuel d` (for odd `d`) is true when no odd `m` with
`d ≤ m`, `m * m ≤ p` divides `p`. -/
def td (p : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false)
    (fun _ r d => cond (Nat.blt p (d * d)) true (!(p % d == 0) && r (d + 2))) fuel

theorem td_spec (p : ℕ) : ∀ fuel d, td p fuel d = true → d % 2 = 1 →
    ∀ m, d ≤ m → m % 2 = 1 → m * m ≤ p → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [td] at h
  | succ f ih =>
    intro d h hd m hm hmo hmp hdvd
    have h' : (Nat.blt p (d * d) || (!(p % d == 0) && td p f (d + 2))) = true := by
      have : td p (f + 1) d = cond (Nat.blt p (d * d)) true (!(p % d == 0) && td p f (d + 2)) := rfl
      rw [this] at h
      cases hb : Nat.blt p (d * d) <;> simp_all
    rcases Bool.or_eq_true_iff.mp h' with h1 | h1
    · have := Nat.blt_eq.mp h1
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · have h2 := Bool.and_eq_true_iff.mp h1
      rcases Nat.eq_or_lt_of_le hm with e | e
      · subst e
        have : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [this] at h2
      · exact ih (d + 2) h2.2 (by omega) m (by omega) hmo hmp hdvd

/-- Primality by trial division by odd numbers up to 513 (enough below 2^18). -/
def pr (p : ℕ) : Bool := p == 2 || (Nat.blt 2 p && p % 2 == 1 && td p 256 3)

theorem pr_spec (p : ℕ) (h : pr p = true) : p.Prime := by
  simp only [pr, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with h | ⟨⟨hp, hodd⟩, htd⟩
  · subst h; exact Nat.prime_two
  have nd := td_spec p 256 3 htd rfl
  rw [Nat.prime_def_minFac]
  refine ⟨by omega, ?_⟩
  by_contra hne
  have hnp : ¬ p.Prime := fun hpr => hne hpr.minFac_eq
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  have hdv := Nat.minFac_dvd p
  have hmo : p.minFac % 2 = 1 := by
    rcases hmp.eq_two_or_odd with e | e
    · rw [e] at hdv; omega
    · exact e
  have h3 : 3 ≤ p.minFac := by have := hmp.two_le; omega
  exact nd p.minFac h3 hmo (by nlinarith) hdv


/-- The check for one `n`. -/
def f (n : ℕ) : Bool := pr n || n == 6 || n == 8 || !((Nat.fib (n - 4) + 5) % n == 0)

set_option maxRecDepth 100000 in
theorem all_ok : allb 997 (fun i => f (4 + i)) = true := by decide +kernel

theorem key (n : ℕ) (hn : 4 ≤ n) (h : ¬ n ∣ Nat.fib (n - 4) + 5) : (n : ℤ) - 3 ≠ (b n : ℤ) := by
  intro heq
  unfold b at heq
  split_ifs at heq with hex
  · have hs := Nat.find_spec hex
    have hb : Nat.find hex = n - 3 := by omega
    rw [hb, show n - 3 - 1 = n - 4 by omega] at hs
    exact h hs.2
  · omega

theorem six : (6 : ℤ) - 3 ≠ (b 6 : ℤ) := by
  have hex : ∃ k, 2 ≤ k ∧ 6 ∣ Nat.fib (k - 1) + 5 := ⟨2, le_refl _, by decide⟩
  have hle : Nat.find hex ≤ 2 := Nat.find_min' hex ⟨le_refl _, by decide⟩
  unfold b
  rw [dif_pos hex]
  omega

end OMA.A214788R1H1

open OMA.S_oeis_a214788 OMA.A214788R1H1 in
theorem OMA.solution : OMA.R_oeis_a214788_R1.H1 := by
  intro n h1 h2 heq
  by_cases h4 : n < 4
  · interval_cases n
    · have : (0 : ℤ) ≤ (b 1 : ℤ) := Int.natCast_nonneg _
      omega
    · exact Or.inr Nat.prime_two
    · exact Or.inr Nat.prime_three
  have hf := allb_spec all_ok (n - 4) (by omega)
  rw [show 4 + (n - 4) = n by omega] at hf
  unfold f at hf
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hf
  rcases hf with ((hp | h6) | h8) | hd
  · exact Or.inr (pr_spec n hp)
  · subst h6; exact absurd heq six
  · exact Or.inl h8
  · refine absurd heq (key n (by omega) ?_)
    intro hdvd
    have : (Nat.fib (n - 4) + 5) % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [this] at hd
