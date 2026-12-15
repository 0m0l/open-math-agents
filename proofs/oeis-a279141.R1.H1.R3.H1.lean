import OMAReductions.R_oeis_a279141_R1_H1_R3

-- Step oeis-a279141.R1.H1.R3.H1: hypothesis H1 of reduction oeis-a279141.R1.H1.R3
-- Credit: @vavo

open OMA.S_oeis_a279141 OMA.R_oeis_a279141_R1

-- Two equal states at the same phase stay equal. Among three consecutive
-- period boundaries there is a repeated state, giving a cycle of length 1 or 2.
private lemma doublePeriod (a : ℕ → Bool) (f : ℕ → Bool → Bool) (P t : ℕ)
    (hp : 2 ≤ P) (ht : P + P ≤ t + 2)
    (step : ∀ n, a (n+1) = f n (a n))
    (per : ∀ n, P ≤ n + 2 → f (n+P) = f n) :
    a (t+(P+P)) = a t := by
  have run (s k : ℕ) (hs : P ≤ s+2) (hk : k = P ∨ k = P+P)
      (h : a (s+k) = a s) (i : ℕ) : a (s+i+k) = a (s+i) := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      have he : f (s+i+k) = f (s+i) := by
        rcases hk with rfl | rfl
        · exact per _ (by omega)
        · rw [← Nat.add_assoc, per (s+i+P) (by omega), per (s+i) (by omega)]
      rw [show s+i.succ+k = (s+i+k)+1 by omega, Nat.add_succ s i, step, step, he, ih]
  by_cases h : a (t+P) = a t
  · rw [← Nat.add_assoc, run t P (by omega) (.inl rfl) h P, h]
  have he : a t = a (t-P) ∨ a (t+P) = a (t-P) := by
    cases e : a t <;> cases e' : a (t+P) <;> cases a (t-P) <;> simp_all only [Bool.false_eq_true,
      Bool.true_eq_false, not_true_eq_false, or_true, true_or]
  rcases he with h1 | h2
  · have h3 := run (t-P) P (by omega) (.inl rfl) (by rwa [Nat.sub_add_cancel (by omega : P ≤ t)]) P
    rw [Nat.sub_add_cancel (by omega : P ≤ t)] at h3
    contradiction
  · have h3 := run (t-P) (P+P) (by omega) (.inr rfl)
      (by rw [← Nat.add_assoc, Nat.sub_add_cancel (by omega : P ≤ t)]; exact h2) P
    rwa [Nat.sub_add_cancel (by omega : P ≤ t)] at h3

private def moving (t : ℕ) (x y : ℤ) := cell 137 t (t+x) y

private def update (x y : ℤ) (t : ℕ) (b : Bool) :=
  (137 : ℕ).testBit ((moving t (x+1) y).toNat + 2 *
    ((moving t (x+2) y).toNat + b.toNat + (moving t (x+1) (y+1)).toNat +
      (moving t (x+1) (y-1)).toNat))

private lemma columns (d t : ℕ) (x y : ℤ) (hx : 1 ≤ x+d)
    (ht : 2^(d+1) ≤ t+2) :
    moving (t+2^(d+1)) x y = moving t x y := by
  induction d generalizing t x y with
  | zero =>
    simp only [moving, zero_add, pow_one]
    have ha := le_abs_self ((t:ℤ)+x)
    have hb := le_abs_self (((t+2:ℕ):ℤ)+x)
    have hc := abs_nonneg y
    rw [outside (t+2) _ _ (by omega), outside t _ _ (by omega)]
    rw [Nat.add_mod_right]
  | succ d ih =>
    rw [pow_succ, Nat.mul_two] at ht ⊢
    apply doublePeriod (fun n => moving n x y) (update x y) _ t _ ht
    · intro n
      simp only [moving, update, cell, Nat.cast_add, Nat.cast_one,
        show (n:ℤ)+1+x = n+(x+1) by omega,
        show (n:ℤ)+(x+1)+1 = n+(x+2) by omega,
        show (n:ℤ)+(x+1)-1 = n+x by omega]
    · intro n hn
      funext b
      unfold update
      rw [ih n (x+1) y (by omega) hn, ih n (x+2) y (by omega) hn,
        ih n (x+1) (y+1) (by omega) hn, ih n (x+1) (y-1) (by omega) hn]
    · rw [pow_succ]
      have : 0 < 2^d := by positivity
      omega

theorem OMA.solution : OMA.R_oeis_a279141_R1_H1_R3.H1 := by
  intro u t y ht
  simpa only [moving, sub_eq_add_neg] using columns (u+1) t (-(u:ℤ)) y (by omega) ht

