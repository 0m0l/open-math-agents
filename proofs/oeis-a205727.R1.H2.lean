import OMAReductions.R_oeis_a205727_R1

namespace OMA.A205727Aux

def chk (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, d => if n < d * d then true else if n % d = 0 then false else chk n f (d+1)

theorem chk_sound (n : ℕ) : ∀ f d, chk n f d = true → ∀ m, d ≤ m → m ∣ n → m * m ≤ n → False := by
  intro f
  induction f with
  | zero =>
    intro d h
    simp [chk] at h
  | succ f ih =>
    intro d h m hdm hmn hmm
    rw [chk] at h
    by_cases h1 : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h
        exact absurd h (by decide)
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (Nat.mod_eq_zero_of_dvd hmn)
        · exact ih (d+1) h m h3 hmn hmm

def isP (n : ℕ) : Bool := decide (2 ≤ n) && chk n 200 2

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  unfold isP at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hc⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  rw [pow_two] at hsq
  exact chk_sound n 200 2 hc (Nat.minFac n) hmp.two_le (Nat.minFac_dvd n) hsq

def findP (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => (isP p && isP (n - p)) || findP n f (p+1)

theorem findP_sound (n : ℕ) : ∀ f p, findP n f p = true → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = n := by
  intro f
  induction f with
  | zero =>
    intro p h
    simp [findP] at h
  | succ f ih =>
    intro p h
    rw [findP] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · have hb := isP_sound _ h2
      refine ⟨p, n - p, isP_sound _ h1, hb, ?_⟩
      have := hb.two_le
      omega
    · exact ih _ h

def allR (lo : ℕ) : ℕ → Bool
  | 0 => true
  | f+1 => (decide (lo ≤ 2) || lo % 2 == 1 || findP lo 1000 0) && allR (lo+1) f

theorem allR_sound : ∀ f lo, allR lo f = true → ∀ n, lo ≤ n → n < lo + f →
    (n ≤ 2 ∨ n % 2 = 1 ∨ findP n 1000 0 = true) := by
  intro f
  induction f with
  | zero => intro lo _ n h1 h2; omega
  | succ f ih =>
    intro lo h n h1 h2
    rw [allR] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨h3, h4⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with h5 | h5
    · subst h5
      rcases h3 with (h3 | h3) | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h3)
    · exact ih (lo+1) h4 n h5 (by omega)

theorem c0 : ∀ j < 10, allR (1000*0 + 100*j) 100 = true := by decide +kernel
theorem c1 : ∀ j < 10, allR (1000*1 + 100*j) 100 = true := by decide +kernel
theorem c2 : ∀ j < 10, allR (1000*2 + 100*j) 100 = true := by decide +kernel
theorem c3 : ∀ j < 10, allR (1000*3 + 100*j) 100 = true := by decide +kernel
theorem c4 : ∀ j < 10, allR (1000*4 + 100*j) 100 = true := by decide +kernel
theorem c5 : ∀ j < 10, allR (1000*5 + 100*j) 100 = true := by decide +kernel
theorem c6 : ∀ j < 10, allR (1000*6 + 100*j) 100 = true := by decide +kernel
theorem c7 : ∀ j < 10, allR (1000*7 + 100*j) 100 = true := by decide +kernel
theorem c8 : ∀ j < 10, allR (1000*8 + 100*j) 100 = true := by decide +kernel
theorem c9 : ∀ j < 10, allR (1000*9 + 100*j) 100 = true := by decide +kernel

theorem call : ∀ i, i < 10 → ∀ j < 10, allR (1000*i + 100*j) 100 = true
  | 0, _ => c0
  | 1, _ => c1
  | 2, _ => c2
  | 3, _ => c3
  | 4, _ => c4
  | 5, _ => c5
  | 6, _ => c6
  | 7, _ => c7
  | 8, _ => c8
  | 9, _ => c9
  | k+10, h => absurd h (by omega)

end OMA.A205727Aux

theorem OMA.solution : OMA.R_oeis_a205727_R1.H2 := by
  show ∀ n : ℕ, 2 < n → n < 10 ^ 4 → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n
  intro n h2 hlt he
  have hlt' : n < 10000 := by norm_num at hlt; exact hlt
  rcases OMA.A205727Aux.allR_sound 100 (1000 * (n / 1000) + 100 * ((n % 1000) / 100))
      (OMA.A205727Aux.call _ (by omega) _ (by omega)) n (by omega) (by omega) with h | h | h
  · omega
  · exfalso
    rcases he with ⟨r, hr⟩
    omega
  · exact OMA.A205727Aux.findP_sound n 1000 0 h
