import OMAReductions.R_oeis_a167495_R1

-- Step oeis-a167495.R1.H1: hypothesis H1 of reduction oeis-a167495.R1
-- Credit: @58trgrgy2s-oss
-- Kernel walk over n <= 3000 tracking record values of d; each record d > 3 has d and d-2 certified prime by trial division.


namespace OMA.P_oeis_a167495_R1_H1

open OMA.S_oeis_a167495

/-- Trial division: `pl n f d` checks no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
def pl (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => decide (n < d * d) || (n % d != 0 && pl n f (d + 1))

theorem pl_sound (n : ℕ) : ∀ (f d : ℕ), pl n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [pl] at h
  | succ f ih =>
    intro d h e hde hen
    simp only [pl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 e hlt hen

def ptest (n : ℕ) : Bool := decide (2 ≤ n) && pl n n 2

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact pl_sound n n 2 h n.minFac hm2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- Evaluates `x` to a numeral before passing it on (keeps kernel terms shallow). -/
def force (x : ℕ) (g : ℕ → Bool) : Bool :=
  match x with
  | 0 => g 0
  | n + 1 => g (n + 1)

theorem force_eq (x : ℕ) (g : ℕ → Bool) : force x g = g x := by
  cases x <;> rfl

/-- `a (k + 1)` from `v = a k`, for `k ≥ 1`. -/
def g (k v : ℕ) : ℕ :=
  if (k + 1) % 2 = 1 then v + Nat.gcd (k + 1) v else v + Nat.gcd (k - 1) v

theorem a_succ (k : ℕ) (hk : 1 ≤ k) : a (k + 1) = g k (a k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  show a (j + 2) = _
  rw [a]
  simp only [g, Nat.add_sub_cancel]

/-- Walk `c` steps from index `n`, carrying `x = a n`, `y = a (n+1)` and the running maximum `M`
of `d m` over `1 ≤ m < n`; at each new record above 3 check that `d n` and `d n - 2` are prime. -/
def walk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | c + 1, n, x, y, M =>
      (decide (y - x ≤ M) || decide (y - x ≤ 3) || (ptest (y - x) && ptest (y - x - 2))) &&
      force (g (n + 1) y) (fun z => force (n + 1) (fun n' => force (max M (y - x))
        (fun M' => walk c n' y z M')))

theorem walk_sound : ∀ c n x y M, walk c n x y M = true → 1 ≤ n → x = a n → y = a (n + 1) →
    (M = 0 ∨ ∃ m, 1 ≤ m ∧ m < n ∧ d m = M) →
    ∀ j, n ≤ j → j < n + c → (∀ m : ℕ, 1 ≤ m → m < j → d m < d j) → 3 < d j →
      (d j).Prime ∧ (d j - 2).Prime := by
  intro c
  induction c with
  | zero => intro n x y M _ _ _ _ _ j h1 h2; omega
  | succ c ih =>
    intro n x y M h hn hx hy hM j h1 h2 hrec h3
    simp only [walk, force_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have hd : d n = y - x := by rw [d, hx, hy]
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rcases h.1 with (hle | hle) | ⟨hp1, hp2⟩
      · exfalso
        rcases hM with hM0 | ⟨m, hm1, hm2, hmd⟩
        · omega
        · have := hrec m hm1 hm2
          omega
      · omega
      · rw [hd]; exact ⟨ptest_sound _ hp1, ptest_sound _ hp2⟩
    · refine ih (n + 1) y _ _ h.2 (by omega) hy (by rw [a_succ (n + 1) (by omega), hy]) ?_ j hlt
        (by omega) hrec h3
      by_cases hle : y - x ≤ M
      · rw [max_eq_left hle]
        rcases hM with hM0 | ⟨m, hm1, hm2, hmd⟩
        · exact Or.inl hM0
        · exact Or.inr ⟨m, hm1, by omega, hmd⟩
      · rw [max_eq_right (by omega)]
        exact Or.inr ⟨n, hn, by omega, hd⟩

theorem walk_ok : walk 3000 1 2 4 0 = true := by decide +kernel

end OMA.P_oeis_a167495_R1_H1

theorem OMA.solution : OMA.R_oeis_a167495_R1.H1 := by
  intro n h1 h2 hrec h3
  exact OMA.P_oeis_a167495_R1_H1.walk_sound 3000 1 2 4 0 OMA.P_oeis_a167495_R1_H1.walk_ok le_rfl
    rfl (by decide) (Or.inl rfl) n h1 (by omega) hrec h3
