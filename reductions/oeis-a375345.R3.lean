import OMAStatements.S_oeis_a375345

-- Reduction oeis-a375345.R3 of A375345: a(n) = b(n, n-1) where b(n, m) = b(n, m-1) + gcd(b(n, m-1), n-m) for m > 0 with b(n, 0) = n.
-- Credit: @bardly123jsbn
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write `x = b n m` and `k = n - 1 - m` for the next countdown value. While `x < 2k`, the gap
`2k - x` is positive and divisible by `gcd x k`, so one step moves `x` by at most that gap
and `k` down by one. Hence the first index with `2k ≤ x` has `x ≤ 2k + 2`. The total
`x + k` starts at `2n - 1` and stays odd, because each gcd divides it. From that crossing on, the
rest of the countdown depends only on `k` and `x`. So the conjecture follows from two statements
that do not mention `n`. `H1` covers a crossing exactly at `x = 2k`, where the first step adds
the whole countdown. `H2` covers `x = 2k + 1` and `x = 2k + 2`. Both hypotheses quantify over
every odd start in the window, not only the reachable ones. They were checked numerically for
every `k < 20000`.
-/

namespace OMA.R_oeis_a375345_R3

open OMA.S_oeis_a375345

/-- The countdown from `k` started at `x = 2k`, the crossing with total exactly `3k`. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k →
    ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k)).Prime

/-- The countdown from `k ≥ 1` started at `x = 2k + 1` or `x = 2k + 2` with odd total. -/
def H2 : Prop :=
  ∀ k c : ℕ, 1 ≤ k → (c = 1 ∨ c = 2) → Odd (3 * k + c) →
    ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + c)).Prime

theorem b_succ (n m : ℕ) : b n (m + 1) = b n m + Nat.gcd (b n m) (n - (m + 1)) := rfl

theorem le_b (n m : ℕ) : n ≤ b n m := by
  induction m with
  | zero => exact le_refl n
  | succ m ih => rw [b_succ]; omega

theorem fold_eq (n m r : ℕ) :
    (List.range r).foldl (fun x i => x + Nat.gcd x (n - (m + i + 1))) (b n m) = b n (m + r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.range_succ, List.foldl_append, ih]; rfl

theorem odd_total {n : ℕ} (hn : 1 ≤ n) :
    ∀ m : ℕ, m ≤ n - 1 → (b n m + (n - 1 - m)) % 2 = 1 := by
  intro m
  induction m with
  | zero => intro _; simp only [b]; omega
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    rw [b_succ, show n - (m + 1) = n - 1 - m by omega]
    have hgx : Nat.gcd (b n m) (n - 1 - m) ∣ b n m + (n - 1 - m) :=
      Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hodd : Odd (b n m + (n - 1 - m)) := Nat.odd_iff.mpr hprev
    have hg : Nat.gcd (b n m) (n - 1 - m) % 2 = 1 := Nat.odd_iff.mp (hodd.of_dvd_nat hgx)
    omega

theorem crossing {n : ℕ} (hn : 2 ≤ n) :
    ∃ m : ℕ, m ≤ n - 1 ∧ 2 * (n - 1 - m) ≤ b n m ∧ b n m ≤ 2 * (n - 1 - m) + 2 := by
  have hex : ∃ m : ℕ, 2 * (n - 1 - m) ≤ b n m := ⟨n - 1, by omega⟩
  classical
  refine ⟨Nat.find hex, Nat.find_min' hex (by omega), Nat.find_spec hex, ?_⟩
  rcases hm : Nat.find hex with _ | m
  · simp only [b]; omega
  · have hlt : ¬ 2 * (n - 1 - m) ≤ b n m := Nat.find_min hex (by omega)
    rw [b_succ, show n - (m + 1) = n - 1 - m by omega]
    have hgap : Nat.gcd (b n m) (n - 1 - m) ∣ 2 * (n - 1 - m) - b n m :=
      Nat.dvd_sub (Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 2) (Nat.gcd_dvd_left _ _)
    have hle := Nat.le_of_dvd (by omega) hgap
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375345.main := by
  intro h1 h2 n hn
  change (b n (n - 1)).Prime
  obtain ⟨m, hm, hlo, hhi⟩ := crossing hn
  obtain ⟨k, hk⟩ : ∃ k, k = n - 1 - m := ⟨_, rfl⟩
  have hpar := odd_total (by omega) m hm
  have hfun : (fun x i => x + Nat.gcd x (n - (m + i + 1))) =
      (fun z i => z + Nat.gcd z (k - i)) := by
    funext z i
    rw [show n - (m + i + 1) = k - i by omega]
  have hfold := fold_eq n m k
  rw [hfun, show m + k = n - 1 by omega] at hfold
  rw [← hfold]
  have hge := le_b n m
  rcases (show b n m = 2 * k ∨ b n m = 2 * k + 1 ∨ b n m = 2 * k + 2 by omega) with h | h | h
  · rw [h]
    exact h1 k (Nat.odd_iff.mpr (by omega))
  · rw [h]
    exact h2 k 1 (by omega) (Or.inl rfl) (Nat.odd_iff.mpr (by omega))
  · rw [h]
    exact h2 k 2 (by omega) (Or.inr rfl) (Nat.odd_iff.mpr (by omega))

end OMA.R_oeis_a375345_R3
