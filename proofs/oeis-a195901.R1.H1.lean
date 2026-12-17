import OMAReductions.R_oeis_a195901_R1

-- Step oeis-a195901.R1.H1: hypothesis H1 of reduction oeis-a195901.R1
-- Credit: @58trgrgy2s-oss
-- Bool search (decide +kernel) for a coprime k < n with all partial quotients <= 5, for 2 <= n <= 150.

namespace OMA.P_oeis_a195901_R1_H1

open OMA.S_oeis_a195901

/-- `allB g c n` checks `g (n + i)` for all `i < c`. -/
def allB (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => g n && allB g c (n + 1)

theorem allB_spec (g : ℕ → Bool) : ∀ (c n : ℕ), allB g c n = true → ∀ i < c, g (n + i) = true := by
  intro c
  induction c with
  | zero => intro n _ i hi; omega
  | succ c ih =>
    intro n h i hi
    simp only [allB, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (n + 1) h.2 i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

/-- `exB g c d`: some `i < c` has `g (d + i)`. -/
def exB (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | c + 1, d => g d || exB g c (d + 1)

theorem exB_spec (g : ℕ → Bool) : ∀ (c d : ℕ), exB g c d = true → ∃ i, g (d + i) = true := by
  intro c
  induction c with
  | zero => intro d h; simp [exB] at h
  | succ c ih =>
    intro d h
    simp only [exB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨i, hi⟩ := ih (d + 1) h
      exact ⟨i + 1, by rwa [show d + 1 + i = d + (i + 1) by omega] at hi⟩

theorem check : allB (fun n => exB (fun k => decide (1 ≤ k) && decide (k < n) &&
    Nat.gcd k n == 1 && decide ((quots n k).foldr max 0 ≤ 5)) n 0) 149 2 = true := by
  decide +kernel

end OMA.P_oeis_a195901_R1_H1

open OMA.P_oeis_a195901_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a195901_R1.H1 := by
  intro n h1 h2
  have h := allB_spec _ 149 2 check (n - 2) (by omega)
  rw [show 2 + (n - 2) = n by omega] at h
  obtain ⟨k, hk⟩ := exB_spec _ n 0 h
  simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  exact ⟨k, hk.1.1.1, hk.1.1.2, hk.1.2, hk.2⟩
