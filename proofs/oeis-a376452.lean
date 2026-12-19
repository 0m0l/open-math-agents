import OMAStatements.S_oeis_a376452

/-!
# Disproof of OEIS A376452

Counterexample (from the merged proof): the consecutive terms of `b` (A376453) at `104080799` and
`104080805` have difference `6 ∉ {2, 3, 4, 5}`. Leading place values above `r` only add leading
zeros (`step`), so each `lastDigit` reduces to a 200-place computation checked by `decide +kernel`.
-/

namespace A376452Disproof

open OMA.S_oeis_a376452

private lemma step {k b r : ℕ} (hb : k + 2 ≤ b) (hr : r < q (k + 2)) :
    (digits b r).getLastD 0 = (digits (k + 1) (r % q (k + 1))).getLastD 0 := by
  induction b, hb using Nat.le_induction with
  | base => simp [digits]
  | succ b hb ih =>
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [← ih, digits, Nat.mod_eq_of_lt (hr.trans_le (by unfold q; gcongr))]
    simp [digits]

private lemma ld {n : ℕ} (K : ℕ) (h1 : n < q (K + 2)) (h2 : n % q (K + 1) < q 201)
    (hK : 200 ≤ K ∧ K + 1 ≤ n) : lastDigit n = (digits 200 (n % q (K + 1) % q 200)).getLastD 0 := by
  rw [lastDigit, step (by omega) h1, step (by omega) h2]

private lemma gap (p : ℕ → Prop) [DecidablePred p] {a : ℕ} (h : ∀ j < 7, p (a + j) ↔ j % 6 = 0) :
    ∃ n, 1 ≤ n ∧ (6 : ℤ) = Nat.nth p (n + 1 - 1) - Nat.nth p (n - 1) := by
  have h0 : p a := by simpa using h 0
  have hc : Nat.count p (a + 6) = Nat.count p a + 1 := by simp [Nat.count_succ, h, h0]
  refine ⟨Nat.count p a + 1, le_add_self, ?_⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← hc, Nat.nth_count ((h 6 (by omega)).2 rfl),
    Nat.nth_count h0]
  simp

end A376452Disproof

open OMA.S_oeis_a376452 A376452Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376452.main) := by
  intro h
  have hd : ∀ j < 7, lastDigit (104080799 + j) ≠ 0 ↔ j % 6 = 0 := by
    intro j hj
    interval_cases j <;>
      first | (rw [ld 20400] <;> decide +kernel) | (rw [ld 20401] <;> decide +kernel)
  have h6 : (6 : ℤ) ∈ ({2, 3, 4, 5} : Set ℤ) :=
    h ▸ gap _ hd
  simp at h6
