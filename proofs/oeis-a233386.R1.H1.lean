import OMAReductions.R_oeis_a233386_R1
import Mathlib

/-!
# oeis-a233386.R1.H1

Induction on `k` from `3` with `t = 2`: for `k = 3` an explicit triple for each `9 ≤ n ≤ 18`; the
step prepends an entry `3` or `6` (totient `2`), which raises the sum by `3` or `6` and the
totient product by a factor `2`, and keeps two distinct entries.
-/

namespace A233386F

def Good (k n : ℕ) : Prop :=
  ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ (∃ i j, x i ≠ x j) ∧
    ∏ i, Nat.totient (x i) = 2 ^ k

lemma cons_good (k n c : ℕ) (hc : 0 < c) (hφ : Nat.totient c = 2) (h : Good k n) :
    Good (k + 1) (c + n) := by
  obtain ⟨x, hpos, hsum, ⟨i, j, hij⟩, hprod⟩ := h
  refine ⟨Fin.cons c x, ?_, ?_, ⟨i.succ, j.succ, ?_⟩, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hc
    · simpa using hpos i
  · rw [Fin.sum_cons, hsum]
  · simpa using hij
  · rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hprod, hφ]
    ring

lemma base (n : ℕ) (h1 : 9 ≤ n) (h2 : n ≤ 18) : Good 3 n := by
  unfold Good
  interval_cases n
  · exact ⟨![1, 5, 3], by decide +kernel⟩
  · exact ⟨![2, 5, 3], by decide +kernel⟩
  · exact ⟨![4, 4, 3], by decide +kernel⟩
  · exact ⟨![3, 3, 6], by decide +kernel⟩
  · exact ⟨![3, 4, 6], by decide +kernel⟩
  · exact ⟨![4, 4, 6], by decide +kernel⟩
  · exact ⟨![3, 6, 6], by decide +kernel⟩
  · exact ⟨![4, 6, 6], by decide +kernel⟩
  · exact ⟨![12, 2, 3], by decide +kernel⟩
  · exact ⟨![10, 2, 6], by decide +kernel⟩

lemma all (k : ℕ) (hk : 3 ≤ k) : ∀ n, 3 * k ≤ n → n ≤ 6 * k → Good k n := by
  induction k, hk using Nat.le_induction with
  | base => intro n h1 h2; exact base n (by omega) (by omega)
  | succ k hk ih =>
    intro n h1 h2
    rcases Nat.lt_or_ge n (6 * k + 4) with h | h
    · have := cons_good k (n - 3) 3 (by norm_num) (by decide) (ih (n - 3) (by omega) (by omega))
      rwa [show 3 + (n - 3) = n by omega] at this
    · have := cons_good k (n - 6) 6 (by norm_num) (by decide) (ih (n - 6) (by omega) (by omega))
      rwa [show 6 + (n - 6) = n by omega] at this

end A233386F

theorem OMA.solution : OMA.R_oeis_a233386_R1.H1 := by
  intro k n hk h1 h2
  obtain ⟨x, hpos, hsum, hne, hprod⟩ := A233386F.all k hk n h1 h2
  exact ⟨x, hpos, hsum, hne, 2, hprod⟩
