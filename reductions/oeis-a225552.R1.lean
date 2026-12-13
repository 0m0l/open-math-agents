import OMAStatements.S_oeis_a225552
import Mathlib

/-!
Reduction of OEIS A225552. The length is the supremum of the least mate lengths of legal
starts. Two facts determine it for every `n > 24`:

* `H1`, a witness start whose least mate length is exactly
  `2n - 3 + ⌊(n+1)/2⌋ - ⌊n/6⌋`;
* `H2`, every start that is a forced win at all is a forced win within that many moves.

Draws (a rook that cannot be saved, or stalemate) contribute nothing to the supremum.
This file proves the monotonicity of `Win` and the `sSup` comparison. The two bounds are
the remaining chess arguments.
-/

namespace OMA.R_oeis_a225552_R1

open OMA.S_oeis_a225552

/-- Some legal start has least mate length exactly `2n - 3 + ⌊(n+1)/2⌋ - ⌊n/6⌋`. -/
def H1 : Prop := ∀ n : ℕ, 24 < n → ∃ wk q bk,
  Start n wk q bk ∧
  Win n (2 * n - 3 + (n + 1) / 2 - n / 6) wk q bk ∧
  ¬ Win n (2 * n - 3 + (n + 1) / 2 - n / 6 - 1) wk q bk

/-- A forced win from a legal start is always available within that same bound. -/
def H2 : Prop := ∀ n : ℕ, 24 < n → ∀ wk q bk, Start n wk q bk →
  ∀ k, Win n k wk q bk → Win n (2 * n - 3 + (n + 1) / 2 - n / 6) wk q bk

lemma win_mono {n k1 k2 : ℕ} {wk q bk : ℤ × ℤ} (h : k1 ≤ k2) :
    Win n k1 wk q bk → Win n k2 wk q bk := by
  induction k1 generalizing k2 wk q bk with
  | zero => intro hw; exact False.elim hw
  | succ k ih =>
    cases k2 with
    | zero => omega
    | succ k2' =>
      intro ⟨wk', q', hm, hns, hrep⟩
      refine ⟨wk', q', hm, hns, fun b hb => ?_⟩
      obtain ⟨hne, hw⟩ := hrep b hb
      exact ⟨hne, ih (by omega) hw⟩

lemma bound_cast (n : ℕ) (hn : 24 < n) :
    ((2 * n - 3 + (n + 1) / 2 - n / 6 : ℕ) : ℤ) =
      2 * (n : ℤ) - 3 + (((n + 1) / 2 : ℕ) : ℤ) - ((n / 6 : ℕ) : ℤ) := by
  have h3 : 3 ≤ 2 * n := by omega
  have hdiv : n / 6 ≤ 2 * n - 3 + (n + 1) / 2 := by omega
  rw [Nat.cast_sub hdiv, Nat.cast_add, Nat.cast_sub h3]
  push_cast
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225552.main := by
  intro h1 h2 n hn
  let L : ℕ := 2 * n - 3 + (n + 1) / 2 - n / 6
  have hL : (L : ℤ) = 2 * (n : ℤ) - 3 + (((n + 1) / 2 : ℕ) : ℤ) - ((n / 6 : ℕ) : ℤ) :=
    bound_cast n hn
  obtain ⟨wk0, q0, bk0, hs0, hw0, hnw0⟩ := h1 n hn
  let S : Set ℕ := {k | ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} k}
  have hmem : L ∈ S := by
    refine ⟨wk0, q0, bk0, hs0, hw0, ?_⟩
    intro j hj
    by_contra hlt
    have hjLe : j ≤ L - 1 := by omega
    exact hnw0 (win_mono hjLe hj)
  have hbdd : ∀ k ∈ S, k ≤ L := by
    rintro k ⟨wk, q, bk, hs, hwk, hmin⟩
    exact hmin (h2 n hn wk q bk hs k hwk)
  have hsup : sSup S = L :=
    le_antisymm (csSup_le ⟨L, hmem⟩ hbdd) (le_csSup ⟨L, hbdd⟩ hmem)
  have ha : a n = L := by
    unfold a
    exact hsup
  rw [ha]
  exact hL

end OMA.R_oeis_a225552_R1
