import OMAReductions.R_oeis_a356026_R1
import Mathlib

/-!
For row `r` and column `i`, write `d = 2 * r + 4 - i`. When `d` is a power of
two at least eight, tracing the right-first entry back one row halves `d`.
In the left-first array, any column at or below `i` comes from a strictly
smaller column than the right-first predecessor. At `d = 4`, the right-first
entry lies in the tail and exceeds every left-first entry in a smaller column.
-/

namespace OMA.OeisA356026H3

open OMA.S_oeis_a356026

private lemma row_tail (s : Bool) (r i : ℕ) (hi : 2 * r ≤ i + 2) :
    row s r i = i + r + 1 := by
  induction r generalizing i with
  | zero => simp [row]
  | succ r ih =>
    rw [row.eq_2, if_neg (by omega : ¬ i < 2 * r), ih (i + 1) (by omega)]
    omega

private lemma row_le (s : Bool) (r i : ℕ) :
    row s r i ≤ max (3 * r) (i + r + 1) := by
  induction r generalizing i with
  | zero => simp [row]
  | succ r ih =>
    by_cases hi : i < 2 * r
    · rw [row.eq_2, if_pos hi, ← apply_ite]
      let p := if (i % 2 = 0 ↔ s = true) then r - 1 - i / 2 else r + 1 + i / 2
      change row s r p ≤ _
      have hp : p ≤ 2 * r := by
        dsimp [p]
        split <;> omega
      have hmax : max (3 * r) (p + r + 1) ≤ 3 * (r + 1) :=
        max_le (by omega) (by omega)
      exact (ih p).trans (hmax.trans (le_max_left _ _))
    · rw [row.eq_2, if_neg hi]
      exact (ih _).trans (max_le_max (by omega) (by omega))

private lemma row_compare {k r i j : ℕ} (hi : i + 2 ^ (k + 2) = 2 * r + 4)
    (hj : j ≤ i) (hsep : j < i ∨ 0 < k) : row true r j < row false r i := by
  induction k generalizing r i j with
  | zero =>
    have hcol : i = 2 * r := by
      norm_num at hi
      omega
    have hj' : j < 2 * r := by
      rcases hsep with h | h <;> omega
    rw [hcol, row_tail false r (2 * r) (by omega)]
    have hmax : max (3 * r) (j + r + 1) ≤ 3 * r := max_le le_rfl (by omega)
    exact lt_of_le_of_lt ((row_le true r j).trans hmax) (by omega)
  | succ k ih =>
    have hp : 4 ≤ 2 ^ (k + 2) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 2 ≤ k + 2)
    rw [show 2 ^ (k.succ + 2) = 2 ^ (k + 2) * 2 from pow_succ _ _] at hi
    cases r with
    | zero => omega
    | succ r =>
      have hi' : i < 2 * r := by omega
      have hj' : j < 2 * r := by omega
      have he : i % 2 = 0 := by omega
      let p := if j % 2 = 0 then r - 1 - j / 2 else r + 1 + j / 2
      have hb : row true (r + 1) j = row true r p := by
        by_cases hjEven : j % 2 = 0 <;> simp [row, hj', p, hjEven]
      have ha : row false (r + 1) i = row false r (r + 1 + i / 2) := by
        simp [row, hi', he]
      have hlt : p < r + 1 + i / 2 := by
        dsimp [p]
        split <;> omega
      have hnext : (r + 1 + i / 2) + 2 ^ (k + 2) = 2 * r + 4 := by omega
      rw [hb, ha]
      exact ih hnext hlt.le (Or.inl hlt)

end OMA.OeisA356026H3

theorem OMA.solution : OMA.R_oeis_a356026_R1.H3 := by
  unfold OMA.R_oeis_a356026_R1.H3
  apply Set.infinite_of_forall_exists_gt
  intro N
  let n := 2 ^ (N + 4) - 4
  have hpow : N + 4 < 2 ^ (N + 4) := Nat.lt_two_pow_self
  refine ⟨n, ?_, by dsimp [n]; omega⟩
  change OMA.S_oeis_a356026.row true n n < OMA.S_oeis_a356026.row false n n
  apply OMA.OeisA356026H3.row_compare (k := N + 2)
  · change n + 2 ^ (N + 4) = 2 * n + 4
    dsimp [n]
    omega
  · exact le_rfl
  · exact Or.inr (by omega)
