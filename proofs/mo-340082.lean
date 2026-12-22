import OMAStatements.S_mo_340082

-- Problem: Dinitz Conjecture extension to rectangles
-- Upstream: formal-conjectures statements/mo-340082.lean:0 (declaration OMA.S_mo_340082.main)
-- Credit: @903155535 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Explicit construction. Row `i` is the cyclic shift of `0, 1, …, p - 1` by `shift p i`:
`fill i j = (j + shift p i) mod p`.

* Rows are injective because `n ≤ p`.
* Columns are injective because `shift p` is injective on `[0, p)`.
* The diagonal needs `k + shift p k` to be distinct modulo `p` for `k < min m n`.
  Since `m ≠ n` and both are at most `p`, we have `min m n ≤ p - 1`.

For odd `p` take `shift p k = k`: `2k` is injective modulo `p`.
For even `p` take `shift p k = k` when `2k < p`, `k + 1` when `p ≤ 2k` and `k ≤ p - 2`,
and `p / 2` when `k = p - 1`. This is a bijection of `[0, p)`, and `k + shift p k` modulo `p`
is the even number `2k` for `2k < p` and the odd number `2k + 1 - p` for `p / 2 ≤ k ≤ p - 2`.

The reduction modulo `p` is written as one conditional subtraction, so every side goal is
linear arithmetic.
-/

namespace Proof_S_mo_340082

open OMA.S_mo_340082

/-- The cyclic shift used for row `k`. -/
private def shift (p k : ℕ) : ℕ :=
  if p % 2 = 1 then k
  else if 2 * k < p then k
  else if k + 1 < p then k + 1
  else p / 2

/-- The entry in row `i`, column `j`: `(j + shift p i) mod p` for `i, j < p`. -/
private def entry (p i j : ℕ) : ℕ :=
  if j + shift p i < p then j + shift p i else j + shift p i - p

private theorem shift_lt {p k : ℕ} (hk : k < p) : shift p k < p := by
  unfold shift
  split_ifs <;> omega

private theorem shift_inj {p k k' : ℕ} (hk : k < p) (hk' : k' < p)
    (h : shift p k = shift p k') : k = k' := by
  unfold shift at h
  split_ifs at h <;> omega

private theorem entry_lt {p i j : ℕ} (hi : i < p) (hj : j < p) : entry p i j < p := by
  have := shift_lt hi
  unfold entry
  split_ifs <;> omega

private theorem entry_row {p i j j' : ℕ} (hi : i < p) (hj : j < p) (hj' : j' < p)
    (h : entry p i j = entry p i j') : j = j' := by
  have := shift_lt hi
  unfold entry at h
  split_ifs at h <;> omega

private theorem entry_col {p i i' j : ℕ} (hi : i < p) (hi' : i' < p) (hj : j < p)
    (h : entry p i j = entry p i' j) : i = i' := by
  have h1 := shift_lt hi
  have h2 := shift_lt hi'
  apply shift_inj hi hi'
  unfold entry at h
  split_ifs at h <;> omega

private theorem entry_diag {p k k' : ℕ} (hk : k + 1 < p) (hk' : k' + 1 < p)
    (h : entry p k k = entry p k' k') : k = k' := by
  unfold entry shift at h
  split_ifs at h <;> omega

end Proof_S_mo_340082

open Proof_S_mo_340082 in
theorem OMA.solution : type_of% @OMA.S_mo_340082.main := by
  intro m n p _ _ hmn hp
  have hmp : m ≤ p := le_trans (le_max_left m n) hp
  have hnp : n ≤ p := le_trans (le_max_right m n) hp
  refine ⟨fun i j => ⟨entry p i j, entry_lt (by omega) (by omega)⟩, ?_, ?_, ?_⟩
  · intro i j j' h
    have h' : entry p i j = entry p i j' := congrArg Fin.val h
    exact Fin.ext (entry_row (by omega) (by omega) (by omega) h')
  · intro j i i' h
    have h' : entry p i j = entry p i' j := congrArg Fin.val h
    exact Fin.ext (entry_col (by omega) (by omega) (by omega) h')
  · intro k k' h
    have h' : entry p k k = entry p k' k' := congrArg Fin.val h
    have hk := k.isLt
    have hk' := k'.isLt
    exact Fin.ext (entry_diag (by omega) (by omega) h')
