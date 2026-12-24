import OMAStatements.S_mo_286370
import Mathlib

/-!
Every difference below has the form `(p - 1/2) * c` with `c > 0`, so one lemma `k` covers all five comparisons.
The polynomial identities are those of the earlier proof in this file.
-/

open OMA.S_mo_286370

theorem OMA.solution : type_of% @OMA.S_mo_286370.main := by
  intro p _ _
  let q := p * (1-p)
  have hq : 0 < q := by unfold q; nlinarith
  have h4 : 0 < 1 - 4 * q := by unfold q; nlinarith
  have k {a b : ℝ} (c : ℝ) (hc : 0 < c) (e : a - b = (p - 1 / 2) * c) : b < a := by
    nlinarith
  refine ⟨⟨k (16 * q ^ 4) ?_ ?_,
    k (q ^ 6 * (384 + 192 * q)) ?_ ?_,
    k (q ^ 6 * (324 + 432 * q)) ?_ ?_⟩, ⟨?_, ?_⟩,
    k (60 * q ^ 6 * (1 - 4 * q)) ?_ ?_,
    k (1680 * q ^ 8 * (1 - 4 * q) * (1 + 2 * q)) ?_ ?_⟩ <;>
  first | positivity | (simp only [P, W, q]; ring)
