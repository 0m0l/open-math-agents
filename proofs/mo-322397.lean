import OMAStatements.S_mo_322397
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

open OMA.S_mo_322397

theorem OMA.solution : type_of% @OMA.S_mo_322397.main := by
  classical
  intro E A f hsep
  have nonneg (j k : E) : 0 ≤ sepDist f hsep j k := by
    unfold sepDist
    split
    · exact le_rfl
    · positivity
  have bound (j k : E) (n : ℕ) (hn : f n j ≠ f n k) :
      1 / ((n : ℝ) + 1) ≤ sepDist f hsep j k := by
    have h : j ≠ k := fun e => hn (congrArg (f n) e)
    rw [sepDist, dif_neg h]
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr (Nat.find_min' (hsep j k h) hn)) _
  have flip_le (j k : E) : sepDist f hsep j k ≤ sepDist f hsep k j := by
    rw [sepDist]
    split
    · exact nonneg k j
    · next h => exact bound k j _ (Ne.symm (Nat.find_spec (hsep j k h)))
  refine ⟨nonneg, ?_, fun j k => le_antisymm (flip_le j k) (flip_le k j), ?_⟩
  · intro j k
    unfold sepDist
    split
    · next h => exact iff_of_true rfl h
    · next h => exact iff_of_false (ne_of_gt (by positivity)) h
  · intro j k l
    rw [sepDist]
    split
    · exact (nonneg j k).trans (le_max_left _ _)
    · next h =>
        let n := Nat.find (hsep j l h)
        have hn : f n j ≠ f n l := Nat.find_spec (hsep j l h)
        by_cases e : f n j = f n k
        · exact le_max_of_le_right (bound k l n (fun t => hn (e.trans t)))
        · exact le_max_of_le_left (bound j k n e)
