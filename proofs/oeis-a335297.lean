import OMAStatements.S_oeis_a335297
import Mathlib

/-!
Since `m < a (n + 1)`, the set defining `a (n + 1)` as an infimum is nonempty, so `a (n + 1)`
is a record: `r (a (n + 1) + 1) < r (a (n + 1)) ≤ r m`. The ratio `r` is always nonnegative,
hence `0 < r m`. If `m` had no Goldbach pair, the infimum defining `d m` would be over the
empty set, giving `r m = 0`. So the (finite) set of pairs is nonempty and `1 ≤ gs m`.
-/

open OMA.S_oeis_a335297 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335297.main := by
  intro n m _ hm2 hr
  have hk : a (n + 1) = sInf {k : ℕ | a n < k ∧ IsRecord k} := rfl
  have hne : {k : ℕ | a n < k ∧ IsRecord k}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [hk, h, Nat.sInf_empty] at hm2
    exact Nat.not_lt_zero _ hm2
  have hrec : IsRecord (a (n + 1)) := by
    rw [hk]
    exact (Nat.sInf_mem hne).2
  have hnonneg : ∀ j : ℕ, 0 ≤ r j := by
    intro j
    unfold r d
    refine div_nonneg ?_ (Nat.cast_nonneg j)
    apply Real.sInf_nonneg
    rintro x ⟨pq, hpq, rfl⟩
    have h1 : (pq.1 : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast hpq.2.2.2.2.1
    show 0 ≤ ((pq.2 : ℝ) - (pq.1 : ℝ)) / 2
    linarith
  have h1 := hrec (a (n + 1) + 1) (Nat.lt_succ_self _)
  have hpos : 0 < r m := lt_of_le_of_lt (hnonneg _) (lt_of_lt_of_le h1 hr)
  have hne2 : (goldbachPairs m).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : r m = 0 := by
      simp [r, d, h]
    linarith
  have hfin : (goldbachPairs m).Finite := by
    apply Set.Finite.subset ((Set.finite_Iic (2 * m)).prod (Set.finite_Iic (2 * m)))
    intro pq hpq
    have h2 : 2 * m = pq.1 + pq.2 := hpq.2.2.2.2.2
    exact ⟨Set.mem_Iic.mpr (by omega), Set.mem_Iic.mpr (by omega)⟩
  exact (Set.ncard_pos hfin).mpr hne2
