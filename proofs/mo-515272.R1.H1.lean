import OMAReductions.R_mo_515272_R1

-- Credit: @bigdegenenergy for the positive-coefficient stabilization reduction.

open scoped BigOperators

theorem OMA.solution : OMA.R_mo_515272_R1.H1 := by
  intro K m hm P a hrec ha hinit n x
  let E := Polynomial.eval₂RingHom K.subtype x
  change E (P (n + m)) = 0 ↔ ∀ i : Fin m, E (P i.val) = 0
  have hpos (i : Fin m) : 0 < E (a i) := ha i x
  have hrecE (k : ℕ) :
      E (P (k + m)) = ∑ i : Fin m, E (a i) * E (P (k + (m - (i.val + 1)))) := by
    rw [hrec k, map_sum]
    simp only [map_mul]
  have hlag (k : ℕ) (i : Fin m) : k + (m - (i.val + 1)) < k + m := by
    have hi := i.isLt
    omega
  -- All entries are nonnegative by induction on their index.
  have hnon (t : ℕ) : 0 ≤ E (P t) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < m
      · exact hinit ⟨t, ht⟩ x
      · have he : t - m + m = t := Nat.sub_add_cancel (le_of_not_gt ht)
        rw [← he, hrecE]
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (hpos i).le
          (ih _ ((hlag (t - m) i).trans_le he.le)))
  -- A zero entry beyond the initial terms forces every preceding lag to vanish.
  have hlagzero (k : ℕ) (hz : E (P (k + m)) = 0) (j : ℕ) (hj : j < m) :
      E (P (k + j)) = 0 := by
    rw [hrecE] at hz
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hpos i).le (hnon (k + (m - (i.val + 1)))))).mp hz
    let i : Fin m := ⟨m - (j + 1), by omega⟩
    have hi : m - (i.val + 1) = j := by
      dsimp [i]
      omega
    have hv := (mul_eq_zero.mp (hterm i (Finset.mem_univ i))).resolve_left (hpos i).ne'
    simpa only [hi] using hv
  constructor
  · intro hz
    induction n with
    | zero =>
      intro i
      simpa only [Nat.zero_add] using hlagzero 0 hz i.val i.isLt
    | succ k ih =>
      apply ih
      have hp := hlagzero k.succ hz (m - 1) (by omega)
      rwa [show k.succ + (m - 1) = k + m by omega] at hp
  · intro hz
    have hall (t : ℕ) : E (P t) = 0 := by
      induction t using Nat.strong_induction_on with
      | h t ih =>
        by_cases ht : t < m
        · exact hz ⟨t, ht⟩
        · have he : t - m + m = t := Nat.sub_add_cancel (le_of_not_gt ht)
          rw [← he, hrecE]
          apply Finset.sum_eq_zero
          intro i _
          rw [ih _ ((hlag (t - m) i).trans_le he.le), mul_zero]
    exact hall (n + m)
