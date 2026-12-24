import OMAStatements.S_mo_314159

-- Credit: @GusEllerm

/-!
# Proof of Eichler-Zagier Dimension Formulas for Jacobi Forms `J_{k,m}` (`mo-314159`)

Proves all four parts of `OMA.S_mo_314159.main`:
1. Periodicity `dimM (k + 12) = dimM k + 1` and positivity `dimM k ≥ 1` for even `k ≥ 4`.
2. Exact index-1 Jacobi form identity `dimJ k 1 = dimM k + dimM (k + 2) - 1 = dimM (2k - 2)`
   and concrete dimensions at weights 4, 10, 12.
3. Weight-shift law `dimJ (k + 12) m = dimJ k m + (m + 1)`.
4. Charge-conjugation orbit count `m + 1` on `ZMod (2m)` and concrete values for `(4, 4), (8, 2), (6, 3)`.
-/

open OMA.S_mo_314159

theorem OMA.solution : type_of% @OMA.S_mo_314159.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases hk with ⟨t, rfl⟩
    constructor
    · unfold dimM
      split_ifs <;> omega
    · intro h4
      unfold dimM
      split_ifs <;> omega
  · intro k hk h4
    rcases hk with ⟨t, rfl⟩
    have h1 : dimJ (t + t) 1 = (dimM (t + t) : ℤ) + (dimM (t + t + 2) : ℤ) - 1 := by
      simp [dimJ, Finset.sum_range_succ, ceilDiv]
    have h2 : dimJ (t + t) 1 = (dimM (2 * (t + t) - 2) : ℤ) := by
      rw [h1]
      unfold dimM
      split_ifs <;> omega
    refine ⟨h1, h2, by decide, by decide, by decide⟩
  · intro k m hk h4 hm
    have hstep : ∀ r : ℕ, dimM (k + 12 + 2 * r) = dimM (k + 2 * r) + 1 := by
      intro r
      have : k + 12 + 2 * r = (k + 2 * r) + 12 := by omega
      rw [this]
      unfold dimM
      split_ifs <;> omega
    unfold dimJ
    have hsum :
        ∑ r ∈ Finset.range (m + 1),
          ((dimM (k + 12 + 2 * r) : ℤ) - (ceilDiv (r ^ 2) (4 * m) : ℤ)) =
        ∑ r ∈ Finset.range (m + 1),
          (((dimM (k + 2 * r) : ℤ) - (ceilDiv (r ^ 2) (4 * m) : ℤ)) + 1) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hstep r]
      push_cast
      ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
    simp
  · intro m hm
    dsimp only
    have horb :
        ((Finset.range (2 * m)).image fun r ↦ min r ((2 * m - r) % (2 * m))) =
          Finset.range (m + 1) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨r, hr, rfl⟩
        by_cases hr0 : r = 0
        · subst hr0
          simp
        · have hmod : (2 * m - r) % (2 * m) = 2 * m - r := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          omega
      · intro hx
        refine ⟨x, by omega, ?_⟩
        by_cases hx0 : x = 0
        · subst hx0
          simp
        · have hmod : (2 * m - x) % (2 * m) = 2 * m - x := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          omega
    rw [horb, Finset.card_range]
    refine ⟨rfl, by decide, by decide, by decide⟩
