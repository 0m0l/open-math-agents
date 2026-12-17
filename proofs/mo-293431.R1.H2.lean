import OMAReductions.R_mo_293431_R1
import Mathlib

open MvPowerSeries OMA.S_mo_293431

-- Count only coefficient variables. At the least weight occurring in a
-- nonzero quotient, multiplication by the quadratic acts as multiplication by T².
theorem OMA.solution : OMA.R_mo_293431_R1.H2 := by
  classical
  intro V _ a b ha hb j T
  let w : Option V → ℕ := fun s => if s = none then 0 else 1
  have off (u : PS V) (d : Option V →₀ ℕ) (hd : d none ≠ 0) : coeff d (j u) = 0 := by
    apply coeff_rename_eq_zero
    rintro ⟨e, rfl⟩
    exact hd (Finsupp.mapDomain_of_notMem_range e none (by simp [someEmb]))
  have pos (u : PS V) (hu : constantCoeff u = 0) : 1 ≤ weightedOrder w (j u) := by
    apply nat_le_weightedOrder (n := 1) w
    intro d hd
    by_cases h : d none = 0
    · have dz : d = 0 := by
        ext s
        cases s with
        | none => exact h
        | some v =>
          change d (some v) = 0
          by_contra hn
          exact (not_le.mpr hd) (Finsupp.le_weight_of_ne_zero' w hn)
      rw [dz, coeff_zero_eq_constantCoeff_apply]
      simpa [j] using hu
    · exact off u d h
  rw [injective_iff_map_eq_zero]
  intro u hu
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hu
  obtain ⟨q,hq⟩ := hu
  change j u = (T ^ 2 - j a * T - j b) * q at hq
  by_cases hz : q = 0
  · apply rename_injective (someEmb V) (R := ℚ)
    change j u = j 0
    rw [hq, hz, mul_zero, map_zero]
  obtain ⟨d,hd,hw⟩ := exists_coeff_ne_zero_and_weightedOrder w
    ((ne_zero_iff_weightedOrder_finite w).mp hz)
  let e := Finsupp.single (none : Option V) 2 + d
  have vanish (r : PS (Option V)) (hr : 1 ≤ weightedOrder w r) : coeff e (r * q) = 0 := by
    apply coeff_eq_zero_of_lt_weightedOrder w
    apply lt_of_lt_of_le _ (le_weightedOrder_mul w)
    rw [← hw]
    have he : Finsupp.weight w e = Finsupp.weight w d := by
      simp [e, Finsupp.weight_single, w]
    rw [he]
    exact lt_of_lt_of_le (by norm_cast; omega : (Finsupp.weight w d : ℕ∞) <
      1 + (Finsupp.weight w d : ℕ∞)) (add_le_add_left hr _)
  have hA : 1 ≤ weightedOrder w (j a * T) :=
    le_trans (le_add_right (pos a ha)) (le_weightedOrder_mul w)
  have he := off u e (by simp [e])
  rw [hq, sub_mul, sub_mul, map_sub, map_sub, vanish _ hA, vanish _ (pos b hb),
    sub_zero, sub_zero] at he
  unfold T e at he
  rw [X_pow_eq, coeff_add_monomial_mul, one_mul] at he
  exact (hd he).elim
