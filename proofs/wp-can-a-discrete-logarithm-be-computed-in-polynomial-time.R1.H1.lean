import OMAReductions.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1

-- Step wp-can-a-discrete-logarithm-be-computed-in-polynomial-time.R1.H1: hypothesis H1 of reduction wp-can-a-discrete-logarithm-be-computed-in-polynomial-time.R1
-- Credit: @ryanchard

open OMA.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time

theorem OMA.solution : OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1.H1 := by
  rintro ⟨f, hpoly, hf⟩
  refine ⟨f, hpoly, ?_⟩
  intro p g h hp hg hh hord hh0
  haveI := Fact.mk hp
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have h1 : h = 1 := by
      interval_cases h
      · simp at hh0
      · rfl
    subst h1
    have hg1 : (g : ZMod 2) = 1 := orderOf_eq_one_iff.mp hord
    rw [hg1]
    simp
  · have hp3 : 3 ≤ p := by
      rcases hodd with ⟨k, hk⟩
      have := hp.two_le
      omega
    have hg2 : 2 ≤ g := by
      by_contra hlt
      interval_cases g
      · have h1 := pow_orderOf_eq_one ((0 : ℕ) : ZMod p)
        rw [hord] at h1
        rw [Nat.cast_zero, zero_pow (by omega)] at h1
        exact zero_ne_one h1
      · rw [Nat.cast_one, orderOf_one] at hord
        omega
    have hh1 : 1 ≤ h := by
      by_contra hlt
      interval_cases h
      simp at hh0
    have key := hf p g h hp hodd hg2 hg hh1 hh (by
      intro q hq hqd hmod
      have e : ((g ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      push_cast at e
      have hdvd := orderOf_dvd_of_pow_eq_one e
      rw [hord] at hdvd
      have hpos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hq.pos
      have hle := Nat.le_of_dvd hpos hdvd
      have hlt : (p - 1) / q < p - 1 := Nat.div_lt_self (by omega) hq.one_lt
      omega)
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr key
    push_cast at e
    exact e
