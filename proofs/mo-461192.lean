import OMAStatements.S_mo_461192

open Polynomial AdjoinRoot

-- The square-zero elements 2 and X in (ℤ/4)[X]/(X²) have nonzero product 2X.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461192.main) := by
  intro h
  let f := (X ^ 2 : ℤ[X]).map (Int.castRingHom (ZMod 4))
  let x := root f
  let φ := lift (algebraMap (ZMod 4) (DualNumber (ZMod 4))) DualNumber.eps
    (f := f) (by simp [f, pow_two, DualNumber.eps_mul_eps])
  have hx : φ x = DualNumber.eps := lift_root _
  have distinct : (2 : AdjoinRoot f) ≠ x := by
    intro e
    have := congrArg TrivSqZeroExt.fst (congrArg φ e)
    simp only [map_ofNat, hx] at this
    simp at this
    exact absurd this (by decide)
  have bound := h 4 (X ^ 2) {2, x} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro g (rfl | rfl)
    · simpa only [map_pow, map_ofNat, map_zero] using congrArg (algebraMap (ZMod 4) (AdjoinRoot f))
        (show (2 : ZMod 4) ^ 2 = 0 from rfl)
    · simpa [f, x] using eval₂_root f) (by
    rw [Finset.prod_pair distinct]
    intro e
    have := congrArg TrivSqZeroExt.snd (congrArg φ e)
    simp only [id_eq, map_mul, map_ofNat, hx, map_zero] at this
    simp at this
    exact absurd this (by decide))
  simp [Finset.card_pair distinct] at bound
