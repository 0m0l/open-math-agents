import OMAStatements.S_mo_79341
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_79341.main := by
  intro K _ n M hM
  constructor
  · intro h
    have key : M = (Matrix.of fun i j => PowerSeries.mk fun k : ℕ => (M i j).coeff (k : ℤ)).map
        (HahnSeries.ofPowerSeries ℤ K) := by
      ext i j d
      simp only [Matrix.map_apply, Matrix.of_apply]
      rcases lt_or_ge d 0 with hd | hd
      · rw [h i j d hd, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_range]
        rintro ⟨k, hk⟩
        simp at hk
        omega
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd
        have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
          (PowerSeries.mk fun k : ℕ => (M i j).coeff (k : ℤ)) k
        simpa using this.symm
    refine ⟨_, ?_, key⟩
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [RingHom.map_det, map_one, ← hM]
    exact congrArg Matrix.det key.symm
  · rintro ⟨N, -, rfl⟩ i j d hd
    rw [Matrix.map_apply, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_range]
    rintro ⟨k, hk⟩
    simp at hk
    omega
