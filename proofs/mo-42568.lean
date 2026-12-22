import OMAStatements.S_mo_42568

open scoped Quaternion
open OMA.S_mo_42568

theorem OMA.solution : type_of% @OMA.S_mo_42568.main := by
  constructor
  · intro R K _ _ S _ ⟨e⟩ a b
    let ι : R →+* OreLocalization S R := OreLocalization.numeratorRingHom
    have h : 0 = ι (a * b - b * a) := by
      apply e.injective
      symm
      simp only [map_zero, map_sub, map_mul, sub_eq_zero]
      exact mul_comm _ _
    have hfrac : OreLocalization.oreDiv (0 : R) (1 : S) =
        OreLocalization.oreDiv (a * b - b * a) (1 : S) := by
      rw [OreLocalization.zero_oreDiv]
      exact h
    obtain ⟨s, _, hs, _⟩ := OreLocalization.oreDiv_eq_iff.mp hfrac
    exact ⟨s, by simpa [Submonoid.smul_def, smul_eq_mul] using hs⟩
  · let j := RingHom.fst ℝ ℍ[ℝ]
    let p : Subring.center (ℝ × ℍ[ℝ]) →+* ℝ := j.comp (Subring.center _).subtype
    have hcenter (x : ℝ) : (x, (0 : ℍ[ℝ])) ∈ Subring.center (ℝ × ℍ[ℝ]) :=
      Subring.mem_center_iff.mpr fun y => Prod.ext (mul_comm _ _) (by simp)
    have hp : Function.Surjective p := fun x => ⟨⟨(x, 0), hcenter x⟩, rfl⟩
    have hj : Function.Surjective j := fun x => ⟨(x, 0), rfl⟩
    refine ⟨RingHom.ker p, j, RingHom.ker_isMaximal_of_surjective p hp, ?_, ?_, ?_⟩
    · constructor
      · rintro r ⟨hc, hr⟩
        exact isUnit_iff_ne_zero.mpr fun hz => hr (RingHom.mem_ker.mpr hz)
      · intro A _ f hf
        -- Inverting the central idempotent (1, 0) kills the kernel of the projection.
        have he : IsUnit (f (1, 0)) := hf (1, 0)
          ⟨hcenter 1, fun h => one_ne_zero (RingHom.mem_ker.mp h)⟩
        have hker : RingHom.ker j ≤ RingHom.ker f := by
          intro r hr
          have hz : r.1 = 0 := RingHom.mem_ker.mp hr
          have hmul : (1, 0) * r = 0 := Prod.ext (by simpa using hz) (zero_mul _)
          apply RingHom.mem_ker.mpr
          apply he.mul_left_cancel
          rw [← map_mul, hmul, map_zero, mul_zero]
        exact ⟨j.liftOfSurjective hj ⟨f, hker⟩, j.liftOfSurjective_comp hj ⟨f, hker⟩,
          fun g hg => j.eq_liftOfSurjective hj f hker g hg⟩
    · intro r
      exact ⟨(r.1⁻¹, r.2⁻¹), Prod.ext (mul_inv_mul_cancel _) (mul_inv_mul_cancel _)⟩
    · let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
      let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
      refine ⟨(0, qi), (0, qj), ?_⟩
      intro h
      have him := congrArg (fun q : ℝ × ℍ[ℝ] => q.2.imK) h
      change (qi * qj).imK = (qj * qi).imK at him
      rw [Quaternion.imK_mul qi qj, Quaternion.imK_mul qj qi] at him
      norm_num [qi, qj] at him
