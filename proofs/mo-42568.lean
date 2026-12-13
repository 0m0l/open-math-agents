import OMAStatements.S_mo_42568
import Mathlib

/-!
Part 1: the images of a and b in the field K commute, so the commutator maps to 0 in the
Ore localization; unfolding the equality of fractions gives s in S killing it.
Part 2: j is the first projection, m the kernel of its restriction to the center. Central
elements outside m have nonzero first component; (1, 0) is such an idempotent, so any f
inverting them sends (1, 0) to 1 and factors through the first coordinate. Componentwise
inverses give von Neumann regularity, and i, j in the quaternion factor do not commute.
-/

open scoped Quaternion in
theorem OMA.solution : type_of% @OMA.S_mo_42568.main := by
  refine ⟨?_, ?_⟩
  · intro R K _ _ S _ ⟨φ⟩ a b
    have h1 : (OreLocalization.numeratorRingHom (R := R) (S := S)) (a * b - b * a) = 0 := by
      apply φ.injective
      simp only [map_sub, map_mul, map_zero]
      rw [mul_comm, sub_self]
    have h2 : (a * b - b * a) /ₒ (1 : S) = (0 : R) /ₒ (1 : S) := by
      rw [← OreLocalization.zero_def]
      exact h1
    obtain ⟨u, v, h3, h4⟩ := OreLocalization.oreDiv_eq_iff.mp h2
    simp at h3 h4
    refine ⟨u, ?_⟩
    rw [h4]
    exact h3.symm
  · have hc : ∀ x : ℝ, ((x, 0) : ℝ × ℍ[ℝ]) ∈ Subring.center (ℝ × ℍ[ℝ]) := by
      intro x
      rw [Subring.mem_center_iff]
      intro g
      refine Prod.ext ?_ ?_ <;> simp [mul_comm]
    let j := RingHom.fst ℝ ℍ[ℝ]
    let m := RingHom.ker (j.comp (Subring.center (ℝ × ℍ[ℝ])).subtype)
    have hout : ∀ r, OMA.S_mo_42568.OutsideCenterIdeal m r → r.1 ≠ 0 := by
      rintro r ⟨hr, hm⟩ h0
      exact hm (by rw [RingHom.mem_ker]; exact h0)
    have he : OMA.S_mo_42568.OutsideCenterIdeal m ((1, 0) : ℝ × ℍ[ℝ]) := by
      refine ⟨hc 1, ?_⟩
      rw [RingHom.mem_ker]
      exact one_ne_zero
    have key : ∀ {D : Type} [DivisionRing D] (x : D), x * x⁻¹ * x = x := by
      intro D _ x
      rcases eq_or_ne x 0 with h | h
      · simp [h]
      · rw [mul_inv_cancel₀ h, one_mul]
    refine ⟨m, j, RingHom.ker_isMaximal_of_surjective _ ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x
      exact ⟨⟨(x, 0), hc x⟩, rfl⟩
    · intro r hr
      exact isUnit_iff_ne_zero.mpr (hout r hr)
    · intro A _ f hf
      have hfe : f (1, 0) = 1 := by
        have hu := hf _ he
        have h5 : f (1, 0) * f (1, 0) = f (1, 0) * 1 := by
          rw [← map_mul]
          simp
        exact hu.mul_left_cancel h5
      have hfr : ∀ r : ℝ × ℍ[ℝ], f r = f (r.1, 0) := by
        intro r
        calc f r = f r * f (1, 0) := by rw [hfe, mul_one]
          _ = f (r.1, 0) := by
            rw [← map_mul]
            congr 1
            refine Prod.ext ?_ ?_ <;> simp
      let g : ℝ →+* A :=
        { toFun := fun x => f (x, 0)
          map_one' := hfe
          map_mul' := fun x y => by
            show f (x * y, 0) = f (x, 0) * f (y, 0)
            rw [← map_mul]
            simp
          map_zero' := map_zero f
          map_add' := fun x y => by
            show f (x + y, 0) = f (x, 0) + f (y, 0)
            rw [← map_add]
            simp }
      refine ⟨g, ?_, ?_⟩
      · exact RingHom.ext fun r => by rw [hfr r]; rfl
      · intro g' hg'
        exact RingHom.ext fun x => RingHom.congr_fun hg' (x, 0)
    · intro r
      exact ⟨(r.1⁻¹, r.2⁻¹), Prod.ext (key r.1) (key r.2)⟩
    · refine ⟨(0, ⟨0, 1, 0, 0⟩), (0, ⟨0, 0, 1, 0⟩), fun h => ?_⟩
      have h6 := congrArg (fun p : ℝ × ℍ[ℝ] => p.2.imK) h
      rw [Prod.snd_mul, Prod.snd_mul, Quaternion.imK_mul, Quaternion.imK_mul] at h6
      norm_num at h6
