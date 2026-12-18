import OMAReductions.R_mo_291754_R1

open OMA.S_mo_291754
open scoped Pointwise

/-- Integer coordinates whose squares can occur in a sum of squares of 74. -/
def coordinates : Finset ℤ := (Finset.range 17).image (fun k : ℕ => (k : ℤ) - 8)

def latticePoints : Finset (ℤ × ℤ × ℤ) :=
  (coordinates ×ˢ (coordinates ×ˢ coordinates)).filter
    (fun p => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 74)

theorem memc (x : ℤ) (hx : x ^ 2 ≤ 74) : x ∈ coordinates := by
  have hl : -8 ≤ x := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ -9 - x by omega) (show 0 ≤ 9 - x by omega)]
  have hu : x ≤ 8 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ x - 9 by omega) (show 0 ≤ x + 9 by omega)]
  have hcast : ((x + 8).toNat : ℤ) = x + 8 := Int.toNat_of_nonneg (by omega)
  exact Finset.mem_image.mpr ⟨(x + 8).toNat, Finset.mem_range.mpr (by omega), by omega⟩

theorem latticePoints_eq :
    spherePoints (Real.sqrt 74) = (latticePoints : Set (ℤ × ℤ × ℤ)) := by
  ext p
  have hsqrt : (Real.sqrt 74) ^ 2 = (74 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [spherePoints, Set.mem_setOf_eq, hsqrt, latticePoints, Finset.mem_filter,
    Finset.mem_product, Finset.mem_coe]
  constructor
  · intro hp
    have h : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 74 := by exact_mod_cast hp
    exact ⟨⟨memc _ (by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]),
      memc _ (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.2]),
      memc _ (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1])⟩, h⟩
  · intro hp
    exact_mod_cast hp.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem latticePoints_card : latticePoints.card = 120 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_291754_R1.H1 := by
  change 0 ≤ Real.sqrt 74 ∧ 100 ≤ (spherePoints (Real.sqrt 74)).ncard
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [latticePoints_eq, Set.ncard_coe_finset, latticePoints_card]
  decide

