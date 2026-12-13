import OMAStatements.S_mo_328337
import Mathlib

/-!
Unfold D and use that σ is a ring homomorphism; the remaining identities hold in any
noncommutative ring: a(xy) - σx σy a = (ax - σx a) y + σx (ay - σy a).
-/

theorem OMA.solution : type_of% @OMA.S_mo_328337.main := by
  intro R _ σ a x y
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_328337.D, map_add]
    noncomm_ring
  · simp only [OMA.S_mo_328337.D, map_mul]
    noncomm_ring
  · simp only [OMA.S_mo_328337.D, map_one, mul_one, one_mul, sub_self]
