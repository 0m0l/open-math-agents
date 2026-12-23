import OMAStatements.S_mo_315639
import Mathlib

-- Credit: @xor2k (first proof via the second coordinate)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/344145
-- Credit: @a458312 (direct quotient lift and shorter proof)

theorem OMA.solution : type_of% @OMA.S_mo_315639.main := by
  intro O _ c hc hk
  have hi (a : ℤ) : c (a : O) = 0 := (hk _).2 ⟨a,rfl⟩
  have hm (n : ℕ) (x : O) : c (n * x) = n * c x := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  constructor
  · intro R x
    have le : c.ker ≤ R.toAddSubgroup := by
      intro y hy
      obtain ⟨a,rfl⟩ := (hk y).1 hy
      exact intCast_mem R a
    obtain ⟨m,h⟩ := Int.subgroup_cyclic (R.toAddSubgroup.map c)
    rw [← AddSubgroup.zmultiples_eq_closure] at h
    change x ∈ R.toAddSubgroup ↔ _
    rw [← AddSubgroup.comap_map_eq_self le, h, AddSubgroup.index_comap_of_surjective _ hc,
      Int.index_zmultiples, Int.natCast_natAbs, abs_dvd, AddSubgroup.mem_comap, Int.mem_zmultiples_iff]
  intro n _
  let S := (AddSubgroup.zmultiples (n : ℤ)).comap c
  have mem (x : O) : x ∈ S ↔ ∃ (a : ℤ) (y : O), x = a + (n : O) * y := by
    unfold S
    rw [AddSubgroup.mem_comap, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨k,h⟩
      obtain ⟨y, rfl⟩ := hc k
      obtain ⟨a, ha⟩ := (hk (x - n * y)).1 (by rw [map_sub, hm, h, sub_self])
      exact ⟨a, y, sub_eq_iff_eq_add.mp ha⟩
    · rintro ⟨a,y,rfl⟩
      rw [map_add,hi,zero_add,hm]
      exact dvd_mul_right _ _
  let R : Subring O := { S with
    one_mem' := (mem 1).2 ⟨1,0,by simp⟩
    mul_mem' := by
      intro x y hx hy
      obtain ⟨a,z,rfl⟩ := (mem x).1 hx
      rw [add_mul,mul_assoc,← zsmul_eq_mul]
      exact S.add_mem (S.zsmul_mem hy a) ((mem _).2 ⟨0,z*y,by simp⟩) }
  refine ⟨R,?_,mem⟩
  change S.index = n
  unfold S
  rw [AddSubgroup.index_comap_of_surjective _ hc, Int.index_zmultiples,Int.natAbs_natCast]
