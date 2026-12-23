import OMAStatements.S_mo_315639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315639.main := by
  intro O _ c hc hk
  have hint : ∀ a : ℤ, c (a : O) = 0 := fun a => (hk _).2 ⟨a, rfl⟩
  have key : ∀ R : Subring O, ∀ x, x ∈ R ↔ (R.toAddSubgroup.index : ℤ) ∣ c x := by
    intro R x
    have hker : c.ker ≤ R.toAddSubgroup := by
      intro y hy
      obtain ⟨a, rfl⟩ := (hk y).1 hy
      exact intCast_mem R a
    obtain ⟨m, hm⟩ := Int.subgroup_cyclic (R.toAddSubgroup.map c)
    rw [← AddSubgroup.zmultiples_eq_closure] at hm
    have hR : R.toAddSubgroup = (AddSubgroup.zmultiples m).comap c := by
      rw [← hm, AddSubgroup.comap_map_eq_self hker]
    have hidx : R.toAddSubgroup.index = m.natAbs := by
      rw [hR, AddSubgroup.index_comap_of_surjective _ hc, Int.index_zmultiples]
    change x ∈ R.toAddSubgroup ↔ _
    rw [hidx, hR, AddSubgroup.mem_comap, Int.mem_zmultiples_iff, Int.natCast_natAbs, abs_dvd]
  refine ⟨key, ?_⟩
  intro n hn
  obtain ⟨t, ht⟩ := hc 1
  have decomp : ∀ x : O, ∃ a : ℤ, x = a + c x • t := by
    intro x
    obtain ⟨a, ha⟩ := (hk (x - c x • t)).1
      (by rw [map_sub, map_zsmul, ht, smul_eq_mul, mul_one, sub_self])
    exact ⟨a, by rw [← ha]; abel⟩
  have hmulc : ∀ (a : ℤ) (y : O), c ((a : O) * y) = a * c y := by
    intro a y
    rw [← zsmul_eq_mul, map_zsmul, smul_eq_mul]
  let R : Subring O :=
    { (AddSubgroup.zmultiples (n : ℤ)).comap c with
      one_mem' := by
        change c 1 ∈ AddSubgroup.zmultiples (n : ℤ)
        rw [Int.mem_zmultiples_iff, show (1 : O) = ((1 : ℤ) : O) by simp, hint]
        exact dvd_zero _
      mul_mem' := by
        intro x y hx hy
        change c x ∈ AddSubgroup.zmultiples (n : ℤ) at hx
        change c y ∈ AddSubgroup.zmultiples (n : ℤ) at hy
        change c (x * y) ∈ AddSubgroup.zmultiples (n : ℤ)
        rw [Int.mem_zmultiples_iff] at *
        obtain ⟨a, ha⟩ := decomp x
        rw [ha, add_mul, map_add, hmulc, smul_mul_assoc, map_zsmul, smul_eq_mul]
        exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left hx _) }
  have hR : R.toAddSubgroup = (AddSubgroup.zmultiples (n : ℤ)).comap c := rfl
  refine ⟨R, ?_, ?_⟩
  · rw [hR, AddSubgroup.index_comap_of_surjective _ hc, Int.index_zmultiples]
    simp
  · intro x
    change x ∈ R.toAddSubgroup ↔ _
    rw [hR, AddSubgroup.mem_comap, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk'⟩
      obtain ⟨a, ha⟩ := decomp x
      refine ⟨a, k • t, ?_⟩
      rw [ha, hk']
      simp only [zsmul_eq_mul]
      push_cast
      ring
    · rintro ⟨a, y, rfl⟩
      rw [map_add, hint, zero_add, show ((n : O)) = ((n : ℤ) : O) by simp, hmulc]
      exact dvd_mul_right _ _
