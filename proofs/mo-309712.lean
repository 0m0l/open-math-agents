import OMAStatements.S_mo_309712
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309712.main := by
  refine ⟨?_, ?_⟩
  · intro R _ v
    constructor
    · rintro ⟨h1, hmul, h0, hadd⟩
      let a : AbsoluteValue R NNReal :=
        { toFun := v
          map_mul' := hmul
          nonneg' := fun x => (v x).2
          eq_zero' := fun x => h0 x
          add_le' := hadd }
      exact ⟨a, h1, fun x => rfl⟩
    · rintro ⟨a, h1, ha⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← ha]; exact h1
      · intro x y; rw [← ha, ← ha, ← ha]; exact a.map_mul x y
      · intro x; rw [← ha]; exact a.eq_zero
      · intro x y; rw [← ha, ← ha, ← ha]; exact a.add_le x y
  · intro G _
    have hmono : ∀ a : G, Monotone (fun x : G => a * x) := fun a x y h => mul_le_mul_right h a
    let s : CommSemiring G :=
    { (inferInstance : CommMonoidWithZero G) with
      add := max
      add_assoc := fun a b c => max_assoc a b c
      zero_add := fun a => max_eq_right zero_le'
      add_zero := fun a => max_eq_left zero_le'
      add_comm := fun a b => max_comm a b
      nsmul := fun n x => if n = 0 then 0 else x
      nsmul_zero := fun x => if_pos rfl
      nsmul_succ := fun n x => by
        show (if n + 1 = 0 then 0 else x) = max (if n = 0 then 0 else x) x
        rw [if_neg (Nat.succ_ne_zero n)]
        by_cases h : n = 0
        · rw [if_pos h, max_eq_right zero_le']
        · rw [if_neg h, max_self]
      left_distrib := fun a b c => (hmono a).map_max
      right_distrib := fun a b c => by
        show max a b * c = max (a * c) (b * c)
        rw [mul_comm, (hmono c).map_max, mul_comm c a, mul_comm c b] }
    refine ⟨s, fun x y => rfl, fun x y => rfl, rfl, rfl, ?_, ?_⟩
    · exact { add_le_add_left := fun a b h c => max_le_max h le_rfl,
              zero_le_one := zero_le',
              mul_le_mul_of_nonneg_left := by
                intros
                rename_i h1 h2
                first | exact mul_le_mul_right h1 _ | exact mul_le_mul_right h2 _,
              mul_le_mul_of_nonneg_right := by
                intros
                rename_i h1 h2
                first | exact mul_le_mul_left h1 _ | exact mul_le_mul_left h2 _ }
    · intro R _ v
      constructor
      · constructor
        · rintro ⟨h1, hmul, h0, hadd⟩
          let a : Valuation R G :=
            { toFun := v
              map_zero' := (h0 0).2 rfl
              map_one' := h1
              map_mul' := hmul
              map_add_le_max' := hadd }
          exact ⟨a, fun x => rfl, h0⟩
        · rintro ⟨a, ha, h0⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [← ha]; exact a.map_one
          · intro x y; rw [← ha, ← ha, ← ha]; exact a.map_mul x y
          · intro x; rw [← ha]; exact h0 x
          · intro x y; rw [← ha, ← ha, ← ha]; exact a.map_add x y
      · rintro ⟨h1, hmul, h0, hadd⟩ x y hne
        let a : Valuation R G :=
          { toFun := v
            map_zero' := (h0 0).2 rfl
            map_one' := h1
            map_mul' := hmul
            map_add_le_max' := hadd }
        exact a.map_add_of_distinct_val hne
