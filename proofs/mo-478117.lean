import OMAStatements.S_mo_478117

open OMA.S_mo_478117

theorem OMA.solution : type_of% @OMA.S_mo_478117.main := by
  intro A B C D _ _ _ _ f g h tA tB tC tD lA lB lC iC iD fg gh hf hg hh
  have fgTwist (a : A) : (g + lB) ((f + lA) a) = 0 := by
    apply iC
    rw [map_zero]
    change tC (g (f a + lA a) + lB (f a + lA a)) = 0
    rw [← hg, ← hf, fg]
  have ghTwist (b : B) : (h + lC) ((g + lB) b) = 0 := by
    apply iD
    rw [map_zero]
    change tD (h (g b + lB b) + lC (g b + lB b)) = 0
    rw [← hh, ← hg, gh]
  have liftCycle (x : B) (y : C) (hy : g x + tC y = 0) :
      coneCycle g (h + lC) tC x y := by
    refine ⟨hy, iD ?_⟩
    rw [map_zero]
    change tD (h y + lC y) = 0
    rw [← hh]
    simpa only [map_add, gh, zero_add, map_zero] using congrArg h hy
  have sameLift (x : B) (y z : C) (hy : g x + tC y = 0)
      (hz : g x + tC z = 0) : y = z :=
    iC (add_left_cancel (hy.trans hz.symm))
  have boundary (x : B) (y : C) (hy : coneCycle g (h + lC) tC x y) :
      coneBoundary f (g + lB) tB x y ↔ ∃ a, x - f a ∈ tB.range := by
    constructor
    · rintro ⟨a, b, hx, _⟩
      refine ⟨a, b, ?_⟩
      apply Eq.symm
      rw [sub_eq_iff_eq_add, add_comm]
      exact hx
    · rintro ⟨a, b, hb⟩
      have hx : x = f a + tB b := by
        rw [add_comm, ← sub_eq_iff_eq_add]
        exact hb.symm
      refine ⟨a, b, hx, sameLift x y _ hy.1 ?_⟩
      rw [hx, map_add, fg, zero_add, hg, map_neg]
      change tC (g b + lB b) + -tC (g b + lB b) = 0
      exact add_neg_cancel _
  refine ⟨fgTwist, ghTwist, fun a => ⟨_, (hf a).symm⟩,
    fun b => ⟨_, (hg b).symm⟩, ?_, boundary, ?_⟩
  · intro x
    constructor
    · rintro ⟨z, hz⟩
      have hy : g x + tC (-z) = 0 := by
        rw [← hz, map_neg, add_neg_cancel]
      exact ⟨-z, liftCycle x (-z) hy, fun y hy' => sameLift x y (-z) hy'.1 hy⟩
    · rintro ⟨y, hy, _⟩
      exact ⟨-y, (map_neg tC y).trans (add_eq_zero_iff_eq_neg.mp hy.1).symm⟩
  · intro x y x' y' hy hy'
    apply boundary
    apply liftCycle
    rw [map_sub, map_sub, sub_add_sub_comm, hy.1, hy'.1, sub_zero]
