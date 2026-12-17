import OMAReductions.R_mo_127844_R1

-- Step mo-127844.R1.H1: hypothesis H1 of reduction mo-127844.R1
-- Credit: @vavo

open OMA.S_mo_127844

private theorem bisEq {G : Groupoid} {a b : GroupoidBisection G}
    (h : a.tgtBijection = b.tgtBijection)
    (f : ∀ x, a.sectionMap x = b.sectionMap x) : a = b := by
  cases a
  cases b
  exact (GroupoidBisection.mk.injEq ..).mpr ⟨funext f, h⟩

private theorem compEq {G : Groupoid} {a b c d : G.Arr}
    {u : G.src a = G.tgt b} {v : G.src c = G.tgt d}
    (h : a = c) (k : b = d) : G.comp a b u = G.comp c d v := by
  cases h
  cases k
  rfl

theorem OMA.solution : OMA.R_mo_127844_R1.H1 := by
  intro G
  let A := autGroupStruct G.Obj
  refine ⟨⟨groupoidBisMul G, groupoidBisOne G, groupoidBisInv G,
    ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro a b c
    apply bisEq (A.mul_assoc a.tgtBijection b.tgtBijection c.tgtBijection)
    intro x
    exact G.comp_assoc _ _ _ _ _
  · intro a
    apply bisEq
    · exact A.one_mul a.tgtBijection
    intro x
    refine Eq.trans ?_ (G.comp_unit_left (a.sectionMap x))
    exact compEq (congrArg G.unit (a.tgt_eq x).symm) rfl
  · intro a
    apply bisEq
    · exact A.mul_one a.tgtBijection
    intro x
    refine Eq.trans ?_ (G.comp_unit_right (a.sectionMap x))
    exact compEq rfl (congrArg G.unit (a.src_eq x).symm)
  · intro a
    apply bisEq (A.mul_left_inv a.tgtBijection)
    intro x
    refine Eq.trans ?_ ((G.comp_inv_left (a.sectionMap x)).trans (congrArg G.unit (a.src_eq x)))
    exact compEq (congrArg (fun y => G.inv (a.sectionMap y)) (a.tgtBijection.left_inv x)) rfl
  · intro a
    apply bisEq (A.mul_right_inv a.tgtBijection)
    intro x
    let y := a.tgtBijection.invFun x
    exact (G.comp_inv_right (a.sectionMap y)).trans
      (congrArg G.unit ((a.tgt_eq y).trans (a.tgtBijection.right_inv x)))
