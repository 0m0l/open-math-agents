import OMAStatements.S_mo_162415

open OMA.S_mo_162415

theorem OMA.solution : type_of% @OMA.S_mo_162415.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    refine ⟨?_, ?_, ⟨fun x => ⟨R.pi0Map x.val, x.property⟩, fun _ => rfl⟩,
      ⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩
    · rw [R.pi0Map_one]
      exact ⟨R.Pi0.one, R.Pi0.one_mul _⟩
    · intro x y
      obtain ⟨a, ha⟩ := x.property
      obtain ⟨b, hb⟩ := y.property
      rw [R.pi0Map_mul]
      refine ⟨R.Pi0.mul a b, ?_⟩
      rw [R.Pi0.mul_assoc, ← R.Pi0.mul_assoc (R.pi0Map y.val),
        R.Pi0.mul_comm (R.pi0Map y.val) a, R.Pi0.mul_assoc a, hb,
        ← R.Pi0.mul_assoc, ha, R.Pi0.one_mul]
  · intro A R k hk
    have h : IsTrivialHom (A.CAlgHom (A.F (A.sphere k)) R) := by
      rw [A.F_neg_initial k hk]
      exact A.S0_initial R
    obtain ⟨⟨f, _⟩, uniq⟩ := h
    refine ⟨⟨A.adjFwd _ R f, trivial⟩, ?_⟩
    intro x y
    exact (A.adj_right _ R x).symm.trans
      ((congrArg (A.adjFwd _ R) (uniq (A.adjBwd _ R x) (A.adjBwd _ R y))).trans
        (A.adj_right _ R y))
  · let M : CommMonoid := ⟨Int, 1, (· * ·), Int.mul_assoc, Int.mul_comm, Int.one_mul⟩
    let R : RingSpectrumData := ⟨M, M, id, rfl, fun _ _ => rfl, fun _ => Bool⟩
    let u : GL1 R := ⟨(1 : Int), (1 : Int), rfl⟩
    let v : GL1 R := ⟨(-1 : Int), (-1 : Int), rfl⟩
    refine ⟨R, ⟨false, true, Bool.false_ne_true⟩, ⟨u, v, ?_⟩, ⟨(0 : Int), ?_⟩⟩
    · intro h
      exact (by decide : (1 : Int) ≠ -1) (congrArg Subtype.val h)
    · rintro ⟨y, hy⟩
      change (0 : Int) * y = 1 at hy
      rw [Int.zero_mul] at hy
      exact (by decide : (0 : Int) ≠ 1) hy
