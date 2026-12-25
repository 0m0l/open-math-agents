import OMAStatements.S_mo_292827

namespace OMA.S_mo_292827_Proof

open OMA.S_mo_292827

/-! ### Helper lemmas for `AbGroup` and `AbHom` -/

private lemma ab_add_right_neg (A : AbGroup) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_add_left_cancel (A : AbGroup) {a b c : A.carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private lemma ab_hom_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, B.add_zero]
  exact ab_add_left_cancel B h

private lemma ab_hom_neg {A B : AbGroup} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_add_left_cancel B (a := f.toFun a)
  rw [← f.map_add, ab_add_right_neg, ab_hom_zero, ab_add_right_neg]

private lemma ab_eq_sub_of_sub_eq (A : AbGroup) {x y z : A.carrier}
    (h : A.add y (A.neg x) = z) : x = A.add y (A.neg z) := by
  have h1 := congrArg (A.add x) (congrArg (fun t => A.add t (A.neg z)) h)
  -- Simpler: show A.add z x = y, then add (A.neg z)
  have hzx : A.add z x = y := by
    rw [← h, A.add_assoc, A.add_left_neg, A.add_zero]
  have h2 := congrArg (A.add (A.neg z)) hzx
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_comm] at h2
  exact h2

/-! ### Part 1: Chain homotopy invariance of `HomologyZero` -/

private lemma homologyZero_of_equiv {C D : ChainComplex} (e : ChainHomotopyEquiv C D) (q : Int)
    (hD : HomologyZero D q) : HomologyZero C q := by
  intro x hx
  have hy_cyc : ∀ (r : Int) (hr : q = r + 1),
      (D.d r).toFun (hr ▸ (e.toMap.f q).toFun x) = (D.obj r).zero := by
    intro r hr
    subst hr
    rw [e.toMap.comm r x, hx r rfl, ab_hom_zero]
  obtain ⟨z, hz⟩ := hD ((e.toMap.f q).toFun x) hy_cyc
  have hhom_aux : ∀ (r : Int) (hr : q = r + 1),
      (C.obj q).add ((e.invMap.f q).toFun ((e.toMap.f q).toFun x)) ((C.obj q).neg x) =
        (C.d q).toFun ((e.left_homotopy.h q).toFun x) := by
    intro r hr
    subst hr
    have hraw := e.left_homotopy.homotopy r x
    rw [hx r rfl, ab_hom_zero, (C.obj (r + 1)).add_zero] at hraw
    exact hraw
  have hhom := hhom_aux (q - 1) (by omega)
  have hgf : (e.invMap.f q).toFun ((e.toMap.f q).toFun x) =
      (C.d q).toFun ((e.invMap.f (q + 1)).toFun z) := by
    rw [← hz, e.invMap.comm q z]
  rw [hgf] at hhom
  have hx_eq : x = (C.obj q).add ((C.d q).toFun ((e.invMap.f (q + 1)).toFun z))
      ((C.obj q).neg ((C.d q).toFun ((e.left_homotopy.h q).toFun x))) :=
    ab_eq_sub_of_sub_eq (C.obj q) hhom
  refine ⟨(C.obj (q + 1)).add ((e.invMap.f (q + 1)).toFun z)
      ((C.obj (q + 1)).neg ((e.left_homotopy.h q).toFun x)), ?_⟩
  rw [(C.d q).map_add, ab_hom_neg, ← hx_eq]

private lemma part1 (C D : ChainComplex) (e : ChainHomotopyEquiv C D) (q : Int) :
    HomologyZero C q ↔ HomologyZero D q := by
  let eSymm : ChainHomotopyEquiv D C :=
    { toMap := e.invMap
      invMap := e.toMap
      left_homotopy := e.right_homotopy
      right_homotopy := e.left_homotopy }
  exact ⟨homologyZero_of_equiv eSymm q, homologyZero_of_equiv e q⟩

/-! ### Part 2: Unconditional vanishing for `n < 0` or `i > n` -/

private lemma part2 (n : Int) (C_U C_pt : ChainComplex)
    (e : ChainHomotopyEquiv C_U C_pt)
    (hbdd : ∀ q : Int, (n < 0 ∨ q < n) → ∀ x : (C_pt.obj q).carrier, x = (C_pt.obj q).zero)
    (i : Int) (hi : n < 0 ∨ i > n) :
    HomologyZero C_U (2 * n - i) := by
  rw [part1 C_U C_pt e]
  intro x _
  have hcond : n < 0 ∨ 2 * n - i < n := by omega
  have hx0 : x = (C_pt.obj (2 * n - i)).zero := hbdd (2 * n - i) hcond x
  refine ⟨(C_pt.obj (2 * n - i + 1)).zero, ?_⟩
  rw [ab_hom_zero, hx0]

/-! ### Part 3: Weight `n = 0` (`blochWeight0`) -/

private lemma altSignSum_eq (t : Nat) : altSignSum t = if t % 2 = 0 then 1 else 0 := by
  induction t with
  | zero => rfl
  | succ u ih =>
    dsimp only [altSignSum]
    rw [ih]
    split <;> split <;> omega

private lemma part3 (C_U : ChainComplex) (e : ChainHomotopyEquiv C_U blochWeight0) :
    (∀ i : Int, i ≠ 0 → HomologyZero C_U (2 * 0 - i)) ∧
    ¬ HomologyZero C_U (2 * 0 - 0) := by
  constructor
  · intro i hi
    rw [part1 C_U blochWeight0 e]
    let q : Int := 2 * 0 - i
    change HomologyZero blochWeight0 q
    have hq_ne : q ≠ 0 := by omega
    intro x hx
    by_cases hq_neg : q < 0
    · have hx0 : x = (blochWeight0.obj q).zero := by
        apply Subtype.ext
        rcases x.property with hge | h0
        · omega
        · exact h0
      refine ⟨(blochWeight0.obj (q + 1)).zero, ?_⟩
      rw [ab_hom_zero, hx0]
    · have hq_pos : 0 < q := by omega
      by_cases heven : q % 2 = 0
      · have hval_aux : ∀ (q' r : Int) (x' : (blochWeight0.obj q').carrier),
            (∀ (r' : Int) (hr' : q' = r' + 1), (blochWeight0.d r').toFun (hr' ▸ x') = (blochWeight0.obj r').zero) →
            q' = r + 1 → blochCoeff r * x'.val = 0 := by
          intro q' r x' hx' hr
          subst hr
          exact congrArg Subtype.val (hx' r rfl)
        have hval : blochCoeff (q - 1) * x.val = 0 := hval_aux q (q - 1) x hx (by omega)
        have hcoeff : blochCoeff (q - 1) = 1 := by
          dsimp only [blochCoeff]
          rw [if_pos (by omega), altSignSum_eq]
          have hmod : (q - 1 + 1).toNat % 2 = 0 := by omega
          rw [if_pos hmod]
        rw [hcoeff, Int.one_mul] at hval
        refine ⟨(blochWeight0.obj (q + 1)).zero, ?_⟩
        rw [ab_hom_zero]
        exact Subtype.ext hval.symm
      · have hcoeff : blochCoeff q = 1 := by
          dsimp only [blochCoeff]
          rw [if_pos (by omega), altSignSum_eq]
          have hmod : (q + 1).toNat % 2 = 0 := by omega
          rw [if_pos hmod]
        refine ⟨⟨x.val, Or.inl (by omega)⟩, ?_⟩
        apply Subtype.ext
        change blochCoeff q * x.val = x.val
        rw [hcoeff, Int.one_mul]
  · rw [part1 C_U blochWeight0 e]
    intro h0
    let x : (blochWeight0.obj (2 * 0 - 0)).carrier := ⟨1, Or.inl (by omega)⟩
    have hx_cyc : ∀ (r : Int) (hr : 2 * 0 - 0 = r + 1),
        (blochWeight0.d r).toFun (hr ▸ x) = (blochWeight0.obj r).zero := by
      intro r hr
      apply Subtype.ext
      change blochCoeff r * (hr ▸ x).val = 0
      dsimp only [blochCoeff]
      rw [if_neg (by omega), Int.zero_mul]
    obtain ⟨y, hy⟩ := h0 x hx_cyc
    have hval := congrArg Subtype.val hy
    change blochCoeff (2 * 0 - 0) * y.val = 1 at hval
    have hcoeff : blochCoeff (2 * 0 - 0) = 0 := by
      dsimp only [blochCoeff]
      rw [if_pos (by omega), altSignSum_eq]
      rfl
    rw [hcoeff, Int.zero_mul] at hval
    omega

/-! ### Part 4: Weight `n = 1` (`weight1Complex G`) -/

private lemma part4 (G : AbGroup) (C_U : ChainComplex)
    (e : ChainHomotopyEquiv C_U (weight1Complex G)) :
    (∀ i : Int, i ≠ 1 → HomologyZero C_U (2 * 1 - i)) ∧
    ((∃ g : G.carrier, g ≠ G.zero) → ¬ HomologyZero C_U (2 * 1 - 1)) := by
  constructor
  · intro i hi
    rw [part1 C_U (weight1Complex G) e]
    intro x _
    have hx0 : x = ((weight1Complex G).obj (2 * 1 - i)).zero := by
      apply Subtype.ext
      rcases x.property with h1 | h0
      · omega
      · exact h0
    refine ⟨((weight1Complex G).obj (2 * 1 - i + 1)).zero, ?_⟩
    rw [ab_hom_zero, hx0]
  · rintro ⟨g, hg⟩ h0
    rw [part1 C_U (weight1Complex G) e] at h0
    let x : ((weight1Complex G).obj (2 * 1 - 1)).carrier := ⟨g, Or.inl rfl⟩
    have hx_cyc : ∀ (r : Int) (hr : 2 * 1 - 1 = r + 1),
        ((weight1Complex G).d r).toFun (hr ▸ x) = ((weight1Complex G).obj r).zero := by
      intro r hr; rfl
    obtain ⟨y, hy⟩ := h0 x hx_cyc
    have hval := congrArg Subtype.val hy
    exact hg hval.symm

end OMA.S_mo_292827_Proof

theorem OMA.solution : type_of% @OMA.S_mo_292827.main :=
  ⟨OMA.S_mo_292827_Proof.part1, OMA.S_mo_292827_Proof.part2,
   OMA.S_mo_292827_Proof.part3, OMA.S_mo_292827_Proof.part4⟩
