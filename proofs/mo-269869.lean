import OMAStatements.S_mo_269869

open OMA.S_mo_269869

namespace OMA.P_mo_269869

/-! ### Helper lemmas for DGAlgebra and DGCategory -/

private lemma dga_add_zero (A : DGAlgebra) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma dga_neg_add (A : DGAlgebra) (a : A.carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private lemma dga_neg_zero (A : DGAlgebra) : A.neg A.zero = A.zero := by
  have h := A.add_neg A.zero
  rw [A.zero_add] at h
  exact h

private lemma dga_d_zero (A : DGAlgebra) : A.d A.zero = A.zero := by
  have h : A.d A.zero = A.add (A.d A.zero) (A.d A.zero) := by
    have := A.d_add A.zero A.zero
    rw [A.zero_add] at this
    exact this
  have h2 : A.add (A.d A.zero) (A.neg (A.d A.zero)) =
      A.add (A.add (A.d A.zero) (A.d A.zero)) (A.neg (A.d A.zero)) := by rw [← h]
  rw [A.add_neg, A.add_assoc, A.add_neg, dga_add_zero] at h2
  exact h2.symm

private lemma dgaHom_map_zero {A B : DGAlgebra} (f : DGAHom A B) : f.toFun A.zero = B.zero := by
  have h : f.toFun A.zero = B.add (f.toFun A.zero) (f.toFun A.zero) := by
    have := f.map_add A.zero A.zero
    rw [A.zero_add] at this
    exact this
  have h2 : B.add (f.toFun A.zero) (B.neg (f.toFun A.zero)) =
      B.add (B.add (f.toFun A.zero) (f.toFun A.zero)) (B.neg (f.toFun A.zero)) := by rw [← h]
  rw [B.add_neg, B.add_assoc, B.add_neg, dga_add_zero] at h2
  exact h2.symm

private lemma dgaHom_map_neg {A B : DGAlgebra} (f : DGAHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h : B.add (f.toFun a) (f.toFun (A.neg a)) = B.zero := by
    rw [← f.map_add, A.add_neg, dgaHom_map_zero]
  have h2 : B.add (B.neg (f.toFun a)) (B.add (f.toFun a) (f.toFun (A.neg a))) =
      B.neg (f.toFun a) := by rw [h, dga_add_zero]
  rw [← B.add_assoc, dga_neg_add, B.zero_add] at h2
  exact h2

private def idDGAHom (A : DGAlgebra) : DGAHom A A where
  toFun a := a
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_d _ := rfl
  map_eps _ := rfl
  map_deg _ _ h := h

private def compDGAHom {A B C : DGAlgebra} (g : DGAHom B C) (f : DGAHom A B) : DGAHom A C where
  toFun a := g.toFun (f.toFun a)
  map_one := by rw [f.map_one, g.map_one]
  map_add a b := by rw [f.map_add, g.map_add]
  map_mul a b := by rw [f.map_mul, g.map_mul]
  map_d a := by rw [f.map_d, g.map_d]
  map_eps a := by rw [f.map_eps, g.map_eps]
  map_deg n a h := g.map_deg n _ (f.map_deg n a h)

private lemma isQuasiIso_id (A : DGAlgebra) : IsQuasiIso (idDGAHom A) := by
  refine ⟨?_, ?_⟩
  · intro n y hy hdy
    refine ⟨y, A.zero, hy, hdy, A.isDeg_zero (n - 1), ?_⟩
    dsimp only [idDGAHom, DGAlgebra.sub]
    rw [A.add_neg, dga_d_zero]
  · intro n x _ _ ⟨b, hb, hxb⟩
    exact ⟨b, hb, hxb⟩

private lemma isQuasiIso_comp_iso_inv {D A B : DGAlgebra}
    (u : DGAHom D B) (hu : IsQuasiIso u) (iso : DGAIso A B) :
    IsQuasiIso (compDGAHom iso.invHom u) := by
  refine ⟨?_, ?_⟩
  · intro n y hy hdy
    have hy' : B.isDeg n (iso.toHom.toFun y) := iso.toHom.map_deg n y hy
    have hdy' : B.d (iso.toHom.toFun y) = B.zero := by
      rw [← iso.toHom.map_d, hdy, dgaHom_map_zero]
    rcases hu.1 n (iso.toHom.toFun y) hy' hdy' with ⟨x, b, hx, hdx, hb, hsub⟩
    refine ⟨x, iso.invHom.toFun b, hx, hdx, iso.invHom.map_deg (n - 1) b hb, ?_⟩
    dsimp only [compDGAHom, DGAlgebra.sub]
    have h1 := congrArg iso.invHom.toFun hsub
    dsimp only [DGAlgebra.sub] at h1
    rw [iso.invHom.map_add, dgaHom_map_neg, iso.left_inv, iso.invHom.map_d] at h1
    exact h1
  · intro n x hx hdx ⟨b, hb, hxb⟩
    apply hu.2 n x hx hdx
    refine ⟨iso.toHom.toFun b, iso.toHom.map_deg (n - 1) b hb, ?_⟩
    have h1 := congrArg iso.toHom.toFun hxb
    dsimp only [compDGAHom] at h1
    rw [iso.right_inv, iso.toHom.map_d] at h1
    exact h1

/-! ### Part 1: Cond1 -> Cond2 -/

private lemma part1 : ∀ A B, Cond1 A B → Cond2 A B := by
  intro A B ⟨f, hf⟩
  exact ⟨A, idDGAHom A, f, isQuasiIso_id A, hf⟩

/-! ### Helper lemmas for DGCategory -/

private lemma cat_add_zero.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a : C.Hom x y) :
    C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

private lemma cat_neg_add.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a : C.Hom x y) :
    C.add (C.neg a) a = C.zero := by
  rw [C.add_comm, C.add_neg]

private lemma cat_neg_zero.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} :
    C.neg (C.zero (x := x) (y := y)) = C.zero := by
  have h := C.add_neg (C.zero (x := x) (y := y))
  rw [C.zero_add] at h
  exact h

private lemma cat_neg_neg.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a : C.Hom x y) :
    C.neg (C.neg a) = a := by
  have h1 : C.add (C.neg (C.neg a)) (C.add (C.neg a) a) = C.neg (C.neg a) := by
    rw [cat_neg_add, cat_add_zero]
  rw [← C.add_assoc, cat_neg_add, C.zero_add] at h1
  exact h1.symm

private lemma cat_neg_add_dist.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a b : C.Hom x y) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    calc C.add (C.add a b) (C.add (C.neg a) (C.neg b))
        = C.add (C.add (C.add a b) (C.neg a)) (C.neg b) := by rw [← C.add_assoc]
      _ = C.add (C.add (C.add a (C.neg a)) b) (C.neg b) := by
            rw [C.add_assoc a b (C.neg a), C.add_comm b (C.neg a), ← C.add_assoc]
      _ = C.add (C.add C.zero b) (C.neg b) := by rw [C.add_neg]
      _ = C.add b (C.neg b) := by rw [C.zero_add]
      _ = C.zero := C.add_neg b
  have h2 : C.add (C.neg (C.add a b)) (C.add (C.add a b) (C.add (C.neg a) (C.neg b))) =
      C.neg (C.add a b) := by rw [h, cat_add_zero]
  rw [← C.add_assoc, cat_neg_add, C.zero_add] at h2
  exact h2.symm

private lemma cat_add_right_cancel.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj}
    {a b c : C.Hom x y} (h : C.add a c = C.add b c) : a = b := by
  have h1 := congrArg (fun z => C.add z (C.neg c)) h
  rw [C.add_assoc, C.add_assoc, C.add_neg, cat_add_zero, cat_add_zero] at h1
  exact h1

private lemma cat_eq_of_sub_eq_zero.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj}
    {a b : C.Hom x y} (h : C.add a (C.neg b) = C.zero) : a = b := by
  apply cat_add_right_cancel C (c := C.neg b)
  rw [h, C.add_neg]

private lemma cat_d_zero.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} :
    C.d (C.zero (x := x) (y := y)) = C.zero := by
  have h : C.add (C.d (C.zero (x := x) (y := y))) C.zero =
      C.add (C.d (C.zero (x := x) (y := y))) (C.d C.zero) := by
    rw [cat_add_zero, ← C.d_add, C.zero_add]
  have h2 := congrArg (fun z => C.add (C.neg (C.d (C.zero (x := x) (y := y)))) z) h
  rw [← C.add_assoc, ← C.add_assoc, cat_neg_add, C.zero_add, C.zero_add] at h2
  exact h2.symm

private lemma cat_d_neg.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a : C.Hom x y) :
    C.d (C.neg a) = C.neg (C.d a) := by
  have h : C.add (C.d a) (C.d (C.neg a)) = C.zero := by
    rw [← C.d_add, C.add_neg, cat_d_zero]
  have h2 : C.add (C.neg (C.d a)) (C.add (C.d a) (C.d (C.neg a))) = C.neg (C.d a) := by
    rw [h, cat_add_zero]
  rw [← C.add_assoc, cat_neg_add, C.zero_add] at h2
  exact h2

private lemma cat_eps_zero.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} :
    C.eps (C.zero (x := x) (y := y)) = C.zero := by
  have h : C.add (C.eps (C.zero (x := x) (y := y))) C.zero =
      C.add (C.eps (C.zero (x := x) (y := y))) (C.eps C.zero) := by
    rw [cat_add_zero, ← C.eps_add, C.zero_add]
  have h2 := congrArg (fun z => C.add (C.neg (C.eps (C.zero (x := x) (y := y)))) z) h
  rw [← C.add_assoc, ← C.add_assoc, cat_neg_add, C.zero_add, C.zero_add] at h2
  exact h2.symm

private lemma cat_eps_neg.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a : C.Hom x y) :
    C.eps (C.neg a) = C.neg (C.eps a) := by
  have h : C.add (C.eps a) (C.eps (C.neg a)) = C.zero := by
    rw [← C.eps_add, C.add_neg, cat_eps_zero]
  have h2 : C.add (C.neg (C.eps a)) (C.add (C.eps a) (C.eps (C.neg a))) = C.neg (C.eps a) := by
    rw [h, cat_add_zero]
  rw [← C.add_assoc, cat_neg_add, C.zero_add] at h2
  exact h2

private lemma cat_d_eps.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a : C.Hom x y) :
    C.d (C.eps a) = C.neg (C.eps (C.d a)) := by
  rw [C.eps_d, cat_neg_neg]

private lemma cat_zero_comp.{u, v} (C : DGCategory.{u, v}) {x y z : C.Obj} (f : C.Hom x y) :
    C.comp (C.zero (x := y) (y := z)) f = C.zero := by
  have h : C.add (C.comp (C.zero (x := y) (y := z)) f) C.zero =
      C.add (C.comp (C.zero (x := y) (y := z)) f) (C.comp C.zero f) := by
    rw [cat_add_zero, ← C.comp_add_left, C.zero_add]
  have h2 := congrArg (fun w => C.add (C.neg (C.comp (C.zero (x := y) (y := z)) f)) w) h
  rw [← C.add_assoc, ← C.add_assoc, cat_neg_add, C.zero_add, C.zero_add] at h2
  exact h2.symm

private lemma cat_comp_zero.{u, v} (C : DGCategory.{u, v}) {x y z : C.Obj} (g : C.Hom y z) :
    C.comp g (C.zero (x := x) (y := y)) = C.zero := by
  have h : C.add (C.comp g (C.zero (x := x) (y := y))) C.zero =
      C.add (C.comp g (C.zero (x := x) (y := y))) (C.comp g C.zero) := by
    rw [cat_add_zero, ← C.comp_add_right, C.zero_add]
  have h2 := congrArg (fun w => C.add (C.neg (C.comp g (C.zero (x := x) (y := y)))) w) h
  rw [← C.add_assoc, ← C.add_assoc, cat_neg_add, C.zero_add, C.zero_add] at h2
  exact h2.symm

private lemma cat_neg_comp.{u, v} (C : DGCategory.{u, v}) {x y z : C.Obj}
    (g : C.Hom y z) (f : C.Hom x y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  have h : C.add (C.comp g f) (C.comp (C.neg g) f) = C.zero := by
    rw [← C.comp_add_left, C.add_neg, cat_zero_comp]
  have h2 : C.add (C.neg (C.comp g f)) (C.add (C.comp g f) (C.comp (C.neg g) f)) =
      C.neg (C.comp g f) := by rw [h, cat_add_zero]
  rw [← C.add_assoc, cat_neg_add, C.zero_add] at h2
  exact h2

private lemma cat_comp_neg.{u, v} (C : DGCategory.{u, v}) {x y z : C.Obj}
    (g : C.Hom y z) (f : C.Hom x y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  have h : C.add (C.comp g f) (C.comp g (C.neg f)) = C.zero := by
    rw [← C.comp_add_right, C.add_neg, cat_comp_zero]
  have h2 : C.add (C.neg (C.comp g f)) (C.add (C.comp g f) (C.comp g (C.neg f))) =
      C.neg (C.comp g f) := by rw [h, cat_add_zero]
  rw [← C.add_assoc, cat_neg_add, C.zero_add] at h2
  exact h2

private lemma cat_add_four.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj}
    (a b c d : C.Hom x y) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc a b (C.add c d), ← C.add_assoc b c d, C.add_comm b c,
      C.add_assoc c b d, ← C.add_assoc a c (C.add b d)]

private lemma cat_isDeg_eps_self.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj}
    (n : Int) (a : C.Hom x y) (ha : C.isDeg n a) : C.isDeg n (C.eps a) := by
  rw [C.isDeg_eps n a ha]
  split
  · exact ha
  · exact C.isDeg_neg n a ha

/-! ### Part 2: Cond3 -> Cond2 via homotopy pullback DG-algebra -/

private def PullbackDGA (C : DGCategory.{1, 0}) (x y : C.Obj)
    (f : C.Hom x y) (hf_deg : C.isDeg 0 f) (hf_d : C.d f = C.zero) : DGAlgebra where
  carrier := C.Hom x x × C.Hom y y × C.Hom x y
  zero := (C.zero, C.zero, C.zero)
  one := (C.id x, C.id y, C.zero)
  add p q := (C.add p.1 q.1, C.add p.2.1 q.2.1, C.add p.2.2 q.2.2)
  neg p := (C.neg p.1, C.neg p.2.1, C.neg p.2.2)
  mul p q := (C.comp p.1 q.1, C.comp p.2.1 q.2.1,
    C.add (C.comp (C.eps p.2.1) q.2.2) (C.comp p.2.2 q.1))
  d p := (C.d p.1, C.d p.2.1,
    C.add (C.add (C.comp f p.1) (C.neg (C.comp p.2.1 f))) (C.neg (C.d p.2.2)))
  eps p := (C.eps p.1, C.eps p.2.1, C.neg (C.eps p.2.2))
  isDeg n p := C.isDeg n p.1 ∧ C.isDeg n p.2.1 ∧ C.isDeg (n - 1) p.2.2
  add_assoc p q r := by
    refine Prod.ext (C.add_assoc _ _ _) (Prod.ext (C.add_assoc _ _ _) (C.add_assoc _ _ _))
  add_comm p q := by
    refine Prod.ext (C.add_comm _ _) (Prod.ext (C.add_comm _ _) (C.add_comm _ _))
  zero_add p := by
    refine Prod.ext (C.zero_add _) (Prod.ext (C.zero_add _) (C.zero_add _))
  add_neg p := by
    refine Prod.ext (C.add_neg _) (Prod.ext (C.add_neg _) (C.add_neg _))
  mul_assoc p q r := by
    refine Prod.ext (C.comp_assoc _ _ _) (Prod.ext (C.comp_assoc _ _ _) ?_)
    dsimp only
    rw [C.eps_comp, C.comp_add_left, C.comp_add_right, C.comp_assoc, C.comp_assoc, C.comp_assoc,
        C.add_assoc]
  one_mul p := by
    refine Prod.ext (C.id_comp _) (Prod.ext (C.id_comp _) ?_)
    dsimp only
    have heid : C.eps (C.id y) = C.id y := by
      have h := C.isDeg_eps 0 (C.id y) (C.isDeg_id y)
      simpa using h
    rw [heid, C.id_comp, cat_zero_comp, cat_add_zero]
  mul_one p := by
    refine Prod.ext (C.comp_id _) (Prod.ext (C.comp_id _) ?_)
    dsimp only
    rw [cat_comp_zero, C.comp_id, C.zero_add]
  left_distrib p q r := by
    refine Prod.ext (C.comp_add_right _ _ _) (Prod.ext (C.comp_add_right _ _ _) ?_)
    dsimp only
    rw [C.comp_add_right, C.comp_add_right, cat_add_four]
  right_distrib p q r := by
    refine Prod.ext (C.comp_add_left _ _ _) (Prod.ext (C.comp_add_left _ _ _) ?_)
    dsimp only
    rw [C.eps_add, C.comp_add_left, C.comp_add_left, cat_add_four]
  d_add p q := by
    refine Prod.ext (C.d_add _ _) (Prod.ext (C.d_add _ _) ?_)
    dsimp only
    rw [C.comp_add_right, C.comp_add_left, cat_neg_add_dist, C.d_add, cat_neg_add_dist,
        cat_add_four C (C.comp f p.1), cat_add_four]
  d_d p := by
    refine Prod.ext (C.d_d _) (Prod.ext (C.d_d _) ?_)
    dsimp only
    have hef : C.eps f = f := by
      have h := C.isDeg_eps 0 f hf_deg
      simpa using h
    rw [C.d_add, C.d_add, C.d_comp, hf_d, cat_zero_comp, C.zero_add, hef,
        cat_d_neg, C.d_comp, hf_d, cat_comp_zero, cat_add_zero,
        cat_d_neg, C.d_d, cat_neg_zero, cat_add_zero, C.add_neg]
  d_mul p q := by
    refine Prod.ext (C.d_comp _ _) (Prod.ext (C.d_comp _ _) ?_)
    dsimp only
    rcases p with ⟨a1, b1, h1⟩
    rcases q with ⟨a2, b2, h2⟩
    dsimp only
    rw [C.d_add, C.d_comp, C.d_comp, cat_d_eps, C.eps_eps,
        cat_neg_comp, cat_neg_add_dist, cat_neg_add_dist, cat_neg_add_dist, cat_neg_neg]
    rw [C.comp_add_left, C.comp_add_left, C.comp_add_right, C.comp_add_right,
        cat_neg_comp, cat_comp_neg, cat_neg_comp, cat_comp_neg, cat_neg_comp]
    have hcomp1 : C.comp f (C.comp a1 a2) = C.comp (C.comp f a1) a2 := (C.comp_assoc f a1 a2).symm
    have hcomp2 : C.comp (C.comp b1 b2) f = C.comp b1 (C.comp b2 f) := C.comp_assoc b1 b2 f
    have hcomp3 : C.comp (C.comp b1 f) a2 = C.comp b1 (C.comp f a2) := C.comp_assoc b1 f a2
    rw [hcomp1, hcomp2, hcomp3]
    have hrearr : ∀ (t1 t2 t3 t4 t5 t6 mid : C.Hom x y),
        C.add (C.add t1 t2) (C.add (C.add t3 t4) (C.add t5 t6)) =
        C.add (C.add t3 (C.add (C.add t1 (C.neg mid)) t5))
          (C.add (C.add (C.add mid t2) t4) t6) := by
      intro t1 t2 t3 t4 t5 t6 mid
      have hcancel : C.add (C.add (C.add t1 (C.neg mid)) t5) (C.add (C.add mid t2) t4) =
          C.add (C.add t1 t2) (C.add t4 t5) := by
        calc C.add (C.add (C.add t1 (C.neg mid)) t5) (C.add (C.add mid t2) t4)
            = C.add (C.add (C.add t1 (C.neg mid)) (C.add mid t2)) (C.add t5 t4) := by
                rw [cat_add_four]
          _ = C.add (C.add t1 (C.add (C.neg mid) (C.add mid t2))) (C.add t4 t5) := by
                rw [C.add_assoc t1 (C.neg mid), C.add_comm t5 t4]
          _ = C.add (C.add t1 t2) (C.add t4 t5) := by
                rw [← C.add_assoc (C.neg mid) mid t2, cat_neg_add, C.zero_add]
      calc C.add (C.add t1 t2) (C.add (C.add t3 t4) (C.add t5 t6))
          = C.add (C.add t1 t2) (C.add (C.add t4 t5) (C.add t3 t6)) := by
              rw [C.add_comm t3 t4, cat_add_four C t4 t3 t5 t6]
        _ = C.add (C.add (C.add t1 t2) (C.add t4 t5)) (C.add t3 t6) := by
              rw [← C.add_assoc]
        _ = C.add (C.add (C.add (C.add t1 (C.neg mid)) t5) (C.add (C.add mid t2) t4)) (C.add t3 t6) := by
              rw [← hcancel]
        _ = C.add (C.add t3 (C.add (C.add t1 (C.neg mid)) t5))
              (C.add (C.add (C.add mid t2) t4) t6) := by
              rw [cat_add_four, C.add_comm (C.add (C.add t1 (C.neg mid)) t5) t3]
    exact hrearr _ _ _ _ _ _ _
  eps_add p q := by
    refine Prod.ext (C.eps_add _ _) (Prod.ext (C.eps_add _ _) ?_)
    dsimp only
    rw [C.eps_add, cat_neg_add_dist]
  eps_mul p q := by
    refine Prod.ext (C.eps_comp _ _) (Prod.ext (C.eps_comp _ _) ?_)
    dsimp only
    rw [C.eps_add, C.eps_comp, C.eps_comp, C.eps_eps, cat_neg_add_dist,
        cat_comp_neg, cat_neg_comp]
  eps_eps p := by
    refine Prod.ext (C.eps_eps _) (Prod.ext (C.eps_eps _) ?_)
    dsimp only
    rw [cat_eps_neg, C.eps_eps, cat_neg_neg]
  eps_d p := by
    refine Prod.ext (C.eps_d _) (Prod.ext (C.eps_d _) ?_)
    dsimp only
    have hef : C.eps f = f := by
      have h := C.isDeg_eps 0 f hf_deg
      simpa using h
    rw [C.eps_add, C.eps_add, cat_eps_neg, cat_eps_neg, C.eps_comp, C.eps_comp, hef,
        C.eps_d, cat_d_neg]
  isDeg_zero n := ⟨C.isDeg_zero n, C.isDeg_zero n, C.isDeg_zero (n - 1)⟩
  isDeg_one := ⟨C.isDeg_id x, C.isDeg_id y, C.isDeg_zero (0 - 1)⟩
  isDeg_add n p q hp hq :=
    ⟨C.isDeg_add n _ _ hp.1 hq.1, C.isDeg_add n _ _ hp.2.1 hq.2.1,
     C.isDeg_add (n - 1) _ _ hp.2.2 hq.2.2⟩
  isDeg_neg n p hp :=
    ⟨C.isDeg_neg n _ hp.1, C.isDeg_neg n _ hp.2.1, C.isDeg_neg (n - 1) _ hp.2.2⟩
  isDeg_mul p q a b ha hb := by
    refine ⟨C.isDeg_comp p q _ _ ha.1 hb.1, C.isDeg_comp p q _ _ ha.2.1 hb.2.1, ?_⟩
    have h1 := C.isDeg_comp p (q - 1) _ _ (cat_isDeg_eps_self C p _ ha.2.1) hb.2.2
    have h2 := C.isDeg_comp (p - 1) q _ _ ha.2.2 hb.1
    have heq1 : p + (q - 1) = p + q - 1 := by omega
    have heq2 : p - 1 + q = p + q - 1 := by omega
    rw [heq1] at h1
    rw [heq2] at h2
    exact C.isDeg_add (p + q - 1) _ _ h1 h2
  isDeg_d n p hp := by
    refine ⟨C.isDeg_d n _ hp.1, C.isDeg_d n _ hp.2.1, ?_⟩
    have heq : n + 1 - 1 = n := by omega
    rw [heq]
    have h1 := C.isDeg_comp 0 n f p.1 hf_deg hp.1
    have h2 := C.isDeg_comp n 0 p.2.1 f hp.2.1 hf_deg
    have h3 := C.isDeg_d (n - 1) p.2.2 hp.2.2
    have e1 : (0 : Int) + n = n := by omega
    have e2 : n + (0 : Int) = n := by omega
    have e3 : n - 1 + 1 = n := by omega
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    exact C.isDeg_add n _ _ (C.isDeg_add n _ _ h1 (C.isDeg_neg n _ h2)) (C.isDeg_neg n _ h3)
  isDeg_eps n p hp := by
    by_cases hn : n % 2 = 0
    · have hn1 : ¬ (n - 1) % 2 = 0 := by omega
      simp only [hn, ite_true]
      have h1 := C.isDeg_eps n p.1 hp.1
      have h2 := C.isDeg_eps n p.2.1 hp.2.1
      have h3 := C.isDeg_eps (n - 1) p.2.2 hp.2.2
      simp only [hn, hn1, ite_true, ite_false] at h1 h2 h3
      refine Prod.ext h1 (Prod.ext h2 ?_)
      dsimp only
      rw [h3, cat_neg_neg]
    · have hn1 : (n - 1) % 2 = 0 := by omega
      simp only [hn, ite_false]
      have h1 := C.isDeg_eps n p.1 hp.1
      have h2 := C.isDeg_eps n p.2.1 hp.2.1
      have h3 := C.isDeg_eps (n - 1) p.2.2 hp.2.2
      simp only [hn, hn1, ite_true, ite_false] at h1 h2 h3
      refine Prod.ext h1 (Prod.ext h2 ?_)
      dsimp only
      rw [h3]
  isDeg_disjoint p q a hpq hp hq := by
    have hpq1 : p - 1 ≠ q - 1 := by omega
    refine Prod.ext (C.isDeg_disjoint p q _ hpq hp.1 hq.1)
      (Prod.ext (C.isDeg_disjoint p q _ hpq hp.2.1 hq.2.1)
        (C.isDeg_disjoint (p - 1) (q - 1) _ hpq1 hp.2.2 hq.2.2))

private def PullbackDGA.proj1 (C : DGCategory.{1, 0}) (x y : C.Obj)
    (f : C.Hom x y) (hf_deg : C.isDeg 0 f) (hf_d : C.d f = C.zero) :
    DGAHom (PullbackDGA C x y f hf_deg hf_d) (EndDGA C x) where
  toFun p := p.1
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_d _ := rfl
  map_eps _ := rfl
  map_deg _ _ h := h.1

private def PullbackDGA.proj2 (C : DGCategory.{1, 0}) (x y : C.Obj)
    (f : C.Hom x y) (hf_deg : C.isDeg 0 f) (hf_d : C.d f = C.zero) :
    DGAHom (PullbackDGA C x y f hf_deg hf_d) (EndDGA C y) where
  toFun p := p.2.1
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_d _ := rfl
  map_eps _ := rfl
  map_deg _ _ h := h.2.1

private lemma pullback_proj1_qiso (C : DGCategory.{1, 0}) (x y : C.Obj)
    (f : C.Hom x y) (g : C.Hom y x) (hx : C.Hom x x) (hy : C.Hom y y)
    (hf_deg : C.isDeg 0 f) (hf_d : C.d f = C.zero)
    (hg_deg : C.isDeg 0 g) (hg_d : C.d g = C.zero)
    (hhx_deg : C.isDeg (-1) hx)
    (hhx_d : C.add (C.comp g f) (C.neg (C.id x)) = C.d hx)
    (hhy_deg : C.isDeg (-1) hy)
    (hhy_d : C.add (C.comp f g) (C.neg (C.id y)) = C.d hy) :
    IsQuasiIso (PullbackDGA.proj1 C x y f hf_deg hf_d) := by
  have hef : C.eps f = f := by have := C.isDeg_eps 0 f hf_deg; simpa using this
  have hgf_eq : C.comp g f = C.add (C.d hx) (C.id x) := by
    have := congrArg (fun z => C.add z (C.id x)) hhx_d
    rw [C.add_assoc, cat_neg_add, cat_add_zero] at this
    exact this
  refine ⟨?_, ?_⟩
  · intro n (a : C.Hom x x) ha hda
    dsimp only [EndDGA] at ha hda
    let b := C.comp (C.comp f a) g
    let h := C.neg (C.comp (C.comp f (C.eps a)) hx)
    have hb_deg : C.isDeg n b := by
      have h1 := C.isDeg_comp 0 n f a hf_deg ha
      have h2 := C.isDeg_comp (0 + n) 0 (C.comp f a) g h1 hg_deg
      have heq : (0 : Int) + n + 0 = n := by omega
      rw [heq] at h2; exact h2
    have hb_d : C.d b = C.zero := by
      dsimp only [b]
      rw [C.d_comp, C.d_comp, hf_d, hda, hg_d, cat_zero_comp, cat_comp_zero, cat_comp_zero,
          C.zero_add, cat_zero_comp, C.zero_add]
    have hh_deg : C.isDeg (n - 1) h := by
      have h1 := C.isDeg_comp 0 n f (C.eps a) hf_deg (cat_isDeg_eps_self C n a ha)
      have h2 := C.isDeg_comp (0 + n) (-1) _ hx h1 hhx_deg
      have heq : (0 : Int) + n + (-1) = n - 1 := by omega
      rw [heq] at h2
      exact C.isDeg_neg (n - 1) _ h2
    have hdh : C.d h = C.add (C.comp f a) (C.neg (C.comp b f)) := by
      dsimp only [h, b]
      have hdea : C.d (C.eps a) = C.zero := by rw [cat_d_eps, hda, cat_eps_zero, cat_neg_zero]
      rw [cat_d_neg, C.d_comp, C.d_comp, hf_d, hdea, cat_zero_comp, cat_comp_zero, C.zero_add,
          cat_zero_comp, C.zero_add, C.eps_comp, hef, C.eps_eps, ← hhx_d,
          C.comp_add_right, cat_comp_neg, C.comp_id, cat_neg_add_dist, cat_neg_neg,
          C.add_comm, C.comp_assoc (C.comp f a) g f]
    refine ⟨(a, b, h), C.zero, ⟨ha, hb_deg, hh_deg⟩, ?_, C.isDeg_zero (n - 1), ?_⟩
    · refine Prod.ext hda (Prod.ext hb_d ?_)
      dsimp only [PullbackDGA]
      rw [hdh, C.add_neg]
    · dsimp only [PullbackDGA.proj1, DGAlgebra.sub, EndDGA]
      rw [C.add_neg, cat_d_zero]
  · intro n p hp hdp ⟨(a' : C.Hom x x), ha', ha_eq⟩
    rcases p with ⟨a, b, h⟩
    rcases hp with ⟨ha, hb, hh⟩
    dsimp only [PullbackDGA.proj1, EndDGA] at ha' ha_eq
    have hdb : C.d b = C.zero := congrArg (fun q => q.2.1) hdp
    have hdh_raw : C.add (C.add (C.comp f a) (C.neg (C.comp b f))) (C.neg (C.d h)) = C.zero :=
      congrArg (fun q => q.2.2) hdp
    let h' := C.add h (C.neg (C.comp f a'))
    have hh'_deg : C.isDeg (n - 1) h' := by
      have h1 := C.isDeg_comp 0 (n - 1) f a' hf_deg ha'
      have heq : (0 : Int) + (n - 1) = n - 1 := by omega
      rw [heq] at h1
      exact C.isDeg_add (n - 1) _ _ hh (C.isDeg_neg (n - 1) _ h1)
    have hdh' : C.d h' = C.neg (C.comp b f) := by
      have hdh : C.d h = C.add (C.comp f a) (C.neg (C.comp b f)) :=
        (cat_eq_of_sub_eq_zero C hdh_raw).symm
      dsimp only [h']
      rw [C.d_add, hdh, cat_d_neg, C.d_comp, hf_d, hef, cat_zero_comp, C.zero_add, ← ha_eq]
      rw [C.add_comm (C.comp f a) (C.neg (C.comp b f)), C.add_assoc, C.add_neg, cat_add_zero]
    let z := C.add (C.comp hy f) (C.neg (C.comp f hx))
    have hz_deg : C.isDeg (-1) z := by
      have h1 := C.isDeg_comp (-1) 0 hy f hhy_deg hf_deg
      have h2 := C.isDeg_comp 0 (-1) f hx hf_deg hhx_deg
      have e1 : (-1 : Int) + 0 = -1 := by omega
      have e2 : (0 : Int) + (-1) = -1 := by omega
      rw [e1] at h1; rw [e2] at h2
      exact C.isDeg_add (-1) _ _ h1 (C.isDeg_neg (-1) _ h2)
    have hz_d : C.d z = C.zero := by
      dsimp only [z]
      rw [C.d_add, C.d_comp, hf_d, cat_comp_zero, cat_add_zero,
          cat_d_neg, C.d_comp, hf_d, hef, cat_zero_comp, C.zero_add,
          ← hhy_d, ← hhx_d, C.comp_add_left, C.comp_add_right,
          cat_neg_comp, cat_comp_neg, C.id_comp, C.comp_id,
          C.comp_assoc f g f, C.add_neg]
    have hdeb : C.d (C.eps b) = C.zero := by rw [cat_d_eps, hdb, cat_eps_zero, cat_neg_zero]
    have hdez : C.d (C.eps z) = C.zero := by rw [cat_d_eps, hz_d, cat_eps_zero, cat_neg_zero]
    let b1 := C.add (C.add (C.neg (C.comp h' g)) (C.neg (C.comp (C.eps b) hy)))
      (C.comp (C.comp (C.eps b) z) g)
    have hb1_deg : C.isDeg (n - 1) b1 := by
      have h1 := C.isDeg_comp (n - 1) 0 h' g hh'_deg hg_deg
      have h2 := C.isDeg_comp n (-1) (C.eps b) hy (cat_isDeg_eps_self C n b hb) hhy_deg
      have h3 := C.isDeg_comp n (-1) (C.eps b) z (cat_isDeg_eps_self C n b hb) hz_deg
      have h4 := C.isDeg_comp (n + (-1)) 0 _ g h3 hg_deg
      have e1 : n - 1 + 0 = n - 1 := by omega
      have e2 : n + (-1) = n - 1 := by omega
      have e3 : n + (-1) + 0 = n - 1 := by omega
      rw [e1] at h1; rw [e2] at h2; rw [e3] at h4
      exact C.isDeg_add (n - 1) _ _ (C.isDeg_add (n - 1) _ _ (C.isDeg_neg _ _ h1) (C.isDeg_neg _ _ h2)) h4
    have hdb1 : C.d b1 = b := by
      dsimp only [b1]
      rw [C.d_add, C.d_add, cat_d_neg, C.d_comp, hdh', hg_d, cat_comp_zero, cat_add_zero,
          cat_neg_comp, cat_neg_neg,
          cat_d_neg, C.d_comp, hdeb, C.eps_eps, cat_zero_comp, C.zero_add,
          C.d_comp, C.d_comp, hdeb, hz_d, hg_d, cat_zero_comp, cat_comp_zero, C.zero_add,
          cat_zero_comp, cat_comp_zero, C.zero_add, cat_add_zero]
      rw [← hhy_d, C.comp_add_right, cat_comp_neg, C.comp_id,
          cat_neg_add_dist, cat_neg_neg, C.comp_assoc b f g,
          ← C.add_assoc, C.add_neg, C.zero_add]
    let h1 := C.add (C.comp (C.eps h') hx) (C.neg (C.comp (C.comp b (C.eps z)) hx))
    have hh1_deg : C.isDeg (n - 1 - 1) h1 := by
      have h_a := C.isDeg_comp (n - 1) (-1) (C.eps h') hx (cat_isDeg_eps_self C (n - 1) h' hh'_deg) hhx_deg
      have h_b := C.isDeg_comp n (-1) b (C.eps z) hb (cat_isDeg_eps_self C (-1) z hz_deg)
      have h_c := C.isDeg_comp (n + (-1)) (-1) _ hx h_b hhx_deg
      have e1 : n - 1 + (-1) = n - 1 - 1 := by omega
      have e2 : n + (-1) + (-1) = n - 1 - 1 := by omega
      rw [e1] at h_a; rw [e2] at h_c
      exact C.isDeg_add (n - 1 - 1) _ _ h_a (C.isDeg_neg _ _ h_c)
    have hdh1 : C.d h1 = C.add (C.neg h') (C.neg (C.comp b1 f)) := by
      have hdeh' : C.d (C.eps h') = C.comp (C.eps b) f := by
        rw [cat_d_eps, hdh', cat_eps_neg, cat_neg_neg, C.eps_comp, hef]
      dsimp only [h1]
      rw [C.d_add, C.d_comp, hdeh', C.eps_eps,
          cat_d_neg, C.d_comp, C.d_comp, hdb, hdez, cat_zero_comp, cat_comp_zero, C.zero_add,
          cat_zero_comp, C.zero_add, C.eps_comp, C.eps_eps]
      have hb1f : C.comp b1 f =
          C.add (C.add (C.neg (C.comp h' (C.comp g f))) (C.neg (C.comp (C.eps b) (C.comp hy f))))
            (C.comp (C.comp (C.eps b) z) (C.comp g f)) := by
        dsimp only [b1]
        rw [C.comp_add_left, C.comp_add_left, cat_neg_comp, cat_neg_comp,
            C.comp_assoc h' g f, C.comp_assoc (C.eps b) hy f, C.comp_assoc (C.comp (C.eps b) z) g f]
      have hneg_b1f : C.neg (C.comp b1 f) =
          C.add (C.add (C.add (C.comp h' (C.d hx)) h') (C.comp (C.eps b) (C.comp hy f)))
            (C.add (C.neg (C.comp (C.comp (C.eps b) z) (C.d hx))) (C.neg (C.comp (C.eps b) z))) := by
        rw [hb1f, hgf_eq, C.comp_add_right h', C.comp_id,
            C.comp_add_right (C.comp (C.eps b) z), C.comp_id,
            cat_neg_add_dist, cat_neg_add_dist, cat_neg_neg, cat_neg_neg, cat_neg_add_dist]
      rw [hneg_b1f]
      have hebz : C.comp (C.eps b) z =
          C.add (C.comp (C.eps b) (C.comp hy f)) (C.neg (C.comp (C.eps b) (C.comp f hx))) := by
        dsimp only [z]
        rw [C.comp_add_right, cat_comp_neg]
      have hrhs1 : C.add (C.neg h') (C.add (C.add (C.comp h' (C.d hx)) h')
          (C.comp (C.eps b) (C.comp hy f))) =
          C.add (C.comp h' (C.d hx)) (C.comp (C.eps b) (C.comp hy f)) := by
        rw [C.add_comm (C.comp h' (C.d hx)) h', ← C.add_assoc, ← C.add_assoc,
            cat_neg_add, C.zero_add]
      rw [← C.add_assoc (C.neg h'), hrhs1]
      rw [hebz, cat_neg_add_dist, cat_neg_neg, C.comp_assoc (C.eps b) f hx]
      have hrearr : ∀ (A1 B1 C1 D1 : C.Hom x y),
          C.add (C.add A1 B1) C1 =
          C.add (C.add B1 D1) (C.add C1 (C.add (C.neg D1) A1)) := by
        intro A1 B1 C1 D1
        calc C.add (C.add A1 B1) C1
            = C.add (C.add B1 A1) C1 := by rw [C.add_comm A1 B1]
          _ = C.add (C.add B1 C1) A1 := by rw [C.add_assoc, C.add_comm A1 C1, ← C.add_assoc]
          _ = C.add (C.add B1 C1) (C.add (C.add D1 (C.neg D1)) A1) := by rw [C.add_neg, C.zero_add]
          _ = C.add (C.add B1 C1) (C.add D1 (C.add (C.neg D1) A1)) := by rw [C.add_assoc D1]
          _ = C.add (C.add B1 D1) (C.add C1 (C.add (C.neg D1) A1)) := by rw [cat_add_four]
      exact hrearr _ _ _ _
    refine ⟨(a', b1, h1), ⟨ha', hb1_deg, hh1_deg⟩, Prod.ext ha_eq (Prod.ext hdb1.symm ?_)⟩
    dsimp only [PullbackDGA]
    rw [hdh1, cat_neg_add_dist, cat_neg_neg, cat_neg_neg]
    dsimp only [h']
    rw [C.add_comm (C.comp f a') (C.neg (C.comp b1 f)),
        C.add_assoc (C.neg (C.comp b1 f)) (C.comp f a'),
        C.add_comm (C.comp f a') (C.add (C.add h (C.neg (C.comp f a'))) (C.comp b1 f))]
    rw [C.add_assoc (C.add h (C.neg (C.comp f a'))) (C.comp b1 f) (C.comp f a'),
        C.add_comm (C.comp b1 f) (C.comp f a'),
        ← C.add_assoc (C.add h (C.neg (C.comp f a'))) (C.comp f a') (C.comp b1 f),
        C.add_assoc h (C.neg (C.comp f a')) (C.comp f a'), cat_neg_add, cat_add_zero]
    rw [C.add_comm h (C.comp b1 f), ← C.add_assoc, cat_neg_add, C.zero_add]

private lemma pullback_proj2_qiso (C : DGCategory.{1, 0}) (x y : C.Obj)
    (f : C.Hom x y) (g : C.Hom y x) (hx : C.Hom x x) (hy : C.Hom y y)
    (hf_deg : C.isDeg 0 f) (hf_d : C.d f = C.zero)
    (hg_deg : C.isDeg 0 g) (hg_d : C.d g = C.zero)
    (hhx_deg : C.isDeg (-1) hx)
    (hhx_d : C.add (C.comp g f) (C.neg (C.id x)) = C.d hx)
    (hhy_deg : C.isDeg (-1) hy)
    (hhy_d : C.add (C.comp f g) (C.neg (C.id y)) = C.d hy) :
    IsQuasiIso (PullbackDGA.proj2 C x y f hf_deg hf_d) := by
  have hef : C.eps f = f := by have := C.isDeg_eps 0 f hf_deg; simpa using this
  have heg : C.eps g = g := by have := C.isDeg_eps 0 g hg_deg; simpa using this
  have hehy : C.eps hy = C.neg hy := by
    have h := C.isDeg_eps (-1) hy hhy_deg
    have hm : ¬ ((-1 : Int) % 2 = 0) := by omega
    simp only [hm, ite_false] at h
    exact h
  have hfg_eq : C.comp f g = C.add (C.d hy) (C.id y) := by
    have := congrArg (fun z => C.add z (C.id y)) hhy_d
    rw [C.add_assoc, cat_neg_add, cat_add_zero] at this
    exact this
  refine ⟨?_, ?_⟩
  · intro n (b : C.Hom y y) hb hdb
    dsimp only [EndDGA] at hb hdb
    let a := C.comp (C.comp g b) f
    let h := C.comp hy (C.comp b f)
    have ha_deg : C.isDeg n a := by
      have h1 := C.isDeg_comp 0 n g b hg_deg hb
      have h2 := C.isDeg_comp (0 + n) 0 (C.comp g b) f h1 hf_deg
      have heq : (0 : Int) + n + 0 = n := by omega
      rw [heq] at h2; exact h2
    have ha_d : C.d a = C.zero := by
      dsimp only [a]
      rw [C.d_comp, C.d_comp, hg_d, hdb, hf_d, cat_zero_comp, cat_comp_zero, cat_comp_zero,
          C.zero_add, cat_zero_comp, C.zero_add]
    have hh_deg : C.isDeg (n - 1) h := by
      have h1 := C.isDeg_comp n 0 b f hb hf_deg
      have h2 := C.isDeg_comp (-1) (n + 0) hy (C.comp b f) hhy_deg h1
      have heq : (-1 : Int) + (n + 0) = n - 1 := by omega
      rw [heq] at h2; exact h2
    have hdh : C.d h = C.add (C.comp f a) (C.neg (C.comp b f)) := by
      dsimp only [h, a]
      rw [C.d_comp, C.d_comp, hdb, hf_d, cat_zero_comp, cat_comp_zero, C.zero_add,
          cat_comp_zero, cat_add_zero, ← hhy_d, C.comp_add_left, cat_neg_comp, C.id_comp,
          C.comp_assoc f g (C.comp b f), C.comp_assoc g b f]
    refine ⟨(a, b, h), C.zero, ⟨ha_deg, hb, hh_deg⟩, ?_, C.isDeg_zero (n - 1), ?_⟩
    · refine Prod.ext ha_d (Prod.ext hdb ?_)
      dsimp only [PullbackDGA]
      rw [hdh, C.add_neg]
    · dsimp only [PullbackDGA.proj2, DGAlgebra.sub, EndDGA]
      rw [C.add_neg, cat_d_zero]
  · intro n p hp hdp ⟨(b' : C.Hom y y), hb', hb_eq⟩
    rcases p with ⟨a, b, h⟩
    rcases hp with ⟨ha, hb, hh⟩
    dsimp only [PullbackDGA.proj2, EndDGA] at hb' hb_eq
    have hda : C.d a = C.zero := congrArg Prod.fst hdp
    have hdh_raw : C.add (C.add (C.comp f a) (C.neg (C.comp b f))) (C.neg (C.d h)) = C.zero :=
      congrArg (fun q => q.2.2) hdp
    let h' := C.add h (C.comp b' f)
    have hh'_deg : C.isDeg (n - 1) h' := by
      have h1 := C.isDeg_comp (n - 1) 0 b' f hb' hf_deg
      have heq : n - 1 + 0 = n - 1 := by omega
      rw [heq] at h1
      exact C.isDeg_add (n - 1) _ _ hh h1
    have hdh' : C.d h' = C.comp f a := by
      have hdh : C.d h = C.add (C.comp f a) (C.neg (C.comp b f)) :=
        (cat_eq_of_sub_eq_zero C hdh_raw).symm
      dsimp only [h']
      rw [C.d_add, hdh, C.d_comp, hf_d, cat_comp_zero, cat_add_zero, ← hb_eq,
          C.add_assoc, cat_neg_add, cat_add_zero]
    let z := C.add (C.comp hy f) (C.neg (C.comp f hx))
    have hz_deg : C.isDeg (-1) z := by
      have h1 := C.isDeg_comp (-1) 0 hy f hhy_deg hf_deg
      have h2 := C.isDeg_comp 0 (-1) f hx hf_deg hhx_deg
      have e1 : (-1 : Int) + 0 = -1 := by omega
      have e2 : (0 : Int) + (-1) = -1 := by omega
      rw [e1] at h1; rw [e2] at h2
      exact C.isDeg_add (-1) _ _ h1 (C.isDeg_neg (-1) _ h2)
    have hz_d : C.d z = C.zero := by
      dsimp only [z]
      rw [C.d_add, C.d_comp, hf_d, cat_comp_zero, cat_add_zero,
          cat_d_neg, C.d_comp, hf_d, hef, cat_zero_comp, C.zero_add,
          ← hhy_d, ← hhx_d, C.comp_add_left, C.comp_add_right,
          cat_neg_comp, cat_comp_neg, C.id_comp, C.comp_id,
          C.comp_assoc f g f, C.add_neg]
    let a1 := C.add (C.add (C.comp g h') (C.neg (C.comp hx a)))
      (C.neg (C.comp (C.comp g z) a))
    have ha1_deg : C.isDeg (n - 1) a1 := by
      have h1 := C.isDeg_comp 0 (n - 1) g h' hg_deg hh'_deg
      have h2 := C.isDeg_comp (-1) n hx a hhx_deg ha
      have h3 := C.isDeg_comp 0 (-1) g z hg_deg hz_deg
      have h4 := C.isDeg_comp (0 + (-1)) n _ a h3 ha
      have e1 : (0 : Int) + (n - 1) = n - 1 := by omega
      have e2 : (-1 : Int) + n = n - 1 := by omega
      have e3 : (0 : Int) + (-1) + n = n - 1 := by omega
      rw [e1] at h1; rw [e2] at h2; rw [e3] at h4
      exact C.isDeg_add (n - 1) _ _ (C.isDeg_add (n - 1) _ _ h1 (C.isDeg_neg _ _ h2))
        (C.isDeg_neg _ _ h4)
    have hda1 : C.d a1 = a := by
      dsimp only [a1]
      rw [C.d_add, C.d_add, C.d_comp, hg_d, heg, hdh', cat_zero_comp, C.zero_add,
          cat_d_neg, C.d_comp, hda, cat_comp_zero, cat_add_zero,
          cat_d_neg, C.d_comp, C.d_comp, hg_d, hz_d, hda, cat_zero_comp, cat_comp_zero,
          C.zero_add, cat_zero_comp, cat_comp_zero, C.zero_add, cat_neg_zero, cat_add_zero]
      rw [← hhx_d, C.comp_add_left, cat_neg_comp, C.id_comp,
          cat_neg_add_dist, cat_neg_neg, ← C.comp_assoc g f a,
          ← C.add_assoc, C.add_neg, C.zero_add]
    let h1 := C.add (C.comp hy h') (C.neg (C.comp hy (C.comp z a)))
    have hh1_deg : C.isDeg (n - 1 - 1) h1 := by
      have h_a := C.isDeg_comp (-1) (n - 1) hy h' hhy_deg hh'_deg
      have h_b := C.isDeg_comp (-1) n z a hz_deg ha
      have h_c := C.isDeg_comp (-1) ((-1) + n) hy _ hhy_deg h_b
      have e1 : (-1 : Int) + (n - 1) = n - 1 - 1 := by omega
      have e2 : (-1 : Int) + ((-1 : Int) + n) = n - 1 - 1 := by omega
      rw [e1] at h_a; rw [e2] at h_c
      exact C.isDeg_add (n - 1 - 1) _ _ h_a (C.isDeg_neg _ _ h_c)
    have hdh1 : C.d h1 = C.add (C.comp f a1) (C.neg h') := by
      dsimp only [h1]
      rw [C.d_add, C.d_comp, hehy, hdh', cat_neg_comp,
          cat_d_neg, C.d_comp, C.d_comp, hz_d, hda, cat_zero_comp, cat_comp_zero, C.zero_add,
          cat_comp_zero, cat_add_zero]
      have hfa1 : C.comp f a1 =
          C.add (C.add (C.comp (C.comp f g) h') (C.neg (C.comp (C.comp f hx) a)))
            (C.neg (C.comp (C.comp f g) (C.comp z a))) := by
        dsimp only [a1]
        rw [C.comp_add_right, C.comp_add_right, cat_comp_neg, cat_comp_neg,
            C.comp_assoc f g h', C.comp_assoc f hx a, C.comp_assoc g z a,
            C.comp_assoc f g (C.comp z a)]
      rw [hfa1, hfg_eq]
      rw [C.comp_add_left (C.d hy) (C.id y) h', C.id_comp,
          C.comp_add_left (C.d hy) (C.id y) (C.comp z a), C.id_comp,
          cat_neg_add_dist]
      have hza' : C.neg (C.comp z a) =
          C.add (C.neg (C.comp hy (C.comp f a))) (C.comp (C.comp f hx) a) := by
        dsimp only [z]
        rw [C.comp_add_left, cat_neg_comp, C.comp_assoc hy f a, cat_neg_add_dist, cat_neg_neg]
      rw [hza']
      have hrearr : ∀ (A1 B1 C1 D1 H : C.Hom x y),
          C.add (C.add A1 B1) C1 =
          C.add (C.add (C.add (C.add A1 H) (C.neg D1)) (C.add C1 (C.add B1 D1))) (C.neg H) := by
        intro A1 B1 C1 D1 H
        calc C.add (C.add A1 B1) C1
            = C.add (C.add A1 C1) B1 := by rw [C.add_assoc, C.add_comm B1 C1, ← C.add_assoc]
          _ = C.add (C.add (C.add A1 (C.add (C.neg D1) D1)) C1) B1 := by
                rw [cat_neg_add, cat_add_zero]
          _ = C.add (C.add (C.add (C.add A1 (C.neg D1)) D1) C1) B1 := by
                rw [C.add_assoc A1 (C.neg D1) D1]
          _ = C.add (C.add (C.add A1 (C.neg D1)) (C.add C1 (C.add B1 D1))) C.zero := by
                rw [cat_add_zero, C.add_assoc (C.add A1 (C.neg D1)) D1 C1,
                    C.add_comm D1 C1, C.add_assoc (C.add A1 (C.neg D1)) (C.add C1 D1) B1,
                    C.add_assoc C1 D1 B1, C.add_comm D1 B1]
          _ = C.add (C.add (C.add (C.add A1 (C.neg D1)) (C.add C1 (C.add B1 D1))) H) (C.neg H) := by
                rw [C.add_assoc (C.add (C.add A1 (C.neg D1)) (C.add C1 (C.add B1 D1))) H (C.neg H), C.add_neg]
          _ = C.add (C.add (C.add (C.add A1 H) (C.neg D1)) (C.add C1 (C.add B1 D1))) (C.neg H) := by
                congr 1
                rw [C.add_comm (C.add (C.add A1 (C.neg D1)) (C.add C1 (C.add B1 D1))) H,
                    ← C.add_assoc, C.add_comm H (C.add A1 (C.neg D1)),
                    C.add_assoc A1 (C.neg D1) H, C.add_comm (C.neg D1) H,
                    ← C.add_assoc A1 H (C.neg D1)]
      exact hrearr _ _ _ _ _
    refine ⟨(a1, b', h1), ⟨ha1_deg, hb', hh1_deg⟩, Prod.ext hda1.symm (Prod.ext hb_eq ?_)⟩
    dsimp only [PullbackDGA]
    rw [hdh1, cat_neg_add_dist, cat_neg_neg]
    dsimp only [h']
    rw [C.add_comm (C.comp f a1) (C.neg (C.comp b' f)),
        C.add_assoc (C.neg (C.comp b' f)) (C.comp f a1),
        ← C.add_assoc (C.comp f a1) (C.neg (C.comp f a1)),
        C.add_neg, C.zero_add,
        ← C.add_assoc, C.add_comm (C.neg (C.comp b' f)) h,
        C.add_assoc h (C.neg (C.comp b' f)) (C.comp b' f),
        cat_neg_add, cat_add_zero]

private lemma part2 : ∀ A B, Cond3 A B → Cond2 A B := by
  intro A B ⟨C, x, y, ⟨f, g, hx, hy, hf_deg, hf_d, hg_deg, hg_d, hhx_deg, hhx_d, hhy_deg, hhy_d⟩,
    ⟨isoA⟩, ⟨isoB⟩⟩
  let D := PullbackDGA C x y f hf_deg hf_d
  let u0 := PullbackDGA.proj1 C x y f hf_deg hf_d
  let v0 := PullbackDGA.proj2 C x y f hf_deg hf_d
  have hu0 : IsQuasiIso u0 :=
    pullback_proj1_qiso C x y f g hx hy hf_deg hf_d hg_deg hg_d hhx_deg hhx_d hhy_deg hhy_d
  have hv0 : IsQuasiIso v0 :=
    pullback_proj2_qiso C x y f g hx hy hf_deg hf_d hg_deg hg_d hhx_deg hhx_d hhy_deg hhy_d
  exact ⟨D, compDGAHom isoA.invHom u0, compDGAHom isoB.invHom v0,
    isQuasiIso_comp_iso_inv u0 hu0 isoA, isQuasiIso_comp_iso_inv v0 hv0 isoB⟩

/-! ### Part 3: Cond1 A B ∧ ¬ Cond3 A B -/

private def Z_DGA : DGAlgebra where
  carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  d _ := 0
  eps a := a
  isDeg n a := n = 0 ∨ a = 0
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg a := by change a + -a = 0; omega
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  d_add _ _ := rfl
  d_d _ := rfl
  d_mul a b := by change 0 = 0 * b + a * 0; omega
  eps_add _ _ := rfl
  eps_mul _ _ := rfl
  eps_eps _ := rfl
  eps_d _ := rfl
  isDeg_zero _ := Or.inr rfl
  isDeg_one := Or.inl rfl
  isDeg_add n a b ha hb := by
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  isDeg_neg n a ha := by
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  isDeg_mul p q a b ha hb := by
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Int.mul_zero a)
    · exact Or.inr (Int.zero_mul b)
  isDeg_d _ _ _ := Or.inr rfl
  isDeg_eps n a ha := by
    rcases ha with rfl | rfl
    · rfl
    · split <;> rfl
  isDeg_disjoint p q a hpq hp hq := by
    rcases hp with rfl | rfl
    · rcases hq with hq0 | rfl
      · exact False.elim (hpq hq0.symm)
      · rfl
    · rfl

private def B3_DGA : DGAlgebra where
  carrier := Int × Int × Int
  zero := (0, 0, 0)
  one := (1, 0, 0)
  add a b := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  neg a := (-a.1, -a.2.1, -a.2.2)
  mul a b := (a.1 * b.1, a.1 * b.2.1 + a.2.1 * b.1, a.1 * b.2.2 + a.2.2 * b.1)
  d a := (0, 0, a.2.1)
  eps a := (a.1, -a.2.1, a.2.2)
  isDeg n a :=
    (n = 0 ∧ a.2.1 = 0 ∧ a.2.2 = 0) ∨
    (n = 1 ∧ a.1 = 0 ∧ a.2.2 = 0) ∨
    (n = 2 ∧ a.1 = 0 ∧ a.2.1 = 0) ∨
    (a.1 = 0 ∧ a.2.1 = 0 ∧ a.2.2 = 0)
  add_assoc a b c := by
    refine Prod.ext (Int.add_assoc _ _ _) (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))
  add_comm a b := by
    refine Prod.ext (Int.add_comm _ _) (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))
  zero_add a := by
    refine Prod.ext (Int.zero_add _) (Prod.ext (Int.zero_add _) (Int.zero_add _))
  add_neg a := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  mul_assoc a b c := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> grind
  one_mul a := by
    rcases a with ⟨a0, a1, a2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  mul_one a := by
    rcases a with ⟨a0, a1, a2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  left_distrib a b c := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> grind
  right_distrib a b c := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> grind
  d_add a b := by
    refine Prod.ext rfl (Prod.ext rfl rfl)
  d_d _ := rfl
  d_mul a b := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> grind
  eps_add a b := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    refine Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  eps_mul a b := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    refine Prod.ext rfl (Prod.ext (by grind) rfl)
  eps_eps a := by
    rcases a with ⟨a0, a1, a2⟩
    refine Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  eps_d a := by
    rcases a with ⟨a0, a1, a2⟩
    refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  isDeg_zero _ := Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  isDeg_one := Or.inl ⟨rfl, rfl, rfl⟩
  isDeg_add n a b ha hb := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    dsimp only at ha hb ⊢
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hb with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp_all
  isDeg_neg n a ha := by
    rcases a with ⟨a0, a1, a2⟩
    dsimp only at ha ⊢
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  isDeg_mul p q a b ha hb := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    dsimp only at ha hb ⊢
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp
  isDeg_d n a ha := by
    rcases a with ⟨a0, a1, a2⟩
    dsimp only at ha ⊢
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  isDeg_eps n a ha := by
    rcases a with ⟨a0, a1, a2⟩
    dsimp only at ha ⊢
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp
    · simp
    · simp
    · split <;> simp
  isDeg_disjoint p q a hpq hp hq := by
    rcases a with ⟨a0, a1, a2⟩
    dsimp only at hp hq ⊢
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hq with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
    | exact False.elim (hpq h.symm)
    | exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private def iota_Z_B3 : DGAHom Z_DGA B3_DGA where
  toFun n := (n, 0, 0)
  map_one := rfl
  map_add _ _ := rfl
  map_mul a b := by
    dsimp only [Z_DGA, B3_DGA]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  map_d _ := rfl
  map_eps _ := rfl
  map_deg n a ha := by
    rcases ha with rfl | rfl
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

private lemma part3 : ∃ A B, Cond1 A B ∧ ¬ Cond3 A B := by
  refine ⟨Z_DGA, B3_DGA, ?_, ?_⟩
  · refine ⟨iota_Z_B3, ?_, ?_⟩
    · intro n y hy hdy
      rcases y with ⟨y0, y1, y2⟩
      dsimp only [B3_DGA] at hy hdy
      have hy1 : y1 = 0 := congrArg (fun p => p.2.2) hdy
      subst hy1
      rcases hy with ⟨rfl, _, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, _, rfl⟩
      · refine ⟨y0, (0, 0, 0), Or.inl rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), ?_⟩
        dsimp only [iota_Z_B3, DGAlgebra.sub, B3_DGA]
        refine Prod.ext (by omega) (Prod.ext rfl rfl)
      · refine ⟨Z_DGA.zero, (0, 0, 0), Or.inr rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), rfl⟩
      · refine ⟨Z_DGA.zero, (0, -y2, 0), Or.inr rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩
        dsimp only [iota_Z_B3, DGAlgebra.sub, B3_DGA]
        refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
      · refine ⟨Z_DGA.zero, (0, 0, 0), Or.inr rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), rfl⟩
    · intro n x hx _ ⟨b, hb, hxb⟩
      rcases b with ⟨b0, b1, b2⟩
      dsimp only [iota_Z_B3, B3_DGA] at hxb
      have hx0 : x = Z_DGA.zero := congrArg Prod.fst hxb
      subst hx0
      exact ⟨Z_DGA.zero, Or.inr rfl, rfl⟩
  · rintro ⟨C, x, y, ⟨f, g, hx, hy, hf_deg, _, hg_deg, _, hhx_deg, hhx_d, hhy_deg, hhy_d⟩,
      ⟨isoA⟩, ⟨isoB⟩⟩
    have hhx0 : hx = C.zero := by
      have h1 := isoA.invHom.map_deg (-1) hx hhx_deg
      dsimp only [Z_DGA] at h1
      have h2 : isoA.invHom.toFun hx = Z_DGA.zero := by
        rcases h1 with h | h
        · omega
        · exact h
      rw [← isoA.right_inv hx, h2]
      exact dgaHom_map_zero isoA.toHom
    have hhy0 : hy = C.zero := by
      have h1 := isoB.invHom.map_deg (-1) hy hhy_deg
      dsimp only [B3_DGA] at h1
      have h2 : isoB.invHom.toFun hy = B3_DGA.zero := by
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h0, h1, h2⟩
        · omega
        · omega
        · omega
        · exact Prod.ext h0 (Prod.ext h1 h2)
      rw [← isoB.right_inv hy, h2]
      exact dgaHom_map_zero isoB.toHom
    rw [hhx0, cat_d_zero] at hhx_d
    rw [hhy0, cat_d_zero] at hhy_d
    have hgf : C.comp g f = C.id x := cat_eq_of_sub_eq_zero C hhx_d
    have hfg : C.comp f g = C.id y := cat_eq_of_sub_eq_zero C hhy_d
    let b : B3_DGA.carrier := (0, 1, 0)
    have hb_deg : B3_DGA.isDeg 1 b := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    let b' : C.Hom y y := isoB.toHom.toFun b
    have hb'_deg : C.isDeg 1 b' := isoB.toHom.map_deg 1 b hb_deg
    let a' : C.Hom x x := C.comp g (C.comp b' f)
    have ha'_deg : C.isDeg 1 a' := by
      have h1 := C.isDeg_comp 1 0 b' f hb'_deg hf_deg
      have h2 := C.isDeg_comp 0 (1 + 0) g (C.comp b' f) hg_deg h1
      have heq : (0 : Int) + (1 + 0) = 1 := by omega
      rw [heq] at h2; exact h2
    have ha'0 : a' = C.zero := by
      have h1 := isoA.invHom.map_deg 1 a' ha'_deg
      dsimp only [Z_DGA] at h1
      have h2 : isoA.invHom.toFun a' = Z_DGA.zero := by
        rcases h1 with h | h
        · omega
        · exact h
      rw [← isoA.right_inv a', h2]
      exact dgaHom_map_zero isoA.toHom
    have hb'0 : b' = C.zero := by
      calc b' = C.comp (C.id y) (C.comp b' (C.id y)) := by rw [C.comp_id, C.id_comp]
        _ = C.comp (C.comp f g) (C.comp b' (C.comp f g)) := by rw [hfg]
        _ = C.comp f (C.comp (C.comp g (C.comp b' f)) g) := by
              rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
        _ = C.comp f (C.comp a' g) := rfl
        _ = C.zero := by rw [ha'0, cat_zero_comp, cat_comp_zero]
    have hb0 : b = B3_DGA.zero := by
      calc b = isoB.invHom.toFun b' := (isoB.left_inv b).symm
        _ = isoB.invHom.toFun C.zero := by rw [hb'0]
        _ = B3_DGA.zero := dgaHom_map_zero isoB.invHom
    have hcontra : (1 : Int) = 0 := congrArg (fun p => p.2.1) hb0
    omega

/-! ### Part 4: Cond3 A B ∧ ¬ Cond1 A B -/

private def Zero_DGA : DGAlgebra where
  carrier := PUnit
  zero := PUnit.unit
  one := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  mul _ _ := PUnit.unit
  d _ := PUnit.unit
  eps _ := PUnit.unit
  isDeg _ _ := True
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  left_distrib _ _ _ := rfl
  right_distrib _ _ _ := rfl
  d_add _ _ := rfl
  d_d _ := rfl
  d_mul _ _ := rfl
  eps_add _ _ := rfl
  eps_mul _ _ := rfl
  eps_eps _ := rfl
  eps_d _ := rfl
  isDeg_zero _ := trivial
  isDeg_one := trivial
  isDeg_add _ _ _ _ _ := trivial
  isDeg_neg _ _ _ := trivial
  isDeg_mul _ _ _ _ _ _ := trivial
  isDeg_d _ _ _ := trivial
  isDeg_eps _ _ _ := by split <;> rfl
  isDeg_disjoint _ _ _ _ _ _ := rfl

private def Acyc_DGA : DGAlgebra where
  carrier := Int × Int
  zero := (0, 0)
  one := (1, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  mul a b := (a.1 * b.1, a.1 * b.2 + a.2 * b.1)
  d a := (a.2, 0)
  eps a := (a.1, -a.2)
  isDeg n a :=
    (n = 0 ∧ a.2 = 0) ∨
    (n = -1 ∧ a.1 = 0) ∨
    (a.1 = 0 ∧ a.2 = 0)
  add_assoc a b c := Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm a b := Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  zero_add a := Prod.ext (Int.zero_add _) (Int.zero_add _)
  add_neg a := Prod.ext (by omega) (by omega)
  mul_assoc a b c := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
    refine Prod.ext ?_ ?_ <;> dsimp only <;> grind
  one_mul a := by
    rcases a with ⟨a0, a1⟩
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  mul_one a := by
    rcases a with ⟨a0, a1⟩
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  left_distrib a b c := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
    refine Prod.ext ?_ ?_ <;> dsimp only <;> grind
  right_distrib a b c := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
    refine Prod.ext ?_ ?_ <;> dsimp only <;> grind
  d_add _ _ := rfl
  d_d _ := rfl
  d_mul a b := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
    refine Prod.ext ?_ ?_ <;> dsimp only <;> grind
  eps_add a b := Prod.ext rfl (by omega)
  eps_mul a b := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
    refine Prod.ext rfl (by grind)
  eps_eps a := Prod.ext rfl (by omega)
  eps_d a := Prod.ext (by omega) rfl
  isDeg_zero _ := Or.inr (Or.inr ⟨rfl, rfl⟩)
  isDeg_one := Or.inl ⟨rfl, rfl⟩
  isDeg_add n a b ha hb := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
    dsimp only at ha hb ⊢
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hb with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  isDeg_neg n a ha := by
    rcases a with ⟨a0, a1⟩
    dsimp only at ha ⊢
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  isDeg_mul p q a b ha hb := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
    dsimp only at ha hb ⊢
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  isDeg_d n a ha := by
    rcases a with ⟨a0, a1⟩
    dsimp only at ha ⊢
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  isDeg_eps n a ha := by
    rcases a with ⟨a0, a1⟩
    dsimp only at ha ⊢
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · simp
    · split <;> simp
  isDeg_disjoint p q a hpq hp hq := by
    rcases a with ⟨a0, a1⟩
    dsimp only at hp hq ⊢
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hq with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h1, h2⟩
    · exact False.elim (hpq h.symm)
    · exact Prod.ext h2 rfl
    · exact Prod.ext h1 rfl
    · exact Prod.ext rfl h2
    · exact False.elim (hpq h.symm)
    · exact Prod.ext rfl h2
    · rfl
    · rfl
    · rfl

private def TwoObjCat : DGCategory.{1, 0} where
  Obj := ULift.{1} Bool
  Hom x y := match x.down, y.down with
    | true, true => Acyc_DGA.carrier
    | _, _ => PUnit
  zero {x y} := match x, y with
    | ⟨true⟩, ⟨true⟩ => Acyc_DGA.zero
    | ⟨false⟩, ⟨false⟩ => PUnit.unit
    | ⟨false⟩, ⟨true⟩ => PUnit.unit
    | ⟨true⟩, ⟨false⟩ => PUnit.unit
  add {x y} := match x, y with
    | ⟨true⟩, ⟨true⟩ => Acyc_DGA.add
    | ⟨false⟩, ⟨false⟩ => fun _ _ => PUnit.unit
    | ⟨false⟩, ⟨true⟩ => fun _ _ => PUnit.unit
    | ⟨true⟩, ⟨false⟩ => fun _ _ => PUnit.unit
  neg {x y} := match x, y with
    | ⟨true⟩, ⟨true⟩ => Acyc_DGA.neg
    | ⟨false⟩, ⟨false⟩ => fun _ => PUnit.unit
    | ⟨false⟩, ⟨true⟩ => fun _ => PUnit.unit
    | ⟨true⟩, ⟨false⟩ => fun _ => PUnit.unit
  id x := match x with
    | ⟨true⟩ => Acyc_DGA.one
    | ⟨false⟩ => PUnit.unit
  comp {x y z} := match x, y, z with
    | ⟨true⟩, ⟨true⟩, ⟨true⟩ => Acyc_DGA.mul
    | ⟨true⟩, ⟨false⟩, ⟨true⟩ => fun _ _ => Acyc_DGA.zero
    | ⟨false⟩, ⟨false⟩, ⟨false⟩ => fun _ _ => PUnit.unit
    | ⟨false⟩, ⟨false⟩, ⟨true⟩ => fun _ _ => PUnit.unit
    | ⟨false⟩, ⟨true⟩, ⟨false⟩ => fun _ _ => PUnit.unit
    | ⟨false⟩, ⟨true⟩, ⟨true⟩ => fun _ _ => PUnit.unit
    | ⟨true⟩, ⟨false⟩, ⟨false⟩ => fun _ _ => PUnit.unit
    | ⟨true⟩, ⟨true⟩, ⟨false⟩ => fun _ _ => PUnit.unit
  d {x y} := match x, y with
    | ⟨true⟩, ⟨true⟩ => Acyc_DGA.d
    | ⟨false⟩, ⟨false⟩ => fun _ => PUnit.unit
    | ⟨false⟩, ⟨true⟩ => fun _ => PUnit.unit
    | ⟨true⟩, ⟨false⟩ => fun _ => PUnit.unit
  eps {x y} := match x, y with
    | ⟨true⟩, ⟨true⟩ => Acyc_DGA.eps
    | ⟨false⟩, ⟨false⟩ => fun _ => PUnit.unit
    | ⟨false⟩, ⟨true⟩ => fun _ => PUnit.unit
    | ⟨true⟩, ⟨false⟩ => fun _ => PUnit.unit
  isDeg {x y} n := match x, y with
    | ⟨true⟩, ⟨true⟩ => Acyc_DGA.isDeg n
    | ⟨false⟩, ⟨false⟩ => fun _ => True
    | ⟨false⟩, ⟨true⟩ => fun _ => True
    | ⟨true⟩, ⟨false⟩ => fun _ => True
  add_assoc {x y} := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.add_assoc | intros; rfl
  add_comm {x y} := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.add_comm | intros; rfl
  zero_add {x y} := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.zero_add | intros; rfl
  add_neg {x y} := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.add_neg | intros; rfl
  comp_assoc {w x y z} := by
    rcases w with ⟨_ | _⟩ <;> rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩
    all_goals try (intros; rfl)
    · intro h g f; dsimp only [Acyc_DGA]; refine Prod.ext (by omega) (by omega)
    · intro h g f; dsimp only [Acyc_DGA]; refine Prod.ext (by omega) (by omega)
    · intro h g f; exact Acyc_DGA.mul_assoc h g f
  id_comp {x y} := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.one_mul | intros; rfl
  comp_id {x y} := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.mul_one | intros; rfl
  comp_add_left {x y z} := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩
    all_goals try (intros; rfl)
    exact Acyc_DGA.right_distrib
  comp_add_right {x y z} := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩
    all_goals try (intros; rfl)
    exact Acyc_DGA.left_distrib
  d_add {x y} := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.d_add | intros; rfl
  d_d {x y} := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.d_d | intros; rfl
  d_comp {x y z} := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩
    all_goals try (intros; rfl)
    exact Acyc_DGA.d_mul
  eps_add {x y} := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.eps_add | intros; rfl
  eps_comp {x y z} := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩
    all_goals try (intros; rfl)
    exact Acyc_DGA.eps_mul
  eps_eps {x y} := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.eps_eps | intros; rfl
  eps_d {x y} := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.eps_d | intros; rfl
  isDeg_zero {x y} n := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.isDeg_zero n | trivial
  isDeg_id x := by rcases x with ⟨_ | _⟩ <;> first | exact Acyc_DGA.isDeg_one | trivial
  isDeg_add {x y} n := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.isDeg_add n | intros; trivial
  isDeg_neg {x y} n := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.isDeg_neg n | intros; trivial
  isDeg_comp {x y z} q p := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩
    all_goals try (intros; trivial)
    · intro _ _ _ _; exact Acyc_DGA.isDeg_zero (q + p)
    · exact Acyc_DGA.isDeg_mul q p
  isDeg_d {x y} n := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> first | exact Acyc_DGA.isDeg_d n | intros; trivial
  isDeg_eps {x y} n := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
    · intro _ _; split <;> rfl
    · intro _ _; split <;> rfl
    · intro _ _; split <;> rfl
    · exact Acyc_DGA.isDeg_eps n
  isDeg_disjoint {x y} p q := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
    · intros; rfl
    · intros; rfl
    · intros; rfl
    · exact Acyc_DGA.isDeg_disjoint p q

private lemma part4 : ∃ A B, Cond3 A B ∧ ¬ Cond1 A B := by
  refine ⟨Zero_DGA, Acyc_DGA, ?_, ?_⟩
  · refine ⟨TwoObjCat, ULift.up false, ULift.up true, ?_, ?_, ?_⟩
    · refine ⟨PUnit.unit, PUnit.unit, PUnit.unit, (0, -1),
        trivial, rfl, trivial, rfl, trivial, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
    · exact ⟨{
        toHom :=
          { toFun := id, map_one := rfl, map_add := fun _ _ => rfl,
            map_mul := fun _ _ => rfl, map_d := fun _ => rfl, map_eps := fun _ => rfl,
            map_deg := fun _ _ h => h }
        invHom :=
          { toFun := id, map_one := rfl, map_add := fun _ _ => rfl,
            map_mul := fun _ _ => rfl, map_d := fun _ => rfl, map_eps := fun _ => rfl,
            map_deg := fun _ _ h => h }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }⟩
    · exact ⟨{
        toHom :=
          { toFun := id, map_one := rfl, map_add := fun _ _ => rfl,
            map_mul := fun _ _ => rfl, map_d := fun _ => rfl, map_eps := fun _ => rfl,
            map_deg := fun _ _ h => h }
        invHom :=
          { toFun := id, map_one := rfl, map_add := fun _ _ => rfl,
            map_mul := fun _ _ => rfl, map_d := fun _ => rfl, map_eps := fun _ => rfl,
            map_deg := fun _ _ h => h }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }⟩
  · rintro ⟨f, _⟩
    have h0 : f.toFun Zero_DGA.zero = Acyc_DGA.zero := dgaHom_map_zero f
    have h1 : f.toFun Zero_DGA.one = Acyc_DGA.one := f.map_one
    have hEq : Acyc_DGA.zero = Acyc_DGA.one := by
      rw [← h0, ← h1]; rfl
    have hcontra : (0 : Int) = 1 := congrArg Prod.fst hEq
    omega

/-! ### Part 5: Cond4 Z (M_2(Z)) ∧ ¬ Cond2 Z (M_2(Z)) -/

private structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

private lemma mat2_ext {m1 m2 : Mat2}
    (ha : m1.a = m2.a) (hb : m1.b = m2.b) (hc : m1.c = m2.c) (hd : m1.d = m2.d) :
    m1 = m2 := by
  cases m1; cases m2; simp_all

private def Mat2.zero : Mat2 := ⟨0, 0, 0, 0⟩
private def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩
private def Mat2.add (x y : Mat2) : Mat2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
private def Mat2.neg (x : Mat2) : Mat2 := ⟨-x.a, -x.b, -x.c, -x.d⟩
private def Mat2.mul (x y : Mat2) : Mat2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

private def M2Z_DGA : DGAlgebra where
  carrier := Mat2
  zero := Mat2.zero
  one := Mat2.one
  add := Mat2.add
  neg := Mat2.neg
  mul := Mat2.mul
  d _ := Mat2.zero
  eps x := x
  isDeg n x := n = 0 ∨ x = Mat2.zero
  add_assoc x y z := mat2_ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
    (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm x y := mat2_ext (Int.add_comm _ _) (Int.add_comm _ _)
    (Int.add_comm _ _) (Int.add_comm _ _)
  zero_add x := mat2_ext (Int.zero_add _) (Int.zero_add _) (Int.zero_add _) (Int.zero_add _)
  add_neg x := by
    cases x; apply mat2_ext <;> dsimp only [Mat2.add, Mat2.neg, Mat2.zero] <;> omega
  mul_assoc x y z := by
    cases x; cases y; cases z
    apply mat2_ext <;> dsimp only [Mat2.mul] <;> grind
  one_mul x := by
    cases x; apply mat2_ext <;> dsimp only [Mat2.one, Mat2.mul] <;> omega
  mul_one x := by
    cases x; apply mat2_ext <;> dsimp only [Mat2.one, Mat2.mul] <;> omega
  left_distrib x y z := by
    cases x; cases y; cases z
    apply mat2_ext <;> dsimp only [Mat2.mul, Mat2.add] <;> grind
  right_distrib x y z := by
    cases x; cases y; cases z
    apply mat2_ext <;> dsimp only [Mat2.mul, Mat2.add] <;> grind
  d_add _ _ := rfl
  d_d _ := rfl
  d_mul a b := by
    cases a; cases b
    apply mat2_ext <;> dsimp only [Mat2.zero, Mat2.add, Mat2.mul] <;> omega
  eps_add _ _ := rfl
  eps_mul _ _ := rfl
  eps_eps _ := rfl
  eps_d _ := rfl
  isDeg_zero _ := Or.inr rfl
  isDeg_one := Or.inl rfl
  isDeg_add n x y hx hy := by
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  isDeg_neg n x hx := by
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  isDeg_mul p q x y hx hy := by
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · exact Or.inl rfl
      · right; cases x; apply mat2_ext <;> dsimp only [Mat2.mul, Mat2.zero] <;> omega
    · right; cases y; apply mat2_ext <;> dsimp only [Mat2.mul, Mat2.zero] <;> omega
  isDeg_d _ _ _ := Or.inr rfl
  isDeg_eps n x hx := by
    rcases hx with rfl | rfl
    · rfl
    · split <;> rfl
  isDeg_disjoint p q x hpq hp hq := by
    rcases hp with rfl | rfl
    · rcases hq with hq0 | rfl
      · exact False.elim (hpq hq0.symm)
      · rfl
    · rfl

private lemma not_cond2_Z_M2Z : ¬ Cond2 Z_DGA M2Z_DGA := by
  rintro ⟨C, u, v, hu, hv⟩
  let e12 : Mat2 := ⟨0, 1, 0, 0⟩
  let e21 : Mat2 := ⟨0, 0, 1, 0⟩
  rcases hv.1 0 e12 (Or.inl rfl) rfl with ⟨c1, b1, hc1_deg, hc1_d, _, hsub1⟩
  rcases hv.1 0 e21 (Or.inl rfl) rfl with ⟨c2, b2, hc2_deg, hc2_d, _, hsub2⟩
  dsimp only [DGAlgebra.sub, M2Z_DGA] at hsub1 hsub2
  have hv1 : v.toFun c1 = e12 := by
    apply mat2_ext
    · have := congrArg Mat2.a hsub1; dsimp only [Mat2.add, Mat2.neg, Mat2.zero, e12] at this ⊢; omega
    · have := congrArg Mat2.b hsub1; dsimp only [Mat2.add, Mat2.neg, Mat2.zero, e12] at this ⊢; omega
    · have := congrArg Mat2.c hsub1; dsimp only [Mat2.add, Mat2.neg, Mat2.zero, e12] at this ⊢; omega
    · have := congrArg Mat2.d hsub1; dsimp only [Mat2.add, Mat2.neg, Mat2.zero, e12] at this ⊢; omega
  have hv2 : v.toFun c2 = e21 := by
    apply mat2_ext
    · have := congrArg Mat2.a hsub2; dsimp only [Mat2.add, Mat2.neg, Mat2.zero, e21] at this ⊢; omega
    · have := congrArg Mat2.b hsub2; dsimp only [Mat2.add, Mat2.neg, Mat2.zero, e21] at this ⊢; omega
    · have := congrArg Mat2.c hsub2; dsimp only [Mat2.add, Mat2.neg, Mat2.zero, e21] at this ⊢; omega
    · have := congrArg Mat2.d hsub2; dsimp only [Mat2.add, Mat2.neg, Mat2.zero, e21] at this ⊢; omega
  let w := C.add (C.mul c1 c2) (C.neg (C.mul c2 c1))
  have hw_deg : C.isDeg 0 w :=
    C.isDeg_add 0 _ _ (C.isDeg_mul 0 0 c1 c2 hc1_deg hc2_deg)
      (C.isDeg_neg 0 _ (C.isDeg_mul 0 0 c2 c1 hc2_deg hc1_deg))
  have hcz : ∀ a : C.carrier, C.mul a C.zero = C.zero := fun a => by
    have h : C.mul a C.zero = C.add (C.mul a C.zero) (C.mul a C.zero) := by
      have := C.left_distrib a C.zero C.zero; rw [C.zero_add] at this; exact this
    have h2 : C.add (C.mul a C.zero) (C.neg (C.mul a C.zero)) =
        C.add (C.add (C.mul a C.zero) (C.mul a C.zero)) (C.neg (C.mul a C.zero)) := by rw [← h]
    rw [C.add_neg, C.add_assoc, C.add_neg, dga_add_zero] at h2
    exact h2.symm
  have hzc : ∀ a : C.carrier, C.mul C.zero a = C.zero := fun a => by
    have h : C.mul C.zero a = C.add (C.mul C.zero a) (C.mul C.zero a) := by
      have := C.right_distrib C.zero C.zero a; rw [C.zero_add] at this; exact this
    have h2 : C.add (C.mul C.zero a) (C.neg (C.mul C.zero a)) =
        C.add (C.add (C.mul C.zero a) (C.mul C.zero a)) (C.neg (C.mul C.zero a)) := by rw [← h]
    rw [C.add_neg, C.add_assoc, C.add_neg, dga_add_zero] at h2
    exact h2.symm
  have hdneg : ∀ a : C.carrier, C.d (C.neg a) = C.neg (C.d a) := fun a => by
    have h : C.add (C.d a) (C.d (C.neg a)) = C.zero := by
      rw [← C.d_add, C.add_neg, dga_d_zero]
    have h2 : C.add (C.neg (C.d a)) (C.add (C.d a) (C.d (C.neg a))) = C.neg (C.d a) := by
      rw [h, dga_add_zero]
    rw [← C.add_assoc, dga_neg_add, C.zero_add] at h2
    exact h2
  have hw_d : C.d w = C.zero := by
    dsimp only [w]
    rw [C.d_add, C.d_mul, hc1_d, hc2_d, hzc, hcz, C.zero_add,
        hdneg, C.d_mul, hc2_d, hc1_d, hzc, hcz, C.zero_add, C.zero_add, dga_neg_zero]
  have huw : u.toFun w = Z_DGA.zero := by
    dsimp only [w]
    rw [u.map_add, u.map_mul, dgaHom_map_neg, u.map_mul]
    dsimp only [Z_DGA]
    have hcomm : Int.mul (u.toFun c2) (u.toFun c1) = Int.mul (u.toFun c1) (u.toFun c2) :=
      Int.mul_comm _ _
    rw [hcomm]
    exact Z_DGA.add_neg (Int.mul (u.toFun c1) (u.toFun c2))
  rcases hu.2 0 w hw_deg hw_d ⟨Z_DGA.zero, Or.inr rfl, huw⟩ with ⟨a, _, hwa⟩
  have hvw : v.toFun w = Mat2.zero := by
    rw [hwa, v.map_d]; rfl
  have hvw2 : v.toFun w = Mat2.add (Mat2.mul e12 e21) (Mat2.neg (Mat2.mul e21 e12)) := by
    dsimp only [w]
    rw [v.map_add, v.map_mul, dgaHom_map_neg, v.map_mul, hv1, hv2]; rfl
  rw [hvw] at hvw2
  have hcontra : (0 : Int) = 1 := congrArg Mat2.a hvw2
  omega

/-! ### Morita equivalence functor DGModCat Z_DGA -> DGModCat M2Z_DGA -/

private lemma dgmod_add_zero {A : DGAlgebra} (M : DGMod A) (x : M.carrier) :
    M.add x M.zero = x := by rw [M.add_comm, M.zero_add]

private lemma dgmod_neg_add {A : DGAlgebra} (M : DGMod A) (x : M.carrier) :
    M.add (M.neg x) x = M.zero := by rw [M.add_comm, M.add_neg]

private lemma dgmod_zero_smul {A : DGAlgebra} (M : DGMod A) (x : M.carrier) :
    M.smul A.zero x = M.zero := by
  have h : M.smul A.zero x = M.add (M.smul A.zero x) (M.smul A.zero x) := by
    have := M.add_smul A.zero A.zero x; rw [A.zero_add] at this; exact this
  have h2 : M.add (M.smul A.zero x) (M.neg (M.smul A.zero x)) =
      M.add (M.add (M.smul A.zero x) (M.smul A.zero x)) (M.neg (M.smul A.zero x)) := by rw [← h]
  rw [M.add_neg, M.add_assoc, M.add_neg, dgmod_add_zero] at h2
  exact h2.symm

private lemma dgmod_smul_zero {A : DGAlgebra} (M : DGMod A) (a : A.carrier) :
    M.smul a M.zero = M.zero := by
  have h : M.smul a M.zero = M.add (M.smul a M.zero) (M.smul a M.zero) := by
    have := M.smul_add a M.zero M.zero; rw [M.zero_add] at this; exact this
  have h2 : M.add (M.smul a M.zero) (M.neg (M.smul a M.zero)) =
      M.add (M.add (M.smul a M.zero) (M.smul a M.zero)) (M.neg (M.smul a M.zero)) := by rw [← h]
  rw [M.add_neg, M.add_assoc, M.add_neg, dgmod_add_zero] at h2
  exact h2.symm

private lemma dgmod_add_four {A : DGAlgebra} (M : DGMod A) (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc a b (M.add c d), ← M.add_assoc b c d, M.add_comm b c,
      M.add_assoc c b d, ← M.add_assoc a c (M.add b d)]

private lemma dgmod_d_zero {A : DGAlgebra} (M : DGMod A) : M.d M.zero = M.zero := by
  have h : M.d M.zero = M.add (M.d M.zero) (M.d M.zero) := by
    have := M.d_add M.zero M.zero; rw [M.zero_add] at this; exact this
  have h2 : M.add (M.d M.zero) (M.neg (M.d M.zero)) =
      M.add (M.add (M.d M.zero) (M.d M.zero)) (M.neg (M.d M.zero)) := by rw [← h]
  rw [M.add_neg, M.add_assoc, M.add_neg, dgmod_add_zero] at h2
  exact h2.symm

private lemma dgmod_hom_ext {A : DGAlgebra} {M N : DGMod A} {f g : DGModHom A M N}
    (h : ∀ n x, f.comp n x = g.comp n x) : f = g := by
  cases f; cases g
  have hc : _ := funext (fun n => funext (fun x => h n x))
  subst hc
  rfl

private def matA (m : M2Z_DGA.carrier) : Z_DGA.carrier := m.a
private def matB (m : M2Z_DGA.carrier) : Z_DGA.carrier := m.b
private def matC (m : M2Z_DGA.carrier) : Z_DGA.carrier := m.c
private def matD (m : M2Z_DGA.carrier) : Z_DGA.carrier := m.d

private def e11 : M2Z_DGA.carrier := Mat2.mk 1 0 0 0
private def e12 : M2Z_DGA.carrier := Mat2.mk 0 1 0 0
private def e21 : M2Z_DGA.carrier := Mat2.mk 0 0 1 0
private def e22 : M2Z_DGA.carrier := Mat2.mk 0 0 0 1
private def diagMat (a : Z_DGA.carrier) : M2Z_DGA.carrier := Mat2.mk a 0 0 0

private lemma m2z_ite_eps (n : Int) (m : M2Z_DGA.carrier) :
    (if n % 2 = 0 then m else M2Z_DGA.eps m) = m := by
  by_cases h : n % 2 = 0
  · simp [h]
  · simp [h]; rfl

private lemma z_ite_eps (n : Int) (a : Z_DGA.carrier) :
    (if n % 2 = 0 then a else Z_DGA.eps a) = a := by
  by_cases h : n % 2 = 0
  · simp [h]
  · simp [h]; rfl

private def moritaObj (M : DGMod Z_DGA) : DGMod M2Z_DGA where
  carrier := M.carrier × M.carrier
  zero := (M.zero, M.zero)
  add x y := (M.add x.1 y.1, M.add x.2 y.2)
  neg x := (M.neg x.1, M.neg x.2)
  d x := (M.d x.1, M.d x.2)
  eps x := (M.eps x.1, M.eps x.2)
  isDeg n x := M.isDeg n x.1 ∧ M.isDeg n x.2
  smul m x := (M.add (M.smul (matA m) x.1) (M.smul (matB m) x.2),
               M.add (M.smul (matC m) x.1) (M.smul (matD m) x.2))
  add_assoc x y z := Prod.ext (M.add_assoc _ _ _) (M.add_assoc _ _ _)
  add_comm x y := Prod.ext (M.add_comm _ _) (M.add_comm _ _)
  zero_add x := Prod.ext (M.zero_add _) (M.zero_add _)
  add_neg x := Prod.ext (M.add_neg _) (M.add_neg _)
  smul_assoc m1 m2 x := by
    have ha : matA (M2Z_DGA.mul m1 m2) = Z_DGA.add (Z_DGA.mul (matA m1) (matA m2)) (Z_DGA.mul (matB m1) (matC m2)) := rfl
    have hb : matB (M2Z_DGA.mul m1 m2) = Z_DGA.add (Z_DGA.mul (matA m1) (matB m2)) (Z_DGA.mul (matB m1) (matD m2)) := rfl
    have hc : matC (M2Z_DGA.mul m1 m2) = Z_DGA.add (Z_DGA.mul (matC m1) (matA m2)) (Z_DGA.mul (matD m1) (matC m2)) := rfl
    have hd : matD (M2Z_DGA.mul m1 m2) = Z_DGA.add (Z_DGA.mul (matC m1) (matB m2)) (Z_DGA.mul (matD m1) (matD m2)) := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [ha, hb, M.add_smul, M.add_smul, M.smul_add, M.smul_add,
          M.smul_assoc, M.smul_assoc, M.smul_assoc, M.smul_assoc, dgmod_add_four]
    · rw [hc, hd, M.add_smul, M.add_smul, M.smul_add, M.smul_add,
          M.smul_assoc, M.smul_assoc, M.smul_assoc, M.smul_assoc, dgmod_add_four]
  one_smul x := by
    have ha : matA M2Z_DGA.one = Z_DGA.one := rfl
    have hb : matB M2Z_DGA.one = Z_DGA.zero := rfl
    have hc : matC M2Z_DGA.one = Z_DGA.zero := rfl
    have hd : matD M2Z_DGA.one = Z_DGA.one := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [ha, hb, M.one_smul, dgmod_zero_smul, dgmod_add_zero]
    · rw [hc, hd, dgmod_zero_smul, M.one_smul, M.zero_add]
  smul_add m x y := by
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [M.smul_add, M.smul_add, dgmod_add_four]
    · rw [M.smul_add, M.smul_add, dgmod_add_four]
  add_smul m1 m2 x := by
    have ha : matA (M2Z_DGA.add m1 m2) = Z_DGA.add (matA m1) (matA m2) := rfl
    have hb : matB (M2Z_DGA.add m1 m2) = Z_DGA.add (matB m1) (matB m2) := rfl
    have hc : matC (M2Z_DGA.add m1 m2) = Z_DGA.add (matC m1) (matC m2) := rfl
    have hd : matD (M2Z_DGA.add m1 m2) = Z_DGA.add (matD m1) (matD m2) := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [ha, hb, M.add_smul, M.add_smul, dgmod_add_four]
    · rw [hc, hd, M.add_smul, M.add_smul, dgmod_add_four]
  d_add x y := Prod.ext (M.d_add _ _) (M.d_add _ _)
  d_d x := Prod.ext (M.d_d _) (M.d_d _)
  d_smul m x := by
    have hda : matA (M2Z_DGA.d m) = Z_DGA.zero := rfl
    have hdb : matB (M2Z_DGA.d m) = Z_DGA.zero := rfl
    have hdc : matC (M2Z_DGA.d m) = Z_DGA.zero := rfl
    have hdd : matD (M2Z_DGA.d m) = Z_DGA.zero := rfl
    have hea : matA (M2Z_DGA.eps m) = matA m := rfl
    have heb : matB (M2Z_DGA.eps m) = matB m := rfl
    have hec : matC (M2Z_DGA.eps m) = matC m := rfl
    have hed : matD (M2Z_DGA.eps m) = matD m := rfl
    have hzda : Z_DGA.d (matA m) = Z_DGA.zero := rfl
    have hzdb : Z_DGA.d (matB m) = Z_DGA.zero := rfl
    have hzdc : Z_DGA.d (matC m) = Z_DGA.zero := rfl
    have hzdd : Z_DGA.d (matD m) = Z_DGA.zero := rfl
    have hzea : Z_DGA.eps (matA m) = matA m := rfl
    have hzeb : Z_DGA.eps (matB m) = matB m := rfl
    have hzec : Z_DGA.eps (matC m) = matC m := rfl
    have hzed : Z_DGA.eps (matD m) = matD m := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [hda, hdb, hea, heb, M.d_add, M.d_smul, M.d_smul, hzda, hzdb, hzea, hzeb,
          dgmod_zero_smul, dgmod_zero_smul, M.zero_add, M.zero_add, M.zero_add, M.zero_add]
    · rw [hdc, hdd, hec, hed, M.d_add, M.d_smul, M.d_smul, hzdc, hzdd, hzec, hzed,
          dgmod_zero_smul, dgmod_zero_smul, M.zero_add, M.zero_add, M.zero_add, M.zero_add]
  eps_add x y := Prod.ext (M.eps_add _ _) (M.eps_add _ _)
  eps_smul m x := by
    have hea : matA (M2Z_DGA.eps m) = Z_DGA.eps (matA m) := rfl
    have heb : matB (M2Z_DGA.eps m) = Z_DGA.eps (matB m) := rfl
    have hec : matC (M2Z_DGA.eps m) = Z_DGA.eps (matC m) := rfl
    have hed : matD (M2Z_DGA.eps m) = Z_DGA.eps (matD m) := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [hea, heb, M.eps_add, M.eps_smul, M.eps_smul]
    · rw [hec, hed, M.eps_add, M.eps_smul, M.eps_smul]
  eps_eps x := Prod.ext (M.eps_eps _) (M.eps_eps _)
  eps_d x := Prod.ext (M.eps_d _) (M.eps_d _)
  isDeg_zero n := ⟨M.isDeg_zero n, M.isDeg_zero n⟩
  isDeg_add n x y hx hy := ⟨M.isDeg_add n _ _ hx.1 hy.1, M.isDeg_add n _ _ hx.2 hy.2⟩
  isDeg_neg n x hx := ⟨M.isDeg_neg n _ hx.1, M.isDeg_neg n _ hx.2⟩
  isDeg_smul p q m x hm hx := by
    rcases hm with rfl | hmz
    · have h0 : (0 : Int) + q = q := Int.zero_add q
      rw [h0]
      refine ⟨M.isDeg_add q _ _ ?_ ?_, M.isDeg_add q _ _ ?_ ?_⟩
      · have := M.isDeg_smul 0 q (matA m) x.1 (Or.inl rfl) hx.1; rwa [h0] at this
      · have := M.isDeg_smul 0 q (matB m) x.2 (Or.inl rfl) hx.2; rwa [h0] at this
      · have := M.isDeg_smul 0 q (matC m) x.1 (Or.inl rfl) hx.1; rwa [h0] at this
      · have := M.isDeg_smul 0 q (matD m) x.2 (Or.inl rfl) hx.2; rwa [h0] at this
    · have hmz' : m = M2Z_DGA.zero := hmz
      rw [hmz']
      have ha : matA M2Z_DGA.zero = Z_DGA.zero := rfl
      have hb : matB M2Z_DGA.zero = Z_DGA.zero := rfl
      have hc : matC M2Z_DGA.zero = Z_DGA.zero := rfl
      have hd : matD M2Z_DGA.zero = Z_DGA.zero := rfl
      refine ⟨?_, ?_⟩
      · dsimp only; rw [ha, hb, dgmod_zero_smul, dgmod_zero_smul, M.zero_add]; exact M.isDeg_zero _
      · dsimp only; rw [hc, hd, dgmod_zero_smul, dgmod_zero_smul, M.zero_add]; exact M.isDeg_zero _
  isDeg_d n x hx := ⟨M.isDeg_d n _ hx.1, M.isDeg_d n _ hx.2⟩
  isDeg_eps n x hx := by
    by_cases hn : n % 2 = 0
    · simp only [hn, ite_true]
      have h1 := M.isDeg_eps n x.1 hx.1
      have h2 := M.isDeg_eps n x.2 hx.2
      simp only [hn, ite_true] at h1 h2
      exact Prod.ext h1 h2
    · simp only [hn, ite_false]
      have h1 := M.isDeg_eps n x.1 hx.1
      have h2 := M.isDeg_eps n x.2 hx.2
      simp only [hn, ite_false] at h1 h2
      exact Prod.ext h1 h2
  isDeg_disjoint p q x hpq hp hq :=
    Prod.ext (M.isDeg_disjoint p q _ hpq hp.1 hq.1) (M.isDeg_disjoint p q _ hpq hp.2 hq.2)

private def mkPair {M : DGMod Z_DGA} (x1 x2 : M.carrier) : (moritaObj M).carrier := (x1, x2)

private def moritaMap {M N : DGMod Z_DGA} (f : DGModHom Z_DGA M N) :
    DGModHom M2Z_DGA (moritaObj M) (moritaObj N) where
  comp n x := (f.comp n x.1, f.comp n x.2)
  map_add n x y := Prod.ext (f.map_add n _ _) (f.map_add n _ _)
  map_deg n k x hx := ⟨f.map_deg n k _ hx.1, f.map_deg n k _ hx.2⟩
  map_smul n m x := by
    rw [m2z_ite_eps]
    have hsm : ∀ (a : Z_DGA.carrier) (z : M.carrier), f.comp n (M.smul a z) = N.smul a (f.comp n z) := by
      intro a z
      rw [f.map_smul, z_ite_eps]
    refine Prod.ext ?_ ?_ <;> dsimp only [moritaObj]
    · rw [f.map_add, hsm, hsm]
    · rw [f.map_add, hsm, hsm]
  finite_support := by
    rcases f.finite_support with ⟨lo, hi, hf⟩
    exact ⟨lo, hi, fun n hn x => Prod.ext (hf n hn x.1) (hf n hn x.2)⟩

private lemma modSum_moritaObj (M : DGMod Z_DGA) (lo : Int) (len : Nat)
    (F1 F2 : Int → M.carrier) :
    modSum (moritaObj M) lo len (fun k => (F1 k, F2 k)) =
      (modSum M lo len F1, modSum M lo len F2) := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [modSum]
    rw [ih]
    rfl

private lemma modSum_eq_of_supp_z {A : DGAlgebra} (M : DGMod A)
    (lo1 lo2 : Int) (len1 len2 : Nat) (F : Int → M.carrier)
    (h1 : ∀ k, (k < lo1 ∨ lo1 + (len1 : Int) ≤ k) → F k = M.zero)
    (h2 : ∀ k, (k < lo2 ∨ lo2 + (len2 : Int) ≤ k) → F k = M.zero) :
    modSum M lo1 len1 F = modSum M lo2 len2 F := by
  have hzero : ∀ (l : Int) (n : Nat),
      (∀ k, l ≤ k → k < l + (n : Int) → F k = M.zero) → modSum M l n F = M.zero := by
    intro l n hF
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [modSum]
      rw [ih (fun k h1 h2 => hF k h1 (by omega)),
          hF (l + (m : Int)) (by omega) (by omega), M.zero_add]
  have hsplit : ∀ (l : Int) (a b : Nat),
      modSum M l (a + b) F = M.add (modSum M l a F) (modSum M (l + (a : Int)) b F) := by
    intro l a b
    induction b with
    | zero => simp only [Nat.add_zero, modSum]; rw [dgmod_add_zero]
    | succ m ih =>
      rw [Nat.add_succ]; simp only [modSum]; rw [ih, M.add_assoc]
      have heq : l + (a : Int) + (m : Int) = l + ((a + m : Nat) : Int) := by omega
      rw [heq]
  let lo := min lo1 lo2
  let hi := max (lo1 + (len1 : Int)) (lo2 + (len2 : Int))
  have step : ∀ (l : Int) (n : Nat),
      lo ≤ l → l + (n : Int) ≤ hi →
      (∀ k, (k < l ∨ l + (n : Int) ≤ k) → F k = M.zero) →
      modSum M l n F = modSum M lo (hi - lo).toNat F := by
    intro l n hlo hhi hsupp
    have hpre : (l - lo).toNat + n + (hi - (l + (n : Int))).toNat = (hi - lo).toNat := by omega
    rw [← hpre, hsplit, hsplit]
    have hz1 := hzero lo (l - lo).toNat (fun k _ hk => hsupp k (Or.inl (by omega)))
    have hz2 := hzero (lo + ((l - lo).toNat + n : Nat)) (hi - (l + (n : Int))).toNat
      (fun k hk _ => hsupp k (Or.inr (by omega)))
    have hl : lo + ((l - lo).toNat : Int) = l := by omega
    rw [hz1, M.zero_add, hl, hz2, dgmod_add_zero]
  rw [step lo1 len1 (Int.min_le_left _ _) (Int.le_max_left _ _) h1,
      step lo2 len2 (Int.min_le_right _ _) (Int.le_max_right _ _) h2]

private lemma moritaMap_comp {M N P : DGMod Z_DGA}
    (g : DGModHom Z_DGA N P) (f : DGModHom Z_DGA M N) :
    moritaMap (DGModHom.compMod g f) = DGModHom.compMod (moritaMap g) (moritaMap f) := by
  apply dgmod_hom_ext; intro n x
  change ((DGModHom.compMod g f).comp n x.1, (DGModHom.compMod g f).comp n x.2) =
      (DGModHom.compMod (moritaMap g) (moritaMap f)).comp n x
  dsimp only [DGModHom.compMod]
  have hrhs : (fun p => (moritaMap g).comp (n - p) ((moritaMap f).comp p x)) =
      (fun p => (g.comp (n - p) (f.comp p x.1), g.comp (n - p) (f.comp p x.2))) := rfl
  rw [hrhs, modSum_moritaObj]
  have hf1 := Classical.choose_spec (Classical.choose_spec f.finite_support)
  have hf2 := Classical.choose_spec (Classical.choose_spec (moritaMap f).finite_support)
  have hmap0 : ∀ (m : Int), g.comp m N.zero = P.zero := fun m => by
    have h : g.comp m N.zero = P.add (g.comp m N.zero) (g.comp m N.zero) := by
      have := g.map_add m N.zero N.zero; rw [N.zero_add] at this; exact this
    have h2 : P.add (g.comp m N.zero) (P.neg (g.comp m N.zero)) =
        P.add (P.add (g.comp m N.zero) (g.comp m N.zero)) (P.neg (g.comp m N.zero)) := by rw [← h]
    rw [P.add_neg, P.add_assoc, P.add_neg, dgmod_add_zero] at h2
    exact h2.symm
  refine Prod.ext ?_ ?_
  · apply modSum_eq_of_supp_z
    · intro k hk
      have hlt : k < Classical.choose f.finite_support ∨
          Classical.choose (Classical.choose_spec f.finite_support) < k := by omega
      rw [hf1 k hlt x.1, hmap0]
    · intro k hk
      have hlt : k < Classical.choose (moritaMap f).finite_support ∨
          Classical.choose (Classical.choose_spec (moritaMap f).finite_support) < k := by omega
      have := congrArg Prod.fst (hf2 k hlt x)
      dsimp only [moritaMap, moritaObj] at this
      rw [this, hmap0]
  · apply modSum_eq_of_supp_z
    · intro k hk
      have hlt : k < Classical.choose f.finite_support ∨
          Classical.choose (Classical.choose_spec f.finite_support) < k := by omega
      rw [hf1 k hlt x.2, hmap0]
    · intro k hk
      have hlt : k < Classical.choose (moritaMap f).finite_support ∨
          Classical.choose (Classical.choose_spec (moritaMap f).finite_support) < k := by omega
      have := congrArg Prod.snd (hf2 k hlt x)
      dsimp only [moritaMap, moritaObj] at this
      rw [this, hmap0]

private noncomputable def moritaFunctor : DGFunctor (DGModCat Z_DGA) (DGModCat M2Z_DGA) where
  obj := moritaObj
  map := moritaMap
  map_id M := by
    apply dgmod_hom_ext; intro n x
    rcases x with ⟨x1, x2⟩
    dsimp only [moritaMap, DGModCat, DGModHom.idMod, moritaObj]
    by_cases hn : n = 0 <;> simp [hn]
  map_comp {M N P} g f := moritaMap_comp g f
  map_add _ _ := by
    apply dgmod_hom_ext; intro n x; rfl
  map_d f := by
    apply dgmod_hom_ext; intro n x
    dsimp only [moritaMap, DGModCat, DGModHom.dMod, moritaObj]
    by_cases hn : (n - 1) % 2 = 0 <;> simp [hn]
  map_eps f := by
    apply dgmod_hom_ext; intro n x
    dsimp only [moritaMap, DGModCat, DGModHom.epsMod, moritaObj]
    by_cases hn : n % 2 = 0 <;> simp [hn]
  map_deg n f hf k hk x := Prod.ext (hf k hk x.1) (hf k hk x.2)

private def moritaInvMap {M N : DGMod Z_DGA}
    (g : DGModHom M2Z_DGA (moritaObj M) (moritaObj N)) : DGModHom Z_DGA M N where
  comp n x := (g.comp n (mkPair x M.zero)).1
  map_add n x y := by
    have h := congrArg Prod.fst (g.map_add n (mkPair x M.zero) (mkPair y M.zero))
    dsimp only [moritaObj, mkPair] at h ⊢
    rw [M.zero_add] at h
    exact h
  map_deg n k x hx :=
    (g.map_deg n k (mkPair x M.zero) ⟨hx, M.isDeg_zero k⟩).1
  map_smul n a x := by
    have h := congrArg Prod.fst (g.map_smul n (diagMat a) (mkPair x M.zero))
    rw [m2z_ite_eps] at h
    rw [z_ite_eps]
    have ha : matA (diagMat a) = a := rfl
    have hb : matB (diagMat a) = Z_DGA.zero := rfl
    have hc : matC (diagMat a) = Z_DGA.zero := rfl
    have hd : matD (diagMat a) = Z_DGA.zero := rfl
    dsimp only [moritaObj, mkPair] at h ⊢
    rw [ha, hb, hc, hd, dgmod_zero_smul, dgmod_add_zero, dgmod_zero_smul, dgmod_zero_smul,
        M.zero_add, dgmod_add_zero] at h
    exact h
  finite_support := by
    rcases g.finite_support with ⟨lo, hi, hg⟩
    exact ⟨lo, hi, fun n hn x => congrArg Prod.fst (hg n hn (mkPair x M.zero))⟩

private lemma moritaMap_inv {M N : DGMod Z_DGA}
    (g : DGModHom M2Z_DGA (moritaObj M) (moritaObj N)) :
    moritaMap (moritaInvMap g) = g := by
  apply dgmod_hom_ext; intro n x
  rcases x with ⟨x1, x2⟩
  have hsplit : mkPair x1 x2 = (moritaObj M).add (mkPair x1 M.zero) (mkPair M.zero x2) :=
    Prod.ext (dgmod_add_zero M x1).symm (M.zero_add x2).symm
  have h1 : g.comp n (mkPair x1 M.zero) = mkPair (g.comp n (mkPair x1 M.zero)).1 N.zero := by
    have h := g.map_smul n e11 (mkPair x1 M.zero)
    rw [m2z_ite_eps] at h
    have ha : matA e11 = Z_DGA.one := rfl
    have hb : matB e11 = Z_DGA.zero := rfl
    have hc : matC e11 = Z_DGA.zero := rfl
    have hd : matD e11 = Z_DGA.zero := rfl
    dsimp only [moritaObj, mkPair] at h ⊢
    rw [ha, hb, hc, hd, M.one_smul, dgmod_zero_smul, dgmod_add_zero, dgmod_zero_smul,
        dgmod_zero_smul, M.zero_add, N.one_smul, dgmod_zero_smul, dgmod_add_zero, N.zero_add] at h
    exact h
  have h2 : g.comp n (mkPair M.zero x2) = mkPair N.zero (g.comp n (mkPair x2 M.zero)).1 := by
    have h := g.map_smul n e21 (mkPair x2 M.zero)
    rw [m2z_ite_eps] at h
    have ha : matA e21 = Z_DGA.zero := rfl
    have hb : matB e21 = Z_DGA.zero := rfl
    have hc : matC e21 = Z_DGA.one := rfl
    have hd : matD e21 = Z_DGA.zero := rfl
    dsimp only [moritaObj, mkPair] at h ⊢
    rw [ha, hb, hc, hd, dgmod_zero_smul, dgmod_zero_smul, M.zero_add, M.one_smul,
        dgmod_zero_smul, dgmod_add_zero, N.zero_add, N.one_smul, dgmod_zero_smul, dgmod_add_zero] at h
    exact h
  have h3 : g.comp n (mkPair x1 x2) =
      (moritaObj N).add (mkPair (g.comp n (mkPair x1 M.zero)).1 N.zero)
        (mkPair N.zero (g.comp n (mkPair x2 M.zero)).1) := by
    rw [hsplit, g.map_add, h1, h2]; rfl
  change (moritaMap (moritaInvMap g)).comp n (mkPair x1 x2) = g.comp n (mkPair x1 x2)
  rw [h3]
  dsimp only [moritaMap, moritaInvMap, moritaObj, mkPair]
  exact Prod.ext (dgmod_add_zero N _).symm (N.zero_add _).symm

private def cornerMod (P : DGMod M2Z_DGA) : DGMod Z_DGA where
  carrier := { x : P.carrier // P.smul e11 x = x }
  zero := ⟨P.zero, dgmod_smul_zero P e11⟩
  add x y := ⟨P.add x.val y.val, by rw [P.smul_add, x.property, y.property]⟩
  neg x := ⟨P.neg x.val, by
    have h : P.add (P.smul e11 x.val) (P.smul e11 (P.neg x.val)) = P.zero := by
      rw [← P.smul_add, P.add_neg, dgmod_smul_zero]
    rw [x.property] at h
    have h2 : P.add (P.neg x.val) (P.add x.val (P.smul e11 (P.neg x.val))) = P.neg x.val := by
      rw [h, dgmod_add_zero]
    rw [← P.add_assoc, dgmod_neg_add, P.zero_add] at h2
    exact h2⟩
  d x := ⟨P.d x.val, by
    have h := P.d_smul e11 x.val
    have hd0 : M2Z_DGA.d e11 = M2Z_DGA.zero := rfl
    have he0 : M2Z_DGA.eps e11 = e11 := rfl
    rw [hd0, he0, dgmod_zero_smul, P.zero_add, x.property] at h
    exact h.symm⟩
  eps x := ⟨P.eps x.val, by
    have h := P.eps_smul e11 x.val
    have he0 : M2Z_DGA.eps e11 = e11 := rfl
    rw [he0, x.property] at h
    exact h.symm⟩
  isDeg n x := P.isDeg n x.val
  smul a x := ⟨P.smul (diagMat a) x.val, by
    rw [← P.smul_assoc]
    have hmul : M2Z_DGA.mul e11 (diagMat a) = diagMat a := by
      apply mat2_ext <;> dsimp only [M2Z_DGA, Mat2.mul, e11, diagMat] <;> omega
    rw [hmul]⟩
  add_assoc x y z := Subtype.ext (P.add_assoc _ _ _)
  add_comm x y := Subtype.ext (P.add_comm _ _)
  zero_add x := Subtype.ext (P.zero_add _)
  add_neg x := Subtype.ext (P.add_neg _)
  smul_assoc a b x := by
    apply Subtype.ext; dsimp only
    rw [← P.smul_assoc]
    have hmul : M2Z_DGA.mul (diagMat a) (diagMat b) = diagMat (Z_DGA.mul a b) := by
      apply mat2_ext
      · dsimp only [M2Z_DGA, Z_DGA, Mat2.mul, diagMat]; exact Int.add_zero _
      · dsimp only [M2Z_DGA, Z_DGA, Mat2.mul, diagMat]; omega
      · dsimp only [M2Z_DGA, Z_DGA, Mat2.mul, diagMat]; omega
      · dsimp only [M2Z_DGA, Z_DGA, Mat2.mul, diagMat]; omega
    rw [hmul]
  one_smul x := Subtype.ext x.property
  smul_add a x y := Subtype.ext (P.smul_add _ _ _)
  add_smul a b x := by
    apply Subtype.ext; dsimp only
    have hadd : M2Z_DGA.add (diagMat a) (diagMat b) = diagMat (Z_DGA.add a b) := rfl
    rw [← hadd, P.add_smul]
  d_add x y := Subtype.ext (P.d_add _ _)
  d_d x := Subtype.ext (P.d_d _)
  d_smul a x := by
    apply Subtype.ext; dsimp only
    have h := P.d_smul (diagMat a) x.val
    have hd0 : M2Z_DGA.d (diagMat a) = M2Z_DGA.zero := rfl
    have he0 : M2Z_DGA.eps (diagMat a) = diagMat a := rfl
    have hzd : diagMat (Z_DGA.d a) = M2Z_DGA.zero := rfl
    have hze : diagMat (Z_DGA.eps a) = diagMat a := rfl
    rw [hd0, he0, dgmod_zero_smul, P.zero_add] at h
    rw [hzd, hze, dgmod_zero_smul, P.zero_add]
    exact h
  eps_add x y := Subtype.ext (P.eps_add _ _)
  eps_smul a x := Subtype.ext (P.eps_smul (diagMat a) x.val)
  eps_eps x := Subtype.ext (P.eps_eps _)
  eps_d x := Subtype.ext (P.eps_d _)
  isDeg_zero n := P.isDeg_zero n
  isDeg_add n x y hx hy := P.isDeg_add n _ _ hx hy
  isDeg_neg n x hx := P.isDeg_neg n _ hx
  isDeg_smul p q a x ha hx := by
    rcases ha with rfl | rfl
    · exact P.isDeg_smul 0 q (diagMat a) x.val (Or.inl rfl) hx
    · exact P.isDeg_smul p q M2Z_DGA.zero x.val (Or.inr rfl) hx
  isDeg_d n x hx := P.isDeg_d n _ hx
  isDeg_eps n x hx := by
    apply Subtype.ext
    have h := P.isDeg_eps n x.val hx
    by_cases hn : n % 2 = 0
    · simp only [hn, ite_true] at h ⊢; exact h
    · simp only [hn, ite_false] at h ⊢; exact h
  isDeg_disjoint p q x hpq hp hq := Subtype.ext (P.isDeg_disjoint p q x.val hpq hp hq)

private def moritaIsoFwd (P : DGMod M2Z_DGA) :
    DGModHom M2Z_DGA (moritaObj (cornerMod P)) P where
  comp n x := if n = 0 then P.add x.1.val (P.smul e21 x.2.val) else P.zero
  map_add n x y := by
    by_cases hn : n = 0
    · simp only [hn, ite_true]
      dsimp only [moritaObj, cornerMod]
      rw [P.smul_add, dgmod_add_four]
    · simp only [hn, ite_false]
      exact (P.zero_add P.zero).symm
  map_deg n k x hx := by
    by_cases hn : n = 0
    · subst hn; simp only [ite_true, Int.add_zero]
      have h2 := P.isDeg_smul 0 k e21 x.2.val (Or.inl rfl) hx.2
      rw [Int.zero_add] at h2
      exact P.isDeg_add k _ _ hx.1 h2
    · simp only [hn, ite_false]
      exact P.isDeg_zero (k + n)
  map_smul n m x := by
    rw [m2z_ite_eps]
    by_cases hn : n = 0
    · simp only [hn, ite_true]
      dsimp only [moritaObj, cornerMod]
      rw [P.smul_add, P.smul_add, ← P.smul_assoc, ← P.smul_assoc, ← P.smul_assoc]
      have h1 : P.smul m x.1.val = P.smul (M2Z_DGA.mul m e11) x.1.val := by
        rw [P.smul_assoc, x.1.property]
      have hm1 : M2Z_DGA.add (diagMat (matA m)) (M2Z_DGA.mul e21 (diagMat (matC m))) =
          M2Z_DGA.mul m e11 := by
        apply mat2_ext <;> dsimp only [M2Z_DGA, Mat2.add, Mat2.mul, e11, e21, diagMat, matA, matC] <;> omega
      have hm2 : M2Z_DGA.add (diagMat (matB m)) (M2Z_DGA.mul e21 (diagMat (matD m))) =
          M2Z_DGA.mul m e21 := by
        apply mat2_ext <;> dsimp only [M2Z_DGA, Mat2.add, Mat2.mul, e21, diagMat, matB, matD] <;> omega
      rw [dgmod_add_four, ← P.add_smul, ← P.add_smul, hm1, hm2, ← h1]
    · simp only [hn, ite_false]
      exact (dgmod_smul_zero P m).symm
  finite_support := ⟨0, 0, fun n hn _ => by
    have h : n ≠ 0 := by omega
    exact if_neg h⟩

private lemma e11_mul_e11 : M2Z_DGA.mul e11 e11 = e11 := rfl
private lemma e11_mul_e12 : M2Z_DGA.mul e11 e12 = e12 := rfl

private def cornerPair (P : DGMod M2Z_DGA) (y : P.carrier) : (moritaObj (cornerMod P)).carrier :=
  (⟨P.smul e11 y, by rw [← P.smul_assoc, e11_mul_e11]⟩,
   ⟨P.smul e12 y, by rw [← P.smul_assoc, e11_mul_e12]⟩)

private def moritaIsoBwd (P : DGMod M2Z_DGA) :
    DGModHom M2Z_DGA P (moritaObj (cornerMod P)) where
  comp n y := if n = 0 then cornerPair P y else (moritaObj (cornerMod P)).zero
  map_add n x y := by
    by_cases hn : n = 0
    · rw [if_pos hn, if_pos hn, if_pos hn]
      refine Prod.ext (Subtype.ext (P.smul_add e11 x y)) (Subtype.ext (P.smul_add e12 x y))
    · rw [if_neg hn, if_neg hn, if_neg hn]
      exact ((moritaObj (cornerMod P)).zero_add _).symm
  map_deg n k y hy := by
    by_cases hn : n = 0
    · subst hn; rw [if_pos rfl, Int.add_zero]
      have h1 := P.isDeg_smul 0 k e11 y (Or.inl rfl) hy
      have h2 := P.isDeg_smul 0 k e12 y (Or.inl rfl) hy
      rw [Int.zero_add] at h1 h2
      exact ⟨h1, h2⟩
    · rw [if_neg hn]
      exact (moritaObj (cornerMod P)).isDeg_zero (k + n)
  map_smul n m y := by
    rw [m2z_ite_eps]
    by_cases hn : n = 0
    · rw [if_pos hn, if_pos hn]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> dsimp only [moritaObj, cornerMod, cornerPair]
      · rw [← P.smul_assoc, ← P.smul_assoc, ← P.smul_assoc, ← P.add_smul]
        have hm : M2Z_DGA.mul e11 m = M2Z_DGA.add (M2Z_DGA.mul (diagMat (matA m)) e11)
            (M2Z_DGA.mul (diagMat (matB m)) e12) := by
          apply mat2_ext <;> dsimp only [M2Z_DGA, Mat2.mul, Mat2.add, e11, e12, diagMat, matA, matB] <;> omega
        rw [hm]
      · rw [← P.smul_assoc, ← P.smul_assoc, ← P.smul_assoc, ← P.add_smul]
        have hm : M2Z_DGA.mul e12 m = M2Z_DGA.add (M2Z_DGA.mul (diagMat (matC m)) e11)
            (M2Z_DGA.mul (diagMat (matD m)) e12) := by
          apply mat2_ext <;> dsimp only [M2Z_DGA, Mat2.mul, Mat2.add, e11, e12, diagMat, matC, matD] <;> omega
        rw [hm]
    · rw [if_neg hn, if_neg hn]
      exact (dgmod_smul_zero (moritaObj (cornerMod P)) m).symm
  finite_support := ⟨0, 0, fun n hn _ => by
    have h : n ≠ 0 := by omega
    exact if_neg h⟩

private lemma moritaFunctor_qequiv : IsQuasiEquiv moritaFunctor := by
  refine ⟨?_, ?_, ?_⟩
  · intro (M : DGMod Z_DGA) (N : DGMod Z_DGA) n (g : DGModHom M2Z_DGA (moritaObj M) (moritaObj N)) hg hdg
    refine ⟨moritaInvMap g, DGModHom.zeroMod, ?_, ?_, (DGModCat M2Z_DGA).isDeg_zero (n - 1), ?_⟩
    · intro k hk x
      exact congrArg Prod.fst (hg k hk (mkPair x M.zero))
    · apply dgmod_hom_ext; intro k x
      have h := congrArg Prod.fst (congrArg (fun f => f.comp k (mkPair x M.zero)) hdg)
      dsimp only [DGModCat, DGModHom.dMod, DGModHom.zeroMod, moritaFunctor, moritaObj, moritaInvMap, mkPair] at h ⊢
      have hd0 : M.d M.zero = M.zero := dgmod_d_zero M
      rw [hd0] at h
      by_cases hk : (k - 1) % 2 = 0
      · simp only [hk, ite_true] at h ⊢; exact h
      · simp only [hk, ite_false] at h ⊢; exact h
    · dsimp only [moritaFunctor]
      exact (congrArg (fun z => (DGModCat M2Z_DGA).add z ((DGModCat M2Z_DGA).neg g)) (moritaMap_inv g)).trans
        (((DGModCat M2Z_DGA).add_neg g).trans (cat_d_zero (DGModCat M2Z_DGA)).symm)
  · intro (M : DGMod Z_DGA) (N : DGMod Z_DGA) n (f : DGModHom Z_DGA M N) hf hdf
      ⟨(h : DGModHom M2Z_DGA (moritaObj M) (moritaObj N)), hh, hfh⟩
    refine ⟨moritaInvMap h, ?_, ?_⟩
    · intro k hk x
      exact congrArg Prod.fst (hh k hk (mkPair x M.zero))
    · apply dgmod_hom_ext; intro k x
      have h1 := congrArg Prod.fst (congrArg (fun q => q.comp k (mkPair x M.zero)) hfh)
      dsimp only [moritaFunctor, moritaMap, DGModCat, DGModHom.dMod, moritaObj, moritaInvMap, mkPair] at h1 ⊢
      have hd0 : M.d M.zero = M.zero := dgmod_d_zero M
      rw [hd0] at h1
      by_cases hk : (k - 1) % 2 = 0
      · simp only [hk, ite_true] at h1 ⊢; exact h1
      · simp only [hk, ite_false] at h1 ⊢; exact h1
  · intro (P : DGMod M2Z_DGA)
    refine ⟨cornerMod P, moritaIsoFwd P, moritaIsoBwd P, DGModHom.zeroMod, DGModHom.zeroMod,
      ?_, ?_, ?_, ?_, (DGModCat M2Z_DGA).isDeg_zero (-1), ?_,
      (DGModCat M2Z_DGA).isDeg_zero (-1), ?_⟩
    · intro k hk x; dsimp only [moritaIsoFwd]; rw [if_neg hk]
    · apply dgmod_hom_ext; intro k (x : (moritaObj (cornerMod P)).carrier)
      change (DGModHom.dMod (moritaIsoFwd P)).comp k x = P.zero
      dsimp only [DGModHom.dMod]
      by_cases hk : k - 1 = 0
      · have hkp : (k - 1) % 2 = 0 := by omega
        rw [if_pos hkp]
        have h1 : (moritaIsoFwd P).comp (k - 1) x = P.add x.1.val (P.smul e21 x.2.val) := if_pos hk
        have h2 : (moritaIsoFwd P).comp (k - 1) ((moritaObj (cornerMod P)).d x) =
            P.add (P.d x.1.val) (P.smul e21 (P.d x.2.val)) := if_pos hk
        rw [h1, h2, P.d_add, P.d_smul]
        have hd0 : M2Z_DGA.d e21 = M2Z_DGA.zero := rfl
        have he0 : M2Z_DGA.eps e21 = e21 := rfl
        rw [hd0, he0, dgmod_zero_smul, P.zero_add, P.add_neg]
      · have h1 : (moritaIsoFwd P).comp (k - 1) x = P.zero := if_neg hk
        have h2 : (moritaIsoFwd P).comp (k - 1) ((moritaObj (cornerMod P)).d x) = P.zero := if_neg hk
        rw [h1, h2, dgmod_d_zero]
        have hnz : P.neg P.zero = P.zero := by
          have := P.add_neg P.zero; rw [P.zero_add] at this; exact this
        by_cases hpar : (k - 1) % 2 = 0
        · rw [if_pos hpar, hnz, P.zero_add]
        · rw [if_neg hpar, hnz, hnz, P.zero_add]
    · intro k hk x; exact if_neg hk
    · apply dgmod_hom_ext; intro k y
      change (DGModHom.dMod (moritaIsoBwd P)).comp k y = (moritaObj (cornerMod P)).zero
      dsimp only [DGModHom.dMod]
      by_cases hk : k - 1 = 0
      · have hkp : (k - 1) % 2 = 0 := by omega
        rw [if_pos hkp]
        have h1 : (moritaIsoBwd P).comp (k - 1) y = cornerPair P y := if_pos hk
        have h2 : (moritaIsoBwd P).comp (k - 1) (P.d y) = cornerPair P (P.d y) := if_pos hk
        rw [h1, h2]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> dsimp only [moritaObj, cornerMod, cornerPair]
        · have hd := P.d_smul e11 y
          have hd0 : M2Z_DGA.d e11 = M2Z_DGA.zero := rfl
          have he0 : M2Z_DGA.eps e11 = e11 := rfl
          rw [hd0, he0, dgmod_zero_smul, P.zero_add] at hd
          rw [hd, P.add_neg]
        · have hd := P.d_smul e12 y
          have hd0 : M2Z_DGA.d e12 = M2Z_DGA.zero := rfl
          have he0 : M2Z_DGA.eps e12 = e12 := rfl
          rw [hd0, he0, dgmod_zero_smul, P.zero_add] at hd
          rw [hd, P.add_neg]
      · have h1 : (moritaIsoBwd P).comp (k - 1) y = (moritaObj (cornerMod P)).zero := if_neg hk
        have h2 : (moritaIsoBwd P).comp (k - 1) (P.d y) = (moritaObj (cornerMod P)).zero := if_neg hk
        rw [h1, h2, dgmod_d_zero]
        have hnz : (moritaObj (cornerMod P)).neg (moritaObj (cornerMod P)).zero =
            (moritaObj (cornerMod P)).zero := by
          have := (moritaObj (cornerMod P)).add_neg (moritaObj (cornerMod P)).zero
          rw [(moritaObj (cornerMod P)).zero_add] at this
          exact this
        by_cases hpar : (k - 1) % 2 = 0
        · rw [if_pos hpar, hnz, (moritaObj (cornerMod P)).zero_add]
        · rw [if_neg hpar, hnz, hnz, (moritaObj (cornerMod P)).zero_add]
    · have hcomp : (DGModCat M2Z_DGA).comp (moritaIsoBwd P) (moritaIsoFwd P) =
          (DGModCat M2Z_DGA).id (moritaObj (cornerMod P)) := by
        apply dgmod_hom_ext; intro n x
        dsimp only [DGModCat, DGModHom.compMod, DGModHom.idMod]
        have hf := Classical.choose_spec (Classical.choose_spec (moritaIsoFwd P).finite_support)
        have hbwd_zero : ∀ m, (moritaIsoBwd P).comp m P.zero = (moritaObj (cornerMod P)).zero := by
          intro m
          by_cases hm : m = 0
          · subst hm
            exact Prod.ext (Subtype.ext (dgmod_smul_zero P e11)) (Subtype.ext (dgmod_smul_zero P e12))
          · exact if_neg hm
        have hfwd_neg : ∀ k, k ≠ 0 → (moritaIsoFwd P).comp k x = P.zero :=
          fun k hk => if_neg hk
        have hsum : modSum (moritaObj (cornerMod P))
            (Classical.choose (moritaIsoFwd P).finite_support)
            (Classical.choose (Classical.choose_spec (moritaIsoFwd P).finite_support) -
              Classical.choose (moritaIsoFwd P).finite_support + 1).toNat
            (fun p => (moritaIsoBwd P).comp (n - p) ((moritaIsoFwd P).comp p x)) =
            modSum (moritaObj (cornerMod P)) 0 1
              (fun p => (moritaIsoBwd P).comp (n - p) ((moritaIsoFwd P).comp p x)) := by
          apply modSum_eq_of_supp_z
          · intro k hk
            have hlt : k < Classical.choose (moritaIsoFwd P).finite_support ∨
                Classical.choose (Classical.choose_spec (moritaIsoFwd P).finite_support) < k := by omega
            rw [hf k hlt x, hbwd_zero]
          · intro k hk
            have hk0 : k ≠ 0 := by omega
            rw [hfwd_neg k hk0, hbwd_zero]
        rw [hsum]
        simp only [modSum, Int.ofNat_zero, Int.add_zero, Int.sub_zero,
          (moritaObj (cornerMod P)).zero_add]
        by_cases hn : n = 0
        · subst hn
          rw [if_pos rfl]
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · change P.smul e11 (P.add x.1.val (P.smul e21 x.2.val)) = x.1.val
            rw [P.smul_add, x.1.property, ← P.smul_assoc]
            have hm : M2Z_DGA.mul e11 e21 = M2Z_DGA.zero := by
              apply mat2_ext <;> dsimp only [M2Z_DGA, Mat2.mul, e11, e21, Mat2.zero] <;> omega
            rw [hm, dgmod_zero_smul, dgmod_add_zero]
          · change P.smul e12 (P.add x.1.val (P.smul e21 x.2.val)) = x.2.val
            rw [P.smul_add, ← P.smul_assoc]
            have h1 : P.smul e12 x.1.val = P.zero := by
              rw [← x.1.property, ← P.smul_assoc]
              have hm : M2Z_DGA.mul e12 e11 = M2Z_DGA.zero := by
                apply mat2_ext <;> dsimp only [M2Z_DGA, Mat2.mul, e12, e11, Mat2.zero] <;> omega
              rw [hm, dgmod_zero_smul]
            have hm2 : M2Z_DGA.mul e12 e21 = e11 := by
              apply mat2_ext <;> dsimp only [M2Z_DGA, Mat2.mul, e12, e21, e11] <;> omega
            rw [h1, P.zero_add, hm2, x.2.property]
        · have h1 : (moritaIsoBwd P).comp n ((moritaIsoFwd P).comp 0 x) = (moritaObj (cornerMod P)).zero :=
            if_neg hn
          exact h1.trans (if_neg hn).symm
      dsimp only [moritaFunctor]
      exact (congrArg (fun z => (DGModCat M2Z_DGA).add z ((DGModCat M2Z_DGA).neg ((DGModCat M2Z_DGA).id (moritaObj (cornerMod P))))) hcomp).trans
        (((DGModCat M2Z_DGA).add_neg ((DGModCat M2Z_DGA).id (moritaObj (cornerMod P)))).trans
          (cat_d_zero (DGModCat M2Z_DGA)).symm)
    · have hcomp : (DGModCat M2Z_DGA).comp (moritaIsoFwd P) (moritaIsoBwd P) =
          (DGModCat M2Z_DGA).id P := by
        apply dgmod_hom_ext; intro n y
        dsimp only [DGModCat, DGModHom.compMod, DGModHom.idMod]
        have hf := Classical.choose_spec (Classical.choose_spec (moritaIsoBwd P).finite_support)
        have hbwd_neg : ∀ k, k ≠ 0 → (moritaIsoBwd P).comp k y = (moritaObj (cornerMod P)).zero :=
          fun k hk => if_neg hk
        have hsum : modSum P
            (Classical.choose (moritaIsoBwd P).finite_support)
            (Classical.choose (Classical.choose_spec (moritaIsoBwd P).finite_support) -
              Classical.choose (moritaIsoBwd P).finite_support + 1).toNat
            (fun p => (moritaIsoFwd P).comp (n - p) ((moritaIsoBwd P).comp p y)) =
            modSum P 0 1
              (fun p => (moritaIsoFwd P).comp (n - p) ((moritaIsoBwd P).comp p y)) := by
          apply modSum_eq_of_supp_z
          · intro k hk
            have hlt : k < Classical.choose (moritaIsoBwd P).finite_support ∨
                Classical.choose (Classical.choose_spec (moritaIsoBwd P).finite_support) < k := by omega
            rw [hf k hlt y]
            dsimp only [moritaIsoFwd, moritaObj, cornerMod]
            by_cases hnk : n - k = 0
            · rw [if_pos hnk, dgmod_smul_zero, P.zero_add]
            · rw [if_neg hnk]
          · intro k hk
            have hk0 : k ≠ 0 := by omega
            rw [hbwd_neg k hk0]
            dsimp only [moritaIsoFwd, moritaObj, cornerMod]
            by_cases hnk : n - k = 0
            · rw [if_pos hnk, dgmod_smul_zero, P.zero_add]
            · rw [if_neg hnk]
        rw [hsum]
        simp only [modSum, Int.ofNat_zero, Int.add_zero, Int.sub_zero, P.zero_add]
        by_cases hn : n = 0
        · subst hn
          have h1 : (moritaIsoFwd P).comp 0 ((moritaIsoBwd P).comp 0 y) =
              P.add (P.smul e11 y) (P.smul e21 (P.smul e12 y)) := rfl
          rw [h1, if_pos rfl, ← P.smul_assoc, ← P.add_smul]
          have hm : M2Z_DGA.add e11 (M2Z_DGA.mul e21 e12) = M2Z_DGA.one := by
            apply mat2_ext <;> dsimp only [M2Z_DGA, Mat2.add, Mat2.mul, Mat2.one, e11, e21, e12] <;> omega
          rw [hm, P.one_smul]
        · have h1 : (moritaIsoFwd P).comp n ((moritaIsoBwd P).comp 0 y) = P.zero := if_neg hn
          rw [h1, if_neg hn]
      dsimp only [moritaFunctor]
      exact (congrArg (fun z => (DGModCat M2Z_DGA).add z ((DGModCat M2Z_DGA).neg ((DGModCat M2Z_DGA).id P))) hcomp).trans
        (((DGModCat M2Z_DGA).add_neg ((DGModCat M2Z_DGA).id P)).trans
          (cat_d_zero (DGModCat M2Z_DGA)).symm)

private def idDGFunctor.{u, v} (C : DGCategory.{u, v}) : DGFunctor C C where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_d _ := rfl
  map_eps _ := rfl
  map_deg _ _ h := h

private lemma isQuasiEquiv_id.{u, v} (C : DGCategory.{u, v}) :
    IsQuasiEquiv (idDGFunctor C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y n (g : C.Hom x y) hg hdg
    refine ⟨g, C.zero, hg, hdg, C.isDeg_zero (n - 1), ?_⟩
    exact (C.add_neg g).trans (cat_d_zero C).symm
  · intro x y n f _ _ ⟨h, hh, hfh⟩
    exact ⟨h, hh, hfh⟩
  · intro y
    refine ⟨y, ?_⟩
    change IsoInHo C y y
    have hdid : C.d (C.id y) = C.zero := by
      have h := C.d_comp (C.id y) (C.id y)
      rw [C.id_comp, C.comp_id] at h
      have heid : C.eps (C.id y) = C.id y := by
        have := C.isDeg_eps 0 (C.id y) (C.isDeg_id y); simpa using this
      rw [heid, C.id_comp] at h
      have h2 := congrArg (fun z => C.add z (C.neg (C.d (C.id y)))) h
      rw [C.add_neg, C.add_assoc, C.add_neg, cat_add_zero] at h2
      exact h2.symm
    refine ⟨C.id y, C.id y, C.zero, C.zero,
      C.isDeg_id y, hdid, C.isDeg_id y, hdid,
      C.isDeg_zero (-1), ?_, C.isDeg_zero (-1), ?_⟩
    · rw [C.id_comp, C.add_neg, cat_d_zero]
    · rw [C.id_comp, C.add_neg, cat_d_zero]

private lemma part5 : ∃ A B, Cond4 A B ∧ ¬ Cond2 A B := by
  exact ⟨Z_DGA, M2Z_DGA,
    ⟨DGModCat Z_DGA, idDGFunctor (DGModCat Z_DGA), moritaFunctor,
      isQuasiEquiv_id (DGModCat Z_DGA), moritaFunctor_qequiv⟩,
    not_cond2_Z_M2Z⟩

end OMA.P_mo_269869

theorem OMA.solution : type_of% @OMA.S_mo_269869.main := by
  exact ⟨OMA.P_mo_269869.part1, OMA.P_mo_269869.part2, OMA.P_mo_269869.part3,
    OMA.P_mo_269869.part4, OMA.P_mo_269869.part5⟩
