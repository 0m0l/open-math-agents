import OMAStatements.S_mo_464415

open OMA.S_mo_464415

/-! ## Section 1: Basic functor extensionality and terminal-object helpers -/

private theorem omegaFunctor_ext {A B : StrictOmegaCat}
    {F G : OmegaFunctor A B}
    (h : ∀ (n : Nat) (x : A.Cell n), F.mapCell n x = G.mapCell n x) :
    F = G := by
  cases F
  cases G
  have hm : _ = _ := funext (fun n => funext (h n))
  cases hm
  rfl

private def toTerminal (A : StrictOmegaCat) : OmegaFunctor A terminalOmegaCat where
  mapCell _ _ := PUnit.unit
  map_src _ _ := rfl
  map_tgt _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ _ _ _ _ := rfl

private theorem eq_toTerminal {A : StrictOmegaCat}
    (F G : OmegaFunctor A terminalOmegaCat) : F = G :=
  omegaFunctor_ext (fun _ _ => rfl)

private theorem tensor_unit_unit_cell0_eq (M : LaxGrayMonoidal)
    (x y : (M.tensor terminalOmegaCat terminalOmegaCat).Cell 0) : x = y := by
  have hL := (M.leftUnitor terminalOmegaCat).left_inv
  have hx : ((M.leftUnitor terminalOmegaCat).invFun.mapCell 0
      ((M.leftUnitor terminalOmegaCat).toFun.mapCell 0 x)) = x := by
    have h1 := congrArg (fun F : OmegaFunctor _ _ => F.mapCell 0 x) hL
    exact h1
  have hy : ((M.leftUnitor terminalOmegaCat).invFun.mapCell 0
      ((M.leftUnitor terminalOmegaCat).toFun.mapCell 0 y)) = y := by
    have h1 := congrArg (fun F : OmegaFunctor _ _ => F.mapCell 0 y) hL
    exact h1
  have hxy : (M.leftUnitor terminalOmegaCat).toFun.mapCell 0 x =
      (M.leftUnitor terminalOmegaCat).toFun.mapCell 0 y := rfl
  exact hx.symm.trans ((congrArg ((M.leftUnitor terminalOmegaCat).invFun.mapCell 0) hxy).trans hy)

private theorem rightUnitor_inv_nat (M : LaxGrayMonoidal) {A B : StrictOmegaCat}
    (f : OmegaFunctor A B) :
    omegaComp (M.rightUnitor B).invFun f =
      omegaComp (M.tensorMap f (omegaId terminalOmegaCat)) (M.rightUnitor A).invFun := by
  have h1 := M.rightUnitor_nat f
  have h2 := congrArg (fun g => omegaComp (M.rightUnitor B).invFun (omegaComp g (M.rightUnitor A).invFun)) h1
  have hL : omegaComp (M.rightUnitor B).invFun
      (omegaComp (omegaComp (M.rightUnitor B).toFun (M.tensorMap f (omegaId terminalOmegaCat)))
        (M.rightUnitor A).invFun) =
      omegaComp (M.tensorMap f (omegaId terminalOmegaCat)) (M.rightUnitor A).invFun := by
    change omegaComp (omegaComp (M.rightUnitor B).invFun (M.rightUnitor B).toFun)
      (omegaComp (M.tensorMap f (omegaId terminalOmegaCat)) (M.rightUnitor A).invFun) = _
    rw [(M.rightUnitor B).left_inv]
    rfl
  have hR : omegaComp (M.rightUnitor B).invFun
      (omegaComp (omegaComp f (M.rightUnitor A).toFun) (M.rightUnitor A).invFun) =
      omegaComp (M.rightUnitor B).invFun f := by
    change omegaComp (M.rightUnitor B).invFun
      (omegaComp f (omegaComp (M.rightUnitor A).toFun (M.rightUnitor A).invFun)) = _
    rw [(M.rightUnitor A).right_inv]
    rfl
  exact hR.symm.trans (h2.symm.trans hL)

private theorem leftUnitor_inv_nat (M : LaxGrayMonoidal) {A B : StrictOmegaCat}
    (f : OmegaFunctor A B) :
    omegaComp (M.leftUnitor B).invFun f =
      omegaComp (M.tensorMap (omegaId terminalOmegaCat) f) (M.leftUnitor A).invFun := by
  have h1 := M.leftUnitor_nat f
  have h2 := congrArg (fun g => omegaComp (M.leftUnitor B).invFun (omegaComp g (M.leftUnitor A).invFun)) h1
  have hL : omegaComp (M.leftUnitor B).invFun
      (omegaComp (omegaComp (M.leftUnitor B).toFun (M.tensorMap (omegaId terminalOmegaCat) f))
        (M.leftUnitor A).invFun) =
      omegaComp (M.tensorMap (omegaId terminalOmegaCat) f) (M.leftUnitor A).invFun := by
    change omegaComp (omegaComp (M.leftUnitor B).invFun (M.leftUnitor B).toFun)
      (omegaComp (M.tensorMap (omegaId terminalOmegaCat) f) (M.leftUnitor A).invFun) = _
    rw [(M.leftUnitor B).left_inv]
    rfl
  have hR : omegaComp (M.leftUnitor B).invFun
      (omegaComp (omegaComp f (M.leftUnitor A).toFun) (M.leftUnitor A).invFun) =
      omegaComp (M.leftUnitor B).invFun f := by
    change omegaComp (M.leftUnitor B).invFun
      (omegaComp f (omegaComp (M.leftUnitor A).toFun (M.leftUnitor A).invFun)) = _
    rw [(M.leftUnitor A).right_inv]
    rfl
  exact hR.symm.trans (h2.symm.trans hL)

/-! ## Section 2: Part 1 — No swap symmetry on the lax Gray square -/

private theorem no_graySquare_swap :
    ¬ ∃ τ : OmegaFunctor graySquare graySquare,
      ∀ i j : Bool, τ.mapCell 0 (sqVertex i j) = sqVertex j i := by
  rintro ⟨τ, hτ⟩
  have hv00 : τ.mapCell 0 Square0.v00 = Square0.v00 := hτ false false
  have hv10 : τ.mapCell 0 Square0.v10 = Square0.v01 := hτ true false
  have hv01 : τ.mapCell 0 Square0.v01 = Square0.v10 := hτ false true
  have hv11 : τ.mapCell 0 Square0.v11 = Square0.v11 := hτ true true
  have he0 : τ.mapCell 1 Square1.e0 = Square1.f0 := by
    have hs : sq1Src (τ.mapCell 1 Square1.e0) = Square0.v00 :=
      (τ.map_src 0 Square1.e0).symm.trans hv00
    have ht : sq1Tgt (τ.mapCell 1 Square1.e0) = Square0.v01 :=
      (τ.map_tgt 0 Square1.e0).symm.trans hv10
    cases h : τ.mapCell 1 Square1.e0 with
    | f0 => rfl
    | id00 | id10 | id01 | id11 | e0 | e1 | f1 | pathTop | pathBot =>
      rw [h] at hs ht
      first | (solve | cases hs) | (solve | cases ht)
  have hf1 : τ.mapCell 1 Square1.f1 = Square1.e1 := by
    have hs : sq1Src (τ.mapCell 1 Square1.f1) = Square0.v01 :=
      (τ.map_src 0 Square1.f1).symm.trans hv10
    have ht : sq1Tgt (τ.mapCell 1 Square1.f1) = Square0.v11 :=
      (τ.map_tgt 0 Square1.f1).symm.trans hv11
    cases h : τ.mapCell 1 Square1.f1 with
    | e1 => rfl
    | id00 | id10 | id01 | id11 | e0 | f0 | f1 | pathTop | pathBot =>
      rw [h] at hs ht
      first | (solve | cases hs) | (solve | cases ht)
  have hf0 : τ.mapCell 1 Square1.f0 = Square1.e0 := by
    have hs : sq1Src (τ.mapCell 1 Square1.f0) = Square0.v00 :=
      (τ.map_src 0 Square1.f0).symm.trans hv00
    have ht : sq1Tgt (τ.mapCell 1 Square1.f0) = Square0.v10 :=
      (τ.map_tgt 0 Square1.f0).symm.trans hv01
    cases h : τ.mapCell 1 Square1.f0 with
    | e0 => rfl
    | id00 | id10 | id01 | id11 | e1 | f0 | f1 | pathTop | pathBot =>
      rw [h] at hs ht
      first | (solve | cases hs) | (solve | cases ht)
  have he1 : τ.mapCell 1 Square1.e1 = Square1.f1 := by
    have hs : sq1Src (τ.mapCell 1 Square1.e1) = Square0.v10 :=
      (τ.map_src 0 Square1.e1).symm.trans hv01
    have ht : sq1Tgt (τ.mapCell 1 Square1.e1) = Square0.v11 :=
      (τ.map_tgt 0 Square1.e1).symm.trans hv11
    cases h : τ.mapCell 1 Square1.e1 with
    | f1 => rfl
    | id00 | id10 | id01 | id11 | e0 | e1 | f0 | pathTop | pathBot =>
      rw [h] at hs ht
      first | (solve | cases hs) | (solve | cases ht)
  have htop : τ.mapCell 1 Square1.pathTop = Square1.pathBot := by
    have hcomp := τ.map_comp 1 0 (Nat.lt_succ_self 0) Square1.e1 Square1.f0 rfl
      (by change sq1Tgt (τ.mapCell 1 Square1.f0) = sq1Src (τ.mapCell 1 Square1.e1); rw [hf0, he1]; rfl)
    change τ.mapCell 1 Square1.pathTop = sq1Comp (τ.mapCell 1 Square1.e1) (τ.mapCell 1 Square1.f0) at hcomp
    rw [he1, hf0] at hcomp
    exact hcomp
  have hbot : τ.mapCell 1 Square1.pathBot = Square1.pathTop := by
    have hcomp := τ.map_comp 1 0 (Nat.lt_succ_self 0) Square1.f1 Square1.e0 rfl
      (by change sq1Tgt (τ.mapCell 1 Square1.e0) = sq1Src (τ.mapCell 1 Square1.f1); rw [he0, hf1]; rfl)
    change τ.mapCell 1 Square1.pathBot = sq1Comp (τ.mapCell 1 Square1.f1) (τ.mapCell 1 Square1.e0) at hcomp
    rw [hf1, he0] at hcomp
    exact hcomp
  have hαs : sq2Src (τ.mapCell 2 Square2.alpha) = Square1.pathBot :=
    (τ.map_src 1 Square2.alpha).symm.trans htop
  have hαt : sq2Tgt (τ.mapCell 2 Square2.alpha) = Square1.pathTop :=
    (τ.map_tgt 1 Square2.alpha).symm.trans hbot
  cases h : τ.mapCell 2 Square2.alpha with
  | id2 f =>
    rw [h] at hαs hαt
    change f = Square1.pathBot at hαs
    change f = Square1.pathTop at hαt
    have heq : Square1.pathBot = Square1.pathTop := hαs.symm.trans hαt
    cases heq
  | alpha =>
    rw [h] at hαs
    cases hαs

/-! ## Section 3: Shared left/right obstruction lemmas (for Parts 2a, 2b, 4a, 4b) -/

private theorem no_lax_left_square_map (M : LaxGrayMonoidal) :
    ¬ ∃ k : OmegaFunctor walkingArrow
          (M.homL (M.tensor walkingArrow terminalOmegaCat) (M.tensor walkingArrow walkingArrow)),
      ∀ i : Bool,
        omegaComp k (ptArrow i) =
          M.adjL (omegaComp (M.tensorMap (omegaId walkingArrow) (ptArrow i))
            (M.leftUnitor (M.tensor walkingArrow terminalOmegaCat)).toFun) := by
  rintro ⟨k, hk⟩
  let w : OmegaFunctor (M.tensor walkingArrow (M.tensor walkingArrow terminalOmegaCat))
      (M.tensor walkingArrow walkingArrow) := M.adjLInv k
  let s : OmegaFunctor (M.tensor walkingArrow walkingArrow) (M.tensor walkingArrow walkingArrow) :=
    omegaComp w (M.tensorMap (omegaId walkingArrow) (M.rightUnitor walkingArrow).invFun)
  let τ : OmegaFunctor graySquare graySquare :=
    omegaComp M.squareIso.toFun (omegaComp s M.squareIso.invFun)
  apply no_graySquare_swap
  refine ⟨τ, fun i j => ?_⟩
  let p0 : (M.tensor terminalOmegaCat terminalOmegaCat).Cell 0 :=
    (M.leftUnitor terminalOmegaCat).invFun.mapCell 0 PUnit.unit
  let q0 : (M.tensor terminalOmegaCat terminalOmegaCat).Cell 0 :=
    (M.rightUnitor terminalOmegaCat).invFun.mapCell 0 PUnit.unit
  have hpq : q0 = p0 := tensor_unit_unit_cell0_eq M q0 p0
  have h1 : M.squareIso.invFun.mapCell 0 (sqVertex i j) =
      (M.tensorMap (ptArrow i) (ptArrow j)).mapCell 0 p0 := by
    rw [← M.squareIso_vertex i j]
    exact congrArg (fun F : OmegaFunctor _ _ => F.mapCell 0 ((M.tensorMap (ptArrow i) (ptArrow j)).mapCell 0 p0))
      M.squareIso.left_inv
  have h2 : omegaComp s (M.tensorMap (ptArrow i) (ptArrow j)) =
      omegaComp (M.tensorMap (ptArrow j) (ptArrow i))
        (omegaComp (M.rightUnitor terminalOmegaCat).invFun (M.leftUnitor terminalOmegaCat).toFun) := by
    have hsplit :
        omegaComp (M.tensorMap (omegaId walkingArrow) (M.rightUnitor walkingArrow).invFun)
          (M.tensorMap (ptArrow i) (ptArrow j)) =
        omegaComp (M.tensorMap (ptArrow i) (omegaId (M.tensor walkingArrow terminalOmegaCat)))
          (M.tensorMap (omegaId terminalOmegaCat)
            (omegaComp (M.rightUnitor walkingArrow).invFun (ptArrow j))) := by
      rw [← M.tensorMap_comp, ← M.tensorMap_comp]
      rfl
    have hwk :
        omegaComp w (M.tensorMap (ptArrow i) (omegaId (M.tensor walkingArrow terminalOmegaCat))) =
        omegaComp (M.tensorMap (omegaId walkingArrow) (ptArrow i))
          (M.leftUnitor (M.tensor walkingArrow terminalOmegaCat)).toFun := by
      change omegaComp (M.adjLInv k) (M.tensorMap (ptArrow i) (omegaId _)) = _
      rw [M.adjLInv_nat_left k (ptArrow i), hk i, M.adjL_left_inv]
    calc
      omegaComp s (M.tensorMap (ptArrow i) (ptArrow j))
          = omegaComp w (omegaComp (M.tensorMap (omegaId walkingArrow) (M.rightUnitor walkingArrow).invFun)
              (M.tensorMap (ptArrow i) (ptArrow j))) := rfl
      _ = omegaComp (omegaComp w (M.tensorMap (ptArrow i) (omegaId (M.tensor walkingArrow terminalOmegaCat))))
            (M.tensorMap (omegaId terminalOmegaCat)
              (omegaComp (M.rightUnitor walkingArrow).invFun (ptArrow j))) := by
            rw [hsplit]; rfl
      _ = omegaComp (M.tensorMap (omegaId walkingArrow) (ptArrow i))
            (omegaComp (M.leftUnitor (M.tensor walkingArrow terminalOmegaCat)).toFun
              (M.tensorMap (omegaId terminalOmegaCat)
                (omegaComp (M.rightUnitor walkingArrow).invFun (ptArrow j)))) := by
            rw [hwk]; rfl
      _ = omegaComp (M.tensorMap (omegaId walkingArrow) (ptArrow i))
            (omegaComp (omegaComp (M.rightUnitor walkingArrow).invFun (ptArrow j))
              (M.leftUnitor terminalOmegaCat).toFun) := by
            rw [M.leftUnitor_nat]
      _ = omegaComp (M.tensorMap (omegaId walkingArrow) (ptArrow i))
            (omegaComp (omegaComp (M.tensorMap (ptArrow j) (omegaId terminalOmegaCat))
              (M.rightUnitor terminalOmegaCat).invFun) (M.leftUnitor terminalOmegaCat).toFun) := by
            rw [rightUnitor_inv_nat M (ptArrow j)]
      _ = omegaComp (omegaComp (M.tensorMap (omegaId walkingArrow) (ptArrow i))
            (M.tensorMap (ptArrow j) (omegaId terminalOmegaCat)))
            (omegaComp (M.rightUnitor terminalOmegaCat).invFun (M.leftUnitor terminalOmegaCat).toFun) := rfl
      _ = omegaComp (M.tensorMap (ptArrow j) (ptArrow i))
            (omegaComp (M.rightUnitor terminalOmegaCat).invFun (M.leftUnitor terminalOmegaCat).toFun) := by
            rw [← M.tensorMap_comp]; rfl
  have h3 : s.mapCell 0 ((M.tensorMap (ptArrow i) (ptArrow j)).mapCell 0 p0) =
      (M.tensorMap (ptArrow j) (ptArrow i)).mapCell 0 p0 := by
    have happ := congrArg (fun F : OmegaFunctor _ _ => F.mapCell 0 p0) h2
    change s.mapCell 0 ((M.tensorMap (ptArrow i) (ptArrow j)).mapCell 0 p0) =
      (M.tensorMap (ptArrow j) (ptArrow i)).mapCell 0
        ((M.rightUnitor terminalOmegaCat).invFun.mapCell 0
          ((M.leftUnitor terminalOmegaCat).toFun.mapCell 0 p0)) at happ
    rw [happ]
    have hunit : (M.leftUnitor terminalOmegaCat).toFun.mapCell 0 p0 = PUnit.unit := rfl
    rw [hunit]
    exact congrArg ((M.tensorMap (ptArrow j) (ptArrow i)).mapCell 0) hpq
  change M.squareIso.toFun.mapCell 0 (s.mapCell 0 (M.squareIso.invFun.mapCell 0 (sqVertex i j))) =
    sqVertex j i
  rw [h1, h3]
  exact M.squareIso_vertex j i

private theorem no_lax_right_square_map (M : LaxGrayMonoidal) :
    ¬ ∃ k : OmegaFunctor walkingArrow
          (M.homR (M.tensor terminalOmegaCat walkingArrow) (M.tensor walkingArrow walkingArrow)),
      ∀ i : Bool,
        omegaComp k (ptArrow i) =
          M.adjR (omegaComp (M.tensorMap (ptArrow i) (omegaId walkingArrow))
            (M.rightUnitor (M.tensor terminalOmegaCat walkingArrow)).toFun) := by
  rintro ⟨k, hk⟩
  let w : OmegaFunctor (M.tensor (M.tensor terminalOmegaCat walkingArrow) walkingArrow)
      (M.tensor walkingArrow walkingArrow) := M.adjRInv k
  let s : OmegaFunctor (M.tensor walkingArrow walkingArrow) (M.tensor walkingArrow walkingArrow) :=
    omegaComp w (M.tensorMap (M.leftUnitor walkingArrow).invFun (omegaId walkingArrow))
  let τ : OmegaFunctor graySquare graySquare :=
    omegaComp M.squareIso.toFun (omegaComp s M.squareIso.invFun)
  apply no_graySquare_swap
  refine ⟨τ, fun i j => ?_⟩
  let p0 : (M.tensor terminalOmegaCat terminalOmegaCat).Cell 0 :=
    (M.leftUnitor terminalOmegaCat).invFun.mapCell 0 PUnit.unit
  have h1 : M.squareIso.invFun.mapCell 0 (sqVertex i j) =
      (M.tensorMap (ptArrow i) (ptArrow j)).mapCell 0 p0 := by
    rw [← M.squareIso_vertex i j]
    exact congrArg (fun F : OmegaFunctor _ _ => F.mapCell 0 ((M.tensorMap (ptArrow i) (ptArrow j)).mapCell 0 p0))
      M.squareIso.left_inv
  have h2 : omegaComp s (M.tensorMap (ptArrow i) (ptArrow j)) =
      omegaComp (M.tensorMap (ptArrow j) (ptArrow i))
        (omegaComp (M.leftUnitor terminalOmegaCat).invFun (M.rightUnitor terminalOmegaCat).toFun) := by
    have hsplit :
        omegaComp (M.tensorMap (M.leftUnitor walkingArrow).invFun (omegaId walkingArrow))
          (M.tensorMap (ptArrow i) (ptArrow j)) =
        omegaComp (M.tensorMap (omegaId (M.tensor terminalOmegaCat walkingArrow)) (ptArrow j))
          (M.tensorMap (omegaComp (M.leftUnitor walkingArrow).invFun (ptArrow i))
            (omegaId terminalOmegaCat)) := by
      rw [← M.tensorMap_comp, ← M.tensorMap_comp]
      rfl
    have hwk :
        omegaComp w (M.tensorMap (omegaId (M.tensor terminalOmegaCat walkingArrow)) (ptArrow j)) =
        omegaComp (M.tensorMap (ptArrow j) (omegaId walkingArrow))
          (M.rightUnitor (M.tensor terminalOmegaCat walkingArrow)).toFun := by
      change omegaComp (M.adjRInv k) (M.tensorMap (omegaId _) (ptArrow j)) = _
      rw [M.adjRInv_nat_left k (ptArrow j), hk j, M.adjR_left_inv]
    calc
      omegaComp s (M.tensorMap (ptArrow i) (ptArrow j))
          = omegaComp w (omegaComp (M.tensorMap (M.leftUnitor walkingArrow).invFun (omegaId walkingArrow))
              (M.tensorMap (ptArrow i) (ptArrow j))) := rfl
      _ = omegaComp (omegaComp w (M.tensorMap (omegaId (M.tensor terminalOmegaCat walkingArrow)) (ptArrow j)))
            (M.tensorMap (omegaComp (M.leftUnitor walkingArrow).invFun (ptArrow i))
              (omegaId terminalOmegaCat)) := by
            rw [hsplit]; rfl
      _ = omegaComp (M.tensorMap (ptArrow j) (omegaId walkingArrow))
            (omegaComp (M.rightUnitor (M.tensor terminalOmegaCat walkingArrow)).toFun
              (M.tensorMap (omegaComp (M.leftUnitor walkingArrow).invFun (ptArrow i))
                (omegaId terminalOmegaCat))) := by
            rw [hwk]; rfl
      _ = omegaComp (M.tensorMap (ptArrow j) (omegaId walkingArrow))
            (omegaComp (omegaComp (M.leftUnitor walkingArrow).invFun (ptArrow i))
              (M.rightUnitor terminalOmegaCat).toFun) := by
            rw [M.rightUnitor_nat]
      _ = omegaComp (M.tensorMap (ptArrow j) (omegaId walkingArrow))
            (omegaComp (omegaComp (M.tensorMap (omegaId terminalOmegaCat) (ptArrow i))
              (M.leftUnitor terminalOmegaCat).invFun) (M.rightUnitor terminalOmegaCat).toFun) := by
            rw [leftUnitor_inv_nat M (ptArrow i)]
      _ = omegaComp (omegaComp (M.tensorMap (ptArrow j) (omegaId walkingArrow))
            (M.tensorMap (omegaId terminalOmegaCat) (ptArrow i)))
            (omegaComp (M.leftUnitor terminalOmegaCat).invFun (M.rightUnitor terminalOmegaCat).toFun) := rfl
      _ = omegaComp (M.tensorMap (ptArrow j) (ptArrow i))
            (omegaComp (M.leftUnitor terminalOmegaCat).invFun (M.rightUnitor terminalOmegaCat).toFun) := by
            rw [← M.tensorMap_comp]; rfl
  have h3 : s.mapCell 0 ((M.tensorMap (ptArrow i) (ptArrow j)).mapCell 0 p0) =
      (M.tensorMap (ptArrow j) (ptArrow i)).mapCell 0 p0 := by
    have happ := congrArg (fun F : OmegaFunctor _ _ => F.mapCell 0 p0) h2
    change s.mapCell 0 ((M.tensorMap (ptArrow i) (ptArrow j)).mapCell 0 p0) =
      (M.tensorMap (ptArrow j) (ptArrow i)).mapCell 0
        ((M.leftUnitor terminalOmegaCat).invFun.mapCell 0
          ((M.rightUnitor terminalOmegaCat).toFun.mapCell 0 p0)) at happ
    rw [happ]
    rfl
  change M.squareIso.toFun.mapCell 0 (s.mapCell 0 (M.squareIso.invFun.mapCell 0 (sqVertex i j))) =
    sqVertex j i
  rw [h1, h3]
  exact M.squareIso_vertex j i

/-! ## Section 4: Part 2 — Non-enrichment of the Gray tensor product -/

private theorem no_homL_enrichment (M : LaxGrayMonoidal) :
    ¬ ∃ Φ : OmegaFunctor (M.homL terminalOmegaCat walkingArrow)
          (M.homL (M.tensor walkingArrow terminalOmegaCat) (M.tensor walkingArrow walkingArrow)),
      ∀ i : Bool,
        omegaComp Φ (M.adjL (omegaComp (ptArrow i) (M.rightUnitor terminalOmegaCat).toFun)) =
          M.adjL (omegaComp (M.tensorMap (omegaId walkingArrow) (ptArrow i))
            (M.leftUnitor (M.tensor walkingArrow terminalOmegaCat)).toFun) := by
  rintro ⟨Φ, hΦ⟩
  apply no_lax_left_square_map M
  refine ⟨omegaComp Φ (M.adjL (M.rightUnitor walkingArrow).toFun), fun i => ?_⟩
  have hu : omegaComp (M.adjL (M.rightUnitor walkingArrow).toFun) (ptArrow i) =
      M.adjL (omegaComp (ptArrow i) (M.rightUnitor terminalOmegaCat).toFun) := by
    rw [M.adjL_nat_left, M.rightUnitor_nat (ptArrow i)]
  change omegaComp Φ (omegaComp (M.adjL (M.rightUnitor walkingArrow).toFun) (ptArrow i)) = _
  rw [hu, hΦ i]

private theorem no_homR_enrichment (M : LaxGrayMonoidal) :
    ¬ ∃ Ψ : OmegaFunctor (M.homR terminalOmegaCat walkingArrow)
          (M.homR (M.tensor terminalOmegaCat walkingArrow) (M.tensor walkingArrow walkingArrow)),
      ∀ i : Bool,
        omegaComp Ψ (M.adjR (omegaComp (ptArrow i) (M.leftUnitor terminalOmegaCat).toFun)) =
          M.adjR (omegaComp (M.tensorMap (ptArrow i) (omegaId walkingArrow))
            (M.rightUnitor (M.tensor terminalOmegaCat walkingArrow)).toFun) := by
  rintro ⟨Ψ, hΨ⟩
  apply no_lax_right_square_map M
  refine ⟨omegaComp Ψ (M.adjR (M.leftUnitor walkingArrow).toFun), fun i => ?_⟩
  have hu : omegaComp (M.adjR (M.leftUnitor walkingArrow).toFun) (ptArrow i) =
      M.adjR (omegaComp (ptArrow i) (M.leftUnitor terminalOmegaCat).toFun) := by
    rw [M.adjR_nat_left, M.leftUnitor_nat (ptArrow i)]
  change omegaComp Ψ (omegaComp (M.adjR (M.leftUnitor walkingArrow).toFun) (ptArrow i)) = _
  rw [hu, hΨ i]

private def prodOmegaFst (A B : StrictOmegaCat) : OmegaFunctor (prodOmegaCat A B) A where
  mapCell _ p := p.1
  map_src _ _ := rfl
  map_tgt _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ _ _ _ _ := rfl

private def prodOmegaSnd (A B : StrictOmegaCat) : OmegaFunctor (prodOmegaCat A B) B where
  mapCell _ p := p.2
  map_src _ _ := rfl
  map_tgt _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ _ _ _ _ := rfl

private theorem no_cartesian_enrichment (M : LaxGrayMonoidal) :
    ¬ ∃ Θ : OmegaFunctor
          (prodOmegaCat (M.homL terminalOmegaCat walkingArrow)
            (M.homL terminalOmegaCat walkingArrow))
          (M.homL (M.tensor terminalOmegaCat terminalOmegaCat) (M.tensor walkingArrow walkingArrow)),
      ∀ i j : Bool,
        omegaComp Θ
          (prodOmegaPair
            (M.adjL (omegaComp (ptArrow i) (M.rightUnitor terminalOmegaCat).toFun))
            (M.adjL (omegaComp (ptArrow j) (M.rightUnitor terminalOmegaCat).toFun))) =
          M.adjL (omegaComp (M.tensorMap (ptArrow i) (ptArrow j))
            (M.leftUnitor (M.tensor terminalOmegaCat terminalOmegaCat)).toFun) := by
  rintro ⟨Θ, hΘ⟩
  let u : OmegaFunctor walkingArrow (M.homL terminalOmegaCat walkingArrow) :=
    M.adjL (M.rightUnitor walkingArrow).toFun
  let P := prodOmegaCat walkingArrow walkingArrow
  let U : OmegaFunctor P
      (prodOmegaCat (M.homL terminalOmegaCat walkingArrow) (M.homL terminalOmegaCat walkingArrow)) :=
    prodOmegaPair (omegaComp u (prodOmegaFst walkingArrow walkingArrow))
      (omegaComp u (prodOmegaSnd walkingArrow walkingArrow))
  let K : OmegaFunctor P
      (M.homL (M.tensor terminalOmegaCat terminalOmegaCat) (M.tensor walkingArrow walkingArrow)) :=
    omegaComp Θ U
  let W : OmegaFunctor (M.tensor P (M.tensor terminalOmegaCat terminalOmegaCat))
      (M.tensor walkingArrow walkingArrow) := M.adjLInv K
  let E : OmegaFunctor P graySquare :=
    omegaComp M.squareIso.toFun
      (omegaComp W
        (omegaComp (M.tensorMap (omegaId P) (M.leftUnitor terminalOmegaCat).invFun)
          (M.rightUnitor P).invFun))
  have hE0 : ∀ i j : Bool, E.mapCell 0 (i, j) = sqVertex i j := by
    intro i j
    let ptij : OmegaFunctor terminalOmegaCat P := prodOmegaPair (ptArrow i) (ptArrow j)
    have hUij : omegaComp U ptij =
        prodOmegaPair
          (M.adjL (omegaComp (ptArrow i) (M.rightUnitor terminalOmegaCat).toFun))
          (M.adjL (omegaComp (ptArrow j) (M.rightUnitor terminalOmegaCat).toFun)) := by
      have hi : omegaComp u (ptArrow i) =
          M.adjL (omegaComp (ptArrow i) (M.rightUnitor terminalOmegaCat).toFun) := by
        change omegaComp (M.adjL (M.rightUnitor walkingArrow).toFun) (ptArrow i) = _
        rw [M.adjL_nat_left, M.rightUnitor_nat (ptArrow i)]
      have hj : omegaComp u (ptArrow j) =
          M.adjL (omegaComp (ptArrow j) (M.rightUnitor terminalOmegaCat).toFun) := by
        change omegaComp (M.adjL (M.rightUnitor walkingArrow).toFun) (ptArrow j) = _
        rw [M.adjL_nat_left, M.rightUnitor_nat (ptArrow j)]
      apply omegaFunctor_ext
      intro n x
      exact Prod.ext
        (congrArg (fun F : OmegaFunctor _ _ => F.mapCell n x) hi)
        (congrArg (fun F : OmegaFunctor _ _ => F.mapCell n x) hj)
    have hKij : omegaComp K ptij =
        M.adjL (omegaComp (M.tensorMap (ptArrow i) (ptArrow j))
          (M.leftUnitor (M.tensor terminalOmegaCat terminalOmegaCat)).toFun) := by
      change omegaComp Θ (omegaComp U ptij) = _
      rw [hUij, hΘ i j]
    have hsplit :
        omegaComp (M.tensorMap (omegaId P) (M.leftUnitor terminalOmegaCat).invFun)
          (omegaComp (M.rightUnitor P).invFun ptij) =
        omegaComp (M.tensorMap ptij (omegaId (M.tensor terminalOmegaCat terminalOmegaCat)))
          (omegaComp (M.tensorMap (omegaId terminalOmegaCat) (M.leftUnitor terminalOmegaCat).invFun)
            (M.rightUnitor terminalOmegaCat).invFun) := by
      rw [rightUnitor_inv_nat M ptij]
      change omegaComp (omegaComp (M.tensorMap (omegaId P) (M.leftUnitor terminalOmegaCat).invFun)
          (M.tensorMap ptij (omegaId terminalOmegaCat))) (M.rightUnitor terminalOmegaCat).invFun =
        omegaComp (omegaComp (M.tensorMap ptij (omegaId (M.tensor terminalOmegaCat terminalOmegaCat)))
          (M.tensorMap (omegaId terminalOmegaCat) (M.leftUnitor terminalOmegaCat).invFun))
          (M.rightUnitor terminalOmegaCat).invFun
      rw [← M.tensorMap_comp, ← M.tensorMap_comp]
      rfl
    have hWpt : omegaComp W
        (omegaComp (M.tensorMap (omegaId P) (M.leftUnitor terminalOmegaCat).invFun)
          (omegaComp (M.rightUnitor P).invFun ptij)) =
        omegaComp (M.tensorMap (ptArrow i) (ptArrow j))
          (omegaComp (M.leftUnitor terminalOmegaCat).invFun
            (omegaComp (M.leftUnitor terminalOmegaCat).toFun
              (M.rightUnitor terminalOmegaCat).invFun)) := by
      rw [hsplit]
      change omegaComp (omegaComp (M.adjLInv K) (M.tensorMap ptij (omegaId _)))
        (omegaComp (M.tensorMap (omegaId terminalOmegaCat) (M.leftUnitor terminalOmegaCat).invFun)
          (M.rightUnitor terminalOmegaCat).invFun) = _
      rw [M.adjLInv_nat_left K ptij, hKij, M.adjL_left_inv]
      change omegaComp (M.tensorMap (ptArrow i) (ptArrow j))
        (omegaComp (omegaComp (M.leftUnitor (M.tensor terminalOmegaCat terminalOmegaCat)).toFun
          (M.tensorMap (omegaId terminalOmegaCat) (M.leftUnitor terminalOmegaCat).invFun))
          (M.rightUnitor terminalOmegaCat).invFun) = _
      rw [M.leftUnitor_nat (M.leftUnitor terminalOmegaCat).invFun]
      rfl
    have hval := congrArg (fun F : OmegaFunctor _ _ => F.mapCell 0 PUnit.unit) hWpt
    change M.squareIso.toFun.mapCell 0
      (W.mapCell 0 ((M.tensorMap (omegaId P) (M.leftUnitor terminalOmegaCat).invFun).mapCell 0
        ((M.rightUnitor P).invFun.mapCell 0 (ptij.mapCell 0 PUnit.unit)))) = sqVertex i j
    change W.mapCell 0 ((M.tensorMap (omegaId P) (M.leftUnitor terminalOmegaCat).invFun).mapCell 0
        ((M.rightUnitor P).invFun.mapCell 0 (ptij.mapCell 0 PUnit.unit))) =
      (M.tensorMap (ptArrow i) (ptArrow j)).mapCell 0
        ((M.leftUnitor terminalOmegaCat).invFun.mapCell 0 PUnit.unit) at hval
    rw [hval]
    exact M.squareIso_vertex i j
  have he0 : E.mapCell 1 (Arrow1.arr, Arrow1.id0) = Square1.e0 := by
    have hs : sq1Src (E.mapCell 1 (Arrow1.arr, Arrow1.id0)) = Square0.v00 :=
      (E.map_src 0 (Arrow1.arr, Arrow1.id0)).symm.trans (hE0 false false)
    have ht : sq1Tgt (E.mapCell 1 (Arrow1.arr, Arrow1.id0)) = Square0.v10 :=
      (E.map_tgt 0 (Arrow1.arr, Arrow1.id0)).symm.trans (hE0 true false)
    cases h : E.mapCell 1 (Arrow1.arr, Arrow1.id0) with
    | e0 => rfl
    | id00 | id10 | id01 | id11 | e1 | f0 | f1 | pathTop | pathBot =>
      rw [h] at hs ht
      first | (solve | cases hs) | (solve | cases ht)
  have hf1 : E.mapCell 1 (Arrow1.id1, Arrow1.arr) = Square1.f1 := by
    have hs : sq1Src (E.mapCell 1 (Arrow1.id1, Arrow1.arr)) = Square0.v10 :=
      (E.map_src 0 (Arrow1.id1, Arrow1.arr)).symm.trans (hE0 true false)
    have ht : sq1Tgt (E.mapCell 1 (Arrow1.id1, Arrow1.arr)) = Square0.v11 :=
      (E.map_tgt 0 (Arrow1.id1, Arrow1.arr)).symm.trans (hE0 true true)
    cases h : E.mapCell 1 (Arrow1.id1, Arrow1.arr) with
    | f1 => rfl
    | id00 | id10 | id01 | id11 | e0 | e1 | f0 | pathTop | pathBot =>
      rw [h] at hs ht
      first | (solve | cases hs) | (solve | cases ht)
  have hf0 : E.mapCell 1 (Arrow1.id0, Arrow1.arr) = Square1.f0 := by
    have hs : sq1Src (E.mapCell 1 (Arrow1.id0, Arrow1.arr)) = Square0.v00 :=
      (E.map_src 0 (Arrow1.id0, Arrow1.arr)).symm.trans (hE0 false false)
    have ht : sq1Tgt (E.mapCell 1 (Arrow1.id0, Arrow1.arr)) = Square0.v01 :=
      (E.map_tgt 0 (Arrow1.id0, Arrow1.arr)).symm.trans (hE0 false true)
    cases h : E.mapCell 1 (Arrow1.id0, Arrow1.arr) with
    | f0 => rfl
    | id00 | id10 | id01 | id11 | e0 | e1 | f1 | pathTop | pathBot =>
      rw [h] at hs ht
      first | (solve | cases hs) | (solve | cases ht)
  have he1 : E.mapCell 1 (Arrow1.arr, Arrow1.id1) = Square1.e1 := by
    have hs : sq1Src (E.mapCell 1 (Arrow1.arr, Arrow1.id1)) = Square0.v01 :=
      (E.map_src 0 (Arrow1.arr, Arrow1.id1)).symm.trans (hE0 false true)
    have ht : sq1Tgt (E.mapCell 1 (Arrow1.arr, Arrow1.id1)) = Square0.v11 :=
      (E.map_tgt 0 (Arrow1.arr, Arrow1.id1)).symm.trans (hE0 true true)
    cases h : E.mapCell 1 (Arrow1.arr, Arrow1.id1) with
    | e1 => rfl
    | id00 | id10 | id01 | id11 | e0 | f0 | f1 | pathTop | pathBot =>
      rw [h] at hs ht
      first | (solve | cases hs) | (solve | cases ht)
  have hbot : E.mapCell 1 (Arrow1.arr, Arrow1.arr) = Square1.pathBot := by
    have hcomp := E.map_comp 1 0 (Nat.lt_succ_self 0)
      (Arrow1.id1, Arrow1.arr) (Arrow1.arr, Arrow1.id0) rfl
      (by change sq1Tgt (E.mapCell 1 (Arrow1.arr, Arrow1.id0)) =
            sq1Src (E.mapCell 1 (Arrow1.id1, Arrow1.arr))
          rw [he0, hf1]; rfl)
    change E.mapCell 1 (Arrow1.arr, Arrow1.arr) =
      sq1Comp (E.mapCell 1 (Arrow1.id1, Arrow1.arr)) (E.mapCell 1 (Arrow1.arr, Arrow1.id0)) at hcomp
    rw [hf1, he0] at hcomp
    exact hcomp
  have htop : E.mapCell 1 (Arrow1.arr, Arrow1.arr) = Square1.pathTop := by
    have hcomp := E.map_comp 1 0 (Nat.lt_succ_self 0)
      (Arrow1.arr, Arrow1.id1) (Arrow1.id0, Arrow1.arr) rfl
      (by change sq1Tgt (E.mapCell 1 (Arrow1.id0, Arrow1.arr)) =
            sq1Src (E.mapCell 1 (Arrow1.arr, Arrow1.id1))
          rw [hf0, he1]; rfl)
    change E.mapCell 1 (Arrow1.arr, Arrow1.arr) =
      sq1Comp (E.mapCell 1 (Arrow1.arr, Arrow1.id1)) (E.mapCell 1 (Arrow1.id0, Arrow1.arr)) at hcomp
    rw [he1, hf0] at hcomp
    exact hcomp
  have hcontra : Square1.pathBot = Square1.pathTop := hbot.symm.trans htop
  cases hcontra

/-! ## Section 5: Part 3 — Pointwise monoidal structure on `Fun(C, ω-Cat)` -/

private def constDiagram (C X : StrictOmegaCat) : StrictDiagram C where
  obj _ := X
  map _ := omegaId X
  map_id x := by
    have hgen : ∀ (a b : C.Cell 0) (ha : a = x) (hb : b = x),
        omegaId X = Eq.rec (motive := fun _ _ => OmegaFunctor X X)
          (Eq.rec (motive := fun _ _ => OmegaFunctor X X) (omegaId X) hb.symm) ha.symm := by
      intro a b ha hb; subst ha; subst hb; rfl
    exact hgen _ _ (C.src_id 0 x) (C.tgt_id 0 x)
  map_comp g f h := by
    have hgen : ∀ (a b c d e : C.Cell 0) (ha : a = c) (hb : b = e) (hd : d = C.src 0 g),
        omegaId X = Eq.rec (motive := fun _ _ => OmegaFunctor X X)
          (Eq.rec (motive := fun _ _ => OmegaFunctor X X)
            (omegaComp (omegaId X) (Eq.rec (motive := fun _ _ => OmegaFunctor X X) (omegaId X) hd))
            hb.symm) ha.symm := by
      intro a b c d e ha hb hd; subst ha; subst hb; subst hd; rfl
    exact hgen _ _ _ _ _ (C.comp_src_eq 0 g f h) (C.comp_tgt_eq 0 g f h) h

private theorem strictNatTrans_ext {C : StrictOmegaCat} {F G : StrictDiagram C}
    {α β : StrictNatTrans F G}
    (h : ∀ x : C.Cell 0, α.app x = β.app x) : α = β := by
  cases α
  cases β
  have ha : _ = _ := funext h
  cases ha
  rfl

private def pointwiseStrictFunMonoidal (M : LaxGrayMonoidal) (C : StrictOmegaCat) :
    StrictFunMonoidal C where
  tensor := pointwiseTensorDiagram M C
  unit := constDiagram C terminalOmegaCat
  tensorTrans α β :=
    { app := fun x => M.tensorMap (α.app x) (β.app x)
      naturality := fun f => by
        change omegaComp (M.tensorMap _ _) (M.tensorMap _ _) =
          omegaComp (M.tensorMap _ _) (M.tensorMap _ _)
        rw [← M.tensorMap_comp, ← M.tensorMap_comp, α.naturality f, β.naturality f] }
  tensorTrans_id F G :=
    strictNatTrans_ext (fun x => M.tensorMap_id (F.obj x) (G.obj x))
  tensorTrans_comp β₁ α₁ β₂ α₂ :=
    strictNatTrans_ext (fun x => M.tensorMap_comp (β₁.app x) (α₁.app x) (β₂.app x) (α₂.app x))
  assoc F G H :=
    { toTrans :=
        { app := fun x => (M.assoc (F.obj x) (G.obj x) (H.obj x)).toFun
          naturality := fun f => (M.assoc_nat (F.map f) (G.map f) (H.map f)).symm }
      invTrans :=
        { app := fun x => (M.assoc (F.obj x) (G.obj x) (H.obj x)).invFun
          naturality := fun f => by
            let a1 := M.assoc (F.obj (C.src 0 f)) (G.obj (C.src 0 f)) (H.obj (C.src 0 f))
            let a2 := M.assoc (F.obj (C.tgt 0 f)) (G.obj (C.tgt 0 f)) (H.obj (C.tgt 0 f))
            have hnat := M.assoc_nat (F.map f) (G.map f) (H.map f)
            have h2 := congrArg (fun g => omegaComp a2.invFun (omegaComp g a1.invFun)) hnat
            have hL : omegaComp a2.invFun
                (omegaComp (omegaComp a2.toFun (M.tensorMap (M.tensorMap (F.map f) (G.map f)) (H.map f)))
                  a1.invFun) =
                omegaComp (M.tensorMap (M.tensorMap (F.map f) (G.map f)) (H.map f)) a1.invFun := by
              have ha : omegaComp a2.invFun
                  (omegaComp (omegaComp a2.toFun (M.tensorMap (M.tensorMap (F.map f) (G.map f)) (H.map f)))
                    a1.invFun) =
                  omegaComp (omegaComp a2.invFun a2.toFun)
                    (omegaComp (M.tensorMap (M.tensorMap (F.map f) (G.map f)) (H.map f)) a1.invFun) :=
                omegaFunctor_ext (fun _ _ => rfl)
              rw [ha, a2.left_inv]
              rfl
            have hR : omegaComp a2.invFun
                (omegaComp (omegaComp (M.tensorMap (F.map f) (M.tensorMap (G.map f) (H.map f))) a1.toFun)
                  a1.invFun) =
                omegaComp a2.invFun (M.tensorMap (F.map f) (M.tensorMap (G.map f) (H.map f))) := by
              have ha : omegaComp a2.invFun
                  (omegaComp (omegaComp (M.tensorMap (F.map f) (M.tensorMap (G.map f) (H.map f))) a1.toFun)
                    a1.invFun) =
                  omegaComp a2.invFun
                    (omegaComp (M.tensorMap (F.map f) (M.tensorMap (G.map f) (H.map f)))
                      (omegaComp a1.toFun a1.invFun)) :=
                omegaFunctor_ext (fun _ _ => rfl)
              rw [ha, a1.right_inv]
              rfl
            exact hL.symm.trans (h2.trans hR) }
      left_inv := strictNatTrans_ext (fun x => (M.assoc (F.obj x) (G.obj x) (H.obj x)).left_inv)
      right_inv := strictNatTrans_ext (fun x => (M.assoc (F.obj x) (G.obj x) (H.obj x)).right_inv) }
  assoc_nat α β γ :=
    strictNatTrans_ext (fun x => M.assoc_nat (α.app x) (β.app x) (γ.app x))
  leftUnitor F :=
    { toTrans :=
        { app := fun x => (M.leftUnitor (F.obj x)).toFun
          naturality := fun f => (M.leftUnitor_nat (F.map f)).symm }
      invTrans :=
        { app := fun x => (M.leftUnitor (F.obj x)).invFun
          naturality := fun f => (leftUnitor_inv_nat M (F.map f)).symm }
      left_inv := strictNatTrans_ext (fun x => (M.leftUnitor (F.obj x)).left_inv)
      right_inv := strictNatTrans_ext (fun x => (M.leftUnitor (F.obj x)).right_inv) }
  leftUnitor_nat α :=
    strictNatTrans_ext (fun x => M.leftUnitor_nat (α.app x))
  rightUnitor F :=
    { toTrans :=
        { app := fun x => (M.rightUnitor (F.obj x)).toFun
          naturality := fun f => (M.rightUnitor_nat (F.map f)).symm }
      invTrans :=
        { app := fun x => (M.rightUnitor (F.obj x)).invFun
          naturality := fun f => (rightUnitor_inv_nat M (F.map f)).symm }
      left_inv := strictNatTrans_ext (fun x => (M.rightUnitor (F.obj x)).left_inv)
      right_inv := strictNatTrans_ext (fun x => (M.rightUnitor (F.obj x)).right_inv) }
  rightUnitor_nat α :=
    strictNatTrans_ext (fun x => M.rightUnitor_nat (α.app x))
  pentagon F G H K :=
    strictNatTrans_ext (fun x => M.pentagon (F.obj x) (G.obj x) (H.obj x) (K.obj x))
  triangle F G :=
    strictNatTrans_ext (fun x => M.triangle (F.obj x) (G.obj x))

/-! ## Section 6: Part 4 — No pointwise tensor on lax transformations `Fun_lax(𝕀, ω-Cat)` -/

private theorem no_pointwise_laxL (M : LaxGrayMonoidal) :
    ¬ ∃ tenL : ∀ {F₁ F₂ G₁ G₂ : StrictDiagram walkingArrow},
          LaxTransL M F₁ G₁ → LaxTransL M F₂ G₂ →
            LaxTransL M (pointwiseTensorDiagram M walkingArrow F₁ F₂)
              (pointwiseTensorDiagram M walkingArrow G₁ G₂),
      ∀ {F₁ F₂ G₁ G₂ : StrictDiagram walkingArrow}
        (α : LaxTransL M F₁ G₁) (β : LaxTransL M F₂ G₂) (b : Bool),
        (tenL α β).app b = M.tensorMap (α.app b) (β.app b) := by
  rintro ⟨tenL, htenL⟩
  let F₁ : StrictDiagram walkingArrow := constDiagram walkingArrow walkingArrow
  let F₂ : StrictDiagram walkingArrow := constDiagram walkingArrow terminalOmegaCat
  let α : LaxTransL M F₁ F₁ :=
    { app := fun _ => omegaId walkingArrow
      lax := omegaComp (M.adjL (M.leftUnitor walkingArrow).toFun) (toTerminal walkingArrow)
      lax_src := rfl
      lax_tgt := rfl }
  let β : LaxTransL M F₂ F₁ :=
    { app := fun b => ptArrow b
      lax := M.adjL (M.rightUnitor walkingArrow).toFun
      lax_src := by
        change omegaComp (M.adjL (M.rightUnitor walkingArrow).toFun) (ptArrow false) =
          M.adjL (omegaComp (ptArrow false) (M.leftUnitor terminalOmegaCat).toFun)
        rw [M.adjL_nat_left, M.rightUnitor_nat (ptArrow false)]
        have hlu : (M.rightUnitor terminalOmegaCat).toFun = (M.leftUnitor terminalOmegaCat).toFun :=
          eq_toTerminal _ _
        rw [hlu]
      lax_tgt := by
        change omegaComp (M.adjL (M.rightUnitor walkingArrow).toFun) (ptArrow true) =
          M.adjL (omegaComp (ptArrow true) (M.leftUnitor terminalOmegaCat).toFun)
        rw [M.adjL_nat_left, M.rightUnitor_nat (ptArrow true)]
        have hlu : (M.rightUnitor terminalOmegaCat).toFun = (M.leftUnitor terminalOmegaCat).toFun :=
          eq_toTerminal _ _
        rw [hlu] }
  let γ := tenL α β
  apply no_lax_left_square_map M
  refine ⟨γ.lax, fun i => ?_⟩
  cases i with
  | false =>
    have hsrc := γ.lax_src
    rw [htenL α β false] at hsrc
    change omegaComp γ.lax (ptArrow false) =
      M.adjL (omegaComp (omegaComp (M.tensorMap (omegaId walkingArrow) (omegaId walkingArrow))
        (M.tensorMap (omegaId walkingArrow) (ptArrow false)))
        (M.leftUnitor (M.tensor walkingArrow terminalOmegaCat)).toFun) at hsrc
    rw [M.tensorMap_id] at hsrc
    exact hsrc
  | true =>
    have htgt := γ.lax_tgt
    rw [htenL α β true] at htgt
    change omegaComp γ.lax (ptArrow true) =
      M.adjL (omegaComp (omegaComp (M.tensorMap (omegaId walkingArrow) (ptArrow true))
        (M.tensorMap (omegaId walkingArrow) (omegaId terminalOmegaCat)))
        (M.leftUnitor (M.tensor walkingArrow terminalOmegaCat)).toFun) at htgt
    rw [M.tensorMap_id] at htgt
    exact htgt

private theorem no_pointwise_laxR (M : LaxGrayMonoidal) :
    ¬ ∃ tenR : ∀ {F₁ F₂ G₁ G₂ : StrictDiagram walkingArrow},
          LaxTransR M F₁ G₁ → LaxTransR M F₂ G₂ →
            LaxTransR M (pointwiseTensorDiagram M walkingArrow F₁ F₂)
              (pointwiseTensorDiagram M walkingArrow G₁ G₂),
      ∀ {F₁ F₂ G₁ G₂ : StrictDiagram walkingArrow}
        (α : LaxTransR M F₁ G₁) (β : LaxTransR M F₂ G₂) (b : Bool),
        (tenR α β).app b = M.tensorMap (α.app b) (β.app b) := by
  rintro ⟨tenR, htenR⟩
  let F₁ : StrictDiagram walkingArrow := constDiagram walkingArrow terminalOmegaCat
  let F₂ : StrictDiagram walkingArrow := constDiagram walkingArrow walkingArrow
  let α : LaxTransR M F₁ F₂ :=
    { app := fun b => ptArrow b
      lax := M.adjR (M.leftUnitor walkingArrow).toFun
      lax_src := by
        change omegaComp (M.adjR (M.leftUnitor walkingArrow).toFun) (ptArrow false) =
          M.adjR (omegaComp (ptArrow false) (M.rightUnitor terminalOmegaCat).toFun)
        rw [M.adjR_nat_left, M.leftUnitor_nat (ptArrow false)]
        have hru : (M.leftUnitor terminalOmegaCat).toFun = (M.rightUnitor terminalOmegaCat).toFun :=
          eq_toTerminal _ _
        rw [hru]
      lax_tgt := by
        change omegaComp (M.adjR (M.leftUnitor walkingArrow).toFun) (ptArrow true) =
          M.adjR (omegaComp (ptArrow true) (M.rightUnitor terminalOmegaCat).toFun)
        rw [M.adjR_nat_left, M.leftUnitor_nat (ptArrow true)]
        have hru : (M.leftUnitor terminalOmegaCat).toFun = (M.rightUnitor terminalOmegaCat).toFun :=
          eq_toTerminal _ _
        rw [hru] }
  let β : LaxTransR M F₂ F₂ :=
    { app := fun _ => omegaId walkingArrow
      lax := omegaComp (M.adjR (M.rightUnitor walkingArrow).toFun) (toTerminal walkingArrow)
      lax_src := rfl
      lax_tgt := rfl }
  let γ := tenR α β
  apply no_lax_right_square_map M
  refine ⟨γ.lax, fun i => ?_⟩
  cases i with
  | false =>
    have hsrc := γ.lax_src
    rw [htenR α β false] at hsrc
    change omegaComp γ.lax (ptArrow false) =
      M.adjR (omegaComp (omegaComp (M.tensorMap (omegaId walkingArrow) (omegaId walkingArrow))
        (M.tensorMap (ptArrow false) (omegaId walkingArrow)))
        (M.rightUnitor (M.tensor terminalOmegaCat walkingArrow)).toFun) at hsrc
    rw [M.tensorMap_id] at hsrc
    exact hsrc
  | true =>
    have htgt := γ.lax_tgt
    rw [htenR α β true] at htgt
    change omegaComp γ.lax (ptArrow true) =
      M.adjR (omegaComp (omegaComp (M.tensorMap (ptArrow true) (omegaId walkingArrow))
        (M.tensorMap (omegaId terminalOmegaCat) (omegaId walkingArrow)))
        (M.rightUnitor (M.tensor terminalOmegaCat walkingArrow)).toFun) at htgt
    rw [M.tensorMap_id] at htgt
    exact htgt

/-! ## Section 7: Final solution -/

theorem OMA.solution : type_of% @OMA.S_mo_464415.main :=
  ⟨no_graySquare_swap, fun M =>
    ⟨no_homL_enrichment M,
     no_homR_enrichment M,
     no_cartesian_enrichment M,
     fun C => ⟨pointwiseStrictFunMonoidal M C, rfl⟩,
     no_pointwise_laxL M,
     no_pointwise_laxR M⟩⟩
