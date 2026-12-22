import OMAReductions.R_mo_127844_R1

-- Step mo-127844.R1.H3: hypothesis H3 of reduction mo-127844.R1
-- Credit: @vavo

open OMA.S_mo_127844
namespace NerveModel
variable {G : Groupoid} {n : Nat}

private theorem extN {s t : NerveSimplex G n} (v : ∀ i, s.vert i = t.vert i)
    (e : ∀ i j h, s.edge i j h = t.edge i j h) : s = t := by
  cases s
  cases t
  exact (NerveSimplex.mk.injEq ..).mpr ⟨funext v, funext fun i => funext fun j => funext (e i j)⟩

private theorem edgeEq (s : NerveSimplex G n) {i j k l : Fin (n+1)}
    {h : i.val ≤ j.val} {g : k.val ≤ l.val} (a : i = k) (b : j = l) :
    s.edge i j h = s.edge k l g := by cases a; cases b; rfl

private def S (G : Groupoid) : SimplicialSet where
  obj := NerveSimplex G
  face := nerveFace G
  degen := nerveDegen G
  face_face n i j h s := by
    apply extN
    · intro x
      apply congrArg s.vert
      apply Fin.ext
      unfold cosimpFace
      repeat' first | simp only [Fin.val_succ, Fin.val_castSucc] | omega | split
    · intro x y hxy
      apply edgeEq s <;> apply Fin.ext <;> unfold cosimpFace <;>
        (repeat' first | simp only [Fin.val_succ, Fin.val_castSucc] | omega | split)
  degen_degen n i j h s := by
    apply extN
    · intro x
      apply congrArg s.vert
      apply Fin.ext
      unfold cosimpDegen
      repeat' first | simp only [Fin.val_succ, Fin.val_castSucc] | omega | split
    · intro x y hxy
      apply edgeEq s <;> apply Fin.ext <;> unfold cosimpDegen <;>
        (repeat' first | simp only [Fin.val_succ, Fin.val_castSucc] | omega | split)
  face_degen_lt n i j h s := by
    apply extN
    · intro x
      apply congrArg s.vert
      apply Fin.ext
      unfold cosimpFace cosimpDegen
      repeat' first | simp only [Fin.val_succ, Fin.val_castSucc] | omega | split
    · intro x y hxy
      apply edgeEq s <;> apply Fin.ext <;> unfold cosimpFace cosimpDegen <;>
        (repeat' first | simp only [Fin.val_succ, Fin.val_castSucc] | omega | split)
  face_degen_eq_left n i s := by
    apply extN
    · intro x
      apply congrArg s.vert
      apply Fin.ext
      unfold cosimpFace cosimpDegen
      repeat' first | simp only [Fin.val_succ, Fin.val_castSucc] | omega | split
    · intro x y hxy
      apply edgeEq s <;> apply Fin.ext <;> unfold cosimpFace cosimpDegen <;>
        (repeat' first | simp only [Fin.val_succ, Fin.val_castSucc] | omega | split)
  face_degen_eq_right n i s := by
    apply extN
    · intro x
      apply congrArg s.vert
      apply Fin.ext
      unfold cosimpFace cosimpDegen
      repeat' first | simp only [Fin.val_succ, Fin.val_castSucc] | omega | split
    · intro x y hxy
      apply edgeEq s <;> apply Fin.ext <;> unfold cosimpFace cosimpDegen <;>
        (repeat' first | simp only [Fin.val_succ, Fin.val_castSucc] | omega | split)
  face_degen_gt n i j h s := by
    apply extN
    · intro x
      apply congrArg s.vert
      apply Fin.ext
      unfold cosimpFace cosimpDegen
      repeat' first | simp only [Fin.val_succ, Fin.val_castSucc] | omega | split
    · intro x y hxy
      apply edgeEq s <;> apply Fin.ext <;> unfold cosimpFace cosimpDegen <;>
        (repeat' first | simp only [Fin.val_succ, Fin.val_castSucc] | omega | split)

private theorem compEq {a b c d : G.Arr} {u : G.src a = G.tgt b} {v : G.src c = G.tgt d}
    (h : a = c) (k : b = d) : G.comp a b u = G.comp c d v := by cases h; cases k; rfl

private theorem invInv (a : G.Arr) : G.inv (G.inv a) = a := by
  have t := G.comp_assoc (G.inv (G.inv a)) (G.inv a) a (G.src_inv _) (G.src_inv _)
  have h := (G.src_inv (G.inv a)).trans (G.tgt_inv a)
  exact (G.comp_unit_right _).symm.trans
    ((compEq rfl ((congrArg G.unit h).trans (G.comp_inv_left a).symm)).trans
     (t.symm.trans ((compEq ((G.comp_inv_left _).trans (congrArg G.unit (G.src_inv a))) rfl).trans
       (G.comp_unit_left a))))

private theorem cancelR (a b : G.Arr) (h : G.src a = G.tgt b) :
    G.comp (G.comp a b h) (G.inv b) ((G.src_comp _ _ _).trans (G.tgt_inv b).symm) = a := by
  refine (G.comp_assoc _ _ _ h (G.tgt_inv b).symm).trans ?_
  exact (compEq rfl ((G.comp_inv_right b).trans (congrArg G.unit h.symm))).trans (G.comp_unit_right a)

private theorem cancelL (a b : G.Arr) (h : G.src a = G.tgt b) :
    G.comp (G.inv a) (G.comp a b h) ((G.src_inv a).trans (G.tgt_comp _ _ _).symm) = b := by
  refine (G.comp_assoc _ _ _ (G.src_inv a) h).symm.trans ?_
  exact (compEq ((G.comp_inv_left a).trans (congrArg G.unit h)) rfl).trans (G.comp_unit_left b)

private def leg (s : NerveSimplex G n) (k i : Fin (n+1)) : G.Arr :=
  if h : k.val ≤ i.val then s.edge k i h else G.inv (s.edge i k (by omega))

private theorem srcLeg (s : NerveSimplex G n) (k i) : G.src (leg s k i) = s.vert k := by
  unfold leg
  split
  · exact s.src_edge ..
  · exact (G.src_inv _).trans (s.tgt_edge ..)

private theorem tgtLeg (s : NerveSimplex G n) (k i) : G.tgt (leg s k i) = s.vert i := by
  unfold leg
  split
  · exact s.tgt_edge ..
  · exact (G.tgt_inv _).trans (s.src_edge ..)

private theorem legDiff (s : NerveSimplex G n) (k i j : Fin (n+1)) (h : i.val ≤ j.val)
    (p : G.src (leg s k j) = G.tgt (G.inv (leg s k i))) :
    G.comp (leg s k j) (G.inv (leg s k i)) p = s.edge i j h := by
  by_cases a : k.val ≤ i.val
  · have b := Nat.le_trans a h
    refine Eq.trans ?_ (cancelR (s.edge i j h) (s.edge k i a)
      ((s.src_edge ..).trans (s.tgt_edge ..).symm))
    apply compEq
    · exact (dif_pos b : leg s k j = _).trans (s.edge_comp k i j a h).symm
    · exact congrArg G.inv (dif_pos a : leg s k i = _)
  have e : G.inv (leg s k i) = s.edge i k (by omega) :=
    (congrArg G.inv (dif_neg a : leg s k i = _)).trans (invInv _)
  by_cases b : k.val ≤ j.val
  · refine Eq.trans ?_ (s.edge_comp i k j (by omega) b)
    exact compEq (dif_pos b : leg s k j = _) e
  · refine Eq.trans ?_ (cancelL (s.edge j k (by omega)) (s.edge i j h)
      ((s.src_edge ..).trans (s.tgt_edge ..).symm))
    exact compEq (dif_neg b : leg s k j = _) (e.trans (s.edge_comp i j k h (by omega)).symm)

-- Arrows from a common origin determine every edge by cancellation.
private def frame (f : Fin (n+1) → G.Arr) (h : ∀ i j, G.src (f i) = G.src (f j)) :
    NerveSimplex G n where
  vert i := G.tgt (f i)
  edge i j _ := G.comp (f j) (G.inv (f i)) ((h j i).trans (G.tgt_inv _).symm)
  src_edge i j _ := (G.src_comp ..).trans (G.src_inv _)
  tgt_edge i j _ := G.tgt_comp ..
  edge_refl i := G.comp_inv_right _
  edge_comp i j l _ _ := by
    refine (G.comp_assoc _ _ _ ((h l j).trans (G.tgt_inv _).symm)
      ((G.src_inv _).trans (G.tgt_comp ..).symm)).trans ?_
    exact compEq rfl (cancelL _ _ _)


private theorem faceLeg (s : NerveSimplex G (n+1)) (i : Fin (n+2)) (x y : Fin (n+1)) :
    leg (nerveFace G n i s) x y = leg s (cosimpFace n i x) (cosimpFace n i y) := by
  unfold leg
  have h : (cosimpFace n i x).val ≤ (cosimpFace n i y).val ↔ x.val ≤ y.val := by
    unfold cosimpFace
    split <;> split <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  split <;> split <;> first | rfl | solve_by_elim | (exfalso; omega)

private theorem valFace (i : Fin (n+2)) (x : Fin (n+1)) :
    (cosimpFace n i x).val = if x.val < i.val then x.val else x.val+1 := by
  unfold cosimpFace
  split <;> rfl

private theorem pre (i x : Fin (n+2)) (h : x ≠ i) : ∃ a, cosimpFace n i a = x := by
  refine ⟨⟨if x.val < i.val then x.val else x.val-1, by split <;> omega⟩, Fin.ext ?_⟩
  rw [valFace]; simp only
  repeat' first | omega | split

private theorem inj {i : Fin (n+2)} {x y : Fin (n+1)} (e : cosimpFace n i x = cosimpFace n i y) :
    x = y := by
  have a := congrArg Fin.val e
  rw [valFace, valFace] at a
  apply Fin.ext
  repeat' first | omega | split at a

private theorem common {i j : Fin (n+2)} (h : i.val ≤ j.val)
    {x y : Fin (n+2)} (e : cosimpFace (n+1) j.succ x = cosimpFace (n+1) i.castSucc y) :
    ∃ z, cosimpFace n i z = x ∧ cosimpFace n j z = y := by
  have a := congrArg Fin.val e
  simp only [valFace, Fin.val_succ, Fin.val_castSucc] at a
  refine ⟨⟨if x.val < i.val then x.val else x.val-1, by split <;> omega⟩, ?_, ?_⟩
  all_goals
    apply Fin.ext
    rw [valFace]; simp only
    repeat' first | omega | split | split at a

private theorem overlap {n : Nat} {k : Fin (n+2)} (h : Horn (S G) n k)
    {i j : Fin (n+2)} (hi : i ≠ k) (hj : j ≠ k) (lt : i.val < j.val)
    {a b c d : Fin (n+1)} (x : cosimpFace n j a = cosimpFace n i c) (y : cosimpFace n j b = cosimpFace n i d) :
    leg (G := G) (n := n) (h.faceVal j hj) a b = leg (G := G) (n := n) (h.faceVal i hi) c d := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨i, rfl⟩ : ∃ t : Fin (n+2), t.castSucc = i := ⟨⟨i.val, by omega⟩, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ t : Fin (n+2), t.succ = j := by
      refine ⟨⟨j.val-1, by omega⟩, Fin.ext ?_⟩
      simp only [Fin.val_succ]
      omega
    have le : i.val ≤ j.val := by simp only [Fin.val_succ, Fin.val_castSucc] at lt; omega
    obtain ⟨s, rfl, rfl⟩ := common le x
    obtain ⟨t, rfl, rfl⟩ := common le y
    exact (faceLeg _ i s t).symm.trans
      ((congrArg (fun r : NerveSimplex G n => leg r s t) (h.compat i j le hi hj)).trans
      (faceLeg _ j s t))


-- Every specified face contains the missing index k. Glue arrows from k.
private noncomputable def fillPos (k : Fin (n+3)) (h : Horn (S G) (n+1) k) :
    HornFiller (S G) (n+1) k h := by
  let F (i : Fin (n+3)) (hi : i ≠ k) : NerveSimplex G (n+1) := h.faceVal i hi
  have covers (x : Fin (n+3)) : ∃ g : G.Arr, ∃ (j : Fin (n+3)) (hj : j ≠ k) (a b : Fin (n+2)),
      cosimpFace (n+1) j a = k ∧ cosimpFace (n+1) j b = x ∧ g = leg (F j hj) a b := by
    have ex : ∃ j : Fin (n+3), j ≠ k ∧ x ≠ j := by
      by_cases h0 : k.val ≠ 0 ∧ x.val ≠ 0
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩ <;>
        intro e <;> have z := congrArg Fin.val e <;> simp only at z <;> omega
      by_cases h1 : k.val ≠ 1 ∧ x.val ≠ 1
      · refine ⟨⟨1, by omega⟩, ?_, ?_⟩ <;>
        intro e <;> have z := congrArg Fin.val e <;> simp only at z <;> omega
      refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;>
        intro e <;> have z := congrArg Fin.val e <;> simp only at z <;> omega
    obtain ⟨j,hj,hx⟩ := ex
    obtain ⟨a,ha⟩ := pre j k (Ne.symm hj)
    obtain ⟨b,hb⟩ := pre j x hx
    exact ⟨_,j,hj,a,b,ha,hb,rfl⟩
  let f x := Classical.choose (covers x)
  have agree (i : Fin (n+3)) (hi : i ≠ k) (c d : Fin (n+2)) (hc : cosimpFace (n+1) i c = k) :
      f (cosimpFace (n+1) i d) = leg (F i hi) c d := by
    obtain ⟨j,hj,a,b,ha,hb,e⟩ := Classical.choose_spec (covers (cosimpFace (n+1) i d))
    refine e.trans ?_
    have hx := ha.trans hc.symm
    by_cases eq : i = j
    · subst j
      rw [inj hx, inj hb]
    by_cases lt : i.val < j.val
    · exact overlap h hi hj lt hx hb
    · exact (overlap h hj hi (by omega) hx.symm hb.symm).symm
  have base (x) : G.src (f x) = G.src (f k) := by
    obtain ⟨j,hj,a,b,ha,hb,e⟩ := Classical.choose_spec (covers x)
    have t := agree j hj a a ha
    rw [ha] at t
    exact (congrArg G.src e).trans (((srcLeg ..).trans (srcLeg (F j hj) a a).symm).trans
      (congrArg G.src t.symm))
  refine ⟨frame f (fun i j => (base i).trans (base j).symm), ?_⟩
  intro i hi
  obtain ⟨c,hc⟩ := pre i k (Ne.symm hi)
  change nerveFace G (n+1) i (frame f _) = F i hi
  apply extN
  · intro x
    exact (congrArg G.tgt (agree i hi c x hc)).trans (tgtLeg ..)
  · intro x y xy
    refine Eq.trans ?_ (legDiff (F i hi) c x y xy
      ((srcLeg ..).trans (((srcLeg ..).symm).trans (G.tgt_inv _).symm)))
    exact compEq (agree i hi c y hc) (congrArg G.inv (agree i hi c x hc))


private noncomputable def K (G : Groupoid) : KanComplex where
  toSimplicialSet := S G
  fill n k h := by
    cases n with
    | succ n => exact fillPos k h
    | zero =>
      have ex : ∃ i : Fin 2, i ≠ k := by
        by_cases e : k = 0
        · exact ⟨1, by rw [e]; decide⟩
        · exact ⟨0, Ne.symm e⟩
      let i := Classical.choose ex
      have hi : i ≠ k := Classical.choose_spec ex
      clear_value i
      refine ⟨(S G).degen 0 0 (h.faceVal i hi), ?_⟩
      intro j hj
      have e : j = i := by omega
      subst j
      by_cases a : i = (0 : Fin 1).castSucc
      · subst i
        exact (S G).face_degen_eq_left 0 0 _
      · have b : i = (0 : Fin 1).succ := by
          have z : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
          rw [z] at a
          apply Fin.ext
          change i.val = 1
          omega
        subst i
        exact (S G).face_degen_eq_right 0 0 _

private def pt (x : G.Obj) : NerveSimplex G 0 where
  vert _ := x
  edge _ _ _ := G.unit x
  src_edge _ _ _ := G.src_unit _
  tgt_edge _ _ _ := G.tgt_unit _
  edge_refl _ := rfl
  edge_comp _ _ _ _ _ := by
    exact (compEq rfl (congrArg G.unit (G.src_unit x).symm)).trans (G.comp_unit_right _)

private def obj (x : NerveSimplex G 0) := x.vert 0

private theorem ptObj (x : NerveSimplex G 0) : pt (obj x) = x := by
  apply extN
  · intro i
    obtain rfl : i = 0 := by omega
    rfl
  · intro i j h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact (x.edge_refl 0).symm

private def arr (s : NerveSimplex G 1) := s.edge 0 1 (by decide)

private theorem srcArr (s : NerveSimplex G 1) :
    G.src (arr s) = obj (nerveFace G 0 1 s) := s.src_edge 0 1 _
private theorem tgtArr (s : NerveSimplex G 1) :
    G.tgt (arr s) = obj (nerveFace G 0 0 s) := s.tgt_edge 0 1 _

private theorem arrEq {s t : NerveSimplex G 1} (h : arr s = arr t) : s = t := by
  have v (i : Fin 2) : s.vert i = t.vert i := by
    by_cases e : i = 0
    · subst i
      exact (srcArr s).symm.trans ((congrArg G.src h).trans (srcArr t))
    have a : i = 1 := by apply Fin.ext; change i.val = 1; omega
    subst i
    exact (tgtArr s).symm.trans ((congrArg G.tgt h).trans (tgtArr t))
  apply extN v
  intro i j le
  by_cases e : i = j
  · subst j
    exact (s.edge_refl i).trans ((congrArg G.unit (v i)).trans (t.edge_refl i).symm)
  obtain rfl : i = 0 := by apply Fin.ext; change i.val = 0; change i.val ≤ j.val at le; omega
  obtain rfl : j = 1 := by apply Fin.ext; change j.val = 1; omega
  exact h


private def path (a : G.Arr) : NerveSimplex G 1 :=
  let f := fun i : Fin 2 => if i.val = 0 then G.unit (G.src a) else a
  have hf (i) : G.src (f i) = G.src a := by
    unfold f
    split
    · exact G.src_unit _
    · rfl
  frame f (fun i j => (hf i).trans (hf j).symm)

private theorem arrPath (a : G.Arr) : arr (path (G := G) a) = a := by
  have u (x) : G.inv (G.unit x) = G.unit x := by
    have p := G.comp_inv_left (G.unit x)
    have q := G.comp_unit_right (G.inv (G.unit x))
    exact q.symm.trans ((compEq rfl (congrArg G.unit ((G.src_inv _).trans (G.tgt_unit x)))).trans
      (p.trans (congrArg G.unit (G.src_unit x))))
  exact (compEq rfl (u _)).trans (G.comp_unit_right a)

private theorem ptEq {x y : NerveSimplex G 0} (e : obj x = obj y) : x = y :=
  (ptObj x).symm.trans ((congrArg pt e).trans (ptObj y))

private def up (a : GroupoidBisection G) : KanBisection (S G) where
  sectionMap x := path (G := G) (a.sectionMap (obj x))
  src_eq _ := ptEq ((srcArr _).symm.trans ((congrArg G.src (arrPath _)).trans (a.src_eq _)))
  tgtBijection :=
    { toFun := fun x => pt (G := G) (a.tgtBijection.toFun (obj x))
      invFun := fun x => pt (G := G) (a.tgtBijection.invFun (obj x))
      left_inv := fun x => (congrArg pt (a.tgtBijection.left_inv (obj x))).trans (ptObj x)
      right_inv := fun x => (congrArg pt (a.tgtBijection.right_inv (obj x))).trans (ptObj x) }
  tgt_eq _ := ptEq ((tgtArr _).symm.trans ((congrArg G.tgt (arrPath _)).trans (a.tgt_eq _)))

private def down (a : KanBisection (S G)) : GroupoidBisection G where
  sectionMap x := arr (a.sectionMap (pt (G := G) x))
  src_eq x := (srcArr _).trans (congrArg obj (a.src_eq (pt x)))
  tgtBijection :=
    { toFun := fun x => obj (a.tgtBijection.toFun (pt x))
      invFun := fun x => obj (a.tgtBijection.invFun (pt x))
      left_inv := fun x => congrArg obj ((congrArg a.tgtBijection.invFun (ptObj _)).trans
        (a.tgtBijection.left_inv (pt x)))
      right_inv := fun x => congrArg obj ((congrArg a.tgtBijection.toFun (ptObj _)).trans
        (a.tgtBijection.right_inv (pt x))) }
  tgt_eq x := (tgtArr _).trans (congrArg obj (a.tgt_eq (pt x)))


private theorem bijEq {A : Type} {a b : Bijection A A} (p : ∀ x, a.toFun x = b.toFun x) :
    a = b := by
  have q (y) : a.invFun y = b.invFun y :=
    (b.left_inv _).symm.trans (congrArg b.invFun
      ((p (a.invFun y)).symm.trans (a.right_inv y)))
  cases a
  cases b
  exact (Bijection.mk.injEq ..).mpr ⟨funext p, funext q⟩

private theorem kanEq {a b : KanBisection (S G)}
    (h : ∀ x, arr (G := G) (a.sectionMap x) = arr (G := G) (b.sectionMap x)) : a = b := by
  have f (x) := arrEq (h x)
  have e : a.tgtBijection = b.tgtBijection := by
    apply bijEq
    intro x
    exact (a.tgt_eq x).symm.trans ((congrArg ((S G).face 0 0) (f x)).trans (b.tgt_eq x))
  cases a
  cases b
  exact (KanBisection.mk.injEq ..).mpr ⟨funext f, e⟩

private def equiv (G : Groupoid) : Bijection (GroupoidBisection G) (KanBisection (S G)) where
  toFun := up
  invFun := down
  left_inv a := by
    have f (x) : (down (up a)).sectionMap x = a.sectionMap x := arrPath _
    have e : (down (up a)).tgtBijection = a.tgtBijection := bijEq fun _ => rfl
    exact (GroupoidBisection.mk.injEq ..).mpr ⟨funext f, e⟩
  right_inv a := by
    apply kanEq
    intro x
    exact (arrPath (G := G) ((down a).sectionMap (obj x))).trans
      (congrArg (fun y => arr (G := G) (a.sectionMap y)) (ptObj x))

private theorem longEdge (s : NerveSimplex G 2) :
    G.comp (arr (nerveFace G 1 0 s)) (arr (nerveFace G 1 2 s))
      ((s.src_edge 1 2 (by decide)).trans (s.tgt_edge 0 1 (by decide)).symm) =
      arr (nerveFace G 1 1 s) := s.edge_comp 0 1 2 (by decide) (by decide)


private noncomputable def pairHorn (a b : NerveSimplex G 1)
    (e : nerveFace G 0 0 b = nerveFace G 0 1 a) : Horn (S G) 1 1 where
  faceVal i _ := if i.val = 0 then a else b
  compat := by
    intro i j le hi hj
    have t : i.val ≠ 1 := by
      intro m
      exact hi (Fin.ext m)
    have u : j.val+1 ≠ 1 := by
      intro m
      exact hj (Fin.ext m)
    have il : i.val < 2 := i.isLt
    have jl : j.val < 2 := j.isLt
    obtain rfl : i = 0 := by apply Fin.ext; change i.val = 0; omega
    obtain rfl : j = 1 := by apply Fin.ext; change j.val = 1; omega
    exact e

private theorem product (a b : GroupoidBisection G) :
    IsComposite (S G) (up a) (up b) (up (groupoidBisMul G a b)) := by
  intro x
  let y := (up b).tgtBijection.toFun x
  let p : NerveSimplex G 1 := (up a).sectionMap y
  let q : NerveSimplex G 1 := (up b).sectionMap x
  have e : nerveFace G 0 0 q = nerveFace G 0 1 p :=
    ((up b).tgt_eq x).trans ((up a).src_eq y).symm
  let f := (K G).fill 1 1 (pairHorn p q e)
  have l : nerveFace G 1 2 f.simplex = q := f.fills 2 (by decide)
  have r : nerveFace G 1 0 f.simplex = p := f.fills 0 (by decide)
  refine ⟨f.simplex, l, r, arrEq ?_⟩
  refine (longEdge f.simplex).symm.trans ?_
  refine Eq.trans ?_ (arrPath (G := G) ((groupoidBisMul G a b).sectionMap (obj x))).symm
  exact compEq ((congrArg arr r).trans (arrPath _)) ((congrArg arr l).trans (arrPath _))

private theorem result : OMA.R_mo_127844_R1.H3 := by
  intro G
  refine ⟨K G, equiv G, ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ?_, product, ?_⟩
  · apply kanEq
    intro x
    exact (arrPath (G := G) (G.unit (obj x))).trans
      ((x : NerveSimplex G 0).edge_refl 0).symm
  · intro u v h₀ h₂
    apply arrEq
    exact (longEdge u).symm.trans
      ((compEq (congrArg arr h₀) (congrArg arr h₂)).trans (longEdge v))

end NerveModel

theorem OMA.solution : OMA.R_mo_127844_R1.H3 := NerveModel.result

