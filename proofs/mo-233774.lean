import OMAStatements.S_mo_233774
import Mathlib

-- Problem: mo-233774
-- Upstream: https://mathoverflow.net/questions/233774
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_233774
open OMA.S_mo_233774
variable {T A M : Grpd}

theorem isoEq {F K : GrpdHom A M} {a b : GrpdNatIso F K}
    (h : ∀ x, a.app x = b.app x) : a = b := by
  cases a; cases b; congr; exact funext h

theorem funEq {F K : GrpdHom A M} (h : ∀ x, F.onObj x = K.onObj x)
    (e : ∀ x y (f : A.Hom x y), HEq (F.onHom f) (K.onHom f)) : F = K := by
  cases F; cases K
  cases funext h
  congr
  funext x y f
  exact eq_of_heq (e x y f)

theorem isoHE {F K F' K' : GrpdHom A M} (p : F = F') (q : K = K')
    (a : GrpdNatIso F K) (b : GrpdNatIso F' K')
    (h : ∀ x, HEq (a.app x) (b.app x)) : HEq a b := by
  cases p; cases q
  exact heq_of_eq (isoEq fun x => eq_of_heq (h x))

def diag {F K : GrpdHom A M} (a : GrpdNatIso F K) {x y : A.Obj} (f : A.Hom x y) :=
  M.comp (F.onHom f) (a.app y)

theorem diagComp {F K L : GrpdHom A M} (a : GrpdNatIso F K) (b : GrpdNatIso K L)
    {x y z : A.Obj} (f : A.Hom x y) (g : A.Hom y z) :
    M.comp (diag a f) (diag b g) = diag ((mapGrpd A M).comp a b) (A.comp f g) := by
  change M.comp (M.comp _ _) (M.comp _ _) =
    M.comp (F.onHom (A.comp f g)) (M.comp (a.app z) (b.app z))
  rw [F.map_comp, M.comp_assoc, ← M.comp_assoc (a.app y), ← a.nat, M.comp_assoc,
    M.comp_assoc]

def unc (F : GrpdHom T (mapGrpd A M)) : GrpdHom (prodGrpd T A) M where
  onObj x := (F.onObj x.1).onObj x.2
  onHom f := diag (F.onHom f.1) f.2
  map_id x := by
    change diag (F.onHom (T.id x.1)) (A.id x.2) = _
    rw [F.map_id]; unfold diag; rw [(F.onObj x.1).map_id, M.id_comp]; rfl
  map_comp f g := by
    change diag (F.onHom (T.comp f.1 g.1)) (A.comp f.2 g.2) = _
    rw [F.map_comp]
    exact (diagComp _ _ _ _).symm

theorem pairComp (H : GrpdHom (prodGrpd T A) M) {s t u : T.Obj} {x y z : A.Obj}
    (f : T.Hom s t) (g : T.Hom t u) (a : A.Hom x y) (b : A.Hom y z) :
    M.comp (H.onHom (x := (s,x)) (y := (t,y)) (f,a))
      (H.onHom (x := (t,y)) (y := (u,z)) (g,b)) =
    H.onHom (x := (s,x)) (y := (u,z)) (T.comp f g,A.comp a b) :=
  (H.map_comp (x := (s,x)) (y := (t,y)) (z := (u,z)) (f,a) (g,b)).symm

def sliceF (H : GrpdHom (prodGrpd T A) M) (t : T.Obj) : GrpdHom A M where
  onObj x := H.onObj (t,x)
  onHom {x y} f := H.onHom (x := (t,x)) (y := (t,y)) (T.id t,f)
  map_id x := H.map_id (t,x)
  map_comp {x y z} f g := by
    rw [pairComp, T.id_comp]

def cur (H : GrpdHom (prodGrpd T A) M) : GrpdHom T (mapGrpd A M) where
  onObj := sliceF H
  onHom {s t} f := {
    app := fun x => H.onHom (x := (s,x)) (y := (t,x)) (f,A.id x)
    nat := fun g => by
      unfold sliceF
      dsimp only; rw [pairComp, pairComp, T.id_comp, T.comp_id, A.id_comp, A.comp_id]
  }
  map_id s := isoEq fun x => H.map_id (s,x)
  map_comp f g := isoEq fun x => by
    have h := pairComp H f g (A.id x) (A.id x)
    rw [A.id_comp] at h
    exact h.symm

theorem sliceEq (F : GrpdHom T (mapGrpd A M)) (t : T.Obj) :
    sliceF (unc F) t = F.onObj t := by
  refine funEq (fun _ => rfl) ?_
  intro x y f
  apply heq_of_eq
  change diag (F.onHom (T.id t)) f = _
  rw [F.map_id]; unfold diag
  exact M.comp_id _

theorem curUnc (F : GrpdHom T (mapGrpd A M)) : cur (unc F) = F := by
  apply funEq (sliceEq F)
  intro s t f
  apply isoHE (sliceEq F s) (sliceEq F t)
  intro x
  apply heq_of_eq
  change diag (F.onHom f) (A.id x) = _
  unfold diag; rw [(F.onObj s).map_id, M.id_comp]

theorem uncCur (H : GrpdHom (prodGrpd T A) M) : unc (cur H) = H := by
  refine funEq (fun _ => rfl) ?_
  intro x y f
  apply heq_of_eq
  dsimp only [unc, cur, diag, sliceF]; rw [pairComp, T.id_comp, A.comp_id]
  rfl

def refineEquiv {U V N : Type} {p : U → N} {q : V → N} (r : V → U)
    (hr : ∀ v, p (r v) = q v) (s : U → V) (M : Grpd) (h : ∀ u, p (r (s u)) = p u) :
    GrpdEquiv (cocycleGrpd p M) (cocycleGrpd q M) where
  toFun := cocyclePullback r hr M
  invFun := cocyclePullback s (fun u => (hr (s u)).symm.trans (h u)) M
  unit := {
    app := fun F => {
      app := fun u => F.onHom (x := u) (y := r (s u)) ⟨(h u).symm⟩
      nat := fun f => by
        dsimp only [grpdId, grpdComp, cocyclePullback]
        erw [← F.map_comp, ← F.map_comp]; rfl
    }
    nat := fun a => isoEq fun u => Eq.symm <| a.nat (x := u) (y := r (s u)) ⟨(h u).symm⟩
  }
  counit := {
    app := fun F => {
      app := fun v => F.onHom (x := s (r v)) (y := v)
        ⟨(hr _).symm.trans ((h _).trans (hr v))⟩
      nat := fun f => by
        dsimp only [grpdId, grpdComp, cocyclePullback]
        erw [← F.map_comp, ← F.map_comp]; rfl
    }
    nat := fun a => isoEq fun v => Eq.symm <| a.nat (x := s (r v)) (y := v)
      ⟨(hr _).symm.trans ((h _).trans (hr v))⟩
  }

theorem monoEq (G : ConcreteGroup) (c d : G.Carrier × G.Carrier) (a : MVCoboundary G c d) :
    G.mul a.h1 (mvMonodromy G c) = G.mul (mvMonodromy G d) a.h1 := by
  have e := congrArg (fun t => G.mul (G.inv d.2) (G.mul t (G.inv c.2))) a.eq_neg
  rw [G.mul_assoc a.h1, G.mul_inv, G.mul_one, G.mul_assoc d.2, ← G.mul_assoc,
    G.inv_mul, G.one_mul] at e
  unfold mvMonodromy
  rw [← G.mul_assoc, a.eq_pos, G.mul_assoc, ← e, G.mul_assoc]

def loopEquiv (G : ConcreteGroup) : GrpdEquiv (mvCocycleGrpd G) (inertiaGrpd G) where
  toFun := {
    onObj := mvMonodromy G
    onHom := fun a => ⟨a.h1, monoEq G _ _ a⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  invFun := {
    onObj := fun x => (x,G.one)
    onHom := fun a => ⟨a.h,a.h,a.conj_eq,by rw [G.mul_one,G.one_mul]⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  unit := {
    app := fun c => ⟨c.2,G.one,by
      change G.mul G.one c.1 = G.mul (mvMonodromy G c) c.2
      unfold mvMonodromy; rw [G.mul_assoc,G.inv_mul,G.mul_one,G.one_mul], rfl⟩
    nat := fun a => by
      dsimp only [grpdId,grpdComp,mvCocycleGrpd,inertiaGrpd]
      simp only [a.eq_neg,G.one_mul,G.mul_one]
  }
  counit := {
    app := fun x => ⟨G.one,by
      change G.mul G.one (G.mul x (G.inv G.one)) = G.mul x G.one
      have h := G.inv_mul G.one
      rw [G.mul_one] at h
      rw [G.one_mul,h]⟩
    nat := fun a => by
      dsimp only [grpdId,grpdComp,inertiaGrpd]
      simp only [G.one_mul,G.mul_one]
  }


variable {K B C : OMA.S_mo_233774.SSet}

theorem ssEq {F H : SSetHom K B} (h : ∀ n x, F.app n x = H.app n x) : F = H := by
  cases F; cases H; congr; exact funext fun n => funext (h n)

def su (F : SSetHom K (mapSSet B C)) : SSetHom (prodSSet K B) C where
  app n p := (F.app n p.1).app n (simplexId n,p.2)
  nat {m n} f p := by
    change (F.app m (K.map f p.1)).app m (simplexId m,B.map f p.2) = _
    rw [F.nat]
    exact (F.app n p.1).nat f (simplexId n,p.2)

def sc (H : SSetHom (prodSSet K B) C) : SSetHom K (mapSSet B C) where
  app n x := {
    app := fun m p => H.app m (K.map p.1 x,p.2)
    nat := fun f p => by
      dsimp only [prodSSet,OMA.S_mo_233774.stdSimplex]
      rw [K.map_comp]
      exact H.nat f (K.map p.1 x,p.2)
  }
  nat f x := ssEq fun m p => by
    dsimp only [mapSSet]
    erw [K.map_comp]

theorem scu (F : SSetHom K (mapSSet B C)) : sc (su F) = F := by
  refine ssEq fun n x => ssEq fun m p => ?_
  dsimp only [sc,su]
  erw [F.nat]; rfl

theorem suc (H : SSetHom (prodSSet K B) C) : su (sc H) = H := by
  refine ssEq fun n p => ?_
  dsimp only [sc,su]
  rw [K.map_id]; rfl

variable {n m : Nat}

theorem nerveEq {S R : NerveSimplex A n} (h : ∀ i, S.verts i = R.verts i)
    (e : ∀ i j l, HEq (S.edge i j l) (R.edge i j l)) : S = R := by
  cases S; cases R; cases funext h
  congr
  funext i j l
  exact eq_of_heq (e i j l)

def ceIso {U N : Type} (p : U → N) : SSetIso (cechNerve p) (nerveGrpd (cechGrpd p)) where
  toFun := {
    app := fun _ s => ⟨s.verts, fun i j _ => ⟨s.fiber i j⟩, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
    nat := fun _ _ => rfl
  }
  invFun := {
    app := fun _ s => ⟨s.verts, fun i j =>
      (Nat.le_total i.val j.val).elim (fun h => (s.edge i j h).eq)
        (fun h => (s.edge j i h).eq.symm)⟩
    nat := fun _ _ => rfl
  }
  left_inv _ _ := rfl
  right_inv _ s := by
    refine nerveEq (fun _ => rfl) ?_
    intro i j l
    apply heq_of_eq
    exact (show ∀ a b : CechHom p (s.verts i) (s.verts j), a = b from
      fun a b => by cases a; cases b; rfl) _ _

abbrev Maps (A M : Grpd) (n : Nat) :=
  SSetHom (prodSSet (OMA.S_mo_233774.stdSimplex n) (nerveGrpd A)) (nerveGrpd M)

def encode (S : NerveSimplex (mapGrpd A M) n) : Maps A M n where
  app _ p := {
    verts := fun i => (S.verts (p.1.toFun i)).onObj (p.2.verts i)
    edge := fun i j l => diag (S.edge _ _ (p.1.mono i j l)) (p.2.edge i j l)
    edge_id := fun i => by
      rw [S.edge_id, p.2.edge_id]
      unfold diag
      erw [GrpdHom.map_id, M.id_comp]; rfl
    edge_comp := fun i j k l r => by
      erw [diagComp, S.edge_comp, p.2.edge_comp]
  }
  nat _ _ := rfl


abbrev Ix (n : Nat) := Fin (n+1)

def point (x : A.Obj) : NerveSimplex A 0 where
  verts _ := x
  edge _ _ _ := A.id x
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := A.id_comp _

def prepend (S : NerveSimplex A n) {x : A.Obj} (f : A.Hom x (S.verts 0)) :
    NerveSimplex A (n+1) where
  verts := Fin.cases x S.verts
  edge i j := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun _ => A.id x
    · rename_i j
      exact fun _ => A.comp f (S.edge 0 j (Nat.zero_le _))
    · exact fun h => False.elim (Nat.not_succ_le_zero _ h)
    · rename_i i j
      exact fun h => S.edge i j (Nat.le_of_succ_le_succ h)
  edge_id i := by
    induction i using Fin.cases
    · rfl
    · exact S.edge_id _
  edge_comp i j k := by
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      induction k using Fin.cases <;> intro l r
    all_goals first
      | exact False.elim (Nat.not_succ_le_zero _ l)
      | exact False.elim (Nat.not_succ_le_zero _ r)
      | exact A.id_comp _
      | exact S.edge_comp _ _ _ (Nat.le_of_succ_le_succ l) (Nat.le_of_succ_le_succ r)
      | exact (A.comp_assoc f _ _).trans (congrArg (A.comp f)
          (S.edge_comp _ _ _ (Nat.zero_le _) (Nat.le_of_succ_le_succ r)))

def line {x y : A.Obj} (f : A.Hom x y) : NerveSimplex A 1 :=
  prepend (point y) f

def atV (i : Ix n) : SimplexHom 0 n := ⟨fun _ => i,fun _ _ _ => Nat.le_refl _⟩

def atE (i j : Ix n) (l : i.val ≤ j.val) : SimplexHom 1 n where
  toFun := Fin.cases i (fun _ => j)
  mono a b := by
    induction a using Fin.cases <;> induction b using Fin.cases
    · exact fun _ => Nat.le_refl _
    · exact fun _ => l
    · exact fun h => False.elim (Nat.not_succ_le_zero _ h)
    · exact fun _ => Nat.le_refl _

theorem ptRes (S : NerveSimplex A m) (i : Ix m) :
    (nerveGrpd A).map (atV i) S = point (S.verts i) := by
  refine nerveEq (fun _ => rfl) ?_
  exact fun _ _ _ => heq_of_eq (S.edge_id i)

theorem lnRes (S : NerveSimplex A m) (i j : Ix m) (l : i.val ≤ j.val) :
    (nerveGrpd A).map (atE i j l) S = line (S.edge i j l) := by
  apply nerveEq
  · intro a
    induction a using Fin.cases <;> rfl
  intro a b
  induction a using Fin.cases <;> induction b using Fin.cases <;> intro h
  · exact heq_of_eq (S.edge_id i)
  · exact heq_of_eq (A.comp_id (S.edge i j l)).symm
  · exact False.elim (Nat.not_succ_le_zero _ h)
  · exact heq_of_eq (S.edge_id j)


def runMap (F : Maps A M n) (p : SimplexHom m n) (S : NerveSimplex A m) :
    NerveSimplex M m := F.app m (p,S)

def vertex (F : Maps A M n) (i : Ix n) (x : A.Obj) :=
  (runMap F (atV i) (point x)).verts 0

theorem vEq (F : Maps A M n) (p : SimplexHom m n) (S : NerveSimplex A m) (i : Ix m) :
    (runMap F p S).verts i = vertex F (p.toFun i) (S.verts i) := by
  have h : runMap F (atV (p.toFun i)) ((nerveGrpd A).map (atV i) S) =
      (nerveGrpd M).map (atV i) (runMap F p S) := F.nat (atV i) (p,S)
  rw [ptRes] at h
  exact congrArg (fun s : NerveSimplex M 0 => s.verts 0) h.symm

def adjust {x y u v : M.Obj} (p : x = u) (q : y = v) (f : M.Hom x y) : M.Hom u v :=
  p ▸ q ▸ f

theorem adjustHE {x y u v : M.Obj} (p : x = u) (q : y = v) (f : M.Hom x y) :
    HEq (adjust p q f) f := by cases p; cases q; rfl

variable {i j k : Ix n} {x y z : A.Obj}

def arc (F : Maps A M n) (l : i.val ≤ j.val) (f : A.Hom x y) :
    M.Hom (vertex F i x) (vertex F j y) :=
  adjust (vEq F (atE i j l) (line f) 0) (vEq F (atE i j l) (line f) 1)
    ((runMap F (atE i j l) (line f)).edge 0 1 (by decide))

theorem edgeHE {S R : NerveSimplex M m} (h : S = R) (a b : Ix m) (l : a.val ≤ b.val) :
    HEq (S.edge a b l) (R.edge a b l) := by cases h; rfl

theorem arcHE (F : Maps A M n) (p : SimplexHom m n) (S : NerveSimplex A m)
    (a b : Ix m) (l : a.val ≤ b.val) :
    HEq (arc F (p.mono a b l) (S.edge a b l)) ((runMap F p S).edge a b l) := by
  have e : simplexComp p (atE a b l) = atE _ _ (p.mono a b l) := by
    unfold simplexComp atE
    congr
    funext t
    induction t using Fin.cases <;> rfl
  have h : runMap F (simplexComp p (atE a b l)) ((nerveGrpd A).map (atE a b l) S) =
      (nerveGrpd M).map (atE a b l) (runMap F p S) := F.nat (atE a b l) (p,S)
  rw [e, lnRes] at h
  unfold arc
  exact (adjustHE _ _ _).trans (edgeHE h 0 1 (by decide))

theorem compHE {a b c d e g : M.Obj} (p : a = d) (q : b = e) (r : c = g)
    {f : M.Hom a b} {h : M.Hom b c} {u : M.Hom d e} {v : M.Hom e g}
    (s : HEq f u) (t : HEq h v) : HEq (M.comp f h) (M.comp u v) := by
  cases p; cases q; cases r; cases s; cases t; rfl

def tri (l : i.val ≤ j.val) (r : j.val ≤ k.val) : SimplexHom 2 n where
  toFun := Fin.cases i (atE j k r).toFun
  mono a b := by
    induction a using Fin.cases <;> induction b using Fin.cases
    · exact fun _ => Nat.le_refl _
    · rename_i b
      exact fun _ => Nat.le_trans l ((atE j k r).mono 0 b (Nat.zero_le _))
    · exact fun h => False.elim (Nat.not_succ_le_zero _ h)
    · exact fun h => (atE j k r).mono _ _ (Nat.le_of_succ_le_succ h)


theorem arcId (F : Maps A M n) (i : Ix n) (x : A.Obj) :
    arc F (Nat.le_refl i.val) (A.id x) = M.id (vertex F i x) :=
  (eq_of_heq (arcHE F (atV i) (point x) 0 0 (Nat.le_refl _))).trans
    ((runMap F (atV i) (point x)).edge_id 0)

theorem arcComp (F : Maps A M n) (l : i.val ≤ j.val) (r : j.val ≤ k.val)
    (f : A.Hom x y) (g : A.Hom y z) :
    M.comp (arc F l f) (arc F r g) = arc F (Nat.le_trans l r) (A.comp f g) := by
  let S := prepend (line g) f
  let p := tri l r
  let R := runMap F p S
  have a : HEq (arc F l (A.comp f (A.id y))) (R.edge 0 1 (by decide)) :=
    arcHE F p S 0 1 (by decide)
  have b : HEq (arc F r (A.comp g (A.id z))) (R.edge 1 2 (by decide)) :=
    arcHE F p S 1 2 (by decide)
  have c : HEq (arc F (Nat.le_trans l r) (A.comp f (A.comp g (A.id z))))
      (R.edge 0 2 (by decide)) := arcHE F p S 0 2 (by decide)
  rw [A.comp_id] at a b c
  have h := compHE (vEq F p S 0).symm (vEq F p S 1).symm (vEq F p S 2).symm a b
  exact eq_of_heq (h.trans ((heq_of_eq (R.edge_comp 0 1 2 (by decide) (by decide))).trans c.symm))

def fiberF (F : Maps A M n) (i : Ix n) : GrpdHom A M where
  onObj := vertex F i
  onHom := arc F (Nat.le_refl i.val)
  map_id := arcId F i
  map_comp f g := (arcComp F (Nat.le_refl i.val) (Nat.le_refl i.val) f g).symm

def decode (F : Maps A M n) : NerveSimplex (mapGrpd A M) n where
  verts := fiberF F
  edge i j l := {
    app := fun x => arc F l (A.id x)
    nat := fun {x y} f => by
      change M.comp (arc F (Nat.le_refl i.val) f) (arc F l (A.id y)) =
        M.comp (arc F l (A.id x)) (arc F (Nat.le_refl j.val) f)
      rw [arcComp, arcComp, A.id_comp, A.comp_id]
  }
  edge_id i := isoEq (arcId F i)
  edge_comp i j k l r := isoEq fun x => by
    have h := arcComp F l r (A.id x) (A.id x)
    rw [A.id_comp] at h
    exact h

theorem encDec (F : Maps A M n) : encode (decode F) = F := by
  refine ssEq fun m p => nerveEq (fun a => (vEq F p.1 p.2 a).symm) ?_
  intro a b l
  have h := arcComp F (Nat.le_refl (p.1.toFun a).val) (p.1.mono a b l)
    (p.2.edge a b l) (A.id (p.2.verts b))
  erw [A.comp_id] at h
  exact (heq_of_eq h).trans (arcHE F p.1 p.2 a b l)

theorem arcEnc (S : NerveSimplex (mapGrpd A M) n) (l : i.val ≤ j.val) (f : A.Hom x y) :
    arc (encode S) l f = diag (S.edge i j l) f := by
  unfold arc
  apply eq_of_heq
  refine (adjustHE _ _ _).trans ?_
  apply heq_of_eq
  change diag (S.edge i j l) (A.comp f (A.id y)) = _
  rw [A.comp_id]

theorem fiberEnc (S : NerveSimplex (mapGrpd A M) n) (i : Ix n) :
    fiberF (encode S) i = S.verts i := by
  refine funEq (fun _ => rfl) ?_
  intro x y f
  apply heq_of_eq
  change arc (encode S) (Nat.le_refl i.val) f = _
  rw [arcEnc, S.edge_id]
  exact M.comp_id _

theorem decEnc (S : NerveSimplex (mapGrpd A M) n) : decode (encode S) = S := by
  apply nerveEq (fiberEnc S)
  intro i j l
  apply isoHE (fiberEnc S i) (fiberEnc S j)
  intro x
  apply heq_of_eq
  change arc (encode S) l (A.id x) = _
  rw [arcEnc]
  unfold diag
  erw [GrpdHom.map_id, M.id_comp]


def nerveIso (A M : Grpd) :
    SSetIso (nerveGrpd (mapGrpd A M)) (mapSSet (nerveGrpd A) (nerveGrpd M)) where
  toFun := {
    app := fun _ => encode
    nat := fun _ _ => rfl
  }
  invFun := {
    app := fun _ => decode
    nat := fun f F => by
      have h := decEnc ((nerveGrpd (mapGrpd A M)).map f (decode F))
      refine Eq.trans ?_ h
      exact congrArg decode (congrArg
        ((mapSSet (nerveGrpd A) (nerveGrpd M)).map f) (encDec F).symm)
  }
  left_inv _ := decEnc
  right_inv _ := encDec

theorem mobius (a : MVCoboundary z2Group (false,true) (false,false)) : False := by
  obtain ⟨u,v,h,g⟩ := a
  change Bool.xor v false = Bool.xor false u at h
  change Bool.xor v true = Bool.xor false u at g
  cases v <;> cases h.trans g.symm

end OMA.Aux_mo_233774

open OMA.Aux_mo_233774

theorem OMA.solution : type_of% @OMA.S_mo_233774.main := by
  refine ⟨fun _ _ _ => ⟨unc, cur, curUnc, uncCur⟩, ?_, ?_, mobius,
    fun _ _ _ => ⟨su, sc, scu, suc⟩, fun _ _ p => ⟨ceIso p⟩, fun A M => ⟨nerveIso A M⟩⟩
  · exact fun _ _ _ _ _ r hr s M h => ⟨refineEquiv r hr s M h, rfl⟩
  · exact fun G => ⟨⟨loopEquiv G⟩, monoEq G⟩
