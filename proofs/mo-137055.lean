import OMAStatements.S_mo_137055
import Mathlib

-- Problem: mo-137055
-- Upstream: https://mathoverflow.net/questions/137055
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P137055
open OMA.S_mo_137055

theorem mmExt {m n : Nat} {f g : MonoMap m n} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g
  have e := funext h
  dsimp only at e
  subst e
  rfl

theorem smExt {K L : SimpSet} {f g : SimpMap K L} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f; cases g
  have e := funext fun n => funext (h n)
  dsimp only at e
  subst e
  rfl

theorem ntExt {J : SmallCat} {A B : SimpDiagram J} {f g : SimpNatTrans A B}
    (h : ∀ j n x, (f.app j).app n x = (g.app j).app n x) : f = g := by
  cases f; cases g
  have e := funext fun j => smExt (h j)
  dsimp only at e
  subst e
  rfl

theorem chExt {I J : SmallCat} {F : CatFunctor I J} {j : J.Obj} {a b : CommaObj F j}
    {f g : CommaHom a b} (h : f.u = g.u) : f = g := by
  cases f; cases g
  dsimp only at h
  subst h
  rfl

theorem nsExt {I J : SmallCat} {F : CatFunctor I J} {j : J.Obj} {n : Nat}
    {s t : NerveSimplex (CommaCat F j) n} (h1 : ∀ a, s.ob a = t.ob a)
    (h2 : ∀ a b h, HEq (CommaHom.u (s.hom a b h)) (CommaHom.u (t.hom a b h))) : s = t := by
  cases s with
  | mk o1 m1 r1 c1 =>
  cases t with
  | mk o2 m2 r2 c2 =>
  have e := funext h1
  dsimp only at e
  subst e
  have e2 : m1 = m2 := by
    funext a b h
    exact chExt (eq_of_heq (h2 a b h))
  subst e2
  rfl

theorem dmc {J : SmallCat} (X : SimpDiagram J) {x y z : J.Obj} (g : J.Hom y z) (f : J.Hom x y)
    (n : Nat) (a : (X.obj x).obj n) :
    (X.map (J.comp g f)).app n a = (X.map g).app n ((X.map f).app n a) :=
  congrArg (fun m => SimpMap.app m n a) (X.map_comp g f)

def chain {I J : SmallCat} {F : CatFunctor I J} {j : J.Obj} {k : Nat}
    (σ : NerveSimplex (CommaCat F j) k) :
    NerveSimplex (CommaCat (CatFunctor.id I) (CommaObj.src (σ.ob (Fin.last k)))) k where
  ob := fun a => ⟨CommaObj.src (σ.ob a), CommaHom.u (σ.hom a (Fin.last k) (Nat.le_of_lt_succ a.isLt))⟩
  hom := fun a b h => ⟨CommaHom.u (a := σ.ob a) (b := σ.ob b) (σ.hom a b h), congrArg CommaHom.u (σ.hom_comp a b (Fin.last k) h (Nat.le_of_lt_succ b.isLt))⟩
  hom_refl := fun a => chExt (congrArg (CommaHom.u (a := σ.ob a) (b := σ.ob a)) (σ.hom_refl a))
  hom_comp := fun a b c h h' => chExt (congrArg (CommaHom.u (a := σ.ob a) (b := σ.ob c)) (σ.hom_comp a b c h h'))

theorem chain_map {I J : SmallCat} {F : CatFunctor I J} {j : J.Obj} {k m : Nat}
    (σ : NerveSimplex (CommaCat F j) k) (α : MonoMap m k) :
    (nerve _).map α (chain σ) =
      commaNervePush (CatFunctor.id I)
        (CommaHom.u (σ.hom (α.toFun (Fin.last m)) (Fin.last k) (Nat.le_of_lt_succ (Fin.isLt _))))
        (chain ((nerve (CommaCat F j)).map α σ)) := by
  apply nsExt
  · intro a
    exact congrArg (CommaObj.mk (F := CatFunctor.id I) (CommaObj.src (σ.ob (α.toFun a))))
      (congrArg CommaHom.u (σ.hom_comp (α.toFun a) (α.toFun (Fin.last m)) (Fin.last k)
        (α.mono (Nat.le_of_lt_succ a.isLt)) (Nat.le_of_lt_succ (Fin.isLt _)))).symm
  · intro a b h
    exact HEq.rfl

def toN {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) (n : Nat)
    (τ : SimpNatTrans (prodDiagram (underNerveDiagram (CatFunctor.id I)) (stdSimplex n)) (diagramComp X F)) :
    SimpNatTrans (prodDiagram (underNerveDiagram F) (stdSimplex n)) X where
  app := fun j =>
    { app := fun k p => (X.map (CommaObj.hom (NerveSimplex.ob p.1 (Fin.last k)))).app k
        ((τ.app (CommaObj.src (NerveSimplex.ob p.1 (Fin.last k)))).app k (chain p.1, p.2))
      nat := fun {m k} α p => by
        obtain ⟨σ, q⟩ := p
        have e1 := (X.map (CommaObj.hom (NerveSimplex.ob σ (Fin.last k)))).nat α
          ((τ.app (CommaObj.src (NerveSimplex.ob σ (Fin.last k)))).app k (chain σ, q))
        refine Eq.trans ?_ e1
        have e2 := (τ.app (CommaObj.src (NerveSimplex.ob σ (Fin.last k)))).nat α (chain σ, q)
        refine Eq.trans ?_ (congrArg _ e2)
        have e3 := τ.nat (CommaHom.u (NerveSimplex.hom σ (α.toFun (Fin.last m)) (Fin.last k) (Nat.le_of_lt_succ (Fin.isLt _)))) m
          (chain ((nerve (CommaCat F j)).map α σ), MonoMap.comp q α)
        have e4 := congrArg (fun z => (τ.app (CommaObj.src (NerveSimplex.ob σ (Fin.last k)))).app m (z, MonoMap.comp q α))
          (chain_map σ α)
        refine Eq.trans ?_ (congrArg _ (e4.trans e3).symm)
        refine Eq.trans ?_ (dmc X _ _ m _)
        have e5 := CommaHom.comm (NerveSimplex.hom σ (α.toFun (Fin.last m)) (Fin.last k) (Nat.le_of_lt_succ (Fin.isLt _)))
        exact congrArg (fun z => (X.map z).app m ((τ.app (CommaObj.src (NerveSimplex.ob σ (α.toFun (Fin.last m))))).app m
          (chain ((nerve (CommaCat F j)).map α σ), MonoMap.comp q α))) e5.symm }
  nat := fun f k p => dmc X f _ k _

def liftF {I J : SmallCat} (F : CatFunctor I J) (i : I.Obj) {k : Nat}
    (σ : NerveSimplex (CommaCat (CatFunctor.id I) i) k) : NerveSimplex (CommaCat F (F.obj i)) k where
  ob := fun a => ⟨CommaObj.src (σ.ob a), F.map (CommaObj.hom (σ.ob a))⟩
  hom := fun a b h => ⟨CommaHom.u (a := σ.ob a) (b := σ.ob b) (σ.hom a b h),
    (F.map_comp _ _).symm.trans (congrArg F.map (CommaHom.comm (σ.hom a b h)))⟩
  hom_refl := fun a => chExt (congrArg (CommaHom.u (a := σ.ob a) (b := σ.ob a)) (σ.hom_refl a))
  hom_comp := fun a b c h h' => chExt (congrArg (CommaHom.u (a := σ.ob a) (b := σ.ob c)) (σ.hom_comp a b c h h'))

def fromN {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) (n : Nat)
    (τ : SimpNatTrans (prodDiagram (underNerveDiagram F) (stdSimplex n)) X) :
    SimpNatTrans (prodDiagram (underNerveDiagram (CatFunctor.id I)) (stdSimplex n)) (diagramComp X F) where
  app := fun i =>
    { app := fun k p => (τ.app (F.obj i)).app k (liftF F i p.1, p.2)
      nat := fun α p => (τ.app (F.obj i)).nat α (liftF F i p.1, p.2) }
  nat := fun {x y} f k p => by
    refine Eq.trans ?_ (τ.nat (F.map f) k (liftF F x p.1, p.2))
    refine congrArg (fun z => (τ.app (F.obj y)).app k (z, p.2)) ?_
    apply nsExt
    · intro a
      exact congrArg (CommaObj.mk (F := F) _) (F.map_comp _ _)
    · intro a b h
      exact HEq.rfl

def toNat {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap (holim I (diagramComp X F)) (natSimp (underNerveDiagram F) X) where
  app := toN F X
  nat := fun _ _ => rfl

def fromNat {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap (natSimp (underNerveDiagram F) X) (holim I (diagramComp X F)) where
  app := fromN F X
  nat := fun _ _ => rfl

theorem p1a {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap.comp (fromNat F X) (toNat F X) = SimpMap.id (holim I (diagramComp X F)) := by
  apply smExt
  intro n τ
  apply ntExt
  intro i k p
  obtain ⟨σ, q⟩ := p
  refine Eq.trans (SimpNatTrans.nat τ (CommaObj.hom (NerveSimplex.ob σ (Fin.last k))) k (chain σ, q)).symm ?_
  refine congrArg (fun z => (SimpNatTrans.app τ i).app k (z, q)) ?_
  apply nsExt
  · intro a
    exact congrArg (CommaObj.mk (F := CatFunctor.id I) _) (CommaHom.comm (NerveSimplex.hom σ a (Fin.last k) (Nat.le_of_lt_succ a.isLt)))
  · intro a b h
    exact HEq.rfl

theorem p1b {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap.comp (toNat F X) (fromNat F X) = SimpMap.id (natSimp (underNerveDiagram F) X) := by
  apply smExt
  intro n τ
  apply ntExt
  intro j k p
  obtain ⟨σ, q⟩ := p
  refine Eq.trans (SimpNatTrans.nat τ (CommaObj.hom (NerveSimplex.ob σ (Fin.last k))) k (liftF F _ (chain σ), q)).symm ?_
  refine congrArg (fun z => (SimpNatTrans.app τ j).app k (z, q)) ?_
  apply nsExt
  · intro a
    exact congrArg (CommaObj.mk (F := F) _) (CommaHom.comm (NerveSimplex.hom σ a (Fin.last k) (Nat.le_of_lt_succ a.isLt)))
  · intro a b h
    exact HEq.rfl

theorem p1c {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap.comp (toNat F X) (holimRestr F X) = natSimpPrecomp (commaComparison F) := by
  apply smExt
  intro n τ
  apply ntExt
  intro j k p
  obtain ⟨σ, q⟩ := p
  refine Eq.trans (SimpNatTrans.nat τ (CommaObj.hom (NerveSimplex.ob σ (Fin.last k))) k
    (functorOnSliceNerve F _ (chain σ), q)).symm ?_
  refine congrArg (fun z => (SimpNatTrans.app τ j).app k (z, q)) ?_
  apply nsExt
  · intro a
    exact congrArg (CommaObj.mk (F := CatFunctor.id J) _) (CommaHom.comm (NerveSimplex.hom σ a (Fin.last k) (Nat.le_of_lt_succ a.isLt)))
  · intro a b h
    exact HEq.rfl

def preHom {J : SmallCat} {A : SimpDiagram J} (X : SimpDiagram J) {α : SimpNatTrans A A}
    (H : SimpNatHomotopy α (SimpNatTrans.id A)) :
    SimpHomotopy (natSimpPrecomp (X := X) α) (SimpMap.id (natSimp A X)) where
  hom :=
    { app := fun n t =>
        { app := fun j =>
            { app := fun k p => (SimpNatTrans.app t.1 j).app k
                ((H.hom.app j).app k (p.1, MonoMap.comp t.2 p.2), p.2)
              nat := fun β p => by
                refine Eq.trans ?_ ((SimpNatTrans.app t.1 j).nat β
                  ((H.hom.app j).app _ (p.1, MonoMap.comp t.2 p.2), p.2))
                exact congrArg (fun z => (SimpNatTrans.app t.1 j).app _ (z, MonoMap.comp p.2 β))
                  ((H.hom.app j).nat β (p.1, MonoMap.comp t.2 p.2)) }
          nat := fun {x y} f k p => by
            refine Eq.trans ?_ (SimpNatTrans.nat t.1 f k
                  ((H.hom.app x).app _ (p.1, MonoMap.comp t.2 p.2), p.2))
            exact congrArg (fun z => (SimpNatTrans.app t.1 y).app _ (z, p.2))
                  (H.hom.nat f k (p.1, MonoMap.comp t.2 p.2)) }
      nat := fun _ _ => rfl }
  at0 := fun n τ => ntExt fun j k p =>
    congrArg (fun z => (SimpNatTrans.app τ j).app k (z, p.2)) (H.at0 j k p.1)
  at1 := fun n τ => ntExt fun j k p =>
    congrArg (fun z => (SimpNatTrans.app τ j).app k (z, p.2)) (H.at1 j k p.1)

def whisk {K' K L M : SimpSet} (u : SimpMap L M) (v : SimpMap K' K) {f g : SimpMap K L}
    (H : SimpHomotopy f g) :
    SimpHomotopy (SimpMap.comp u (SimpMap.comp f v)) (SimpMap.comp u (SimpMap.comp g v)) where
  hom :=
    { app := fun n p => u.app n (H.hom.app n (v.app n p.1, p.2))
      nat := fun α p => by
        refine Eq.trans ?_ (u.nat α _)
        refine congrArg (u.app _) ?_
        refine Eq.trans ?_ (H.hom.nat α (v.app _ p.1, p.2))
        exact congrArg (fun z => H.hom.app _ (z, MonoMap.comp p.2 α)) (v.nat α p.1) }
  at0 := fun n x => congrArg (u.app n) (H.at0 n (v.app n x))
  at1 := fun n x => congrArg (u.app n) (H.at1 n (v.app n x))

theorem p2 {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J)
    (h : Nonempty (SimpNatHomotopyEquiv (commaComparison F))) :
    Nonempty (SimpHomotopyEquiv (holimRestr F X)) := by
  obtain ⟨E⟩ := h
  have hr : holimRestr F X = SimpMap.comp (fromNat F X) (natSimpPrecomp (commaComparison F)) := by
    rw [← p1c]
    exact (congrArg (fun z => SimpMap.comp z (holimRestr F X)) (p1a F X)).symm
  have L : SimpHomotopy (SimpMap.comp (SimpMap.comp (natSimpPrecomp E.inv) (toNat F X)) (holimRestr F X))
      (SimpMap.id (holim J X)) := by
    have e : SimpMap.comp (SimpMap.comp (natSimpPrecomp E.inv) (toNat F X)) (holimRestr F X)
        = natSimpPrecomp (X := X) (SimpNatTrans.comp (commaComparison F) E.inv) :=
      congrArg (fun z => SimpMap.comp (natSimpPrecomp E.inv) z) (p1c F X)
    rw [e]
    exact preHom X E.rightHom
  have R : SimpHomotopy (SimpMap.comp (holimRestr F X) (SimpMap.comp (natSimpPrecomp E.inv) (toNat F X)))
      (SimpMap.id (holim I (diagramComp X F))) := by
    have W := whisk (fromNat F X) (toNat F X) (preHom X E.leftHom)
    have e2 : SimpMap.comp (fromNat F X) (SimpMap.comp (SimpMap.id _) (toNat F X)) = SimpMap.id _ := p1a F X
    rw [e2] at W
    rw [hr]
    exact W
  exact ⟨⟨_, L, R⟩⟩

def idx (w : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if w (n + 1) ≤ s then n + 1 else idx w s n

theorem idx_le (w : Nat → Nat) (s n : Nat) : idx w s n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => unfold idx; split <;> omega

theorem idx_mono (w : Nat → Nat) {s s' : Nat} (h : s ≤ s') (n : Nat) : idx w s n ≤ idx w s' n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have := idx_le w s n
    unfold idx
    split <;> split <;> omega

theorem idx_ge (w : Nat → Nat) (s a : Nat) (ha : w a ≤ s) (n : Nat) (h : a ≤ n) : a ≤ idx w s n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold idx
    split
    · exact h
    · rename_i hn
      by_cases e : a = n + 1
      · subst e; exact absurd ha hn
      · exact ih (by omega)

theorem idx_w (w : Nat → Nat) (s n : Nat) : w (idx w s n) ≤ s ∨ idx w s n = 0 := by
  induction n with
  | zero => right; rfl
  | succ n ih =>
    unfold idx
    split
    · left; assumption
    · exact ih

theorem factor {q r k : Nat} (α : MonoMap q r) (p : MonoMap q k) :
    ∃ (S : MonoMap q (r + k)) (T : MonoMap (r + k) q),
      MonoMap.comp α (MonoMap.comp T S) = α ∧ MonoMap.comp p (MonoMap.comp T S) = p := by
  let w : Nat → Nat := fun n => if h : n < q + 1 then (α.toFun ⟨n, h⟩).val + (p.toFun ⟨n, h⟩).val else 0
  have hw : ∀ a : Fin (q + 1), w a.val = (α.toFun a).val + (p.toFun a).val := fun a => dif_pos a.isLt
  let S : MonoMap q (r + k) :=
    ⟨fun a => ⟨(α.toFun a).val + (p.toFun a).val, by
        have := (α.toFun a).isLt; have := (p.toFun a).isLt; omega⟩,
      fun {a b} h => Nat.add_le_add (α.mono h) (p.mono h)⟩
  let T : MonoMap (r + k) q :=
    ⟨fun s => ⟨idx w s.val q, Nat.lt_succ_of_le (idx_le _ _ _)⟩, fun {a b} h => idx_mono w h q⟩
  have key : ∀ a : Fin (q + 1), (α.toFun (T.toFun (S.toFun a))).val = (α.toFun a).val ∧
      (p.toFun (T.toFun (S.toFun a))).val = (p.toFun a).val := by
    intro a
    have hge : a.val ≤ (T.toFun (S.toFun a)).val :=
      idx_ge w _ a.val (Nat.le_of_eq (hw a)) q (Nat.le_of_lt_succ a.isLt)
    have h1 := α.mono hge
    have h2 := p.mono hge
    have h3 : w (T.toFun (S.toFun a)).val ≤ (α.toFun a).val + (p.toFun a).val ∨
      (T.toFun (S.toFun a)).val = 0 := idx_w w _ q
    cases h3 with
    | inl h3 => rw [hw] at h3; omega
    | inr h3 =>
      have : T.toFun (S.toFun a) = a := Fin.ext (by omega)
      rw [this]; exact ⟨rfl, rfl⟩
  exact ⟨S, T, mmExt fun a => Fin.ext (key a).1, mmExt fun a => Fin.ext (key a).2⟩

theorem low {K Y : SimpSet} {c d k q r : Nat} (hY : IsStrictlyConnected Y c)
    (t1 t2 : SimpMap (simpProd K (stdSimplex k)) Y) (hr : r ≤ d) (hc : d + k ≤ c)
    (α : MonoMap q r) (y : K.obj r) (x : K.obj q) (hy : K.map α y = x) (p : MonoMap q k) :
    t1.app q (x, p) = t2.app q (x, p) := by
  obtain ⟨S, T, h1, h2⟩ := factor α p
  have e : ((x, p) : (simpProd K (stdSimplex k)).obj q) =
      (simpProd K (stdSimplex k)).map S ((simpProd K (stdSimplex k)).map T (x, p)) := by
    refine Prod.ext ?_ h2.symm
    change x = K.map S (K.map T x)
    rw [← K.map_comp, ← hy, ← K.map_comp, h1]
  rw [e, t1.nat, t2.nat]
  exact congrArg _ (hY (r + k) (by omega) _ _)

theorem p3a {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) (c d k : Nat)
    (hX : ∀ j : J.Obj, IsStrictlyConnected (X.obj j) c)
    (hd : ∀ j : J.Obj, RelDimLe ((commaComparison F).app j) d) (hc : d + k ≤ c)
    (s t : (holim J X).obj k) (h : (holimRestr F X).app k s = (holimRestr F X).app k t) : s = t := by
  have h' : (natSimpPrecomp (X := X) (commaComparison F)).app k s
      = (natSimpPrecomp (X := X) (commaComparison F)).app k t := by
    rw [← p1c]
    exact congrArg ((toNat F X).app k) h
  apply ntExt
  intro j q p
  obtain ⟨x, p⟩ := p
  cases hd j q x with
  | inl hh =>
    obtain ⟨a, ha⟩ := hh
    rw [← ha]
    exact congrArg (fun z => (SimpNatTrans.app z j).app q (a, p)) h'
  | inr hh =>
    obtain ⟨r, hr, α, y, hy⟩ := hh
    exact low (hX j) _ _ hr hc α y x hy p

theorem p3b {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) (c d k : Nat)
    (hp : Nonempty (PointedDiagram X))
    (hX : ∀ j : J.Obj, IsStrictlyConnected (X.obj j) c)
    (hI : ∀ i : I.Obj, DimLe ((underNerveDiagram (CatFunctor.id I)).obj i) d)
    (hJ : ∀ j : J.Obj, DimLe ((underNerveDiagram (CatFunctor.id J)).obj j) d) (hc : d + k ≤ c) :
    (∀ s t : (holim J X).obj k,
      (holimRestr F X).app k s = (holimRestr F X).app k t → s = t) ∧
    (∀ τ : (holim I (diagramComp X F)).obj k, ∃ σ : (holim J X).obj k, (holimRestr F X).app k σ = τ) := by
  refine ⟨p3a F X c d k hX (fun j q x => Or.inr (hJ j q x)) hc, fun τ => ?_⟩
  obtain ⟨P⟩ := hp
  refine ⟨SimpNatTrans.mk (fun j => ⟨fun n _ => (P.pt j).app n (), fun α _ => (P.pt j).nat α ()⟩)
    (fun f n _ => (P.nat f n).symm), ?_⟩
  apply ntExt
  intro i q p
  obtain ⟨x, p⟩ := p
  obtain ⟨r, hr, α, y, hy⟩ := hI i q x
  exact low (hX (F.obj i)) _ _ hr hc α y x hy p

theorem thin {I J : SmallCat} {F : CatFunctor I J} {j : J.Obj} {n : Nat}
    (hs : ∀ (a b : I.Obj) (f g : I.Hom a b), f = g)
    {s t : NerveSimplex (CommaCat F j) n} (h1 : ∀ a, s.ob a = t.ob a) : s = t := by
  cases s with
  | mk o1 m1 r1 c1 =>
  cases t with
  | mk o2 m2 r2 c2 =>
  have e := funext h1
  dsimp only at e
  subst e
  have e2 : m1 = m2 := by
    funext a b h
    exact chExt (hs _ _ _ _)
  subst e2
  rfl

theorem plEq {p : Prop} (a b : PLift p) : a = b := by
  cases a; cases b; rfl

theorem coEq0 {i : puncCube0.Obj} (a b : CommaObj (CatFunctor.id puncCube0) i) : a = b := by
  cases a with
  | mk a f =>
  cases b with
  | mk b g =>
  have h1 : a = b := Subsingleton.elim (α := Unit) a b
  subst h1
  have h2 : f = g := Subsingleton.elim (α := Unit) f g
  subst h2
  rfl

theorem dim0 (i : puncCube0.Obj) : DimLe ((underNerveDiagram (CatFunctor.id puncCube0)).obj i) 1 := by
  intro q x
  refine ⟨0, Nat.zero_le 1, ⟨fun _ => 0, fun _ => Nat.le_refl _⟩,
    (nerve (CommaCat (CatFunctor.id puncCube0) i)).map ⟨fun _ => 0, fun _ => Nat.le_refl _⟩ x, ?_⟩
  exact thin (fun _ _ f g => Subsingleton.elim (α := Unit) f g) (fun a => coEq0 _ _)

def isTop : Punc1Obj → Bool
  | Punc1Obj.top => true
  | _ => false

theorem le_top {a b : Punc1Obj} (h : punc1Le a b) (ha : isTop a = true) : b = a := by
  cases a <;> cases b <;> first | rfl | exact False.elim h | cases ha

theorem le_bot {a b : Punc1Obj} (h : punc1Le a b) (hb : isTop b = false) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim h | cases hb

theorem coEq {j : Punc1Obj} {a b : CommaObj (CatFunctor.id puncCube1) j} (h : a.src = b.src) : a = b := by
  cases a with
  | mk a f =>
  cases b with
  | mk b g =>
  dsimp only at h
  subst h
  have h2 : f = g := plEq (p := punc1Le a j) f g
  subst h2
  rfl

theorem dim1 (j : puncCube1.Obj) : DimLe ((underNerveDiagram (CatFunctor.id puncCube1)).obj j) 1 := by
  intro q x
  let x' : NerveSimplex (CommaCat (CatFunctor.id puncCube1) j) q := x
  have hle : ∀ a b : Fin (q + 1), a.val ≤ b.val → punc1Le (CommaObj.src (x'.ob a)) (CommaObj.src (x'.ob b)) :=
    fun a b h => PLift.down (CommaHom.u (x'.hom a b h))
  let α : MonoMap q 1 := ⟨fun a => if isTop (CommaObj.src (x'.ob a)) = true then 1 else 0, by
    intro a b h
    by_cases ha : isTop (CommaObj.src (x'.ob a)) = true
    · have hb : isTop (CommaObj.src (x'.ob b)) = true := by rw [le_top (hle a b h) ha]; exact ha
      exact Nat.le_of_eq (by rw [if_pos ha, if_pos hb])
    · rw [if_neg ha]; exact Nat.zero_le _⟩
  let β : MonoMap 1 q := ⟨fun a => if a.val = 0 then 0 else Fin.last q, by
    intro a b h
    by_cases ha : a.val = 0
    · rw [if_pos ha]; exact Nat.zero_le _
    · have hb : b.val ≠ 0 := by omega
      exact Nat.le_of_eq (by rw [if_neg ha, if_neg hb])⟩
  refine ⟨1, Nat.le_refl 1, α, (nerve (CommaCat (CatFunctor.id puncCube1) j)).map β x', ?_⟩
  refine thin (s := (nerve _).map α ((nerve _).map β x')) (t := x') (fun a b f g => plEq (p := punc1Le a b) f g) (fun a => ?_)
  change x'.ob (β.toFun (α.toFun a)) = x'.ob a
  by_cases ha : isTop (CommaObj.src (x'.ob a)) = true
  · have e : β.toFun (α.toFun a) = Fin.last q := by
      have : α.toFun a = 1 := if_pos ha
      rw [this]; rfl
    rw [e]
    exact coEq (le_top (hle a (Fin.last q) (Nat.le_of_lt_succ a.isLt)) ha)
  · have e : β.toFun (α.toFun a) = 0 := by
      have : α.toFun a = 0 := if_neg ha
      rw [this]; rfl
    rw [e]
    exact coEq (le_bot (hle 0 a (Nat.zero_le _)) (by simpa using ha))

theorem bzExt {n : Nat} {s t : NerveSimplex bz2Cat n} (h : ∀ a b h, s.hom a b h = t.hom a b h) : s = t := by
  cases s with
  | mk o1 m1 r1 c1 =>
  cases t with
  | mk o2 m2 r2 c2 =>
  have o : o1 = o2 := funext fun _ => Subsingleton.elim (α := Unit) _ _
  subst o
  have e : m1 = m2 := funext fun a => funext fun b => funext fun k => h a b k
  subst e
  rfl

theorem conn0 (j : Punc1Obj) : IsStrictlyConnected (babyDiagram.obj j) 0 := by
  intro q hq a b
  have hq0 : q = 0 := Nat.le_zero.mp hq
  subst hq0
  cases j with
  | s0 => rfl
  | s1 => rfl
  | top =>
    apply bzExt
    intro x y h
    have hx : x = 0 := Fin.ext (by omega)
    have hy : y = 0 := Fin.ext (by omega)
    subst hx
    subst hy
    exact (NerveSimplex.hom_refl a 0).trans (NerveSimplex.hom_refl b 0).symm

def wt : Punc1Obj → Punc1Obj → Bool
  | Punc1Obj.s0, Punc1Obj.top => true
  | _, _ => false

theorem wt_refl (a : Punc1Obj) : wt a a = false := by cases a <;> rfl

theorem wt_comp {a b c : Punc1Obj} (h : punc1Le a b) (h' : punc1Le b c) :
    xor (wt b c) (wt a b) = wt a c := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact False.elim h | exact False.elim h'

theorem wt_bot {a b c : Punc1Obj} (hb : punc1Le b c) (hc : isTop c = false) : wt a b = false := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact False.elim hb | cases hc

def wtMap {j : Punc1Obj} {n : Nat} (σ : NerveSimplex (CommaCat (CatFunctor.id puncCube1) j) n) :
    NerveSimplex bz2Cat n where
  ob := fun _ => ()
  hom := fun a b _ => wt (CommaObj.src (σ.ob a)) (CommaObj.src (σ.ob b))
  hom_refl := fun _ => wt_refl _
  hom_comp := fun a b c h h' => wt_comp (PLift.down (CommaHom.u (σ.hom a b h))) (PLift.down (CommaHom.u (σ.hom b c h')))

theorem wtMap_bot {j : Punc1Obj} {n : Nat} (hj : isTop j = false)
    (σ : NerveSimplex (CommaCat (CatFunctor.id puncCube1) j) n) : wtMap σ = ptToBZ2.app n () :=
  bzExt fun _ b _ => wt_bot (PLift.down (CommaObj.hom (σ.ob b))) hj

def s1 : SimpNatTrans (prodDiagram (underNerveDiagram (CatFunctor.id puncCube1)) (stdSimplex 0)) babyDiagram where
  app := fun j => match j with
    | Punc1Obj.s0 => ⟨fun _ _ => (), fun _ _ => rfl⟩
    | Punc1Obj.s1 => ⟨fun _ _ => (), fun _ _ => rfl⟩
    | Punc1Obj.top => ⟨fun n _ => ptToBZ2.app n (), fun _ _ => rfl⟩
  nat := fun {x y} f n a => by
    cases x <;> cases y <;> first | exact False.elim f.down | rfl

def s2 : SimpNatTrans (prodDiagram (underNerveDiagram (CatFunctor.id puncCube1)) (stdSimplex 0)) babyDiagram where
  app := fun j => match j with
    | Punc1Obj.s0 => ⟨fun _ _ => (), fun _ _ => rfl⟩
    | Punc1Obj.s1 => ⟨fun _ _ => (), fun _ _ => rfl⟩
    | Punc1Obj.top => ⟨fun _ p => wtMap p.1, fun _ _ => rfl⟩
  nat := fun {x y} f n a => by
    cases x <;> cases y <;> first
      | exact False.elim f.down
      | exact wtMap_bot (j := Punc1Obj.s0) rfl a.1
      | exact wtMap_bot (j := Punc1Obj.s1) rfl a.1
      | rfl

def eo : Nat → Punc1Obj
  | 0 => Punc1Obj.s0
  | _ + 1 => Punc1Obj.top

theorem eo_top (n : Nat) : punc1Le (eo n) Punc1Obj.top := by
  cases n <;> exact True.intro

theorem eo_le {m n : Nat} (h : m ≤ n) : punc1Le (eo m) (eo n) := by
  cases m <;> cases n <;> first | exact True.intro | omega

def edge : NerveSimplex (CommaCat (CatFunctor.id puncCube1) Punc1Obj.top) 1 where
  ob := fun a => ⟨eo a.val, ⟨eo_top a.val⟩⟩
  hom := fun a b h => ⟨⟨eo_le h⟩, rfl⟩
  hom_refl := fun _ => rfl
  hom_comp := fun _ _ _ _ _ => rfl

theorem s_ne : s1 ≠ s2 := by
  intro h
  have h1 : ptToBZ2.app 1 () = wtMap edge :=
    congrArg (fun z => (SimpNatTrans.app z Punc1Obj.top).app 1 (edge, ⟨fun _ => 0, fun _ => Nat.le_refl _⟩)) h
  have h2 : false = true := congrArg (fun z => NerveSimplex.hom z 0 1 (Nat.zero_le _)) h1
  cases h2

theorem s_eq : (holimRestr puncCubeIncl babyDiagram).app 0 s1 = (holimRestr puncCubeIncl babyDiagram).app 0 s2 :=
  ntExt fun _ _ _ => bzExt fun _ _ _ => rfl

theorem all : type_of% @OMA.S_mo_137055.main :=
  ⟨fun _ _ F X => ⟨toNat F X, fromNat F X, p1a F X, p1b F X, p1c F X⟩,
    fun _ _ F X h => p2 F X h,
    ⟨fun _ _ F X c d k h1 h2 h3 => p3a F X c d k h1 h2 h3,
     fun _ _ F X c d k h0 h1 h2 h3 h4 => p3b F X c d k h0 h1 h2 h3 h4⟩,
    fun X h0 h1 => p3b puncCubeIncl X 1 1 0 h0 h1 dim0 dim1 (Nat.le_refl 1),
    conn0, s1, s2, s_ne, s_eq⟩

end OMA.P137055

theorem OMA.solution : type_of% @OMA.S_mo_137055.main := by
  exact OMA.P137055.all
