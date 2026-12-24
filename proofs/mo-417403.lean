import OMAStatements.S_mo_417403

open OMA.S_mo_417403

namespace OMA417403

private theorem hom_ext {A B : SSet} {f g : SSetHom A B}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f
  cases g
  congr
  exact funext fun n => funext (h n)

private theorem at_app {A B : SSet} {f g : SSetHom A B} (h : f = g)
    (n : Nat) (x : A.obj n) : f.app n x = g.app n x :=
  congrArg (fun k : SSetHom A B => k.app n x) h

private theorem assoc {A B C D : SSet} (k : SSetHom C D) (g : SSetHom B C)
    (f : SSetHom A B) : sComp (sComp k g) f = sComp k (sComp g f) := rfl

private theorem id_left {A B : SSet} (f : SSetHom A B) : sComp (sId B) f = f := rfl

private theorem id_right {A B : SSet} (f : SSetHom A B) : sComp f (sId A) = f := rfl

private def pb {X T S : SSet} {p : SSetHom X S} {f : SSetHom T S} {n : Nat}
    (x : X.obj n) (t : T.obj n) (h : p.app n x = f.app n t) : (sPullback p f).obj n :=
  ⟨(x, t), h⟩

private def pair {A X T S : SSet} {p : SSetHom X S} {f : SSetHom T S}
    (a : SSetHom A X) (b : SSetHom A T) (h : sComp p a = sComp f b) :
    SSetHom A (sPullback p f) where
  app n z := pb (a.app n z) (b.app n z) (at_app h n z)
  naturality φ z := Subtype.ext (Prod.ext (a.naturality φ z) (b.naturality φ z))

private theorem pb_ext {A X T S : SSet} {p : SSetHom X S} {f : SSetHom T S}
    {a b : SSetHom A (sPullback p f)}
    (h : sComp (sPullbackFst p f) a = sComp (sPullbackFst p f) b)
    (k : sComp (sPullbackSnd p f) a = sComp (sPullbackSnd p f) b) : a = b :=
  hom_ext fun n z => Subtype.ext (Prod.ext (at_app h n z) (at_app k n z))

private theorem pb_comm {X T S : SSet} (p : SSetHom X S) (f : SSetHom T S) :
    sComp p (sPullbackFst p f) = sComp f (sPullbackSnd p f) :=
  hom_ext fun _ z => z.property

private theorem pull_lift {A B X S T : SSet} (f : SSetHom A B) (p : SSetHom X S)
    (g : SSetHom T S) (u : SSetHom A (sPullback p g)) (v : SSetHom B T)
    (h : sComp (sPullbackSnd p g) u = sComp v f)
    (lift : ∃ l : SSetHom B X,
      sComp l f = sComp (sPullbackFst p g) u ∧ sComp p l = sComp g v) :
    ∃ l : SSetHom B (sPullback p g), sComp l f = u ∧ sComp (sPullbackSnd p g) l = v := by
  obtain ⟨l, hl, hr⟩ := lift
  refine ⟨pair l v hr, pb_ext ?_ ?_, rfl⟩
  · exact hl
  · exact h.symm

private theorem pull_cart {X S T : SSet} (p : SSetHom X S) (g : SSetHom T S)
    (hp : IsCartesianFibration p) : IsCartesianFibration (sPullbackSnd p g) := by
  have sq {A B : SSet} (f : SSetHom A B) (u : SSetHom A (sPullback p g))
      (v : SSetHom B T) (h : sComp (sPullbackSnd p g) u = sComp v f) :
      sComp p (sComp (sPullbackFst p g) u) = sComp (sComp g v) f := calc
    _ = sComp (sComp p (sPullbackFst p g)) u := rfl
    _ = _ := by rw [pb_comm, assoc, h, assoc]
  constructor
  · intro n i hi hn u v h
    exact pull_lift _ p g u v h (hp.1 n i hi hn _ _ (sq _ u v h))
  · intro e x hx
    obtain ⟨d, hd, ht, he⟩ := hp.2 (g.app 1 e) x.val.1 (by
      change x.val.2 = T.map targetVertexMap e at hx
      rw [← g.naturality, ← hx]
      exact x.property)
    refine ⟨pb d e he, ?_, ?_, rfl⟩
    · intro n hn u v h hu
      exact pull_lift _ p g u v h
        (hd n hn _ _ (sq _ u v h) (congrArg (fun z : (sPullback p g).obj 1 => z.val.1) hu))
    · exact Subtype.ext (Prod.ext ht hx.symm)

private def pasting {X S U T : SSet} (p : SSetHom X U) (h : SSetHom S U)
    (f : SSetHom T S) :
    ArrowIso (sPullbackFst (sPullbackSnd p h) f) (sPullbackLift p h f) where
  domIso := {
    toHom := {
      app := fun n z => pb z.val.1.val.1 z.val.2
        (z.val.1.property.trans (congrArg (h.app n) z.property))
      naturality := fun _ _ => rfl }
    invHom := {
      app := fun n z => pb (pb z.val.1 (f.app n z.val.2) z.property) z.val.2 rfl
      naturality := fun φ z => Subtype.ext (Prod.ext
        (Subtype.ext (Prod.ext rfl (f.naturality φ z.val.2))) rfl) }
    left_inv := hom_ext fun _ z => Subtype.ext (Prod.ext
      (Subtype.ext (Prod.ext rfl z.property.symm)) rfl)
    right_inv := rfl }
  codIso := ⟨sId _, sId _, rfl, rfl⟩
  comm := hom_ext fun _ z => Subtype.ext (Prod.ext rfl z.property)

private def SliceCell {S X : SSet} (p : SSetHom X S) (Z : SSet)
    {n : Nat} (s : S.obj n) :=
  { a : ∀ (m : Nat) (φ : SimplexHom m n) (x : X.obj m),
        p.app m x = S.map φ s → Z.obj m //
    ∀ (m l : Nat) (φ : SimplexHom m n) (ψ : SimplexHom l m) (x : X.obj m)
      (hx : p.app m x = S.map φ s),
      Z.map ψ (a m φ x hx) =
        a l (SimplexHom.comp φ ψ) (X.map ψ x)
          (by rw [p.naturality, hx, S.map_comp]) }

private theorem cell_ext {S X Z : SSet} {p : SSetHom X S} {n : Nat}
    {s t : S.obj n} {a : SliceCell p Z s} {b : SliceCell p Z t} (e : s = t)
    (h : ∀ m φ x ha hb, a.val m φ x ha = b.val m φ x hb) :
    (⟨s,a⟩ : Σ u : S.obj n, SliceCell p Z u) = ⟨t,b⟩ := by
  subst t
  exact congrArg (Sigma.mk s) (Subtype.ext (funext fun m =>
    funext fun φ => funext fun x => funext fun hx => h m φ x hx hx))

private def depProd {S X : SSet} (p : SSetHom X S) (Z : SSet) : SSet where
  obj n := Σ s : S.obj n, SliceCell p Z s
  map φ z := ⟨S.map φ z.1, ⟨fun m ψ x hx =>
    z.2.val m (SimplexHom.comp φ ψ) x (by rw [S.map_comp]; exact hx),
    fun _ _ _ _ _ _ => z.2.property _ _ _ _ _ _⟩⟩
  map_id n z := by
    obtain ⟨s,a⟩ := z
    exact cell_ext (S.map_id n s) (fun _ _ _ _ _ => rfl)
  map_comp g f z := by
    obtain ⟨s,a⟩ := z
    exact cell_ext (S.map_comp g f s) (fun _ _ _ _ _ => rfl)

private def depProj {S X : SSet} (p : SSetHom X S) (Z : SSet) :
    SSetHom (depProd p Z) S where
  app := fun _ z => z.1
  naturality := fun _ _ => rfl

private def pack {S X T Z : SSet} (p : SSetHom X S) (f : SSetHom T S)
    (u : SSetHom (sPullback p f) Z) : SSetHom T (depProd p Z) where
  app n t := ⟨f.app n t, ⟨fun m φ x hx =>
    u.app m (pb x (T.map φ t) (hx.trans (f.naturality φ t).symm)),
    fun _ _ φ ψ x hx => by
      rw [← u.naturality]
      exact congrArg (u.app _) (Subtype.ext (Prod.ext rfl (T.map_comp φ ψ t).symm))⟩⟩
  naturality φ t := by
    refine cell_ext (f.naturality φ t) ?_
    intro l ψ x ha hb
    exact congrArg (u.app _) (Subtype.ext (Prod.ext rfl (T.map_comp φ ψ t).symm))

private def overMap {S X A B : SSet} (p : SSetHom X S) {f : SSetHom A S} {g : SSetHom B S}
    (k : SSetHom A B) (h : f = sComp g k) : SSetHom (sPullback p f) (sPullback p g) where
  app n z := pb z.val.1 (k.app n z.val.2) (z.property.trans (at_app h n z.val.2))
  naturality φ z := Subtype.ext (Prod.ext rfl (k.naturality φ z.val.2))

private theorem pack_comp {S X A B Z : SSet} (p : SSetHom X S)
    {f : SSetHom A S} {g : SSetHom B S} (k : SSetHom A B) (h : f = sComp g k)
    (u : SSetHom (sPullback p g) Z) :
    pack p f (sComp u (overMap p k h)) = sComp (pack p g u) k := by
  subst f
  apply hom_ext
  intro n a
  refine cell_ext rfl ?_
  intro m φ x ha hb
  exact congrArg (u.app m) (Subtype.ext (Prod.ext rfl (k.naturality φ a)))

private theorem eval_eq {S X Z : SSet} {p : SSetHom X S} {n m : Nat}
    {a b : (depProd p Z).obj n} (e : a = b) (φ : SimplexHom m n) (x : X.obj m)
    (ha : p.app m x = S.map φ a.1) (hb : p.app m x = S.map φ b.1) :
    a.2.val m φ x ha = b.2.val m φ x hb := by
  subst b
  rfl

private def unpack {S X T Z : SSet} (p : SSetHom X S) (f : SSetHom T S)
    (w : SSetHom T (depProd p Z)) (h : sComp (depProj p Z) w = f) :
    SSetHom (sPullback p f) Z where
  app n z :=
    (w.app n z.val.2).2.val n (SimplexHom.id n) z.val.1
      (z.property.trans ((at_app h n z.val.2).symm.trans (S.map_id n _).symm))
  naturality {m n} φ z := by
    let x := z.val.1
    let t := z.val.2
    have hs : p.app n x = S.map (SimplexHom.id n) (w.app n t).1 :=
      z.property.trans ((at_app h n t).symm.trans (S.map_id n _).symm)
    change (w.app m (T.map φ t)).2.val m (SimplexHom.id m) (X.map φ x) _ =
      Z.map φ ((w.app n t).2.val n (SimplexHom.id n) x hs)
    rw [(w.app n t).2.property n m (SimplexHom.id n) φ x hs]
    exact eval_eq (w.naturality φ t) (SimplexHom.id m) (X.map φ x) _ (by
      change p.app m (X.map φ x) = S.map (SimplexHom.id m) (S.map φ (w.app n t).1)
      rw [S.map_id, p.naturality, hs, S.map_id])

private theorem unpack_pack {S X T Z : SSet} (p : SSetHom X S) (f : SSetHom T S)
    (u : SSetHom (sPullback p f) Z) : unpack p f (pack p f u) rfl = u := by
  apply hom_ext
  intro n z
  exact congrArg (u.app n) (Subtype.ext (Prod.ext rfl (T.map_id n z.val.2)))

private theorem pack_unpack {S X T Z : SSet} (p : SSetHom X S) (f : SSetHom T S)
    (w : SSetHom T (depProd p Z)) (h : sComp (depProj p Z) w = f) :
    pack p f (unpack p f w h) = w := by
  subst f
  apply hom_ext
  intro n t
  refine cell_ext rfl ?_
  intro m φ x ha hb
  change (w.app m (T.map φ t)).2.val m (SimplexHom.id m) x _ = _
  exact eval_eq (w.naturality φ t) (SimplexHom.id m) x _ (by
    change p.app m x = S.map (SimplexHom.id m) (S.map φ (w.app n t).1)
    rw [S.map_id]
    exact hb)


private theorem pack_inj {S X T Z : SSet} (p : SSetHom X S) (f : SSetHom T S)
    {a b : SSetHom (sPullback p f) Z} (h : pack p f a = pack p f b) : a = b := by
  apply hom_ext
  intro n z
  have hh (u : SSetHom (sPullback p f) Z) :
      u.app n z = ((pack p f u).app n z.val.2).2.val n (SimplexHom.id n) z.val.1
        (z.property.trans (S.map_id n _).symm) := (at_app (unpack_pack p f u) n z).symm
  rw [hh a, hh b]
  exact eval_eq (at_app h n z.val.2) (SimplexHom.id n) z.val.1 _ _

private theorem unpack_comp {S X A B Z : SSet} (p : SSetHom X S)
    {f : SSetHom A S} {g : SSetHom B S} (k : SSetHom A B) (e : f = sComp g k)
    (w : SSetHom B (depProd p Z)) (h : sComp (depProj p Z) w = g)
    (u : SSetHom (sPullback p f) Z) :
    sComp (unpack p g w h) (overMap p k e) = u ↔ sComp w k = pack p f u := by
  have hp := pack_comp p k e (unpack p g w h)
  rw [pack_unpack] at hp
  rw [← hp]
  exact ⟨congrArg (pack p f), pack_inj p f⟩

private def relDiag {J : Type} (D : Diag J) {B S X : SSet} (c : Cocone D B)
    (q : SSetHom B S) (p : SSetHom X S) : Diag J where
  Hom := D.Hom
  obj j := sPullback p (sComp q (c.leg j))
  map u := overMap p (D.map u) (congrArg (sComp q) (c.comm u).symm)

private def relCocone {J : Type} (D : Diag J) {B S X : SSet} (c : Cocone D B)
    (q : SSetHom B S) (p : SSetHom X S) : Cocone (relDiag D c q p) (sPullback p q) where
  leg j := sPullbackLift p q (c.leg j)
  comm u := hom_ext fun n z => Subtype.ext (Prod.ext rfl (at_app (c.comm u) n z.val.2))

private theorem relColim {J : Type} (D : Diag J) {B S X : SSet} (c : Cocone D B)
    (q : SSetHom B S) (p : SSetHom X S) (hc : IsColimit D c) :
    IsColimit (relDiag D c q p) (relCocone D c q p) := by
  intro Z d
  let d' : Cocone D (depProd p Z) := {
    leg := fun j => pack p (sComp q (c.leg j)) (d.leg j)
    comm := fun u => (pack_comp p (D.map u) (congrArg (sComp q) (c.comm u).symm) _).symm.trans
      (congrArg (pack p _) (d.comm u)) }
  obtain ⟨⟨w, hw⟩, uniq⟩ := hc _ d'
  have proj : sComp (depProj p Z) w = q := by
    let cq : Cocone D S := ⟨fun j => sComp q (c.leg j),
      fun u => congrArg (sComp q) (c.comm u)⟩
    exact (hc S cq).2 _ q (fun j => congrArg (sComp (depProj p Z)) (hw j)) (fun _ => rfl)
  constructor
  · exact ⟨unpack p q w proj, fun j => (unpack_comp p (c.leg j) rfl w proj _).2 (hw j)⟩
  · intro a b ha hb
    apply pack_inj p q
    apply uniq
    · intro j
      exact (pack_comp p (c.leg j) rfl a).symm.trans (congrArg (pack p _) (ha j))
    · intro j
      exact (pack_comp p (c.leg j) rfl b).symm.trans (congrArg (pack p _) (hb j))

private def unitPB {S X : SSet} (p : SSetHom X S) : SSetHom X (sPullback p (sId S)) where
  app n x := pb x (p.app n x) rfl
  naturality φ x := Subtype.ext (Prod.ext rfl (p.naturality φ x))

private theorem unit_lift {S X T : SSet} (p : SSetHom X S) (f : SSetHom T S) :
    sComp (unitPB p) (sPullbackFst p f) = sPullbackLift p (sId S) f :=
  hom_ext fun _ z => Subtype.ext (Prod.ext rfl z.property)

private theorem universal_colim {J : Type} (D : Diag J) {S X : SSet} (c : Cocone D S)
    (p : SSetHom X S) (hc : IsColimit D c) :
    IsColimit (pullbackDiag D c p) (pullbackCocone D c p) := by
  intro Z d
  obtain ⟨⟨w, hw⟩, uniq⟩ := relColim D c (sId S) p hc Z d
  constructor
  · refine ⟨sComp w (unitPB p), fun j => ?_⟩
    change sComp (sComp w (unitPB p)) (sPullbackFst p (c.leg j)) = d.leg j
    rw [assoc, unit_lift]
    exact hw j
  · intro a b ha hb
    have e := uniq (sComp a (sPullbackFst p (sId S))) (sComp b (sPullbackFst p (sId S))) ha hb
    exact congrArg (fun k => sComp k (unitPB p)) e

private theorem universal_push {T S T' S' X : SSet} {f : SSetHom T S} {g : SSetHom T T'}
    {h : SSetHom S S'} {F : SSetHom T' S'} (p : SSetHom X S')
    (hs : IsPushoutSquare f g h F) :
    ∃ gX : SSetHom (sPullback p (sComp h f)) (sPullback p F),
      IsPushoutSquare (sPullbackLift p h f) gX (sPullbackFst p h) (sPullbackFst p F) := by
  let gX := overMap p g hs.1
  refine ⟨gX, rfl, ?_⟩
  intro Z u v huv
  have H : sComp (pack p h v) f = sComp (pack p F u) g := by
    rw [← pack_comp p f rfl v, ← pack_comp p g hs.1 u]
    exact congrArg (pack p _) huv
  obtain ⟨⟨w, wu, wv⟩, uniq⟩ := hs.2 _ _ _ H
  have proj : sComp (depProj p Z) w = sId S' := by
    exact (hs.2 S' F h hs.1).2 _ _
      (congrArg (sComp (depProj p Z)) wu) (congrArg (sComp (depProj p Z)) wv) rfl rfl
  constructor
  · refine ⟨sComp (unpack p (sId S') w proj) (unitPB p), ?_, ?_⟩
    · rw [assoc, unit_lift]
      exact (unpack_comp p F rfl w proj u).2 wu
    · rw [assoc, unit_lift]
      exact (unpack_comp p h rfl w proj v).2 wv
  · intro a b au av bu bv
    have key (z : SSetHom X Z) (k : SSetHom T' S') (y : SSetHom (sPullback p k) Z)
        (hy : sComp z (sPullbackFst p k) = y) :
        sComp (pack p (sId S') (sComp z (sPullbackFst p (sId S')))) k = pack p k y :=
      (pack_comp p k rfl _).symm.trans (congrArg (pack p k) hy)
    have key' (z : SSetHom X Z)
        (hy : sComp z (sPullbackFst p h) = v) :
        sComp (pack p (sId S') (sComp z (sPullbackFst p (sId S')))) h = pack p h v :=
      (pack_comp p h rfl _).symm.trans (congrArg (pack p h) hy)
    have e := pack_inj p (sId S') (uniq _ _ (key a F u au) (key' a av) (key b F u bu) (key' b bv))
    exact congrArg (fun k => sComp k (unitPB p)) e

private theorem iso_retract {A B A' B' : SSet} {f : SSetHom A B}
    {g : SSetHom A' B'} (e : ArrowIso f g) : IsRetract g f := by
  refine ⟨e.domIso.invHom, e.domIso.toHom, e.codIso.invHom, e.codIso.toHom,
    e.domIso.right_inv, e.codIso.right_inv, ?_, e.comm.symm⟩
  symm
  have hh := congrArg (fun k => sComp (sComp e.codIso.invHom k) e.domIso.invHom) e.comm
  calc
    sComp e.codIso.invHom g =
        sComp (sComp e.codIso.invHom (sComp g e.domIso.toHom)) e.domIso.invHom := by
      rw [← assoc e.codIso.invHom g, assoc, assoc, e.domIso.right_inv, id_right]
    _ = _ := by
      rw [← hh, ← assoc e.codIso.invHom e.codIso.toHom, e.codIso.left_inv, id_left]

private theorem llp_push {T S T' S' X Y : SSet} {f : SSetHom T S} {g : SSetHom T T'}
    {h : SSetHom S S'} {F : SSetHom T' S'} (e : IsPushoutSquare f g h F)
    (p : SSetHom X Y) (hf : HasLLP f p) : HasLLP F p := by
  intro u v huv
  obtain ⟨l, hl, hr⟩ := hf (sComp u g) (sComp v h) (by
    rw [← assoc, huv, assoc, ← e.1, ← assoc])
  obtain ⟨⟨w, wu, wl⟩, _⟩ := e.2 X u l hl
  refine ⟨w, wu, (e.2 Y (sComp p u) (sComp p l) ?_).2 _ _ ?_ ?_ huv.symm ?_⟩
  · rw [assoc, hl, ← assoc]
  · rw [assoc, wu]
  · rw [assoc, wl]
  · exact hr.symm

private theorem llp_retract {T' S' T S X Y : SSet} {F : SSetHom T' S'} {f : SSetHom T S}
    (e : IsRetract F f) (p : SSetHom X Y) (hf : HasLLP f p) : HasLLP F p := by
  obtain ⟨it,rt,is,rs,ht,hs,h1,h2⟩ := e
  intro u v h
  obtain ⟨l, hl, hr⟩ := hf (sComp u rt) (sComp v rs) (by
    rw [← assoc, h, assoc, h2, ← assoc])
  refine ⟨sComp l is, ?_, ?_⟩
  · rw [assoc, ← h1, ← assoc, hl, assoc, ht, id_right]
  · rw [← assoc, hr, assoc, hs, id_right]

private theorem llp_trans {A B X Y : SSet} {f : SSetHom A B} (p : SSetHom X Y)
    (D : TransfiniteDiag) (c : Cocone D.toDiag B) (eA : SSetIso A (D.obj D.bot))
    (hc : IsColimit D.toDiag c) (hf : sComp (c.leg D.bot) eA.toHom = f)
    (hs : ∀ a b (h : IsPred D.le a b), HasLLP (D.map h.1.1) p) : HasLLP f p := by
  classical
  intro u v huv
  let u0 := sComp u eA.invHom
  have h0 : sComp p u0 = sComp v (c.leg D.bot) := by
    change sComp p (sComp u eA.invHom) = _
    rw [← assoc, huv, ← hf]
    change sComp v (sComp (sComp (show SSetHom (D.obj D.bot) B from c.leg D.bot)
      eA.toHom) eA.invHom) = _
    rw [assoc, eA.right_inv, id_right]
    rfl
  let R (a b : D.I) := D.le a b ∧ a ≠ b
  let M (b : D.I) := SSetHom (D.obj b) X
  let OK (b : D.I) (rec : ∀ a, R a b → Option (M a)) (l : M b) :=
    sComp p l = sComp v (c.leg b) ∧ sComp l (D.map (D.bot_le b)) = u0 ∧
      ∀ a (h : R a b), rec a h = some (sComp l (D.map h.1))
  let step (b : D.I) (rec : ∀ a, R a b → Option (M a)) : Option (M b) :=
    if h : ∃ l, OK b rec l then some (Classical.choose h) else none
  let L : ∀ b, Option (M b) := D.wo.wf.fix step
  have good (b : D.I) : ∃ l, L b = some l ∧ OK b (fun a _ => L a) l := by
    induction b using D.wo.wf.induction with
    | h b ih =>
      have exists_l : ∃ l, OK b (fun a _ => L a) l := by
        by_cases eb : b = D.bot
        · subst b
          refine ⟨u0, h0, ?_, ?_⟩
          · rw [D.map_id, id_right]
          · intro a ha
            exact (ha.2 (D.wo.le_antisymm _ _ ha.1 (D.bot_le a))).elim
        · by_cases ep : ∃ a, IsPred D.le a b
          · obtain ⟨a, ha⟩ := ep
            obtain ⟨la, hla, hpa, hba, hco⟩ := ih a ha.1
            obtain ⟨l, hl, hr⟩ := hs a b ha la (sComp v (c.leg b)) (by
              exact hpa.trans (congrArg (sComp v) (c.comm (PLift.up ha.1.1)).symm))
            refine ⟨l, hr, ?_, ?_⟩
            · rw [D.map_comp (D.bot_le a) ha.1.1, ← assoc, hl, hba]
            · intro j hj
              have hja := ha.2 j hj
              by_cases ej : j = a
              · subst j
                exact hla.trans (congrArg some hl.symm)
              · refine (hco j ⟨hja, ej⟩).trans ?_
                rw [D.map_comp hja ha.1.1, ← assoc, hl]
          · let J := {a : D.I // R a b}
            let E : Diag J := {
              Hom := fun a j => PLift (D.le a.val j.val)
              obj := fun a => D.obj a.val
              map := fun h => D.map h.down }
            let cb : Cocone E (D.obj b) := {
              leg := fun a => D.map a.property.1
              comm := fun h => (D.map_comp h.down _).symm }
            have hcb : IsColimit E cb := D.limit_colim b eb ep
            let l' (a : J) : M a.val := Classical.choose (ih a.val a.property)
            have hl' (a : J) : L a.val = some (l' a) ∧ OK a.val (fun j _ => L j) (l' a) :=
              Classical.choose_spec (ih a.val a.property)
            let d : Cocone E X := {
              leg := l'
              comm := by
                intro a j h
                change sComp (l' j) (D.map h.down) = l' a
                by_cases ee : a = j
                · subst j
                  rw [D.map_id, id_right]
                · have hh := (hl' j).2.2.2 a.val ⟨h.down, fun e => ee (Subtype.ext e)⟩
                  exact (Option.some.inj ((hl' a).1.symm.trans hh)).symm }
            obtain ⟨⟨l, hl⟩, _⟩ := hcb X d
            have hh (a : J) : sComp l (D.map a.property.1) = l' a := hl a
            refine ⟨l, ?_, ?_, ?_⟩
            · let dy : Cocone E Y := ⟨fun a => sComp v (c.leg a.val),
                fun h => congrArg (sComp v) (c.comm h)⟩
              apply (hcb Y dy).2
              · intro a
                change sComp (sComp p l) (D.map a.property.1) = _
                rw [assoc, hh]
                exact (hl' a).2.1
              · intro a
                exact congrArg (sComp v) (c.comm (PLift.up a.property.1))
            · let a : J := ⟨D.bot, D.bot_le b, Ne.symm eb⟩
              have hba := (hl' a).2.2.1
              change sComp (l' a) (D.map (D.bot_le D.bot)) = u0 at hba
              rw [D.map_id, id_right] at hba
              exact (hh a).trans hba
            · intro a ha
              exact (hl' ⟨a,ha⟩).1.trans (congrArg some (hh ⟨a,ha⟩).symm)
      refine ⟨Classical.choose exists_l, ?_, Classical.choose_spec exists_l⟩
      change D.wo.wf.fix step b = _
      rw [WellFounded.fix_eq]
      exact dif_pos exists_l
  let l' (a : D.I) : M a := Classical.choose (good a)
  have hl' (a : D.I) : L a = some (l' a) ∧ OK a (fun j _ => L j) (l' a) :=
    Classical.choose_spec (good a)
  let d : Cocone D.toDiag X := {
    leg := l'
    comm := by
      intro a b h
      change sComp (l' b) (D.map h.down) = l' a
      by_cases ee : a = b
      · subst b
        rw [D.map_id, id_right]
      · have hh := (hl' b).2.2.2 a ⟨h.down, ee⟩
        exact (Option.some.inj ((hl' a).1.symm.trans hh)).symm }
  obtain ⟨⟨w, hw⟩, _⟩ := hc X d
  refine ⟨w, ?_, ?_⟩
  · have hb := (hl' D.bot).2.2.1
    rw [D.map_id, id_right] at hb
    have eq := congrArg (fun k : SSetHom (D.obj D.bot) X => sComp k eA.toHom) (hw D.bot)
    rw [← hf]
    refine eq.trans ?_
    change sComp (l' D.bot) eA.toHom = u
    rw [hb]
    change sComp (sComp u eA.invHom) eA.toHom = u
    rw [assoc, eA.left_inv, id_right]
  · let dv : Cocone D.toDiag Y := ⟨fun a => sComp v (c.leg a),
      fun h => congrArg (sComp v) (c.comm h)⟩
    refine (hc Y dv).2 _ _ (fun a => ?_) (fun _ => rfl)
    exact (congrArg (sComp p) (hw a)).trans (hl' a).2.1

private theorem llp_sat (Fib : ∀ {X Y : SSet}, SSetHom X Y → Prop) :
    IsWeaklySaturated (LLP Fib) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ e h _ _ p hp
    exact llp_retract (iso_retract e) p (h p hp)
  · intro _ _ _ _ _ _ _ _ e h _ _ p hp
    exact llp_push e p (h p hp)
  · intro _ _ _ h _ _ p hp
    obtain ⟨D,c,e,hc,hf,hs⟩ := h
    exact llp_trans p D c e hc hf (fun a b hh => hs a b hh p hp)
  · intro _ _ _ _ _ _ e h _ _ p hp
    exact llp_retract e p (h p hp)

private theorem inner_mem {W : ∀ {A B : SSet}, SSetHom A B → Prop}
    (hw : IsWeaklySaturated W)
    (hh : ∀ n i (hi : 0 < i) (hn : i < n), W (innerHornIncl n i hi hn))
    {A B : SSet} {f : SSetHom A B} (hf : InnerAnodyne f) : W f := by
  induction hf with
  | horn n i hi hn => exact hh n i hi hn
  | iso e _ hi => exact hw.1 e hi
  | pushout e _ hi => exact hw.2.1 e hi
  | transfinite D c e f hc hf _ hi => exact hw.2.2.1 ⟨D,c,e,hc,hf,hi⟩
  | retract e _ hi => exact hw.2.2.2 e hi

private theorem inner_llp {A B : SSet} {f : SSetHom A B} (hf : InnerAnodyne f) :
    LLP IsInnerFibration f :=
  inner_mem (llp_sat IsInnerFibration) (fun n i hi hn _ _ _ hp => hp n i hi hn) hf

private def probe (k : Nat) (E : Type) : SSet where
  obj n := SimplexHom k n → E
  map φ x ψ := x (SimplexHom.comp φ ψ)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

private def probeHom {A : SSet} {k : Nat} {E : Type} (e : A.obj k → E) :
    SSetHom A (probe k E) where
  app _ x φ := e (A.map φ x)
  naturality φ x := funext fun ψ => congrArg e (A.map_comp φ ψ x).symm

private def probeMap (k : Nat) : SSetHom (probe k Bool) (probe k Unit) where
  app _ _ _ := ()
  naturality _ _ := rfl

private theorem probe_inner (k : Nat) : IsInnerFibration (probeMap k) := by
  classical
  intro n i hi hn u v _
  let incl := innerHornIncl n i hi hn
  let e (x : (stdSimplex n).obj k) : Bool :=
    if h : ∃ a : (horn n i).obj k, incl.app k a = x then
      u.app k (Classical.choose h) (SimplexHom.id k)
    else false
  refine ⟨probeHom e, ?_, hom_ext fun _ _ => funext fun _ => Subsingleton.elim _ _⟩
  apply hom_ext
  intro m z
  funext φ
  change e ((stdSimplex n).map φ (incl.app m z)) = u.app m z φ
  rw [← incl.naturality]
  let a := (horn n i).map φ z
  change e (incl.app k a) = u.app m z φ
  have ha : ∃ b : (horn n i).obj k, incl.app k b = incl.app k a := ⟨a,rfl⟩
  have hc : Classical.choose ha = a := Subtype.ext (Classical.choose_spec ha)
  simp only [e, dif_pos ha, hc, a]
  exact congrFun (u.naturality φ z) (SimplexHom.id k)

private theorem mono_of_llp {A B : SSet} {f : SSetHom A B} (hf : LLP IsInnerFibration f) :
    IsMono f := by
  classical
  intro n x y h
  let e (z : A.obj n) : Bool := if z = x then true else false
  let u := probeHom e
  let v : SSetHom B (probe n Unit) := probeHom fun _ => ()
  obtain ⟨l, hl, _⟩ := hf (probeMap n) (probe_inner n) u v
    (hom_ext fun _ _ => funext fun _ => Subsingleton.elim _ _)
  have he (z : A.obj n) : l.app n (f.app n z) (SimplexHom.id n) = e z := by
    have hh := congrFun (at_app hl n z) (SimplexHom.id n)
    exact hh.trans (congrArg e (A.map_id n z))
  have hh : e x = e y := (he x).symm.trans ((congrArg
    (fun z => l.app n z (SimplexHom.id n)) h).trans (he y))
  by_cases hn : x = y
  · exact hn
  · simp [e, Ne.symm hn] at hh

private def pbIso {X S S' T T' : SSet} {p : SSetHom X S} {p' : SSetHom X S'}
    {f : SSetHom T S} {g : SSetHom T' S'} (e : SSetIso T T')
    (h : ∀ n x t, p.app n x = f.app n t ↔ p'.app n x = g.app n (e.toHom.app n t)) :
    SSetIso (sPullback p f) (sPullback p' g) where
  toHom := {
    app n z := pb z.val.1 (e.toHom.app n z.val.2) ((h n _ _).1 z.property)
    naturality φ z := Subtype.ext (Prod.ext rfl (e.toHom.naturality φ z.val.2)) }
  invHom := {
    app n z := pb z.val.1 (e.invHom.app n z.val.2) ((h n _ _).2
      (z.property.trans (congrArg (g.app n) (at_app e.right_inv n z.val.2)).symm))
    naturality φ z := Subtype.ext (Prod.ext rfl (e.invHom.naturality φ z.val.2)) }
  left_inv := hom_ext fun n z => Subtype.ext (Prod.ext rfl (at_app e.left_inv n z.val.2))
  right_inv := hom_ext fun n z => Subtype.ext (Prod.ext rfl (at_app e.right_inv n z.val.2))

private theorem cart_push {W : ∀ {A B : SSet}, SSetHom A B → Prop}
    (hw : IsWeaklySaturated W) {T S T' S' : SSet} {f : SSetHom T S} {g : SSetHom T T'}
    {h : SSetHom S S'} {F : SSetHom T' S'} (hs : IsPushoutSquare f g h F)
    (hf : CartBaseChange W f) : CartBaseChange W F := by
  intro X p hp
  obtain ⟨gX, hX⟩ := universal_push p hs
  exact hw.2.1 hX (hw.1 (pasting p h f) (hf _ (pull_cart p h hp)))

private theorem cart_retract {W : ∀ {A B : SSet}, SSetHom A B → Prop}
    (hw : IsWeaklySaturated W) {T' S' T S : SSet} {F : SSetHom T' S'} {f : SSetHom T S}
    (hs : IsRetract F f) (hf : CartBaseChange W f) : CartBaseChange W F := by
  obtain ⟨it,rt,is,rs,ht,hr,h1,h2⟩ := hs
  intro X p hp
  have hD : sComp (sComp rs f) it = F := by
    rw [assoc, h1, ← assoc, hr, id_left]
  let iD : SSetHom (sPullback p F) (sPullback p (sComp rs f)) := overMap p it hD.symm
  let rD : SSetHom (sPullback p (sComp rs f)) (sPullback p F) := overMap p rt h2.symm
  let iC : SSetHom X (sPullback p rs) := {
    app n x := pb x (is.app n (p.app n x)) (at_app hr n (p.app n x)).symm
    naturality φ x := Subtype.ext (Prod.ext rfl
      ((congrArg (is.app _) (p.naturality φ x)).trans (is.naturality φ _))) }
  refine hw.2.2.2 (f := sPullbackLift p rs f) ?_
    (hw.1 (pasting p rs f) (hf _ (pull_cart p rs hp)))
  refine ⟨iD,rD,iC,sPullbackFst p rs,?_,rfl,?_,rfl⟩
  · exact hom_ext fun n z => Subtype.ext (Prod.ext rfl (at_app ht n z.val.2))
  · exact hom_ext fun n z => Subtype.ext (Prod.ext rfl
      ((at_app h1 n z.val.2).trans (congrArg (is.app n) z.property.symm)))

private def pullTrans {B X : SSet} (D : TransfiniteDiag) (c : Cocone D.toDiag B)
    (p : SSetHom X B) : TransfiniteDiag where
  I := D.I
  le := D.le
  wo := D.wo
  bot := D.bot
  bot_le := D.bot_le
  obj a := sPullback p (c.leg a)
  map h := overMap p (D.map h) (c.comm (PLift.up h)).symm
  map_id a := hom_ext fun n z => Subtype.ext (Prod.ext rfl (at_app (D.map_id a) n z.val.2))
  map_comp h k := hom_ext fun n z => Subtype.ext (Prod.ext rfl (at_app (D.map_comp h k) n z.val.2))
  limit_colim b hb hp := by
    let J := {a : D.I // D.le a b ∧ a ≠ b}
    let E : Diag J := {
      Hom := fun a k => PLift (D.le a.val k.val)
      obj := fun a => D.obj a.val
      map := fun h => D.map h.down }
    let cb : Cocone E (D.obj b) := {
      leg := fun a => D.map a.property.1
      comm := fun h => (D.map_comp h.down _).symm }
    let cb' : Cocone (relDiag E cb (c.leg b) p) (sPullback p (c.leg b)) :=
      relCocone E cb (c.leg b) p
    have hc := relColim E cb (c.leg b) p (D.limit_colim b hb hp)
    have hleg (a : J) : sComp (c.leg b) (cb.leg a) = c.leg a.val :=
      c.comm (PLift.up a.property.1)
    let E' : Diag J := {
      Hom := E.Hom
      obj := fun a => sPullback p (c.leg a.val)
      map := fun h => overMap p (D.map h.down) (c.comm (PLift.up h.down)).symm }
    let d : Cocone E' (sPullback p (c.leg b)) := {
      leg := fun a => overMap p (D.map a.property.1) (hleg a).symm
      comm := fun h => hom_ext fun n z =>
        Subtype.ext (Prod.ext rfl (at_app (D.map_comp h.down _) n z.val.2).symm) }
    change IsColimit E' d
    intro Z dz
    let i (a : J) : SSetHom ((relDiag E cb (c.leg b) p).obj a) (E'.obj a) :=
      overMap p (sId _) (hleg a)
    let j (a : J) : SSetHom (E'.obj a) ((relDiag E cb (c.leg b) p).obj a) :=
      overMap p (sId _) (hleg a).symm
    let dz' : Cocone (relDiag E cb (c.leg b) p) Z := {
      leg := fun a => sComp (dz.leg a) (i a)
      comm := by
        intro a k h
        have eq := congrArg (fun w => sComp w (i a)) (dz.comm h)
        exact eq }
    obtain ⟨⟨w, hw⟩, uniq⟩ := hc Z dz'
    constructor
    · exact ⟨w, fun a => congrArg (fun v => sComp v (j a)) (hw a)⟩
    · intro u v hu hv
      exact uniq u v (fun a => congrArg (fun w => sComp w (i a)) (hu a))
        (fun a => congrArg (fun w => sComp w (i a)) (hv a))

private theorem cart_trans {W : ∀ {A B : SSet}, SSetHom A B → Prop}
    (hw : IsWeaklySaturated W) {A B : SSet} {f : SSetHom A B}
    (hf : IsTransfiniteCompOf (CartBaseChange W) f) : CartBaseChange W f := by
  obtain ⟨D,c,e,hc,he,hs⟩ := hf
  intro X p hp
  let D' := pullTrans D c p
  let c' : Cocone D'.toDiag X := pullbackCocone D.toDiag c p
  let e' : SSetIso (sPullback p f) (D'.obj D'.bot) :=
    pbIso e (by
      intro n x t
      have hh := at_app he n t
      exact ⟨fun h => h.trans hh.symm, fun h => h.trans hh⟩)
  refine hw.2.2.1 ⟨D',c',e',universal_colim D.toDiag c p hc,rfl,?_⟩
  intro a b hab
  let g : SSetHom (D.obj a) (D.obj b) := D.map hab.1.1
  let h : SSetHom (D.obj b) B := c.leg b
  have ha : sComp h g = c.leg a := c.comm (PLift.up hab.1.1)
  let i : SSetIso (sPullback p (sComp h g)) (D'.obj a) :=
    pbIso ⟨sId _,sId _,rfl,rfl⟩ (by
      intro n x t
      exact ⟨fun e => e.trans (at_app ha n t), fun e => e.trans (at_app ha n t).symm⟩)
  have e : ArrowIso (sPullbackLift p h g) (D'.map hab.1.1) :=
    ⟨i, ⟨sId _,sId _,rfl,rfl⟩, rfl⟩
  exact hw.1 e (hw.1 (pasting p h g) (hs a b hab _ (pull_cart p h hp)))

private theorem cart_sat {W : ∀ {A B : SSet}, SSetHom A B → Prop}
    (hw : IsWeaklySaturated W) : IsWeaklySaturated (CartBaseChange W) :=
  ⟨fun e => cart_retract hw (iso_retract e), cart_push hw, cart_trans hw, cart_retract hw⟩

end OMA417403

open OMA417403 in
theorem OMA.solution : type_of% @OMA.S_mo_417403.main := by
  refine ⟨⟨pull_cart, ?_, universal_push, universal_colim⟩,
    ⟨llp_sat, ?_⟩, ?_, ?_⟩
  · intro X S S' T p h f
    exact ⟨pasting p h f⟩
  · intro A B f hf
    exact ⟨inner_llp hf, mono_of_llp (inner_llp hf)⟩
  · intro W hw
    exact ⟨cart_trans hw, cart_push hw, cart_retract hw⟩
  · intro W hw hh T S f hf
    exact inner_mem (cart_sat hw) hh hf
