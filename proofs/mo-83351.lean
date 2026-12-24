import OMAStatements.S_mo_83351
import Mathlib.Logic.Equiv.Defs

namespace OMA.MO83351Helper
open OMA.S_mo_83351

theorem zero {q : Nat} (σ : SimplexMap q 0) : σ = toZeroMap q := by
  cases σ with
  | mk f h =>
    unfold toZeroMap
    congr
    funext i
    exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (f i).isLt))

universe u
section
variable {C : SimpCat.{u}} {U V W T : C.Obj} {F : SimpPSh C}
  {S R : Sieve C U} {q : Nat}

theorem left (f : (C.Hom V U).obj 0) : C.comp0 (C.id U) f = f := by
  have h := C.id_comp 0 f
  rw [← zero (SimplexMap.id 0), SSet.map_id] at h
  exact h

theorem right (f : (C.Hom V U).obj 0) : C.comp0 f (C.id V) = f := by
  have h := C.comp_id 0 f
  rw [← zero (SimplexMap.id 0), SSet.map_id] at h
  exact h

theorem assoc (f : (C.Hom V U).obj 0) (g : (C.Hom W V).obj 0)
    (k : (C.Hom T W).obj 0) :
    C.comp0 (C.comp0 f g) k = C.comp0 f (C.comp0 g k) :=
  C.comp_assoc 0 f g k

theorem se (h : ∀ {V} (f : (C.Hom V U).obj 0), S.mem f ↔ R.mem f) : S = R := by
  cases S; cases R
  congr
  funext V f
  exact propext (h f)

theorem pb (S : Sieve C U) (f : (C.Hom V U).obj 0) (g : (C.Hom W V).obj 0) :
    pullbackSieve (pullbackSieve S f) g = pullbackSieve S (C.comp0 f g) := by
  apply se
  intro T k
  dsimp only [pullbackSieve]
  rw [assoc]

theorem me {a b : MatchFam F S q}
    (h : ∀ {V} (f : (C.Hom V U).obj 0) (hf : S.mem f), a.val f hf = b.val f hf) :
    a = b := by
  cases a; cases b
  congr
  funext V f hf
  exact h f hf

def rest (F : SimpPSh C) (f : (C.Hom V U).obj 0) (x : (F.obj U).obj q) :=
  F.act q ((C.Hom V U).map (toZeroMap q) f) x

theorem rc (f : (C.Hom V U).obj 0) (g : (C.Hom W V).obj 0) (x : (F.obj U).obj q) :
    rest F g (rest F f x) = rest F (C.comp0 f g) x :=
  (resToMatch F (maxSieve C U) q x).compat f trivial g

theorem sep (d : IsSieveDescent F S) {x y : (F.obj U).obj q}
    (h : ∀ {V} (f : (C.Hom V U).obj 0), S.mem f → rest F f x = rest F f y) :
    x = y := by
  obtain ⟨z, _, hz⟩ := d q (resToMatch F S q y)
  exact (hz x (me h)).trans (hz y rfl).symm

theorem valEq {x : (F.obj U).obj q} {m : MatchFam F S q}
    (h : resToMatch F S q x = m) (f : (C.Hom V U).obj 0) (hf : S.mem f) :
    rest F f x = m.val f hf :=
  congrArg (fun a : MatchFam F S q => a.val f hf) h

theorem mv (m : MatchFam F S q) {f g : (C.Hom V U).obj 0}
    {hf : S.mem f} {hg : S.mem g} (e : f = g) : m.val f hf = m.val g hg := by
  cases e
  rfl

theorem full (F : SimpPSh C) (all : ∀ {V} (f : (C.Hom V U).obj 0), S.mem f) :
    IsSieveDescent F S := by
  intro q m
  refine ⟨m.val (C.id U) (all _), me ?_, ?_⟩
  · intro V f hf
    have e := m.compat (C.id U) (all _) f
    exact e.trans (mv m (left f))
  · intro x hx
    exact (F.act_id U q x).symm.trans (valEq hx (C.id U) (all _))

def localFam (m : MatchFam F R q) (f : (C.Hom V U).obj 0) :
    MatchFam F (pullbackSieve R f) q where
  val := fun g hg => m.val (C.comp0 f g) hg
  compat := by
    intro T W g hg k
    have e := m.compat (C.comp0 f g) hg k
    exact e.trans (mv m (assoc f g k))

theorem glue (d : IsSieveDescent F S)
    (e : ∀ {V} (f : (C.Hom V U).obj 0), S.mem f → IsSieveDescent F (pullbackSieve R f))
    (ds : ∀ {V} (f : (C.Hom V U).obj 0), IsSieveDescent F (pullbackSieve S f)) :
    IsSieveDescent F R := by
  intro q m
  have ex := fun {V} (f : (C.Hom V U).obj 0) (hf : S.mem f) =>
    e f hf q (localFam m f)
  let a := fun {V} (f : (C.Hom V U).obj 0) (hf : S.mem f) => (ex f hf).choose
  have ha {V} (f : (C.Hom V U).obj 0) (hf : S.mem f) {W} (g : (C.Hom W V).obj 0)
      (hg : R.mem (C.comp0 f g)) : rest F g (a f hf) = m.val (C.comp0 f g) hg :=
    valEq (ex f hf).choose_spec.1 g hg
  let b : MatchFam F S q :=
    { val := fun f hf => a f hf
      compat := by
        intro W V f hf g
        apply (ex (C.comp0 f g) (S.closed f g hf)).choose_spec.2
        apply me
        intro T k hk
        change rest F k (rest F g (a f hf)) = m.val (C.comp0 (C.comp0 f g) k) hk
        change R.mem (C.comp0 (C.comp0 f g) k) at hk
        rw [rc]
        exact (ha f hf _ (by rw [← assoc]; exact hk)).trans (mv m (assoc f g k).symm) }
  obtain ⟨x, hx, ux⟩ := d q b
  refine ⟨x, me ?_, ?_⟩
  · intro V f hf
    change rest F f x = m.val f hf
    apply sep (ds f)
    intro W g hg
    rw [rc]
    have h := valEq hx (C.comp0 f g) hg
    have k := ha (C.comp0 f g) hg (C.id W) (by rw [right]; exact R.closed f g hf)
    exact h.trans ((F.act_id W q _).symm.trans
      (k.trans ((mv m (right _)).trans (m.compat f hf g).symm)))
  · intro y hy
    apply ux
    apply me
    intro V f hf
    apply (ex f hf).choose_spec.2
    apply me
    intro W g hg
    exact (rc f g y).trans (valEq hy _ hg)

def can (C : SimpCat.{u}) : GrothendieckTopology C where
  cov := CanCov C
  max_mem := fun _ _ _ _ => full _ (fun _ => trivial)
  stable := by
    intro U V S f h W g T
    rw [pb]
    exact h _ _
  trans := by
    intro U S R h e V f T
    apply glue (h f T)
    · intro W g hg
      rw [pb]
      have k := e (C.comp0 f g) hg (C.id W) T
      rw [pb, right] at k
      exact k
    · intro W g
      rw [pb]
      exact h _ _

theorem sub (W : C.Obj) : IsSimpSheaf (can C) (simpYoneda C W) := by
  intro U S h
  have e : pullbackSieve S (C.id U) = S := by
    apply se
    intro V f
    dsimp only [pullbackSieve]
    rw [left]
  exact e ▸ h (C.id U) W

theorem partOne (C : SimpCat.{u}) :
    ∃ J : GrothendieckTopology C,
      (∀ U S, J.cov U S ↔ CanCov C U S) ∧
      (∀ W, IsSimpSheaf J (simpYoneda C W)) ∧
      (∀ K : GrothendieckTopology C, (∀ W, IsSimpSheaf K (simpYoneda C W)) ↔
        (∀ U S, K.cov U S → J.cov U S)) :=
  ⟨can C, fun _ _ => Iff.rfl, sub, fun K =>
    ⟨fun h _ S hs _ f W => h W _ _ (K.stable S f hs),
     fun h W U S hs => sub W U S (h U S hs)⟩⟩
end

theorem pe {C : SimpCat.{u}} {F H : SimpPSh C} {a b : SimpPShHom F H}
    (h : ∀ X q x, a.toFun X q x = b.toFun X q x) : a = b := by
  cases a; cases b
  congr
  funext X q x
  exact h X q x

theorem he {A B : SSet} {a b : SSetHom A B}
    (h : ∀ q x, a.toFun q x = b.toFun q x) : a = b := by
  cases a; cases b
  congr
  funext q x
  exact h q x

section
variable {C : SimpCat.{0}} {X Y W : C.Obj} {F H : SimpPSh C} {q r : Nat}

theorem point {a b : PShMapSimplex F H q}
    (h : ∀ X r x σ, a.toFun X r x σ = b.toFun X r x σ) : a = b := by
  cases a; cases b
  congr
  funext X r x σ
  exact h X r x σ

def unitAt (C : SimpCat.{0}) (W : C.Obj) (q : Nat) :=
  (C.Hom W W).map (toZeroMap q) (C.id W)

def name (F : SimpPSh C) (W : C.Obj) {q : Nat} (x : (F.obj W).obj q) :
    PShMapSimplex (simpYoneda C W) F q where
  toFun := fun _ _ f σ => F.act _ f ((F.obj W).map σ x)
  nat_simp := by
    intro m n X τ f σ
    rw [SSet.map_comp]
    exact F.act_nat τ f _
  nat_act := fun r f y σ => F.act_comp r y f _

def ev (F : SimpPSh C) (W : C.Obj) :
    SSetHom (pshMapSSet (simpYoneda C W) F) (F.obj W) where
  toFun := fun q a => a.toFun W q (unitAt C W q) (SimplexMap.id q)
  nat := by
    intro m n σ a
    have e : (C.Hom W W).map σ (unitAt C W n) = unitAt C W m :=
      ((C.Hom W W).map_comp (toZeroMap n) σ _).symm
    have h := a.nat_simp W σ (unitAt C W n) (SimplexMap.id n)
    change a.toFun W m ((C.Hom W W).map σ _) _ = _ at h
    rw [e] at h
    exact h

theorem evalName (x : (F.obj W).obj q) : (ev F W).toFun q (name F W x) = x := by
  change F.act q (unitAt C W q) ((F.obj W).map (SimplexMap.id q) x) = x
  rw [SSet.map_id]
  exact F.act_id _ _ _

theorem nameEval (a : PShMapSimplex (simpYoneda C W) F q) :
    name F W ((ev F W).toFun q a) = a := by
  apply point
  intro X r f σ
  change F.act r f ((F.obj W).map σ (a.toFun W q (unitAt C W q) (SimplexMap.id q))) = _
  refine (congrArg (F.act r f) (a.nat_simp W σ (unitAt C W q) (SimplexMap.id q)).symm).trans ?_
  refine (a.nat_act r f _ _).symm.trans ?_
  change a.toFun X r (C.comp.toFun r ((C.Hom W W).map σ (unitAt C W q), f)) σ = _
  unfold unitAt
  rw [← SSet.map_comp]
  exact congrArg (fun z => a.toFun X r z σ) (C.id_comp r f)

theorem yon (C : SimpCat.{0}) (W : C.Obj) (F : SimpPSh C) :
    SSetIso (pshMapSSet (simpYoneda C W) F) (F.obj W) := by
  let i : SSetHom (F.obj W) (pshMapSSet (simpYoneda C W) F) :=
    { toFun := fun _ x => name F W x
      nat := by
        intro m n σ x
        apply point
        intro X r f τ
        exact congrArg (F.act r f) ((F.obj W).map_comp σ τ x).symm }
  exact ⟨ev F W, i, he (fun _ a => nameEval a), he (fun _ x => evalName x)⟩
end

section
variable {G : SmallCat} {X Y Z : SimpPSh (smallCatToSimp G)}
  {g h : G.Obj} {q r : Nat}

def cell (X : SimpPSh (smallCatToSimp G)) (g : G.Obj) {r : Nat} (x : (X.obj g).obj r) :
    PShMapSimplex (genRep G g r) X 0 where
  toFun := fun h k p _ => (name X g x).toFun h k p.1 p.2
  nat_simp := fun h τ p _ => (name X g x).nat_simp h τ p.1 p.2
  nat_act := fun k f p _ => (name X g x).nat_act k f p.1 p.2

def base (G : SmallCat) (g : G.Obj) (r : Nat) :
    ((genRep G g r).obj g).obj r := (G.id g, SimplexMap.id r)

theorem atBase (x : (X.obj g).obj r) :
    (cell X g x).toFun g r (base G g r) (toZeroMap r) = x :=
by
  change X.act r (G.id g) ((X.obj g).map (SimplexMap.id r) x) = x
  rw [SSet.map_id]
  exact X.act_id g r x

theorem cellComp (f : PShMapSimplex X Y 0) (x : (X.obj g).obj r) :
    cell Y g (f.toFun g r x (toZeroMap r)) =
      (simpPShCat G).comp0 f (cell X g x) := by
  apply point
  intro h k p σ
  rw [zero σ]
  change Y.act k p.1 ((Y.obj g).map p.2 (f.toFun g r x (toZeroMap r))) =
    f.toFun h k (X.act k p.1 ((X.obj g).map p.2 x)) (toZeroMap k)
  exact (congrArg (Y.act k p.1) (f.nat_simp g p.2 x (toZeroMap r)).symm).trans
    (f.nat_act k p.1 _ (toZeroMap k)).symm

def Dense {G : SmallCat} {X : (simpPShCat G).Obj} (S : Sieve (simpPShCat G) X) :=
  ∀ (g : G.Obj) (r : Nat) (x : (X.obj g).obj r), S.mem (cell X g x)

theorem denseDescent (S : Sieve (simpPShCat G) X) (d : Dense S)
    (Y : (simpPShCat G).Obj) : IsSieveDescent (simpYoneda (simpPShCat G) Y) S := by
  intro q m
  let v := fun {T : (simpPShCat G).Obj} (f : PShMapSimplex T X 0) (hf : S.mem f) =>
    (show PShMapSimplex T Y q from m.val f hf)
  let a := fun (g : G.Obj) (r : Nat) (x : (X.obj g).obj r) (σ : SimplexMap r q) =>
    (v (cell X g x) (d g r x)).toFun g r (base G g r) σ
  have law (T : (simpPShCat G).Obj) (f : PShMapSimplex T X 0) (hf : S.mem f)
      (g : G.Obj) (r : Nat) (x : (T.obj g).obj r) (σ : SimplexMap r q) :
      a g r (f.toFun g r x (toZeroMap r)) σ = (v f hf).toFun g r x σ := by
    have e : v (cell X g (f.toFun g r x (toZeroMap r))) (d _ _ _) =
        (simpPShCat G).comp.toFun q (v f hf,
          ((simpPShCat G).Hom _ _).map (toZeroMap q) (cell T g x)) :=
      (mv m (cellComp f x)).trans (m.compat f hf (cell T g x)).symm
    have l := congrArg (fun b : PShMapSimplex (genRep G g r) Y q =>
      b.toFun g r (base G g r) σ) e
    exact l.trans (congrArg (fun z => (v f hf).toFun g r z σ) (atBase (X := T) (g := g) x))
  let b : PShMapSimplex X Y q :=
    { toFun := a
      nat_simp := by
        intro k r g τ x σ
        let f := cell X g x
        let z := base G g r
        have l := law _ f (d _ _ _) g k (((genRep G g r).obj g).map τ z) (SimplexMap.comp σ τ)
        have e : f.toFun g k (((genRep G g r).obj g).map τ z) (toZeroMap k) =
            (X.obj g).map τ x :=
          (f.nat_simp g τ z (toZeroMap r)).trans (congrArg _ (atBase (X := X) (g := g) x))
        rw [e] at l
        exact l.trans ((v f (d _ _ _)).nat_simp g τ z σ)
      nat_act := by
        intro h g r u x σ
        let f := cell X g x
        let z := base G g r
        have l := law _ f (d _ _ _) h r ((genRep G g r).act r u z) σ
        have e : f.toFun h r ((genRep G g r).act r u z) (toZeroMap r) = X.act r u x :=
          (f.nat_act r u z (toZeroMap r)).trans (congrArg _ (atBase (X := X) (g := g) x))
        rw [e] at l
        exact l.trans ((v f (d _ _ _)).nat_act r u z σ) }
  refine ⟨b, me ?_, ?_⟩
  · intro T f hf
    apply point
    exact law T f hf
  · intro c hc
    apply point
    intro g r x σ
    have l := congrArg (fun b : PShMapSimplex (genRep G g r) Y q =>
      b.toFun g r (base G g r) σ) (valEq hc (cell X g x) (d _ _ _))
    exact (congrArg (fun z => c.toFun g r z σ) (atBase (X := X) (g := g) x)).symm.trans l

theorem denseCover (S : Sieve (simpPShCat G) X) (d : Dense S) :
    CanCov (simpPShCat G) X S := by
  intro T f Y
  apply denseDescent
  intro g r x
  change S.mem ((simpPShCat G).comp0 f (cell T g x))
  exact (cellComp (G := G) (X := T) (Y := X) (g := g) f x) ▸
    (d g r (f.toFun g r x (toZeroMap r)))

theorem reps (X : (simpPShCat G).Obj) : (can (simpPShCat G)).cov X (repSieve G X) := by
  apply denseCover
  intro g r x
  exact ⟨g, r, cell X g x, (simpPShCat G).id _, rfl⟩

def uncurryMap (X Y : SimpPSh (smallCatToSimp G)) (r : Nat) :
    SSetHom (cotensorSSet r (pshMapSSet X Y)) (pshMapSSet (tensorSimplex G X r) Y) where
  toFun := fun q b =>
    { toFun := fun g k p σ => (b.toFun k (p.2, σ)).toFun g k p.1 (SimplexMap.id k)
      nat_simp := by
        intro m n g τ p σ
        have l := congrArg (fun c : PShMapSimplex X Y m =>
          c.toFun g m ((X.obj g).map τ p.1) (SimplexMap.id m)) (b.nat τ (p.2, σ))
        exact l.trans ((b.toFun n (p.2, σ)).nat_simp g τ p.1 (SimplexMap.id n))
      nat_act := fun k f p σ => (b.toFun k (p.2, σ)).nat_act k f p.1 (SimplexMap.id k) }
  nat := fun _ _ => rfl

theorem cot (Y : (simpPShCat G).Obj) :
    IsCotensorPreserving G (simpYoneda (simpPShCat G) Y) := by
  intro X r
  refine ⟨uncurryMap X Y r, rfl, he ?_⟩
  intro q b
  apply he
  intro k p
  apply point
  intro g n x σ
  exact congrArg (fun c : PShMapSimplex X Y n =>
    c.toFun g n x (SimplexMap.id n)) (b.nat σ p)

theorem nameAct (X : SimpPSh (smallCatToSimp G)) (f : G.Hom h g) (x : (X.obj g).obj q) :
    name X h (X.act q f x) = (simpPShCat G).comp.toFun q (name X g x, repHom G q f) := by
  apply point
  intro k r y σ
  exact (congrArg (X.act r y) (X.act_nat σ f x).symm).trans
    (X.act_comp r f y _).symm

def smallName (X : (simpPShCat G).Obj) :
    SimpPShHom X (resBigPSh G (simpYoneda (simpPShCat G) X)) where
  toFun := fun g _ x => name X g x
  nat_simp := by
    intro m n g τ x
    apply point
    intro h k f σ
    exact congrArg (X.act k f) ((X.obj g).map_comp τ σ x).symm
  nat_act := fun _ f x => nameAct X f x

end

theorem invert {C : SimpCat.{u}} {F H : SimpPSh C} (a : SimpPShHom F H)
    (bij : ∀ X q, Function.Bijective (a.toFun X q)) : SimpPShIso H F := by
  let e := fun X q => Equiv.ofBijective (a.toFun X q) (bij X q)
  have l (X : C.Obj) (q : Nat) (x : (H.obj X).obj q) :
      a.toFun X q ((e X q).symm x) = x := (e X q).apply_symm_apply x
  let b : SimpPShHom H F :=
    { toFun := fun X q => (e X q).symm
      nat_simp := by
        intro m n X σ x
        apply (bij X m).1
        rw [l, a.nat_simp, l]
      nat_act := by
        intro X Y q f y
        apply (bij X q).1
        rw [l, a.nat_act, l] }
  exact ⟨b, a, pe l, pe (fun X q x => (e X q).symm_apply_apply x)⟩

section
variable {G : SmallCat}

theorem restrictIso (X : (simpPShCat G).Obj) :
    SimpPShIso (resBigPSh G (simpYoneda (simpPShCat G) X)) X := by
  apply invert (smallName X)
  intro g q
  exact ⟨fun x y h => (evalName (F := X) (W := g) x).symm.trans
      ((congrArg ((ev X g).toFun q) h).trans (evalName y)),
    fun a => ⟨(ev X g).toFun q a, nameEval a⟩⟩

theorem nameNat {X Y : (simpPShCat G).Obj} {q r : Nat} (f : PShMapSimplex X Y q)
    (g : G.Obj) (x : (X.obj g).obj r) (σ : SimplexMap r q) :
    name Y g (f.toFun g r x σ) = (simpPShCat G).comp.toFun r
      ((pshMapSSet X Y).map σ f, name X g x) := by
  apply point
  intro h k y τ
  exact (congrArg (Y.act k y) (f.nat_simp g τ x σ).symm).trans
    (f.nat_act k y _ (SimplexMap.comp σ τ)).symm

def compareMap (F : SimpPSh (simpPShCat G)) :
    SimpPShHom F (simpYoneda (simpPShCat G) (resBigPSh G F)) where
  toFun := fun X q x =>
    PShMapSimplex.mk
      (fun g r y σ => F.act r (name X g y) ((F.obj X).map σ x))
      (by
        intro m n g τ y σ
        have h := (smallName X).nat_simp g τ y
        exact (congrArg₂ (F.act m) h ((F.obj X).map_comp σ τ x)).trans
          (F.act_nat τ (name X g y) _))
      (by
        intro h g k f y σ
        exact (congrArg (fun z => F.act k z ((F.obj X).map σ x)) (nameAct X f y)).trans
          (F.act_comp k _ _ _))
  nat_simp := by
    intro m n X τ x
    apply point
    intro g r y σ
    exact congrArg (F.act r (name X g y)) ((F.obj X).map_comp τ σ x).symm
  nat_act := by
    intro X Y q f y
    apply point
    intro g r x σ
    exact (congrArg (F.act r (name X g x)) (F.act_nat σ f y).symm).trans
      ((F.act_comp r _ _ _).symm.trans
        (congrArg (fun z => F.act r z ((F.obj Y).map σ y)) (nameNat f g x σ).symm))

def probe {Z : (simpPShCat G).Obj} {g : G.Obj} {r q : Nat}
    (a : PShMapSimplex (genRep G g r) Z q) :
    SSetHom (prodSSet (stdSimplex r) (stdSimplex q)) (Z.obj g) where
  toFun := fun k p => a.toFun g k (G.id g, p.1) p.2
  nat := fun τ p => a.nat_simp g τ (G.id g, p.1) p.2

theorem probeInj {Z : (simpPShCat G).Obj} {g : G.Obj} {r q : Nat}
    {a b : PShMapSimplex (genRep G g r) Z q} (e : probe a = probe b) : a = b := by
  apply point
  intro h k p σ
  have t : (genRep G g r).act k p.1 (G.id g, p.2) = p := Prod.ext (G.id_comp p.1) rfl
  have l := congrArg (fun c : SSetHom (prodSSet (stdSimplex r) (stdSimplex q)) (Z.obj g) =>
    c.toFun k (p.2, σ)) e
  exact (congrArg (fun z => a.toFun h k z σ) t.symm).trans
    ((a.nat_act k p.1 (G.id g, p.2) σ).trans ((congrArg (Z.act k p.1) l).trans
      (((b.nat_act k p.1 (G.id g, p.2) σ).symm).trans
        (congrArg (fun z => b.toFun h k z σ) t))))

theorem probeCmp (F : SimpPSh (simpPShCat G)) (g : G.Obj) (r q : Nat)
    (x : (F.obj (genRep G g r)).obj q) :
    probe (G := G) (Z := resBigPSh G F) (g := g) (r := r) (q := q)
      ((compareMap F).toFun (genRep G g r) q x) =
    (cotensorComparison G F (simpYoneda (smallCatToSimp G) g) r).toFun q x := by
  apply he
  intro k p
  apply congrArg (fun z => F.act k z ((F.obj (genRep G g r)).map p.2 x))
  apply point
  intro h n y σ
  exact Prod.ext (G.id_comp y) rfl

theorem genBij (F : SimpPSh (simpPShCat G)) (c : IsCotensorPreserving G F)
    (g : G.Obj) (r q : Nat) :
    Function.Bijective ((compareMap F).toFun (genRep G g r) q) := by
  obtain ⟨i, li, ri⟩ := c (simpYoneda (smallCatToSimp G) g) r
  let P := @probe G (resBigPSh G F) g r q
  have l (x : (F.obj (genRep G g r)).obj q) :
      i.toFun q (P ((compareMap F).toFun (genRep G g r) q x)) = x :=
    (congrArg (i.toFun q) (probeCmp F g r q x)).trans
      (congrArg (fun a => SSetHom.toFun a q x) li)
  constructor
  · intro x y e
    exact (l x).symm.trans ((congrArg (fun z => i.toFun q (P z)) e).trans (l y))
  · intro a
    refine ⟨i.toFun q (P a), ?_⟩
    apply probeInj (G := G) (g := g) (Z := resBigPSh G F) (r := r) (q := q)
    let B := cotensorSSet r (F.obj (simpYoneda (smallCatToSimp G) g))
    exact (probeCmp F g r q _).trans
      (congrArg (fun b : SSetHom B B => b.toFun q (P a)) ri)

theorem extendIso {F H : SimpPSh (simpPShCat G)} (a : SimpPShHom F H)
    (sf : IsSimpSheaf (can (simpPShCat G)) F)
    (sh : IsSimpSheaf (can (simpPShCat G)) H)
    (bij : ∀ g r q, Function.Bijective (a.toFun (genRep G g r) q)) :
    SimpPShIso H F := by
  apply invert a
  intro X q
  have nat {U V : (simpPShCat G).Obj} (f : ((simpPShCat G).Hom V U).obj 0)
      (x : (F.obj U).obj q) :
      a.toFun V q (rest F f x) = rest H f (a.toFun U q x) := a.nat_act q _ _
  have inj (U : (simpPShCat G).Obj) : Function.Injective (a.toFun U q) := by
    intro x y e
    apply sep (sf U _ (reps U))
    intro V f hf
    obtain ⟨g, r, α, β, rfl⟩ := hf
    rw [← rc, ← rc]
    apply congrArg (rest F β)
    apply (bij g r q).1
    rw [nat, nat, e]
  refine ⟨inj X, ?_⟩
  intro y
  have liftAt {V : (simpPShCat G).Obj} (f : ((simpPShCat G).Hom V X).obj 0)
      (hf : (repSieve G X).mem f) : ∃ x, a.toFun V q x = rest H f y := by
    obtain ⟨g, r, α, β, rfl⟩ := hf
    obtain ⟨z, hz⟩ := (bij g r q).2 (rest H α y)
    exact ⟨rest F β z, (nat β z).trans ((congrArg (rest H β) hz).trans (rc α β y))⟩
  let m : MatchFam F (repSieve G X) q :=
    { val := fun f hf => (liftAt f hf).choose
      compat := by
        intro W V f hf k
        apply inj W
        exact (nat k _).trans ((congrArg (rest H k) (liftAt f hf).choose_spec).trans
          ((rc f k y).trans (liftAt _ ((repSieve G X).closed f k hf)).choose_spec.symm)) }
  obtain ⟨x, hx, _⟩ := sf X _ (reps X) q m
  refine ⟨x, sep (sh X _ (reps X)) ?_⟩
  intro V f hf
  exact (nat f x).symm.trans ((congrArg (a.toFun V q) (valEq hx f hf)).trans
    (liftAt f hf).choose_spec)

theorem bigIso (F : SimpPSh (simpPShCat G)) (c : IsCotensorPreserving G F)
    (s : IsSimpSheaf (can (simpPShCat G)) F) :
    SimpPShIso (simpYoneda (simpPShCat G) (resBigPSh G F)) F :=
  extendIso (compareMap F) s (sub _) (genBij F c)
end

theorem nilCover : CanCov (simpPShCat UnitCat) (ssetObj emptySSet)
    (emptySieve _ _) := by
  apply denseCover
  intro g r x
  exact Empty.elim x

theorem twoCover : CanCov (simpPShCat UnitCat)
    (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0))) binaryCoprodSieve := by
  apply denseCover
  intro g r x
  change Sum (SimplexMap r 0) (SimplexMap r 0) at x
  cases x with
  | inl a => exact Or.inl (fun k p _ => ⟨SimplexMap.comp a p.2, rfl⟩)
  | inr b => exact Or.inr (fun k p _ => ⟨SimplexMap.comp b p.2, rfl⟩)

theorem twoProper : ¬ (trivTopology (simpPShCat UnitCat)).cov
    (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0))) binaryCoprodSieve := by
  intro h
  rcases h ((simpPShCat UnitCat).id _) with l | r
  · obtain ⟨a, e⟩ := l 0 (Sum.inr (SimplexMap.id 0)) (SimplexMap.id 0)
    cases e
  · obtain ⟨a, e⟩ := r 0 (Sum.inl (SimplexMap.id 0)) (SimplexMap.id 0)
    cases e

def vacant : SimpPSh (simpPShCat UnitCat) where
  obj := fun _ => emptySSet
  act := fun _ _ x => x
  act_nat := fun _ _ _ => rfl
  act_id := fun _ _ _ => rfl
  act_comp := fun _ _ _ _ => rfl

theorem failure : ¬ (∀ U S, CanCov (simpPShCat UnitCat) U S → IsSieveDescent vacant S) := by
  intro h
  let m : MatchFam vacant (emptySieve _ (ssetObj emptySSet)) 0 :=
    { val := fun _ hf => False.elim hf
      compat := fun _ hf _ => False.elim hf }
  obtain ⟨x, _⟩ := h _ _ nilCover 0 m
  exact Empty.elim x

end OMA.MO83351Helper

open OMA.MO83351Helper OMA.S_mo_83351

theorem OMA.solution : type_of% @OMA.S_mo_83351.main := by
  refine ⟨⟨partOne, partOne⟩, yon, ?_, nilCover, ?_, twoCover, twoProper,
    vacant, ?_, failure⟩
  · intro G
    exact ⟨can _, fun _ _ => Iff.rfl, reps, fun X => ⟨cot X, sub X⟩, restrictIso, bigIso⟩
  · exact fun h => h ((simpPShCat UnitCat).id _)
  · intro U S h
    exact full vacant h
