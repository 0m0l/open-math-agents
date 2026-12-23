import OMAStatements.S_mo_270440
import Mathlib

-- Problem: mo-270440
-- Upstream: https://mathoverflow.net/questions/270440
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_270440
namespace OMA.Aux_mo_270440
variable {m n k r : ℕ} {X Y : SimpSet}

lemma maps {f g : SimpSetMap X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  cases f
  cases g
  congr
  exact funext fun i => funext (h i)

lemma sm {f g : SimplexMap m n} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f
  cases g
  congr
  exact funext h

lemma act (D : CosimpSimpSet) (g : SimplexMap m n) (f : SimplexMap r m)
    (x : (D.obj r).level k) :
    (D.map (g.comp f)).app k x = (D.map g).app k ((D.map f).app k x) := by
  rw [D.map_comp]
  rfl

abbrev Face (m n : ℕ) := {i : SimplexMap m n // m < n ∧ i.IsStrictMono}
abbrev Bd (m n : ℕ) := {f : SimplexMap m n // ¬ Function.Surjective f.toFun}

def bd (i : Face m n) : Bd m n := ⟨i.val, by
  intro h
  have := Fintype.card_le_of_surjective _ h
  simp only [Fintype.card_fin] at this
  have := i.property.1
  omega⟩

structure Image (f : Bd m n) where
  dim : ℕ
  inc : Face dim n
  proj : SimplexMap m dim
  sur : Function.Surjective proj.toFun
  fac : inc.val.comp proj = f.val

noncomputable def factor (f : Bd m n) : Image f := by
  classical
  let S := Set.range f.val.toFun
  letI : Nonempty S := ⟨⟨_, 0, rfl⟩⟩
  have hp : 0 < Fintype.card S := Fintype.card_pos
  have hl := Fintype.card_lt_of_injective_not_surjective (Subtype.val : S → Fin (n+1))
    Subtype.val_injective (by
      intro h
      apply f.property
      intro y
      obtain ⟨x, rfl⟩ := h y
      exact x.property)
  rw [Fintype.card_fin] at hl
  change Fintype.card S < n + 1 at hl
  let e := Fintype.orderIsoFinOfCardEq S (k := Fintype.card S - 1 + 1) (by omega)
  let p : SimplexMap m (Fintype.card S - 1) :=
    ⟨fun i => e.symm ⟨_, i, rfl⟩, fun i j h => e.symm.monotone (show
      (⟨_, i, rfl⟩ : S) ≤ (⟨_, j, rfl⟩ : S) from f.val.mono i j h)⟩
  refine ⟨_, ⟨⟨fun i => (e i).val, fun i j h => e.monotone (show i ≤ j from h)⟩,
    ?_, fun i j h => e.strictMono (show i < j from h)⟩, p, ?_, ?_⟩
  · omega
  · intro j
    obtain ⟨i, hi⟩ := (e j).property
    exact ⟨i, e.symm_apply_eq.mpr (Subtype.ext hi)⟩
  · apply sm
    intro i
    exact congrArg Subtype.val (e.apply_symm_apply (⟨_, i, rfl⟩ : S))

lemma compareFace (f : Bd m n) (i : Face r n) (a : SimplexMap m r)
    (h : i.val.comp a = f.val) :
    ∃ b : SimplexMap (factor f).dim r, b.IsStrictMono ∧
      i.val.comp b = (factor f).inc.val ∧ b.comp (factor f).proj = a := by
  let t := factor f
  choose s hs using t.sur
  have eq (j) : i.val.toFun (a.toFun (s j)) = t.inc.val.toFun j := by
    have H := congrArg (fun z : SimplexMap m n => z.toFun (s j)) (h.trans t.fac.symm)
    change _ = t.inc.val.toFun (t.proj.toFun (s j)) at H
    rwa [hs] at H
  have hi : StrictMono i.val.toFun := fun x y => i.property.2 x y
  have hb : StrictMono (fun j => a.toFun (s j)) := by
    intro x y hxy
    apply hi.lt_iff_lt.mp
    change i.val.toFun (a.toFun (s x)) < i.val.toFun (a.toFun (s y))
    rw [eq, eq]
    exact t.inc.property.2 x y hxy
  refine ⟨⟨_, fun x y hxy => hb.monotone (show x ≤ y from hxy)⟩,
    fun x y hxy => hb (show x < y from hxy), sm eq, sm ?_⟩
  intro x
  apply hi.injective
  exact (eq (t.proj.toFun x)).trans
    (congrArg (fun z : SimplexMap m n => z.toFun x) (t.fac.trans h.symm))

def lat (D : CosimpSimpSet) (i : Face m n) (u : (D.obj m).level k) :=
  Quot.mk (LatchingRel n D k) ⟨m, i, u⟩

noncomputable def liftB (D : CosimpSimpSet) (f : Bd m n) (u : (D.obj m).level k) :=
  lat D (factor f).inc ((D.map (factor f).proj).app k u)

lemma via (D : CosimpSimpSet) (f : Bd m n) (u : (D.obj m).level k)
    (i : Face r n) (a : SimplexMap m r) (h : i.val.comp a = f.val) :
    liftB D f u = lat D i ((D.map a).app k u) := by
  obtain ⟨b, hb, he, rfl⟩ := compareFace f i a h
  rw [act]
  exact Quot.sound (LatchingRel.step _ _ b hb he _)

def gen (X : SimpSet) (D : CosimpSimpSet) (x : X.level m) (u : (D.obj m).level k) :=
  Quot.mk (RealizeRel X D k) ⟨m, x, u⟩

noncomputable def boundaryIso (D : CosimpSimpSet) (n : ℕ) :
    SimpSetIso (Realize (boundarySimplex n) D) (LatchingObj n D) where
  toFun := {
    app := fun k => Quot.lift (fun g : RealizeGen (boundarySimplex n) D k =>
      liftB D g.2.1 g.2.2) (by
        intro _ _ h
        cases h with
        | step a f u =>
          change liftB D ((boundarySimplex n).reindex a f) u = liftB D f _
          rw [via D ((boundarySimplex n).reindex a f) u (factor f).inc ((factor f).proj.comp a)
            (congrArg (fun z => SimplexMap.comp z a) (factor f).fac), act]
          rfl)
    nat := by
      intro j k a q
      induction q using Quot.ind with
      | _ g => exact congrArg (lat D (factor g.2.1).inc) ((D.map (factor g.2.1).proj).nat a g.2.2) }
  invFun := {
    app := fun k => Quot.lift (fun g : LatchingGen n D k =>
      gen (boundarySimplex n) D (bd g.2.1) g.2.2) (by
        intro _ _ h
        cases h with
        | step i j a _ he u =>
          have e : bd i = (boundarySimplex n).reindex a (bd j) := Subtype.ext he.symm
          change gen (boundarySimplex n) D (bd i) u = _
          rw [e]
          exact Quot.sound (RealizeRel.step (X := boundarySimplex n) a (bd j) u))
    nat := by
      intro j k a q
      induction q using Quot.ind
      rfl }
  left_inv := by
    apply maps
    intro k q
    induction q using Quot.ind with
    | _ g =>
      let f : Bd g.1 n := g.2.1
      let t := factor f
      have e : (boundarySimplex n).reindex t.proj (bd t.inc) = f := Subtype.ext t.fac
      change gen (boundarySimplex n) D (bd t.inc) ((D.map t.proj).app k g.2.2) =
        gen (boundarySimplex n) D f g.2.2
      exact (Quot.sound (RealizeRel.step (X := boundarySimplex n) t.proj (bd t.inc) g.2.2)).symm.trans
        (congrArg (fun x => gen (boundarySimplex n) D x g.2.2) e)
  right_inv := by
    apply maps
    intro k q
    induction q using Quot.ind with
    | _ g =>
      change liftB D (bd g.2.1) g.2.2 = lat D g.2.1 g.2.2
      rw [via D _ _ g.2.1 (SimplexMap.id _) rfl, D.map_id]
      rfl

def rep (D : CosimpSimpSet) (n : ℕ) :
    SimpSetIso (Realize (stdSimplex n) D) (D.obj n) where
  toFun := {
    app := fun k => Quot.lift (fun g : RealizeGen (stdSimplex n) D k =>
      (D.map g.2.1).app k g.2.2) (by
        intro _ _ h
        cases h with
        | step a f u => exact act D f a u)
    nat := by
      intro j k a q
      induction q using Quot.ind with
      | _ g => exact (D.map g.2.1).nat a g.2.2 }
  invFun := {
    app := fun _ u => gen (stdSimplex n) D (SimplexMap.id n) u
    nat := by intros; rfl }
  left_inv := by
    apply maps
    intro k q
    induction q using Quot.ind with
    | _ g => exact (Quot.sound (RealizeRel.step (X := stdSimplex n) (D := D)
        g.2.1 (SimplexMap.id n) g.2.2)).symm
  right_inv := by
    apply maps
    intro k x
    change (D.map (SimplexMap.id n)).app k x = x
    rw [D.map_id]
    rfl

lemma natural (D : CosimpSimpSet) (a : SimplexMap m n) :
    SimpSetMap.comp (rep D n).toFun (realizeMapLeft (stdSimplexMap a) D) =
      SimpSetMap.comp (D.map a) (rep D m).toFun := by
  apply maps
  intro k q
  induction q using Quot.ind with
  | _ g => exact act D a g.2.1 g.2.2

lemma square (D : CosimpSimpSet) (n : ℕ) :
    SimpSetMap.comp (latchingMap n D) (boundaryIso D n).toFun =
      SimpSetMap.comp (rep D n).toFun (realizeMapLeft (boundaryIncl n) D) := by
  apply maps
  intro k q
  induction q using Quot.ind with
  | _ g =>
    let t := factor (n := n) (m := g.1) g.2.1
    exact (act D t.inc.val t.proj g.2.2).symm.trans
      (congrArg (fun z => (D.map z).app k g.2.2) t.fac)

def unitIso (X : SimpSet) : SimpSetIso (Realize X cosimpStdSimplex) X where
  toFun := {
    app := fun k => Quot.lift (fun g : RealizeGen X cosimpStdSimplex k =>
      X.reindex g.2.2 g.2.1) (by
        intro _ _ h
        cases h with
        | step a x u => exact (X.reindex_comp a u x).symm)
    nat := by
      intro j k a q
      induction q using Quot.ind with
      | _ g => exact X.reindex_comp g.2.2 a g.2.1 }
  invFun := {
    app := fun k x => gen X cosimpStdSimplex (k := k) x (SimplexMap.id k)
    nat := fun {j _} a x => Quot.sound (RealizeRel.step (D := cosimpStdSimplex) (k := j) a x (SimplexMap.id j)) }
  left_inv := by
    apply maps
    intro k q
    induction q using Quot.ind with
    | _ g => exact Quot.sound (RealizeRel.step (D := cosimpStdSimplex) (k := k) g.2.2 g.2.1 (SimplexMap.id k))
  right_inv := maps fun _ x => X.reindex_id x

lemma unitNat (f : SimpSetMap X Y) :
    SimpSetMap.comp (unitIso Y).toFun (realizeMapLeft f cosimpStdSimplex) =
      SimpSetMap.comp f (unitIso X).toFun := by
  apply maps
  intro k q
  induction q using Quot.ind with
  | _ g => exact (f.nat g.2.2 g.2.1).symm

lemma evalEq {f g : SimpSetMap X Y} (e : f = g) (k) (x) : f.app k x = g.app k x :=
  congrArg (fun z => z.app k x) e

lemma inj (e : SimpSetIso X Y) (k) : Function.Injective (e.toFun.app k) :=
  Function.LeftInverse.injective (g := e.invFun.app k) fun x => evalEq e.left_inv k x

lemma standard : IsReedyCofibrant cosimpStdSimplex := by
  intro n k x y h
  let b := boundaryIso cosimpStdSimplex n
  let u := b.invFun.app k x
  let v := b.invFun.app k y
  have hx : b.toFun.app k u = x := evalEq b.right_inv k x
  have hy : b.toFun.app k v = y := evalEq b.right_inv k y
  suffices u = v from hx.symm.trans ((congrArg _ this).trans hy)
  apply inj (unitIso _) k
  apply Subtype.ext
  change (boundaryIncl n).app k _ = (boundaryIncl n).app k _
  rw [← show _ = (boundaryIncl n).app k ((unitIso _).toFun.app k u) from
    evalEq (unitNat (boundaryIncl n)) k u, ← show _ =
    (boundaryIncl n).app k ((unitIso _).toFun.app k v) from evalEq (unitNat (boundaryIncl n)) k v]
  simp only [SimpSetMap.comp]
  apply congrArg ((unitIso (stdSimplex n)).toFun.app k)
  apply inj (rep cosimpStdSimplex n) k
  have e : (latchingMap n cosimpStdSimplex).app k (b.toFun.app k u) =
      (latchingMap n cosimpStdSimplex).app k (b.toFun.app k v) := by rw [hx, hy, h]
  exact (evalEq (square cosimpStdSimplex n) k u).symm.trans
    (e.trans (evalEq (square cosimpStdSimplex n) k v))

lemma discrete : IsReedyCofibrant sk0Simplex := by
  intro n k x y h
  induction x using Quot.ind with
  | _ g =>
    induction y using Quot.ind with
    | _ p =>
      have hn : 0 < n := Nat.zero_lt_of_lt g.2.1.property.1
      have strict {l : ℕ} (i : Fin (l+1)) : (SimplexMap.vertex i).IsStrictMono :=
        fun x y hxy => by omega
      let i : Face 0 n := ⟨SimplexMap.vertex (g.2.1.val.toFun g.2.2), hn, strict _⟩
      have eq : p.2.1.val.comp (SimplexMap.vertex p.2.2) = i.val :=
        sm fun _ => Eq.symm h
      exact (Quot.sound (LatchingRel.step (D := sk0Simplex) (k := k) i g.2.1
        (SimplexMap.vertex g.2.2) (strict _) rfl (0 : Fin 1))).symm.trans
        (Quot.sound (LatchingRel.step (D := sk0Simplex) (k := k) i p.2.1 (SimplexMap.vertex p.2.2) (strict _) eq (0 : Fin 1)))

def collapse (n : ℕ) : SimplexMap n 0 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

lemma uniq (a b : SimplexMap m 0) : a = b := sm fun _ => Fin.ext (by omega)

lemma unaug (D : CosimpSimpSet) : IsUnaugmentable D ↔ EmptyEqualizer D := by
  constructor
  · intro h k x e
    cases h k (.inl x) (.inr x) e
  intro h k u v e
  have cancel (a b : SimplexMap 0 1) (x y : (D.obj 0).level k)
      (he : (D.map a).app k x = (D.map b).app k y) : x = y := by
    have H := congrArg ((D.map (collapse 1)).app k) he
    rw [← act, ← act, uniq ((collapse 1).comp a) (SimplexMap.id 0),
      uniq ((collapse 1).comp b) (SimplexMap.id 0), D.map_id] at H
    exact H
  cases u <;> cases v <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;>
    obtain rfl := cancel _ _ _ _ e
  · rfl
  · exact (h k _ e).elim
  · exact (h k _ e.symm).elim
  · rfl

abbrev d := SimplexMap.face (n := 0) (1 : Fin 2)

def meetMap (a b : SimplexMap n 1) : SimplexMap n 1 :=
  ⟨fun i => min (a.toFun i) (b.toFun i), fun i j h =>
    show min (a.toFun i) (b.toFun i) ≤ min (a.toFun j) (b.toFun j) from
      min_le_min (show a.toFun i ≤ a.toFun j from a.mono i j h)
        (show b.toFun i ≤ b.toFun j from b.mono i j h)⟩

def contract : SimpHomotopyEquiv (stdSimplex 0) (stdSimplex 1) where
  toFun := stdSimplexMap d
  invFun := stdSimplexMap (collapse 1)
  left_homotopy := {
    homotopy := fun _ x _ => x
    nat := by intros; rfl
    at_zero := fun _ _ => uniq _ _
    at_one := by intros; rfl }
  right_homotopy := {
    homotopy := fun _ x t => meetMap x t
    nat := by intros; rfl
    at_zero := fun _ x => sm fun i => min_eq_right (show (0 : Fin 2) ≤
      (show SimplexMap _ 1 from x).toFun i from Fin.zero_le _)
    at_one := fun _ x => sm fun i => min_eq_left (show
      (show SimplexMap _ 1 from x).toFun i ≤ (1 : Fin 2) from Fin.le_last _) }

lemma piComp {Z : SimpSet} (g : SimpSetMap Y Z) (f : SimpSetMap X Y) :
    pi0Map (g.comp f) = pi0Map g ∘ pi0Map f := by
  funext q
  induction q using Quot.ind
  rfl

lemma piId (X : SimpSet) : pi0Map (SimpSetMap.id X) = id := by
  funext q
  induction q using Quot.ind
  rfl

lemma piIso (e : SimpSetIso X Y) : Function.Bijective (pi0Map e.toFun) := by
  have l := piComp e.invFun e.toFun
  have r := piComp e.toFun e.invFun
  rw [e.left_inv, piId] at l
  rw [e.right_inv, piId] at r
  exact ⟨Function.LeftInverse.injective (g := pi0Map e.invFun) (congrFun l.symm),
    fun y => ⟨pi0Map e.invFun y, congrFun r.symm y⟩⟩

lemma transport (D : CosimpSimpSet) (a : SimplexMap m n)
    (h : IsBijective (pi0Map (realizeMapLeft (stdSimplexMap a) D))) :
    Function.Bijective (pi0Map (D.map a)) := by
  apply (Function.Bijective.of_comp_iff _ (piIso (rep D m))).mp
  rw [← piComp, ← natural, piComp]
  exact (piIso (rep D n)).comp ⟨fun _ _ => h.1 _ _, h.2⟩

lemma necessity (D : CosimpSimpSet)
    (h : ∀ (n : ℕ) (v : Fin (n+1)),
      IsBijective (pi0Map (realizeMapLeft (stdSimplexMap (SimplexMap.vertex v)) D)))
    (a : SimplexMap m n) : IsBijective (pi0Map (D.map a)) := by
  have hb : Function.Bijective (pi0Map (D.map a)) := by
    apply (Function.Bijective.of_comp_iff _ (transport D _ (h m 0))).mp
    rw [← piComp, ← D.map_comp]
    exact transport D (SimplexMap.vertex (a.toFun 0)) (h n (a.toFun 0))
  exact ⟨fun _ _ he => hb.1 he, hb.2⟩

lemma piHom {f g : SimpSetMap X Y} (H : SimpHomotopy f g) : pi0Map f = pi0Map g := by
  funext q
  induction q using Quot.ind with
  | _ x =>
    let u := X.reindex (collapse 1) x
    have hu (a : SimplexMap 0 1) : X.reindex a u = x := by
      unfold u
      rw [← X.reindex_comp, uniq ((collapse 1).comp a) (SimplexMap.id 0), X.reindex_id]
    have z : (SimplexMap.id 1).comp d = SimplexMap.constZero 0 := by
      apply sm
      intro i
      have hi : i = 0 := Fin.ext (by omega)
      subst i
      rfl
    have o : (SimplexMap.id 1).comp (SimplexMap.face (n := 0) 0) =
        SimplexMap.constOne 0 := by
      apply sm
      intro i
      have hi : i = 0 := Fin.ext (by omega)
      subst i
      rfl
    apply Quot.sound
    refine ⟨H.homotopy 1 u (SimplexMap.id 1), ?_, ?_⟩
    · change Y.reindex d _ = f.app 0 x
      rw [← H.nat, hu, z, H.at_zero]
    · change Y.reindex (SimplexMap.face (n := 0) 0) _ = g.app 0 x
      rw [← H.nat, hu, o, H.at_one]

lemma piEquiv (e : SimpHomotopyEquiv X Y) : IsBijective (pi0Map e.toFun) := by
  have l := piHom e.left_homotopy
  have r := piHom e.right_homotopy
  rw [piComp, piId] at l r
  exact ⟨fun _ _ he => Function.LeftInverse.injective (g := pi0Map e.invFun) (congrFun l) he,
    fun y => ⟨pi0Map e.invFun y, congrFun r y⟩⟩

def color : pi0 (sk0Simplex.obj 1) → Fin 2 :=
  Quot.lift (fun x => x) (by
    rintro x y ⟨e, h, h'⟩
    exact h.symm.trans h')

lemma vertexFailure : ¬ IsBijective (pi0Map (realizeMapLeft (stdSimplexMap d) sk0Simplex)) := by
  intro h
  obtain ⟨q, hq⟩ := (transport sk0Simplex d h).2
    (Quot.mk (SimpEdge (sk0Simplex.obj 1)) (1 : Fin 2))
  induction q using Quot.ind with
  | _ x =>
    change Fin 1 at x
    have hx : x = 0 := Fin.ext (by omega)
    subst x
    have bad : (0 : Fin 2) = 1 := congrArg color hq
    exact absurd bad (by decide)

end OMA.Aux_mo_270440
open OMA.Aux_mo_270440

theorem OMA.solution : type_of% @OMA.S_mo_270440.main := by
  refine ⟨unaug, ⟨rep, fun D _ _ a => natural D a, ?_, fun D n =>
    ⟨boundaryIso D n, square D n⟩⟩, ⟨?_, discrete, fun _ x y _ => uniq x y,
    ⟨contract, rfl⟩, vertexFailure, ?_⟩, fun D h _ _ a => necessity D h a, ?_, standard,
    ⟨unitIso, fun f => unitNat f⟩⟩
  · intro A B g n
    apply maps
    intro k q
    induction q using Quot.ind with
    | _ p => exact (evalEq (g.nat p.2.1) k p.2.2).symm
  · apply (unaug _).mpr
    intro k x
    change Fin 1 at x
    have hx : x = 0 := Fin.ext (by omega)
    subst x
    exact show (1 : Fin 2) ≠ 0 by decide
  · rintro ⟨e, he⟩
    apply vertexFailure
    change e.toFun = realizeMapLeft (stdSimplexMap d) sk0Simplex at he
    rw [← he]
    exact piEquiv e
  · apply (unaug _).mpr
    intro k x h
    change SimplexMap k 0 at x
    rw [uniq x (collapse k)] at h
    have bad : (1 : Fin 2) = 0 := congrArg (fun z : SimplexMap k 1 => z.toFun 0) h
    exact absurd bad (by decide)
