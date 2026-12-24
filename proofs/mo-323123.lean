import OMAStatements.S_mo_323123
import Mathlib

-- Problem: mo-323123
-- Upstream: https://mathoverflow.net/questions/323123
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_323123
open OMA.S_mo_323123
universe u
variable {C : Cat.{u}} {A : Comonad C} {I : DirectedPoset.{u}}
  {M N : Comod A} {X Y : C.Obj}

theorem hext {f g : ComodHom M N} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

def down (f : ComodHom M (cofreeComod A X)) := C.comp (A.counit X) f.hom

def up (f : C.Hom M.carrier X) : ComodHom M (cofreeComod A X) where
  hom := C.comp (A.map f) M.coact
  comm := by
    change _ = C.comp (A.comult X) _
    erw [A.map_comp, C.comp_assoc, ← M.coassoc_law, ← C.comp_assoc,
      A.comult_nat, C.comp_assoc]
    rfl

theorem ud (f : ComodHom M (cofreeComod A X)) : up (down f) = f := by
  apply hext
  change C.comp (A.map (C.comp (A.counit X) f.hom)) M.coact = _
  erw [A.map_comp, C.comp_assoc, f.comm, ← C.comp_assoc]
  change C.comp (C.comp _ (A.comult X)) _ = _
  erw [A.right_counit, C.id_comp]

theorem du (f : C.Hom M.carrier X) : down (up (M := M) f) = f := by
  change C.comp (A.counit X) (C.comp (A.map f) M.coact) = _
  erw [← C.comp_assoc, ← A.counit_nat, C.comp_assoc, M.counit_law, C.comp_id]

theorem dinj {f g : ComodHom M (cofreeComod A X)} (h : down f = down g) : f = g :=
  (ud f).symm.trans ((congrArg up h).trans (ud g))

theorem post (k : C.Hom X Y) (f : ComodHom M (cofreeComod A X)) :
    down ((ComodCat A).comp (cofreeMap A k) f) = C.comp k (down f) := by
  change C.comp (A.counit Y) (C.comp (A.map k) f.hom) = _
  erw [← C.comp_assoc, ← A.counit_nat, C.comp_assoc]
  rfl

theorem pre (f : ComodHom N (cofreeComod A X)) (g : ComodHom M N) :
    down ((ComodCat A).comp f g) = C.comp (down f) g.hom :=
  (C.comp_assoc _ _ _).symm

variable {D : Diagram I (ComodCat A)} {c : Cocone D}

theorem forgetCol (hc : Nonempty (IsColimit D c)) :
    Nonempty (IsColimit (forgetDiagram A D) (forgetCocone A c)) := by
  obtain ⟨l⟩ := hc
  let liftC (b : Cocone (forgetDiagram A D)) : Cocone D :=
    { pt := cofreeComod A b.pt
      inj := fun i => up (M := D.obj i) (b.inj i)
      compat := by
        intro i j h
        apply dinj
        erw [pre, du, du]
        exact b.compat h }
  refine ⟨⟨fun b => down (M := c.pt) (X := b.pt) (l.desc (liftC b)), ?_, ?_⟩⟩
  · intro b i
    change C.comp _ (c.inj i).hom = _
    erw [← pre, l.fac]
    exact du (M := D.obj i) _
  · intro b f hf
    have e : up (M := c.pt) f = l.desc (liftC b) := by
      refine l.uniq (liftC b) (up (M := c.pt) f) ?_
      intro i
      apply dinj
      erw [pre, du]
      exact (hf i).trans (du (M := D.obj i) (b.inj i)).symm
    erw [← e, du]

theorem joint {E : Diagram I C} {b : Cocone E} (l : IsColimit E b)
    {f g : C.Hom b.pt X} (h : ∀ i, C.comp f (b.inj i) = C.comp g (b.inj i)) :
    f = g := by
  let t : Cocone E :=
    ⟨X, fun i => C.comp g (b.inj i), by intros; erw [C.comp_assoc, b.compat]⟩
  exact (l.uniq t f h).trans (l.uniq t g (fun _ => rfl)).symm

theorem reflectCol (hc : Nonempty (IsColimit (forgetDiagram A D) (forgetCocone A c))) :
    Nonempty (IsColimit D c) := by
  obtain ⟨l⟩ := hc
  have fac (b : Cocone D) (i : I.Idx) :
      C.comp (l.desc (forgetCocone A b)) (c.inj i).hom = (b.inj i).hom := l.fac _ i
  refine ⟨⟨fun b => (⟨l.desc (forgetCocone A b), ?_⟩ : ComodHom c.pt b.pt),
    fun b i => hext (fac b i), ?_⟩⟩
  · apply joint l
    intro i
    dsimp only [forgetCocone]
    erw [C.comp_assoc, ← (c.inj i).comm, ← C.comp_assoc, ← A.map_comp,
      fac, (b.inj i).comm, C.comp_assoc, fac]
    rfl
  · intro b f hf
    apply hext
    exact l.uniq (forgetCocone A b) f.hom (fun i => congrArg ComodHom.hom (hf i))

theorem create (b : Cocone (forgetDiagram A D))
    (hb : Nonempty (IsColimit (forgetDiagram A D) b)) :
    ∃ (P : Comod A) (t : Cocone D), P.carrier = b.pt ∧ Nonempty (IsColimit D t) := by
  obtain ⟨l⟩ := hb
  let s : Cocone (forgetDiagram A D) :=
    { pt := A.obj b.pt
      inj := fun i => C.comp (A.map (b.inj i)) (D.obj i).coact
      compat := by
        intro i j h
        erw [C.comp_assoc, ← (D.map h).comm, ← C.comp_assoc, ← A.map_comp, b.compat h]
        rfl }
  let r := l.desc s
  have fac (i : I.Idx) : C.comp r (b.inj i) =
      C.comp (A.map (b.inj i)) (D.obj i).coact := l.fac s i
  have e : C.comp (A.counit b.pt) r = C.id b.pt := by
    apply joint l
    intro i
    erw [C.comp_assoc, fac, ← C.comp_assoc, ← A.counit_nat, C.comp_assoc,
      (D.obj i).counit_law, C.comp_id, C.id_comp]
  have a : C.comp (A.comult b.pt) r = C.comp (A.map r) r := by
    apply joint l
    intro i
    erw [C.comp_assoc, fac, ← C.comp_assoc, ← A.comult_nat, C.comp_assoc,
      (D.obj i).coassoc_law, C.comp_assoc (A.map r), fac, ← C.comp_assoc (A.map r),
      ← A.map_comp, fac, A.map_comp, C.comp_assoc]
    rfl
  let P : Comod A := ⟨b.pt, r, e, a⟩
  let t : Cocone D :=
    { pt := P
      inj := fun i => (⟨b.inj i, (fac i).symm⟩ : ComodHom (D.obj i) P)
      compat := fun h => hext (b.compat h) }
  exact ⟨P, t, rfl, reflectCol ⟨l⟩⟩

theorem freeCol (p : PreservesDirectedColimits A) {E : Diagram I C} {b : Cocone E}
    (h : Nonempty (IsColimit E b)) :
    Nonempty (IsColimit (cofreeDiagram A E) (cofreeCocone A b)) :=
  reflectCol (p h)

theorem compact (p : PreservesDirectedColimits A) (P : Comod A) :
    IsCompact (ComodCat A) P ↔ IsCompact C P.carrier := by
  constructor
  · intro h J E b l
    obtain ⟨ex, eq⟩ := h (freeCol p l)
    constructor
    · intro f
      obtain ⟨i, g, hg⟩ := ex (up (M := P) f)
      refine ⟨i, down (M := P) (X := E.obj i) g, ?_⟩
      erw [← post, hg, du]
    · intro i f g e
      have hh : (ComodCat A).comp ((cofreeCocone A b).inj i) (up (M := P) f) =
          (ComodCat A).comp ((cofreeCocone A b).inj i) (up (M := P) g) := by
        apply dinj
        erw [post, post, du, du, e]
      obtain ⟨j, k, hk⟩ := eq i _ _ hh
      refine ⟨j, k, ?_⟩
      have z := congrArg (down (M := P) (X := E.obj j)) hk
      erw [post, post, du, du] at z
      exact z
  · intro h J E b l
    have u := forgetCol l
    obtain ⟨ex, eq⟩ := h u
    constructor
    · intro f
      obtain ⟨i, g, hg⟩ := ex f.hom
      have e : C.comp (A.map (b.inj i).hom) (C.comp (A.map g) P.coact) =
          C.comp (A.map (b.inj i).hom) (C.comp (E.obj i).coact g) := by
        erw [← C.comp_assoc, ← A.map_comp, hg, f.comm, ← C.comp_assoc (A.map _),
          (b.inj i).comm, C.comp_assoc, hg]
      obtain ⟨j, k, hk⟩ := (h (p u)).2 i _ _ e
      have comm : C.comp (A.map (C.comp (E.map k).hom g)) P.coact =
          C.comp (E.obj j).coact (C.comp (E.map k).hom g) := by
        erw [A.map_comp, C.comp_assoc, hk, ← C.comp_assoc, (E.map k).comm, C.comp_assoc]
        rfl
      refine ⟨j, (⟨_, comm⟩ : ComodHom P (E.obj j)), hext ?_⟩
      change C.comp (b.inj j).hom (C.comp (E.map k).hom g) = f.hom
      erw [← C.comp_assoc, (forgetCocone A b).compat k]
      exact hg
    · intro i f g e
      obtain ⟨j, k, hk⟩ := eq i f.hom g.hom (congrArg ComodHom.hom e)
      exact ⟨j, k, hext hk⟩

variable {J : DirectedPoset.{0}} {E : Diagram J TypeCat} {b : Cocone E}

theorem prodPres (S : Type) : PreservesDirectedColimits (prodComonad S) := by
  intro K T t h
  obtain ⟨l⟩ := h
  let curryC (s : Cocone (mapDiagramComonad (prodComonad S) T)) : Cocone T :=
    { pt := S → s.pt
      inj := fun i x y => s.inj i (x, y)
      compat := by
        intro i j k
        funext x y
        exact congrFun (s.compat k) (x, y) }
  refine ⟨⟨fun s z => l.desc (curryC s) z.1 z.2, ?_, ?_⟩⟩
  · intro s i
    funext z
    exact congrFun (congrFun (l.fac (curryC s) i) z.1) z.2
  · intro s f hf
    have e := l.uniq (curryC s) (fun x y => f (x, y))
      (fun i => funext fun x => funext fun y => congrFun (hf i) (x, y))
    funext z
    exact congrFun (congrFun e z.1) z.2

theorem cover (l : IsColimit E b) (x : b.pt) :
    ∃ i, ∃ y : E.obj i, b.inj i y = x := by
  let R := {z : b.pt // ∃ i, ∃ y : E.obj i, b.inj i y = z}
  let t : Cocone E :=
    { pt := R
      inj := fun i y => ⟨b.inj i y, i, y, rfl⟩
      compat := by
        intro i j k
        funext y
        exact Subtype.ext (congrFun (b.compat k) y) }
  have e : (fun z => (l.desc t z : R).val) = (fun z : b.pt => z) := by
    refine joint (X := b.pt) l ?_
    intro i
    funext y
    exact congrArg (fun r : R => r.val) (congrFun (l.fac t i) y)
  exact (congrFun e x) ▸ (l.desc t x : R).property

theorem later (l : IsColimit E b) (i : J.Idx) (x y : E.obj i)
    (e : b.inj i x = b.inj i y) :
    ∃ j, ∃ k : J.le i j, E.map k x = E.map k y := by
  let P (j : J.Idx) (z : E.obj j) : Prop :=
    ∃ m, ∃ a : J.le i m, ∃ d : J.le j m, E.map a x = E.map d z
  let t : Cocone E :=
    { pt := Prop
      inj := P
      compat := by
        intro j k h
        funext z
        apply propext
        change P k (E.map h z) ↔ P j z
        constructor
        · rintro ⟨m, a, d, q⟩
          exact ⟨m, a, J.trans h d, q.trans (congrFun (E.map_trans h d) z).symm⟩
        · rintro ⟨m, a, d, q⟩
          obtain ⟨n, r, s⟩ := J.directed m k
          refine ⟨n, J.trans a r, s, ?_⟩
          exact (congrFun (E.map_trans a r) x).trans
            ((congrArg (E.map r) q).trans ((congrFun (E.map_trans d r) z).symm.trans
              (congrFun (E.map_trans h s) z))) }
  have eq : P i x = P i y := (congrFun (l.fac t i) x).symm.trans
    ((congrArg (l.desc t) e).trans (congrFun (l.fac t i) y))
  have px : P i x := ⟨i, J.refl i, J.refl i, rfl⟩
  obtain ⟨m, a, _, q⟩ := eq.mp px
  exact ⟨m, a, q⟩

theorem bound {T : Type} [Fintype T] (f : T → J.Idx) :
    ∃ j, ∀ x, J.le (f x) j := by
  classical
  suffices ∀ s : Finset T, ∃ j, ∀ x ∈ s, J.le (f x) j by
    obtain ⟨j, h⟩ := this Finset.univ
    exact ⟨j, fun x => h x (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨J.base, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨i, h⟩ := ih
    obtain ⟨j, a, d⟩ := J.directed (f x) i
    refine ⟨j, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | m
    · exact a
    · exact J.trans (h y m) d

theorem finiteCompact (T : Type) [Fintype T] : IsCompact TypeCat T := by
  intro K D c h
  obtain ⟨l⟩ := h
  constructor
  · intro f
    choose i g hg using fun x : T => cover l (f x)
    obtain ⟨j, k⟩ := bound (J := K) i
    exact ⟨j, fun x => D.map (k x) (g x),
      funext fun x => (congrFun (c.compat (k x)) (g x)).trans (hg x)⟩
  · intro i f g e
    choose j k hk using fun x : T => later l i (f x) (g x) (congrFun e x)
    obtain ⟨m, d⟩ := bound (J := K) j
    obtain ⟨n, a, r⟩ := K.directed i m
    refine ⟨n, a, ?_⟩
    funext x
    have s := K.trans (d x) r
    exact (congrFun (D.map_trans (k x) s) (f x)).trans
      ((congrArg (D.map s) (hk x)).trans (congrFun (D.map_trans (k x) s) (g x)).symm)

theorem infiniteExample : ¬ IsCompact TypeCat (PUnit × ℕ) := by
  let K : DirectedPoset.{0} :=
    ⟨ℕ, Nat.le, 0, Nat.le_refl, Nat.le_trans,
      fun i j => ⟨max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩⟩
  let D : Diagram K TypeCat :=
    { obj := fun i => {n : ℕ // n ≤ (i : ℕ)}
      map := fun h x => ⟨x.val, Nat.le_trans x.property h⟩
      map_refl := fun _ => rfl
      map_trans := fun _ _ => rfl }
  let c : Cocone D :=
    { pt := ℕ
      inj := fun _ x => x.val
      compat := fun _ => rfl }
  have l : Nonempty (IsColimit D c) := by
    refine ⟨⟨fun t n => t.inj n ⟨n, Nat.le_refl n⟩, ?_, ?_⟩⟩
    · intro t i
      funext x
      exact (congrFun (t.compat (i := x.val) (j := i) x.property)
        ⟨x.val, Nat.le_refl _⟩).symm
    · intro t f hf
      funext n
      exact congrFun (hf n) ⟨n, Nat.le_refl _⟩
  intro h
  obtain ⟨i, g, e⟩ := (h l).1 Prod.snd
  let z : PUnit × ℕ := (PUnit.unit, (i : ℕ) + 1)
  have q : (g z).val = (i : ℕ) + 1 := congrFun e z
  exact Nat.not_succ_le_self i (Nat.le_trans (Nat.le_of_eq q.symm) (g z).property)

end OMA.Aux_mo_323123

open OMA.S_mo_323123 OMA.Aux_mo_323123

theorem OMA.solution : type_of% @OMA.S_mo_323123.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, prodPres Bool, prodPres ℕ, finiteCompact PUnit, ?_, ?_⟩
  · intro C A
    exact ⟨fun f => down f, fun f => up f, fun f => ud f, fun f => du f,
      fun k f => post k f⟩
  · intro C A I D c h
    exact forgetCol h
  · intro C A p
    exact ⟨fun h => freeCol p h, fun _ b h => create b h, compact p⟩
  · intro C A p h X hx
    exact (compact p (cofreeComod A X)).mpr (h X hx)
  · exact (compact (prodPres Bool) (cofreeComod _ PUnit)).mpr
      (finiteCompact (PUnit × Bool))
  · exact fun h => infiniteExample ((compact (prodPres ℕ) (cofreeComod _ PUnit)).mp h)
