import OMAStatements.S_mo_27232
import Mathlib

-- Problem: mo-27232
-- Upstream: https://mathoverflow.net/questions/27232
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_27232
namespace OMA.Aux_mo_27232

variable {m n l : Nat}

abbrev top (n : Nat) : Fin (n+1) := ⟨n, Nat.lt_succ_self _⟩
abbrev R (m n : Nat) := SrepSimplex deltaOpCat (simpToDiagram (stdSimplex m)) n

def label (s : R m n) (i : Fin (n+1)) : DeltaHom (s.chain.v i) m :=
  DeltaHom.comp s.val (s.chain.arr i (top n) (Nat.le_of_lt_succ i.2))

theorem compat (s : R m n) (i j : Fin (n+1)) (h : i.val ≤ j.val) :
    DeltaHom.comp (label s j) (s.chain.arr i j h) = label s i :=
  congrArg (fun a => DeltaHom.comp s.val a)
    (s.chain.arr_trans i j (top n) h (Nat.le_of_lt_succ j.2))

def dim (d m : Nat) : Bool → Nat
  | false => d
  | true => m

def extend {a b : Nat} (f : DeltaHom a b) (x : DeltaHom a m) :
    (p q : Bool) → (p = true → q = true) → DeltaHom (dim a m p) (dim b m q)
  | false, false, _ => f
  | false, true, _ => x
  | true, true, _ => DeltaHom.id m
  | true, false, h => by contradiction

def cap {a : Nat} (x : DeltaHom a m) : (p : Bool) → DeltaHom (dim a m p) m
  | false => x
  | true => DeltaHom.id m

def flag (t : DeltaHom n 1) (i : Fin (n+1)) := decide ((t.toFun i).val = 1)

theorem monoFlag (t : DeltaHom n 1) (i j : Fin (n+1)) (h : i.val ≤ j.val) :
    flag t i = true → flag t j = true := by
  have := t.monotone i j h
  simp only [flag, decide_eq_true_eq]
  omega

def cone (c : RevNerve deltaOpCat n) (x : ∀ i, DeltaHom (c.v i) m)
    (hx : ∀ i j h, DeltaHom.comp (x j) (c.arr i j h) = x i)
    (t : DeltaHom n 1) : R m n where
  chain := {
    v := fun i => dim (c.v i) m (flag t i)
    arr := fun i j h => extend (c.arr i j h) (x i) _ _ (monoFlag t i j h)
    arr_refl := by
      intro i
      rw [c.arr_refl]
      generalize monoFlag t i i (Nat.le_refl _) = u
      generalize flag t i = p at *
      cases p <;> rfl
    arr_trans := by
      intro i j k h g
      generalize monoFlag t i j h = u
      generalize monoFlag t j k g = v
      generalize monoFlag t i k (Nat.le_trans h g) = w
      generalize flag t i = p at *
      generalize flag t j = q at *
      generalize flag t k = r at *
      cases p <;> cases q <;> cases r <;> first | contradiction | rfl | exact hx i j h | exact c.arr_trans i j k h g
  }
  val := cap (x (top n)) (flag t (top n))

theorem cap_comp {a b : Nat} (f : DeltaHom a b) (x : DeltaHom a m) (y : DeltaHom b m)
    (e : DeltaHom.comp y f = x) (p q : Bool) (h : p = true → q = true) :
    DeltaHom.comp (cap y q) (extend f x p q h) = cap x p := by
  cases p <;> cases q <;> first | contradiction | rfl | exact e

def shrink (s : R m n) (t : DeltaHom n 1) := cone s.chain (label s) (compat s) t
theorem cone_change (c : RevNerve deltaOpCat n) (x y : ∀ i, DeltaHom (c.v i) m)
    (hx : ∀ i j h, DeltaHom.comp (x j) (c.arr i j h) = x i)
    (hy : ∀ i j h, DeltaHom.comp (y j) (c.arr i j h) = y i)
    (t : DeltaHom n 1) (e : x = y) : cone c x hx t = cone c y hy t := by
  cases e
  rfl


theorem shrink_comm (s : R m n) (t : DeltaHom n 1) (a : DeltaHom l n) :
    shrink (m := m) ((srepSimp (stdSimplex m)).map a s) (DeltaHom.comp t a) =
      (srepSimp (stdSimplex m)).map a (shrink s t) := by
  have e : label (m := m) ((srepSimp (stdSimplex m)).map a s) =
      fun i => label s (a.toFun i) := by
    funext i
    exact compat s _ (a.toFun (top l)) (a.monotone i _ (Nat.le_of_lt_succ i.2))
  unfold shrink
  refine (cone_change _ _ _ _ (fun i j h => compat s _ _ (a.monotone i j h)) _ e).trans ?_
  let i := a.toFun (top l)
  have h : i.val ≤ (top n).val := Nat.le_of_lt_succ i.2
  have E := cap_comp _ _ _ (compat s i (top n) h) _ _ (monoFlag t i _ h)
  exact congrArg (fun z => SrepSimplex.mk
    ((shrink s t).chain.reind a) (D := simpToDiagram (stdSimplex m)) z) E.symm

def pt (m n : Nat) : R m n where
  chain := {
    v := fun _ => m
    arr := fun _ _ _ => DeltaHom.id m
    arr_refl := fun _ => rfl
    arr_trans := fun _ _ _ _ _ => rfl }
  val := DeltaHom.id m

theorem start (s : R m n) : shrink s (constZero n) = s := by
  have e : label s (top n) = s.val := by
    unfold label
    rw [s.chain.arr_refl]
    rfl
  exact congrArg (fun z => SrepSimplex.mk (D := simpToDiagram (stdSimplex m)) s.chain z) e

theorem finish (s : R m n) : shrink s (constOne n) = pt m n := rfl

def liftTop (x : DeltaHom n m) (t : DeltaHom n 1) : DeltaHom n m where
  toFun := fun i => if flag t i then top m else x.toFun i
  monotone := by
    intro i j h
    have := monoFlag t i j h
    split
    · rewrite [if_pos (this ‹_›)]; exact Nat.le_refl _
    · split
      · exact Nat.le_of_lt_succ (x.toFun i).2
      · exact x.monotone i j h

def constPt (m : Nat) : SimpMap (stdSimplex m) (srepSimp (stdSimplex m)) where
  toFun := fun n _ => pt m n
  comm := fun _ _ => rfl

theorem equiv (m : Nat) : IsSimpHomotopyEquiv (lastVertexMap (stdSimplex m)) := by
  refine ⟨constPt m, Or.inr ⟨?_⟩, Or.inr ⟨?_⟩⟩
  · exact {
      hom := {
        toFun := fun _ p => shrink p.2 p.1
        comm := fun a p => shrink_comm p.2 p.1 a }
      atZero := fun _ s => start s
      atOne := fun _ s => finish s }
  · exact {
      hom := {
        toFun := fun _ p => liftTop p.2 p.1
        comm := fun _ _ => rfl }
      atZero := fun _ _ => rfl
      atOne := fun _ _ => rfl }

variable {X Y : SimpSet}

def rep (x : X.obj m) : SimpMap (stdSimplex m) X where
  toFun := fun _ a => X.map a x
  comm := fun a b => X.map_comp b a x

theorem natural (f : SimpMap X Y) (n : Nat) (s : (srepSimp X).obj n) :
    (lastVertexMap Y).toFun n ((srepSimpMap f).toFun n s) =
      f.toFun n ((lastVertexMap X).toFun n s) :=
  (f.comm _ _).symm

theorem vertex (X : SimpSet) (s : (srepSimp X).obj 0) :
    (lastVertexMap X).toFun 0 s =
      X.map (lastVertexHom0 (s.chain.v (top 0))) s.val := by
  have e : lastVertexMapHom s.chain = lastVertexHom0 (s.chain.v (top 0)) := by
    suffices h : (lastVertexMapHom s.chain).toFun =
        (lastVertexHom0 (s.chain.v (top 0))).toFun by
      exact (by cases h₁ : lastVertexMapHom s.chain; cases h₂ : lastVertexHom0 (s.chain.v (top 0))
                rw [h₁,h₂] at h; cases h; rfl)
    funext i
    have hi : i = top 0 := Fin.ext (by change i.val = 0; omega)
    subst i
    dsimp [lastVertexMapHom]
    rw [s.chain.arr_refl]
    rfl
  exact congrArg (fun a => X.map a s.val) e

def cl (X : SimpSet) (x : X.obj 0) : Pi0 X := Quot.mk _ x
theorem extD {f g : DeltaHom n m} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f
  cases g
  have e := funext h
  dsimp at e
  cases e
  rfl

theorem oneVal (i : Fin (0+1)) : i = top 0 := Fin.ext (by change i.val = 0; omega)


theorem connected (s : R m 0) : cl (srepSimp (stdSimplex m)) s =
    cl (srepSimp (stdSimplex m)) (pt m 0) := by
  let Z := srepSimp (stdSimplex m)
  let d := codegen 0 (top 0)
  let e := shrink (m := m) (Z.map d s) (DeltaHom.id 1)
  have ends (a : DeltaHom 0 1) : Z.map a e = shrink s a := by
    have h : Z.map a (Z.map d s) = s := (Z.map_comp d a s).symm.trans (by
      have hd : DeltaHom.comp d a = DeltaHom.id 0 := by
        have hf : (DeltaHom.comp d a).toFun = (DeltaHom.id 0).toFun := by
          funext i
          apply Fin.ext
          omega
        cases h : DeltaHom.comp d a
        rw [h] at hf
        cases hf
        rfl
      rw [hd]; exact Z.map_id s)
    exact (shrink_comm (m := m) (Z.map d s) (DeltaHom.id 1) a).symm.trans
      (congrArg (fun z => shrink (m := m) z a) h)
  apply Quot.sound
  refine ⟨e, (ends _).trans ?_, (ends _).trans ?_⟩
  · have h : coface 0 ⟨1, by decide⟩ = constZero 0 := extD fun i => by rw [oneVal i]; rfl
    rw [h]; exact start s
  · have h : coface 0 ⟨0, by decide⟩ = constOne 0 := extD fun i => by rw [oneVal i]; rfl
    rw [h]; exact finish s

def sectionV (x : X.obj 0) : (srepSimp X).obj 0 :=
  ⟨(pt 0 0).chain, x⟩

theorem bridge (x : X.obj m) (a : DeltaHom 0 m) :
    cl (srepSimp X) (sectionV (X.map a x)) =
    pi0Map (srepSimpMap (rep x)) (cl (srepSimp (stdSimplex m)) (pt m 0)) :=
  congrArg (pi0Map (srepSimpMap (rep x))) (connected (m := m) ⟨(pt 0 0).chain, a⟩)

def back (X : SimpSet) : Pi0 X → Pi0 (srepSimp X) :=
  Quot.lift (fun x => cl (srepSimp X) (sectionV x)) (by
    rintro u v ⟨e, rfl, rfl⟩
    exact (bridge e _).trans (bridge e _).symm)

theorem leftInv (a : Pi0 (srepSimp X)) : back X (pi0Map (lastVertexMap X) a) = a := by
  refine Quot.inductionOn a ?_
  intro s
  change cl (srepSimp X) (sectionV ((lastVertexMap X).toFun 0 s)) = _
  rw [vertex]
  let k : Nat := s.chain.v (top 0)
  let x : X.obj k := s.val
  let z : R k 0 := ⟨s.chain, DeltaHom.id k⟩
  refine (bridge x _).trans ((congrArg (pi0Map (srepSimpMap (rep x))) (connected z)).symm.trans ?_)
  exact congrArg (fun y => cl (srepSimp X) ⟨s.chain, y⟩) (X.map_id x)

theorem rightInv (b : Pi0 X) : pi0Map (lastVertexMap X) (back X b) = b := by
  refine Quot.inductionOn b ?_
  intro x
  have h : lastVertexHom0 0 = DeltaHom.id 0 := by
    exact extD fun i => (oneVal i).symm
  change cl X ((lastVertexMap X).toFun 0 (sectionV x)) = _
  rw [vertex]
  change cl X (X.map (lastVertexHom0 0) x) = _
  rw [h, X.map_id]
  rfl

def collapse (n : Nat) : DeltaHom n 0 where
  toFun := fun _ => top 0
  monotone := fun _ _ _ => Nat.le_refl _

def terminal : SimpMap (stdSimplex 1) (stdSimplex 0) where
  toFun := fun n _ => collapse n
  comm := fun _ _ => rfl

theorem constantChain (c : RevNerve deltaOpCat 0) :
    (lastVertexMapHom (c.reind (collapse 1))).toFun (top 1) =
    (lastVertexMapHom (c.reind (collapse 1))).toFun ⟨0, by decide⟩ := rfl

theorem impossible (ψ : ∀ X : SimpSet, SimpMap X (srepSimp X))
    (nat : ∀ {X Y : SimpSet} (f : SimpMap X Y) (n : Nat) (x : X.obj n),
        (ψ Y).toFun n (f.toFun n x) = (srepSimpMap f).toFun n ((ψ X).toFun n x)) :
    False := by
  let s : R 1 1 := (ψ (stdSimplex 1)).toFun 1 (DeltaHom.id 1)
  let c := ((ψ (stdSimplex 0)).toFun 0 (DeltaHom.id 0)).chain
  have ec : s.chain = c.reind (collapse 1) := by
    exact congrArg (fun z : R 0 1 => z.chain)
      ((nat terminal 1 (DeltaHom.id 1)).symm.trans
        ((ψ (stdSimplex 0)).comm (collapse 1) (DeltaHom.id 0)))
  have eq : (lastVertexMapHom s.chain).toFun (top 1) =
      (lastVertexMapHom s.chain).toFun ⟨0, by decide⟩ := by
    rw [ec]
    exact constantChain c
  let b : DeltaHom 1 1 := (lastVertexMap (stdSimplex 1)).toFun 1 s
  have eb : b.toFun (top 1) = b.toFun ⟨0, by decide⟩ :=
    congrArg (fun i => (DeltaHom.toFun s.val) i) eq
  have fix (a : DeltaHom 0 1) : DeltaHom.comp b a = a := by
    let f : SimpMap (stdSimplex 0) (stdSimplex 1) := rep (X := stdSimplex 1) a
    let u : R 0 0 := (ψ (stdSimplex 0)).toFun 0 (DeltaHom.id 0)
    have h : (srepSimp (stdSimplex 1)).map a s = (srepSimpMap f).toFun 0 u :=
      ((ψ (stdSimplex 1)).comm a (DeltaHom.id 1)).symm.trans (nat f 0 (DeltaHom.id 0))
    refine ((lastVertexMap (stdSimplex 1)).comm a s).symm.trans ?_
    rw [h, natural]
    have e : (lastVertexMap (stdSimplex 0)).toFun 0 u = DeltaHom.id 0 :=
      extD fun i => (oneVal _).trans (oneVal i).symm
    rw [e]
    rfl
  have h := (congrArg (fun d : DeltaHom 0 1 => d.toFun (top 0)) (fix (constOne 0))).symm.trans
    (eb.trans (congrArg (fun d : DeltaHom 0 1 => d.toFun (top 0)) (fix (constZero 0))))
  exact absurd (congrArg Fin.val h) (by decide)

theorem payload {J : SmallCat} {D : Diagram J} (s : SrepSimplex J D n)
    (i j : Fin (n+1)) (h : i.val ≤ (top n).val) (g : j.val ≤ (top n).val)
    (e : i = j) :
    HEq (D.map (s.chain.arr i (top n) h) s.val)
      (D.map (s.chain.arr j (top n) g) s.val) := by
  cases e
  rfl

theorem preserve {J : SmallCat} {D : Diagram J} (s : SrepSimplex J D n)
    (a : DeltaHom m n) (e : a.toFun (top m) = top n) :
    HEq ((srep J D).map a s).val s.val := by
  refine (payload s _ _ (Nat.le_of_lt_succ (a.toFun (top m)).2) (Nat.le_refl _) e).trans ?_
  rw [s.chain.arr_refl, D.map_id]

end OMA.Aux_mo_27232

open OMA.Aux_mo_27232

theorem OMA.solution : type_of% @OMA.S_mo_27232.main := by
  refine ⟨?_, fun f n s => natural f n s, vertex, ?_, equiv, ?_⟩
  · intro J D n
    refine ⟨?_, ?_, ?_⟩
    · intro j s
      apply preserve
      apply Fin.ext
      dsimp [codegen, top]
      split <;> first | rfl | omega
    · intro j h s
      apply preserve
      apply Fin.ext
      dsimp [coface, top]
      split <;> first | rfl | omega
    · intro s
      exact payload s ((coface n (top (n+1))).toFun (top n)) _
        (Nat.le_of_lt_succ (Fin.isLt _)) (Nat.le_succ n)
        (by apply Fin.ext; dsimp [coface, top]; split <;> first | rfl | omega)
  · rintro ⟨ψ, h⟩
    exact impossible ψ h
  · intro X
    exact ⟨fun a b h => (leftInv (X := X) a).symm.trans
      ((congrArg (back X) h).trans (leftInv (X := X) b)),
      fun b => ⟨back X b, rightInv (X := X) b⟩⟩
