import OMAStatements.S_mo_207092
import Mathlib

-- Problem: mo-207092
-- Upstream: https://mathoverflow.net/questions/207092
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_207092
open OMA.S_mo_207092
variable {C : SmallCat} (H : SimpHypercover C) (G : Presheaf C) (F : SimpPSh)

lemma se {A B : SimpPSh} {p q : SimpHom A B}
    (h : ∀ n x, p.app n x = q.app n x) : p = q := by
  cases p
  cases q
  congr
  exact funext fun n => funext (h n)

lemma pe {A B : Presheaf C} {p q : PShHom C A B}
    (h : ∀ U x, p.app U x = q.app U x) : p = q := by
  cases p
  cases q
  congr
  exact funext fun U => funext (h U)

def forward (p : SimpHom (epsStar H G) F) : PShHom C G (epsShriekTrue H F) where
  app U g := {
    app := fun n u => p.app n (G.map u g)
    naturality := by
      intro m n f u
      change p.app n (G.map (C.comp u (H.smap f)) g) = _
      refine (congrArg (p.app n) (G.map_comp u (H.smap f) g)).trans ?_
      exact p.naturality f (G.map u g) }
  naturality := by
    intro U V f g
    apply se
    intro n u
    exact congrArg (p.app n) (G.map_comp f u g).symm

lemma evalMap (q : PShHom C G (epsShriekTrue H F)) (U : C.Obj) (g : G.obj U)
    (n : Nat) (u : C.Hom (H.X n) U) :
    (q.app (H.X n) (G.map u g)).app n (C.id _) = (q.app U g).app n u := by
  rw [q.naturality]
  exact congrArg ((q.app U g).app n) (C.comp_id u)

def backward (q : PShHom C G (epsShriekTrue H F)) : SimpHom (epsStar H G) F where
  app n g := (q.app (H.X n) g).app n (C.id _)
  naturality := by
    intro m n f g
    refine (evalMap H G F q _ g n (H.smap f)).trans ?_
    rw [← (q.app (H.X m) g).naturality f (C.id _)]
    exact congrArg ((q.app (H.X m) g).app n) (C.id_comp _).symm

def adj : Bijection (SimpHom (epsStar H G) F) (PShHom C G (epsShriekTrue H F)) where
  toFun := forward H G F
  invFun := backward H G F
  left_inv p := se fun n g => congrArg (p.app n) (G.map_id _ g)
  right_inv q := pe fun U g => se (evalMap H G F q U g)

def vertex (n : Nat) : SimpMap 0 n := ⟨fun _ => 0, fun _ => Nat.le_refl _⟩

lemma compatible (s : SimpEq F) {m n : Nat} (f : SimpMap m n) :
    F.map f (F.map (vertex m) s.val) = F.map (vertex n) s.val := by
  let e : SimpMap 1 n := {
    fn := fun i => if i.val = 0 then 0 else f.fn 0
    mono := by
      intro i j h
      by_cases hi : i.val = 0
      · simp [hi]
      · have hj : j.val ≠ 0 := fun hz => hi (Nat.eq_zero_of_le_zero (hz ▸ h))
        simp [hi, hj] }
  rw [← F.map_comp]
  change F.map (simpComp e simpD0) s.val = F.map (simpComp e simpD1) s.val
  rw [F.map_comp, F.map_comp, s.property]

variable (a : CartesianStr C G)

def liftBase (a : CartesianStr C G) (U : C.Obj) (x : G.obj U) :=
  a.inv (H.toBase U) x

lemma down (U V : C.Obj) (f : C.Hom U V) (x : G.obj H.base) :
    G.map f (G.map (H.toBase V) x) = G.map (H.toBase U) x := by
  rw [← G.map_comp, H.toBase_uniq (C.comp _ _) (H.toBase U)]

lemma up (U V : C.Obj) (f : C.Hom U V) (x : G.obj V) :
    liftBase H G a U (G.map f x) = liftBase H G a V x := by
  have h := down H G U V f (liftBase H G a V x)
  unfold liftBase at *
  rw [a.right_inv] at h
  rw [h, a.left_inv]

def toEq (p : SimpHom (epsStar H G) F) (x : G.obj H.base) : SimpEq F :=
  ⟨p.app 0 (G.map (H.toBase _) x), by
    refine (p.naturality simpD0 (G.map (H.toBase _) x)).symm.trans (Eq.trans ?_ (p.naturality simpD1 (G.map (H.toBase _) x)))
    exact congrArg (p.app 1) ((down H G _ _ (H.smap simpD0) x).trans
      (down H G _ _ (H.smap simpD1) x).symm)⟩

def lforward (a : CartesianStr C G) (p : SimpHom (epsStar H G) F) :
    PShHom C G (epsShriekLMB C F) where
  app U g := toEq H G F p (liftBase H G a U g)
  naturality f g := congrArg (toEq H G F p) (up H G a _ _ f g)

def lback (q : PShHom C G (epsShriekLMB C F)) : SimpHom (epsStar H G) F where
  app n g := F.map (vertex n) (q.app (H.X n) g).val
  naturality := by
    intro m n f x
    exact (congrArg (fun s : SimpEq F => F.map (vertex n) s.val)
      (q.naturality (H.smap f) x)).trans (compatible F (q.app _ x) f).symm

def ladj (a : CartesianStr C G) :
    Bijection (SimpHom (epsStar H G) F) (PShHom C G (epsShriekLMB C F)) where
  toFun := lforward H G F a
  invFun := lback H G F
  left_inv := by
    intro p
    apply se
    intro n g
    let x := liftBase H G a (H.X n) g
    refine (p.naturality (vertex n) (G.map (H.toBase _) x)).symm.trans ?_
    exact congrArg (p.app n) ((down H G _ _ (H.smap (vertex n)) x).trans (a.right_inv _ g))
  right_inv := by
    intro q
    apply pe
    intro U g
    let x := liftBase H G a U g
    apply Subtype.ext
    have h : q.app (H.X 0) (G.map (H.toBase _) x) = q.app U g := by
      refine (q.naturality (H.toBase (H.X 0)) x).trans ?_
      have k := q.naturality (H.toBase U) x
      unfold x liftBase at k
      rw [a.right_inv] at k
      exact k.symm
    have v : vertex 0 = simpId 0 := by
      unfold vertex simpId
      congr
      funext i
      exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm
    change F.map (vertex 0) (q.app (H.X 0) (G.map (H.toBase _) x)).val = _
    rw [v, F.map_id, h]

def cart (C : SmallCat) (A : Type) : CartesianStr C (constPSh C A) where
  inv _ x := x
  left_inv _ _ := rfl
  right_inv _ _ := rfl

abbrev R := epsStar cechHypercover repA1
abbrev Q := PShHom AffinePowCat repA1 (epsShriekLMB AffinePowCat R)

def bit (q : Q) : Bool := (q.app (1 : Nat) (fun v => v)).val (fun _ => false) 0

lemma distinguish (p q : Q) (h : bit p = bit q) : p = q := by
  have constVal (s : SimpEq R) (v : Fin 1 → Bool) (i : Fin 1) :
      s.val v i = s.val (fun _ => false) 0 := by
    have hi (j : Fin 1) : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    rw [hi i]
    have hv : v = fun _ => v 0 := funext fun j => congrArg v (hi j)
    rw [hv]
    exact congrFun (congrFun s.property (fun j => if j.val = 0 then false else v 0)) 0
  let e := AffinePowCat.id (1 : Nat)
  have he : p.app _ e = q.app _ e := by
    apply Subtype.ext
    funext v i
    exact (constVal _ v i).trans (h.trans (constVal _ v i).symm)
  apply pe
  intro U x
  exact (p.naturality x e).trans (he.trans (q.naturality x e).symm)

def post (b : Bool → Bool) : SimpHom R R where
  app _ g v i := b (g v i)
  naturality _ _ := rfl

lemma impossible (B : Bijection (SimpHom R R) Q) : False := by
  let k := fun b => bit (B.toFun (post b))
  have inj (b c : Bool → Bool) (h : k b = k c) (x : Bool) : b x = c x := by
    have e := congrArg B.invFun (distinguish _ _ h)
    rw [B.left_inv, B.left_inv] at e
    exact congrArg (fun p : SimpHom R R => p.app 0 (fun _ _ => x) (fun _ => false) 0) e
  let f := fun _ : Bool => false
  let t := fun _ : Bool => true
  have a : k f ≠ k t := fun h => Bool.false_ne_true (inj f t h false)
  have b : k f ≠ k id := fun h => Bool.false_ne_true (inj f id h true)
  have c : k id ≠ k t := fun h => Bool.false_ne_true (inj id t h false)
  revert a b c
  generalize k f = i
  generalize k t = j
  generalize k id = l
  cases i <;> cases j <;> cases l <;> simp

lemma noncart : ¬ Nonempty (CartesianStr AffinePowCat repA1) := by
  rintro ⟨a⟩
  let f : AffinePowCat.Hom (1 : Nat) (1 : Nat) := fun _ _ => false
  have h := a.right_inv f (AffinePowCat.id (1 : Nat))
  have e := congrFun (congrFun h (fun _ => false)) 0
  have d := congrFun (congrFun h (fun _ => true)) 0
  exact Bool.false_ne_true (e.symm.trans d)

end OMA.Aux_mo_207092

open OMA.S_mo_207092 OMA.Aux_mo_207092

theorem OMA.solution : type_of% @OMA.S_mo_207092.main := by
  refine ⟨?_, ?_, noncart, ⟨cart AffinePowCat Bool⟩, impossible⟩
  · intro C H
    refine ⟨adj H, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A G F α p
      exact pe fun U g => se fun n u => congrArg (p.app n) (α.naturality u g)
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
    · intro G
      exact se fun n g => G.map_id _ g
    · intro F
      exact pe fun U p => se fun n u => congrArg (p.app n) (C.comp_id u)
  · intro C H
    refine ⟨fun F => ⟨cart C (SimpEq F)⟩, fun G a F => ladj H G F a, ?_, ?_⟩
    · intro A G d a F α p
      apply pe
      intro U g
      apply Subtype.ext
      let x := liftBase H A d U g
      have h : α.app H.base x = liftBase H G a U (α.app U g) := by
        have k := α.naturality (H.toBase U) x
        unfold x liftBase at *
        rw [d.right_inv] at k
        rw [k, a.left_inv]
      exact congrArg (p.app 0) ((α.naturality (H.toBase (H.X 0)) x).trans
        (congrArg (G.map (H.toBase (H.X 0))) h))
    · intros
      rfl
