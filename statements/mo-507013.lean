import Mathlib.Init

/-!
# MathOverflow 507013: Sheafification of derived functors

Let `G : Ab → Ab` be a right exact functor, or more generally a (possibly non-additive)
functor preserving 1-sifted colimits (in particular filtered colimits). On a site `(X, τ)`
with enough points (modeled here by a topological space `X` with its open-set site and
stalks), there are two ways to obtain a derived functor on sheaves of abelian groups:

1. Extend `G` pointwise to presheaves `G^pre`, derive pointwise via a sectionwise-free
   presheaf resolution `P_• → P`, and sheafify the resulting complex `a(G^pre(P_•))`.
2. Sheafify `G^pre` to `G^sh = a ∘ G^pre`, sheafify the sectionwise-free resolution to
   `a(P_•) → a(P)`, and apply `G^sh` to obtain `G^sh(a(P_•))`.

We formalize from first principles (using only `Mathlib.Init`):
1. Abelian groups, exact sequences, chain complexes (connective `Nat`-graded and
   unbounded `Int`-graded), homology, canonical free abelian groups `FreeAb`, quotient
   abelian groups `AbQuot`, tensor products `TensorAb`, and second symmetric powers `Sym2Ab`.
2. Directed systems, constructive filtered colimits `Colim`, reduced functors `AbFunctor`,
   and filtered colimit preservation `PreservesFilteredColims`.
3. Topological spaces `TopSpace`, presheaves `PSh`, stalks `stalk`, Godement/étalé
   sheafification `sheafify`, and the sheaf gluing property `IsSheaf`.
4. Canonical functorial sectionwise-free resolutions `preFreeRes` and the unbounded
   2-term derived tensor functor `LTensorZCx`.
5. Main theorem (`OMA.S_mo_507013.main`):
   - (1) Sheafification `sheafify P` is always a sheaf, and `sheafifyUnit P` induces an
         isomorphism on every stalk `stalk P x ≅ stalk (sheafify P) x`.
   - (2) For every filtered-colimit-preserving functor `G : Ab → Ab`, every space `X`,
         and every presheaf `P : PSh X`, we have `stalk (shExt G P) x ≅ G(stalk P x)` and
         the canonical comparison `sheafifyComp G P : a(G^pre(P)) → G^sh(a(P))` is an
         isomorphism of sheaves.
   - (3) Connective derived commutation: for every filtered-colimit-preserving `G`,
         `sheafifyCompCx G (preFreeRes P)` is a degreewise isomorphism of complexes of
         sheaves between `a(G^pre(preFreeRes P))` and `G^sh(a(preFreeRes P))`, and for
         every degree `n` and point `x`,
         `stalk (sheafify (homologyPSh (preExtCx G (preFreeRes P)) n)) x ≅
          Homology (G.mapCx (stalkCx (preFreeRes P) x)) n`.
   - (4) Unbounded `Int`-graded derived commutation for right-exact additive tensor
         functors `M ⊗ -`: `tensorFunctor M` preserves all filtered colimits, for every
         2-term free resolution `R` and unbounded presheaf complex `C` the canonical
         comparison `sheafifyLTensorComp R C` is a degreewise isomorphism of sheaf
         complexes, and for every degree-0 abelian group `A` and every `n ≥ 2`,
         `ZHomology (LTensorZCx R (ZCxOfAb A)) n` is zero (global dimension 1 of `ℤ`).
   - (5) Non-additive 1-sifted-colimit-preserving witness: `sym2Functor` (`Sym²`) is
         non-additive yet preserves all filtered colimits.
   - (6) Sharpness counterexample: `countableProdFunctor` (`A ↦ (Nat → A)`) is exact and
         additive, yet fails `PreservesFilteredColims` and fails
         `IsPShIso (sheafifyComp countableProdFunctor TailSumPSh)` on `NatInfSpace`.
-/

namespace OMA.S_mo_507013

abbrev quotLift2 {α β γ : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (hb : ∀ a b₁ b₂, rb b₁ b₂ → f a b₁ = f a b₂)
    (ha : ∀ a₁ a₂ b, ra a₁ a₂ → f a₁ b = f a₂ b)
    (x : Quot ra) (y : Quot rb) : γ :=
  Quot.lift (fun a => Quot.lift (f a) (hb a) y)
    (fun a₁ a₂ h => Quot.ind (β := fun y => Quot.lift (f a₁) (hb a₁) y = Quot.lift (f a₂) (hb a₂) y)
      (fun b => ha a₁ a₂ b h) y) x

/-! ## Section 1: Abelian Groups, Homomorphisms, Free Groups, and Quotients -/

structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)

def AbHom.id (A : AbGroup) : AbHom A A where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

def AbHom.comp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_neg := fun x => by rw [f.map_neg, g.map_neg]

def AbHom.zero (A B : AbGroup) : AbHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm
  map_neg := fun _ => by
    have h := B.add_left_neg B.zero
    rw [B.add_zero] at h
    exact h.symm

def abHom_ext {A B : AbGroup} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : PLift (f = g) :=
  ⟨by cases f; cases g; have hf : _ = _ := funext h; subst hf; rfl⟩

def IsAbIso {A B : AbGroup} (f : AbHom A B) : Prop :=
  ∃ g : AbHom B A, AbHom.comp g f = AbHom.id A ∧ AbHom.comp f g = AbHom.id B

def AbIso (A B : AbGroup) : Prop :=
  ∃ f : AbHom A B, IsAbIso f

def IsZeroAb (A : AbGroup) : Prop :=
  ∀ x : A.Carrier, x = A.zero

def IsExactAt {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ a : A.Carrier, g.toFun (f.toFun a) = C.zero) ∧
  (∀ b : B.Carrier, g.toFun b = C.zero → ∃ a : A.Carrier, f.toFun a = b)

def IsShortExact {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ a₁ a₂ : A.Carrier, f.toFun a₁ = f.toFun a₂ → a₁ = a₂) ∧
  IsExactAt f g ∧
  (∀ c : C.Carrier, ∃ b : B.Carrier, g.toFun b = c)

/-- The trivial (zero) abelian group. -/
def ZeroAb : AbGroup where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- Direct sum (product) of two abelian groups. -/
def ProdAb (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add := fun x y => (A.add x.1 y.1, B.add x.2 y.2)
  neg := fun x => (A.neg x.1, B.neg x.2)
  add_assoc := fun a b c => Prod.ext (A.add_assoc a.1 b.1 c.1) (B.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (A.zero_add a.1) (B.zero_add a.2)
  add_zero := fun a => Prod.ext (A.add_zero a.1) (B.add_zero a.2)
  add_left_neg := fun a => Prod.ext (A.add_left_neg a.1) (B.add_left_neg a.2)
  add_comm := fun a b => Prod.ext (A.add_comm a.1 b.1) (B.add_comm a.2 b.2)

/-- Formal abelian group terms over a generator type `α`. -/
inductive FreeTerm (α : Type) : Type where
  | zero : FreeTerm α
  | of : α → FreeTerm α
  | add : FreeTerm α → FreeTerm α → FreeTerm α
  | neg : FreeTerm α → FreeTerm α

/-- Congruence closure of the abelian group axioms on `FreeTerm α`. -/
inductive FreeRel (α : Type) : FreeTerm α → FreeTerm α → Prop where
  | refl (x) : FreeRel α x x
  | symm {x y} : FreeRel α x y → FreeRel α y x
  | trans {x y z} : FreeRel α x y → FreeRel α y z → FreeRel α x z
  | add_congr {x₁ x₂ y₁ y₂} :
      FreeRel α x₁ x₂ → FreeRel α y₁ y₂ → FreeRel α (.add x₁ y₁) (.add x₂ y₂)
  | neg_congr {x y} : FreeRel α x y → FreeRel α (.neg x) (.neg y)
  | add_assoc (x y z) : FreeRel α (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : FreeRel α (.add .zero x) x
  | add_zero (x) : FreeRel α (.add x .zero) x
  | add_left_neg (x) : FreeRel α (.add (.neg x) x) .zero
  | add_comm (x y) : FreeRel α (.add x y) (.add y x)

/-- Constructive free abelian group on `α`. -/
def FreeAb (α : Type) : AbGroup where
  Carrier := Quot (FreeRel α)
  zero := Quot.mk _ .zero
  add := quotLift2 (fun x y => Quot.mk _ (.add x y))
    (fun _ _ _ h => Quot.sound (.add_congr (.refl _) h))
    (fun _ _ _ h => Quot.sound (.add_congr h (.refl _)))
  neg := Quot.lift (fun x => Quot.mk _ (.neg x))
    (fun _ _ h => Quot.sound (.neg_congr h))
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact Quot.sound (FreeRel.add_assoc x y z)
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (FreeRel.zero_add x)
  add_zero := fun a => by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (FreeRel.add_zero x)
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (FreeRel.add_left_neg x)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact Quot.sound (FreeRel.add_comm x y)

def freeAbOf {α : Type} (a : α) : (FreeAb α).Carrier :=
  Quot.mk _ (.of a)

def freeTermEval {α : Type} {B : AbGroup} (f : α → B.Carrier) : FreeTerm α → B.Carrier
  | .zero => B.zero
  | .of a => f a
  | .add x y => B.add (freeTermEval f x) (freeTermEval f y)
  | .neg x => B.neg (freeTermEval f x)

def freeAbLift {α : Type} {B : AbGroup} (f : α → B.Carrier) : AbHom (FreeAb α) B where
  toFun := Quot.lift (freeTermEval f) (by
    intro x y h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => dsimp only [freeTermEval]; rw [ih1, ih2]
    | neg_congr _ ih => exact congrArg B.neg ih
    | add_assoc x y z => exact B.add_assoc _ _ _
    | zero_add x => exact B.zero_add _
    | add_zero x => exact B.add_zero _
    | add_left_neg x => exact B.add_left_neg _
    | add_comm x y => exact B.add_comm _ _)
  map_zero := rfl
  map_add := fun a b => by induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y => rfl
  map_neg := fun a => by induction a using Quot.ind with | _ x => rfl

def freeAbMap {α β : Type} (f : α → β) : AbHom (FreeAb α) (FreeAb β) :=
  freeAbLift (fun a => freeAbOf (f a))

def abHom_eq_of_freeAb {α : Type} {B : AbGroup} (f g : AbHom (FreeAb α) B)
    (h : ∀ a, f.toFun (freeAbOf a) = g.toFun (freeAbOf a)) : PLift (∀ x, f.toFun x = g.toFun x) :=
  ⟨by
  intro x
  induction x using Quot.ind with | _ t =>
  induction t with
  | zero => exact f.map_zero.trans g.map_zero.symm
  | of a => exact h a
  | add s₁ s₂ ih1 ih2 =>
    let x₁ : (FreeAb α).Carrier := Quot.mk (FreeRel α) s₁
    let x₂ : (FreeAb α).Carrier := Quot.mk (FreeRel α) s₂
    change f.toFun ((FreeAb α).add x₁ x₂) = g.toFun ((FreeAb α).add x₁ x₂)
    rw [f.map_add, g.map_add, ih1, ih2]
  | neg s ih =>
    let x₁ : (FreeAb α).Carrier := Quot.mk (FreeRel α) s
    change f.toFun ((FreeAb α).neg x₁) = g.toFun ((FreeAb α).neg x₁)
    rw [f.map_neg, g.map_neg, ih]⟩

/-- Congruence closure of a relation `R` on an abelian group `G`. -/
inductive AbCong (G : AbGroup) (R : G.Carrier → G.Carrier → Prop) :
    G.Carrier → G.Carrier → Prop where
  | rel {x y} : R x y → AbCong G R x y
  | refl (x) : AbCong G R x x
  | symm {x y} : AbCong G R x y → AbCong G R y x
  | trans {x y z} : AbCong G R x y → AbCong G R y z → AbCong G R x z
  | add_congr {x₁ x₂ y₁ y₂} :
      AbCong G R x₁ x₂ → AbCong G R y₁ y₂ → AbCong G R (G.add x₁ y₁) (G.add x₂ y₂)
  | neg_congr {x y} : AbCong G R x y → AbCong G R (G.neg x) (G.neg y)

/-- Quotient of an abelian group `G` by the congruence generated by `R`. -/
def AbQuot (G : AbGroup) (R : G.Carrier → G.Carrier → Prop) : AbGroup where
  Carrier := Quot (AbCong G R)
  zero := Quot.mk _ G.zero
  add := quotLift2 (fun x y => Quot.mk _ (G.add x y))
    (fun _ _ _ h => Quot.sound (.add_congr (.refl _) h))
    (fun _ _ _ h => Quot.sound (.add_congr h (.refl _)))
  neg := Quot.lift (fun x => Quot.mk _ (G.neg x))
    (fun _ _ h => Quot.sound (.neg_congr h))
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact congrArg (Quot.mk (AbCong G R)) (G.add_assoc x y z)
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (AbCong G R)) (G.zero_add x)
  add_zero := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (AbCong G R)) (G.add_zero x)
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (AbCong G R)) (G.add_left_neg x)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk (AbCong G R)) (G.add_comm x y)

def abQuotMk (G : AbGroup) (R : G.Carrier → G.Carrier → Prop) : AbHom G (AbQuot G R) where
  toFun := Quot.mk _
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

def abQuotLift {G H : AbGroup} {R : G.Carrier → G.Carrier → Prop}
    (f : AbHom G H) (hf : ∀ x y, R x y → f.toFun x = f.toFun y) :
    AbHom (AbQuot G R) H where
  toFun := Quot.lift f.toFun (by
    intro x y h
    induction h with
    | rel hr => exact hf _ _ hr
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => rw [f.map_add, f.map_add, ih1, ih2]
    | neg_congr _ ih => rw [f.map_neg, f.map_neg, ih])
  map_zero := f.map_zero
  map_add := fun a b => by induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y => exact f.map_add x y
  map_neg := fun a => by induction a using Quot.ind with | _ x => exact f.map_neg x

/-- Kernel subgroup of an abelian group homomorphism `f : A → B`. -/
def KerAb {A B : AbGroup} (f : AbHom A B) : AbGroup where
  Carrier := { x : A.Carrier // f.toFun x = B.zero }
  zero := ⟨A.zero, f.map_zero⟩
  add := fun x y => ⟨A.add x.1 y.1, by rw [f.map_add, x.2, y.2, B.zero_add]⟩
  neg := fun x => ⟨A.neg x.1, by
    rw [f.map_neg, x.2]
    have h := B.add_left_neg B.zero
    rw [B.add_zero] at h
    exact h⟩
  add_assoc := fun a b c => Subtype.ext (A.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (A.zero_add a.1)
  add_zero := fun a => Subtype.ext (A.add_zero a.1)
  add_left_neg := fun a => Subtype.ext (A.add_left_neg a.1)
  add_comm := fun a b => Subtype.ext (A.add_comm a.1 b.1)

def kerIncl {A B : AbGroup} (f : AbHom A B) : AbHom (KerAb f) A where
  toFun := Subtype.val
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

/-- Constructive tensor product `M ⊗_ℤ A` via bilinear relations on `FreeAb (M × A)`. -/
inductive BilinRel (M A : AbGroup) :
    (FreeAb (M.Carrier × A.Carrier)).Carrier →
    (FreeAb (M.Carrier × A.Carrier)).Carrier → Prop where
  | add_left (m₁ m₂ : M.Carrier) (a : A.Carrier) :
      BilinRel M A (freeAbOf (M.add m₁ m₂, a))
        ((FreeAb _).add (freeAbOf (m₁, a)) (freeAbOf (m₂, a)))
  | add_right (m : M.Carrier) (a₁ a₂ : A.Carrier) :
      BilinRel M A (freeAbOf (m, A.add a₁ a₂))
        ((FreeAb _).add (freeAbOf (m, a₁)) (freeAbOf (m, a₂)))

def TensorAb (M A : AbGroup) : AbGroup :=
  AbQuot (FreeAb (M.Carrier × A.Carrier)) (BilinRel M A)

def tensorPure {M A : AbGroup} (m : M.Carrier) (a : A.Carrier) : (TensorAb M A).Carrier :=
  (abQuotMk _ _).toFun (freeAbOf (m, a))

def tensorMapRight (M : AbGroup) {A B : AbGroup} (f : AbHom A B) :
    AbHom (TensorAb M A) (TensorAb M B) :=
  abQuotLift (AbHom.comp (abQuotMk _ _) (freeAbMap (fun p => (p.1, f.toFun p.2)))) (by
    intro x y h
    cases h with
    | add_left m₁ m₂ a =>
      exact Quot.sound (.rel (.add_left m₁ m₂ (f.toFun a)))
    | add_right m a₁ a₂ =>
      change (abQuotMk _ _).toFun (freeAbOf (m, f.toFun (A.add a₁ a₂))) =
        (TensorAb M B).add (tensorPure m (f.toFun a₁)) (tensorPure m (f.toFun a₂))
      rw [f.map_add]
      exact Quot.sound (.rel (.add_right m (f.toFun a₁) (f.toFun a₂))))

def tensorMapLeft {M N : AbGroup} (g : AbHom M N) (A : AbGroup) :
    AbHom (TensorAb M A) (TensorAb N A) :=
  abQuotLift (AbHom.comp (abQuotMk _ _) (freeAbMap (fun p => (g.toFun p.1, p.2)))) (by
    intro x y h
    cases h with
    | add_left m₁ m₂ a =>
      change (abQuotMk _ _).toFun (freeAbOf (g.toFun (M.add m₁ m₂), a)) =
        (TensorAb N A).add (tensorPure (g.toFun m₁) a) (tensorPure (g.toFun m₂) a)
      rw [g.map_add]
      exact Quot.sound (.rel (.add_left (g.toFun m₁) (g.toFun m₂) a))
    | add_right m a₁ a₂ =>
      exact Quot.sound (.rel (.add_right (g.toFun m) a₁ a₂)))

/-- Constructive second symmetric power `Sym²(A)` of an abelian group `A`. -/
def abHom_eq_of_tensor {M A B : AbGroup} (f g : AbHom (TensorAb M A) B)
    (h : ∀ m a, f.toFun (tensorPure m a) = g.toFun (tensorPure m a)) :
    PLift (∀ x, f.toFun x = g.toFun x) :=
  ⟨by
    intro x
    induction x using Quot.ind with | _ w =>
    exact (abHom_eq_of_freeAb (AbHom.comp f (abQuotMk _ _)) (AbHom.comp g (abQuotMk _ _))
      (fun p => h p.1 p.2)).down w⟩

def tensorPure_zero_right {M A : AbGroup} (m : M.Carrier) :
    PLift (tensorPure m A.zero = (TensorAb M A).zero) :=
  ⟨by
  let T := TensorAb M A
  have h0 : tensorPure m A.zero = T.add (tensorPure m A.zero) (tensorPure m A.zero) := by
    have hr := Quot.sound (AbCong.rel (BilinRel.add_right m A.zero A.zero))
    rw [A.zero_add] at hr
    exact hr
  have h1 := congrArg (T.add (T.neg (tensorPure m A.zero))) h0
  rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h1
  exact h1.symm⟩

inductive Sym2Rel (A : AbGroup) :
    (FreeAb (A.Carrier × A.Carrier)).Carrier →
    (FreeAb (A.Carrier × A.Carrier)).Carrier → Prop where
  | add_left (a₁ a₂ b : A.Carrier) :
      Sym2Rel A (freeAbOf (A.add a₁ a₂, b))
        ((FreeAb _).add (freeAbOf (a₁, b)) (freeAbOf (a₂, b)))
  | add_right (a b₁ b₂ : A.Carrier) :
      Sym2Rel A (freeAbOf (a, A.add b₁ b₂))
        ((FreeAb _).add (freeAbOf (a, b₁)) (freeAbOf (a, b₂)))
  | swap (a b : A.Carrier) :
      Sym2Rel A (freeAbOf (a, b)) (freeAbOf (b, a))

def Sym2Ab (A : AbGroup) : AbGroup :=
  AbQuot (FreeAb (A.Carrier × A.Carrier)) (Sym2Rel A)

def sym2Pure {A : AbGroup} (a b : A.Carrier) : (Sym2Ab A).Carrier :=
  (abQuotMk (FreeAb (A.Carrier × A.Carrier)) (Sym2Rel A)).toFun (freeAbOf (a, b))

def sym2Map {A B : AbGroup} (f : AbHom A B) : AbHom (Sym2Ab A) (Sym2Ab B) :=
  abQuotLift (AbHom.comp (abQuotMk _ _) (freeAbMap (fun p => (f.toFun p.1, f.toFun p.2)))) (by
    intro x y h
    cases h with
    | add_left a₁ a₂ b =>
      change (abQuotMk _ _).toFun (freeAbOf (f.toFun (A.add a₁ a₂), f.toFun b)) = _
      rw [f.map_add]
      exact Quot.sound (.rel (.add_left (f.toFun a₁) (f.toFun a₂) (f.toFun b)))
    | add_right a b₁ b₂ =>
      change (abQuotMk _ _).toFun (freeAbOf (f.toFun a, f.toFun (A.add b₁ b₂))) = _
      rw [f.map_add]
      exact Quot.sound (.rel (.add_right (f.toFun a) (f.toFun b₁) (f.toFun b₂)))
    | swap a b =>
      exact Quot.sound (.rel (.swap (f.toFun a) (f.toFun b))))

/-- Countable product `∏_{k : Nat} A` of an abelian group `A`. -/
def CountableProdAb (A : AbGroup) : AbGroup where
  Carrier := Nat → A.Carrier
  zero := fun _ => A.zero
  add := fun f g n => A.add (f n) (g n)
  neg := fun f n => A.neg (f n)
  add_assoc := fun a b c => funext (fun n => A.add_assoc (a n) (b n) (c n))
  zero_add := fun a => funext (fun n => A.zero_add (a n))
  add_zero := fun a => funext (fun n => A.add_zero (a n))
  add_left_neg := fun a => funext (fun n => A.add_left_neg (a n))
  add_comm := fun a b => funext (fun n => A.add_comm (a n) (b n))

def abHom_eq_of_sym2 {A B : AbGroup} (f g : AbHom (Sym2Ab A) B)
    (h : ∀ a b, f.toFun (sym2Pure a b) = g.toFun (sym2Pure a b)) :
    PLift (∀ x, f.toFun x = g.toFun x) :=
  ⟨by
    intro x
    induction x using Quot.ind with | _ w =>
    exact (abHom_eq_of_freeAb (AbHom.comp f (abQuotMk _ _)) (AbHom.comp g (abQuotMk _ _))
      (fun p => h p.1 p.2)).down w⟩

/-! ## Section 2: Chain Complexes (Connective and Unbounded) and Homology -/

/-- Connective (`Nat`-graded) homological chain complex of abelian groups. -/
structure ChainCx where
  obj : Nat → AbGroup
  d : ∀ n : Nat, AbHom (obj (n + 1)) (obj n)
  d_comp_d : ∀ (n : Nat) (x : (obj (n + 2)).Carrier),
    (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero

/-- Cycle subgroup `Z_n(C)`. -/
def Cycles (C : ChainCx) : Nat → AbGroup
  | 0 => C.obj 0
  | n + 1 => KerAb (C.d n)

def cycleIncl (C : ChainCx) : ∀ n, AbHom (Cycles C n) (C.obj n)
  | 0 => AbHom.id (C.obj 0)
  | n + 1 => kerIncl (C.d n)

/-- Boundary relation on `Cycles C n`. -/
def BoundaryRel (C : ChainCx) (n : Nat) (z₁ z₂ : (Cycles C n).Carrier) : Prop :=
  ∃ w : (C.obj (n + 1)).Carrier,
    (cycleIncl C n).toFun z₁ = (C.obj n).add ((cycleIncl C n).toFun z₂) ((C.d n).toFun w)

/-- Homology group `H_n(C) = Z_n(C) / B_n(C)`. -/
def Homology (C : ChainCx) (n : Nat) : AbGroup :=
  AbQuot (Cycles C n) (BoundaryRel C n)

/-- Unbounded (`Int`-graded) homological chain complex of abelian groups. -/
structure ZChainCx where
  obj : Int → AbGroup
  d : ∀ n : Int, AbHom (obj n) (obj (n - 1))
  d_comp_d : ∀ (n : Int) (x : (obj n).Carrier),
    (d (n - 1)).toFun ((d n).toFun x) = (obj (n - 1 - 1)).zero

def ZCycles (C : ZChainCx) (n : Int) : AbGroup :=
  KerAb (C.d n)

def ZBoundaryRel (C : ZChainCx) (n : Int) (z₁ z₂ : (ZCycles C n).Carrier) : Prop :=
  ∃ w : (C.obj (n + 1)).Carrier,
    z₁.1 = (C.obj n).add z₂.1 (Int.add_sub_cancel n 1 ▸ (C.d (n + 1)).toFun w)

def ZHomology (C : ZChainCx) (n : Int) : AbGroup :=
  AbQuot (ZCycles C n) (ZBoundaryRel C n)

/-- A 2-term free resolution `F₁ → F₀` of an abelian group (global dimension 1 of `ℤ`). -/
structure TwoTermFreeRes where
  I0 : Type
  I1 : Type
  diff : AbHom (FreeAb I1) (FreeAb I0)

/-- Total complex of `(FreeAb I₁ → FreeAb I₀) ⊗ C_•` on any unbounded `ZChainCx`. -/
def LTensorZCx (R : TwoTermFreeRes) (C : ZChainCx) : ZChainCx where
  obj := fun n =>
    ProdAb (TensorAb (FreeAb R.I0) (C.obj n)) (TensorAb (FreeAb R.I1) (C.obj (n - 1)))
  d := fun n =>
    { toFun := fun p =>
        let t1 := (tensorMapRight (FreeAb R.I0) (C.d n)).toFun p.1
        let t2 := (tensorMapLeft R.diff (C.obj (n - 1))).toFun p.2
        let s2 := (tensorMapRight (FreeAb R.I1) (C.d (n - 1))).toFun p.2
        ((TensorAb (FreeAb R.I0) (C.obj (n - 1))).add t1 t2,
         (TensorAb (FreeAb R.I1) (C.obj (n - 1 - 1))).neg s2)
      map_zero := by
        apply Prod.ext
        · dsimp only [ProdAb]
          rw [(tensorMapRight (FreeAb R.I0) (C.d n)).map_zero,
              (tensorMapLeft R.diff (C.obj (n - 1))).map_zero,
              (TensorAb (FreeAb R.I0) (C.obj (n - 1))).zero_add]
        · dsimp only [ProdAb]
          rw [(tensorMapRight (FreeAb R.I1) (C.d (n - 1))).map_zero]
          have h := (TensorAb (FreeAb R.I1) (C.obj (n - 1 - 1))).add_left_neg
            (TensorAb (FreeAb R.I1) (C.obj (n - 1 - 1))).zero
          rw [(TensorAb (FreeAb R.I1) (C.obj (n - 1 - 1))).add_zero] at h
          exact h
      map_add := fun x y => by
        dsimp only [ProdAb]
        simp only [AbHom.map_add]
        apply Prod.ext
        · let T := TensorAb (FreeAb R.I0) (C.obj (n - 1))
          rw [T.add_assoc, ← T.add_assoc _ ((tensorMapLeft R.diff (C.obj (n - 1))).toFun _),
              T.add_comm ((tensorMapRight (FreeAb R.I0) (C.d n)).toFun y.1),
              T.add_assoc, ← T.add_assoc]
        · let S := TensorAb (FreeAb R.I1) (C.obj (n - 1 - 1))
          have hneg : ∀ u v : S.Carrier, S.neg (S.add u v) = S.add (S.neg u) (S.neg v) := by
            intro u v
            have h1 : S.add (S.add (S.neg (S.add u v)) (S.add u v)) (S.add (S.neg u) (S.neg v)) =
                S.add (S.neg u) (S.neg v) := by
              rw [S.add_left_neg, S.zero_add]
            have h2 : S.add (S.add u v) (S.add (S.neg u) (S.neg v)) = S.zero := by
              rw [S.add_assoc, ← S.add_assoc v, S.add_comm v (S.neg u), S.add_assoc (S.neg u),
                  S.add_comm v (S.neg v), S.add_left_neg, S.add_zero, S.add_comm, S.add_left_neg]
            rw [S.add_assoc, h2, S.add_zero] at h1
            exact h1
          exact hneg _ _
      map_neg := fun x => by
        dsimp only [ProdAb]
        simp only [AbHom.map_neg]
        apply Prod.ext
        · let T := TensorAb (FreeAb R.I0) (C.obj (n - 1))
          have hneg : ∀ u v : T.Carrier, T.add (T.neg u) (T.neg v) = T.neg (T.add u v) := by
            intro u v
            have h1 : T.add (T.add (T.neg (T.add u v)) (T.add u v)) (T.add (T.neg u) (T.neg v)) =
                T.add (T.neg u) (T.neg v) := by
              rw [T.add_left_neg, T.zero_add]
            have h2 : T.add (T.add u v) (T.add (T.neg u) (T.neg v)) = T.zero := by
              rw [T.add_assoc, ← T.add_assoc v, T.add_comm v (T.neg u), T.add_assoc (T.neg u),
                  T.add_comm v (T.neg v), T.add_left_neg, T.add_zero, T.add_comm, T.add_left_neg]
            rw [T.add_assoc, h2, T.add_zero] at h1
            exact h1.symm
          exact hneg _ _
        · rfl }
  d_comp_d := fun n x => by
    have hdd_tensor : ∀ (M : AbGroup) (k : Int) (a : (TensorAb M (C.obj k)).Carrier),
        (tensorMapRight M (C.d (k - 1))).toFun ((tensorMapRight M (C.d k)).toFun a) =
        (TensorAb M (C.obj (k - 1 - 1))).zero := fun M k a =>
      (abHom_eq_of_tensor
        (AbHom.comp (tensorMapRight M (C.d (k - 1))) (tensorMapRight M (C.d k)))
        (AbHom.zero _ _)
        (fun m c => by
          change tensorPure m ((C.d (k - 1)).toFun ((C.d k).toFun c)) = _
          rw [C.d_comp_d k c]
          exact (tensorPure_zero_right m).down)).down a
    have hcomm : ∀ (b : (TensorAb (FreeAb R.I1) (C.obj (n - 1))).Carrier),
        (tensorMapRight (FreeAb R.I0) (C.d (n - 1))).toFun
          ((tensorMapLeft R.diff (C.obj (n - 1))).toFun b) =
        (tensorMapLeft R.diff (C.obj (n - 1 - 1))).toFun
          ((tensorMapRight (FreeAb R.I1) (C.d (n - 1))).toFun b) := fun b =>
      (abHom_eq_of_tensor
        (AbHom.comp (tensorMapRight (FreeAb R.I0) (C.d (n - 1))) (tensorMapLeft R.diff (C.obj (n - 1))))
        (AbHom.comp (tensorMapLeft R.diff (C.obj (n - 1 - 1))) (tensorMapRight (FreeAb R.I1) (C.d (n - 1))))
        (fun _ _ => rfl)).down b
    apply Prod.ext
    · dsimp only [ProdAb]
      rw [(tensorMapRight (FreeAb R.I0) (C.d (n - 1))).map_add,
          hdd_tensor (FreeAb R.I0) n x.1,
          (TensorAb (FreeAb R.I0) (C.obj (n - 1 - 1))).zero_add,
          (tensorMapLeft R.diff (C.obj (n - 1 - 1))).map_neg,
          hcomm x.2,
          (TensorAb (FreeAb R.I0) (C.obj (n - 1 - 1))).add_comm,
          (TensorAb (FreeAb R.I0) (C.obj (n - 1 - 1))).add_left_neg]
    · dsimp only [ProdAb]
      rw [(tensorMapRight (FreeAb R.I1) (C.d (n - 1 - 1))).map_neg,
          hdd_tensor (FreeAb R.I1) (n - 1) x.2]
      let S := TensorAb (FreeAb R.I1) (C.obj (n - 1 - 1 - 1))
      have hz0 : S.neg S.zero = S.zero := by
        have h := S.add_left_neg S.zero
        rw [S.add_zero] at h
        exact h
      rw [hz0, hz0]

/-- Degree-0 unbounded complex concentrated at an abelian group `A`. -/
def ZCxOfAb (A : AbGroup) : ZChainCx where
  obj := fun n => if n = 0 then A else ZeroAb
  d := fun _ => AbHom.zero _ _
  d_comp_d := fun _ _ => rfl

/-! ## Section 3: Directed Systems, Filtered Colimits, and Reduced Functors `Ab → Ab` -/

/-- A directed system of abelian groups with explicit upper bounds (`join`). -/
structure DirSystem where
  Idx : Type
  i0 : Idx
  le : Idx → Idx → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  join : Idx → Idx → Idx
  le_join_left : ∀ i j, le i (join i j)
  le_join_right : ∀ i j, le j (join i j)
  obj : Idx → AbGroup
  map : ∀ {i j}, le i j → AbHom (obj i) (obj j)
  map_id : ∀ i x, (map (le_refl i)).toFun x = x
  map_comp : ∀ {i j k} (h1 : le i j) (h2 : le j k) (x : (obj i).Carrier),
    (map (le_trans h1 h2)).toFun x = (map h2).toFun ((map h1).toFun x)

/-- Equivalence relation defining the filtered colimit of a directed system. -/
def ColimRel (D : DirSystem) (p q : Σ i : D.Idx, (D.obj i).Carrier) : Prop :=
  ∃ (k : D.Idx) (h1 : D.le p.1 k) (h2 : D.le q.1 k),
    (D.map h1).toFun p.2 = (D.map h2).toFun q.2

/-- Constructive filtered colimit of a directed system of abelian groups. -/
def Colim (D : DirSystem) : AbGroup where
  Carrier := Quot (ColimRel D)
  zero := Quot.mk _ ⟨D.i0, (D.obj D.i0).zero⟩
  add := quotLift2
    (fun p q =>
      let k := D.join p.1 q.1
      Quot.mk _ ⟨k, (D.obj k).add
        ((D.map (D.le_join_left p.1 q.1)).toFun p.2)
        ((D.map (D.le_join_right p.1 q.1)).toFun q.2)⟩)
    (fun p q₁ q₂ ⟨k, h1, h2, hq⟩ => by
      apply Quot.sound
      let m := D.join (D.join p.1 q₁.1) (D.join (D.join p.1 q₂.1) k)
      have hm1 : D.le (D.join p.1 q₁.1) m := D.le_join_left _ _
      have hm2 : D.le (D.join p.1 q₂.1) m :=
        D.le_trans (D.le_join_left _ _) (D.le_join_right _ _)
      have hmk : D.le k m := D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)
      refine ⟨m, hm1, hm2, ?_⟩
      dsimp only
      rw [(D.map hm1).map_add, (D.map hm2).map_add,
          ← D.map_comp, ← D.map_comp, ← D.map_comp, ← D.map_comp]
      congr 1
      have hq' := congrArg (D.map hmk).toFun hq
      rw [← D.map_comp, ← D.map_comp] at hq'
      exact hq')
    (fun p₁ p₂ q ⟨k, h1, h2, hp⟩ => by
      apply Quot.sound
      let m := D.join (D.join p₁.1 q.1) (D.join (D.join p₂.1 q.1) k)
      have hm1 : D.le (D.join p₁.1 q.1) m := D.le_join_left _ _
      have hm2 : D.le (D.join p₂.1 q.1) m :=
        D.le_trans (D.le_join_left _ _) (D.le_join_right _ _)
      have hmk : D.le k m := D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)
      refine ⟨m, hm1, hm2, ?_⟩
      dsimp only
      rw [(D.map hm1).map_add, (D.map hm2).map_add,
          ← D.map_comp, ← D.map_comp, ← D.map_comp, ← D.map_comp]
      have hp' := congrArg (D.map hmk).toFun hp
      rw [← D.map_comp, ← D.map_comp] at hp'
      rw [hp'])
  neg := Quot.lift
    (fun p => Quot.mk _ ⟨p.1, (D.obj p.1).neg p.2⟩)
    (fun p q ⟨k, h1, h2, h⟩ => by
      apply Quot.sound
      refine ⟨k, h1, h2, ?_⟩
      rw [(D.map h1).map_neg, (D.map h2).map_neg, h])
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ r =>
    apply Quot.sound
    let k1 := D.join (D.join p.1 q.1) r.1
    let k2 := D.join p.1 (D.join q.1 r.1)
    let m := D.join k1 k2
    have hm1 : D.le k1 m := D.le_join_left k1 k2
    have hm2 : D.le k2 m := D.le_join_right k1 k2
    refine ⟨m, hm1, hm2, ?_⟩
    dsimp only
    simp only [AbHom.map_add, ← D.map_comp]
    exact (D.obj m).add_assoc _ _ _
  zero_add := fun a => by
    induction a using Quot.ind with | _ p =>
    apply Quot.sound
    refine ⟨D.join D.i0 p.1, D.le_refl _, D.le_join_right D.i0 p.1, ?_⟩
    dsimp only
    rw [D.map_id, (D.map (D.le_join_left D.i0 p.1)).map_zero, (D.obj _).zero_add]
  add_zero := fun a => by
    induction a using Quot.ind with | _ p =>
    apply Quot.sound
    refine ⟨D.join p.1 D.i0, D.le_refl _, D.le_join_left p.1 D.i0, ?_⟩
    dsimp only
    rw [D.map_id, (D.map (D.le_join_right p.1 D.i0)).map_zero, (D.obj _).add_zero]
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ p =>
    apply Quot.sound
    let k := D.join (D.join p.1 p.1) D.i0
    refine ⟨k, D.le_join_left _ _, D.le_join_right _ _, ?_⟩
    dsimp only
    rw [(D.map (D.le_join_left _ _)).map_add, (D.map (D.le_join_right _ _)).map_zero,
        ← D.map_comp, ← D.map_comp, (D.map _).map_neg]
    exact (D.obj k).add_left_neg _
  add_comm := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    apply Quot.sound
    let m := D.join (D.join p.1 q.1) (D.join q.1 p.1)
    refine ⟨m, D.le_join_left _ _, D.le_join_right _ _, ?_⟩
    dsimp only
    rw [(D.map (D.le_join_left _ _)).map_add, (D.map (D.le_join_right _ _)).map_add,
        ← D.map_comp, ← D.map_comp, ← D.map_comp, ← D.map_comp]
    exact (D.obj m).add_comm _ _

def colimIn (D : DirSystem) (i : D.Idx) : AbHom (D.obj i) (Colim D) where
  toFun := fun x => Quot.mk _ ⟨i, x⟩
  map_zero := Quot.sound ⟨D.join i D.i0, D.le_join_left _ _, D.le_join_right _ _, by
    rw [(D.map _).map_zero, (D.map _).map_zero]⟩
  map_add := fun x y => Quot.sound ⟨D.join i i, D.le_join_left i i, D.le_refl _, by
    rw [(D.map _).map_add, D.map_id]⟩
  map_neg := fun _ => rfl

/-- A reduced (not necessarily additive) functor `Ab → Ab`. -/
structure AbFunctor where
  obj : AbGroup → AbGroup
  map : ∀ {A B : AbGroup}, AbHom A B → AbHom (obj A) (obj B)
  map_id : ∀ (A : AbGroup) (x : (obj A).Carrier), (map (AbHom.id A)).toFun x = x
  map_comp : ∀ {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) (x : (obj A).Carrier),
    (map (AbHom.comp g f)).toFun x = (map g).toFun ((map f).toFun x)
  map_zero_hom : ∀ (A B : AbGroup) (x : (obj A).Carrier),
    (map (AbHom.zero A B)).toFun x = (obj B).zero

def AbFunctor.mapDirSystem (F : AbFunctor) (D : DirSystem) : DirSystem where
  Idx := D.Idx
  i0 := D.i0
  le := D.le
  le_refl := D.le_refl
  le_trans := D.le_trans
  join := D.join
  le_join_left := D.le_join_left
  le_join_right := D.le_join_right
  obj := fun i => F.obj (D.obj i)
  map := fun h => F.map (D.map h)
  map_id := fun i x => by
    have h : D.map (D.le_refl i) = AbHom.id (D.obj i) := by
      cases hm : D.map (D.le_refl i) with
      | mk f hz ha hn =>
        have hf : f = fun y => y := funext (fun y => by
          have := D.map_id i y; rw [hm] at this; exact this)
        subst hf; rfl
    rw [h]
    exact F.map_id _ x
  map_comp := fun h1 h2 x => by
    have h : D.map (D.le_trans h1 h2) = AbHom.comp (D.map h2) (D.map h1) :=
      (abHom_ext (fun y => D.map_comp h1 h2 y)).down
    rw [h]
    exact F.map_comp _ _ x

def colimComp (F : AbFunctor) (D : DirSystem) :
    AbHom (Colim (F.mapDirSystem D)) (F.obj (Colim D)) where
  toFun := Quot.lift (fun p => (F.map (colimIn D p.1)).toFun p.2) (by
    intro p q ⟨k, h1, h2, h⟩
    have hc1 : AbHom.comp (colimIn D k) (D.map h1) = colimIn D p.1 := by
      cases hc : AbHom.comp (colimIn D k) (D.map h1) with
      | mk f _ _ _ =>
        cases hi : colimIn D p.1 with
        | mk g _ _ _ =>
          have hf : f = g := funext (fun y => by
            have e1 : f y = (colimIn D k).toFun ((D.map h1).toFun y) :=
              (congrArg (fun m => m.toFun y) hc).symm
            have e2 : g y = (colimIn D p.1).toFun y :=
              (congrArg (fun m => m.toFun y) hi).symm
            rw [e1, e2]
            exact Quot.sound ⟨k, D.le_refl k, h1, D.map_id k _⟩)
          subst hf; rfl
    have hc2 : AbHom.comp (colimIn D k) (D.map h2) = colimIn D q.1 := by
      cases hc : AbHom.comp (colimIn D k) (D.map h2) with
      | mk f _ _ _ =>
        cases hi : colimIn D q.1 with
        | mk g _ _ _ =>
          have hf : f = g := funext (fun y => by
            have e1 : f y = (colimIn D k).toFun ((D.map h2).toFun y) :=
              (congrArg (fun m => m.toFun y) hc).symm
            have e2 : g y = (colimIn D q.1).toFun y :=
              (congrArg (fun m => m.toFun y) hi).symm
            rw [e1, e2]
            exact Quot.sound ⟨k, D.le_refl k, h2, D.map_id k _⟩)
          subst hf; rfl
    rw [← hc1, ← hc2]
    rw [F.map_comp (colimIn D k) (D.map h1) p.2, F.map_comp (colimIn D k) (D.map h2) q.2]
    exact congrArg (F.map (colimIn D k)).toFun h)
  map_zero := (F.map (colimIn D D.i0)).map_zero
  map_add := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    change (F.map (colimIn D (D.join p.1 q.1))).toFun
      ((F.obj (D.obj (D.join p.1 q.1))).add
        ((F.map (D.map (D.le_join_left p.1 q.1))).toFun p.2)
        ((F.map (D.map (D.le_join_right p.1 q.1))).toFun q.2)) = _
    rw [(F.map (colimIn D (D.join p.1 q.1))).map_add,
        ← F.map_comp (colimIn D (D.join p.1 q.1)) (D.map (D.le_join_left p.1 q.1)) p.2,
        ← F.map_comp (colimIn D (D.join p.1 q.1)) (D.map (D.le_join_right p.1 q.1)) q.2]
    have h1 : AbHom.comp (colimIn D (D.join p.1 q.1)) (D.map (D.le_join_left p.1 q.1)) =
        colimIn D p.1 := (abHom_ext (fun y =>
      Quot.sound ⟨D.join p.1 q.1, D.le_refl _, D.le_join_left p.1 q.1, D.map_id _ _⟩)).down
    have h2 : AbHom.comp (colimIn D (D.join p.1 q.1)) (D.map (D.le_join_right p.1 q.1)) =
        colimIn D q.1 := (abHom_ext (fun y =>
      Quot.sound ⟨D.join p.1 q.1, D.le_refl _, D.le_join_right p.1 q.1, D.map_id _ _⟩)).down
    rw [h1, h2]
  map_neg := fun a => by
    induction a using Quot.ind with | _ p =>
    exact (F.map (colimIn D p.1)).map_neg p.2

def PreservesFilteredColims (F : AbFunctor) : Prop :=
  ∀ D : DirSystem, IsAbIso (colimComp F D)

def IsAdditiveFunctor (F : AbFunctor) : Prop :=
  ∀ (A B : AbGroup),
    AbIso (F.obj (ProdAb A B)) (ProdAb (F.obj A) (F.obj B))

def IsExactFunctor (F : AbFunctor) : Prop :=
  ∀ {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C),
    IsShortExact f g → IsShortExact (F.map f) (F.map g)

def AbFunctor.mapCx (F : AbFunctor) (C : ChainCx) : ChainCx where
  obj := fun n => F.obj (C.obj n)
  d := fun n => F.map (C.d n)
  d_comp_d := fun n x => by
    rw [← F.map_comp]
    have hz : AbHom.comp (C.d n) (C.d (n + 1)) = AbHom.zero (C.obj (n + 2)) (C.obj n) := by
      cases hc : AbHom.comp (C.d n) (C.d (n + 1)) with
      | mk f _ _ _ =>
        cases h0 : AbHom.zero (C.obj (n + 2)) (C.obj n) with
        | mk g _ _ _ =>
          have hf : f = g := funext (fun y => by
            have e1 : f y = (C.d n).toFun ((C.d (n + 1)).toFun y) :=
              (congrArg (fun m => m.toFun y) hc).symm
            have e2 : g y = (C.obj n).zero :=
              (congrArg (fun m => m.toFun y) h0).symm
            rw [e1, e2]
            exact C.d_comp_d n y)
          subst hf; rfl
    rw [hz]
    exact F.map_zero_hom _ _ x

/-- Tensor functor `M ⊗_ℤ - : Ab → Ab`. -/
def tensorFunctor (M : AbGroup) : AbFunctor where
  obj := TensorAb M
  map := tensorMapRight M
  map_id := fun A x => (abHom_eq_of_tensor (tensorMapRight M (AbHom.id A)) (AbHom.id _)
    (fun _ _ => rfl)).down x
  map_comp := fun g f x => (abHom_eq_of_tensor (tensorMapRight M (AbHom.comp g f))
    (AbHom.comp (tensorMapRight M g) (tensorMapRight M f)) (fun _ _ => rfl)).down x
  map_zero_hom := fun A B x => (abHom_eq_of_tensor (tensorMapRight M (AbHom.zero A B))
    (AbHom.zero _ _) (fun m _ => (tensorPure_zero_right m).down)).down x

/-- Second symmetric power functor `Sym² : Ab → Ab` (non-additive, preserves filtered colimits). -/
def sym2Functor : AbFunctor where
  obj := Sym2Ab
  map := sym2Map
  map_id := fun A x => (abHom_eq_of_sym2 (sym2Map (AbHom.id A)) (AbHom.id _)
    (fun _ _ => rfl)).down x
  map_comp := fun g f x => (abHom_eq_of_sym2 (sym2Map (AbHom.comp g f))
    (AbHom.comp (sym2Map g) (sym2Map f)) (fun _ _ => rfl)).down x
  map_zero_hom := fun A B x => (abHom_eq_of_sym2 (sym2Map (AbHom.zero A B)) (AbHom.zero _ _)
    (fun _ _ => by
      let S := Sym2Ab B
      have h0 : sym2Pure B.zero B.zero = S.add (sym2Pure B.zero B.zero) (sym2Pure B.zero B.zero) := by
        have hr := Quot.sound (AbCong.rel (Sym2Rel.add_left B.zero B.zero B.zero))
        rw [B.zero_add] at hr
        exact hr
      have h1 := congrArg (S.add (S.neg (sym2Pure B.zero B.zero))) h0
      rw [S.add_left_neg, ← S.add_assoc, S.add_left_neg, S.zero_add] at h1
      exact h1.symm)).down x

/-- Countable product functor `A ↦ (Nat → A)` (exact and additive, fails filtered colimits). -/
def countableProdFunctor : AbFunctor where
  obj := CountableProdAb
  map := fun f =>
    { toFun := fun s n => f.toFun (s n)
      map_zero := funext (fun _ => f.map_zero)
      map_add := fun s t => funext (fun n => f.map_add (s n) (t n))
      map_neg := fun s => funext (fun n => f.map_neg (s n)) }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl
  map_zero_hom := fun _ _ _ => rfl

/-! ## Section 4: Topological Spaces, Presheaves, Stalks, and Sheafification -/

/-- A topological space represented by its points and open sets closed under top and finite intersections. -/
structure TopSpace where
  Pt : Type
  Open : Type
  mem : Pt → Open → Prop
  top : Open
  inter : Open → Open → Open
  mem_top : ∀ x, mem x top
  mem_inter : ∀ x U V, mem x (inter U V) ↔ mem x U ∧ mem x V

def TopSpace.le (X : TopSpace) (V U : X.Open) : Prop :=
  ∀ x : X.Pt, X.mem x V → X.mem x U

/-- A presheaf of abelian groups on `X`. -/
structure PSh (X : TopSpace) where
  sec : X.Open → AbGroup
  res : ∀ {U V : X.Open}, X.le V U → AbHom (sec U) (sec V)
  res_id : ∀ (U : X.Open) (x : (sec U).Carrier), (res (fun _ h => h)).toFun x = x
  res_comp : ∀ {U V W : X.Open} (hVU : X.le V U) (hWV : X.le W V) (x : (sec U).Carrier),
    (res (fun p hp => hVU p (hWV p hp))).toFun x = (res hWV).toFun ((res hVU).toFun x)

structure PShHom {X : TopSpace} (P Q : PSh X) where
  app : ∀ U : X.Open, AbHom (P.sec U) (Q.sec U)
  nat : ∀ {U V : X.Open} (h : X.le V U) (x : (P.sec U).Carrier),
    (Q.res h).toFun ((app U).toFun x) = (app V).toFun ((P.res h).toFun x)

def IsPShIso {X : TopSpace} {P Q : PSh X} (f : PShHom P Q) : Prop :=
  ∀ U : X.Open, IsAbIso (f.app U)

/-- Directed system of open neighborhoods of a point `x ∈ X`. -/
def nbhdDirSystem {X : TopSpace} (P : PSh X) (x : X.Pt) : DirSystem where
  Idx := { U : X.Open // X.mem x U }
  i0 := ⟨X.top, X.mem_top x⟩
  le := fun U V => X.le V.1 U.1
  le_refl := fun _ _ h => h
  le_trans := fun h1 h2 p hp => h1 p (h2 p hp)
  join := fun U V => ⟨X.inter U.1 V.1, (X.mem_inter x U.1 V.1).2 ⟨U.2, V.2⟩⟩
  le_join_left := fun U V p hp => ((X.mem_inter p U.1 V.1).1 hp).1
  le_join_right := fun U V p hp => ((X.mem_inter p U.1 V.1).1 hp).2
  obj := fun U => P.sec U.1
  map := fun h => P.res h
  map_id := fun U s => P.res_id U.1 s
  map_comp := fun h1 h2 s => P.res_comp h1 h2 s

/-- Stalk `P_x = colim_{x ∈ U} P(U)` of a presheaf `P` at `x ∈ X`. -/
def stalk {X : TopSpace} (P : PSh X) (x : X.Pt) : AbGroup :=
  Colim (nbhdDirSystem P x)

def stalkIn {X : TopSpace} (P : PSh X) (x : X.Pt) (U : X.Open) (hx : X.mem x U) :
    AbHom (P.sec U) (stalk P x) :=
  colimIn (nbhdDirSystem P x) ⟨U, hx⟩

def stalkMap {X : TopSpace} {P Q : PSh X} (f : PShHom P Q) (x : X.Pt) :
    AbHom (stalk P x) (stalk Q x) where
  toFun := Quot.lift (fun p => (stalkIn Q x p.1.1 p.1.2).toFun ((f.app p.1.1).toFun p.2)) (by
    intro p q ⟨W, h1, h2, h⟩
    apply Quot.sound
    refine ⟨W, h1, h2, ?_⟩
    dsimp only [nbhdDirSystem] at h ⊢
    rw [f.nat h1, f.nat h2, h])
  map_zero := by
    change (stalkIn Q x X.top (X.mem_top x)).toFun ((f.app X.top).toFun (P.sec X.top).zero) = _
    rw [(f.app X.top).map_zero]
    rfl
  map_add := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    rcases p with ⟨⟨U₁, hU₁⟩, s₁⟩
    rcases q with ⟨⟨U₂, hU₂⟩, s₂⟩
    apply Quot.sound
    let W : { U : X.Open // X.mem x U } :=
      ⟨X.inter U₁ U₂, (X.mem_inter x U₁ U₂).2 ⟨hU₁, hU₂⟩⟩
    have h1 : X.le W.1 U₁ := fun y hy => ((X.mem_inter y U₁ U₂).1 hy).1
    have h2 : X.le W.1 U₂ := fun y hy => ((X.mem_inter y U₁ U₂).1 hy).2
    refine ⟨W, fun _ h => h, fun _ h => h, ?_⟩
    dsimp only [nbhdDirSystem]
    rw [Q.res_id, Q.res_id, (f.app W.1).map_add, f.nat h1 s₁, f.nat h2 s₂]
  map_neg := fun a => by
    induction a using Quot.ind with | _ p =>
    rcases p with ⟨⟨U₁, hU₁⟩, s₁⟩
    exact congrArg (fun v => Quot.mk (ColimRel (nbhdDirSystem Q x)) ⟨⟨U₁, hU₁⟩, v⟩)
      ((f.app U₁).map_neg s₁)

def stalkIn_res {X : TopSpace} (P : PSh X) {U V : X.Open} (hVU : X.le V U)
    (x : X.Pt) (hxV : X.mem x V) (t : (P.sec U).Carrier) :
    PLift ((stalkIn P x U (hVU x hxV)).toFun t = (stalkIn P x V hxV).toFun ((P.res hVU).toFun t)) :=
  ⟨Quot.sound ⟨⟨V, hxV⟩, hVU, fun _ h => h, (P.res_id V _).symm⟩⟩

/-- Local presheaf-representability condition defining Godement/étalé sheafification. -/
def IsLocallyRepresented {X : TopSpace} (P : PSh X) (U : X.Open)
    (s : ∀ (x : X.Pt), X.mem x U → (stalk P x).Carrier) : Prop :=
  ∀ (x : X.Pt) (_ : X.mem x U),
    ∃ (V : X.Open) (hVU : X.le V U) (_ : X.mem x V) (t : (P.sec V).Carrier),
      ∀ (y : X.Pt) (hyV : X.mem y V),
        s y (hVU y hyV) = (stalkIn P y V hyV).toFun t

/-- Carrier type of sections of the Godement/étalé sheafification `a(P)(U)`. -/
def SheafifySec {X : TopSpace} (P : PSh X) (U : X.Open) : Type :=
  { s : ∀ x, X.mem x U → (stalk P x).Carrier // IsLocallyRepresented P U s }

def sheafifyZero {X : TopSpace} (P : PSh X) (U : X.Open) : SheafifySec P U :=
  ⟨fun x _ => (stalk P x).zero, fun _ hx =>
    ⟨U, fun _ h => h, hx, (P.sec U).zero, fun y hy => ((stalkIn P y U hy).map_zero).symm⟩⟩

def sheafifyAdd {X : TopSpace} (P : PSh X) (U : X.Open)
    (s₁ s₂ : SheafifySec P U) : SheafifySec P U :=
  ⟨fun x hx => (stalk P x).add (s₁.1 x hx) (s₂.1 x hx), fun x hx => by
    rcases s₁.2 x hx with ⟨V₁, hV₁U, hxV₁, t₁, ht₁⟩
    rcases s₂.2 x hx with ⟨V₂, hV₂U, hxV₂, t₂, ht₂⟩
    let W := X.inter V₁ V₂
    have hWV₁ : X.le W V₁ := fun y hy => ((X.mem_inter y V₁ V₂).1 hy).1
    have hWV₂ : X.le W V₂ := fun y hy => ((X.mem_inter y V₁ V₂).1 hy).2
    have hWU : X.le W U := fun y hy => hV₁U y (hWV₁ y hy)
    have hxW : X.mem x W := (X.mem_inter x V₁ V₂).2 ⟨hxV₁, hxV₂⟩
    refine ⟨W, hWU, hxW, (P.sec W).add ((P.res hWV₁).toFun t₁) ((P.res hWV₂).toFun t₂), ?_⟩
    intro y hyW
    dsimp only
    rw [(stalkIn P y W hyW).map_add,
        (ht₁ y (hWV₁ y hyW)).trans (stalkIn_res P hWV₁ y hyW t₁).down,
        (ht₂ y (hWV₂ y hyW)).trans (stalkIn_res P hWV₂ y hyW t₂).down]⟩

def sheafifyNeg {X : TopSpace} (P : PSh X) (U : X.Open)
    (s : SheafifySec P U) : SheafifySec P U :=
  ⟨fun x hx => (stalk P x).neg (s.1 x hx), fun x hx => by
    rcases s.2 x hx with ⟨V, hVU, hxV, t, ht⟩
    refine ⟨V, hVU, hxV, (P.sec V).neg t, ?_⟩
    intro y hyV
    dsimp only
    rw [ht y hyV, (stalkIn P y V hyV).map_neg]⟩

def sheafifyResFun {X : TopSpace} (P : PSh X) {U V : X.Open} (hVU : X.le V U)
    (s : SheafifySec P U) : SheafifySec P V :=
  ⟨fun x hx => s.1 x (hVU x hx), fun x hx => by
    rcases s.2 x (hVU x hx) with ⟨W, hWU, hxW, t, ht⟩
    let Z := X.inter V W
    have hZV : X.le Z V := fun y hy => ((X.mem_inter y V W).1 hy).1
    have hZW : X.le Z W := fun y hy => ((X.mem_inter y V W).1 hy).2
    have hxZ : X.mem x Z := (X.mem_inter x V W).2 ⟨hx, hxW⟩
    refine ⟨Z, hZV, hxZ, (P.res hZW).toFun t, ?_⟩
    intro y hyZ
    exact (ht y (hZW y hyZ)).trans (stalkIn_res P hZW y hyZ t).down⟩

/-- Constructive Godement/étalé sheafification `a(P)` of a presheaf `P`. -/
def sheafify {X : TopSpace} (P : PSh X) : PSh X where
  sec := fun U =>
    { Carrier := SheafifySec P U
      zero := sheafifyZero P U
      add := sheafifyAdd P U
      neg := sheafifyNeg P U
      add_assoc := fun a b c => Subtype.ext (funext fun x => funext fun hx =>
        (stalk P x).add_assoc (a.1 x hx) (b.1 x hx) (c.1 x hx))
      zero_add := fun a => Subtype.ext (funext fun x => funext fun hx =>
        (stalk P x).zero_add (a.1 x hx))
      add_zero := fun a => Subtype.ext (funext fun x => funext fun hx =>
        (stalk P x).add_zero (a.1 x hx))
      add_left_neg := fun a => Subtype.ext (funext fun x => funext fun hx =>
        (stalk P x).add_left_neg (a.1 x hx))
      add_comm := fun a b => Subtype.ext (funext fun x => funext fun hx =>
        (stalk P x).add_comm (a.1 x hx) (b.1 x hx)) }
  res := fun hVU =>
    { toFun := sheafifyResFun P hVU
      map_zero := Subtype.ext rfl
      map_add := fun _ _ => Subtype.ext rfl
      map_neg := fun _ => Subtype.ext rfl }
  res_id := fun _ _ => Subtype.ext rfl
  res_comp := fun _ _ _ => Subtype.ext rfl

def sheafifyUnit {X : TopSpace} (P : PSh X) : PShHom P (sheafify P) where
  app := fun U =>
    { toFun := fun t => ⟨fun x hx => (stalkIn P x U hx).toFun t,
        fun _ hx => ⟨U, fun _ h => h, hx, t, fun _ _ => rfl⟩⟩
      map_zero := Subtype.ext (funext fun x => funext fun hx => (stalkIn P x U hx).map_zero)
      map_add := fun t₁ t₂ => Subtype.ext (funext fun x => funext fun hx =>
        (stalkIn P x U hx).map_add t₁ t₂)
      map_neg := fun t => Subtype.ext (funext fun x => funext fun hx =>
        (stalkIn P x U hx).map_neg t) }
  nat := fun {_ _} hVU t => Subtype.ext (funext fun x => funext fun hx =>
    (stalkIn_res P hVU x hx t).down)

def sheafifyMap {X : TopSpace} {P Q : PSh X} (f : PShHom P Q) :
    PShHom (sheafify P) (sheafify Q) where
  app := fun U =>
    { toFun := fun s =>
        ⟨fun x hx => (stalkMap f x).toFun (s.1 x hx), fun x hx => by
          rcases s.2 x hx with ⟨V, hVU, hxV, t, ht⟩
          refine ⟨V, hVU, hxV, (f.app V).toFun t, ?_⟩
          intro y hyV
          dsimp only; rw [ht y hyV]
          rfl⟩
      map_zero := Subtype.ext (funext fun x => funext fun hx => (stalkMap f x).map_zero)
      map_add := fun s₁ s₂ => Subtype.ext (funext fun x => funext fun hx =>
        (stalkMap f x).map_add (s₁.1 x hx) (s₂.1 x hx))
      map_neg := fun s => Subtype.ext (funext fun x => funext fun hx =>
        (stalkMap f x).map_neg (s.1 x hx)) }
  nat := fun _ _ => rfl

/-- Standard sheaf axiom (locality and gluing over open covers). -/
def IsSheaf {X : TopSpace} (F : PSh X) : Prop :=
  ∀ (U : X.Open) (ι : Type) (V : ι → X.Open)
    (hVU : ∀ i, X.le (V i) U)
    (_ : ∀ x, X.mem x U → ∃ i, X.mem x (V i)),
    (∀ s₁ s₂ : (F.sec U).Carrier,
      (∀ i, (F.res (hVU i)).toFun s₁ = (F.res (hVU i)).toFun s₂) → s₁ = s₂) ∧
    (∀ (fam : ∀ i, (F.sec (V i)).Carrier),
      (∀ i j,
        (F.res (fun p hp => ((X.mem_inter p (V i) (V j)).1 hp).1)).toFun (fam i) =
        (F.res (fun p hp => ((X.mem_inter p (V i) (V j)).1 hp).2)).toFun (fam j)) →
      ∃ s : (F.sec U).Carrier, ∀ i, (F.res (hVU i)).toFun s = fam i)

/-- Pointwise extension `G^pre` of a functor `G : Ab → Ab` to presheaves on `X`. -/
def preExt {X : TopSpace} (G : AbFunctor) (P : PSh X) : PSh X where
  sec := fun U => G.obj (P.sec U)
  res := fun h => G.map (P.res h)
  res_id := fun U x => by
    have h : P.res (fun _ h => h) = AbHom.id (P.sec U) := by
      cases hr : P.res (fun _ h => h) with
      | mk f _ _ _ =>
        have hf : f = fun y => y := funext (fun y => by
          have := P.res_id U y; rw [hr] at this; exact this)
        subst hf; rfl
    rw [h]
    exact G.map_id _ x
  res_comp := fun hVU hWV x => by
    have h : P.res (fun p hp => hVU p (hWV p hp)) = AbHom.comp (P.res hWV) (P.res hVU) := by
      cases h12 : P.res (fun p hp => hVU p (hWV p hp)) with
      | mk f _ _ _ =>
        cases hc : AbHom.comp (P.res hWV) (P.res hVU) with
        | mk g _ _ _ =>
          have hf : f = g := funext (fun y => by
            have e1 : f y = (P.res hWV).toFun ((P.res hVU).toFun y) := by
              have := P.res_comp hVU hWV y; rw [h12] at this; exact this
            have e2 : g y = (P.res hWV).toFun ((P.res hVU).toFun y) :=
              (congrArg (fun m => m.toFun y) hc).symm
            exact e1.trans e2.symm)
          subst hf; rfl
    rw [h]
    exact G.map_comp _ _ x

def preExtMap {X : TopSpace} (G : AbFunctor) {P Q : PSh X} (f : PShHom P Q) :
    PShHom (preExt G P) (preExt G Q) where
  app := fun U => G.map (f.app U)
  nat := fun {U V} h x => by
    dsimp only [preExt]
    have h1 := G.map_comp (Q.res h) (f.app U) x
    have h2 := G.map_comp (f.app V) (P.res h) x
    have heq : AbHom.comp (Q.res h) (f.app U) = AbHom.comp (f.app V) (P.res h) :=
      (abHom_ext (fun y => f.nat h y)).down
    rw [← h1, ← h2, heq]

/-- Sheafified functor `G^sh(P) = a(G^pre(P))`. -/
def shExt {X : TopSpace} (G : AbFunctor) (P : PSh X) : PSh X :=
  sheafify (preExt G P)

/-- Canonical comparison morphism `a(G^pre(P)) → G^sh(a(P)) = a(G^pre(a(P)))`. -/
def sheafifyComp {X : TopSpace} (G : AbFunctor) (P : PSh X) :
    PShHom (shExt G P) (shExt G (sheafify P)) :=
  sheafifyMap (preExtMap G (sheafifyUnit P))

/-! ## Section 5: Presheaf Chain Complexes, Canonical Free Resolutions, and Derived Functors -/

/-- Connective (`Nat`-graded) chain complex of presheaves on `X`. -/
structure PShChainCx (X : TopSpace) where
  obj : Nat → PSh X
  d : ∀ n : Nat, PShHom (obj (n + 1)) (obj n)
  d_comp_d : ∀ (n : Nat) (U : X.Open) (x : ((obj (n + 2)).sec U).Carrier),
    ((d n).app U).toFun (((d (n + 1)).app U).toFun x) = ((obj n).sec U).zero

def PShChainCx.eval {X : TopSpace} (C : PShChainCx X) (U : X.Open) : ChainCx where
  obj := fun n => (C.obj n).sec U
  d := fun n => (C.d n).app U
  d_comp_d := fun n x => C.d_comp_d n U x

def preExtCx {X : TopSpace} (G : AbFunctor) (C : PShChainCx X) : PShChainCx X where
  obj := fun n => preExt G (C.obj n)
  d := fun n => preExtMap G (C.d n)
  d_comp_d := fun n U x => (G.mapCx (C.eval U)).d_comp_d n x

def stalkCx {X : TopSpace} (C : PShChainCx X) (x : X.Pt) : ChainCx where
  obj := fun n => stalk (C.obj n) x
  d := fun n => stalkMap (C.d n) x
  d_comp_d := fun n y => by
    induction y using Quot.ind with | _ p =>
    change (stalkIn (C.obj n) x p.1.1 p.1.2).toFun
      (((C.d n).app p.1.1).toFun (((C.d (n + 1)).app p.1.1).toFun p.2)) = _
    rw [C.d_comp_d n p.1.1 p.2]
    exact (stalkIn (C.obj n) x p.1.1 p.1.2).map_zero

/-- Presheaf of `n`-th homology groups `U ↦ H_n(C(U))`. -/
def homologyPSh {X : TopSpace} (C : PShChainCx X) (n : Nat) : PSh X where
  sec := fun U => Homology (C.eval U) n
  res := fun {U V} hVU =>
    match n with
    | 0 =>
      abQuotLift (AbHom.comp (abQuotMk _ _) ((C.obj 0).res hVU)) (by
        intro z₁ z₂ ⟨w, hw⟩
        apply Quot.sound
        apply AbCong.rel
        refine ⟨((C.obj 1).res hVU).toFun w, ?_⟩
        let z₁' : ((C.obj 0).sec U).Carrier := z₁
        let z₂' : ((C.obj 0).sec U).Carrier := z₂
        change ((C.obj 0).res hVU).toFun z₁' =
          ((C.obj 0).sec V).add (((C.obj 0).res hVU).toFun z₂')
            (((C.d 0).app V).toFun (((C.obj 1).res hVU).toFun w))
        have hw' : z₁' = ((C.obj 0).sec U).add z₂' (((C.d 0).app U).toFun w) := hw
        rw [hw', ((C.obj 0).res hVU).map_add z₂' _, ← (C.d 0).nat hVU w])
    | k + 1 =>
      abQuotLift (AbHom.comp (abQuotMk _ _)
        { toFun := fun z => ⟨((C.obj (k + 1)).res hVU).toFun z.1, by
            have hz : ((C.d k).app U).toFun z.1 = ((C.obj k).sec U).zero := z.2
            change ((C.d k).app V).toFun (((C.obj (k + 1)).res hVU).toFun z.1) = ((C.obj k).sec V).zero
            rw [← (C.d k).nat hVU z.1, hz, ((C.obj k).res hVU).map_zero]⟩
          map_zero := Subtype.ext ((C.obj (k + 1)).res hVU).map_zero
          map_add := fun a b => Subtype.ext (((C.obj (k + 1)).res hVU).map_add a.1 b.1)
          map_neg := fun a => Subtype.ext (((C.obj (k + 1)).res hVU).map_neg a.1) }) (by
        intro z₁ z₂ ⟨w, hw⟩
        apply Quot.sound
        apply AbCong.rel
        refine ⟨((C.obj (k + 2)).res hVU).toFun w, ?_⟩
        dsimp only [cycleIncl, kerIncl, PShChainCx.eval] at hw ⊢
        rw [hw, ((C.obj (k + 1)).res hVU).map_add, ← (C.d (k + 1)).nat hVU w])
  res_id := fun U x => by
    cases n with
    | zero =>
      induction x using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) ((C.obj 0).res_id U z)
    | succ k =>
      induction x using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) (Subtype.ext ((C.obj (k + 1)).res_id U z.1))
  res_comp := fun hVU hWV x => by
    cases n with
    | zero =>
      induction x using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) ((C.obj 0).res_comp hVU hWV z)
    | succ k =>
      induction x using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) (Subtype.ext ((C.obj (k + 1)).res_comp hVU hWV z.1))

/-- Iterative data for the canonical functorial free resolution of an abelian group `A`:
`P_0 = FreeAb A`, `d_{-1} : P_0 → A`, and `P_{n+1} = FreeAb (Ker d_{n-1})`. -/
def freeResData (A : AbGroup) :
    Nat → Σ (P : AbGroup) (K : AbGroup), AbHom P K
  | 0 => ⟨FreeAb A.Carrier, A, freeAbLift (fun a => a)⟩
  | n + 1 =>
    let prev := freeResData A n
    ⟨FreeAb (KerAb prev.2.2).Carrier, prev.1,
     AbHom.comp (kerIncl prev.2.2) (freeAbLift (fun k => k))⟩

def freeResObj (A : AbGroup) (n : Nat) : AbGroup :=
  (freeResData A n).1

def freeResDiff (A : AbGroup) (n : Nat) : AbHom (freeResObj A (n + 1)) (freeResObj A n) :=
  (freeResData A (n + 1)).2.2

/-- Functoriality of the canonical free resolution `freeResData`. -/
def freeResMapPair {A B : AbGroup} (f : AbHom A B) :
    ∀ n : Nat,
      { p : AbHom (freeResData A n).1 (freeResData B n).1 ×
            AbHom (freeResData A n).2.1 (freeResData B n).2.1 //
        ∀ x, ((freeResData B n).2.2).toFun (p.1.toFun x) = p.2.toFun (((freeResData A n).2.2).toFun x) }
  | 0 =>
    ⟨(freeAbMap f.toFun, f), fun x =>
      (abHom_eq_of_freeAb (AbHom.comp (freeResData B 0).2.2 (freeAbMap f.toFun))
        (AbHom.comp f (freeResData A 0).2.2) (fun _ => rfl)).down x⟩
  | n + 1 =>
    let prev := freeResMapPair f n
    let kerMap : (KerAb (freeResData A n).2.2).Carrier →
        (KerAb (freeResData B n).2.2).Carrier :=
      fun u => ⟨prev.1.1.toFun u.1, by rw [prev.2 u.1, u.2, prev.1.2.map_zero]⟩
    ⟨(freeAbMap kerMap, prev.1.1), fun x =>
      (abHom_eq_of_freeAb (AbHom.comp (freeResData B (n + 1)).2.2 (freeAbMap kerMap))
        (AbHom.comp prev.1.1 (freeResData A (n + 1)).2.2) (fun _ => rfl)).down x⟩

/-- Canonical sectionwise-free presheaf resolution `preFreeRes P` of any presheaf `P : PSh X`. -/
def preFreeRes {X : TopSpace} (P : PSh X) : PShChainCx X where
  obj := fun n =>
    { sec := fun U => freeResObj (P.sec U) n
      res := fun hVU => (freeResMapPair (P.res hVU) n).1.1
      res_id := fun U x => by
        have hstep : ∀ (m : Nat) (A : AbGroup) (y : (freeResObj A m).Carrier),
            ((freeResMapPair (AbHom.id A) m).1.1).toFun y = y := by
          intro m A
          induction m with
          | zero =>
            exact (abHom_eq_of_freeAb (freeResMapPair (AbHom.id A) 0).1.1 (AbHom.id _) (fun _ => rfl)).down
          | succ k ihk =>
            exact (abHom_eq_of_freeAb (freeResMapPair (AbHom.id A) (k + 1)).1.1 (AbHom.id _)
              (fun u => congrArg freeAbOf (Subtype.ext (ihk u.1)))).down
        have hid : P.res (fun _ h => h) = AbHom.id (P.sec U) :=
          (abHom_ext (fun y => P.res_id U y)).down
        rw [hid]
        exact hstep n (P.sec U) x
      res_comp := fun {U V W} hVU hWV x => by
        have hcomp_step : ∀ (m : Nat) {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B)
            (y : (freeResObj A m).Carrier),
            ((freeResMapPair (AbHom.comp g f) m).1.1).toFun y =
            ((freeResMapPair g m).1.1).toFun (((freeResMapPair f m).1.1).toFun y) := by
          intro m
          induction m with
          | zero =>
            intro A B C g f
            exact (abHom_eq_of_freeAb (freeResMapPair (AbHom.comp g f) 0).1.1
              (AbHom.comp (freeResMapPair g 0).1.1 (freeResMapPair f 0).1.1) (fun _ => rfl)).down
          | succ k ihk =>
            intro A B C g f
            exact (abHom_eq_of_freeAb (freeResMapPair (AbHom.comp g f) (k + 1)).1.1
              (AbHom.comp (freeResMapPair g (k + 1)).1.1 (freeResMapPair f (k + 1)).1.1)
              (fun u => congrArg freeAbOf (Subtype.ext (ihk g f u.1)))).down
        have hcp : P.res (fun p hp => hVU p (hWV p hp)) = AbHom.comp (P.res hWV) (P.res hVU) :=
          (abHom_ext (fun y => P.res_comp hVU hWV y)).down
        rw [hcp]
        exact hcomp_step n (P.res hWV) (P.res hVU) x }
  d := fun n =>
    { app := fun U => freeResDiff (P.sec U) n
      nat := fun {U V} hVU x => ((freeResMapPair (P.res hVU) (n + 1)).2 x).symm }
  d_comp_d := fun n U x =>
    (abHom_eq_of_freeAb
      (AbHom.comp (freeResDiff (P.sec U) n) (freeResDiff (P.sec U) (n + 1)))
      (AbHom.zero _ _) (fun u => u.2)).down x

/-- Unbounded (`Int`-graded) chain complex of presheaves on `X`. -/
structure ZPShChainCx (X : TopSpace) where
  obj : Int → PSh X
  d : ∀ n : Int, PShHom (obj n) (obj (n - 1))
  d_comp_d : ∀ (n : Int) (U : X.Open) (x : ((obj n).sec U).Carrier),
    ((d (n - 1)).app U).toFun (((d n).app U).toFun x) = ((obj (n - 1 - 1)).sec U).zero

def ZPShChainCx.eval {X : TopSpace} (C : ZPShChainCx X) (U : X.Open) : ZChainCx where
  obj := fun n => (C.obj n).sec U
  d := fun n => (C.d n).app U
  d_comp_d := fun n x => C.d_comp_d n U x

def sheafifyZCx {X : TopSpace} (C : ZPShChainCx X) : ZPShChainCx X where
  obj := fun n => sheafify (C.obj n)
  d := fun n => sheafifyMap (C.d n)
  d_comp_d := fun n U s => Subtype.ext (funext fun x => funext fun hx => by
    change (stalkMap (C.d (n - 1)) x).toFun ((stalkMap (C.d n) x).toFun (s.1 x hx)) =
      (stalk (C.obj (n - 1 - 1)) x).zero
    induction (s.1 x hx) using Quot.ind with | _ p =>
    change (stalkIn (C.obj (n - 1 - 1)) x p.1.1 p.1.2).toFun
      (((C.d (n - 1)).app p.1.1).toFun (((C.d n).app p.1.1).toFun p.2)) = _
    rw [C.d_comp_d n p.1.1 p.2]
    exact (stalkIn (C.obj (n - 1 - 1)) x p.1.1 p.1.2).map_zero)

/-- Pointwise unbounded derived tensor complex `(LTensor R)^pre(C)` on presheaves. -/
def preLTensorZCx {X : TopSpace} (R : TwoTermFreeRes) (C : ZPShChainCx X) : ZPShChainCx X where
  obj := fun n =>
    { sec := fun U =>
        ProdAb (TensorAb (FreeAb R.I0) ((C.obj n).sec U))
               (TensorAb (FreeAb R.I1) ((C.obj (n - 1)).sec U))
      res := fun hVU =>
        { toFun := fun p =>
            ((tensorMapRight (FreeAb R.I0) ((C.obj n).res hVU)).toFun p.1,
             (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res hVU)).toFun p.2)
          map_zero := Prod.ext
            (tensorMapRight (FreeAb R.I0) ((C.obj n).res hVU)).map_zero
            (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res hVU)).map_zero
          map_add := fun x y => Prod.ext
            ((tensorMapRight (FreeAb R.I0) ((C.obj n).res hVU)).map_add x.1 y.1)
            ((tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res hVU)).map_add x.2 y.2)
          map_neg := fun x => Prod.ext
            ((tensorMapRight (FreeAb R.I0) ((C.obj n).res hVU)).map_neg x.1)
            ((tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res hVU)).map_neg x.2) }
      res_id := fun U p => Prod.ext
        ((abHom_eq_of_tensor (tensorMapRight (FreeAb R.I0) ((C.obj n).res (fun _ h => h)))
          (AbHom.id _) (fun m a => congrArg (tensorPure m) ((C.obj n).res_id U a))).down p.1)
        ((abHom_eq_of_tensor (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res (fun _ h => h)))
          (AbHom.id _) (fun m a => congrArg (tensorPure m) ((C.obj (n - 1)).res_id U a))).down p.2)
      res_comp := fun {U V W} hVU hWV p => Prod.ext
        ((abHom_eq_of_tensor
          (tensorMapRight (FreeAb R.I0) ((C.obj n).res (fun q hq => hVU q (hWV q hq))))
          (AbHom.comp (tensorMapRight (FreeAb R.I0) ((C.obj n).res hWV))
                      (tensorMapRight (FreeAb R.I0) ((C.obj n).res hVU)))
          (fun m a => congrArg (tensorPure m) ((C.obj n).res_comp hVU hWV a))).down p.1)
        ((abHom_eq_of_tensor
          (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res (fun q hq => hVU q (hWV q hq))))
          (AbHom.comp (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res hWV))
                      (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res hVU)))
          (fun m a => congrArg (tensorPure m) ((C.obj (n - 1)).res_comp hVU hWV a))).down p.2) }
  d := fun n =>
    { app := fun U => (LTensorZCx R (C.eval U)).d n
      nat := fun {U V} hVU p => by
        apply Prod.ext
        · dsimp only [LTensorZCx, ZPShChainCx.eval]
          rw [(tensorMapRight (FreeAb R.I0) ((C.obj (n - 1)).res hVU)).map_add]
          congr 1
          · exact (abHom_eq_of_tensor
              (AbHom.comp (tensorMapRight (FreeAb R.I0) ((C.obj (n - 1)).res hVU))
                          (tensorMapRight (FreeAb R.I0) ((C.d n).app U)))
              (AbHom.comp (tensorMapRight (FreeAb R.I0) ((C.d n).app V))
                          (tensorMapRight (FreeAb R.I0) ((C.obj n).res hVU)))
              (fun m a => congrArg (tensorPure m) ((C.d n).nat hVU a))).down p.1
          · exact (abHom_eq_of_tensor
              (AbHom.comp (tensorMapRight (FreeAb R.I0) ((C.obj (n - 1)).res hVU))
                          (tensorMapLeft R.diff ((C.obj (n - 1)).sec U)))
              (AbHom.comp (tensorMapLeft R.diff ((C.obj (n - 1)).sec V))
                          (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res hVU)))
              (fun _ _ => rfl)).down p.2
        · dsimp only [LTensorZCx, ZPShChainCx.eval]
          rw [(tensorMapRight (FreeAb R.I1) ((C.obj (n - 1 - 1)).res hVU)).map_neg]
          congr 1
          exact (abHom_eq_of_tensor
            (AbHom.comp (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1 - 1)).res hVU))
                        (tensorMapRight (FreeAb R.I1) ((C.d (n - 1)).app U)))
            (AbHom.comp (tensorMapRight (FreeAb R.I1) ((C.d (n - 1)).app V))
                        (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res hVU)))
            (fun m a => congrArg (tensorPure m) ((C.d (n - 1)).nat hVU a))).down p.2 }
  d_comp_d := fun n U x => (LTensorZCx R (C.eval U)).d_comp_d n x

/-- Degree-`n` comparison morphism `a((LTensor R)^pre(C))_n → a((LTensor R)^pre(a(C)))_n`. -/
def sheafifyLTensorComp {X : TopSpace} (R : TwoTermFreeRes) (C : ZPShChainCx X) (n : Int) :
    PShHom ((sheafifyZCx (preLTensorZCx R C)).obj n)
      ((sheafifyZCx (preLTensorZCx R (sheafifyZCx C))).obj n) :=
  sheafifyMap
    { app := fun U =>
        { toFun := fun p =>
            ((tensorMapRight (FreeAb R.I0) ((sheafifyUnit (C.obj n)).app U)).toFun p.1,
             (tensorMapRight (FreeAb R.I1) ((sheafifyUnit (C.obj (n - 1))).app U)).toFun p.2)
          map_zero := Prod.ext
            (tensorMapRight (FreeAb R.I0) ((sheafifyUnit (C.obj n)).app U)).map_zero
            (tensorMapRight (FreeAb R.I1) ((sheafifyUnit (C.obj (n - 1))).app U)).map_zero
          map_add := fun x y => Prod.ext
            ((tensorMapRight (FreeAb R.I0) ((sheafifyUnit (C.obj n)).app U)).map_add x.1 y.1)
            ((tensorMapRight (FreeAb R.I1) ((sheafifyUnit (C.obj (n - 1))).app U)).map_add x.2 y.2)
          map_neg := fun x => Prod.ext
            ((tensorMapRight (FreeAb R.I0) ((sheafifyUnit (C.obj n)).app U)).map_neg x.1)
            ((tensorMapRight (FreeAb R.I1) ((sheafifyUnit (C.obj (n - 1))).app U)).map_neg x.2) }
      nat := fun {U V} hVU p => Prod.ext
        ((abHom_eq_of_tensor
          (AbHom.comp (tensorMapRight (FreeAb R.I0) ((sheafify (C.obj n)).res hVU))
                      (tensorMapRight (FreeAb R.I0) ((sheafifyUnit (C.obj n)).app U)))
          (AbHom.comp (tensorMapRight (FreeAb R.I0) ((sheafifyUnit (C.obj n)).app V))
                      (tensorMapRight (FreeAb R.I0) ((C.obj n).res hVU)))
          (fun m a => congrArg (tensorPure m) ((sheafifyUnit (C.obj n)).nat hVU a))).down p.1)
        ((abHom_eq_of_tensor
          (AbHom.comp (tensorMapRight (FreeAb R.I1) ((sheafify (C.obj (n - 1))).res hVU))
                      (tensorMapRight (FreeAb R.I1) ((sheafifyUnit (C.obj (n - 1))).app U)))
          (AbHom.comp (tensorMapRight (FreeAb R.I1) ((sheafifyUnit (C.obj (n - 1))).app V))
                      (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res hVU)))
          (fun m a => congrArg (tensorPure m) ((sheafifyUnit (C.obj (n - 1))).nat hVU a))).down p.2) }

/-! ## Section 6: Counterexample Space `NatInfSpace` and Presheaf `TailSumPSh` -/

/-- Decidable open set of the one-point compactification `ℕ ∪ {∞}`. -/
structure NatInfOpen where
  containsInf : Bool
  tailStart : Nat
  finPart : Nat → Bool

def NatInfOpen.memBool (U : NatInfOpen) : Option Nat → Bool
  | none => U.containsInf
  | some n => if U.containsInf && decide (U.tailStart ≤ n) then true else U.finPart n

/-- The one-point compactification `ℕ ∪ {∞}` as a `TopSpace`. -/
def NatInfSpace : TopSpace where
  Pt := Option Nat
  Open := NatInfOpen
  mem := fun x U => U.memBool x = true
  top := ⟨true, 0, fun _ => true⟩
  inter := fun U V =>
    ⟨U.containsInf && V.containsInf,
     max U.tailStart V.tailStart,
     fun n => U.memBool (some n) && V.memBool (some n)⟩
  mem_top := fun x => by
    cases x with
    | none => rfl
    | some n => rfl
  mem_inter := fun x U V => by
    cases x with
    | none =>
      dsimp only [NatInfOpen.memBool]
      cases U.containsInf <;> cases V.containsInf <;> simp
    | some n =>
      dsimp only [NatInfOpen.memBool]
      by_cases hU : U.containsInf = true <;> by_cases hV : V.containsInf = true
      · simp only [hU, hV, Bool.true_and, Nat.max_le]
        by_cases h1 : U.tailStart ≤ n <;> by_cases h2 : V.tailStart ≤ n <;>
          simp [h1, h2]
      · simp [hU, hV]
      · simp [hU, hV]
      · simp [hU, hV]

/-- Finitely supported integer sequences vanishing outside `U ∩ ℕ` and identically zero
whenever `∞ ∈ U` (`U.containsInf = true`). -/
def FinSuppInt (U : NatInfOpen) : AbGroup where
  Carrier :=
    { f : Nat → Int //
      (∃ M : Nat, ∀ m : Nat, M ≤ m → f m = 0) ∧
      (∀ m : Nat, U.memBool (some m) = false → f m = 0) ∧
      (U.containsInf = true → ∀ m : Nat, f m = 0) }
  zero := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  add := fun f g =>
    ⟨fun m => f.1 m + g.1 m,
      by
        rcases f.2.1 with ⟨M1, hM1⟩
        rcases g.2.1 with ⟨M2, hM2⟩
        exact ⟨max M1 M2, fun m hm => by
          dsimp only
          rw [hM1 m (Nat.le_trans (Nat.le_max_left M1 M2) hm),
              hM2 m (Nat.le_trans (Nat.le_max_right M1 M2) hm)]; rfl⟩,
      fun m hm => by dsimp only; rw [f.2.2.1 m hm, g.2.2.1 m hm]; rfl,
      fun hi m => by dsimp only; rw [f.2.2.2 hi m, g.2.2.2 hi m]; rfl⟩
  neg := fun f =>
    ⟨fun m => -f.1 m,
      by rcases f.2.1 with ⟨M, hM⟩; exact ⟨M, fun m hm => by dsimp only; rw [hM m hm]; rfl⟩,
      fun m hm => by dsimp only; rw [f.2.2.1 m hm]; rfl,
      fun hi m => by dsimp only; rw [f.2.2.2 hi m]; rfl⟩
  add_assoc := fun a b c => Subtype.ext (funext fun m => Int.add_assoc (a.1 m) (b.1 m) (c.1 m))
  zero_add := fun a => Subtype.ext (funext fun m => Int.zero_add (a.1 m))
  add_zero := fun a => Subtype.ext (funext fun m => Int.add_zero (a.1 m))
  add_left_neg := fun a => Subtype.ext (funext fun m => Int.add_left_neg (a.1 m))
  add_comm := fun a b => Subtype.ext (funext fun m => Int.add_comm (a.1 m) (b.1 m))

/-- Presheaf on `NatInfSpace` vanishing on neighborhoods of `∞` and equal to `⨁_{m ∈ U} ℤ`
on open subsets `U ⊆ ℕ` (its sheafification at `U ∋ ∞` is `⨁_{m ∈ U ∩ ℕ} ℤ`). -/
def TailSumPSh : PSh NatInfSpace where
  sec := FinSuppInt
  res := fun {U V} _ =>
    { toFun := fun f =>
        ⟨fun m => if V.containsInf then 0 else if V.memBool (some m) then f.1 m else 0,
          by rcases f.2.1 with ⟨M, hM⟩
             exact ⟨M, fun m hm => by
               dsimp only; rw [hM m hm]
               cases V.containsInf <;> cases V.memBool (some m) <;> rfl⟩,
          fun m hm => by dsimp only; rw [hm]; cases V.containsInf <;> rfl,
          fun hi _ => by dsimp only; rw [hi]; rfl⟩
      map_zero := Subtype.ext (funext fun m => by
        dsimp only [FinSuppInt]; cases V.containsInf <;> cases V.memBool (some m) <;> rfl)
      map_add := fun f g => Subtype.ext (funext fun m => by
        dsimp only [FinSuppInt]; cases V.containsInf <;> cases V.memBool (some m) <;> rfl)
      map_neg := fun f => Subtype.ext (funext fun m => by
        dsimp only [FinSuppInt]; cases V.containsInf <;> cases V.memBool (some m) <;> rfl) }
  res_id := fun U f => Subtype.ext (funext fun m => by
    dsimp only
    by_cases hi : U.containsInf = true
    · rw [if_pos hi]; exact (f.2.2.2 hi m).symm
    · rw [if_neg hi]
      cases hm : U.memBool (some m)
      · exact (f.2.2.1 m hm).symm
      · rfl)
  res_comp := fun {U V W} hVU hWV f => Subtype.ext (funext fun m => by
    dsimp only
    cases hWi : W.containsInf
    · cases hVi : V.containsInf
      · cases hWm : W.memBool (some m)
        · rfl
        · have hVm : V.memBool (some m) = true := hWV (some m) hWm
          rw [hVm]; rfl
      · have hUi : U.containsInf = true := hVU none hVi
        rw [f.2.2.2 hUi m]; cases W.memBool (some m) <;> rfl
    · rfl)

/-! ## Section 7: Main Theorem (`OMA.S_mo_507013.main`) -/

/--
**Main Theorem (MathOverflow 507013: Sheafification of derived functors)**:

1. **Sheafification & Stalks**: For any topological space `X` and presheaf `P : PSh X`,
   `sheafify P` is a sheaf and `sheafifyUnit P` induces an isomorphism on every stalk
   `stalk P x ≅ stalk (sheafify P) x`.
2. **Commutation `a ∘ G^pre ≅ G^sh ∘ a`**: For every reduced functor `G : Ab → Ab`
   preserving filtered colimits, every space `X`, and every presheaf `P : PSh X`:
   - `stalk (shExt G P) x ≅ G.obj (stalk P x)` at every point `x ∈ X`, and
   - `sheafifyComp G P : a(G^pre(P)) → G^sh(a(P))` is an isomorphism of sheaves.
3. **Connective Derived Commutation**: For every filtered-colimit-preserving `G : Ab → Ab`,
   every space `X`, and every presheaf `P : PSh X`:
   - in every degree `n`, `sheafifyComp G ((preFreeRes P).obj n)` is an isomorphism
     identifying `(a(G^pre(preFreeRes P)))_n ≅ (G^sh(a(preFreeRes P)))_n`, and
   - for every degree `n` and point `x ∈ X`,
     `stalk (sheafify (homologyPSh (preExtCx G (preFreeRes P)) n)) x ≅
      Homology (G.mapCx (stalkCx (preFreeRes P) x)) n`.
4. **Unbounded Derived Tensor Agreement & Global Dimension 1**:
   - For every abelian group `M`, `tensorFunctor M` preserves all filtered colimits;
   - for every 2-term free resolution `R`, space `X`, unbounded presheaf complex
     `C : ZPShChainCx X`, and degree `n : Int`, `sheafifyLTensorComp R C n` is an
     isomorphism of sheaves; and
   - for every abelian group `A` and every `n : Int` with `2 ≤ n`,
     `ZHomology (LTensorZCx R (ZCxOfAb A)) n` is zero.
5. **Non-Additive Witness (`Sym²`)**: `sym2Functor` is non-additive
   (`¬ IsAdditiveFunctor sym2Functor`) yet preserves all filtered colimits
   (`PreservesFilteredColims sym2Functor`).
6. **Sharpness Counterexample (`CountableProd`)**: `countableProdFunctor` is exact
   (`IsExactFunctor`) and additive (`IsAdditiveFunctor`), yet fails to preserve filtered
   colimits (`¬ PreservesFilteredColims countableProdFunctor`) and fails
   `a ∘ G^pre ≅ G^sh ∘ a` on `NatInfSpace` (`¬ IsPShIso (sheafifyComp countableProdFunctor TailSumPSh)`).
-/
theorem main :
    (∀ (X : TopSpace) (P : PSh X),
      IsSheaf (sheafify P) ∧ ∀ x : X.Pt, IsAbIso (stalkMap (sheafifyUnit P) x)) ∧
    (∀ (G : AbFunctor), PreservesFilteredColims G →
      ∀ (X : TopSpace) (P : PSh X),
        (∀ x : X.Pt, AbIso (stalk (shExt G P) x) (G.obj (stalk P x))) ∧
        IsPShIso (sheafifyComp G P)) ∧
    (∀ (G : AbFunctor), PreservesFilteredColims G →
      ∀ (X : TopSpace) (P : PSh X) (n : Nat),
        IsPShIso (sheafifyComp G ((preFreeRes P).obj n)) ∧
        (∀ x : X.Pt,
          AbIso (stalk (sheafify (homologyPSh (preExtCx G (preFreeRes P)) n)) x)
                (Homology (G.mapCx (stalkCx (preFreeRes P) x)) n))) ∧
    ((∀ M : AbGroup, PreservesFilteredColims (tensorFunctor M)) ∧
     (∀ (R : TwoTermFreeRes) (X : TopSpace) (C : ZPShChainCx X) (n : Int),
       IsPShIso (sheafifyLTensorComp R C n)) ∧
     (∀ (R : TwoTermFreeRes) (A : AbGroup) (n : Int), 2 ≤ n →
       IsZeroAb (ZHomology (LTensorZCx R (ZCxOfAb A)) n))) ∧
    (¬ IsAdditiveFunctor sym2Functor ∧ PreservesFilteredColims sym2Functor) ∧
    (IsExactFunctor countableProdFunctor ∧
     IsAdditiveFunctor countableProdFunctor ∧
     ¬ PreservesFilteredColims countableProdFunctor ∧
     ¬ IsPShIso (sheafifyComp countableProdFunctor TailSumPSh)) := by
  sorry

end OMA.S_mo_507013
