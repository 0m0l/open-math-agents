import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_184665

/-!
# Formalization of MathOverflow 184665: Fibrations of the injective model structure on G-simplicial sets

Let G be a discrete group and sSet^G be the category of G-simplicial sets with the injective
model structure (cofibrations = levelwise monomorphisms; weak equivalences = maps whose
underlying simplicial map is a weak equivalence, in particular all simplicial homotopy equivalences).

We formalize:
1. Exact characterization of generating injective trivial fibrations via H-fixed points:
   a G-map f : X -> Y has the right lifting property (RLP) against all orbit-boundary inclusions
   (G/H) x dDelta^n -> (G/H) x Delta^n (for all subgroups H <= G and n >= 0) if and only if
   for every subgroup H <= G, the fixed-point map f^H : X^H -> Y^H is a trivial Kan fibration;
   in particular, every injective trivial fibration (RLP against all G-monomorphisms) induces
   a trivial Kan fibration on H-fixed points for every H <= G.
2. Necessity for injective fibrations: every injective fibration f : X -> Y (RLP against all
   G-monomorphisms whose underlying simplicial map is a simplicial homotopy equivalence) induces
   a Kan fibration f^H : X^H -> Y^H on H-fixed points for every subgroup H <= G.
3. Strict insufficiency (Charles Rezk obstruction, negative witness): for G = Z/2Z, there exists
   a G-simplicial set X = E(G) whose terminal map f : X -> Delta^0 restricts to a Kan fibration
   f^H : X^H -> (Delta^0)^H for every subgroup H <= G, yet f is NOT an injective fibration
   (it fails RLP against the injective trivial cofibration E(G) -> E(G + {v0})).
4. Non-trivial positive witness: for G = Z/2Z, the cofree G-simplicial set Map(G, const(Bool)) -> Delta^0
   is a genuine injective fibration with non-trivial G-action that is NOT an injective trivial fibration.
-/

/-! ### Part A: Discrete Groups and Subgroups -/

/-- Discrete group (self-contained, constructive). -/
structure DiscGroup where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  mul_left_inv : ∀ a : Carrier, mul (inv a) a = one

/-- Subgroup of a discrete group G. -/
structure DiscSubgroup (G : DiscGroup) where
  mem : G.Carrier → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b : G.Carrier}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a : G.Carrier}, mem a → mem (G.inv a)

/-! ### Part B: Simplex Category and Simplicial Sets -/

/-- Order-preserving map [m] -> [n] in the simplex category Delta. -/
structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Identity morphism in Delta. -/
def simplexId (n : Nat) : SimplexHom n n where
  toFun := fun i => i
  mono := fun _ _ h => h

/-- Composition in Delta. -/
def simplexComp {l m n : Nat} (g : SimplexHom m n) (f : SimplexHom l m) : SimplexHom l n where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun i j h => g.mono (f.toFun i) (f.toFun j) (f.mono i j h)

/-- Simplicial set X : Delta^op -> Set. -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimplexHom m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (simplexId n) x = x
  map_comp : ∀ {l m n : Nat} (g : SimplexHom m n) (f : SimplexHom l m) (x : obj n),
    map (simplexComp g f) x = map f (map g x)

/-- Morphism of simplicial sets. -/
structure SSetHom (X Y : SSet) where
  app : ∀ n : Nat, X.obj n → Y.obj n
  nat : ∀ {m n : Nat} (θ : SimplexHom m n) (x : X.obj n),
    app m (X.map θ x) = Y.map θ (app n x)

/-- Identity morphism of simplicial sets. -/
def ssetId (X : SSet) : SSetHom X X where
  app := fun _ x => x
  nat := fun _ _ => rfl

/-- Composition of morphisms of simplicial sets. -/
def ssetComp {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  app := fun n x => g.app n (f.app n x)
  nat := fun θ x => by rw [f.nat θ x, g.nat θ]

/-- Standard n-simplex Delta^n. -/
def stdSimplex (n : Nat) : SSet where
  obj := fun m => SimplexHom m n
  map := fun θ φ => simplexComp φ θ
  map_id := fun _ φ => by cases φ; rfl
  map_comp := fun _ _ φ => by cases φ; rfl

/-- Boundary dDelta^n: non-surjective monotone maps [m] -> [n]. -/
def boundarySimplex (n : Nat) : SSet where
  obj := fun m => { φ : SimplexHom m n // ∃ j : Fin (n + 1), ∀ i : Fin (m + 1), φ.toFun i ≠ j }
  map := fun θ φ => ⟨simplexComp φ.val θ, by
    rcases φ.property with ⟨j, hj⟩
    exact ⟨j, fun i => hj (θ.toFun i)⟩⟩
  map_id := fun _ φ => by
    cases φ with | mk v p => cases v; rfl
  map_comp := fun _ _ φ => by
    cases φ with | mk v p => cases v; rfl

/-- Canonical boundary inclusion dDelta^n -> Delta^n. -/
def boundaryIncl (n : Nat) : SSetHom (boundarySimplex n) (stdSimplex n) where
  app := fun _ φ => φ.val
  nat := fun _ _ => rfl

/-- Horn Lambda^n_k (for n >= 1, k : Fin (n + 1)): monotone maps missing some vertex j != k. -/
def hornSimplex (n : Nat) (k : Fin (n + 1)) : SSet where
  obj := fun m =>
    { φ : SimplexHom m n // ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (m + 1), φ.toFun i ≠ j }
  map := fun θ φ => ⟨simplexComp φ.val θ, by
    rcases φ.property with ⟨j, hjk, hj⟩
    exact ⟨j, hjk, fun i => hj (θ.toFun i)⟩⟩
  map_id := fun _ φ => by
    cases φ with | mk v p => cases v; rfl
  map_comp := fun _ _ φ => by
    cases φ with | mk v p => cases v; rfl

/-- Canonical horn inclusion Lambda^n_k -> Delta^n. -/
def hornIncl (n : Nat) (k : Fin (n + 1)) : SSetHom (hornSimplex n k) (stdSimplex n) where
  app := fun _ φ => φ.val
  nat := fun _ _ => rfl

/-- Product of simplicial sets X x Y. -/
def ssetProd (X Y : SSet) : SSet where
  obj := fun n => X.obj n × Y.obj n
  map := fun θ p => (X.map θ p.1, Y.map θ p.2)
  map_id := fun n p => by cases p; dsimp only; rw [X.map_id, Y.map_id]
  map_comp := fun g f p => by cases p; dsimp only; rw [X.map_comp, Y.map_comp]

/-- Constant monotone map [m] -> [1] at vertex 0 or 1. -/
def constSimplex1 (b : Fin 2) (m : Nat) : SimplexHom m 1 where
  toFun := fun _ => b
  mono := fun _ _ _ => Nat.le_refl _

/-- One-step simplicial homotopy between f, g : X -> Y via H : X x Delta^1 -> Y. -/
def OneStepSimpHtpy {X Y : SSet} (f g : SSetHom X Y) : Prop :=
  ∃ H : SSetHom (ssetProd X (stdSimplex 1)) Y,
    (∀ (m : Nat) (x : X.obj m), H.app m (x, constSimplex1 ⟨0, by omega⟩ m) = f.app m x) ∧
    (∀ (m : Nat) (x : X.obj m), H.app m (x, constSimplex1 ⟨1, by omega⟩ m) = g.app m x)

/-- Simplicial homotopy equivalence relation (zig-zag of one-step simplicial homotopies). -/
inductive SimpHtpyRel {X Y : SSet} : SSetHom X Y → SSetHom X Y → Prop
  | refl (f : SSetHom X Y) : SimpHtpyRel f f
  | step {f g : SSetHom X Y} : OneStepSimpHtpy f g → SimpHtpyRel f g
  | symm {f g : SSetHom X Y} : SimpHtpyRel f g → SimpHtpyRel g f
  | trans {f g h : SSetHom X Y} : SimpHtpyRel f g → SimpHtpyRel g h → SimpHtpyRel f h

/-- Underlying simplicial homotopy equivalence. -/
def IsSimpHtpyEquiv {X Y : SSet} (f : SSetHom X Y) : Prop :=
  ∃ r : SSetHom Y X, SimpHtpyRel (ssetComp r f) (ssetId X) ∧ SimpHtpyRel (ssetComp f r) (ssetId Y)

/-- Right lifting property in sSet: f has RLP against i. -/
def SSetRLP {A B X Y : SSet} (i : SSetHom A B) (f : SSetHom X Y) : Prop :=
  ∀ (u : SSetHom A X) (v : SSetHom B Y),
    ssetComp f u = ssetComp v i →
    ∃ l : SSetHom B X, ssetComp l i = u ∧ ssetComp f l = v

/-- Kan fibration in sSet: RLP against all horn inclusions Lambda^n_k -> Delta^n (n >= 1). -/
def IsKanFib {X Y : SSet} (f : SSetHom X Y) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 2)), SSetRLP (hornIncl (n + 1) k) f

/-- Trivial Kan fibration in sSet: RLP against all boundary inclusions dDelta^n -> Delta^n. -/
def IsTrivKanFib {X Y : SSet} (f : SSetHom X Y) : Prop :=
  ∀ n : Nat, SSetRLP (boundaryIncl n) f

/-! ### Part C: G-Simplicial Sets and the Injective Model Structure -/

/-- A G-simplicial set: a simplicial set with a levelwise left G-action commuting with Delta^op. -/
structure GSSet (G : DiscGroup) where
  toSSet : SSet
  act : ∀ (n : Nat), G.Carrier → toSSet.obj n → toSSet.obj n
  act_one : ∀ (n : Nat) (x : toSSet.obj n), act n G.one x = x
  act_mul : ∀ (n : Nat) (g h : G.Carrier) (x : toSSet.obj n),
    act n (G.mul g h) x = act n g (act n h x)
  act_map : ∀ {m n : Nat} (θ : SimplexHom m n) (g : G.Carrier) (x : toSSet.obj n),
    toSSet.map θ (act n g x) = act m g (toSSet.map θ x)

/-- G-equivariant morphism of G-simplicial sets. -/
structure GSSetHom {G : DiscGroup} (X Y : GSSet G) where
  toSSetHom : SSetHom X.toSSet Y.toSSet
  equiv : ∀ (n : Nat) (g : G.Carrier) (x : X.toSSet.obj n),
    toSSetHom.app n (X.act n g x) = Y.act n g (toSSetHom.app n x)

/-- Composition of G-equivariant morphisms. -/
def gssetComp {G : DiscGroup} {X Y Z : GSSet G} (g : GSSetHom Y Z) (f : GSSetHom X Y) :
    GSSetHom X Z where
  toSSetHom := ssetComp g.toSSetHom f.toSSetHom
  equiv := fun n a x => by
    dsimp only [ssetComp]
    rw [f.equiv n a x, g.equiv n a]

/-- Levelwise monomorphism (injective cofibration) in sSet^G. -/
def IsGMono {G : DiscGroup} {A B : GSSet G} (i : GSSetHom A B) : Prop :=
  ∀ (n : Nat) (x y : A.toSSet.obj n), i.toSSetHom.app n x = i.toSSetHom.app n y → x = y

/-- Right lifting property in sSet^G: f has RLP against i. -/
def GSSetRLP {G : DiscGroup} {A B X Y : GSSet G} (i : GSSetHom A B) (f : GSSetHom X Y) : Prop :=
  ∀ (u : GSSetHom A X) (v : GSSetHom B Y),
    gssetComp f u = gssetComp v i →
    ∃ l : GSSetHom B X, gssetComp l i = u ∧ gssetComp f l = v

/-- Injective trivial fibration: RLP against all G-monomorphisms. -/
def IsInjTrivFib {G : DiscGroup} {X Y : GSSet G} (f : GSSetHom X Y) : Prop :=
  ∀ (A B : GSSet G) (i : GSSetHom A B), IsGMono i → GSSetRLP i f

/-- Injective fibration: RLP against all G-monomorphisms whose underlying map is a
    simplicial homotopy equivalence. -/
def IsInjFib {G : DiscGroup} {X Y : GSSet G} (f : GSSetHom X Y) : Prop :=
  ∀ (A B : GSSet G) (i : GSSetHom A B),
    IsGMono i → IsSimpHtpyEquiv i.toSSetHom → GSSetRLP i f

/-- H-fixed point simplicial set X^H for a subgroup H <= G. -/
def fixedSSet {G : DiscGroup} (H : DiscSubgroup G) (X : GSSet G) : SSet where
  obj := fun n => { x : X.toSSet.obj n // ∀ h : G.Carrier, H.mem h → X.act n h x = x }
  map := fun θ x => ⟨X.toSSet.map θ x.val, fun h hh => by
    rw [← X.act_map θ h x.val, x.property h hh]⟩
  map_id := fun n x => by
    cases x with | mk v p => dsimp only; congr 1; exact X.toSSet.map_id n v
  map_comp := fun g f x => by
    cases x with | mk v p => dsimp only; congr 1; exact X.toSSet.map_comp g f v

/-- Induced map f^H : X^H -> Y^H on H-fixed points. -/
def fixedMap {G : DiscGroup} (H : DiscSubgroup G) {X Y : GSSet G} (f : GSSetHom X Y) :
    SSetHom (fixedSSet H X) (fixedSSet H Y) where
  app := fun n x => ⟨f.toSSetHom.app n x.val, fun h hh => by
    rw [← f.equiv n h x.val, x.property h hh]⟩
  nat := fun θ x => by
    dsimp only [fixedSSet]
    congr 1
    exact f.toSSetHom.nat θ x.val

/-- Left coset equivalence relation g1 ~_H g2 iff g1^{-1} g2 in H. -/
def cosetSetoid {G : DiscGroup} (H : DiscSubgroup G) : Setoid G.Carrier where
  r := fun g1 g2 => H.mem (G.mul (G.inv g1) g2)
  iseqv := {
    refl := fun g => by rw [G.mul_left_inv]; exact H.one_mem
    symm := fun {a b} hab => by
      have h1 : G.mul (G.inv b) a = G.inv (G.mul (G.inv a) b) := by
        have hmul : G.mul (G.mul (G.inv b) a) (G.mul (G.inv a) b) = G.one := by
          rw [G.mul_assoc, ← G.mul_assoc a (G.inv a) b]
          have hri : G.mul a (G.inv a) = G.one := by
            have h2 := G.mul_left_inv (G.inv a)
            have h3 := congrArg (fun z => G.mul z (G.mul a (G.inv a))) h2
            rw [G.one_mul, G.mul_assoc, ← G.mul_assoc (G.inv a) a (G.inv a),
                G.mul_left_inv, G.one_mul, G.mul_left_inv] at h3
            exact h3.symm
          rw [hri, G.one_mul, G.mul_left_inv]
        have h4 := congrArg (fun z => G.mul z (G.inv (G.mul (G.inv a) b))) hmul
        rw [G.one_mul, G.mul_assoc] at h4
        have hri2 : G.mul (G.mul (G.inv a) b) (G.inv (G.mul (G.inv a) b)) = G.one := by
          have h5 := G.mul_left_inv (G.inv (G.mul (G.inv a) b))
          have h6 := congrArg (fun z => G.mul z (G.mul (G.mul (G.inv a) b) (G.inv (G.mul (G.inv a) b)))) h5
          rw [G.one_mul, G.mul_assoc, ← G.mul_assoc (G.inv (G.mul (G.inv a) b)) (G.mul (G.inv a) b),
              G.mul_left_inv, G.one_mul, G.mul_left_inv] at h6
          exact h6.symm
        rw [hri2, G.mul_one] at h4
        exact h4
      rw [h1]
      exact H.inv_mem hab
    trans := fun {a b c} hab hbc => by
      have h1 : G.mul (G.inv a) c = G.mul (G.mul (G.inv a) b) (G.mul (G.inv b) c) := by
        rw [G.mul_assoc, ← G.mul_assoc b (G.inv b) c]
        have hri : G.mul b (G.inv b) = G.one := by
          have h2 := G.mul_left_inv (G.inv b)
          have h3 := congrArg (fun z => G.mul z (G.mul b (G.inv b))) h2
          rw [G.one_mul, G.mul_assoc, ← G.mul_assoc (G.inv b) b (G.inv b),
              G.mul_left_inv, G.one_mul, G.mul_left_inv] at h3
          exact h3.symm
        rw [hri, G.one_mul]
      rw [h1]
      exact H.mul_mem hab hbc
  }

/-- Left coset space G/H. -/
def Coset {G : DiscGroup} (H : DiscSubgroup G) : Type := Quotient (cosetSetoid H)

/-- Left G-action on G/H. -/
def cosetAct {G : DiscGroup} (H : DiscSubgroup G) (g : G.Carrier) : Coset H → Coset H :=
  Quotient.lift (fun x => Quotient.mk (cosetSetoid H) (G.mul g x)) (fun a b hab => by
    apply Quotient.sound
    change H.mem (G.mul (G.inv (G.mul g a)) (G.mul g b))
    have hinv : G.mul (G.inv (G.mul g a)) (G.mul g b) = G.mul (G.inv a) b := by
      have h1 : G.mul (G.mul (G.inv a) (G.inv g)) (G.mul g a) = G.one := by
        rw [G.mul_assoc, ← G.mul_assoc (G.inv g) g a, G.mul_left_inv, G.one_mul, G.mul_left_inv]
      have h2 := congrArg (fun z => G.mul z (G.inv (G.mul g a))) h1
      rw [G.one_mul, G.mul_assoc] at h2
      have hri : G.mul (G.mul g a) (G.inv (G.mul g a)) = G.one := by
        have h3 := G.mul_left_inv (G.inv (G.mul g a))
        have h4 := congrArg (fun z => G.mul z (G.mul (G.mul g a) (G.inv (G.mul g a)))) h3
        rw [G.one_mul, G.mul_assoc, ← G.mul_assoc (G.inv (G.mul g a)) (G.mul g a),
            G.mul_left_inv, G.one_mul, G.mul_left_inv] at h4
        exact h4.symm
      rw [hri, G.mul_one] at h2
      rw [← h2, G.mul_assoc, ← G.mul_assoc (G.inv g) g b, G.mul_left_inv, G.one_mul]
    rw [hinv]
    exact hab)

/-- Orbit-coproduct G-simplicial set (G/H) x K. -/
def orbitProd {G : DiscGroup} (H : DiscSubgroup G) (K : SSet) : GSSet G where
  toSSet := {
    obj := fun n => Coset H × K.obj n
    map := fun θ p => (p.1, K.map θ p.2)
    map_id := fun n p => by cases p; dsimp only; rw [K.map_id]
    map_comp := fun g f p => by cases p; dsimp only; rw [K.map_comp]
  }
  act := fun _ g p => (cosetAct H g p.1, p.2)
  act_one := fun _ p => by
    cases p with
    | mk q x =>
      refine Prod.ext ?_ rfl
      refine Quotient.inductionOn q (fun a => ?_)
      change Quotient.mk (cosetSetoid H) (G.mul G.one a) = Quotient.mk (cosetSetoid H) a
      rw [G.one_mul]
  act_mul := fun _ g1 g2 p => by
    cases p with
    | mk q x =>
      refine Prod.ext ?_ rfl
      refine Quotient.inductionOn q (fun a => ?_)
      change Quotient.mk (cosetSetoid H) (G.mul (G.mul g1 g2) a) =
             Quotient.mk (cosetSetoid H) (G.mul g1 (G.mul g2 a))
      rw [G.mul_assoc]
  act_map := fun _ _ _ => rfl

/-- Induced G-map (G/H) x i : (G/H) x K -> (G/H) x L. -/
def orbitProdMap {G : DiscGroup} (H : DiscSubgroup G) {K L : SSet} (i : SSetHom K L) :
    GSSetHom (orbitProd H K) (orbitProd H L) where
  toSSetHom := {
    app := fun n p => (p.1, i.app n p.2)
    nat := fun θ p => by dsimp only [orbitProd]; rw [i.nat θ p.2]
  }
  equiv := fun _ _ _ => rfl

/-- Terminal G-simplicial set Delta^0 with trivial G-action. -/
def terminalGSSet (G : DiscGroup) : GSSet G where
  toSSet := {
    obj := fun _ => Unit
    map := fun _ _ => ()
    map_id := fun _ _ => rfl
    map_comp := fun _ _ _ => rfl
  }
  act := fun _ _ _ => ()
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  act_map := fun _ _ _ => rfl

/-- Main theorem of MathOverflow 184665 (Fibrations of the injective model structure on G-simplicial sets):
    (1) Trivial fibrations vs. H-fixed points: for every discrete group G and G-map f : X -> Y,
        f has RLP against all orbit-boundary inclusions (G/H) x dDelta^n -> (G/H) x Delta^n
        if and only if f^H : X^H -> Y^H is a trivial Kan fibration for every subgroup H <= G;
        in particular, every injective trivial fibration induces a trivial Kan fibration on
        H-fixed points for every subgroup H <= G.
    (2) Necessity for injective fibrations: every injective fibration f : X -> Y induces a
        Kan fibration f^H : X^H -> Y^H on H-fixed points for every subgroup H <= G.
    (3) Strict insufficiency (Charles Rezk obstruction, negative witness): there exists a
        discrete group G and a G-map f : X -> * such that f^H : X^H -> *^H is a Kan fibration
        for every subgroup H <= G, yet f is NOT an injective fibration.
    (4) Non-trivial positive witness: there exists a discrete group G and a G-map f : X -> *
        such that f IS an injective fibration, is NOT an injective trivial fibration, and
        the G-action on X_0 is non-trivial. -/
theorem main :
    -- (1) Characterization of generating injective trivial fibrations & necessity for all trivial fibrations
    (∀ (G : DiscGroup) (X Y : GSSet G) (f : GSSetHom X Y),
      ((∀ (H : DiscSubgroup G) (n : Nat), GSSetRLP (orbitProdMap H (boundaryIncl n)) f) ↔
        (∀ H : DiscSubgroup G, IsTrivKanFib (fixedMap H f))) ∧
      (IsInjTrivFib f → ∀ H : DiscSubgroup G, IsTrivKanFib (fixedMap H f))) ∧
    -- (2) Necessity of H-fixed-point Kan fibrations for injective fibrations
    (∀ (G : DiscGroup) (X Y : GSSet G) (f : GSSetHom X Y),
      IsInjFib f → ∀ H : DiscSubgroup G, IsKanFib (fixedMap H f)) ∧
    -- (3) Strict insufficiency (Charles Rezk obstruction): Kan on all H-fixed points, not an injective fibration
    (∃ (G : DiscGroup) (X : GSSet G) (f : GSSetHom X (terminalGSSet G)),
      (∀ H : DiscSubgroup G, IsKanFib (fixedMap H f)) ∧
      ¬ IsInjFib f) ∧
    -- (4) Non-trivial positive witness: genuine injective fibration, not a trivial fibration, non-trivial G-action
    (∃ (G : DiscGroup) (X : GSSet G) (f : GSSetHom X (terminalGSSet G)),
      IsInjFib f ∧
      ¬ IsInjTrivFib f ∧
      (∃ (g : G.Carrier) (x : X.toSSet.obj 0), X.act 0 g x ≠ x)) := by
  sorry

end OMA.S_mo_184665
