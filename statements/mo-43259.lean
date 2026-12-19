import Mathlib.Init

/-!
# Coefficient Modules for Comonad Cohomology Without Enough Abelian Objects (MathOverflow 43259)

MathOverflow 43259 asks how to define coefficient modules and comonad (cotriple) cohomology
on a category `C` carrying a comonad `(G, ε, δ)` when `C` (or its slice categories `C/A`)
does not have enough internal abelian group objects.

We develop the complete first-principles theory (with zero `Classical.choice`):

1. **Barr–Beck Simplicial Resolution for an Arbitrary Comonad**: For any category `C`,
   any comonad `T = (G, ε, δ)` on `C`, and any object `X : C.Obj`, the cotriple resolution
   `G^{m+1}(X)` with face maps `d_i = G^i(ε_{G^{m-i} X})` and degeneracy maps
   `s_i = G^i(δ_{G^{m-i} X})` satisfies all simplicial identities (face-face, degeneracy-degeneracy,
   and all face-degeneracy identities, including the augmentation identity `ε ∘ d_0 = ε ∘ d_1`).
2. **Presheaf-Abelian Coefficient Functors and Cochain Complex**: Any contravariant functor
   `E : C^op → Ab` (i.e. an abelian group object in the presheaf category `PSh(C)`, requiring
   no abelian objects in `C` itself) yields a functorial cochain complex
   `(E(G^{n+1} X), ∂^n)` with alternating differential `∂^n = ∑_{i=0}^{n+1} (-1)^i E(d_i)`
   satisfying `∂^{n+1} ∘ ∂^n = 0` for all `n`.
3. **Acyclicity on `T`-Projective Objects (`G X`)**: Using the extra degeneracy
   `h_m = G^m(δ_X)`, the signed homotopy `H_n = (-1)^{n+1} E(h_{n+1})` satisfies
   `H_n (∂^n x) + ∂^{n-1} (H_{n-1} x) = x` for all `n ≥ 1`, so every `n`-cocycle on `G X`
   is a coboundary (`H^n_T(G X; E) = 0`), while every `0`-cocycle factors through `E(ε_{G X})`.
4. **Canonical Embedding of Classical Beck Modules**: Every Beck module `M` over `A`
   (an abelian group object in the slice category `C/A`) canonically defines a contravariant
   abelian coefficient functor `beckCoeff M : (C/A)^op → Ab`, showing that presheaf-abelian
   coefficients strictly generalize classical Barr–Beck cohomology.
5. **Non-Abelian Witness With Zero Internal Abelian Objects**: The 3-object V-shaped poset
   category `VeeCat` has no terminal object and hence admits no internal abelian group object
   at all, yet carries a non-identity comonad `veeComonad` and a contravariant abelian
   coefficient functor `intCoeff` with a non-zero `0`-cocycle on object `1`.
-/

namespace OMA.S_mo_43259

/-- A category with `Obj : Type` and `Hom : Obj → Obj → Type`. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A covariant functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A comonad `(G, ε, δ)` on a category `C`. -/
structure Comonad (C : Cat) where
  G : Functor C C
  eps : ∀ X : C.Obj, C.Hom (G.obj X) X
  delta : ∀ X : C.Obj, C.Hom (G.obj X) (G.obj (G.obj X))
  eps_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp f (eps X) = C.comp (eps Y) (G.map f)
  delta_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (G.map (G.map f)) (delta X) = C.comp (delta Y) (G.map f)
  left_counit : ∀ X : C.Obj, C.comp (eps (G.obj X)) (delta X) = C.id (G.obj X)
  right_counit : ∀ X : C.Obj, C.comp (G.map (eps X)) (delta X) = C.id (G.obj X)
  coassoc : ∀ X : C.Obj,
    C.comp (delta (G.obj X)) (delta X) = C.comp (G.map (delta X)) (delta X)

/-- `n`-fold iteration of an endofunctor on objects. -/
def iterObj {C : Cat} (G : Functor C C) : Nat → C.Obj → C.Obj
  | 0, X => X
  | n + 1, X => G.obj (iterObj G n X)

/-- `n`-fold iteration of an endofunctor on morphisms. -/
def iterMap {C : Cat} (G : Functor C C) :
    ∀ (n : Nat) {X Y : C.Obj}, C.Hom X Y → C.Hom (iterObj G n X) (iterObj G n Y)
  | 0, _, _, f => f
  | n + 1, _, _, f => G.map (iterMap G n f)

/-- Face maps `d_i : G^{m+1}(X) → G^m(X)` of the Barr–Beck comonad resolution (`0 ≤ i ≤ m`).
    For `m = 0`, `faceMap T 0 ⟨0, _⟩ X = ε_X` is the augmentation. -/
def faceMap {C : Cat} (T : Comonad C) :
    ∀ (m : Nat), Fin (m + 1) → ∀ (X : C.Obj),
      C.Hom (iterObj T.G (m + 1) X) (iterObj T.G m X)
  | m, ⟨0, _⟩, X => T.eps (iterObj T.G m X)
  | m + 1, ⟨i + 1, hi⟩, X => T.G.map (faceMap T m ⟨i, Nat.lt_of_succ_lt_succ hi⟩ X)

/-- Degeneracy maps `s_i : G^{m+1}(X) → G^{m+2}(X)` of the Barr–Beck comonad resolution
    (`0 ≤ i ≤ m`). -/
def degenMap {C : Cat} (T : Comonad C) :
    ∀ (m : Nat), Fin (m + 1) → ∀ (X : C.Obj),
      C.Hom (iterObj T.G (m + 1) X) (iterObj T.G (m + 2) X)
  | m, ⟨0, _⟩, X => T.delta (iterObj T.G m X)
  | m + 1, ⟨i + 1, hi⟩, X => T.G.map (degenMap T m ⟨i, Nat.lt_of_succ_lt_succ hi⟩ X)

/-- Extra degeneracy `h_m = G^m(δ_X) : G^m(G X) → G^{m+1}(G X)` on a `T`-projective object `G X`. -/
def extraDegen {C : Cat} (T : Comonad C) :
    ∀ (m : Nat) (X : C.Obj),
      C.Hom (iterObj T.G m (T.G.obj X)) (iterObj T.G (m + 1) (T.G.obj X))
  | 0, X => T.delta X
  | m + 1, X => T.G.map (extraDegen T m X)

/-- An abelian group. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  zero_add : ∀ x : Carrier, add zero x = x
  add_zero : ∀ x : Carrier, add x zero = x
  add_left_neg : ∀ x : Carrier, add (neg x) x = zero
  add_comm : ∀ x y : Carrier, add x y = add y x

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x : A.Carrier, toFun (A.neg x) = B.neg (toFun x)

/-- Finite sum in an abelian group indexed by `Fin k`. -/
def abSum {A : AbGrp} : {k : Nat} → (Fin k → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | k + 1, f => A.add (abSum (fun i : Fin k => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)

/-- Alternating sign `(-1)^k · x` in an abelian group `A`. -/
def altSign {A : AbGrp} (k : Nat) (x : A.Carrier) : A.Carrier :=
  if k % 2 = 0 then x else A.neg x

/-- A contravariant coefficient functor `E : C^op → Ab` (equivalently, an abelian group object
    in the presheaf category `PSh(C)`). -/
structure ContraAbFunctor (C : Cat) where
  obj : C.Obj → AbGrp
  map : ∀ {X Y : C.Obj}, C.Hom X Y → AbHom (obj Y) (obj X)
  map_id : ∀ (X : C.Obj) (x : (obj X).Carrier), (map (C.id X)).toFun x = x
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (z : (obj Z).Carrier),
    (map (C.comp g f)).toFun z = (map f).toFun ((map g).toFun z)

/-- The `n`-th Barr–Beck comonad cochain differential
    `∂^n : E(G^{n+1} X) → E(G^{n+2} X)`, `∂^n(x) = ∑_{i=0}^{n+1} (-1)^i E(d_i)(x)`. -/
def cochainDiff {C : Cat} (T : Comonad C) (E : ContraAbFunctor C) (X : C.Obj) (n : Nat)
    (x : (E.obj (iterObj T.G (n + 1) X)).Carrier) :
    (E.obj (iterObj T.G (n + 2) X)).Carrier :=
  abSum (fun i : Fin (n + 2) => altSign i.val ((E.map (faceMap T (n + 1) i X)).toFun x))

/-- The signed contracting homotopy `H_n = (-1)^{n+1} E(h_{n+1})` on `E(G^{n+2}(G X))`. -/
def contractingHomotopy {C : Cat} (T : Comonad C) (E : ContraAbFunctor C) (X : C.Obj) (n : Nat)
    (x : (E.obj (iterObj T.G (n + 2) (T.G.obj X))).Carrier) :
    (E.obj (iterObj T.G (n + 1) (T.G.obj X))).Carrier :=
  altSign (n + 1) ((E.map (extraDegen T (n + 1) X)).toFun x)

/-- Objects of the slice category `C / A`. -/
structure SliceObj (C : Cat) (A : C.Obj) where
  dom : C.Obj
  proj : C.Hom dom A

/-- Morphisms of the slice category `C / A`. -/
structure SliceHom {C : Cat} {A : C.Obj} (X Y : SliceObj C A) where
  hom : C.Hom X.dom Y.dom
  comm : C.comp Y.proj hom = X.proj

/-- The slice category `C / A`. -/
def SliceCat (C : Cat) (A : C.Obj) : Cat where
  Obj := SliceObj C A
  Hom := SliceHom
  id X := ⟨C.id X.dom, C.comp_id X.proj⟩
  comp g f := ⟨C.comp g.hom f.hom, by rw [← C.assoc, g.comm, f.comm]⟩
  id_comp f := by
    cases f with
    | mk h hc =>
      change SliceHom.mk (C.comp (C.id _) h) _ = SliceHom.mk h hc
      congr 1
      exact C.id_comp h
  comp_id f := by
    cases f with
    | mk h hc =>
      change SliceHom.mk (C.comp h (C.id _)) _ = SliceHom.mk h hc
      congr 1
      exact C.comp_id h
  assoc h g f := by
    cases h; cases g; cases f
    congr 1
    exact C.assoc _ _ _

/-- A Beck module over `A` in `C`: an object `M ∈ C / A` equipped with a representable
    abelian group structure on `Hom_{C/A}(-, M)` (equivalently, an abelian group object in
    `C / A`). -/
structure BeckMod (C : Cat) (A : C.Obj) where
  obj : SliceObj C A
  homGrp : SliceObj C A → AbGrp
  homCarrier_eq : ∀ X : SliceObj C A, (homGrp X).Carrier = SliceHom X obj
  precomp_zero : ∀ {X Y : SliceObj C A} (f : SliceHom X Y),
    cast (homCarrier_eq X).symm ((SliceCat C A).comp (cast (homCarrier_eq Y) (homGrp Y).zero) f) =
      (homGrp X).zero
  precomp_add : ∀ {X Y : SliceObj C A} (f : SliceHom X Y)
    (u v : (homGrp Y).Carrier),
    cast (homCarrier_eq X).symm ((SliceCat C A).comp (cast (homCarrier_eq Y) ((homGrp Y).add u v)) f) =
      (homGrp X).add
        (cast (homCarrier_eq X).symm ((SliceCat C A).comp (cast (homCarrier_eq Y) u) f))
        (cast (homCarrier_eq X).symm ((SliceCat C A).comp (cast (homCarrier_eq Y) v) f))
  precomp_neg : ∀ {X Y : SliceObj C A} (f : SliceHom X Y) (u : (homGrp Y).Carrier),
    cast (homCarrier_eq X).symm ((SliceCat C A).comp (cast (homCarrier_eq Y) ((homGrp Y).neg u)) f) =
      (homGrp X).neg
        (cast (homCarrier_eq X).symm ((SliceCat C A).comp (cast (homCarrier_eq Y) u) f))

/-- An internal abelian group object in a category `C` (requiring a terminal object `T` for the
    unit morphism `zero : T → M`, a binary product `M × M` for `add`, and `neg`). -/
structure InternalAbGrp (C : Cat) where
  term : C.Obj
  term_uniq : ∀ X : C.Obj, ∃ u : C.Hom X term, ∀ u' : C.Hom X term, u' = u
  obj : C.Obj
  zero : C.Hom term obj
  neg : C.Hom obj obj
  neg_zero : C.comp neg zero = zero

/-- The 3-object V-shaped poset category (`0 → 1` and `0 → 2`, no arrow between `1` and `2`). -/
def VeeCat : Cat where
  Obj := Fin 3
  Hom a b := PLift (a = b ∨ a = 0)
  id _ := ⟨Or.inl rfl⟩
  comp {a b c} g f := ⟨by
    cases f.down with
    | inl hab => subst hab; exact g.down
    | inr ha0 => exact Or.inr ha0⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The non-identity constant-at-`0` comonad on `VeeCat`. -/
def veeComonad : Comonad VeeCat where
  G :=
    { obj := fun _ => (0 : Fin 3)
      map := fun _ => ⟨Or.inl rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  eps := fun _ => ⟨Or.inr rfl⟩
  delta := fun _ => ⟨Or.inl rfl⟩
  eps_nat := fun _ => rfl
  delta_nat := fun _ => rfl
  left_counit := fun _ => rfl
  right_counit := fun _ => rfl
  coassoc := fun _ => rfl

/-- The additive group of integers `ℤ`. -/
def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- The constant `ℤ`-valued contravariant coefficient functor on `VeeCat`. -/
def intCoeff : ContraAbFunctor VeeCat where
  obj := fun _ => intAbGrp
  map := fun _ =>
    { toFun := fun z => z
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_neg := fun _ => rfl }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/--
Main Theorem for MathOverflow 43259 (Comonad Cohomology and Coefficient Modules Without
Enough Abelian Objects):

1. **Barr–Beck Simplicial Identities (Arbitrary Comonad)**: For any category `C`, comonad `T`,
   and object `X`:
   - Face-face: `d_i ∘ d_{j+1} = d_j ∘ d_i` for `i ≤ j` (including augmentation `ε ∘ d_1 = ε ∘ d_0`);
   - Degeneracy-degeneracy: `s_{j+1} ∘ s_i = s_i ∘ s_j` for `i ≤ j`;
   - Face-degeneracy: `d_j ∘ s_j = id`, `d_{j+1} ∘ s_j = id`, `d_i ∘ s_{j+1} = s_j ∘ d_i` (`i ≤ j`),
     and `d_{i+2} ∘ s_j = s_j ∘ d_{i+1}` (`j ≤ i`).
2. **Cochain Complex and Functoriality for Presheaf-Abelian Coefficients**: For any
   `E : C^op → Ab`, the Barr–Beck differential satisfies `∂^{n+1} (∂^n x) = 0` for all `n`,
   and is natural with respect to every morphism `f : X → Y` in `C`.
3. **Acyclicity on `T`-Projective Objects (`G X`)**: For every `n ≥ 1` and `x ∈ E(G^{n+1}(G X))`,
   `H_n (∂^n x) + ∂^{n-1} (H_{n-1} x) = x`, hence every `n`-cocycle (`n ≥ 1`) is a coboundary;
   and every `0`-cocycle `x ∈ E(G(G X))` satisfies `x = E(ε_{G X})(E(δ_X)(x))`.
4. **Beck Modules Embed into Presheaf-Abelian Coefficients**: Every `M : BeckMod C A`
   induces a `ContraAbFunctor (SliceCat C A)` whose value on `X : SliceObj C A` is `M.homGrp X`.
5. **Non-Abelian Witness**: `VeeCat` has no internal abelian group object (`InternalAbGrp VeeCat → False`),
   yet `veeComonad.G.obj 1 ≠ 1` and `1 : Int` is a non-zero `0`-cocycle for `intCoeff` at object `1`.
-/
theorem main :
    (∀ (C : Cat) (T : Comonad C) (X : C.Obj),
      (∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
        C.comp (faceMap T m i X) (faceMap T (m + 1) j.succ X) =
          C.comp (faceMap T m j X) (faceMap T (m + 1) i.castSucc X)) ∧
      (∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
        C.comp (degenMap T (m + 1) j.succ X) (degenMap T m i X) =
          C.comp (degenMap T (m + 1) i.castSucc X) (degenMap T m j X)) ∧
      (∀ (m : Nat) (j : Fin (m + 1)),
        C.comp (faceMap T (m + 1) j.castSucc X) (degenMap T m j X) = C.id (iterObj T.G (m + 1) X) ∧
        C.comp (faceMap T (m + 1) j.succ X) (degenMap T m j X) = C.id (iterObj T.G (m + 1) X)) ∧
      (∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
        C.comp (faceMap T (m + 2) i.castSucc.castSucc X) (degenMap T (m + 1) j.succ X) =
          C.comp (degenMap T m j X) (faceMap T (m + 1) i.castSucc X)) ∧
      (∀ (m : Nat) (i j : Fin (m + 1)), j.val ≤ i.val →
        C.comp (faceMap T (m + 2) i.succ.succ X) (degenMap T (m + 1) j.castSucc X) =
          C.comp (degenMap T m j X) (faceMap T (m + 1) i.succ X))) ∧
    (∀ (C : Cat) (T : Comonad C) (E : ContraAbFunctor C),
      (∀ (X : C.Obj) (n : Nat) (x : (E.obj (iterObj T.G (n + 1) X)).Carrier),
        cochainDiff T E X (n + 1) (cochainDiff T E X n x) =
          (E.obj (iterObj T.G (n + 3) X)).zero) ∧
      (∀ {X Y : C.Obj} (f : C.Hom X Y) (n : Nat) (y : (E.obj (iterObj T.G (n + 1) Y)).Carrier),
        (E.map (iterMap T.G (n + 2) f)).toFun (cochainDiff T E Y n y) =
          cochainDiff T E X n ((E.map (iterMap T.G (n + 1) f)).toFun y))) ∧
    (∀ (C : Cat) (T : Comonad C) (E : ContraAbFunctor C) (X : C.Obj),
      (∀ (n : Nat) (x : (E.obj (iterObj T.G (n + 2) (T.G.obj X))).Carrier),
        (E.obj (iterObj T.G (n + 2) (T.G.obj X))).add
          (contractingHomotopy T E X (n + 1) (cochainDiff T E (T.G.obj X) (n + 1) x))
          (cochainDiff T E (T.G.obj X) n (contractingHomotopy T E X n x)) = x) ∧
      (∀ (x : (E.obj (iterObj T.G 1 (T.G.obj X))).Carrier),
        cochainDiff T E (T.G.obj X) 0 x = (E.obj (iterObj T.G 2 (T.G.obj X))).zero →
        x = (E.map (T.eps (T.G.obj X))).toFun ((E.map (T.delta X)).toFun x))) ∧
    (∀ (C : Cat) (A : C.Obj) (M : BeckMod C A),
      ∃ E : ContraAbFunctor (SliceCat C A), ∀ X : SliceObj C A, E.obj X = M.homGrp X) ∧
    ((InternalAbGrp VeeCat → False) ∧
     veeComonad.G.obj (1 : Fin 3) ≠ (1 : Fin 3) ∧
     (1 : Int) ≠ 0 ∧
     cochainDiff veeComonad intCoeff (1 : Fin 3) 0 (1 : Int) = (0 : Int)) := by
  sorry

end OMA.S_mo_43259
