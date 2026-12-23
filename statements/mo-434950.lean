import Mathlib

/-!
# Operads whose algebras in every cocartesian monoidal category are just objects

Source: https://mathoverflow.net/questions/434950

The asker considers the forgetful functor `Alg_O(D) → D` for an operad `O` and a cocartesian monoidal
category `D` (monoidal structure given by the coproduct), notes that it is an equivalence for
`O = E_1, E_∞` and, by Schlank-Yanovski, for every reduced operad (`O(0) = O(1) = *`), and asks for
which operads `O` this holds for all cocartesian `D`; maybe it holds even more generally.

We answer the question completely for ordinary (`Set`-valued, single-coloured, symmetric) operads and
ordinary categories.  An operad is given in the standard species form: a set `ops S` of operations
with inputs labelled by each finite type `S`, relabelling along bijections (`map`), a unit
`unit ∈ ops PUnit` and composition `comp : ops S → (∀ s, ops (T s)) → ops (Σ s, T s)`, subject to
functoriality, the two unit laws, associativity and the two equivariance laws (all up to the canonical
bijections of index types).  For `D` with finite coproducts, an algebra is an object `X` with maps
`act o : ∐_{s : S} X ⟶ X` such that `act unit` is the canonical map, `act (map σ o)` is `act o`
precomposed with the relabelling of summands, and `act (comp o p) = (∐_s act (p s)) ≫ act o` (after the
canonical reassociation of the coproduct); morphisms commute with the actions.

Answer (theorem `main`): the forgetful functor `Alg_O(D) ⥤ D` is an equivalence for every (locally small)
category `D` with finite coproducts if and only if
1. if `O` has no constants (`ops PEmpty` empty), then every operation of `O` is unary; and
2. the monoid of unary operations `ops PUnit` (product `mul u v = u ∘ v`) becomes trivial as soon as one
   identifies the unary operations obtained from one operation `o` by plugging different constants
   (`ins o s c`: all inputs of `o` other than `s` filled with the constants `c`).  Formally: every
   multiplicative map `h` from `ops PUnit` to a monoid with `h unit = 1` and `h (ins o s c) = h (ins o s c')`
   for all `o, s, c, c'` is identically `1`.

In particular every reduced operad qualifies (the Schlank-Yanovski condition, covering `E_1` and `E_∞`),
as does the initial operad.  Among operads with at most one constant these are the only ones (with one
constant the identification is vacuous, so condition 2 says `O(1)` is trivial; with none, condition 1
forces `O` to be the initial operad).  With two or more constants there are non-reduced examples, so the
answer to the asker's hope (true more generally?) is yes: the second part of `main` shows that the
endomorphism operad of a two-element set (all Boolean functions `(S → Bool) → Bool`; it has two
constants and four unary operations, so it is not reduced) has the property.  Another example is the
operad of monoids with an extra distinguished element `b`: plugging `b` or `1` into the multiplication
gives `x ↦ x * b` or the identity.  The statement is the classical (1-categorical, `Set`-enriched) case
of the question; the higher-categorical version is not addressed.
-/

namespace OMA.S_mo_434950

open CategoryTheory CategoryTheory.Limits

/-- A symmetric operad in `Set`, in species form (inputs labelled by finite types). -/
structure Operad where
  /-- The operations whose inputs are labelled by the finite type `S`. -/
  ops : (S : Type) → [Finite S] → Type
  /-- Relabelling inputs along a bijection (the symmetric-group actions). -/
  map : {S S' : Type} → [Finite S] → [Finite S'] → (S ≃ S') → ops S → ops S'
  /-- The identity operation. -/
  unit : ops PUnit
  /-- Operadic composition: plug `p s` into the input `s` of `o`. -/
  comp : {S : Type} → [Finite S] → {T : S → Type} → [∀ s, Finite (T s)] →
    ops S → (∀ s, ops (T s)) → ops (Σ s, T s)
  map_refl : ∀ {S : Type} [Finite S] (o : ops S), map (Equiv.refl S) o = o
  map_trans : ∀ {S S' S'' : Type} [Finite S] [Finite S'] [Finite S''] (e : S ≃ S') (e' : S' ≃ S'')
    (o : ops S), map (e.trans e') o = map e' (map e o)
  comp_unit : ∀ {S : Type} [Finite S] (o : ops S),
    comp o (fun _ => unit) = map (Equiv.sigmaPUnit S).symm o
  unit_comp : ∀ {T : Type} [Finite T] (p : ops T),
    comp (T := fun _ => T) unit (fun _ => p) = map (Equiv.uniqueSigma (fun _ : PUnit => T)).symm p
  assoc : ∀ {S : Type} [Finite S] {T : S → Type} [∀ s, Finite (T s)] {U : (Σ s, T s) → Type}
    [∀ x, Finite (U x)] (o : ops S) (p : ∀ s, ops (T s)) (q : ∀ x, ops (U x)),
    comp (comp o p) q =
      map (Equiv.sigmaAssoc (fun s t => U ⟨s, t⟩)).symm (comp o (fun s => comp (p s) (fun t => q ⟨s, t⟩)))
  comp_map_left : ∀ {S S' : Type} [Finite S] [Finite S'] {T : S' → Type} [∀ s, Finite (T s)]
    (σ : S ≃ S') (o : ops S) (p : ∀ s', ops (T s')),
    comp (map σ o) p = map (Equiv.sigmaCongrLeft σ) (comp o (fun s => p (σ s)))
  comp_map_right : ∀ {S : Type} [Finite S] {T T' : S → Type} [∀ s, Finite (T s)]
    [∀ s, Finite (T' s)] (o : ops S) (τ : ∀ s, T s ≃ T' s) (p : ∀ s, ops (T s)),
    comp o (fun s => map (τ s) (p s)) = map (Equiv.sigmaCongrRight τ) (comp o p)

namespace Operad

/-- Composition of unary operations: `mul u v = u ∘ v`. -/
def mul (O : Operad) (u v : O.ops PUnit) : O.ops PUnit :=
  O.map (Equiv.sigmaPUnit PUnit) (O.comp u (fun _ => v))

/-- The bijection `PUnit ≃ PLift (s' = s)` when `s' = s`. -/
def eqUnit {S : Type} {s' s : S} (h : s' = s) : PUnit ≃ PLift (s' = s) where
  toFun _ := ⟨h⟩
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection `PEmpty ≃ PLift (s' = s)` when `s' ≠ s`. -/
def neEmpty {S : Type} {s' s : S} (h : ¬ s' = s) : PEmpty ≃ PLift (s' = s) where
  toFun x := x.elim
  invFun x := absurd x.down h
  left_inv x := x.elim
  right_inv x := absurd x.down h

/-- The bijection `(Σ s', PLift (s' = s)) ≃ PUnit`. -/
def sigmaEqUnit {S : Type} (s : S) : (Σ s' : S, PLift (s' = s)) ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨s, ⟨rfl⟩⟩
  left_inv x := by
    obtain ⟨s', ⟨h⟩⟩ := x
    subst h
    rfl
  right_inv _ := rfl

/-- The unary operation obtained from `o` by filling every input `s' ≠ s` with the constant `c s'`. -/
noncomputable def ins (O : Operad) {S : Type} [Finite S] (o : O.ops S) (s : S)
    (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) : O.ops PUnit := by
  classical
  exact O.map (sigmaEqUnit s) (O.comp (T := fun s' => PLift (s' = s)) o
    (fun s' => if h : s' = s then O.map (eqUnit h) O.unit else O.map (neEmpty h) (c s' h)))

/-- The endomorphism operad of a type `Y`: the operations with inputs labelled by `S` are all
functions `(S → Y) → Y`, with substitution as composition. -/
def endOperad (Y : Type) : Operad where
  ops := fun S _ => (S → Y) → Y
  map := fun σ o v => o (v ∘ σ)
  unit := fun v => v PUnit.unit
  comp := fun o p v => o (fun s => p s (fun t => v ⟨s, t⟩))
  map_refl _ := rfl
  map_trans _ _ _ := rfl
  comp_unit _ := rfl
  unit_comp _ := rfl
  assoc _ _ _ := rfl
  comp_map_left _ _ _ := rfl
  comp_map_right _ _ _ := rfl

end Operad

/-- An algebra over the operad `O` in the category `D`, with respect to the cocartesian monoidal
structure (the `S`-fold tensor power of `X` is the coproduct `∐_{s : S} X`). -/
structure Alg (O : Operad) (D : Type 1) [Category.{0} D] [HasFiniteCoproducts D] where
  /-- The underlying object. -/
  X : D
  /-- The action of an operation with inputs labelled by `S`. -/
  act : ∀ {S : Type} [Finite S], O.ops S → ((∐ fun _ : S => X) ⟶ X)
  act_unit : act O.unit = Limits.Sigma.desc (fun _ => 𝟙 X)
  act_map : ∀ {S S' : Type} [Finite S] [Finite S'] (σ : S ≃ S') (o : O.ops S),
    act (O.map σ o) = Limits.Sigma.desc (fun s' => Limits.Sigma.ι (fun _ : S => X) (σ.symm s')) ≫ act o
  act_comp : ∀ {S : Type} [Finite S] {T : S → Type} [∀ s, Finite (T s)] (o : O.ops S)
    (p : ∀ s, O.ops (T s)),
    act (O.comp o p) =
      Limits.Sigma.desc (fun x : (Σ s, T s) =>
        Limits.Sigma.ι (fun _ : T x.1 => X) x.2 ≫ act (p x.1) ≫ Limits.Sigma.ι (fun _ : S => X) x.1) ≫ act o

namespace Alg

variable {O : Operad} {D : Type 1} [Category.{0} D] [HasFiniteCoproducts D]

/-- Morphisms of algebras: maps of underlying objects commuting with all the actions. -/
structure Hom (A B : Alg O D) where
  /-- The underlying morphism. -/
  f : A.X ⟶ B.X
  comm : ∀ {S : Type} [Finite S] (o : O.ops S), A.act o ≫ f = Limits.Sigma.map (fun _ => f) ≫ B.act o

instance category : Category (Alg O D) where
  Hom := Hom
  id A := ⟨𝟙 A.X, fun o => by rw [Category.comp_id, Limits.Sigma.map_id, Category.id_comp]⟩
  comp f g := ⟨f.f ≫ g.f, fun o => by
    rw [← Category.assoc, f.comm, Category.assoc, g.comm, ← Category.assoc, Limits.Sigma.map_comp_map]⟩
  id_comp f := by
    obtain ⟨f, c⟩ := f
    show Hom.mk _ _ = Hom.mk _ _
    congr 1
    exact Category.id_comp f
  comp_id f := by
    obtain ⟨f, c⟩ := f
    show Hom.mk _ _ = Hom.mk _ _
    congr 1
    exact Category.comp_id f
  assoc f g h := by
    obtain ⟨f, c⟩ := f
    obtain ⟨g, c'⟩ := g
    obtain ⟨h, c''⟩ := h
    show Hom.mk _ _ = Hom.mk _ _
    congr 1
    exact Category.assoc f g h

/-- The forgetful functor from `O`-algebras in `D` to `D`. -/
def forget (O : Operad) (D : Type 1) [Category.{0} D] [HasFiniteCoproducts D] : Alg O D ⥤ D where
  obj A := A.X
  map f := Hom.f f

end Alg

theorem main :
    (∀ O : Operad,
      (∀ (D : Type 1) [Category.{0} D] [HasFiniteCoproducts D], (Alg.forget O D).IsEquivalence) ↔
        ((IsEmpty (O.ops PEmpty) → ∀ (S : Type) [Finite S], Nonempty (O.ops S) → Nat.card S = 1) ∧
          ∀ (N : Type) [Monoid N] (h : O.ops PUnit → N), h O.unit = 1 →
            (∀ u v, h (O.mul u v) = h u * h v) →
            (∀ (S : Type) [Finite S] (o : O.ops S) (s : S) (c c' : ∀ s' : S, s' ≠ s → O.ops PEmpty),
              h (O.ins o s c) = h (O.ins o s c')) →
            ∀ u, h u = 1)) ∧
    (Nontrivial ((Operad.endOperad Bool).ops PUnit) ∧
      ∀ (D : Type 1) [Category.{0} D] [HasFiniteCoproducts D],
        (Alg.forget (Operad.endOperad Bool) D).IsEquivalence) := by
  sorry

end OMA.S_mo_434950
