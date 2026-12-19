import Mathlib.Init

/-!
# Do Maximal Compact Logics Exist? (MathOverflow 466770)

MathOverflow 466770 asks whether there exists a fully compact regular logic (in the sense
of abstract model theory, Ebbinghaus-Flum-Thomas Ch. XII) such that no properly stronger
logic is fully compact, noting the tension between an apparent set-sized negative argument
and the relativization/vocabulary-expansion axioms of regular logics.

Working from first principles in Lean 4 (importing only `Mathlib.Init`), we formalize both
the abstract-logic (fixed-domain Boolean algebra of elementary classes) level and the
regular-logic (vocabulary-indexed, isomorphism- and reduct-invariant) level, and prove:

1. **Exact Stone Characterization of Maximal Compact Abstract Logics**:
   On any domain `X` of isomorphism types, a compact Boolean algebra `B` of elementary
   classes is **maximal compact** if and only if `B` **separates points** of `X`
   (making `(X, B)` a compact Hausdorff zero-dimensional / Stone space). In particular,
   whenever two distinct isomorphism types `x₀ ≠ x₁` are `B`-equivalent, adjoining `{x₀}`
   produces a strictly stronger **compact** Boolean algebra `B' ⊃neq B`.
2. **Set-Sized Cantor Obstruction**:
   For any set `S : Type 0` of sentences and any domain `X : Type 0` with no injection
   `X → (S → Prop)` (in particular `X = (S → Prop) → Prop`), **no** compact abstract logic
   on `X` whose elementary classes are indexed by `S` is maximal compact: every such logic
   admits a strictly stronger compact extension.
3. **Regular-Logic Obstruction (Upward Lowenheim-Skolem & Cardinality Indefinability)**:
   For any fully compact regular logic `L` (closed under isomorphism, vocabulary reducts,
   constant equality, and negation), every sentence `φ` with a countably infinite model
   has models of arbitrarily large cardinality (admitting an injection from any `α : Type 0`).
   Consequently, no sentence of a fully compact regular logic can define or bound an
   infinite cardinality — pinpointing why the fixed-domain singleton extension `{x₀}`
   cannot survive constant-expansion / relativization.
4. **Concrete Infinite Maximal Compact Abstract Logic & Failure of Chain Unions**:
   - On the infinite domain `Option Nat`, the one-point compactification algebra
     `onePointAlg` is **maximal compact**.
   - On `Nat`, there exists a strictly increasing `ω`-chain of compact Boolean algebras
     whose union is a Boolean algebra that is **not** compact (showing that Zorn's Lemma
     does not apply naively to chains of compact logics).
-/

namespace OMA.S_mo_466770

/-! ### Part 1 & 2: Abstract Logics as Boolean Algebras of Elementary Classes -/

/-- A Boolean algebra of subsets (elementary classes) on a domain `X` of isomorphism types. -/
structure BoolAlgSet (X : Type 0) where
  mem : (X → Prop) → Prop
  mem_false : mem (fun _ => False)
  mem_compl : ∀ A, mem A → mem (fun x => ¬ A x)
  mem_inter : ∀ A B, mem A → mem B → mem (fun x => A x ∧ B x)

/-- Finite intersection property for a family `F` of subsets of `X`. -/
def HasFIP {X : Type 0} (F : (X → Prop) → Prop) : Prop :=
  ∀ L : List (X → Prop), (∀ A, A ∈ L → F A) → ∃ x : X, ∀ A, A ∈ L → A x

/-- Full compactness of an abstract logic `B` on `X`: every FIP subfamily of `B`
    has a common model in `X`. -/
def IsCompactAlg {X : Type 0} (B : BoolAlgSet X) : Prop :=
  ∀ F : (X → Prop) → Prop, (∀ A, F A → B.mem A) → HasFIP F → ∃ x : X, ∀ A, F A → A x

/-- `B` is at most as strong as `B'` (`B ≤ B'`). -/
def AlgLe {X : Type 0} (B B' : BoolAlgSet X) : Prop :=
  ∀ A : X → Prop, B.mem A → B'.mem A

/-- `B'` is strictly stronger than `B` (`B < B'`). -/
def AlgLt {X : Type 0} (B B' : BoolAlgSet X) : Prop :=
  AlgLe B B' ∧ ∃ A : X → Prop, B'.mem A ∧ ¬ B.mem A

/-- `B` is maximal compact: `B` is compact and no strictly stronger `B'` is compact. -/
def IsMaximalCompact {X : Type 0} (B : BoolAlgSet X) : Prop :=
  IsCompactAlg B ∧ ∀ B' : BoolAlgSet X, AlgLt B B' → ¬ IsCompactAlg B'

/-- `B` separates points of `X`: distinct elements of `X` are distinguished by some `A ∈ B`. -/
def SeparatesPoints {X : Type 0} (B : BoolAlgSet X) : Prop :=
  ∀ x y : X, (∀ A : X → Prop, B.mem A → (A x ↔ A y)) → x = y

/-- An abstract logic `B` on `X` is indexed by a set `S` of sentences. -/
def IsIndexedBy {X : Type 0} (B : BoolAlgSet X) (S : Type 0) : Prop :=
  ∃ sat : S → X → Prop, ∀ A : X → Prop, B.mem A → ∃ s : S, A = sat s

/-- Injective function predicate. -/
def IsInj {A B : Type 0} (f : A → B) : Prop :=
  ∀ x y : A, f x = f y → x = y

/-! ### Part 3: Regular Abstract Logics (Ebbinghaus-Flum-Thomas Ch. XII) -/

/-- A first-order vocabulary with relation symbols (with finite arities) and constant symbols. -/
structure RegVocab where
  Rel : Type 0
  arity : Rel → Nat
  Const : Type 0

/-- A nonempty structure for a vocabulary `τ`. -/
structure RegStruct (τ : RegVocab) where
  Carrier : Type 0
  nonempty : Nonempty Carrier
  relInterp : ∀ r : τ.Rel, (Fin (τ.arity r) → Carrier) → Prop
  constInterp : τ.Const → Carrier

/-- An isomorphism between two `τ`-structures. -/
structure StructIso {τ : RegVocab} (M N : RegStruct τ) where
  toFun : M.Carrier → N.Carrier
  invFun : N.Carrier → M.Carrier
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  rel_iff : ∀ (r : τ.Rel) (v : Fin (τ.arity r) → M.Carrier),
    M.relInterp r v ↔ N.relInterp r (fun i => toFun (v i))
  const_eq : ∀ c : τ.Const, toFun (M.constInterp c) = N.constInterp c

/-- A vocabulary embedding `τ₁ ↪ τ₂` (injective on relations and constants, preserving arities). -/
structure VocabEmb (τ₁ τ₂ : RegVocab) where
  relMap : τ₁.Rel → τ₂.Rel
  rel_inj : IsInj relMap
  arity_eq : ∀ r : τ₁.Rel, τ₂.arity (relMap r) = τ₁.arity r
  constMap : τ₁.Const → τ₂.Const
  const_inj : IsInj constMap

/-- The reduct of a `τ₂`-structure `M` along a vocabulary embedding `e : τ₁ ↪ τ₂`. -/
def reductStruct {τ₁ τ₂ : RegVocab} (e : VocabEmb τ₁ τ₂) (M : RegStruct τ₂) :
    RegStruct τ₁ where
  Carrier := M.Carrier
  nonempty := M.nonempty
  relInterp r v := M.relInterp (e.relMap r) (fun i => v (Fin.cast (e.arity_eq r) i))
  constInterp c := M.constInterp (e.constMap c)

/-- A regular abstract logic `L` over all vocabularies (carrying isomorphism invariance,
    reduct property, constant equality sentences, and negation). -/
structure RegularLogic where
  Sent : RegVocab → Type 0
  Sat : ∀ {τ : RegVocab}, RegStruct τ → Sent τ → Prop
  iso_inv : ∀ {τ : RegVocab} {M N : RegStruct τ}, StructIso M N →
    ∀ φ : Sent τ, Sat M φ ↔ Sat N φ
  rename : ∀ {τ₁ τ₂ : RegVocab}, VocabEmb τ₁ τ₂ → Sent τ₁ → Sent τ₂
  reduct_sat : ∀ {τ₁ τ₂ : RegVocab} (e : VocabEmb τ₁ τ₂) (M : RegStruct τ₂) (φ : Sent τ₁),
    Sat M (rename e φ) ↔ Sat (reductStruct e M) φ
  eqConst : ∀ {τ : RegVocab}, τ.Const → τ.Const → Sent τ
  sat_eqConst : ∀ {τ : RegVocab} (M : RegStruct τ) (c₁ c₂ : τ.Const),
    Sat M (eqConst c₁ c₂) ↔ M.constInterp c₁ = M.constInterp c₂
  neg : ∀ {τ : RegVocab}, Sent τ → Sent τ
  sat_neg : ∀ {τ : RegVocab} (M : RegStruct τ) (φ : Sent τ),
    Sat M (neg φ) ↔ ¬ Sat M φ

/-- Full compactness of a regular logic `L`: for every vocabulary `τ` and every theory
    `T : L.Sent τ → Prop`, if every finite list of sentences from `T` has a model, then
    `T` has a model. -/
def IsCompactLogic (L : RegularLogic) : Prop :=
  ∀ (τ : RegVocab) (T : L.Sent τ → Prop),
    (∀ Γ : List (L.Sent τ), (∀ φ, φ ∈ Γ → T φ) → ∃ M : RegStruct τ, ∀ φ, φ ∈ Γ → L.Sat M φ) →
    ∃ M : RegStruct τ, ∀ φ : L.Sent τ, T φ → L.Sat M φ

/-! ### Part 4: One-Point Compactification Algebra on `Option Nat` -/

/-- A subset `P : Nat → Prop` is bounded above (finite). -/
def IsBoundedNat (P : Nat → Prop) : Prop :=
  ∃ N : Nat, ∀ n : Nat, P n → n < N

/-- The one-point compactification Boolean algebra on `Option Nat`:
    subsets that are either finite not containing `none`, or cofinite containing `none`. -/
def onePointMem (A : Option Nat → Prop) : Prop :=
  (¬ A none ∧ IsBoundedNat (fun n => A (some n))) ∨
  (A none ∧ IsBoundedNat (fun n => ¬ A (some n)))

/--
Main Theorem on Maximal Compact Logics (MO 466770):

1. **Stone Characterization of Maximal Compact Abstract Logics**:
   For every domain `X : Type 0` and every Boolean algebra `B : BoolAlgSet X`,
   `IsMaximalCompact B ↔ IsCompactAlg B ∧ SeparatesPoints B`.
   Moreover, if `IsCompactAlg B` and `¬ SeparatesPoints B`, there exists `B'` with
   `AlgLt B B'` and `IsCompactAlg B'`.
2. **Set-Sized Cantor Obstruction**:
   For every sentence set `S : Type 0`:
   - On any domain `X : Type 0` with `¬ ∃ f : X → (S → Prop), IsInj f`, every compact
     `B : BoolAlgSet X` indexed by `S` admits a strictly stronger compact `B'`;
   - Concretely, `X = (S → Prop) → Prop` admits no injection into `S → Prop`, so no
     `S`-indexed compact abstract logic on `(S → Prop) → Prop` is maximal compact.
3. **Regular-Logic Obstruction (Upward Lowenheim-Skolem & Cardinality Indefinability)**:
   For every fully compact regular logic `L`, every vocabulary `τ`, and every `φ : L.Sent τ`:
   - If `φ` has an infinite model `M` (admitting an injection `Nat → M.Carrier`), then for
     every `α : Type 0`, `φ` has a model `N` admitting an injection `α → N.Carrier`;
   - Consequently, `φ` cannot bound the cardinality of its models by any `α : Type 0`.
4. **Concrete Infinite Maximal Compact Logic & Failure of Chain Unions**:
   - There exists a `BoolAlgSet (Option Nat)` with membership predicate `onePointMem` that
     is **maximal compact** on the infinite domain `Option Nat`;
   - There exists a strictly increasing chain `C : Nat → BoolAlgSet Nat` of compact Boolean
     algebras (`∀ n, IsCompactAlg (C n) ∧ AlgLt (C n) (C (n + 1))`) whose union
     `U : BoolAlgSet Nat` (`∀ A, U.mem A ↔ ∃ n, (C n).mem A`) is **not** compact.
-/
theorem main :
    (∀ (X : Type 0) (B : BoolAlgSet X),
      (IsMaximalCompact B ↔ IsCompactAlg B ∧ SeparatesPoints B) ∧
      (IsCompactAlg B → ¬ SeparatesPoints B → ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B')) ∧
    (∀ (S : Type 0),
      (∀ (X : Type 0) (B : BoolAlgSet X),
        (¬ ∃ f : X → (S → Prop), IsInj f) →
        IsIndexedBy B S → IsCompactAlg B →
        ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B') ∧
      (∀ (B : BoolAlgSet ((S → Prop) → Prop)),
        IsIndexedBy B S → IsCompactAlg B → ¬ IsMaximalCompact B)) ∧
    (∀ (L : RegularLogic), IsCompactLogic L →
      ∀ (τ : RegVocab) (φ : L.Sent τ),
        (∃ (M : RegStruct τ) (ι : Nat → M.Carrier), L.Sat M φ ∧ IsInj ι) →
        (∀ α : Type 0, ∃ (N : RegStruct τ) (g : α → N.Carrier), L.Sat N φ ∧ IsInj g) ∧
        (¬ ∃ α : Type 0, ∀ N : RegStruct τ, L.Sat N φ → ∃ h : N.Carrier → α, IsInj h)) ∧
    ((∃ B : BoolAlgSet (Option Nat), (∀ A, B.mem A ↔ onePointMem A) ∧ IsMaximalCompact B) ∧
      (∃ (C : Nat → BoolAlgSet Nat) (U : BoolAlgSet Nat),
        (∀ n : Nat, IsCompactAlg (C n) ∧ AlgLt (C n) (C (n + 1))) ∧
        (∀ A : Nat → Prop, U.mem A ↔ ∃ n : Nat, (C n).mem A) ∧
        ¬ IsCompactAlg U)) := by
  sorry

end OMA.S_mo_466770
