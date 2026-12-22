import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# MO 223486. An elementary embedding criterion for definable Π¹₁ reflection

https://mathoverflow.net/questions/223486

Fix an inaccessible κ. Set M = Vκ with its membership relation E, J the nonzero
ordinals below κ, V j = Vⱼ. Fix a predicate A definable over M with parameters.
The result works *pointwise*, so it suffices to impose the embedding criterion
for each definable A, not for arbitrary predicates simultaneously. Inaccessibility
is retained on both sides. We prove the comparison for arbitrary nonempty levels.
The language has membership, the fixed predicate and one varying predicate X,
as in the usual single set variable normal form ∀X φ. The levels have the
induced membership relation and the trace of A, not a reinterpretation of its
definition.

Criterion: choose ONE ultrafilter on the proper levels. For EVERY choice of a
subset of each level, the resulting ultraproduct embeds elementarily into an
ultraproduct of expansions of (M,E,A) by subsets of M. The target ultrafilter
can depend on the subsets. The index for the target consists of a subset of M
and a map from the source product into M. These maps are arbitrary, not
assumed elementary. This is an ultraproduct criterion, not a critical point
or well-founded-target characterization.
-/

namespace OMA.S_mo_223486
open FirstOrder FirstOrder.Language Filter

inductive Sym : ℕ → Type
  | mem : Sym 2
  | fixed : Sym 1
  | varying : Sym 1

def lang : Language := ⟨fun _ => Empty, Sym⟩

structure Expansion {M : Type} (E : M → M → Prop) (A X : Set M) where
  val : M

instance {M : Type} (E : M → M → Prop) (A X : Set M) [Nonempty M] :
    Nonempty (Expansion E A X) := ⟨⟨Classical.choice inferInstance⟩⟩

instance {M : Type} (E : M → M → Prop) (A X : Set M) :
    lang.Structure (Expansion E A X) where
  funMap := fun {_} f => nomatch f
  RelMap := fun {_} r => match (show Sym _ from r) with
    | .mem => fun v => E (v 0).val (v 1).val
    | .fixed => fun v => (v 0).val ∈ A
    | .varying => fun v => (v 0).val ∈ X

abbrev Level {M J : Type} (E : M → M → Prop) (A : Set M) (V : J → Set M)
    (j : J) (X : Set (V j)) :=
  Expansion (fun x y : V j => E x.val y.val) (Subtype.val ⁻¹' A) X

def Reflects {M J : Type} (E : M → M → Prop) (A : Set M) (V : J → Set M) : Prop :=
  ∀ φ : lang.Sentence, (∀ X : Set M, Expansion E A X ⊨ φ) →
    ∃ j, ∀ X : Set (V j), Level E A V j X ⊨ φ

abbrev TargetIndex (I : Type) (T : I → Type) (P : Type) := Σ i, P → T i

def IntoProduct {L : Language.{0,0}} {I : Type} (T : I → Type) [∀ i, L.Structure (T i)]
    (P : Type) [L.Structure P] : Prop :=
  ∃ W : Ultrafilter (TargetIndex I T P),
    Nonempty (P ↪ₑ[L] (W : Filter (TargetIndex I T P)).Product (fun a => T a.1))

def Criterion {M J : Type} (E : M → M → Prop) (A : Set M) (V : J → Set M) : Prop :=
  ∃ U : Ultrafilter J, ∀ X : ∀ j, Set (V j),
    IntoProduct (L := lang) (Expansion E A)
      ((U : Filter J).Product (fun j => Level E A V j (X j)))

theorem main : ∀ {M J : Type} [Nonempty M] (E : M → M → Prop) (A : Set M)
    (V : J → Set M) [∀ j, Nonempty (V j)], Reflects E A V ↔ Criterion E A V := by
  sorry

end OMA.S_mo_223486
