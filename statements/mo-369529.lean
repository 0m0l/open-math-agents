import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Family

/-!
# A single sentence for recursive closure

Source: https://mathoverflow.net/questions/369529

We ask whether there is a single first-order sentence characterizing the ordinals
`γ` such that `L_γ` is recursively closed: for every admissible set `A ∈ L_γ`,
every `A`-recursive well-ordering has order type below `γ`.

The sentence below captures this by quantifying over an ordinal bound `v < γ`
such that, for every `A`-recursive strict linear order `r`, the property of
having predecessors ranked increasingly into some `β < v` by a graph coded in
`L_γ` is progressive along `r`. This depends only on progressiveness, not on
internal well-foundedness checks.

We formalize this over a sorted first-order syntax (`Formula`) interpreted over
structures `AdmissibleLevel` that model the ordinal height, carrier points,
well-founded base order, family of recursive strict total orders (closed under
splicing the base order above a pivot and under `ω`-padding), and monotone
family of coded graphs closed under first-order definability at `ω`-successors.
-/

namespace OMA.S_mo_369529

abbrev ElemRel (α : Type) := α → α → Prop
abbrev OrdGraph (α : Type) := α → Ordinal.{0} → Prop

inductive Formula where
  | rel (i j : ℕ)
  | lt (i j : ℕ)
  | graphMem (i j : ℕ)
  | conj (φ ψ : Formula)
  | impl (φ ψ : Formula)
  | not (φ : Formula)
  | allElem (i : ℕ) (φ : Formula)
  | allOrd (i : ℕ) (φ : Formula)
  | allGraph (φ : Formula)
  | allOrder (φ : Formula)

def wellScoped (elemVars ordVars : List ℕ) (hasGraph hasOrder : Bool) : Formula → Bool
  | .rel i j => hasOrder && elemVars.contains i && elemVars.contains j
  | .lt i j => ordVars.contains i && ordVars.contains j
  | .graphMem i j => hasGraph && elemVars.contains i && ordVars.contains j
  | .conj φ ψ | .impl φ ψ =>
    wellScoped elemVars ordVars hasGraph hasOrder φ &&
      wellScoped elemVars ordVars hasGraph hasOrder ψ
  | .not φ => wellScoped elemVars ordVars hasGraph hasOrder φ
  | .allElem i φ => wellScoped (i :: elemVars) ordVars hasGraph hasOrder φ
  | .allOrd i φ => wellScoped elemVars (i :: ordVars) hasGraph hasOrder φ
  | .allGraph φ => wellScoped elemVars ordVars true hasOrder φ
  | .allOrder φ => wellScoped elemVars ordVars hasGraph true φ

variable {α : Type}

def holds (level : Ordinal.{0}) (orders : Set (ElemRel α)) (graphs : Set (OrdGraph α)) :
    Formula → (ℕ → α) → (ℕ → Ordinal.{0}) → OrdGraph α → ElemRel α → Prop
  | .rel i j, xs, _, _, r => r (xs i) (xs j)
  | .lt i j, _, os, _, _ => os i < os j
  | .graphMem i j, xs, os, g, _ => g (xs i) (os j)
  | .conj φ ψ, xs, os, g, r =>
    holds level orders graphs φ xs os g r ∧ holds level orders graphs ψ xs os g r
  | .impl φ ψ, xs, os, g, r =>
    holds level orders graphs φ xs os g r → holds level orders graphs ψ xs os g r
  | .not φ, xs, os, g, r => ¬ holds level orders graphs φ xs os g r
  | .allElem i φ, xs, os, g, r =>
    ∀ a, holds level orders graphs φ (Function.update xs i a) os g r
  | .allOrd i φ, xs, os, g, r =>
    ∀ β < level, holds level orders graphs φ xs (Function.update os i β) g r
  | .allGraph φ, xs, os, _, r => ∀ h ∈ graphs, holds level orders graphs φ xs os h r
  | .allOrder φ, xs, os, g, _ => ∀ s ∈ orders, holds level orders graphs φ xs os g s

open Classical in
def spliceOrder (base r : ElemRel α) (pivot : α) : ElemRel α :=
  fun a b =>
    if r b pivot ∨ b = pivot then r a b
    else (r a pivot ∨ a = pivot) ∨ base a b

def padStage (height β : Ordinal.{0}) : Ordinal.{0} :=
  height + Ordinal.omega0 + Ordinal.omega0 * β

structure AdmissibleLevel where
  height : Ordinal.{0}
  Carrier : Type
  origin : Carrier
  baseOrd : ElemRel Carrier
  baseOrd_wf : WellFounded baseOrd
  recOrders : Set (ElemRel Carrier)
  recOrders_strict : ∀ r ∈ recOrders, IsStrictTotalOrder Carrier r
  recOrders_splice : ∀ r ∈ recOrders, ∀ x, spliceOrder baseOrd r x ∈ recOrders
  recOrders_pad : ∀ r ∈ recOrders, ∀ h : IsWellOrder Carrier r,
    ∃ s ∈ recOrders, ∃ k : IsWellOrder Carrier s,
      padStage height (@Ordinal.type _ r h) ≤ @Ordinal.type _ s k
  graphs : Ordinal.{0} → Set (OrdGraph Carrier)
  graphs_mono : Monotone graphs
  graphs_def : ∀ level, height + Ordinal.omega0 ≤ level →
    ∀ r ∈ recOrders, ∀ (x : Carrier) (φ : Formula),
      (fun y β => β < level ∧ holds level recOrders (graphs level) φ
        (Function.update (fun _ => x) 0 y) (fun _ => β) (fun _ _ => False) r)
          ∈ graphs (level + Ordinal.omega0)

def AdmissibleLevel.Satisfies (L : AdmissibleLevel) (level : Ordinal.{0}) (φ : Formula) : Prop :=
  holds level L.recOrders (L.graphs level) φ
    (fun _ => L.origin) (fun _ => 0) (fun _ _ => False) (fun _ _ => False)

noncomputable def AdmissibleLevel.recSup (L : AdmissibleLevel) : Ordinal.{0} :=
  ⨆ r : {r : ElemRel L.Carrier // r ∈ L.recOrders ∧ IsWellOrder L.Carrier r},
    @Ordinal.type _ r.val r.property.2

def ModelsSentence (levels : Set AdmissibleLevel) (level : Ordinal.{0}) (φ : Formula) : Prop :=
  ∀ L ∈ levels, L.height < level → L.Satisfies level φ

def IsRecursivelyClosed (levels : Set AdmissibleLevel) (level : Ordinal.{0}) : Prop :=
  ∀ L ∈ levels, L.height < level → L.recSup < level

theorem main :
    ∃ φ : Formula, wellScoped [] [] false false φ = true ∧
      ∀ (levels : Set AdmissibleLevel) (level : Ordinal.{0}),
        ModelsSentence levels level φ ↔ IsRecursivelyClosed levels level := by
  sorry

end OMA.S_mo_369529
