import Mathlib

/-!
# Ordinal collapsing closures as Skolem hulls

Source: https://mathoverflow.net/questions/450746

The question asks whether a language can be tailored to the closure construction so that
ordinal addition, the Veblen function, and the restricted collapsing operations serve as
ordinary Skolem functions for formulas of that language. The author's comment specifies
elementarity for the selected formulas.

For every family of positive-arity partial operations on the ordinals, interpret one relation
symbol per operation as its graph. Given a tuple of ordinals, the associated existential formula
asks for an output in that graph. There are total Skolem witness functions for these formulas,
and a set of ordinals is closed under the original partial operations exactly when it is
closed under these total functions. Thus the least closed set over any generators is the
Skolem hull for these selected formulas.

The family can include total addition and the binary Veblen function, as well as the
restriction of `ψ` to arguments below `α`. This gives the comparison for Arai's
`C(α, β)` using generators `{0, Ω} ∪ {ξ | ξ < β}`, and for Pohlers's construction with
`β = 1`. It also allows both restricted collapsing operations in Wilken's construction
and the generators `{ξ | ξ < Ωₘ} ∪ {ξ | ξ < β}`. The minimum-gap conditions specify
the collapsing operations in these examples. The comparison works with the operations
already given and concerns only the displayed existential formulas.
-/

namespace OMA.S_mo_450746

open FirstOrder

universe u

/-- Operations of arity `n + 1` indexed by `ι n`; `none` denotes an undefined value. -/
abbrev Operations (ι : ℕ → Type) :=
  ∀ n, ι n → (Fin (n + 1) → Ordinal.{u}) → Option Ordinal.{u}

/-- Each graph relation has one more argument than the underlying operation. -/
def graphLanguage (ι : ℕ → Type) : Language :=
  ⟨fun _ => Empty, fun
    | n + 2 => ι n
    | _ => Empty⟩

/-- In a graph tuple the last coordinate is the output. -/
def graphStructure {ι : ℕ → Type} (ops : Operations.{u} ι) :
    (graphLanguage ι).Structure Ordinal.{u} where
  funMap {_} f := nomatch f
  RelMap {m} :=
    match m with
    | 0 => fun r => nomatch r
    | 1 => fun r => nomatch r
    | n + 2 => fun r v => ops n r (Fin.init v) = some (v (Fin.last (n + 1)))

/-- The graph atom with free input variables and one bound output variable. -/
def graphFormula {ι : ℕ → Type} (n : ℕ) (r : ι n) :
    (graphLanguage ι).BoundedFormula (Fin (n + 1)) 1 :=
  .rel (l := n + 2) r
    (Fin.lastCases (.var (.inr 0)) (fun i => .var (.inl i)))

/-- Closure under original operations applies only when their value is defined. -/
def OpClosed {ι : ℕ → Type} (ops : Operations.{u} ι) (S : Set Ordinal.{u}) : Prop :=
  ∀ n r xs y, (∀ i, xs i ∈ S) → ops n r xs = some y → y ∈ S

/-- The hull is the intersection of all closed sets containing the generators. -/
def hull (closed : Set Ordinal.{u} → Prop) (A : Set Ordinal.{u}) : Set Ordinal.{u} :=
  ⋂₀ {S | A ⊆ S ∧ closed S}

theorem main : ∀ (ι : ℕ → Type) (ops : Operations.{u} ι),
    letI := graphStructure ops
    ∃ f : ∀ n, ι n → (Fin (n + 1) → Ordinal.{u}) → Ordinal.{u},
      (∀ n r xs y,
        (graphFormula n r).Realize xs (fun _ => y) ↔ ops n r xs = some y) ∧
      (∀ n r xs,
        (graphFormula n r).ex.Realize xs Fin.elim0 →
          (graphFormula n r).Realize xs (fun _ => f n r xs)) ∧
      (∀ S : Set Ordinal.{u}, OpClosed ops S ↔
        ∀ n r xs, (∀ i, xs i ∈ S) → f n r xs ∈ S) ∧
      (∀ A : Set Ordinal.{u}, hull (OpClosed ops) A =
        hull (fun S => ∀ n r xs, (∀ i, xs i ∈ S) → f n r xs ∈ S) A) := by
  sorry

end OMA.S_mo_450746
