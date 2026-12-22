import Mathlib

/-!
# Automorphisms of $\mathbb{C}$ and meromorphic functions

Source: https://mathoverflow.net/questions/200265
Credit: @SirMacke

The question proposes the following statement and asks whether it is plausible: for a meromorphic
function `F` on `ℂ` such that `ℤ` is definable (with parameters from `ℂ`) in the structure `(ℂ, F)`,
* `ℝ` is not definable in `(ℂ, F)`, and
* there are `2 ^ 2 ^ ℵ₀` field automorphisms `σ` of `ℂ` with `σ ∘ F = F ∘ σ`.

We state the proposed statement as the conjecture.

Conventions.
* A meromorphic function on `ℂ` is `F : ℂ → ℂ` with `MeromorphicNFOn F univ` (meromorphic in normal
  form: removable singularities are filled in, and `F` is analytic exactly off its poles).
* Since `F` takes the value `∞` at its poles, the structure `(ℂ, F)` is the field `ℂ` in the language
  of rings (`0, 1, -, +, ·`) together with one binary relation symbol interpreted as the graph of `F`
  on `ℂ`, i.e. `{(z, w) | F is analytic at z ∧ F z = w}`; poles have no image in `ℂ`.
* "Definable" means definable by a first-order formula with parameters from all of `ℂ`
  (Mathlib's `Set.Definable₁` over `Set.univ`).
* `σ ∘ F = F ∘ σ` with the value `∞` at poles means: `σ` maps poles to poles and non-poles to
  non-poles, and `σ (F z) = F (σ z)` whenever `z` is not a pole.
-/

namespace OMA.S_mo_200265

open FirstOrder FirstOrder.Language Cardinal

/-- The symbols of the expansion: one binary relation symbol (the graph of `F`). -/
inductive GraphRel : ℕ → Type
  | graph : GraphRel 2

/-- The language with a single binary relation symbol. -/
def graphLanguage : Language := ⟨fun _ => Empty, GraphRel⟩

/-- The language of rings expanded by the graph symbol. -/
def ringWithGraph : Language := Language.ring.sum graphLanguage

/-- `F` has no pole at `z` (for a function in meromorphic normal form). -/
def IsRegular (F : ℂ → ℂ) (z : ℂ) : Prop := AnalyticAt ℂ F z

/-- Interpret the graph symbol as the graph of `F` on its regular points. -/
abbrev graphStructure (F : ℂ → ℂ) : graphLanguage.Structure ℂ where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {_} r xs => match r with
    | .graph => IsRegular F (xs 0) ∧ F (xs 0) = xs 1

/-- The structure `(ℂ, F)`: the field `ℂ` with the graph of `F`. -/
abbrev structureOf (F : ℂ → ℂ) : ringWithGraph.Structure ℂ :=
  letI : Language.ring.Structure ℂ := (Ring.compatibleRingOfRing ℂ).toStructure
  letI : graphLanguage.Structure ℂ := graphStructure F
  Language.sumStructure Language.ring graphLanguage ℂ

/-- A subset of `ℂ` is definable with parameters in `(ℂ, F)`. -/
def DefinableIn (F : ℂ → ℂ) (s : Set ℂ) : Prop :=
  letI := structureOf F
  (Set.univ : Set ℂ).Definable₁ ringWithGraph s

/-- `σ ∘ F = F ∘ σ`, with value `∞` at poles. -/
def Commutes (F : ℂ → ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ z : ℂ, (IsRegular F z ↔ IsRegular F (σ z)) ∧ (IsRegular F z → σ (F z) = F (σ z))

theorem main :
    ∀ F : ℂ → ℂ, MeromorphicNFOn F Set.univ →
      DefinableIn F (Set.range ((↑) : ℤ → ℂ)) →
        ¬ DefinableIn F (Set.range ((↑) : ℝ → ℂ)) ∧
          #{σ : ℂ ≃+* ℂ // Commutes F σ} = (2 : Cardinal) ^ (2 : Cardinal) ^ ℵ₀ := by
  sorry

end OMA.S_mo_200265
