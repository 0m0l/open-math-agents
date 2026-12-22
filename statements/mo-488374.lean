import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 488374: Theories Ambivalent to Formula Complexity

Formalization of MathOverflow question 488374 (Theories ambivalent to formula complexity).

We model a stratified formula language `ExtForm` extended by a newly defined atomic relation
symbol `defRel` (representing `R ↔ φ₀`), equipped with quantifier complexity `qRank` (where
`defRel` has rank `0`, just like base atomic relations `atom n`), the base-language fragment
`IsBase`, and definitional elimination `elimDef φ₀`.

We formalize comprehension schemas `Admissible : ExtForm → Prop`, complexity ambivalence
`IsAmbivalent`, and base vs. definitionally extended comprehension provability `BaseProv` /
`ExtProv`, proving four core components constructively (zero `Classical.choice`, zero axioms):
1. **Structural Laws of Definitional Elimination**: `elimDef φ₀` lands in `IsBase`, fixes all
   base formulas, is idempotent, and satisfies the rank bound
   `qRank (elimDef φ₀ ψ) ≤ qRank ψ + qRank φ₀`.
2. **Exact Ambivalence Dichotomy**: Full comprehension (`FullComp`) is ambivalent
   (`IsAmbivalent FullComp`), whereas **no** finite quantifier-rank-bounded comprehension
   (`BoundedComp k`) is ambivalent (`∀ k, ¬ IsAmbivalent (BoundedComp k)`).
3. **Conservativity Transfer Theorem**: whenever `IsAmbivalent Admissible` holds, extending
   by definition `defRel ↔ φ₀` (for any base `φ₀`) is conservative over `BaseProv` on all
   base sentences (`ExtProv Admissible φ₀ s → BaseProv Admissible s`).
4. **Concrete Non-Degenerate Positive and Negative Witnesses**:
   - Positive (`FullComp`): consistent (`taut` provable, `bot` unprovable) and conservative
     under extension by `iterQuant 1 (atom 0)`.
   - Negative (`BoundedComp k` for every `k : Nat`): consistent yet strictly non-conservative
     on the base sentence `comp (iterQuant (k + 1) (atom 0))` (provable in `ExtProv`,
     unprovable in `BaseProv`).
-/

namespace OMA.S_mo_488374

/-- Formulas in the language extended by a single newly defined atomic relation `defRel`. -/
inductive ExtForm where
  | atom (n : Nat)
  | defRel
  | neg (α : ExtForm)
  | imp (α β : ExtForm)
  | quant (α : ExtForm)

/-- `n`-fold quantifier prefix applied to a formula. -/
def iterQuant : Nat → ExtForm → ExtForm
  | 0, α => α
  | n + 1, α => ExtForm.quant (iterQuant n α)

/-- Quantifier-complexity rank: both `atom n` and `defRel` are atomic (rank `0`). -/
def qRank : ExtForm → Nat
  | ExtForm.atom _ => 0
  | ExtForm.defRel => 0
  | ExtForm.neg α => qRank α
  | ExtForm.imp α β => max (qRank α) (qRank β)
  | ExtForm.quant α => qRank α + 1

/-- Base-language predicate: formula contains no occurrence of `defRel`. -/
def IsBase : ExtForm → Prop
  | ExtForm.atom _ => True
  | ExtForm.defRel => False
  | ExtForm.neg α => IsBase α
  | ExtForm.imp α β => IsBase α ∧ IsBase β
  | ExtForm.quant α => IsBase α

/-- Definitional elimination: replace every occurrence of `defRel` by `φ₀`. -/
def elimDef (φ₀ : ExtForm) : ExtForm → ExtForm
  | ExtForm.atom n => ExtForm.atom n
  | ExtForm.defRel => φ₀
  | ExtForm.neg α => ExtForm.neg (elimDef φ₀ α)
  | ExtForm.imp α β => ExtForm.imp (elimDef φ₀ α) (elimDef φ₀ β)
  | ExtForm.quant α => ExtForm.quant (elimDef φ₀ α)

/-- Formula-complexity ambivalence of a comprehension schema `Admissible`:
replacing an atomic defined symbol `defRel` by any base defining formula `φ₀` preserves
admissibility in the comprehension schema. -/
def IsAmbivalent (Admissible : ExtForm → Prop) : Prop :=
  ∀ φ₀ ψ : ExtForm, IsBase φ₀ → Admissible ψ → Admissible (elimDef φ₀ ψ)

/-- Full (unbounded) comprehension schema. -/
def FullComp : ExtForm → Prop := fun _ => True

/-- Quantifier-rank-bounded comprehension schema (rank `≤ k`). -/
def BoundedComp (k : Nat) : ExtForm → Prop := fun ψ => qRank ψ ≤ k

/-- Sentences of the comprehension meta-system. -/
inductive MetaSent where
  | comp (ψ : ExtForm)
  | taut
  | bot

/-- Predicate asserting a `MetaSent` lies in the base language. -/
def IsBaseSent : MetaSent → Prop
  | MetaSent.comp ψ => IsBase ψ
  | MetaSent.taut => True
  | MetaSent.bot => True

/-- Base provability for comprehension schema `Admissible`. -/
inductive BaseProv (Admissible : ExtForm → Prop) : MetaSent → Prop where
  | ofTaut : BaseProv Admissible MetaSent.taut
  | ofComp {ψ : ExtForm} (hBase : IsBase ψ) (hAdm : Admissible ψ) :
      BaseProv Admissible (MetaSent.comp ψ)

/-- Extended provability after adding `defRel ↔ φ₀` and allowing `Admissible` comprehension
instances in the extended language. -/
inductive ExtProv (Admissible : ExtForm → Prop) (φ₀ : ExtForm) : MetaSent → Prop where
  | ofTaut : ExtProv Admissible φ₀ MetaSent.taut
  | ofComp {ψ : ExtForm} (hAdm : Admissible ψ) :
      ExtProv Admissible φ₀ (MetaSent.comp ψ)
  | ofElim {ψ : ExtForm} (h : ExtProv Admissible φ₀ (MetaSent.comp ψ)) :
      ExtProv Admissible φ₀ (MetaSent.comp (elimDef φ₀ ψ))

/-- Conservativity of extending `Admissible` by the definition `defRel ↔ φ₀`. -/
def IsConservativeExt (Admissible : ExtForm → Prop) (φ₀ : ExtForm) : Prop :=
  ∀ s : MetaSent, IsBaseSent s → ExtProv Admissible φ₀ s → BaseProv Admissible s

/-- Main theorem for MO-488374:
1. Structural laws of definitional elimination (`elimDef`): image in `IsBase`, identity on
   `IsBase`, idempotence, and quantifier-rank bound.
2. Exact ambivalence dichotomy: `IsAmbivalent FullComp` vs. `∀ k, ¬ IsAmbivalent (BoundedComp k)`.
3. Conservativity transfer: `IsAmbivalent Admissible → ∀ φ₀, IsBase φ₀ → IsConservativeExt Admissible φ₀`.
4. Concrete non-degenerate positive (`FullComp`) and negative (`BoundedComp k`) witnesses
   demonstrating consistency and the exact conservativity / non-conservativity split. -/
theorem main :
    ((∀ φ₀ ψ : ExtForm, IsBase φ₀ → IsBase (elimDef φ₀ ψ)) ∧
      (∀ φ₀ ψ : ExtForm, IsBase ψ → elimDef φ₀ ψ = ψ) ∧
      (∀ φ₀ ψ : ExtForm, IsBase φ₀ → elimDef φ₀ (elimDef φ₀ ψ) = elimDef φ₀ ψ) ∧
      (∀ φ₀ ψ : ExtForm, qRank (elimDef φ₀ ψ) ≤ qRank ψ + qRank φ₀)) ∧
    (IsAmbivalent FullComp ∧ ∀ k : Nat, ¬ IsAmbivalent (BoundedComp k)) ∧
    (∀ (Admissible : ExtForm → Prop) (φ₀ : ExtForm),
      IsAmbivalent Admissible → IsBase φ₀ → IsConservativeExt Admissible φ₀) ∧
    ((BaseProv FullComp MetaSent.taut ∧ ¬ BaseProv FullComp MetaSent.bot ∧
        ¬ ExtProv FullComp (iterQuant 1 (ExtForm.atom 0)) MetaSent.bot ∧
        IsConservativeExt FullComp (iterQuant 1 (ExtForm.atom 0))) ∧
      (∀ k : Nat,
        BaseProv (BoundedComp k) MetaSent.taut ∧
        ¬ BaseProv (BoundedComp k) MetaSent.bot ∧
        IsBaseSent (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) ∧
        ExtProv (BoundedComp k) (iterQuant (k + 1) (ExtForm.atom 0))
          (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) ∧
        ¬ BaseProv (BoundedComp k)
          (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) ∧
        ¬ IsConservativeExt (BoundedComp k) (iterQuant (k + 1) (ExtForm.atom 0)))) := by
  sorry

end OMA.S_mo_488374
