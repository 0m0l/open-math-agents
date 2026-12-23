import Mathlib.Order.Heyting.Basic
import Mathlib.Data.Set.Basic

namespace OMA.S_mo_490891

/-- Propositional formulas over countably many variables in intuitionistic propositional logic. -/
inductive Formula : Type where
  | var : ℕ → Formula
  | top : Formula
  | bot : Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | imp : Formula → Formula → Formula

/-- Uniform substitution of formulas for propositional variables. -/
def subst (σ : ℕ → Formula) : Formula → Formula
  | .var n => σ n
  | .top => .top
  | .bot => .bot
  | .and φ ψ => .and (subst σ φ) (subst σ ψ)
  | .or φ ψ => .or (subst σ φ) (subst σ ψ)
  | .imp φ ψ => .imp (subst σ φ) (subst σ ψ)

/-- Interpretation of a propositional formula in a Heyting algebra under a valuation. -/
def eval {H : Type*} [HeytingAlgebra H] (v : ℕ → H) : Formula → H
  | .var n => v n
  | .top => ⊤
  | .bot => ⊥
  | .and φ ψ => eval v φ ⊓ eval v ψ
  | .or φ ψ => eval v φ ⊔ eval v ψ
  | .imp φ ψ => eval v φ ⇨ eval v ψ

/-- A formula is valid in a Heyting algebra `H` if it evaluates to `⊤` under every valuation. -/
def ValidIn (H : Type*) [HeytingAlgebra H] (φ : Formula) : Prop :=
  ∀ v : ℕ → H, eval v φ = ⊤

/-- Hilbert-style derivability in the superintuitionistic propositional logic `IPC + Λ`,
where formulas in `Λ` are treated as axiom schemas (closed under uniform substitution). -/
inductive Provable (Λ : Set Formula) : Formula → Prop where
  | ax_extra {φ : Formula} (h : φ ∈ Λ) (σ : ℕ → Formula) : Provable Λ (subst σ φ)
  | ax_top : Provable Λ .top
  | ax_k (φ ψ : Formula) : Provable Λ (.imp φ (.imp ψ φ))
  | ax_s (φ ψ χ : Formula) :
      Provable Λ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | ax_and_left (φ ψ : Formula) : Provable Λ (.imp (.and φ ψ) φ)
  | ax_and_right (φ ψ : Formula) : Provable Λ (.imp (.and φ ψ) ψ)
  | ax_and_intro (φ ψ : Formula) : Provable Λ (.imp φ (.imp ψ (.and φ ψ)))
  | ax_or_left (φ ψ : Formula) : Provable Λ (.imp φ (.or φ ψ))
  | ax_or_right (φ ψ : Formula) : Provable Λ (.imp ψ (.or φ ψ))
  | ax_or_elim (φ ψ χ : Formula) :
      Provable Λ (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  | ax_bot (φ : Formula) : Provable Λ (.imp .bot φ)
  | mp {φ ψ : Formula} : Provable Λ (.imp φ ψ) → Provable Λ φ → Provable Λ ψ

/--
Heyting-algebra soundness and completeness for superintuitionistic propositional logics
(MathOverflow 490891, comments by Emil Jeřábek and Gro-Tsen):
For any set of propositional formulas `Λ` (viewed as axiom schemas) and any formula `φ`,
`φ` is provable in `IPC + Λ` if and only if `φ` is valid in every Heyting algebra that
validates all formulas in `Λ`.
-/
theorem main :
    ∀ (Λ : Set Formula) (φ : Formula),
      Provable Λ φ ↔
        ∀ (H : Type) [HeytingAlgebra H], (∀ ψ ∈ Λ, ValidIn H ψ) → ValidIn H φ := by
  sorry

end OMA.S_mo_490891
