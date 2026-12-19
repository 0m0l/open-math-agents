import Mathlib

/-!
# Laws connecting composition and its De Morgan dual for binary relations
Source: https://mathoverflow.net/questions/187535
For relations rho, sigma on X, comp is the usual composition and star is the dual
(rho star sigma)(a,b) iff for all c, rho(a,c) or sigma(c,b). The asker looks for a law
connecting the two and tests rho o (sigma star tau) subset (rho o sigma) star (rho o tau), which
holds for most triples but not all. Claim proved: (1) two valid mixed laws,
rho o (sigma star tau) subset (rho o sigma) star tau and (rho star sigma) o tau subset
rho star (sigma o tau), for every type X; (2) the asker's inclusion is false in general:
an explicit three-relation counterexample on a two-point set.
-/

namespace OMA.S_mo_187535

/-- Usual composition of binary relations. -/
def comp {X : Type} (ρ σ : X → X → Prop) : X → X → Prop := fun a b => ∃ c, ρ a c ∧ σ c b

/-- The dual composition: all c satisfy rho a c or sigma c b. -/
def star {X : Type} (ρ σ : X → X → Prop) : X → X → Prop := fun a b => ∀ c, ρ a c ∨ σ c b

theorem main :
    (∀ (X : Type) (ρ σ τ : X → X → Prop),
      (∀ a b, comp ρ (star σ τ) a b → star (comp ρ σ) τ a b) ∧
      (∀ a b, comp (star ρ σ) τ a b → star ρ (comp σ τ) a b)) ∧
    ∃ (ρ σ τ : Bool → Bool → Prop),
      ¬ ∀ a b, comp ρ (star σ τ) a b → star (comp ρ σ) (comp ρ τ) a b := by
  sorry

end OMA.S_mo_187535
