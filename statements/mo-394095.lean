import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_394095

/-!
# Combinatorial Consistency Criterion for Pure Type Systems (MO #394095)

Formalization of MathOverflow #394095 (*Criterion for the consistency of pure type systems*):
- Full Pure Type System (PTS) specifications `(S, A, R)`, de Bruijn raw terms, parallel/single-step
  `β`-reduction, `β`-conversion, and the 7 standard Barendregt PTS typing rules.
- **Church-Rosser (Confluence)** of `β`-reduction on PTS raw terms.
- **Combinatorial Consistency Criterion**: Any PTS specification `(S, A, R)` admitting a 2-level
  stratification `cls : S → Bool` such that every axiom `(s₁, s₂) ∈ A` satisfies
  `cls s₁ = false ∧ cls s₂ = true` and every rule `(s₁, s₂, s₃) ∈ R` satisfies
  `cls s₂ = false ∧ cls s₃ = false` (covering `λ→`, System F / `λ2`, and arbitrary multi-sort
  generalizations) is logically consistent at every lower sort `s` (`cls s = false`):
  there is no closed term inhabiting `Π (x : s), x`.
- **Non-degenerate positive witness (System F / `λ2`)**:
  System F satisfies the combinatorial criterion, is consistent at `*`, and is non-degenerate
  (the polymorphic identity `λ X : *. λ x : X. x : Π X : *. Π x : X. X` is derivable).
- **Non-degenerate negative witness (`Type : Type`)**:
  The `Type : Type` PTS specification fails the combinatorial criterion while deriving
  `[] ⊢ sort () : sort ()`.
-/

/-- A Pure Type System (PTS) specification `(S, A, R)`. -/
structure PTSSpec where
  S : Type
  A : S → S → Prop
  R : S → S → S → Prop

/-- Raw de Bruijn terms of a PTS over sort type `S`. -/
inductive Term (S : Type) where
  | var (n : Nat) : Term S
  | sort (s : S) : Term S
  | app (f a : Term S) : Term S
  | lam (A t : Term S) : Term S
  | pi (A B : Term S) : Term S

/-- Lift a renaming under a binder. -/
def liftRen (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ξ n + 1

/-- Simultaneous variable renaming. -/
def ren {S : Type} (ξ : Nat → Nat) : Term S → Term S
  | .var n => .var (ξ n)
  | .sort s => .sort s
  | .app f a => .app (ren ξ f) (ren ξ a)
  | .lam A t => .lam (ren ξ A) (ren (liftRen ξ) t)
  | .pi A B => .pi (ren ξ A) (ren (liftRen ξ) B)

/-- Lift a simultaneous substitution under a binder. -/
def liftSub {S : Type} (σ : Nat → Term S) : Nat → Term S
  | 0 => .var 0
  | n + 1 => ren Nat.succ (σ n)

/-- Simultaneous capture-avoiding substitution. -/
def sub {S : Type} (σ : Nat → Term S) : Term S → Term S
  | .var n => σ n
  | .sort s => .sort s
  | .app f a => .app (sub σ f) (sub σ a)
  | .lam A t => .lam (sub σ A) (sub (liftSub σ) t)
  | .pi A B => .pi (sub σ A) (sub (liftSub σ) B)

/-- Single substitution of `u` for de Bruijn index `0`. -/
def subst0 {S : Type} (u : Term S) : Term S → Term S :=
  sub (fun n => match n with | 0 => u | k + 1 => .var k)

/-- One-step `β`-reduction on raw PTS terms. -/
inductive BetaStep {S : Type} : Term S → Term S → Prop
  | beta (A t u : Term S) : BetaStep (.app (.lam A t) u) (subst0 u t)
  | appL {f f' a : Term S} : BetaStep f f' → BetaStep (.app f a) (.app f' a)
  | appR {f a a' : Term S} : BetaStep a a' → BetaStep (.app f a) (.app f a')
  | lamL {A A' t : Term S} : BetaStep A A' → BetaStep (.lam A t) (.lam A' t)
  | lamR {A t t' : Term S} : BetaStep t t' → BetaStep (.lam A t) (.lam A t')
  | piL {A A' B : Term S} : BetaStep A A' → BetaStep (.pi A B) (.pi A' B)
  | piR {A B B' : Term S} : BetaStep B B' → BetaStep (.pi A B) (.pi A B')

/-- Multi-step (reflexive-transitive) `β`-reduction. -/
inductive BetaSteps {S : Type} : Term S → Term S → Prop
  | refl (t : Term S) : BetaSteps t t
  | step {t u v : Term S} : BetaStep t u → BetaSteps u v → BetaSteps t v

/-- `β`-conversion (reflexive-symmetric-transitive closure of `BetaStep`). -/
inductive BetaConv {S : Type} : Term S → Term S → Prop
  | step {t u : Term S} : BetaStep t u → BetaConv t u
  | refl (t : Term S) : BetaConv t t
  | symm {t u : Term S} : BetaConv t u → BetaConv u t
  | trans {t u v : Term S} : BetaConv t u → BetaConv u v → BetaConv t v

/-- The 7 standard Barendregt typing rules for a Pure Type System. -/
inductive HasType (spec : PTSSpec) : List (Term spec.S) → Term spec.S → Term spec.S → Prop
  | ax {s₁ s₂ : spec.S} :
      spec.A s₁ s₂ → HasType spec [] (.sort s₁) (.sort s₂)
  | start {Γ : List (Term spec.S)} {A : Term spec.S} {s : spec.S} :
      HasType spec Γ A (.sort s) → HasType spec (A :: Γ) (.var 0) (ren Nat.succ A)
  | weak {Γ : List (Term spec.S)} {t T A : Term spec.S} {s : spec.S} :
      HasType spec Γ t T → HasType spec Γ A (.sort s) →
      HasType spec (A :: Γ) (ren Nat.succ t) (ren Nat.succ T)
  | prod {Γ : List (Term spec.S)} {A B : Term spec.S} {s₁ s₂ s₃ : spec.S} :
      HasType spec Γ A (.sort s₁) →
      HasType spec (A :: Γ) B (.sort s₂) →
      spec.R s₁ s₂ s₃ →
      HasType spec Γ (.pi A B) (.sort s₃)
  | abs {Γ : List (Term spec.S)} {A t B : Term spec.S} {s : spec.S} :
      HasType spec (A :: Γ) t B →
      HasType spec Γ (.pi A B) (.sort s) →
      HasType spec Γ (.lam A t) (.pi A B)
  | app {Γ : List (Term spec.S)} {f a A B : Term spec.S} :
      HasType spec Γ f (.pi A B) →
      HasType spec Γ a A →
      HasType spec Γ (.app f a) (subst0 a B)
  | conv {Γ : List (Term spec.S)} {t A B : Term spec.S} {s : spec.S} :
      HasType spec Γ t A →
      HasType spec Γ B (.sort s) →
      BetaConv A B →
      HasType spec Γ t B

/-- Logical consistency of a PTS at sort `s`: the impredicative empty type `Π (x : s), x`
    has no closed inhabitant. -/
def IsConsistentAt (spec : PTSSpec) (s : spec.S) : Prop :=
  ¬ ∃ t : Term spec.S, HasType spec [] t (.pi (.sort s) (.var 0))

/-- Combinatorial 2-level stratification criterion for PTS consistency (generalizing `λ→` and System F). -/
def HasTwoLevelCriterion (spec : PTSSpec) (cls : spec.S → Bool) : Prop :=
  (∀ s₁ s₂ : spec.S, spec.A s₁ s₂ → cls s₁ = false ∧ cls s₂ = true) ∧
  (∀ s₁ s₂ s₃ : spec.S, spec.R s₁ s₂ s₃ → cls s₂ = false ∧ cls s₃ = false)

/--
Main theorem for MO #394095 (*Criterion for the consistency of pure type systems*):

1. **Church-Rosser (Confluence)** of `β`-reduction on PTS raw terms:
   `BetaConv t u → ∃ v, BetaSteps t v ∧ BetaSteps u v`.
2. **Combinatorial Consistency Criterion**:
   For any PTS specification `spec` admitting a 2-level classification `cls : spec.S → Bool`
   satisfying `HasTwoLevelCriterion spec cls`, `spec` is logically consistent at every lower
   sort `s` (`cls s = false`).
3. **Positive non-degenerate witness (System F / `λ2`)**:
   There exists a PTS specification `specF` with sort `s` and classification `cls` such that
   `HasTwoLevelCriterion specF cls`, `cls s = false`, `IsConsistentAt specF s`, and `specF`
   derives a closed polymorphic identity `[] ⊢ t : Π (X : s), Π (x : X), X`.
4. **Negative separation witness (`Type : Type`)**:
   There exists a PTS specification `specTT` with a self-typing sort (`[] ⊢ sort s : sort s`)
   for which no `cls : specTT.S → Bool` satisfies `HasTwoLevelCriterion specTT cls`.
-/
theorem main :
    (∀ (S : Type) (t u : Term S),
      BetaConv t u → ∃ v : Term S, BetaSteps t v ∧ BetaSteps u v) ∧
    (∀ (spec : PTSSpec) (cls : spec.S → Bool),
      HasTwoLevelCriterion spec cls →
      ∀ s : spec.S, cls s = false → IsConsistentAt spec s) ∧
    (∃ (specF : PTSSpec) (cls : specF.S → Bool) (s : specF.S) (t : Term specF.S),
      HasTwoLevelCriterion specF cls ∧
      cls s = false ∧
      IsConsistentAt specF s ∧
      HasType specF [] t (.pi (.sort s) (.pi (.var 0) (.var 1)))) ∧
    (∃ (specTT : PTSSpec) (s : specTT.S),
      HasType specTT [] (.sort s) (.sort s) ∧
      ∀ cls : specTT.S → Bool, ¬ HasTwoLevelCriterion specTT cls) := by
  sorry

end OMA.S_mo_394095
