import Mathlib

/-!
# Oyamaguchi's question: strongly non-overlapping and right-linear implies confluent?

Source: https://www.cs.tau.ac.il/~nachum/rtaloop/problems/58.html
Credit: @nlhoahiep

Question, as the problem states it: "A term rewriting system is strongly non-overlapping if its
left-hand sides do not overlap even after all repeated variable occurrences are renamed apart
(left-linearisation), and right-linear if no variable occurs twice in any right-hand side. Question
(Oyamaguchi 1993): is every finite (or arbitrary) strongly non-overlapping right-linear TRS
confluent?"

Conventions:
* Terms over a signature `ar : Fin f → ℕ` of function symbols with their arities, and variables
  `ℕ`: `Term` is a variable or a symbol applied to a vector of arguments of the right length.
* A substitution is `σ : ℕ → Term`; `subst σ t` applies it. A context is handled by rewriting at a
  position: `Step R` is the closure of the rules under substitution and under the argument positions
  (`stepArgs`), so it is the usual one-step rewrite relation. `R` is a set of rules `(l, r)`.
* Left-linearisation `linear t` renames repeated variable occurrences apart (every occurrence gets a
  fresh variable, numbered by its position in a left-to-right traversal). The system is strongly
  non-overlapping when no left-linearised left-hand side unifies with a non-variable subterm of a
  left-linearised left-hand side, except for the trivial overlap of a rule with itself at the root
  (`Overlap` collects exactly the non-trivial overlaps, using the existence of a common instance in
  place of a most general unifier).
* Right-linear: no variable occurs twice in a right-hand side (`varList` lists the occurrences).
* Confluence is for the reflexive-transitive closure, as usual.

`main` states the positive answer for arbitrary such systems. Its negation (a strongly
non-overlapping right-linear system that is not confluent) is the negative answer.
-/

namespace OMA.S_rta58_strongly_nonoverlapping_right_linear_confluence

/-- Terms over `f` function symbols with arities `ar`, with variables indexed by `ℕ`. -/
inductive Term (f : ℕ) (ar : Fin f → ℕ) where
  /-- a variable -/
  | var (i : ℕ)
  /-- a function symbol applied to its arguments -/
  | app (g : Fin f) (args : Fin (ar g) → Term f ar)

variable {f : ℕ} {ar : Fin f → ℕ}

/-- Apply a substitution. -/
def subst (σ : ℕ → Term f ar) : Term f ar → Term f ar
  | .var i => σ i
  | .app g args => .app g fun i => subst σ (args i)

/-- The variable occurrences of a term, left to right. -/
def varList : Term f ar → List ℕ
  | .var i => [i]
  | .app g args => (List.ofFn fun i => varList (args i)).flatten

/-- Rename every variable occurrence apart, numbering occurrences from `n` in a left-to-right
traversal; returns the renamed term and the next free number. -/
def linearFrom : Term f ar → ℕ → Term f ar × ℕ
  | .var _, n => (.var n, n + 1)
  | .app g args, n =>
    let step : (Fin (ar g) → Term f ar) × ℕ :=
      (List.finRange (ar g)).foldl
        (fun acc i => (Function.update acc.1 i (linearFrom (args i) acc.2).1,
          (linearFrom (args i) acc.2).2)) (fun _ => .var n, n)
    (.app g step.1, step.2)

/-- The left-linearisation of a term. -/
def linear (t : Term f ar) : Term f ar := (linearFrom t 0).1

/-- One rewrite step at the root: an instance of a rule. -/
def RootStep (R : Set (Term f ar × Term f ar)) (s t : Term f ar) : Prop :=
  ∃ l r σ, (l, r) ∈ R ∧ s = subst σ l ∧ t = subst σ r

/-- One rewrite step, at the root or in an argument. -/
inductive Step (R : Set (Term f ar × Term f ar)) : Term f ar → Term f ar → Prop
  | root {s t} : RootStep R s t → Step R s t
  | arg {g : Fin f} {args args' : Fin (ar g) → Term f ar} {i : Fin (ar g)} :
      Step R (args i) (args' i) → (∀ j, j ≠ i → args j = args' j) →
      Step R (.app g args) (.app g args')

/-- `u` is a non-variable subterm of `t`. -/
inductive SubtermNV : Term f ar → Term f ar → Prop
  | refl {g args} : SubtermNV (.app g args) (.app g args)
  | arg {g : Fin f} {args : Fin (ar g) → Term f ar} {i u} :
      SubtermNV (args i) u → SubtermNV (.app g args) u

/-- A non-trivial overlap of the left-linearised left-hand sides: two rules whose left-linearised
left-hand sides have a common instance at a non-variable subterm, other than a rule with itself at
the root. -/
def Overlap (R : Set (Term f ar × Term f ar)) : Prop :=
  ∃ l₁ r₁ l₂ r₂ u σ₁ σ₂, (l₁, r₁) ∈ R ∧ (l₂, r₂) ∈ R ∧ SubtermNV (linear l₂) u ∧
    subst σ₁ (linear l₁) = subst σ₂ u ∧ ¬ ((l₁, r₁) = (l₂, r₂) ∧ u = linear l₂)

/-- No variable occurs twice in any right-hand side. -/
def RightLinear (R : Set (Term f ar × Term f ar)) : Prop :=
  ∀ l r, (l, r) ∈ R → (varList r).Nodup

/-- Every strongly non-overlapping right-linear term rewriting system is confluent. -/
theorem main : ∀ (f : ℕ) (ar : Fin f → ℕ) (R : Set (Term f ar × Term f ar)),
    ¬ Overlap R → RightLinear R →
      ∀ s t u, Relation.ReflTransGen (Step R) s t → Relation.ReflTransGen (Step R) s u →
        ∃ v, Relation.ReflTransGen (Step R) t v ∧ Relation.ReflTransGen (Step R) u v := by
  sorry

end OMA.S_rta58_strongly_nonoverlapping_right_linear_confluence
