import Mathlib

/-!
# Is there an unstable NSOP theory in which all invariant types are coheirs?

Source: https://mathoverflow.net/questions/426149 (James E. Hanson)
Credit: @myonlinecode1988

Question (verbatim): Is there an unstable NSOP theory `T` with the property that for any
`M ⊨ T`, every `M`-invariant global type is finitely satisfiable in `M`?

This is an OPEN yes/no QUESTION, not a conjecture of the source: the source does not say which
answer it expects. `main` is the affirmative polarity; a proof or a disproof of `main` both settle
the question.

Mathlib has no monster model, stability, strict order property, invariant types or coheirs, so
they are defined below from first principles, with the standard definitions.

* Types over a model `N` are represented semantically: a complete type over `N` in the variables
  `x = (x_0, ..., x_{n-1})` is `tp(a/N)` for a tuple `a` of an elementary extension `N'` of `N`,
  and the formula `φ(x, b)` (`b` in `N`) belongs to it iff `N' ⊨ φ(a, b)`.
* A global type is a type over a monster model. No monster model is used here: it is replaced
  by an arbitrary elementary extension `N` of `M` that realizes every type over `M` in finitely
  many variables (every `|M|⁺`-saturated elementary extension does, and such extensions exist in
  the same universe). For such an `N`, a type over `N` that is `M`-invariant (membership of
  `φ(x, b)` depends only on `tp(b/M)`) extends uniquely to a global `M`-invariant type, the
  restriction to `N` of a global `M`-invariant type is `M`-invariant, and the global type is
  finitely satisfiable in `M` iff its restriction to `N` is. So the property below is the
  source's property.
* Types in finitely many variables are used; invariance and finite satisfiability of a type in
  infinitely many variables are properties of its restrictions to finitely many variables.
* `theory` is read with the usual convention of model theory: a complete first-order theory
  (the language is arbitrary). The question does not change if completeness is dropped, since
  instability, NSOP and the property all pass from a theory to a suitable completion.
* Languages and models live in one universe `u`, the usual type-theoretic rendering.
-/

namespace OMA.S_mo_426149

open FirstOrder FirstOrder.Language

universe u

variable {L : FirstOrder.Language.{u, u}}

/-- `T` is unstable: some formula `φ(x; y)` (finite tuples `x`, `y`) has the order property,
i.e. in some model of `T` there are `(a_i)`, `(b_j)`, `i, j < ω`, with `φ(a_i; b_j) ↔ i < j`. -/
def Unstable (T : L.Theory) : Prop :=
  ∃ (n m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (M : Type u) (_ : L.Structure M) (_ : M ⊨ T)
    (a : ℕ → Fin n → M) (b : ℕ → Fin m → M),
    ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

/-- `T` has the strict order property (SOP): some formula `φ(x; y)` and some sequence
`(b_i)`, `i < ω`, in a model of `T` satisfy `φ(M; b_i) ⊊ φ(M; b_{i+1})` for all `i`. -/
def HasSOP (T : L.Theory) : Prop :=
  ∃ (n m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (M : Type u) (_ : L.Structure M) (_ : M ⊨ T)
    (b : ℕ → Fin m → M),
    ∀ i : ℕ, {a : Fin n → M | φ.Realize (Sum.elim a (b i))} ⊂
      {a : Fin n → M | φ.Realize (Sum.elim a (b (i + 1)))}

/-- `b` (a tuple of `N₁`) and `b'` (a tuple of `N₂`) have the same type over `M`, where `M` is
mapped into `N₁` by `f₁` and into `N₂` by `f₂`. -/
def SameTypeOver {M N₁ N₂ : Type u} [L.Structure N₁] [L.Structure N₂]
    (f₁ : M → N₁) (f₂ : M → N₂) {m : ℕ} (b : Fin m → N₁) (b' : Fin m → N₂) : Prop :=
  ∀ (k : ℕ) (ψ : L.Formula (Fin m ⊕ Fin k)) (c : Fin k → M),
    ψ.Realize (Sum.elim b (f₁ ∘ c)) ↔ ψ.Realize (Sum.elim b' (f₂ ∘ c))

/-- The elementary extension `f : M → N` realizes every type over `M` in finitely many
variables: every finite tuple of every elementary extension of `N` has the same type over `M`
as some tuple of `N`. -/
def RealizesTypesOver {M N : Type u} [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) : Prop :=
  ∀ (N' : Type u) (_ : L.Structure N') (g : N ↪ₑ[L] N') (m : ℕ) (b : Fin m → N'),
    ∃ b' : Fin m → N, SameTypeOver (L := L) (g ∘ f) f b b'

/-- The type over `N` of the tuple `a` of the elementary extension `g : N → N'` is
`M`-invariant: whether `φ(x, b)` belongs to it depends only on the type of `b` over `M`. -/
def InvariantOver {M N N' : Type u} [L.Structure M] [L.Structure N] [L.Structure N']
    (f : M ↪ₑ[L] N) (g : N ↪ₑ[L] N') {n : ℕ} (a : Fin n → N') : Prop :=
  ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b b' : Fin m → N),
    SameTypeOver (L := L) f f b b' →
      (φ.Realize (Sum.elim a (g ∘ b)) ↔ φ.Realize (Sum.elim a (g ∘ b')))

/-- The type over `N` of the tuple `a` of the elementary extension `g : N → N'` is finitely
satisfiable in `M` (is a coheir over `M`): every formula `φ(x, b)` of it, `b` in `N`, is
satisfied in `N` by a tuple of `M`. (Types are closed under finite conjunctions, so single
formulas suffice.) -/
def FinitelySatisfiableIn {M N N' : Type u} [L.Structure M] [L.Structure N] [L.Structure N']
    (f : M ↪ₑ[L] N) (g : N ↪ₑ[L] N') {n : ℕ} (a : Fin n → N') : Prop :=
  ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → N),
    φ.Realize (Sum.elim a (g ∘ b)) →
      ∃ a₀ : Fin n → M, φ.Realize (Sum.elim (f ∘ a₀) b)

/-- For any `M ⊨ T`, every `M`-invariant global type is finitely satisfiable in `M`
(see the header for the treatment of global types). -/
def AllInvariantTypesAreCoheirs (T : L.Theory) : Prop :=
  ∀ (M : Type u) (_ : L.Structure M), M ⊨ T →
    ∀ (N : Type u) (_ : L.Structure N) (f : M ↪ₑ[L] N), RealizesTypesOver f →
      ∀ (N' : Type u) (_ : L.Structure N') (g : N ↪ₑ[L] N') (n : ℕ) (a : Fin n → N'),
        InvariantOver f g a → FinitelySatisfiableIn f g a

/-- Open question (affirmative polarity): there is an unstable NSOP (complete first-order)
theory `T` such that for any `M ⊨ T`, every `M`-invariant global type is finitely satisfiable
in `M`. -/
theorem main : ∃ (L : FirstOrder.Language.{u, u}) (T : L.Theory),
    T.IsComplete ∧ Unstable T ∧ ¬ HasSOP T ∧ AllInvariantTypesAreCoheirs T := by
  sorry

end OMA.S_mo_426149
