import Mathlib

/-!
# Are conjunctive languages closed under complement?

Source: https://doi.org/10.1007/978-0-387-09680-3_15
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_conjunctive_complement_closure

/-- A conjunctive grammar over terminals `T` and nonterminals `N`: a start symbol and rules
`A → α₁ & ⋯ & αₘ`, each given as `(A, [α₁, …, αₘ])`. -/
abbrev CGrammar (T N : Type) := N × List (N × List (List (T ⊕ N)))

/-- `Gen R α w`: the string of terminals and nonterminals `α` generates `w` (least-fixed-point semantics):
a nonterminal `A` generates `u` when some rule `A → α₁ & ⋯ & αₘ` with `m ≥ 1` has every `αᵢ`
generating `u`. -/
inductive Gen {T N : Type} (R : List (N × List (List (T ⊕ N)))) : List (T ⊕ N) → List T → Prop where
  | nil : Gen R [] []
  | term (a : T) {α : List (T ⊕ N)} {w : List T} : Gen R α w → Gen R (Sum.inl a :: α) (a :: w)
  | nonterm {A : N} {cs : List (List (T ⊕ N))} {α : List (T ⊕ N)} {u v : List T} :
      (A, cs) ∈ R → cs ≠ [] → (∀ β ∈ cs, Gen R β u) → Gen R α v → Gen R (Sum.inr A :: α) (u ++ v)

/-- The language of a conjunctive grammar. -/
def lang {T N : Type} (G : CGrammar T N) : Set (List T) := {w | Gen G.2 [Sum.inr G.1] w}

/-- For every conjunctive grammar `G` over a finite alphabet `Σ` (with finitely many nonterminals),
there is a conjunctive grammar `H` with `L(H) = Σ* \ L(G)`. -/
theorem main : ∀ (T N : Type) [Fintype T] [Fintype N] (G : CGrammar T N),
    ∃ (N' : Type) (_ : Fintype N') (H : CGrammar T N'), lang H = (lang G)ᶜ := by
  sorry

end OMA.S_conjunctive_complement_closure
