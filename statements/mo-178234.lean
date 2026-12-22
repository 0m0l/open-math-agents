import Mathlib

/-!
# The places of finite graphs in well-orderings extending the minor order

Source: https://mathoverflow.net/questions/178234 by Wojowu.
Statement and proof by @sturdy4days.

The comment on the question points out that a well-order extending the minor
order need not be unique. We determine exactly the possible finite places,
even when its order type is fixed in advance. Here place means the ordinal
of all strict predecessors, starting at zero. We use finite simple graphs
up to isomorphism, allow the empty graph and count isolated vertices.

Every graph with an edge can occupy every finite place starting with its
number of proper minor classes. This answers the examples K₃,₃, K₅ and the
Petersen graph simultaneously and applies to any proposed order type for
which such an extension exists. We do not need the precise value of the
maximal order type.
-/

namespace OMA.S_mo_178234

/-- Finite simple graphs up to isomorphism, including the empty graph. -/
abbrev Label := Σ n : ℕ, SimpleGraph (Fin n)

def graphSetoid : Setoid Label where
  r x y := Nonempty (SimpleGraph.Iso x.2 y.2)
  iseqv := by
    constructor
    · intro x
      exact ⟨RelIso.refl _⟩
    · rintro x y ⟨e⟩
      exact ⟨e.symm⟩
    · rintro x y z ⟨e⟩ ⟨f⟩
      exact ⟨e.trans f⟩

abbrev Graph := Quotient graphSetoid

def mkGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Graph :=
  Quotient.mk graphSetoid ⟨n, G⟩

def vertices : Graph → ℕ :=
  Quotient.lift (fun x : Label => x.1) (by
    rintro x y ⟨e⟩
    exact Fin.equiv_iff_eq.mp ⟨e.toEquiv⟩)

/-- The number of ordered adjacent pairs, twice the number of edges. -/
noncomputable def arcs : Graph → ℕ :=
  Quotient.lift (fun x : Label => Nat.card {p : Fin x.1 × Fin x.1 // x.2.Adj p.1 p.2}) (by
    rintro x y ⟨e⟩
    exact Nat.card_congr (Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv)
      (fun _ => e.map_rel_iff.symm)))

/-- The standard branch set description of a minor. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/statements/mo-333081.lean#L18-L22 (via LTS Wiki)
def BranchMinor {n m : ℕ} (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin m)) : Prop :=
  ∃ B : Fin n → Set (Fin m),
    (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)

def MinorStep (x y : Graph) : Prop :=
  x ≠ y ∧ ∃ (n m : ℕ) (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin m)),
    x = mkGraph H ∧ y = mkGraph G ∧ BranchMinor H G

/-- A nonempty sequence of proper minor operations, with the smaller graph first. -/
def ProperMinor (x y : Graph) : Prop := Relation.TransGen MinorStep x y
/-- Pass from a graph on any finite type to its isomorphism class. -/
noncomputable def finiteGraphClass {V : Type} [Fintype V] (G : SimpleGraph V) : Graph :=
  mkGraph (G.comap (Fintype.equivFin V).symm)

noncomputable def K33 : Graph :=
  finiteGraphClass (completeBipartiteGraph (Fin 3) (Fin 3))

noncomputable def K5 : Graph := mkGraph (⊤ : SimpleGraph (Fin 5))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/statements/mo-257045.lean#L26-L27 (via LTS Wiki)
/-- The Petersen graph as the Kneser graph on the two-element subsets of a five-set. -/
def petersen : SimpleGraph {s : Finset (Fin 5) // s.card = 2} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

noncomputable def Petersen : Graph := finiteGraphClass petersen

/-- A strict well-order extends the minor order if all proper minors come first. -/
def ExtendsMinor (r : Graph → Graph → Prop) : Prop := ∀ x y, ProperMinor x y → r x y

/-- The finite positions possible for G in well-orderings of this same type. -/
def Places (r : Graph → Graph → Prop) [IsWellOrder Graph r] (G : Graph) : Prop :=
  ∀ n : ℕ, {H | ProperMinor H G}.ncard ≤ n ↔
    ∃ s : Graph → Graph → Prop, ∃ _ : IsWellOrder Graph s, ExtendsMinor s ∧
      Ordinal.type s = Ordinal.type r ∧ Ordinal.typein s G = n

theorem main :
    (∃ r : Graph → Graph → Prop, IsWellOrder Graph r ∧ ExtendsMinor r) ∧
    ∀ (r : Graph → Graph → Prop) [IsWellOrder Graph r], ExtendsMinor r →
      (∀ G, 0 < arcs G → Places r G) ∧ Places r K33 ∧ Places r K5 ∧ Places r Petersen := by
  sorry

end OMA.S_mo_178234
