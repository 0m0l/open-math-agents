import Mathlib

/-!
# Conjunctive query entailment in SROIQ

Source: https://ceur-ws.org/Vol-1577/paper_12.pdf
Credit: @nlhoahiep

Question, as the problem states it: "SROIQ (the logic behind OWL 2 DL) has decidable consistency.
Given a SROIQ knowledge base K and a Boolean conjunctive query q whose atoms may use non-simple
roles (transitive roles or roles defined by role chains), is it decidable whether q holds in every
model of K (finite or infinite)?"

Conventions (the standard syntax and semantics of SROIQ, which the problem does not restate):
* Concept names, role names and individual names are indexed by `ℕ`. A role expression is a role
  name with a flag for its inverse (`ℕ × Bool`).
* A concept is built as a list of nodes, each referring to earlier nodes, which is the usual syntax
  tree written out. A node `(k, A, r, inv, m, a, x, y)` is read by its kind `k`: `0` is `⊤`, `1` is
  `⊥`, `2` the concept name `A`, `3` is `¬C_x`, `4` is `C_x ⊓ C_y`, `5` is `C_x ⊔ C_y`, `6` is
  `∃R.C_x`, `7` is `∀R.C_x`, `8` is `≥ m R.C_x`, `9` the nominal `{a}`, `10` is `∃R.Self`, and any
  other kind is `⊥`, with `R` the role `(r, inv)`.
* A knowledge base is the tuple `KB`: role inclusions `R₁ ∘ ⋯ ∘ R_k ⊑ R` (role chains, so
  transitivity is the chain `R ∘ R ⊑ R`), disjointness of roles, concept inclusions `C_x ⊑ C_y`, and
  assertions `C_x(a)`, `R(a,b)`, `a ≈ b`, `a ≉ b`, together with the concept nodes they use. It is a
  tuple of lists of numbers rather than a structure so that it is `Primcodable`, which is what makes
  "decidable" expressible. `Simple R` is the usual condition that number restrictions use only
  simple roles: `R` is implied by no chain of length at least two.
* An interpretation is a nonempty domain with a set for each concept name, a relation for each role
  name and an element for each individual name; `evalConcept` is the semantics above, and `IsModel`
  says every axiom and assertion holds. Both finite and infinite models are allowed, as the problem
  says.
* A Boolean conjunctive query is a list of atoms over variables `ℕ`: `inl (A, x)` for `A(x)` and
  `inr (R, x, y)` for `R(x, y)`, with `R` any role expression, simple or not. It holds in an
  interpretation when some assignment of the variables makes every atom true.
* "Is it decidable" is: some computable function of the knowledge base and the query decides whether
  the query holds in every model.

`main` states the positive answer. Its negation (no such algorithm) is the negative answer.
-/

namespace OMA.S_sroiq_cq_entailment

/-- A role expression: a role name and a flag for its inverse. -/
abbrev Role := ℕ × Bool

/-- A node of a concept: kind, concept name, role name, inverse flag, number, individual, and two
sub-concept indices. -/
abbrev Node := ℕ × ℕ × ℕ × Bool × ℕ × ℕ × ℕ × ℕ

/-- A concept, written as a list of nodes, each using only earlier ones. -/
abbrev Concept := List Node

/-- A knowledge base: concepts, role chains, disjoint roles, concept inclusions, concept
assertions, role assertions, equalities and inequalities. -/
abbrev KB := Concept × List (List Role × Role) × List (Role × Role) × List (ℕ × ℕ) ×
  List (ℕ × ℕ) × List (Role × ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- The concepts of a knowledge base. -/
def concepts (K : KB) : Concept := K.1

/-- The role inclusions. -/
def chains (K : KB) : List (List Role × Role) := K.2.1

/-- The disjoint pairs of roles. -/
def disjointRoles (K : KB) : List (Role × Role) := K.2.2.1

/-- The concept inclusions, as pairs of node indices. -/
def tbox (K : KB) : List (ℕ × ℕ) := K.2.2.2.1

/-- The concept assertions `C_x(a)`. -/
def cass (K : KB) : List (ℕ × ℕ) := K.2.2.2.2.1

/-- The role assertions `R(a, b)`. -/
def rass (K : KB) : List (Role × ℕ × ℕ) := K.2.2.2.2.2.1

/-- The equalities `a ≈ b`. -/
def eqs (K : KB) : List (ℕ × ℕ) := K.2.2.2.2.2.2.1

/-- The inequalities `a ≉ b`. -/
def neqs (K : KB) : List (ℕ × ℕ) := K.2.2.2.2.2.2.2

/-- An interpretation over the domain `D`. -/
structure Interp (D : Type) where
  /-- the domain is nonempty -/
  ne : Nonempty D
  /-- the extension of each concept name -/
  cI : ℕ → Set D
  /-- the extension of each role name -/
  rI : ℕ → D → D → Prop
  /-- the element named by each individual -/
  iI : ℕ → D

/-- The extension of a role expression. -/
def evalRole {D : Type} (I : Interp D) (R : Role) (x y : D) : Prop :=
  if R.2 then I.rI R.1 y x else I.rI R.1 x y

/-- The extension of a chain of roles. -/
def evalChain {D : Type} (I : Interp D) : List Role → D → D → Prop
  | [], x, y => x = y
  | R :: Rs, x, y => ∃ z, evalRole I R x z ∧ evalChain I Rs z y

/-- The extension of the concept at index `j`. -/
def evalConcept {D : Type} (I : Interp D) (C : Concept) : ℕ → Set D
  | j =>
    match C[j]? with
    | none => ∅
    | some (k, A, r, inv, m, a, x, y) =>
      if hxy : x < j ∧ y < j then
        if k = 0 then Set.univ
        else if k = 1 then ∅
        else if k = 2 then I.cI A
        else if k = 3 then (evalConcept I C x)ᶜ
        else if k = 4 then evalConcept I C x ∩ evalConcept I C y
        else if k = 5 then evalConcept I C x ∪ evalConcept I C y
        else if k = 6 then {d | ∃ e, evalRole I (r, inv) d e ∧ e ∈ evalConcept I C x}
        else if k = 7 then {d | ∀ e, evalRole I (r, inv) d e → e ∈ evalConcept I C x}
        else if k = 8 then
          {d | ∃ s : Finset D, s.card = m ∧ ∀ e ∈ s, evalRole I (r, inv) d e ∧
            e ∈ evalConcept I C x}
        else if k = 9 then {I.iI a}
        else if k = 10 then {d | evalRole I (r, inv) d d}
        else ∅
      else ∅
  termination_by j => j
  decreasing_by all_goals omega

/-- `R` is simple: no chain of length at least two implies it. -/
def Simple (K : KB) (R : Role) : Prop :=
  ∀ c ∈ chains K, 2 ≤ c.1.length → c.2 ≠ R

/-- Number restrictions use only simple roles. -/
def WellFormed (K : KB) : Prop :=
  ∀ nd ∈ concepts K, nd.1 = 8 → Simple K (nd.2.2.1, nd.2.2.2.1)

/-- `I` is a model of `K`. -/
def IsModel {D : Type} (K : KB) (I : Interp D) : Prop :=
  (∀ c ∈ chains K, ∀ x y, evalChain I c.1 x y → evalRole I c.2 x y) ∧
  (∀ p ∈ disjointRoles K, ∀ x y, ¬ (evalRole I p.1 x y ∧ evalRole I p.2 x y)) ∧
  (∀ p ∈ tbox K, evalConcept I (concepts K) p.1 ⊆ evalConcept I (concepts K) p.2) ∧
  (∀ p ∈ cass K, I.iI p.2 ∈ evalConcept I (concepts K) p.1) ∧
  (∀ p ∈ rass K, evalRole I p.1 (I.iI p.2.1) (I.iI p.2.2)) ∧
  (∀ p ∈ eqs K, I.iI p.1 = I.iI p.2) ∧
  ∀ p ∈ neqs K, I.iI p.1 ≠ I.iI p.2

/-- An atom of a Boolean conjunctive query. -/
abbrev Atom := (ℕ × ℕ) ⊕ (Role × ℕ × ℕ)

/-- The query holds in the interpretation. -/
def QueryHolds {D : Type} (I : Interp D) (q : List Atom) : Prop :=
  ∃ v : ℕ → D, ∀ at' ∈ q, match at' with
    | .inl (A, x) => v x ∈ I.cI A
    | .inr (R, x, y) => evalRole I R (v x) (v y)

/-- The query holds in every model of the knowledge base. -/
def Entails (K : KB) (q : List Atom) : Prop :=
  ∀ (D : Type) (I : Interp D), IsModel K I → QueryHolds I q

/-- Conjunctive query entailment in SROIQ is decidable. -/
theorem main : ∃ d : KB × List Atom → Bool, Computable d ∧
    ∀ (K : KB) (q : List Atom), WellFormed K → (d (K, q) = true ↔ Entails K q) := by
  sorry

end OMA.S_sroiq_cq_entailment
