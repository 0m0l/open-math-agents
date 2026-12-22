import Mathlib

/-!
# A Galois connection arising from discussion concerning flat modules and pure exact sequences

Source: https://mathoverflow.net/questions/424900
Credit: @vince-gonzalez

The post makes precise a symmetry between flat modules and pure short exact sequences. For a ring
$R$, with $\mathcal R$ the right $R$-modules and $\mathcal S$ the short exact sequences of left
$R$-modules, it sets $\mathcal A \perp \mathcal B$ to mean that $M \otimes_R \mathcal E$ stays exact
for every $M \in \mathcal A$ and every $\mathcal E \in \mathcal B$, and observes that the two
orthogonals
$$\mathcal A^{\perp} = \{\mathcal E \mid \mathcal A \perp \{\mathcal E\}\}, \qquad
  {}^{\perp}\mathcal B = \{M \mid \{M\} \perp \mathcal B\}$$
form an antitone Galois connection, under which ${}^{\perp}\mathcal S$ is the flat modules and
$\mathcal R^{\perp}$ the pure short exact sequences. It then asks what the two closure operators
${}^{\perp}(\mathcal A^{\perp})$ and $({}^{\perp}\mathcal B)^{\perp}$ are explicitly.

Formalized here is the structure the post sets up, for an arbitrary relation `r` in place of
tensoring-stays-exact: the two orthogonals are an antitone Galois connection -- `B ⊆ perpR r A` iff
`A ⊆ perpL r B` -- each composite is extensive, each orthogonal is order reversing, and the
composites are idempotent, so they really are closure operators. What is NOT captured is the
question asked: nothing here identifies the orthogonals with flat modules or pure exact sequences,
and nothing here describes either closure operator explicitly.
-/

namespace OMA.S_mo_424900

/-- The right orthogonal of `A` under a relation `r`. -/
def perpR {α β : Type} (r : α → β → Prop) (A : Set α) : Set β := {b | ∀ a ∈ A, r a b}

/-- The left orthogonal of `B` under a relation `r`. -/
def perpL {α β : Type} (r : α → β → Prop) (B : Set β) : Set α := {a | ∀ b ∈ B, r a b}

theorem main : ∀ (α β : Type) (r : α → β → Prop),
    (∀ (A : Set α) (B : Set β), B ⊆ perpR r A ↔ A ⊆ perpL r B) ∧
      (∀ A : Set α, A ⊆ perpL r (perpR r A)) ∧
        (∀ B : Set β, B ⊆ perpR r (perpL r B)) ∧
          (∀ A A' : Set α, A ⊆ A' → perpR r A' ⊆ perpR r A) ∧
            (∀ A : Set α, perpR r (perpL r (perpR r A)) = perpR r A) := by
  sorry

end OMA.S_mo_424900
