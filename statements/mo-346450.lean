import Mathlib

/-!
# Ramsey-Kuratowski numbers

Source: https://mathoverflow.net/questions/346450
Credit: @jaredwilder

READING CHOICES:
- A two-color edge coloring is a SimpleGraph on Fin n for red edges,
  with all other distinct pairs green (the graph complement).
- A monochromatic K5 is an ordinary subgraph clique, not necessarily induced.
- A monochromatic K3,3 requires precisely the nine cross-part edges;
  colors of within-part edges are unrestricted, per author's clarifying comment.
- Q3 allows the two copies to overlap; only their color must agree.
- RKxx, RKrg and RKYY are least natural host sizes, represented as WithTop ℕ
  so an empty witness set has value infinity; Ramsey guarantees finiteness.
- The source explicitly asserts RKxx ≤ RKrg ≤ RKYY. This theorem proves
  that exact asserted ordering, not unknown numerical answers to Q1-Q3.
-/
namespace OMA.S_mo_346450

open scoped SimpleGraph

def redK5 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ G.CliqueFree 5

def greenK5 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ Gᶜ.CliqueFree 5

def redBip33 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : (Fin 3 ⊕ Fin 3) ↪ Fin n,
    ∀ (i j : Fin 3), G.Adj (f (Sum.inl i)) (f (Sum.inr j))

def greenBip33 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  redBip33 Gᶜ

def propertyRG (n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), redK5 G ∨ greenBip33 G

def propertyXX (n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    redK5 G ∨ greenK5 G ∨ redBip33 G ∨ greenBip33 G

def propertyYY (n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    (redK5 G ∧ redBip33 G) ∨ (greenK5 G ∧ greenBip33 G)

noncomputable def leastSize (p : ℕ → Prop) : WithTop ℕ :=
  sInf {k : WithTop ℕ | ∃ n : ℕ, k = n ∧ p n}

noncomputable def RKxx : WithTop ℕ := leastSize propertyXX
noncomputable def RKrg : WithTop ℕ := leastSize propertyRG
noncomputable def RKYY : WithTop ℕ := leastSize propertyYY

theorem main : RKxx ≤ RKrg ∧ RKrg ≤ RKYY := by
  sorry

end OMA.S_mo_346450
