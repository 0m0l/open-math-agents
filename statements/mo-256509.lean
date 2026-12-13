import Mathlib

/-!
# Searching for a planted biclique in sparse Bernoulli background

Source: https://mathoverflow.net/questions/256509 .
Credit: @seionwon (Codex).

The goal is to find a k by r biclique when one has been planted and other
edges have small probability p. For each t-subset of rows the algorithm
intersects its neighborhoods. If exactly r columns survive, it checks
that at least k rows contain all of them. One may also exchange the two
sides. The output is a family of right sets, each with a certified left
witness. The seed count is an explicit bound on the search. An exhaustive
fallback examines all r-subsets of a seed neighborhood and is complete on
every input for t≤k. Its expected candidate count is explicit in the null and planted models.

For the success guarantee, name the k planted rows and r planted columns
first; the algorithm itself is given only the adjacency matrix. Let
b disjoint blocks of t planted rows be designated for the probability
analysis. Their edges to the n outside columns are independent Bernoulli
bits. All remaining entries outside the planted rectangle can be chosen
arbitrarily, even after seeing these bits. This includes the independent
background in the question. A second bound covers looking for an entirely
accidental k by r biclique in the unplanted graph.
-/

namespace OMA.S_mo_256509

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

abbrev Graph (L R : Type*) := L → R → Bool

def completeOn {L R : Type*} (g : Graph L R) (A : Finset L) (B : Finset R) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, g x y = true

def commonRight {L R : Type*} [Fintype R] [DecidableEq L]
    (g : Graph L R) (S : Finset L) : Finset R :=
  univ.filter (fun y => ∀ x ∈ S, g x y = true)

def commonLeft {L R : Type*} [Fintype L] [DecidableEq R]
    (g : Graph L R) (B : Finset R) : Finset L :=
  univ.filter (fun x => ∀ y ∈ B, g x y = true)

def scan {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (g : Graph L R) (k r t : ℕ) : Finset (Finset R) :=
  ((univ.powersetCard t).image (commonRight g)).filter (fun B => B.card=r ∧ k≤(commonLeft g B).card)

/-- Keep every r-subset of every seed neighborhood when exact completeness is required. -/
def exhaustive {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (g : Graph L R) (k r t : ℕ) : Finset (Finset R) :=
  ((univ.powersetCard t).biUnion fun S => (commonRight g S).powersetCard r).filter
    (fun B => k≤(commonLeft g B).card)

/-- Number of candidate checks with multiplicity, before deduplicating column sets. -/
def checks {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L]
    (g : Graph L R) (t r : ℕ) : ℕ :=
  ∑ S ∈ univ.powersetCard t, Nat.choose (commonRight g S).card r

abbrev Noise (b n t : ℕ) := Fin b → Fin n → Fin t → Bool

noncomputable def blockLaw (b n t : ℕ) (p : I) : Measure (Noise b n t) :=
  Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ => bernoulliMeasure true false p

noncomputable def background (M N : ℕ) (p : I) : Measure (Graph (Fin M) (Fin N)) :=
  Measure.pi fun _ => Measure.pi fun _ => bernoulliMeasure true false p

/-- Force the planted rectangle to be complete in an otherwise iid background. -/
def withPlant {L R : Type*} [DecidableEq L] [DecidableEq R] (g : Graph L R)
    (P : Finset L) (Q : Finset R) : Graph L R :=
  fun x y => if x∈P ∧ y∈Q then true else g x y

def plantedSide (r n : ℕ) : Finset (Fin r ⊕ Fin n) := univ.map Function.Embedding.inl

/-- The row injection marks b disjoint seeds for the analysis alone. Every
unconstrained entry is supplied by the arbitrary filler graph. -/
noncomputable def plant {k m r n b t : ℕ} (rows : (Fin b × Fin t) ↪ Fin k)
    (z : Noise b n t) (fill : Graph (Fin k ⊕ Fin m) (Fin r ⊕ Fin n)) :
    Graph (Fin k ⊕ Fin m) (Fin r ⊕ Fin n) := by
  classical
  exact fun x y => match x,y with
    | Sum.inl _, Sum.inl _ => true
    | Sum.inl a, Sum.inr j =>
      if h : ∃ u, rows u = a then z h.choose.1 j h.choose.2 else fill x y
    | Sum.inr _, _ => fill x y

theorem main :
    (∀ M N k r t : ℕ, ∀ g : Graph (Fin M) (Fin N),
      (scan g k r t).card ≤ Nat.choose M t ∧
      ∀ B ∈ scan g k r t, B.card=r ∧ ∃ A : Finset (Fin M), A.card=k ∧ completeOn g A B) ∧
    (∀ k m r n b t : ℕ, ∀ p : I, ∀ rows : (Fin b × Fin t) ↪ Fin k,
      ∀ fill : Noise b n t → Graph (Fin k ⊕ Fin m) (Fin r ⊕ Fin n),
      1-(1-(1-(p:ℝ)^t)^n)^b ≤ (blockLaw b n t p).real
        {z | plantedSide r n ∈ scan (plant rows z (fill z)) k r t}) ∧
    (∀ M N k r : ℕ, ∀ p : I,
      (background M N p).real {g | ∃ A : Finset (Fin M), ∃ B : Finset (Fin N),
        A.card=k ∧ B.card=r ∧ completeOn g A B} ≤
      (Nat.choose M k:ℝ)*(Nat.choose N r:ℝ)*(p:ℝ)^(k*r)) ∧
    (∀ M N k r t : ℕ, t≤k → ∀ g : Graph (Fin M) (Fin N), ∀ B : Finset (Fin N),
      B ∈ exhaustive g k r t ↔ B.card=r ∧ ∃ A : Finset (Fin M), A.card=k ∧ completeOn g A B) ∧
    (∀ M N t r : ℕ, ∀ p : I, (∫ g, (checks g t r:ℝ) ∂background M N p) =
      (Nat.choose M t:ℝ)*(Nat.choose N r:ℝ)*(p:ℝ)^(t*r)) ∧
    (∀ M N t r : ℕ, ∀ p : I, ∀ P : Finset (Fin M), ∀ Q : Finset (Fin N),
      (∫ g, (checks (withPlant g P Q) t r:ℝ) ∂background M N p) =
      ∑ A ∈ (univ : Finset (Fin M)).powersetCard t, ∑ B ∈ (univ : Finset (Fin N)).powersetCard r,
        (p:ℝ)^((A ∩ P).card*(B \ Q).card+(A \ P).card*B.card)) := by
  sorry

end OMA.S_mo_256509
