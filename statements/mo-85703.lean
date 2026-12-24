import Mathlib

/-!
# Slightly improving bounds on two-color Ramsey numbers by globally pruning edges

Source: https://mathoverflow.net/questions/85703
Credit: @jaredwilder

READING CHOICES:
- The candidate two-coloured complete graphs have vertex set Fin N.
- An edge label is an unordered pair represented by its sorted endpoints a < b.
- A colouring is the set of red edges; every other edge is blue.
- A counterexample at vertex count N is a colouring with neither an m-red-clique
  nor a k-blue-clique, as in the source's Ramsey-number condition.
- S is any finite collection of candidate colourings; the target counterexample
  must actually belong to S. No such graph is asserted to exist when N is too large.
- A global pruning operation is one chosen edge label. At each stage that
  edge is deleted if red in every candidate graph; blue edges are not deleted.
- The schedule is a single fixed sequence of edge labels for all candidate graphs.
- Observations are per-candidate red-edge counts after each prefix of the schedule.
  The source also permits blue counts and connectivity; we show red counts suffice.
- To isolate a counterexample means its full observation sequence uniquely
  distinguishes it from all other candidate graphs in S.
- This answers the source's existence question; no claim of computational
  improvement over exhaustive search is made.
-/

namespace OMA.S_mo_85703

abbrev Edge (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

abbrev Colouring (N : ℕ) := Finset (Edge N)

def IsRedClique {N : ℕ} (R : Colouring N) (U : Finset (Fin N)) : Prop :=
  ∀ a b : Fin N, a ∈ U → b ∈ U → ∀ hab : a < b,
    (⟨(a, b), hab⟩ : Edge N) ∈ R

def IsBlueClique {N : ℕ} (R : Colouring N) (U : Finset (Fin N)) : Prop :=
  ∀ a b : Fin N, a ∈ U → b ∈ U → ∀ hab : a < b,
    (⟨(a, b), hab⟩ : Edge N) ∉ R

def IsRamseyCounterexample (N m k : ℕ) (R : Colouring N) : Prop :=
  (∀ U : Finset (Fin N), U.card = m → ¬ IsRedClique R U) ∧
  (∀ U : Finset (Fin N), U.card = k → ¬ IsBlueClique R U)

/-- The count of red edges remaining after the first i globally
selected red-edge deletion instructions. -/
noncomputable def redCountAfter {N : ℕ} (R : Colouring N)
    (schedule : List (Edge N)) (i : ℕ) : ℕ := by
  classical
  exact (R \ (schedule.take i).toFinset).card

/-- If a Ramsey counterexample belongs to the candidate set, a single
global sequence of label deletions isolates it from all candidates using
only per-graph red-edge counts. -/
theorem main :
    ∀ (N m k : ℕ) (S : Finset (Colouring N))
      (Gce : Colouring N),
      Gce ∈ S →
      IsRamseyCounterexample N m k Gce →
      ∃ schedule : List (Edge N),
        schedule.Nodup ∧ schedule.toFinset = Finset.univ ∧
        ∀ G ∈ S,
          (∀ i : ℕ, redCountAfter G schedule i =
            redCountAfter Gce schedule i) →
          G = Gce := by
  sorry

end OMA.S_mo_85703
