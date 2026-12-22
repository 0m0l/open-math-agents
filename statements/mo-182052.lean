import Mathlib

/-!
# Minimal girth of a two-generator Cayley graph of Alt(n) whose girth relator is not a proper power

Source: https://mathoverflow.net/questions/182052

Credit: Sudharsan Rajendiran

A girth relator of a Cayley graph is a word obtained by reading the edge labels along a
shortest loop. The question asks for the smallest girth of a Cayley graph of Alt(n) with
respect to two generators, given that no girth relator is a proper power. The asker suspects
that the answer is 6 (for all large n), the relator aabABB being the smallest candidate.

Formalization conventions: a generating pair is a map `g : Fin 2 → alternatingGroup (Fin n)`
whose range generates the group. Words are elements of the free group on two letters, with
length the length of the reduced word; a relator is a nontrivial reduced word evaluating to 1,
so a shortest loop in the (undirected) Cayley graph for the generators and their inverses reads
a shortest relator. The girth is the least length of a relator. A word is a proper power if it
equals `v ^ k` with `k ≥ 2`. We state the asker's suspicion as: for all sufficiently large n, 6 is
the least girth over generating pairs of Alt(n) none of whose girth relators is a proper power.
-/

namespace OMA.S_mo_182052

/-- Evaluation of a two-letter word at a pair of elements of Alt(n). -/
def ev {n : ℕ} (g : Fin 2 → alternatingGroup (Fin n)) :
    FreeGroup (Fin 2) →* alternatingGroup (Fin n) :=
  FreeGroup.lift g

/-- Length of the reduced word. -/
def len (w : FreeGroup (Fin 2)) : ℕ := w.toWord.length

/-- A relator: a nontrivial reduced word that evaluates to the identity. -/
def IsRelator {n : ℕ} (g : Fin 2 → alternatingGroup (Fin n)) (w : FreeGroup (Fin 2)) : Prop :=
  w ≠ 1 ∧ ev g w = 1

/-- The girth of the Cayley graph: the least length of a relator. -/
noncomputable def girth {n : ℕ} (g : Fin 2 → alternatingGroup (Fin n)) : ℕ :=
  sInf {k | ∃ w, IsRelator g w ∧ len w = k}

/-- A girth relator: a relator of minimal length. -/
def IsGirthRelator {n : ℕ} (g : Fin 2 → alternatingGroup (Fin n)) (w : FreeGroup (Fin 2)) :
    Prop :=
  IsRelator g w ∧ len w = girth g

/-- A proper power in the free group. -/
def IsProperPower (w : FreeGroup (Fin 2)) : Prop :=
  ∃ (v : FreeGroup (Fin 2)) (k : ℕ), 2 ≤ k ∧ w = v ^ k

/-- A generating pair of Alt(n) none of whose girth relators is a proper power. -/
def Admissible {n : ℕ} (g : Fin 2 → alternatingGroup (Fin n)) : Prop :=
  Subgroup.closure (Set.range g) = ⊤ ∧ ∀ w, IsGirthRelator g w → ¬ IsProperPower w

theorem main :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IsLeast {k : ℕ | ∃ g : Fin 2 → alternatingGroup (Fin n), Admissible g ∧ girth g = k} 6 := by
  sorry

end OMA.S_mo_182052
