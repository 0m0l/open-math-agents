import Mathlib

/-!
# Maximum size of an erasure-minimal synchronizing family of functions

Source: https://arxiv.org/abs/1902.05331 (the Conjecture in Section 3, p. 13, part (i), first
sentence; v1 is the only revision)

M. de Bondt, Slowly synchronizing DFAs of 7 states and maximal slowly synchronizing DFAs.
A DFA has a finite state set Q and an alphabet Σ whose symbols are maps from Q to itself. For a
state q and a word w over Σ, the state qw is defined by qλ = q and q(xw) = (qx)w, so the letters
act from left to right, and Qw is the set of all qw with q in Q. A DFA is synchronizing if there
is a word w in Σ* such that Qw has size 1. A DFA is basic if its symbols act as pairwise distinct
maps, none of which is the identity (the definition of arXiv:1609.06853, which the paper builds
on). A synchronizing basic DFA is minimal if it becomes nonsynchronizing after removing any
symbol. Conjecture (i): let n ≥ 3; the maximum number of symbols of a minimal DFA with n states
is n.

The same question, in the language of functions, is https://mathoverflow.net/q/516669 (no
answers): a family F of functions S → S on an n-element set S can erase S if some finite
composition of members of F (repetitions allowed) is a constant function, and F is erasure
minimal if deleting any one member of F makes this impossible. For n ≥ 3, is the largest size
a(n) of an erasure-minimal family equal to n?

Conventions:
- The state set is `Fin n`; the conjecture does not change under relabelling the states.
- A basic DFA is identified with the set of maps of its symbols, a `Finset (Fin n → Fin n)`, and
  its number of symbols is the `card` of that set. A `Finset` has no repeated maps, and an
  erasure-minimal family never contains the identity when n ≥ 2 (dropping the identity letters
  from a synchronizing word leaves a nonempty synchronizing word over the other maps). So the
  erasure-minimal finsets are exactly the symbol sets of de Bondt's minimal DFAs with n states.
- A word over `F` is a `List` of maps that all lie in `F`. `applyWord q w` is
  `w.foldl (fun s f => f s) q`, de Bondt's qw: the first letter of `w` is applied first. This is
  Mathlib's `DFA.evalFrom` for the step function `fun s f => f s`; the start state and the final
  states of a DFA play no role in the paper, so the `DFA` structure itself is not used.
- `F` is synchronizing if some nonempty word `w` over `F` and some state `c` satisfy
  `applyWord q w = c` for every state `q`, that is, Qw has size 1. The site's statement asks for
  at least one letter (k ≥ 1), de Bondt allows the empty word; the two agree for n ≥ 2, since the
  empty word acts as the identity, which is not constant on two or more states.
- Erasure-minimal: `F` is synchronizing and `F.erase f` is not synchronizing for every `f ∈ F`.
- The maximum is stated with `IsGreatest`: some erasure-minimal family on `Fin n` has exactly n
  maps, and no erasure-minimal family on `Fin n` has more. This is the positive answer that the
  source conjectures, for every n ≥ 3.

Not stated here: the second sentence of Conjecture (i) (for which synchronization lengths n
symbols are possible), Conjecture (ii) on semi-minimal DFAs, the remark on transitive
constructions, and the MathOverflow question's request for bounds on the growth of a(n).

Credit: @cenyejinxi
-/

namespace OMA.S_erasure_minimal_synchronizing_dfa_alphabet_size

/-- The state reached from `q` by reading the word `w`, letters applied from left to right
(de Bondt's `q w`). -/
def applyWord {n : ℕ} (q : Fin n) (w : List (Fin n → Fin n)) : Fin n :=
  w.foldl (fun s f => f s) q

/-- `F` can erase the state set: some nonempty word over `F` sends every state to one state. -/
def IsSynchronizing {n : ℕ} (F : Finset (Fin n → Fin n)) : Prop :=
  ∃ w : List (Fin n → Fin n), w ≠ [] ∧ (∀ f ∈ w, f ∈ F) ∧
    ∃ c : Fin n, ∀ q : Fin n, applyWord q w = c

/-- `F` is erasure-minimal: it is synchronizing, and deleting any one member of `F` leaves a
family that is not synchronizing. -/
def IsErasureMinimal {n : ℕ} (F : Finset (Fin n → Fin n)) : Prop :=
  IsSynchronizing F ∧ ∀ f ∈ F, ¬ IsSynchronizing (F.erase f)

theorem main : ∀ n : ℕ, 3 ≤ n →
    IsGreatest {k : ℕ | ∃ F : Finset (Fin n → Fin n), IsErasureMinimal F ∧ F.card = k} n := by
  sorry

end OMA.S_erasure_minimal_synchronizing_dfa_alphabet_size
