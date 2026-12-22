import Mathlib.Computability.PartrecCode
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-sided random oracle hypothesis

Source: Alex Mennen, https://mathoverflow.net/questions/272717 (CC BY-SA).
Credit: @NotAnonymous33

The question asks for a counterexample to the implication from almost sure
relativized inclusion to ordinary inclusion. We use the acceptable classes
of Bennett and Gill, SIAM J. Comput. 10 (1981), p. 110, with *stronger*
requirements on the witnesses. Binary words are numbered in length-lex
order starting at 0. Languages and oracles are their characteristic streams.

* One fixed set of programs must work for every oracle. Each program below
  is uniformly total. A stage computes a bound from the input, reads that
  many initial bits of its oracle, and runs a primitive recursive Boolean
  test on the input and the resulting finite list. A finite composition
  means using a preceding stage to answer oracle queries. These are ordinary
  uniform oracle indices, with no machine chosen depending on the oracle.
* We demand invariance under **all** permutations of words and under
  mutual reduction by such programs. This implies both invariances on
  p. 110. In particular any polynomial-time oracle reduction can be
  clocked on all oracles and implemented by one stage. A time bound t
  bounds every query length by t, so the first 2^(t+1) words suffice,
  and bounded simulation on a supplied finite table is primitive recursive.
* The ordinary classes use the empty oracle. The probability is the
  countable product of fair coins.

This is the formal counterexample question, not a claim about the
particular conventional complexity classes mentioned in the discussion.
-/

namespace OMA.S_mo_272717

abbrev Tape := ℕ → Bool

def bits (A : Tape) (n : ℕ) : List Bool := (List.range n).map A

/-- Uniform, oracle-independent programs for language-valued maps. -/
inductive Uniform : (Tape → Tape) → Prop
  | ident : Uniform id
  | table (size : ℕ → ℕ) (test : ℕ × List Bool → Bool)
      (hs : Primrec size) (ht : Primrec test) :
      Uniform (fun A n => test (n, bits A (size n)))
  | compose {F G : Tape → Tape} (hf : Uniform F) (hg : Uniform G) : Uniform (F ∘ G)

/-- Access to B suffices to compute A. -/
def Reads (A B : Tape) : Prop := ∃ F, Uniform F ∧ F B = A

/-- A sufficient, strengthened form of the Bennett–Gill acceptability conditions. -/
def Acceptable (C : Tape → Set Tape) : Prop :=
  (∃ I : Set (Tape → Tape), (∀ F ∈ I, Uniform F) ∧
    ∀ A, C A = (fun F => F A) '' I) ∧
  (∀ (A L : Tape) (e : Equiv.Perm ℕ), L ∈ C A ↔ L ∘ e ∈ C A) ∧
  ∀ A B, Reads A B → Reads B A → C A = C B

/-- Fair-coin almost sure truth, stated using the defining outer-measure
criterion. For each k the exceptional oracles must be covered by countably
many prefix cylinders of total mass at most 2^(-k). A cylinder given by
a word of length m costs 2^(-m). All terms are nonnegative, so a bound
on every partial sum is exactly the bound on total mass. -/
def AlmostSure (P : Tape → Prop) : Prop :=
  ∀ k : ℕ, ∃ cover : ℕ → List Bool,
    (∀ A, ¬P A → ∃ i, bits A (cover i).length = cover i) ∧
    ∀ N : ℕ, ∑ i ∈ Finset.range N, (1 / 2 : ℚ) ^ (cover i).length ≤ (1 / 2 : ℚ) ^ k

def blank : Tape := fun _ => false

theorem main :
    ∃ C D : Tape → Set Tape, Acceptable C ∧ Acceptable D ∧
      (AlmostSure fun A => C A ⊆ D A) ∧ ¬ C blank ⊆ D blank := by
  sorry

end OMA.S_mo_272717
