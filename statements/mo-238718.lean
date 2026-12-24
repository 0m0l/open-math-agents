import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.OfFn
import Mathlib.Order.WellFounded
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.SplitIfs

/-!
# Unbounded towers and the four star-invariants of filters
Source: https://mathoverflow.net/questions/238718/unbounded-towers-and-combinatorial-cardinal-characteristics-of-the-continuum
Credit: @Cameron-Lyons

We use standard cardinal characteristics with a free filter as
parameter, in the convention of Brendle, Farkas and Verner,
Towers in filters, cardinal invariants, and Luzin type families
(https://arxiv.org/abs/1605.04735). The parameter is quantified.
This answers the open-ended question in that language. It does
not assert a reduction to parameter-free Cichon diagram entries.

BT is equivalent to existence of a nonmeager free filter F with
add*(F) ≥ b. Equivalently, there exists a free filter F such
that EVERY finite-to-one image of F simultaneously satisfies
add* = cov* = non* = cof* = b. In particular the single inequality
d ≤ add*(F) for some nonmeager free filter suffices for BT.
The proof file discusses how this goes beyond the two hypotheses
in the question.

Use the finite-to-one formulation of nonmeagerness. For every
finite-to-one map, the image filter has no infinite
pseudointersection. Equivalence with the interval test for
meagerness is explained in the proof. No topological theorem
is needed for the implications between the cardinal conditions.

The height is the initial ordinal of b. We explicitly require
strict decrease modulo finite sets, no pseudointersection and
unboundedness of the increasing enumerations, as in the question.
-/

namespace OMA.S_mo_238718

open Set Function Cardinal
open scoped Classical Cardinal Ordinal

noncomputable section

abbrev Size := Cardinal.{0}
abbrev Index (b : Size) := b.ord.ToType
abbrev SeqN := ℕ → ℕ
abbrev Sub := Set ℕ
abbrev Family := Set Sub

def minimumSize {A : Type} (κ : Size) (p : Set A → Prop) :=
  (∃ X : Set A, #X ≤ κ ∧ p X) ∧ ∀ X, p X → κ ≤ #X

def dom (f g : SeqN) := ∃ N : ℕ, ∀ n ≥ N, f n ≤ g n

def bounding (b : Size) :=
  minimumSize b (fun X : Set SeqN => ¬ ∃ g, ∀ f ∈ X, dom f g)

def dominating (d : Size) :=
  minimumSize d (fun X : Set SeqN => ∀ g, ∃ f ∈ X, dom g f)

def almost (X Y : Sub) := ∃ k : ℕ, ∀ n ∈ X, k ≤ n → n ∈ Y

def enumeration (X : Sub) := Nat.nth (fun n => n ∈ X)

def BT (b : Size) :=
  ∃ T : Index b → Sub, (∀ i, (T i).Infinite) ∧
    (∀ i j, i < j → almost (T j) (T i) ∧ ¬ almost (T i) (T j)) ∧
    (¬ ∃ X : Sub, X.Infinite ∧ ∀ i, almost X (T i)) ∧
    ¬ ∃ g, ∀ i, dom (enumeration (T i)) g

def free (F : Family) :=
  F.Nonempty ∧ (∀ x ∈ F, x.Infinite) ∧
    (∀ x ∈ F, ∀ y, almost x y → y ∈ F) ∧ (∀ x ∈ F, ∀ y ∈ F, x ∩ y ∈ F)

def finiteToOne (q : SeqN) := ∀ n, {m | q m = n}.Finite
def pushF (q : SeqN) (F : Family) : Family := {x | q ⁻¹' x ∈ F}

def tall (F : Family) :=
  ∀ X : Sub, X.Infinite → ∃ Y ∈ F, ¬ almost X Y

def allTall (F : Family) := ∀ q, finiteToOne q → tall (pushF q F)

def lowerAdd (κ : Size) (F : Family) :=
  ∀ A : Family, A ⊆ F → #A < κ → ∃ X ∈ F, ∀ Y ∈ A, almost X Y

def addTest (F A : Family) := A ⊆ F ∧ ¬ ∃ X ∈ F, ∀ Y ∈ A, almost X Y
def covTest (F A : Family) := A ⊆ F ∧ tall A
def nonTest (F A : Family) :=
  (∀ X ∈ A, X.Infinite) ∧ ∀ Y ∈ F, ∃ X ∈ A, almost X Y
def cofTest (F A : Family) := A ⊆ F ∧ ∀ Y ∈ F, ∃ X ∈ A, almost X Y

def four (b : Size) (F : Family) :=
  minimumSize b (addTest F) ∧ minimumSize b (covTest F) ∧
  minimumSize b (nonTest F) ∧ minimumSize b (cofTest F)

theorem main :
    ((∃ b, bounding b) ∧ (∃ d, dominating d)) ∧
    ∀ b d, bounding b → dominating d →
      (BT b ↔ ∃ F, free F ∧ allTall F ∧ lowerAdd b F) ∧
      (BT b ↔ ∃ F, free F ∧ ∀ q, finiteToOne q → free (pushF q F) ∧ four b (pushF q F)) ∧
      ((∃ F, free F ∧ allTall F ∧ lowerAdd d F) → BT b) := by
  sorry

end

end OMA.S_mo_238718
