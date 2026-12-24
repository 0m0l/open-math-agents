import Mathlib

open Cardinal
open scoped Cardinal

namespace OMA.S_mo_515415

abbrev Pt (k : Cardinal.{0}) (I : Type) := {s : Set I // #s < k}
abbrev Test (D : Type) := D → Prop
abbrev Vote (D : Type) := Test D → Prop

structure Ultra {D : Type} (U : Vote D) : Prop where
  top : U (fun _ => True)
  neg : ∀ A : Test D, U (fun s => ¬ A s) ↔ ¬ U A
  meet : ∀ A B : Test D, U (fun s => A s ∧ B s) ↔ U A ∧ U B

/-- Small cones and diagonal closure give precisely fineness, k-completeness
and normality. Index any small family by a small subset of I and intersect
its diagonal with that cone. On smaller bases the full cone suffices. -/
structure NF {k : Cardinal.{0}} {I : Type} (U : Vote (Pt k I)) : Prop extends Ultra U where
  cone : ∀ a : Pt k I, U (fun s => a.val ⊆ s.val)
  diag : ∀ R : I → Test (Pt k I), U (fun s => ∀ i ∈ s.val, U (R i) → R i s)

def Super (k : Cardinal.{0}) : Prop :=
  ℵ₀ < k ∧ ∀ I : Type, ∃ U : Vote (Pt k I), NF U

/-- U belongs to the ultrapower by V, expressed in representatives.
Identify I with the seed [id] = j''I. For an ordinal base the order
on this seed inherited from j(I) gives the internal increasing enumeration,
so this is the usual ordinal presentation up to an internal isomorphism.
Each small a is represented by
the constant a since j(a) = j''a. The first two clauses say that [d]
has as elements precisely those constants, so represents P_k(I).
Every subset A is represented by its trace on d. Conversely every
internal subset of [d] agrees with such a trace by the second clause.
The last clauses identify [F] on these traces with U. -/
def Below {k : Cardinal.{0}} {I : Type} (U V : Vote (Pt k I)) : Prop :=
  ∃ (d : Pt k I → Test (Pt k I)) (F : Pt k I → Vote (Pt k I)),
    (∀ a, V (fun x => d x a)) ∧
    (∀ f : Pt k I → Pt k I, V (fun x => d x (f x)) →
      ∃ a, V (fun x => f x = a)) ∧
    (∀ x (A B : Test (Pt k I)), (∀ a, d x a → (A a ↔ B a)) → (F x A ↔ F x B)) ∧
    (∀ A, U A ↔ V (fun x => F x A))

abbrev MeasureNF (k : Cardinal.{0}) (I : Type) :=
  {U : Vote (Pt k I) // NF U}

def Mitchell {k : Cardinal.{0}} {I : Type} (U V : MeasureNF k I) : Prop :=
  Below U.val V.val

/-- Acc.rank takes the supremum of the successors of predecessor ranks.
The height takes the same supremum over all normal fine measures. -/
def HasHeight (k : Cardinal.{0}) (I : Type) (α : Ordinal.{0}) : Prop :=
  ∃ h : WellFounded (Mitchell (k := k) (I := I)),
    (⨆ U : MeasureNF k I, Order.succ (h.apply U).rank) = α

def SettlesAt (k : Cardinal.{0}) (α : Ordinal.{0}) : Prop :=
  ∃ b : Cardinal.{0}, ∀ I : Type, b ≤ #I → HasHeight k I α

theorem main :
    (∀ k : Cardinal.{0}, Super k → ¬ ∃ α : Ordinal.{0}, SettlesAt k α) ∧
    (¬ ∃ k : Cardinal.{0}, Super k ∧ (∀ l < k, ¬ Super l) ∧ SettlesAt k 2) := by sorry

end OMA.S_mo_515415
