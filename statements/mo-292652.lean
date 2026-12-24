import Mathlib

/-!
# MathOverflow 292652: countable Boolean semitopological groups are not semi-minimal

Source: https://mathoverflow.net/questions/292652
Credit: Sudharsan Rajendiran

A semitopological group is a group with a Hausdorff topology in which multiplication is separately
continuous. A semitopological group `X` is semi-minimal if every continuous bijective homomorphism
`h : X → Y` onto a semitopological group `Y` is a topological isomorphism. The asker shows that compact
Hausdorff semitopological groups are semi-minimal and states the conjecture: no countable Boolean
semitopological group is semi-minimal. We state this conjecture.

Conventions: Boolean means `x * x = 1` for every `x`. Since every finite Hausdorff group is discrete
and hence trivially semi-minimal, countable is read as countably infinite (`Countable` and
`Infinite`). A continuous bijective homomorphism is a topological isomorphism exactly when it is
an open map. The target groups `Y` range over groups in `Type`, which is no restriction since `Y` is
in bijection with the countable group `X`.
-/

namespace OMA.S_mo_292652

/-- A semitopological group: Hausdorff topology with separately continuous multiplication. -/
def IsSemitopologicalGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  T2Space G ∧ ∀ a : G, Continuous (fun x => a * x) ∧ Continuous (fun x => x * a)

/-- Semi-minimality: every continuous bijective homomorphism onto a semitopological group is a
topological isomorphism (equivalently, an open map). -/
def IsSemiMinimal (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (Y : Type) [Group Y] [TopologicalSpace Y], IsSemitopologicalGroup Y →
    ∀ h : G →* Y, Function.Bijective h → Continuous h → IsOpenMap h

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G], Countable G → Infinite G →
      (∀ x : G, x * x = 1) → IsSemitopologicalGroup G → ¬ IsSemiMinimal G := by
  sorry

end OMA.S_mo_292652
