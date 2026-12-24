import Mathlib

/-!
LeftToSolve kourovka-19-6a-upper-near-frattini
Source: https://arxiv.org/html/1401.0300v51#p1014.1.1
Credit: @asieke

M. K. Azarian, Conjecture 3.10 (2006) and Kourovka Notebook, Problem 19.6(a).
-/

namespace OMA.S_kourovka_19_6a_upper_near_frattini

universe u

/-- The intersection of the maximal members of the poset of infinite-index subgroups. -/
def upperNear (G : Type u) [Group G] : Subgroup G :=
  sInf {L : Subgroup G | Maximal (fun M : Subgroup G => Infinite (G ⧸ M)) L}

/-- The two factors are indexed by the two values of Bool. -/
theorem main :
    ∀ (F : Bool → Type u) [∀ i, Group (F i)] [∀ i, Group.IsNilpotent (F i)]
      (H : Type u) [Group H] (φ : ∀ i, H →* F i),
      (∀ i, Function.Injective (φ i)) →
      (∀ i, (φ i).range ≠ ⊤) →
      upperNear (Monoid.PushoutI φ) ≤ (Monoid.PushoutI.base φ).range := by
  sorry

end OMA.S_kourovka_19_6a_upper_near_frattini
