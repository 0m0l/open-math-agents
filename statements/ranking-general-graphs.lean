import Mathlib

namespace OMA.S_ranking_general_graphs

def Graph {V : Type} (E : V → V → Bool) : Prop :=
  (∀ u v, E u v = E v u) ∧ (∀ u, E u u = false)

def HasMatching {V : Type} (E : V → V → Bool) (m : ℕ) : Prop :=
  ∃ e : Fin m × Bool → V, Function.Injective e ∧
    ∀ i, E (e (i, false)) (e (i, true)) = true

-- F is the set of free vertices. After the first successful test in
-- this scan u is no longer free, so all later tests leave F unchanged.
def rankStep {V : Type} [DecidableEq V] (E : V → V → Bool)
    (o : List V) (F : Finset V) (u : V) : Finset V :=
  o.foldl (fun S v =>
    if E u v = true ∧ u ∈ S ∧ v ∈ S then (S.erase u).erase v else S) F

def ranking {n : ℕ} (E : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n)) : ℕ :=
  let o := List.ofFn π
  (n - (o.foldl (rankStep E o) Finset.univ).card) / 2

theorem main :
    (∀ (n m : ℕ) (E : Fin n → Fin n → Bool), Graph E → HasMatching E m →
      64 * m * n.factorial ≤ 100 * ∑ π : Equiv.Perm (Fin n), ranking E π) ∨
    (∃ (n m : ℕ) (E : Fin n → Fin n → Bool), Graph E ∧ HasMatching E m ∧
      10000 * (∑ π : Equiv.Perm (Fin n), ranking E π) < 7235 * m * n.factorial) := by
  sorry

end OMA.S_ranking_general_graphs
