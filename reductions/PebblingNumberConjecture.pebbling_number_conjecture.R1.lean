import FormalConjectures.Wikipedia.PebblingNumberConjecture

/-! # Graham's product conjecture via integer move counts

The classical orderability approach to graph pebbling is due to Milans
and Clark, The Complexity of Graph Pebbling (SIAM J. Discrete Math. 20,
2006). The first step realizes a feasible multiset of directed edges on
a finite graph. The product step asks only for nonnegative integer edge
counts meeting vertex inequalities. It does not require an order on
moves or any intermediate configuration.
-/

namespace OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R1
open PebblingNumberConjecture
open scoped SimpleGraph

/-- An integer certificate on any finite graph suffices for an arbitrary
pointwise pebble demand. Surplus moves need not be executed. -/
def H1 : Prop := ∀ {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U)
    (D T : U→ℕ) (F : Multiset (U×U)),
    (∀ e∈F, G.Adj e.1 e.2) →
    (∀ v, T v + 2*(F.map Prod.fst).count v ≤ D v + (F.map Prod.snd).count v) →
    ∃ B, IsReachable G D B ∧ ∀ v, T v≤B v

/-- At the conjectural product budget, all distributions admit a feasible
multiset of product edges with unit demand at the chosen root. -/
def H2 : Prop := ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
    ∀ D : V×W→ℕ, NumberOfPebbles D=PebblingNumber G*PebblingNumber H →
    ∀ r : V×W, ∃ F : Multiset ((V×W)×(V×W)),
      (∀ e∈F, (G □ H).Adj e.1 e.2) ∧
      ∀ v, (if v=r then 1 else 0) + 2*(F.map Prod.fst).count v ≤ D v+(F.map Prod.snd).count v

theorem main : H1 → H2 → type_of% @PebblingNumberConjecture.pebbling_number_conjecture := by
  intro sched product V _ W _ _ _ G H cg ch
  apply Nat.sInf_le
  intro D size root
  obtain ⟨F,edges,bal⟩ := product G H cg ch D size root
  obtain ⟨B,path,goal⟩ := sched (G □ H) D (fun v => if v=root then 1 else 0) F edges bal
  exact ⟨B,path,by simpa using goal root⟩

end OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R1
