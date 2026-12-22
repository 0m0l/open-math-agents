import OMAStatements.S_mo_383304
open Filter
open scoped Topology
open OMA.S_mo_383304
namespace OMAAux_S_mo_383304

theorem main_aux : ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G],
    Nonempty (nullSequences G ≃+ (ℕ → ℕ →₀ G))  := by
  intro G _ _ _
  have ev : ∀ a : ℕ → ℕ → G, a ∈ nullSequences G ↔ ∀ k, ∀ᶠ n in Filter.atTop, a n k = 0 := by
    intro a
    show Filter.Tendsto a Filter.atTop (nhds 0) ↔ _
    rw [tendsto_pi_nhds]
    refine forall_congr' fun k => ?_
    rw [nhds_discrete, Filter.tendsto_pure]
    rfl
  have fin : ∀ a : nullSequences G, ∀ k, (Function.support fun n => a.1 n k).Finite := by
    intro a k
    have := (ev a.1).mp a.2 k
    rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite] at this
    exact this
  have back : ∀ f : ℕ → ℕ →₀ G, (fun n k => f k n) ∈ nullSequences G := by
    intro f
    rw [ev]
    intro k
    rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
    exact (f k).finite_support
  exact ⟨{ toFun := fun a k => Finsupp.ofSupportFinite (fun n => a.1 n k) (fin a k)
           invFun := fun f => ⟨fun n k => f k n, back f⟩
           left_inv := fun a => rfl
           right_inv := fun f => by
             funext k
             exact Finsupp.ext fun n => rfl
           map_add' := fun a b => by
             funext k
             exact Finsupp.ext fun n => rfl }⟩
end OMAAux_S_mo_383304

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by exact @OMAAux_S_mo_383304.main_aux
