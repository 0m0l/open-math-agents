import FormalConjectures.ErdosProblems.«602»
import Mathlib.Order.Disjointed

/-! Remove the finitely many earlier overlaps from each set. Mathlib's disjointification
makes the resulting infinite sets pairwise disjoint, so the disjoint case applies. -/

open Set Finset Erdos602

theorem OMA.solution : type_of% @Erdos602.erdos_602.variants.countable_index := by
  intro α A hA hfin _
  have hD (i : ℕ) : (disjointed A i).Infinite := by
    rw [disjointed_apply, sup_set_eq_biUnion, ← sdiff_self_inter]
    simp only [inter_iUnion]
    exact (hA i).2.sdiff (Finite.biUnion (finite_toSet _) fun j hj =>
      hfin i j (mem_Iio.mp hj).ne')
  obtain ⟨f, hf⟩ := erdos_602.variants.disjoint (disjointed A) hD (disjoint_disjointed A)
  exact ⟨f, fun i h => hf i fun x hx y hy => h x (disjointed_le A i hx) y (disjointed_le A i hy)⟩
