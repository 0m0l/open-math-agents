import OMAReductions.R_mo_413206_R1
import Mathlib

-- Step mo-413206.R1.H1: hypothesis H1 of reduction mo-413206.R1 (graph complete-minor statement, at most two colours)
-- Credit: @longvvy

/-!
A graph that is not `C`-colourable with `|C| ≤ 2` has an edge (otherwise any constant map into the
nonempty `C` is a proper colouring).  Embedding `C` into `Bool` and sending `true`, `false` to the
two ends `a`, `b` of an edge gives the branch sets `{pt (f i)}`: they are nonempty, pairwise
disjoint (the map is injective), connected (singletons), and any two distinct ones are the two
ends of the edge.
-/

namespace OMA.R_mo_413206_R1.Proofs

private lemma h1_aux (V C : Type) [Nonempty V] [Nonempty C] (G : SimpleGraph V)
    (hC : Cardinal.mk C ≤ 2) (hnc : ¬ Nonempty (G.Coloring C)) :
    ∃ S : C → Set V, (∀ i, (S i).Nonempty) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, (G.induce (S i)).Connected) ∧
      ∀ i j, i ≠ j → ∃ x ∈ S i, ∃ y ∈ S j, G.Adj x y := by
  have hedge : ∃ a b : V, G.Adj a b := by
    by_contra hno
    apply hnc
    obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨SimpleGraph.Coloring.mk (fun _ => c) (fun {u v} h => absurd ⟨u, v, h⟩ hno)⟩
  obtain ⟨a, b, hab⟩ := hedge
  obtain ⟨f⟩ : Nonempty (C ↪ Bool) := by
    have h2 : Cardinal.mk C ≤ Cardinal.mk Bool := by simpa using hC
    exact Cardinal.le_def _ _ |>.1 h2
  let pt : Bool → V := fun t => if t then a else b
  have hpt : Function.Injective pt := by
    intro s t hst
    have hne : a ≠ b := hab.ne
    cases s <;> cases t <;> simp_all [pt]
  refine ⟨fun i => {pt (f i)}, fun i => Set.singleton_nonempty _, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_singleton]
    exact fun h => hij (f.injective (hpt h))
  · intro i
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨⟨pt (f i), rfl⟩⟩⟩
    have : u = v := Subsingleton.elim u v
    rw [this]
  · intro i j hij
    have hf : f i ≠ f j := fun h => hij (f.injective h)
    refine ⟨pt (f i), rfl, pt (f j), rfl, ?_⟩
    revert hf
    generalize f i = s
    generalize f j = t
    cases s <;> cases t <;> simp [pt, hab, hab.symm]

end OMA.R_mo_413206_R1.Proofs

theorem OMA.solution : OMA.R_mo_413206_R1.H1 :=
  fun V C _ _ G hC hnc => OMA.R_mo_413206_R1.Proofs.h1_aux V C G hC hnc
