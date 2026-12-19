import OMAStatements.S_mo_326936
import Mathlib

namespace OMA.X326936
open Finset

theorem step {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (M : ℕ) (hM : ∀ x, w x + ∑ u ∈ G.neighborFinset x, w u ≤ M) :
    ∀ S : Finset V, ∃ c : V → Finset ℕ,
      (∀ v ∈ S, (c v).card = w v) ∧
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → Disjoint (c u) (c v)) ∧
      (∀ v, c v ⊆ range M) := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨c, h1, h2, h3⟩ := ih
    set U := (S.filter (G.Adj a)).biUnion c with hU
    have hUcard : U.card ≤ ∑ u ∈ G.neighborFinset a, w u := by
      calc U.card ≤ ∑ u ∈ S.filter (G.Adj a), (c u).card := card_biUnion_le
        _ = ∑ u ∈ S.filter (G.Adj a), w u := by
            apply sum_congr rfl; intro u hu; exact h1 u (mem_filter.mp hu).1
        _ ≤ ∑ u ∈ G.neighborFinset a, w u := by
            apply sum_le_sum_of_subset
            intro u hu
            simp only [mem_filter] at hu
            simpa using hu.2
    have hav : w a ≤ (range M \ U).card := by
      have h4 := le_card_sdiff U (range M)
      have h5 := hM a
      rw [card_range] at h4
      omega
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hav
    have key : ∀ x ∈ S, G.Adj a x → Disjoint T (c x) := by
      intro x hx hax
      have hsub : c x ⊆ U := by
        intro y hy
        rw [hU, mem_biUnion]
        exact ⟨x, mem_filter.mpr ⟨hx, hax⟩, hy⟩
      exact disjoint_sdiff_self_left.mono hT hsub
    refine ⟨Function.update c a T, ?_, ?_, ?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · simp [hTc]
      · have hne : v ≠ a := fun h => ha (h ▸ hv)
        simp [Function.update_apply, hne, h1 v hv]
    · intro u hu v hv huv
      rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
      · exact absurd huv (G.irrefl)
      · have hne : v ≠ u := fun h => ha (h ▸ hv')
        simp only [Function.update_self, Function.update_apply, hne, if_false]
        exact key v hv' huv
      · have hne : u ≠ v := fun h => ha (h ▸ hu')
        simp only [Function.update_self, Function.update_apply, hne, if_false]
        exact (key u hu' huv.symm).symm
      · have hne1 : u ≠ a := fun h => ha (h ▸ hu')
        have hne2 : v ≠ a := fun h => ha (h ▸ hv')
        simp only [Function.update_apply, hne1, hne2, if_false]
        exact h2 u hu' v hv' huv
    · intro v
      by_cases hva : v = a
      · subst hva
        simp only [Function.update_self]
        exact hT.trans sdiff_subset
      · simp only [Function.update_apply, hva, if_false]
        exact h3 v

end OMA.X326936

theorem OMA.solution : type_of% @OMA.S_mo_326936.main := by
  intro V _ _ G _ w
  obtain ⟨c, h1, h2, h3⟩ := OMA.X326936.step G w
    (Finset.univ.sup fun x => w x + ∑ u ∈ G.neighborFinset x, w u)
    (fun x => Finset.le_sup (f := fun x => w x + ∑ u ∈ G.neighborFinset x, w u)
      (Finset.mem_univ x)) Finset.univ
  exact ⟨c, fun v => h1 v (Finset.mem_univ v),
    fun u v huv => h2 u (Finset.mem_univ u) v (Finset.mem_univ v) huv, h3⟩
