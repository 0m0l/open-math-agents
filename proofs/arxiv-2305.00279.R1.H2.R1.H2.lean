import OMAReductions.R_arxiv_2305_00279_R1_H2_R1
import Mathlib

/-!
# The one-vertex lift from the graph to the transposition Cayley graph

As in @dynamicwebpaige's proof of R1.H1, take the generators to be a set of
permutations, so the two orientations of an edge give just one term.
After subtracting adjacency from the degree, every generator fixing the
observed vertex contributes zero. The remaining generators correspond
bijectively to its neighbors.
-/
-- Credit: @pankajarm

open OMA.S_arxiv_2305_00279
open scoped Matrix Classical

theorem OMA.solution : OMA.R_arxiv_2305_00279_R1_H2_R1.H2 := by
  intro n G
  let S := Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
    ∃ u w, G.Adj u w ∧ s = Equiv.swap u w)
  refine ⟨S.card, ?_⟩
  intro f v p
  let i := p.symm v
  have act : (cayleyMatrix G *ᵥ (fun q => f (q.symm v))) p =
      ∑ s ∈ S, f (s.symm i) := by
    rw [Matrix.mulVec, dotProduct, ← (Equiv.mulLeft p).sum_comp]
    case hs => exact fun _ _ => Finset.mem_univ _
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    change (if ∃ u w, G.Adj u w ∧ p * s = p * Equiv.swap u w then (1:ℂ) else 0)
      * f (s.symm i) = _
    simp only [mul_right_inj, ite_mul, one_mul, zero_mul]
  have moves (s : Equiv.Perm (Fin n)) (hs : s ∈ S) (hne : s.symm i ≠ i) :
      G.Adj i (s.symm i) ∧ Equiv.swap i (s.symm i) = s := by
    obtain ⟨u, w, huv, rfl⟩ := (Finset.mem_filter.mp hs).2
    change Equiv.swap u w i ≠ i at hne
    change G.Adj i (Equiv.swap u w i) ∧ Equiv.swap i (Equiv.swap u w i) = Equiv.swap u w
    by_cases hu : i = u
    · rw [hu, Equiv.swap_apply_left]
      exact ⟨huv, rfl⟩
    by_cases hw : i = w
    · rw [hw, Equiv.swap_apply_right]
      exact ⟨huv.symm, Equiv.swap_comm _ _⟩
    exact (hne (Equiv.swap_apply_of_ne_of_ne hu hw)).elim
  rw [act]
  have hconst : (S.card : ℂ) * f i = ∑ _s ∈ S, f i := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, ← Finset.sum_sub_distrib, ← Finset.sum_filter]
  rw [← Finset.sum_filter_of_ne (p := fun s : Equiv.Perm (Fin n) => s.symm i ≠ i)
    (fun s _ h he => h (by rw [he, sub_self]))]
  refine Finset.sum_bij' (fun s _ => s.symm i) (fun j _ => Equiv.swap i j) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have h := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (moves s h.1 h.2).1⟩
  · intro j hj
    have h : G.Adj i j := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, h, rfl⟩, ?_⟩
    change Equiv.swap i j i ≠ i
    rw [Equiv.swap_apply_left]
    exact h.ne.symm
  · intro s hs
    have h := Finset.mem_filter.mp hs
    exact (moves s h.1 h.2).2
  · intro j _
    exact Equiv.swap_apply_left i j
  · intro _ _
    rfl
