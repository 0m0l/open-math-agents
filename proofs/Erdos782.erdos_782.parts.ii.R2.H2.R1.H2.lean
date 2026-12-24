import OMAReductions.R_Erdos782_erdos_782_parts_ii_R2_H2_R1
import Mathlib

-- Step Erdos782.erdos_782.parts.ii.R2.H2.R1.H2: every colouring of the subsets of a large finite set has a
-- monochromatic Boolean subspace of dimension d (a base and d disjoint nonempty blocks).

/-!
This is the Hales-Jewett theorem for the two-letter alphabet in dimension `d`. Mathlib's multidimensional
Hales-Jewett theorem (`Combinatorics.Subspace.exists_mono_in_high_dimension_fin`) gives `n` such that every
colouring of `Fin n → Bool` has a monochromatic combinatorial subspace `l` of dimension `Fin d`. A colouring of
`Finset (Fin n)` is read as a colouring of indicator functions. The base is the set of coordinates on which `l`
is constantly `true`, and block `e` is the set of coordinates that follow the `e`-th variable; the blocks are
nonempty because `l` is proper, and all these sets are disjoint because `l.idxFun` is a function. The point of
`l` at the indicator of `s` is the indicator of `base ∪ s.biUnion block` (`key`).
-/

theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_ii_R2_H2_R1.H2 := by
  classical
  intro k d
  obtain ⟨n, hn⟩ := Combinatorics.Subspace.exists_mono_in_high_dimension_fin Bool (Fin k) (Fin d)
  refine ⟨n, fun color => ?_⟩
  obtain ⟨l, j, hj⟩ := hn fun x => color (Finset.univ.filter fun i => x i = true)
  refine ⟨Finset.univ.filter fun i => l.idxFun i = Sum.inl true,
    fun e => Finset.univ.filter fun i => l.idxFun i = Sum.inr e, j, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i, hi⟩ := l.proper e
    exact ⟨i, by simp [hi]⟩
  · intro e
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact absurd h2.2 (by simp)
  · intro e e' hne
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact hne (Sum.inr.inj h2.2)
  · intro s
    have key : (Finset.univ.filter fun i => l (fun e => decide (e ∈ s)) i = true) =
        (Finset.univ.filter fun i => l.idxFun i = Sum.inl true) ∪
          s.biUnion fun e => Finset.univ.filter fun i => l.idxFun i = Sum.inr e := by
      ext i
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
        Combinatorics.Subspace.apply_def]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h : l.idxFun i with a | e
      · cases a <;> simp
      · simp
    rw [← key]
    exact hj fun e => decide (e ∈ s)
