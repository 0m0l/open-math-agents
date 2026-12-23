import OMAReductions.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1
import Mathlib

-- Step opg-closing-lemma-for-diffeomorphism-dynamical-systems.R1.H2.R1.H1: For each n up to N, Hausdorff separation of p from its n-th image and continuity give a neighbourhood that misses its own n-th preimage; nonwandering applied to the finite intersection forces a return time above N.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1.H1 := by
  show ∀ (M : Type) [TopologicalSpace M] [T2Space M] (f : M → M) (p : M), Continuous f → OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems.IsNonwandering f p → (∀ n : ℕ, 0 < n → (f^[n]) p ≠ p) → ∀ U : Set M, U ∈ nhds p → ∀ N : ℕ, ∃ n : ℕ, N < n ∧ (U ∩ (f^[n]) ⁻¹' U).Nonempty
  intro M _ _ f p hf hnw hper U hU N
  have hW : ∀ n : ℕ, 0 < n → ∃ W : Set M, W ∈ nhds p ∧ ∀ x ∈ W, (f^[n]) x ∉ W := by
    intro n hn
    obtain ⟨A, B, hA, hB, hpA, hfB, hAB⟩ := t2_separation (hper n hn).symm
    refine ⟨A ∩ (f^[n]) ⁻¹' B, Filter.inter_mem (hA.mem_nhds hpA) ((hf.iterate n).continuousAt.preimage_mem_nhds (hB.mem_nhds hfB)), ?_⟩
    intro x hx hx'
    exact Set.disjoint_left.mp hAB hx'.1 hx.2
  choose! W hWn hWd using hW
  have hV : (U ∩ ⋂ n ∈ Finset.Icc 1 N, W n) ∈ nhds p := by
    refine Filter.inter_mem hU ?_
    exact (Filter.biInter_finset_mem (Finset.Icc 1 N)).mpr (fun n hn => hWn n (Finset.mem_Icc.mp hn).1)
  obtain ⟨n, hn0, x, hx1, hx2⟩ := hnw _ hV
  refine ⟨n, ?_, x, hx1.1, hx2.1⟩
  by_contra hle
  have hnI : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hn0, by omega⟩
  have hxW : x ∈ W n := Set.mem_iInter₂.mp hx1.2 n hnI
  have hfxW : (f^[n]) x ∈ W n := Set.mem_iInter₂.mp hx2.2 n hnI
  exact hWd n hn0 x hxW hfxW
