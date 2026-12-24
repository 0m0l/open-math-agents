import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1_H1_R2
import Mathlib

-- Step Erdos1191.erdos_1191.parts.ii.R1.H1.R1.H1.R2.H2: hypothesis H2 of reduction Erdos1191.erdos_1191.parts.ii.R1.H1.R1.H1.R2
-- Credit: @survexman
-- H2 := ∀ (V : ℕ → Finset ℕ) (W : ℕ → ℕ → Finset ℕ), (∀ n i, i ≤ n → W n i ⊆ V i) →     ∃ B : ℕ → Finset ℕ, ∀ i j n : ℕ, ∃ N ≥ n, W N i = B i ∧ W N j = B j

/-! Compactness via an ultrafilter. Take a free ultrafilter `U` on `ℕ` (it refines `atTop`).
For each `i`, eventually `W N i` lies in the finite set of subsets of `V i`, so the image
ultrafilter is principal at some `B i`. Then `W N i = B i ∧ W N j = B j` holds `U`-eventually,
hence for some `N ≥ n`. -/

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1_H1_R2.H2 := by
  intro V W hW
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ Filter.atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact Filter.hyperfilter_le_cofinite
  have key : ∀ i, ∃ b, ∀ᶠ N in (U : Filter ℕ), W N i = b := by
    intro i
    have hmem : ((V i).powerset : Set (Finset ℕ)) ∈ U.map (fun N => W N i) := by
      show {N | W N i ∈ ((V i).powerset : Set (Finset ℕ))} ∈ (U : Filter ℕ)
      have : ∀ᶠ N in (U : Filter ℕ), i ≤ N := hU (Filter.eventually_ge_atTop i)
      filter_upwards [this] with N hN
      simp [hW N i hN]
    obtain ⟨b, -, hb⟩ := Ultrafilter.eq_pure_of_finite_mem (Finset.finite_toSet _) hmem
    refine ⟨b, ?_⟩
    have : ({b} : Set (Finset ℕ)) ∈ U.map (fun N => W N i) := by
      rw [hb]; exact Ultrafilter.mem_pure.2 rfl
    exact this
  choose B hB using key
  refine ⟨B, fun i j n => ?_⟩
  have hn : ∀ᶠ N in (U : Filter ℕ), n ≤ N := hU (Filter.eventually_ge_atTop n)
  have h : ∀ᶠ N in (U : Filter ℕ), n ≤ N ∧ W N i = B i ∧ W N j = B j :=
    hn.and ((hB i).and (hB j))
  obtain ⟨N, hN⟩ := h.exists
  exact ⟨N, hN.1, hN.2⟩
