import OMAStatements.S_mo_444125
import Mathlib

/-- (1) a supremum over a compact family of `1`-Lipschitz functions of `r` is `1`-Lipschitz
(`LipschitzWith.of_le_add` with `le_csSup`); (2) continuous induction: the supremum `m` of good
prefixes in `[0, t]` is good by closedness, and the extension hypothesis contradicts maximality. -/
theorem OMA.solution : type_of% @OMA.S_mo_444125.main := by
  refine ⟨?_, ?_⟩
  · intro M K _ _ _ _ P π γ ℓ hP hπ hγc hγL
    have cont : ∀ r : ℝ, Continuous (fun k : K => dist (π k) (P (γ k (ℓ + r)))) := fun r =>
      hπ.dist (hP.continuous.comp (hγc _))
    have bdd : ∀ r : ℝ, BddAbove (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + r))))) :=
      fun r => (isCompact_range (cont r)).bddAbove
    apply LipschitzWith.of_le_add
    intro r s
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    have h2 : dist (P (γ k (ℓ + s))) (P (γ k (ℓ + r))) ≤ dist r s := by
      calc dist (P (γ k (ℓ + s))) (P (γ k (ℓ + r)))
          ≤ dist (γ k (ℓ + s)) (γ k (ℓ + r)) := by simpa using hP.dist_le_mul _ _
        _ ≤ dist (ℓ + s) (ℓ + r) := by simpa using (hγL k).dist_le_mul (ℓ + s) (ℓ + r)
        _ = dist r s := by rw [dist_add_left, dist_comm]
    have h1 := dist_triangle (π k) (P (γ k (ℓ + s))) (P (γ k (ℓ + r)))
    have h3 := le_csSup (bdd s) ⟨k, rfl⟩
    dsimp only at h3
    linarith
  · intro Q hQ0 hcl hext t ht
    by_contra hQt
    let A : Set ℝ := {l : ℝ | 0 ≤ l ∧ l ≤ t ∧ ∀ s, 0 ≤ s → s ≤ l → Q s}
    have hA0 : (0 : ℝ) ∈ A := ⟨le_rfl, ht, fun s h1 h2 => by rwa [le_antisymm h2 h1]⟩
    have hAb : BddAbove A := ⟨t, fun l hl => hl.2.1⟩
    have hm0 : 0 ≤ sSup A := le_csSup hAb hA0
    have below : ∀ s, 0 ≤ s → s < sSup A → Q s := fun s h1 h2 => by
      obtain ⟨l, hl, hsl⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ h2
      exact hl.2.2 s h1 hsl.le
    have Qm : Q (sSup A) := by
      rcases eq_or_lt_of_le hm0 with h | h
      · rw [← h]; exact hQ0
      · have hsub : Set.Ico 0 (sSup A) ⊆ {s : ℝ | 0 ≤ s ∧ Q s} := fun s hs =>
          ⟨hs.1, below s hs.1 hs.2⟩
        have := hcl.closure_subset_iff.mpr hsub
        rw [closure_Ico h.ne] at this
        exact (this ⟨hm0, le_rfl⟩).2
    have allm : ∀ s, 0 ≤ s → s ≤ sSup A → Q s := fun s h1 h2 =>
      h2.lt_or_eq.elim (below s h1) (fun h => h ▸ Qm)
    obtain ⟨ε, hε, hQ⟩ := hext (sSup A) hm0 allm
    by_cases h : t ≤ sSup A + ε
    · exact hQt (hQ t ht h)
    · have hmem : sSup A + ε ∈ A := ⟨by linarith, by linarith, hQ⟩
      have := le_csSup hAb hmem
      linarith
