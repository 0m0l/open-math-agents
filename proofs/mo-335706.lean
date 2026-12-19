import OMAStatements.S_mo_335706
import Mathlib

/-!
The set of nonzero integer coefficient families bounded by `B` is finite. For each of them the
combination evaluated at the true radicals is nonzero by linear independence over `ℚ`. Pick
`δ` below all these finitely many absolute values; by continuity each combination stays above
`δ` in absolute value near the radicals, and a sup-norm ball gives `ε`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335706.main := by
  intro k p _ _ root hli B
  have hC : Set.Finite {c : Finset (Fin k) → ℤ | c ≠ 0 ∧ ∀ s, |c s| ≤ (B : ℤ)} :=
    (Set.Finite.pi (fun _ => Set.finite_Icc (-(B : ℤ)) B)).subset
      (fun c hc => Set.mem_univ_pi.2 fun s => abs_le.1 (hc.2 s))
  have hv : ∀ c : Finset (Fin k) → ℤ, c ≠ 0 →
      OMA.S_mo_335706.boundedCombination c root ≠ 0 := by
    intro c hc h0
    apply hc
    have hsum : ∑ s, (c s : ℚ) • OMA.S_mo_335706.radicalProduct root s = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Rat.smul_def, Rat.cast_intCast]
    have := Fintype.linearIndependent_iff.1 hli (fun s => (c s : ℚ)) hsum
    funext s
    exact_mod_cast this s
  have hcont : ∀ c : Finset (Fin k) → ℤ,
      Continuous (fun x : Fin k → ℝ => OMA.S_mo_335706.boundedCombination c x) := by
    intro c
    unfold OMA.S_mo_335706.boundedCombination OMA.S_mo_335706.radicalProduct
    exact continuous_finsetSum _ fun s _ =>
      continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_apply i)
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ {c : Finset (Fin k) → ℤ | c ≠ 0 ∧ ∀ s, |c s| ≤ (B : ℤ)},
      δ < |OMA.S_mo_335706.boundedCombination c root| := by
    have h1 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < δ := self_mem_nhdsWithin
    have h2 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ c ∈ {c : Finset (Fin k) → ℤ | c ≠ 0 ∧ ∀ s, |c s| ≤ (B : ℤ)},
          δ < |OMA.S_mo_335706.boundedCombination c root| := by
      refine (Filter.eventually_all_finite hC).2 fun c hc => ?_
      exact nhdsWithin_le_nhds (eventually_lt_nhds (abs_pos.2 (hv c hc.1)))
    exact (h1.and h2).exists
  obtain ⟨δ, hδ0, hδc⟩ := hδ
  have hev : ∀ᶠ x in nhds root, ∀ c ∈ {c : Finset (Fin k) → ℤ | c ≠ 0 ∧ ∀ s, |c s| ≤ (B : ℤ)},
      δ < |OMA.S_mo_335706.boundedCombination c x| := by
    refine (Filter.eventually_all_finite hC).2 fun c hc => ?_
    exact ((hcont c).abs.tendsto root).eventually (lt_mem_nhds (hδc c hc))
  obtain ⟨ε, hε, hεp⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, δ, hε, hδ0, fun a ha c hc hcB => (@hεp (fun i => (a i : ℝ)) ?_ c ⟨hc, hcB⟩).le⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq]
  exact ha i
