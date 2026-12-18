import OMAStatements.S_arxiv_2208_14597

open Dynamics ExpGrowth Set
open scoped ENNReal

private lemma coverEntropy_le_zero_of_fixed {X : Type*} [UniformSpace X]
    {T : X → X} {F : Set X} (hF : TotallyBounded F) (hfix : ∀ x ∈ F, T x = x) :
    coverEntropy T F ≤ 0 := by
  classical
  unfold coverEntropy
  refine iSup₂_le fun U hU => ?_
  obtain ⟨s, hsF, hs, hcover⟩ := hF.exists_subset hU
  have hdyn (n : ℕ) : IsDynCoverOf T F U n hs.toFinset := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
    refine ⟨y, by simpa using hy, mem_dynEntourage.mpr fun k _ => ?_⟩
    rwa [Function.iterate_fixed (hfix x hx), Function.iterate_fixed (hfix y (hsF hy))]
  unfold coverEntropyEntourage
  calc
    _ ≤ expGrowthSup (fun _ => 1) := by
      apply expGrowthSup_le_of_eventually_le (b := (hs.toFinset.card : ℝ≥0∞)) (by simp)
      exact Filter.Eventually.of_forall fun n => by
        simpa using ENat.toENNReal_mono (hdyn n).coverMincard_le_card
    _ = 0 := expGrowthSup_const one_ne_zero (by simp)

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_14597.main := by
  intro X _ T K hcompact hnonempty houtside hinvariant
  rw [coverEntropy_restrict hinvariant]
  unfold OMA.S_arxiv_2208_14597.compactSubsetEntropy
  refine le_antisymm (le_iSup (fun L : {L : Set X // IsCompact L} => coverEntropy T L.1)
    ⟨K, hcompact⟩) (iSup_le fun L => ?_)
  have hfixed : coverEntropy T (L.1 \ K) ≤ 0 :=
    coverEntropy_le_zero_of_fixed (L.2.totallyBounded.subset sdiff_subset)
      (fun x hx => houtside x hx.2)
  rw [← inter_union_sdiff L.1 K, coverEntropy_union]
  exact max_le (coverEntropy_monotone T inter_subset_right)
    (hfixed.trans (coverEntropy_nonneg T hnonempty))
