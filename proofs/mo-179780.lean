import OMAStatements.S_mo_179780
import Mathlib

open scoped OnePoint
open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_179780.main := by
  intro slice _ _ f
  constructor
  · rintro ⟨⟨C, hC0, hC⟩, htail⟩
    -- Stone-Cech extension of each slice into a closed ball
    haveI hcomp : CompactSpace (Metric.closedBall (0 : ℂ) C) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 C)
    let g : ∀ n, slice n → Metric.closedBall (0 : ℂ) C := fun n x =>
      ⟨f ⟨n, x⟩, by simpa using hC ⟨n, x⟩⟩
    have hg : ∀ n, Continuous (g n) := fun n => continuous_of_discreteTopology
    let Gn : ∀ n, StoneCech (slice n) → ℂ := fun n z => (stoneCechExtend (hg n) z).val
    have hGn : ∀ n, Continuous (Gn n) := fun n =>
      continuous_subtype_val.comp (continuous_stoneCechExtend (hg n))
    have hGunit : ∀ n (x : slice n), Gn n (stoneCechUnit x) = f ⟨n, x⟩ := by
      intro n x
      simp only [Gn, stoneCechExtend_stoneCechUnit, g]
    let G : (Σ n, StoneCech (slice n)) → ℂ := fun y => Gn y.1 y.2
    have hG : Continuous G := continuous_sigma fun n => hGn n
    have hbound : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z, ‖Gn n z‖ ≤ ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := htail ε hε
      refine ⟨N, fun n hn => ?_⟩
      have hcl : IsClosed {z : StoneCech (slice n) | ‖Gn n z‖ ≤ ε} :=
        isClosed_le (continuous_norm.comp (hGn n)) continuous_const
      have hsub : range (stoneCechUnit : slice n → StoneCech (slice n)) ⊆
          {z | ‖Gn n z‖ ≤ ε} := by
        rintro _ ⟨x, rfl⟩
        simp only [mem_setOf_eq, hGunit]
        exact (hN n hn x).le
      have := hcl.closure_subset_iff.mpr hsub
      rw [denseRange_stoneCechUnit.closure_range] at this
      intro z
      exact this (mem_univ z)
    let F : OnePoint (Σ n, StoneCech (slice n)) → ℂ := fun p => Option.elim p 0 G
    have hF : Continuous F := by
      rw [continuous_iff_continuousAt]
      intro p
      induction p using OnePoint.rec with
      | infty =>
        rw [OnePoint.continuousAt_infty]
        intro s hs
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
        obtain ⟨N, hN⟩ := hbound (ε / 2) (by positivity)
        refine ⟨⋃ n ∈ Finset.range N, range (@Sigma.mk ℕ (fun n => StoneCech (slice n)) n), ?_, ?_, ?_⟩
        · exact isClosed_biUnion_finset (fun n _ => isClosed_range_sigmaMk)
        · exact (Finset.range N).isCompact_biUnion (fun n _ => isCompact_range continuous_sigmaMk)
        · rintro ⟨n, z⟩ hy
          have hn : N ≤ n := by
            by_contra h
            apply hy
            exact mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨z, rfl⟩
          apply hball
          rw [Metric.mem_ball, dist_eq_norm]
          have h1 := hN n hn z
          show ‖G ⟨n, z⟩ - F ∞‖ < ε
          simp only [F, G]
          change ‖Gn n z - 0‖ < ε
          rw [sub_zero]
          linarith
      | coe y =>
        rw [OnePoint.continuousAt_coe]
        exact hG.continuousAt
    refine ⟨⟨F, hF⟩, ⟨rfl, fun n x => hGunit n x⟩, ?_⟩
    rintro F' ⟨hF'0, hF'⟩
    ext p
    induction p using OnePoint.rec with
    | infty => exact hF'0
    | coe y =>
      obtain ⟨n, z⟩ := y
      have hext := stoneCech_hom_ext
        (g₁ := fun z : StoneCech (slice n) => F' ↑(⟨n, z⟩ : Σ n, StoneCech (slice n)))
        (g₂ := Gn n)
        (F'.continuous.comp (OnePoint.continuous_coe.comp continuous_sigmaMk)) (hGn n)
        (by funext x; simp only [Function.comp, hF', hGunit])
      exact congr_fun hext z
  · rintro ⟨F, ⟨hF0, hF⟩, -⟩
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
    refine ⟨⟨max C 0, le_max_right _ _, fun ⟨n, x⟩ => ?_⟩, ?_⟩
    · rw [← hF n x]
      exact (hC _ (mem_univ _)).trans (le_max_left _ _)
    · intro ε hε
      have hU : IsOpen {p : OnePoint (Σ n, StoneCech (slice n)) | ‖F p‖ < ε} :=
        isOpen_lt (continuous_norm.comp F.continuous) continuous_const
      have hinf : (∞ : OnePoint (Σ n, StoneCech (slice n))) ∈
          {p : OnePoint (Σ n, StoneCech (slice n)) | ‖F p‖ < ε} := by
        simp [hF0, hε]
      obtain ⟨-, hK⟩ := (OnePoint.isOpen_iff_of_mem hinf).mp hU
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun n => range (@Sigma.mk ℕ (fun n => StoneCech (slice n)) n))
        (fun n => isOpen_range_sigmaMk) (fun y _ => by
          obtain ⟨i, z⟩ := y
          exact mem_iUnion.mpr ⟨i, z, rfl⟩)
      refine ⟨t.sup id + 1, fun n hn x => ?_⟩
      have hnot : (⟨n, stoneCechUnit x⟩ : Σ n, StoneCech (slice n)) ∉
          ((↑) ⁻¹' {p : OnePoint (Σ n, StoneCech (slice n)) | ‖F p‖ < ε})ᶜ := by
        intro hmem
        have := ht hmem
        simp only [mem_iUnion, mem_range] at this
        obtain ⟨i, hi, w, hw⟩ := this
        have hin : i = n := congrArg Sigma.fst hw
        subst hin
        have := Finset.le_sup (f := id) hi
        simp at this
        omega
      simp only [mem_compl_iff, mem_preimage, mem_setOf_eq, not_not] at hnot
      rw [← hF n x]
      exact hnot
