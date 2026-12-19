import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos695_erdos_695_variants_upperBound_R1.H1 := by
  intro cap h
  let t N : Set (ℕ → ℕ) := ⋂ k, (fun q : ℕ → ℕ => (q k, q (k+1))) ⁻¹' {x | x.1 ≤ cap k ∧ (k ≤ N → x.1.Prime) ∧ (k < N → x.1 < x.2 ∧ x.2 % x.1 = 1)}
  have hc N : IsClosed (t N) := isClosed_iInter fun k => (isClosed_discrete _).preimage ((continuous_apply k).prodMk (continuous_apply _))
  have hn N : (t N).Nonempty := by
    obtain ⟨q, h1, h2⟩ := h N
    refine ⟨fun k => if k ≤ N then q k else 0, Set.mem_iInter.2 fun k => ?_⟩
    by_cases hk : k ≤ N
    · simp [hk, (h1 k hk).2, (h1 k hk).1]
      intro hk'
      simp [hk', h2 k hk']
    · simp [hk]; omega
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun N => Set.iInter_mono fun k q h => ⟨h.1, fun _ => h.2.1 (by omega), fun _ => h.2.2 (by omega)⟩)
    hn ((isCompact_univ_pi fun k => (Set.finite_Iic (cap k)).isCompact).of_isClosed_subset (hc 0) fun q hq k _ => (Set.mem_iInter.1 hq k).1) hc
  simp only [t, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq] at hq
  exact ⟨q, strictMono_nat_of_lt_succ fun k => ((hq (k+1) k).2.2 (by omega)).1, fun k => (hq k k).2.1 le_rfl, fun k => ((hq (k+1) k).2.2 (by omega)).2, fun k => (hq 0 k).1⟩
