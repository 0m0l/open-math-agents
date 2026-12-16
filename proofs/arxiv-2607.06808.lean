import OMAStatements.S_arxiv_2607_06808

open OMA.S_arxiv_2607_06808 in
open Filter Topology TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06808.main := by
  intro X _ _ _ hseq hhom ⟨K, hK, hAB⟩
  have hcomp : ∀ (n : ℕ) (A : Set X), Nonempty (K (n + 1) ≃ₜ A) → IsCompact A := by
    rintro n A ⟨e⟩
    have hr : Set.range ((Subtype.val : A → X) ∘ e) = A := by
      rw [e.surjective.range_comp, Subtype.range_coe]
    rw [← hr]
    haveI : CompactSpace (K (n + 1)) := isCompact_iff_compactSpace.1 (hK (n + 1)).2
    exact isCompact_range (continuous_subtype_val.comp e.continuous)
  have hmet : ∀ n, MetrizableSpace (K (n + 1)) := by
    intro n
    obtain ⟨A, B, _, _, hdisj, ⟨eA⟩, ⟨eB⟩⟩ := hAB n
    have hAc := hcomp n A ⟨eA⟩
    have hBc := hcomp n B ⟨eB⟩
    by_contra hnm
    have hnA : ¬ MetrizableSpace A := fun h => hnm eA.isEmbedding.metrizableSpace
    have hnB : ¬ MetrizableSpace B := fun h => hnm eB.isEmbedding.metrizableSpace
    exact (hhom A B hAc.isClosed hBc.isClosed hdisj hnA hnB).false (eA.symm.trans eB)
  have hfin : ∀ n, (K (n + 1)).Finite := by
    intro n
    by_contra hinf
    letI := hmet n
    haveI : CompactSpace (K (n + 1)) := isCompact_iff_compactSpace.1 (hK (n + 1)).2
    haveI : Infinite (K (n + 1)) := Set.Infinite.to_subtype hinf
    let u := Infinite.natEmbedding (K (n + 1))
    obtain ⟨y, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq (fun k => u k)
    exact hseq (fun k => ((u (φ k) : K (n + 1)) : X)) y
      (Subtype.val_injective.comp (u.injective.comp hφ.injective))
      ((continuous_subtype_val.tendsto y).comp hlim)
  have hcard : ∀ n, 2 * (K (n + 2)).ncard ≤ (K (n + 1)).ncard := by
    intro n
    obtain ⟨A, B, hA, hB, hdisj, ⟨eA⟩, ⟨eB⟩⟩ := hAB (n + 1)
    have cA : A.ncard = (K (n + 2)).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr eA.toEquiv).symm
    have cB : B.ncard = (K (n + 2)).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr eB.toEquiv).symm
    have hAf := (hfin n).subset hA
    have hBf := (hfin n).subset hB
    have h1 := Set.ncard_union_eq hdisj hAf hBf
    have h2 := Set.ncard_le_ncard (Set.union_subset hA hB) (hfin n)
    omega
  have hpos : ∀ n, 0 < (K (n + 1)).ncard := fun n => (Set.ncard_pos (hfin n)).2 (hK _).1
  have hiter : ∀ m, 2 ^ m * (K (m + 1)).ncard ≤ (K 1).ncard := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := hcard m
      have e : 2 ^ (m + 1) * (K (m + 2)).ncard = 2 ^ m * (2 * (K (m + 2)).ncard) := by
        rw [pow_succ, mul_assoc]
      have h' := Nat.mul_le_mul_left (2 ^ m) this
      show 2 ^ (m + 1) * (K (m + 2)).ncard ≤ _
      rw [e]
      exact le_trans h' ih
  have h1 := hiter (K 1).ncard
  have h2 := hpos (K 1).ncard
  have h3 : (K 1).ncard < 2 ^ (K 1).ncard := Nat.lt_two_pow_self
  have h4 : 2 ^ (K 1).ncard ≤ 2 ^ (K 1).ncard * (K ((K 1).ncard + 1)).ncard :=
    Nat.le_mul_of_pos_right _ h2
  omega
