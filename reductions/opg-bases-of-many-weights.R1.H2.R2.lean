import OMAReductions.R_opg_bases_of_many_weights_R1

/-!
With independent weight fibers, the Schrijver–Seymour inequality holds in
rank at most one or corank at most one. In rank one the singleton bases have
distinct weights. For positive corank, the fundamental circuit of an element
outside a basis cannot have constant weight. Exchanging a differently weighted
element of that circuit gives a second basis weight.

For the conjecture and its connection with uniform matroids with parallel
elements, see DeVos, Goddyn and Mohar, *A generalization of Kneser's addition
theorem*, https://www.sfu.ca/~mdevos/papers/capital.pdf.
-/

namespace OMA.R_opg_bases_of_many_weights_R1_H2_R2

open Set Matroid Pointwise
open OMA.S_opg_bases_of_many_weights (baseWeights)

private theorem base_weights_of_small_corank {α G : Type} [Finite α] [AddCommGroup G] [Finite G]
    (M : Matroid α) (w : α → G) (hfib : ∀ g : G, M.Indep (M.E ∩ {a | w a = g}))
    (hcorank : M.E.ncard ≤ M.eRank.toNat + 1) :
    ((baseWeights M w).ncard : ℤ) ≥ 1 - (M.eRank.toNat : ℤ) + M.E.ncard := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  let weight (S : Set α) := ∑ᶠ a ∈ S, w a
  have hmem : weight B ∈ baseWeights M w := ⟨B, hB, rfl⟩
  have hnonempty : 0 < (baseWeights M w).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨weight B, hmem⟩
  by_cases hfull : M.E.ncard ≤ M.eRank.toNat
  · omega
  have hBcard : B.ncard = M.eRank.toNat := by
    rw [Set.ncard_def, hB.encard_eq_eRank]
  have hBne : B ≠ M.E := by
    intro heq
    rw [heq] at hBcard
    omega
  obtain ⟨e, heE, heB⟩ := Set.exists_of_ssubset (hB.subset_ground.ssubset_of_ne hBne)
  let C := M.fundCircuit e B
  have hC : M.IsCircuit C := hB.fundCircuit_isCircuit heE heB
  obtain ⟨f, hfC, hwt⟩ : ∃ f ∈ C, w f ≠ w e := by
    by_contra! h
    apply hC.not_indep
    exact (hfib (w e)).subset fun f hf => ⟨hC.subset_ground hf, h f hf⟩
  have hfe : f ≠ e := fun h => hwt (congrArg w h)
  have hfB : f ∈ B :=
    (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert e B hfC)).resolve_left hfe
  have hecl : e ∈ M.closure B := by
    rwa [hB.closure_eq]
  have hi : M.Indep (insert e B \ {f}) :=
    (hB.indep.mem_fundCircuit_iff hecl heB).mp hfC
  let B' := insert e (B \ {f})
  have hB' : M.IsBase B' := by
    simpa only [B', ← Set.insert_sdiff_singleton_comm hfe.symm] using
      hB.exchange_isBase_of_indep' hfB heB hi
  have hmem' : weight B' ∈ baseWeights M w := ⟨B', hB', rfl⟩
  have hsum : weight B = w f + ∑ᶠ a ∈ B \ {f}, w a := by
    change (∑ᶠ a ∈ B, w a) = _
    have hfout : f ∉ B \ {f} := by simp
    rw [← finsum_mem_insert _ hfout (Set.toFinite _),
      Set.insert_sdiff_singleton, Set.insert_eq_of_mem hfB]
  have hsum' : weight B' = w e + ∑ᶠ a ∈ B \ {f}, w a := by
    change (∑ᶠ a ∈ insert e (B \ {f}), w a) = _
    have heout : e ∉ B \ {f} := fun h => heB h.1
    rw [finsum_mem_insert _ heout (Set.toFinite _)]
  have hne : weight B' ≠ weight B := by
    intro heq
    rw [hsum', hsum] at heq
    exact hwt (add_right_cancel heq).symm
  have hsub : ({weight B', weight B} : Set G) ⊆ baseWeights M w :=
    Set.insert_subset_iff.mpr ⟨hmem', Set.singleton_subset_iff.mpr hmem⟩
  have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hne] at hcard
  omega

private theorem base_weights_of_small_rank {α G : Type} [Finite α] [AddCommGroup G] [Finite G]
    (M : Matroid α) (w : α → G) (hfib : ∀ g : G, M.Indep (M.E ∩ {a | w a = g}))
    (hE : M.E.Nonempty) (hrank : M.eRank ≤ 1) :
    ((baseWeights M w).ncard : ℤ) ≥ 1 - (M.eRank.toNat : ℤ) + M.E.ncard := by
  classical
  have hbase (a : α) (ha : a ∈ M.E) : M.IsBase {a} := by
    have hi : M.Indep {a} := (hfib (w a)).subset fun b hb => by
      have heq : b = a := Set.mem_singleton_iff.mp hb
      subst b
      exact ⟨ha, rfl⟩
    apply hi.isBase_of_eRk_ge (Set.toFinite _)
    rw [hi.eRk_eq_encard, Set.encard_singleton]
    exact hrank
  have hinj : Set.InjOn w M.E := by
    intro a ha b hb hab
    by_contra hne
    have hi : M.Indep ({a, b} : Set α) := by
      apply (hfib (w a)).subset
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨ha, rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp hx
        exact ⟨hb, hab.symm⟩
    have h := hi.encard_le_eRank.trans hrank
    rw [Set.encard_pair hne] at h
    exact (by decide : ¬ (2 : ENat) ≤ 1) h
  have hcard : M.E.ncard ≤ (baseWeights M w).ncard := by
    refine Set.ncard_le_ncard_of_injOn w ?_ hinj (Set.toFinite _)
    intro a ha
    exact ⟨{a}, hbase a ha, by simp⟩
  obtain ⟨a, ha⟩ := hE
  have hRankNat : M.eRank.toNat = 1 := by
    rw [← (hbase a ha).encard_eq_eRank, Set.encard_singleton] <;> rfl
  omega

-- The larger-rank and larger-corank uniform case.
def H1 : Prop :=
  ∀ (α G : Type) [Finite α] [AddCommGroup G] [Finite G] (M : Matroid α) (w : α → G),
    ¬ IsAddCyclic G → (∀ g : G, M.Indep (M.E ∩ {a | w a = g})) →
    AddAction.stabilizer G (baseWeights M w) = ⊥ →
    1 < M.eRank → M.eRank.toNat + 2 ≤ M.E.ncard →
    (∀ I : Set α, I ⊆ M.E → I.ncard ≤ M.eRank.toNat → M.Indep I) →
    ((baseWeights M w).ncard : ℤ) ≥ 1 - (M.eRank.toNat : ℤ) + M.E.ncard

-- The larger-rank and larger-corank nonuniform case.
def H2 : Prop :=
  ∀ (α G : Type) [Finite α] [AddCommGroup G] [Finite G] (M : Matroid α) (w : α → G),
    ¬ IsAddCyclic G → (∀ g : G, M.Indep (M.E ∩ {a | w a = g})) →
    AddAction.stabilizer G (baseWeights M w) = ⊥ →
    1 < M.eRank → M.eRank.toNat + 2 ≤ M.E.ncard →
    ¬ (∀ I : Set α, I ⊆ M.E → I.ncard ≤ M.eRank.toNat → M.Indep I) →
    ((baseWeights M w).ncard : ℤ) ≥ 1 - (M.eRank.toNat : ℤ) + M.E.ncard

theorem main : H1 → H2 → OMA.R_opg_bases_of_many_weights_R1.H2 := by
  classical
  intro h₁ h₂ α G _ _ _ M w hc hfi hs
  by_cases hlow : M.E.ncard ≤ M.eRank.toNat + 1
  · exact base_weights_of_small_corank M w hfi hlow
  have hcorank : M.eRank.toNat + 2 ≤ M.E.ncard := by omega
  by_cases hr : M.eRank ≤ 1
  · exact base_weights_of_small_rank M w hfi
      ((Set.ncard_pos (Set.toFinite _)).mp (by omega)) hr
  have hrank : 1 < M.eRank := lt_of_not_ge hr
  by_cases hu : ∀ I : Set α, I ⊆ M.E → I.ncard ≤ M.eRank.toNat → M.Indep I
  · exact h₁ α G M w hc hfi hs hrank hcorank hu
  · exact h₂ α G M w hc hfi hs hrank hcorank hu

end OMA.R_opg_bases_of_many_weights_R1_H2_R2
