import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H2_R1
import Mathlib

/-!
Sidorenko's 8-vertex bound `ex(8, K_5^(3)) ≤ 48` (step `opg-turans-problem-for-hypergraphs.R1.H2.R1.H1`).

Let `M` be the triples of `Fin 8` missing from `F`; `K_5^(3)`-freeness says every 5-set contains a
triple of `M`, and `F.card ≤ 48 ↔ 8 ≤ M.card`. For each vertex `v`, the triples of `M` avoiding `v`
cover every 5-subset of the remaining 7 vertices; taking complements inside those 7 vertices gives
4-sets covering every pair, and a short structural argument (`pair_cover`) shows at least 5 are
needed. Double counting `(v, e)` with `v ∉ e` then gives `8 * 5 ≤ 5 * M.card`.
-/

namespace OMAProof.TuranEight

/-- Pair-covering by 4-subsets of a 7-set needs at least 5 sets. -/
lemma pair_cover {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.card = 7)
    (𝒜 : Finset (Finset α)) (hA : ∀ A ∈ 𝒜, A ⊆ S ∧ A.card = 4)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ A ∈ 𝒜, x ∈ A ∧ y ∈ A) : 5 ≤ 𝒜.card := by
  by_contra hlt
  push Not at hlt
  -- double count incidences
  have hsum : ∑ x ∈ S, (𝒜.filter (fun A => x ∈ A)).card = 4 * 𝒜.card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := 𝒜) (r := fun x A => x ∈ A)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [h]
    have : ∀ A ∈ 𝒜, (S.filter (fun x => x ∈ A)).card = 4 := by
      intro A hA'
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hA A hA').1, (hA A hA').2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨v, hvS, hv⟩ : ∃ v ∈ S, (𝒜.filter (fun A => v ∈ A)).card ≤ 2 := by
    by_contra hne
    push Not at hne
    have := Finset.card_nsmul_le_sum S (fun x => (𝒜.filter (fun A => x ∈ A)).card) 3
      (fun x hx => hne x hx)
    rw [hS, smul_eq_mul] at this
    omega
  set 𝒜v := 𝒜.filter (fun A => v ∈ A) with h𝒜v
  -- every u ≠ v in S is covered by some A ∈ 𝒜v
  have hcovv : ∀ u ∈ S, u ≠ v → ∃ A ∈ 𝒜v, u ∈ A := by
    intro u hu huv
    obtain ⟨A, hA𝒜, huA, hvA⟩ := hcov u hu v hvS huv
    exact ⟨A, Finset.mem_filter.mpr ⟨hA𝒜, hvA⟩, huA⟩
  have hge : 2 ≤ 𝒜v.card := by
    have hsub : S.erase v ⊆ 𝒜v.biUnion (fun A => A.erase v) := by
      intro u hu
      obtain ⟨huv, huS⟩ := Finset.mem_erase.mp hu
      obtain ⟨A, hA', huA⟩ := hcovv u huS huv
      exact Finset.mem_biUnion.mpr ⟨A, hA', Finset.mem_erase.mpr ⟨huv, huA⟩⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := 𝒜v) (t := fun A => A.erase v)
    have h3 : ∑ A ∈ 𝒜v, (A.erase v).card = ∑ A ∈ 𝒜v, 3 := by
      apply Finset.sum_congr rfl
      intro A hA'
      obtain ⟨hA𝒜, hvA⟩ := Finset.mem_filter.mp hA'
      rw [Finset.card_erase_of_mem hvA, (hA A hA𝒜).2]
    rw [h3, Finset.sum_const, smul_eq_mul] at h2
    rw [Finset.card_erase_of_mem hvS, hS] at h1
    omega
  obtain ⟨A₁, A₂, hne12, hpair⟩ := Finset.card_eq_two.mp (show 𝒜v.card = 2 by omega)
  have hA₁ : A₁ ∈ 𝒜v := by rw [hpair]; simp
  have hA₂ : A₂ ∈ 𝒜v := by rw [hpair]; simp
  obtain ⟨hA₁𝒜, hvA₁⟩ := Finset.mem_filter.mp hA₁
  obtain ⟨hA₂𝒜, hvA₂⟩ := Finset.mem_filter.mp hA₂
  set X := A₁.erase v with hX
  set Y := A₂.erase v with hY
  have hXc : X.card = 3 := by rw [hX, Finset.card_erase_of_mem hvA₁, (hA A₁ hA₁𝒜).2]
  have hYc : Y.card = 3 := by rw [hY, Finset.card_erase_of_mem hvA₂, (hA A₂ hA₂𝒜).2]
  have hunion : S.erase v ⊆ X ∪ Y := by
    intro u hu
    obtain ⟨huv, huS⟩ := Finset.mem_erase.mp hu
    obtain ⟨A, hA', huA⟩ := hcovv u huS huv
    rw [hpair] at hA'
    rcases Finset.mem_insert.mp hA' with rfl | h
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huv, huA⟩)
    · rw [Finset.mem_singleton.mp h] at huA
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨huv, huA⟩)
  have hdisj : Disjoint X Y := by
    have h1 := Finset.card_le_card hunion
    rw [Finset.card_erase_of_mem hvS, hS] at h1
    have h2 := Finset.card_union_le X Y
    rw [← Finset.card_union_eq_card_add_card]
    omega
  -- the rest of the family
  set ℬ := 𝒜.filter (fun A => v ∉ A) with hℬ
  have hℬc : ℬ.card ≤ 2 := by
    have := Finset.card_filter_add_card_filter_not (s := 𝒜) (p := fun A => v ∈ A)
    rw [← h𝒜v] at this
    have e : ℬ.card = (𝒜.filter fun a => ¬ v ∈ a).card := by rw [hℬ]
    omega
  have hprod : X ×ˢ Y ⊆ ℬ.biUnion (fun A => (A ∩ X) ×ˢ (A ∩ Y)) := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hxX, hyY⟩ := Finset.mem_product.mp hxy
    have hxy' : x ≠ y := by
      rintro rfl
      exact Finset.disjoint_left.mp hdisj hxX hyY
    have hxS : x ∈ S := (hA A₁ hA₁𝒜).1 (Finset.mem_of_mem_erase hxX)
    have hyS : y ∈ S := (hA A₂ hA₂𝒜).1 (Finset.mem_of_mem_erase hyY)
    obtain ⟨A, hA𝒜, hxA, hyA⟩ := hcov x hxS y hyS hxy'
    have hvA : v ∉ A := by
      intro hvA
      have hA' : A ∈ 𝒜v := Finset.mem_filter.mpr ⟨hA𝒜, hvA⟩
      rw [hpair] at hA'
      rcases Finset.mem_insert.mp hA' with rfl | h
      · have : y ∈ X := Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hyY, hyA⟩
        exact Finset.disjoint_left.mp hdisj this hyY
      · rw [Finset.mem_singleton.mp h] at hxA
        have : x ∈ Y := Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hxX, hxA⟩
        exact Finset.disjoint_left.mp hdisj hxX this
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA𝒜, hvA⟩,
      Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hxA, hxX⟩, Finset.mem_inter.mpr ⟨hyA, hyY⟩⟩⟩
  have h1 := Finset.card_le_card hprod
  rw [Finset.card_product, hXc, hYc] at h1
  have h2 := Finset.card_biUnion_le (s := ℬ) (t := fun A => (A ∩ X) ×ˢ (A ∩ Y))
  have h3 : ∀ A ∈ ℬ, ((A ∩ X) ×ˢ (A ∩ Y)).card ≤ 4 := by
    intro A hAℬ
    have hA𝒜 := (Finset.mem_filter.mp hAℬ).1
    rw [Finset.card_product]
    have hd : Disjoint (A ∩ X) (A ∩ Y) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)
    have hu : (A ∩ X) ∪ (A ∩ Y) ⊆ A := Finset.union_subset Finset.inter_subset_left
      Finset.inter_subset_left
    have := Finset.card_le_card hu
    rw [Finset.card_union_of_disjoint hd, (hA A hA𝒜).2] at this
    have ha : (A ∩ X).card ≤ 4 := by omega
    interval_cases hc : (A ∩ X).card <;> omega
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_const, smul_eq_mul] at h4
  omega

theorem sidorenko_eight :
  ∀ F : Finset (Finset (Fin 8)),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin 8), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) →
    F.card ≤ 48 := by
  intro F h3 hfree
  set U := (Finset.univ : Finset (Fin 8)).powersetCard 3 with hU
  have hUc : U.card = 56 := by
    rw [hU, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; rfl
  have hFU : F ⊆ U := fun e he => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h3 e he⟩
  set M := U \ F with hM
  have hMc : F.card + M.card = 56 := by
    rw [← hUc, hM, add_comm]
    exact Finset.card_sdiff_add_card_eq_card hFU
  have hM3 : ∀ e ∈ M, e.card = 3 := fun e he =>
    (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
  have hcovK : ∀ K : Finset (Fin 8), K.card = 5 → ∃ e ∈ M, e ⊆ K := by
    intro K hK
    have := hfree K hK
    rw [Finset.not_subset] at this
    obtain ⟨e, heK, heF⟩ := this
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp heK
    exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hc⟩, heF⟩,
      hsub⟩
  have hloc : ∀ v : Fin 8, 5 ≤ (M.filter (fun e => v ∉ e)).card := by
    intro v
    set S := (Finset.univ : Finset (Fin 8)).erase v with hS
    have hSc : S.card = 7 := by rw [hS, Finset.card_erase_of_mem (Finset.mem_univ v)]; rfl
    set Mv := M.filter (fun e => v ∉ e)
    have himg := Finset.card_image_le (s := Mv) (f := fun e => S \ e)
    refine le_trans ?_ himg
    apply pair_cover S hSc
    · intro A hA
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨heM, hve⟩ := Finset.mem_filter.mp he
      refine ⟨Finset.sdiff_subset, ?_⟩
      have heS : e ⊆ S := fun x hx => Finset.mem_erase.mpr
        ⟨fun h => hve (h ▸ hx), Finset.mem_univ x⟩
      rw [Finset.card_sdiff_of_subset heS, hSc, hM3 e heM]
    · intro x hx y hy hxy
      have hyx : y ∈ S.erase x := Finset.mem_erase.mpr ⟨fun h => hxy h.symm, hy⟩
      have hK : ((S.erase x).erase y).card = 5 := by
        rw [Finset.card_erase_of_mem hyx, Finset.card_erase_of_mem hx, hSc]
      obtain ⟨e, heM, heK⟩ := hcovK _ hK
      have hve : v ∉ e := fun h => by
        have := heK h
        simp [hS] at this
      refine ⟨S \ e, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hve⟩, rfl⟩, ?_, ?_⟩
      · refine Finset.mem_sdiff.mpr ⟨hx, fun h => ?_⟩
        have := heK h
        simp at this
      · refine Finset.mem_sdiff.mpr ⟨hy, fun h => ?_⟩
        have := heK h
        simp at this
  -- double count over v
  have hsum : ∑ v : Fin 8, (M.filter (fun e => v ∉ e)).card = 5 * M.card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (Fin 8))) (t := M) (r := fun v e => v ∉ e)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [h]
    have : ∀ e ∈ M, ((Finset.univ : Finset (Fin 8)).filter (fun v => v ∉ e)).card = 5 := by
      intro e he
      rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, Fintype.card_fin,
        hM3 e he]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin 8))
    (fun v => (M.filter (fun e => v ∉ e)).card) 5 (fun v _ => hloc v)
  rw [hsum, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at this
  omega

end OMAProof.TuranEight

theorem OMA.solution : OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R1.H1 :=
  OMAProof.TuranEight.sidorenko_eight
