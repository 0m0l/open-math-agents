import OMAReductions.R_arxiv_2403_05364_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of `H1` for `arxiv-2403.05364.R1` (Brown–Erdős–Sós `d = 2` theorem)

Proves `OMA.R_arxiv_2403_05364_R1.H1`: every pure 2-dimensional simplicial complex on `n ≥ 1`
vertices containing no triangulated 2-sphere has at most `n^{5/2}` triangles (`C = 1`, `N = 1`).

## Proof outline

1. For each pair of distinct vertices `u ≠ v`, define the common-link graph `G_{u,v}` on `Fin n`
   whose edges are pairs `{a, b}` disjoint from `{u, v}` such that both `{u, a, b}` and
   `{v, a, b}` belong to `X`.
2. By `OMA.R_arxiv_2403_05364_R1.bipyramid_contains_sphere`, `G_{u,v}` contains no cycle
   (it is acyclic / a forest), hence has at most `n - 1` edges.
3. Double-counting ordered pairs of triangles sharing a 2-element face `e` gives
   `∑_e d(e) = 3 * t` and `∑_e d(e) * (d(e) - 1) ≤ n * (n - 1) * (n - 1) ≤ n^3`.
4. Applying Cauchy–Schwarz over the `n.choose 2 ≤ n^2 / 2` pairs `e` yields
   `9 * t^2 ≤ (n^2 / 2) * (n^3 + 3 * t)`, which for `n ≥ 1` implies `t ≤ n^{5/2}`.
-/

open scoped BigOperators

namespace OMA.P_arxiv_2403_05364_R1_H1

private def commonLinkGraph {n : ℕ} (X : Finset (Finset (Fin n))) (u v : Fin n) :
    SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧
    ({u, a, b} : Finset (Fin n)) ∈ X ∧ ({v, a, b} : Finset (Fin n)) ∈ X
  symm := ⟨by
    intro a b ⟨hab, hau, hav, hbu, hbv, hu, hv⟩
    refine ⟨hab.symm, hbu, hbv, hau, hav, ?_, ?_⟩
    · convert hu using 1
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · convert hv using 1
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma commonLinkGraph_isAcyclic {n : ℕ} (X : Finset (Finset (Fin n)))
    (hdc : ∀ A ∈ X, ∀ B ⊆ A, B ∈ X)
    (hns : ¬ ∃ Y : Finset (Finset (Fin n)), Y ⊆ X ∧ (∀ A ∈ Y, ∀ B ⊆ A, B ∈ Y) ∧
      Nonempty (↥{p : Fin n → ℝ | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
        ∃ A ∈ Y, ∀ v ∉ A, p v = 0} ≃ₜ
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    {u v : Fin n} (huv : u ≠ v) :
    (commonLinkGraph X u v).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph]
  intro k hk hcont
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases hcont with ⟨f⟩
  have hadj : ∀ i : Fin (m + 3), (commonLinkGraph X u v).Adj (f i) (f (i + 1)) := by
    intro i
    have hc : (SimpleGraph.cycleGraph (m + 3)).Adj i (i + 1) := by
      rw [SimpleGraph.cycleGraph_adj]
      exact Or.inr (by simp)
    exact f.toHom.map_rel hc
  exact hns (OMA.R_arxiv_2403_05364_R1.bipyramid_contains_sphere X hdc u v huv
    (fun i => f i) f.injective
    (fun i => (hadj i).2.1)
    (fun i => (hadj i).2.2.1)
    (fun i => (hadj i).2.2.2.2.2.1)
    (fun i => (hadj i).2.2.2.2.2.2))

private lemma edgeFinset_card_le_of_isAcyclic {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.edgeFinset.card ≤ n - 1 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨T, hGT, -, hT⟩ :=
    (SimpleGraph.connected_top (V := Fin n)).exists_isTree_le_of_le_of_isAcyclic le_top hG
  have hsub : G.edgeFinset ⊆ T.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hGT he
  have hcard : G.edgeFinset.card ≤ T.edgeFinset.card := Finset.card_le_card hsub
  have htree : T.edgeFinset.card + 1 = Fintype.card (Fin n) := hT.card_edgeFinset
  rw [Fintype.card_fin] at htree
  omega

private def sym2ToPair {n : ℕ} : Sym2 (Fin n) → Finset (Fin n) :=
  Sym2.lift ⟨fun a b => ({a, b} : Finset (Fin n)), fun _ _ => Finset.pair_comm _ _⟩

private lemma sum_codegree_eq {n : ℕ} (T : Finset (Finset (Fin n)))
    (hT : ∀ F ∈ T, F.card = 3) :
    ∑ e ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      (T.filter fun F => e ⊆ F).card = 3 * T.card := by
  classical
  set E : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  calc ∑ e ∈ E, (T.filter fun F => e ⊆ F).card
      = ∑ e ∈ E, ∑ F ∈ T, if e ⊆ F then 1 else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_filter]
    _ = ∑ F ∈ T, ∑ e ∈ E, if e ⊆ F then 1 else 0 := Finset.sum_comm
    _ = ∑ F ∈ T, (E.filter fun e => e ⊆ F).card := by
          refine Finset.sum_congr rfl fun F _ => ?_
          rw [Finset.card_filter]
    _ = ∑ F ∈ T, 3 := by
          refine Finset.sum_congr rfl fun F hF => ?_
          have heq : E.filter (fun e => e ⊆ F) = F.powersetCard 2 := by
            ext e
            simp only [E, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and, and_comm]
          rw [heq, Finset.card_powersetCard, hT F hF]
          decide
    _ = 3 * T.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_extVertices_eq_codegree {n : ℕ} (T : Finset (Finset (Fin n)))
    (hT : ∀ F ∈ T, F.card = 3) {e : Finset (Fin n)} (he : e.card = 2) :
    (Finset.univ.filter fun u : Fin n => u ∉ e ∧ insert u e ∈ T).card =
      (T.filter fun F => e ⊆ F).card := by
  classical
  refine Finset.card_bij (fun u _ => insert u e) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu.2, Finset.subset_insert u e⟩
  · intro u₁ hu₁ u₂ hu₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have hmem : u₁ ∈ insert u₂ e := hEq ▸ Finset.mem_insert_self u₁ e
    rcases Finset.mem_insert.mp hmem with rfl | h
    · rfl
    · exact absurd h hu₁.1
  · intro F hF
    simp only [Finset.mem_filter] at hF
    have hsdiff : (F \ e).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hF.2
      rw [hT F hF.1, he] at hadd
      omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hsdiff
    have hu_mem : u ∈ F \ e := by rw [hu]; exact Finset.mem_singleton_self u
    rw [Finset.mem_sdiff] at hu_mem
    have hins : insert u e = F := by
      ext x
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hx)
        · exact hu_mem.1
        · exact hF.2 hx
      · intro hxF
        by_cases hxe : x ∈ e
        · exact Or.inr hxe
        · left
          have hxs : x ∈ F \ e := Finset.mem_sdiff.mpr ⟨hxF, hxe⟩
          rw [hu, Finset.mem_singleton] at hxs
          exact hxs
    refine ⟨u, ?_, hins⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hu_mem.2, hins ▸ hF.1⟩

private lemma sum_codegree_mul_pred_le {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (Finset (Fin n)))
    (hdc : ∀ A ∈ X, ∀ B ⊆ A, B ∈ X)
    (hns : ¬ ∃ Y : Finset (Finset (Fin n)), Y ⊆ X ∧ (∀ A ∈ Y, ∀ B ⊆ A, B ∈ Y) ∧
      Nonempty (↥{p : Fin n → ℝ | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
        ∃ A ∈ Y, ∀ v ∉ A, p v = 0} ≃ₜ
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    ∑ e ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      ((X.filter fun F => F.card = 3).filter (fun F => e ⊆ F)).card *
        (((X.filter fun F => F.card = 3).filter (fun F => e ⊆ F)).card - 1) ≤ n ^ 3 := by
  classical
  set T : Finset (Finset (Fin n)) := X.filter fun F => F.card = 3
  set E : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hT_card : ∀ F ∈ T, F.card = 3 := fun F hF => (Finset.mem_filter.mp hF).2
  have hT_sub : T ⊆ X := Finset.filter_subset _ X
  set U : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  have hstep1 : ∑ e ∈ E, (T.filter fun F => e ⊆ F).card *
        ((T.filter fun F => e ⊆ F).card - 1) =
      ∑ p ∈ U, (E.filter fun e => p.1 ∉ e ∧ insert p.1 e ∈ T ∧ p.2 ∉ e ∧ insert p.2 e ∈ T).card := by
    calc ∑ e ∈ E, (T.filter fun F => e ⊆ F).card * ((T.filter fun F => e ⊆ F).card - 1)
        = ∑ e ∈ E, ((Finset.univ.filter fun u : Fin n => u ∉ e ∧ insert u e ∈ T).offDiag).card := by
            refine Finset.sum_congr rfl fun e he => ?_
            have he2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
            rw [Finset.offDiag_card, card_extVertices_eq_codegree T hT_card he2, Nat.mul_sub_one]
      _ = ∑ e ∈ E, ∑ p ∈ U,
            if p.1 ∉ e ∧ insert p.1 e ∈ T ∧ p.2 ∉ e ∧ insert p.2 e ∈ T then 1 else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.card_filter]
            congr 1
            ext ⟨u, v⟩
            simp only [U, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
      _ = ∑ p ∈ U, ∑ e ∈ E,
            if p.1 ∉ e ∧ insert p.1 e ∈ T ∧ p.2 ∉ e ∧ insert p.2 e ∈ T then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ p ∈ U,
            (E.filter fun e => p.1 ∉ e ∧ insert p.1 e ∈ T ∧ p.2 ∉ e ∧ insert p.2 e ∈ T).card := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.card_filter]
  rw [hstep1]
  have hpair_le : ∀ p ∈ U,
      (E.filter fun e => p.1 ∉ e ∧ insert p.1 e ∈ T ∧ p.2 ∉ e ∧ insert p.2 e ∈ T).card ≤
        n - 1 := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hacyc : (commonLinkGraph X p.1 p.2).IsAcyclic :=
      commonLinkGraph_isAcyclic X hdc hns hp_ne
    have hsub : (E.filter fun e => p.1 ∉ e ∧ insert p.1 e ∈ T ∧ p.2 ∉ e ∧ insert p.2 e ∈ T) ⊆
        (commonLinkGraph X p.1 p.2).edgeFinset.image sym2ToPair := by
      intro e he
      simp only [Finset.mem_filter, E, Finset.mem_powersetCard, Finset.subset_univ, true_and] at he
      obtain ⟨he2, hu_nmem, hu_mem, hv_nmem, hv_mem⟩ := he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
      have hau : a ≠ p.1 := fun h => hu_nmem (by simp [h])
      have hbu : b ≠ p.1 := fun h => hu_nmem (by simp [h])
      have hav : a ≠ p.2 := fun h => hv_nmem (by simp [h])
      have hbv : b ≠ p.2 := fun h => hv_nmem (by simp [h])
      have hadj : (commonLinkGraph X p.1 p.2).Adj a b :=
        ⟨hab, hau, hav, hbu, hbv, hT_sub hu_mem, hT_sub hv_mem⟩
      refine Finset.mem_image.mpr ⟨s(a, b), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact hadj
    calc (E.filter fun e => p.1 ∉ e ∧ insert p.1 e ∈ T ∧ p.2 ∉ e ∧ insert p.2 e ∈ T).card
        ≤ ((commonLinkGraph X p.1 p.2).edgeFinset.image sym2ToPair).card :=
          Finset.card_le_card hsub
      _ ≤ (commonLinkGraph X p.1 p.2).edgeFinset.card := Finset.card_image_le
      _ ≤ n - 1 := edgeFinset_card_le_of_isAcyclic hn (commonLinkGraph X p.1 p.2) hacyc
  calc ∑ p ∈ U,
        (E.filter fun e => p.1 ∉ e ∧ insert p.1 e ∈ T ∧ p.2 ∉ e ∧ insert p.2 e ∈ T).card
      ≤ ∑ _p ∈ U, (n - 1) := Finset.sum_le_sum hpair_le
    _ = U.card * (n - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (n * n - n) * (n - 1) := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    _ ≤ (n * n) * n := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ = n ^ 3 := by ring

end OMA.P_arxiv_2403_05364_R1_H1

theorem OMA.solution : OMA.R_arxiv_2403_05364_R1.H1 := by
  classical
  refine ⟨1, 1, by norm_num, fun n hn X hdc _hv _hpure hns => ?_⟩
  set T : Finset (Finset (Fin n)) := X.filter fun A => A.card = 3
  set E : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hT_card : ∀ F ∈ T, F.card = 3 := fun F hF => (Finset.mem_filter.mp hF).2
  let d : Finset (Fin n) → ℕ := fun e => (T.filter fun F => e ⊆ F).card
  have hsum1 : ∑ e ∈ E, d e = 3 * T.card :=
    OMA.P_arxiv_2403_05364_R1_H1.sum_codegree_eq T hT_card
  have hsum_pred : ∑ e ∈ E, d e * (d e - 1) ≤ n ^ 3 :=
    OMA.P_arxiv_2403_05364_R1_H1.sum_codegree_mul_pred_le hn X hdc hns
  have hsum_sq_nat : ∑ e ∈ E, (d e) ^ 2 ≤ n ^ 3 + 3 * T.card := by
    have hsplit : ∑ e ∈ E, (d e) ^ 2 = (∑ e ∈ E, d e * (d e - 1)) + (∑ e ∈ E, d e) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      set k := d e
      cases k with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [hsplit, hsum1]
    omega
  have hE_card_nat : 2 * E.card ≤ n ^ 2 := by
    have hcard : E.card = n.choose 2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard, Nat.choose_two_right]
    have h1 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le (n * (n - 1)) 2
    have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    calc 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := h1
      _ ≤ n * n := h2
      _ = n ^ 2 := by ring
  have hsum1_real : ∑ e ∈ E, (d e : ℝ) = 3 * (T.card : ℝ) := by
    exact_mod_cast hsum1
  have hsum_sq_real : ∑ e ∈ E, (d e : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 + 3 * (T.card : ℝ) := by
    exact_mod_cast hsum_sq_nat
  have hE_card_real : (E.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have h : (2 : ℝ) * (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hE_card_nat
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun e => (d e : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum1_real] at hcs
  have hquad : 9 * (T.card : ℝ) ^ 2 ≤
      ((n : ℝ) ^ 2 / 2) * ((n : ℝ) ^ 3 + 3 * (T.card : ℝ)) := by
    have hnn : 0 ≤ ∑ e ∈ E, (d e : ℝ) ^ 2 :=
      Finset.sum_nonneg fun e _ => sq_nonneg _
    have h1 : (E.card : ℝ) * ∑ e ∈ E, (d e : ℝ) ^ 2 ≤
        ((n : ℝ) ^ 2 / 2) * ((n : ℝ) ^ 3 + 3 * (T.card : ℝ)) :=
      mul_le_mul hE_card_real hsum_sq_real hnn (by positivity)
    calc 9 * (T.card : ℝ) ^ 2 = (3 * (T.card : ℝ)) ^ 2 := by ring
      _ ≤ (E.card : ℝ) * ∑ e ∈ E, (d e : ℝ) ^ 2 := hcs
      _ ≤ ((n : ℝ) ^ 2 / 2) * ((n : ℝ) ^ 3 + 3 * (T.card : ℝ)) := h1
  set R : ℝ := (n : ℝ) ^ ((5 : ℝ) / 2)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR_nonneg : 0 ≤ R := by positivity
  have hR_sq : R ^ 2 = (n : ℝ) ^ 5 := by
    dsimp [R]
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((5 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by positivity),
      show ((5 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hn2_le_R : (n : ℝ) ^ 2 ≤ R := by
    have h45 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
      have hnn : 0 ≤ (n : ℝ) ^ 4 := by positivity
      have : (n : ℝ) ^ 5 = (n : ℝ) ^ 4 * (n : ℝ) := by ring
      nlinarith
    have hsq : ((n : ℝ) ^ 2) ^ 2 ≤ R ^ 2 := by
      rw [hR_sq]
      linarith [show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring]
    by_contra h
    push Not at h
    nlinarith [sq_nonneg (n : ℝ), hR_nonneg]
  rw [one_mul]
  by_contra hlt
  push Not at hlt
  have ht_pos : 0 < (T.card : ℝ) := lt_of_le_of_lt hR_nonneg hlt
  have hR2_lt : R ^ 2 < (T.card : ℝ) ^ 2 := by nlinarith
  have hn2_lt : (n : ℝ) ^ 2 < (T.card : ℝ) := lt_of_le_of_lt hn2_le_R hlt
  have hmul_lt : (n : ℝ) ^ 2 * (T.card : ℝ) < (T.card : ℝ) ^ 2 := by nlinarith
  nlinarith [hR_sq, hquad, hR2_lt, hmul_lt]
