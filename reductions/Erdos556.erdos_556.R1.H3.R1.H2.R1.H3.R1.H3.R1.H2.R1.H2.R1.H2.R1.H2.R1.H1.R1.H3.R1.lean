import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1`

Splits Regime `1C` (`55 <= n` odd, `n + 2 <= L1 <= n + 12`) into four sub-512 KiB leaves via
`P_2` common-neighbor peeling `S_lo = S \ H` and the `CaseA` dichotomy on `S_lo`:
* `H1`: `P_2` common-neighbor cross-degree oracle (`thm_p2_pair_bound_4` and `thm_p2_d4_bound`).
* `H2`: `CaseA` structural dichotomy on `S_lo`.
* `H3`: Regime `1C-SubA` (`S_lo` small or Williamson bound).
* `H4`: Regime `1C-SubB` (`S_lo` AsymDFLY core `(A, B)`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open SimpleGraph Finset

private lemma edgeFinset_card_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (iso : G ≃g H) : G.edgeFinset.card = H.edgeFinset.card := by
  refine Finset.card_bij (fun e _ => Sym2.map iso.toEquiv e) ?_ ?_ ?_
  · intro e he; induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk]
      exact SimpleGraph.mem_edgeFinset.mpr (iso.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp he))
  · intro e1 _ e2 _ h; exact Sym2.map.injective iso.injective h
  · intro e he; induction e using Sym2.ind with
    | _ a b =>
      refine ⟨s(iso.symm a, iso.symm b), SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩
      · exact iso.symm.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp he)
      · rw [Sym2.map_mk]; simp

private lemma sum_induce_deg_eq_twice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ a ∈ A, (A.filter (G.Adj a)).card = 2 * (G.induce (A : Set V)).edgeFinset.card := by
  have hsum := (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges
  rw [← hsum]; symm
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => x.2) (fun _ _ _ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩) (fun x _ => ?_)
  rw [← (G.induce (A : Set V)).card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro y hy; exact Finset.mem_filter.mpr ⟨y.2, (SimpleGraph.mem_neighborFinset _ x y).mp hy⟩
  · intro b hb; exact ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hb).2, rfl⟩

private lemma p2_edge_split_local {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S H : Finset V) (hsub : H ⊆ S)
    (hnoP2 : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ∀ w ∈ S, ¬ (G.Adj u w ∧ G.Adj w v)) :
    2 * (G.induce (S : Set V)).edgeFinset.card ≤
      2 * (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card + 2 * (S \ H).card + H.card := by
  let A := S \ H
  have hdisj : Disjoint A H := Finset.sdiff_disjoint
  have hunion : A ∪ H = S := Finset.sdiff_union_of_subset hsub
  have hsum := sum_induce_deg_eq_twice G S
  have hdeg_split : ∀ x ∈ S, (S.filter (G.Adj x)).card = (A.filter (G.Adj x)).card + (H.filter (G.Adj x)).card := by
    intro x _
    conv_lhs => rw [← hunion]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj))]
  rw [Finset.sum_congr rfl hdeg_split] at hsum
  conv_lhs at hsum => rw [← hunion]
  rw [Finset.sum_union hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_induce_deg_eq_twice G A, sum_induce_deg_eq_twice G H] at hsum
  have hcr_symm : ∑ x ∈ H, (A.filter (G.Adj x)).card = ∑ x ∈ A, (H.filter (G.Adj x)).card := by
    have h1 : ∑ x ∈ H, (A.filter (G.Adj x)).card = ((H ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl (fun a _ => Finset.card_filter _ _)
    have h2 : ∑ x ∈ A, (H.filter (G.Adj x)).card = ((A ×ˢ H).filter (fun p => G.Adj p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl (fun a _ => Finset.card_filter _ _)
    rw [h1, h2]
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩, rfl⟩
  have hdeg1 : ∀ w ∈ S, (H.filter (G.Adj w)).card ≤ 1 := by
    intro w hw; refine Finset.card_le_one.mpr (fun u hu v hv => ?_)
    by_contra hne
    exact hnoP2 u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hne w hw
      ⟨(Finset.mem_filter.mp hu).2.symm, (Finset.mem_filter.mp hv).2⟩
  have hcr : ∑ w ∈ A, (H.filter (G.Adj w)).card ≤ A.card := by
    calc ∑ w ∈ A, (H.filter (G.Adj w)).card ≤ ∑ _w ∈ A, 1 := Finset.sum_le_sum (fun w hw => hdeg1 w (Finset.sdiff_subset hw))
      _ = A.card := by simp
  have hH_edges : 2 * (G.induce (H : Set V)).edgeFinset.card ≤ H.card := by
    rw [← sum_induce_deg_eq_twice G H]
    calc ∑ w ∈ H, (H.filter (G.Adj w)).card ≤ ∑ _w ∈ H, 1 := Finset.sum_le_sum (fun w hw => hdeg1 w (hsub hw))
      _ = H.card := by simp
  rw [hcr_symm] at hsum; dsimp only [A] at hsum hcr; omega

/-- `P_2` common-neighbor degree oracle outside `O_1` (`55 <= n` odd, `n + 2 <= L1 <= n + 12`). -/
def H1 : Prop :=
  ∀ n m : ℕ, 55 ≤ n → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → L1 ≤ n + 12 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        ∀ u w v : Fin m, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
          u ≠ v → G.Adj u w → G.Adj w v →
          let du := (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          let dv := (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card
          3 * min du dv ≤ L1 + 4 ∧ (n + 4 ≤ L1 → 3 * (du + dv) ≤ 2 * L1)

/-- `CaseA` dichotomy on a `C_{>= n}`-odd-free graph (`55 <= n` odd, `1 <= r <= 3*n - 5`). -/
def H2 : Prop :=
  ∀ n r : ℕ, 55 ≤ n → Odd n → 1 ≤ r → r ≤ 3 * n - 5 →
    (∀ r' : ℕ, n ≤ r' → r' ≤ r → ∀ (H : SimpleGraph (Fin r')) [DecidableRel H.Adj],
      (∀ v : Fin r', (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r', H.degree v ≤ (n - 1) / 2) →
    ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
      (∀ S : Finset (Fin r), (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
      (r ≤ n - 1 ∧ H.edgeFinset.card ≤ ((n - 1) / 2) * r) ∨
      (n - 1 ≤ r ∧
        ((∃ A B : Finset (Fin r), Disjoint A B ∧ n ≤ 6 * A.card ∧ A.card ≤ B.card ∧ B.card ≤ (3 * n - 1) / 2 ∧
          (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) ∧
          (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) ∧
          (8 * H.edgeFinset.card ≤ r ^ 2 + 4 * A.card * B.card + 4 * r ∨
           8 * H.edgeFinset.card ≤ (A.card + B.card) ^ 2 + 4 * A.card * B.card +
             4 * (n - 1) * (r - (A.card + B.card)) + 4 * r)) ∨
         (∃ t : ℕ, 3 ≤ t ∧ t ≤ n - 1 ∧
          4 * H.edgeFinset.card + (n - 1) ^ 2 ≤ 2 * (n - 1) * r + t ^ 2 + 5 * (n - 1) ∧
          (n ≤ 6 * t → ∃ H0 : Finset (Fin r), H0.card = t ∧
            ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card))))

/-- Regime `1C-SubA` after `P_2` peeling `S_lo = S \ H` (`55 <= n` odd, `n + 2 <= L1 <= n + 12`). -/
def H3 : Prop :=
  ∀ n m : ℕ, 55 ≤ n → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → L1 ≤ n + 12 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1)
        let H := S.filter (fun u => (if L1 = n + 2 then L1 + 4 else L1) < 3 * (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card)
        let eS := (G.induce (S : Set (Fin m))).edgeFinset.card
        let eLo := (G.induce ((S \ H : Finset (Fin m)) : Set (Fin m))).edgeFinset.card
        2 * eS ≤ 2 * eLo + 2 * (S \ H).card + H.card →
        (((S \ H).card ≤ n - 1 ∧ eLo ≤ ((n - 1) / 2) * (S \ H).card) ∨
         (n - 1 ≤ (S \ H).card ∧ ∃ t : ℕ, 3 ≤ t ∧ t ≤ n - 1 ∧
           4 * eLo + (n - 1) ^ 2 ≤ 2 * (n - 1) * (S \ H).card + t ^ 2 + 5 * (n - 1) ∧
           (n ≤ 6 * t → ∃ H0 : Finset (Fin m), H0 ⊆ S \ H ∧ H0.card = t ∧
             ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card))) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Regime `1C-SubB` after `P_2` peeling `S_lo = S \ H` (`55 <= n` odd, `n + 2 <= L1 <= n + 12`). -/
def H4 : Prop :=
  ∀ n m : ℕ, 55 ≤ n → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → L1 ≤ n + 12 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1)
        let H := S.filter (fun u => (if L1 = n + 2 then L1 + 4 else L1) < 3 * (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card)
        let eS := (G.induce (S : Set (Fin m))).edgeFinset.card
        let eLo := (G.induce ((S \ H : Finset (Fin m)) : Set (Fin m))).edgeFinset.card
        2 * eS ≤ 2 * eLo + 2 * (S \ H).card + H.card →
        (n - 1 ≤ (S \ H).card ∧ ∃ A B : Finset (Fin m), A ⊆ S \ H ∧ B ⊆ S \ H ∧ Disjoint A B ∧
          n ≤ 6 * A.card ∧ A.card ≤ B.card ∧ B.card ≤ (3 * n - 1) / 2 ∧
          (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) ∧
          (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) ∧
          (8 * eLo ≤ (S \ H).card ^ 2 + 4 * A.card * B.card + 4 * (S \ H).card ∨
           8 * eLo ≤ (A.card + B.card) ^ 2 + 4 * A.card * B.card +
             4 * (n - 1) * ((S \ H).card - (A.card + B.card)) + 4 * (S \ H).card)) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro hp2 hca hsubA hsubB n m hn hodd hm_lo hm_hi hvz G hdec hind hno L1 hne1 f1 hL1_lo hL1_hi hL1_odd hf1 hmin1 hrem
  classical
  let S := (Finset.univ : Finset (Fin m)).filter (fun v => v ∉ Set.range f1)
  have hS_card : S.card = m - L1 := by
    let C := Finset.univ.image f1
    have hC_card : C.card = L1 := by
      rw [Finset.card_image_of_injective _ f1.injective, Finset.card_univ, Fintype.card_fin]
    have hS_eq : S = Finset.univ \ C := by ext v; simp [S, C, Set.mem_range]
    rw [hS_eq, Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin, hC_card]
  let H := S.filter (fun u => (if L1 = n + 2 then L1 + 4 else L1) < 3 * (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card)
  have hHS : H ⊆ S := Finset.filter_subset _ S
  have hnoP2 : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ∀ w ∈ S, ¬ (G.Adj u w ∧ G.Adj w v) := by
    intro u hu v hv huv w hw ⟨huw, hwv⟩
    have huS := (Finset.mem_filter.mp hu).1
    have huB := (Finset.mem_filter.mp hu).2
    have hvS := (Finset.mem_filter.mp hv).1
    have hvB := (Finset.mem_filter.mp hv).2
    have hbd := hp2 n m hn hodd hm_lo hm_hi G L1 f1 hL1_lo hL1_hi hL1_odd hf1 hmin1
      u w v (Finset.mem_filter.mp huS).2 (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hvS).2 huv huw hwv
    dsimp only at hbd
    by_cases h2 : L1 = n + 2
    · rw [if_pos h2] at huB hvB
      have h1 := hbd.1; omega
    · rw [if_neg h2] at huB hvB
      have h4 : n + 4 ≤ L1 := by rcases hodd with ⟨k, rfl⟩; rcases hL1_odd with ⟨j, rfl⟩; omega
      have h2' := hbd.2 h4; omega
  have hsplit : 2 * (G.induce (S : Set (Fin m))).edgeFinset.card ≤
      2 * (G.induce ((S \ H : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + 2 * (S \ H).card + H.card :=
    p2_edge_split_local G S H hHS hnoP2
  let Slo := S \ H
  by_cases hSlo0 : Slo.card = 0
  · refine @hsubA n m hn hodd hm_lo hm_hi G hdec hno L1 hne1 f1 hL1_lo hL1_hi hL1_odd hf1 hmin1 hsplit ?_
    left
    have hE : Slo = ∅ := Finset.card_eq_zero.mp hSlo0
    have he0 : (G.induce (Slo : Set (Fin m))).edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        exact False.elim (Finset.notMem_empty a.val (hE ▸ Finset.mem_coe.mp a.2))
    change Slo.card ≤ n - 1 ∧ (G.induce (Slo : Set (Fin m))).edgeFinset.card ≤ ((n - 1) / 2) * Slo.card
    exact ⟨by omega, by rw [he0]; omega⟩
  · have hSlo_pos : 1 ≤ Slo.card := by omega
    have hSlo_le_S : Slo.card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
    have hSlo_hi : Slo.card ≤ 3 * n - 5 := by omega
    have hSlo_le_m : Slo.card ≤ m := by omega
    let eS : (Slo : Set (Fin m)) ≃ Fin Slo.card := Fintype.equivFinOfCardEq (Fintype.card_coe Slo)
    let HS : SimpleGraph (Fin Slo.card) := SimpleGraph.comap eS.symm (G.induce (Slo : Set (Fin m)))
    let iso : HS ≃g G.induce (Slo : Set (Fin m)) := { toEquiv := eS.symm, map_rel_iff' := Iff.rfl }
    have heq_edges : HS.edgeFinset.card = (G.induce (Slo : Set (Fin m))).edgeFinset.card := edgeFinset_card_iso iso
    have hindS : ∀ T : Finset (Fin Slo.card), (∀ u ∈ T, ∀ v ∈ T, ¬ HS.Adj u v) → T.card ≤ (3 * n - 1) / 2 := by
      intro T hT
      let T' : Finset (Fin m) := T.map ⟨fun i => (eS.symm i).val, fun a b h => eS.symm.injective (Subtype.ext h)⟩
      have hcardT : T'.card = T.card := Finset.card_map _
      rw [← hcardT]
      refine hind T' (fun u hu v hv hadj => ?_)
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
      exact hT a ha b hb hadj
    have hnoS : ∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ HS) := by
      intro L hL ho ⟨c⟩
      have hsub : ∀ v, v ∈ Slo → v ∉ Set.range f1 := fun v hv => (Finset.mem_filter.mp (Finset.sdiff_subset hv)).2
      refine hrem L hL ho ⟨⟨⟨fun i => ⟨(eS.symm (c i)).val, hsub _ (eS.symm (c i)).2⟩,
        fun hadj => c.toHom.map_rel' hadj⟩,
        fun _ _ h => c.injective (eS.symm.injective (Subtype.ext
          (congrArg (Subtype.val : ↑{v : Fin m | v ∉ Set.range f1} → Fin m) h)))⟩⟩
    have hvzS : ∀ r' : ℕ, n ≤ r' → r' ≤ Slo.card → ∀ (K : SimpleGraph (Fin r')) [DecidableRel K.Adj],
        (∀ v : Fin r', (K.induce {u | u ≠ v}).Connected) → ¬ K.IsBipartite →
        (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ K)) → ∃ v : Fin r', K.degree v ≤ (n - 1) / 2 :=
      fun r' hr1 hr2 K _ hc hnb hnoK => hvz r' hr1 (by omega) K hc hnb hnoK
    rcases hca n Slo.card hn hodd hSlo_pos hSlo_hi hvzS HS hindS hnoS with
      ⟨hle, hbd⟩ | ⟨hge, ⟨A, B, hd, hA6, hAB, hBhi, hdA, hdB, hbd⟩ | ⟨t, ht3, hthi, hbd, hwill⟩⟩
    · refine @hsubA n m hn hodd hm_lo hm_hi G hdec hno L1 hne1 f1 hL1_lo hL1_hi hL1_odd hf1 hmin1 hsplit ?_
      exact Or.inl ⟨hle, by rw [← heq_edges]; exact hbd⟩
    · refine @hsubB n m hn hodd hm_lo hm_hi G hdec hno L1 hne1 f1 hL1_lo hL1_hi hL1_odd hf1 hmin1 hsplit ?_
      let f : Fin Slo.card ↪ Fin m := ⟨fun i => (eS.symm i).val, fun a b h => eS.symm.injective (Subtype.ext h)⟩
      let A' := A.map f; let B' := B.map f
      have hA'S : A' ⊆ Slo := fun x hx => by obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact (eS.symm a).2
      have hB'S : B' ⊆ Slo := fun x hx => by obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx; exact (eS.symm b).2
      have hdisj' : Disjoint A' B' := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxA
        obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hxB
        exact Finset.disjoint_left.mp hd ha ((f.injective hab.symm) ▸ hb)
      have hcA : A'.card = A.card := Finset.card_map _
      have hcB : B'.card = B.card := Finset.card_map _
      have hdA' : ∀ a ∈ A', (B'.card + 1) / 2 + 1 ≤ (B'.filter (G.Adj a)).card := by
        intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        have hcard : (B'.filter (G.Adj (f a))).card = (B.filter (HS.Adj a)).card := by
          refine Finset.card_bij (fun y hy => eS ⟨y, hB'S (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
          · intro y hy
            obtain ⟨b, hb, hby⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hy).1
            have heqb : eS ⟨y, hB'S (Finset.mem_filter.mp hy).1⟩ = b := by
              apply eS.symm.injective; rw [eS.symm_apply_apply]; exact Subtype.ext hby.symm
            rw [heqb]; exact Finset.mem_filter.mpr ⟨hb, by
              change G.Adj (eS.symm a).val (eS.symm b).val; have := (Finset.mem_filter.mp hy).2; rwa [← hby] at this⟩
          · intro y1 hy1 y2 hy2 h; exact congrArg Subtype.val (eS.injective h)
          · intro b hb
            refine ⟨f b, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨b, (Finset.mem_filter.mp hb).1, rfl⟩,
              (Finset.mem_filter.mp hb).2⟩, ?_⟩
            apply eS.symm.injective; rw [eS.symm_apply_apply]; rfl
        rw [hcB, hcard]; exact hdA a ha
      have hdB' : ∀ b ∈ B', (A'.card + 1) / 2 + 1 ≤ (A'.filter (G.Adj b)).card := by
        intro y hy; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
        have hcard : (A'.filter (G.Adj (f b))).card = (A.filter (HS.Adj b)).card := by
          refine Finset.card_bij (fun x hx => eS ⟨x, hA'S (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
          · intro x hx
            obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hx).1
            have heqa : eS ⟨x, hA'S (Finset.mem_filter.mp hx).1⟩ = a := by
              apply eS.symm.injective; rw [eS.symm_apply_apply]; exact Subtype.ext hax.symm
            rw [heqa]; exact Finset.mem_filter.mpr ⟨ha, by
              change G.Adj (eS.symm b).val (eS.symm a).val; have := (Finset.mem_filter.mp hx).2; rwa [← hax] at this⟩
          · intro x1 hx1 x2 hx2 h; exact congrArg Subtype.val (eS.injective h)
          · intro a ha
            refine ⟨f a, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩,
              (Finset.mem_filter.mp ha).2⟩, ?_⟩
            apply eS.symm.injective; rw [eS.symm_apply_apply]; rfl
        rw [hcA, hcard]; exact hdB b hb
      exact ⟨hge, A', B', hA'S, hB'S, hdisj', by omega, by omega, by omega, hdA', hdB', by
        rw [← heq_edges, hcA, hcB]; exact hbd⟩
    · refine @hsubA n m hn hodd hm_lo hm_hi G hdec hno L1 hne1 f1 hL1_lo hL1_hi hL1_odd hf1 hmin1 hsplit ?_
      right
      refine ⟨hge, t, ht3, hthi, by rw [← heq_edges]; exact hbd, fun hbig => ?_⟩
      obtain ⟨H0, hH0c, hH0deg⟩ := hwill hbig
      let f : Fin Slo.card ↪ Fin m := ⟨fun i => (eS.symm i).val, fun a b h => eS.symm.injective (Subtype.ext h)⟩
      let H0' := H0.map f
      have hH0'S : H0' ⊆ Slo := fun x hx => by obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact (eS.symm a).2
      refine ⟨H0', hH0'S, by rw [Finset.card_map, hH0c], fun x hx => ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      have hcard : (H0'.filter (G.Adj (f u))).card = (H0.filter (HS.Adj u)).card := by
        refine Finset.card_bij (fun y hy => eS ⟨y, hH0'S (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
        · intro y hy
          obtain ⟨w, hw, hwy⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hy).1
          have heqw : eS ⟨y, hH0'S (Finset.mem_filter.mp hy).1⟩ = w := by
            apply eS.symm.injective; rw [eS.symm_apply_apply]; exact Subtype.ext hwy.symm
          rw [heqw]; exact Finset.mem_filter.mpr ⟨hw, by
            change G.Adj (eS.symm u).val (eS.symm w).val; have := (Finset.mem_filter.mp hy).2; rwa [← hwy] at this⟩
        · intro y1 hy1 y2 hy2 h; exact congrArg Subtype.val (eS.injective h)
        · intro w hw
          refine ⟨f w, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨w, (Finset.mem_filter.mp hw).1, rfl⟩,
            (Finset.mem_filter.mp hw).2⟩, ?_⟩
          apply eS.symm.injective; rw [eS.symm_apply_apply]; rfl
      rw [hcard]; exact hH0deg u hu

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
