import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1`

Splits Regime `2B` (`81 <= n <= 107` odd, `n + 2 <= L1 <= L2 <= n + 12`) via the `CaseA` dichotomy
plus the subset crude bound `e(G[T]) <= k * T.card` for `T ⊆ S'` into three sub-512 KiB proof leaves:
* `H1`: `CaseA` structural dichotomy + subset crude bound on `S'`.
* `H2`: Regime `2B-SubA` (`V <= 2*k` or Williamson `(t, H0)`) with subset crude bound on `S'`.
* `H3`: Regime `2B-SubB` (AsymDFLY core `(A, B)` in `S'`) with subset crude bound on `S'`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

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

/-- `CaseA` dichotomy + subset crude bound on `S'` (`81 <= n` odd, `1 <= m <= 2*n - 7`). -/
def H1 : Prop :=
  ∀ n m : ℕ, 81 ≤ n → Odd n → 1 ≤ m → m ≤ 2 * n - 7 →
    (∀ r : ℕ, n ≤ r → r ≤ m → ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
      (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r, H.degree v ≤ (n - 1) / 2) →
    ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
      (∀ T : Finset (Fin m), (H.induce (T : Set (Fin m))).edgeFinset.card ≤ ((n - 1) / 2) * T.card) ∧
      ((m ≤ n - 1 ∧ H.edgeFinset.card ≤ ((n - 1) / 2) * m) ∨
       (n - 1 ≤ m ∧
         ((∃ A B : Finset (Fin m), Disjoint A B ∧ 2 * n - 1 ≤ 5 * A.card ∧ A.card ≤ B.card ∧ B.card ≤ (3 * n - 1) / 2 ∧
           (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) ∧
           (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) ∧
           (8 * H.edgeFinset.card ≤ m ^ 2 + 4 * A.card * B.card + 4 * m ∨
            8 * H.edgeFinset.card ≤ (A.card + B.card) ^ 2 + 4 * A.card * B.card +
              4 * (n - 1) * (m - (A.card + B.card)) + 4 * m)) ∨
          (∃ t : ℕ, 3 ≤ t ∧ t ≤ n - 1 ∧
           4 * H.edgeFinset.card + (n - 1) ^ 2 ≤ 2 * (n - 1) * m + t ^ 2 + 5 * (n - 1) ∧
           (4 ≤ t → ∃ H0 : Finset (Fin m), H0.card = t ∧
             ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card)))))

/-- Regime `2B-SubA` (`81 <= n <= 107` odd, `L2 <= n + 12`) with subset crude bound on `S'`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 81 ≤ n → n ≤ 107 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
        let eS := (G.induce (S : Set (Fin m))).edgeFinset.card
        (∀ T : Finset (Fin m), T ⊆ S → (G.induce (T : Set (Fin m))).edgeFinset.card ≤ ((n - 1) / 2) * T.card) →
        ((S.card ≤ n - 1 ∧ eS ≤ ((n - 1) / 2) * S.card) ∨
         (n - 1 ≤ S.card ∧ ∃ t : ℕ, 3 ≤ t ∧ t ≤ n - 1 ∧
           4 * eS + (n - 1) ^ 2 ≤ 2 * (n - 1) * S.card + t ^ 2 + 5 * (n - 1) ∧
           (4 ≤ t → ∃ H0 : Finset (Fin m), H0 ⊆ S ∧ H0.card = t ∧
             ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card))) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Regime `2B-SubB` (`81 <= n <= 107` odd, `L2 <= n + 12`) with subset crude bound on `S'`. -/
def H3 : Prop :=
  ∀ n m : ℕ, 81 ≤ n → n ≤ 107 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        ∀ (S A B : Finset (Fin m)),
          S = Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2) →
          (∀ T : Finset (Fin m), T ⊆ S → (G.induce (T : Set (Fin m))).edgeFinset.card ≤ ((n - 1) / 2) * T.card) →
          n - 1 ≤ S.card → A ⊆ S → B ⊆ S → Disjoint A B →
          2 * n - 1 ≤ 5 * A.card → A.card ≤ B.card → B.card ≤ (3 * n - 1) / 2 →
          (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) →
          (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) →
          8 * (G.induce (S : Set (Fin m))).edgeFinset.card ≤
            (A.card + B.card) ^ 2 + 4 * A.card * B.card +
              4 * (n - 1) * (S.card - (A.card + B.card)) + 4 * S.card →
          6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 n m hn hn107 hodd hm_lo hm_hi hvz G hdec hind hno L1 L2 hne1 hne2 f1 f2 hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2 hrem
  classical
  let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
  let C1 := Finset.univ.image f1
  let C2 := Finset.univ.image f2
  have hdisjC : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨j, _, hji⟩ := Finset.mem_image.mp hv2
    exact hd i j hji.symm
  have hC1c : C1.card = L1 := by
    rw [Finset.card_image_of_injective _ f1.injective, Finset.card_univ, Fintype.card_fin]
  have hC2c : C2.card = L2 := by
    rw [Finset.card_image_of_injective _ f2.injective, Finset.card_univ, Fintype.card_fin]
  have hS_eq : S = Finset.univ \ (C1 ∪ C2) := by
    ext v; simp [S, C1, C2, Set.mem_range]
  have hS_card : S.card = m - (L1 + L2) := by
    rw [hS_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hdisjC, hC1c, hC2c]
  by_cases hS0 : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
    have hsub_empty : ∀ T : Finset (Fin m), T ⊆ S →
        (G.induce (T : Set (Fin m))).edgeFinset.card ≤ ((n - 1) / 2) * T.card := by
      intro T hTS
      have hTe : T = ∅ := Finset.subset_empty.mp (hSe ▸ hTS)
      have he0 : (G.induce (T : Set (Fin m))).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e _; induction e using Sym2.ind with
        | _ a _ =>
          have ha : a.val ∈ (∅ : Finset (Fin m)) := hTe ▸ a.2
          exact Finset.notMem_empty _ ha
      omega
    refine @h2 n m hn hn107 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2 hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2 hsub_empty ?_
    left
    have he0 := hsub_empty S (Finset.Subset.refl S)
    change S.card ≤ n - 1 ∧ (G.induce (S : Set (Fin m))).edgeFinset.card ≤ ((n - 1) / 2) * S.card
    omega
  · have hS_pos : 1 ≤ S.card := by omega
    have hS_hi : S.card ≤ 2 * n - 7 := by omega
    let eS : (S : Set (Fin m)) ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let HS : SimpleGraph (Fin S.card) := SimpleGraph.comap eS.symm (G.induce (S : Set (Fin m)))
    let iso : HS ≃g G.induce (S : Set (Fin m)) := { toEquiv := eS.symm, map_rel_iff' := Iff.rfl }
    have heq_edges : HS.edgeFinset.card = (G.induce (S : Set (Fin m))).edgeFinset.card := edgeFinset_card_iso iso
    have hindS : ∀ T : Finset (Fin S.card), (∀ u ∈ T, ∀ v ∈ T, ¬ HS.Adj u v) → T.card ≤ (3 * n - 1) / 2 := by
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
      have hsub : (S : Set (Fin m)) = {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2} := by ext v; simp [S]
      refine hrem L hL ho ⟨⟨⟨fun i => ⟨(eS.symm (c i)).val, hsub ▸ (eS.symm (c i)).2⟩,
        fun hadj => c.toHom.map_rel' hadj⟩,
        fun _ _ h => c.injective (eS.symm.injective (Subtype.ext
          (congrArg (Subtype.val : ↑{v : Fin m | v ∉ Set.range f1 ∧ v ∉ Set.range f2} → Fin m) h)))⟩⟩
    have hvzS : ∀ r : ℕ, n ≤ r → r ≤ S.card → ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r, H.degree v ≤ (n - 1) / 2 :=
      fun r hr1 hr2 H _ hc hnb hnoH => hvz r hr1 (by omega) H hc hnb hnoH
    obtain ⟨hsubH, hdic⟩ := h1 n S.card hn hodd hS_pos hS_hi hvzS HS hindS hnoS
    have hsubS : ∀ T : Finset (Fin m), T ⊆ S →
        (G.induce (T : Set (Fin m))).edgeFinset.card ≤ ((n - 1) / 2) * T.card := by
      intro T hTS
      let T' : Finset (Fin S.card) := Finset.univ.filter (fun i => (eS.symm i).val ∈ T)
      let isoT : G.induce (T : Set (Fin m)) ≃g HS.induce (T' : Set (Fin S.card)) :=
        { toFun := fun x => ⟨eS ⟨x.1, hTS x.2⟩, by
            simp only [T', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, eS.symm_apply_apply]
            exact x.2⟩,
          invFun := fun i => ⟨(eS.symm i.1).val, by
            have hi := i.2
            simp only [T', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact hi⟩,
          left_inv := fun x => by simp,
          right_inv := fun i => by apply Subtype.ext; simp,
          map_rel_iff' := by
            intro a b
            change G.Adj (eS.symm (eS ⟨a.1, hTS a.2⟩)).val (eS.symm (eS ⟨b.1, hTS b.2⟩)).val ↔ G.Adj a.1 b.1
            simp }
      have heqT : (G.induce (T : Set (Fin m))).edgeFinset.card = (HS.induce (T' : Set (Fin S.card))).edgeFinset.card :=
        edgeFinset_card_iso isoT
      have hcT : T.card = T'.card := by
        refine Finset.card_bij (fun x hx => eS ⟨x, hTS hx⟩) ?_ ?_ ?_
        · intro x hx; simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, eS.symm_apply_apply]; exact hx
        · intro a ha b hb h; exact congrArg Subtype.val (eS.injective h)
        · intro i hi
          have hmem : (eS.symm i).val ∈ T := (Finset.mem_filter.mp hi).2
          exact ⟨(eS.symm i).val, hmem, by simp⟩
      rw [heqT, hcT]
      exact hsubH T'
    rcases hdic with
      ⟨hle, hbd⟩ | ⟨hge, ⟨A, B, hdA_B, hA6, hAB, hBhi, hdA, hdB, hbd⟩ | ⟨t, ht3, hthi, hbd, hwill⟩⟩
    · refine @h2 n m hn hn107 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2 hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2 hsubS ?_
      exact Or.inl ⟨hle, by rw [← heq_edges]; exact hbd⟩
    · let f : Fin S.card ↪ Fin m := ⟨fun i => (eS.symm i).val, fun a b h => eS.symm.injective (Subtype.ext h)⟩
      let A' := A.map f; let B' := B.map f
      have hA'S : A' ⊆ S := fun x hx => by obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact (eS.symm a).2
      have hB'S : B' ⊆ S := fun x hx => by obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx; exact (eS.symm b).2
      have hdisj' : Disjoint A' B' := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxA
        obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hxB
        exact Finset.disjoint_left.mp hdA_B ha ((f.injective hab.symm) ▸ hb)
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
      have hAB_le_S : A'.card + B'.card ≤ S.card := by
        have hu := Finset.card_union_of_disjoint hdisj'
        have hsub : A' ∪ B' ⊆ S := Finset.union_subset hA'S hB'S
        have := Finset.card_le_card hsub; omega
      have hbd_lin : 8 * (G.induce (S : Set (Fin m))).edgeFinset.card ≤
          (A'.card + B'.card) ^ 2 + 4 * A'.card * B'.card +
            4 * (n - 1) * (S.card - (A'.card + B'.card)) + 4 * S.card := by
        rw [← heq_edges, hcA, hcB]
        rcases hbd with hsq | hlin
        · have hS_lt : S.card ≤ 2 * (n - 1) := by omega
          have hsq_le : S.card ^ 2 ≤ (A.card + B.card) ^ 2 + 4 * (n - 1) * (S.card - (A.card + B.card)) := by
            have hab_le : A.card + B.card ≤ S.card := by omega
            zify [show 1 ≤ n by omega, hab_le] at hS_lt ⊢
            nlinarith [mul_nonneg (show (0 : ℤ) ≤ S.card - (A.card + B.card) by omega)
                                  (show (0 : ℤ) ≤ 4 * (n - 1) - S.card - (A.card + B.card) by omega)]
          omega
        · exact hlin
      exact @h3 n m hn hn107 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2 hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
        S A' B' rfl hsubS hge hA'S hB'S hdisj' (by omega) (by omega) (by omega) hdA' hdB' hbd_lin
    · refine @h2 n m hn hn107 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2 hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2 hsubS ?_
      right
      refine ⟨hge, t, ht3, hthi, by rw [← heq_edges]; exact hbd, fun hbig => ?_⟩
      obtain ⟨H0, hH0c, hH0deg⟩ := hwill hbig
      let f : Fin S.card ↪ Fin m := ⟨fun i => (eS.symm i).val, fun a b h => eS.symm.injective (Subtype.ext h)⟩
      let H0' := H0.map f
      have hH0'S : H0' ⊆ S := fun x hx => by obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact (eS.symm a).2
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

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
