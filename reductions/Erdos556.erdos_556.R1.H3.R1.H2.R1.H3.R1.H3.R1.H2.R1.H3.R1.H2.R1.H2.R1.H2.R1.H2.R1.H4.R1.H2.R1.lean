import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1`

Splits Regime `2B` (`41 <= n <= 63` odd, `n + 2 <= L1 <= L2 <= n + 12`) via the upgraded
`OddCaseA_FA` exact closed-form dichotomy (routing any `S \ U` AsymDFLY core directly into `H3`):
* `H1`: `OddCaseA_FA` combined dichotomy + subset crude bound (`41 <= n` odd).
* `H2`: Regime `2B-SubA` (`41 <= n <= 63` odd) with exact `faClosed` on `S` AND `S \ U`.
* `H3`: Regime `2B-SubB` (`41 <= n <= 63` odd) with unified `12*V - 8*k` AsymDFLY edge bound.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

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

/-- `OddCaseA_FA` combined dichotomy + subset crude bound (`41 <= n` odd, `1 <= m <= 2*n - 7`). -/
def H1 : Prop :=
  ∀ n m : ℕ, 41 ≤ n → Odd n → 1 ≤ m → m ≤ 2 * n - 7 →
    (∀ r : ℕ, n ≤ r → r ≤ m → ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
      (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r, H.degree v ≤ (n - 1) / 2) →
    ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
      let k := (n - 1) / 2
      let fa := (fun k t m' => if m' ≤ t then m' * (m' - 1) / 2 else if m' ≤ 2 * k then t * (t - 1) / 2 + ((m' + 1) / 2) * ((m' + 2) / 2) - ((t + 1) / 2) * ((t + 2) / 2) else t * (t - 1) / 2 + k * (k + 1) - ((t + 1) / 2) * ((t + 2) / 2) + k * (m' - 2 * k)) k
      (m ≤ 2 * k ∧ H.edgeFinset.card ≤ k * m) ∨
      (2 * k ≤ m ∧
        ((∃ A B : Finset (Fin m), Disjoint A B ∧ 4 * k + 1 ≤ 5 * A.card ∧ A.card ≤ B.card ∧ B.card ≤ 3 * k + 1 ∧
          (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) ∧
          (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) ∧
          8 * H.edgeFinset.card + 8 * k ≤ (A.card + B.card) ^ 2 + 4 * A.card * B.card +
            8 * k * (m - (A.card + B.card)) + 12 * m) ∨
         (∃ t : ℕ, 3 ≤ t ∧ t ≤ 2 * k ∧ H.edgeFinset.card ≤ fa t m ∧
          (∀ U : Finset (Fin m),
            2 * H.edgeFinset.card ≤ 2 * (H.induce ((Finset.univ \ U : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + 2 * (m - U.card) + U.card →
            2 * H.edgeFinset.card ≤ 2 * fa t (m - U.card) + 2 * (m - U.card) + U.card) ∧
          (4 ≤ t → ∃ H0 : Finset (Fin m), H0.card = t ∧
            ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card))))

/-- Regime `2B-SubA` (`41 <= n <= 63` odd, `L2 <= n + 12`) with exact `faClosed` on `S` and `S \ U`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 41 ≤ n → n ≤ 63 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        let k := (n - 1) / 2
        let fa := (fun k t m' => if m' ≤ t then m' * (m' - 1) / 2 else if m' ≤ 2 * k then t * (t - 1) / 2 + ((m' + 1) / 2) * ((m' + 2) / 2) - ((t + 1) / 2) * ((t + 2) / 2) else t * (t - 1) / 2 + k * (k + 1) - ((t + 1) / 2) * ((t + 2) / 2) + k * (m' - 2 * k)) k
        let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
        let eS := (G.induce (S : Set (Fin m))).edgeFinset.card
        ((S.card ≤ 2 * k ∧ eS ≤ k * S.card) ∨
         (2 * k ≤ S.card ∧ ∃ t : ℕ, 3 ≤ t ∧ t ≤ 2 * k ∧ eS ≤ fa t S.card ∧
           (∀ U : Finset (Fin m), U ⊆ S →
             2 * eS ≤ 2 * (G.induce ((S \ U : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + 2 * (S.card - U.card) + U.card →
             2 * eS ≤ 2 * fa t (S.card - U.card) + 2 * (S.card - U.card) + U.card) ∧
           (4 ≤ t → ∃ H0 : Finset (Fin m), H0 ⊆ S ∧ H0.card = t ∧
             ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card))) →
        6 * (G.edgeFinset.card + k * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Regime `2B-SubB` (`41 <= n <= 63` odd, `L2 <= n + 12`) with unified `12*V - 8*k` bound. -/
def H3 : Prop :=
  ∀ n m : ℕ, 41 ≤ n → n ≤ 63 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        let k := (n - 1) / 2
        ∀ (S A B : Finset (Fin m)),
          S = Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2) →
          2 * k ≤ S.card → A ⊆ S → B ⊆ S → Disjoint A B →
          4 * k + 1 ≤ 5 * A.card → A.card ≤ B.card → B.card ≤ 3 * k + 1 →
          (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) →
          (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) →
          8 * (G.induce (S : Set (Fin m))).edgeFinset.card + 8 * k ≤
            (A.card + B.card) ^ 2 + 4 * A.card * B.card +
              8 * k * (S.card - (A.card + B.card)) + 12 * S.card →
          6 * (G.edgeFinset.card + k * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 n m hn hn63 hodd hm_lo hm_hi hvz G hdec hind hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2 hrem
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
    have he0 : (G.induce (S : Set (Fin m))).edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e _; induction e using Sym2.ind with
      | _ a _ => have ha : a.val ∈ (∅ : Finset (Fin m)) := hSe ▸ a.2; exact Finset.notMem_empty _ ha
    exact @h2 n m hn hn63 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2 hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
      (Or.inl ⟨by change S.card ≤ _; omega, by change (G.induce (S : Set (Fin m))).edgeFinset.card ≤ _ * S.card; omega⟩)
  · have hS_pos : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
    have hS_hi : S.card ≤ 2 * n - 7 := by omega
    let eqS : Fin S.card ≃ ↑S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let H : SimpleGraph (Fin S.card) := (G.induce (S : Set (Fin m))).comap eqS
    let iso : H ≃g G.induce (S : Set (Fin m)) :=
      { toEquiv := eqS, map_rel_iff' := fun {_ _} => Iff.rfl }
    have hH_edges : H.edgeFinset.card = (G.induce (S : Set (Fin m))).edgeFinset.card := edgeFinset_card_iso iso
    have hvzH : ∀ r : ℕ, n ≤ r → r ≤ S.card → ∀ (H' : SimpleGraph (Fin r)) [DecidableRel H'.Adj],
        (∀ v : Fin r, (H'.induce {u | u ≠ v}).Connected) → ¬ H'.IsBipartite →
        (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H')) → ∃ v : Fin r, H'.degree v ≤ (n - 1) / 2 :=
      fun r hr1 hr2 H' _ hc hnb hno' => hvz r hr1 (by omega) H' hc hnb hno'
    have hindH : ∀ I : Finset (Fin S.card), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) → I.card ≤ (3 * n - 1) / 2 := by
      intro I hI
      let I' := I.image (fun x => (eqS x).val)
      have hinj : Function.Injective (fun x : Fin S.card => (eqS x).val) :=
        Subtype.val_injective.comp eqS.injective
      have hcardI : I'.card = I.card := Finset.card_image_of_injective I hinj
      rw [← hcardI]; apply hind I'
      intro u hu v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact hI a ha b hb
    have hnoH : ∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H) := by
      intro L hL ho ⟨c⟩
      have hmem : ∀ i, (eqS (c i)).val ∈ {v : Fin m | v ∉ Set.range f1 ∧ v ∉ Set.range f2} :=
        fun i => (Finset.mem_filter.mp (eqS (c i)).2).2
      refine hrem L hL ho ⟨⟨⟨fun i => ⟨(eqS (c i)).val, hmem i⟩, fun h => c.toHom.map_rel' h⟩,
        fun _ _ h => c.injective (eqS.injective (Subtype.ext (congrArg (Subtype.val : ↑{v : Fin m | v ∉ Set.range f1 ∧ v ∉ Set.range f2} → Fin m) h)))⟩⟩
    have hdic := @h1 n S.card hn hodd hS_pos hS_hi hvzH H _ hindH hnoH
    dsimp only at hdic
    rcases hdic with ⟨hle, hed⟩ | ⟨hge, hsubB | ⟨t, ht3, ht2k, hfaS, hsubU, hH0⟩⟩
    · rw [hH_edges] at hed
      exact @h2 n m hn hn63 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2 hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
        (Or.inl ⟨hle, hed⟩)
    · obtain ⟨A0, B0, hd0, hA5, hAB, hBhi, hdA, hdB, hbd⟩ := hsubB
      let emb : Fin S.card ↪ Fin m := ⟨fun x => (eqS x).val, Subtype.val_injective.comp eqS.injective⟩
      let A := A0.map emb
      let B := B0.map emb
      have hAS : A ⊆ S := by intro x hx; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact (eqS a).2
      have hBS : B ⊆ S := by intro x hx; obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx; exact (eqS b).2
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx1
        obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hx2
        exact Finset.disjoint_left.mp hd0 ha (emb.injective hab.symm ▸ hb)
      have hAc : A.card = A0.card := Finset.card_map emb
      have hBc : B.card = B0.card := Finset.card_map emb
      have hdegA' : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card := by
        intro a ha; obtain ⟨a0, ha0, rfl⟩ := Finset.mem_map.mp ha
        have hfeq : B.filter (G.Adj (emb a0)) = (B0.filter (H.Adj a0)).map emb := by
          ext x; simp only [B, Finset.mem_filter, Finset.mem_map]
          constructor
          · rintro ⟨⟨b0, hb0, rfl⟩, hadj⟩; exact ⟨b0, ⟨hb0, hadj⟩, rfl⟩
          · rintro ⟨b0, ⟨hb0, hadj⟩, rfl⟩; exact ⟨⟨b0, hb0, rfl⟩, hadj⟩
        rw [hBc, hfeq, Finset.card_map]; exact hdA a0 ha0
      have hdegB' : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card := by
        intro b hb; obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp hb
        have hfeq : A.filter (G.Adj (emb b0)) = (A0.filter (H.Adj b0)).map emb := by
          ext x; simp only [A, Finset.mem_filter, Finset.mem_map]
          constructor
          · rintro ⟨⟨a0, ha0, rfl⟩, hadj⟩; exact ⟨a0, ⟨ha0, hadj⟩, rfl⟩
          · rintro ⟨a0, ⟨ha0, hadj⟩, rfl⟩; exact ⟨⟨a0, ha0, rfl⟩, hadj⟩
        rw [hAc, hfeq, Finset.card_map]; exact hdB b0 hb0
      rw [hH_edges, ← hAc, ← hBc] at hbd
      exact @h3 n m hn hn63 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2 hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
        S A B rfl hge hAS hBS hdisjAB (hAc ▸ hA5) (hAc ▸ hBc ▸ hAB) (hBc ▸ hBhi) hdegA' hdegB' hbd
    · rw [hH_edges] at hfaS
      have hsubU' : ∀ U : Finset (Fin m), U ⊆ S →
          2 * (G.induce (S : Set (Fin m))).edgeFinset.card ≤
            2 * (G.induce ((S \ U : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + 2 * (S.card - U.card) + U.card →
          2 * (G.induce (S : Set (Fin m))).edgeFinset.card ≤
            2 * ((fun k t m' => if m' ≤ t then m' * (m' - 1) / 2 else if m' ≤ 2 * k then t * (t - 1) / 2 + ((m' + 1) / 2) * ((m' + 2) / 2) - ((t + 1) / 2) * ((t + 2) / 2) else t * (t - 1) / 2 + k * (k + 1) - ((t + 1) / 2) * ((t + 2) / 2) + k * (m' - 2 * k)) ((n - 1) / 2) t (S.card - U.card)) + 2 * (S.card - U.card) + U.card := by
        intro U hUS hleU
        let U0 : Finset (Fin S.card) := Finset.univ.filter (fun x => (eqS x).val ∈ U)
        have hU0_card : U0.card = U.card := by
          refine Finset.card_bij (fun x _ => (eqS x).val) ?_ ?_ ?_
          · intro x hx; exact (Finset.mem_filter.mp hx).2
          · intro x1 _ x2 _ h; exact eqS.injective (Subtype.ext h)
          · intro y hy; exact ⟨eqS.symm ⟨y, hUS hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hy]⟩, by simp⟩
        let isoU : H.induce ((Finset.univ \ U0 : Finset (Fin S.card)) : Set (Fin S.card)) ≃g
            G.induce ((S \ U : Finset (Fin m)) : Set (Fin m)) :=
          { toFun := fun x => ⟨(eqS x.1).val, Finset.mem_sdiff.mpr ⟨(eqS x.1).2, fun hmem =>
                (Finset.mem_sdiff.mp x.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩⟩,
             invFun := fun y => ⟨eqS.symm ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun hmem => (Finset.mem_sdiff.mp y.2).2 (by simpa using (Finset.mem_filter.mp hmem).2)⟩⟩,
             left_inv := fun x => by ext; simp,
             right_inv := fun y => by ext; simp,
             map_rel_iff' := fun {_ _} => Iff.rfl }
        have hUe : (H.induce ((Finset.univ \ U0 : Finset (Fin S.card)) : Set (Fin S.card))).edgeFinset.card =
            (G.induce ((S \ U : Finset (Fin m)) : Set (Fin m))).edgeFinset.card := edgeFinset_card_iso isoU
        have hres := hsubU U0 (by rw [hH_edges, hUe, hU0_card]; exact hleU)
        rw [hH_edges, hU0_card] at hres
        exact hres
      have hH0' : 4 ≤ t → ∃ H0 : Finset (Fin m), H0 ⊆ S ∧ H0.card = t ∧
          ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card := by
        intro ht4
        obtain ⟨H0, hH0c, hH0d⟩ := hH0 ht4
        let emb : Fin S.card ↪ Fin m := ⟨fun x => (eqS x).val, Subtype.val_injective.comp eqS.injective⟩
        refine ⟨H0.map emb, ?_, by rw [Finset.card_map, hH0c], ?_⟩
        · intro x hx; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact (eqS a).2
        · intro u hu; obtain ⟨a0, ha0, rfl⟩ := Finset.mem_map.mp hu
          have hfeq : (H0.map emb).filter (G.Adj (emb a0)) = (H0.filter (H.Adj a0)).map emb := by
            ext x; simp only [Finset.mem_filter, Finset.mem_map]
            constructor
            · rintro ⟨⟨b0, hb0, rfl⟩, hadj⟩; exact ⟨b0, ⟨hb0, hadj⟩, rfl⟩
            · rintro ⟨b0, ⟨hb0, hadj⟩, rfl⟩; exact ⟨⟨b0, hb0, rfl⟩, hadj⟩
          rw [hfeq, Finset.card_map]; exact hH0d a0 ha0
      exact @h2 n m hn hn63 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2 hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
        (Or.inr ⟨hge, t, ht3, ht2k, hfaS, hsubU', hH0'⟩)

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
