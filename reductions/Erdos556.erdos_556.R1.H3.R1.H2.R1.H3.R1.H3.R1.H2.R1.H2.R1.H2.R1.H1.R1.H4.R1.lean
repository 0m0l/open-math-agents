import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1`

Splits Regime `1C` (`n + 2 <= L1 <= n + 12`) cleanly via the `CaseA` dichotomy into three
sub-512 KiB proof leaves:
* `H1`: `CaseA` structural dichotomy on `S'` (`V <= 2*k => e(S') <= k*V`, or for `V >= 2*k`:
  either `SubB` AsymDFLY core or `SubA` Williamson bound).
* `H2`: Regime `1C-SubA` (`V <= 2*k` with `e(S') <= k*V`, or `V >= 2*k` with Williamson `(t, H0)`).
* `H3`: Regime `1C-SubB` (`V >= 2*k` with AsymDFLY core `(A, B)` in `S'`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

open SimpleGraph Finset

/-- `CaseA` dichotomy on the `C_{>= n}`-odd-free remainder `S'` of `O_1`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 109 ≤ n → Odd n → 1 ≤ m → m ≤ 3 * n - 5 →
    (∀ r : ℕ, n ≤ r → r ≤ m → ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
      (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r, H.degree v ≤ (n - 1) / 2) →
    ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
      (m ≤ n - 1 ∧ H.edgeFinset.card ≤ ((n - 1) / 2) * m) ∨
      (n - 1 ≤ m ∧
        ((∃ A B : Finset (Fin m), Disjoint A B ∧ n ≤ 6 * A.card ∧ A.card ≤ B.card ∧ B.card ≤ (3 * n - 1) / 2 ∧
          (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) ∧
          (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) ∧
          (8 * H.edgeFinset.card ≤ m ^ 2 + 4 * A.card * B.card + 4 * m ∨
           8 * H.edgeFinset.card ≤ (A.card + B.card) ^ 2 + 4 * A.card * B.card +
             4 * (n - 1) * (m - (A.card + B.card)) + 4 * m)) ∨
         (∃ t : ℕ, 3 ≤ t ∧ t ≤ n - 1 ∧
          4 * H.edgeFinset.card + (n - 1) ^ 2 ≤ 2 * (n - 1) * m + t ^ 2 + 5 * (n - 1) ∧
          (n ≤ 6 * t → ∃ H0 : Finset (Fin m), H0.card = t ∧
            ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card))))

/-- Regime `1C-SubA` (`V <= 2*k` or Williamson core bound on `S'`). -/
def H2 : Prop :=
  ∀ n m : ℕ, 109 ≤ n → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → L1 ≤ n + 12 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1)
        let eS := (G.induce (S : Set (Fin m))).edgeFinset.card
        ((S.card ≤ n - 1 ∧ eS ≤ ((n - 1) / 2) * S.card) ∨
         (n - 1 ≤ S.card ∧ ∃ t : ℕ, 3 ≤ t ∧ t ≤ n - 1 ∧
           4 * eS + (n - 1) ^ 2 ≤ 2 * (n - 1) * S.card + t ^ 2 + 5 * (n - 1) ∧
           (n ≤ 6 * t → ∃ H0 : Finset (Fin m), H0 ⊆ S ∧ H0.card = t ∧
             ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card))) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Regime `1C-SubB` (AsymDFLY core `(A, B)` in `S'`). -/
def H3 : Prop :=
  ∀ n m : ℕ, 109 ≤ n → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → L1 ≤ n + 12 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1)
        let eS := (G.induce (S : Set (Fin m))).edgeFinset.card
        (n - 1 ≤ S.card ∧ ∃ A B : Finset (Fin m), A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
          n ≤ 6 * A.card ∧ A.card ≤ B.card ∧ B.card ≤ (3 * n - 1) / 2 ∧
          (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) ∧
          (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) ∧
          (8 * eS ≤ S.card ^ 2 + 4 * A.card * B.card + 4 * S.card ∨
           8 * eS ≤ (A.card + B.card) ^ 2 + 4 * A.card * B.card +
             4 * (n - 1) * (S.card - (A.card + B.card)) + 4 * S.card)) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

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
      · have h1 := SimpleGraph.mem_edgeFinset.mp he
        exact iso.symm.map_rel_iff.mpr h1
      · rw [Sym2.map_mk]; simp

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 n m hn hodd hm_lo hm_hi hvz G hdec hind hno L1 hne1 f1 hL1_lo hL1_hi hL1_odd hf1 hmin1 hrem
  classical
  let S := (Finset.univ : Finset (Fin m)).filter (fun v => v ∉ Set.range f1)
  have hS_card : S.card = m - L1 := by
    let C := Finset.univ.image f1
    have hC_card : C.card = L1 := by
      rw [Finset.card_image_of_injective _ f1.injective, Finset.card_univ, Fintype.card_fin]
    have hS_eq : S = Finset.univ \ C := by
      ext v; simp [S, C, Set.mem_range]
    rw [hS_eq, Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin, hC_card]
  have hS_pos : 1 ≤ S.card := by omega
  have hS_hi : S.card ≤ 3 * n - 5 := by omega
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
    have hsub : (S : Set (Fin m)) = {v | v ∉ Set.range f1} := by ext v; simp [S]
    refine hrem L hL ho ⟨⟨⟨fun i => ⟨(eS.symm (c i)).val, hsub ▸ (eS.symm (c i)).2⟩,
      fun hadj => c.toHom.map_rel' hadj⟩,
      fun _ _ h => c.injective (eS.symm.injective (Subtype.ext
        (congrArg (Subtype.val : ↑{v : Fin m | v ∉ Set.range f1} → Fin m) h)))⟩⟩
  have hvzS : ∀ r : ℕ, n ≤ r → r ≤ S.card → ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
      (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r, H.degree v ≤ (n - 1) / 2 :=
    fun r hr1 hr2 H _ hc hnb hnoH => hvz r hr1 (by omega) H hc hnb hnoH
  rcases h1 n S.card hn hodd hS_pos hS_hi hvzS HS hindS hnoS with
    ⟨hle, hbd⟩ | ⟨hge, ⟨A, B, hd, hA6, hAB, hBhi, hdA, hdB, hbd⟩ | ⟨t, ht3, hthi, hbd, hwill⟩⟩
  · refine @h2 n m hn hodd hm_lo hm_hi G hdec hno L1 hne1 f1 hL1_lo hL1_hi hL1_odd hf1 hmin1 ?_
    exact Or.inl ⟨hle, by rw [← heq_edges]; exact hbd⟩
  · refine @h3 n m hn hodd hm_lo hm_hi G hdec hno L1 hne1 f1 hL1_lo hL1_hi hL1_odd hf1 hmin1 ?_
    let f : Fin S.card ↪ Fin m := ⟨fun i => (eS.symm i).val, fun a b h => eS.symm.injective (Subtype.ext h)⟩
    let A' := A.map f; let B' := B.map f
    have hA'S : A' ⊆ S := fun x hx => by obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact (eS.symm a).2
    have hB'S : B' ⊆ S := fun x hx => by obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx; exact (eS.symm b).2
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
  · refine @h2 n m hn hodd hm_lo hm_hi G hdec hno L1 hne1 f1 hL1_lo hL1_hi hL1_odd hf1 hmin1 ?_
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

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
