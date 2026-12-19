import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R1

/-!
# Proof of `opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R1.H1`

Every finite digraph `D` with chromatic number at least `6` and minimum undirected degree at least
`5` contains every non-star, non-directed-path oriented tree `T` of order `4`.

## Proof outline

1. **Classification of `T`:** Any non-star, non-directed-path oriented tree `T` on `Fin 4` has
   underlying graph `P_4`, and up to reversing vertex order or reversing all arcs of `D`, its
   orientation is either:
   - Alternating (`a → b ← c → d`), or
   - Forward-forward-back (`a → b → c ← d`).

2. **Alternating `P_4` (`a → b ← c → d`):** Assuming `D` omits `a → b ← c → d`, every vertex has
   `indeg ≥ 3` or `outdeg ≥ 3` (since `deg ≥ 5`). Set `A = {v : indeg(v) ≥ 3}`. Any arc `c → b`
   into `A` forces `outdeg(c) ≤ 1` (else `a → b ← c → d`), so every in-neighbor of `A` lies in `A`
   and every vertex of `A` has at most `1` out-neighbor in `A`. Handshaking on `A` gives
   `3|A| ≤ |A|`, hence `A = ∅`. Thus every vertex has `outdeg ≥ 3`; symmetrically every vertex
   then has `indeg ≤ 1`, and handshaking on `V` gives `3|V| ≤ |V|`, contradicting `χ(D) ≥ 6`.

3. **Forward-forward-back `P_4` (`a → b → c ← d`):** Assuming `D` omits `a → b → c ← d`,
   partition `V` by in-degree into `C = {v : indeg ≤ 1}`, `B = {v : indeg = 2}`,
   `A = {v : indeg ≥ 3}`, and split `C = C₀ ∪ C₁` (whether `v` has an in-neighbor in `C`) and
   `B = B_iso ∪ B_edge` (whether `v` has an in-neighbor in `B`). We show:
   - Every edge inside `B` is bidirectional, so `B_edge` has max undirected degree `≤ 2`, hence
     is `3`-colorable.
   - `C₁` has max in-degree `≤ 1`, hence is `3`-colorable.
   - There are no edges between `B_edge` and `C₁`, so `B_edge ∪ C₁` is `3`-colorable.
   - `C₀` is independent (`1`-colorable).
   - `A ∪ B_iso` is independent (`1`-colorable).
   Combining gives a proper `5`-coloring of `D`, contradicting `χ(D) ≥ 6`.
-/

namespace OrientedP4

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R1
open SimpleGraph

/-! ### Part 1: Degeneracy coloring helpers -/

/-- If every nonempty subset `S ⊆ A` has a vertex with at most `d` neighbors in `S`, then `G`
admits a proper `(d + 1)`-coloring on `A`. -/
private lemma coloring_on_of_degen {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (A : Finset V)
    (h : ∀ S : Finset V, S ⊆ A → S.Nonempty →
      ∃ v ∈ S, (S.filter (fun w => G.Adj v w)).card ≤ d) :
    ∃ c : V → Fin (d + 1), ∀ u ∈ A, ∀ w ∈ A, G.Adj u w → c u ≠ c w := by
  have key : ∀ S : Finset V, S ⊆ A →
      ∃ c : V → Fin (d + 1), ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSA
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => ⟨0, Nat.succ_pos d⟩, by simp⟩
      obtain ⟨v, hv, hdeg⟩ := h S hSA hne
      have hsub : S.erase v ⊆ A := (Finset.erase_subset v S).trans hSA
      obtain ⟨c, hc⟩ := ih (S.erase v) (Finset.erase_ssubset hv) hsub
      have hex : ∃ k : Fin (d + 1), k ∉ (S.filter (fun w => G.Adj v w)).image c := by
        by_contra hk
        have h1 : (Finset.univ : Finset (Fin (d + 1))) ⊆
            (S.filter (fun w => G.Adj v w)).image c := by
          intro k _
          by_contra hkn
          exact hk ⟨k, hkn⟩
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_image_le (s := S.filter (fun w => G.Adj v w)) (f := c)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        omega
      obtain ⟨k, hk⟩ := hex
      refine ⟨Function.update c v k, ?_⟩
      intro u hu w hw huw
      by_cases huv : u = v
      · subst huv
        have hwv : w ≠ u := (G.ne_of_adj huw).symm
        rw [Function.update_self, Function.update_of_ne hwv]
        intro hkc
        exact hk (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩, hkc.symm⟩)
      · by_cases hwv : w = v
        · subst hwv
          rw [Function.update_self, Function.update_of_ne huv]
          intro hkc
          exact hk (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huw.symm⟩, hkc⟩)
        · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
          exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw
  exact key A Finset.Subset.rfl

/-- If every vertex in `A` has at most `d` in-neighbors in `A` under `R`, then
`SimpleGraph.fromRel R` admits a proper `(2 * d + 1)`-coloring on `A`. -/
private lemma coloring_on_of_indeg_le {V : Type} [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (d : ℕ) (A : Finset V)
    (hin : ∀ v ∈ A, (A.filter (fun u => u ≠ v ∧ R u v)).card ≤ d) :
    ∃ c : V → Fin (2 * d + 1),
      ∀ u ∈ A, ∀ w ∈ A, (SimpleGraph.fromRel R).Adj u w → c u ≠ c w := by
  classical
  apply coloring_on_of_degen (SimpleGraph.fromRel R) (2 * d) A
  intro S hSA hS
  by_contra hall
  have hgt : ∀ v ∈ S, 2 * d + 1 ≤ (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card := by
    intro v hv
    by_contra hle
    exact hall ⟨v, hv, by omega⟩
  have hsplit : ∀ v, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
      (S.filter (fun w => v ≠ w ∧ R v w)).card + (S.filter (fun w => w ≠ v ∧ R w v)).card := by
    intro v
    calc _ ≤ ((S.filter (fun w => v ≠ w ∧ R v w)) ∪ (S.filter (fun w => w ≠ v ∧ R w v))).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [Finset.mem_filter, SimpleGraph.fromRel_adj] at hw
          simp only [Finset.mem_union, Finset.mem_filter]
          rcases hw with ⟨hwS, hne, hr | hr⟩
          · exact Or.inl ⟨hwS, hne, hr⟩
          · exact Or.inr ⟨hwS, Ne.symm hne, hr⟩
      _ ≤ _ := Finset.card_union_le _ _
  have hswap : ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ R v w)).card =
      ∑ w ∈ S, (S.filter (fun v => v ≠ w ∧ R v w)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_in : ∑ v ∈ S, (S.filter (fun w => w ≠ v ∧ R w v)).card ≤ S.card * d := by
    have hle : ∀ v ∈ S, (S.filter (fun w => w ≠ v ∧ R w v)).card ≤ d := by
      intro v hv
      calc (S.filter (fun w => w ≠ v ∧ R w v)).card
          ≤ (A.filter (fun w => w ≠ v ∧ R w v)).card :=
            Finset.card_le_card (fun w hw =>
              Finset.mem_filter.mpr ⟨hSA (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
        _ ≤ d := hin v (hSA hv)
    simpa [smul_eq_mul] using
      Finset.sum_le_card_nsmul S (fun v => (S.filter (fun w => w ≠ v ∧ R w v)).card) d hle
  have hsum_le : ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
      2 * (S.card * d) := by
    calc _ ≤ ∑ v ∈ S, ((S.filter (fun w => v ≠ w ∧ R v w)).card +
            (S.filter (fun w => w ≠ v ∧ R w v)).card) := Finset.sum_le_sum (fun v _ => hsplit v)
      _ = _ := Finset.sum_add_distrib
      _ ≤ S.card * d + S.card * d := by rw [hswap]; exact add_le_add hsum_in hsum_in
      _ = 2 * (S.card * d) := by ring
  have hsum_ge : S.card * (2 * d + 1) ≤
      ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card := by
    simpa [smul_eq_mul] using
      Finset.card_nsmul_le_sum S
        (fun v => (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card)
        (2 * d + 1) hgt
  have hpos := hS.card_pos
  nlinarith

/-! ### Part 2: Alternating `P_4` (`a → b ← c → d`) -/

/-- Every nonempty finite digraph with minimum undirected degree at least `5` contains four
pairwise distinct vertices `a, b, c, d` satisfying `a → b ← c → d`. -/
private theorem exists_alt_p4 {V : Type} [Fintype V] (D : Digraph V)
    (hne : Nonempty V)
    (hdeg : ∀ v : V, 5 ≤ ((SimpleGraph.fromRel D.Adj).neighborSet v).ncard) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      D.Adj a b ∧ D.Adj c b ∧ D.Adj c d := by
  classical
  by_contra hno
  let I : V → Finset V := fun v => Finset.univ.filter (fun u => u ≠ v ∧ D.Adj u v)
  let O : V → Finset V := fun v => Finset.univ.filter (fun w => v ≠ w ∧ D.Adj v w)
  have hIO_sum : ∀ v : V, 5 ≤ (I v).card + (O v).card := by
    intro v
    let G := SimpleGraph.fromRel D.Adj
    have hN : 5 ≤ (G.neighborFinset v).card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
      exact hdeg v
    have hsub : G.neighborFinset v ⊆ I v ∪ O v := by
      intro w hw
      have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
      simp only [G, SimpleGraph.fromRel_adj] at hadj
      simp only [I, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hadj with ⟨hvw, h1 | h2⟩
      · exact Or.inr ⟨hvw, h1⟩
      · exact Or.inl ⟨Ne.symm hvw, h2⟩
    have hle1 := Finset.card_le_card hsub
    have hle2 := Finset.card_union_le (I v) (O v)
    omega
  have hdeg3 : ∀ v : V, 3 ≤ (I v).card ∨ 3 ≤ (O v).card := by
    intro v
    have := hIO_sum v
    omega
  -- If `c → b` (`c ≠ b`) and `3 ≤ |I b|`, then `O c ⊆ {b}`.
  have hO_sub : ∀ c b : V, c ≠ b → D.Adj c b → 3 ≤ (I b).card → ∀ d ∈ O c, d = b := by
    intro c b hcb hadj_cb hIb d hdO
    by_contra hdb
    have hd_spec := (Finset.mem_filter.mp hdO).2
    have hex_a : ∃ a ∈ I b, a ≠ c ∧ a ≠ d := by
      by_contra hnone
      have hsub : I b ⊆ ({c, d} : Finset V) := by
        intro a ha
        by_contra hcd
        exact hnone ⟨a, ha, fun hac => hcd (by simp [hac]), fun had => hcd (by simp [had])⟩
      have hle := Finset.card_le_card hsub
      have h2 : ({c, d} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨a, haI, hac, had⟩ := hex_a
    have ha_spec := (Finset.mem_filter.mp haI).2
    exact hno ⟨a, b, c, d, ha_spec.1, hac, had, hcb.symm, Ne.symm hdb, hd_spec.1,
      ha_spec.2, hadj_cb, hd_spec.2⟩
  -- Symmetrically, if `c → b` (`c ≠ b`) and `3 ≤ |O c|`, then `I b ⊆ {c}`.
  have hI_sub : ∀ c b : V, c ≠ b → D.Adj c b → 3 ≤ (O c).card → ∀ a ∈ I b, a = c := by
    intro c b hcb hadj_cb hOc a haI
    by_contra hac
    have ha_spec := (Finset.mem_filter.mp haI).2
    have hex_d : ∃ d ∈ O c, d ≠ b ∧ d ≠ a := by
      by_contra hnone
      have hsub : O c ⊆ ({b, a} : Finset V) := by
        intro d hd
        by_contra hba
        exact hnone ⟨d, hd, fun hdb => hba (by simp [hdb]), fun hda => hba (by simp [hda])⟩
      have hle := Finset.card_le_card hsub
      have h2 : ({b, a} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨d, hdO, hdb, hda⟩ := hex_d
    have hd_spec := (Finset.mem_filter.mp hdO).2
    exact hno ⟨a, b, c, d, ha_spec.1, hac, Ne.symm hda, hcb.symm, Ne.symm hdb, hd_spec.1,
      ha_spec.2, hadj_cb, hd_spec.2⟩
  -- Step 1: Show `A = {v : 3 ≤ |I v|}` is empty via handshaking.
  let A : Finset V := Finset.univ.filter (fun v => 3 ≤ (I v).card)
  have hA_in : ∀ b ∈ A, ∀ c ∈ I b, c ∈ A := by
    intro b hbA c hcI
    have hIb : 3 ≤ (I b).card := (Finset.mem_filter.mp hbA).2
    have hc_spec := (Finset.mem_filter.mp hcI).2
    have hOc_le : (O c).card ≤ 1 := by
      have hsub : O c ⊆ ({b} : Finset V) := by
        intro d hd
        exact Finset.mem_singleton.mpr (hO_sub c b hc_spec.1 hc_spec.2 hIb d hd)
      have := Finset.card_le_card hsub
      simpa using this
    rcases hdeg3 c with hIc | hOc
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hIc⟩
    · omega
  have hA_indeg : ∀ b ∈ A, 3 ≤ (A.filter (fun c => c ≠ b ∧ D.Adj c b)).card := by
    intro b hbA
    have hIb : 3 ≤ (I b).card := (Finset.mem_filter.mp hbA).2
    have hsub : I b ⊆ A.filter (fun c => c ≠ b ∧ D.Adj c b) := by
      intro c hcI
      exact Finset.mem_filter.mpr ⟨hA_in b hbA c hcI, (Finset.mem_filter.mp hcI).2⟩
    exact le_trans hIb (Finset.card_le_card hsub)
  have hA_outdeg : ∀ c ∈ A, (A.filter (fun b => c ≠ b ∧ D.Adj c b)).card ≤ 1 := by
    intro c _
    by_cases hex : (A.filter (fun b => c ≠ b ∧ D.Adj c b)).Nonempty
    · obtain ⟨b0, hb0⟩ := hex
      have hb0A := (Finset.mem_filter.mp hb0).1
      have hb0_spec := (Finset.mem_filter.mp hb0).2
      have hIb0 : 3 ≤ (I b0).card := (Finset.mem_filter.mp hb0A).2
      have hsub : A.filter (fun b => c ≠ b ∧ D.Adj c b) ⊆ ({b0} : Finset V) := by
        intro b hb
        have hb_spec := (Finset.mem_filter.mp hb).2
        have hbO : b ∈ O c := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_spec⟩
        exact Finset.mem_singleton.mpr (hO_sub c b0 hb0_spec.1 hb0_spec.2 hIb0 b hbO)
      have := Finset.card_le_card hsub
      simpa using this
    · rw [Finset.not_nonempty_iff_eq_empty.mp hex]
      simp
  have hA_handshake :
      ∑ b ∈ A, (A.filter (fun c => c ≠ b ∧ D.Adj c b)).card =
      ∑ c ∈ A, (A.filter (fun b => c ≠ b ∧ D.Adj c b)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hA_ge : A.card * 3 ≤ ∑ b ∈ A, (A.filter (fun c => c ≠ b ∧ D.Adj c b)).card := by
    simpa [smul_eq_mul] using
      Finset.card_nsmul_le_sum A (fun b => (A.filter (fun c => c ≠ b ∧ D.Adj c b)).card) 3 hA_indeg
  have hA_le : ∑ c ∈ A, (A.filter (fun b => c ≠ b ∧ D.Adj c b)).card ≤ A.card * 1 := by
    simpa [smul_eq_mul] using
      Finset.sum_le_card_nsmul A (fun c => (A.filter (fun b => c ≠ b ∧ D.Adj c b)).card) 1 hA_outdeg
  have hA_zero : A.card = 0 := by omega
  -- Step 2: Every vertex has `3 ≤ |O v|`, hence `|I v| ≤ 1`, contradicting handshaking on `V`.
  have hall_O : ∀ v : V, 3 ≤ (O v).card := by
    intro v
    rcases hdeg3 v with hIv | hOv
    · have hvA : v ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hIv⟩
      have hpos := Finset.card_pos.mpr ⟨v, hvA⟩
      omega
    · exact hOv
  have hall_I : ∀ b : V, (I b).card ≤ 1 := by
    intro b
    by_cases hex : (I b).Nonempty
    · obtain ⟨c0, hc0⟩ := hex
      have hc0_spec := (Finset.mem_filter.mp hc0).2
      have hsub : I b ⊆ ({c0} : Finset V) := by
        intro a ha
        exact Finset.mem_singleton.mpr (hI_sub c0 b hc0_spec.1 hc0_spec.2 (hall_O c0) a ha)
      have := Finset.card_le_card hsub
      simpa using this
    · rw [Finset.not_nonempty_iff_eq_empty.mp hex]
      simp
  have hV_handshake :
      ∑ c : V, (O c).card = ∑ b : V, (I b).card := by
    simp only [O, I, Finset.card_filter]
    exact Finset.sum_comm
  have hV_ge : (Finset.univ : Finset V).card * 3 ≤ ∑ c : V, (O c).card := by
    simpa [smul_eq_mul] using
      Finset.card_nsmul_le_sum (Finset.univ : Finset V) (fun c => (O c).card) 3 (fun c _ => hall_O c)
  have hV_le : ∑ b : V, (I b).card ≤ (Finset.univ : Finset V).card * 1 := by
    simpa [smul_eq_mul] using
      Finset.sum_le_card_nsmul (Finset.univ : Finset V) (fun b => (I b).card) 1 (fun b _ => hall_I b)
  have hV_pos : 0 < (Finset.univ : Finset V).card := by
    obtain ⟨v0⟩ := hne
    exact Finset.card_pos.mpr ⟨v0, Finset.mem_univ v0⟩
  omega

/-! ### Part 3: Forward-forward-back `P_4` (`a → b → c ← d`) -/

/-- Every finite digraph with chromatic number at least `6` contains four pairwise distinct
vertices `a, b, c, d` satisfying `a → b → c ← d`. -/
private theorem exists_ffb_p4 {V : Type} [Fintype V] (D : Digraph V)
    (hχ : ((6 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      D.Adj a b ∧ D.Adj b c ∧ D.Adj d c := by
  classical
  by_contra hno
  let G := SimpleGraph.fromRel D.Adj
  let I : V → Finset V := fun v => Finset.univ.filter (fun u => u ≠ v ∧ D.Adj u v)
  -- Key lemma 1: if `b → c` (`b ≠ c`) and `3 ≤ |I c|`, then `I b ⊆ {c}` (so `|I b| ≤ 1`).
  have hA_in_le : ∀ b c : V, b ≠ c → D.Adj b c → 3 ≤ (I c).card → (I b).card ≤ 1 := by
    intro b c hbc hadj_bc hIc
    have hsub : I b ⊆ ({c} : Finset V) := by
      intro a haI
      apply Finset.mem_singleton.mpr
      by_contra hac
      have ha_spec := (Finset.mem_filter.mp haI).2
      have hex_d : ∃ d ∈ I c, d ≠ a ∧ d ≠ b := by
        by_contra hnone
        have hs : I c ⊆ ({a, b} : Finset V) := by
          intro d hd
          by_contra hab
          exact hnone ⟨d, hd, fun hda => hab (by simp [hda]), fun hdb => hab (by simp [hdb])⟩
        have hle := Finset.card_le_card hs
        have h2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨d, hdI, hda, hdb⟩ := hex_d
      have hd_spec := (Finset.mem_filter.mp hdI).2
      exact hno ⟨a, b, c, d, ha_spec.1, hac, Ne.symm hda, hbc, Ne.symm hdb, Ne.symm hd_spec.1,
        ha_spec.2, hadj_bc, hd_spec.2⟩
    have := Finset.card_le_card hsub
    simpa using this
  -- Key lemma 2: if `b → c` (`b ≠ c`) and `|I c| = 2`, then `∃ w ∈ I c, w ≠ b ∧ I b ⊆ {c, w}`.
  have hB_in_sub : ∀ b c : V, b ≠ c → D.Adj b c → (I c).card = 2 →
      ∃ w ∈ I c, w ≠ b ∧ I b ⊆ ({c, w} : Finset V) := by
    intro b c hbc hadj_bc hIc
    have hbIc : b ∈ I c := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbc, hadj_bc⟩
    have hex_w : ∃ w ∈ I c, w ≠ b := by
      by_contra hnone
      have hs : I c ⊆ ({b} : Finset V) := by
        intro w hw
        apply Finset.mem_singleton.mpr
        by_contra hwb
        exact hnone ⟨w, hw, hwb⟩
      have hle := Finset.card_le_card hs
      simp at hle
      omega
    obtain ⟨w, hwI, hwb⟩ := hex_w
    have hw_spec := (Finset.mem_filter.mp hwI).2
    refine ⟨w, hwI, hwb, ?_⟩
    intro a haI
    by_contra haw
    have hac : a ≠ c := fun h => haw (by simp [h])
    have haw' : a ≠ w := fun h => haw (by simp [h])
    have ha_spec := (Finset.mem_filter.mp haI).2
    exact hno ⟨a, b, c, w, ha_spec.1, hac, haw', hbc, Ne.symm hwb, Ne.symm hw_spec.1,
      ha_spec.2, hadj_bc, hw_spec.2⟩
  -- Partition `V` by in-degree.
  let C : Finset V := Finset.univ.filter (fun v => (I v).card ≤ 1)
  let B : Finset V := Finset.univ.filter (fun v => (I v).card = 2)
  let A : Finset V := Finset.univ.filter (fun v => 3 ≤ (I v).card)
  let C1 : Finset V := C.filter (fun v => (I v ∩ C).Nonempty)
  let C0 : Finset V := C.filter (fun v => ¬ (I v ∩ C).Nonempty)
  let Bedge : Finset V := B.filter (fun x => (I x ∩ B).Nonempty)
  let Biso : Finset V := B.filter (fun x => ¬ (I x ∩ B).Nonempty)
  -- Every arc inside `B` is bidirectional.
  have hB_bidir : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → D.Adj x y → D.Adj y x := by
    intro x hxB y hyB hxy hadj_xy
    have hIx : (I x).card = 2 := (Finset.mem_filter.mp hxB).2
    have hIy : (I y).card = 2 := (Finset.mem_filter.mp hyB).2
    obtain ⟨w, hwIy, _, hsub⟩ := hB_in_sub x y hxy hadj_xy hIy
    have hwy : w ≠ y := (Finset.mem_filter.mp hwIy).2.1
    have hcard_pair : ({y, w} : Finset V).card = 2 := Finset.card_pair hwy.symm
    have heq : I x = ({y, w} : Finset V) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hyIx : y ∈ I x := by rw [heq]; simp
    exact (Finset.mem_filter.mp hyIx).2.2
  -- Every vertex in `Bedge` has at most `2` undirected neighbors in `Bedge`.
  have hBedge_deg : ∀ x ∈ Bedge, (Bedge.filter (fun y => G.Adj x y)).card ≤ 2 := by
    intro x hxBe
    have hxB : x ∈ B := (Finset.mem_filter.mp hxBe).1
    have hIx : (I x).card = 2 := (Finset.mem_filter.mp hxB).2
    have hsub : Bedge.filter (fun y => G.Adj x y) ⊆ I x := by
      intro y hy
      have hyBe := (Finset.mem_filter.mp hy).1
      have hyB : y ∈ B := (Finset.mem_filter.mp hyBe).1
      have hadj : G.Adj x y := (Finset.mem_filter.mp hy).2
      simp only [G, SimpleGraph.fromRel_adj] at hadj
      rcases hadj with ⟨hxy, h1 | h2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.symm, hB_bidir x hxB y hyB hxy h1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.symm, h2⟩
    exact le_trans (Finset.card_le_card hsub) (le_of_eq hIx)
  -- `Bedge` admits a proper `3`-coloring.
  have hcB_ex : ∃ cB : V → Fin 3, ∀ u ∈ Bedge, ∀ w ∈ Bedge, G.Adj u w → cB u ≠ cB w := by
    apply coloring_on_of_degen G 2 Bedge
    intro S hSB hSne
    obtain ⟨v, hv⟩ := hSne
    refine ⟨v, hv, ?_⟩
    calc (S.filter (fun w => G.Adj v w)).card
        ≤ (Bedge.filter (fun w => G.Adj v w)).card :=
          Finset.card_le_card (fun w hw =>
            Finset.mem_filter.mpr ⟨hSB (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
      _ ≤ 2 := hBedge_deg v (hSB hv)
  obtain ⟨cB, hcB⟩ := hcB_ex
  -- `C1` has max in-degree `≤ 1`, so `C1` admits a proper `3`-coloring.
  have hcC1_ex : ∃ cC1 : V → Fin 3, ∀ u ∈ C1, ∀ w ∈ C1, G.Adj u w → cC1 u ≠ cC1 w := by
    have hin : ∀ v ∈ C1, (C1.filter (fun u => u ≠ v ∧ D.Adj u v)).card ≤ 1 := by
      intro v hv
      have hvC : v ∈ C := (Finset.mem_filter.mp hv).1
      have hIv : (I v).card ≤ 1 := (Finset.mem_filter.mp hvC).2
      have hsub : C1.filter (fun u => u ≠ v ∧ D.Adj u v) ⊆ I v := by
        intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
      exact le_trans (Finset.card_le_card hsub) hIv
    exact coloring_on_of_indeg_le D.Adj 1 C1 hin
  obtain ⟨cC1, hcC1⟩ := hcC1_ex
  -- No undirected edges between `Bedge` and `C1`.
  have hno_Bedge_C1 : ∀ x ∈ Bedge, ∀ v ∈ C1, ¬ G.Adj x v := by
    intro x hxBe v hvC1 hadj
    have hxB : x ∈ B := (Finset.mem_filter.mp hxBe).1
    have hIx : (I x).card = 2 := (Finset.mem_filter.mp hxB).2
    have hvC : v ∈ C := (Finset.mem_filter.mp hvC1).1
    have hIv : (I v).card ≤ 1 := (Finset.mem_filter.mp hvC).2
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hvC1).2
    have huIv : u ∈ I v := (Finset.mem_inter.mp hu).1
    have huC : u ∈ C := (Finset.mem_inter.mp hu).2
    have hIu : (I u).card ≤ 1 := (Finset.mem_filter.mp huC).2
    have hu_spec := (Finset.mem_filter.mp huIv).2
    simp only [G, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨hxv, h1 | h2⟩
    · have hxIv : x ∈ I v := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, h1⟩
      have hxu : x ≠ u := fun h => by rw [h] at hIx; omega
      have hsub : ({x, u} : Finset V) ⊆ I v := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hxIv
        · exact huIv
      have h2c : ({x, u} : Finset V).card = 2 := Finset.card_pair hxu
      have hle := Finset.card_le_card hsub
      omega
    · obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hxBe).2
      have hyIx : y ∈ I x := (Finset.mem_inter.mp hy).1
      have hyB : y ∈ B := (Finset.mem_inter.mp hy).2
      have hIy : (I y).card = 2 := (Finset.mem_filter.mp hyB).2
      have hy_spec := (Finset.mem_filter.mp hyIx).2
      have hux : u ≠ x := fun h => by rw [h] at hIu; omega
      have huy : u ≠ y := fun h => by rw [h] at hIu; omega
      have hvy : v ≠ y := fun h => by rw [h] at hIv; omega
      exact hno ⟨u, v, x, y, hu_spec.1, hux, huy, hxv.symm, hvy, hy_spec.1.symm,
        hu_spec.2, h2, hy_spec.2⟩
  -- `C0` is independent.
  have hC0_indep : ∀ u ∈ C0, ∀ v ∈ C0, ¬ G.Adj u v := by
    intro u huC0 v hvC0 hadj
    have huC : u ∈ C := (Finset.mem_filter.mp huC0).1
    have hvC : v ∈ C := (Finset.mem_filter.mp hvC0).1
    simp only [G, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨huv, h1 | h2⟩
    · exact (Finset.mem_filter.mp hvC0).2
        ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv, h1⟩, huC⟩⟩
    · exact (Finset.mem_filter.mp huC0).2
        ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.symm, h2⟩, hvC⟩⟩
  -- `A ∪ Biso` is independent.
  have hAB_indep : ∀ u ∈ A ∪ Biso, ∀ v ∈ A ∪ Biso, ¬ G.Adj u v := by
    have hno_arc : ∀ u ∈ A ∪ Biso, ∀ v ∈ A ∪ Biso, u ≠ v → ¬ D.Adj u v := by
      intro u hu v hv huv hadj_uv
      have hIu_ge : 2 ≤ (I u).card := by
        rcases Finset.mem_union.mp hu with huA | huBi
        · have := (Finset.mem_filter.mp huA).2; omega
        · have := (Finset.mem_filter.mp (Finset.mem_filter.mp huBi).1).2; omega
      rcases Finset.mem_union.mp hv with hvA | hvBi
      · have hIv : 3 ≤ (I v).card := (Finset.mem_filter.mp hvA).2
        have hIu_le := hA_in_le u v huv hadj_uv hIv
        omega
      · have hvB : v ∈ B := (Finset.mem_filter.mp hvBi).1
        have hIv : (I v).card = 2 := (Finset.mem_filter.mp hvB).2
        rcases Finset.mem_union.mp hu with huA | huBi
        · have hIu : 3 ≤ (I u).card := (Finset.mem_filter.mp huA).2
          obtain ⟨w, _, _, hsub⟩ := hB_in_sub u v huv hadj_uv hIv
          have hle := Finset.card_le_card hsub
          have h2 : ({v, w} : Finset V).card ≤ 2 := Finset.card_le_two
          omega
        · have huB : u ∈ B := (Finset.mem_filter.mp huBi).1
          exact (Finset.mem_filter.mp hvBi).2
            ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv, hadj_uv⟩, huB⟩⟩
    intro u hu v hv hadj
    simp only [G, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨huv, h1 | h2⟩
    · exact hno_arc u hu v hv huv h1
    · exact hno_arc v hv u hu huv.symm h2
  -- Combine into a proper `5`-coloring of `G`.
  let col : V → Fin 5 := fun v =>
    if v ∈ Bedge then ⟨(cB v).val, by omega⟩
    else if v ∈ C1 then ⟨(cC1 v).val, by omega⟩
    else if v ∈ C0 then ⟨3, by omega⟩
    else ⟨4, by omega⟩
  have hcol_valid : ∀ {u v : V}, G.Adj u v → col u ≠ col v := by
    intro u v hadj
    have hdisj_BC1 : ∀ x, x ∈ Bedge → x ∉ C1 := by
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
      omega
    have hmem_rest : ∀ x, x ∉ Bedge → x ∉ C1 → x ∉ C0 → x ∈ A ∪ Biso := by
      intro x hxBe hxC1 hxC0
      by_cases h1 : (I x).card ≤ 1
      · have hxC : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩
        by_cases hne : (I x ∩ C).Nonempty
        · exact absurd (Finset.mem_filter.mpr ⟨hxC, hne⟩) hxC1
        · exact absurd (Finset.mem_filter.mpr ⟨hxC, hne⟩) hxC0
      · by_cases h2 : (I x).card = 2
        · have hxB : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2⟩
          by_cases hne : (I x ∩ B).Nonempty
          · exact absurd (Finset.mem_filter.mpr ⟨hxB, hne⟩) hxBe
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxB, hne⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩)
    by_cases huBe : u ∈ Bedge
    · by_cases hvBe : v ∈ Bedge
      · simp only [col, if_pos huBe, if_pos hvBe]
        intro h
        exact hcB u huBe v hvBe hadj (Fin.ext (by simpa using congrArg Fin.val h))
      · by_cases hvC1 : v ∈ C1
        · exact absurd hadj (hno_Bedge_C1 u huBe v hvC1)
        · by_cases hvC0 : v ∈ C0
          · simp only [col, if_pos huBe, if_neg hvBe, if_neg hvC1, if_pos hvC0]
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          · simp only [col, if_pos huBe, if_neg hvBe, if_neg hvC1, if_neg hvC0]
            intro h; have := congrArg Fin.val h; dsimp at this; omega
    · by_cases huC1 : u ∈ C1
      · by_cases hvBe : v ∈ Bedge
        · exact absurd hadj.symm (hno_Bedge_C1 v hvBe u huC1)
        · by_cases hvC1 : v ∈ C1
          · simp only [col, if_neg huBe, if_pos huC1, if_neg hvBe, if_pos hvC1]
            intro h
            exact hcC1 u huC1 v hvC1 hadj (Fin.ext (by simpa using congrArg Fin.val h))
          · by_cases hvC0 : v ∈ C0
            · simp only [col, if_neg huBe, if_pos huC1, if_neg hvBe, if_neg hvC1, if_pos hvC0]
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            · simp only [col, if_neg huBe, if_pos huC1, if_neg hvBe, if_neg hvC1, if_neg hvC0]
              intro h; have := congrArg Fin.val h; dsimp at this; omega
      · by_cases huC0 : u ∈ C0
        · by_cases hvBe : v ∈ Bedge
          · simp only [col, if_neg huBe, if_neg huC1, if_pos huC0, if_pos hvBe]
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          · by_cases hvC1 : v ∈ C1
            · simp only [col, if_neg huBe, if_neg huC1, if_pos huC0, if_neg hvBe, if_pos hvC1]
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            · by_cases hvC0 : v ∈ C0
              · exact absurd hadj (hC0_indep u huC0 v hvC0)
              · simp only [col, if_neg huBe, if_neg huC1, if_pos huC0, if_neg hvBe, if_neg hvC1,
                  if_neg hvC0]
                intro h; have := congrArg Fin.val h; dsimp at this; omega
        · have huAB := hmem_rest u huBe huC1 huC0
          by_cases hvBe : v ∈ Bedge
          · simp only [col, if_neg huBe, if_neg huC1, if_neg huC0, if_pos hvBe]
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          · by_cases hvC1 : v ∈ C1
            · simp only [col, if_neg huBe, if_neg huC1, if_neg huC0, if_neg hvBe, if_pos hvC1]
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            · by_cases hvC0 : v ∈ C0
              · simp only [col, if_neg huBe, if_neg huC1, if_neg huC0, if_neg hvBe, if_neg hvC1,
                  if_pos hvC0]
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              · exact absurd hadj (hAB_indep u huAB v (hmem_rest v hvBe hvC1 hvC0))
  have hcolG : G.Colorable 5 := ⟨SimpleGraph.Coloring.mk col (fun {u v} hadj => hcol_valid hadj)⟩
  have hle : ((6 : ℕ) : ℕ∞) ≤ ((5 : ℕ) : ℕ∞) := le_trans hχ hcolG.chromaticNumber_le
  have hnat : 6 ≤ 5 := by exact_mod_cast hle
  omega

/-- Reversed version of `exists_ffb_p4`: every finite digraph with chromatic number at least `6`
contains four pairwise distinct vertices `a, b, c, d` satisfying `b → a`, `c → b`, `c → d`. -/
private theorem exists_bbf_p4 {V : Type} [Fintype V] (D : Digraph V)
    (hχ : ((6 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      D.Adj b a ∧ D.Adj c b ∧ D.Adj c d := by
  let Drev : Digraph V := ⟨fun u v => D.Adj v u⟩
  have hGeq : SimpleGraph.fromRel Drev.Adj = SimpleGraph.fromRel D.Adj := by
    ext u v
    simp only [Drev, SimpleGraph.fromRel_adj]
    tauto
  have hχrev : ((6 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel Drev.Adj).chromaticNumber := by
    rwa [hGeq]
  exact exists_ffb_p4 Drev hχrev

/-! ### Part 4: Classification of non-star oriented trees on `Fin 4` -/

/-- Any non-star oriented tree on `Fin 4` has underlying path `x0 — x1 — x2 — x3`. -/
private lemma orientedTree_fin4_path {T : Digraph (Fin 4)}
    (hT : IsOrientedTree T)
    (hns : ¬ (∃ r : Fin 4, ∀ x : Fin 4, x ≠ r → T.Adj r x ∨ T.Adj x r)) :
    ∃ x0 x1 x2 x3 : Fin 4,
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      (SimpleGraph.fromRel T.Adj).Adj x0 x1 ∧
      (SimpleGraph.fromRel T.Adj).Adj x1 x2 ∧
      (SimpleGraph.fromRel T.Adj).Adj x2 x3 := by
  let GT := SimpleGraph.fromRel T.Adj
  -- Vertex `0` is not a star center, so there is `c ≠ 0` not adjacent to `0`.
  have hnot0 : ∃ c : Fin 4, c ≠ 0 ∧ ¬ GT.Adj 0 c := by
    by_contra hall
    apply hns
    refine ⟨0, fun x hx => ?_⟩
    have hadj : GT.Adj 0 x := by
      by_contra hna
      exact hall ⟨x, hx, hna⟩
    exact hadj.2
  obtain ⟨c, hc0, hna0c⟩ := hnot0
  obtain ⟨p, hp, -⟩ := hT.2.existsUnique_path 0 c
  cases p with
  | nil => exact absurd rfl hc0
  | @cons _ u _ h1 p1 =>
    cases p1 with
    | nil => exact absurd h1 hna0c
    | @cons _ w _ h2 p2 =>
      cases p2 with
      | nil =>
        -- Path `0 — u — c` of length `2`. All three are distinct.
        have hnd : ([0, u, c] : List (Fin 4)).Nodup := by simpa using hp.support_nodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hnd
        rcases hnd with ⟨⟨h0u, h0c⟩, huc⟩
        -- Pick the fourth vertex `d ∉ {0, u, c}`.
        have hex_d : ∃ d : Fin 4, d ≠ 0 ∧ d ≠ u ∧ d ≠ c := by
          by_contra hnone
          have hsub : (Finset.univ : Finset (Fin 4)) ⊆ ({0, u, c} : Finset (Fin 4)) := by
            intro d _
            by_contra hdm
            exact hnone ⟨d, fun h => hdm (by simp [h]), fun h => hdm (by simp [h]),
              fun h => hdm (by simp [h])⟩
          have h1c := Finset.card_le_card hsub
          have h2c : ({0, u, c} : Finset (Fin 4)).card ≤ 3 := Finset.card_le_three
          simp at h1c
          omega
        obtain ⟨d, hd0, hdu, hdc⟩ := hex_d
        -- Take the unique path from `d` to `u`; its first step gives a neighbor `z` of `d`.
        obtain ⟨q, -, -⟩ := hT.2.existsUnique_path d u
        cases q with
        | nil => exact absurd rfl hdu
        | @cons _ z _ hdz _ =>
          have hzd : z ≠ d := (GT.ne_of_adj hdz).symm
          -- Every vertex of `Fin 4` is one of `0, u, c, d`.
          have hcover : ∀ x : Fin 4, x = 0 ∨ x = u ∨ x = c ∨ x = d := by
            intro x
            have hcard4 : ({0, u, c, d} : Finset (Fin 4)).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [h0u, h0c, hd0.symm]),
                Finset.card_insert_of_notMem (by simp [huc, hdu.symm]),
                Finset.card_insert_of_notMem (by simp [hdc.symm]), Finset.card_singleton]
            have huniv : ({0, u, c, d} : Finset (Fin 4)) = Finset.univ :=
              Finset.eq_univ_of_card _ (by simpa using hcard4)
            have hx : x ∈ ({0, u, c, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ x
            simpa using hx
          rcases hcover z with hz | hz | hz | hz
          · rw [hz] at hdz
            exact ⟨d, 0, u, c, hd0, hdu, hdc, h0u, h0c, huc, hdz, h1, h2⟩
          · exfalso
            rw [hz] at hdz
            apply hns
            refine ⟨u, fun x hxu => ?_⟩
            rcases hcover x with rfl | rfl | rfl | rfl
            · exact h1.symm.2
            · exact absurd rfl hxu
            · exact h2.2
            · exact hdz.symm.2
          · rw [hz] at hdz
            exact ⟨0, u, c, d, h0u, h0c, hd0.symm, huc, hdu.symm, hdc.symm, h1, h2, hdz.symm⟩
          · exact absurd hz hzd
      | @cons _ z _ h3 p3 =>
        cases p3 with
        | nil =>
          -- Path `0 — u — w — c` of length `3`.
          have hnd : ([0, u, w, c] : List (Fin 4)).Nodup := by simpa using hp.support_nodup
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true] at hnd
          rcases hnd with ⟨⟨h0u, h0w, h0c⟩, ⟨huw, huc⟩, hwc⟩
          exact ⟨0, u, w, c, h0u, h0w, h0c, huw, huc, hwc, h1, h2, h3⟩
        | @cons _ _ _ _ p4 =>
          -- Length `≥ 4` gives at least `5` distinct vertices in `Fin 4`, impossible.
          have hnd := hp.support_nodup
          have hle := hnd.length_le_card
          simp only [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_cons,
            Fintype.card_fin] at hle
          omega

/-- Helper to build `ContainsSubdigraph D T` from an explicit `4`-tuple matching the `3` arcs
of a `P_4` tree `T`. -/
private lemma embed_fin4 {V : Type} (D : Digraph V) (T : Digraph (Fin 4))
    (x0 x1 x2 x3 : Fin 4)
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx03 : x0 ≠ x3)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3)
    (y0 y1 y2 y3 : V)
    (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy03 : y0 ≠ y3)
    (hy12 : y1 ≠ y2) (hy13 : y1 ≠ y3) (hy23 : y2 ≠ y3)
    (harcs : ∀ a b : Fin 4, T.Adj a b →
      (a = x0 ∧ b = x1 ∧ D.Adj y0 y1) ∨
      (a = x1 ∧ b = x0 ∧ D.Adj y1 y0) ∨
      (a = x1 ∧ b = x2 ∧ D.Adj y1 y2) ∨
      (a = x2 ∧ b = x1 ∧ D.Adj y2 y1) ∨
      (a = x2 ∧ b = x3 ∧ D.Adj y2 y3) ∨
      (a = x3 ∧ b = x2 ∧ D.Adj y3 y2)) :
    ContainsSubdigraph D T := by
  have hcover : ∀ x : Fin 4, x = x0 ∨ x = x1 ∨ x = x2 ∨ x = x3 := by
    intro x
    have hcard4 : ({x0, x1, x2, x3} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hx01, hx02, hx03]),
        Finset.card_insert_of_notMem (by simp [hx12, hx13]),
        Finset.card_insert_of_notMem (by simp [hx23]), Finset.card_singleton]
    have huniv : ({x0, x1, x2, x3} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard4)
    have hx : x ∈ ({x0, x1, x2, x3} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ x
    simpa using hx
  let f : Fin 4 → V := fun x =>
    if x = x0 then y0 else if x = x1 then y1 else if x = x2 then y2 else y3
  have hf0 : f x0 = y0 := by simp [f]
  have hf1 : f x1 = y1 := by simp [f, hx01.symm]
  have hf2 : f x2 = y2 := by simp [f, hx02.symm, hx12.symm]
  have hf3 : f x3 = y3 := by simp [f, hx03.symm, hx13.symm, hx23.symm]
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    rcases hcover a with rfl | rfl | rfl | rfl <;>
    rcases hcover b with rfl | rfl | rfl | rfl
    all_goals simp only [hf0, hf1, hf2, hf3] at hab
    all_goals first | rfl | exact absurd hab hy01 | exact absurd hab hy02 | exact absurd hab hy03 |
      exact absurd hab hy12 | exact absurd hab hy13 | exact absurd hab hy23 |
      exact absurd hab hy01.symm | exact absurd hab hy02.symm | exact absurd hab hy03.symm |
      exact absurd hab hy12.symm | exact absurd hab hy13.symm | exact absurd hab hy23.symm
  · intro a b hab
    rcases harcs a b hab with
      ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
      ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
    · rwa [hf0, hf1]
    · rwa [hf1, hf0]
    · rwa [hf1, hf2]
    · rwa [hf2, hf1]
    · rwa [hf2, hf3]
    · rwa [hf3, hf2]

end OrientedP4

/-- Main theorem proving `OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R1.H1`. -/
theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R1.H1 := by
  intro V _ D hχ hdeg T hT hns hnp
  open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs SimpleGraph in
  have hne : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    have hcol : (SimpleGraph.fromRel D.Adj).Colorable 0 :=
      ⟨SimpleGraph.Coloring.mk isEmptyElim (fun {u} => isEmptyElim u)⟩
    have hle : ((6 : ℕ) : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) := le_trans hχ hcol.chromaticNumber_le
    have hnat : 6 ≤ 0 := by exact_mod_cast hle
    omega
  obtain ⟨x0, x1, x2, x3, hx01, hx02, hx03, hx12, hx13, hx23, h01, h12, h23⟩ :=
    OrientedP4.orientedTree_fin4_path hT hns
  let GT := SimpleGraph.fromRel T.Adj
  -- No chords exist in the tree `GT`.
  have hno02 : ¬ GT.Adj x0 x2 := by
    intro h02
    let p1 : GT.Walk x0 x2 := Walk.cons h02 Walk.nil
    let p2 : GT.Walk x0 x2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
    have hp1 : p1.IsPath := by rw [Walk.isPath_def]; simp [p1, hx02]
    have hp2 : p2.IsPath := by rw [Walk.isPath_def]; simp [p2, hx01, hx02, hx12]
    obtain ⟨p, -, huniq⟩ := hT.2.existsUnique_path x0 x2
    have hlen := congrArg Walk.length ((huniq p1 hp1).trans (huniq p2 hp2).symm)
    simp [p1, p2] at hlen
  have hno13 : ¬ GT.Adj x1 x3 := by
    intro h13
    let p1 : GT.Walk x1 x3 := Walk.cons h13 Walk.nil
    let p2 : GT.Walk x1 x3 := Walk.cons h12 (Walk.cons h23 Walk.nil)
    have hp1 : p1.IsPath := by rw [Walk.isPath_def]; simp [p1, hx13]
    have hp2 : p2.IsPath := by rw [Walk.isPath_def]; simp [p2, hx12, hx13, hx23]
    obtain ⟨p, -, huniq⟩ := hT.2.existsUnique_path x1 x3
    have hlen := congrArg Walk.length ((huniq p1 hp1).trans (huniq p2 hp2).symm)
    simp [p1, p2] at hlen
  have hno03 : ¬ GT.Adj x0 x3 := by
    intro h03
    let p1 : GT.Walk x0 x3 := Walk.cons h03 Walk.nil
    let p2 : GT.Walk x0 x3 := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))
    have hp1 : p1.IsPath := by rw [Walk.isPath_def]; simp [p1, hx03]
    have hp2 : p2.IsPath := by rw [Walk.isPath_def]; simp [p2, hx01, hx02, hx03, hx12, hx13, hx23]
    obtain ⟨p, -, huniq⟩ := hT.2.existsUnique_path x0 x3
    have hlen := congrArg Walk.length ((huniq p1 hp1).trans (huniq p2 hp2).symm)
    simp [p1, p2] at hlen
  have hcover : ∀ x : Fin 4, x = x0 ∨ x = x1 ∨ x = x2 ∨ x = x3 := by
    intro x
    have hcard4 : ({x0, x1, x2, x3} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hx01, hx02, hx03]),
        Finset.card_insert_of_notMem (by simp [hx12, hx13]),
        Finset.card_insert_of_notMem (by simp [hx23]), Finset.card_singleton]
    have huniv : ({x0, x1, x2, x3} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard4)
    have hx : x ∈ ({x0, x1, x2, x3} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ x
    simpa using hx
  -- Every arc of `T` lies along one of the three path edges.
  have harc_cases : ∀ a b : Fin 4, T.Adj a b →
      (a = x0 ∧ b = x1) ∨ (a = x1 ∧ b = x0) ∨
      (a = x1 ∧ b = x2) ∨ (a = x2 ∧ b = x1) ∨
      (a = x2 ∧ b = x3) ∨ (a = x3 ∧ b = x2) := by
    intro a b hab
    have hne_ab : a ≠ b := by rintro rfl; exact hT.1 a a hab hab
    have hG : GT.Adj a b := ⟨hne_ab, Or.inl hab⟩
    rcases hcover a with rfl | rfl | rfl | rfl <;>
    rcases hcover b with rfl | rfl | rfl | rfl
    · exact absurd rfl hne_ab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd hG hno02
    · exact absurd hG hno03
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd rfl hne_ab
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact absurd hG hno13
    · exact absurd hG.symm hno02
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact absurd rfl hne_ab
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact absurd hG.symm hno03
    · exact absurd hG.symm hno13
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact absurd rfl hne_ab
  have hdir_excl : ∀ u0 u1 u2 u3 : Fin 4,
      u0 ≠ u1 → u0 ≠ u2 → u0 ≠ u3 → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
      (∀ a b : Fin 4, T.Adj a b → (a = u0 ∧ b = u1) ∨ (a = u1 ∧ b = u2) ∨ (a = u2 ∧ b = u3)) →
      False := by
    intro u0 u1 u2 u3 h01' h02' _ h12' h13' h23' hdir
    apply hnp
    intro a b c
    constructor
    · intro hab hac
      rcases hdir a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hdir _ c hac with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      · rfl
      · exact absurd h h01'
      · exact absurd h h02'
      · exact absurd h h01'.symm
      · rfl
      · exact absurd h h12'
      · exact absurd h h02'.symm
      · exact absurd h h12'.symm
      · rfl
    · intro hba hca
      rcases hdir b a hba with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hdir c _ hca with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rfl
      · exact absurd h h12'
      · exact absurd h h13'
      · exact absurd h h12'.symm
      · rfl
      · exact absurd h h23'
      · exact absurd h h13'.symm
      · exact absurd h h23'.symm
      · rfl
  -- Case split on the 8 orientations of the 3 path edges.
  rcases h01.2 with e01 | e10 <;>
  rcases h12.2 with e12 | e21 <;>
  rcases h23.2 with e23 | e32
  · -- Case `(→, →, →)`: directed path, contradicts `hnp`.
    exfalso
    refine hdir_excl x0 x1 x2 x3 hx01 hx02 hx03 hx12 hx13 hx23 (fun a b hab => ?_)
    rcases harc_cases a b hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd e01 (hT.1 _ _ hab)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd e12 (hT.1 _ _ hab)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact absurd e23 (hT.1 _ _ hab)
  · -- Case `(→, →, ←)`: `x0 → x1 → x2 ← x3`, use `exists_ffb_p4`.
    obtain ⟨y0, y1, y2, y3, hy01, hy02, hy03, hy12, hy13, hy23, ha1, ha2, ha3⟩ :=
      OrientedP4.exists_ffb_p4 D hχ
    refine OrientedP4.embed_fin4 D T x0 x1 x2 x3 hx01 hx02 hx03 hx12 hx13 hx23
      y0 y1 y2 y3 hy01 hy02 hy03 hy12 hy13 hy23 ?_
    intro a b hab
    rcases harc_cases a b hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, ha1⟩
    · exact absurd e01 (hT.1 _ _ hab)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha2⟩))
    · exact absurd e12 (hT.1 _ _ hab)
    · exact absurd e32 (hT.1 _ _ hab)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ha3⟩))))
  · -- Case `(→, ←, →)`: `x0 → x1 ← x2 → x3`, use `exists_alt_p4`.
    obtain ⟨y0, y1, y2, y3, hy01, hy02, hy03, hy12, hy13, hy23, ha1, ha2, ha3⟩ :=
      OrientedP4.exists_alt_p4 D hne hdeg
    refine OrientedP4.embed_fin4 D T x0 x1 x2 x3 hx01 hx02 hx03 hx12 hx13 hx23
      y0 y1 y2 y3 hy01 hy02 hy03 hy12 hy13 hy23 ?_
    intro a b hab
    rcases harc_cases a b hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, ha1⟩
    · exact absurd e01 (hT.1 _ _ hab)
    · exact absurd e21 (hT.1 _ _ hab)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha3⟩))))
    · exact absurd e23 (hT.1 _ _ hab)
  · -- Case `(→, ←, ←)`: `x3 → x2 → x1 ← x0`, use `exists_ffb_p4` reversed in vertex order.
    obtain ⟨y3, y2, y1, y0, hy32, hy31, hy30, hy21, hy20, hy10, ha1, ha2, ha3⟩ :=
      OrientedP4.exists_ffb_p4 D hχ
    refine OrientedP4.embed_fin4 D T x0 x1 x2 x3 hx01 hx02 hx03 hx12 hx13 hx23
      y0 y1 y2 y3 hy10.symm hy20.symm hy30.symm hy21.symm hy31.symm hy32.symm ?_
    intro a b hab
    rcases harc_cases a b hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, ha3⟩
    · exact absurd e01 (hT.1 _ _ hab)
    · exact absurd e21 (hT.1 _ _ hab)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha2⟩)))
    · exact absurd e32 (hT.1 _ _ hab)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ha1⟩))))
  · -- Case `(←, →, →)`: `x0 ← x1 → x2 → x3`, use `exists_bbf_p4` reversed in vertex order.
    obtain ⟨y3, y2, y1, y0, hy32, hy31, hy30, hy21, hy20, hy10, ha1, ha2, ha3⟩ :=
      OrientedP4.exists_bbf_p4 D hχ
    refine OrientedP4.embed_fin4 D T x0 x1 x2 x3 hx01 hx02 hx03 hx12 hx13 hx23
      y0 y1 y2 y3 hy10.symm hy20.symm hy30.symm hy21.symm hy31.symm hy32.symm ?_
    intro a b hab
    rcases harc_cases a b hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd e10 (hT.1 _ _ hab)
    · exact Or.inr (Or.inl ⟨rfl, rfl, ha3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha2⟩))
    · exact absurd e12 (hT.1 _ _ hab)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha1⟩))))
    · exact absurd e23 (hT.1 _ _ hab)
  · -- Case `(←, →, ←)`: `x3 → x2 ← x1 → x0`, use `exists_alt_p4` reversed in vertex order.
    obtain ⟨y3, y2, y1, y0, hy32, hy31, hy30, hy21, hy20, hy10, ha1, ha2, ha3⟩ :=
      OrientedP4.exists_alt_p4 D hne hdeg
    refine OrientedP4.embed_fin4 D T x0 x1 x2 x3 hx01 hx02 hx03 hx12 hx13 hx23
      y0 y1 y2 y3 hy10.symm hy20.symm hy30.symm hy21.symm hy31.symm hy32.symm ?_
    intro a b hab
    rcases harc_cases a b hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd e10 (hT.1 _ _ hab)
    · exact Or.inr (Or.inl ⟨rfl, rfl, ha3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha2⟩))
    · exact absurd e12 (hT.1 _ _ hab)
    · exact absurd e32 (hT.1 _ _ hab)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ha1⟩))))
  · -- Case `(←, ←, →)`: `x0 ← x1 ← x2 → x3`, use `exists_bbf_p4`.
    obtain ⟨y0, y1, y2, y3, hy01, hy02, hy03, hy12, hy13, hy23, ha1, ha2, ha3⟩ :=
      OrientedP4.exists_bbf_p4 D hχ
    refine OrientedP4.embed_fin4 D T x0 x1 x2 x3 hx01 hx02 hx03 hx12 hx13 hx23
      y0 y1 y2 y3 hy01 hy02 hy03 hy12 hy13 hy23 ?_
    intro a b hab
    rcases harc_cases a b hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd e10 (hT.1 _ _ hab)
    · exact Or.inr (Or.inl ⟨rfl, rfl, ha1⟩)
    · exact absurd e21 (hT.1 _ _ hab)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha3⟩))))
    · exact absurd e23 (hT.1 _ _ hab)
  · -- Case `(←, ←, ←)`: directed path, contradicts `hnp`.
    exfalso
    refine hdir_excl x3 x2 x1 x0 hx23.symm hx13.symm hx03.symm hx12.symm hx02.symm hx01.symm
      (fun a b hab => ?_)
    rcases harc_cases a b hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd e10 (hT.1 _ _ hab)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact absurd e21 (hT.1 _ _ hab)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd e32 (hT.1 _ _ hab)
    · exact Or.inl ⟨rfl, rfl⟩
