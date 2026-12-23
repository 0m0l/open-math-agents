import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

/-!
# Analytic Reduction `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H4.R1`

Analytically reduces the `n = 12` full-support all-triples `|L_{≥3}| = 16` core
`OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4` (`L.card = 34`, `|L_{≥3}| = 16`,
`∀ b ∈ L, b.card ≤ 3`, `|⋃ L_{≥3}| = 12`, peeled 12-core `M` with `Δ(G_2(M)) ≥ 4`, `¬ Fournier`)
by exporting reusable `Fin 12` Pair-8 + Match-Absorb-Fournier + Deficit-1 machinery (`E19H4H4Pair8`)
and closing 10 of the 21 feasible degree profiles unconditionally inside `main`:

1. **Exact `8`-Pair-Coloring Theorem (`E19H4H4Pair8.pair_color_8_of_card_16`)**:
   - Every linear 3-uniform hypergraph `L₃` on `Fin 12` with `|L₃| = 16` admits an exact proper
     `8`-coloring `c₃ : L₃ → Fin 8` whose color classes each consist of `2` disjoint triples
     (leaving `|U_i| = 6` uncovered points per color and `4` completely fresh colors for `E₂`).
   - Proved via Tutte's perfect-matching theorem (`SimpleGraph.tutte`) on `disjGraph(L₃)`, the
     9-Cross-Pair Lemma (`|A × B| = 9`), and `ω(L₃) ≤ 7`.
2. **Exact Degree-Profile & Handshaking Bounds (`E19H4H4Pair8`)**:
   - Proves `n₁ ≤ 1` (`card_deg3_eq_one_le_one`), `∑_{v ∈ X} d₂(v) ≤ 18 + C(|X|, 2)`
     (`sum_deg2_subset_le`), `n₂ ≤ 3`, `n₁ = 1 → n₂ ≤ 1`, `n₁ = 1 → |H₅| ≤ 4`, and `1 ≤ |H₅| ≤ 6`
     where `H₅ := {v : deg_{L₃}(v) ≤ 3} = {v : 5 ≤ deg_{L₂}(v)}`.
3. **Pair-8 Match-Absorb-Fournier & Deficit-1 (`color_of_pair8_absorb_fournier`,
   `color_of_deficit_one_12`)**:
   - Absorbs pairwise-disjoint matchings `M_0, ..., M_7 ⊆ E₂` into `c₃ : L₃ → Fin 8` and closes the
     residual graph `G'` via `E19Fournier.fournier_edge_coloring` with `C = 4` colors.
   - Exports Deficit-1 Matching + Fournier on `Fin 12` (`∀ v, 3 ≤ deg_{L₃}(v)` and `7`-colorable
     `L₃` → `12`-colorable).
4. **Unconditional Closures inside `main` (10 of 21 feasible profiles)**:
   - Closes all `|H₅| ≤ 2` (`8` profiles, including `(1, 1, 0)`) via pair-counting defect-Hall;
   - Closes `(n₁, n₂, n₃) = (0, 0, 3)` via `4`-color absorption;
   - Closes `(n₁, n₂, n₃) = (0, 3, 0)` via `K₃` triangle absorption on the three `d₂ = 7` vertices.

Splits the surviving `11` feasible degree profiles into three disjoint, non-vacuous sub-leaves:
- `H1`: Uniform `d₂ ≤ 5` high-count core (`∀ v, 3 ≤ deg_{L₃}(v)`, `4 ≤ |H₅| ≤ 6`; profiles
  `(0,0,4), (0,0,5), (0,0,6)`);
- `H2`: Moderate-degree core (`∀ v, 2 ≤ deg_{L₃}(v)`, `1 ≤ n₂ ≤ 2`, `3 ≤ |H₅| ≤ 5`; profiles
  `(0,1,2), (0,1,3), (0,1,4), (0,2,1), (0,2,2)`);
- `H3`: Unique `deg_{L₃}(v) = 1` core (`n₁ = 1`, `n₂ ≤ 1`, `3 ≤ |H₅| ≤ 4`; profiles
  `(1,0,2), (1,0,3), (1,1,1)`).
-/

section

open Finset
open scoped Classical

namespace E19H4H4Pair8

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block

private def L3 (L : Space) : Space := L.filter (fun b => 3 ≤ b.card)
private def E2 (L : Space) : Space := L.filter (fun b => b.card = 2)
private def inc (S : Space) (v : Fin 12) : Space := S.filter (fun b => v ∈ b)
private def deg (S : Space) (v : Fin 12) : ℕ := (inc S v).card
private def H5 (L : Space) : Block := univ.filter (fun v => deg (L3 L) v ≤ 3)

/- ## Section 1: Basic `Fin 12` All-Triples Linear-Space Identities -/

private lemma card_eq_three_of_mem_L3 {L : Space} (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {b : Block} (hb : b ∈ L3 L) : b.card = 3 := by
  have hb' := mem_filter.mp hb
  have := hle3 b hb'.1
  omega

private lemma pair_eq_block_of_lin {K : Space}
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    {i j : Fin 12} (hij : i ≠ j) {a b : Block}
    (ha : a ∈ K) (hb : b ∈ K) (hia : i ∈ a) (hja : j ∈ a) (hib : i ∈ b) (hjb : j ∈ b) :
    a = b := by
  by_contra hne
  have hsub : ({i, j} : Block) ⊆ a ∩ b := by
    intro x hx; rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    calc 2 = ({i, j} : Block).card := (card_pair hij).symm
      _ ≤ (a ∩ b).card := card_le_card hsub
  have := hlin a ha b hb hne
  omega

private lemma deg_K_le_five_of_three {K : Space}
    (h3 : ∀ A ∈ K, A.card = 3)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (v : Fin 12) : deg K v ≤ 5 := by
  have hdisj : Set.PairwiseDisjoint (inc K v : Set Block) (fun A => A.erase v) := by
    intro A hA B hB hne
    rw [Function.onFun, disjoint_left]
    intro w hwA hwB
    have hA' := mem_filter.mp (mem_coe.mp hA)
    have hB' := mem_filter.mp (mem_coe.mp hB)
    have hwA' := mem_erase.mp hwA
    have hwB' := mem_erase.mp hwB
    exact hne (pair_eq_block_of_lin hlin hwA'.1 hA'.1 hB'.1 hwA'.2 hA'.2 hwB'.2 hB'.2)
  have hsub : (inc K v).biUnion (fun A => A.erase v) ⊆ univ.erase v := by
    intro w hw
    obtain ⟨A, _, hwA⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwA).1, mem_univ w⟩
  have hcard_le : ((inc K v).biUnion (fun A => A.erase v)).card ≤ 11 := by
    calc _ ≤ (univ.erase v).card := card_le_card hsub
      _ = 11 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  rw [card_biUnion hdisj] at hcard_le
  have hpt : ∀ A ∈ inc K v, (A.erase v).card = 2 := by
    intro A hA
    have hA' := mem_filter.mp hA
    rw [card_erase_of_mem hA'.2, h3 A hA'.1]
  rw [sum_congr rfl hpt, sum_const, smul_eq_mul] at hcard_le
  change (inc K v).card ≤ 5
  omega

private lemma deg_K_subset_bound {K : Space}
    (h3 : ∀ A ∈ K, A.card = 3)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (W : Block) (hW : ∀ A ∈ K, A ⊆ W) :
    3 * K.card ≤ W.card * (W.card - 1) / 2 := by
  -- Double count ordered pairs (x, y) with x ≠ y in same block A ∈ K
  have hdeg_in : ∀ v ∈ W, 2 * deg K v ≤ W.card - 1 := by
    intro v hvW
    have hdisj : Set.PairwiseDisjoint (inc K v : Set Block) (fun A => A.erase v) := by
      intro A hA B hB hne
      rw [Function.onFun, disjoint_left]
      intro w hwA hwB
      have hA' := mem_filter.mp (mem_coe.mp hA)
      have hB' := mem_filter.mp (mem_coe.mp hB)
      exact hne (pair_eq_block_of_lin hlin (mem_erase.mp hwA).1 hA'.1 hB'.1
        (mem_erase.mp hwA).2 hA'.2 (mem_erase.mp hwB).2 hB'.2)
    have hsub : (inc K v).biUnion (fun A => A.erase v) ⊆ W.erase v := by
      intro w hw
      obtain ⟨A, hA, hwA⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwA).1, hW A (mem_filter.mp hA).1 (mem_erase.mp hwA).2⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem hvW, card_biUnion hdisj] at hle
    have hpt : ∀ A ∈ inc K v, (A.erase v).card = 2 := fun A hA => by
      rw [card_erase_of_mem (mem_filter.mp hA).2, h3 A (mem_filter.mp hA).1]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul] at hle
    change 2 * (inc K v).card ≤ W.card - 1
    omega
  have hsum_deg : ∑ v ∈ W, deg K v = 3 * K.card := by
    have h1 : ∑ v ∈ W, deg K v = ∑ A ∈ K, (W.filter fun v => v ∈ A).card := by
      simp only [deg, inc, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    rw [h1]
    have hpt : ∀ A ∈ K, (W.filter fun v => v ∈ A).card = 3 := fun A hA => by
      have heq : W.filter (fun v => v ∈ A) = A := by
        ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun hv => ⟨hW A hA hv, hv⟩⟩
      rw [heq, h3 A hA]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
  have h2 : 2 * ∑ v ∈ W, deg K v ≤ ∑ _v ∈ W, (W.card - 1) := by
    rw [mul_sum]
    exact sum_le_sum hdeg_in
  rw [hsum_deg, sum_const, smul_eq_mul] at h2
  omega

private lemma deg_disj_ge_three {K : Space}
    (h3 : ∀ A ∈ K, A.card = 3)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hK16 : K.card = 16) {A : Block} (hA : A ∈ K) :
    3 ≤ (K.filter fun B => Disjoint A B).card := by
  set Inter := (K.erase A).filter fun B => (A ∩ B).Nonempty
  set Disj := K.filter fun B => Disjoint A B
  have hDisj_sub : Disj = (K.erase A).filter fun B => ¬ (A ∩ B).Nonempty := by
    ext B; simp only [Disj, mem_filter, mem_erase, not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]
    constructor
    · rintro ⟨hBK, hdisj⟩
      refine ⟨⟨fun hBA => ?_, hBK⟩, hdisj⟩
      subst B
      have hpos : 0 < A.card := by rw [h3 A hA]; omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      exact disjoint_left.mp hdisj hx hx
    · rintro ⟨⟨_, hBK⟩, hdisj⟩; exact ⟨hBK, hdisj⟩
  have hadd : Inter.card + Disj.card = 15 := by
    rw [hDisj_sub, Finset.card_filter_add_card_filter_not, card_erase_of_mem hA, hK16]
  have hInter_sub : Inter ⊆ A.biUnion (fun v => (inc K v).erase A) := by
    intro B hB
    have hB' := mem_filter.mp hB
    have hBe := mem_erase.mp hB'.1
    obtain ⟨v, hv⟩ := hB'.2
    have hv' := mem_inter.mp hv
    exact mem_biUnion.mpr ⟨v, hv'.1, mem_erase.mpr ⟨hBe.1, mem_filter.mpr ⟨hBe.2, hv'.2⟩⟩⟩
  have hInter_le : Inter.card ≤ 12 := by
    calc Inter.card ≤ (A.biUnion (fun v => (inc K v).erase A)).card := card_le_card hInter_sub
      _ ≤ ∑ v ∈ A, ((inc K v).erase A).card := card_biUnion_le
      _ ≤ ∑ _v ∈ A, 4 := sum_le_sum fun v hv => by
          have hmem : A ∈ inc K v := mem_filter.mpr ⟨hA, hv⟩
          rw [card_erase_of_mem hmem]
          have hle5 := deg_K_le_five_of_three h3 hlin v
          dsimp [deg] at hle5
          omega
      _ = 12 := by rw [sum_const, smul_eq_mul, h3 A hA]
  omega

private lemma cross_pairs_card_le {K : Space}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {X Y : Block} (hXY : Disjoint X Y) :
    (K.filter fun T => (T ∩ X).Nonempty ∧ (T ∩ Y).Nonempty).card ≤ X.card * Y.card := by
  set F := K.filter fun T => (T ∩ X).Nonempty ∧ (T ∩ Y).Nonempty
  have hpick : ∀ T ∈ F, ∃ p ∈ X ×ˢ Y, p.1 ∈ T ∧ p.2 ∈ T := by
    intro T hT
    have hT' := (mem_filter.mp hT).2
    obtain ⟨x, hx⟩ := hT'.1
    obtain ⟨y, hy⟩ := hT'.2
    exact ⟨(x, y), mem_product.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hy).2⟩,
      (mem_inter.mp hx).1, (mem_inter.mp hy).1⟩
  choose f hf_mem hf1 hf2 using hpick
  have hle : F.card ≤ (X ×ˢ Y).card := by
    refine card_le_card_of_injOn (fun T => if h : T ∈ F then f T h else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
    · intro T hT
      have hTF : T ∈ F := mem_coe.mp hT
      simp only [hTF, dite_true]
      exact hf_mem T hTF
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : T₁ ∈ F := mem_coe.mp hT₁
      have h2 : T₂ ∈ F := mem_coe.mp hT₂
      simp only [h1, h2, dite_true] at heq
      have hp1 := mem_product.mp (hf_mem T₁ h1)
      have hne_xy : (f T₁ h1).1 ≠ (f T₁ h1).2 := fun hxy =>
        disjoint_left.mp hXY hp1.1 (hxy ▸ hp1.2)
      have h1K : T₁ ∈ K := (mem_filter.mp h1).1
      have h2K : T₂ ∈ K := (mem_filter.mp h2).1
      have hf1_2 : (f T₁ h1).1 ∈ T₂ := heq ▸ hf1 T₂ h2
      have hf2_2 : (f T₁ h1).2 ∈ T₂ := heq ▸ hf2 T₂ h2
      exact pair_eq_block_of_lin hlin hne_xy h1K h2K (hf1 T₁ h1) (hf2 T₁ h1) hf1_2 hf2_2
  simpa [card_product] using hle

/- ## Section 2: Exact `8`-Pair-Coloring Theorem (`pair_color_8_of_card_16`) -/

private def disjGraph (H : Space) : SimpleGraph {A : Block // A ∈ H} where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma pw_inter_card_le_seven {K F : Space}
    (h3 : ∀ A ∈ K, A.card = 3)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hFK : F ⊆ K)
    (hpw : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    F.card ≤ 7 := by
  by_cases hFe : F = ∅
  · subst hFe; simp
  have hFne : F.Nonempty := nonempty_iff_ne_empty.mpr hFe
  obtain ⟨v, _, hvmax⟩ := exists_max_image (univ : Block) (fun w => deg F w) ⟨⟨0, by omega⟩, mem_univ _⟩
  set d := deg F v
  by_cases hd2 : d ≤ 2
  · obtain ⟨A, hAF⟩ := hFne
    have hsub : F.erase A ⊆ A.biUnion (fun w => (inc F w).erase A) := by
      intro B hB
      have hBe := mem_erase.mp hB
      obtain ⟨w, hw⟩ := hpw A hAF B hBe.2
      have hw' := mem_inter.mp hw
      exact mem_biUnion.mpr ⟨w, hw'.1, mem_erase.mpr ⟨hBe.1, mem_filter.mpr ⟨hBe.2, hw'.2⟩⟩⟩
    have hle : (F.erase A).card ≤ 3 := by
      calc (F.erase A).card ≤ (A.biUnion (fun w => (inc F w).erase A)).card := card_le_card hsub
        _ ≤ ∑ w ∈ A, ((inc F w).erase A).card := card_biUnion_le
        _ ≤ ∑ _w ∈ A, 1 := sum_le_sum fun w hw => by
            have hmem : A ∈ inc F w := mem_filter.mpr ⟨hAF, hw⟩
            rw [card_erase_of_mem hmem]
            have := hvmax w (mem_univ w)
            change deg F w - 1 ≤ 1; omega
        _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, h3 A (hFK hAF)]
    rw [card_erase_of_mem hAF] at hle
    have hpos := card_pos.mpr ⟨A, hAF⟩
    omega
  by_cases hd4 : 4 ≤ d
  · have hall_v : ∀ B ∈ F, v ∈ B := by
      intro B hBF
      by_contra hvB
      have hpick : ∀ A ∈ inc F v, ∃ w ∈ B, w ∈ A.erase v := by
        intro A hA
        obtain ⟨w, hw⟩ := hpw A (mem_filter.mp hA).1 B hBF
        have hw' := mem_inter.mp hw
        exact ⟨w, hw'.2, mem_erase.mpr ⟨fun h => hvB (h ▸ hw'.2), hw'.1⟩⟩
      choose g hgB hgA using hpick
      have hle : (inc F v).card ≤ B.card := by
        refine card_le_card_of_injOn (fun A => if h : A ∈ inc F v then g A h else ⟨0, by omega⟩) ?_ ?_
        · intro A hA
          have hAi := mem_coe.mp hA
          simp only [hAi, dite_true]
          exact hgB A hAi
        · intro A₁ hA₁ A₂ hA₂ heq
          have h1 := mem_coe.mp hA₁; have h2 := mem_coe.mp hA₂
          simp only [h1, h2, dite_true] at heq
          have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
          have hg1 := mem_erase.mp (hgA A₁ h1)
          have hg2 := mem_erase.mp (heq ▸ hgA A₂ h2)
          exact pair_eq_block_of_lin hlin hg1.1 (hFK h1'.1) (hFK h2'.1)
            hg1.2 h1'.2 hg2.2 h2'.2
      have := h3 B (hFK hBF)
      change d ≤ B.card at hle; omega
    have hFeq : F = inc F v := by
      ext B; simp only [inc, mem_filter]; exact ⟨fun h => ⟨h, hall_v B h⟩, fun h => h.1⟩
    rw [hFeq]
    have hle5 := deg_K_le_five_of_three h3 hlin v
    have hsub : inc F v ⊆ inc K v := filter_subset_filter _ hFK
    have := card_le_card hsub
    dsimp [deg] at hle5
    omega
  -- Remaining case: d = 3
  have hd3 : d = 3 := by omega
  set W : Block := (inc F v).biUnion id
  have hW_card : W.card ≤ 7 := by
    have hW_eq : W = insert v ((inc F v).biUnion fun A => A.erase v) := by
      ext w; simp only [W, mem_biUnion, id_eq, mem_insert, mem_erase]
      constructor
      · rintro ⟨A, hA, hwA⟩
        by_cases hwv : w = v
        · exact Or.inl hwv
        · exact Or.inr ⟨A, hA, hwv, hwA⟩
      · rintro (hwv | ⟨A, hA, _, hwA⟩)
        · rw [hwv]
          obtain ⟨A, hA⟩ := card_pos.mp (by change 0 < d; omega : 0 < (inc F v).card)
          exact ⟨A, hA, (mem_filter.mp hA).2⟩
        · exact ⟨A, hA, hwA⟩
    rw [hW_eq]
    calc (insert v ((inc F v).biUnion fun A => A.erase v)).card
        ≤ 1 + ((inc F v).biUnion fun A => A.erase v).card := by
            have := card_insert_le v ((inc F v).biUnion fun A => A.erase v); omega
      _ ≤ 1 + ∑ A ∈ inc F v, (A.erase v).card := Nat.add_le_add_left card_biUnion_le 1
      _ = 1 + 6 := by
          have hpt : ∀ A ∈ inc F v, (A.erase v).card = 2 := fun A hA => by
            rw [card_erase_of_mem (mem_filter.mp hA).2, h3 A (hFK (mem_filter.mp hA).1)]
          rw [sum_congr rfl hpt, sum_const, smul_eq_mul]
          change 1 + d * 2 = 1 + 6; omega
      _ = 7 := rfl
  have hFsubW : ∀ B ∈ F, B ⊆ W := by
    intro B hBF
    by_cases hvB : v ∈ B
    · intro w hwB; exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hBF, hvB⟩, hwB⟩
    · -- B avoids v and hits all 3 blocks of inc F v in 3 distinct vertices, so B ⊆ W!
      have hpick : ∀ A ∈ inc F v, ∃ w ∈ B ∩ W, w ∈ A.erase v := by
        intro A hA
        obtain ⟨w, hw⟩ := hpw A (mem_filter.mp hA).1 B hBF
        have hw' := mem_inter.mp hw
        exact ⟨w, mem_inter.mpr ⟨hw'.2, mem_biUnion.mpr ⟨A, hA, hw'.1⟩⟩,
          mem_erase.mpr ⟨fun h => hvB (h ▸ hw'.2), hw'.1⟩⟩
      choose g hgBW hgA using hpick
      have h3le : 3 ≤ (B ∩ W).card := by
        have hle : (inc F v).card ≤ (B ∩ W).card := by
          refine card_le_card_of_injOn (fun A => if h : A ∈ inc F v then g A h else ⟨0, by omega⟩) ?_ ?_
          · intro A hA; have hAi := mem_coe.mp hA; simp only [hAi, dite_true]; exact hgBW A hAi
          · intro A₁ hA₁ A₂ hA₂ heq
            have h1 := mem_coe.mp hA₁; have h2 := mem_coe.mp hA₂
            simp only [h1, h2, dite_true] at heq
            have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
            have hg1 := mem_erase.mp (hgA A₁ h1)
            have hg2 := mem_erase.mp (heq ▸ hgA A₂ h2)
            exact pair_eq_block_of_lin hlin hg1.1 (hFK h1'.1) (hFK h2'.1)
              hg1.2 h1'.2 hg2.2 h2'.2
        change d ≤ (B ∩ W).card at hle; omega
      have hBeq : B ∩ W = B := eq_of_subset_of_card_le inter_subset_left (by rw [h3 B (hFK hBF)]; omega)
      intro w hwB; exact (mem_inter.mp (hBeq.symm ▸ hwB)).2
  have h3F := deg_K_subset_bound (fun A hA => h3 A (hFK hA))
    (fun A hA B hB => hlin A (hFK hA) B (hFK hB)) W hFsubW
  have hmul : W.card * (W.card - 1) / 2 ≤ 21 := by
    have : W.card * (W.card - 1) ≤ 7 * 6 := Nat.mul_le_mul hW_card (by omega)
    omega
  omega

/-- If `F ⊆ K` is pairwise intersecting with `6 ≤ F.card`, then every `T ∈ K` intersecting at least
`5` blocks of `F` lies inside the `7`-point Fano support `W` of `F`, forcing `|H| ≤ 7`. -/
private lemma pw_inter_ge6_host_card_le_seven {K H F : Space}
    (h3 : ∀ A ∈ K, A.card = 3)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hHK : H ⊆ K) (hFH : F ⊆ H)
    (hpw : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hF6 : 6 ≤ F.card)
    (hHhit : ∀ T ∈ H, 5 ≤ (F.filter fun A => (T ∩ A).Nonempty).card) :
    H.card ≤ 7 := by
  have hFK : F ⊆ K := hFH.trans hHK
  obtain ⟨v, _, hvmax⟩ := exists_max_image (univ : Block) (fun w => deg F w) ⟨⟨0, by omega⟩, mem_univ _⟩
  set d := deg F v
  have hd_not_le2 : ¬ (d ≤ 2) := by
    intro hd2
    obtain ⟨A, hAF⟩ := card_pos.mp (by omega : 0 < F.card)
    have hsub : F.erase A ⊆ A.biUnion (fun w => (inc F w).erase A) := by
      intro B hB
      have hBe := mem_erase.mp hB
      obtain ⟨w, hw⟩ := hpw A hAF B hBe.2
      have hw' := mem_inter.mp hw
      exact mem_biUnion.mpr ⟨w, hw'.1, mem_erase.mpr ⟨hBe.1, mem_filter.mpr ⟨hBe.2, hw'.2⟩⟩⟩
    have hle : (F.erase A).card ≤ 3 := by
      calc _ ≤ (A.biUnion (fun w => (inc F w).erase A)).card := card_le_card hsub
        _ ≤ ∑ w ∈ A, ((inc F w).erase A).card := card_biUnion_le
        _ ≤ ∑ _w ∈ A, 1 := sum_le_sum fun w hw => by
            have hmem : A ∈ inc F w := mem_filter.mpr ⟨hAF, hw⟩
            rw [card_erase_of_mem hmem]
            have := hvmax w (mem_univ w); change deg F w - 1 ≤ 1; omega
        _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, h3 A (hFK hAF)]
    rw [card_erase_of_mem hAF] at hle; omega
  have hd_not_ge4 : ¬ (4 ≤ d) := by
    intro hd4
    have hall_v : ∀ B ∈ F, v ∈ B := by
      intro B hBF; by_contra hvB
      have hpick : ∀ A ∈ inc F v, ∃ w ∈ B, w ∈ A.erase v := by
        intro A hA
        obtain ⟨w, hw⟩ := hpw A (mem_filter.mp hA).1 B hBF
        have hw' := mem_inter.mp hw
        exact ⟨w, hw'.2, mem_erase.mpr ⟨fun h => hvB (h ▸ hw'.2), hw'.1⟩⟩
      choose g hgB hgA using hpick
      have hle : (inc F v).card ≤ B.card := by
        refine card_le_card_of_injOn (fun A => if h : A ∈ inc F v then g A h else ⟨0, by omega⟩) ?_ ?_
        · intro A hA; have hAi := mem_coe.mp hA; simp only [hAi, dite_true]; exact hgB A hAi
        · intro A₁ hA₁ A₂ hA₂ heq
          have h1 := mem_coe.mp hA₁; have h2 := mem_coe.mp hA₂
          simp only [h1, h2, dite_true] at heq
          have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
          exact pair_eq_block_of_lin hlin (mem_erase.mp (hgA A₁ h1)).1 (hFK h1'.1) (hFK h2'.1)
            (mem_erase.mp (hgA A₁ h1)).2 h1'.2 (mem_erase.mp (heq ▸ hgA A₂ h2)).2 h2'.2
      have := h3 B (hFK hBF); change d ≤ B.card at hle; omega
    have hFeq : F = inc F v := by
      ext B; simp only [inc, mem_filter]; exact ⟨fun h => ⟨h, hall_v B h⟩, fun h => h.1⟩
    have hle5 := deg_K_le_five_of_three h3 hlin v
    have hsub : inc F v ⊆ inc K v := filter_subset_filter _ hFK
    have := card_le_card hsub; rw [← hFeq] at this; dsimp [deg] at hle5; omega
  have hd3 : d = 3 := by omega
  have hdegF_le3 : ∀ w : Fin 12, deg F w ≤ 3 := fun w => by have := hvmax w (mem_univ w); omega
  set W : Block := (inc F v).biUnion id
  have hW_card : W.card ≤ 7 := by
    have hW_eq : W = insert v ((inc F v).biUnion fun A => A.erase v) := by
      ext w; simp only [W, mem_biUnion, id_eq, mem_insert, mem_erase]
      constructor
      · rintro ⟨A, hA, hwA⟩
        by_cases hwv : w = v
        · exact Or.inl hwv
        · exact Or.inr ⟨A, hA, hwv, hwA⟩
      · rintro (hwv | ⟨A, hA, _, hwA⟩)
        · rw [hwv]
          obtain ⟨A, hA⟩ := card_pos.mp (by change 0 < d; omega : 0 < (inc F v).card)
          exact ⟨A, hA, (mem_filter.mp hA).2⟩
        · exact ⟨A, hA, hwA⟩
    rw [hW_eq]
    calc (insert v ((inc F v).biUnion fun A => A.erase v)).card
        ≤ 1 + ((inc F v).biUnion fun A => A.erase v).card := by
            have := card_insert_le v ((inc F v).biUnion fun A => A.erase v); omega
      _ ≤ 1 + ∑ A ∈ inc F v, (A.erase v).card := Nat.add_le_add_left card_biUnion_le 1
      _ = 7 := by
          have hpt : ∀ A ∈ inc F v, (A.erase v).card = 2 := fun A hA => by
            rw [card_erase_of_mem (mem_filter.mp hA).2, h3 A (hFK (mem_filter.mp hA).1)]
          rw [sum_congr rfl hpt, sum_const, smul_eq_mul]; change 1 + d * 2 = 7; omega
  have hFsubW : ∀ B ∈ F, B ⊆ W := by
    intro B hBF
    by_cases hvB : v ∈ B
    · intro w hwB; exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hBF, hvB⟩, hwB⟩
    · have hpick : ∀ A ∈ inc F v, ∃ w ∈ B ∩ W, w ∈ A.erase v := by
        intro A hA
        obtain ⟨w, hw⟩ := hpw A (mem_filter.mp hA).1 B hBF
        have hw' := mem_inter.mp hw
        exact ⟨w, mem_inter.mpr ⟨hw'.2, mem_biUnion.mpr ⟨A, hA, hw'.1⟩⟩,
          mem_erase.mpr ⟨fun h => hvB (h ▸ hw'.2), hw'.1⟩⟩
      choose g hgBW hgA using hpick
      have h3le : 3 ≤ (B ∩ W).card := by
        have hle : (inc F v).card ≤ (B ∩ W).card := by
          refine card_le_card_of_injOn (fun A => if h : A ∈ inc F v then g A h else ⟨0, by omega⟩) ?_ ?_
          · intro A hA; have hAi := mem_coe.mp hA; simp only [hAi, dite_true]; exact hgBW A hAi
          · intro A₁ hA₁ A₂ hA₂ heq
            have h1 := mem_coe.mp hA₁; have h2 := mem_coe.mp hA₂
            simp only [h1, h2, dite_true] at heq
            have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
            exact pair_eq_block_of_lin hlin (mem_erase.mp (hgA A₁ h1)).1 (hFK h1'.1) (hFK h2'.1)
              (mem_erase.mp (hgA A₁ h1)).2 h1'.2 (mem_erase.mp (heq ▸ hgA A₂ h2)).2 h2'.2
        change d ≤ (B ∩ W).card at hle; omega
      have hBeq : B ∩ W = B := eq_of_subset_of_card_le inter_subset_left (by rw [h3 B (hFK hBF)]; omega)
      intro w hwB; exact (mem_inter.mp (hBeq.symm ▸ hwB)).2
  -- Every T ∈ H must satisfy T ⊆ W
  have hHsubW : ∀ T ∈ H, T ⊆ W := by
    intro T hTH
    by_cases hTF : T ∈ F
    · exact hFsubW T hTF
    have hhit5 := hHhit T hTH
    have hsub_hit : F.filter (fun A => (T ∩ A).Nonempty) ⊆ (T ∩ W).biUnion (fun w => inc F w) := by
      intro A hA
      have hA' := mem_filter.mp hA
      obtain ⟨w, hw⟩ := hA'.2
      have hw' := mem_inter.mp hw
      exact mem_biUnion.mpr ⟨w, mem_inter.mpr ⟨hw'.1, hFsubW A hA'.1 hw'.2⟩, mem_filter.mpr ⟨hA'.1, hw'.2⟩⟩
    have hTW_le3 : (T ∩ W).card ≤ 3 := (card_le_card inter_subset_left).trans_eq (h3 T (hHK hTH))
    by_cases hTW3 : (T ∩ W).card = 3
    · have heq : T ∩ W = T := eq_of_subset_of_card_le inter_subset_left (by rw [h3 T (hHK hTH), hTW3])
      intro w hwT; exact (mem_inter.mp (heq.symm ▸ hwT)).2
    exfalso
    by_cases hTW1 : (T ∩ W).card ≤ 1
    · have hle3 : (F.filter fun A => (T ∩ A).Nonempty).card ≤ 3 := by
        calc _ ≤ ((T ∩ W).biUnion fun w => inc F w).card := card_le_card hsub_hit
          _ ≤ ∑ w ∈ T ∩ W, deg F w := card_biUnion_le
          _ ≤ ∑ _w ∈ T ∩ W, 3 := sum_le_sum fun w _ => hdegF_le3 w
          _ = (T ∩ W).card * 3 := by rw [sum_const, smul_eq_mul]
          _ ≤ 3 := by omega
      omega
    have hTW2 : (T ∩ W).card = 2 := by omega
    obtain ⟨x, y, hxy, hTWeq⟩ := card_eq_two.mp hTW2
    have hxT : x ∈ T := (mem_inter.mp (hTWeq.symm ▸ mem_insert_self x {y})).1
    have hxW : x ∈ W := (mem_inter.mp (hTWeq.symm ▸ mem_insert_self x {y})).2
    have hyT : y ∈ T := (mem_inter.mp (hTWeq.symm ▸ mem_insert_of_mem (mem_singleton_self y))).1
    have hyW : y ∈ W := (mem_inter.mp (hTWeq.symm ▸ mem_insert_of_mem (mem_singleton_self y))).2
    -- Since T ∉ F and x, y ∈ T, NO block A ∈ F can contain both x and y
    have hno_xy : ∀ A ∈ F, ¬ (x ∈ A ∧ y ∈ A) := fun A hAF ⟨hxA, hyA⟩ =>
      hTF ((pair_eq_block_of_lin hlin hxy (hHK hTH) (hFK hAF) hxT hyT hxA hyA).symm ▸ hAF)
    -- Therefore deg F x ≤ 2 and deg F y ≤ 2 (only ≤ 5 vertices left in W \ {x, y})
    have hdeg_le2 : ∀ a b : Fin 12, a ∈ W → b ∈ W → a ≠ b →
        (∀ A ∈ F, ¬ (a ∈ A ∧ b ∈ A)) → deg F a ≤ 2 := by
      intro a b haW hbW hab hno
      have hdisj : Set.PairwiseDisjoint (inc F a : Set Block) (fun A => A.erase a) := by
        intro A₁ h1 A₂ h2 hne; rw [Function.onFun, disjoint_left]; intro w hw1 hw2
        exact hne (pair_eq_block_of_lin hlin (mem_erase.mp hw1).1 (hFK (mem_filter.mp (mem_coe.mp h1)).1)
          (hFK (mem_filter.mp (mem_coe.mp h2)).1) (mem_erase.mp hw1).2 (mem_filter.mp (mem_coe.mp h1)).2
          (mem_erase.mp hw2).2 (mem_filter.mp (mem_coe.mp h2)).2)
      have hsub : (inc F a).biUnion (fun A => A.erase a) ⊆ (W.erase a).erase b := by
        intro w hw; obtain ⟨A, hA, hwA⟩ := mem_biUnion.mp hw
        have hA' := mem_filter.mp hA; have hwA' := mem_erase.mp hwA
        refine mem_erase.mpr ⟨fun hwb => hno A hA'.1 ⟨hA'.2, hwb ▸ hwA'.2⟩,
          mem_erase.mpr ⟨hwA'.1, hFsubW A hA'.1 hwA'.2⟩⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbW⟩), card_erase_of_mem haW, card_biUnion hdisj] at hle
      have hpt : ∀ A ∈ inc F a, (A.erase a).card = 2 := fun A hA => by
        rw [card_erase_of_mem (mem_filter.mp hA).2, h3 A (hFK (mem_filter.mp hA).1)]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul] at hle
      change (inc F a).card ≤ 2; omega
    have hdx2 : deg F x ≤ 2 := hdeg_le2 x y hxW hyW hxy hno_xy
    have hdy2 : deg F y ≤ 2 := hdeg_le2 y x hyW hxW hxy.symm (fun A hA ⟨h1, h2⟩ => hno_xy A hA ⟨h2, h1⟩)
    have hle4 : (F.filter fun A => (T ∩ A).Nonempty).card ≤ 4 := by
      calc _ ≤ ((T ∩ W).biUnion fun w => inc F w).card := card_le_card hsub_hit
        _ ≤ ∑ w ∈ T ∩ W, deg F w := card_biUnion_le
        _ = deg F x + deg F y := by rw [hTWeq, sum_pair hxy]
        _ ≤ 4 := by omega
    omega
  have h3H := deg_K_subset_bound (fun A hA => h3 A (hHK hA))
    (fun A hA B hB => hlin A (hHK hA) B (hHK hB)) W hHsubW
  have hmul : W.card * (W.card - 1) / 2 ≤ 21 := by
    have : W.card * (W.card - 1) ≤ 7 * 6 := Nat.mul_le_mul hW_card (by omega)
    omega
  omega

/-- No Tutte violator exists for `disjGraph K` when `|K| = 16` on `Fin 12`:
for every `H ⊆ K`, `H.card + (disjGraph H).oddComponents.ncard ≤ 16`. -/
private lemma no_tutte_violator_card_16 {K : Space}
    (h3 : ∀ A ∈ K, A.card = 3)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hK16 : K.card = 16) :
    ∀ H : Space, H ⊆ K → H.card + (disjGraph H).oddComponents.ncard ≤ 16 := by
  intro H hHK
  by_contra hgt
  set G := disjGraph H
  set k := G.oddComponents.ncard
  -- Parity: k ≡ H.card (mod 2), so H.card + k is even, hence H.card + k ≥ 18
  have hpar : Odd k ↔ Odd H.card := by
    have h1 := SimpleGraph.odd_ncard_oddComponents (G := G)
    simpa [G, k, Nat.card_eq_fintype_card, Fintype.card_coe] using h1
  have h18 : 18 ≤ H.card + k := by
    have h17 : 17 ≤ H.card + k := by omega
    by_cases hodd : Odd H.card
    · have hok : Odd k := hpar.mpr hodd
      rcases hodd with ⟨a, ha⟩; rcases hok with ⟨b, hb⟩; omega
    · have heh : Even H.card := Nat.not_odd_iff_even.mp hodd
      have hek : Even k := Nat.not_odd_iff_even.mp (fun hk => hodd (hpar.mp hk))
      rcases heh with ⟨a, ha⟩; rcases hek with ⟨b, hb⟩; omega
  have hH16 : H.card ≤ 16 := hK16 ▸ card_le_card hHK
  set s := 16 - H.card
  have hs_k : s + 2 ≤ k := by omega
  -- Helper: finset of blocks in a connected component c of G
  let compSet : G.ConnectedComponent → Space := fun c =>
    H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : {A // A ∈ H}) ∈ c.supp)
  have hcomp_card : ∀ c : G.ConnectedComponent, (compSet c).card = c.supp.ncard := by
    intro c
    have hbij : (compSet c : Set Block) = Subtype.val '' c.supp := by
      ext A; simp only [compSet, mem_coe, mem_filter, Set.mem_image]
      constructor
      · rintro ⟨hAH, _, hmem⟩; exact ⟨⟨A, hAH⟩, hmem, rfl⟩
      · rintro ⟨⟨B, hBH⟩, hmem, rfl⟩; exact ⟨hBH, hBH, hmem⟩
    rw [← Set.ncard_coe_finset, hbij, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hcomp_disj : ∀ c₁ c₂ : G.ConnectedComponent, c₁ ≠ c₂ → Disjoint (compSet c₁) (compSet c₂) := by
    intro c₁ c₂ hne
    rw [disjoint_left]; intro A h1 h2
    have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
    have hm1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁ ⟨A, h1'.choose⟩).mp h1'.choose_spec
    have hm2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂ ⟨A, h2'.choose⟩).mp h2'.choose_spec
    exact hne (hm1.symm.trans hm2)
  have hcomp_inter : ∀ c₁ c₂ : G.ConnectedComponent, c₁ ≠ c₂ →
      ∀ A ∈ compSet c₁, ∀ B ∈ compSet c₂, (A ∩ B).Nonempty := by
    intro c₁ c₂ hne A hA B hB
    by_contra hemp
    have hdisj : Disjoint A B := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hemp)
    have hA' := mem_filter.mp hA; have hB' := mem_filter.mp hB
    have hAB_ne : (⟨A, hA'.1⟩ : {X // X ∈ H}) ≠ ⟨B, hB'.1⟩ := fun heq => by
      have hAB : A = B := congrArg Subtype.val heq
      exact disjoint_left.mp (hcomp_disj c₁ c₂ hne) hA (hAB ▸ hB)
    have hadj : G.Adj ⟨A, hA'.1⟩ ⟨B, hB'.1⟩ := ⟨hAB_ne, hdisj⟩
    have hm1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁ ⟨A, hA'.1⟩).mp hA'.2.choose_spec
    have hm2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂ ⟨B, hB'.1⟩).mp hB'.2.choose_spec
    exact hne (hm1.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hm2))
  -- Pick a finite set OC of odd components and one representative from each
  set OC : Finset G.ConnectedComponent := G.oddComponents.toFinset
  have hOC_card : OC.card = k := by
    dsimp only [OC, k]
    rw [Set.ncard_eq_toFinset_card']
  have hOC_odd : ∀ c ∈ OC, Odd (compSet c).card := fun c hc => by
    rw [hcomp_card c]
    have hcmem : c ∈ G.oddComponents := Set.mem_toFinset.mp hc
    exact hcmem
  have hpick_rep : ∀ c ∈ OC, ∃ A ∈ compSet c, True := fun c hc => by
    have hpos : 0 < (compSet c).card := (hOC_odd c hc).pos
    obtain ⟨A, hA⟩ := card_pos.mp hpos
    exact ⟨A, hA, trivial⟩
  choose rep hrep_mem _ using hpick_rep
  set F : Space := OC.attach.image (fun c => rep c.1 c.2)
  have hrep_inj : Function.Injective (fun c : OC => rep c.1 c.2) := by
    intro c₁ c₂ heq
    by_contra hne
    have hne' : c₁.1 ≠ c₂.1 := fun h => hne (Subtype.ext h)
    have heq' : rep c₁.1 c₁.2 = rep c₂.1 c₂.2 := heq
    exact disjoint_left.mp (hcomp_disj c₁.1 c₂.1 hne') (hrep_mem c₁.1 c₁.2) (heq' ▸ hrep_mem c₂.1 c₂.2)
  have hF_card : F.card = k := by
    rw [card_image_of_injective _ hrep_inj, card_attach, hOC_card]
  have hFH : F ⊆ H := by
    intro A hA
    obtain ⟨c, _, rfl⟩ := mem_image.mp hA
    exact (mem_filter.mp (hrep_mem c.1 c.2)).1
  have hF_pw : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty := by
    intro A hA B hB
    obtain ⟨c₁, _, rfl⟩ := mem_image.mp hA
    obtain ⟨c₂, _, rfl⟩ := mem_image.mp hB
    by_cases heq : c₁ = c₂
    · subst heq
      have hpos : 0 < (rep c₁.1 c₁.2).card := by rw [h3 _ (hHK (hFH hA))]; omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      exact ⟨x, mem_inter.mpr ⟨hx, hx⟩⟩
    · exact hcomp_inter c₁.1 c₂.1 (fun h => heq (Subtype.ext h)) _ (hrep_mem c₁.1 c₁.2) _ (hrep_mem c₂.1 c₂.2)
  have hk_le7 : k ≤ 7 := hF_card ▸ pw_inter_card_le_seven h3 hlin (hFH.trans hHK) hF_pw
  -- Case 1: k ≥ 6 (so k ∈ {6, 7})
  by_cases hk6 : 6 ≤ k
  · have hHhit : ∀ T ∈ H, 5 ≤ (F.filter fun A => (T ∩ A).Nonempty).card := by
      intro T hTH
      let cT : G.ConnectedComponent := G.connectedComponentMk ⟨T, hTH⟩
      have hTc : T ∈ compSet cT := mem_filter.mpr ⟨hTH, hTH, SimpleGraph.ConnectedComponent.mem_supp_iff cT ⟨T, hTH⟩ |>.mpr rfl⟩
      have hsub : (OC.erase cT).attach.image (fun c => rep c.1 (mem_of_mem_erase c.2)) ⊆
          F.filter fun A => (T ∩ A).Nonempty := by
        intro A hA
        obtain ⟨c, _, rfl⟩ := mem_image.mp hA
        refine mem_filter.mpr ⟨mem_image.mpr ⟨⟨c.1, mem_of_mem_erase c.2⟩, mem_attach _ _, rfl⟩, ?_⟩
        exact hcomp_inter cT c.1 (ne_of_mem_erase c.2).symm T hTc _ (hrep_mem c.1 (mem_of_mem_erase c.2))
      have hinj2 : Function.Injective (fun c : OC.erase cT => rep c.1 (mem_of_mem_erase c.2)) := by
        intro c₁ c₂ heq
        have := hrep_inj (a₁ := ⟨c₁.1, mem_of_mem_erase c₁.2⟩) (a₂ := ⟨c₂.1, mem_of_mem_erase c₂.2⟩) heq
        exact Subtype.ext (congrArg (Subtype.val : OC → G.ConnectedComponent) this)
      have hle := card_le_card hsub
      rw [card_image_of_injective _ hinj2, card_attach] at hle
      have her : k - 1 ≤ (OC.erase cT).card := by
        rw [← hOC_card]; exact pred_card_le_card_erase
      omega
    have hHle7 := pw_inter_ge6_host_card_le_seven h3 hlin hHK hFH hF_pw (by omega) hHhit
    omega
  -- Case 2: s = 3 (so H.card = 13, k = 5)
  by_cases hs3 : s = 3
  · have hH13 : H.card = 13 := by omega
    have hk5 : k = 5 := by omega
    by_cases hex1 : ∃ c ∈ OC, (compSet c).card = 1
    · obtain ⟨c₀, hc₀OC, hc₀1⟩ := hex1
      obtain ⟨T₀, hT₀eq⟩ := card_eq_one.mp hc₀1
      have hT₀c : T₀ ∈ compSet c₀ := hT₀eq.symm ▸ mem_singleton_self T₀
      have hT₀H : T₀ ∈ H := (mem_filter.mp hT₀c).1
      -- Every B ∈ H.erase T₀ intersects T₀
      have hhitT₀ : ∀ B ∈ H.erase T₀, (T₀ ∩ B).Nonempty := by
        intro B hB
        have hBe := mem_erase.mp hB
        let cB := G.connectedComponentMk ⟨B, hBe.2⟩
        have hBc : B ∈ compSet cB := mem_filter.mpr ⟨hBe.2, hBe.2, (SimpleGraph.ConnectedComponent.mem_supp_iff cB _).mpr rfl⟩
        have hne : c₀ ≠ cB := fun heq => by
          have : B ∈ compSet c₀ := heq ▸ hBc
          rw [hT₀eq, mem_singleton] at this
          exact hBe.1 this
        exact hcomp_inter c₀ cB hne T₀ hT₀c B hBc
      obtain ⟨a, b, c, hab, hac, hbc, hT₀abc⟩ := card_eq_three.mp (h3 T₀ (hHK hT₀H))
      set Pa := (H.erase T₀).filter (a ∈ ·)
      set Pb := (H.erase T₀).filter (b ∈ ·)
      set Pc := (H.erase T₀).filter (c ∈ ·)
      have hPdisj : ∀ x y : Fin 12, x ∈ T₀ → y ∈ T₀ → x ≠ y →
          Disjoint ((H.erase T₀).filter (x ∈ ·)) ((H.erase T₀).filter (y ∈ ·)) := by
        intro x y hx hy hxy; rw [disjoint_left]; intro B h1 h2
        have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
        exact (mem_erase.mp h1'.1).1 (pair_eq_block_of_lin hlin hxy (hHK (mem_erase.mp h1'.1).2) (hHK hT₀H) h1'.2 h2'.2 hx hy)
      have haT : a ∈ T₀ := hT₀abc.symm ▸ mem_insert_self a {b, c}
      have hbT : b ∈ T₀ := hT₀abc.symm ▸ mem_insert_of_mem (mem_insert_self b {c})
      have hcT : c ∈ T₀ := hT₀abc.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))
      have hdab : Disjoint Pa Pb := hPdisj a b haT hbT hab
      have hdac : Disjoint Pa Pc := hPdisj a c haT hcT hac
      have hdbc : Disjoint Pb Pc := hPdisj b c hbT hcT hbc
      have hPun : (Pa ∪ Pb) ∪ Pc = H.erase T₀ := by
        ext B; simp only [Pa, Pb, Pc, mem_union, mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hB; obtain ⟨w, hw⟩ := hhitT₀ B hB
          have hw' := mem_inter.mp hw
          rw [hT₀abc, mem_insert, mem_insert, mem_singleton] at hw'
          rcases hw'.1 with rfl | rfl | rfl
          · exact Or.inl (Or.inl ⟨hB, hw'.2⟩)
          · exact Or.inl (Or.inr ⟨hB, hw'.2⟩)
          · exact Or.inr ⟨hB, hw'.2⟩
      have hPle4 : ∀ x ∈ T₀, ((H.erase T₀).filter (x ∈ ·)).card ≤ 4 := by
        intro x hx
        have hsub : (H.erase T₀).filter (x ∈ ·) ⊆ (inc K x).erase T₀ := by
          intro B hB; have hB' := mem_filter.mp hB; have hBe := mem_erase.mp hB'.1
          exact mem_erase.mpr ⟨hBe.1, mem_filter.mpr ⟨hHK hBe.2, hB'.2⟩⟩
        have hle := card_le_card hsub
        have hmemT₀ : T₀ ∈ inc K x := mem_filter.mpr ⟨hHK hT₀H, hx⟩
        rw [card_erase_of_mem hmemT₀] at hle
        have hle5 := deg_K_le_five_of_three h3 hlin x; dsimp [deg] at hle5; omega
      have hPsum : Pa.card + Pb.card + Pc.card = 12 := by
        rw [← card_union_of_disjoint hdab, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hdac, hdbc⟩),
          hPun, card_erase_of_mem hT₀H, hH13]
      have hPa4 : Pa.card = 4 := by
        have ha4 := hPle4 a haT; have hb4 := hPle4 b hbT; have hc4 := hPle4 c hcT
        dsimp only [Pa, Pb, Pc] at hPsum ⊢; omega
      have hPb4 : Pb.card = 4 := by
        have ha4 := hPle4 a haT; have hb4 := hPle4 b hbT; have hc4 := hPle4 c hcT
        dsimp only [Pa, Pb, Pc] at hPsum ⊢; omega
      have hPc4 : Pc.card = 4 := by
        have ha4 := hPle4 a haT; have hb4 := hPle4 b hbT; have hc4 := hPle4 c hcT
        dsimp only [Pa, Pb, Pc] at hPsum ⊢; omega
      -- Every block X in Pa is disjoint from ≥ 2 blocks in Pb and ≥ 2 blocks in Pc (and symmetrically)
      have hdisj_in_other : ∀ x y : Fin 12, x ∈ T₀ → y ∈ T₀ → x ≠ y →
          ∀ X ∈ (H.erase T₀).filter (x ∈ ·),
            2 ≤ (((H.erase T₀).filter (y ∈ ·)).filter fun Y => Disjoint X Y).card := by
        intro x y hxT hyT hxy X hX
        set Py := (H.erase T₀).filter (y ∈ ·)
        have hPy4 : Py.card = 4 := by
          rw [hT₀abc, mem_insert, mem_insert, mem_singleton] at hyT
          rcases hyT with rfl | rfl | rfl <;> assumption
        have hX' := mem_filter.mp hX; have hXe := mem_erase.mp hX'.1
        have hy_notX : y ∉ X := fun hyX =>
          hXe.1 (pair_eq_block_of_lin hlin hxy (hHK hXe.2) (hHK hT₀H) hX'.2 hyX hxT hyT)
        have hhit_le2 : (Py.filter fun Y => (X ∩ Y).Nonempty).card ≤ 2 := by
          have hpick : ∀ Y ∈ Py.filter (fun Y => (X ∩ Y).Nonempty), ∃ w ∈ X.erase x, w ∈ Y := by
            intro Y hY
            have hY' := mem_filter.mp hY; have hYP := mem_filter.mp hY'.1; have hYe := mem_erase.mp hYP.1
            obtain ⟨w, hw⟩ := hY'.2; have hw' := mem_inter.mp hw
            refine ⟨w, mem_erase.mpr ⟨fun hwx => ?_, hw'.1⟩, hw'.2⟩
            exact hYe.1 (pair_eq_block_of_lin hlin hxy (hHK hYe.2) (hHK hT₀H) (hwx ▸ hw'.2) hYP.2 hxT hyT)
          choose g hgX hgY using hpick
          have hle : (Py.filter fun Y => (X ∩ Y).Nonempty).card ≤ (X.erase x).card := by
            refine card_le_card_of_injOn (fun Y => if h : Y ∈ Py.filter (fun Y => (X ∩ Y).Nonempty) then g Y h else ⟨0, by omega⟩) ?_ ?_
            · intro Y hY; have hYm := mem_coe.mp hY; simp only [hYm, dite_true]; exact hgX Y hYm
            · intro Y₁ h1 Y₂ h2 heq
              have h1m := mem_coe.mp h1; have h2m := mem_coe.mp h2
              simp only [h1m, h2m, dite_true] at heq
              have h1P := mem_filter.mp (mem_filter.mp h1m).1
              have h2P := mem_filter.mp (mem_filter.mp h2m).1
              have hwy : g Y₁ h1m ≠ y := fun h => hy_notX (h ▸ (mem_erase.mp (hgX Y₁ h1m)).2)
              exact pair_eq_block_of_lin hlin hwy (hHK (mem_erase.mp h1P.1).2) (hHK (mem_erase.mp h2P.1).2)
                (hgY Y₁ h1m) h1P.2 (heq ▸ hgY Y₂ h2m) h2P.2
          rw [card_erase_of_mem hX'.2, h3 X (hHK hXe.2)] at hle; exact hle
        have hsplit := Finset.card_filter_add_card_filter_not (s := Py) (p := fun Y => (X ∩ Y).Nonempty)
        have heq_f : Py.filter (fun Y => ¬ (X ∩ Y).Nonempty) = Py.filter (fun Y => Disjoint X Y) := by
          ext Y; simp only [mem_filter, not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]
        rw [heq_f, hPy4] at hsplit; omega
      -- Every odd component c' ∈ OC.erase c₀ has card ≥ 5
      have hge5 : ∀ c' ∈ OC.erase c₀, 5 ≤ (compSet c').card := by
        intro c' hc'
        obtain ⟨X, hXc'⟩ := card_pos.mp (hOC_odd c' (mem_of_mem_erase hc')).pos
        have hXH : X ∈ H := (mem_filter.mp hXc').1
        have hXne : X ≠ T₀ := fun h =>
          disjoint_left.mp (hcomp_disj c' c₀ (ne_of_mem_erase hc')) hXc' (h ▸ hT₀c)
        have hXmem : X ∈ (Pa ∪ Pb) ∪ Pc := hPun.symm ▸ mem_erase.mpr ⟨hXne, hXH⟩
        have hnbr_in : ∀ Y ∈ H, Disjoint X Y → Y ∈ compSet c' := by
          intro Y hYH hdisj
          have hXY_ne : X ≠ Y := fun h => by
            subst h; obtain ⟨w, hw⟩ := card_pos.mp (by rw [h3 X (hHK hXH)]; omega : 0 < X.card)
            exact disjoint_left.mp hdisj hw hw
          have hadj : G.Adj ⟨X, hXH⟩ ⟨Y, hYH⟩ := ⟨fun h => hXY_ne (congrArg Subtype.val h), hdisj⟩
          have hmX := (SimpleGraph.ConnectedComponent.mem_supp_iff c' ⟨X, hXH⟩).mp (mem_filter.mp hXc').2.choose_spec
          refine mem_filter.mpr ⟨hYH, hYH, (SimpleGraph.ConnectedComponent.mem_supp_iff c' ⟨Y, hYH⟩).mpr ?_⟩
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans hmX
        have hcase : ∀ x y z : Fin 12, x ∈ T₀ → y ∈ T₀ → z ∈ T₀ → x ≠ y → x ≠ z → y ≠ z →
            X ∈ (H.erase T₀).filter (x ∈ ·) → 5 ≤ (compSet c').card := by
          intro x y z hxT hyT hzT hxy hxz hyz hXx
          set Dy := ((H.erase T₀).filter (y ∈ ·)).filter fun Y => Disjoint X Y
          set Dz := ((H.erase T₀).filter (z ∈ ·)).filter fun Y => Disjoint X Y
          have hDy2 := hdisj_in_other x y hxT hyT hxy X hXx
          have hDz2 := hdisj_in_other x z hxT hzT hxz X hXx
          have hsub : insert X (Dy ∪ Dz) ⊆ compSet c' := by
            intro Y hY; rw [mem_insert, mem_union] at hY
            rcases hY with rfl | hY | hY
            · exact hXc'
            · exact hnbr_in Y (mem_erase.mp (mem_filter.mp (mem_filter.mp hY).1).1).2 (mem_filter.mp hY).2
            · exact hnbr_in Y (mem_erase.mp (mem_filter.mp (mem_filter.mp hY).1).1).2 (mem_filter.mp hY).2
          have hd_yz : Disjoint Dy Dz := Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hPdisj y z hyT hzT hyz)
          have hXnot : X ∉ Dy ∪ Dz := by
            rw [mem_union]; rintro (h | h)
            · exact disjoint_left.mp (hPdisj x y hxT hyT hxy) hXx (mem_filter.mp h).1
            · exact disjoint_left.mp (hPdisj x z hxT hzT hxz) hXx (mem_filter.mp h).1
          have hle := card_le_card hsub
          rw [card_insert_of_notMem hXnot, card_union_of_disjoint hd_yz] at hle
          dsimp only [Dy, Dz] at hle; omega
        rcases mem_union.mp hXmem with h1 | hX_c
        · rcases mem_union.mp h1 with hX_a | hX_b
          · exact hcase a b c haT hbT hcT hab hac hbc hX_a
          · exact hcase b a c hbT haT hcT hab.symm hbc hac hX_b
        · exact hcase c a b hcT haT hbT hac.symm hbc.symm hab hX_c
      -- Sum of sizes of the 4 other odd components ≤ |H \ {T₀}| = 12, contradicting 4 * 5 = 20
      have hbi_sub : (OC.erase c₀).biUnion compSet ⊆ H.erase T₀ := by
        intro X hX; obtain ⟨c', hc', hXc'⟩ := mem_biUnion.mp hX
        refine mem_erase.mpr ⟨fun h => disjoint_left.mp (hcomp_disj c' c₀ (ne_of_mem_erase hc')) hXc' (h ▸ hT₀c),
          (mem_filter.mp hXc').1⟩
      have hle := card_le_card hbi_sub
      rw [card_erase_of_mem hT₀H, hH13, card_biUnion (fun c₁ _ c₂ _ hne => hcomp_disj c₁ c₂ hne)] at hle
      have hge20 : 20 ≤ ∑ c' ∈ OC.erase c₀, (compSet c').card := by
        calc 20 = 4 * 5 := by norm_num
          _ = (OC.erase c₀).card * 5 := by rw [card_erase_of_mem hc₀OC, hOC_card, hk5]
          _ = ∑ _c' ∈ OC.erase c₀, 5 := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ c' ∈ OC.erase c₀, (compSet c').card := sum_le_sum hge5
      omega
    · -- No odd component has size 1, so all 5 have size ≥ 3, giving 15 ≤ 13
      push Not at hex1
      have hge3 : ∀ c ∈ OC, 3 ≤ (compSet c).card := fun c hc => by
        have hodd := hOC_odd c hc; have hne1 := hex1 c hc
        rcases hodd with ⟨m, hm⟩; omega
      have hbi_sub : OC.biUnion compSet ⊆ H := fun X hX => by
        obtain ⟨c, _, hXc⟩ := mem_biUnion.mp hX; exact (mem_filter.mp hXc).1
      have hle := card_le_card hbi_sub
      rw [hH13, card_biUnion (fun c₁ _ c₂ _ hne => hcomp_disj c₁ c₂ hne)] at hle
      have hge15 : 15 ≤ ∑ c ∈ OC, (compSet c).card := by
        calc 15 = 5 * 3 := by norm_num
          _ = OC.card * 3 := by rw [hOC_card, hk5]
          _ = ∑ _c ∈ OC, 3 := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ c ∈ OC, (compSet c).card := sum_le_sum hge3
      omega
  -- Case 3: s ≤ 2 (hence every A ∈ H has deg_disj_H(A) ≥ 3 - s ≥ 1)
  have hs_le2 : s ≤ 2 := by omega
  have hdeg_disj_H : ∀ A ∈ H, 3 - s ≤ (H.filter fun B => Disjoint A B).card := by
    intro A hAH
    have hK3 := deg_disj_ge_three h3 hlin hK16 (hHK hAH)
    have hsub : K.filter (fun B => Disjoint A B) ⊆ (H.filter fun B => Disjoint A B) ∪ (K \ H) := by
      intro B hB
      by_cases hBH : B ∈ H
      · exact mem_union_left _ (mem_filter.mpr ⟨hBH, (mem_filter.mp hB).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hB).1, hBH⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset hHK, hK16] at hle
    omega
  -- Every odd component c has an edge (A, B), so by 9-Cross-Pair Lemma, (H \ compSet c).card ≤ 9
  have hcomp_lb : ∀ c ∈ OC, H.card - 9 ≤ (compSet c).card := by
    intro c hc
    obtain ⟨A, hAc⟩ := card_pos.mp (hOC_odd c hc).pos
    have hAH : A ∈ H := (mem_filter.mp hAc).1
    have hpos : 0 < (H.filter fun B => Disjoint A B).card := by
      have := hdeg_disj_H A hAH; omega
    obtain ⟨B, hB⟩ := card_pos.mp hpos
    have hBH : B ∈ H := (mem_filter.mp hB).1
    have hAB_disj : Disjoint A B := (mem_filter.mp hB).2
    have hAB_ne : A ≠ B := fun h => by
      subst h; obtain ⟨x, hx⟩ := card_pos.mp (by rw [h3 A (hHK hAH)]; omega : 0 < A.card)
      exact disjoint_left.mp hAB_disj hx hx
    have hBc : B ∈ compSet c := by
      have hadj : G.Adj ⟨A, hAH⟩ ⟨B, hBH⟩ := ⟨fun h => hAB_ne (congrArg Subtype.val h), hAB_disj⟩
      have hmA := (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨A, hAH⟩).mp (mem_filter.mp hAc).2.choose_spec
      exact mem_filter.mpr ⟨hBH, hBH, (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨B, hBH⟩).mpr
        ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans hmA)⟩
    have hsub : H \ compSet c ⊆ K.filter (fun T => (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty) := by
      intro T hT
      have hTs := mem_sdiff.mp hT
      let cT := G.connectedComponentMk ⟨T, hTs.1⟩
      have hTc : T ∈ compSet cT := mem_filter.mpr ⟨hTs.1, hTs.1, (SimpleGraph.ConnectedComponent.mem_supp_iff cT _).mpr rfl⟩
      have hne : cT ≠ c := fun h => hTs.2 (h ▸ hTc)
      exact mem_filter.mpr ⟨hHK hTs.1, hcomp_inter cT c hne T hTc A hAc, hcomp_inter cT c hne T hTc B hBc⟩
    have hle := (card_le_card hsub).trans (cross_pairs_card_le hlin hAB_disj)
    have hcs : compSet c ⊆ H := filter_subset _ _
    rw [h3 A (hHK hAH), h3 B (hHK hBH), card_sdiff_of_subset hcs] at hle
    omega
  by_cases hs2 : s = 2
  · -- H.card = 14, k ≥ 4, every odd component has card ≥ 5 -> 20 ≤ 14
    have hbi_sub : OC.biUnion compSet ⊆ H := fun X hX => by
      obtain ⟨c, _, hXc⟩ := mem_biUnion.mp hX; exact (mem_filter.mp hXc).1
    have hle := card_le_card hbi_sub
    rw [card_biUnion (fun c₁ _ c₂ _ hne => hcomp_disj c₁ c₂ hne)] at hle
    have hge20 : 20 ≤ ∑ c ∈ OC, (compSet c).card := by
      calc 20 ≤ k * 5 := by omega
        _ = OC.card * 5 := by rw [hOC_card]
        _ = ∑ _c ∈ OC, 5 := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ c ∈ OC, (compSet c).card := sum_le_sum fun c hc => by have := hcomp_lb c hc; omega
    omega
  by_cases hs1 : s = 1
  · -- H.card = 15, k ≥ 3, every odd component has card ≥ 6 and odd -> ≥ 7 -> 21 ≤ 15
    have hbi_sub : OC.biUnion compSet ⊆ H := fun X hX => by
      obtain ⟨c, _, hXc⟩ := mem_biUnion.mp hX; exact (mem_filter.mp hXc).1
    have hle := card_le_card hbi_sub
    rw [card_biUnion (fun c₁ _ c₂ _ hne => hcomp_disj c₁ c₂ hne)] at hle
    have hge21 : 21 ≤ ∑ c ∈ OC, (compSet c).card := by
      calc 21 ≤ k * 7 := by omega
        _ = OC.card * 7 := by rw [hOC_card]
        _ = ∑ _c ∈ OC, 7 := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ c ∈ OC, (compSet c).card := sum_le_sum fun c hc => by
            have h6 := hcomp_lb c hc; rcases hOC_odd c hc with ⟨m, hm⟩; omega
    omega
  -- s = 0: H.card = 16, k ≥ 2, every odd component has card ≥ 7 -> at least one odd component C₁ has card = 7
  have hs0 : s = 0 := by omega
  have hH16' : H.card = 16 := by omega
  have h2le : 2 ≤ OC.card := by omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := one_lt_card.mp (by omega : 1 < OC.card)
  have hc1_ge7 : 7 ≤ (compSet c₁).card := by have := hcomp_lb c₁ hc₁; omega
  have hc2_ge7 : 7 ≤ (compSet c₂).card := by have := hcomp_lb c₂ hc₂; omega
  have hsum_le16 : (compSet c₁).card + (compSet c₂).card ≤ 16 := by
    rw [← card_union_of_disjoint (hcomp_disj c₁ c₂ hc12)]
    exact hH16' ▸ card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hex7 : ∃ c ∈ OC, (compSet c).card = 7 := by
    by_cases h1 : (compSet c₁).card = 7
    · exact ⟨c₁, hc₁, h1⟩
    · rcases hOC_odd c₁ hc₁ with ⟨m₁, hm₁⟩
      rcases hOC_odd c₂ hc₂ with ⟨m₂, hm₂⟩
      exact ⟨c₂, hc₂, by omega⟩
  obtain ⟨C₁, hC₁OC, hC₁7⟩ := hex7
  obtain ⟨A₁, hA₁c⟩ := card_pos.mp (by omega : 0 < (compSet C₁).card)
  have hA₁H : A₁ ∈ H := (mem_filter.mp hA₁c).1
  set N₁ := H.filter fun B => Disjoint A₁ B
  have hN₁_ge3 : 3 ≤ N₁.card := by have := hdeg_disj_H A₁ hA₁H; change 3 - s ≤ N₁.card at this; omega
  have hN₁_sub : N₁ ⊆ compSet C₁ := by
    intro B hB
    have hBH := (mem_filter.mp hB).1; have hdisj := (mem_filter.mp hB).2
    have hne : A₁ ≠ B := fun h => by
      subst h; obtain ⟨x, hx⟩ := card_pos.mp (by rw [h3 A₁ (hHK hA₁H)]; omega : 0 < A₁.card)
      exact disjoint_left.mp hdisj hx hx
    have hadj : G.Adj ⟨A₁, hA₁H⟩ ⟨B, hBH⟩ := ⟨fun h => hne (congrArg Subtype.val h), hdisj⟩
    have hm1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ ⟨A₁, hA₁H⟩).mp (mem_filter.mp hA₁c).2.choose_spec
    exact mem_filter.mpr ⟨hBH, hBH, (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ ⟨B, hBH⟩).mpr
      ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans hm1)⟩
  set Out := H \ compSet C₁
  have hOut9 : Out.card = 9 := by rw [card_sdiff_of_subset (filter_subset _ _), hH16', hC₁7]
  -- Any two distinct blocks A₂, A₃ ∈ N₁ must be disjoint
  have hN₁_pw_disj : ∀ A₂ ∈ N₁, ∀ A₃ ∈ N₁, A₂ ≠ A₃ → Disjoint A₂ A₃ := by
    intro A₂ hA₂ A₃ hA₃ h23
    by_contra hnot
    obtain ⟨x, hx⟩ := not_disjoint_iff.mp hnot
    have hx2 : x ∈ A₂ := hx.1; have hx3 : x ∈ A₃ := hx.2
    have hA₂H : A₂ ∈ H := (mem_filter.mp hA₂).1; have hA₃H : A₃ ∈ H := (mem_filter.mp hA₃).1
    have hA₁A₂ : Disjoint A₁ A₂ := (mem_filter.mp hA₂).2
    have hOut_hit : ∀ T ∈ Out, (T ∩ A₁).Nonempty ∧ (T ∩ A₂).Nonempty ∧ (T ∩ A₃).Nonempty := by
      intro T hT
      have hTs := mem_sdiff.mp hT
      let cT := G.connectedComponentMk ⟨T, hTs.1⟩
      have hTc : T ∈ compSet cT := mem_filter.mpr ⟨hTs.1, hTs.1, (SimpleGraph.ConnectedComponent.mem_supp_iff cT _).mpr rfl⟩
      have hne : cT ≠ C₁ := fun h => hTs.2 (h ▸ hTc)
      exact ⟨hcomp_inter cT C₁ hne T hTc A₁ hA₁c,
        hcomp_inter cT C₁ hne T hTc A₂ (hN₁_sub hA₂),
        hcomp_inter cT C₁ hne T hTc A₃ (hN₁_sub hA₃)⟩
    have h1_le3 : (Out.filter (x ∈ ·)).card ≤ 3 := by
      have hsub : Out.filter (x ∈ ·) ⊆ K.filter (fun T => (T ∩ {x}).Nonempty ∧ (T ∩ A₁).Nonempty) := by
        intro T hT; have hT' := mem_filter.mp hT
        exact mem_filter.mpr ⟨hHK (mem_sdiff.mp hT'.1).1,
          ⟨x, mem_inter.mpr ⟨hT'.2, mem_singleton_self x⟩⟩, (hOut_hit T hT'.1).1⟩
      have hx_notA₁ : Disjoint ({x} : Block) A₁ :=
        disjoint_singleton_left.mpr (fun hx1 => disjoint_left.mp hA₁A₂ hx1 hx2)
      have hle := (card_le_card hsub).trans (cross_pairs_card_le hlin hx_notA₁)
      rw [card_singleton, h3 A₁ (hHK hA₁H)] at hle; omega
    have h2_le4 : (Out.filter (x ∉ ·)).card ≤ 4 := by
      have hdisj23 : Disjoint (A₂.erase x) (A₃.erase x) := by
        rw [disjoint_left]; intro w hw2 hw3
        have hw2' := mem_erase.mp hw2; have hw3' := mem_erase.mp hw3
        exact h23 (pair_eq_block_of_lin hlin hw2'.1 (hHK hA₂H) (hHK hA₃H) hw2'.2 hx2 hw3'.2 hx3)
      have hsub : Out.filter (x ∉ ·) ⊆ K.filter (fun T => (T ∩ A₂.erase x).Nonempty ∧ (T ∩ A₃.erase x).Nonempty) := by
        intro T hT; have hT' := mem_filter.mp hT
        obtain ⟨y, hy⟩ := (hOut_hit T hT'.1).2.1
        obtain ⟨z, hz⟩ := (hOut_hit T hT'.1).2.2
        have hy' := mem_inter.mp hy; have hz' := mem_inter.mp hz
        exact mem_filter.mpr ⟨hHK (mem_sdiff.mp hT'.1).1,
          ⟨y, mem_inter.mpr ⟨hy'.1, mem_erase.mpr ⟨fun h => hT'.2 (h ▸ hy'.1), hy'.2⟩⟩⟩,
          ⟨z, mem_inter.mpr ⟨hz'.1, mem_erase.mpr ⟨fun h => hT'.2 (h ▸ hz'.1), hz'.2⟩⟩⟩⟩
      have hle := (card_le_card hsub).trans (cross_pairs_card_le hlin hdisj23)
      rw [card_erase_of_mem hx2, card_erase_of_mem hx3, h3 A₂ (hHK hA₂H), h3 A₃ (hHK hA₃H)] at hle
      omega
    have hsp := Finset.card_filter_add_card_filter_not (s := Out) (p := fun T => x ∈ T)
    rw [hOut9] at hsp; omega
  -- Pick 3 distinct blocks A₂, A₃, A₄ ∈ N₁: then {A₁, A₂, A₃, A₄} are 4 pairwise-disjoint blocks!
  obtain ⟨S3, hS3sub, hS3card⟩ := exists_subset_card_eq hN₁_ge3
  obtain ⟨A₂, A₃, A₄, h23, h24, h34, hS3eq⟩ := card_eq_three.mp hS3card
  have hA₂ : A₂ ∈ N₁ := hS3sub (hS3eq.symm ▸ mem_insert_self A₂ {A₃, A₄})
  have hA₃ : A₃ ∈ N₁ := hS3sub (hS3eq.symm ▸ mem_insert_of_mem (mem_insert_self A₃ {A₄}))
  have hA₄ : A₄ ∈ N₁ := hS3sub (hS3eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self A₄)))
  obtain ⟨T, hTOut⟩ := card_pos.mp (by omega : 0 < Out.card)
  have hTs := mem_sdiff.mp hTOut
  let cT := G.connectedComponentMk ⟨T, hTs.1⟩
  have hTc : T ∈ compSet cT := mem_filter.mpr ⟨hTs.1, hTs.1, (SimpleGraph.ConnectedComponent.mem_supp_iff cT _).mpr rfl⟩
  have hneT : cT ≠ C₁ := fun h => hTs.2 (h ▸ hTc)
  obtain ⟨x₁, hx₁⟩ := hcomp_inter cT C₁ hneT T hTc A₁ hA₁c
  obtain ⟨x₂, hx₂⟩ := hcomp_inter cT C₁ hneT T hTc A₂ (hN₁_sub hA₂)
  obtain ⟨x₃, hx₃⟩ := hcomp_inter cT C₁ hneT T hTc A₃ (hN₁_sub hA₃)
  obtain ⟨x₄, hx₄⟩ := hcomp_inter cT C₁ hneT T hTc A₄ (hN₁_sub hA₄)
  have hx₁' := mem_inter.mp hx₁; have hx₂' := mem_inter.mp hx₂
  have hx₃' := mem_inter.mp hx₃; have hx₄' := mem_inter.mp hx₄
  have h12 : x₁ ≠ x₂ := fun h => disjoint_left.mp (mem_filter.mp hA₂).2 hx₁'.2 (h ▸ hx₂'.2)
  have h13 : x₁ ≠ x₃ := fun h => disjoint_left.mp (mem_filter.mp hA₃).2 hx₁'.2 (h ▸ hx₃'.2)
  have h14 : x₁ ≠ x₄ := fun h => disjoint_left.mp (mem_filter.mp hA₄).2 hx₁'.2 (h ▸ hx₄'.2)
  have h23' : x₂ ≠ x₃ := fun h => disjoint_left.mp (hN₁_pw_disj A₂ hA₂ A₃ hA₃ h23) hx₂'.2 (h ▸ hx₃'.2)
  have h24' : x₂ ≠ x₄ := fun h => disjoint_left.mp (hN₁_pw_disj A₂ hA₂ A₄ hA₄ h24) hx₂'.2 (h ▸ hx₄'.2)
  have h34' : x₃ ≠ x₄ := fun h => disjoint_left.mp (hN₁_pw_disj A₃ hA₃ A₄ hA₄ h34) hx₃'.2 (h ▸ hx₄'.2)
  have hsub4 : ({x₁, x₂, x₃, x₄} : Block) ⊆ T := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hx₁'.1
    · exact hx₂'.1
    · exact hx₃'.1
    · exact hx₄'.1
  have h4le : 4 ≤ T.card := by
    have h4eq : ({x₁, x₂, x₃, x₄} : Block).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h34']
      · simp [h23', h24']
      · simp [h12, h13, h14]
    exact h4eq ▸ card_le_card hsub4
  have := h3 T (hHK hTs.1); omega

/-- Encoding of a `Finset (Fin 12)` into `ℕ`, injective for ordering pairs. -/
private noncomputable def enc12 (A : Block) : ℕ := (Fintype.equivFin Block A).val

private lemma enc12_injective : Function.Injective enc12 :=
  Fin.val_injective.comp (Fintype.equivFin Block).injective

/-- **Exact `8`-Pair-Coloring Theorem**: every linear `3`-uniform hypergraph `K` on `Fin 12` with
`K.card = 16` admits a proper `8`-coloring `c₃ : K → Fin 8` whose color classes each have size `2`
(two disjoint triples covering `6` vertices, leaving `6` uncovered vertices). -/
theorem pair_color_8_of_card_16 (K : Finset (Finset (Fin 12)))
    (h3 : ∀ A ∈ K, A.card = 3)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hK16 : K.card = 16) :
    ∃ c3 : K → Fin 8,
      (∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin 8, (K.attach.filter fun A => c3 A = γ).card = 2) := by
  let V := {A : Block // A ∈ K}
  have hno_tutte : ∀ U : Set V, ¬ (disjGraph K).IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set GU := ((⊤ : (disjGraph K).Subgraph).deleteVerts U).coe
    let H : Space := K.filter (fun A => ∀ hA : A ∈ K, (⟨A, hA⟩ : V) ∉ U)
    have hHK : H ⊆ K := filter_subset _ _
    have hU_card : U.ncard = 16 - H.card := by
      let Uc : Set V := Set.univ \ U
      have hdisj_u : Disjoint Uc U := disjoint_sdiff_self_left
      have hadd := Set.ncard_union_eq hdisj_u
        (Set.toFinite _) (Set.toFinite _)
      rw [Set.sdiff_union_of_subset (Set.subset_univ U), Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_coe, hK16] at hadd
      have hUc_eq : Uc.ncard = H.card := by
        have hbij : Uc = (fun A : {A // A ∈ H} => (⟨A.1, hHK A.2⟩ : V)) '' Set.univ := by
          ext x; simp only [Uc, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_image]
          constructor
          · intro hxU; exact ⟨⟨x.1, mem_filter.mpr ⟨x.2, fun _ => hxU⟩⟩, Subtype.ext rfl⟩
          · rintro ⟨⟨A, hAH⟩, rfl⟩; exact (mem_filter.mp hAH).2 (hHK hAH)
        have hinj_emb : Function.Injective (fun A : {A // A ∈ H} => (⟨A.1, hHK A.2⟩ : V)) :=
          fun a b h => Subtype.ext (congrArg (Subtype.val : V → Block) h)
        rw [hbij, Set.ncard_image_of_injective _ hinj_emb,
          Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
      omega
    have hV_eq : ∀ x : ((⊤ : (disjGraph K).Subgraph).deleteVerts U).verts,
        x.1.1 ∈ H := fun x => mem_filter.mpr ⟨x.1.2, fun _ => x.2.2⟩
    let iso : GU ≃g disjGraph H := {
      toFun := fun x => ⟨x.1.1, hV_eq x⟩
      invFun := fun A => ⟨⟨A.1, hHK A.2⟩, by
        rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
        exact ⟨trivial, (mem_filter.mp A.2).2 (hHK A.2)⟩⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := by
        intro x y; constructor
        · intro hadj
          refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, y.2.2, ?_⟩)
          exact ⟨fun h => hadj.1 (Subtype.ext (congrArg (Subtype.val : V → Block) h)), hadj.2⟩
        · intro hadj
          have hadj' : ((⊤ : (disjGraph K).Subgraph).deleteVerts U).Adj x.1 y.1 := hadj
          have hg : (disjGraph K).Adj x.1 y.1 := hadj'.adj_sub
          exact ⟨fun h => hg.1 (Subtype.ext (congrArg (Subtype.val : {A // A ∈ H} → Block) h)), hg.2⟩
    }
    have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
      let f : GU.ConnectedComponent → (disjGraph H).ConnectedComponent := fun c => c.map iso.toHom
      have hf_inj : Function.Injective f := by
        intro c₁ c₂ hEq
        obtain ⟨x₁, hx₁⟩ := c₁.nonempty_supp; obtain ⟨x₂, hx₂⟩ := c₂.nonempty_supp
        have hc₁ := ((SimpleGraph.ConnectedComponent.mem_supp_iff c₁ x₁).mp hx₁).symm
        have hc₂ := ((SimpleGraph.ConnectedComponent.mem_supp_iff c₂ x₂).mp hx₂).symm
        rw [hc₁, hc₂] at hEq ⊢
        dsimp only [f] at hEq
        simp only [SimpleGraph.ConnectedComponent.map_mk] at hEq
        rw [SimpleGraph.ConnectedComponent.eq] at hEq ⊢
        simpa using hEq.map iso.symm.toHom
      have hsupp_card : ∀ c : GU.ConnectedComponent, (f c).supp.ncard = c.supp.ncard := by
        intro c; obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
        have hc := ((SimpleGraph.ConnectedComponent.mem_supp_iff c x₀).mp hx₀).symm
        rw [hc]
        have himg : (f (GU.connectedComponentMk x₀)).supp = iso '' (GU.connectedComponentMk x₀).supp := by
          ext y; simp only [f, SimpleGraph.ConnectedComponent.map_mk,
            SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
            Set.mem_image]
          constructor
          · intro hr; exact ⟨iso.symm y, by simpa using hr.map iso.symm.toHom, iso.apply_symm_apply y⟩
          · rintro ⟨x, hx, rfl⟩; exact hx.map iso.toHom
        rw [himg, Set.ncard_image_of_injective _ iso.injective]
      have hf_img : f '' GU.oddComponents = (disjGraph H).oddComponents := by
        ext d'; simp only [Set.mem_image, SimpleGraph.oddComponents, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨c, hc, rfl⟩; rwa [hsupp_card c]
        · intro hd'; obtain ⟨y₀, hy₀⟩ := d'.nonempty_supp
          have hd'eq := ((SimpleGraph.ConnectedComponent.mem_supp_iff d' y₀).mp hy₀).symm
          refine ⟨GU.connectedComponentMk (iso.symm y₀), ?_, ?_⟩
          · rw [← hsupp_card]; change Odd (f _).supp.ncard
            have hfe : f (GU.connectedComponentMk (iso.symm y₀)) = d' := by
              rw [hd'eq]; change (disjGraph H).connectedComponentMk (iso (iso.symm y₀)) = _; rw [iso.apply_symm_apply]
            rwa [hfe]
          · rw [hd'eq]; change (disjGraph H).connectedComponentMk (iso (iso.symm y₀)) = _; rw [iso.apply_symm_apply]
      rw [← hf_img, Set.ncard_image_of_injective _ hf_inj]
    have hbound := no_tutte_violator_card_16 h3 hlin hK16 H hHK
    omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hmate_ex : ∀ x : V, ∃! y, M.Adj x y := fun x => hM.1 (hM.2 x)
  let mate : V → V := fun x => (hmate_ex x).choose
  have hmate_adj : ∀ x : V, M.Adj x (mate x) := fun x => (hmate_ex x).choose_spec.1
  have hmate_uniq : ∀ x y : V, M.Adj x y → y = mate x := fun x y h => (hmate_ex x).choose_spec.2 y h
  have hmate_inv : ∀ x : V, mate (mate x) = x := fun x => (hmate_uniq (mate x) x (hmate_adj x).symm).symm
  have hmate_disj : ∀ x : V, x ≠ mate x ∧ Disjoint x.1 (mate x).1 := fun x => M.adj_sub (hmate_adj x)
  -- Pick the canonical representative (smaller enc12) in each matched pair
  let Reps : Finset V := univ.filter (fun x : V => enc12 x.1 < enc12 (mate x).1)
  have hReps_card : Reps.card = 8 := by
    let Other : Finset V := univ.filter (fun x : V => enc12 (mate x).1 < enc12 x.1)
    have hdisj : Disjoint Reps Other := by
      rw [disjoint_left]; intro x h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : Reps ∪ Other = univ := by
      ext x; simp only [Reps, Other, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have hne : enc12 x.1 ≠ enc12 (mate x).1 := fun h =>
        (hmate_disj x).1 (Subtype.ext (enc12_injective h))
      omega
    have heq_card : Reps.card = Other.card := by
      refine card_bij (fun x _ => mate x) ?_ ?_ ?_
      · intro x hx; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hmate_inv]; exact (mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; have := congrArg mate h; rwa [hmate_inv, hmate_inv] at this
      · intro y hy; refine ⟨mate y, mem_filter.mpr ⟨mem_univ _, ?_⟩, hmate_inv y⟩
        rw [hmate_inv]; exact (mem_filter.mp hy).2
    have htot : Reps.card + Other.card = 16 := by
      rw [← card_union_of_disjoint hdisj, hun, card_univ, Fintype.card_coe, hK16]
    omega
  let e : Reps ≃ Fin 8 := Fintype.equivFinOfCardEq (by simp [hReps_card])
  let canon : V → Reps := fun x =>
    if hx : x ∈ Reps then ⟨x, hx⟩
    else ⟨mate x, mem_filter.mpr ⟨mem_univ _, by
      have hne : enc12 x.1 ≠ enc12 (mate x).1 := fun h =>
        (hmate_disj x).1 (Subtype.ext (enc12_injective h))
      have hnot : ¬ (enc12 x.1 < enc12 (mate x).1) := fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [hmate_inv]; omega⟩⟩
  let c3 : K → Fin 8 := fun x => e (canon x)
  refine ⟨c3, ?_, ?_⟩
  · intro A B hAB hint hceq
    have hcan : canon A = canon B := e.injective hceq
    have hval : (canon A).1 = (canon B).1 := congrArg Subtype.val hcan
    by_cases hA : A ∈ Reps <;> by_cases hB : B ∈ Reps
    · simp only [canon, hA, hB, dite_true] at hval; exact hAB hval
    · simp only [canon, hA, hB, dite_true, dite_false] at hval
      obtain ⟨w, hw⟩ := hint
      exact disjoint_left.mp (hmate_disj B).2 (mem_inter.mp hw).2 (hval ▸ (mem_inter.mp hw).1)
    · simp only [canon, hA, hB, dite_true, dite_false] at hval
      obtain ⟨w, hw⟩ := hint
      exact disjoint_left.mp (hmate_disj A).2 (mem_inter.mp hw).1 (hval.symm ▸ (mem_inter.mp hw).2)
    · simp only [canon, hA, hB, dite_false] at hval
      have := congrArg mate hval; rw [hmate_inv, hmate_inv] at this; exact hAB this
  · intro γ
    set r : Reps := e.symm γ
    have hfilt : K.attach.filter (fun A => c3 A = γ) = ({r.1, mate r.1} : Finset V) := by
      ext x; simp only [c3, mem_filter, mem_attach, true_and, mem_insert, mem_singleton]
      constructor
      · intro hx
        have hcan : canon x = r := by rw [← e.symm_apply_apply (canon x), hx]
        have hval : (canon x).1 = r.1 := congrArg Subtype.val hcan
        by_cases hxR : x ∈ Reps
        · simp only [canon, hxR, dite_true] at hval; exact Or.inl hval
        · simp only [canon, hxR, dite_false] at hval
          have := congrArg mate hval; rw [hmate_inv] at this; exact Or.inr this
      · rintro (rfl | rfl)
        · have hr : r.1 ∈ Reps := r.2
          change e (canon r.1) = γ
          simp only [canon, hr, dite_true]; exact e.apply_symm_apply γ
        · have hmr : mate r.1 ∉ Reps := by
            intro h; have h1 := (mem_filter.mp r.2).2; have h2 := (mem_filter.mp h).2
            rw [hmate_inv] at h2; omega
          change e (canon (mate r.1)) = γ
          have hcm : canon (mate r.1) = r := by
            apply Subtype.ext; simp only [canon, hmr, dite_false, hmate_inv]
          rw [hcm]; exact e.apply_symm_apply γ
    rw [hfilt, card_pair (hmate_disj r.1).1]


/- ## Section 3: Exact Degree-Profile & Handshaking Bounds on `H4` -/

private lemma deg_E2_add_two_L3_eq_11 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) (v : Fin 12) :
    deg (E2 L) v + 2 * deg (L3 L) v = 11 := by
  have h11 := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hfe2 : L.filter (fun e => e.card = 2 ∧ v ∈ e) = inc (E2 L) v := by
    ext b; simp only [inc, E2, mem_filter]; tauto
  have hfe3 : L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) = inc (L3 L) v := by
    ext b; simp only [inc, L3, mem_filter]; tauto
  rw [hfe2, hfe3] at h11
  have hpt : ∀ a ∈ inc (L3 L) v, a.card - 1 = 2 := fun a ha => by
    have h3 := (mem_filter.mp (mem_filter.mp ha).1).2
    have hle := hle3 a (mem_filter.mp (mem_filter.mp ha).1).1; omega
  rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm] at h11
  exact h11

private lemma card_E2_eq_18 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34) (hL3_16 : (L3 L).card = 16) :
    (E2 L).card = 18 := by
  have hdisj : Disjoint (E2 L) (L3 L) := by
    rw [disjoint_left]; intro b h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hun : E2 L ∪ L3 L = L := by
    ext b; simp only [E2, L3, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hb; have h2 := hsize b hb; have h3 := hle3 b hb
      by_cases h : b.card = 2
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, by omega⟩
  have hadd : (E2 L).card + (L3 L).card = L.card := by
    rw [← card_union_of_disjoint hdisj, hun]
  omega

private lemma sum_deg_eq_sum_card (S : Space) :
    ∑ v : Fin 12, deg S v = ∑ b ∈ S, b.card := by
  simp only [deg, inc, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have h : ∑ v : Fin 12, (if v ∈ b then 1 else 0) = (univ.filter (fun v : Fin 12 => v ∈ b)).card := by
    rw [card_eq_sum_ones, sum_filter]
  have h2 : univ.filter (fun v : Fin 12 => v ∈ b) = b := by ext v; simp
  rw [h, h2, card_eq_sum_ones]

private lemma sum_deg_E2_eq_36 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34) (hL3_16 : (L3 L).card = 16) :
    ∑ v : Fin 12, deg (E2 L) v = 36 := by
  rw [sum_deg_eq_sum_card]
  have hpt : ∀ e ∈ E2 L, e.card = 2 := fun e he => (mem_filter.mp he).2
  rw [sum_congr rfl hpt, sum_const, smul_eq_mul, card_E2_eq_18 hsize hle3 hL34 hL3_16]

private lemma sum_deficiency_eq_12 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) (hL3_16 : (L3 L).card = 16) :
    ∑ v : Fin 12, (5 - deg (L3 L) v) = 12 := by
  have hsum3 : ∑ v : Fin 12, deg (L3 L) v = 48 := by
    rw [sum_deg_eq_sum_card]
    have hpt : ∀ b ∈ L3 L, b.card = 3 := fun b hb => card_eq_three_of_mem_L3 hle3 hb
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hL3_16]
  have hpt : ∀ v ∈ (univ : Block), (5 - deg (L3 L) v) + deg (L3 L) v = 5 := fun v _ => by
    have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
  have hs := sum_congr rfl hpt
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hsum3] at hs
  omega

/-- At most one vertex in `Fin 12` can have `deg_{L₃}(v) = 1` when `|L₃| = 16`. -/
theorem card_deg3_eq_one_le_one (L : Finset (Finset (Fin 12)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL3_16 : (L.filter fun b => 3 ≤ b.card).card = 16) :
    (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 1).card ≤ 1 := by
  by_contra hgt
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (Nat.lt_of_not_le hgt)
  have hu1 : deg (L3 L) u = 1 := by
    have heq : inc (L3 L) u = L.filter fun b => 3 ≤ b.card ∧ u ∈ b := by
      ext b; simp only [inc, L3, mem_filter]; tauto
    dsimp [deg]; rw [heq]; exact (mem_filter.mp hu).2
  have hv1 : deg (L3 L) v = 1 := by
    have heq : inc (L3 L) v = L.filter fun b => 3 ≤ b.card ∧ v ∈ b := by
      ext b; simp only [inc, L3, mem_filter]; tauto
    dsimp [deg]; rw [heq]; exact (mem_filter.mp hv).2
  set W : Block := univ \ ({u, v} : Block)
  have hW10 : W.card = 10 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_pair huv]
  set Kin : Space := (L3 L).filter (fun A => A ⊆ W)
  have hsub_all : L3 L ⊆ Kin ∪ (inc (L3 L) u ∪ inc (L3 L) v) := by
    intro A hA
    by_cases hAu : u ∈ A
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hA, hAu⟩))
    by_cases hAv : v ∈ A
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hA, hAv⟩))
    refine mem_union_left _ (mem_filter.mpr ⟨hA, fun w hwA => mem_sdiff.mpr ⟨mem_univ w, ?_⟩⟩)
    rw [mem_insert, mem_singleton]; rintro (rfl | rfl)
    · exact hAu hwA
    · exact hAv hwA
  have hKin14 : 14 ≤ Kin.card := by
    have hle := (card_le_card hsub_all).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    change (L3 L).card ≤ Kin.card + (deg (L3 L) u + deg (L3 L) v) at hle
    change (L3 L).card = 16 at hL3_16
    omega
  -- Inside W (10 vertices), each vertex has degree ≤ 4 in Kin (since 2 * deg ≤ 9)
  have hdeg_in : ∀ w ∈ W, deg Kin w ≤ 4 := by
    intro w hwW
    have hdisj : Set.PairwiseDisjoint (inc Kin w : Set Block) (fun A => A.erase w) := by
      intro A hA B hB hne; rw [Function.onFun, disjoint_left]; intro z hzA hzB
      have hA' := mem_filter.mp (mem_coe.mp hA); have hB' := mem_filter.mp (mem_coe.mp hB)
      exact hne (pair_eq_block_of_lin hlin (mem_erase.mp hzA).1
        (mem_filter.mp (mem_filter.mp hA'.1).1).1 (mem_filter.mp (mem_filter.mp hB'.1).1).1
        (mem_erase.mp hzA).2 hA'.2 (mem_erase.mp hzB).2 hB'.2)
    have hsub : (inc Kin w).biUnion (fun A => A.erase w) ⊆ W.erase w := by
      intro z hz; obtain ⟨A, hA, hzA⟩ := mem_biUnion.mp hz
      exact mem_erase.mpr ⟨(mem_erase.mp hzA).1, (mem_filter.mp (mem_filter.mp hA).1).2 (mem_erase.mp hzA).2⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem hwW, hW10, card_biUnion hdisj] at hle
    have hpt : ∀ A ∈ inc Kin w, (A.erase w).card = 2 := fun A hA => by
      rw [card_erase_of_mem (mem_filter.mp hA).2,
        card_eq_three_of_mem_L3 hle3 (mem_filter.mp (mem_filter.mp hA).1).1]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul] at hle
    change (inc Kin w).card ≤ 4; omega
  have hsum_in : ∑ w ∈ W, deg Kin w = 3 * Kin.card := by
    have h1 : ∑ w ∈ W, deg Kin w = ∑ A ∈ Kin, (W.filter fun w => w ∈ A).card := by
      simp only [deg, inc, card_eq_sum_ones, sum_filter]; rw [sum_comm]
    rw [h1]
    have hpt : ∀ A ∈ Kin, (W.filter fun w => w ∈ A).card = 3 := fun A hA => by
      have heq : W.filter (fun w => w ∈ A) = A := by
        ext w; simp only [mem_filter]
        exact ⟨fun h => h.2, fun hw => ⟨(mem_filter.mp hA).2 hw, hw⟩⟩
      rw [heq, card_eq_three_of_mem_L3 hle3 (mem_filter.mp hA).1]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
  have hle40 : ∑ w ∈ W, deg Kin w ≤ 40 := by
    calc _ ≤ ∑ _w ∈ W, 4 := sum_le_sum hdeg_in
      _ = 40 := by rw [sum_const, smul_eq_mul, hW10]
  omega

/-- Handshaking bound on `G₂(L)`: for any `X ⊆ Fin 12`,
`∑_{v ∈ X} deg_{E₂}(v) ≤ 18 + |X|(|X| - 1) / 2`, with strict deficit equal to `e(V \ X, V \ X)`
plus missing edges inside `X`. -/
theorem sum_deg2_subset_le (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34) (hL3_16 : (L.filter fun b => 3 ≤ b.card).card = 16)
    (X : Finset (Fin 12)) :
    ∑ v ∈ X, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 18 + X.card * (X.card - 1) / 2 := by
  have hconv : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = deg (E2 L) v := by
    intro v; congr 1; ext e; simp [inc, E2, mem_filter]; tauto
  simp_rw [hconv]
  -- Partition E2 L into edges with 2, 1, 0 endpoints in X
  set E_in := (E2 L).filter (fun e => e ⊆ X)
  set E_cr := (E2 L).filter (fun e => (e ∩ X).card = 1)
  have hsumX : ∑ v ∈ X, deg (E2 L) v = 2 * E_in.card + E_cr.card := by
    have h1 : ∑ v ∈ X, deg (E2 L) v = ∑ e ∈ E2 L, (e ∩ X).card := by
      simp only [deg, inc, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      have heq : (X.filter fun v => v ∈ e) = e ∩ X := by
        ext v; simp only [mem_filter, mem_inter]; tauto
      rw [← card_eq_sum_ones, ← sum_filter, card_eq_sum_ones] at *
      simp only [← sum_filter, ← card_eq_sum_ones, heq]
    rw [h1]
    have hdisj : Disjoint E_in E_cr := by
      rw [disjoint_left]; intro e h1 h2
      have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp h1).1).2
      have heq : e ∩ X = e := inter_eq_left.mpr (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2; rw [heq, he2] at this; omega
    have hsub : E_in ∪ E_cr ⊆ E2 L := union_subset (filter_subset _ _) (filter_subset _ _)
    have hrest0 : ∀ e ∈ E2 L \ (E_in ∪ E_cr), (e ∩ X).card = 0 := by
      intro e he
      have he' := mem_sdiff.mp he
      have he2 : e.card = 2 := (mem_filter.mp he'.1).2
      have hle2 : (e ∩ X).card ≤ 2 := he2 ▸ card_le_card inter_subset_left
      have hne1 : (e ∩ X).card ≠ 1 := fun h1 => he'.2 (mem_union_right _ (mem_filter.mpr ⟨he'.1, h1⟩))
      have hne2 : (e ∩ X).card ≠ 2 := fun h2 => by
        have heq : e ∩ X = e := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact he'.2 (mem_union_left _ (mem_filter.mpr ⟨he'.1, fun v hv => (mem_inter.mp (heq.symm ▸ hv)).2⟩))
      omega
    rw [← Finset.sum_sdiff hsub, sum_union hdisj, sum_congr rfl hrest0, sum_const_zero, zero_add]
    have h2in : ∑ e ∈ E_in, (e ∩ X).card = 2 * E_in.card := by
      have hpt : ∀ e ∈ E_in, (e ∩ X).card = 2 := fun e he => by
        rw [inter_eq_left.mpr (mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
    have h1cr : ∑ e ∈ E_cr, (e ∩ X).card = E_cr.card := by
      have hpt : ∀ e ∈ E_cr, (e ∩ X).card = 1 := fun e he => (mem_filter.mp he).2
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one]
    rw [h2in, h1cr]
  have hEin_cr : E_in.card + E_cr.card ≤ 18 := by
    have hdisj : Disjoint E_in E_cr := by
      rw [disjoint_left]; intro e h1 h2
      have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp h1).1).2
      have := (mem_filter.mp h2).2; rw [inter_eq_left.mpr (mem_filter.mp h1).2, he2] at this; omega
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
      (card_E2_eq_18 hsize hle3 hL34 hL3_16)
  have hEin_le : E_in.card ≤ X.card * (X.card - 1) / 2 := by
    have hsub_pow : E_in ⊆ X.powersetCard 2 := by
      intro e he; exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2⟩
    calc E_in.card ≤ (X.powersetCard 2).card := card_le_card hsub_pow
      _ = X.card.choose 2 := card_powersetCard 2 X
      _ = X.card * (X.card - 1) / 2 := Nat.choose_two_right X.card
  omega

private lemma deg_profile_bounds {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34) (hL3_16 : (L3 L).card = 16)
    (hw12 : ((L3 L).biUnion id).card = 12) :
    let n1 := (univ.filter fun v : Fin 12 => deg (L3 L) v = 1).card
    let n2 := (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card
    let n3 := (univ.filter fun v : Fin 12 => deg (L3 L) v = 3).card
    (∀ v : Fin 12, 1 ≤ deg (L3 L) v ∧ deg (L3 L) v ≤ 5) ∧
    n1 ≤ 1 ∧ n2 ≤ 3 ∧ (n1 = 1 → n2 ≤ 1) ∧
    4 * n1 + 3 * n2 + 2 * n3 ≤ 12 ∧
    (H5 L).card = n1 + n2 + n3 ∧
    (H5 L).card ≤ 6 ∧
    (n1 = 1 → (H5 L).card ≤ 4) := by
  intro n1 n2 n3
  have hfull : ∀ v : Fin 12, 1 ≤ deg (L3 L) v ∧ deg (L3 L) v ≤ 5 := by
    intro v
    have huniv : (L3 L).biUnion id = univ := eq_univ_of_card _ (by simpa [L3] using hw12)
    obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp (huniv.symm ▸ mem_univ v)
    have h1 : 1 ≤ deg (L3 L) v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hvb⟩⟩
    have h5 : deg (L3 L) v ≤ 5 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
    exact ⟨h1, h5⟩
  have hn1 : n1 ≤ 1 := by
    have h := card_deg3_eq_one_le_one L hlin hle3 hL3_16
    have heq : (univ.filter fun v : Fin 12 => deg (L3 L) v = 1) =
        (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 1) := by
      ext v; rw [mem_filter, mem_filter]
      simp only [mem_univ, true_and, deg, inc, L3]
      have hinner : {b ∈ {b ∈ L | 3 ≤ b.card} | v ∈ b} = {b ∈ L | 3 ≤ b.card ∧ v ∈ b} := by
        ext b; simp only [mem_filter]; tauto
      rw [hinner]
    change (univ.filter fun v : Fin 12 => deg (L3 L) v = 1).card ≤ 1
    rwa [heq]
  have hconv : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = deg (E2 L) v := by
    intro v; congr 1; ext e; simp [inc, E2, mem_filter]; tauto
  have hsub_d2 : ∀ X : Block, ∑ v ∈ X, deg (E2 L) v ≤ 18 + X.card * (X.card - 1) / 2 := by
    intro X; have := sum_deg2_subset_le L hsize hle3 hL34 hL3_16 X; simpa [hconv] using this
  have hn2 : n2 ≤ 3 := by
    by_contra hgt
    obtain ⟨X, hXsub, hX4⟩ := exists_subset_card_eq (by omega : 4 ≤ (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card)
    have hsum := hsub_d2 X
    have hpt : ∀ v ∈ X, deg (E2 L) v = 7 := fun v hv => by
      have h2 := (mem_filter.mp (hXsub hv)).2
      have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hX4] at hsum; omega
  have hn1_n2 : n1 = 1 → n2 ≤ 1 := by
    intro h1eq; by_contra hgt
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (univ.filter fun v : Fin 12 => deg (L3 L) v = 1).card)
    obtain ⟨Y, hYsub, hY2⟩ := exists_subset_card_eq (by omega : 2 ≤ (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card)
    have hu_notY : u ∉ Y := fun huY => by
      have := (mem_filter.mp hu).2; have := (mem_filter.mp (hYsub huY)).2; omega
    set X := insert u Y
    have hX3 : X.card = 3 := by rw [card_insert_of_notMem hu_notY, hY2]
    have hsum := hsub_d2 X
    rw [sum_insert hu_notY] at hsum
    have hu9 : deg (E2 L) u = 9 := by
      have := (mem_filter.mp hu).2; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 u; omega
    have hpt : ∀ v ∈ Y, deg (E2 L) v = 7 := fun v hv => by
      have := (mem_filter.mp (hYsub hv)).2; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
    rw [hu9, sum_congr rfl hpt, sum_const, smul_eq_mul, hY2, hX3] at hsum; omega
  set S1 := univ.filter fun v : Fin 12 => deg (L3 L) v = 1
  set S2 := univ.filter fun v : Fin 12 => deg (L3 L) v = 2
  set S3 := univ.filter fun v : Fin 12 => deg (L3 L) v = 3
  have hd12 : Disjoint S1 S2 := by
    rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
  have hH5_eq : (S1 ∪ S2) ∪ S3 = H5 L := by
    ext v; simp only [S1, S2, S3, H5, mem_union, mem_filter, mem_univ, true_and]
    have hv := (hfull v).1; constructor
    · rintro ((h | h) | h) <;> omega
    · intro hle; interval_cases deg (L3 L) v
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
  have hH5_card : (H5 L).card = n1 + n2 + n3 := by
    rw [← hH5_eq, card_union_of_disjoint hd123, card_union_of_disjoint hd12]
  have hdef12 : 4 * n1 + 3 * n2 + 2 * n3 ≤ 12 := by
    have h1 := sum_deficiency_eq_12 hsize hlin hcov hle3 hL3_16
    have hsub := sum_le_sum_of_subset_of_nonneg (f := fun v => 5 - deg (L3 L) v) (subset_univ (H5 L)) (fun _ _ _ => Nat.zero_le _)
    rw [h1, ← hH5_eq, sum_union hd123, sum_union hd12] at hsub
    have hpt1 : ∀ v ∈ S1, 5 - deg (L3 L) v = 4 := fun v hv => by have := (mem_filter.mp hv).2; omega
    have hs1 : ∑ v ∈ S1, (5 - deg (L3 L) v) = 4 * n1 := by
      rw [sum_congr rfl hpt1, sum_const, smul_eq_mul, mul_comm]
    have hpt2 : ∀ v ∈ S2, 5 - deg (L3 L) v = 3 := fun v hv => by have := (mem_filter.mp hv).2; omega
    have hs2 : ∑ v ∈ S2, (5 - deg (L3 L) v) = 3 * n2 := by
      rw [sum_congr rfl hpt2, sum_const, smul_eq_mul, mul_comm]
    have hpt3 : ∀ v ∈ S3, 5 - deg (L3 L) v = 2 := fun v hv => by have := (mem_filter.mp hv).2; omega
    have hs3 : ∑ v ∈ S3, (5 - deg (L3 L) v) = 2 * n3 := by
      rw [sum_congr rfl hpt3, sum_const, smul_eq_mul, mul_comm]
    rw [hs1, hs2, hs3] at hsub; exact hsub
  have hn1_H5 : n1 = 1 → (H5 L).card ≤ 4 := by
    intro h1eq
    have hn2_1 := hn1_n2 h1eq
    by_contra hgt
    have h5 : (H5 L).card = 5 := by omega
    have hn2_0 : n2 = 0 := by omega
    have hn3_4 : n3 = 4 := by omega
    have hsum := hsub_d2 (H5 L)
    rw [h5] at hsum
    rw [← hH5_eq, sum_union hd123, sum_union hd12] at hsum
    have hpt1 : ∀ v ∈ S1, deg (E2 L) v = 9 := fun v hv => by
      have := (mem_filter.mp hv).2; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
    have hs1 : ∑ v ∈ S1, deg (E2 L) v = 9 * n1 := by
      rw [sum_congr rfl hpt1, sum_const, smul_eq_mul, mul_comm]
    have hpt2 : ∀ v ∈ S2, deg (E2 L) v = 7 := fun v hv => by
      have := (mem_filter.mp hv).2; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
    have hs2 : ∑ v ∈ S2, deg (E2 L) v = 7 * n2 := by
      rw [sum_congr rfl hpt2, sum_const, smul_eq_mul, mul_comm]
    have hpt3 : ∀ v ∈ S3, deg (E2 L) v = 5 := fun v hv => by
      have := (mem_filter.mp hv).2; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
    have hs3 : ∑ v ∈ S3, deg (E2 L) v = 5 * n3 := by
      rw [sum_congr rfl hpt3, sum_const, smul_eq_mul, mul_comm]
    rw [hs1, hs2, hs3] at hsum; omega
  exact ⟨hfull, hn1, hn2, hn1_n2, hdef12, hH5_card, by omega, hn1_H5⟩

/- ## Section 4: Pair-8 Match-Absorb-Fournier & Deficit-1 on `Fin 12` -/

/-- Generic Match-Absorb-Fournier on `Fin 12`: given a proper `k`-coloring `c₃ : L₃ → Fin k`
(`k ≤ 11`) and pairwise-disjoint matchings `M i ⊆ E₂(L)` each disjoint from all `L₃`-blocks of
color `i`, if the residual 2-edge graph `G' = E₂(L) \ ⋃ M_i` satisfies Fournier's condition for
`C = 12 - k` colors, then `L` is `12`-colorable. -/
theorem color_of_match_absorb_fournier_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (k : ℕ) (hk : k ≤ 11)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (M : Fin k → Finset (Finset (Fin 12)))
    (hME2 : ∀ i, M i ⊆ L.filter fun e => e.card = 2)
    (hMdisj : ∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMpair : ∀ i j, i ≠ j → Disjoint (M i) (M j))
    (hML3 : ∀ i, ∀ e ∈ M i, ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = i → Disjoint e A.1)
    (hdeg : ∀ v : Fin 12,
      (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion M).filter fun e => v ∈ e).card ≤ 12 - k)
    (hforest : ∀ B : Finset (Fin 12),
      B ⊆ Finset.univ.filter (fun v =>
        (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion M).filter fun e => v ∈ e).card = 12 - k) →
      B.Nonempty →
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion M).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L2 := L.filter fun e => e.card = 2
  set G' := L2 \ Finset.univ.biUnion M
  have h2G' : ∀ e ∈ G', e.card = 2 := fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2
  obtain ⟨c2, hc2⟩ := E19Fournier.fournier_edge_coloring G' (12 - k) h2G' hdeg hforest
  let col : L → Fin 12 := fun A =>
    if h3 : 3 ≤ A.1.card then
      ⟨(c3 ⟨A.1, mem_filter.mpr ⟨A.2, h3⟩⟩).val, by have := (c3 ⟨A.1, mem_filter.mpr ⟨A.2, h3⟩⟩).isLt; omega⟩
    else if hM : ∃ i : Fin k, A.1 ∈ M i then
      ⟨hM.choose.val, by have := hM.choose.isLt; omega⟩
    else
      have hG' : A.1 ∈ G' := by
        have hA2 : A.1.card = 2 := by have := hsize A.1 A.2; omega
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨A.2, hA2⟩, ?_⟩
        intro hu; obtain ⟨i, _, hi⟩ := mem_biUnion.mp hu; exact hM ⟨i, hi⟩
      ⟨k + (c2 ⟨A.1, hG'⟩).val, by have := (c2 ⟨A.1, hG'⟩).isLt; omega⟩
  refine ⟨col, fun A B hAB hint hceq => ?_⟩
  have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
  dsimp only [col] at hceq
  by_cases hA3 : 3 ≤ A.1.card <;> by_cases hB3 : 3 ≤ B.1.card
  · simp only [hA3, hB3, dite_true] at hceq
    have hci : c3 ⟨A.1, mem_filter.mpr ⟨A.2, hA3⟩⟩ = c3 ⟨B.1, mem_filter.mpr ⟨B.2, hB3⟩⟩ :=
      Fin.ext (Fin.mk.inj hceq)
    exact hc3 ⟨A.1, mem_filter.mpr ⟨A.2, hA3⟩⟩ ⟨B.1, mem_filter.mpr ⟨B.2, hB3⟩⟩
      (fun h => hne (congrArg (Subtype.val : ↑(L.filter fun b => 3 ≤ b.card) → Block) h)) hint hci
  · simp only [hA3, hB3, dite_true, dite_false] at hceq
    by_cases hBM : ∃ i : Fin k, B.1 ∈ M i
    · simp only [hBM, dite_true] at hceq
      have hci : c3 ⟨A.1, mem_filter.mpr ⟨A.2, hA3⟩⟩ = hBM.choose := Fin.ext (Fin.mk.inj hceq)
      obtain ⟨x, hx⟩ := hint
      exact disjoint_left.mp (hML3 hBM.choose B.1 hBM.choose_spec ⟨A.1, mem_filter.mpr ⟨A.2, hA3⟩⟩ hci)
        (mem_inter.mp hx).2 (mem_inter.mp hx).1
    · simp only [hBM, dite_false] at hceq
      have hval := Fin.mk.inj hceq
      have := (c3 ⟨A.1, mem_filter.mpr ⟨A.2, hA3⟩⟩).isLt; omega
  · simp only [hA3, hB3, dite_true, dite_false] at hceq
    by_cases hAM : ∃ i : Fin k, A.1 ∈ M i
    · simp only [hAM, dite_true] at hceq
      have hci : c3 ⟨B.1, mem_filter.mpr ⟨B.2, hB3⟩⟩ = hAM.choose := Fin.ext (Fin.mk.inj hceq).symm
      obtain ⟨x, hx⟩ := hint
      exact disjoint_left.mp (hML3 hAM.choose A.1 hAM.choose_spec ⟨B.1, mem_filter.mpr ⟨B.2, hB3⟩⟩ hci)
        (mem_inter.mp hx).1 (mem_inter.mp hx).2
    · simp only [hAM, dite_false] at hceq
      have hval := Fin.mk.inj hceq
      have := (c3 ⟨B.1, mem_filter.mpr ⟨B.2, hB3⟩⟩).isLt; omega
  · simp only [hA3, hB3, dite_false] at hceq
    by_cases hAM : ∃ i : Fin k, A.1 ∈ M i <;> by_cases hBM : ∃ i : Fin k, B.1 ∈ M i
    · simp only [hAM, hBM, dite_true] at hceq
      have hi : hAM.choose = hBM.choose := Fin.ext (Fin.mk.inj hceq)
      obtain ⟨x, hx⟩ := hint
      exact disjoint_left.mp (hMdisj hAM.choose A.1 hAM.choose_spec B.1 (hi ▸ hBM.choose_spec) hne)
        (mem_inter.mp hx).1 (mem_inter.mp hx).2
    · simp only [hAM, hBM, dite_true, dite_false] at hceq
      have hval := Fin.mk.inj hceq; have := hAM.choose.isLt; omega
    · simp only [hAM, hBM, dite_true, dite_false] at hceq
      have hval := Fin.mk.inj hceq; have := hBM.choose.isLt; omega
    · simp only [hAM, hBM, dite_false] at hceq
      have hval := Fin.mk.inj hceq
      have hA_G : A.1 ∈ G' := mem_sdiff.mpr ⟨mem_filter.mpr ⟨A.2, by have := hsize A.1 A.2; omega⟩,
        fun hu => by obtain ⟨i, _, hi⟩ := mem_biUnion.mp hu; exact hAM ⟨i, hi⟩⟩
      have hB_G : B.1 ∈ G' := mem_sdiff.mpr ⟨mem_filter.mpr ⟨B.2, by have := hsize B.1 B.2; omega⟩,
        fun hu => by obtain ⟨i, _, hi⟩ := mem_biUnion.mp hu; exact hBM ⟨i, hi⟩⟩
      exact hc2 ⟨A.1, hA_G⟩ ⟨B.1, hB_G⟩ (fun h => hne (congrArg (Subtype.val : ↑G' → Block) h)) hint
        (Fin.ext (by omega))

private lemma exists_maximal_matching (E : Space) (hne : ∀ e ∈ E, e.Nonempty) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ e ∈ E, ∃ e' ∈ M, (e ∩ e').Nonempty := by
  have haux : ∀ m : ℕ, ∀ M : Space, M ⊆ E →
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) → E.card - M.card ≤ m →
      ∃ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ e ∈ E, ∃ e' ∈ M', (e ∩ e').Nonempty := by
    intro m; induction m with
    | zero =>
      intro M hME hMd hm
      have hEq : M = E := eq_of_subset_of_card_le hME (by omega)
      refine ⟨M, hME, hMd, fun e he => ⟨e, hEq ▸ he, ?_⟩⟩
      simpa using hne e he
    | succ m ih =>
      intro M hME hMd hm
      by_cases hmax : ∀ e ∈ E, ∃ e' ∈ M, (e ∩ e').Nonempty
      · exact ⟨M, hME, hMd, hmax⟩
      · push Not at hmax
        obtain ⟨e₀, he₀E, he₀disj⟩ := hmax
        have he₀notM : e₀ ∉ M := fun h => by
          have := he₀disj e₀ h
          rw [inter_self] at this
          exact not_nonempty_iff_eq_empty.mpr this (hne e₀ he₀E)
        have hsub' : insert e₀ M ⊆ E := insert_subset he₀E hME
        have hdisj' : ∀ e₁ ∈ insert e₀ M, ∀ e₂ ∈ insert e₀ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
          intro e₁ h1 e₂ h2 h12
          rcases mem_insert.mp h1 with rfl | h1M <;> rcases mem_insert.mp h2 with rfl | h2M
          · exact absurd rfl h12
          · exact disjoint_iff_inter_eq_empty.mpr (he₀disj e₂ h2M)
          · exact (disjoint_iff_inter_eq_empty.mpr (he₀disj e₁ h1M)).symm
          · exact hMd e₁ h1M e₂ h2M h12
        have hcard' : E.card - (insert e₀ M).card ≤ m := by
          rw [card_insert_of_notMem he₀notM]
          have hle : M.card < E.card := by
            have := card_le_card hsub'
            rw [card_insert_of_notMem he₀notM] at this; omega
          omega
        exact ih (insert e₀ M) hsub' hdisj' hcard'
  exact haux E.card ∅ (empty_subset E) (fun _ h => (notMem_empty _ h).elim) (by simp)

/-- **Deficit-1 Matching + Fournier Theorem on `Fin 12`**: in an all-triples linear space `L` on
`Fin 12`, if `∀ v, d ≤ deg_{L₃}(v)` and `L₃` admits a proper `k`-coloring with `k ≤ 2 * d + 1`
and `k ≤ 11`, then `L` is `12`-colorable. In particular, for `d = 3` and `k ≤ 7`, any
`7`-colorable `L₃` with `∀ v, 3 ≤ deg_{L₃}(v)` closes `L` immediately. -/
theorem color_of_deficit_one_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (d k : ℕ) (hk : k ≤ 2 * d + 1) (hk11 : k ≤ 11)
    (hd : ∀ v : Fin 12, d ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hdeg3 : ∀ v : Fin 12, d ≤ deg (L3 L) v := fun v => by
    have heq : inc (L3 L) v = L.filter fun b => 3 ≤ b.card ∧ v ∈ b := by
      ext b; simp [inc, L3, mem_filter]; tauto
    dsimp [deg]; rw [heq]; exact hd v
  by_cases hsmall : k ≤ 2 * d
  · have hbi0 : (univ : Finset (Fin k)).biUnion (fun _ => (∅ : Space)) = ∅ := by ext e; simp
    refine color_of_match_absorb_fournier_12 L hsize k hk11 c3 hc3 (fun _ => ∅)
      (fun _ => empty_subset _) (fun _ _ h => (notMem_empty _ h).elim)
      (fun _ _ _ => disjoint_empty_left _) (fun _ _ h => (notMem_empty _ h).elim) ?_ ?_
    · intro v; rw [hbi0, sdiff_empty]
      have h11 := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
      have hdv := hdeg3 v; change deg (E2 L) v ≤ 12 - k; omega
    · intro B hB hBne; obtain ⟨x, hxB⟩ := hBne
      have hxeq := (mem_filter.mp (hB hxB)).2; rw [hbi0, sdiff_empty] at hxeq
      have h11 := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 x
      have hdx := hdeg3 x; change deg (E2 L) x = 12 - k at hxeq; omega
  have hk_eq : k = 2 * d + 1 := by omega
  set D : Block := univ.filter (fun v : Fin 12 => deg (L3 L) v = d)
  set ED : Space := (E2 L).filter (fun e => e ⊆ D)
  have hED_ne : ∀ e ∈ ED, e.Nonempty := fun e he =>
    card_pos.mp (by rw [(mem_filter.mp (mem_filter.mp he).1).2]; omega)
  obtain ⟨M0, hM0ED, hM0disj, hM0max⟩ := exists_maximal_matching ED hED_ne
  -- Every edge e ∈ M0 has a color i ∈ Fin k free at both endpoints (since deg_L3(u) + deg_L3(v) = 2d < k)
  have hfree : ∀ e ∈ M0, ∃ i : Fin k, ∀ A : L3 L, c3 A = i → Disjoint e A.1 := by
    intro e heM0
    have heE2 : e ∈ E2 L := (mem_filter.mp (hM0ED heM0)).1
    have heD : e ⊆ D := (mem_filter.mp (hM0ED heM0)).2
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp heE2).2
    have huD : deg (L3 L) u = d := (mem_filter.mp (heD (mem_insert_self u {v}))).2
    have hvD : deg (L3 L) v = d := (mem_filter.mp (heD (mem_insert_of_mem (mem_singleton_self v)))).2
    set Used : Finset (Fin k) :=
      ((L3 L).attach.filter fun A => u ∈ A.1 ∨ v ∈ A.1).image c3
    have hUsed_le : Used.card ≤ 2 * d := by
      have hsub : (L3 L).attach.filter (fun A => u ∈ A.1 ∨ v ∈ A.1) ⊆
          ((L3 L).attach.filter fun A => u ∈ A.1) ∪ ((L3 L).attach.filter fun A => v ∈ A.1) := by
        intro A hA; simp only [mem_union, mem_filter, mem_attach, true_and] at hA ⊢; exact hA
      have hcard_att : ∀ w : Fin 12, ((L3 L).attach.filter fun A => w ∈ A.1).card = deg (L3 L) w := by
        intro w
        refine card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩,
            mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
      calc Used.card ≤ ((L3 L).attach.filter fun A => u ∈ A.1 ∨ v ∈ A.1).card := card_image_le
        _ ≤ ((L3 L).attach.filter fun A => u ∈ A.1).card +
            ((L3 L).attach.filter fun A => v ∈ A.1).card := (card_le_card hsub).trans (card_union_le _ _)
        _ = 2 * d := by rw [hcard_att u, hcard_att v, huD, hvD]; omega
    have hne : (univ \ Used).Nonempty := card_pos.mp (by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega)
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, fun A hcA => ?_⟩
    rw [disjoint_left]; intro w hwE hwA
    have hi_notU : i ∉ Used := (mem_sdiff.mp hi).2
    apply hi_notU; refine mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, hcA⟩
    rw [mem_insert, mem_singleton] at hwE
    rcases hwE with rfl | rfl
    · exact Or.inl hwA
    · exact Or.inr hwA
  choose fcol hfcol using hfree
  let M : Fin k → Space := fun i => M0.filter (fun e => ∃ he : e ∈ M0, fcol e he = i)
  have hbi_eq : (univ : Finset (Fin k)).biUnion M = M0 := by
    ext e; simp only [M, mem_biUnion, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro he; exact ⟨fcol e he, he, he, rfl⟩
  refine color_of_match_absorb_fournier_12 L hsize k hk11 c3 hc3 M ?_ ?_ ?_ ?_ ?_ ?_
  · intro i e he; exact (mem_filter.mp (hM0ED (mem_filter.mp he).1)).1
  · intro i e₁ h1 e₂ h2 hne; exact hM0disj e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1 hne
  · intro i j hij; rw [disjoint_left]; intro e h1 h2
    have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
    exact hij (h1'.choose_spec.symm.trans h2'.choose_spec)
  · intro i e he A hcA
    have he' := (mem_filter.mp he).2
    exact hfcol e he'.choose A (hcA.trans he'.choose_spec.symm)
  · intro v; rw [hbi_eq]
    have hsub : (E2 L \ M0).filter (v ∈ ·) ⊆ inc (E2 L) v := filter_subset_filter _ sdiff_subset
    have hle := card_le_card hsub
    have h11 := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
    have hdv := hdeg3 v; dsimp [deg] at h11 hdv; change ((E2 L \ M0).filter (v ∈ ·)).card ≤ 12 - k; omega
  · intro B hB hBne
    -- Every vertex x ∈ B has deg_{E2 \ M0}(x) = 12 - k = 11 - 2d, so x ∈ D and x is NOT covered by M0!
    -- Since M0 is a maximal matching in ED, no edge of E2 \ M0 can lie inside B (so B is independent!).
    obtain ⟨x, hxB⟩ := hBne
    refine ⟨x, hxB, ?_⟩
    have hzero : ((E2 L \ M0).filter fun e => x ∈ e ∧ e ⊆ B).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      have he' := mem_filter.mp he
      have heE2 : e ∈ E2 L := (mem_sdiff.mp he'.1).1
      have hB_in_D_uncov : ∀ w ∈ B, w ∈ D ∧ ∀ e' ∈ M0, w ∉ e' := by
        intro w hwB
        have hweq := (mem_filter.mp (hB hwB)).2; rw [hbi_eq] at hweq
        change ((E2 L \ M0).filter (w ∈ ·)).card = 12 - k at hweq
        have h11 := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 w
        have hdw := hdeg3 w
        have hsub : (E2 L \ M0).filter (w ∈ ·) ⊆ inc (E2 L) w := filter_subset_filter _ sdiff_subset
        have hle := card_le_card hsub
        dsimp [deg] at h11 hdw
        have hdw_eq : deg (L3 L) w = d := by dsimp [deg]; omega
        have heq_f : (E2 L \ M0).filter (w ∈ ·) = inc (E2 L) w :=
          eq_of_subset_of_card_le hsub (by omega)
        refine ⟨mem_filter.mpr ⟨mem_univ w, hdw_eq⟩, fun e' he'M0 hwe' => ?_⟩
        have he'E2 : e' ∈ inc (E2 L) w := mem_filter.mpr ⟨(mem_filter.mp (hM0ED he'M0)).1, hwe'⟩
        rw [← heq_f] at he'E2
        exact (mem_sdiff.mp (mem_filter.mp he'E2).1).2 he'M0
      have heED : e ∈ ED := mem_filter.mpr ⟨heE2, fun w hw => (hB_in_D_uncov w (he'.2.2 hw)).1⟩
      obtain ⟨e', he'M0, ⟨w, hw⟩⟩ := hM0max e heED
      have hw' := mem_inter.mp hw
      exact (hB_in_D_uncov w (he'.2.2 hw'.1)).2 e' he'M0 hw'.2
    rw [hbi_eq]; change ((E2 L \ M0).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1; omega



/- ## Section 5: Pair-Counting Inside `Y`, Defect-Hall, and Unconditional Closures -/

private def covSet (K : Space) (c3 : K → Fin 8) (i : Fin 8) : Block :=
  (K.attach.filter fun A => c3 A = i).biUnion Subtype.val

private def Uset (K : Space) (c3 : K → Fin 8) (i : Fin 8) : Block :=
  univ \ covSet K c3 i

private def freeColors (K : Space) (c3 : K → Fin 8) (v : Fin 12) : Finset (Fin 8) :=
  univ.filter fun i => v ∈ Uset K c3 i

private def g2Nbrs (L : Space) (v : Fin 12) : Block :=
  univ.filter fun w => w ≠ v ∧ ({v, w} : Block) ∈ E2 L

private lemma g2Nbrs_card {L : Space} (v : Fin 12) :
    (g2Nbrs L v).card = deg (E2 L) v := by
  refine card_bij (fun w _ => ({v, w} : Block)) ?_ ?_ ?_
  · intro w hw; have hw' := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨hw'.2, mem_insert_self v {w}⟩
  · intro w₁ h1 w₂ h2 heq
    have h1' := (mem_filter.mp h1).2.1; have h2' := (mem_filter.mp h2).2.1
    have hm : w₁ ∈ ({v, w₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
    rw [mem_insert, mem_singleton] at hm
    rcases hm with h | h
    · exact absurd h h1'
    · exact h
  · intro e he
    have he' := mem_filter.mp he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp he'.1).2
    have hv := he'.2; rw [mem_insert, mem_singleton] at hv
    rcases hv with hva | hvb
    · subst a; exact ⟨b, mem_filter.mpr ⟨mem_univ b, hab.symm, he'.1⟩, rfl⟩
    · subst b; exact ⟨a, mem_filter.mpr ⟨mem_univ a, hab, by rw [pair_comm]; exact he'.1⟩, pair_comm v a⟩

private lemma pair8_cov_card {K : Space}
    (h3 : ∀ A ∈ K, A.card = 3)
    (c3 : K → Fin 8)
    (hc3 : ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz2 : ∀ γ : Fin 8, (K.attach.filter fun A => c3 A = γ).card = 2)
    (i : Fin 8) :
    (covSet K c3 i).card = 6 ∧ (Uset K c3 i).card = 6 := by
  have hdisj : Set.PairwiseDisjoint ((K.attach.filter fun A => c3 A = i) : Set K) Subtype.val := by
    intro A hA B hB hne
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne_int
    exact hc3 A B hne (nonempty_iff_ne_empty.mpr hne_int)
      ((mem_filter.mp (mem_coe.mp hA)).2.trans (mem_filter.mp (mem_coe.mp hB)).2.symm)
  have hcov6 : (covSet K c3 i).card = 6 := by
    rw [covSet, card_biUnion hdisj]
    have hpt : ∀ A ∈ K.attach.filter (fun A => c3 A = i), A.1.card = 3 := fun A _ => h3 A.1 A.2
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hsz2 i]
  have hU6 : (Uset K c3 i).card = 6 := by
    rw [Uset, card_sdiff, inter_univ, card_univ, Fintype.card_fin, hcov6]
  exact ⟨hcov6, hU6⟩

private lemma freeColors_card {K : Space}
    (c3 : K → Fin 8)
    (hc3 : ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (v : Fin 12) :
    (freeColors K c3 v).card = 8 - deg K v := by
  have hcompl : univ \ freeColors K c3 v = (K.attach.filter fun A => v ∈ A.1).image c3 := by
    ext i; simp only [freeColors, Uset, covSet, mem_sdiff, mem_univ, true_and, mem_filter,
      not_not, mem_biUnion, mem_attach, mem_image]
    constructor
    · rintro ⟨A, hci, hvA⟩; exact ⟨A, hvA, hci⟩
    · rintro ⟨A, hvA, hci⟩; exact ⟨A, hci, hvA⟩
  have hinj : Set.InjOn c3 ((K.attach.filter fun A => v ∈ A.1) : Set K) := by
    intro A hA B hB hceq
    by_contra hne
    exact hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp hA)).2, (mem_filter.mp (mem_coe.mp hB)).2⟩⟩ hceq
  have hcard_used : (univ \ freeColors K c3 v).card = deg K v := by
    rw [hcompl, card_image_of_injOn hinj]
    refine card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
  have hsd : (univ \ freeColors K c3 v).card = 8 - (freeColors K c3 v).card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  have hle8 : (freeColors K c3 v).card ≤ 8 := (card_le_univ _).trans_eq (Fintype.card_fin 8)
  omega

private def minPairs (q : ℕ) : ℕ :=
  if q ≤ 2 then 0 else if q = 3 then 1 else if q = 4 then 2 else if q = 5 then 4 else 6

private lemma minPairs_le_choose_sum (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
    minPairs (a + b) ≤ a * (a - 1) / 2 + b * (b - 1) / 2 := by
  interval_cases a <;> interval_cases b <;> decide

private lemma pair8_minPairs_bound {K : Space}
    (h3 : ∀ A ∈ K, A.card = 3)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (c3 : K → Fin 8)
    (hc3 : ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz2 : ∀ γ : Fin 8, (K.attach.filter fun A => c3 A = γ).card = 2)
    (Y : Block) (J : Finset (Fin 8)) :
    ∑ i ∈ J, minPairs (Y ∩ covSet K c3 i).card ≤ Y.card * (Y.card - 1) / 2 := by
  -- Every 2-subset of Y lies in at most one block A ∈ K
  let pairsOf (A : Block) : Finset Block := (A ∩ Y).powersetCard 2
  have hpw_disj : Set.PairwiseDisjoint (K : Set Block) pairsOf := by
    intro A hA B hB hne
    rw [Function.onFun, disjoint_left]; intro p hpA hpB
    have hpA' := mem_powersetCard.mp hpA; have hpB' := mem_powersetCard.mp hpB
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hpA'.2
    have hxA : x ∈ A := (mem_inter.mp (hpA'.1 (mem_insert_self x {y}))).1
    have hyA : y ∈ A := (mem_inter.mp (hpA'.1 (mem_insert_of_mem (mem_singleton_self y)))).1
    have hxB : x ∈ B := (mem_inter.mp (hpB'.1 (mem_insert_self x {y}))).1
    have hyB : y ∈ B := (mem_inter.mp (hpB'.1 (mem_insert_of_mem (mem_singleton_self y)))).1
    exact hne (pair_eq_block_of_lin hlin hxy (mem_coe.mp hA) (mem_coe.mp hB) hxA hyA hxB hyB)
  have hsub_all : K.biUnion pairsOf ⊆ Y.powersetCard 2 := by
    intro p hp; obtain ⟨A, _, hpA⟩ := mem_biUnion.mp hp
    have hpA' := mem_powersetCard.mp hpA
    exact mem_powersetCard.mpr ⟨hpA'.1.trans inter_subset_right, hpA'.2⟩
  have hsumK : ∑ A ∈ K, (A ∩ Y).card * ((A ∩ Y).card - 1) / 2 ≤ Y.card * (Y.card - 1) / 2 := by
    have hle := card_le_card hsub_all
    rw [card_biUnion hpw_disj, card_powersetCard, Nat.choose_two_right] at hle
    have hpt : ∀ A ∈ K, (pairsOf A).card = (A ∩ Y).card * ((A ∩ Y).card - 1) / 2 := fun A _ => by
      rw [card_powersetCard, Nat.choose_two_right]
    rwa [sum_congr rfl hpt] at hle
  -- Bound each color i ∈ J by the sum over its 2 blocks in K
  have hcol_le : ∀ i ∈ J, minPairs (Y ∩ covSet K c3 i).card ≤
      ∑ A ∈ K.attach.filter (fun A => c3 A = i), (A.1 ∩ Y).card * ((A.1 ∩ Y).card - 1) / 2 := by
    intro i _
    obtain ⟨A, B, hAB, hEq⟩ := card_eq_two.mp (hsz2 i)
    rw [hEq, sum_pair hAB]
    have hcov_eq : covSet K c3 i = A.1 ∪ B.1 := by
      simp [covSet, hEq]
    have hdisjAB : Disjoint A.1 B.1 := by
      rw [disjoint_iff_inter_eq_empty]; by_contra hne
      have hAm : A ∈ K.attach.filter (fun A => c3 A = i) := by rw [hEq]; exact mem_insert_self A {B}
      have hBm : B ∈ K.attach.filter (fun A => c3 A = i) := by rw [hEq]; exact mem_insert_of_mem (mem_singleton_self B)
      have hciA : c3 A = i := (mem_filter.mp hAm).2
      have hciB : c3 B = i := (mem_filter.mp hBm).2
      exact hc3 A B hAB (nonempty_iff_ne_empty.mpr hne) (hciA.trans hciB.symm)
    have hcard_eq : (Y ∩ covSet K c3 i).card = (A.1 ∩ Y).card + (B.1 ∩ Y).card := by
      rw [hcov_eq, inter_union_distrib_left, card_union_of_disjoint
        (Disjoint.mono inter_subset_right inter_subset_right hdisjAB), inter_comm Y A.1, inter_comm Y B.1]
    rw [hcard_eq]
    exact minPairs_le_choose_sum (A.1 ∩ Y).card (B.1 ∩ Y).card
      ((card_le_card inter_subset_left).trans_eq (h3 A.1 A.2))
      ((card_le_card inter_subset_left).trans_eq (h3 B.1 B.2))
  -- Sum over i ∈ J ≤ sum over all K.attach = sum over K
  have hJ_le : ∑ i ∈ J, ∑ A ∈ K.attach.filter (fun A => c3 A = i),
      (A.1 ∩ Y).card * ((A.1 ∩ Y).card - 1) / 2 ≤
      ∑ A ∈ K, (A ∩ Y).card * ((A ∩ Y).card - 1) / 2 := by
    rw [← sum_biUnion]
    · have hsub : J.biUnion (fun i => K.attach.filter (fun A => c3 A = i)) ⊆ K.attach :=
        biUnion_subset.mpr fun _ _ => filter_subset _ _
      calc _ ≤ ∑ A ∈ K.attach, (A.1 ∩ Y).card * ((A.1 ∩ Y).card - 1) / 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
        _ = ∑ A ∈ K, (A ∩ Y).card * ((A ∩ Y).card - 1) / 2 :=
            Finset.sum_attach K (fun A => (A ∩ Y).card * ((A ∩ Y).card - 1) / 2)
    · intro i₁ _ i₂ _ hne; rw [Function.onFun, disjoint_left]; intro A h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  exact (sum_le_sum hcol_le).trans (hJ_le.trans hsumK)

/-- On any `5`-vertex set `Y`, at most one color class `i : Fin 8` of an `8`-pair-coloring can
cover all `5` vertices of `Y`. -/
private lemma at_most_one_cover5 {K : Space}
    (h3 : ∀ A ∈ K, A.card = 3)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (c3 : K → Fin 8)
    (hc3 : ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz2 : ∀ γ : Fin 8, (K.attach.filter fun A => c3 A = γ).card = 2)
    {Y : Block} (hY5 : Y.card = 5) :
    (univ.filter fun i : Fin 8 => Y ⊆ covSet K c3 i).card ≤ 1 := by
  by_contra hgt
  obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := one_lt_card.mp (Nat.lt_of_not_le hgt)
  have hsub1 : Y ⊆ covSet K c3 i₁ := (mem_filter.mp hi₁).2
  have hsub2 : Y ⊆ covSet K c3 i₂ := (mem_filter.mp hi₂).2
  -- Color i₁ has two disjoint triples A₁, B₁ covering all 5 of Y, so wlog A₁ ⊆ Y (card 3) and |B₁ ∩ Y| = 2
  have hex_split : ∀ i : Fin 8, Y ⊆ covSet K c3 i →
      ∃ A B : K, c3 A = i ∧ c3 B = i ∧ A.1 ⊆ Y ∧ (B.1 ∩ Y).card = 2 ∧ Disjoint A.1 B.1 := by
    intro i hsub
    obtain ⟨A, B, hAB, hEq⟩ := card_eq_two.mp (hsz2 i)
    have hAm : A ∈ K.attach.filter (fun A => c3 A = i) := by rw [hEq]; exact mem_insert_self A {B}
    have hBm : B ∈ K.attach.filter (fun A => c3 A = i) := by rw [hEq]; exact mem_insert_of_mem (mem_singleton_self B)
    have hciA : c3 A = i := (mem_filter.mp hAm).2
    have hciB : c3 B = i := (mem_filter.mp hBm).2
    have hdisjAB : Disjoint A.1 B.1 := by
      rw [disjoint_iff_inter_eq_empty]; by_contra hne
      exact hc3 A B hAB (nonempty_iff_ne_empty.mpr hne) (hciA.trans hciB.symm)
    have hcov_eq : covSet K c3 i = A.1 ∪ B.1 := by
      simp [covSet, hEq]
    have hadd : (A.1 ∩ Y).card + (B.1 ∩ Y).card = 5 := by
      have : (Y ∩ covSet K c3 i).card = 5 := by rw [inter_eq_left.mpr hsub, hY5]
      rw [hcov_eq, inter_union_distrib_left, card_union_of_disjoint
        (Disjoint.mono inter_subset_right inter_subset_right hdisjAB), inter_comm Y A.1, inter_comm Y B.1] at this
      exact this
    have ha3 : (A.1 ∩ Y).card ≤ 3 := (card_le_card inter_subset_left).trans_eq (h3 A.1 A.2)
    have hb3 : (B.1 ∩ Y).card ≤ 3 := (card_le_card inter_subset_left).trans_eq (h3 B.1 B.2)
    by_cases hA3 : (A.1 ∩ Y).card = 3
    · have hAsub : A.1 ⊆ Y := by
        have heq : A.1 ∩ Y = A.1 := eq_of_subset_of_card_le inter_subset_left (by rw [h3 A.1 A.2, hA3])
        intro w hw; exact (mem_inter.mp (heq.symm ▸ hw)).2
      exact ⟨A, B, hciA, hciB, hAsub, by omega, hdisjAB⟩
    · have hB3 : (B.1 ∩ Y).card = 3 := by omega
      have hBsub : B.1 ⊆ Y := by
        have heq : B.1 ∩ Y = B.1 := eq_of_subset_of_card_le inter_subset_left (by rw [h3 B.1 B.2, hB3])
        intro w hw; exact (mem_inter.mp (heq.symm ▸ hw)).2
      exact ⟨B, A, hciB, hciA, hBsub, by omega, hdisjAB.symm⟩
  obtain ⟨A₁, B₁, hA₁c, hB₁c, hA₁Y, hB₁Y, hdisj1⟩ := hex_split i₁ hsub1
  obtain ⟨A₂, B₂, hA₂c, _, hA₂Y, _, _⟩ := hex_split i₂ hsub2
  have hA₁ne : A₂.1 ≠ A₁.1 := fun h => h12 (hA₁c.symm.trans ((congrArg c3 (Subtype.ext h)).symm.trans hA₂c))
  have hB₁ne : A₂.1 ≠ B₁.1 := fun h => h12 (hB₁c.symm.trans ((congrArg c3 (Subtype.ext h)).symm.trans hA₂c))
  -- A₂ ⊆ Y = A₁ ∪ (B₁ ∩ Y) (disjoint union of sizes 3 and 2), so |A₂ ∩ A₁| + |A₂ ∩ B₁| = 3,
  -- contradicting |A₂ ∩ A₁| ≤ 1 and |A₂ ∩ B₁| ≤ 1!
  have hYeq : Y = A₁.1 ∪ (B₁.1 ∩ Y) := by
    have hdisj : Disjoint A₁.1 (B₁.1 ∩ Y) := Disjoint.mono_right inter_subset_left hdisj1
    refine (eq_of_subset_of_card_le (union_subset hA₁Y inter_subset_right) ?_).symm
    rw [card_union_of_disjoint hdisj, h3 A₁.1 A₁.2, hB₁Y, hY5]
  have hsum3 : (A₂.1 ∩ A₁.1).card + (A₂.1 ∩ (B₁.1 ∩ Y)).card = 3 := by
    have hdisj : Disjoint (A₂.1 ∩ A₁.1) (A₂.1 ∩ (B₁.1 ∩ Y)) :=
      Disjoint.mono inter_subset_right (inter_subset_right.trans inter_subset_left) hdisj1
    rw [← card_union_of_disjoint hdisj, ← inter_union_distrib_left, ← hYeq, inter_eq_left.mpr hA₂Y, h3 A₂.1 A₂.2]
  have h1 := hlin A₂.1 A₂.2 A₁.1 A₁.2 hA₁ne
  have h2 : (A₂.1 ∩ (B₁.1 ∩ Y)).card ≤ 1 :=
    (card_le_card (inter_subset_inter_left inter_subset_left)).trans (hlin A₂.1 A₂.2 B₁.1 B₁.2 hB₁ne)
  omega

/-- Defect-form Hall's Marriage Theorem: if `∀ J ⊆ A, k + J.card ≤ A.card + (J.biUnion avail).card`,
then there is a `k`-subset `S ⊆ A` and an injection `f : α → β` on `S` with `f a ∈ avail a`. -/
private lemma hall_defect {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (A : Finset α) (B : Finset β) (avail : α → Finset β)
    (hsub : ∀ a ∈ A, avail a ⊆ B) (k : ℕ) (hk : k ≤ A.card)
    (hhall : ∀ J ⊆ A, k + J.card ≤ A.card + (J.biUnion avail).card) :
    ∃ S ⊆ A, S.card = k ∧ ∃ f : α → β, Set.InjOn f S ∧ ∀ a ∈ S, f a ∈ avail a := by
  let d := A.card - k
  let t : {a // a ∈ A} → Finset (β ⊕ Fin d) := fun a =>
    (avail a.1).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr
  have hcond : ∀ J : Finset {a // a ∈ A}, J.card ≤ (J.biUnion t).card := by
    intro J
    by_cases hJe : J = ∅
    · subst hJe; simp
    set J0 : Finset α := J.image Subtype.val
    have hJ0sub : J0 ⊆ A := fun a ha => by obtain ⟨x, _, rfl⟩ := mem_image.mp ha; exact x.2
    have hJ0card : J0.card = J.card := card_image_of_injective _ Subtype.val_injective
    have hbi_eq : J.biUnion t = (J0.biUnion avail).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr := by
      ext z; simp only [t, J0, mem_biUnion, mem_union, mem_image, mem_univ, true_and]
      rcases z with b | r
      · constructor
        · rintro ⟨a, haJ, ⟨b', hb', hEq⟩ | ⟨_, hEq⟩⟩
          · injection hEq with hb; subst hb; exact Or.inl ⟨b', ⟨a.1, ⟨a, haJ, rfl⟩, hb'⟩, rfl⟩
          · nomatch hEq
        · rintro (⟨b', ⟨a, ⟨x, hxJ, rfl⟩, hb'⟩, hEq⟩ | ⟨_, hEq⟩)
          · injection hEq with hb; subst hb; exact ⟨x, hxJ, Or.inl ⟨b', hb', rfl⟩⟩
          · nomatch hEq
      · constructor
        · intro _; exact Or.inr ⟨r, rfl⟩
        · intro _; obtain ⟨x, hxJ⟩ := nonempty_iff_ne_empty.mpr hJe
          exact ⟨x, hxJ, Or.inr ⟨r, rfl⟩⟩
    have hdisj : Disjoint ((J0.biUnion avail).image Sum.inl) ((univ : Finset (Fin d)).image Sum.inr) := by
      rw [disjoint_left]; intro z h1 h2
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
      nomatch hEq
    rw [hbi_eq, card_union_of_disjoint hdisj,
      card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
    have := hhall J0 hJ0sub; omega
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hcond
  set S_sub : Finset {a // a ∈ A} := univ.filter fun a => ∃ b : β, g a = Sum.inl b
  set Bad_sub : Finset {a // a ∈ A} := univ.filter fun a => ¬ ∃ b : β, g a = Sum.inl b
  have hBad_le : Bad_sub.card ≤ d := by
    have hsub_inr : Bad_sub.image g ⊆ (univ : Finset (Fin d)).image Sum.inr := by
      intro z hz; obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      have hnot := (mem_filter.mp ha).2
      rcases hg : g a with b | r
      · exact absurd ⟨b, hg⟩ hnot
      · exact mem_image.mpr ⟨r, mem_univ r, rfl⟩
    calc Bad_sub.card = (Bad_sub.image g).card := (card_image_of_injective _ hginj).symm
      _ ≤ ((univ : Finset (Fin d)).image Sum.inr).card := card_le_card hsub_inr
      _ = d := by rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  have hS_add : S_sub.card + Bad_sub.card = A.card := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset {a // a ∈ A}))
      (p := fun a => ∃ b : β, g a = Sum.inl b)
    simpa [S_sub, Bad_sub] using this
  have hS_ge : k ≤ S_sub.card := by omega
  obtain ⟨S0, hS0sub, hS0card⟩ := exists_subset_card_eq hS_ge
  set S : Finset α := S0.image Subtype.val
  have hSA : S ⊆ A := fun a ha => by obtain ⟨x, _, rfl⟩ := mem_image.mp ha; exact x.2
  have hScard : S.card = k := by rw [card_image_of_injective _ Subtype.val_injective, hS0card]
  have hex_b : ∀ a (ha : a ∈ S), ∃ b ∈ avail a, g ⟨a, hSA ha⟩ = Sum.inl b := by
    intro a ha
    obtain ⟨x, hxS0, rfl⟩ := mem_image.mp ha
    obtain ⟨b, hb⟩ := (mem_filter.mp (hS0sub hxS0)).2
    have hgm := hgmem x
    rw [hb] at hgm
    rcases mem_union.mp hgm with hl | hr
    · obtain ⟨b', hb', hEq⟩ := mem_image.mp hl
      injection hEq with hbb; subst hbb; exact ⟨b', hb', hb⟩
    · obtain ⟨_, _, hEq⟩ := mem_image.mp hr; nomatch hEq
  let f : α → β := fun a => if ha : a ∈ S then (hex_b a ha).choose else Classical.arbitrary β
  refine ⟨S, hSA, hScard, f, ?_, ?_⟩
  · intro a₁ h1 a₂ h2 heq
    have h1S : a₁ ∈ S := mem_coe.mp h1; have h2S : a₂ ∈ S := mem_coe.mp h2
    simp only [f, h1S, h2S, dite_true] at heq
    have hg1 := (hex_b a₁ h1S).choose_spec.2
    have hg2 := (hex_b a₂ h2S).choose_spec.2
    have hgeq : g ⟨a₁, hSA h1S⟩ = g ⟨a₂, hSA h2S⟩ := by rw [hg1, hg2, heq]
    exact congrArg Subtype.val (hginj hgeq)
  · intro a ha; simp only [f, ha, dite_true]; exact (hex_b a ha).choose_spec.1

private lemma forest_of_card_le_two (G : Space) (h2 : ∀ e ∈ G, e.card = 2)
    (T : Block) (hT2 : T.card ≤ 2) :
    ∀ B : Block, B ⊆ T → B.Nonempty →
      ∃ x ∈ B, (G.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  obtain ⟨x, hxB⟩ := hBne
  refine ⟨x, hxB, ?_⟩
  have hB2 : B.card ≤ 2 := (card_le_card hBT).trans hT2
  have hsub : (G.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ (B.erase x).image (fun w => ({x, w} : Block)) := by
    intro e he
    have he' := mem_filter.mp he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (h2 e he'.1)
    have hx := he'.2.1; rw [mem_insert, mem_singleton] at hx
    rcases hx with hxa | hxb
    · subst a; exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hab.symm, he'.2.2 (mem_insert_of_mem (mem_singleton_self b))⟩, rfl⟩
    · subst b; exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab, he'.2.2 (mem_insert_self a {x})⟩, pair_comm x a⟩
  calc (G.filter fun e => x ∈ e ∧ e ⊆ B).card
      ≤ ((B.erase x).image (fun w => ({x, w} : Block))).card := card_le_card hsub
    _ ≤ (B.erase x).card := card_image_le
    _ = B.card - 1 := card_erase_of_mem hxB
    _ ≤ 1 := by omega

/-- Helper: given a set of absorbed 2-edges `M : Fin 8 → Space` valid for an `8`-pair-coloring `c3`
where every vertex `v ∈ H5 L` has enough absorbed edges (`deg (E2 L) v - absorbed(v) ≤ 4`) and
either `|{v ∈ H5 L : rem_deg(v) = 4}| ≤ 2` or no residual edge lies inside `H5 L`, `L` is `12`-colorable. -/
private lemma deg_sdiff_eq_sub_count {L : Space} (U_M : Space) (hsub : U_M ⊆ E2 L) (v : Fin 12) :
    ((E2 L \ U_M).filter fun e => v ∈ e).card = deg (E2 L) v - (U_M.filter fun e => v ∈ e).card := by
  have hdisj : Disjoint ((E2 L \ U_M).filter fun e => v ∈ e) (U_M.filter fun e => v ∈ e) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_left
  have hun : ((E2 L \ U_M).filter fun e => v ∈ e) ∪ (U_M.filter fun e => v ∈ e) = inc (E2 L) v := by
    ext e; simp only [inc, mem_union, mem_filter, mem_sdiff]
    constructor
    · rintro (⟨⟨h, _⟩, hv⟩ | ⟨h, hv⟩)
      · exact ⟨h, hv⟩
      · exact ⟨hsub h, hv⟩
    · rintro ⟨h, hv⟩
      by_cases hM : e ∈ U_M
      · exact Or.inr ⟨hM, hv⟩
      · exact Or.inl ⟨⟨h, hM⟩, hv⟩
  have hadd := card_union_of_disjoint hdisj
  rw [hun] at hadd; change deg (E2 L) v = _ at hadd; omega

/-- Reusable Pair-8 Hall step: given a vertex `v`, a subset `Colors ⊆ freeColors (L3 L) c3 v` of
size `F`, a subset `Nbrs ⊆ g2Nbrs L v` of size `d_rem`, and a set `Used ⊆ Colors` of at most `u_max`
colors where each `i ∈ Used` blocks at most `b_max` vertices of `Nbrs` (while `i ∈ Colors \ Used`
blocks `0` vertices of `Nbrs`), if the pair-counting Hall condition holds, we extract `k_need`
distinct `(i, w)` pairs with `i ∈ Colors`, `w ∈ (Nbrs ∩ Uset (L3 L) c3 i) \ blocked i`. -/
private lemma pair8_hall_absorb_step {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (c3 : L3 L → Fin 8)
    (hc3 : ∀ A B : L3 L, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz2 : ∀ γ : Fin 8, ((L3 L).attach.filter fun A => c3 A = γ).card = 2)
    (Colors Used : Finset (Fin 8)) (Nbrs : Block) (blocked : Fin 8 → Block)
    (k_need b_max : ℕ) (hk_le : k_need ≤ Colors.card)
    (hUsed_empty : ∀ i ∈ Colors, i ∉ Used → Disjoint (blocked i) Nbrs)
    (hUsed_le : ∀ i ∈ Used, (blocked i ∩ Nbrs).card ≤ b_max)
    (hcheck : ∀ s : ℕ, 1 ≤ s → s ≤ Colors.card →
      ∀ r : ℕ, r + Colors.card < s + k_need →
      let Y := Nbrs.card - r
      let u := min s (Colors ∩ Used).card
      let e := s - u
      (Y = 5 → e ≤ 1) →
      (0 < e → Y ≤ 6) →
      e * minPairs Y + u * minPairs (Y - b_max) ≤ Y * (Y - 1) / 2 →
      False) :
    ∃ S ⊆ Colors, S.card = k_need ∧ ∃ f : Fin 8 → Fin 12,
      Set.InjOn f S ∧ ∀ i ∈ S, f i ∈ (Nbrs ∩ Uset (L3 L) c3 i) \ blocked i := by
  have h3L3 : ∀ A ∈ L3 L, A.card = 3 := fun A hA => card_eq_three_of_mem_L3 hle3 hA
  have hlinL3 : ∀ A ∈ L3 L, ∀ B ∈ L3 L, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB => hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
  let avail : Fin 8 → Block := fun i => (Nbrs ∩ Uset (L3 L) c3 i) \ blocked i
  refine hall_defect Colors Nbrs avail
    (fun _ _ => sdiff_subset.trans inter_subset_left) k_need hk_le ?_
  intro J hJsub
  by_contra hlt
  have hJpos : 1 ≤ J.card := by
    by_contra h0; have hJ0 : J.card = 0 := by omega
    rw [hJ0] at hlt; omega
  have hJle : J.card ≤ Colors.card := card_le_card hJsub
  set Rset := J.biUnion avail
  have hRsub : Rset ⊆ Nbrs := biUnion_subset.mpr fun _ _ => sdiff_subset.trans inter_subset_left
  have hRlt : Rset.card + Colors.card < J.card + k_need := by omega
  set Yset := Nbrs \ Rset
  have hYcard : Yset.card = Nbrs.card - Rset.card := card_sdiff_of_subset hRsub
  set JU := J ∩ Used
  set JE := J \ Used
  have hdisjEU : Disjoint JE JU := disjoint_sdiff_inter J Used
  have hunEU : JE ∪ JU = J := sdiff_union_inter J Used
  have hJU_le_s : JU.card ≤ J.card := card_le_card inter_subset_left
  have hJU_le_CU : JU.card ≤ (Colors ∩ Used).card := card_le_card (inter_subset_inter_right hJsub)
  have hJE_card : JE.card = J.card - JU.card := by
    have := card_union_of_disjoint hdisjEU; rw [hunEU] at this; omega
  -- Every i ∈ J satisfies: every y ∈ Yset is in covSet i OR in blocked i
  have hYcov_E : ∀ i ∈ JE, Yset ⊆ covSet (L3 L) c3 i := by
    intro i hi y hy
    have hiJ : i ∈ J := (mem_sdiff.mp hi).1
    have hiNotU : i ∉ Used := (mem_sdiff.mp hi).2
    have hyN : y ∈ Nbrs := (mem_sdiff.mp hy).1
    have hyNotR : y ∉ Rset := (mem_sdiff.mp hy).2
    have hyNotBlk : y ∉ blocked i := fun hb => disjoint_left.mp (hUsed_empty i (hJsub hiJ) hiNotU) hb hyN
    by_contra hnotcov
    apply hyNotR
    refine mem_biUnion.mpr ⟨i, hiJ, mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyN, mem_sdiff.mpr ⟨mem_univ y, hnotcov⟩⟩, hyNotBlk⟩⟩
  have hYcov_U : ∀ i ∈ JU, Yset.card - b_max ≤ (Yset ∩ covSet (L3 L) c3 i).card := by
    intro i hi
    have hiJ : i ∈ J := (mem_inter.mp hi).1
    have hiU : i ∈ Used := (mem_inter.mp hi).2
    have hsub_y : Yset ⊆ (Yset ∩ covSet (L3 L) c3 i) ∪ (blocked i ∩ Nbrs) := by
      intro y hy
      have hyN : y ∈ Nbrs := (mem_sdiff.mp hy).1
      have hyNotR : y ∉ Rset := (mem_sdiff.mp hy).2
      by_cases hcov : y ∈ covSet (L3 L) c3 i
      · exact mem_union_left _ (mem_inter.mpr ⟨hy, hcov⟩)
      · refine mem_union_right _ (mem_inter.mpr ⟨?_, hyN⟩)
        by_contra hnotblk
        exact hyNotR (mem_biUnion.mpr ⟨i, hiJ, mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyN, mem_sdiff.mpr ⟨mem_univ y, hcov⟩⟩, hnotblk⟩⟩)
    have hle := (card_le_card hsub_y).trans (card_union_le _ _)
    have hblk := hUsed_le i hiU
    omega
  -- Monotonicity of minPairs
  have hmin_mono : ∀ a b, a ≤ b → minPairs a ≤ minPairs b := by
    intro a b hab; simp only [minPairs]; split_ifs <;> omega
  -- Pair bound over J = JE ∪ JU
  have hpb := pair8_minPairs_bound h3L3 hlinL3 c3 hc3 hsz2 Yset J
  rw [← hunEU, sum_union hdisjEU] at hpb
  have hJE_sum : JE.card * minPairs Yset.card ≤ ∑ i ∈ JE, minPairs (Yset ∩ covSet (L3 L) c3 i).card := by
    calc _ = ∑ _i ∈ JE, minPairs Yset.card := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun i hi => by rw [inter_eq_left.mpr (hYcov_E i hi)]
  have hJU_sum : JU.card * minPairs (Yset.card - b_max) ≤ ∑ i ∈ JU, minPairs (Yset ∩ covSet (L3 L) c3 i).card := by
    calc _ = ∑ _i ∈ JU, minPairs (Yset.card - b_max) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun i hi => hmin_mono _ _ (hYcov_U i hi)
  -- Since minPairs (Yset.card - b_max) ≤ minPairs Yset.card and JU.card ≤ u = min s (Colors ∩ Used).card,
  -- replacing (JE.card, JU.card) by (s - u, u) only decreases the LHS!
  set u := min J.card (Colors ∩ Used).card
  set e := J.card - u
  have hJU_le_u : JU.card ≤ u := le_min hJU_le_s hJU_le_CU
  have he_le_JE : e ≤ JE.card := by omega
  have hJE_5 : Yset.card = 5 → e ≤ 1 := by
    intro hY5
    have hsub5 : JE ⊆ univ.filter (fun i : Fin 8 => Yset ⊆ covSet (L3 L) c3 i) :=
      fun i hi => mem_filter.mpr ⟨mem_univ i, hYcov_E i hi⟩
    have hle1 := (card_le_card hsub5).trans (at_most_one_cover5 h3L3 hlinL3 c3 hc3 hsz2 hY5)
    omega
  have hmp_le : minPairs (Yset.card - b_max) ≤ minPairs Yset.card := hmin_mono _ _ (Nat.sub_le _ _)
  have hshift : e * minPairs Yset.card + u * minPairs (Yset.card - b_max) ≤
      JE.card * minPairs Yset.card + JU.card * minPairs (Yset.card - b_max) := by
    have h1 : (JE.card - e) * minPairs (Yset.card - b_max) ≤ (JE.card - e) * minPairs Yset.card :=
      Nat.mul_le_mul_left _ hmp_le
    have hdiff : u - JU.card = JE.card - e := by omega
    have hadd1 : u * minPairs (Yset.card - b_max) = JU.card * minPairs (Yset.card - b_max) + (u - JU.card) * minPairs (Yset.card - b_max) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hJU_le_u]
    have hadd2 : JE.card * minPairs Yset.card = e * minPairs Yset.card + (JE.card - e) * minPairs Yset.card := by
      rw [← Nat.add_mul, Nat.add_sub_of_le he_le_JE]
    rw [hadd1, hadd2, hdiff]; omega
  have hfinal : e * minPairs Yset.card + u * minPairs (Yset.card - b_max) ≤ Yset.card * (Yset.card - 1) / 2 :=
    hshift.trans (by omega)
  have hJE_6 : 0 < e → Yset.card ≤ 6 := by
    intro he
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < JE.card by omega)
    exact (card_le_card (hYcov_E i hi)).trans_eq (pair8_cov_card h3L3 c3 hc3 hsz2 i).1
  rw [hYcard] at hfinal hJE_5 hJE_6
  exact hcheck J.card hJpos hJle Rset.card hRlt hJE_5 hJE_6 hfinal

/-- Pick one available 2-neighbor of `v` in an empty color from `Colors` (`|Colors| ≥ 2`) when
`Nbrs.card ≥ 5`. -/
private lemma exists_one_edge_of_card5 {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (c3 : L3 L → Fin 8)
    (hc3 : ∀ A B : L3 L, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz2 : ∀ γ : Fin 8, ((L3 L).attach.filter fun A => c3 A = γ).card = 2)
    (Colors : Finset (Fin 8)) (Nbrs : Block)
    (hC2 : 2 ≤ Colors.card) (hN5 : 5 ≤ Nbrs.card) :
    ∃ i ∈ Colors, ∃ w ∈ Nbrs, w ∈ Uset (L3 L) c3 i := by
  have h3L3 : ∀ A ∈ L3 L, A.card = 3 := fun A hA => card_eq_three_of_mem_L3 hle3 hA
  have hlinL3 : ∀ A ∈ L3 L, ∀ B ∈ L3 L, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB => hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
  obtain ⟨Y, hYsub, hY5⟩ := exists_subset_card_eq hN5
  by_contra hnone; push Not at hnone
  have hsub : Colors ⊆ univ.filter (fun i : Fin 8 => Y ⊆ covSet (L3 L) c3 i) := by
    intro i hi; refine mem_filter.mpr ⟨mem_univ i, fun y hy => ?_⟩
    by_contra hnc; exact hnone i hi y (hYsub hy) (mem_sdiff.mpr ⟨mem_univ y, hnc⟩)
  have hle1 := (card_le_card hsub).trans (at_most_one_cover5 h3L3 hlinL3 c3 hc3 hsz2 hY5)
  omega

set_option maxHeartbeats 800000 in
/-- **Closure 1**: Unconditionally closes every `H4` space with `|H₅| ≤ 2` (all `8` feasible
degree profiles with at most two vertices of `deg_{L₃}(v) ≤ 3`). -/
private theorem close_card_H5_le_two {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34) (hL3_16 : (L3 L).card = 16)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (hH5_le2 : (H5 L).card ≤ 2) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have h3L3 : ∀ A ∈ L3 L, A.card = 3 := fun A hA => card_eq_three_of_mem_L3 hle3 hA
  have hlinL3 : ∀ A ∈ L3 L, ∀ B ∈ L3 L, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB => hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
  obtain ⟨c3, hc3, hsz2⟩ := pair_color_8_of_card_16 (L3 L) h3L3 hlinL3 hL3_16
  obtain ⟨hfull, hn1, _, _, _, _, _, _⟩ := deg_profile_bounds hsize hlin hcov hle3 hL34 hL3_16 hw12
  have hd2_outside : ∀ v : Fin 12, v ∉ H5 L → deg (E2 L) v ≤ 3 := by
    intro v hv; have hgt : 4 ≤ deg (L3 L) v := by
      by_contra hle; exact hv (mem_filter.mpr ⟨mem_univ v, by omega⟩)
    have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
  have hfinish' : ∀ M : Fin 8 → Space,
      (∀ i, M i ⊆ E2 L) →
      (∀ i, ∀ e ∈ M i, e ⊆ Uset (L3 L) c3 i) →
      (∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) →
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) →
      (∀ v ∈ H5 L, deg (E2 L) v - ((univ.biUnion M).filter fun e => v ∈ e).card ≤ 4) →
      ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro M hME2 hMU hMdisj hMpair hred
    have hbi_sub : univ.biUnion M ⊆ E2 L := biUnion_subset.mpr fun i _ => hME2 i
    have hdeg : ∀ v : Fin 12, ((E2 L \ univ.biUnion M).filter fun e => v ∈ e).card ≤ 4 := by
      intro v; rw [deg_sdiff_eq_sub_count _ hbi_sub v]
      by_cases hv : v ∈ H5 L
      · exact hred v hv
      · have := hd2_outside v hv; omega
    refine color_of_match_absorb_fournier_12 L hsize 8 (by omega) c3 hc3 M hME2 hMdisj hMpair
      (fun i e he A hcA => ?_) hdeg ?_
    · rw [disjoint_left]; intro w hwe hwA
      exact (mem_sdiff.mp (hMU i e he hwe)).2 (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcA⟩, hwA⟩)
    · intro B hB hBne
      have hBH5 : B ⊆ H5 L := by
        intro v hvB
        have hv4 : ((E2 L \ univ.biUnion M).filter fun e => v ∈ e).card = 4 :=
          (mem_filter.mp (hB hvB)).2
        rw [deg_sdiff_eq_sub_count _ hbi_sub v] at hv4
        by_contra hnot; have := hd2_outside v hnot; omega
      exact forest_of_card_le_two (E2 L \ univ.biUnion M)
        (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) (H5 L) hH5_le2 B hBH5 hBne
  -- Case 0: |H5| = 0
  by_cases hH0 : (H5 L).card = 0
  · refine hfinish' (fun _ => ∅) (fun _ => empty_subset _) (fun _ _ h => (notMem_empty _ h).elim)
      (fun _ _ h => (notMem_empty _ h).elim) (fun _ _ _ => disjoint_empty_left _) ?_
    intro v hv; have := card_pos.mpr ⟨v, hv⟩; omega
  -- Case 1: |H5| = 1
  by_cases hH1 : (H5 L).card = 1
  · obtain ⟨h1, hh1eq⟩ := card_eq_one.mp hH1
    have hh1m : h1 ∈ H5 L := by rw [hh1eq]; exact mem_singleton_self h1
    have ht1 : 1 ≤ deg (L3 L) h1 ∧ deg (L3 L) h1 ≤ 3 :=
      ⟨(hfull h1).1, (mem_filter.mp hh1m).2⟩
    have hd2_1 : deg (E2 L) h1 + 2 * deg (L3 L) h1 = 11 := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 h1
    set k1 := deg (E2 L) h1 - 4
    have hF1 : (freeColors (L3 L) c3 h1).card = 8 - deg (L3 L) h1 := freeColors_card c3 hc3 h1
    have hN1 : (g2Nbrs L h1).card = deg (E2 L) h1 := g2Nbrs_card h1
    obtain ⟨S1, hS1sub, hS1card, f1, hf1inj, hf1mem⟩ :=
      pair8_hall_absorb_step hlin hle3 c3 hc3 hsz2 (freeColors (L3 L) c3 h1) ∅ (g2Nbrs L h1)
        (fun _ => ∅) k1 0 (by omega) (fun _ _ _ => disjoint_empty_left _) (fun _ h => (notMem_empty _ h).elim)
        (by
          intro s hs1 hsF r hr Y u e h5 h6 hle
          have hu0 : u = 0 := by simp [u]
          have he_s : e = s := by dsimp only [e]; omega
          rw [hu0, he_s, Nat.zero_mul, add_zero] at hle
          have h5' : Y = 5 → s ≤ 1 := by simpa [he_s] using h5
          have hY_le6 : Y ≤ 6 := h6 (by rw [he_s]; omega)
          -- Case split on deg (L3 L) h1 ∈ {1, 2, 3}
          have ht := ht1.1; have ht' := ht1.2
          interval_cases hdv : deg (L3 L) h1
          · -- t=1: F=7, d=9, k=5; r + 7 < s + 5 => r + 2 < s => Y = 9 - r >= 12 - s (Wait: 9 - r >= 12 - s)
            -- s in {3..7}, r <= s - 3, Y >= 12 - s >= 5
            have hY_ge : 12 - s ≤ Y := by dsimp only [Y]; omega
            interval_cases Y <;> norm_num [minPairs] at hle <;> (try have := h5' rfl) <;> omega
          · -- t=2: F=6, d=7, k=3; r + 6 < s + 3 => r + 3 < s => s in {4,5,6}, Y = 7 - r >= 11 - s
            have hY_ge : 11 - s ≤ Y := by dsimp only [Y]; omega
            interval_cases Y <;> norm_num [minPairs] at hle <;> (try have := h5' rfl) <;> omega
          · -- t=3: F=5, d=5, k=1; r + 5 < s + 1 => r + 4 < s => s = 5, r = 0, Y = 5
            have hs5 : s = 5 := by omega
            have hY5 : Y = 5 := by dsimp only [Y]; omega
            exact absurd (h5' hY5) (by omega))
    let M : Fin 8 → Space := fun i => if i ∈ S1 then {({h1, f1 i} : Block)} else ∅
    refine hfinish' M ?_ ?_ ?_ ?_ ?_
    · intro i e he; simp only [M] at he; split_ifs at he with hi
      · rw [mem_singleton] at he; subst he
        exact (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (hf1mem i hi)).1).1).2.2
      · exact (notMem_empty _ he).elim
    · intro i e he; simp only [M] at he; split_ifs at he with hi
      · rw [mem_singleton] at he; subst he
        intro w hw; rw [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact (mem_filter.mp (hS1sub hi)).2
        · exact (mem_inter.mp (mem_sdiff.mp (hf1mem i hi)).1).2
      · exact (notMem_empty _ he).elim
    · intro i e₁ h1e e₂ h2e hne; simp only [M] at h1e h2e; split_ifs at h1e h2e
      · rw [mem_singleton] at h1e h2e; exact absurd (h1e.trans h2e.symm) hne
      · exact (notMem_empty _ h1e).elim
    · intro i j hij; rw [disjoint_left]; intro e h1e h2e
      simp only [M] at h1e h2e; split_ifs at h1e with hi <;> split_ifs at h2e with hj
      · rw [mem_singleton] at h1e h2e
        have heq : ({h1, f1 i} : Block) = ({h1, f1 j} : Block) := h1e.symm.trans h2e
        have hfne1 : f1 i ≠ h1 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (hf1mem i hi)).1).1).2.1
        have hm : f1 i ∈ ({h1, f1 j} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self (f1 i))
        rw [mem_insert, mem_singleton] at hm
        rcases hm with h | h
        · exact hfne1 h
        · exact hij (hf1inj hi hj h)
      · exact (notMem_empty _ h2e).elim
      · exact (notMem_empty _ h1e).elim
      · exact (notMem_empty _ h1e).elim
    · intro v hv; rw [hh1eq, mem_singleton] at hv; rw [hv]
      have hge : k1 ≤ ((univ.biUnion M).filter fun e => h1 ∈ e).card := by
        rw [← hS1card]
        refine card_le_card_of_injOn (fun i => ({h1, f1 i} : Block)) ?_ ?_
        · intro i hi; have hiS := mem_coe.mp hi
          refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩, mem_insert_self h1 _⟩
          simp [M, hiS]
        · intro i h1i j h2j heq
          have hiS := mem_coe.mp h1i; have hjS := mem_coe.mp h2j
          have hfne1 : f1 i ≠ h1 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (hf1mem i hiS)).1).1).2.1
          have heq' : ({h1, f1 i} : Block) = ({h1, f1 j} : Block) := heq
          have hm : f1 i ∈ ({h1, f1 j} : Block) := heq' ▸ mem_insert_of_mem (mem_singleton_self (f1 i))
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact absurd h hfne1
          · exact hf1inj hiS hjS h
      omega
  -- Case 2: |H5| = 2
  have hH2 : (H5 L).card = 2 := by omega
  obtain ⟨a, b, hab, hH2eq⟩ := card_eq_two.mp hH2
  -- WLOG deg (L3 L) a ≤ deg (L3 L) b
  have hsym : ∀ h1 h2 : Fin 12, h1 ≠ h2 → H5 L = {h1, h2} → deg (L3 L) h1 ≤ deg (L3 L) h2 →
      ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro h1 h2 h12 hHeq hle12
    have hh1H : h1 ∈ H5 L := hHeq.symm ▸ mem_insert_self h1 {h2}
    have hh2H : h2 ∈ H5 L := hHeq.symm ▸ mem_insert_of_mem (mem_singleton_self h2)
    have ht1 : 1 ≤ deg (L3 L) h1 ∧ deg (L3 L) h1 ≤ 3 := ⟨(hfull h1).1, (mem_filter.mp hh1H).2⟩
    have ht2 : 1 ≤ deg (L3 L) h2 ∧ deg (L3 L) h2 ≤ 3 := ⟨(hfull h2).1, (mem_filter.mp hh2H).2⟩
    have hnot_both1 : ¬ (deg (L3 L) h1 = 1 ∧ deg (L3 L) h2 = 1) := by
      rintro ⟨h1e, h2e⟩
      have hsub2 : ({h1, h2} : Block) ⊆ univ.filter (fun v : Fin 12 => deg (L3 L) v = 1) := by
        intro v hv; rw [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have := card_le_card hsub2; rw [card_pair h12] at this; omega
    have ht2_ge2 : 2 ≤ deg (L3 L) h2 := by omega
    have hd1 : deg (E2 L) h1 + 2 * deg (L3 L) h1 = 11 := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 h1
    have hd2 : deg (E2 L) h2 + 2 * deg (L3 L) h2 = 11 := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 h2
    have hF1 : (freeColors (L3 L) c3 h1).card = 8 - deg (L3 L) h1 := freeColors_card c3 hc3 h1
    have hF2 : (freeColors (L3 L) c3 h2).card = 8 - deg (L3 L) h2 := freeColors_card c3 hc3 h2
    have hN1 : (g2Nbrs L h1).card = deg (E2 L) h1 := g2Nbrs_card h1
    have hN2 : (g2Nbrs L h2).card = deg (E2 L) h2 := g2Nbrs_card h2
    -- Subcase 2a: {h1, h2} ∈ E2 L
    by_cases hedge : ({h1, h2} : Block) ∈ E2 L
    · -- Absorb {h1, h2} in a common free color c0!
      have hcomm_pos : 0 < (freeColors (L3 L) c3 h1 ∩ freeColors (L3 L) c3 h2).card := by
        have huc := card_union_add_card_inter (freeColors (L3 L) c3 h1) (freeColors (L3 L) c3 h2)
        have hle8 : (freeColors (L3 L) c3 h1 ∪ freeColors (L3 L) c3 h2).card ≤ 8 :=
          (card_le_univ _).trans_eq (Fintype.card_fin 8)
        omega
      obtain ⟨c0, hc0⟩ := card_pos.mp hcomm_pos
      have hc0_1 : c0 ∈ freeColors (L3 L) c3 h1 := (mem_inter.mp hc0).1
      have hc0_2 : c0 ∈ freeColors (L3 L) c3 h2 := (mem_inter.mp hc0).2
      set C1 := (freeColors (L3 L) c3 h1).erase c0
      set C2 := (freeColors (L3 L) c3 h2).erase c0
      set N1 := (g2Nbrs L h1).erase h2
      set N2 := (g2Nbrs L h2).erase h1
      have hC1c : C1.card = 7 - deg (L3 L) h1 := by rw [card_erase_of_mem hc0_1, hF1]; omega
      have hC2c : C2.card = 7 - deg (L3 L) h2 := by rw [card_erase_of_mem hc0_2, hF2]; omega
      have hh2N1 : h2 ∈ g2Nbrs L h1 := mem_filter.mpr ⟨mem_univ h2, h12.symm, hedge⟩
      have hh1N2 : h1 ∈ g2Nbrs L h2 := mem_filter.mpr ⟨mem_univ h1, h12, by rw [pair_comm]; exact hedge⟩
      have hN1c : N1.card = deg (E2 L) h1 - 1 := by rw [card_erase_of_mem hh2N1, hN1]
      have hN2c : N2.card = deg (E2 L) h2 - 1 := by rw [card_erase_of_mem hh1N2, hN2]
      set k1 := deg (E2 L) h1 - 5
      set k2 := deg (E2 L) h2 - 5
      -- Step 1: absorb k1 edges at h1 from C1 into N1
      obtain ⟨S1, hS1sub, hS1card, f1, hf1inj, hf1mem⟩ :=
        pair8_hall_absorb_step hlin hle3 c3 hc3 hsz2 C1 ∅ N1 (fun _ => ∅) k1 0 (by omega)
          (fun _ _ _ => disjoint_empty_left _) (fun _ h => (notMem_empty _ h).elim)
          (by
            intro s hs1 hsF r hr Y u e h5 h6 hle
            have hu0 : u = 0 := by simp [u]
            have he_s : e = s := by dsimp only [e]; omega
            rw [hu0, he_s, Nat.zero_mul, add_zero] at hle
            have h5' : Y = 5 → s ≤ 1 := by simpa [he_s] using h5
            have hY_le6 : Y ≤ 6 := h6 (by rw [he_s]; omega)
            have ht := ht1.1; have ht' := ht1.2
            interval_cases hdv : deg (L3 L) h1
            · -- t1=1: C1=6, N1=8, k1=4; r + 6 < s + 4 => r + 2 < s => s in {3..6}, Y = 8 - r >= 11 - s
              have hY_ge : 11 - s ≤ Y := by dsimp only [Y]; omega
              interval_cases Y <;> norm_num [minPairs] at hle <;> (try have := h5' rfl) <;> omega
            · -- t1=2: C1=5, N1=6, k1=2; r + 5 < s + 2 => r + 3 < s => s in {4,5}, Y = 6 - r >= 10 - s
              have hY_ge : 10 - s ≤ Y := by dsimp only [Y]; omega
              interval_cases Y <;> norm_num [minPairs] at hle <;> (try have := h5' rfl) <;> omega
            · -- t1=3: k1 = 0 => r + 4 < s ≤ 4, impossible!
              omega)
      -- Step 2: absorb k2 edges at h2 from C2 into N2, avoiding {h1, f1 i} for i ∈ S1 (note h1 ∉ N2!)
      let blk : Fin 8 → Block := fun i => if i ∈ S1 then ({h1, f1 i} : Block) else ∅
      have hblk_le1 : ∀ i ∈ S1, (blk i ∩ N2).card ≤ 1 := by
        intro i hi; simp only [blk, hi, dite_true]
        have hsub1 : ({h1, f1 i} : Block) ∩ N2 ⊆ {f1 i} := by
          intro w hw; have hw' := mem_inter.mp hw
          rw [mem_insert, mem_singleton] at hw'
          rcases hw'.1 with hwh1 | hwf
          · subst w; exact absurd hw'.2 (notMem_erase h1 _)
          · subst w; exact mem_singleton_self _
        exact (card_le_card hsub1).trans_eq (card_singleton _)
      obtain ⟨S2, hS2sub, hS2card, f2, hf2inj, hf2mem⟩ :=
        pair8_hall_absorb_step hlin hle3 c3 hc3 hsz2 C2 S1 N2 blk k2 1 (by omega)
          (fun i _ hiNot => by simp [blk, hiNot]) hblk_le1
          (by
            intro s hs1 hsF r hr Y u e h5 h6 hle
            have hCU_le : (C2 ∩ S1).card ≤ k1 := hS1card ▸ card_le_card inter_subset_right
            have hu_le : u ≤ min s k1 := min_le_min le_rfl hCU_le
            have ht2_l := ht2_ge2; have ht2_u := ht2.2
            interval_cases hdv2 : deg (L3 L) h2
            · -- t2=2: C2=5, N2=6, k2=2; r + 5 < s + 2 => r + 3 < s => s in {4, 5}, Y = 6 - r
              -- Also k1 ≤ 4 (since t1 ≥ 1)
              have hk1_le4 : k1 ≤ 4 := by omega
              have hu_le4 : u ≤ 4 := hu_le.trans (min_le_right s k1 |>.trans hk1_le4)
              have hu_le_s : u ≤ s := min_le_left _ _
              have he_def : e = s - u := rfl
              have hY_ge : 10 - s ≤ Y := by dsimp only [Y]; omega
              have hs_u : s ≤ 5 := by omega
              have hs_l : 4 ≤ s := by omega
              interval_cases s
              · -- s = 4, r = 0, Y = 6: e*minPairs 6 + u*minPairs 5 = 6*e + 4*u >= 4*4 = 16 > 15!
                have hY6 : Y = 6 := by dsimp only [Y]; omega
                rw [hY6] at hle; norm_num [minPairs] at hle; omega
              · -- s = 5, r ≤ 1, Y ∈ {5, 6}: u ≤ 4 => e ≥ 1!
                have he1 : 1 ≤ e := by dsimp only [e]; omega
                by_cases hY5 : Y = 5
                · rw [hY5] at hle; norm_num [minPairs] at hle; omega
                · have hY6 : Y = 6 := by dsimp only [Y]; omega
                  rw [hY6] at hle; norm_num [minPairs] at hle; omega
            · -- t2=3: k2 = 0 => r + 4 < s ≤ 4, impossible!
              omega)
      let M : Fin 8 → Space := fun i =>
        (if i = c0 then {({h1, h2} : Block)} else ∅) ∪
        (if i ∈ S1 then {({h1, f1 i} : Block)} else ∅) ∪
        (if i ∈ S2 then {({h2, f2 i} : Block)} else ∅)
      have hc0_notS1 : c0 ∉ S1 := fun h => notMem_erase c0 _ (hS1sub h)
      have hc0_notS2 : c0 ∉ S2 := fun h => notMem_erase c0 _ (hS2sub h)
      have hf1_props : ∀ i ∈ S1, f1 i ≠ h1 ∧ f1 i ≠ h2 ∧ ({h1, f1 i} : Block) ∈ E2 L ∧ f1 i ∈ Uset (L3 L) c3 i := by
        intro i hi
        have hm := hf1mem i hi
        have hN := (mem_inter.mp (mem_sdiff.mp hm).1).1
        have hU := (mem_inter.mp (mem_sdiff.mp hm).1).2
        have hNe := mem_erase.mp hN
        have hNg := (mem_filter.mp hNe.2).2
        exact ⟨hNg.1, hNe.1, hNg.2, hU⟩
      have hf2_props : ∀ i ∈ S2, f2 i ≠ h2 ∧ f2 i ≠ h1 ∧ ({h2, f2 i} : Block) ∈ E2 L ∧
          f2 i ∈ Uset (L3 L) c3 i ∧ (i ∈ S1 → f2 i ≠ f1 i) := by
        intro i hi
        have hm := hf2mem i hi
        have hN := (mem_inter.mp (mem_sdiff.mp hm).1).1
        have hU := (mem_inter.mp (mem_sdiff.mp hm).1).2
        have hNB := (mem_sdiff.mp hm).2
        have hNe := mem_erase.mp hN
        have hNg := (mem_filter.mp hNe.2).2
        refine ⟨hNg.1, hNe.1, hNg.2, hU, fun hiS1 heq => hNB ?_⟩
        simp only [blk, hiS1, dite_true, heq]; exact mem_insert_of_mem (mem_singleton_self _)
      refine hfinish' M ?_ ?_ ?_ ?_ ?_
      · intro i e he; simp only [M, mem_union] at he
        rcases he with (he | he) | he
        · split_ifs at he with h
          · rw [mem_singleton] at he; exact he ▸ hedge
          · exact (notMem_empty _ he).elim
        · split_ifs at he with h
          · rw [mem_singleton] at he; exact he ▸ (hf1_props i h).2.2.1
          · exact (notMem_empty _ he).elim
        · split_ifs at he with h
          · rw [mem_singleton] at he; exact he ▸ (hf2_props i h).2.2.1
          · exact (notMem_empty _ he).elim
      · intro i e he; simp only [M, mem_union] at he
        rcases he with (he | he) | he
        · split_ifs at he with hi
          · subst hi; rw [mem_singleton] at he; subst he
            intro w hw; rw [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact (mem_filter.mp hc0_1).2
            · exact (mem_filter.mp hc0_2).2
          · exact (notMem_empty _ he).elim
        · split_ifs at he with hi
          · rw [mem_singleton] at he; subst he
            intro w hw; rw [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact (mem_filter.mp (mem_of_mem_erase (hS1sub hi))).2
            · exact (hf1_props i hi).2.2.2
          · exact (notMem_empty _ he).elim
        · split_ifs at he with hi
          · rw [mem_singleton] at he; subst he
            intro w hw; rw [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact (mem_filter.mp (mem_of_mem_erase (hS2sub hi))).2
            · exact (hf2_props i hi).2.2.2.1
          · exact (notMem_empty _ he).elim
      · intro i e₁ h1e e₂ h2e hne
        have hcase : ∀ a1 a2, a1 ∈ M i → a2 ∈ M i → a1 ≠ a2 → Disjoint a1 a2 := by
          intro a1 a2 ha1 ha2 h12a
          simp only [M, mem_union] at ha1 ha2
          have hnot_c0_s1 : i = c0 → i ∉ S1 := fun h => h ▸ hc0_notS1
          have hnot_c0_s2 : i = c0 → i ∉ S2 := fun h => h ▸ hc0_notS2
          rcases ha1 with (ha1 | ha1) | ha1 <;> rcases ha2 with (ha2 | ha2) | ha2 <;>
            (split_ifs at ha1 with hA <;> try exact (notMem_empty _ ha1).elim) <;>
            (split_ifs at ha2 with hB <;> try exact (notMem_empty _ ha2).elim) <;>
            rw [mem_singleton] at ha1 ha2 <;> subst ha1 <;> subst ha2
          · exact absurd rfl h12a
          · exact absurd hB (hnot_c0_s1 hA)
          · exact absurd hB (hnot_c0_s2 hA)
          · exact absurd hA (hnot_c0_s1 hB)
          · exact absurd rfl h12a
          · rw [disjoint_left]; intro w hw1 hw2
            rw [mem_insert, mem_singleton] at hw1 hw2
            rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
            · exact h12 h
            · exact (hf2_props i hB).2.1 h.symm
            · exact (hf1_props i hA).2.1 h
            · exact (hf2_props i hB).2.2.2.2 hA h.symm
          · exact absurd hA (hnot_c0_s2 hB)
          · rw [disjoint_left]; intro w hw1 hw2
            rw [mem_insert, mem_singleton] at hw1 hw2
            rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
            · exact h12.symm h
            · exact (hf1_props i hB).2.1 h.symm
            · exact (hf2_props i hA).2.1 h
            · exact (hf2_props i hA).2.2.2.2 hB h
          · exact absurd rfl h12a
        exact hcase e₁ e₂ h1e h2e hne
      · intro i j hij; rw [disjoint_left]; intro e h1e h2e
        simp only [M, mem_union] at h1e h2e
        rcases h1e with (h1e | h1e) | h1e <;> rcases h2e with (h2e | h2e) | h2e <;>
          (split_ifs at h1e with hA <;> try exact (notMem_empty _ h1e).elim) <;>
          (split_ifs at h2e with hB <;> try exact (notMem_empty _ h2e).elim) <;>
          rw [mem_singleton] at h1e h2e
        · exact hij (hA.trans hB.symm)
        · have heq := h1e.symm.trans h2e
          have hm : h2 ∈ ({h1, f1 j} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self h2)
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact h12.symm h
          · exact (hf1_props j hB).2.1 h.symm
        · have heq := h1e.symm.trans h2e
          have hm : h1 ∈ ({h2, f2 j} : Block) := heq ▸ mem_insert_self h1 {h2}
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact h12 h
          · exact (hf2_props j hB).2.1 h.symm
        · have heq := h1e.symm.trans h2e
          have hm : h2 ∈ ({h1, f1 i} : Block) := heq.symm ▸ mem_insert_of_mem (mem_singleton_self h2)
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact h12.symm h
          · exact (hf1_props i hA).2.1 h.symm
        · have heq := h1e.symm.trans h2e
          have hm : f1 i ∈ ({h1, f1 j} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self (f1 i))
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact (hf1_props i hA).1 h
          · exact hij (hf1inj hA hB h)
        · have heq := h1e.symm.trans h2e
          have hm : h1 ∈ ({h2, f2 j} : Block) := heq ▸ mem_insert_self h1 _
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact h12 h
          · exact (hf2_props j hB).2.1 h.symm
        · have heq := h1e.symm.trans h2e
          have hm : h1 ∈ ({h2, f2 i} : Block) := heq.symm ▸ mem_insert_self h1 {h2}
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact h12 h
          · exact (hf2_props i hA).2.1 h.symm
        · have heq := h1e.symm.trans h2e
          have hm : h1 ∈ ({h2, f2 i} : Block) := heq.symm ▸ mem_insert_self h1 _
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact h12 h
          · exact (hf2_props i hA).2.1 h.symm
        · have heq := h1e.symm.trans h2e
          have hm : f2 i ∈ ({h2, f2 j} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self (f2 i))
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact (hf2_props i hA).1 h
          · exact hij (hf2inj hA hB h)
      · intro v hv; rw [hHeq, mem_insert, mem_singleton] at hv
        rcases hv with hv_eq | hv_eq
        · rw [hv_eq]
          -- h1 gets {h1, h2} plus k1 edges {h1, f1 i} (all distinct from {h1, h2}!)
          have hge : k1 + 1 ≤ ((univ.biUnion M).filter fun e => h1 ∈ e).card := by
            have hsub_u : insert ({h1, h2} : Block) (S1.image fun i => ({h1, f1 i} : Block)) ⊆
                (univ.biUnion M).filter fun e => h1 ∈ e := by
              intro e he; rw [mem_insert, mem_image] at he
              rcases he with rfl | ⟨i, hi, rfl⟩
              · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨c0, mem_univ c0, by simp [M]⟩, mem_insert_self h1 _⟩
              · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, by simp [M, hi]⟩, mem_insert_self h1 _⟩
            have hnot_in : ({h1, h2} : Block) ∉ S1.image (fun i => ({h1, f1 i} : Block)) := by
              intro h; obtain ⟨i, hi, heq⟩ := mem_image.mp h
              have hm : h2 ∈ ({h1, f1 i} : Block) := heq.symm ▸ mem_insert_of_mem (mem_singleton_self h2)
              rw [mem_insert, mem_singleton] at hm
              rcases hm with h' | h'
              · exact h12.symm h'
              · exact (hf1_props i hi).2.1 h'.symm
            have hinj1 : Set.InjOn (fun i => ({h1, f1 i} : Block)) S1 := by
              intro i h1i j h2j heq
              have hiS := mem_coe.mp h1i; have hjS := mem_coe.mp h2j
              have heq' : ({h1, f1 i} : Block) = ({h1, f1 j} : Block) := heq
              have hm : f1 i ∈ ({h1, f1 j} : Block) := heq' ▸ mem_insert_of_mem (mem_singleton_self (f1 i))
              rw [mem_insert, mem_singleton] at hm
              rcases hm with h' | h'
              · exact absurd h' (hf1_props i hiS).1
              · exact hf1inj hiS hjS h'
            have hle := card_le_card hsub_u
            rw [card_insert_of_notMem hnot_in, card_image_of_injOn hinj1, hS1card] at hle; exact hle
          omega
        · rw [hv_eq]
          -- h2 gets {h1, h2} plus k2 edges {h2, f2 i}
          have hge : k2 + 1 ≤ ((univ.biUnion M).filter fun e => h2 ∈ e).card := by
            have hsub_u : insert ({h1, h2} : Block) (S2.image fun i => ({h2, f2 i} : Block)) ⊆
                (univ.biUnion M).filter fun e => h2 ∈ e := by
              intro e he; rw [mem_insert, mem_image] at he
              rcases he with rfl | ⟨i, hi, rfl⟩
              · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨c0, mem_univ c0, by simp [M]⟩,
                  mem_insert_of_mem (mem_singleton_self h2)⟩
              · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, by simp [M, hi]⟩, mem_insert_self h2 _⟩
            have hnot_in : ({h1, h2} : Block) ∉ S2.image (fun i => ({h2, f2 i} : Block)) := by
              intro h; obtain ⟨i, hi, heq⟩ := mem_image.mp h
              have hm : h1 ∈ ({h2, f2 i} : Block) := heq.symm ▸ mem_insert_self h1 {h2}
              rw [mem_insert, mem_singleton] at hm
              rcases hm with h' | h'
              · exact h12 h'
              · exact (hf2_props i hi).2.1 h'.symm
            have hinj2 : Set.InjOn (fun i => ({h2, f2 i} : Block)) S2 := by
              intro i h1i j h2j heq
              have hiS := mem_coe.mp h1i; have hjS := mem_coe.mp h2j
              have heq' : ({h2, f2 i} : Block) = ({h2, f2 j} : Block) := heq
              have hm : f2 i ∈ ({h2, f2 j} : Block) := heq' ▸ mem_insert_of_mem (mem_singleton_self (f2 i))
              rw [mem_insert, mem_singleton] at hm
              rcases hm with h' | h'
              · exact absurd h' (hf2_props i hiS).1
              · exact hf2inj hiS hjS h'
            have hle := card_le_card hsub_u
            rw [card_insert_of_notMem hnot_in, card_image_of_injOn hinj2, hS2card] at hle; exact hle
          omega
    · -- Subcase 2b: {h1, h2} ∉ E2 L! So h1 ∉ g2Nbrs L h2 and h2 ∉ g2Nbrs L h1!
      -- Moreover, h1 and h2 share a 3-block T0 ∈ L3 L!
      obtain ⟨T0, hT0L, hh1T0, hh2T0⟩ := hcov h1 h2 h12
      have hT03 : 3 ≤ T0.card := by
        by_contra hlt; have hT02 : T0.card = 2 := by have := hsize T0 hT0L; omega
        have hTeq : T0 = ({h1, h2} : Block) := by
          refine (eq_of_subset_of_card_le ?_ (by rw [card_pair h12, hT02])).symm
          intro w hw; rw [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        exact hedge (hTeq ▸ mem_filter.mpr ⟨hT0L, hT02⟩)
      have hh2_notN1 : h2 ∉ g2Nbrs L h1 := fun h => hedge (mem_filter.mp h).2.2
      have hh1_notN2 : h1 ∉ g2Nbrs L h2 := fun h => hedge (by rw [pair_comm]; exact (mem_filter.mp h).2.2)
      -- When t1 = 1, T0 is h1's UNIQUE triple, so freeColors h2 ⊆ freeColors h1, and
      -- freeColors h1 \ freeColors h2 has size (deg L3 h2 - 1) ≥ 1!
      -- We absorb k1 = deg(E2, h1) - 4 edges at h1 such that at most (k1 - (t2 - t1)) of them lie in freeColors h2
      -- (for t1 = 1, pick t2 - 1 edges first in freeColors h1 \ freeColors h2!).
      set k1 := deg (E2 L) h1 - 4
      set k2 := deg (E2 L) h2 - 4
      have hex_S1 : ∃ S1 ⊆ freeColors (L3 L) c3 h1, S1.card = k1 ∧
          (S1 ∩ freeColors (L3 L) c3 h2).card ≤ (if deg (L3 L) h1 = 1 then 6 - deg (L3 L) h2 else k1) ∧
          ∃ f1 : Fin 8 → Fin 12, Set.InjOn f1 S1 ∧
            ∀ i ∈ S1, f1 i ∈ g2Nbrs L h1 ∩ Uset (L3 L) c3 i := by
        by_cases ht1_1 : deg (L3 L) h1 = 1
        · -- t1 = 1: freeColors h2 ⊆ freeColors h1, diff D = freeColors h1 \ freeColors h2 has size t2 - 1 ∈ {1, 2}
          have hsub21 : freeColors (L3 L) c3 h2 ⊆ freeColors (L3 L) c3 h1 := by
            intro i hi; refine mem_filter.mpr ⟨mem_univ i, mem_sdiff.mpr ⟨mem_univ h1, fun hcov1 => ?_⟩⟩
            obtain ⟨A, hAi, hh1A⟩ := mem_biUnion.mp hcov1
            have hA_eq : A.1 = T0 := by
              have h1T : T0 ∈ inc (L3 L) h1 := mem_filter.mpr ⟨mem_filter.mpr ⟨hT0L, hT03⟩, hh1T0⟩
              have h1A : A.1 ∈ inc (L3 L) h1 := mem_filter.mpr ⟨A.2, hh1A⟩
              exact Finset.card_le_one.mp (by dsimp [deg] at ht1_1; omega : (inc (L3 L) h1).card ≤ 1) A.1 h1A T0 h1T
            have hnot2 := (mem_sdiff.mp (mem_filter.mp hi).2).2
            exact hnot2 (mem_biUnion.mpr ⟨A, hAi, hA_eq ▸ hh2T0⟩)
          set D := freeColors (L3 L) c3 h1 \ freeColors (L3 L) c3 h2
          have hDc : D.card = deg (L3 L) h2 - 1 := by
            rw [card_sdiff_of_subset hsub21, hF1, hF2, ht1_1]; omega
          -- Every i ∈ D has ≥ 9 - 6 = 3 vertices in g2Nbrs L h1 ∩ Uset i, so pick distinct edges for ALL of D!
          have hD_ge3 : ∀ i ∈ D, 3 ≤ (g2Nbrs L h1 ∩ Uset (L3 L) c3 i).card := by
            intro i _
            have hsub_u : g2Nbrs L h1 ⊆ (g2Nbrs L h1 ∩ Uset (L3 L) c3 i) ∪ covSet (L3 L) c3 i := by
              intro w hw
              by_cases hc : w ∈ covSet (L3 L) c3 i
              · exact mem_union_right _ hc
              · exact mem_union_left _ (mem_inter.mpr ⟨hw, mem_sdiff.mpr ⟨mem_univ w, hc⟩⟩)
            have hle := (card_le_card hsub_u).trans (card_union_le _ _)
            rw [hN1, (pair8_cov_card h3L3 c3 hc3 hsz2 i).1] at hle; omega
          -- By Hall on D (|D| ∈ {1, 2}, each |avail| ≥ 3 ≥ |D|), pick injection fD on D!
          obtain ⟨SD, hSDsub, hSDc, fD, hfDinj, hfDmem⟩ :=
            hall_defect D (g2Nbrs L h1) (fun i => g2Nbrs L h1 ∩ Uset (L3 L) c3 i)
              (fun _ _ => inter_subset_left) D.card le_rfl (fun J hJ => by
                by_cases hJe : J = ∅
                · subst hJe; simp
                · obtain ⟨i0, hi0⟩ := nonempty_iff_ne_empty.mpr hJe
                  have h3 := hD_ge3 i0 (hJ hi0)
                  have hle : (g2Nbrs L h1 ∩ Uset (L3 L) c3 i0).card ≤ (J.biUnion fun i => g2Nbrs L h1 ∩ Uset (L3 L) c3 i).card :=
                    card_le_card (subset_biUnion_of_mem (fun i => g2Nbrs L h1 ∩ Uset (L3 L) c3 i) hi0)
                  have hJle : J.card ≤ 2 := (card_le_card hJ).trans (by omega)
                  omega)
          have hSDeq : SD = D := eq_of_subset_of_card_le hSDsub (by rw [hSDc])
          subst hSDeq
          -- Now pick k1 - D.card = 6 - t2 MORE edges at h1 from freeColors h2 avoiding fD '' D!
          set usedN := D.image fD
          have husedN_c : usedN.card = D.card := card_image_of_injOn hfDinj
          have husedN_sub : usedN ⊆ g2Nbrs L h1 := by
            intro w hw; obtain ⟨i, hi, rfl⟩ := mem_image.mp hw; exact (mem_inter.mp (hfDmem i hi)).1
          set N1' := g2Nbrs L h1 \ usedN
          have hN1'c : N1'.card = 10 - deg (L3 L) h2 := by
            rw [card_sdiff_of_subset husedN_sub, hN1, husedN_c, hDc]; omega
          set k1' := 6 - deg (L3 L) h2
          obtain ⟨S1', hS1'sub, hS1'c, f1', hf1'inj, hf1'mem⟩ :=
            pair8_hall_absorb_step hlin hle3 c3 hc3 hsz2 (freeColors (L3 L) c3 h2) ∅ N1' (fun _ => ∅) k1' 0
              (by omega) (fun _ _ _ => disjoint_empty_left _) (fun _ h => (notMem_empty _ h).elim)
              (by
                intro s hs1 hsF r hr Y u e h5 h6 hle
                have hu0 : u = 0 := by simp [u]
                have he_s : e = s := by dsimp only [e]; omega
                rw [hu0, he_s, Nat.zero_mul, add_zero] at hle
                have h5' : Y = 5 → s ≤ 1 := by simpa [he_s] using h5
                have hY_le6 : Y ≤ 6 := h6 (by rw [he_s]; omega)
                have h2l := ht2_ge2; have h2u := ht2.2
                interval_cases hdv2 : deg (L3 L) h2
                · -- t2=2: F2=6, N1'=8, k1'=4; r + 6 < s + 4 => s in {3..6}, Y = 8 - r >= 11 - s
                  have hY_ge : 11 - s ≤ Y := by dsimp only [Y]; omega
                  interval_cases Y <;> norm_num [minPairs] at hle <;> (try have := h5' rfl) <;> omega
                · -- t2=3: F2=5, N1'=7, k1'=3; r + 5 < s + 3 => s in {3,4,5}, Y = 7 - r >= 10 - s
                  have hY_ge : 10 - s ≤ Y := by dsimp only [Y]; omega
                  interval_cases Y <;> norm_num [minPairs] at hle <;> (try have := h5' rfl) <;> omega)
          have hdisj_DS1' : Disjoint D S1' := Disjoint.mono_right hS1'sub disjoint_sdiff_self_left
          refine ⟨D ∪ S1', union_subset sdiff_subset (hS1'sub.trans hsub21), ?_, ?_,
            fun i => if i ∈ D then fD i else f1' i, ?_, ?_⟩
          · rw [card_union_of_disjoint hdisj_DS1', hDc, hS1'c]; omega
          · rw [if_pos ht1_1]
            have heq : (D ∪ S1') ∩ freeColors (L3 L) c3 h2 = S1' := by
              ext i; simp only [mem_inter, mem_union]; constructor
              · rintro ⟨hD | hS, h2⟩
                · exact absurd h2 (mem_sdiff.mp hD).2
                · exact hS
              · intro hS; exact ⟨Or.inr hS, hS1'sub hS⟩
            rw [heq, hS1'c]
          · intro i h1i j h2j heq
            have hi := mem_coe.mp h1i; have hj := mem_coe.mp h2j
            rcases mem_union.mp hi with hiD | hiS <;> rcases mem_union.mp hj with hjD | hjS
            · simp only [hiD, hjD, ite_true] at heq; exact hfDinj hiD hjD heq
            · have hjnot : j ∉ D := fun h => disjoint_left.mp hdisj_DS1' h hjS
              simp only [hiD, hjnot, ite_true, ite_false] at heq
              have hmem := (mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp (hf1'mem j hjS)).1).1).2
              exact absurd (heq ▸ mem_image.mpr ⟨i, hiD, rfl⟩) hmem
            · have hinot : i ∉ D := fun h => disjoint_left.mp hdisj_DS1' h hiS
              simp only [hinot, hjD, ite_true, ite_false] at heq
              have hmem := (mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp (hf1'mem i hiS)).1).1).2
              exact absurd (heq.symm ▸ mem_image.mpr ⟨j, hjD, rfl⟩) hmem
            · have hinot : i ∉ D := fun h => disjoint_left.mp hdisj_DS1' h hiS
              have hjnot : j ∉ D := fun h => disjoint_left.mp hdisj_DS1' h hjS
              simp only [hinot, hjnot, ite_false] at heq; exact hf1'inj hiS hjS heq
          · intro i hi; rcases mem_union.mp hi with hiD | hiS
            · simp only [hiD, ite_true]; exact hfDmem i hiD
            · have hinot : i ∉ D := fun h => disjoint_left.mp hdisj_DS1' h hiS
              simp only [hinot, ite_false]
              have hm := (mem_sdiff.mp (hf1'mem i hiS)).1
              exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hm).1).1, (mem_inter.mp hm).2⟩
        · -- t1 ∈ {2, 3}: just absorb k1 edges directly from freeColors h1!
          obtain ⟨S1, hS1sub, hS1card, f1, hf1inj, hf1mem⟩ :=
            pair8_hall_absorb_step hlin hle3 c3 hc3 hsz2 (freeColors (L3 L) c3 h1) ∅ (g2Nbrs L h1)
              (fun _ => ∅) k1 0 (by omega) (fun _ _ _ => disjoint_empty_left _) (fun _ h => (notMem_empty _ h).elim)
              (by
                intro s hs1 hsF r hr Y u e h5 h6 hle
                have hu0 : u = 0 := by simp [u]
                have he_s : e = s := by dsimp only [e]; omega
                rw [hu0, he_s, Nat.zero_mul, add_zero] at hle
                have h5' : Y = 5 → s ≤ 1 := by simpa [he_s] using h5
                have hY_le6 : Y ≤ 6 := h6 (by rw [he_s]; omega)
                have h1l : 2 ≤ deg (L3 L) h1 := by omega
                have h1u := ht1.2
                interval_cases hdv1 : deg (L3 L) h1
                · have hY_ge : 11 - s ≤ Y := by dsimp only [Y]; omega
                  interval_cases Y <;> norm_num [minPairs] at hle <;> (try have := h5' rfl) <;> omega
                · have hs5 : s = 5 := by omega
                  have hY5 : Y = 5 := by dsimp only [Y]; omega
                  exact absurd (h5' hY5) (by omega))
          refine ⟨S1, hS1sub, hS1card, ?_, f1, hf1inj, fun i hi => (mem_sdiff.mp (hf1mem i hi)).1⟩
          rw [if_neg ht1_1]; exact hS1card ▸ card_le_card inter_subset_left
      obtain ⟨S1, hS1sub, hS1card, hS1inter_le, f1, hf1inj, hf1mem⟩ := hex_S1
      -- Now absorb k2 edges at h2 from freeColors h2 into g2Nbrs L h2, avoiding {h1, f1 i} for i ∈ S1!
      let blk : Fin 8 → Block := fun i => if i ∈ S1 then ({h1, f1 i} : Block) else ∅
      have hblk_le1 : ∀ i ∈ S1, (blk i ∩ g2Nbrs L h2).card ≤ 1 := by
        intro i hi; simp only [blk, hi, dite_true]
        have hsub1 : ({h1, f1 i} : Block) ∩ g2Nbrs L h2 ⊆ {f1 i} := by
          intro w hw; have hw' := mem_inter.mp hw; rw [mem_insert, mem_singleton] at hw'
          rcases hw'.1 with rfl | rfl
          · exact absurd hw'.2 hh1_notN2
          · exact mem_singleton_self _
        exact (card_le_card hsub1).trans_eq (card_singleton _)
      obtain ⟨S2, hS2sub, hS2card, f2, hf2inj, hf2mem⟩ :=
        pair8_hall_absorb_step hlin hle3 c3 hc3 hsz2 (freeColors (L3 L) c3 h2) S1 (g2Nbrs L h2) blk k2 1
          (by omega) (fun i _ hiNot => by simp [blk, hiNot]) hblk_le1
          (by
            intro s hs1 hsF r hr Y u e h5 h6 hle
            have hCU_le : (freeColors (L3 L) c3 h2 ∩ S1).card ≤
                (if deg (L3 L) h1 = 1 then 6 - deg (L3 L) h2 else k1) := by
              rw [inter_comm]; exact hS1inter_le
            have h2l := ht2_ge2; have h2u := ht2.2
            interval_cases hdv2 : deg (L3 L) h2
            · -- t2 = 2: F2 = 6, N2 = 7, k2 = 3; r + 6 < s + 3 => s in {4, 5, 6}, Y = 7 - r >= 11 - s
              -- Also (freeColors h2 ∩ S1).card ≤ 4 (if t1=1 then 6-2=4; if t1=2 then k1=3 ≤ 4!)
              have hcap4 : (freeColors (L3 L) c3 h2 ∩ S1).card ≤ 4 := by
                split_ifs at hCU_le <;> omega
              have hu_le4 : u ≤ 4 := (min_le_right _ _).trans hcap4
              have hu_le_s : u ≤ s := min_le_left _ _
              have he_def : e = s - u := rfl
              have hY_ge : 11 - s ≤ Y := by dsimp only [Y]; omega
              have hs_ge : 4 ≤ s := by omega
              have hs_le : s ≤ 6 := by omega
              interval_cases s
              · -- s = 4, r = 0, Y = 7: minPairs 7 = 6, minPairs 6 = 6 => 6*e + 6*u = 24 > 21!
                have hY7 : Y = 7 := by dsimp only [Y]; omega
                rw [hY7] at hle; norm_num [minPairs] at hle; omega
              · -- s = 5, r ≤ 1, Y ∈ {6, 7}: u ≤ 4 => e ≥ 1!
                have he1 : 1 ≤ e := by dsimp only [e]; omega
                by_cases hY6 : Y = 6
                · rw [hY6] at hle; norm_num [minPairs] at hle; omega
                · have hY7 : Y = 7 := by dsimp only [Y]; omega
                  rw [hY7] at hle; norm_num [minPairs] at hle; omega
              · -- s = 6, r ≤ 2, Y ∈ {5, 6, 7}: u ≤ 4 => e ≥ 2!
                have he2 : 2 ≤ e := by dsimp only [e]; omega
                by_cases hY5 : Y = 5
                · exact absurd (h5 hY5) (by omega)
                · by_cases hY6 : Y = 6
                  · rw [hY6] at hle; norm_num [minPairs] at hle; omega
                  · have hY7 : Y = 7 := by dsimp only [Y]; omega
                    rw [hY7] at hle; norm_num [minPairs] at hle; omega
            · -- t2 = 3: F2 = 5, N2 = 5, k2 = 1; r + 5 < s + 1 => s = 5, r = 0, Y = 5!
              -- Also (freeColors h2 ∩ S1).card ≤ 3 (t1=1 -> 6-3=3; t1=2 -> k1=3; t1=3 -> k1=1 ≤ 3!)
              have hcap3 : (freeColors (L3 L) c3 h2 ∩ S1).card ≤ 3 := by
                split_ifs at hCU_le <;> omega
              have hu_le3 : u ≤ 3 := (min_le_right _ _).trans hcap3
              have hs5 : s = 5 := by omega
              have hY5 : Y = 5 := by dsimp only [Y]; omega
              have he2 : 2 ≤ e := by dsimp only [e]; omega
              exact absurd (h5 hY5) (by omega))
      let M : Fin 8 → Space := fun i =>
        (if i ∈ S1 then {({h1, f1 i} : Block)} else ∅) ∪
        (if i ∈ S2 then {({h2, f2 i} : Block)} else ∅)
      have hf1_p : ∀ i ∈ S1, f1 i ≠ h1 ∧ f1 i ≠ h2 ∧ ({h1, f1 i} : Block) ∈ E2 L ∧ f1 i ∈ Uset (L3 L) c3 i := by
        intro i hi; have hm := hf1mem i hi; have hN := (mem_inter.mp hm).1; have hU := (mem_inter.mp hm).2
        have hNg := (mem_filter.mp hN).2
        exact ⟨hNg.1, fun h => hh2_notN1 (h ▸ hN), hNg.2, hU⟩
      have hf2_p : ∀ i ∈ S2, f2 i ≠ h2 ∧ f2 i ≠ h1 ∧ ({h2, f2 i} : Block) ∈ E2 L ∧
          f2 i ∈ Uset (L3 L) c3 i ∧ (i ∈ S1 → f2 i ≠ f1 i) := by
        intro i hi; have hm := hf2mem i hi
        have hN := (mem_inter.mp (mem_sdiff.mp hm).1).1
        have hU := (mem_inter.mp (mem_sdiff.mp hm).1).2
        have hNB := (mem_sdiff.mp hm).2; have hNg := (mem_filter.mp hN).2
        refine ⟨hNg.1, fun h => hh1_notN2 (h ▸ hN), hNg.2, hU, fun hiS1 heq => hNB ?_⟩
        simp only [blk, hiS1, dite_true, heq]; exact mem_insert_of_mem (mem_singleton_self _)
      refine hfinish' M ?_ ?_ ?_ ?_ ?_
      · intro i e he; simp only [M, mem_union] at he
        rcases he with he | he <;> (split_ifs at he with h <;> try exact (notMem_empty _ he).elim) <;>
          rw [mem_singleton] at he
        · exact he ▸ (hf1_p i h).2.2.1
        · exact he ▸ (hf2_p i h).2.2.1
      · intro i e he; simp only [M, mem_union] at he
        rcases he with he | he <;> (split_ifs at he with hi <;> try exact (notMem_empty _ he).elim) <;>
          rw [mem_singleton] at he <;> subst he <;> intro w hw <;> rw [mem_insert, mem_singleton] at hw
        · rcases hw with rfl | rfl
          · exact (mem_filter.mp (hS1sub hi)).2
          · exact (hf1_p i hi).2.2.2
        · rcases hw with rfl | rfl
          · exact (mem_filter.mp (hS2sub hi)).2
          · exact (hf2_p i hi).2.2.2.1
      · intro i e₁ h1e e₂ h2e hne; simp only [M, mem_union] at h1e h2e
        rcases h1e with h1e | h1e <;> rcases h2e with h2e | h2e <;>
          (split_ifs at h1e with hA <;> try exact (notMem_empty _ h1e).elim) <;>
          (split_ifs at h2e with hB <;> try exact (notMem_empty _ h2e).elim) <;>
          rw [mem_singleton] at h1e h2e <;> subst h1e <;> subst h2e
        · exact absurd rfl hne
        · rw [disjoint_left]; intro w hw1 hw2; rw [mem_insert, mem_singleton] at hw1 hw2
          rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
          · exact h12 h
          · exact (hf2_p i hB).2.1 h.symm
          · exact (hf1_p i hA).2.1 h
          · exact (hf2_p i hB).2.2.2.2 hA h.symm
        · rw [disjoint_left]; intro w hw1 hw2; rw [mem_insert, mem_singleton] at hw1 hw2
          rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
          · exact h12.symm h
          · exact (hf1_p i hB).2.1 h.symm
          · exact (hf2_p i hA).2.1 h
          · exact (hf2_p i hA).2.2.2.2 hB h
        · exact absurd rfl hne
      · intro i j hij; rw [disjoint_left]; intro e h1e h2e; simp only [M, mem_union] at h1e h2e
        rcases h1e with h1e | h1e <;> rcases h2e with h2e | h2e <;>
          (split_ifs at h1e with hA <;> try exact (notMem_empty _ h1e).elim) <;>
          (split_ifs at h2e with hB <;> try exact (notMem_empty _ h2e).elim) <;>
          rw [mem_singleton] at h1e h2e
        · have heq := h1e.symm.trans h2e
          have hm : f1 i ∈ ({h1, f1 j} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self (f1 i))
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact (hf1_p i hA).1 h
          · exact hij (hf1inj hA hB h)
        · have heq := h1e.symm.trans h2e
          have hm : h1 ∈ ({h2, f2 j} : Block) := heq ▸ mem_insert_self h1 _
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact h12 h
          · exact (hf2_p j hB).2.1 h.symm
        · have heq := h1e.symm.trans h2e
          have hm : h1 ∈ ({h2, f2 i} : Block) := heq.symm ▸ mem_insert_self h1 _
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact h12 h
          · exact (hf2_p i hA).2.1 h.symm
        · have heq := h1e.symm.trans h2e
          have hm : f2 i ∈ ({h2, f2 j} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self (f2 i))
          rw [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact (hf2_p i hA).1 h
          · exact hij (hf2inj hA hB h)
      · intro v hv; rw [hHeq, mem_insert, mem_singleton] at hv
        rcases hv with hv_eq | hv_eq
        · rw [hv_eq]
          have hge : k1 ≤ ((univ.biUnion M).filter fun e => h1 ∈ e).card := by
            rw [← hS1card]
            refine card_le_card_of_injOn (fun i => ({h1, f1 i} : Block)) ?_ ?_
            · intro i hi; have hiS := mem_coe.mp hi
              exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, by simp [M, hiS]⟩, mem_insert_self h1 _⟩
            · intro i h1i j h2j heq; have hiS := mem_coe.mp h1i; have hjS := mem_coe.mp h2j
              have heq' : ({h1, f1 i} : Block) = ({h1, f1 j} : Block) := heq
              have hm : f1 i ∈ ({h1, f1 j} : Block) := heq' ▸ mem_insert_of_mem (mem_singleton_self (f1 i))
              rw [mem_insert, mem_singleton] at hm
              rcases hm with h | h
              · exact absurd h (hf1_p i hiS).1
              · exact hf1inj hiS hjS h
          omega
        · rw [hv_eq]
          have hge : k2 ≤ ((univ.biUnion M).filter fun e => h2 ∈ e).card := by
            rw [← hS2card]
            refine card_le_card_of_injOn (fun i => ({h2, f2 i} : Block)) ?_ ?_
            · intro i hi; have hiS := mem_coe.mp hi
              exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, by simp [M, hiS]⟩, mem_insert_self h2 _⟩
            · intro i h1i j h2j heq; have hiS := mem_coe.mp h1i; have hjS := mem_coe.mp h2j
              have heq' : ({h2, f2 i} : Block) = ({h2, f2 j} : Block) := heq
              have hm : f2 i ∈ ({h2, f2 j} : Block) := heq' ▸ mem_insert_of_mem (mem_singleton_self (f2 i))
              rw [mem_insert, mem_singleton] at hm
              rcases hm with h | h
              · exact absurd h (hf2_p i hiS).1
              · exact hf2inj hiS hjS h
          omega
  by_cases hle : deg (L3 L) a ≤ deg (L3 L) b
  · exact hsym a b hab hH2eq hle
  · exact hsym b a hab.symm (by rw [pair_comm, hH2eq]) (by omega)

/-- **Closure 2**: Unconditionally closes `(n₁, n₂, n₃) = (0, 0, 3)` (`∀ v, 3 ≤ deg_{L₃}(v)`,
`|H₅| = 3`). Absorbs `2` edges at `a`, `1` at `b`, `1` at `c` into `4` distinct colors of `c₃`,
leaving `B₄ ⊆ {b, c}` of size `≤ 2` (acyclic). -/
private theorem close_n3_eq_three {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34) (hL3_16 : (L3 L).card = 16)
    (hmin3 : ∀ v : Fin 12, 3 ≤ deg (L3 L) v)
    (hH5_3 : (H5 L).card = 3) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have h3L3 : ∀ A ∈ L3 L, A.card = 3 := fun A hA => card_eq_three_of_mem_L3 hle3 hA
  have hlinL3 : ∀ A ∈ L3 L, ∀ B ∈ L3 L, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB => hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
  obtain ⟨c3, hc3, hsz2⟩ := pair_color_8_of_card_16 (L3 L) h3L3 hlinL3 hL3_16
  obtain ⟨a, b, c, hab, hac, hbc, hHeq⟩ := card_eq_three.mp hH5_3
  have ht3 : ∀ v ∈ H5 L, deg (L3 L) v = 3 := by
    intro v hv
    have hle := (mem_filter.mp hv).2
    have hge := hmin3 v
    omega
  have ha3 := ht3 a (hHeq.symm ▸ mem_insert_self a {b, c})
  have hb3 := ht3 b (hHeq.symm ▸ mem_insert_of_mem (mem_insert_self b {c}))
  have hc3_deg := ht3 c (hHeq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))
  have hda : deg (E2 L) a = 5 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 a; omega
  have hdb : deg (E2 L) b = 5 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 b; omega
  have hdc : deg (E2 L) c = 5 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 c; omega
  have hFa : (freeColors (L3 L) c3 a).card = 5 := by rw [freeColors_card c3 hc3 a, ha3]
  have hFb : (freeColors (L3 L) c3 b).card = 5 := by rw [freeColors_card c3 hc3 b, hb3]
  have hFc : (freeColors (L3 L) c3 c).card = 5 := by rw [freeColors_card c3 hc3 c, hc3_deg]
  have hNa : (g2Nbrs L a).card = 5 := by rw [g2Nbrs_card a, hda]
  have hNb : (g2Nbrs L b).card = 5 := by rw [g2Nbrs_card b, hdb]
  have hNc : (g2Nbrs L c).card = 5 := by rw [g2Nbrs_card c, hdc]
  -- Absorb 2 distinct edges at a in 2 distinct colors c1, c2 ∈ freeColors a!
  obtain ⟨Sa, hSasub, hSacard, fa, hfainj, hfamem⟩ :=
    pair8_hall_absorb_step hlin hle3 c3 hc3 hsz2 (freeColors (L3 L) c3 a) ∅ (g2Nbrs L a) (fun _ => ∅) 2 0
      (by omega) (fun _ _ _ => disjoint_empty_left _) (fun _ h => (notMem_empty _ h).elim)
      (by
        intro s hs1 hsF r hr Y u e h5 h6 hle
        have hu0 : u = 0 := by simp [u]
        have he_s : e = s := by dsimp only [e]; omega
        rw [hu0, he_s, Nat.zero_mul, add_zero] at hle
        have h5' : Y = 5 → s ≤ 1 := by simpa [he_s] using h5
        have hY_le6 : Y ≤ 6 := h6 (by rw [he_s]; omega)
        -- r + 5 < s + 2 => s in {4, 5}, Y = 5 - r >= 9 - s
        have hs_l : 4 ≤ s := by omega
        have hs_u : s ≤ 5 := by omega
        interval_cases s
        · have hY5 : Y = 5 := by dsimp only [Y]; omega
          exact absurd (h5' hY5) (by omega)
        · by_cases hY5 : Y = 5
          · exact absurd (h5' hY5) (by omega)
          · have hY4 : Y = 4 := by dsimp only [Y]; omega
            rw [hY4] at hle; norm_num [minPairs] at hle; try omega)
  obtain ⟨c1, c2, hc12, hSaeq⟩ := card_eq_two.mp hSacard
  have hc1S : c1 ∈ Sa := hSaeq.symm ▸ mem_insert_self c1 {c2}
  have hc2S : c2 ∈ Sa := hSaeq.symm ▸ mem_insert_of_mem (mem_singleton_self c2)
  set y1 := fa c1; set y2 := fa c2
  have hy12 : y1 ≠ y2 := fun h => hc12 (hfainj hc1S hc2S h)
  have hy1p : y1 ≠ a ∧ ({a, y1} : Block) ∈ E2 L ∧ y1 ∈ Uset (L3 L) c3 c1 := by
    have hm := (mem_sdiff.mp (hfamem c1 hc1S)).1
    exact ⟨(mem_filter.mp (mem_inter.mp hm).1).2.1, (mem_filter.mp (mem_inter.mp hm).1).2.2, (mem_inter.mp hm).2⟩
  have hy2p : y2 ≠ a ∧ ({a, y2} : Block) ∈ E2 L ∧ y2 ∈ Uset (L3 L) c3 c2 := by
    have hm := (mem_sdiff.mp (hfamem c2 hc2S)).1
    exact ⟨(mem_filter.mp (mem_inter.mp hm).1).2.1, (mem_filter.mp (mem_inter.mp hm).1).2.2, (mem_inter.mp hm).2⟩
  -- Build optional 3rd edge for b (if b ∉ {y1, y2}) in c3_b ∉ {c1, c2}, and 4th edge for c in c4_c ∉ {c1, c2, c3_b}
  -- Note: even if b ∈ {y1, y2}, we can STILL just pick an unused color c3_b if we want, OR simpler:
  -- Pick (Mb : Fin 8 → Space) for b (either ∅ if b ∈ {y1, y2}, or {({b, yb})} in cb ∉ Sa)
  have hCb_ge3 : 3 ≤ (freeColors (L3 L) c3 b \ Sa).card := by
    have hle := card_sdiff_add_card_inter (freeColors (L3 L) c3 b) Sa
    have hint : (freeColors (L3 L) c3 b ∩ Sa).card ≤ 2 := hSacard ▸ card_le_card inter_subset_right
    omega
  obtain ⟨cb, hcb, yb, hybN, hybU⟩ :=
    exists_one_edge_of_card5 hlin hle3 c3 hc3 hsz2 (freeColors (L3 L) c3 b \ Sa) (g2Nbrs L b) (by omega) (by omega)
  have hcb_notSa : cb ∉ Sa := (mem_sdiff.mp hcb).2
  have hcb_Fb : cb ∈ freeColors (L3 L) c3 b := (mem_sdiff.mp hcb).1
  have hybp : yb ≠ b ∧ ({b, yb} : Block) ∈ E2 L := (mem_filter.mp hybN).2
  -- If {b, yb} already equals {a, y1} or {a, y2}, then b ∈ {y1, y2} so b is already hit!
  let useB : Prop := ¬ (b = y1 ∨ b = y2)
  set Sb : Finset (Fin 8) := if useB then insert cb Sa else Sa
  have hSb_le3 : Sb.card ≤ 3 := by
    dsimp only [Sb]; split_ifs
    · rw [card_insert_of_notMem hcb_notSa, hSacard]
    · rw [hSacard]; omega
  have hCc_ge2 : 2 ≤ (freeColors (L3 L) c3 c \ Sb).card := by
    have hle := card_sdiff_add_card_inter (freeColors (L3 L) c3 c) Sb
    have hint : (freeColors (L3 L) c3 c ∩ Sb).card ≤ 3 := hSb_le3.trans' (card_le_card inter_subset_right)
    omega
  obtain ⟨cc, hcc, yc, hycN, hycU⟩ :=
    exists_one_edge_of_card5 hlin hle3 c3 hc3 hsz2 (freeColors (L3 L) c3 c \ Sb) (g2Nbrs L c) hCc_ge2 (by omega)
  have hcc_notSb : cc ∉ Sb := (mem_sdiff.mp hcc).2
  have hcc_Fc : cc ∈ freeColors (L3 L) c3 c := (mem_sdiff.mp hcc).1
  have hycp : yc ≠ c ∧ ({c, yc} : Block) ∈ E2 L := (mem_filter.mp hycN).2
  let useC : Prop := ¬ (c = y1 ∨ c = y2 ∨ (useB ∧ c = yb))
  let M : Fin 8 → Space := fun i =>
    if i = c1 then {({a, y1} : Block)}
    else if i = c2 then {({a, y2} : Block)}
    else if useB ∧ i = cb then {({b, yb} : Block)}
    else if useC ∧ i = cc then {({c, yc} : Block)}
    else ∅
  have hcb_ne1 : cb ≠ c1 := fun h => hcb_notSa (h ▸ hc1S)
  have hcb_ne2 : cb ≠ c2 := fun h => hcb_notSa (h ▸ hc2S)
  have hcc_ne1 : cc ≠ c1 := fun h => hcc_notSb (by dsimp only [Sb]; split_ifs <;> simp [h, hc1S])
  have hcc_ne2 : cc ≠ c2 := fun h => hcc_notSb (by dsimp only [Sb]; split_ifs <;> simp [h, hc2S])
  have hcc_neb : useB → cc ≠ cb := fun hu h => hcc_notSb (by dsimp only [Sb]; rw [if_pos hu]; simp [h])
  have hME2 : ∀ i, M i ⊆ E2 L := by
    intro i e he; dsimp only [M] at he
    split_ifs at he with h1 h2 h3 h4
    · rw [mem_singleton] at he; exact he ▸ hy1p.2.1
    · rw [mem_singleton] at he; exact he ▸ hy2p.2.1
    · rw [mem_singleton] at he; exact he ▸ hybp.2
    · rw [mem_singleton] at he; exact he ▸ hycp.2
    · exact (notMem_empty _ he).elim
  have hbi_sub : univ.biUnion M ⊆ E2 L := biUnion_subset.mpr fun i _ => hME2 i
  have hMdisj : ∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro i e₁ h1e e₂ h2e hne; dsimp only [M] at h1e h2e
    split_ifs at h1e h2e <;> (try exact (notMem_empty _ h1e).elim) <;>
      (rw [mem_singleton] at h1e h2e; exact absurd (h1e.trans h2e.symm) hne)
  have hMpair : ∀ i j, i ≠ j → Disjoint (M i) (M j) := by
    intro i j hij; rw [disjoint_left]; intro e h1e h2e
    -- Each of the 4 edges is distinct because of useB and useC!
    have h12e : ({a, y1} : Block) ≠ ({a, y2} : Block) := fun heq => by
      have hm : y1 ∈ ({a, y2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
      rw [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact hy1p.1 h
      · exact hy12 h
    have h1be : useB → ({a, y1} : Block) ≠ ({b, yb} : Block) := fun hu heq => by
      have hm : b ∈ ({a, y1} : Block) := heq.symm ▸ mem_insert_self b _
      rw [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact hab h.symm
      · exact hu (Or.inl h)
    have h2be : useB → ({a, y2} : Block) ≠ ({b, yb} : Block) := fun hu heq => by
      have hm : b ∈ ({a, y2} : Block) := heq.symm ▸ mem_insert_self b _
      rw [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact hab h.symm
      · exact hu (Or.inr h)
    have h1ce : useC → ({a, y1} : Block) ≠ ({c, yc} : Block) := fun hu heq => by
      have hm : c ∈ ({a, y1} : Block) := heq.symm ▸ mem_insert_self c _
      rw [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact hac h.symm
      · exact hu (Or.inl h)
    have h2ce : useC → ({a, y2} : Block) ≠ ({c, yc} : Block) := fun hu heq => by
      have hm : c ∈ ({a, y2} : Block) := heq.symm ▸ mem_insert_self c _
      rw [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact hac h.symm
      · exact hu (Or.inr (Or.inl h))
    have hbce : useB → useC → ({b, yb} : Block) ≠ ({c, yc} : Block) := fun hub huc heq => by
      have hm : c ∈ ({b, yb} : Block) := heq.symm ▸ mem_insert_self c _
      rw [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact hbc h.symm
      · exact huc (Or.inr (Or.inr ⟨hub, h⟩))
    dsimp only [M] at h1e h2e
    split_ifs at h1e with a1 a2 a3 a4 <;> split_ifs at h2e with b1 b2 b3 b4 <;>
      (try exact (notMem_empty _ h1e).elim) <;> (try exact (notMem_empty _ h2e).elim) <;>
      rw [mem_singleton] at h1e h2e <;> (have heq := h1e.symm.trans h2e)
    · exact hij (a1.trans b1.symm)
    · exact h12e heq
    · exact h1be b3.1 heq
    · exact h1ce b4.1 heq
    · exact h12e heq.symm
    · exact hij (a2.trans b2.symm)
    · exact h2be b3.1 heq
    · exact h2ce b4.1 heq
    · exact h1be a3.1 heq.symm
    · exact h2be a3.1 heq.symm
    · exact hij (a3.2.trans b3.2.symm)
    · exact hbce a3.1 b4.1 heq
    · exact h1ce a4.1 heq.symm
    · exact h2ce a4.1 heq.symm
    · exact hbce b3.1 a4.1 heq.symm
    · exact hij (a4.2.trans b4.2.symm)
  have hMU : ∀ i, ∀ e ∈ M i, e ⊆ Uset (L3 L) c3 i := by
    intro i e he; dsimp only [M] at he
    split_ifs at he with h1 h2 h3 h4
    · subst h1; rw [mem_singleton] at he; subst he; intro w hw; rw [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (mem_filter.mp (hSasub hc1S)).2
      · exact hy1p.2.2
    · subst h2; rw [mem_singleton] at he; subst he; intro w hw; rw [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (mem_filter.mp (hSasub hc2S)).2
      · exact hy2p.2.2
    · rcases h3 with ⟨_, rfl⟩; rw [mem_singleton] at he; subst he; intro w hw; rw [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (mem_filter.mp hcb_Fb).2
      · exact hybU
    · rcases h4 with ⟨_, rfl⟩; rw [mem_singleton] at he; subst he; intro w hw; rw [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (mem_filter.mp hcc_Fc).2
      · exact hycU
    · exact (notMem_empty _ he).elim
  have h1_in : ({a, y1} : Block) ∈ univ.biUnion M :=
    mem_biUnion.mpr ⟨c1, mem_univ c1, by simp [M]⟩
  have h2_in : ({a, y2} : Block) ∈ univ.biUnion M :=
    mem_biUnion.mpr ⟨c2, mem_univ c2, by simp [M, hc12.symm]⟩
  have ha_ge2 : 2 ≤ ((univ.biUnion M).filter fun e => a ∈ e).card := by
    have h12e : ({a, y1} : Block) ≠ ({a, y2} : Block) := fun heq => by
      have hm : y1 ∈ ({a, y2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
      rw [mem_insert, mem_singleton] at hm; rcases hm with h | h
      · exact hy1p.1 h
      · exact hy12 h
    have hsub : ({({a, y1} : Block), ({a, y2} : Block)} : Space) ⊆ (univ.biUnion M).filter (a ∈ ·) := by
      intro e he; rw [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_filter.mpr ⟨h1_in, mem_insert_self a _⟩
      · exact mem_filter.mpr ⟨h2_in, mem_insert_self a _⟩
    exact (card_pair h12e).symm.trans_le (card_le_card hsub)
  have hb_ge1 : 1 ≤ ((univ.biUnion M).filter fun e => b ∈ e).card := by
    by_cases hu : useB
    · refine card_pos.mpr ⟨{b, yb}, mem_filter.mpr ⟨mem_biUnion.mpr ⟨cb, mem_univ cb, ?_⟩, mem_insert_self b _⟩⟩
      simp [M, hcb_ne1, hcb_ne2, hu]
    · dsimp only [useB] at hu; push Not at hu; rcases hu with hb1 | hb2
      · exact card_pos.mpr ⟨{a, b}, mem_filter.mpr ⟨hb1 ▸ h1_in, mem_insert_of_mem (mem_singleton_self b)⟩⟩
      · exact card_pos.mpr ⟨{a, b}, mem_filter.mpr ⟨hb2 ▸ h2_in, mem_insert_of_mem (mem_singleton_self b)⟩⟩
  have hc_ge1 : 1 ≤ ((univ.biUnion M).filter fun e => c ∈ e).card := by
    by_cases hu : useC
    · refine card_pos.mpr ⟨{c, yc}, mem_filter.mpr ⟨mem_biUnion.mpr ⟨cc, mem_univ cc, ?_⟩, mem_insert_self c _⟩⟩
      have hnotb : ¬ (useB ∧ cc = cb) := fun ⟨hb, hEq⟩ => hcc_neb hb hEq
      simp [M, hcc_ne1, hcc_ne2, hnotb, hu]
    · dsimp only [useC] at hu; push Not at hu; rcases hu with hc1 | hc2 | ⟨hub, hcb_eq⟩
      · exact card_pos.mpr ⟨{a, c}, mem_filter.mpr ⟨hc1 ▸ h1_in, mem_insert_of_mem (mem_singleton_self c)⟩⟩
      · exact card_pos.mpr ⟨{a, c}, mem_filter.mpr ⟨hc2 ▸ h2_in, mem_insert_of_mem (mem_singleton_self c)⟩⟩
      · refine card_pos.mpr ⟨{b, c}, mem_filter.mpr ⟨mem_biUnion.mpr ⟨cb, mem_univ cb, ?_⟩,
          mem_insert_of_mem (mem_singleton_self c)⟩⟩
        rw [hcb_eq]; simp [M, hcb_ne1, hcb_ne2, hub]
  have hdeg : ∀ v : Fin 12, ((E2 L \ univ.biUnion M).filter fun e => v ∈ e).card ≤ 4 := by
    intro v; rw [deg_sdiff_eq_sub_count _ hbi_sub v]
    by_cases hv : v ∈ H5 L
    · rw [hHeq, mem_insert, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> omega
    · have hgt : 4 ≤ deg (L3 L) v := by by_contra hle; exact hv (mem_filter.mpr ⟨mem_univ v, by omega⟩)
      have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
  refine color_of_match_absorb_fournier_12 L hsize 8 (by omega) c3 hc3 M hME2 hMdisj hMpair
    (fun i e he A hcA => ?_) hdeg ?_
  · rw [disjoint_left]; intro w hwe hwA
    exact (mem_sdiff.mp (hMU i e he hwe)).2 (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcA⟩, hwA⟩)
  · intro B hB hBne
    have hBsub : B ⊆ ({b, c} : Block) := by
      intro v hvB
      have hv4 : ((E2 L \ univ.biUnion M).filter fun e => v ∈ e).card = 4 :=
        (mem_filter.mp (hB hvB)).2
      rw [deg_sdiff_eq_sub_count _ hbi_sub v] at hv4
      by_cases hv : v ∈ H5 L
      · rw [hHeq, mem_insert, mem_insert, mem_singleton] at hv
        rcases hv with hva | hvb | hvc
        · subst v; omega
        · subst v; exact mem_insert_self b {c}
        · subst v; exact mem_insert_of_mem (mem_singleton_self c)
      · have hgt : 4 ≤ deg (L3 L) v := by by_contra hle; exact hv (mem_filter.mpr ⟨mem_univ v, by omega⟩)
        have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
    exact forest_of_card_le_two (E2 L \ univ.biUnion M)
      (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) ({b, c} : Block)
      (by rw [card_pair hbc]) B hBsub hBne

set_option maxHeartbeats 800000 in
/-- **Closure 3**: Unconditionally closes `(n₁, n₂, n₃) = (0, 3, 0)` (three vertices `{a, b, c}`
of `deg_{L₃} = 2`, `deg_{E₂} = 7`). Handshaking forces `{a, b}, {a, c}, {b, c} ∈ E₂(L)`, which
absorb into `3` distinct colors, leaving `{a, b, c}` independent in `G'` with `1` more edge each. -/
private theorem close_n2_eq_three {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34) (hL3_16 : (L3 L).card = 16)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (hn2_3 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 3) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have h3L3 : ∀ A ∈ L3 L, A.card = 3 := fun A hA => card_eq_three_of_mem_L3 hle3 hA
  have hlinL3 : ∀ A ∈ L3 L, ∀ B ∈ L3 L, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB => hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
  obtain ⟨c3, hc3, hsz2⟩ := pair_color_8_of_card_16 (L3 L) h3L3 hlinL3 hL3_16
  obtain ⟨hfull, hn1, _, hn1_n2, hdef12, hH5c, _, _⟩ :=
    deg_profile_bounds hsize hlin hcov hle3 hL34 hL3_16 hw12
  have hn1_0 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 1).card = 0 := by omega
  have hconv : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = deg (E2 L) v := by
    intro v; congr 1; ext e; simp [inc, E2, mem_filter]; tauto
  have hsub_d2 : ∀ X : Block, ∑ v ∈ X, deg (E2 L) v ≤ 18 + X.card * (X.card - 1) / 2 := by
    intro X; have := sum_deg2_subset_le L hsize hle3 hL34 hL3_16 X; simpa [hconv] using this
  -- Also n3 = 0 (if n3 ≥ 1, then |H5| = 4 gives sum d2 = 26 > 24)
  have hn3_0 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 3).card = 0 := by
    by_contra hne0
    have h4 : (H5 L).card = 4 := by omega
    have hsum := hsub_d2 (H5 L)
    set S2 := univ.filter fun v : Fin 12 => deg (L3 L) v = 2
    set S3 := univ.filter fun v : Fin 12 => deg (L3 L) v = 3
    have hd23 : Disjoint S2 S3 := by
      rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : S2 ∪ S3 = H5 L := by
      ext v; simp only [S2, S3, H5, mem_union, mem_filter, mem_univ, true_and]
      have hge2 : 2 ≤ deg (L3 L) v := by
        have h1 := (hfull v).1; by_contra hlt
        have hpos : 0 < (univ.filter fun w : Fin 12 => deg (L3 L) w = 1).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, by omega⟩⟩
        omega
      constructor
      · rintro (h | h) <;> omega
      · intro h3; omega
    rw [← hun, sum_union hd23] at hsum
    have hpt2 : ∀ v ∈ S2, deg (E2 L) v = 7 := by
      intro v hv
      have ht : deg (L3 L) v = 2 := (mem_filter.mp hv).2
      have hd := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
      omega
    have hpt3 : ∀ v ∈ S3, deg (E2 L) v = 5 := by
      intro v hv
      have ht : deg (L3 L) v = 3 := (mem_filter.mp hv).2
      have hd := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
      omega
    rw [sum_congr rfl hpt2, sum_congr rfl hpt3, sum_const, sum_const, smul_eq_mul,
      smul_eq_mul, hn2_3, hun, h4] at hsum
    omega
  have hH5_eq_S2 : H5 L = univ.filter fun v : Fin 12 => deg (L3 L) v = 2 := by
    refine (eq_of_subset_of_card_le ?_ (by omega)).symm
    intro v hv; exact mem_filter.mpr ⟨mem_univ v, by have := (mem_filter.mp hv).2; omega⟩
  obtain ⟨a, b, c, hab, hac, hbc, hHeq⟩ := card_eq_three.mp (hH5_eq_S2 ▸ hn2_3)
  have ht2 : ∀ v ∈ H5 L, deg (L3 L) v = 2 := by
    intro v hv
    rw [hH5_eq_S2] at hv
    exact (mem_filter.mp hv).2
  have ha2 := ht2 a (hHeq.symm ▸ mem_insert_self a {b, c})
  have hb2 := ht2 b (hHeq.symm ▸ mem_insert_of_mem (mem_insert_self b {c}))
  have hc2 := ht2 c (hHeq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))
  have hda : deg (E2 L) a = 7 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 a; omega
  have hdb : deg (E2 L) b = 7 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 b; omega
  have hdc : deg (E2 L) c = 7 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 c; omega
  -- All three pairs {a, b}, {a, c}, {b, c} must be in E2 L (since ∑_{H5} d2 = 21 = 18 + 3)
  have hall_tri : ({a, b} : Block) ∈ E2 L ∧ ({a, c} : Block) ∈ E2 L ∧ ({b, c} : Block) ∈ E2 L := by
    set X := H5 L
    set E_in := (E2 L).filter (fun e => e ⊆ X)
    set E_cr := (E2 L).filter (fun e => (e ∩ X).card = 1)
    have hsumX : ∑ v ∈ X, deg (E2 L) v = 2 * E_in.card + E_cr.card := by
      have h1 : ∑ v ∈ X, deg (E2 L) v = ∑ e ∈ E2 L, (e ∩ X).card := by
        simp only [deg, inc, card_eq_sum_ones, sum_filter]; rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        have heq : (X.filter fun v => v ∈ e) = e ∩ X := by ext v; simp [mem_filter, mem_inter]; tauto
        rw [← sum_filter, ← card_eq_sum_ones, heq, card_eq_sum_ones]
      rw [h1]
      have hdisj : Disjoint E_in E_cr := by
        rw [disjoint_left]; intro e h1 h2
        have := (mem_filter.mp h2).2; rw [inter_eq_left.mpr (mem_filter.mp h1).2, (mem_filter.mp (mem_filter.mp h1).1).2] at this; omega
      have hsub : E_in ∪ E_cr ⊆ E2 L := union_subset (filter_subset _ _) (filter_subset _ _)
      have hrest0 : ∀ e ∈ E2 L \ (E_in ∪ E_cr), (e ∩ X).card = 0 := by
        intro e he; have he' := mem_sdiff.mp he
        have he2 := (mem_filter.mp he'.1).2
        have hle2 : (e ∩ X).card ≤ 2 := he2 ▸ card_le_card inter_subset_left
        have hne1 : (e ∩ X).card ≠ 1 := fun h1 => he'.2 (mem_union_right _ (mem_filter.mpr ⟨he'.1, h1⟩))
        have hne2 : (e ∩ X).card ≠ 2 := fun h2 => by
          have heq : e ∩ X = e := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact he'.2 (mem_union_left _ (mem_filter.mpr ⟨he'.1, fun v hv => (mem_inter.mp (heq.symm ▸ hv)).2⟩))
        omega
      rw [← Finset.sum_sdiff hsub, sum_union hdisj, sum_congr rfl hrest0, sum_const_zero, zero_add]
      have hpt_in : ∀ e ∈ E_in, (e ∩ X).card = 2 := fun e he => by
        rw [inter_eq_left.mpr (mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2]
      have hpt_cr : ∀ e ∈ E_cr, (e ∩ X).card = 1 := fun e he => (mem_filter.mp he).2
      rw [sum_congr rfl hpt_in, sum_const, smul_eq_mul, mul_comm,
        sum_congr rfl hpt_cr, sum_const, smul_eq_mul, mul_one]
    have hsum21 : ∑ v ∈ X, deg (E2 L) v = 21 := by
      rw [hHeq, sum_insert (by simp [hab, hac]), sum_pair hbc, hda, hdb, hdc]
      norm_num
    have hEin_cr : E_in.card + E_cr.card ≤ 18 := by
      have hdisj : Disjoint E_in E_cr := by
        rw [disjoint_left]; intro e h1 h2
        have := (mem_filter.mp h2).2; rw [inter_eq_left.mpr (mem_filter.mp h1).2, (mem_filter.mp (mem_filter.mp h1).1).2] at this; omega
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
        (card_E2_eq_18 hsize hle3 hL34 hL3_16)
    have hEin3 : 3 ≤ E_in.card := by omega
    have hpow_eq : E_in = X.powersetCard 2 := by
      refine eq_of_subset_of_card_le (fun e he => mem_powersetCard.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2⟩) ?_
      rw [card_powersetCard, hHeq, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, Nat.choose_two_right]; omega
    have hmem : ∀ x y : Fin 12, x ∈ X → y ∈ X → x ≠ y → ({x, y} : Block) ∈ E2 L := by
      intro x y hx hy hxy
      have hp : ({x, y} : Block) ∈ X.powersetCard 2 :=
        mem_powersetCard.mpr ⟨fun w hw => by rw [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption, card_pair hxy⟩
      rw [← hpow_eq] at hp; exact (mem_filter.mp hp).1
    exact ⟨hmem a b (hHeq.symm ▸ mem_insert_self a _) (hHeq.symm ▸ mem_insert_of_mem (mem_insert_self b _)) hab,
      hmem a c (hHeq.symm ▸ mem_insert_self a _) (hHeq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))) hac,
      hmem b c (hHeq.symm ▸ mem_insert_of_mem (mem_insert_self b _)) (hHeq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))) hbc⟩
  obtain ⟨heab, heac, hebc⟩ := hall_tri
  have hFa : (freeColors (L3 L) c3 a).card = 6 := by rw [freeColors_card c3 hc3 a, ha2]
  have hFb : (freeColors (L3 L) c3 b).card = 6 := by rw [freeColors_card c3 hc3 b, hb2]
  have hFc : (freeColors (L3 L) c3 c).card = 6 := by rw [freeColors_card c3 hc3 c, hc2]
  have hcomm4 : ∀ x y : Fin 12, (freeColors (L3 L) c3 x).card = 6 → (freeColors (L3 L) c3 y).card = 6 →
      4 ≤ (freeColors (L3 L) c3 x ∩ freeColors (L3 L) c3 y).card := by
    intro x y hx hy
    have huc := card_union_add_card_inter (freeColors (L3 L) c3 x) (freeColors (L3 L) c3 y)
    have hle8 : (freeColors (L3 L) c3 x ∪ freeColors (L3 L) c3 y).card ≤ 8 := (card_le_univ _).trans_eq (Fintype.card_fin 8)
    omega
  -- Pick 3 distinct colors c1, c2, c3_e for {a, b}, {a, c}, {b, c}
  obtain ⟨c1, hc1⟩ := card_pos.mp (by have := hcomm4 a b hFa hFb; omega : 0 < (freeColors (L3 L) c3 a ∩ freeColors (L3 L) c3 b).card)
  obtain ⟨c2, hc2m⟩ := card_pos.mp (by
    have := hcomm4 a c hFa hFc
    have hle : (freeColors (L3 L) c3 a ∩ freeColors (L3 L) c3 c).card - 1 ≤
        ((freeColors (L3 L) c3 a ∩ freeColors (L3 L) c3 c).erase c1).card := pred_card_le_card_erase
    omega : 0 < ((freeColors (L3 L) c3 a ∩ freeColors (L3 L) c3 c).erase c1).card)
  obtain ⟨c3e, hc3m⟩ := card_pos.mp (by
    have := hcomm4 b c hFb hFc
    have hle1 : (freeColors (L3 L) c3 b ∩ freeColors (L3 L) c3 c).card - 1 ≤
        ((freeColors (L3 L) c3 b ∩ freeColors (L3 L) c3 c).erase c1).card := pred_card_le_card_erase
    have hle2 : ((freeColors (L3 L) c3 b ∩ freeColors (L3 L) c3 c).erase c1).card - 1 ≤
        (((freeColors (L3 L) c3 b ∩ freeColors (L3 L) c3 c).erase c1).erase c2).card := pred_card_le_card_erase
    omega : 0 < (((freeColors (L3 L) c3 b ∩ freeColors (L3 L) c3 c).erase c1).erase c2).card)
  have hc1_a := (mem_inter.mp hc1).1; have hc1_b := (mem_inter.mp hc1).2
  have hc2_ne1 : c2 ≠ c1 := (mem_erase.mp hc2m).1
  have hc2_a := (mem_inter.mp (mem_erase.mp hc2m).2).1; have hc2_c := (mem_inter.mp (mem_erase.mp hc2m).2).2
  have hc3_ne2 : c3e ≠ c2 := (mem_erase.mp hc3m).1
  have hc3_ne1 : c3e ≠ c1 := (mem_erase.mp (mem_erase.mp hc3m).2).1
  have hc3_b := (mem_inter.mp (mem_erase.mp (mem_erase.mp hc3m).2).2).1
  have hc3_c := (mem_inter.mp (mem_erase.mp (mem_erase.mp hc3m).2).2).2
  -- Outside neighborhoods (each has card 5, completely disjoint from {a, b, c}!)
  set Na := (g2Nbrs L a) \ ({b, c} : Block)
  set Nb := (g2Nbrs L b) \ ({a, c} : Block)
  set Nc := (g2Nbrs L c) \ ({a, b} : Block)
  have hNa5 : Na.card = 5 := by
    have hsub : ({b, c} : Block) ⊆ g2Nbrs L a := by
      intro w hw; rw [mem_insert, mem_singleton] at hw
      rcases hw with h | h <;> rw [h]
      · exact mem_filter.mpr ⟨mem_univ b, hab.symm, heab⟩
      · exact mem_filter.mpr ⟨mem_univ c, hac.symm, heac⟩
    rw [card_sdiff_of_subset hsub, g2Nbrs_card, hda, card_pair hbc]
  have hNb5 : Nb.card = 5 := by
    have hsub : ({a, c} : Block) ⊆ g2Nbrs L b := by
      intro w hw; rw [mem_insert, mem_singleton] at hw
      rcases hw with h | h <;> rw [h]
      · exact mem_filter.mpr ⟨mem_univ a, hab, by rw [pair_comm]; exact heab⟩
      · exact mem_filter.mpr ⟨mem_univ c, hbc.symm, hebc⟩
    rw [card_sdiff_of_subset hsub, g2Nbrs_card, hdb, card_pair hac]
  have hNc5 : Nc.card = 5 := by
    have hsub : ({a, b} : Block) ⊆ g2Nbrs L c := by
      intro w hw; rw [mem_insert, mem_singleton] at hw
      rcases hw with h | h <;> rw [h]
      · exact mem_filter.mpr ⟨mem_univ a, hac, by rw [pair_comm]; exact heac⟩
      · exact mem_filter.mpr ⟨mem_univ b, hbc, by rw [pair_comm]; exact hebc⟩
    rw [card_sdiff_of_subset hsub, g2Nbrs_card, hdc, card_pair hab]
  -- Pick c4 ∈ freeColors a \ {c1, c2, c3e} (card ≥ 3 ≥ 2!) absorbing {a, ya}
  have hCa_ge2 : 2 ≤ (freeColors (L3 L) c3 a \ ({c1, c2, c3e} : Finset (Fin 8))).card := by
    have hle := card_sdiff_add_card_inter (freeColors (L3 L) c3 a) ({c1, c2, c3e} : Finset (Fin 8))
    have h3 : (freeColors (L3 L) c3 a ∩ ({c1, c2, c3e} : Finset (Fin 8))).card ≤ 3 :=
      (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (by have := card_insert_le c2 {c3e}; simp at this ⊢; omega))
    omega
  obtain ⟨c4, hc4, ya, hyaN, hyaU⟩ :=
    exists_one_edge_of_card5 hlin hle3 c3 hc3 hsz2 (freeColors (L3 L) c3 a \ ({c1, c2, c3e} : Finset (Fin 8))) Na hCa_ge2 (by omega)
  -- Pick c5 ∈ freeColors b \ {c1, c2, c3e, c4} (card ≥ 2!) absorbing {b, yb}
  have hCb_ge2 : 2 ≤ (freeColors (L3 L) c3 b \ ({c1, c2, c3e, c4} : Finset (Fin 8))).card := by
    have hle := card_sdiff_add_card_inter (freeColors (L3 L) c3 b) ({c1, c2, c3e, c4} : Finset (Fin 8))
    have h4 : (freeColors (L3 L) c3 b ∩ ({c1, c2, c3e, c4} : Finset (Fin 8))).card ≤ 4 :=
      (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (by
        have := card_insert_le c2 {c3e, c4}; have := card_insert_le c3e {c4}; simp at this ⊢; omega))
    omega
  obtain ⟨c5, hc5, yb, hybN, hybU⟩ :=
    exists_one_edge_of_card5 hlin hle3 c3 hc3 hsz2 (freeColors (L3 L) c3 b \ ({c1, c2, c3e, c4} : Finset (Fin 8))) Nb hCb_ge2 (by omega)
  -- Pick c6 ∈ freeColors c \ {c2, c3e, c4, c5} (card ≥ 2! Note c1 IS ALLOWED since {a, b} is disjoint from {c, yc}!)
  have hCc_ge2 : 2 ≤ (freeColors (L3 L) c3 c \ ({c2, c3e, c4, c5} : Finset (Fin 8))).card := by
    have hle := card_sdiff_add_card_inter (freeColors (L3 L) c3 c) ({c2, c3e, c4, c5} : Finset (Fin 8))
    have h4 : (freeColors (L3 L) c3 c ∩ ({c2, c3e, c4, c5} : Finset (Fin 8))).card ≤ 4 :=
      (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (by
        have := card_insert_le c3e {c4, c5}; have := card_insert_le c4 {c5}; simp at this ⊢; omega))
    omega
  obtain ⟨c6, hc6, yc, hycN, hycU⟩ :=
    exists_one_edge_of_card5 hlin hle3 c3 hc3 hsz2 (freeColors (L3 L) c3 c \ ({c2, c3e, c4, c5} : Finset (Fin 8))) Nc hCc_ge2 (by omega)
  have hc4_Fa := (mem_sdiff.mp hc4).1; have hc4_not := (mem_sdiff.mp hc4).2
  have hc5_Fb := (mem_sdiff.mp hc5).1; have hc5_not := (mem_sdiff.mp hc5).2
  have hc6_Fc := (mem_sdiff.mp hc6).1; have hc6_not := (mem_sdiff.mp hc6).2
  have hc4_1 : c4 ≠ c1 := fun h => hc4_not (by simp [h])
  have hc4_2 : c4 ≠ c2 := fun h => hc4_not (by simp [h])
  have hc4_3 : c4 ≠ c3e := fun h => hc4_not (by simp [h])
  have hc5_1 : c5 ≠ c1 := fun h => hc5_not (by simp [h])
  have hc5_2 : c5 ≠ c2 := fun h => hc5_not (by simp [h])
  have hc5_3 : c5 ≠ c3e := fun h => hc5_not (by simp [h])
  have hc5_4 : c5 ≠ c4 := fun h => hc5_not (by simp [h])
  have hc6_2 : c6 ≠ c2 := fun h => hc6_not (by simp [h])
  have hc6_3 : c6 ≠ c3e := fun h => hc6_not (by simp [h])
  have hc6_4 : c6 ≠ c4 := fun h => hc6_not (by simp [h])
  have hc6_5 : c6 ≠ c5 := fun h => hc6_not (by simp [h])
  have hya_out : ya ≠ a ∧ ya ≠ b ∧ ya ≠ c ∧ ({a, ya} : Block) ∈ E2 L := by
    have h1 := (mem_filter.mp (mem_sdiff.mp hyaN).1).2
    have h2 := (mem_sdiff.mp hyaN).2; rw [mem_insert, mem_singleton] at h2; push Not at h2
    exact ⟨h1.1, h2.1, h2.2, h1.2⟩
  have hyb_out : yb ≠ b ∧ yb ≠ a ∧ yb ≠ c ∧ ({b, yb} : Block) ∈ E2 L := by
    have h1 := (mem_filter.mp (mem_sdiff.mp hybN).1).2
    have h2 := (mem_sdiff.mp hybN).2; rw [mem_insert, mem_singleton] at h2; push Not at h2
    exact ⟨h1.1, h2.1, h2.2, h1.2⟩
  have hyc_out : yc ≠ c ∧ yc ≠ a ∧ yc ≠ b ∧ ({c, yc} : Block) ∈ E2 L := by
    have h1 := (mem_filter.mp (mem_sdiff.mp hycN).1).2
    have h2 := (mem_sdiff.mp hycN).2; rw [mem_insert, mem_singleton] at h2; push Not at h2
    exact ⟨h1.1, h2.1, h2.2, h1.2⟩
  let M : Fin 8 → Space := fun i =>
    (if i = c1 then {({a, b} : Block)} else ∅) ∪
    (if i = c2 then {({a, c} : Block)} else ∅) ∪
    (if i = c3e then {({b, c} : Block)} else ∅) ∪
    (if i = c4 then {({a, ya} : Block)} else ∅) ∪
    (if i = c5 then {({b, yb} : Block)} else ∅) ∪
    (if i = c6 then {({c, yc} : Block)} else ∅)
  have hME2 : ∀ i, M i ⊆ E2 L := by
    intro i e he; simp only [M, mem_union] at he
    rcases he with ((((he | he) | he) | he) | he) | he <;>
      (split_ifs at he <;> try exact (notMem_empty _ he).elim) <;> rw [mem_singleton] at he <;> subst he
    · exact heab
    · exact heac
    · exact hebc
    · exact hya_out.2.2.2
    · exact hyb_out.2.2.2
    · exact hyc_out.2.2.2
  have hbi_sub : univ.biUnion M ⊆ E2 L := biUnion_subset.mpr fun i _ => hME2 i
  have hMU : ∀ i, ∀ e ∈ M i, e ⊆ Uset (L3 L) c3 i := by
    intro i e he; simp only [M, mem_union] at he
    rcases he with ((((he | he) | he) | he) | he) | he <;>
      (split_ifs at he with hi <;> try exact (notMem_empty _ he).elim) <;>
      subst hi <;> rw [mem_singleton] at he <;> subst he <;> intro w hw <;> rw [mem_insert, mem_singleton] at hw
    · rcases hw with rfl | rfl
      · exact (mem_filter.mp hc1_a).2
      · exact (mem_filter.mp hc1_b).2
    · rcases hw with rfl | rfl
      · exact (mem_filter.mp hc2_a).2
      · exact (mem_filter.mp hc2_c).2
    · rcases hw with rfl | rfl
      · exact (mem_filter.mp hc3_b).2
      · exact (mem_filter.mp hc3_c).2
    · rcases hw with rfl | rfl
      · exact (mem_filter.mp hc4_Fa).2
      · exact hyaU
    · rcases hw with rfl | rfl
      · exact (mem_filter.mp hc5_Fb).2
      · exact hybU
    · rcases hw with rfl | rfl
      · exact (mem_filter.mp hc6_Fc).2
      · exact hycU
  -- Helper: classify members of M i
  have hMdisj : ∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro i e₁ h1e e₂ h2e hne
    -- Only c1 and c6 can coincide; all other color pairs are distinct!
    simp only [M, mem_union] at h1e h2e
    rcases h1e with ((((h1e | h1e) | h1e) | h1e) | h1e) | h1e <;>
    rcases h2e with ((((h2e | h2e) | h2e) | h2e) | h2e) | h2e <;>
      (split_ifs at h1e with a1 <;> try exact (notMem_empty _ h1e).elim) <;>
      (split_ifs at h2e with a2 <;> try exact (notMem_empty _ h2e).elim) <;>
      rw [mem_singleton] at h1e h2e <;> subst h1e <;> subst h2e <;>
      try exact absurd rfl hne
    -- Kill impossible color equalities
    all_goals try exact absurd (a1.symm.trans a2) hc2_ne1.symm
    all_goals try exact absurd (a1.symm.trans a2) hc2_ne1
    all_goals try exact absurd (a1.symm.trans a2) hc3_ne1.symm
    all_goals try exact absurd (a1.symm.trans a2) hc3_ne1
    all_goals try exact absurd (a1.symm.trans a2) hc3_ne2.symm
    all_goals try exact absurd (a1.symm.trans a2) hc3_ne2
    all_goals try exact absurd (a1.symm.trans a2) hc4_1.symm
    all_goals try exact absurd (a1.symm.trans a2) hc4_1
    all_goals try exact absurd (a1.symm.trans a2) hc4_2.symm
    all_goals try exact absurd (a1.symm.trans a2) hc4_2
    all_goals try exact absurd (a1.symm.trans a2) hc4_3.symm
    all_goals try exact absurd (a1.symm.trans a2) hc4_3
    all_goals try exact absurd (a1.symm.trans a2) hc5_1.symm
    all_goals try exact absurd (a1.symm.trans a2) hc5_1
    all_goals try exact absurd (a1.symm.trans a2) hc5_2.symm
    all_goals try exact absurd (a1.symm.trans a2) hc5_2
    all_goals try exact absurd (a1.symm.trans a2) hc5_3.symm
    all_goals try exact absurd (a1.symm.trans a2) hc5_3
    all_goals try exact absurd (a1.symm.trans a2) hc5_4.symm
    all_goals try exact absurd (a1.symm.trans a2) hc5_4
    all_goals try exact absurd (a1.symm.trans a2) hc6_2.symm
    all_goals try exact absurd (a1.symm.trans a2) hc6_2
    all_goals try exact absurd (a1.symm.trans a2) hc6_3.symm
    all_goals try exact absurd (a1.symm.trans a2) hc6_3
    all_goals try exact absurd (a1.symm.trans a2) hc6_4.symm
    all_goals try exact absurd (a1.symm.trans a2) hc6_4
    all_goals try exact absurd (a1.symm.trans a2) hc6_5.symm
    all_goals try exact absurd (a1.symm.trans a2) hc6_5
    -- Remaining two cases: ({a, b}, {c, yc}) and ({c, yc}, {a, b})!
    · rw [disjoint_left]; intro w hw1 hw2; rw [mem_insert, mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · exact hac h
      · exact hyc_out.2.1 h.symm
      · exact hbc h
      · exact hyc_out.2.2.1 h.symm
    · rw [disjoint_left]; intro w hw1 hw2; rw [mem_insert, mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · exact hac.symm h
      · exact hbc.symm h
      · exact hyc_out.2.1 h
      · exact hyc_out.2.2.1 h
  -- All 6 edges are pairwise distinct!
  have hMpair : ∀ i j, i ≠ j → Disjoint (M i) (M j) := by
    intro i j hij; rw [disjoint_left]; intro e h1e h2e
    simp only [M, mem_union] at h1e h2e
    rcases h1e with ((((h1e | h1e) | h1e) | h1e) | h1e) | h1e <;>
    rcases h2e with ((((h2e | h2e) | h2e) | h2e) | h2e) | h2e <;>
      (split_ifs at h1e with a1 <;> try exact (notMem_empty _ h1e).elim) <;>
      (split_ifs at h2e with a2 <;> try exact (notMem_empty _ h2e).elim) <;>
      rw [mem_singleton] at h1e h2e <;>
      (have heq := h1e.symm.trans h2e) <;>
      try exact hij (a1.trans a2.symm)
    -- Every off-diagonal pair of the 6 edges differs on {a, b, c}!
    all_goals (
      first
      | (have hm : a ∈ _ := heq ▸ mem_insert_self a _; rw [mem_insert, mem_singleton] at hm; rcases hm with h | h <;> first | exact hab h | exact hac h | exact hyb_out.2.1 h.symm | exact hyc_out.2.1 h.symm)
      | (have hm : b ∈ _ := heq ▸ mem_insert_self b _; rw [mem_insert, mem_singleton] at hm; rcases hm with h | h <;> first | exact hab.symm h | exact hbc h | exact hya_out.2.1 h.symm | exact hyc_out.2.2.1 h.symm)
      | (have hm : c ∈ _ := heq ▸ mem_insert_self c _; rw [mem_insert, mem_singleton] at hm; rcases hm with h | h <;> first | exact hac.symm h | exact hbc.symm h | exact hya_out.2.2.1 h.symm | exact hyb_out.2.2.1 h.symm)
      | (have hm : b ∈ _ := heq ▸ mem_insert_of_mem (mem_singleton_self b); rw [mem_insert, mem_singleton] at hm; rcases hm with h | h <;> first | exact hab.symm h | exact hbc h | exact hya_out.2.1 h.symm | exact hyc_out.2.2.1 h.symm)
      | (have hm : c ∈ _ := heq ▸ mem_insert_of_mem (mem_singleton_self c); rw [mem_insert, mem_singleton] at hm; rcases hm with h | h <;> first | exact hac.symm h | exact hbc.symm h | exact hya_out.2.2.1 h.symm | exact hyb_out.2.2.1 h.symm))
  have hab_in : ({a, b} : Block) ∈ univ.biUnion M := mem_biUnion.mpr ⟨c1, mem_univ c1, by simp [M]⟩
  have hac_in : ({a, c} : Block) ∈ univ.biUnion M := mem_biUnion.mpr ⟨c2, mem_univ c2, by simp [M]⟩
  have hbc_in : ({b, c} : Block) ∈ univ.biUnion M := mem_biUnion.mpr ⟨c3e, mem_univ c3e, by simp [M]⟩
  have haya_in : ({a, ya} : Block) ∈ univ.biUnion M := mem_biUnion.mpr ⟨c4, mem_univ c4, by simp [M]⟩
  have hbyb_in : ({b, yb} : Block) ∈ univ.biUnion M := mem_biUnion.mpr ⟨c5, mem_univ c5, by simp [M]⟩
  have hcyc_in : ({c, yc} : Block) ∈ univ.biUnion M := mem_biUnion.mpr ⟨c6, mem_univ c6, by simp [M]⟩
  have h3card : ∀ (e1 e2 e3 : Block) (v : Fin 12),
      e1 ∈ univ.biUnion M → e2 ∈ univ.biUnion M → e3 ∈ univ.biUnion M →
      v ∈ e1 → v ∈ e2 → v ∈ e3 → e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 →
      3 ≤ ((univ.biUnion M).filter fun e => v ∈ e).card := by
    intro e1 e2 e3 v h1 h2 h3 hv1 hv2 hv3 h12 h13 h23
    have hsub : ({e1, e2, e3} : Space) ⊆ (univ.biUnion M).filter (v ∈ ·) := by
      intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
    have h3e : ({e1, e2, e3} : Space).card = 3 := by
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    exact h3e ▸ card_le_card hsub
  have ha_ge3 : 3 ≤ ((univ.biUnion M).filter fun e => a ∈ e).card :=
    h3card {a, b} {a, c} {a, ya} a hab_in hac_in haya_in (mem_insert_self a _) (mem_insert_self a _) (mem_insert_self a _)
      (fun h => by have hm : b ∈ ({a, c} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self b); simp [hab.symm, hbc] at hm)
      (fun h => by have hm : b ∈ ({a, ya} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self b); simp [hab.symm, hya_out.2.1.symm] at hm)
      (fun h => by have hm : c ∈ ({a, ya} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self c); simp [hac.symm, hya_out.2.2.1.symm] at hm)
  have hb_ge3 : 3 ≤ ((univ.biUnion M).filter fun e => b ∈ e).card :=
    h3card {a, b} {b, c} {b, yb} b hab_in hbc_in hbyb_in (mem_insert_of_mem (mem_singleton_self b)) (mem_insert_self b _) (mem_insert_self b _)
      (fun h => by have hm : a ∈ ({b, c} : Block) := h ▸ mem_insert_self a _; simp [hab, hac] at hm)
      (fun h => by have hm : a ∈ ({b, yb} : Block) := h ▸ mem_insert_self a _; simp [hab, hyb_out.2.1.symm] at hm)
      (fun h => by have hm : c ∈ ({b, yb} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self c); simp [hbc.symm, hyb_out.2.2.1.symm] at hm)
  have hc_ge3 : 3 ≤ ((univ.biUnion M).filter fun e => c ∈ e).card :=
    h3card {a, c} {b, c} {c, yc} c hac_in hbc_in hcyc_in (mem_insert_of_mem (mem_singleton_self c)) (mem_insert_of_mem (mem_singleton_self c)) (mem_insert_self c _)
      (fun h => by have hm : a ∈ ({b, c} : Block) := h ▸ mem_insert_self a _; simp [hab, hac] at hm)
      (fun h => by have hm : a ∈ ({c, yc} : Block) := h ▸ mem_insert_self a _; simp [hac, hyc_out.2.1.symm] at hm)
      (fun h => by have hm : b ∈ ({c, yc} : Block) := h ▸ mem_insert_self b _; simp [hbc, hyc_out.2.2.1.symm] at hm)
  have hdeg : ∀ v : Fin 12, ((E2 L \ univ.biUnion M).filter fun e => v ∈ e).card ≤ 4 := by
    intro v; rw [deg_sdiff_eq_sub_count _ hbi_sub v]
    by_cases hv : v ∈ H5 L
    · rw [hHeq, mem_insert, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> omega
    · have hgt : 4 ≤ deg (L3 L) v := by by_contra hle; exact hv (mem_filter.mpr ⟨mem_univ v, by omega⟩)
      have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
  refine color_of_match_absorb_fournier_12 L hsize 8 (by omega) c3 hc3 M hME2 hMdisj hMpair
    (fun i e he A hcA => ?_) hdeg ?_
  · rw [disjoint_left]; intro w hwe hwA
    exact (mem_sdiff.mp (hMU i e he hwe)).2 (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcA⟩, hwA⟩)
  · -- Tight set B ⊆ H5 L = {a, b, c}, and ALL 3 edges inside {a, b, c} were absorbed, so 0 edges in B!
    intro B hB hBne
    obtain ⟨x, hxB⟩ := hBne
    refine ⟨x, hxB, ?_⟩
    have hBH5 : B ⊆ H5 L := by
      intro v hvB; have hv4 : ((E2 L \ univ.biUnion M).filter fun e => v ∈ e).card = 4 :=
        (mem_filter.mp (hB hvB)).2
      rw [deg_sdiff_eq_sub_count _ hbi_sub v] at hv4
      by_contra hnot; have hgt : 4 ≤ deg (L3 L) v := by by_contra hle; exact hnot (mem_filter.mpr ⟨mem_univ v, by omega⟩)
      have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
    have hzero : ((E2 L \ univ.biUnion M).filter fun e => x ∈ e ∧ e ⊆ B).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he; have he' := mem_filter.mp he
      have heS := mem_sdiff.mp he'.1
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp heS.1).2
      have huH := hBH5 (he'.2.2 (mem_insert_self u {v}))
      have hvH := hBH5 (he'.2.2 (mem_insert_of_mem (mem_singleton_self v)))
      rw [hHeq, mem_insert, mem_insert, mem_singleton] at huH hvH
      rcases huH with rfl | rfl | rfl <;> rcases hvH with rfl | rfl | rfl
      · exact huv rfl
      · exact heS.2 hab_in
      · exact heS.2 hac_in
      · exact heS.2 (by rw [pair_comm]; exact hab_in)
      · exact huv rfl
      · exact heS.2 hbc_in
      · exact heS.2 (by rw [pair_comm]; exact hac_in)
      · exact heS.2 (by rw [pair_comm]; exact hbc_in)
      · exact huv rfl
    change ((E2 L \ univ.biUnion M).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1
    omega

theorem close_card_H5_le_two_fin12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34)
    (hL3_16 : (L.filter fun b => 3 ≤ b.card).card = 16)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hH5_le2 : (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card ≤ 2) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine close_card_H5_le_two hsize hlin hcov hle3 hL34 hL3_16 hw12 ?_
  have heq : H5 L = Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3 := by
    ext v; dsimp only [H5]; rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, deg, inc, L3]
    have hinner : {b ∈ {b ∈ L | 3 ≤ b.card} | v ∈ b} = {b ∈ L | 3 ≤ b.card ∧ v ∈ b} := by
      ext b; simp only [mem_filter]; tauto
    rw [hinner]
  rwa [heq]

theorem close_n3_eq_three_fin12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34)
    (hL3_16 : (L.filter fun b => 3 ≤ b.card).card = 16)
    (hmin3 : ∀ v : Fin 12, 3 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card)
    (hH5_3 : (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card = 3) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine close_n3_eq_three hsize hlin hcov hle3 hL34 hL3_16 ?_ ?_
  · intro v
    have heq : inc (L3 L) v = L.filter fun b => 3 ≤ b.card ∧ v ∈ b := by
      ext b; simp only [inc, L3, mem_filter]; tauto
    dsimp [deg]; rw [heq]; exact hmin3 v
  · have heq : H5 L = Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3 := by
      ext v; dsimp only [H5]; rw [mem_filter, mem_filter]
      simp only [mem_univ, true_and, deg, inc, L3]
      have hinner : {b ∈ {b ∈ L | 3 ≤ b.card} | v ∈ b} = {b ∈ L | 3 ≤ b.card ∧ v ∈ b} := by
        ext b; simp only [mem_filter]; tauto
      rw [hinner]
    rwa [heq]

theorem close_n2_eq_three_fin12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34)
    (hL3_16 : (L.filter fun b => 3 ≤ b.card).card = 16)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hn2_3 : (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2).card = 3) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine close_n2_eq_three hsize hlin hcov hle3 hL34 hL3_16 hw12 ?_
  have heq : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2) =
      Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2 := by
    ext v; rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, deg, inc, L3]
    have hinner : {b ∈ {b ∈ L | 3 ≤ b.card} | v ∈ b} = {b ∈ L | 3 ≤ b.card ∧ v ∈ b} := by
      ext b; simp only [mem_filter]; tauto
    rw [hinner]
  rwa [heq]

theorem profile_bounds_fin12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34)
    (hL3_16 : (L.filter fun b => 3 ≤ b.card).card = 16)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) :
    let n1 := (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 1).card
    let n2 := (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2).card
    let h5 := (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card
    (∀ v : Fin 12, 1 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ∧
      (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 5) ∧
    n1 ≤ 1 ∧ n2 ≤ 3 ∧ (n1 = 1 → n2 ≤ 1) ∧ h5 ≤ 6 ∧
    (n1 = 0 → n2 ≥ 1 → h5 ≤ 5) ∧ (n1 = 1 → h5 ≤ 4) := by
  have heq_deg : ∀ v : Fin 12, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = deg (L3 L) v := by
    intro v; congr 1; ext b; simp [inc, L3, mem_filter]; tauto
  obtain ⟨hfull, hn1, hn2, hn1_n2, hdef12, hH5c, hH5_6, hn1_H5⟩ :=
    deg_profile_bounds hsize hlin hcov hle3 hL34 hL3_16 hw12
  simp only [heq_deg]
  refine ⟨hfull, hn1, hn2, hn1_n2, by simpa [H5] using hH5_6, ?_, by simpa [H5] using hn1_H5⟩
  intro h1 h2; change (H5 L).card ≤ 5; omega

end E19H4H4Pair8

end

/- ## Section 6: Reduction `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H4.R1` -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1

open scoped Classical

/-- H1: Uniform `d₂ ≤ 5` high-count `|L₃| = 16` core on `Fin 12`:
`∀ v, 3 ≤ deg_{L₃}(v)` (`n₁ = n₂ = 0`), `4 ≤ |H₅| ≤ 6` (profiles `(0,0,4), (0,0,5), (0,0,6)`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 3) →
    L.card = 34 →
    (L.filter fun b => 3 ≤ b.card).card = 16 →
    (∀ v : Fin 12, 3 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card) →
    4 ≤ (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card →
    (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card ≤ 6 →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Moderate-degree `|L₃| = 16` core on `Fin 12`:
`∀ v, 2 ≤ deg_{L₃}(v)` (`n₁ = 0`), `1 ≤ n₂ ≤ 2`, `3 ≤ |H₅| ≤ 5` (profiles `(0,1,2..4), (0,2,1..2)`). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 3) →
    L.card = 34 →
    (L.filter fun b => 3 ≤ b.card).card = 16 →
    (∀ v : Fin 12, 2 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card) →
    1 ≤ (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2).card →
    (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2).card ≤ 2 →
    3 ≤ (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card →
    (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card ≤ 5 →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: Unique `deg_{L₃}(v) = 1` core on `Fin 12`:
`n₁ = 1`, `n₂ ≤ 1`, `3 ≤ |H₅| ≤ 4` (profiles `(1,0,2), (1,0,3), (1,1,1)`). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 3) →
    L.card = 34 →
    (L.filter fun b => 3 ≤ b.card).card = 16 →
    (∀ v : Fin 12, 1 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card) →
    (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 1).card = 1 →
    (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2).card ≤ 1 →
    3 ≤ (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card →
    (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card ≤ 4 →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 L hsize hlin hcov hle3 hL34 hL3_16 hw12 hMpack
  obtain ⟨hfull, hn1_le1, hn2_le3, hn1_n2, hH5_le6, hn0_H5_le5, hn1_H5_le4⟩ :=
    E19H4H4Pair8.profile_bounds_fin12 L hsize hlin hcov hle3 hL34 hL3_16 hw12
  -- Closure 1: |H₅| ≤ 2 (closes 8 feasible profiles unconditionally)
  by_cases hH5_2 : (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card ≤ 2
  · exact E19H4H4Pair8.close_card_H5_le_two_fin12 L hsize hlin hcov hle3 hL34 hL3_16 hw12 hH5_2
  have hH5_ge3 : 3 ≤ (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card := by
    omega
  -- Split by n₁ = 1 (H3) vs n₁ = 0
  by_cases hn1_eq1 : (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 1).card = 1
  · exact h3 L hsize hlin hcov hle3 hL34 hL3_16 (fun v => (hfull v).1) hn1_eq1 (hn1_n2 hn1_eq1)
      hH5_ge3 (hn1_H5_le4 hn1_eq1) hMpack
  have hn1_0 : (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 1).card = 0 := by
    omega
  have hge2 : ∀ v : Fin 12, 2 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card := by
    intro v; have h1 := (hfull v).1
    by_contra hlt
    have hpos : 0 < (Finset.univ.filter fun w : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ w ∈ b).card = 1).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩⟩
    omega
  -- Closure 3: n₂ = 3 (closes (0, 3, 0) via K₃ triangle absorption)
  by_cases hn2_eq3 : (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2).card = 3
  · exact E19H4H4Pair8.close_n2_eq_three_fin12 L hsize hlin hcov hle3 hL34 hL3_16 hw12 hn2_eq3
  have hn2_le2 : (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2).card ≤ 2 := by
    omega
  -- Split by 1 ≤ n₂ ≤ 2 (H2) vs n₂ = 0
  by_cases hn2_pos : 1 ≤ (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2).card
  · exact h2 L hsize hlin hcov hle3 hL34 hL3_16 hge2 hn2_pos hn2_le2 hH5_ge3 (hn0_H5_le5 hn1_0 hn2_pos) hMpack
  have hn2_0 : (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2).card = 0 := by
    omega
  have hge3 : ∀ v : Fin 12, 3 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card := by
    intro v; have h2v := hge2 v
    by_contra hlt
    have hpos : 0 < (Finset.univ.filter fun w : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ w ∈ b).card = 2).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩⟩
    omega
  -- Closure 2: (0, 0, 3) (|H₅| = 3 with ∀ v, 3 ≤ deg_{L₃}(v))
  by_cases hH5_eq3 : (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card = 3
  · exact E19H4H4Pair8.close_n3_eq_three_fin12 L hsize hlin hcov hle3 hL34 hL3_16 hge3 hH5_eq3
  exact h1 L hsize hlin hcov hle3 hL34 hL3_16 hge3 (by omega) hH5_le6 hMpack

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
