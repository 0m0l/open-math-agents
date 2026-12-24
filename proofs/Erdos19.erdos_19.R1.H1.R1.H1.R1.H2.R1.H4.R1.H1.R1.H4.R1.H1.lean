import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1

/-!
Analytic proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H4.R1.H1`:
uniform `d_3 ≥ 3` (`d_2 ≤ 5`) all-triples `|L_3| = 16` core on `Fin 12` with `4 ≤ |H_5| ≤ 6`.

Using `E19H4H4Pair8.pair_color_8_of_card_16`, take an exact Pair-8 coloring `c3 : L_3 → Fin 8`
and choose a valid absorption `M : Fin 8 → Space` minimizing the convex potential
`Phi(M) = ∑ v, (deg_{G'}(v) - 3)^2`.

1. **Over-degree elimination (`deg_{G'}(v) ≤ 4`)**:
   If `deg_{G'}(x) = 5`, then `x` has `5` free colors and `5` `G'`-neighbors `Y`.
   Pair counting on `Y` via `a(a-1) + b(b-1) ≥ 3(a+b) - 8` gives `∑_{i ∈ C_free(x)} |Y ∩ U_i| ≥ 5`,
   while every `y ∈ Y ∩ U_i` must match in `M_i` to some `z ∈ S := {z ≠ x : deg_{G'}(z) ≥ 4}`
   with `h(z) ≤ 1`, forcing `|S| = 5`, `|H_5| = 6`, all `v ∉ H_5` of degree `d_3 = 5` (`d_2 = 1`),
   and every `y ∈ Y` failing `|C_free(x) ∩ F(y)| ≤ h(y)`.
2. **Acyclicity of the tight set (`T = {v : deg_{G'}(v) = 4}`)**:
   A 2-core `B ⊆ T` splits into complementary `4`-color free sets `B_A, B_B` (`|B_A|, |B_B| ≥ 2`).
   An augmenting-path replacement kills matched edges inside `B_A` and `B_B`, forcing all matched
   edges of `B_A ∪ B_B` into `R := H_5 \ (B_A ∪ B_B)`. Degree counting forces
   `|B_A| = |B_B| = |R| = 2`, `|H_5| = 6`, `R = {q1, q2}` with `h = 2`, `deg_{G'} = 3`,
   and `q1` matched to both vertices of `B_B` in distinct colors of `A`, whence pair counting
   on `Z = B_B ∪ {q1, u1, u2}` (`|Z| = 5`, two pairs in `E_2`) yields `20 ≤ 16`, contradiction.
-/

section

open Finset
open scoped Classical

namespace E19H14H1

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block

private def L3 (L : Space) : Space := L.filter (fun b => 3 ≤ b.card)
private def E2 (L : Space) : Space := L.filter (fun b => b.card = 2)
private def inc (S : Space) (v : Fin 12) : Space := S.filter (fun b => v ∈ b)
private def deg (S : Space) (v : Fin 12) : ℕ := (inc S v).card
private def H5 (L : Space) : Block := univ.filter (fun v => deg (L3 L) v ≤ 3)

private def Cset (K : Space) (c3 : ↑K → Fin 8) (i : Fin 8) : Block :=
  (K.attach.filter (fun A => c3 A = i)).biUnion Subtype.val

private def Uset (K : Space) (c3 : ↑K → Fin 8) (i : Fin 8) : Block :=
  univ \ Cset K c3 i

private def Grem (L : Space) (M : Fin 8 → Space) : Space :=
  E2 L \ univ.biUnion M

private def phi (L : Space) (M : Fin 8 → Space) : ℕ :=
  ∑ v : Fin 12, (deg (Grem L M) v - 3) ^ 2

private lemma pair_eq_block {S : Space}
    (hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    {u v : Fin 12} (huv : u ≠ v) {a b : Block}
    (ha : a ∈ S) (hb : b ∈ S) (hua : u ∈ a) (hva : v ∈ a) (hub : u ∈ b) (hvb : v ∈ b) :
    a = b := by
  by_contra hne
  have hsub : ({u, v} : Block) ⊆ a ∩ b := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
  have h2 := card_le_card hsub
  rw [card_pair huv] at h2
  have := hlin a ha b hb hne
  omega

private lemma card_eq_three_of_mem_L3 {L : Space} (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {b : Block} (hb : b ∈ L3 L) : b.card = 3 := by
  have hb' := mem_filter.mp hb
  have := hle3 b hb'.1
  omega

private lemma deg_E2_add_two_L3_eq_11 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) (v : Fin 12) :
    deg (E2 L) v + 2 * deg (L3 L) v = 11 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hp : (L.filter fun e => e.card = 2 ∧ v ∈ e) = inc (E2 L) v := by
    ext e; simp only [inc, E2, mem_filter]; tauto
  have ht : L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) = inc (L3 L) v := by
    ext b; simp only [inc, L3, mem_filter]; tauto
  rw [hp, ht] at h
  have hsum : ∑ a ∈ inc (L3 L) v, (a.card - 1) = 2 * deg (L3 L) v := by
    calc ∑ a ∈ inc (L3 L) v, (a.card - 1)
        = ∑ _a ∈ inc (L3 L) v, 2 := sum_congr rfl fun a ha => by
            rw [card_eq_three_of_mem_L3 hle3 (mem_filter.mp ha).1]
      _ = 2 * deg (L3 L) v := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
  rw [hsum] at h
  exact h

private lemma deg_L3_le_five {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) (v : Fin 12) :
    deg (L3 L) v ≤ 5 := by
  have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
  omega

private lemma sum_deg_L3_eq_48 {L : Space}
    (hle3 : ∀ b ∈ L, b.card ≤ 3) (hL3_16 : (L3 L).card = 16) :
    ∑ v : Fin 12, deg (L3 L) v = 48 := by
  calc ∑ v : Fin 12, deg (L3 L) v
      = ∑ v : Fin 12, ∑ b ∈ L3 L, (if v ∈ b then 1 else 0) :=
          sum_congr rfl fun v _ => by rw [deg, inc, card_filter]
    _ = ∑ b ∈ L3 L, ∑ v : Fin 12, (if v ∈ b then 1 else 0) := sum_comm
    _ = ∑ b ∈ L3 L, b.card := sum_congr rfl fun b _ => by simp
    _ = ∑ _b ∈ L3 L, 3 := sum_congr rfl fun b hb => card_eq_three_of_mem_L3 hle3 hb
    _ = 48 := by rw [sum_const, smul_eq_mul, hL3_16]

private lemma mem_E2_of_not_in_triple {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 12} (huv : u ≠ v)
    (hno : ∀ b ∈ L3 L, ¬ (u ∈ b ∧ v ∈ b)) :
    ({u, v} : Block) ∈ E2 L := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have h2 := hsize e heL
  have h3 := hle3 e heL
  have he2 : e.card = 2 := by
    by_contra hne
    exact hno e (mem_filter.mpr ⟨heL, by omega⟩) ⟨hue, hve⟩
  have hsub : ({u, v} : Block) ⊆ e := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have heq : ({u, v} : Block) = e := eq_of_subset_of_card_le hsub (by rw [card_pair huv, he2])
  exact mem_filter.mpr ⟨heq ▸ heL, card_pair huv⟩

private lemma pair_card_eq_two_mem {e : Block} (he : e.card = 2) {u : Fin 12} (hu : u ∈ e) :
    ∃ v : Fin 12, v ≠ u ∧ e = {u, v} := by
  have hpos : 0 < (e.erase u).card := by rw [card_erase_of_mem hu, he]; omega
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  have hv' := mem_erase.mp hv
  refine ⟨v, hv'.1, (eq_of_subset_of_card_le ?_ (by rw [card_pair hv'.1.symm, he])).symm⟩
  intro w hw; simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact hu
  · exact hv'.2

private lemma deg_sdiff_sub {S T : Space} (hTS : T ⊆ S) (v : Fin 12) :
    deg (S \ T) v + deg T v = deg S v := by
  have hsub : inc T v ⊆ inc S v := filter_subset_filter _ hTS
  have heq : inc (S \ T) v = inc S v \ inc T v := by
    ext e; simp only [inc, mem_filter, mem_sdiff]; tauto
  rw [deg, deg, deg, heq, card_sdiff_add_card_eq_card hsub]

private lemma deg_biUnion_eq_sum {M : Fin 8 → Space}
    (hMpair : ∀ i j, i ≠ j → Disjoint (M i) (M j)) (v : Fin 12) :
    deg (univ.biUnion M) v = ∑ i : Fin 8, deg (M i) v := by
  have hinc : inc (univ.biUnion M) v = univ.biUnion (fun i => inc (M i) v) := by
    ext e; simp only [inc, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, hv⟩; exact ⟨i, hi, hv⟩
    · rintro ⟨i, hi, hv⟩; exact ⟨⟨i, hi⟩, hv⟩
  rw [deg, hinc, card_biUnion]
  · rfl
  · intro i _ j _ hij
    exact (hMpair i j hij).mono (filter_subset _ _) (filter_subset _ _)

private lemma deg_matching_le_one {M : Space}
    (hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) (v : Fin 12) :
    deg M v ≤ 1 := by
  refine card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
  by_contra hne
  exact disjoint_left.mp (hMdisj e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1 hne)
    (mem_filter.mp h1).2 (mem_filter.mp h2).2

private lemma deg_matching_eq_one_iff {M : Space}
    (hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) (v : Fin 12) :
    deg M v = 1 ↔ ∃ e ∈ M, v ∈ e := by
  constructor
  · intro h1
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < (inc M v).card by change 0 < deg M v; omega)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  · rintro ⟨e, heM, hve⟩
    have hge1 : 1 ≤ deg M v := card_pos.mpr ⟨e, mem_filter.mpr ⟨heM, hve⟩⟩
    have hle1 := deg_matching_le_one hMdisj v
    omega

private lemma deg_matching_eq_zero_iff {M : Space}
    (hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) (v : Fin 12) :
    deg M v = 0 ↔ ∀ e ∈ M, v ∉ e := by
  have hle1 := deg_matching_le_one hMdisj v
  have h1 := deg_matching_eq_one_iff hMdisj v
  constructor
  · intro h0 e he hv; have := h1.mpr ⟨e, he, hv⟩; omega
  · intro hno; by_contra hne
    obtain ⟨e, he, hv⟩ := h1.mp (by omega)
    exact hno e he hv

private lemma Cset_card_of_pair8 {L : Space} (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h2 : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2) (i : Fin 8) :
    (Cset (L3 L) c3 i).card = 6 := by
  have hdisj : (((L3 L).attach.filter fun A => c3 A = i) : Set ↑(L3 L)).PairwiseDisjoint Subtype.val := by
    intro A hA B hB hne
    rw [Function.onFun, disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hint
    exact hc3 A B hne hint ((mem_filter.mp (mem_coe.mp hA)).2.trans (mem_filter.mp (mem_coe.mp hB)).2.symm)
  rw [Cset, card_biUnion hdisj]
  have hpt : ∀ A ∈ (L3 L).attach.filter (fun A => c3 A = i), A.1.card = 3 :=
    fun A _ => card_eq_three_of_mem_L3 hle3 A.2
  rw [sum_congr rfl hpt, sum_const, smul_eq_mul, h2 i]

private lemma card_covered_colors_eq_deg {L : Space}
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (v : Fin 12) :
    (univ.filter fun i : Fin 8 => v ∈ Cset (L3 L) c3 i).card = deg (L3 L) v := by
  have hbij : (univ.filter fun i : Fin 8 => v ∈ Cset (L3 L) c3 i) =
      ((L3 L).attach.filter fun A => v ∈ A.1).image c3 := by
    ext i; simp only [mem_filter, mem_univ, true_and, Cset, mem_biUnion, mem_image, mem_attach]
    constructor
    · rintro ⟨A, hci, hvA⟩; exact ⟨A, hvA, hci⟩
    · rintro ⟨A, hvA, hci⟩; exact ⟨A, hci, hvA⟩
  rw [hbij, card_image_of_injOn]
  · refine card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) ?_
    intro b hb; exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩
  · intro A hA B hB heq; by_contra hne
    exact hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp hA)).2, (mem_filter.mp (mem_coe.mp hB)).2⟩⟩ heq

private lemma card_uncovered_colors_eq {L : Space}
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (v : Fin 12) :
    (univ.filter fun i : Fin 8 => v ∈ Uset (L3 L) c3 i).card = 8 - deg (L3 L) v := by
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin 8)))
    (p := fun i => v ∈ Cset (L3 L) c3 i)
  rw [card_covered_colors_eq_deg hc3 v, card_univ, Fintype.card_fin] at hsplit
  have heq : (univ.filter fun i : Fin 8 => v ∈ Uset (L3 L) c3 i) =
      univ.filter fun i : Fin 8 => ¬ (v ∈ Cset (L3 L) c3 i) := by
    ext i; simp [Uset]
  rw [heq]; omega

/-- Quadratic pair-counting bound for two disjoint triples on a vertex set `Y`:
`a(a-1) + b(b-1) ≥ 3(a+b) - 8`. -/
private lemma two_triple_pairs_lb (a b : ℕ) :
    3 * (a + b) ≤ a * (a - 1) + b * (b - 1) + 8 := by
  have ha : 3 * a ≤ a * (a - 1) + 4 := by
    rcases a with _ | _ | _ | a
    · simp
    · simp
    · simp
    · simp; nlinarith
  have hb : 3 * b ≤ b * (b - 1) + 4 := by
    rcases b with _ | _ | _ | b
    · simp
    · simp
    · simp
    · simp; nlinarith
  omega

/-- Exact ordered-pair counting bound for a color class of 2 disjoint triples on a set `Y`. -/
private lemma color_class_pairs_on_Y {L : Space}
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h2 : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    (i : Fin 8) (Y : Block) :
    3 * (Y ∩ Cset (L3 L) c3 i).card ≤
      (∑ A ∈ (L3 L).attach.filter (fun A => c3 A = i),
        (A.1 ∩ Y).card * ((A.1 ∩ Y).card - 1)) + 8 := by
  obtain ⟨A, B, hAB, hFi⟩ := card_eq_two.mp (h2 i)
  have hdisjAB : Disjoint A.1 B.1 := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hint
    have hAi : c3 A = i := (mem_filter.mp (show A ∈ (L3 L).attach.filter (fun A => c3 A = i) from hFi.symm ▸ mem_insert_self A {B})).2
    have hBi : c3 B = i := (mem_filter.mp (show B ∈ (L3 L).attach.filter (fun A => c3 A = i) from hFi.symm ▸ mem_insert_of_mem (mem_singleton_self B))).2
    exact hc3 A B hAB hint (hAi.trans hBi.symm)
  have hCeq : Cset (L3 L) c3 i = A.1 ∪ B.1 := by
    rw [Cset, hFi]; ext x; simp [mem_union]
  have hinter_eq : (Y ∩ Cset (L3 L) c3 i).card = (A.1 ∩ Y).card + (B.1 ∩ Y).card := by
    rw [hCeq, inter_union_distrib_left, card_union_of_disjoint
      (hdisjAB.mono inter_subset_right inter_subset_right), inter_comm Y A.1, inter_comm Y B.1]
  rw [hinter_eq, hFi, sum_pair hAB]
  exact two_triple_pairs_lb (A.1 ∩ Y).card (B.1 ∩ Y).card

/-- Exact ordered-pair upper bound for triples in a subset of colors `F` on `Y`, subtracting
pairs in `Y` that belong to `E2 L`. -/
private lemma sum_pairs_colors_on_Y_le {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {c3 : ↑(L3 L) → Fin 8}
    (F : Finset (Fin 8)) (Y : Block) :
    (∑ i ∈ F, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = i),
        (A.1 ∩ Y).card * ((A.1 ∩ Y).card - 1)) +
      2 * ((E2 L).filter fun e => e ⊆ Y).card ≤ Y.card * (Y.card - 1) := by
  -- Directly double count ordered distinct pairs (u, v) in Y!
  let ordPairs : Finset (Fin 12 × Fin 12) := (Y ×ˢ Y).filter fun p => p.1 ≠ p.2
  have hord_card : ordPairs.card = Y.card * (Y.card - 1) := by
    have h1 : ordPairs = Y.biUnion (fun u => (Y.erase u).image fun v => (u, v)) := by
      ext ⟨u, v⟩; simp only [ordPairs, mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hv⟩, huv⟩; exact ⟨u, hu, v, ⟨huv.symm, hv⟩, rfl, rfl⟩
      · rintro ⟨u', hu', v', ⟨hvu, hv'⟩, rfl, rfl⟩; exact ⟨⟨hu', hv'⟩, hvu.symm⟩
    rw [h1, card_biUnion]
    · calc ∑ u ∈ Y, ((Y.erase u).image fun v => (u, v)).card
          = ∑ u ∈ Y, (Y.erase u).card := sum_congr rfl fun u _ =>
              card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        _ = ∑ u ∈ Y, (Y.card - 1) := sum_congr rfl fun u hu => card_erase_of_mem hu
        _ = Y.card * (Y.card - 1) := by rw [sum_const, smul_eq_mul]
    · intro u₁ _ u₂ _ hne; rw [Function.onFun, disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨_, _, heq⟩ := mem_image.mp hp2
      exact hne (Prod.mk.inj heq).1.symm
  let blkPairs : Block → Finset (Fin 12 × Fin 12) := fun b => ((b ∩ Y) ×ˢ (b ∩ Y)).filter fun p => p.1 ≠ p.2
  have hblk_card : ∀ b : Block, (blkPairs b).card = (b ∩ Y).card * ((b ∩ Y).card - 1) := by
    intro b
    have h1 : blkPairs b = (b ∩ Y).biUnion (fun u => ((b ∩ Y).erase u).image fun v => (u, v)) := by
      ext ⟨u, v⟩; simp only [blkPairs, mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hv⟩, huv⟩; exact ⟨u, hu, v, ⟨huv.symm, hv⟩, rfl, rfl⟩
      · rintro ⟨u', hu', v', ⟨hvu, hv'⟩, rfl, rfl⟩; exact ⟨⟨hu', hv'⟩, hvu.symm⟩
    rw [h1, card_biUnion]
    · calc ∑ u ∈ b ∩ Y, (((b ∩ Y).erase u).image fun v => (u, v)).card
          = ∑ u ∈ b ∩ Y, ((b ∩ Y).erase u).card := sum_congr rfl fun u _ =>
              card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        _ = ∑ u ∈ b ∩ Y, ((b ∩ Y).card - 1) := sum_congr rfl fun u hu => card_erase_of_mem hu
        _ = (b ∩ Y).card * ((b ∩ Y).card - 1) := by rw [sum_const, smul_eq_mul]
    · intro u₁ _ u₂ _ hne; rw [Function.onFun, disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨_, _, heq⟩ := mem_image.mp hp2
      exact hne (Prod.mk.inj heq).1.symm
  let TF : Space := F.biUnion fun i => ((L3 L).attach.filter fun A => c3 A = i).image Subtype.val
  let EY : Space := (E2 L).filter fun e => e ⊆ Y
  have hTF_sub : TF ⊆ L := by
    intro b hb
    obtain ⟨_, _, hb'⟩ := mem_biUnion.mp hb
    obtain ⟨A, _, rfl⟩ := mem_image.mp hb'
    exact (mem_filter.mp A.2).1
  have hEY_sub : EY ⊆ L := fun e he => (mem_filter.mp (mem_filter.mp he).1).1
  have hdisj_TFE : Disjoint TF EY := by
    rw [disjoint_left]; intro b hb1 hb2
    obtain ⟨_, _, hb'⟩ := mem_biUnion.mp hb1
    obtain ⟨A, _, rfl⟩ := mem_image.mp hb'
    have h3 : 3 ≤ A.1.card := (mem_filter.mp A.2).2
    have h2 : A.1.card = 2 := (mem_filter.mp (mem_filter.mp hb2).1).2
    omega
  have hpw : ((TF ∪ EY : Space) : Set Block).PairwiseDisjoint blkPairs := by
    intro a ha b hb hne; rw [Function.onFun, disjoint_left]; intro p hp1 hp2
    have h1 := mem_filter.mp hp1; have h2 := mem_filter.mp hp2
    have haL : a ∈ L := by rcases mem_union.mp (mem_coe.mp ha) with h | h; exact hTF_sub h; exact hEY_sub h
    have hbL : b ∈ L := by rcases mem_union.mp (mem_coe.mp hb) with h | h; exact hTF_sub h; exact hEY_sub h
    exact hne (pair_eq_block hlin h1.2 haL hbL
      (mem_inter.mp (mem_product.mp h1.1).1).1 (mem_inter.mp (mem_product.mp h1.1).2).1
      (mem_inter.mp (mem_product.mp h2.1).1).1 (mem_inter.mp (mem_product.mp h2.1).2).1)
  have hsub_ord : (TF ∪ EY).biUnion blkPairs ⊆ ordPairs := by
    intro p hp; obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
    have hpb' := mem_filter.mp hpb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (mem_product.mp hpb'.1).1).2,
      (mem_inter.mp (mem_product.mp hpb'.1).2).2⟩, hpb'.2⟩
  have hle := card_le_card hsub_ord
  rw [hord_card, card_biUnion hpw, sum_union hdisj_TFE] at hle
  have hTF_eq : ∑ b ∈ TF, (blkPairs b).card =
      ∑ i ∈ F, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = i),
        (A.1 ∩ Y).card * ((A.1 ∩ Y).card - 1) := by
    have hdisjF : (F : Set (Fin 8)).PairwiseDisjoint
        (fun i => ((L3 L).attach.filter fun A => c3 A = i).image Subtype.val) := by
      intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro b h1 h2
      obtain ⟨A1, hA1, rfl⟩ := mem_image.mp h1
      obtain ⟨A2, hA2, hEq⟩ := mem_image.mp h2
      have hsub : A1 = A2 := Subtype.ext hEq.symm
      exact hij ((mem_filter.mp hA1).2.symm.trans (hsub ▸ (mem_filter.mp hA2).2))
    rw [sum_biUnion hdisjF]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_image (fun A _ B _ h => Subtype.ext h)]
    exact sum_congr rfl fun A _ => hblk_card A.1
  have hEY_eq : ∑ e ∈ EY, (blkPairs e).card = 2 * EY.card := by
    calc ∑ e ∈ EY, (blkPairs e).card
        = ∑ e ∈ EY, (e ∩ Y).card * ((e ∩ Y).card - 1) := sum_congr rfl fun e _ => hblk_card e
      _ = ∑ _e ∈ EY, 2 := sum_congr rfl fun e he => by
            have he' := mem_filter.mp he
            rw [inter_eq_left.mpr he'.2, (mem_filter.mp he'.1).2]
      _ = 2 * EY.card := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [hTF_eq, hEY_eq] at hle
  exact hle

/-- Helper: validity predicate for Pair-8 absorption `M : Fin 8 → Space`. -/
private def IsValid (L : Space) (c3 : ↑(L3 L) → Fin 8) (M : Fin 8 → Space) : Prop :=
  (∀ i, M i ⊆ E2 L) ∧
  (∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
  (∀ i, ∀ e ∈ M i, e ⊆ Uset (L3 L) c3 i)

private lemma deg_Grem_add_sum_M {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) (v : Fin 12) :
    deg (Grem L M) v + ∑ i : Fin 8, deg (M i) v = deg (E2 L) v := by
  have hsub : univ.biUnion M ⊆ E2 L := biUnion_subset.mpr fun i _ => hV.1 i
  rw [← deg_biUnion_eq_sum hV.2.2.1 v]
  exact deg_sdiff_sub hsub v

private lemma exists_min_valid (L : Space) (c3 : ↑(L3 L) → Fin 8) :
    ∃ M : Fin 8 → Space, IsValid L c3 M ∧
      ∀ M' : Fin 8 → Space, IsValid L c3 M' → phi L M ≤ phi L M' := by
  let allM : Finset (Fin 8 → Space) := (Fintype.piFinset fun _ : Fin 8 => (E2 L).powerset).filter
    (fun M => IsValid L c3 M)
  have h0_mem : (fun _ : Fin 8 => (∅ : Space)) ∈ allM := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => mem_powerset.mpr (empty_subset _), ?_⟩
    exact ⟨fun _ => empty_subset _, fun _ _ h => (notMem_empty _ h).elim,
      fun _ _ _ => disjoint_empty_left _, fun _ _ h => (notMem_empty _ h).elim⟩
  obtain ⟨M, hMmem, hMmin⟩ := exists_min_image allM (phi L) ⟨_, h0_mem⟩
  refine ⟨M, (mem_filter.mp hMmem).2, fun M' hV' => hMmin M' ?_⟩
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr (hV'.1 i), hV'⟩

/-- Move 1: Add an unabsorbed edge `{u, v} ∈ Grem L M` into `M c` when `u, v ∈ Uset c` are unmatched in `M c`. -/
private lemma add_edge_valid {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) {c : Fin 8} {u v : Fin 12} (huv : u ≠ v)
    (heG : ({u, v} : Block) ∈ Grem L M)
    (huU : u ∈ Uset (L3 L) c3 c) (hvU : v ∈ Uset (L3 L) c3 c)
    (hu0 : deg (M c) u = 0) (hv0 : deg (M c) v = 0) :
    let M' := Function.update M c (insert ({u, v} : Block) (M c))
    IsValid L c3 M' ∧
    (∀ w : Fin 12, deg (Grem L M') w = deg (Grem L M) w - if w = u ∨ w = v then 1 else 0) := by
  intro M'
  have heE2 : ({u, v} : Block) ∈ E2 L := (mem_sdiff.mp heG).1
  have heNotU : ({u, v} : Block) ∉ univ.biUnion M := (mem_sdiff.mp heG).2
  have huNo : ∀ e ∈ M c, u ∉ e := (deg_matching_eq_zero_iff (hV.2.1 c) u).mp hu0
  have hvNo : ∀ e ∈ M c, v ∉ e := (deg_matching_eq_zero_iff (hV.2.1 c) v).mp hv0
  have hV' : IsValid L c3 M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; by_cases hi : i = c
      · subst hi; simp only [M', Function.update_self]; exact insert_subset heE2 (hV.1 i)
      · simp only [M', Function.update_of_ne hi]; exact hV.1 i
    · intro i e₁ h1 e₂ h2 hne
      by_cases hi : i = c
      · subst hi; simp only [M', Function.update_self, mem_insert] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact absurd rfl hne
        · rw [disjoint_left]; intro w hw1 hw2; simp only [mem_insert, mem_singleton] at hw1
          rcases hw1 with rfl | rfl; exact huNo e₂ h2 hw2; exact hvNo e₂ h2 hw2
        · rw [disjoint_right]; intro w hw2 hw1; simp only [mem_insert, mem_singleton] at hw2
          rcases hw2 with rfl | rfl; exact huNo e₁ h1 hw1; exact hvNo e₁ h1 hw1
        · exact hV.2.1 i e₁ h1 e₂ h2 hne
      · simp only [M', Function.update_of_ne hi] at h1 h2; exact hV.2.1 i e₁ h1 e₂ h2 hne
    · intro i j hij
      by_cases hi : i = c
      · subst hi; simp only [M', Function.update_self, Function.update_of_ne hij.symm, disjoint_insert_left]
        exact ⟨fun h => heNotU (mem_biUnion.mpr ⟨j, mem_univ j, h⟩), hV.2.2.1 i j hij⟩
      · by_cases hj : j = c
        · subst hj; simp only [M', Function.update_of_ne hi, Function.update_self, disjoint_insert_right]
          exact ⟨fun h => heNotU (mem_biUnion.mpr ⟨i, mem_univ i, h⟩), hV.2.2.1 i j hij⟩
        · simp only [M', Function.update_of_ne hi, Function.update_of_ne hj]; exact hV.2.2.1 i j hij
    · intro i e he
      by_cases hi : i = c
      · subst hi; simp only [M', Function.update_self, mem_insert] at he
        rcases he with rfl | he
        · intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
        · exact hV.2.2.2 i e he
      · simp only [M', Function.update_of_ne hi] at he; exact hV.2.2.2 i e he
  have hbi_eq : univ.biUnion M' = insert ({u, v} : Block) (univ.biUnion M) := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hic : i = c
      · subst hic; simp only [M', Function.update_self, mem_insert] at hi
        rcases hi with rfl | hi; exact Or.inl rfl; exact Or.inr ⟨i, hi⟩
      · simp only [M', Function.update_of_ne hic] at hi; exact Or.inr ⟨i, hi⟩
    · rintro (rfl | ⟨i, hi⟩)
      · exact ⟨c, by simp [M']⟩
      · by_cases hic : i = c
        · subst hic; exact ⟨i, by simp [M', hi]⟩
        · exact ⟨i, by simp [M', Function.update_of_ne hic, hi]⟩
  have hG_eq : Grem L M' = (Grem L M).erase ({u, v} : Block) := by
    ext e; simp only [Grem, hbi_eq, mem_sdiff, mem_insert, mem_erase]
    tauto
  refine ⟨hV', fun w => ?_⟩
  rw [hG_eq, deg, inc]
  have hfeq : ((Grem L M).erase ({u, v} : Block)).filter (w ∈ ·) =
      (inc (Grem L M) w).erase ({u, v} : Block) := by
    ext e; simp only [inc, mem_filter, mem_erase]; tauto
  rw [hfeq]
  by_cases hw : w = u ∨ w = v
  · rw [if_pos hw]
    have hmem : ({u, v} : Block) ∈ inc (Grem L M) w := mem_filter.mpr ⟨heG, by rcases hw with rfl | rfl <;> simp⟩
    rw [card_erase_of_mem hmem]; rfl
  · rw [if_neg hw]
    have hnot : ({u, v} : Block) ∉ inc (Grem L M) w := fun h => by
      have hw' := (mem_filter.mp h).2; simp only [mem_insert, mem_singleton] at hw'; exact hw hw'
    rw [erase_eq_of_notMem hnot]; simp [deg]

/-- Move 2: Swap `{y, z} ∈ M c` to `{x, y} ∈ Grem L M` when `x ∈ Uset c` is unmatched in `M c`. -/
private lemma swap_edge_valid {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) {c : Fin 8} {x y z : Fin 12} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (heG : ({x, y} : Block) ∈ Grem L M) (heM : ({y, z} : Block) ∈ M c)
    (hxU : x ∈ Uset (L3 L) c3 c) (hx0 : deg (M c) x = 0) :
    let M' := Function.update M c (insert ({x, y} : Block) ((M c).erase ({y, z} : Block)))
    IsValid L c3 M' ∧
    (∀ w : Fin 12, deg (Grem L M') w =
      if w = x then deg (Grem L M) x - 1
      else if w = z then deg (Grem L M) z + 1
      else deg (Grem L M) w) := by
  intro M'
  have heE2 : ({x, y} : Block) ∈ E2 L := (mem_sdiff.mp heG).1
  have heNotU : ({x, y} : Block) ∉ univ.biUnion M := (mem_sdiff.mp heG).2
  have hezE2 : ({y, z} : Block) ∈ E2 L := hV.1 c heM
  have hxNo : ∀ e ∈ M c, x ∉ e := (deg_matching_eq_zero_iff (hV.2.1 c) x).mp hx0
  have hyNoErase : ∀ e ∈ (M c).erase ({y, z} : Block), y ∉ e := fun e he hye => by
    have he' := mem_erase.mp he
    exact disjoint_left.mp (hV.2.1 c e he'.2 {y, z} heM he'.1) hye (mem_insert_self y {z})
  have hyU : y ∈ Uset (L3 L) c3 c := hV.2.2.2 c {y, z} heM (mem_insert_self y {z})
  have hne_edges : ({x, y} : Block) ≠ {y, z} := fun h => by
    have hxm : x ∈ ({y, z} : Block) := h ▸ mem_insert_self x {y}
    simp only [mem_insert, mem_singleton] at hxm; rcases hxm with h1 | h2; exact hxy h1; exact hxz h2
  have hV' : IsValid L c3 M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; by_cases hi : i = c
      · subst hi; simp only [M', Function.update_self]
        exact insert_subset heE2 ((erase_subset _ _).trans (hV.1 i))
      · simp only [M', Function.update_of_ne hi]; exact hV.1 i
    · intro i e₁ h1 e₂ h2 hne
      by_cases hi : i = c
      · subst hi; simp only [M', Function.update_self, mem_insert] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact absurd rfl hne
        · rw [disjoint_left]; intro w hw1 hw2; simp only [mem_insert, mem_singleton] at hw1
          rcases hw1 with rfl | rfl
          · exact hxNo e₂ (mem_of_mem_erase h2) hw2
          · exact hyNoErase e₂ h2 hw2
        · rw [disjoint_right]; intro w hw2 hw1; simp only [mem_insert, mem_singleton] at hw2
          rcases hw2 with rfl | rfl
          · exact hxNo e₁ (mem_of_mem_erase h1) hw1
          · exact hyNoErase e₁ h1 hw1
        · exact hV.2.1 i e₁ (mem_of_mem_erase h1) e₂ (mem_of_mem_erase h2) hne
      · simp only [M', Function.update_of_ne hi] at h1 h2; exact hV.2.1 i e₁ h1 e₂ h2 hne
    · intro i j hij
      by_cases hi : i = c
      · subst hi; simp only [M', Function.update_self, Function.update_of_ne hij.symm, disjoint_insert_left]
        exact ⟨fun h => heNotU (mem_biUnion.mpr ⟨j, mem_univ j, h⟩),
          (hV.2.2.1 i j hij).mono_left (erase_subset _ _)⟩
      · by_cases hj : j = c
        · subst hj; simp only [M', Function.update_of_ne hi, Function.update_self, disjoint_insert_right]
          exact ⟨fun h => heNotU (mem_biUnion.mpr ⟨i, mem_univ i, h⟩),
            (hV.2.2.1 i j hij).mono_right (erase_subset _ _)⟩
        · simp only [M', Function.update_of_ne hi, Function.update_of_ne hj]; exact hV.2.2.1 i j hij
    · intro i e he
      by_cases hi : i = c
      · subst hi; simp only [M', Function.update_self, mem_insert] at he
        rcases he with rfl | he
        · intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
        · exact hV.2.2.2 i e (mem_of_mem_erase he)
      · simp only [M', Function.update_of_ne hi] at he; exact hV.2.2.2 i e he
  have hbi_eq : univ.biUnion M' = insert ({x, y} : Block) ((univ.biUnion M).erase ({y, z} : Block)) := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_erase]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hic : i = c
      · subst hic; simp only [M', Function.update_self, mem_insert, mem_erase] at hi
        rcases hi with rfl | ⟨hne, hmem⟩; exact Or.inl rfl; exact Or.inr ⟨hne, i, hmem⟩
      · simp only [M', Function.update_of_ne hic] at hi
        refine Or.inr ⟨fun h => disjoint_left.mp (hV.2.2.1 i c hic) hi (h ▸ heM), i, hi⟩
    · rintro (rfl | ⟨hne, i, hi⟩)
      · exact ⟨c, by simp [M']⟩
      · by_cases hic : i = c
        · subst hic; exact ⟨i, by simp [M', hne, hi]⟩
        · exact ⟨i, by simp [M', Function.update_of_ne hic, hi]⟩
  have hG_eq : Grem L M' = insert ({y, z} : Block) ((Grem L M).erase ({x, y} : Block)) := by
    ext e; simp only [Grem, hbi_eq, mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨heE, hnot⟩; push Not at hnot
      by_cases hez : e = {y, z}
      · exact Or.inl hez
      · exact Or.inr ⟨hnot.1, heE, fun h => hnot.2 hez h⟩
    · rintro (rfl | ⟨hne, heE, hnot⟩)
      · refine ⟨hezE2, ?_⟩; push Not; exact ⟨hne_edges.symm, fun h => (h rfl).elim⟩
      · refine ⟨heE, ?_⟩; push Not; exact ⟨hne, fun _ h => hnot h⟩
  have hez_notG : ({y, z} : Block) ∉ (Grem L M).erase ({x, y} : Block) := fun h =>
    (mem_sdiff.mp (mem_of_mem_erase h)).2 (mem_biUnion.mpr ⟨c, mem_univ c, heM⟩)
  refine ⟨hV', fun w => ?_⟩
  rw [hG_eq, deg, inc]
  have hfeq : (insert ({y, z} : Block) ((Grem L M).erase ({x, y} : Block))).filter (w ∈ ·) =
      if w ∈ ({y, z} : Block) then insert ({y, z} : Block) ((inc (Grem L M) w).erase ({x, y} : Block))
      else (inc (Grem L M) w).erase ({x, y} : Block) := by
    ext e
    by_cases hw : w ∈ ({y, z} : Block)
    · simp only [hw, ↓reduceIte, inc, mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h1, h2⟩, hw'⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2, hw'⟩
      · rintro (rfl | ⟨h1, h2, hw'⟩); exact ⟨Or.inl rfl, hw⟩; exact ⟨Or.inr ⟨h1, h2⟩, hw'⟩
    · simp only [hw, ↓reduceIte, inc, mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h1, h2⟩, hw'⟩; exact (hw hw').elim; exact ⟨h1, h2, hw'⟩
      · rintro ⟨h1, h2, hw'⟩; exact ⟨Or.inr ⟨h1, h2⟩, hw'⟩
  rw [hfeq]
  by_cases hwx : w = x
  · subst hwx
    have hnot_yz : w ∉ ({y, z} : Block) := by simp [hxy, hxz]
    rw [if_neg hnot_yz, if_pos rfl]
    exact card_erase_of_mem (mem_filter.mpr ⟨heG, mem_insert_self w {y}⟩)
  · by_cases hwz : w = z
    · subst hwz
      have hmem_yz : w ∈ ({y, w} : Block) := mem_insert_of_mem (mem_singleton_self w)
      have hnot_xy : ({x, y} : Block) ∉ inc (Grem L M) w := fun h => by
        have hm := (mem_filter.mp h).2; simp [hxz.symm, hyz.symm] at hm
      have hnot_in : ({y, w} : Block) ∉ inc (Grem L M) w := fun h =>
        hez_notG (mem_erase.mpr ⟨hne_edges.symm, (mem_filter.mp h).1⟩)
      rw [if_pos hmem_yz, if_neg hwx, if_pos rfl, erase_eq_of_notMem hnot_xy,
        card_insert_of_notMem hnot_in]; rfl
    · rw [if_neg hwx, if_neg hwz]
      by_cases hwy : w = y
      · subst hwy
        have hmem_yz : w ∈ ({w, z} : Block) := mem_insert_self w {z}
        have hmem_xy : ({x, w} : Block) ∈ inc (Grem L M) w := mem_filter.mpr ⟨heG, mem_insert_of_mem (mem_singleton_self w)⟩
        have hnot_in : ({w, z} : Block) ∉ (inc (Grem L M) w).erase ({x, w} : Block) := fun h =>
          hez_notG (mem_erase.mpr ⟨(mem_erase.mp h).1, (mem_filter.mp (mem_erase.mp h).2).1⟩)
        rw [if_pos hmem_yz, card_insert_of_notMem hnot_in, card_erase_of_mem hmem_xy]
        have hpos : 1 ≤ deg (Grem L M) w := card_pos.mpr ⟨{x, w}, hmem_xy⟩
        change deg (Grem L M) w - 1 + 1 = deg (Grem L M) w; omega
      · have hnot_yz : w ∉ ({y, z} : Block) := by simp [hwy, hwz]
        have hnot_xy : ({x, y} : Block) ∉ inc (Grem L M) w := fun h => by
          have hm := (mem_filter.mp h).2; simp [hwx, hwy] at hm
        rw [if_neg hnot_yz, erase_eq_of_notMem hnot_xy]; rfl

set_option maxHeartbeats 1000000 in
/-- Move 3 (Augmenting path of length 3): Replace `{y, w} ∈ M c` with `{x1, y}` and `{x2, w}`
(where `x1, x2 ∈ Uset c` are distinct and unmatched in `M c`, and `{x1, y}, {x2, w} ∈ Grem L M`). -/
private lemma augment_path_valid {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) {c : Fin 8} {x1 x2 y w : Fin 12}
    (hx12 : x1 ≠ x2) (hyw : y ≠ w)
    (hx1y : x1 ≠ y) (hx1w : x1 ≠ w) (hx2y : x2 ≠ y) (hx2w : x2 ≠ w)
    (he1G : ({x1, y} : Block) ∈ Grem L M) (he2G : ({x2, w} : Block) ∈ Grem L M)
    (heM : ({y, w} : Block) ∈ M c)
    (hx1U : x1 ∈ Uset (L3 L) c3 c) (hx2U : x2 ∈ Uset (L3 L) c3 c)
    (hx10 : deg (M c) x1 = 0) (hx20 : deg (M c) x2 = 0) :
    let M' := Function.update M c (insert ({x1, y} : Block) (insert ({x2, w} : Block) ((M c).erase ({y, w} : Block))))
    IsValid L c3 M' ∧
    (∀ v : Fin 12, deg (Grem L M') v = deg (Grem L M) v - if v = x1 ∨ v = x2 then 1 else 0) := by
  intro M'
  have h1E2 : ({x1, y} : Block) ∈ E2 L := (mem_sdiff.mp he1G).1
  have h2E2 : ({x2, w} : Block) ∈ E2 L := (mem_sdiff.mp he2G).1
  have h1NotU : ({x1, y} : Block) ∉ univ.biUnion M := (mem_sdiff.mp he1G).2
  have h2NotU : ({x2, w} : Block) ∉ univ.biUnion M := (mem_sdiff.mp he2G).2
  have hywE2 : ({y, w} : Block) ∈ E2 L := hV.1 c heM
  have hx1No : ∀ e ∈ M c, x1 ∉ e := (deg_matching_eq_zero_iff (hV.2.1 c) x1).mp hx10
  have hx2No : ∀ e ∈ M c, x2 ∉ e := (deg_matching_eq_zero_iff (hV.2.1 c) x2).mp hx20
  have hyNoEr : ∀ e ∈ (M c).erase ({y, w} : Block), y ∉ e := fun e he hye =>
    disjoint_left.mp (hV.2.1 c e (mem_erase.mp he).2 {y, w} heM (mem_erase.mp he).1) hye (mem_insert_self y {w})
  have hwNoEr : ∀ e ∈ (M c).erase ({y, w} : Block), w ∉ e := fun e he hwe =>
    disjoint_left.mp (hV.2.1 c e (mem_erase.mp he).2 {y, w} heM (mem_erase.mp he).1) hwe (mem_insert_of_mem (mem_singleton_self w))
  have hyU : y ∈ Uset (L3 L) c3 c := hV.2.2.2 c {y, w} heM (mem_insert_self y {w})
  have hwU : w ∈ Uset (L3 L) c3 c := hV.2.2.2 c {y, w} heM (mem_insert_of_mem (mem_singleton_self w))
  have hdisj12 : Disjoint ({x1, y} : Block) ({x2, w} : Block) := by
    rw [disjoint_left]; intro z hz1 hz2; simp only [mem_insert, mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · exact hx12 h
    · exact hx1w h
    · exact hx2y h.symm
    · exact hyw h
  have hne1_yw : ({x1, y} : Block) ≠ {y, w} := fun h => by
    have hm : x1 ∈ ({y, w} : Block) := h ▸ mem_insert_self x1 {y}; simp [hx1y, hx1w] at hm
  have hne2_yw : ({x2, w} : Block) ≠ {y, w} := fun h => by
    have hm : x2 ∈ ({y, w} : Block) := h ▸ mem_insert_self x2 {w}; simp [hx2y, hx2w] at hm
  have hne12 : ({x1, y} : Block) ≠ {x2, w} := fun h => by
    have hm : x1 ∈ ({x2, w} : Block) := h ▸ mem_insert_self x1 {y}; simp [hx12, hx1w] at hm
  have hV' : IsValid L c3 M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; by_cases hi : i = c
      · subst hi; simp only [M', Function.update_self]
        exact insert_subset h1E2 (insert_subset h2E2 ((erase_subset _ _).trans (hV.1 i)))
      · simp only [M', Function.update_of_ne hi]; exact hV.1 i
    · intro i e₁ h1 e₂ h2 hne
      by_cases hi : i = c
      · subst hi; simp only [M', Function.update_self, mem_insert] at h1 h2
        rcases h1 with rfl | rfl | h1 <;> rcases h2 with rfl | rfl | h2
        · exact absurd rfl hne
        · exact hdisj12
        · rw [disjoint_left]; intro z hz1 hz2; simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with rfl | rfl; exact hx1No e₂ (mem_of_mem_erase h2) hz2; exact hyNoEr e₂ h2 hz2
        · exact hdisj12.symm
        · exact absurd rfl hne
        · rw [disjoint_left]; intro z hz1 hz2; simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with rfl | rfl; exact hx2No e₂ (mem_of_mem_erase h2) hz2; exact hwNoEr e₂ h2 hz2
        · rw [disjoint_right]; intro z hz2 hz1; simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with rfl | rfl; exact hx1No e₁ (mem_of_mem_erase h1) hz1; exact hyNoEr e₁ h1 hz1
        · rw [disjoint_right]; intro z hz2 hz1; simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with rfl | rfl; exact hx2No e₁ (mem_of_mem_erase h1) hz1; exact hwNoEr e₁ h1 hz1
        · exact hV.2.1 i e₁ (mem_of_mem_erase h1) e₂ (mem_of_mem_erase h2) hne
      · simp only [M', Function.update_of_ne hi] at h1 h2; exact hV.2.1 i e₁ h1 e₂ h2 hne
    · intro i j hij
      by_cases hi : i = c
      · subst hi; simp only [M', Function.update_self, Function.update_of_ne hij.symm, disjoint_insert_left]
        exact ⟨fun h => h1NotU (mem_biUnion.mpr ⟨j, mem_univ j, h⟩),
          fun h => h2NotU (mem_biUnion.mpr ⟨j, mem_univ j, h⟩),
          (hV.2.2.1 i j hij).mono_left (erase_subset _ _)⟩
      · by_cases hj : j = c
        · subst hj; simp only [M', Function.update_of_ne hi, Function.update_self, disjoint_insert_right]
          exact ⟨fun h => h1NotU (mem_biUnion.mpr ⟨i, mem_univ i, h⟩),
            fun h => h2NotU (mem_biUnion.mpr ⟨i, mem_univ i, h⟩),
            (hV.2.2.1 i j hij).mono_right (erase_subset _ _)⟩
        · simp only [M', Function.update_of_ne hi, Function.update_of_ne hj]; exact hV.2.2.1 i j hij
    · intro i e he
      by_cases hi : i = c
      · subst hi; simp only [M', Function.update_self, mem_insert] at he
        rcases he with rfl | rfl | he
        · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        · exact hV.2.2.2 i e (mem_of_mem_erase he)
      · simp only [M', Function.update_of_ne hi] at he; exact hV.2.2.2 i e he
  have hbi_eq : univ.biUnion M' =
      insert ({x1, y} : Block) (insert ({x2, w} : Block) ((univ.biUnion M).erase ({y, w} : Block))) := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_erase]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hic : i = c
      · subst hic; simp only [M', Function.update_self, mem_insert, mem_erase] at hi
        rcases hi with rfl | rfl | ⟨hne, hm⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hne, i, hm⟩)
      · simp only [M', Function.update_of_ne hic] at hi
        exact Or.inr (Or.inr ⟨fun h => disjoint_left.mp (hV.2.2.1 i c hic) hi (h ▸ heM), i, hi⟩)
    · rintro (rfl | rfl | ⟨hne, i, hi⟩)
      · exact ⟨c, by simp [M']⟩
      · exact ⟨c, by simp [M']⟩
      · by_cases hic : i = c
        · subst hic; exact ⟨i, by simp [M', hne, hi]⟩
        · exact ⟨i, by simp [M', Function.update_of_ne hic, hi]⟩
  have hG_eq : Grem L M' =
      insert ({y, w} : Block) (((Grem L M).erase ({x1, y} : Block)).erase ({x2, w} : Block)) := by
    ext e; simp only [Grem, hbi_eq, mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨heE, hnot⟩; push Not at hnot
      by_cases hey : e = {y, w}
      · exact Or.inl hey
      · exact Or.inr ⟨hnot.2.1, hnot.1, heE, fun h => hnot.2.2 hey h⟩
    · rintro (rfl | ⟨h2, h1, heE, hnot⟩)
      · refine ⟨hywE2, ?_⟩; push Not; exact ⟨hne1_yw.symm, hne2_yw.symm, fun h => (h rfl).elim⟩
      · refine ⟨heE, ?_⟩; push Not; exact ⟨h1, h2, fun _ h => hnot h⟩
  have hyw_notG : ({y, w} : Block) ∉ ((Grem L M).erase ({x1, y} : Block)).erase ({x2, w} : Block) := fun h =>
    (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase h))).2 (mem_biUnion.mpr ⟨c, mem_univ c, heM⟩)
  refine ⟨hV', fun v => ?_⟩
  rw [hG_eq, deg, inc]
  have hfeq : (insert ({y, w} : Block) (((Grem L M).erase ({x1, y} : Block)).erase ({x2, w} : Block))).filter (v ∈ ·) =
      if v ∈ ({y, w} : Block) then insert ({y, w} : Block) (((inc (Grem L M) v).erase ({x1, y} : Block)).erase ({x2, w} : Block))
      else ((inc (Grem L M) v).erase ({x1, y} : Block)).erase ({x2, w} : Block) := by
    ext e
    by_cases hv : v ∈ ({y, w} : Block)
    · simp only [hv, ↓reduceIte, inc, mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h1, h2, h3⟩, hv'⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2, h3, hv'⟩
      · rintro (rfl | ⟨h1, h2, h3, hv'⟩); exact ⟨Or.inl rfl, hv⟩; exact ⟨Or.inr ⟨h1, h2, h3⟩, hv'⟩
    · simp only [hv, ↓reduceIte, inc, mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h1, h2, h3⟩, hv'⟩; exact (hv hv').elim; exact ⟨h1, h2, h3, hv'⟩
      · rintro ⟨h1, h2, h3, hv'⟩; exact ⟨Or.inr ⟨h1, h2, h3⟩, hv'⟩
  rw [hfeq]
  by_cases hv1 : v = x1
  · subst hv1
    have hnyw : v ∉ ({y, w} : Block) := by simp [hx1y, hx1w]
    have hn2 : ({x2, w} : Block) ∉ (inc (Grem L M) v).erase ({v, y} : Block) := fun h => by
      have hm := (mem_filter.mp (mem_of_mem_erase h)).2; simp [hx12, hx1w] at hm
    have hm1 : ({v, y} : Block) ∈ inc (Grem L M) v := mem_filter.mpr ⟨he1G, mem_insert_self v {y}⟩
    rw [if_neg hnyw, if_pos (Or.inl rfl), erase_eq_of_notMem hn2, card_erase_of_mem hm1]; rfl
  · by_cases hv2 : v = x2
    · subst hv2
      have hnyw : v ∉ ({y, w} : Block) := by simp [hx2y, hx2w]
      have hn1 : ({x1, y} : Block) ∉ inc (Grem L M) v := fun h => by
        have hm := (mem_filter.mp h).2; simp [hx12.symm, hx2y] at hm
      have hm2 : ({v, w} : Block) ∈ inc (Grem L M) v := mem_filter.mpr ⟨he2G, mem_insert_self v {w}⟩
      rw [if_neg hnyw, if_pos (Or.inr rfl), erase_eq_of_notMem hn1, card_erase_of_mem hm2]; rfl
    · have hv12 : ¬(v = x1 ∨ v = x2) := by tauto
      rw [if_neg hv12]
      by_cases hvy : v = y
      · subst hvy
        have hmyw : v ∈ ({v, w} : Block) := mem_insert_self v {w}
        have hn2 : ({x2, w} : Block) ∉ (inc (Grem L M) v).erase ({x1, v} : Block) := fun h => by
          have hm := (mem_filter.mp (mem_of_mem_erase h)).2; simp [hx2y.symm, hyw] at hm
        have hm1 : ({x1, v} : Block) ∈ inc (Grem L M) v := mem_filter.mpr ⟨he1G, mem_insert_of_mem (mem_singleton_self v)⟩
        have hnot_in : ({v, w} : Block) ∉ (inc (Grem L M) v).erase ({x1, v} : Block) := fun h =>
          hyw_notG (mem_erase.mpr ⟨hne2_yw.symm, mem_erase.mpr ⟨(mem_erase.mp h).1, (mem_filter.mp (mem_erase.mp h).2).1⟩⟩)
        rw [if_pos hmyw, erase_eq_of_notMem hn2, card_insert_of_notMem hnot_in, card_erase_of_mem hm1]
        have hpos : 1 ≤ deg (Grem L M) v := card_pos.mpr ⟨{x1, v}, hm1⟩
        change deg (Grem L M) v - 1 + 1 = deg (Grem L M) v - 0; omega
      · by_cases hvw : v = w
        · subst hvw
          have hmyw : v ∈ ({y, v} : Block) := mem_insert_of_mem (mem_singleton_self v)
          have hn1 : ({x1, y} : Block) ∉ inc (Grem L M) v := fun h => by
            have hm := (mem_filter.mp h).2; simp [hx1w.symm, hyw.symm] at hm
          have hm2 : ({x2, v} : Block) ∈ inc (Grem L M) v := mem_filter.mpr ⟨he2G, mem_insert_of_mem (mem_singleton_self v)⟩
          have hnot_in : ({y, v} : Block) ∉ (inc (Grem L M) v).erase ({x2, v} : Block) := fun h =>
            hyw_notG (mem_erase.mpr ⟨(mem_erase.mp h).1, mem_erase.mpr ⟨hne1_yw.symm, (mem_filter.mp (mem_erase.mp h).2).1⟩⟩)
          rw [if_pos hmyw, erase_eq_of_notMem hn1, card_insert_of_notMem hnot_in, card_erase_of_mem hm2]
          have hpos : 1 ≤ deg (Grem L M) v := card_pos.mpr ⟨{x2, v}, hm2⟩
          change deg (Grem L M) v - 1 + 1 = deg (Grem L M) v - 0; omega
        · have hnyw : v ∉ ({y, w} : Block) := by simp [hvy, hvw]
          have hn1 : ({x1, y} : Block) ∉ inc (Grem L M) v := fun h => by
            have hm := (mem_filter.mp h).2; simp [hv1, hvy] at hm
          have hn2 : ({x2, w} : Block) ∉ inc (Grem L M) v := fun h => by
            have hm := (mem_filter.mp h).2; simp [hv2, hvw] at hm
          rw [if_neg hnyw, erase_eq_of_notMem hn1, erase_eq_of_notMem hn2]; simp [deg]

/-- Optimality consequence of Move 1: no edge `{u, v} ∈ Grem L M` with `4 ≤ deg_{G'} u` can have
a common color `c` where both `u, v ∈ Uset c` are unmatched in `M c`. -/
private lemma no_addable_edge_of_min {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) (hmin : ∀ M', IsValid L c3 M' → phi L M ≤ phi L M')
    {c : Fin 8} {u v : Fin 12} (huv : u ≠ v)
    (heG : ({u, v} : Block) ∈ Grem L M) (hu4 : 4 ≤ deg (Grem L M) u)
    (huU : u ∈ Uset (L3 L) c3 c) (hvU : v ∈ Uset (L3 L) c3 c)
    (hu0 : deg (M c) u = 0) : deg (M c) v ≠ 0 := by
  intro hv0
  obtain ⟨hV', hdeg'⟩ := add_edge_valid hV huv heG huU hvU hu0 hv0
  have hle := hmin _ hV'
  have hstrict : phi L (Function.update M c (insert ({u, v} : Block) (M c))) < phi L M := by
    refine sum_lt_sum (fun w _ => ?_) ⟨u, mem_univ u, ?_⟩
    · rw [hdeg' w]; split_ifs
      · exact Nat.pow_le_pow_left (by omega) 2
      · simp
    · rw [hdeg' u, if_pos (Or.inl rfl)]
      have : (deg (Grem L M) u - 1 - 3) < (deg (Grem L M) u - 3) := by omega
      exact Nat.pow_lt_pow_left this (by omega)
  omega

/-- Optimality consequence of Move 2: if `{x, y} ∈ Grem L M`, `{y, z} ∈ M c`, `x ∈ Uset c`,
`deg (M c) x = 0`, and `4 ≤ deg_{G'} x`, then `deg_{G'} x - 1 ≤ deg_{G'} z`. -/
private lemma swap_partner_deg_ge_of_min {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) (hmin : ∀ M', IsValid L c3 M' → phi L M ≤ phi L M')
    {c : Fin 8} {x y z : Fin 12} (hxy : x ≠ y) (hyz : y ≠ z)
    (heG : ({x, y} : Block) ∈ Grem L M) (heM : ({y, z} : Block) ∈ M c)
    (hx4 : 4 ≤ deg (Grem L M) x) (hxU : x ∈ Uset (L3 L) c3 c) (hx0 : deg (M c) x = 0) :
    deg (Grem L M) x - 1 ≤ deg (Grem L M) z := by
  have hxz : x ≠ z := fun h => by
    subst h
    have := (deg_matching_eq_zero_iff (hV.2.1 c) x).mp hx0 {y, x} heM
    exact this (mem_insert_of_mem (mem_singleton_self x))
  by_contra hlt
  obtain ⟨hV', hdeg'⟩ := swap_edge_valid hV hxy hyz hxz heG heM hxU hx0
  have hle := hmin _ hV'
  let M' := Function.update M c (insert ({x, y} : Block) ((M c).erase ({y, z} : Block)))
  have hsplit : ∀ f : Fin 12 → ℕ,
      ∑ w : Fin 12, f w = f x + f z + ∑ w ∈ (univ.erase x).erase z, f w := by
    intro f
    rw [← add_sum_erase univ f (mem_univ x),
      ← add_sum_erase (univ.erase x) f (mem_erase.mpr ⟨hxz.symm, mem_univ z⟩), add_assoc]
  have hrest : ∑ w ∈ (univ.erase x).erase z, (deg (Grem L M') w - 3) ^ 2 =
      ∑ w ∈ (univ.erase x).erase z, (deg (Grem L M) w - 3) ^ 2 := by
    refine sum_congr rfl fun w hw => ?_
    have hwz : w ≠ z := (mem_erase.mp hw).1
    have hwx : w ≠ x := (mem_erase.mp (mem_erase.mp hw).2).1
    rw [hdeg' w, if_neg hwx, if_neg hwz]
  have hdx' : deg (Grem L M') x = deg (Grem L M) x - 1 := by rw [hdeg' x, if_pos rfl]
  have hdz' : deg (Grem L M') z = deg (Grem L M) z + 1 := by rw [hdeg' z, if_neg hxz.symm, if_pos rfl]
  have hphiM := hsplit (fun w => (deg (Grem L M) w - 3) ^ 2)
  have hphiM' := hsplit (fun w => (deg (Grem L M') w - 3) ^ 2)
  have hdrop : (deg (Grem L M) x - 1 - 3) ^ 2 + (deg (Grem L M) z + 1 - 3) ^ 2 <
      (deg (Grem L M) x - 3) ^ 2 + (deg (Grem L M) z - 3) ^ 2 := by
    set dx := deg (Grem L M) x
    set dz := deg (Grem L M) z
    have hle2 : dz + 2 ≤ dx := by omega
    by_cases hdz3 : dz ≤ 2
    · have h1 : (dz + 1 - 3) ^ 2 = 0 := by
        have h : dz + 1 - 3 = 0 := by omega
        rw [h]; rfl
      have h2 : (dz - 3) ^ 2 = 0 := by
        have h : dz - 3 = 0 := by omega
        rw [h]; rfl
      rw [h1, h2]; exact Nat.pow_lt_pow_left (by omega) (by omega)
    · have ha : dx - 1 - 3 + 1 = dx - 3 := by omega
      have hb : dz + 1 - 3 = (dz - 3) + 1 := by omega
      have hlt' : dz - 3 < dx - 1 - 3 := by omega
      rw [hb, ← ha]; nlinarith
  change phi L M ≤ phi L M' at hle
  unfold phi at hle
  rw [hphiM, hphiM', hrest, hdx', hdz'] at hle
  omega

/-- Optimality consequence of Move 3 (augmenting path). -/
private lemma no_augment_path_of_min {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) (hmin : ∀ M', IsValid L c3 M' → phi L M ≤ phi L M')
    {c : Fin 8} {x1 x2 y w : Fin 12}
    (hx12 : x1 ≠ x2) (hyw : y ≠ w)
    (hx1y : x1 ≠ y) (hx1w : x1 ≠ w) (hx2y : x2 ≠ y) (hx2w : x2 ≠ w)
    (he1G : ({x1, y} : Block) ∈ Grem L M) (he2G : ({x2, w} : Block) ∈ Grem L M)
    (heM : ({y, w} : Block) ∈ M c)
    (hx14 : 4 ≤ deg (Grem L M) x1)
    (hx1U : x1 ∈ Uset (L3 L) c3 c) (hx2U : x2 ∈ Uset (L3 L) c3 c)
    (hx10 : deg (M c) x1 = 0) (hx20 : deg (M c) x2 = 0) : False := by
  obtain ⟨hV', hdeg'⟩ := augment_path_valid hV hx12 hyw hx1y hx1w hx2y hx2w he1G he2G heM hx1U hx2U hx10 hx20
  have hle := hmin _ hV'
  have hstrict : phi L (Function.update M c (insert ({x1, y} : Block) (insert ({x2, w} : Block) ((M c).erase ({y, w} : Block))))) < phi L M := by
    refine sum_lt_sum (fun v _ => ?_) ⟨x1, mem_univ x1, ?_⟩
    · rw [hdeg' v]; split_ifs
      · exact Nat.pow_le_pow_left (by omega) 2
      · simp
    · rw [hdeg' x1, if_pos (Or.inl rfl)]
      exact Nat.pow_lt_pow_left (by omega) (by omega)
  omega

set_option maxHeartbeats 2000000 in
/-- Part 1: At a global minimum `M` of `phi`, every vertex has `deg_{G'}(v) ≤ 4`. -/
private lemma deg_Grem_le_four_of_min {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL3_16 : (L3 L).card = 16)
    (hmin3 : ∀ v : Fin 12, 3 ≤ deg (L3 L) v)
    (hH5_le6 : (H5 L).card ≤ 6)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h2 : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    {M : Fin 8 → Space} (hV : IsValid L c3 M)
    (hmin : ∀ M', IsValid L c3 M' → phi L M ≤ phi L M') :
    ∀ v : Fin 12, deg (Grem L M) v ≤ 4 := by
  intro x
  by_contra hgt
  have hx5_ge : 5 ≤ deg (Grem L M) x := by omega
  have h11x := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 x
  have haddx := deg_Grem_add_sum_M hV x
  have hd3x_ge := hmin3 x
  have hd3x : deg (L3 L) x = 3 := by omega
  have hd2x : deg (E2 L) x = 5 := by omega
  have hgx5 : deg (Grem L M) x = 5 := by omega
  have hMx0 : ∀ i : Fin 8, deg (M i) x = 0 := by
    have hsum0 : ∑ i : Fin 8, deg (M i) x = 0 := by omega
    exact fun i => Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum0)
  set Cfx : Finset (Fin 8) := univ.filter (fun i => x ∈ Uset (L3 L) c3 i)
  have hCfx5 : Cfx.card = 5 := by rw [card_uncovered_colors_eq hc3 x, hd3x]
  set Y : Block := univ.filter (fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M)
  have hY5 : Y.card = 5 := by
    have hbij : Y.card = deg (Grem L M) x := by
      refine card_bij (fun y _ => ({x, y} : Block)) ?_ ?_ ?_
      · intro y hy; exact mem_filter.mpr ⟨(mem_filter.mp hy).2.2, mem_insert_self x {y}⟩
      · intro y1 hy1 y2 hy2 heq
        have h1 := (mem_filter.mp hy1).2.1
        have hm : y1 ∈ ({x, y2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | h; exact (h1 rfl).elim; exact h
      · intro e he
        have he' := mem_filter.mp he
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he'.1).1).2
        obtain ⟨y, hyx, rfl⟩ := pair_card_eq_two_mem he2 he'.2
        exact ⟨y, mem_filter.mpr ⟨mem_univ y, hyx, he'.1⟩, rfl⟩
    omega
  set S4 : Block := ((H5 L).erase x).filter (fun z => 4 ≤ deg (Grem L M) z)
  have hS4_sub : S4 ⊆ (H5 L).erase x := filter_subset _ _
  have hS4_le5 : S4.card ≤ 5 := by
    have hxH : x ∈ H5 L := mem_filter.mpr ⟨mem_univ x, by omega⟩
    calc S4.card ≤ ((H5 L).erase x).card := card_le_card hS4_sub
      _ = (H5 L).card - 1 := card_erase_of_mem hxH
      _ ≤ 5 := by omega
  set Pset := (Cfx ×ˢ Y).filter (fun p => p.2 ∈ Uset (L3 L) c3 p.1)
  set Qset := (Cfx ×ˢ S4).filter (fun q => deg (M q.1) q.2 = 1)
  -- Every (i, y) with i ∈ Cfx and y ∈ Y ∩ Uset i maps injectively to (i, z) with z ∈ S4 and {y, z} ∈ M i!
  have hpartner : ∀ p ∈ Pset,
      ∃ z ∈ S4, z ≠ p.2 ∧ ({p.2, z} : Block) ∈ M p.1 := by
    intro ⟨i, y⟩ hp
    have hp' := mem_filter.mp hp
    have hiC : i ∈ Cfx := (mem_product.mp hp'.1).1
    have hyY : y ∈ Y := (mem_product.mp hp'.1).2
    have hyU : y ∈ Uset (L3 L) c3 i := hp'.2
    have hxU : x ∈ Uset (L3 L) c3 i := (mem_filter.mp hiC).2
    have hyx : y ≠ x := (mem_filter.mp hyY).2.1
    have hxyG : ({x, y} : Block) ∈ Grem L M := (mem_filter.mp hyY).2.2
    have hne0 := no_addable_edge_of_min hV hmin hyx.symm hxyG (by omega) hxU hyU (hMx0 i)
    have h1 := deg_matching_le_one (hV.2.1 i) y
    obtain ⟨e, heM, hye⟩ := (deg_matching_eq_one_iff (hV.2.1 i) y).mp (by omega)
    have he2 : e.card = 2 := (mem_filter.mp (hV.1 i heM)).2
    obtain ⟨z, hzy, rfl⟩ := pair_card_eq_two_mem he2 hye
    have hz4 : 4 ≤ deg (Grem L M) z := by
      have := swap_partner_deg_ge_of_min hV hmin hyx.symm hzy.symm hxyG heM (by omega) hxU (hMx0 i)
      omega
    have hzx : z ≠ x := fun h => by
      subst h
      exact (deg_matching_eq_zero_iff (hV.2.1 i) z).mp (hMx0 i) {y, z} heM (mem_insert_of_mem (mem_singleton_self z))
    have hzH5 : z ∈ H5 L := by
      have h11z := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 z
      have haddz := deg_Grem_add_sum_M hV z
      exact mem_filter.mpr ⟨mem_univ z, by omega⟩
    exact ⟨z, mem_filter.mpr ⟨mem_erase.mpr ⟨hzx, hzH5⟩, hz4⟩, hzy, heM⟩
  choose pf hpfS hpfne hpfM using hpartner
  have hP_le_Q : Pset.card ≤ Qset.card := by
    refine card_le_card_of_injOn
      (fun p => if h : p ∈ Pset then (p.1, pf p h) else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
    · intro p hp
      have hpP : p ∈ Pset := mem_coe.mp hp
      simp only [hpP, dite_true]
      refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hpP).1).1, hpfS p hpP⟩, ?_⟩
      exact (deg_matching_eq_one_iff (hV.2.1 p.1) (pf p hpP)).mpr
        ⟨{p.2, pf p hpP}, hpfM p hpP, mem_insert_of_mem (mem_singleton_self _)⟩
    · intro p1 hp1 p2 hp2 heq
      have h1 : p1 ∈ Pset := mem_coe.mp hp1
      have h2 : p2 ∈ Pset := mem_coe.mp hp2
      simp only [h1, h2, dite_true] at heq
      have hi : p1.1 = p2.1 := (Prod.mk.inj heq).1
      have hz : pf p1 h1 = pf p2 h2 := (Prod.mk.inj heq).2
      have he1 : ({p1.2, pf p1 h1} : Block) ∈ M p1.1 := hpfM p1 h1
      have he2 : ({p2.2, pf p1 h1} : Block) ∈ M p1.1 := hi ▸ hz ▸ hpfM p2 h2
      have heeq : ({p1.2, pf p1 h1} : Block) = {p2.2, pf p1 h1} := by
        by_contra hne
        exact disjoint_left.mp (hV.2.1 p1.1 _ he1 _ he2 hne)
          (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      have hy : p1.2 = p2.2 := by
        have hm : p1.2 ∈ ({p2.2, pf p1 h1} : Block) := heeq ▸ mem_insert_self p1.2 _
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with h | h
        · exact h
        · exact ((hpfne p1 h1) h.symm).elim
      exact Prod.ext hi hy
  have hQ_le_S4 : Qset.card ≤ S4.card := by
    have hQeq : Qset = S4.biUnion (fun z => (Cfx.filter fun i => deg (M i) z = 1).image fun i => (i, z)) := by
      ext ⟨i, z⟩; simp only [Qset, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hz⟩, h1⟩; exact ⟨z, hz, i, ⟨hi, h1⟩, rfl, rfl⟩
      · rintro ⟨z', hz', i', ⟨hi', h1'⟩, rfl, rfl⟩; exact ⟨⟨hi', hz'⟩, h1'⟩
    rw [hQeq, card_biUnion]
    · calc ∑ z ∈ S4, ((Cfx.filter fun i => deg (M i) z = 1).image fun i => (i, z)).card
          = ∑ z ∈ S4, (Cfx.filter fun i => deg (M i) z = 1).card :=
              sum_congr rfl fun z _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        _ ≤ ∑ _z ∈ S4, 1 := sum_le_sum fun z hz => by
              have hz4 : 4 ≤ deg (Grem L M) z := (mem_filter.mp hz).2
              have hd3z : deg (L3 L) z = 3 := by
                have h1 := (mem_filter.mp (mem_erase.mp (mem_filter.mp hz).1).2).2
                have h2 := hmin3 z; omega
              have h11z := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 z
              have haddz := deg_Grem_add_sum_M hV z
              have hsum1 : ∑ i : Fin 8, deg (M i) z ≤ 1 := by omega
              calc (Cfx.filter fun i => deg (M i) z = 1).card
                  = ∑ i ∈ Cfx.filter (fun i => deg (M i) z = 1), deg (M i) z := by
                      rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, smul_eq_mul, mul_one]
                _ ≤ ∑ i : Fin 8, deg (M i) z := sum_le_sum_of_subset (subset_univ _)
                _ ≤ 1 := hsum1
        _ = S4.card := by rw [sum_const, smul_eq_mul, mul_one]
    · intro z1 _ z2 _ hne; rw [Function.onFun, disjoint_left]; intro q h1 h2
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
      exact hne (Prod.mk.inj heq).2.symm
  -- Pair counting on Y gives Pset.card ≥ 5!
  have hP_ge5 : 5 ≤ Pset.card := by
    have hP_sum : Pset.card = ∑ i ∈ Cfx, (Y ∩ Uset (L3 L) c3 i).card := by
      have h1 : Pset = Cfx.biUnion (fun i => (Y ∩ Uset (L3 L) c3 i).image fun y => (i, y)) := by
        ext ⟨i, y⟩; simp only [Pset, mem_filter, mem_product, mem_biUnion, mem_image, mem_inter, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hi, hy⟩, hyU⟩; exact ⟨i, hi, y, ⟨hy, hyU⟩, rfl, rfl⟩
        · rintro ⟨i', hi', y', ⟨hy', hyU'⟩, rfl, rfl⟩; exact ⟨⟨hi', hy'⟩, hyU'⟩
      rw [h1, card_biUnion]
      · exact sum_congr rfl fun i _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
        exact hij (Prod.mk.inj heq).1.symm
    have hY_split : ∀ i : Fin 8, (Y ∩ Uset (L3 L) c3 i).card + (Y ∩ Cset (L3 L) c3 i).card = 5 := by
      intro i
      have hdisj : Disjoint (Y ∩ Uset (L3 L) c3 i) (Y ∩ Cset (L3 L) c3 i) := by
        rw [disjoint_left]; intro y h1 h2
        exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hun : (Y ∩ Uset (L3 L) c3 i) ∪ (Y ∩ Cset (L3 L) c3 i) = Y := by
        ext y; simp only [mem_union, mem_inter, Uset, mem_sdiff, mem_univ, true_and]; tauto
      rw [← card_union_of_disjoint hdisj, hun, hY5]
    have hsum_add : ∑ i ∈ Cfx, (Y ∩ Uset (L3 L) c3 i).card + ∑ i ∈ Cfx, (Y ∩ Cset (L3 L) c3 i).card = 25 := by
      rw [← sum_add_distrib, sum_congr rfl fun i _ => hY_split i, sum_const, smul_eq_mul, hCfx5]
    have h3cov : 3 * ∑ i ∈ Cfx, (Y ∩ Cset (L3 L) c3 i).card ≤
        (∑ i ∈ Cfx, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = i),
          (A.1 ∩ Y).card * ((A.1 ∩ Y).card - 1)) + 40 := by
      calc 3 * ∑ i ∈ Cfx, (Y ∩ Cset (L3 L) c3 i).card
          = ∑ i ∈ Cfx, 3 * (Y ∩ Cset (L3 L) c3 i).card := mul_sum _ _ _
        _ ≤ ∑ i ∈ Cfx, ((∑ A ∈ (L3 L).attach.filter (fun A => c3 A = i),
              (A.1 ∩ Y).card * ((A.1 ∩ Y).card - 1)) + 8) :=
            sum_le_sum fun i _ => color_class_pairs_on_Y hc3 h2 i Y
        _ = (∑ i ∈ Cfx, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = i),
              (A.1 ∩ Y).card * ((A.1 ∩ Y).card - 1)) + 40 := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, hCfx5]
    have hpair_ub := sum_pairs_colors_on_Y_le (c3 := c3) hlin Cfx Y
    rw [hY5] at hpair_ub
    omega
  -- Equality forced: S4.card = 5, (H5 L).card = 6, S4 = (H5 L).erase x!
  have hS4_eq5 : S4.card = 5 := by omega
  have hxH : x ∈ H5 L := mem_filter.mpr ⟨mem_univ x, by omega⟩
  have hH5_6 : (H5 L).card = 6 := by
    have := card_le_card hS4_sub; rw [card_erase_of_mem hxH] at this; omega
  have hS4_eq : S4 = (H5 L).erase x := eq_of_subset_of_card_le hS4_sub (by rw [card_erase_of_mem hxH]; omega)
  -- Every v ∉ H5 L has deg (L3 L) v = 5 (hence deg (E2 L) v = 1)!
  have hall_out5 : ∀ v : Fin 12, v ∉ H5 L → deg (L3 L) v = 5 := by
    have hsum48 := sum_deg_L3_eq_48 hle3 hL3_16
    have hsplit : ∑ v ∈ H5 L, deg (L3 L) v + ∑ v ∈ univ \ H5 L, deg (L3 L) v = 48 := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _), hsum48]
    have hH5_sum : ∑ v ∈ H5 L, deg (L3 L) v = 18 := by
      have hpt : ∀ v ∈ H5 L, deg (L3 L) v = 3 := fun v hv => by
        have h1 := (mem_filter.mp hv).2; have h2 := hmin3 v; omega
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hH5_6]
    have hcomp_card : (univ \ H5 L).card = 6 := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hH5_6]
    intro v hv
    have hv_in : v ∈ univ \ H5 L := mem_sdiff.mpr ⟨mem_univ v, hv⟩
    have hle5 := deg_L3_le_five hsize hlin hcov hle3 v
    by_contra hne5
    have hlt5 : deg (L3 L) v ≤ 4 := by omega
    have hsum_le : ∑ w ∈ univ \ H5 L, deg (L3 L) w ≤ 29 := by
      rw [← add_sum_erase _ _ hv_in]
      have hrest : ∑ w ∈ (univ \ H5 L).erase v, deg (L3 L) w ≤ 25 := by
        calc _ ≤ ∑ _w ∈ (univ \ H5 L).erase v, 5 := sum_le_sum fun w _ => deg_L3_le_five hsize hlin hcov hle3 w
          _ = ((univ \ H5 L).erase v).card * 5 := by rw [sum_const, smul_eq_mul]
          _ = 25 := by rw [card_erase_of_mem hv_in, hcomp_card]
      omega
    omega
  -- Now EVERY y ∈ Y satisfies |Cfx ∩ F(y)| = 0 (contradicting Pset.card ≥ 5)!
  have hP_zero : Pset.card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro ⟨i, y⟩ hp
    have hp' := mem_filter.mp hp
    have hyY : y ∈ Y := (mem_product.mp hp'.1).2
    have hyx : y ≠ x := (mem_filter.mp hyY).2.1
    have hxyG : ({x, y} : Block) ∈ Grem L M := (mem_filter.mp hyY).2.2
    -- Every i' ∈ Cfx with y ∈ Uset i' must have deg (M i') y = 1!
    have hy_in_sum : (Cfx.filter fun i' => y ∈ Uset (L3 L) c3 i').card ≤ ∑ i' : Fin 8, deg (M i') y := by
      calc (Cfx.filter fun i' => y ∈ Uset (L3 L) c3 i').card
          = ∑ _i' ∈ Cfx.filter (fun i' => y ∈ Uset (L3 L) c3 i'), 1 := by simp
        _ = ∑ i' ∈ Cfx.filter (fun i' => y ∈ Uset (L3 L) c3 i'), deg (M i') y := by
              refine sum_congr rfl fun i' hi' => ?_
              have hi'' := mem_filter.mp hi'
              have hp2 : (i', y) ∈ Pset := mem_filter.mpr ⟨mem_product.mpr ⟨hi''.1, hyY⟩, hi''.2⟩
              exact ((deg_matching_eq_one_iff (hV.2.1 i') y).mpr
                ⟨{y, pf (i', y) hp2}, hpfM (i', y) hp2, mem_insert_self y _⟩).symm
        _ ≤ ∑ i' : Fin 8, deg (M i') y := sum_le_sum_of_subset (subset_univ _)
    have h11y := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 y
    have haddy := deg_Grem_add_sum_M hV y
    by_cases hyH : y ∈ H5 L
    · have hyS4 : y ∈ S4 := hS4_eq.symm ▸ mem_erase.mpr ⟨hyx, hyH⟩
      have hy4 : 4 ≤ deg (Grem L M) y := (mem_filter.mp hyS4).2
      have hd3y : deg (L3 L) y = 3 := by have := (mem_filter.mp hyH).2; have := hmin3 y; omega
      -- Meanwhile |Cfx ∩ F(y)| ≥ 5 + 5 - 8 = 2 > 1!
      have hFy5 : (univ.filter fun i' : Fin 8 => y ∈ Uset (L3 L) c3 i').card = 5 := by
        rw [card_uncovered_colors_eq hc3 y, hd3y]
      have hinter_ge2 : 2 ≤ (Cfx ∩ univ.filter (fun i' : Fin 8 => y ∈ Uset (L3 L) c3 i')).card := by
        have hu := card_inter_add_card_union Cfx (univ.filter fun i' : Fin 8 => y ∈ Uset (L3 L) c3 i')
        have hle8 : (Cfx ∪ univ.filter (fun i' : Fin 8 => y ∈ Uset (L3 L) c3 i')).card ≤ 8 :=
          (card_le_univ _).trans_eq (Fintype.card_fin 8)
        omega
      have heqf : Cfx ∩ univ.filter (fun i' : Fin 8 => y ∈ Uset (L3 L) c3 i') =
          Cfx.filter (fun i' => y ∈ Uset (L3 L) c3 i') := by
        ext i'; simp [mem_inter, mem_filter]
      rw [heqf] at hinter_ge2
      omega
    · have hd3y5 : deg (L3 L) y = 5 := hall_out5 y hyH
      have hgy1 : 1 ≤ deg (Grem L M) y := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨hxyG, mem_insert_of_mem (mem_singleton_self y)⟩⟩
      have hpos : 1 ≤ (Cfx.filter fun i' => y ∈ Uset (L3 L) c3 i').card :=
        card_pos.mpr ⟨i, mem_filter.mpr ⟨(mem_product.mp hp'.1).1, hp'.2⟩⟩
      omega
  omega

/-- Standalone pair-counting contradiction on a 5-vertex set `Z = {y1, y2, qA, u1, u2}` inside 4 colors `Acol`. -/
private lemma z5_pair_contradiction {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h2 : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    {M : Fin 8 → Space} (hV : IsValid L c3 M)
    {Acol : Finset (Fin 8)} (hA4 : Acol.card = 4)
    {y1 y2 qA u1 u2 : Fin 12} {c1 c2 : Fin 8}
    (hy12 : y1 ≠ y2) (hy1_qA : y1 ≠ qA) (hy2_qA : y2 ≠ qA)
    (hy1_u1 : y1 ≠ u1) (hy1_u2 : y1 ≠ u2) (hy2_u1 : y2 ≠ u1) (hy2_u2 : y2 ≠ u2)
    (hqA_u1 : qA ≠ u1) (hqA_u2 : qA ≠ u2) (hu12 : u1 ≠ u2)
    (hc1A : c1 ∈ Acol) (hc2A : c2 ∈ Acol) (hc12 : c1 ≠ c2)
    (he1M : ({y1, qA} : Block) ∈ M c1) (he2M : ({y2, qA} : Block) ∈ M c2)
    (hy1_cov : (Acol.filter fun i => y1 ∈ Cset (L3 L) c3 i).card = 3)
    (hy2_cov : (Acol.filter fun i => y2 ∈ Cset (L3 L) c3 i).card = 3)
    (hqA_cov : 2 ≤ (Acol.filter fun i => qA ∈ Cset (L3 L) c3 i).card)
    (hu1_cov : (Acol.filter fun i => u1 ∈ Cset (L3 L) c3 i).card = 4)
    (hu2_cov : (Acol.filter fun i => u2 ∈ Cset (L3 L) c3 i).card = 4) : False := by
  set Z : Block := {y1, y2, qA, u1, u2}
  have hZ5 : Z.card = 5 := by
    rw [card_insert_of_notMem (by simp [hy12, hy1_qA, hy1_u1, hy1_u2]),
      card_insert_of_notMem (by simp [hy2_qA, hy2_u1, hy2_u2]),
      card_insert_of_notMem (by simp [hqA_u1, hqA_u2]), card_pair hu12]
  have hEY_ge2 : 2 ≤ ((E2 L).filter fun e => e ⊆ Z).card := by
    have hne_e : ({y1, qA} : Block) ≠ {y2, qA} := fun h => by
      have hm : y1 ∈ ({y2, qA} : Block) := h ▸ mem_insert_self y1 {qA}
      simp [hy12, hy1_qA] at hm
    have hsub : ({({y1, qA} : Block), {y2, qA}} : Space) ⊆ (E2 L).filter fun e => e ⊆ Z := by
      intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_filter.mpr ⟨hV.1 c1 he1M, fun w hw => by simp only [Z, mem_insert, mem_singleton] at hw ⊢; tauto⟩
      · exact mem_filter.mpr ⟨hV.1 c2 he2M, fun w hw => by simp only [Z, mem_insert, mem_singleton] at hw ⊢; tauto⟩
    exact (card_pair hne_e).symm ▸ card_le_card hsub
  have hpair_ub16 : ∑ i ∈ Acol, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = i),
      (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1) ≤ 16 := by
    have h := sum_pairs_colors_on_Y_le (c3 := c3) hlin Acol Z
    rw [hZ5] at h; omega
  have hsum_inc : 16 ≤ ∑ i ∈ Acol, (Z ∩ Cset (L3 L) c3 i).card := by
    have hswap : ∑ i ∈ Acol, (Z ∩ Cset (L3 L) c3 i).card =
        ∑ v ∈ Z, (Acol.filter fun i => v ∈ Cset (L3 L) c3 i).card := by
      calc ∑ i ∈ Acol, (Z ∩ Cset (L3 L) c3 i).card
          = ∑ i ∈ Acol, ∑ v ∈ Z, (if v ∈ Cset (L3 L) c3 i then 1 else 0) :=
              sum_congr rfl fun i _ => by rw [← card_filter]; rfl
        _ = ∑ v ∈ Z, ∑ i ∈ Acol, (if v ∈ Cset (L3 L) c3 i then 1 else 0) := sum_comm
        _ = ∑ v ∈ Z, (Acol.filter fun i => v ∈ Cset (L3 L) c3 i).card :=
              sum_congr rfl fun v _ => by rw [card_filter]
    rw [hswap, sum_insert (by simp [hy12, hy1_qA, hy1_u1, hy1_u2]),
      sum_insert (by simp [hy2_qA, hy2_u1, hy2_u2]),
      sum_insert (by simp [hqA_u1, hqA_u2]), sum_pair hu12,
      hy1_cov, hy2_cov, hu1_cov, hu2_cov]
    omega
  have hm_c1 : (Z ∩ Cset (L3 L) c3 c1).card ≤ 3 := by
    have hsub : Z ∩ Cset (L3 L) c3 c1 ⊆ (Z.erase y1).erase qA := by
      intro w hw; have hw' := mem_inter.mp hw
      refine mem_erase.mpr ⟨fun h => (mem_sdiff.mp (hV.2.2.2 c1 {y1, qA} he1M (mem_insert_of_mem (mem_singleton_self qA)))).2 (h ▸ hw'.2),
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (hV.2.2.2 c1 {y1, qA} he1M (mem_insert_self y1 {qA}))).2 (h ▸ hw'.2), hw'.1⟩⟩
    calc (Z ∩ Cset (L3 L) c3 c1).card ≤ ((Z.erase y1).erase qA).card := card_le_card hsub
      _ = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hy1_qA.symm, by simp [Z]⟩),
                      card_erase_of_mem (by simp [Z]), hZ5]
  have hm_c2 : (Z ∩ Cset (L3 L) c3 c2).card ≤ 3 := by
    have hsub : Z ∩ Cset (L3 L) c3 c2 ⊆ (Z.erase y2).erase qA := by
      intro w hw; have hw' := mem_inter.mp hw
      refine mem_erase.mpr ⟨fun h => (mem_sdiff.mp (hV.2.2.2 c2 {y2, qA} he2M (mem_insert_of_mem (mem_singleton_self qA)))).2 (h ▸ hw'.2),
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (hV.2.2.2 c2 {y2, qA} he2M (mem_insert_self y2 {qA}))).2 (h ▸ hw'.2), hw'.1⟩⟩
    calc (Z ∩ Cset (L3 L) c3 c2).card ≤ ((Z.erase y2).erase qA).card := card_le_card hsub
      _ = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hy2_qA.symm, by simp [Z]⟩),
                      card_erase_of_mem (by simp [Z]), hZ5]
  have hrest_card : ((Acol.erase c1).erase c2).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, hc2A⟩), card_erase_of_mem hc1A, hA4]
  obtain ⟨c3', c4', hc34, hrest_eq⟩ := card_eq_two.mp hrest_card
  have hAcol_eq : Acol = {c1, c2, c3', c4'} := by
    have h1 : insert c2 ((Acol.erase c1).erase c2) = Acol.erase c1 :=
      insert_erase (mem_erase.mpr ⟨hc12.symm, hc2A⟩)
    have h2 : insert c1 (Acol.erase c1) = Acol := insert_erase hc1A
    rw [← h2, ← h1, hrest_eq]
  have hc1_3 : c1 ≠ c3' := fun h => (mem_erase.mp (mem_erase.mp (hrest_eq.symm ▸ mem_insert_self c3' {c4'})).2).1 h.symm
  have hc1_4 : c1 ≠ c4' := fun h => (mem_erase.mp (mem_erase.mp (hrest_eq.symm ▸ mem_insert_of_mem (mem_singleton_self c4'))).2).1 h.symm
  have hc2_3 : c2 ≠ c3' := fun h => (mem_erase.mp (hrest_eq.symm ▸ mem_insert_self c3' {c4'})).1 h.symm
  have hc2_4 : c2 ≠ c4' := fun h => (mem_erase.mp (hrest_eq.symm ▸ mem_insert_of_mem (mem_singleton_self c4'))).1 h.symm
  rw [hAcol_eq, sum_insert (by simp [hc12, hc1_3, hc1_4]),
    sum_insert (by simp [hc2_3, hc2_4]), sum_pair hc34] at hsum_inc hpair_ub16
  have hm_c3 : (Z ∩ Cset (L3 L) c3 c3').card ≤ 5 := (card_le_card inter_subset_left).trans_eq hZ5
  have hm_c4 : (Z ∩ Cset (L3 L) c3 c4').card ≤ 5 := (card_le_card inter_subset_left).trans_eq hZ5
  have hm1_eq : (Z ∩ Cset (L3 L) c3 c1).card = 3 := by omega
  have hm2_eq : (Z ∩ Cset (L3 L) c3 c2).card = 3 := by omega
  have hm3_eq : (Z ∩ Cset (L3 L) c3 c3').card = 5 := by omega
  have hm4_eq : (Z ∩ Cset (L3 L) c3 c4').card = 5 := by omega
  have hpair_ge : ∀ i : Fin 8,
      ((Z ∩ Cset (L3 L) c3 i).card = 3 → 2 ≤ ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = i), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1)) ∧
      ((Z ∩ Cset (L3 L) c3 i).card = 5 → 8 ≤ ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = i), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1)) := by
    intro i
    obtain ⟨A, B, hAB, hFi⟩ := card_eq_two.mp (h2 i)
    have hdisjAB : Disjoint A.1 B.1 := by
      rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; intro hint
      exact hc3 A B hAB hint ((mem_filter.mp (hFi.symm ▸ mem_insert_self A {B})).2.trans
        (mem_filter.mp (hFi.symm ▸ mem_insert_of_mem (mem_singleton_self B))).2.symm)
    have hCeq : Cset (L3 L) c3 i = A.1 ∪ B.1 := by
      rw [Cset, hFi]; ext x; simp
    have hinter_eq : (Z ∩ Cset (L3 L) c3 i).card = (A.1 ∩ Z).card + (B.1 ∩ Z).card := by
      rw [hCeq, inter_union_distrib_left, card_union_of_disjoint
        (hdisjAB.mono inter_subset_right inter_subset_right), inter_comm Z A.1, inter_comm Z B.1]
    have ha3 : (A.1 ∩ Z).card ≤ 3 := (card_le_card inter_subset_left).trans_eq (card_eq_three_of_mem_L3 hle3 A.2)
    have hb3 : (B.1 ∩ Z).card ≤ 3 := (card_le_card inter_subset_left).trans_eq (card_eq_three_of_mem_L3 hle3 B.2)
    rw [hinter_eq, hFi, sum_pair hAB]
    set a := (A.1 ∩ Z).card; set b := (B.1 ∩ Z).card
    constructor <;> (intro h; interval_cases a <;> interval_cases b <;> omega)
  have hp1 := (hpair_ge c1).1 hm1_eq
  have hp2 := (hpair_ge c2).1 hm2_eq
  have hp3 := (hpair_ge c3').2 hm3_eq
  have hp4 := (hpair_ge c4').2 hm4_eq
  omega

set_option maxHeartbeats 1500000 in
/-- Part 2: At a global minimum `M` of `phi` (with `∀ v, deg_{G'}(v) ≤ 4`), the tight set
`T = {v : deg_{G'}(v) = 4}` satisfies Fournier's acyclicity condition. -/
private lemma forest_tight_of_min {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL3_16 : (L3 L).card = 16)
    (hmin3 : ∀ v : Fin 12, 3 ≤ deg (L3 L) v)
    (hH5_le6 : (H5 L).card ≤ 6)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h2 : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    {M : Fin 8 → Space} (hV : IsValid L c3 M)
    (hmin : ∀ M', IsValid L c3 M' → phi L M ≤ phi L M')
    (_hdeg4 : ∀ v : Fin 12, deg (Grem L M) v ≤ 4) :
    ∀ B : Block, B ⊆ univ.filter (fun v => deg (Grem L M) v = 4) → B.Nonempty →
      ∃ x ∈ B, ((Grem L M).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  by_contra hno
  push Not at hno
  have hBdeg : ∀ x ∈ B, 2 ≤ ((Grem L M).filter fun e => x ∈ e ∧ e ⊆ B).card := fun x hx => hno x hx
  -- Helper: free colors of a vertex v
  let Cfree : Fin 12 → Finset (Fin 8) := fun v =>
    univ.filter fun i => v ∈ Uset (L3 L) c3 i ∧ deg (M i) v = 0
  have hB_props : ∀ v ∈ B, deg (Grem L M) v = 4 ∧ deg (L3 L) v = 3 ∧ deg (E2 L) v = 5 ∧
      (∑ i : Fin 8, deg (M i) v = 1) ∧ (Cfree v).card = 4 := by
    intro v hvB
    have hg4 : deg (Grem L M) v = 4 := (mem_filter.mp (hBT hvB)).2
    have h11 := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
    have hadd := deg_Grem_add_sum_M hV v
    have hm3 := hmin3 v
    have hd3 : deg (L3 L) v = 3 := by omega
    have hd2 : deg (E2 L) v = 5 := by omega
    have hh1 : ∑ i : Fin 8, deg (M i) v = 1 := by omega
    have hCf4 : (Cfree v).card = 4 := by
      have hU5 : (univ.filter fun i : Fin 8 => v ∈ Uset (L3 L) c3 i).card = 5 := by
        rw [card_uncovered_colors_eq hc3 v, hd3]
      have hM1 : (univ.filter fun i : Fin 8 => deg (M i) v = 1).card = 1 := by
        have hsum : ∑ i : Fin 8, deg (M i) v = (univ.filter fun i : Fin 8 => deg (M i) v = 1).card := by
          rw [card_filter]
          refine sum_congr rfl fun i _ => ?_
          have := deg_matching_le_one (hV.2.1 i) v
          by_cases h1 : deg (M i) v = 1
          · simp [h1]
          · simp [h1]; omega
        omega
      have hsubM : (univ.filter fun i : Fin 8 => deg (M i) v = 1) ⊆
          (univ.filter fun i : Fin 8 => v ∈ Uset (L3 L) c3 i) := by
        intro i hi
        obtain ⟨e, heM, hve⟩ := (deg_matching_eq_one_iff (hV.2.1 i) v).mp (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨mem_univ i, hV.2.2.2 i e heM hve⟩
      have hCeq : Cfree v = (univ.filter fun i : Fin 8 => v ∈ Uset (L3 L) c3 i) \
          (univ.filter fun i : Fin 8 => deg (M i) v = 1) := by
        ext i; simp only [Cfree, mem_filter, mem_sdiff, mem_univ, true_and]
        have := deg_matching_le_one (hV.2.1 i) v
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [hCeq, card_sdiff_of_subset hsubM, hU5, hM1]
    exact ⟨hg4, hd3, hd2, hh1, hCf4⟩
  -- For any edge {u, v} ∈ Grem L M with u, v ∈ B: Cfree u and Cfree v are complementary 4-subsets of Fin 8!
  have hB_edge_comp : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ({u, v} : Block) ∈ Grem L M →
      Cfree v = univ \ Cfree u := by
    intro u huB v hvB huv heG
    have hdisj : Disjoint (Cfree u) (Cfree v) := by
      rw [disjoint_left]; intro i hiu hiv
      have hu' := (mem_filter.mp hiu).2; have hv' := (mem_filter.mp hiv).2
      have hne := no_addable_edge_of_min hV hmin huv heG (by rw [(hB_props u huB).1]) hu'.1 hv'.1 hu'.2
      exact hne hv'.2
    have hsub : Cfree v ⊆ univ \ Cfree u := fun i hi => mem_sdiff.mpr ⟨mem_univ i, disjoint_right.mp hdisj hi⟩
    have hcard : (univ \ Cfree u).card = 4 := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, (hB_props u huB).2.2.2.2]
    exact eq_of_subset_of_card_le hsub (by rw [hcard, (hB_props v hvB).2.2.2.2])
  -- Pick x₀ ∈ B and split B into B_A and B_B!
  obtain ⟨x₀, hx₀B⟩ := hBne
  set Acol : Finset (Fin 8) := Cfree x₀
  set Bcol : Finset (Fin 8) := univ \ Acol
  have hA4 : Acol.card = 4 := (hB_props x₀ hx₀B).2.2.2.2
  have hB4 : Bcol.card = 4 := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hA4]
  have hBcol_compl : univ \ Bcol = Acol := by
    ext i; simp only [Bcol, mem_sdiff, mem_univ, true_and, not_not]
  set BA : Block := B.filter (fun v => Cfree v = Acol)
  set BB : Block := B.filter (fun v => Cfree v = Bcol)
  have hdisj_AB : Disjoint BA BB := by
    rw [disjoint_left]; intro v hvA hvB
    have h1 := (mem_filter.mp hvA).2; have h2 := (mem_filter.mp hvB).2
    have heq : Acol = Bcol := h1.symm.trans h2
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < Acol.card)
    exact (mem_sdiff.mp (heq ▸ hi)).2 hi
  have hBA_sub_H5 : BA ⊆ H5 L := fun v hv => mem_filter.mpr ⟨mem_univ v, by rw [(hB_props v (mem_filter.mp hv).1).2.1]⟩
  have hBB_sub_H5 : BB ⊆ H5 L := fun v hv => mem_filter.mpr ⟨mem_univ v, by rw [(hB_props v (mem_filter.mp hv).1).2.1]⟩
  -- Every vertex of BA has ≥ 2 neighbors in BB in Grem L M, and vice versa!
  have hBA_nbrs : ∀ x ∈ BA, 2 ≤ (BB.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).card := by
    intro x hxA
    have hxB : x ∈ B := (mem_filter.mp hxA).1
    have hxC : Cfree x = Acol := (mem_filter.mp hxA).2
    have h2e := hBdeg x hxB
    have hbij : ((Grem L M).filter fun e => x ∈ e ∧ e ⊆ B).card ≤
        (BB.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).card := by
      have hsub : ((Grem L M).filter fun e => x ∈ e ∧ e ⊆ B) ⊆
          (BB.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).image (fun y => ({x, y} : Block)) := by
        intro e he
        have he' := mem_filter.mp he
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he'.1).1).2
        obtain ⟨y, hyx, rfl⟩ := pair_card_eq_two_mem he2 he'.2.1
        have hyB : y ∈ B := he'.2.2 (mem_insert_of_mem (mem_singleton_self y))
        have hyC : Cfree y = Bcol := by rw [hB_edge_comp x hxB y hyB hyx.symm he'.1, hxC]
        exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hyB, hyC⟩, hyx, he'.1⟩, rfl⟩
      exact (card_le_card hsub).trans card_image_le
    omega
  have hBB_nbrs : ∀ y ∈ BB, 2 ≤ (BA.filter fun x => x ≠ y ∧ ({y, x} : Block) ∈ Grem L M).card := by
    intro y hyB_m
    have hyB : y ∈ B := (mem_filter.mp hyB_m).1
    have hyC : Cfree y = Bcol := (mem_filter.mp hyB_m).2
    have h2e := hBdeg y hyB
    have hbij : ((Grem L M).filter fun e => y ∈ e ∧ e ⊆ B).card ≤
        (BA.filter fun x => x ≠ y ∧ ({y, x} : Block) ∈ Grem L M).card := by
      have hsub : ((Grem L M).filter fun e => y ∈ e ∧ e ⊆ B) ⊆
          (BA.filter fun x => x ≠ y ∧ ({y, x} : Block) ∈ Grem L M).image (fun x => ({y, x} : Block)) := by
        intro e he
        have he' := mem_filter.mp he
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he'.1).1).2
        obtain ⟨x, hxy, rfl⟩ := pair_card_eq_two_mem he2 he'.2.1
        have hxB : x ∈ B := he'.2.2 (mem_insert_of_mem (mem_singleton_self x))
        have hxC : Cfree x = Acol := by rw [hB_edge_comp y hyB x hxB hxy.symm he'.1, hyC, hBcol_compl]
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨hxB, hxC⟩, hxy, he'.1⟩, rfl⟩
      exact (card_le_card hsub).trans card_image_le
    omega
  have hx₀A : x₀ ∈ BA := mem_filter.mpr ⟨hx₀B, rfl⟩
  have hBB_ge2 : 2 ≤ BB.card := (hBA_nbrs x₀ hx₀A).trans (card_le_card (filter_subset _ _))
  obtain ⟨y₀, hy₀B⟩ := card_pos.mp (by omega : 0 < BB.card)
  have hBA_ge2 : 2 ≤ BA.card := (hBB_nbrs y₀ hy₀B).trans (card_le_card (filter_subset _ _))
  -- Define R' = {q ∈ H5 \ (BA ∪ BB) : 3 ≤ deg (Grem L M) q}
  set R : Block := H5 L \ (BA ∪ BB)
  set R3 : Block := R.filter (fun q => 3 ≤ deg (Grem L M) q)
  -- For EVERY v ∈ BA ∪ BB, its UNIQUE matched edge e_v = {v, p_v} ∈ M (c_v) has p_v ∈ R3!
  have hmatch_into_R3 : ∀ v ∈ BA ∪ BB,
      ∃ (c : Fin 8) (q : Fin 12), q ∈ R3 ∧ q ≠ v ∧ ({v, q} : Block) ∈ M c ∧
        (v ∈ BA → c ∈ Bcol) ∧ (v ∈ BB → c ∈ Acol) := by
    intro v hvAB
    have hvB : v ∈ B := by rcases mem_union.mp hvAB with h | h <;> exact (mem_filter.mp h).1
    have hh1 := (hB_props v hvB).2.2.2.1
    have hex_c : ∃ c : Fin 8, deg (M c) v = 1 := by
      by_contra hno_c; push Not at hno_c
      have h0 : ∑ i : Fin 8, deg (M i) v = 0 := sum_eq_zero fun i _ => by
        have hle1 := deg_matching_le_one (hV.2.1 i) v; have hne := hno_c i; omega
      omega
    obtain ⟨c, hc1⟩ := hex_c
    obtain ⟨e, heM, hve⟩ := (deg_matching_eq_one_iff (hV.2.1 c) v).mp hc1
    have he2 : e.card = 2 := (mem_filter.mp (hV.1 c heM)).2
    obtain ⟨q, hqv, rfl⟩ := pair_card_eq_two_mem he2 hve
    have hv_not_Cf : c ∉ Cfree v := fun hc => by
      have := (mem_filter.mp hc).2.2; omega
    have hc_sideA : v ∈ BA → c ∈ Bcol := fun hvA => by
      have hcA : c ∉ Acol := (mem_filter.mp hvA).2 ▸ hv_not_Cf
      exact mem_sdiff.mpr ⟨mem_univ c, hcA⟩
    have hc_sideB : v ∈ BB → c ∈ Acol := fun hvBm => by
      have hcB : c ∉ Bcol := (mem_filter.mp hvBm).2 ▸ hv_not_Cf
      exact hBcol_compl ▸ mem_sdiff.mpr ⟨mem_univ c, hcB⟩
    -- Prove q ∈ R3 by splitting on v ∈ BA vs v ∈ BB!
    have hq_in_R3 : q ∈ R3 := by
      rcases mem_union.mp hvAB with hvA | hvBm
      · have hcBcol : c ∈ Bcol := hc_sideA hvA
        -- Pick a neighbor y1 ∈ BB of v in Grem L M; y1 is free in c ∈ Bcol!
        obtain ⟨y1, hy1f⟩ := card_pos.mp (by have := hBA_nbrs v hvA; omega : 0 < (BB.filter fun y => y ≠ v ∧ ({v, y} : Block) ∈ Grem L M).card)
        have hy1BB : y1 ∈ BB := (mem_filter.mp hy1f).1
        have hy1v : y1 ≠ v := (mem_filter.mp hy1f).2.1
        have he1G : ({y1, v} : Block) ∈ Grem L M := by rw [pair_comm]; exact (mem_filter.mp hy1f).2.2
        have hy1Cf : c ∈ Cfree y1 := (mem_filter.mp hy1BB).2.symm ▸ hcBcol
        have hq3 : 3 ≤ deg (Grem L M) q := by
          have := swap_partner_deg_ge_of_min hV hmin hy1v hqv.symm he1G heM
            (by rw [(hB_props y1 (mem_filter.mp hy1BB).1).1]) (mem_filter.mp hy1Cf).2.1 (mem_filter.mp hy1Cf).2.2
          rw [(hB_props y1 (mem_filter.mp hy1BB).1).1] at this; omega
        have hqH5 : q ∈ H5 L := by
          have h11q := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 q
          have haddq := deg_Grem_add_sum_M hV q
          have hmq1 : 1 ≤ ∑ i : Fin 8, deg (M i) q := by
            calc 1 = deg (M c) q := ((deg_matching_eq_one_iff (hV.2.1 c) q).mpr ⟨{v, q}, heM, mem_insert_of_mem (mem_singleton_self q)⟩).symm
              _ ≤ ∑ i : Fin 8, deg (M i) q := single_le_sum (f := fun i : Fin 8 => deg (M i) q) (fun _ _ => Nat.zero_le _) (mem_univ c)
          exact mem_filter.mpr ⟨mem_univ q, by omega⟩
        have hqNotBB : q ∉ BB := fun hqBB => by
          have hqCf : c ∈ Cfree q := (mem_filter.mp hqBB).2.symm ▸ hcBcol
          have hq0 := (mem_filter.mp hqCf).2.2
          exact (deg_matching_eq_zero_iff (hV.2.1 c) q).mp hq0 {v, q} heM (mem_insert_of_mem (mem_singleton_self q))
        have hqNotBA : q ∉ BA := fun hqBA => by
          -- Augmenting path: y1 ∈ BB adj v, pick y2 ∈ BB \ {y1} adj q!
          have h2q := hBA_nbrs q hqBA
          have hpos2 : 0 < ((BB.filter fun y => y ≠ q ∧ ({q, y} : Block) ∈ Grem L M).erase y1).card := by
            have := pred_card_le_card_erase (s := BB.filter fun y => y ≠ q ∧ ({q, y} : Block) ∈ Grem L M) (a := y1)
            omega
          obtain ⟨y2, hy2e⟩ := card_pos.mp hpos2
          have hy21 : y2 ≠ y1 := (mem_erase.mp hy2e).1
          have hy2f := mem_filter.mp (mem_erase.mp hy2e).2
          have hy2BB : y2 ∈ BB := hy2f.1
          have hy2q : y2 ≠ q := hy2f.2.1
          have he2G : ({y2, q} : Block) ∈ Grem L M := by rw [pair_comm]; exact hy2f.2.2
          have hy2Cf : c ∈ Cfree y2 := (mem_filter.mp hy2BB).2.symm ▸ hcBcol
          have hy1q : y1 ≠ q := fun h => disjoint_left.mp hdisj_AB hqBA (h ▸ hy1BB)
          have hy2v : y2 ≠ v := fun h => disjoint_left.mp hdisj_AB hvA (h ▸ hy2BB)
          exact no_augment_path_of_min hV hmin hy21.symm hqv.symm hy1v hy1q hy2v hy2q
            he1G he2G heM (by rw [(hB_props y1 (mem_filter.mp hy1BB).1).1])
            (mem_filter.mp hy1Cf).2.1 (mem_filter.mp hy2Cf).2.1
            (mem_filter.mp hy1Cf).2.2 (mem_filter.mp hy2Cf).2.2
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hqH5, by simp [hqNotBA, hqNotBB]⟩, hq3⟩
      · have hcAcol : c ∈ Acol := hc_sideB hvBm
        obtain ⟨x1, hx1f⟩ := card_pos.mp (by have := hBB_nbrs v hvBm; omega : 0 < (BA.filter fun x => x ≠ v ∧ ({v, x} : Block) ∈ Grem L M).card)
        have hx1BA : x1 ∈ BA := (mem_filter.mp hx1f).1
        have hx1v : x1 ≠ v := (mem_filter.mp hx1f).2.1
        have he1G : ({x1, v} : Block) ∈ Grem L M := by rw [pair_comm]; exact (mem_filter.mp hx1f).2.2
        have hx1Cf : c ∈ Cfree x1 := (mem_filter.mp hx1BA).2.symm ▸ hcAcol
        have hq3 : 3 ≤ deg (Grem L M) q := by
          have := swap_partner_deg_ge_of_min hV hmin hx1v hqv.symm he1G heM
            (by rw [(hB_props x1 (mem_filter.mp hx1BA).1).1]) (mem_filter.mp hx1Cf).2.1 (mem_filter.mp hx1Cf).2.2
          rw [(hB_props x1 (mem_filter.mp hx1BA).1).1] at this; omega
        have hqH5 : q ∈ H5 L := by
          have h11q := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 q
          have haddq := deg_Grem_add_sum_M hV q
          have hmq1 : 1 ≤ ∑ i : Fin 8, deg (M i) q := by
            calc 1 = deg (M c) q := ((deg_matching_eq_one_iff (hV.2.1 c) q).mpr ⟨{v, q}, heM, mem_insert_of_mem (mem_singleton_self q)⟩).symm
              _ ≤ ∑ i : Fin 8, deg (M i) q := single_le_sum (f := fun i : Fin 8 => deg (M i) q) (fun _ _ => Nat.zero_le _) (mem_univ c)
          exact mem_filter.mpr ⟨mem_univ q, by omega⟩
        have hqNotBA : q ∉ BA := fun hqBA => by
          have hqCf : c ∈ Cfree q := (mem_filter.mp hqBA).2.symm ▸ hcAcol
          have hq0 := (mem_filter.mp hqCf).2.2
          exact (deg_matching_eq_zero_iff (hV.2.1 c) q).mp hq0 {v, q} heM (mem_insert_of_mem (mem_singleton_self q))
        have hqNotBB : q ∉ BB := fun hqBB => by
          have h2q := hBB_nbrs q hqBB
          have hpos2 : 0 < ((BA.filter fun x => x ≠ q ∧ ({q, x} : Block) ∈ Grem L M).erase x1).card := by
            have := pred_card_le_card_erase (s := BA.filter fun x => x ≠ q ∧ ({q, x} : Block) ∈ Grem L M) (a := x1)
            omega
          obtain ⟨x2, hx2e⟩ := card_pos.mp hpos2
          have hx21 : x2 ≠ x1 := (mem_erase.mp hx2e).1
          have hx2f := mem_filter.mp (mem_erase.mp hx2e).2
          have hx2BA : x2 ∈ BA := hx2f.1
          have hx2q : x2 ≠ q := hx2f.2.1
          have he2G : ({x2, q} : Block) ∈ Grem L M := by rw [pair_comm]; exact hx2f.2.2
          have hx2Cf : c ∈ Cfree x2 := (mem_filter.mp hx2BA).2.symm ▸ hcAcol
          have hx1q : x1 ≠ q := fun h => disjoint_left.mp hdisj_AB hx1BA (h ▸ hqBB)
          have hx2v : x2 ≠ v := fun h => disjoint_left.mp hdisj_AB hx2BA (h ▸ hvBm)
          exact no_augment_path_of_min hV hmin hx21.symm hqv.symm hx1v hx1q hx2v hx2q
            he1G he2G heM (by rw [(hB_props x1 (mem_filter.mp hx1BA).1).1])
            (mem_filter.mp hx1Cf).2.1 (mem_filter.mp hx2Cf).2.1
            (mem_filter.mp hx1Cf).2.2 (mem_filter.mp hx2Cf).2.2
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hqH5, by simp [hqNotBA, hqNotBB]⟩, hq3⟩
    exact ⟨c, q, hq_in_R3, hqv, heM, hc_sideA, hc_sideB⟩
  choose mc mq hmqR3 hmqne hmqM hmcA hmcB using hmatch_into_R3
  -- Count matched edges from BA ∪ BB into R3: |BA ∪ BB| ≤ ∑_{q ∈ R3} h(q) ≤ 2 * |R3| ≤ 2 * (6 - |BA ∪ BB|)!
  have hAB_le_sumR3 : (BA ∪ BB).card ≤ ∑ q ∈ R3, ∑ i : Fin 8, deg (M i) q := by
    let EAB : Space := (BA ∪ BB).attach.image (fun v => ({v.1, mq v.1 v.2} : Block))
    have hEAB_card : EAB.card = (BA ∪ BB).card := by
      rw [card_image_of_injective]
      · exact card_attach
      · intro v1 v2 heq
        have heq' : ({v1.1, mq v1.1 v1.2} : Block) = {v2.1, mq v2.1 v2.2} := heq
        have hv1_in : v1.1 ∈ ({v2.1, mq v2.1 v2.2} : Block) := heq' ▸ mem_insert_self v1.1 _
        simp only [mem_insert, mem_singleton] at hv1_in
        rcases hv1_in with h | h
        · exact Subtype.ext h
        · exfalso; exact (mem_sdiff.mp (mem_filter.mp (hmqR3 v2.1 v2.2)).1).2 (h ▸ v1.2)
    have hEAB_sub : EAB ⊆ R3.biUnion (fun q => inc (univ.biUnion M) q) := by
      intro e he
      obtain ⟨v, _, rfl⟩ := mem_image.mp he
      exact mem_biUnion.mpr ⟨mq v.1 v.2, hmqR3 v.1 v.2,
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨mc v.1 v.2, mem_univ _, hmqM v.1 v.2⟩, mem_insert_of_mem (mem_singleton_self _)⟩⟩
    calc (BA ∪ BB).card = EAB.card := hEAB_card.symm
      _ ≤ (R3.biUnion (fun q => inc (univ.biUnion M) q)).card := card_le_card hEAB_sub
      _ ≤ ∑ q ∈ R3, deg (univ.biUnion M) q := card_biUnion_le
      _ = ∑ q ∈ R3, ∑ i : Fin 8, deg (M i) q := sum_congr rfl fun q _ => deg_biUnion_eq_sum hV.2.2.1 q
  have hq_h_le2 : ∀ q ∈ R3, ∑ i : Fin 8, deg (M i) q ≤ 2 := fun q hq => by
    have hqH5 := (mem_sdiff.mp (mem_filter.mp hq).1).1
    have hq3 := (mem_filter.mp hq).2
    have hd3q : deg (L3 L) q = 3 := by have := (mem_filter.mp hqH5).2; have := hmin3 q; omega
    have h11q := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 q
    have haddq := deg_Grem_add_sum_M hV q
    omega
  have hAB_sub_H5 : BA ∪ BB ⊆ H5 L := union_subset hBA_sub_H5 hBB_sub_H5
  have hR_card : R.card + (BA ∪ BB).card = (H5 L).card := card_sdiff_add_card_eq_card hAB_sub_H5
  have hR3_le_R : R3.card ≤ R.card := card_le_card (filter_subset _ _)
  have hAB_card : (BA ∪ BB).card = BA.card + BB.card := card_union_of_disjoint hdisj_AB
  have hsumR3_le : ∑ q ∈ R3, ∑ i : Fin 8, deg (M i) q ≤ 2 * R3.card := by
    calc _ ≤ ∑ _q ∈ R3, 2 := sum_le_sum hq_h_le2
      _ = 2 * R3.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- Forces |BA| = 2, |BB| = 2, |R3| = 2, |R| = 2, |H5| = 6, R3 = R!
  have hBA2 : BA.card = 2 := by omega
  have hBB2 : BB.card = 2 := by omega
  have hR2 : R.card = 2 := by omega
  have hR3_2 : R3.card = 2 := by omega
  have hH5_6 : (H5 L).card = 6 := by omega
  have hR3_eq_R : R3 = R := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hq_h_eq2 : ∀ q ∈ R, ∑ i : Fin 8, deg (M i) q = 2 ∧ deg (Grem L M) q = 3 := by
    have hsum_eq4 : ∑ q ∈ R3, ∑ i : Fin 8, deg (M i) q = 4 := by omega
    intro q hq
    have hqR3 : q ∈ R3 := hR3_eq_R.symm ▸ hq
    have hle2 := hq_h_le2 q hqR3
    have hh2 : ∑ i : Fin 8, deg (M i) q = 2 := by
      by_contra hne2
      have hsum_lt : ∑ w ∈ R3, ∑ i : Fin 8, deg (M i) w ≤ 3 := by
        rw [← add_sum_erase _ _ hqR3]
        have hrest : ∑ w ∈ R3.erase q, ∑ i : Fin 8, deg (M i) w ≤ 2 := by
          calc _ ≤ ∑ _w ∈ R3.erase q, 2 := sum_le_sum fun w hw => hq_h_le2 w (mem_of_mem_erase hw)
            _ = (R3.erase q).card * 2 := by rw [sum_const, smul_eq_mul]
            _ = 2 := by rw [card_erase_of_mem hqR3, hR3_2]
        omega
      omega
    have hqH5 := (mem_sdiff.mp hq).1
    have hd3q : deg (L3 L) q = 3 := by have := (mem_filter.mp hqH5).2; have := hmin3 q; omega
    have h11q := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 q
    have haddq := deg_Grem_add_sum_M hV q
    exact ⟨hh2, by omega⟩
  -- Moreover, ALL matched edges incident to R are the 4 edges {v, mq v} from BA ∪ BB!
  have hM_at_R : ∀ q ∈ R, ∀ i : Fin 8, ∀ e ∈ M i, q ∈ e →
      ∃ (v : Fin 12) (hv : v ∈ BA ∪ BB), e = {v, q} ∧ i = mc v hv ∧ q = mq v hv := by
    -- The 4 edges EAB all lie in R.biUnion (fun q => inc (univ.biUnion M) q), which has card ≤ ∑_{q ∈ R} 2 = 4!
    let EAB : Space := (BA ∪ BB).attach.image (fun v => ({v.1, mq v.1 v.2} : Block))
    have hEAB_card : EAB.card = 4 := by
      rw [card_image_of_injective _ (fun v1 v2 heq => by
        have heq' : ({v1.1, mq v1.1 v1.2} : Block) = {v2.1, mq v2.1 v2.2} := heq
        have hv1_in : v1.1 ∈ ({v2.1, mq v2.1 v2.2} : Block) := heq' ▸ mem_insert_self v1.1 _
        simp only [mem_insert, mem_singleton] at hv1_in
        rcases hv1_in with h | h; exact Subtype.ext h
        exact ((mem_sdiff.mp (mem_filter.mp (hmqR3 v2.1 v2.2)).1).2 (h ▸ v1.2)).elim), card_attach]; omega
    let MR : Space := R.biUnion (fun q => inc (univ.biUnion M) q)
    have hEAB_sub_MR : EAB ⊆ MR := fun e he => by
      obtain ⟨v, _, rfl⟩ := mem_image.mp he
      exact mem_biUnion.mpr ⟨mq v.1 v.2, hR3_eq_R ▸ hmqR3 v.1 v.2,
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨mc v.1 v.2, mem_univ _, hmqM v.1 v.2⟩, mem_insert_of_mem (mem_singleton_self _)⟩⟩
    have hMR_le4 : MR.card ≤ 4 := by
      calc MR.card ≤ ∑ q ∈ R, deg (univ.biUnion M) q := card_biUnion_le
        _ = ∑ q ∈ R, ∑ i : Fin 8, deg (M i) q := sum_congr rfl fun q _ => deg_biUnion_eq_sum hV.2.2.1 q
        _ = ∑ _q ∈ R, 2 := sum_congr rfl fun q hq => (hq_h_eq2 q hq).1
        _ = 4 := by rw [sum_const, smul_eq_mul, hR2]
    have hEq : EAB = MR := eq_of_subset_of_card_le hEAB_sub_MR (by omega)
    intro q hq i e heM hqe
    have heMR : e ∈ MR := mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, heM⟩, hqe⟩⟩
    rw [← hEq] at heMR
    obtain ⟨v, _, rfl⟩ := mem_image.mp heMR
    have hq_eq : q = mq v.1 v.2 := by
      simp only [mem_insert, mem_singleton] at hqe
      rcases hqe with rfl | h
      · exact ((mem_sdiff.mp hq).2 v.2).elim
      · exact h
    have hi_eq : i = mc v.1 v.2 := by
      by_contra hne
      exact disjoint_left.mp (hV.2.2.1 i (mc v.1 v.2) hne) heM (hmqM v.1 v.2)
    exact ⟨v.1, v.2, by rw [hq_eq], hi_eq, hq_eq⟩
  -- Every u ∉ H5 L has deg (L3 L) u = 5 and deg (E2 L) u = 1!
  set V5 : Block := univ \ H5 L
  have hV5_card : V5.card = 6 := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hH5_6]
  have hall_V5 : ∀ u ∈ V5, deg (L3 L) u = 5 ∧ deg (E2 L) u = 1 := by
    have hsum48 := sum_deg_L3_eq_48 hle3 hL3_16
    have hsplit : ∑ v ∈ H5 L, deg (L3 L) v + ∑ v ∈ V5, deg (L3 L) v = 48 := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _), hsum48]
    have hH5_sum : ∑ v ∈ H5 L, deg (L3 L) v = 18 := by
      have hpt : ∀ v ∈ H5 L, deg (L3 L) v = 3 := fun v hv => by have := (mem_filter.mp hv).2; have := hmin3 v; omega
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hH5_6]
    intro u hu
    have hle5 := deg_L3_le_five hsize hlin hcov hle3 u
    have hd3u5 : deg (L3 L) u = 5 := by
      by_contra hne5
      have hlt5 : deg (L3 L) u ≤ 4 := by omega
      have hsum_le : ∑ w ∈ V5, deg (L3 L) w ≤ 29 := by
        rw [← add_sum_erase _ _ hu]
        have hrest : ∑ w ∈ V5.erase u, deg (L3 L) w ≤ 25 := by
          calc _ ≤ ∑ _w ∈ V5.erase u, 5 := sum_le_sum fun w _ => deg_L3_le_five hsize hlin hcov hle3 w
            _ = (V5.erase u).card * 5 := by rw [sum_const, smul_eq_mul]
            _ = 25 := by rw [card_erase_of_mem hu, hV5_card]
        omega
      omega
    have h11u := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 u
    exact ⟨hd3u5, by omega⟩
  -- Decompose R = {q1, q2} and count a_q = # matched edges of q in Acol (to BB), b_q = # in Bcol (to BA)!
  let aM (q : Fin 12) : ℕ := (Acol.filter fun i => deg (M i) q = 1).card
  let bM (q : Fin 12) : ℕ := (Bcol.filter fun i => deg (M i) q = 1).card
  have hab_sum : ∀ q ∈ R, aM q + bM q = 2 := by
    intro q hq
    have hdisj : Disjoint (Acol.filter fun i => deg (M i) q = 1) (Bcol.filter fun i => deg (M i) q = 1) :=
      disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _)
    have hun : (Acol.filter fun i => deg (M i) q = 1) ∪ (Bcol.filter fun i => deg (M i) q = 1) =
        univ.filter (fun i : Fin 8 => deg (M i) q = 1) := by
      ext i; simp only [Bcol, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    have htot : (univ.filter fun i : Fin 8 => deg (M i) q = 1).card = 2 := by
      have hsum := (hq_h_eq2 q hq).1
      rw [card_filter]
      have hpt : ∀ i : Fin 8, (if deg (M i) q = 1 then 1 else 0) = deg (M i) q := fun i => by
        have := deg_matching_le_one (hV.2.1 i) q
        by_cases h : deg (M i) q = 1
        · simp [h]
        · simp [h]; omega
      rw [sum_congr rfl fun i _ => hpt i]; exact hsum
    rw [← card_union_of_disjoint hdisj, hun, htot]
  -- Key lemma on q ∈ R: if q has a G'-edge to BA, then q is covered in all unmatched colors of Acol (4 - aM q),
  -- and symmetrically for BB (4 - bM q)!
  have hq_covA : ∀ q ∈ R, (∃ x ∈ BA, ({x, q} : Block) ∈ Grem L M) →
      4 - aM q ≤ (Acol.filter fun i => q ∈ Cset (L3 L) c3 i).card := by
    intro q hq ⟨x, hxA, hxqG⟩
    have hsub : Acol.filter (fun i => deg (M i) q = 0) ⊆ Acol.filter (fun i => q ∈ Cset (L3 L) c3 i) := by
      intro i hi; have hi' := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi'.1, ?_⟩
      by_contra hnotC
      have hqU : q ∈ Uset (L3 L) c3 i := mem_sdiff.mpr ⟨mem_univ q, hnotC⟩
      have hxCf : i ∈ Cfree x := (mem_filter.mp hxA).2.symm ▸ hi'.1
      have hxq : x ≠ q := fun h => (mem_sdiff.mp hq).2 (mem_union_left BB (h ▸ hxA))
      exact no_addable_edge_of_min hV hmin hxq hxqG (by rw [(hB_props x (mem_filter.mp hxA).1).1])
        (mem_filter.mp hxCf).2.1 hqU (mem_filter.mp hxCf).2.2 hi'.2
    have hsplit := card_filter_add_card_filter_not (s := Acol) (p := fun i => deg (M i) q = 1)
    have h0eq : Acol.filter (fun i => ¬ deg (M i) q = 1) = Acol.filter (fun i => deg (M i) q = 0) := by
      ext i; simp only [mem_filter]; have := deg_matching_le_one (hV.2.1 i) q
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [h0eq, hA4] at hsplit
    have hsplit' : aM q + (Acol.filter fun i => deg (M i) q = 0).card = 4 := hsplit
    have hle := card_le_card hsub
    omega
  have hq_covB : ∀ q ∈ R, (∃ y ∈ BB, ({y, q} : Block) ∈ Grem L M) →
      4 - bM q ≤ (Bcol.filter fun i => q ∈ Cset (L3 L) c3 i).card := by
    intro q hq ⟨y, hyB, hyqG⟩
    have hsub : Bcol.filter (fun i => deg (M i) q = 0) ⊆ Bcol.filter (fun i => q ∈ Cset (L3 L) c3 i) := by
      intro i hi; have hi' := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi'.1, ?_⟩
      by_contra hnotC
      have hqU : q ∈ Uset (L3 L) c3 i := mem_sdiff.mpr ⟨mem_univ q, hnotC⟩
      have hyCf : i ∈ Cfree y := (mem_filter.mp hyB).2.symm ▸ hi'.1
      have hyq : y ≠ q := fun h => (mem_sdiff.mp hq).2 (mem_union_right BA (h ▸ hyB))
      exact no_addable_edge_of_min hV hmin hyq hyqG (by rw [(hB_props y (mem_filter.mp hyB).1).1])
        (mem_filter.mp hyCf).2.1 hqU (mem_filter.mp hyCf).2.2 hi'.2
    have hsplit := card_filter_add_card_filter_not (s := Bcol) (p := fun i => deg (M i) q = 1)
    have h0eq : Bcol.filter (fun i => ¬ deg (M i) q = 1) = Bcol.filter (fun i => deg (M i) q = 0) := by
      ext i; simp only [mem_filter]; have := deg_matching_le_one (hV.2.1 i) q
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [h0eq, hB4] at hsplit
    have hsplit' : bM q + (Bcol.filter fun i => deg (M i) q = 0).card = 4 := hsplit
    have hle := card_le_card hsub
    omega
  have hq_not_both : ∀ q ∈ R, ¬ ((∃ x ∈ BA, ({x, q} : Block) ∈ Grem L M) ∧ (∃ y ∈ BB, ({y, q} : Block) ∈ Grem L M)) := by
    intro q hq ⟨hAex, hBex⟩
    have h1 := hq_covA q hq hAex
    have h2 := hq_covB q hq hBex
    have hdisj : Disjoint (Acol.filter fun i => q ∈ Cset (L3 L) c3 i) (Bcol.filter fun i => q ∈ Cset (L3 L) c3 i) :=
      disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _)
    have hun : (Acol.filter fun i => q ∈ Cset (L3 L) c3 i) ∪ (Bcol.filter fun i => q ∈ Cset (L3 L) c3 i) =
        univ.filter (fun i : Fin 8 => q ∈ Cset (L3 L) c3 i) := by
      ext i; simp only [Bcol, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    have h3 : (univ.filter fun i : Fin 8 => q ∈ Cset (L3 L) c3 i).card = 3 := by
      rw [card_covered_colors_eq_deg hc3 q]
      have := (mem_filter.mp (mem_sdiff.mp hq).1).2; have := hmin3 q; omega
    have hsum := hab_sum q hq
    rw [← hun, card_union_of_disjoint hdisj] at h3
    omega
  -- Count G'-edges between R and BA, between R and BB, and inside R!
  set eRBA := (Grem L M).filter fun e => (e ∩ R).Nonempty ∧ (e ∩ BA).Nonempty
  set eRBB := (Grem L M).filter fun e => (e ∩ R).Nonempty ∧ (e ∩ BB).Nonempty
  set eRR := (Grem L M).filter fun e => e ⊆ R
  set eBAV5 := (Grem L M).filter fun e => (e ∩ BA).Nonempty ∧ (e ∩ V5).Nonempty
  set eBBV5 := (Grem L M).filter fun e => (e ∩ BB).Nonempty ∧ (e ∩ V5).Nonempty
  set eRV5 := (Grem L M).filter fun e => (e ∩ R).Nonempty ∧ (e ∩ V5).Nonempty
  set eBABB := (Grem L M).filter fun e => (e ∩ BA).Nonempty ∧ (e ∩ BB).Nonempty
  -- Helper: no G'-edge inside BA or inside BB!
  have hno_in_BA : ∀ e ∈ Grem L M, ¬ (e ⊆ BA) := fun e he hsub => by
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_sdiff.mp he).1).2
    have huA := hsub (mem_insert_self u {v}); have hvA := hsub (mem_insert_of_mem (mem_singleton_self v))
    have hc := hB_edge_comp u (mem_filter.mp huA).1 v (mem_filter.mp hvA).1 huv he
    rw [(mem_filter.mp huA).2, (mem_filter.mp hvA).2] at hc
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < Acol.card)
    exact (mem_sdiff.mp (hc ▸ hi)).2 hi
  have hno_in_BB : ∀ e ∈ Grem L M, ¬ (e ⊆ BB) := fun e he hsub => by
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_sdiff.mp he).1).2
    have huB := hsub (mem_insert_self u {v}); have hvB := hsub (mem_insert_of_mem (mem_singleton_self v))
    have hc := hB_edge_comp u (mem_filter.mp huB).1 v (mem_filter.mp hvB).1 huv he
    rw [(mem_filter.mp huB).2, (mem_filter.mp hvB).2, hBcol_compl] at hc
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < Bcol.card)
    exact (mem_sdiff.mp hi).2 (hc ▸ hi)
  -- Partition Fin 12 into BA, BB, R, V5!
  have hpart12 : ∀ w : Fin 12, w ∈ BA ∨ w ∈ BB ∨ w ∈ R ∨ w ∈ V5 := fun w => by
    by_cases hH : w ∈ H5 L
    · by_cases hA : w ∈ BA
      · exact Or.inl hA
      · by_cases hB : w ∈ BB
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inl (mem_sdiff.mpr ⟨hH, by simp [hA, hB]⟩)))
    · exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_univ w, hH⟩)))
  -- Helper: count incident G'-edges of a subset X when no G'-edge lies inside X
  have hsum_deg_BA : 8 = eBABB.card + eRBA.card + eBAV5.card := by
    have hsum8 : ∑ x ∈ BA, deg (Grem L M) x = 8 := by
      rw [sum_congr rfl fun x hx => (hB_props x (mem_filter.mp hx).1).1, sum_const, smul_eq_mul, hBA2]
    have hcard_eq : ∑ x ∈ BA, deg (Grem L M) x = ((Grem L M).filter fun e => (e ∩ BA).Nonempty).card := by
      have h1 : ((Grem L M).filter fun e => (e ∩ BA).Nonempty) = BA.biUnion (fun x => inc (Grem L M) x) := by
        ext e; simp only [inc, mem_filter, mem_biUnion, Finset.Nonempty, mem_inter]
        constructor
        · rintro ⟨h1, x, hx1, hx2⟩; exact ⟨x, hx2, h1, hx1⟩
        · rintro ⟨x, hx2, h1, hx1⟩; exact ⟨h1, x, hx1, hx2⟩
      rw [h1, card_biUnion]
      · rfl
      · intro x1 hx1 x2 hx2 hne; rw [Function.onFun, disjoint_left]; intro e he1 he2
        have heG := (mem_filter.mp he1).1
        have he2c : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heG).1).2
        have hsub : ({x1, x2} : Block) ⊆ e := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
          exact (mem_filter.mp he1).2; exact (mem_filter.mp he2).2
        have heq : e = {x1, x2} := (eq_of_subset_of_card_le hsub (by rw [card_pair hne, he2c])).symm
        exact hno_in_BA e heG (heq ▸ fun w hw => by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption)
    have hun : (eBABB ∪ eRBA) ∪ eBAV5 = (Grem L M).filter fun e => (e ∩ BA).Nonempty := by
      ext e; simp only [eBABB, eRBA, eBAV5, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, h1, _⟩ | ⟨h, _, h2⟩) | ⟨h, h1, _⟩) <;> exact ⟨h, by assumption⟩
      · rintro ⟨heG, ⟨x, hx⟩⟩
        have hx' := mem_inter.mp hx
        obtain ⟨y, hyx, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (mem_sdiff.mp heG).1).2 hx'.1
        rcases hpart12 y with hyA | hyB | hyR | hyV
        · exfalso; exact hno_in_BA {x, y} heG (fun w hw => by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact hx'.2; exact hyA)
        · exact Or.inl (Or.inl ⟨heG, ⟨x, hx⟩, ⟨y, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self y), hyB⟩⟩⟩)
        · exact Or.inl (Or.inr ⟨heG, ⟨y, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self y), hyR⟩⟩, ⟨x, hx⟩⟩)
        · exact Or.inr ⟨heG, ⟨x, hx⟩, ⟨y, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self y), hyV⟩⟩⟩
    have hd1 : Disjoint eBABB eRBA := by
      rw [disjoint_left]; intro e h1 h2
      have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
      obtain ⟨x, hx⟩ := h1'.2.1; obtain ⟨y, hy⟩ := h1'.2.2; obtain ⟨z, hz⟩ := h2'.2.1
      have hxe := (mem_inter.mp hx).1; have hye := (mem_inter.mp hy).1; have hze := (mem_inter.mp hz).1
      have hxy : x ≠ y := fun h => disjoint_left.mp hdisj_AB (mem_inter.mp hx).2 (h ▸ (mem_inter.mp hy).2)
      have hxz : x ≠ z := fun h => (mem_sdiff.mp (mem_inter.mp hz).2).2 (mem_union_left BB (h ▸ (mem_inter.mp hx).2))
      have hyz : y ≠ z := fun h => (mem_sdiff.mp (mem_inter.mp hz).2).2 (mem_union_right BA (h ▸ (mem_inter.mp hy).2))
      have h3 : ({x, y, z} : Block) ⊆ e := fun w hw => by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption
      have h3c : ({x, y, z} : Block).card = 3 := by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
      have h2c : e.card = 2 := (mem_filter.mp (mem_sdiff.mp h1'.1).1).2
      have := card_le_card h3; omega
    have hd2 : Disjoint (eBABB ∪ eRBA) eBAV5 := by
      rw [disjoint_left]; intro e h1 h2
      have h2' := mem_filter.mp h2
      obtain ⟨x, hx⟩ := h2'.2.1; obtain ⟨v, hv⟩ := h2'.2.2
      have hxv : x ≠ v := fun h => (mem_sdiff.mp (mem_inter.mp hv).2).2 (hBA_sub_H5 (h ▸ (mem_inter.mp hx).2))
      have h2c : e.card = 2 := (mem_filter.mp (mem_sdiff.mp h2'.1).1).2
      have heq : e = {x, v} := (eq_of_subset_of_card_le (fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact (mem_inter.mp hx).1; exact (mem_inter.mp hv).1)
        (by rw [card_pair hxv, h2c])).symm
      rcases mem_union.mp h1 with h1a | h1b
      · obtain ⟨y, hy⟩ := (mem_filter.mp h1a).2.2
        have hye := (mem_inter.mp hy).1; rw [heq, mem_insert, mem_singleton] at hye
        rcases hye with rfl | rfl
        · exact disjoint_left.mp hdisj_AB (mem_inter.mp hx).2 (mem_inter.mp hy).2
        · exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (hBB_sub_H5 (mem_inter.mp hy).2)
      · obtain ⟨q, hq⟩ := (mem_filter.mp h1b).2.1
        have hqe := (mem_inter.mp hq).1; rw [heq, mem_insert, mem_singleton] at hqe
        rcases hqe with rfl | rfl
        · exact (mem_sdiff.mp (mem_inter.mp hq).2).2 (mem_union_left BB (mem_inter.mp hx).2)
        · exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (mem_sdiff.mp (mem_inter.mp hq).2).1
    rw [← hsum8, hcard_eq, ← hun, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hsum_deg_BB : 8 = eBABB.card + eRBB.card + eBBV5.card := by
    have hsum8 : ∑ y ∈ BB, deg (Grem L M) y = 8 := by
      rw [sum_congr rfl fun y hy => (hB_props y (mem_filter.mp hy).1).1, sum_const, smul_eq_mul, hBB2]
    have hcard_eq : ∑ y ∈ BB, deg (Grem L M) y = ((Grem L M).filter fun e => (e ∩ BB).Nonempty).card := by
      have h1 : ((Grem L M).filter fun e => (e ∩ BB).Nonempty) = BB.biUnion (fun y => inc (Grem L M) y) := by
        ext e; simp only [inc, mem_filter, mem_biUnion, Finset.Nonempty, mem_inter]
        constructor
        · rintro ⟨h1, y, hy1, hy2⟩; exact ⟨y, hy2, h1, hy1⟩
        · rintro ⟨y, hy2, h1, hy1⟩; exact ⟨h1, y, hy1, hy2⟩
      rw [h1, card_biUnion]
      · rfl
      · intro y1 hy1 y2 hy2 hne; rw [Function.onFun, disjoint_left]; intro e he1 he2
        have heG := (mem_filter.mp he1).1
        have he2c : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heG).1).2
        have hsub : ({y1, y2} : Block) ⊆ e := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
          exact (mem_filter.mp he1).2; exact (mem_filter.mp he2).2
        have heq : e = {y1, y2} := (eq_of_subset_of_card_le hsub (by rw [card_pair hne, he2c])).symm
        exact hno_in_BB e heG (heq ▸ fun w hw => by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption)
    have hun : (eBABB ∪ eRBB) ∪ eBBV5 = (Grem L M).filter fun e => (e ∩ BB).Nonempty := by
      ext e; simp only [eBABB, eRBB, eBBV5, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, _, h2⟩ | ⟨h, _, h2⟩) | ⟨h, h1, _⟩) <;> exact ⟨h, by assumption⟩
      · rintro ⟨heG, ⟨y, hy⟩⟩
        have hy' := mem_inter.mp hy
        obtain ⟨x, hxy, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (mem_sdiff.mp heG).1).2 hy'.1
        rcases hpart12 x with hxA | hxB | hxR | hxV
        · exact Or.inl (Or.inl ⟨heG, ⟨x, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self x), hxA⟩⟩, ⟨y, hy⟩⟩)
        · exfalso; exact hno_in_BB {y, x} heG (fun w hw => by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact hy'.2; exact hxB)
        · exact Or.inl (Or.inr ⟨heG, ⟨x, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self x), hxR⟩⟩, ⟨y, hy⟩⟩)
        · exact Or.inr ⟨heG, ⟨y, hy⟩, ⟨x, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self x), hxV⟩⟩⟩
    have hd1 : Disjoint eBABB eRBB := by
      rw [disjoint_left]; intro e h1 h2
      have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
      obtain ⟨x, hx⟩ := h1'.2.1; obtain ⟨y, hy⟩ := h1'.2.2; obtain ⟨z, hz⟩ := h2'.2.1
      have hxy : x ≠ y := fun h => disjoint_left.mp hdisj_AB (mem_inter.mp hx).2 (h ▸ (mem_inter.mp hy).2)
      have hxz : x ≠ z := fun h => (mem_sdiff.mp (mem_inter.mp hz).2).2 (mem_union_left BB (h ▸ (mem_inter.mp hx).2))
      have hyz : y ≠ z := fun h => (mem_sdiff.mp (mem_inter.mp hz).2).2 (mem_union_right BA (h ▸ (mem_inter.mp hy).2))
      have h3 : ({x, y, z} : Block) ⊆ e := fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
        exact (mem_inter.mp hx).1; exact (mem_inter.mp hy).1; exact (mem_inter.mp hz).1
      have h3c : ({x, y, z} : Block).card = 3 := by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
      have h2c : e.card = 2 := (mem_filter.mp (mem_sdiff.mp h1'.1).1).2
      have := card_le_card h3; omega
    have hd2 : Disjoint (eBABB ∪ eRBB) eBBV5 := by
      rw [disjoint_left]; intro e h1 h2
      have h2' := mem_filter.mp h2
      obtain ⟨y, hy⟩ := h2'.2.1; obtain ⟨v, hv⟩ := h2'.2.2
      have hyv : y ≠ v := fun h => (mem_sdiff.mp (mem_inter.mp hv).2).2 (hBB_sub_H5 (h ▸ (mem_inter.mp hy).2))
      have h2c : e.card = 2 := (mem_filter.mp (mem_sdiff.mp h2'.1).1).2
      have heq : e = {y, v} := (eq_of_subset_of_card_le (fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact (mem_inter.mp hy).1; exact (mem_inter.mp hv).1)
        (by rw [card_pair hyv, h2c])).symm
      rcases mem_union.mp h1 with h1a | h1b
      · obtain ⟨x, hx⟩ := (mem_filter.mp h1a).2.1
        have hxe := (mem_inter.mp hx).1; rw [heq, mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact disjoint_left.mp hdisj_AB (mem_inter.mp hx).2 (mem_inter.mp hy).2
        · exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (hBA_sub_H5 (mem_inter.mp hx).2)
      · obtain ⟨q, hq⟩ := (mem_filter.mp h1b).2.1
        have hqe := (mem_inter.mp hq).1; rw [heq, mem_insert, mem_singleton] at hqe
        rcases hqe with rfl | rfl
        · exact (mem_sdiff.mp (mem_inter.mp hq).2).2 (mem_union_right BA (mem_inter.mp hy).2)
        · exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (mem_sdiff.mp (mem_inter.mp hq).2).1
    rw [← hsum8, hcard_eq, ← hun, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hsum_deg_R : 6 = 2 * eRR.card + eRBA.card + eRBB.card + eRV5.card := by
    have hsum6 : ∑ q ∈ R, deg (Grem L M) q = 6 := by
      rw [sum_congr rfl fun q hq => (hq_h_eq2 q hq).2, sum_const, smul_eq_mul, hR2]
    have hdc : ∑ q ∈ R, deg (Grem L M) q = ∑ e ∈ Grem L M, (e ∩ R).card := by
      calc ∑ q ∈ R, deg (Grem L M) q
          = ∑ q ∈ R, ∑ e ∈ Grem L M, (if q ∈ e then 1 else 0) :=
              sum_congr rfl fun q _ => by rw [deg, inc, card_filter]
        _ = ∑ e ∈ Grem L M, ∑ q ∈ R, (if q ∈ e then 1 else 0) := sum_comm
        _ = ∑ e ∈ Grem L M, (e ∩ R).card := sum_congr rfl fun e _ => by
              rw [← card_filter]; congr 1; ext q; simp [and_comm]
    -- Split Grem L M by e ∩ R!
    have hsub_all : ((eRR ∪ eRBA) ∪ eRBB) ∪ eRV5 = (Grem L M).filter fun e => (e ∩ R).Nonempty := by
      ext e; simp only [eRR, eRBA, eRBB, eRV5, mem_union, mem_filter]
      constructor
      · rintro (((⟨heG, hsub⟩ | ⟨heG, hR, _⟩) | ⟨heG, hR, _⟩) | ⟨heG, hR, _⟩)
        · obtain ⟨q, hqe⟩ := card_pos.mp (by rw [(mem_filter.mp (mem_sdiff.mp heG).1).2]; omega : 0 < e.card)
          exact ⟨heG, q, mem_inter.mpr ⟨hqe, hsub hqe⟩⟩
        · exact ⟨heG, hR⟩
        · exact ⟨heG, hR⟩
        · exact ⟨heG, hR⟩
      · rintro ⟨heG, ⟨q, hq⟩⟩
        have hq' := mem_inter.mp hq
        obtain ⟨w, hwq, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (mem_sdiff.mp heG).1).2 hq'.1
        rcases hpart12 w with hwA | hwB | hwR | hwV
        · exact Or.inl (Or.inl (Or.inr ⟨heG, ⟨q, hq⟩, ⟨w, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self w), hwA⟩⟩⟩))
        · exact Or.inl (Or.inr ⟨heG, ⟨q, hq⟩, ⟨w, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self w), hwB⟩⟩⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨heG, fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hq'.2; exact hwR⟩))
        · exact Or.inr ⟨heG, ⟨q, hq⟩, ⟨w, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self w), hwV⟩⟩⟩
    have hsum_filt : ∑ e ∈ Grem L M, (e ∩ R).card =
        ∑ e ∈ (Grem L M).filter (fun e => (e ∩ R).Nonempty), (e ∩ R).card := by
      rw [sum_filter]; refine sum_congr rfl fun e _ => ?_
      by_cases h : (e ∩ R).Nonempty
      · simp [h]
      · simp [not_nonempty_iff_eq_empty.mp h]
    have hd_all : Disjoint eRR eRBA ∧ Disjoint (eRR ∪ eRBA) eRBB ∧ Disjoint ((eRR ∪ eRBA) ∪ eRBB) eRV5 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [disjoint_left]; intro e h1 h2; obtain ⟨x, hx⟩ := (mem_filter.mp h2).2.2
        exact (mem_sdiff.mp ((mem_filter.mp h1).2 (mem_inter.mp hx).1)).2 (mem_union_left BB (mem_inter.mp hx).2)
      · rw [disjoint_left]; intro e h1 h2; obtain ⟨y, hy⟩ := (mem_filter.mp h2).2.2
        rcases mem_union.mp h1 with h1a | h1b
        · exact (mem_sdiff.mp ((mem_filter.mp h1a).2 (mem_inter.mp hy).1)).2 (mem_union_right BA (mem_inter.mp hy).2)
        · obtain ⟨q, hq⟩ := (mem_filter.mp h1b).2.1; obtain ⟨x, hx⟩ := (mem_filter.mp h1b).2.2
          have hqx : q ≠ x := fun h => (mem_sdiff.mp (mem_inter.mp hq).2).2 (mem_union_left BB (h ▸ (mem_inter.mp hx).2))
          have hqy : q ≠ y := fun h => (mem_sdiff.mp (mem_inter.mp hq).2).2 (mem_union_right BA (h ▸ (mem_inter.mp hy).2))
          have hxy : x ≠ y := fun h => disjoint_left.mp hdisj_AB (mem_inter.mp hx).2 (h ▸ (mem_inter.mp hy).2)
          have h3 : ({q, x, y} : Block) ⊆ e := fun w hw => by
            simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
            exact (mem_inter.mp hq).1; exact (mem_inter.mp hx).1; exact (mem_inter.mp hy).1
          have h3c : ({q, x, y} : Block).card = 3 := by rw [card_insert_of_notMem (by simp [hqx, hqy]), card_pair hxy]
          have h2c : e.card = 2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).2
          have := card_le_card h3; omega
      · rw [disjoint_left]; intro e h1 h2; obtain ⟨q, hq⟩ := (mem_filter.mp h2).2.1; obtain ⟨v, hv⟩ := (mem_filter.mp h2).2.2
        have hqv : q ≠ v := fun h => (mem_sdiff.mp (mem_inter.mp hv).2).2 (h ▸ (mem_sdiff.mp (mem_inter.mp hq).2).1)
        have h2c : e.card = 2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).2
        have heq : e = {q, v} := (eq_of_subset_of_card_le (fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact (mem_inter.mp hq).1; exact (mem_inter.mp hv).1)
          (by rw [card_pair hqv, h2c])).symm
        rcases mem_union.mp h1 with h1ab | h1c
        · rcases mem_union.mp h1ab with h1a | h1b
          · exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (mem_sdiff.mp ((mem_filter.mp h1a).2 (mem_inter.mp hv).1)).1
          · obtain ⟨x, hx⟩ := (mem_filter.mp h1b).2.2
            have hxe := (mem_inter.mp hx).1; rw [heq, mem_insert, mem_singleton] at hxe
            rcases hxe with rfl | rfl
            · exact (mem_sdiff.mp (mem_inter.mp hq).2).2 (mem_union_left BB (mem_inter.mp hx).2)
            · exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (hBA_sub_H5 (mem_inter.mp hx).2)
        · obtain ⟨y, hy⟩ := (mem_filter.mp h1c).2.2
          have hye := (mem_inter.mp hy).1; rw [heq, mem_insert, mem_singleton] at hye
          rcases hye with rfl | rfl
          · exact (mem_sdiff.mp (mem_inter.mp hq).2).2 (mem_union_right BA (mem_inter.mp hy).2)
          · exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (hBB_sub_H5 (mem_inter.mp hy).2)
    have heRR_sum : ∑ e ∈ eRR, (e ∩ R).card = 2 * eRR.card := by
      calc _ = ∑ _e ∈ eRR, 2 := sum_congr rfl fun e he => by
              rw [inter_eq_left.mpr (mem_filter.mp he).2, (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2]
        _ = 2 * eRR.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h1_sum : ∀ S' : Space, (∀ e ∈ S', e ∈ Grem L M ∧ (e ∩ R).Nonempty ∧ ¬ e ⊆ R) →
        ∑ e ∈ S', (e ∩ R).card = S'.card := fun S' hS' => by
      calc _ = ∑ _e ∈ S', 1 := sum_congr rfl fun e he => by
              obtain ⟨heG, hne, hns⟩ := hS' e he
              have hge1 : 1 ≤ (e ∩ R).card := card_pos.mpr hne
              have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heG).1).2
              have hlt2 : (e ∩ R).card < 2 := by
                by_contra hge2
                have heq : e ∩ R = e := eq_of_subset_of_card_le inter_subset_left (by omega)
                exact hns (fun w hw => (mem_inter.mp (heq.symm ▸ hw)).2)
              omega
        _ = S'.card := by rw [sum_const, smul_eq_mul, mul_one]
    rw [← hsum6, hdc, hsum_filt, ← hsub_all, sum_union hd_all.2.2, sum_union hd_all.2.1, sum_union hd_all.1,
      heRR_sum,
      h1_sum eRBA (fun e he => ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1, fun hs => by
        obtain ⟨x, hx⟩ := (mem_filter.mp he).2.2; exact (mem_sdiff.mp (hs (mem_inter.mp hx).1)).2 (mem_union_left BB (mem_inter.mp hx).2)⟩),
      h1_sum eRBB (fun e he => ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1, fun hs => by
        obtain ⟨y, hy⟩ := (mem_filter.mp he).2.2; exact (mem_sdiff.mp (hs (mem_inter.mp hy).1)).2 (mem_union_right BA (mem_inter.mp hy).2)⟩),
      h1_sum eRV5 (fun e he => ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1, fun hs => by
        obtain ⟨v, hv⟩ := (mem_filter.mp he).2.2; exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (mem_sdiff.mp (hs (mem_inter.mp hv).1)).1⟩)]
  -- Bound eBABB ≤ 4, eRR ≤ 1, and eBAV5 + eBBV5 + eRV5 ≤ 6!
  have heBABB_le4 : eBABB.card ≤ 4 := by
    have hsub : eBABB ⊆ (BA ×ˢ BB).image (fun p => ({p.1, p.2} : Block)) := by
      intro e he; have he' := mem_filter.mp he
      obtain ⟨x, hx⟩ := he'.2.1; obtain ⟨y, hy⟩ := he'.2.2
      have hxy : x ≠ y := fun h => disjoint_left.mp hdisj_AB (mem_inter.mp hx).2 (h ▸ (mem_inter.mp hy).2)
      have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he'.1).1).2
      have heq : ({x, y} : Block) = e := eq_of_subset_of_card_le (fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
        exact (mem_inter.mp hx).1; exact (mem_inter.mp hy).1) (by rw [card_pair hxy, he2])
      exact mem_image.mpr ⟨(x, y), mem_product.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hy).2⟩, heq⟩
    calc eBABB.card ≤ ((BA ×ˢ BB).image fun p => ({p.1, p.2} : Block)).card := card_le_card hsub
      _ ≤ (BA ×ˢ BB).card := card_image_le
      _ = 4 := by rw [card_product, hBA2, hBB2]
  have heRR_le1 : eRR.card ≤ 1 := by
    have hsub : eRR ⊆ {R} := fun e he => by
      have he' := mem_filter.mp he
      have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he'.1).1).2
      exact mem_singleton.mpr (eq_of_subset_of_card_le he'.2 (by omega))
    exact (card_le_card hsub).trans (by simp)
  have hV5_edges_le6 : eBAV5.card + eBBV5.card + eRV5.card ≤ 6 := by
    have hd1 : Disjoint eBAV5 eBBV5 := by
      rw [disjoint_left]; intro e h1 h2
      obtain ⟨x, hx⟩ := (mem_filter.mp h1).2.1; obtain ⟨v, hv⟩ := (mem_filter.mp h1).2.2; obtain ⟨y, hy⟩ := (mem_filter.mp h2).2.1
      have hxv : x ≠ v := fun h => (mem_sdiff.mp (mem_inter.mp hv).2).2 (hBA_sub_H5 (h ▸ (mem_inter.mp hx).2))
      have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).2
      have heq : e = {x, v} := (eq_of_subset_of_card_le (fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact (mem_inter.mp hx).1; exact (mem_inter.mp hv).1)
        (by rw [card_pair hxv, he2])).symm
      have hye := (mem_inter.mp hy).1; rw [heq, mem_insert, mem_singleton] at hye
      rcases hye with rfl | rfl
      · exact disjoint_left.mp hdisj_AB (mem_inter.mp hx).2 (mem_inter.mp hy).2
      · exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (hBB_sub_H5 (mem_inter.mp hy).2)
    have hd2 : Disjoint (eBAV5 ∪ eBBV5) eRV5 := by
      rw [disjoint_left]; intro e h1 h2
      obtain ⟨q, hq⟩ := (mem_filter.mp h2).2.1; obtain ⟨v, hv⟩ := (mem_filter.mp h2).2.2
      have hqv : q ≠ v := fun h => (mem_sdiff.mp (mem_inter.mp hv).2).2 (h ▸ (mem_sdiff.mp (mem_inter.mp hq).2).1)
      have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).2
      have heq : e = {q, v} := (eq_of_subset_of_card_le (fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact (mem_inter.mp hq).1; exact (mem_inter.mp hv).1)
        (by rw [card_pair hqv, he2])).symm
      rcases mem_union.mp h1 with h1a | h1b
      · obtain ⟨x, hx⟩ := (mem_filter.mp h1a).2.1
        have hxe := (mem_inter.mp hx).1; rw [heq, mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact (mem_sdiff.mp (mem_inter.mp hq).2).2 (mem_union_left BB (mem_inter.mp hx).2)
        · exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (hBA_sub_H5 (mem_inter.mp hx).2)
      · obtain ⟨y, hy⟩ := (mem_filter.mp h1b).2.1
        have hye := (mem_inter.mp hy).1; rw [heq, mem_insert, mem_singleton] at hye
        rcases hye with rfl | rfl
        · exact (mem_sdiff.mp (mem_inter.mp hq).2).2 (mem_union_right BA (mem_inter.mp hy).2)
        · exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (hBB_sub_H5 (mem_inter.mp hy).2)
    have hsub : (eBAV5 ∪ eBBV5) ∪ eRV5 ⊆ V5.biUnion (fun u => inc (E2 L) u) := by
      intro e he
      have hV : e ∈ Grem L M ∧ (e ∩ V5).Nonempty := by
        rcases mem_union.mp he with h1 | h2
        · rcases mem_union.mp h1 with h1a | h1b
          · exact ⟨(mem_filter.mp h1a).1, (mem_filter.mp h1a).2.2⟩
          · exact ⟨(mem_filter.mp h1b).1, (mem_filter.mp h1b).2.2⟩
        · exact ⟨(mem_filter.mp h2).1, (mem_filter.mp h2).2.2⟩
      obtain ⟨u, hu⟩ := hV.2
      exact mem_biUnion.mpr ⟨u, (mem_inter.mp hu).2, mem_filter.mpr ⟨(mem_sdiff.mp hV.1).1, (mem_inter.mp hu).1⟩⟩
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2]
    calc ((eBAV5 ∪ eBBV5) ∪ eRV5).card
        ≤ (V5.biUnion fun u => inc (E2 L) u).card := card_le_card hsub
      _ ≤ ∑ u ∈ V5, deg (E2 L) u := card_biUnion_le
      _ = ∑ _u ∈ V5, 1 := sum_congr rfl fun u hu => (hall_V5 u hu).2
      _ = 6 := by rw [sum_const, smul_eq_mul, mul_one, hV5_card]
  -- Hence eRBA + eRBB ≥ 3!
  have heR_ge3 : 3 ≤ eRBA.card + eRBB.card := by omega
  -- Bound eRBA + eRBB by ∑_{q ∈ R} max(aM q, bM q) using hq_not_both and (2 - bM q = aM q)!
  obtain ⟨q1, q2, hq12, hReq⟩ := card_eq_two.mp hR2
  have hq1R : q1 ∈ R := hReq.symm ▸ mem_insert_self q1 {q2}
  have hq2R : q2 ∈ R := hReq.symm ▸ mem_insert_of_mem (mem_singleton_self q2)
  have hq_edge_bound : ∀ q ∈ R,
      (eRBA.filter fun e => q ∈ e).card + (eRBB.filter fun e => q ∈ e).card ≤ max (aM q) (bM q) := by
    intro q hq
    -- First: (eRBA.filter (q ∈ ·)).card ≤ aM q (since bM q edges between q and BA are in M, not Grem!)
    have hA_le : (eRBA.filter fun e => q ∈ e).card ≤ aM q := by
      let GA := BA.filter fun x => ({x, q} : Block) ∈ Grem L M
      let MA := BA.filter fun x => ({x, q} : Block) ∈ univ.biUnion M
      have hdisj_GM : Disjoint GA MA := by
        rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp (mem_filter.mp h1).2).2 (mem_filter.mp h2).2
      have hGA_eq : (eRBA.filter fun e => q ∈ e).card ≤ GA.card := by
        have hsub : eRBA.filter (q ∈ ·) ⊆ GA.image (fun x => ({x, q} : Block)) := by
          intro e he; have he' := mem_filter.mp he; have heR := mem_filter.mp he'.1
          obtain ⟨x, hx⟩ := heR.2.2
          have hxq : x ≠ q := fun h => (mem_sdiff.mp hq).2 (mem_union_left BB (h ▸ (mem_inter.mp hx).2))
          have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heR.1).1).2
          have heq : ({x, q} : Block) = e := eq_of_subset_of_card_le (fun w hw => by
            simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
            exact (mem_inter.mp hx).1; exact he'.2) (by rw [card_pair hxq, he2])
          exact mem_image.mpr ⟨x, mem_filter.mpr ⟨(mem_inter.mp hx).2, heq.symm ▸ heR.1⟩, heq⟩
        exact (card_le_card hsub).trans card_image_le
      have hMA_ge : bM q ≤ MA.card := by
        -- Each i ∈ Bcol with deg (M i) q = 1 gives a distinct x ∈ BA with {x, q} ∈ M i!
        have hpick : ∀ i ∈ Bcol.filter (fun i => deg (M i) q = 1), ∃ x ∈ MA, ({x, q} : Block) ∈ M i := by
          intro i hi
          obtain ⟨e, heM, hqe⟩ := (deg_matching_eq_one_iff (hV.2.1 i) q).mp (mem_filter.mp hi).2
          obtain ⟨v, hv, rfl, hi_eq, _⟩ := hM_at_R q hq i e heM hqe
          have hvA : v ∈ BA := by
            rcases mem_union.mp hv with h | h
            · exact h
            · exfalso; have hiA := hmcB v hv h; rw [← hi_eq] at hiA
              exact (mem_sdiff.mp (mem_filter.mp hi).1).2 hiA
          exact ⟨v, mem_filter.mpr ⟨hvA, mem_biUnion.mpr ⟨i, mem_univ i, heM⟩⟩, heM⟩
        choose fx hfxM hfxE using hpick
        refine card_le_card_of_injOn (fun i => if h : i ∈ Bcol.filter (fun i => deg (M i) q = 1) then fx i h else ⟨0, by omega⟩) ?_ ?_
        · intro i hi; have h1 := mem_coe.mp hi; simp only [h1, dite_true]; exact hfxM i h1
        · intro i1 h1 i2 h2 heq
          have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2; simp only [h1', h2', dite_true] at heq
          by_contra hne
          exact disjoint_left.mp (hV.2.2.1 i1 i2 hne) (hfxE i1 h1') (heq ▸ hfxE i2 h2')
      have hun_le : GA.card + MA.card ≤ 2 := by
        rw [← card_union_of_disjoint hdisj_GM, ← hBA2]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have hsum := hab_sum q hq
      omega
    have hB_le : (eRBB.filter fun e => q ∈ e).card ≤ bM q := by
      let GB := BB.filter fun y => ({y, q} : Block) ∈ Grem L M
      let MB := BB.filter fun y => ({y, q} : Block) ∈ univ.biUnion M
      have hdisj_GM : Disjoint GB MB := by
        rw [disjoint_left]; intro y h1 h2; exact (mem_sdiff.mp (mem_filter.mp h1).2).2 (mem_filter.mp h2).2
      have hGB_eq : (eRBB.filter fun e => q ∈ e).card ≤ GB.card := by
        have hsub : eRBB.filter (q ∈ ·) ⊆ GB.image (fun y => ({y, q} : Block)) := by
          intro e he; have he' := mem_filter.mp he; have heR := mem_filter.mp he'.1
          obtain ⟨y, hy⟩ := heR.2.2
          have hyq : y ≠ q := fun h => (mem_sdiff.mp hq).2 (mem_union_right BA (h ▸ (mem_inter.mp hy).2))
          have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heR.1).1).2
          have heq : ({y, q} : Block) = e := eq_of_subset_of_card_le (fun w hw => by
            simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
            exact (mem_inter.mp hy).1; exact he'.2) (by rw [card_pair hyq, he2])
          exact mem_image.mpr ⟨y, mem_filter.mpr ⟨(mem_inter.mp hy).2, heq.symm ▸ heR.1⟩, heq⟩
        exact (card_le_card hsub).trans card_image_le
      have hMB_ge : aM q ≤ MB.card := by
        have hpick : ∀ i ∈ Acol.filter (fun i => deg (M i) q = 1), ∃ y ∈ MB, ({y, q} : Block) ∈ M i := by
          intro i hi
          obtain ⟨e, heM, hqe⟩ := (deg_matching_eq_one_iff (hV.2.1 i) q).mp (mem_filter.mp hi).2
          obtain ⟨v, hv, rfl, hi_eq, _⟩ := hM_at_R q hq i e heM hqe
          have hvB : v ∈ BB := by
            rcases mem_union.mp hv with h | h
            · exfalso; have hiB := hmcA v hv h; rw [← hi_eq] at hiB
              exact (mem_sdiff.mp hiB).2 (mem_filter.mp hi).1
            · exact h
          exact ⟨v, mem_filter.mpr ⟨hvB, mem_biUnion.mpr ⟨i, mem_univ i, heM⟩⟩, heM⟩
        choose fy hfyM hfyE using hpick
        refine card_le_card_of_injOn (fun i => if h : i ∈ Acol.filter (fun i => deg (M i) q = 1) then fy i h else ⟨0, by omega⟩) ?_ ?_
        · intro i hi; have h1 := mem_coe.mp hi; simp only [h1, dite_true]; exact hfyM i h1
        · intro i1 h1 i2 h2 heq
          have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2; simp only [h1', h2', dite_true] at heq
          by_contra hne
          exact disjoint_left.mp (hV.2.2.1 i1 i2 hne) (hfyE i1 h1') (heq ▸ hfyE i2 h2')
      have hun_le : GB.card + MB.card ≤ 2 := by
        rw [← card_union_of_disjoint hdisj_GM, ← hBB2]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have hsum := hab_sum q hq
      omega
    by_cases hposA : 0 < (eRBA.filter fun e => q ∈ e).card
    · have hzeroB : (eRBB.filter fun e => q ∈ e).card = 0 := by
        by_contra hposB
        obtain ⟨eA, heA⟩ := card_pos.mp hposA; obtain ⟨eB, heB⟩ := card_pos.mp (by omega : 0 < (eRBB.filter fun e => q ∈ e).card)
        have heA' := mem_filter.mp heA; have heB' := mem_filter.mp heB
        obtain ⟨x, hx⟩ := (mem_filter.mp heA'.1).2.2; obtain ⟨y, hy⟩ := (mem_filter.mp heB'.1).2.2
        have hxq : x ≠ q := fun h => (mem_sdiff.mp hq).2 (mem_union_left BB (h ▸ (mem_inter.mp hx).2))
        have hyq : y ≠ q := fun h => (mem_sdiff.mp hq).2 (mem_union_right BA (h ▸ (mem_inter.mp hy).2))
        have heAeq : ({x, q} : Block) = eA := eq_of_subset_of_card_le (fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact (mem_inter.mp hx).1; exact heA'.2)
          (by rw [card_pair hxq, (mem_filter.mp (mem_sdiff.mp (mem_filter.mp heA'.1).1).1).2])
        have heBeq : ({y, q} : Block) = eB := eq_of_subset_of_card_le (fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact (mem_inter.mp hy).1; exact heB'.2)
          (by rw [card_pair hyq, (mem_filter.mp (mem_sdiff.mp (mem_filter.mp heB'.1).1).1).2])
        exact hq_not_both q hq ⟨⟨x, (mem_inter.mp hx).2, heAeq.symm ▸ (mem_filter.mp heA'.1).1⟩,
          ⟨y, (mem_inter.mp hy).2, heBeq.symm ▸ (mem_filter.mp heB'.1).1⟩⟩
      omega
    · omega
  have heRBA_split : eRBA.card = (eRBA.filter fun e => q1 ∈ e).card + (eRBA.filter fun e => q2 ∈ e).card := by
    have hun : (eRBA.filter fun e => q1 ∈ e) ∪ (eRBA.filter fun e => q2 ∈ e) = eRBA := by
      ext e; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro he; obtain ⟨q, hq⟩ := (mem_filter.mp he).2.1
        have hqR := (mem_inter.mp hq).2; rw [hReq, mem_insert, mem_singleton] at hqR
        rcases hqR with rfl | rfl; exact Or.inl ⟨he, (mem_inter.mp hq).1⟩; exact Or.inr ⟨he, (mem_inter.mp hq).1⟩
    have hd : Disjoint (eRBA.filter fun e => q1 ∈ e) (eRBA.filter fun e => q2 ∈ e) := by
      rw [disjoint_left]; intro e h1 h2
      obtain ⟨x, hx⟩ := (mem_filter.mp (mem_filter.mp h1).1).2.2
      have hx1 : x ≠ q1 := fun h => (mem_sdiff.mp hq1R).2 (mem_union_left BB (h ▸ (mem_inter.mp hx).2))
      have hx2 : x ≠ q2 := fun h => (mem_sdiff.mp hq2R).2 (mem_union_left BB (h ▸ (mem_inter.mp hx).2))
      have h3 : ({x, q1, q2} : Block) ⊆ e := fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
        exact (mem_inter.mp hx).1; exact (mem_filter.mp h1).2; exact (mem_filter.mp h2).2
      have h3c : ({x, q1, q2} : Block).card = 3 := by rw [card_insert_of_notMem (by simp [hx1, hx2]), card_pair hq12]
      have h2c : e.card = 2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1).1).1).1).2
      have := card_le_card h3; omega
    rw [← card_union_of_disjoint hd, hun]
  have heRBB_split : eRBB.card = (eRBB.filter fun e => q1 ∈ e).card + (eRBB.filter fun e => q2 ∈ e).card := by
    have hun : (eRBB.filter fun e => q1 ∈ e) ∪ (eRBB.filter fun e => q2 ∈ e) = eRBB := by
      ext e; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro he; obtain ⟨q, hq⟩ := (mem_filter.mp he).2.1
        have hqR := (mem_inter.mp hq).2; rw [hReq, mem_insert, mem_singleton] at hqR
        rcases hqR with rfl | rfl; exact Or.inl ⟨he, (mem_inter.mp hq).1⟩; exact Or.inr ⟨he, (mem_inter.mp hq).1⟩
    have hd : Disjoint (eRBB.filter fun e => q1 ∈ e) (eRBB.filter fun e => q2 ∈ e) := by
      rw [disjoint_left]; intro e h1 h2
      obtain ⟨y, hy⟩ := (mem_filter.mp (mem_filter.mp h1).1).2.2
      have hy1 : y ≠ q1 := fun h => (mem_sdiff.mp hq1R).2 (mem_union_right BA (h ▸ (mem_inter.mp hy).2))
      have hy2 : y ≠ q2 := fun h => (mem_sdiff.mp hq2R).2 (mem_union_right BA (h ▸ (mem_inter.mp hy).2))
      have h3 : ({y, q1, q2} : Block) ⊆ e := fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
        exact (mem_inter.mp hy).1; exact (mem_filter.mp h1).2; exact (mem_filter.mp h2).2
      have h3c : ({y, q1, q2} : Block).card = 3 := by rw [card_insert_of_notMem (by simp [hy1, hy2]), card_pair hq12]
      have h2c : e.card = 2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1).1).1).1).2
      have := card_le_card h3; omega
    rw [← card_union_of_disjoint hd, hun]
  -- Also aM q1 + aM q2 = 2 (the 2 edges of BB go into R in Acol)!
  have haM_tot : aM q1 + aM q2 = 2 := by
    -- Biject pairs (q, i) with q ∈ R, i ∈ Acol, deg (M i) q = 1 with BB!
    have hsum_eq : aM q1 + aM q2 = ∑ q ∈ R, (Acol.filter fun i => deg (M i) q = 1).card := by
      rw [hReq, sum_pair hq12]
    rw [hsum_eq]
    have hbij : ∑ q ∈ R, (Acol.filter fun i => deg (M i) q = 1).card = BB.card := by
      set P1 := R.biUnion (fun q => (Acol.filter fun i => deg (M i) q = 1).image fun i => (q, i))
      have hP1c : P1.card = ∑ q ∈ R, (Acol.filter fun i => deg (M i) q = 1).card := by
        rw [card_biUnion]
        · exact sum_congr rfl fun q _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro a _ b _ hab; rw [Function.onFun, disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
          exact hab (Prod.mk.inj heq).1.symm
      rw [← hP1c]
      refine card_bij (fun p hp => by
          have hp' : p.1 ∈ R ∧ p.2 ∈ Acol ∧ deg (M p.2) p.1 = 1 := by
            obtain ⟨q, hq, h2⟩ := mem_biUnion.mp hp
            obtain ⟨i, hi, heq⟩ := mem_image.mp h2
            rw [← heq]; exact ⟨hq, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
          have h1 := (deg_matching_eq_one_iff (hV.2.1 p.2) p.1).mp hp'.2.2
          exact (hM_at_R p.1 hp'.1 p.2 h1.choose h1.choose_spec.1 h1.choose_spec.2).choose) ?_ ?_ ?_
      · intro p hp
        have hp' : p.1 ∈ R ∧ p.2 ∈ Acol ∧ deg (M p.2) p.1 = 1 := by
          obtain ⟨q, hq, h2⟩ := mem_biUnion.mp hp; obtain ⟨i, hi, heq⟩ := mem_image.mp h2
          rw [← heq]; exact ⟨hq, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
        have h1 := (deg_matching_eq_one_iff (hV.2.1 p.2) p.1).mp hp'.2.2
        have hspec := (hM_at_R p.1 hp'.1 p.2 h1.choose h1.choose_spec.1 h1.choose_spec.2).choose_spec
        set v := (hM_at_R p.1 hp'.1 p.2 h1.choose h1.choose_spec.1 h1.choose_spec.2).choose
        obtain ⟨hvAB, _, hi_eq, _⟩ := hspec
        rcases mem_union.mp hvAB with hvA | hvB
        · exfalso; have := hmcA v hvAB hvA; rw [← hi_eq] at this; exact (mem_sdiff.mp this).2 hp'.2.1
        · exact hvB
      · intro p1 hp1 p2 hp2 heq
        have hp1' : p1.1 ∈ R ∧ p1.2 ∈ Acol ∧ deg (M p1.2) p1.1 = 1 := by
          obtain ⟨q, hq, h2⟩ := mem_biUnion.mp hp1; obtain ⟨i, hi, h⟩ := mem_image.mp h2
          rw [← h]; exact ⟨hq, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
        have hp2' : p2.1 ∈ R ∧ p2.2 ∈ Acol ∧ deg (M p2.2) p2.1 = 1 := by
          obtain ⟨q, hq, h2⟩ := mem_biUnion.mp hp2; obtain ⟨i, hi, h⟩ := mem_image.mp h2
          rw [← h]; exact ⟨hq, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
        have h1 := (deg_matching_eq_one_iff (hV.2.1 p1.2) p1.1).mp hp1'.2.2
        have h2 := (deg_matching_eq_one_iff (hV.2.1 p2.2) p2.1).mp hp2'.2.2
        have hs1 := (hM_at_R p1.1 hp1'.1 p1.2 h1.choose h1.choose_spec.1 h1.choose_spec.2).choose_spec
        have hs2 := (hM_at_R p2.1 hp2'.1 p2.2 h2.choose h2.choose_spec.1 h2.choose_spec.2).choose_spec
        obtain ⟨hv1, _, hi1, hq1⟩ := hs1; obtain ⟨hv2, _, hi2, hq2⟩ := hs2
        have hq_eq : p1.1 = p2.1 := by rw [hq1, hq2]; congr 1
        have hi_eq : p1.2 = p2.2 := by rw [hi1, hi2]; congr 1
        exact Prod.ext hq_eq hi_eq
      · intro y hyB
        have hv : y ∈ BA ∪ BB := mem_union_right BA hyB
        have hqR : mq y hv ∈ R := hR3_eq_R ▸ hmqR3 y hv
        have hcA : mc y hv ∈ Acol := hmcB y hv hyB
        have hd1 : deg (M (mc y hv)) (mq y hv) = 1 :=
          (deg_matching_eq_one_iff (hV.2.1 (mc y hv)) (mq y hv)).mpr
            ⟨{y, mq y hv}, hmqM y hv, mem_insert_of_mem (mem_singleton_self _)⟩
        refine ⟨(mq y hv, mc y hv), mem_biUnion.mpr ⟨mq y hv, hqR,
          mem_image.mpr ⟨mc y hv, mem_filter.mpr ⟨hcA, hd1⟩, rfl⟩⟩, ?_⟩
        dsimp only
        have h1 := (deg_matching_eq_one_iff (hV.2.1 (mc y hv)) (mq y hv)).mp hd1
        have hs := (hM_at_R (mq y hv) hqR (mc y hv) h1.choose h1.choose_spec.1 h1.choose_spec.2).choose_spec
        obtain ⟨hv', he_eq, _, _⟩ := hs
        have hsame : h1.choose = {y, mq y hv} := by
          by_contra hne
          exact disjoint_left.mp (hV.2.1 (mc y hv) _ h1.choose_spec.1 _ (hmqM y hv) hne)
            h1.choose_spec.2 (mem_insert_of_mem (mem_singleton_self _))
        have hcomb : ({y, mq y hv} : Block) =
            {(hM_at_R (mq y hv) hqR (mc y hv) h1.choose h1.choose_spec.1 h1.choose_spec.2).choose, mq y hv} :=
          hsame.symm.trans he_eq
        have hy_in : y ∈ ({(hM_at_R (mq y hv) hqR (mc y hv) h1.choose h1.choose_spec.1 h1.choose_spec.2).choose, mq y hv} : Block) :=
          hcomb ▸ mem_insert_self y _
        simp only [mem_insert, mem_singleton] at hy_in
        rcases hy_in with h | h
        · exact h.symm
        · exact ((hmqne y hv) h.symm).elim
    omega
  -- By symmetry, pick q* ∈ R with aM q* = 2 (or bM q* = 2): one of (aM q1, aM q2) is (2, 0) or (0, 2)!
  have hb1 := hq_edge_bound q1 hq1R
  have hb2 := hq_edge_bound q2 hq2R
  have hs1 := hab_sum q1 hq1R
  have hs2 := hab_sum q2 hq2R
  -- Kill (aM q1 = 1 ∧ aM q2 = 1) immediately!
  have hnot11 : ¬ (aM q1 = 1 ∧ aM q2 = 1) := fun ⟨h1, h2⟩ => by omega
  -- So WLOG there exists qA ∈ R with aM qA = 2, bM qA = 0 and the other qB ∈ R has aM qB = 0, bM qB = 2!
  -- Let's prove the final contradiction cleanly from ANY qA ∈ R with aM qA = 2 and qB ∈ R with aM qB = 0!
  have hfinal : ∀ (qA qB : Fin 12), qA ∈ R → qB ∈ R → qA ≠ qB → R = {qA, qB} →
      aM qA = 2 → aM qB = 0 → False := by
    intro qA qB hqAR hqBR hqAB hReq' haA2 haB0
    have hbA0 : bM qA = 0 := by have := hab_sum qA hqAR; omega
    have hbB2 : bM qB = 2 := by have := hab_sum qB hqBR; omega
    -- qB has 0 G'-edges to BA (since aM qB = 0 and (eRBA.filter (qB ∈ ·)).card ≤ aM qB)!
    have hqB_noA : (eRBA.filter fun e => qB ∈ e).card = 0 := by
      by_contra hpos
      obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (eRBA.filter fun e => qB ∈ e).card)
      have he' := mem_filter.mp he; obtain ⟨x, hx⟩ := (mem_filter.mp he'.1).2.2
      have hxq : x ≠ qB := fun h => (mem_sdiff.mp hqBR).2 (mem_union_left BB (h ▸ (mem_inter.mp hx).2))
      have heq : ({x, qB} : Block) = e := eq_of_subset_of_card_le (fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact (mem_inter.mp hx).1; exact he'.2)
        (by rw [card_pair hxq, (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he'.1).1).1).2])
      have h4le := hq_covA qB hqBR ⟨x, (mem_inter.mp hx).2, heq.symm ▸ (mem_filter.mp he'.1).1⟩
      rw [haB0] at h4le
      have hle3 : (Acol.filter fun i => qB ∈ Cset (L3 L) c3 i).card ≤ 3 := by
        calc _ ≤ (univ.filter fun i : Fin 8 => qB ∈ Cset (L3 L) c3 i).card :=
                card_le_card (filter_subset_filter _ (subset_univ _))
          _ = deg (L3 L) qB := card_covered_colors_eq_deg hc3 qB
          _ ≤ 3 := (mem_filter.mp (mem_sdiff.mp hqBR).1).2
      omega
    -- Hence eRBA.card = (eRBA.filter (qA ∈ ·)).card ≤ 2, and since eRBB.card ≤ 2 (as bM qA = 0), eRBA.card ≥ 1!
    have hqA_noB : (eRBB.filter fun e => qA ∈ e).card = 0 := by
      by_contra hpos
      obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (eRBB.filter fun e => qA ∈ e).card)
      have he' := mem_filter.mp he; obtain ⟨y, hy⟩ := (mem_filter.mp he'.1).2.2
      have hyq : y ≠ qA := fun h => (mem_sdiff.mp hqAR).2 (mem_union_right BA (h ▸ (mem_inter.mp hy).2))
      have heq : ({y, qA} : Block) = e := eq_of_subset_of_card_le (fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact (mem_inter.mp hy).1; exact he'.2)
        (by rw [card_pair hyq, (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he'.1).1).1).2])
      have h4le := hq_covB qA hqAR ⟨y, (mem_inter.mp hy).2, heq.symm ▸ (mem_filter.mp he'.1).1⟩
      rw [hbA0] at h4le
      have hle3 : (Bcol.filter fun i => qA ∈ Cset (L3 L) c3 i).card ≤ 3 := by
        calc _ ≤ (univ.filter fun i : Fin 8 => qA ∈ Cset (L3 L) c3 i).card :=
                card_le_card (filter_subset_filter _ (subset_univ _))
          _ = deg (L3 L) qA := card_covered_colors_eq_deg hc3 qA
          _ ≤ 3 := (mem_filter.mp (mem_sdiff.mp hqAR).1).2
      omega
    have heRBA_eq : eRBA.card = (eRBA.filter fun e => qA ∈ e).card := by
      have h1 : qA = q1 ∧ qB = q2 ∨ qA = q2 ∧ qB = q1 := by
        have hm1 : qA ∈ ({q1, q2} : Block) := hReq ▸ hqAR
        have hm2 : qB ∈ ({q1, q2} : Block) := hReq ▸ hqBR
        simp only [mem_insert, mem_singleton] at hm1 hm2
        rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
        · exact (hqAB rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hqAB rfl).elim
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have heRBB_eq : eRBB.card = (eRBB.filter fun e => qB ∈ e).card := by
      have h1 : qA = q1 ∧ qB = q2 ∨ qA = q2 ∧ qB = q1 := by
        have hm1 : qA ∈ ({q1, q2} : Block) := hReq ▸ hqAR
        have hm2 : qB ∈ ({q1, q2} : Block) := hReq ▸ hqBR
        simp only [mem_insert, mem_singleton] at hm1 hm2
        rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
        · exact (hqAB rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hqAB rfl).elim
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have heRBA_le2 : eRBA.card ≤ 2 := by
      have := hq_edge_bound qA hqAR; omega
    have heRBB_le2 : eRBB.card ≤ 2 := by
      have := hq_edge_bound qB hqBR; omega
    have heRBA_ge1 : 1 ≤ eRBA.card := by omega
    -- So qA has ≥ 1 G'-edge to BA => qA is covered by ≥ 2 colors of Acol!
    have hqA_cov_ge2 : 2 ≤ (Acol.filter fun i => qA ∈ Cset (L3 L) c3 i).card := by
      obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (eRBA.filter fun e => qA ∈ e).card)
      have he' := mem_filter.mp he; obtain ⟨x, hx⟩ := (mem_filter.mp he'.1).2.2
      have hxq : x ≠ qA := fun h => (mem_sdiff.mp hqAR).2 (mem_union_left BB (h ▸ (mem_inter.mp hx).2))
      have heq : ({x, qA} : Block) = e := eq_of_subset_of_card_le (fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact (mem_inter.mp hx).1; exact he'.2)
        (by rw [card_pair hxq, (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he'.1).1).1).2])
      have := hq_covA qA hqAR ⟨x, (mem_inter.mp hx).2, heq.symm ▸ (mem_filter.mp he'.1).1⟩
      omega
    -- Also eBAV5.card ≥ 8 - 4 - 2 = 2, so BA has ≥ 2 distinct G'-neighbors u1 ≠ u2 ∈ V5!
    have heBAV5_ge2 : 2 ≤ eBAV5.card := by omega
    set UV5 := V5.filter fun u => ∃ x ∈ BA, ({x, u} : Block) ∈ Grem L M
    have hUV5_ge2 : 2 ≤ UV5.card := by
      have hsub : eBAV5 ⊆ UV5.biUnion (fun u => inc (E2 L) u) := by
        intro e he; have he' := mem_filter.mp he
        obtain ⟨x, hx⟩ := he'.2.1; obtain ⟨u, hu⟩ := he'.2.2
        have hxu : x ≠ u := fun h => (mem_sdiff.mp (mem_inter.mp hu).2).2 (hBA_sub_H5 (h ▸ (mem_inter.mp hx).2))
        have heq : ({x, u} : Block) = e := eq_of_subset_of_card_le (fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact (mem_inter.mp hx).1; exact (mem_inter.mp hu).1)
          (by rw [card_pair hxu, (mem_filter.mp (mem_sdiff.mp he'.1).1).2])
        exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨(mem_inter.mp hu).2, x, (mem_inter.mp hx).2, heq.symm ▸ he'.1⟩,
          mem_filter.mpr ⟨(mem_sdiff.mp he'.1).1, (mem_inter.mp hu).1⟩⟩
      have hle := card_le_card hsub
      calc 2 ≤ eBAV5.card := heBAV5_ge2
        _ ≤ (UV5.biUnion fun u => inc (E2 L) u).card := hle
        _ ≤ ∑ u ∈ UV5, deg (E2 L) u := card_biUnion_le
        _ = ∑ _u ∈ UV5, 1 := sum_congr rfl fun u hu => (hall_V5 u (mem_filter.mp hu).1).2
        _ = UV5.card := by rw [sum_const, smul_eq_mul, mul_one]
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < UV5.card)
    -- Both u1, u2 are covered by ALL 4 colors of Acol!
    have hu_cov4 : ∀ u ∈ UV5, (Acol.filter fun i => u ∈ Cset (L3 L) c3 i).card = 4 := by
      intro u hu
      obtain ⟨huV5, x, hxA, hxuG⟩ := mem_filter.mp hu
      have hd2u1 : deg (E2 L) u = 1 := (hall_V5 u huV5).2
      have hgu1 : 1 ≤ deg (Grem L M) u := card_pos.mpr ⟨{x, u}, mem_filter.mpr ⟨hxuG, mem_insert_of_mem (mem_singleton_self u)⟩⟩
      have hMu0 : ∀ i : Fin 8, deg (M i) u = 0 := by
        have hadd := deg_Grem_add_sum_M hV u
        have hsum0 : ∑ i : Fin 8, deg (M i) u = 0 := by omega
        exact fun i => Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum0)
      have heq : Acol.filter (fun i => u ∈ Cset (L3 L) c3 i) = Acol := by
        ext i; simp only [mem_filter, and_iff_left_iff_imp]; intro hiA
        by_contra hnotC
        have huU : u ∈ Uset (L3 L) c3 i := mem_sdiff.mpr ⟨mem_univ u, hnotC⟩
        have hxCf : i ∈ Cfree x := (mem_filter.mp hxA).2.symm ▸ hiA
        have hxu : x ≠ u := fun h => (mem_sdiff.mp huV5).2 (hBA_sub_H5 (h ▸ hxA))
        exact no_addable_edge_of_min hV hmin hxu hxuG (by rw [(hB_props x (mem_filter.mp hxA).1).1])
          (mem_filter.mp hxCf).2.1 huU (mem_filter.mp hxCf).2.2 (hMu0 i)
      rw [heq, hA4]
    -- Both y1, y2 ∈ BB are matched to qA in two DISTINCT colors c1 ≠ c2 ∈ Acol!
    obtain ⟨y1, y2, hy12, hBBeq⟩ := card_eq_two.mp hBB2
    have hy1B : y1 ∈ BB := hBBeq.symm ▸ mem_insert_self y1 {y2}
    have hy2B : y2 ∈ BB := hBBeq.symm ▸ mem_insert_of_mem (mem_singleton_self y2)
    have hqA_matched_BB : ∀ y (hy : y ∈ BB), mq y (mem_union_right BA hy) = qA := by
      intro y hy
      set hv := mem_union_right BA hy
      have hqR : mq y hv ∈ R := hR3_eq_R ▸ hmqR3 y hv
      rw [hReq', mem_insert, mem_singleton] at hqR
      rcases hqR with h | h
      · exact h
      · exfalso
        have hcA : mc y hv ∈ Acol := hmcB y hv hy
        have h1 : deg (M (mc y hv)) qB = 1 :=
          (deg_matching_eq_one_iff (hV.2.1 (mc y hv)) qB).mpr
            ⟨{y, mq y hv}, hmqM y hv, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        have hpos : 1 ≤ aM qB := card_pos.mpr ⟨mc y hv, mem_filter.mpr ⟨hcA, h1⟩⟩
        omega
    set c1 := mc y1 (mem_union_right BA hy1B)
    set c2 := mc y2 (mem_union_right BA hy2B)
    have hc1A : c1 ∈ Acol := hmcB y1 (mem_union_right BA hy1B) hy1B
    have hc2A : c2 ∈ Acol := hmcB y2 (mem_union_right BA hy2B) hy2B
    have he1M : ({y1, qA} : Block) ∈ M c1 := hqA_matched_BB y1 hy1B ▸ hmqM y1 (mem_union_right BA hy1B)
    have he2M : ({y2, qA} : Block) ∈ M c2 := hqA_matched_BB y2 hy2B ▸ hmqM y2 (mem_union_right BA hy2B)
    have hc12 : c1 ≠ c2 := fun heq => by
      have he2' : ({y2, qA} : Block) ∈ M c1 := heq ▸ he2M
      have hne_e : ({y1, qA} : Block) ≠ {y2, qA} := fun h => by
        have hm : y1 ∈ ({y2, qA} : Block) := h ▸ mem_insert_self y1 {qA}
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with h1 | h2; exact hy12 h1; exact (mem_sdiff.mp hqAR).2 (mem_union_right BA (h2 ▸ hy1B))
      exact disjoint_left.mp (hV.2.1 c1 _ he1M _ he2' hne_e)
        (mem_insert_of_mem (mem_singleton_self qA)) (mem_insert_of_mem (mem_singleton_self qA))
    -- Form Z = {y1, y2, qA, u1, u2} of cardinality 5 and derive contradiction via z5_pair_contradiction!
    have hy1_qA : y1 ≠ qA := fun h => (mem_sdiff.mp hqAR).2 (mem_union_right BA (h ▸ hy1B))
    have hy2_qA : y2 ≠ qA := fun h => (mem_sdiff.mp hqAR).2 (mem_union_right BA (h ▸ hy2B))
    have hy1_u1 : y1 ≠ u1 := fun h => (mem_sdiff.mp (mem_filter.mp hu1).1).2 (hBB_sub_H5 (h ▸ hy1B))
    have hy1_u2 : y1 ≠ u2 := fun h => (mem_sdiff.mp (mem_filter.mp hu2).1).2 (hBB_sub_H5 (h ▸ hy1B))
    have hy2_u1 : y2 ≠ u1 := fun h => (mem_sdiff.mp (mem_filter.mp hu1).1).2 (hBB_sub_H5 (h ▸ hy2B))
    have hy2_u2 : y2 ≠ u2 := fun h => (mem_sdiff.mp (mem_filter.mp hu2).1).2 (hBB_sub_H5 (h ▸ hy2B))
    have hqA_u1 : qA ≠ u1 := fun h => (mem_sdiff.mp (mem_filter.mp hu1).1).2 (h ▸ (mem_sdiff.mp hqAR).1)
    have hqA_u2 : qA ≠ u2 := fun h => (mem_sdiff.mp (mem_filter.mp hu2).1).2 (h ▸ (mem_sdiff.mp hqAR).1)
    have hy_covA3 : ∀ y ∈ BB, (Acol.filter fun i => y ∈ Cset (L3 L) c3 i).card = 3 := by
      intro y hy
      have hsub : univ.filter (fun i : Fin 8 => y ∈ Cset (L3 L) c3 i) ⊆ Acol := by
        intro i hi; by_contra hnotA
        have hiB : i ∈ Bcol := mem_sdiff.mpr ⟨mem_univ i, hnotA⟩
        have hyCf : i ∈ Cfree y := (mem_filter.mp hy).2.symm ▸ hiB
        exact (mem_sdiff.mp (mem_filter.mp hyCf).2.1).2 (mem_filter.mp hi).2
      have heq : Acol.filter (fun i => y ∈ Cset (L3 L) c3 i) = univ.filter (fun i : Fin 8 => y ∈ Cset (L3 L) c3 i) := by
        ext i; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨hsub (mem_filter.mpr ⟨mem_univ i, h⟩), h⟩⟩
      rw [heq, card_covered_colors_eq_deg hc3 y, (hB_props y (mem_filter.mp hy).1).2.1]
    exact z5_pair_contradiction hlin hle3 hc3 h2 hV hA4
      hy12 hy1_qA hy2_qA hy1_u1 hy1_u2 hy2_u1 hy2_u2 hqA_u1 hqA_u2 hu12
      hc1A hc2A hc12 he1M he2M
      (hy_covA3 y1 hy1B) (hy_covA3 y2 hy2B) hqA_cov_ge2 (hu_cov4 u1 hu1) (hu_cov4 u2 hu2)
  by_cases ha1 : aM q1 = 2
  · exact hfinal q1 q2 hq1R hq2R hq12 hReq ha1 (by omega)
  · exact hfinal q2 q1 hq2R hq1R hq12.symm (by rw [hReq, pair_comm]) (by omega) (by omega)

theorem solve_H1 (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL3_16 : (L.filter fun b => 3 ≤ b.card).card = 16)
    (hmin3 : ∀ v : Fin 12, 3 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card)
    (hH5_le6 : (Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card ≤ 6) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hdeg_eq : ∀ v : Fin 12, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = deg (L3 L) v := fun v => by
    congr 1; ext b; simp only [inc, L3, mem_filter]; tauto
  have hmin3' : ∀ v : Fin 12, 3 ≤ deg (L3 L) v := fun v => hdeg_eq v ▸ hmin3 v
  have hH5_le6' : (H5 L).card ≤ 6 := by
    have heq : H5 L = Finset.univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3 := by
      ext v; simp only [H5, mem_filter, mem_univ, true_and, hdeg_eq]
    rwa [heq]
  have h3L3 : ∀ A ∈ L3 L, A.card = 3 := fun A hA => card_eq_three_of_mem_L3 hle3 hA
  have hlinL3 : ∀ A ∈ L3 L, ∀ B ∈ L3 L, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB hne => hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne
  obtain ⟨c3, hc3, h2⟩ := E19H4H4Pair8.pair_color_8_of_card_16 (L3 L) h3L3 hlinL3 hL3_16
  obtain ⟨M, hV, hmin⟩ := exists_min_valid L c3
  have hdeg4 := deg_Grem_le_four_of_min hsize hlin hcov hle3 hL3_16 hmin3' hH5_le6' hc3 h2 hV hmin
  have hfor := forest_tight_of_min hsize hlin hcov hle3 hL3_16 hmin3' hH5_le6' hc3 h2 hV hmin hdeg4
  refine E19H4H4Pair8.color_of_match_absorb_fournier_12 L hsize 8 (by omega) c3 hc3 M hV.1 hV.2.1 hV.2.2.1 ?_ hdeg4 hfor
  intro i e he A hcA
  rw [disjoint_left]; intro w hwe hwA
  exact (mem_sdiff.mp (hV.2.2.2 i e he hwe)).2 (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcA⟩, hwA⟩)

end E19H14H1

end

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro L hsize hlin hcov hle3 _hL34 hL3_16 hmin3 _hH5_4 hH5_6 _hMpack
  exact E19H14H1.solve_H1 L hsize hlin hcov hle3 hL3_16 hmin3 hH5_6

