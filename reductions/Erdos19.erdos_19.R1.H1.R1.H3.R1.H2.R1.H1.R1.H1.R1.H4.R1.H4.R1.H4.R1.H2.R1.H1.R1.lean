import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib.Combinatorics.Hall.Basic

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1` (`n = 13`, `n_4 = 0`)

Analytically closes the entire `Δ_3 ≤ 3` regime of `P.H4.R1.H2.R1.H1` (`max|b| ≤ 3`, `12 ≤ |L_3| ≤ 13`, `hMcore`)
via a self-contained Brooks 6-coloring of `L_3` (ruling out `K_7` Fano cliques by counting on the 6-vertex complement),
class rebalancing (`|S_c| ≤ 9`), and exact matching absorption (`N : Fin 6 → matching`) contradicting `hMcore`.

Splits the remaining `Δ_3 ≥ 4` cases into three disjoint star sub-leaves:
- `H1`: `Δ_3 = 6` (6 triples forming a star covering all 13 vertices);
- `H2`: `Δ_3 = 5` (5 triples forming a star at a vertex, and `∀ v, d_3(v) ≤ 5`);
- `H3`: `Δ_3 = 4` (4 triples forming a star at a vertex, and `∀ v, d_3(v) ≤ 4`).
-/

namespace E19H42AllTriples

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

/-- Any 3-uniform linear hypergraph `L3` on `Fin 13` with `12 ≤ |L3|` and `Δ_3 ≤ 3` contains no `K_7` clique. -/
private lemma no_K7_of_deg3_le_3 (L3 : Finset Block13)
    (hunif : ∀ b ∈ L3, b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hge12 : 12 ≤ L3.card)
    (hdeg3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) :
    ∀ K ⊆ L3, K.card = 7 → ¬ (∀ a ∈ K, ∀ b ∈ K, (a ∩ b).Nonempty) := by
  intro K hKL3 hK7 hclq
  let U : Finset (Fin 13) := K.biUnion id
  have hdegK_eq3 : ∀ v ∈ U, (K.filter fun b => v ∈ b).card = 3 := by
    intro v hvU
    obtain ⟨a, haK, hva⟩ := mem_biUnion.mp hvU
    dsimp only [id] at hva
    have hle : ∀ x ∈ a, (K.filter fun b => x ∈ b).card ≤ 3 := fun x _ =>
      (card_le_card (filter_subset_filter _ hKL3)).trans (hdeg3 x)
    have hsum_ge : 6 ≤ ∑ x ∈ a, ((K.erase a).filter fun b => x ∈ b).card := by
      have hbi : K.erase a ⊆ a.biUnion (fun x => (K.erase a).filter fun b => x ∈ b) := by
        intro b hb
        have hbK : b ∈ K := (mem_erase.mp hb).2
        obtain ⟨x, hx⟩ := hclq a haK b hbK
        exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, mem_filter.mpr ⟨hb, (mem_inter.mp hx).2⟩⟩
      have hc := (card_le_card hbi).trans card_biUnion_le
      rw [card_erase_of_mem haK, hK7] at hc
      exact hc
    have hpt : ∀ x ∈ a, ((K.erase a).filter fun b => x ∈ b).card + 1 = (K.filter fun b => x ∈ b).card := by
      intro x hxa
      have heq : (K.erase a).filter (fun b => x ∈ b) = (K.filter fun b => x ∈ b).erase a := by
        ext b; simp only [mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨haK, hxa⟩)]
      have hpos : 0 < (K.filter fun b => x ∈ b).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨haK, hxa⟩⟩
      omega
    have hsum_all : ∑ x ∈ a, (K.filter fun b => x ∈ b).card = 9 := by
      have h1 : (∑ x ∈ a, ((K.erase a).filter fun b => x ∈ b).card) + 3 =
          ∑ x ∈ a, (K.filter fun b => x ∈ b).card := by
        calc _ = (∑ x ∈ a, ((K.erase a).filter fun b => x ∈ b).card) + ∑ _x ∈ a, 1 := by
                rw [sum_const, smul_eq_mul, mul_one, hunif a (hKL3 haK)]
          _ = ∑ x ∈ a, (((K.erase a).filter fun b => x ∈ b).card + 1) := sum_add_distrib.symm
          _ = ∑ x ∈ a, (K.filter fun b => x ∈ b).card := sum_congr rfl hpt
      have h2 : ∑ x ∈ a, (K.filter fun b => x ∈ b).card ≤ 9 := by
        calc _ ≤ ∑ _x ∈ a, 3 := sum_le_sum hle
          _ = 9 := by rw [sum_const, smul_eq_mul, hunif a (hKL3 haK)]
      omega
    have hle_v := hle v hva
    by_contra hne3
    have hlt3 : (K.filter fun b => v ∈ b).card ≤ 2 := by omega
    have hlt_sum : ∑ x ∈ a, (K.filter fun b => x ∈ b).card < 9 := by
      rw [← add_sum_erase a (fun x => (K.filter fun b => x ∈ b).card) hva]
      have hrest : ∑ x ∈ a.erase v, (K.filter fun b => x ∈ b).card ≤ 6 := by
        calc _ ≤ ∑ _x ∈ a.erase v, 3 := sum_le_sum fun x hx => hle x (mem_of_mem_erase hx)
          _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hva, hunif a (hKL3 haK)]
      omega
    omega
  have hU_card : U.card = 7 := by
    have hcnt : ∑ v ∈ U, (K.filter fun b => v ∈ b).card = 3 * K.card := by
      calc ∑ v ∈ U, (K.filter fun b => v ∈ b).card
          = ∑ v ∈ U, ∑ b ∈ K, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
        _ = ∑ b ∈ K, ∑ v ∈ U, if v ∈ b then 1 else 0 := sum_comm
        _ = ∑ b ∈ K, b.card := sum_congr rfl fun b hbK => by
              rw [← card_filter]
              have heq : U.filter (fun v => v ∈ b) = b := by
                ext v; simp only [mem_filter, and_iff_right_iff_imp]
                exact fun hvb => mem_biUnion.mpr ⟨b, hbK, hvb⟩
              rw [heq]
        _ = ∑ _b ∈ K, 3 := sum_congr rfl fun b hbK => hunif b (hKL3 hbK)
        _ = 3 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h3U : ∑ v ∈ U, (K.filter fun b => v ∈ b).card = 3 * U.card := by
      calc _ = ∑ _v ∈ U, 3 := sum_congr rfl hdegK_eq3
        _ = 3 * U.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  let R : Finset (Fin 13) := univ \ U
  have hR_card : R.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU_card]
  let rem := L3 \ K
  have hrem_sub : ∀ b ∈ rem, b ⊆ R := by
    intro b hb v hvb
    refine mem_sdiff.mpr ⟨mem_univ v, fun hvU => ?_⟩
    have hbL3 : b ∈ L3 := (mem_sdiff.mp hb).1
    have hbnotK : b ∉ K := (mem_sdiff.mp hb).2
    have hsub : insert b (K.filter fun a => v ∈ a) ⊆ L3.filter fun a => v ∈ a := by
      intro a ha
      rcases mem_insert.mp ha with rfl | haK
      · exact mem_filter.mpr ⟨hbL3, hvb⟩
      · exact mem_filter.mpr ⟨hKL3 (mem_filter.mp haK).1, (mem_filter.mp haK).2⟩
    have hnotmem : b ∉ K.filter (fun a => v ∈ a) := fun h => hbnotK (mem_filter.mp h).1
    have hc := (card_le_card hsub).trans (hdeg3 v)
    rw [card_insert_of_notMem hnotmem, hdegK_eq3 v hvU] at hc
    omega
  have hdegR : ∀ v ∈ R, (rem.filter fun b => v ∈ b).card ≤ 2 := by
    intro v hvR
    let Sv := rem.filter fun b => v ∈ b
    have hpw : (Sv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
      intro a ha b hb hne
      refine disjoint_left.mpr fun x hxa hxb => ?_
      have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_sdiff.mp (mem_filter.mp ha).1).1
        b (mem_sdiff.mp (mem_filter.mp hb).1).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
    have hsub : Sv.biUnion (fun b => b.erase v) ⊆ R.erase v := by
      intro x hx
      obtain ⟨b, hbSv, hxb⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, hrem_sub b (mem_filter.mp hbSv).1 (mem_erase.mp hxb).2⟩
    have hc := card_le_card hsub
    rw [card_biUnion hpw, card_erase_of_mem hvR, hR_card] at hc
    have h2Sv : ∑ b ∈ Sv, (b.erase v).card = 2 * Sv.card := by
      calc _ = ∑ _b ∈ Sv, 2 := sum_congr rfl fun b hb => by
              rw [card_erase_of_mem (mem_filter.mp hb).2, hunif b (mem_sdiff.mp (mem_filter.mp hb).1).1]
        _ = 2 * Sv.card := by rw [sum_const, smul_eq_mul, mul_comm]
    change Sv.card ≤ 2; omega
  have hrem_cnt : 3 * rem.card ≤ 12 := by
    calc 3 * rem.card = ∑ _b ∈ rem, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ b ∈ rem, b.card := sum_congr rfl fun b hb => (hunif b (mem_sdiff.mp hb).1).symm
      _ = ∑ b ∈ rem, ∑ v ∈ R, if v ∈ b then 1 else 0 := sum_congr rfl fun b hb => by
            rw [← card_filter]
            have heq : R.filter (fun v => v ∈ b) = b := by
              ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hv => hrem_sub b hb hv
            rw [heq]
      _ = ∑ v ∈ R, ∑ b ∈ rem, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ v ∈ R, (rem.filter fun b => v ∈ b).card := sum_congr rfl fun v _ => by rw [card_filter]
      _ ≤ ∑ _v ∈ R, 2 := sum_le_sum hdegR
      _ = 12 := by rw [sum_const, smul_eq_mul, hR_card]
  have hrem_eq : rem.card = L3.card - K.card := card_sdiff_of_subset hKL3
  omega

set_option maxHeartbeats 1200000 in
/-- Self-contained Brooks 6-coloring for any intersection graph `S` of `|S| ≤ 13` blocks with `Δ ≤ 6` and no `K_7`. -/
private lemma exists_six_coloring (S : Finset Block13)
    (hScard : S.card ≤ 13)
    (hdeg6 : ∀ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ 6)
    (hnoK7 : ∀ K ⊆ S, K.card = 7 → ¬ (∀ a ∈ K, ∀ b ∈ K, (a ∩ b).Nonempty)) :
    ∃ c : ↑S → Fin 6, ∀ A B : ↑S, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  have hgeneral : ∀ n : ℕ, ∀ U : Finset Block13, U.card = n → U ⊆ S →
      ∃ c : ↑U → Fin 6, ∀ A B : ↑U, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hUcard hUS
      by_cases hle6 : U.card ≤ 6
      · let eqv : ↑U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
        refine ⟨fun A => ⟨(eqv A).1, by omega⟩, fun A B hne _ heq => hne (eqv.injective (Fin.ext (Fin.mk.inj heq)))⟩
      by_cases hlt6 : ∃ a ∈ U, ((U.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ 5
      · obtain ⟨a, haU, hdega⟩ := hlt6
        have her_card : (U.erase a).card < n := by rw [card_erase_of_mem haU]; omega
        obtain ⟨c', hc'⟩ := ih (U.erase a).card her_card (U.erase a) rfl ((erase_subset a U).trans hUS)
        let nbrs := (U.erase a).filter fun b => (a ∩ b).Nonempty
        let used : Finset (Fin 6) := nbrs.attach.image fun B => c' ⟨B.1, (mem_filter.mp B.2).1⟩
        have hused_lt : used.card < 6 := by
          have h1 : used.card ≤ nbrs.card := card_image_le.trans (by rw [card_attach])
          dsimp only [nbrs] at h1; omega
        have hex_col : ∃ col : Fin 6, col ∉ used := by
          by_contra hall; push Not at hall
          have hsub : (univ : Finset (Fin 6)) ⊆ used := fun col _ => hall col
          have := card_le_card hsub; rw [card_univ, Fintype.card_fin] at this; omega
        obtain ⟨col, hcol⟩ := hex_col
        refine ⟨fun B => if h : B.1 = a then col else c' ⟨B.1, mem_erase.mpr ⟨h, B.2⟩⟩, ?_⟩
        intro A B hne hinter
        by_cases hA : A.1 = a
        · have hB : B.1 ≠ a := fun h => hne (Subtype.ext (hA.trans h.symm))
          simp only [dif_pos hA, dif_neg hB]
          intro heq
          apply hcol
          refine mem_image.mpr ⟨⟨B.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hB, B.2⟩, hA ▸ hinter⟩⟩, mem_attach _ _, heq.symm⟩
        · by_cases hB : B.1 = a
          · simp only [dif_neg hA, dif_pos hB]
            intro heq
            apply hcol
            refine mem_image.mpr ⟨⟨A.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hA, A.2⟩, by rw [inter_comm]; exact hB ▸ hinter⟩⟩, mem_attach _ _, heq⟩
          · simp only [dif_neg hA, dif_neg hB]
            exact hc' ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
              (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑(U.erase a) → Block13) h))) hinter
      · have hreg6 : ∀ a ∈ U, ((U.erase a).filter fun b => (a ∩ b).Nonempty).card = 6 := by
          intro a haU
          have hge : 6 ≤ ((U.erase a).filter fun b => (a ∩ b).Nonempty).card := by
            by_contra hlt; exact hlt6 ⟨a, haU, by omega⟩
          have hle : ((U.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ 6 :=
            (card_le_card (filter_subset_filter _ (erase_subset_erase a hUS))).trans (hdeg6 a (hUS haU))
          omega
        have hUle13 : U.card ≤ 13 := (card_le_card hUS).trans hScard
        have hex_nonadj : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ¬ (x ∩ y).Nonempty := by
          by_contra hall; push Not at hall
          obtain ⟨a, haU⟩ := card_pos.mp (by omega : 0 < U.card)
          have hfilt_eq : (U.erase a).filter (fun b => (a ∩ b).Nonempty) = U.erase a := by
            ext b; simp only [mem_filter, and_iff_left_iff_imp]
            intro hb; exact hall a haU b (mem_of_mem_erase hb) (mem_erase.mp hb).1.symm
          have hU7 : U.card = 7 := by
            have := hreg6 a haU; rw [hfilt_eq, card_erase_of_mem haU] at this; omega
          exact hnoK7 U hUS hU7 fun a ha b hb => by
            by_cases hab : a = b
            · subst hab
              have hne_a : a.Nonempty := by
                have hpos : 0 < ((U.erase a).filter fun c => (a ∩ c).Nonempty).card := by rw [hreg6 a ha]; omega
                obtain ⟨c, hc⟩ := card_pos.mp hpos
                obtain ⟨v, hv⟩ := (mem_filter.mp hc).2
                exact ⟨v, (mem_inter.mp hv).1⟩
              simpa [inter_self] using hne_a
            · exact hall a ha b hb hab
        obtain ⟨x, hxU, y, hyU, hxy_ne, hxy_disj⟩ := hex_nonadj
        let Nx := (U.erase x).filter fun b => (x ∩ b).Nonempty
        let Ny := (U.erase y).filter fun b => (y ∩ b).Nonempty
        let V := (U.erase x).erase y
        have hV_card : V.card = U.card - 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hxy_ne.symm, hyU⟩), card_erase_of_mem hxU]; omega
        have hNx_sub : Nx ⊆ V := fun b hb => by
          have hbU : b ∈ U := mem_of_mem_erase (mem_filter.mp hb).1
          have hbx : b ≠ x := (mem_erase.mp (mem_filter.mp hb).1).1
          have hby : b ≠ y := fun h => hxy_disj (h ▸ (mem_filter.mp hb).2)
          exact mem_erase.mpr ⟨hby, mem_erase.mpr ⟨hbx, hbU⟩⟩
        have hNy_sub : Ny ⊆ V := fun b hb => by
          have hbU : b ∈ U := mem_of_mem_erase (mem_filter.mp hb).1
          have hby : b ≠ y := (mem_erase.mp (mem_filter.mp hb).1).1
          have hbx : b ≠ x := fun h => hxy_disj (by rw [inter_comm]; exact h ▸ (mem_filter.mp hb).2)
          exact mem_erase.mpr ⟨hby, mem_erase.mpr ⟨hbx, hbU⟩⟩
        have hNxy_ne : (Nx ∩ Ny).Nonempty := by
          have hu := card_union_add_card_inter Nx Ny
          have hle := card_le_card (union_subset hNx_sub hNy_sub)
          have hcx : Nx.card = 6 := hreg6 x hxU
          have hcy : Ny.card = 6 := hreg6 y hyU
          exact card_pos.mp (by omega)
        obtain ⟨z, hzxy⟩ := hNxy_ne
        have hzV : z ∈ V := hNx_sub (mem_inter.mp hzxy).1
        have hV_conn : ∀ A ⊆ V, A.Nonempty → (V \ A).Nonempty →
            ∃ a ∈ A, ∃ b ∈ V \ A, (a ∩ b).Nonempty := by
          intro A hAV hAne hBne
          by_contra hno_ex
          have hno_edge : ∀ a ∈ A, ∀ b ∈ V \ A, ¬ (a ∩ b).Nonempty := fun a ha b hb h => hno_ex ⟨a, ha, b, hb, h⟩
          let B := V \ A
          have hAB_sum : A.card + B.card = V.card := by
            have := card_sdiff_add_card_eq_card hAV; dsimp only [B]; omega
          have hdeg_xy : ∀ (W : Finset Block13), W ⊆ V →
              (∀ w ∈ W, ∀ v ∈ V \ W, ¬ (w ∩ v).Nonempty) →
              ∀ w ∈ W, 6 - (W.card - 1) ≤ (if w ∈ Nx then 1 else 0) + (if w ∈ Ny then 1 else 0) := by
            intro W hWV hiso w hwW
            have hwV : w ∈ V := hWV hwW
            have hwU : w ∈ U := mem_of_mem_erase (mem_of_mem_erase hwV)
            have hwx : w ≠ x := (mem_erase.mp (mem_of_mem_erase hwV)).1
            have hwy : w ≠ y := (mem_erase.mp hwV).1
            let Nw := (U.erase w).filter fun b => (w ∩ b).Nonempty
            have hNw_sub : Nw ⊆ (W.erase w) ∪ (if w ∈ Nx then {x} else ∅) ∪ (if w ∈ Ny then {y} else ∅) := by
              intro b hb
              have hbU : b ∈ U := mem_of_mem_erase (mem_filter.mp hb).1
              have hbw : b ≠ w := (mem_erase.mp (mem_filter.mp hb).1).1
              have hwb : (w ∩ b).Nonempty := (mem_filter.mp hb).2
              by_cases hbx : b = x
              · subst hbx
                have hwNx : w ∈ Nx := mem_filter.mpr ⟨mem_erase.mpr ⟨hwx, hwU⟩, by rw [inter_comm]; exact hwb⟩
                exact mem_union_left _ (mem_union_right _ (by simp [hwNx]))
              · by_cases hby : b = y
                · subst hby
                  have hwNy : w ∈ Ny := mem_filter.mpr ⟨mem_erase.mpr ⟨hwy, hwU⟩, by rw [inter_comm]; exact hwb⟩
                  exact mem_union_right _ (by simp [hwNy])
                · have hbV : b ∈ V := mem_erase.mpr ⟨hby, mem_erase.mpr ⟨hbx, hbU⟩⟩
                  by_cases hbW : b ∈ W
                  · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hbw, hbW⟩))
                  · exact (hiso w hwW b (mem_sdiff.mpr ⟨hbV, hbW⟩) hwb).elim
            have hc := (card_le_card hNw_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
            have hregw : Nw.card = 6 := hreg6 w hwU
            rw [card_erase_of_mem hwW] at hc
            have hix : (if w ∈ Nx then ({x} : Finset Block13) else ∅).card = if w ∈ Nx then 1 else 0 := by
              split_ifs <;> simp
            have hiy : (if w ∈ Ny then ({y} : Finset Block13) else ∅).card = if w ∈ Ny then 1 else 0 := by
              split_ifs <;> simp
            rw [hix, hiy] at hc
            omega
          have hB_iso : ∀ w ∈ B, ∀ v ∈ V \ B, ¬ (w ∩ v).Nonempty := by
            intro w hwB v hvVB hhit
            have hvA : v ∈ A := by
              have hvV := (mem_sdiff.mp hvVB).1
              have hvnotB := (mem_sdiff.mp hvVB).2
              by_contra hnotA; exact hvnotB (mem_sdiff.mpr ⟨hvV, hnotA⟩)
            exact hno_edge v hvA w hwB (by rw [inter_comm]; exact hhit)
          have hsum_xy : ∀ (W : Finset Block13), W ⊆ V →
              (∀ w ∈ W, ∀ v ∈ V \ W, ¬ (w ∩ v).Nonempty) →
              W.card * (7 - W.card) ≤ (W ∩ Nx).card + (W ∩ Ny).card := by
            intro W hWV hiso
            by_cases hW0 : W.card = 0
            · simp [hW0]
            · calc W.card * (7 - W.card) = ∑ _w ∈ W, (6 - (W.card - 1)) := by
                      rw [sum_const, smul_eq_mul]; congr 1; omega
                _ ≤ ∑ w ∈ W, ((if w ∈ Nx then 1 else 0) + (if w ∈ Ny then 1 else 0)) :=
                      sum_le_sum fun w hw => hdeg_xy W hWV hiso w hw
                _ = (∑ w ∈ W, if w ∈ Nx then 1 else 0) + (∑ w ∈ W, if w ∈ Ny then 1 else 0) := sum_add_distrib
                _ = (W ∩ Nx).card + (W ∩ Ny).card := by
                      rw [← card_filter, ← card_filter]
                      have h1 : W.filter (fun w => w ∈ Nx) = W ∩ Nx := by ext w; simp [mem_inter]
                      have h2 : W.filter (fun w => w ∈ Ny) = W ∩ Ny := by ext w; simp [mem_inter]
                      rw [h1, h2]
          have hA_bd := hsum_xy A hAV hno_edge
          have hB_bd := hsum_xy B sdiff_subset hB_iso
          have htot_xy : (A ∩ Nx).card + (B ∩ Nx).card + ((A ∩ Ny).card + (B ∩ Ny).card) ≤ 12 := by
            have hdx : Disjoint (A ∩ Nx) (B ∩ Nx) :=
              disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left
            have hdy : Disjoint (A ∩ Ny) (B ∩ Ny) :=
              disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left
            have hxle : ((A ∩ Nx) ∪ (B ∩ Nx)).card ≤ Nx.card :=
              card_le_card (union_subset inter_subset_right inter_subset_right)
            have hyle : ((A ∩ Ny) ∪ (B ∩ Ny)).card ≤ Ny.card :=
              card_le_card (union_subset inter_subset_right inter_subset_right)
            rw [card_union_of_disjoint hdx] at hxle
            rw [card_union_of_disjoint hdy] at hyle
            have hcx : Nx.card = 6 := hreg6 x hxU; have hcy : Ny.card = 6 := hreg6 y hyU; omega
          have hApos : 1 ≤ A.card := card_pos.mpr hAne
          have hBpos : 1 ≤ B.card := card_pos.mpr hBne
          have hA_ge6 : A.card ≤ 6 → 6 ≤ A.card * (7 - A.card) := by
            intro hle
            have : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 := by omega
            rcases this with h | h | h | h | h | h <;> simp [h]
          have hB_ge6 : B.card ≤ 6 → 6 ≤ B.card * (7 - B.card) := by
            intro hle
            have : B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4 ∨ B.card = 5 ∨ B.card = 6 := by omega
            rcases this with h | h | h | h | h | h <;> simp [h]
          have hA_ge5 : 5 ≤ A.card := by
            have h1 : (A ∩ Nx).card ≤ A.card := card_le_card inter_subset_left
            have h2 : (A ∩ Ny).card ≤ A.card := card_le_card inter_subset_left
            by_contra hlt
            have : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
            rcases this with h | h | h | h <;> (rw [h] at hA_bd h1 h2; omega)
          have hB_ge5 : 5 ≤ B.card := by
            have h1 : (B ∩ Nx).card ≤ B.card := card_le_card inter_subset_left
            have h2 : (B ∩ Ny).card ≤ B.card := card_le_card inter_subset_left
            by_contra hlt
            have : B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4 := by omega
            rcases this with h | h | h | h <;> (rw [h] at hB_bd h1 h2; omega)
          have hAle6 : A.card ≤ 6 := by omega
          have hBle6 : B.card ≤ 6 := by omega
          have hge16 : 16 ≤ A.card * (7 - A.card) + B.card * (7 - B.card) := by
            by_cases hA5 : A.card = 5
            · have := hB_ge6 hBle6; rw [hA5] at *; omega
            · have hB5 : B.card = 5 := by omega
              have := hA_ge6 hAle6; rw [hB5] at *; omega
          omega
        let step : Finset Block13 → Finset Block13 := fun R =>
          R ∪ V.filter fun v => ∃ u ∈ R, (u ∩ v).Nonempty
        let shell : ℕ → Finset Block13 := fun d => Nat.rec {z} (fun _ R => step R) d
        have hshell_sub : ∀ d, shell d ⊆ V := by
          intro d; induction d with
          | zero => exact singleton_subset_iff.mpr hzV
          | succ d ih => exact union_subset ih (filter_subset _ _)
        have hshell_mono : ∀ d, shell d ⊆ shell (d + 1) := fun _ => subset_union_left
        have hshell_ne : ∀ d, (shell d).Nonempty := by
          intro d; induction d with
          | zero => exact ⟨z, mem_singleton_self z⟩
          | succ d ih => obtain ⟨w, hw⟩ := ih; exact ⟨w, subset_union_left hw⟩
        have hshell_strict : ∀ d, shell d ≠ V → (shell d).card < (shell (d + 1)).card := by
          intro d hne
          have hAne : (shell d).Nonempty := hshell_ne d
          have hBne : (V \ shell d).Nonempty := by
            by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
            exact hne (Subset.antisymm (hshell_sub d) hem)
          obtain ⟨u, hu, v, hv, huv⟩ := hV_conn (shell d) (hshell_sub d) hAne hBne
          have hv1 : v ∈ shell (d + 1) := mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, u, hu, huv⟩)
          have hss : shell d ⊂ shell (d + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hshell_mono d, fun heq => (mem_sdiff.mp hv).2 (heq ▸ hv1)⟩
          exact card_lt_card hss
        have hshell_all : shell 13 = V := by
          apply Classical.byContradiction
          intro hne
          have hstep_ge : ∀ d ≤ 13, d + 1 ≤ (shell d).card := by
            intro d hd
            induction d with
            | zero => simp [shell]
            | succ d ih =>
              have hne_d : shell d ≠ V := fun h => by
                have hst : ∀ k, shell (d + k) = V := by
                  intro k; induction k with
                  | zero => exact h
                  | succ k ihk => exact Subset.antisymm (hshell_sub (d + (k + 1))) (by rw [← Nat.add_assoc]; exact ihk ▸ hshell_mono (d + k))
                have := hst (13 - d)
                rw [show d + (13 - d) = 13 by omega] at this
                exact hne this
              have := hshell_strict d hne_d
              have := ih (by omega)
              omega
          have h14 := hstep_ge 13 le_rfl
          have hle := card_le_card (hshell_sub 13)
          omega
        let Dset (v : Block13) : Finset ℕ := @Finset.filter ℕ (fun d => v ∈ shell d) (Classical.decPred _) (range 14)
        have hDset_mem : ∀ (v : Block13) (d : ℕ), d ∈ Dset v ↔ d < 14 ∧ v ∈ shell d := fun v d => by
          dsimp only [Dset]; rw [@Finset.mem_filter ℕ (fun d => v ∈ shell d) (Classical.decPred _) (range 14) d, mem_range]
        let dist0 (v : Block13) : ℕ :=
          if h : v ∈ V then (Dset v).min'
            ⟨13, (hDset_mem v 13).mpr ⟨by omega, hshell_all.symm ▸ h⟩⟩
          else 14
        have hdist_mem : ∀ v ∈ V, v ∈ shell (dist0 v) := fun v hv => by
          simp only [dist0, dif_pos hv]
          exact ((hDset_mem v _).mp (min'_mem (Dset v) _)).2
        have hdist_le : ∀ v ∈ V, ∀ d ≤ 13, v ∈ shell d → dist0 v ≤ d := fun v hv d hd hvd => by
          simp only [dist0, dif_pos hv]
          exact min'_le (Dset v) d ((hDset_mem v d).mpr ⟨by omega, hvd⟩)
        have hdist_z : dist0 z = 0 := Nat.eq_zero_of_le_zero (hdist_le z hzV 0 (by omega) (mem_singleton_self z))
        have hdist_prev : ∀ v ∈ V, v ≠ z → ∃ u ∈ V, dist0 u < dist0 v ∧ (u ∩ v).Nonempty := by
          intro v hv hne_z
          have hpos : 0 < dist0 v := by
            by_contra h0
            have hd0 : dist0 v = 0 := by omega
            have hm := hdist_mem v hv; rw [hd0] at hm
            exact hne_z (mem_singleton.mp hm)
          obtain ⟨d, hd⟩ : ∃ d, dist0 v = d + 1 := ⟨dist0 v - 1, by omega⟩
          have hv_sd1 : v ∈ shell (d + 1) := hd ▸ hdist_mem v hv
          have hlt14 : dist0 v < 14 := by
            simp only [dist0, dif_pos hv]
            exact ((hDset_mem v _).mp (min'_mem (Dset v) _)).1
          have hv_not_sd : v ∉ shell d := fun h => by
            have hle_d : dist0 v ≤ d := hdist_le v hv d (by omega) h
            omega
          rcases mem_union.mp hv_sd1 with h0 | h1
          · exact (hv_not_sd h0).elim
          · obtain ⟨_, u, hu, huv⟩ := mem_filter.mp h1
            have huV : u ∈ V := hshell_sub d hu
            have hdu : dist0 u ≤ d := hdist_le u huV d (by omega) hu
            exact ⟨u, huV, by omega, huv⟩
        have hbuild : ∀ k : ℕ, ∀ A ⊆ V, z ∈ A →
            (∀ v ∈ A, ∀ u ∈ V, dist0 u < dist0 v → u ∈ A) →
            (U \ A).card = k →
            ∃ c : ↑(U \ A) → Fin 6,
              (∀ B : ↑(U \ A), (B.1 = x ∨ B.1 = y) → c B = 0) ∧
              (∀ B₁ B₂ : ↑(U \ A), B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → c B₁ ≠ c B₂) := by
          intro k
          induction k with
          | zero =>
            intro A hAV _ _ hk0
            have hxnotA : x ∉ A := fun h => (mem_erase.mp (mem_of_mem_erase (hAV h))).1 rfl
            have hpos : 0 < (U \ A).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxU, hxnotA⟩⟩
            omega
          | succ k ih =>
            intro A hAV hzA hdown hk
            by_cases hA_eq_V : A = V
            · have hUV : U \ A = {x, y} := by
                rw [hA_eq_V]; ext b; simp only [V, mem_sdiff, mem_erase, mem_insert, mem_singleton]
                by_cases hbx : b = x <;> by_cases hby : b = y <;> simp [hbx, hby, hxU, hyU]
              refine ⟨fun _ => 0, fun _ _ => rfl, fun B₁ B₂ hne hinter => ?_⟩
              exfalso
              have h1 : B₁.1 = x ∨ B₁.1 = y := by have hm : B₁.1 ∈ ({x, y} : Finset Block13) := hUV ▸ B₁.2; simpa using hm
              have h2 : B₂.1 = x ∨ B₂.1 = y := by have hm : B₂.1 ∈ ({x, y} : Finset Block13) := hUV ▸ B₂.2; simpa using hm
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact hne (Subtype.ext (h1.trans h2.symm))
              · exact hxy_disj (h1 ▸ h2 ▸ hinter)
              · exact hxy_disj (by rw [inter_comm]; exact h1 ▸ h2 ▸ hinter)
              · exact hne (Subtype.ext (h1.trans h2.symm))
            · have hVA_ne : (V \ A).Nonempty := by
                by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
                exact hA_eq_V (Subset.antisymm hAV hem)
              obtain ⟨w, hwVA, hw_min⟩ := exists_min_image (V \ A) dist0 hVA_ne
              have hwV : w ∈ V := (mem_sdiff.mp hwVA).1
              have hwNotA : w ∉ A := (mem_sdiff.mp hwVA).2
              have hwU : w ∈ U := mem_of_mem_erase (mem_of_mem_erase hwV)
              have hw_ne_z : w ≠ z := fun h => hwNotA (h ▸ hzA)
              let A' := insert w A
              have hA'V : A' ⊆ V := insert_subset hwV hAV
              have hA'_down : ∀ v ∈ A', ∀ u ∈ V, dist0 u < dist0 v → u ∈ A' := by
                intro v hv u hu hlt
                rcases mem_insert.mp hv with rfl | hvA
                · by_cases huA : u ∈ A
                  · exact mem_insert_of_mem huA
                  · have hge := hw_min u (mem_sdiff.mpr ⟨hu, huA⟩); omega
                · exact mem_insert_of_mem (hdown v hvA u hu hlt)
              have hdiff_eq : U \ A = insert w (U \ A') := by
                ext b; simp only [A', mem_sdiff, mem_insert, not_or]
                by_cases hbw : b = w
                · subst hbw; simp [hwU, hwNotA]
                · simp [hbw]
              have hwnot : w ∉ U \ A' := fun h => (mem_sdiff.mp h).2 (mem_insert_self w A)
              have hcard_prev : (U \ A').card = k := by
                rw [hdiff_eq, card_insert_of_notMem hwnot] at hk; omega
              obtain ⟨c', hc'0, hc'prop⟩ := ih A' hA'V (mem_insert_of_mem hzA) hA'_down hcard_prev
              obtain ⟨u, huV, hdu_lt, huw⟩ := hdist_prev w hwV hw_ne_z
              have huA : u ∈ A := by
                by_contra huNotA; have hge := hw_min u (mem_sdiff.mpr ⟨huV, huNotA⟩); omega
              have huNotCol : u ∉ U \ A' := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem huA)
              have huU : u ∈ U := mem_of_mem_erase (mem_of_mem_erase huV)
              have huw_ne : u ≠ w := fun h => by subst h; omega
              let nbrs := (U \ A').filter fun b => (w ∩ b).Nonempty
              have hnbrs_le5 : nbrs.card ≤ 5 := by
                have hsub : nbrs ⊆ ((U.erase w).filter fun b => (w ∩ b).Nonempty).erase u := by
                  intro b hb
                  have hbUA' := (mem_filter.mp hb).1
                  have hwb := (mem_filter.mp hb).2
                  have hbu : b ≠ u := fun h => huNotCol (h ▸ hbUA')
                  have hbw : b ≠ w := fun h => hwnot (h ▸ hbUA')
                  exact mem_erase.mpr ⟨hbu, mem_filter.mpr ⟨mem_erase.mpr ⟨hbw, (mem_sdiff.mp hbUA').1⟩, hwb⟩⟩
                have hu_in : u ∈ (U.erase w).filter fun b => (w ∩ b).Nonempty :=
                  mem_filter.mpr ⟨mem_erase.mpr ⟨huw_ne, huU⟩, by rw [inter_comm]; exact huw⟩
                have hc := card_le_card hsub
                rw [card_erase_of_mem hu_in, hreg6 w hwU] at hc
                exact hc
              let used : Finset (Fin 6) := nbrs.attach.image fun B => c' ⟨B.1, (mem_filter.mp B.2).1⟩
              have hused_lt : used.card < 6 := by
                have h1 : used.card ≤ nbrs.card := card_image_le.trans (by rw [card_attach])
                omega
              have hex_col : ∃ col : Fin 6, col ∉ used := by
                by_contra hall; push Not at hall
                have hsub : (univ : Finset (Fin 6)) ⊆ used := fun col _ => hall col
                have := card_le_card hsub; rw [card_univ, Fintype.card_fin] at this; omega
              obtain ⟨col, hcol⟩ := hex_col
              have hw_ne_x : w ≠ x := (mem_erase.mp (mem_of_mem_erase hwV)).1
              have hw_ne_y : w ≠ y := (mem_erase.mp hwV).1
              have hmem_prev : ∀ b ∈ U \ A, b ≠ w → b ∈ U \ A' := fun b hb hne => by
                rw [hdiff_eq] at hb; rcases mem_insert.mp hb with rfl | h; exact (hne rfl).elim; exact h
              refine ⟨fun B => if h : B.1 = w then col else c' ⟨B.1, hmem_prev B.1 B.2 h⟩, ?_, ?_⟩
              · intro B hxy
                have hne : B.1 ≠ w := by rcases hxy with h | h <;> rw [h] <;> [exact hw_ne_x.symm; exact hw_ne_y.symm]
                simp only [dif_neg hne]
                exact hc'0 ⟨B.1, hmem_prev B.1 B.2 hne⟩ hxy
              · intro B₁ B₂ hne hinter
                by_cases h1 : B₁.1 = w
                · have h2 : B₂.1 ≠ w := fun h => hne (Subtype.ext (h1.trans h.symm))
                  simp only [dif_pos h1, dif_neg h2]
                  intro heq
                  apply hcol
                  exact mem_image.mpr ⟨⟨B₂.1, mem_filter.mpr ⟨hmem_prev B₂.1 B₂.2 h2, h1 ▸ hinter⟩⟩, mem_attach _ _, heq.symm⟩
                · by_cases h2 : B₂.1 = w
                  · simp only [dif_neg h1, dif_pos h2]
                    intro heq
                    apply hcol
                    exact mem_image.mpr ⟨⟨B₁.1, mem_filter.mpr ⟨hmem_prev B₁.1 B₁.2 h1, by rw [inter_comm]; exact h2 ▸ hinter⟩⟩, mem_attach _ _, heq⟩
                  · simp only [dif_neg h1, dif_neg h2]
                    exact hc'prop ⟨B₁.1, hmem_prev B₁.1 B₁.2 h1⟩ ⟨B₂.1, hmem_prev B₂.1 B₂.2 h2⟩
                      (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑(U \ A') → Block13) h))) hinter
        have hAz_sub : ({z} : Finset Block13) ⊆ V := singleton_subset_iff.mpr hzV
        have hAz_down : ∀ v ∈ ({z} : Finset Block13), ∀ u ∈ V, dist0 u < dist0 v → u ∈ ({z} : Finset Block13) := by
          intro v hv u _ hlt; rw [mem_singleton.mp hv, hdist_z] at hlt; omega
        obtain ⟨c', hc'0, hc'prop⟩ := hbuild (U \ {z}).card {z} hAz_sub (mem_singleton_self z) hAz_down rfl
        have hUz_eq : U \ {z} = U.erase z := sdiff_singleton_eq_erase z U
        let Nz := (U.erase z).filter fun b => (z ∩ b).Nonempty
        have hxNz : x ∈ Nz := mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hzV)).1.symm, hxU⟩,
          by rw [inter_comm]; exact (mem_filter.mp (mem_inter.mp hzxy).1).2⟩
        have hyNz : y ∈ Nz := mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hzV).1.symm, hyU⟩,
          by rw [inter_comm]; exact (mem_filter.mp (mem_inter.mp hzxy).2).2⟩
        let used : Finset (Fin 6) := Nz.attach.image fun B => c' ⟨B.1, hUz_eq.symm ▸ (mem_filter.mp B.2).1⟩
        have hused_le5 : used.card ≤ 5 := by
          have hsub : used ⊆ (Nz.erase y).attach.image fun B => c' ⟨B.1, hUz_eq.symm ▸ (mem_filter.mp (mem_of_mem_erase B.2)).1⟩ := by
            intro col hcol
            obtain ⟨⟨b, hb⟩, _, rfl⟩ := mem_image.mp hcol
            by_cases hby : b = y
            · have hcx0 : c' ⟨x, hUz_eq.symm ▸ (mem_filter.mp hxNz).1⟩ = 0 := hc'0 _ (Or.inl rfl)
              have hcb0 : c' ⟨b, hUz_eq.symm ▸ (mem_filter.mp hb).1⟩ = 0 := hc'0 _ (Or.inr hby)
              rw [hcb0, ← hcx0]
              exact mem_image.mpr ⟨⟨x, mem_erase.mpr ⟨hxy_ne, hxNz⟩⟩, mem_attach _ _, rfl⟩
            · exact mem_image.mpr ⟨⟨b, mem_erase.mpr ⟨hby, hb⟩⟩, mem_attach _ _, rfl⟩
          have hc := (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]))
          rw [card_erase_of_mem hyNz, hreg6 z (mem_of_mem_erase (mem_of_mem_erase hzV))] at hc
          exact hc
        have hex_col : ∃ col : Fin 6, col ∉ used := by
          by_contra hall; push Not at hall
          have hsub : (univ : Finset (Fin 6)) ⊆ used := fun col _ => hall col
          have := card_le_card hsub; rw [card_univ, Fintype.card_fin] at this; omega
        obtain ⟨col, hcol⟩ := hex_col
        refine ⟨fun B => if h : B.1 = z then col else c' ⟨B.1, hUz_eq.symm ▸ mem_erase.mpr ⟨h, B.2⟩⟩, ?_⟩
        intro A B hne hinter
        by_cases hA : A.1 = z
        · have hB : B.1 ≠ z := fun h => hne (Subtype.ext (hA.trans h.symm))
          simp only [dif_pos hA, dif_neg hB]
          intro heq; apply hcol
          exact mem_image.mpr ⟨⟨B.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hB, B.2⟩, hA ▸ hinter⟩⟩, mem_attach _ _, heq.symm⟩
        · by_cases hB : B.1 = z
          · simp only [dif_neg hA, dif_pos hB]
            intro heq; apply hcol
            exact mem_image.mpr ⟨⟨A.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hA, A.2⟩, by rw [inter_comm]; exact hB ▸ hinter⟩⟩, mem_attach _ _, heq⟩
          · simp only [dif_neg hA, dif_neg hB]
            exact hc'prop ⟨A.1, hUz_eq.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, hUz_eq.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩
              (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑(U \ {z}) → Block13) h))) hinter
  exact hgeneral S.card S rfl Subset.rfl

/-- Rebalance a 6-coloring of `L3` (`|L3| = 12`) so every color class has at most 3 blocks. -/
private lemma exists_balanced_six_coloring (L3 : Finset Block13)
    (hunif : ∀ b ∈ L3, b.card = 3)
    (hcard12 : L3.card = 12)
    (c0 : ↑L3 → Fin 6)
    (hc0 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c0 A ≠ c0 B) :
    ∃ c : ↑L3 → Fin 6,
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
      (∀ col : Fin 6, (L3.attach.filter fun A => c A = col).card ≤ 3) := by
  let bad (c : ↑L3 → Fin 6) : ℕ := (univ.filter fun col : Fin 6 => 4 ≤ (L3.attach.filter fun A => c A = col).card).card
  have hstep : ∀ k : ℕ, ∀ c : ↑L3 → Fin 6,
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
      bad c ≤ k →
      ∃ c' : ↑L3 → Fin 6,
        (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B) ∧
        (∀ col : Fin 6, (L3.attach.filter fun A => c' A = col).card ≤ 3) := by
    intro k
    induction k with
    | zero =>
      intro c hc hbad0
      refine ⟨c, hc, fun col => ?_⟩
      by_contra hgt
      have hpos : 0 < bad c := card_pos.mpr ⟨col, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
      omega
    | succ k ih =>
      intro c hc hbad
      by_cases h0 : bad c = 0
      · exact ih c hc (by omega)
      · obtain ⟨col0, hcol0⟩ := card_pos.mp (by omega : 0 < bad c)
        have h4 : 4 ≤ (L3.attach.filter fun A => c A = col0).card := (mem_filter.mp hcol0).2
        have hsum_all : ∑ col : Fin 6, (L3.attach.filter fun A => c A = col).card = 12 := by
          rw [← card_biUnion]
          · have hbi : univ.biUnion (fun col : Fin 6 => L3.attach.filter fun A => c A = col) = L3.attach := by
              ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach, iff_true]
              exact ⟨c A, rfl⟩
            rw [hbi, card_attach, hcard12]
          · intro c1 _ c2 _ hne
            exact disjoint_left.mpr fun A h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        have hex1 : ∃ col1 : Fin 6, col1 ≠ col0 ∧ (L3.attach.filter fun A => c A = col1).card ≤ 1 := by
          by_contra hall; push Not at hall
          have hge2 : ∀ col ∈ (univ : Finset (Fin 6)).erase col0, 2 ≤ (L3.attach.filter fun A => c A = col).card :=
            fun col hcol => hall col (mem_erase.mp hcol).1
          have hrest : 10 ≤ ∑ col ∈ (univ : Finset (Fin 6)).erase col0, (L3.attach.filter fun A => c A = col).card := by
            calc 10 = ∑ _col ∈ (univ : Finset (Fin 6)).erase col0, 2 := by
                  rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ col0), card_univ, Fintype.card_fin]
              _ ≤ _ := sum_le_sum hge2
          have htot := add_sum_erase univ (fun col : Fin 6 => (L3.attach.filter fun A => c A = col).card) (mem_univ col0)
          omega
        obtain ⟨col1, hne10, hle1⟩ := hex1
        let C0 := L3.attach.filter fun A => c A = col0
        let C1 := L3.attach.filter fun A => c A = col1
        have hC0_ge4 : 4 ≤ C0.card := h4
        have hC1_le1 : C1.card ≤ 1 := hle1
        have hexA0 : ∃ A0 ∈ C0, ∀ B ∈ C1, ¬ (A0.1 ∩ B.1).Nonempty := by
          by_cases hC1_0 : C1.card = 0
          · obtain ⟨A0, hA0⟩ := card_pos.mp (by omega : 0 < C0.card)
            exact ⟨A0, hA0, fun B hB => (by have := card_pos.mpr ⟨B, hB⟩; omega)⟩
          · have hC1_1 : C1.card = 1 := by omega
            obtain ⟨B1, hB1_eq⟩ := card_eq_one.mp hC1_1
            have hpw : (C0 : Set ↑L3).PairwiseDisjoint (fun A => A.1) := by
              intro A₁ h1 A₂ h2 hne
              show Disjoint A₁.1 A₂.1
              rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
              intro hhit
              exact hc A₁ A₂ hne hhit ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
            by_contra hall; push Not at hall
            have hhit : ∀ A ∈ C0, (A.1 ∩ B1.1).Nonempty := fun A hA => by
              obtain ⟨B, hB, hh⟩ := hall A hA
              have hBB1 : B = B1 := mem_singleton.mp (by rw [← hB1_eq]; exact hB)
              rw [hBB1] at hh; exact hh
            let f : ↑L3 → Fin 13 := fun A => if h : A ∈ C0 then (hhit A h).choose else ⟨0, by decide⟩
            have hmaps : Set.MapsTo f (C0 : Set ↑L3) (B1.1 : Set (Fin 13)) := by
              intro A hA
              have hA' : A ∈ C0 := mem_coe.mp hA
              show f A ∈ B1.1; dsimp only [f]; rw [dif_pos hA']
              exact (mem_inter.mp (hhit A hA').choose_spec).2
            have hinj : Set.InjOn f (C0 : Set ↑L3) := by
              intro A₁ h1 A₂ h2 heq
              have h1' : A₁ ∈ C0 := mem_coe.mp h1
              have h2' : A₂ ∈ C0 := mem_coe.mp h2
              dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
              by_contra hne
              have hm1 := (mem_inter.mp (hhit A₁ h1').choose_spec).1
              have hm2 := (mem_inter.mp (hhit A₂ h2').choose_spec).1
              exact disjoint_left.mp (hpw h1 h2 hne) hm1 (heq ▸ hm2)
            have hc_le := card_le_card_of_injOn f hmaps hinj
            rw [hunif B1.1 B1.2] at hc_le
            omega
        obtain ⟨A0, hA0C0, hA0_disj⟩ := hexA0
        have hC0_le4 : C0.card ≤ 4 := by
          have hpw : (C0 : Set ↑L3).PairwiseDisjoint (fun A => A.1) := by
            intro A₁ h1 A₂ h2 hne
            show Disjoint A₁.1 A₂.1
            rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
            intro hhit
            exact hc A₁ A₂ hne hhit ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
          have h3 : 3 * C0.card ≤ 13 := by
            calc 3 * C0.card = ∑ _A ∈ C0, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ = ∑ A ∈ C0, A.1.card := sum_congr rfl fun A _ => (hunif A.1 A.2).symm
              _ = (C0.biUnion fun A => A.1).card := (card_biUnion hpw).symm
              _ ≤ (univ : Finset (Fin 13)).card := card_le_card (subset_univ _)
              _ = 13 := by rw [card_univ, Fintype.card_fin]
          omega
        let c1 : ↑L3 → Fin 6 := fun A => if A = A0 then col1 else c A
        have hc1_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c1 A ≠ c1 B := by
          intro A B hne hinter
          by_cases hA : A = A0
          · have hB : B ≠ A0 := fun h => hne (hA.trans h.symm)
            simp only [c1, if_pos hA, if_neg hB]
            intro heq
            exact hA0_disj B (mem_filter.mpr ⟨mem_attach _ _, heq.symm⟩) (hA ▸ hinter)
          · by_cases hB : B = A0
            · simp only [c1, if_neg hA, if_pos hB]
              intro heq
              exact hA0_disj A (mem_filter.mpr ⟨mem_attach _ _, heq⟩) (by rw [inter_comm]; exact hB ▸ hinter)
            · simp only [c1, if_neg hA, if_neg hB]; exact hc A B hne hinter
        have hbad_lt : bad c1 < bad c := by
          have hsub : (univ.filter fun col : Fin 6 => 4 ≤ (L3.attach.filter fun A => c1 A = col).card) ⊆
              (univ.filter fun col : Fin 6 => 4 ≤ (L3.attach.filter fun A => c A = col).card).erase col0 := by
            intro col hcol
            have hge4 := (mem_filter.mp hcol).2
            have hcol_ne0 : col ≠ col0 := by
              intro h; rw [h] at hge4
              have heq : (L3.attach.filter fun A => c1 A = col0) = C0.erase A0 := by
                ext A; simp only [c1, C0, mem_filter, mem_attach, true_and, mem_erase]
                by_cases hA : A = A0
                · simp [hA, hne10]
                · simp [hA]
              rw [heq, card_erase_of_mem hA0C0] at hge4; omega
            have hcol_ne1 : col ≠ col1 := by
              intro h; rw [h] at hge4
              have heq : (L3.attach.filter fun A => c1 A = col1) = insert A0 C1 := by
                ext A; simp only [c1, C1, mem_filter, mem_attach, true_and, mem_insert]
                by_cases hA : A = A0
                · simp [hA]
                · simp [hA]
              have hle2 : (insert A0 C1).card ≤ C1.card + 1 := card_insert_le A0 C1
              rw [heq] at hge4; omega
            have heq : (L3.attach.filter fun A => c1 A = col) = (L3.attach.filter fun A => c A = col) := by
              ext A; simp only [c1, mem_filter, mem_attach, true_and]
              by_cases hA : A = A0
              · simp [hA, hcol_ne1.symm, (mem_filter.mp hA0C0).2, hcol_ne0.symm]
              · simp [hA]
            rw [heq] at hge4
            exact mem_erase.mpr ⟨hcol_ne0, mem_filter.mpr ⟨mem_univ _, hge4⟩⟩
          have hc_le := card_le_card hsub
          rw [card_erase_of_mem hcol0] at hc_le
          have hpos : 0 < bad c := card_pos.mpr ⟨col0, hcol0⟩
          dsimp only [bad] at hpos ⊢; omega
        exact ih c1 hc1_prop (by omega)
  exact hstep 6 c0 hc0 (by
    have : bad c0 ≤ (univ : Finset (Fin 6)).card := card_le_card (filter_subset _ _)
    rw [card_univ, Fintype.card_fin] at this; exact this)

private lemma acyclic_of_card_le_two (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Finset (Fin 13)) (hT2 : T.card ≤ 2) :
    ∀ B, B ⊆ T → B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨x, hxB⟩
  refine ⟨x, hxB, ?_⟩
  have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ (B.erase x).image (fun y => ({x, y} : Block13)) := by
    intro e he
    obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
    have her : (e.erase x).card = 1 := by rw [card_erase_of_mem hxe, hE2 e heE]
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp her
    have hy_mem : y ∈ e.erase x := hy_eq ▸ mem_singleton_self y
    have hyx : y ≠ x := (mem_erase.mp hy_mem).1
    have hye : y ∈ e := (mem_erase.mp hy_mem).2
    refine mem_image.mpr ⟨y, mem_erase.mpr ⟨hyx, heB hye⟩, ?_⟩
    ext z; simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl); exact hxe; exact hye
    · intro hze
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr (mem_singleton.mp (hy_eq ▸ mem_erase.mpr ⟨hzx, hze⟩))
  have hc := (card_le_card hsub).trans card_image_le
  have hB2 : B.card ≤ 2 := (card_le_card hBT).trans hT2
  rw [card_erase_of_mem hxB] at hc; omega

private lemma acyclic_of_card_le_three_missing (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Finset (Fin 13)) (u v : Fin 13) (huT : u ∈ T) (hvT : v ∈ T) (huv : u ≠ v)
    (hT3 : T.card ≤ 3) (hmiss : ({u, v} : Block13) ∉ E) :
    ∀ B, B ⊆ T → B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  by_cases hB2 : B.card ≤ 2
  · exact acyclic_of_card_le_two E hE2 B hB2 B Subset.rfl hBne
  · have hBeq : B = T := eq_of_subset_of_card_le hBT (by omega)
    subst hBeq
    refine ⟨u, huT, ?_⟩
    have hsub : (E.filter fun e => u ∈ e ∧ e ⊆ B) ⊆ ((B.erase u).erase v).image (fun y => ({u, y} : Block13)) := by
      intro e he
      obtain ⟨heE, hue, heT⟩ := mem_filter.mp he
      have her : (e.erase u).card = 1 := by rw [card_erase_of_mem hue, hE2 e heE]
      obtain ⟨y, hy_eq⟩ := card_eq_one.mp her
      have hy_mem : y ∈ e.erase u := hy_eq ▸ mem_singleton_self y
      have hyu : y ≠ u := (mem_erase.mp hy_mem).1
      have hye : y ∈ e := (mem_erase.mp hy_mem).2
      have he_eq : ({u, y} : Block13) = e := by
        ext z; simp only [mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl); exact hue; exact hye
        · intro hze
          by_cases hzu : z = u
          · exact Or.inl hzu
          · exact Or.inr (mem_singleton.mp (hy_eq ▸ mem_erase.mpr ⟨hzu, hze⟩))
      have hyv : y ≠ v := fun h => hmiss (h ▸ he_eq ▸ heE)
      exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hyv, mem_erase.mpr ⟨hyu, heT hye⟩⟩, he_eq⟩
    have hc := (card_le_card hsub).trans card_image_le
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hvT⟩), card_erase_of_mem huT] at hc
    omega

set_option maxHeartbeats 2400000 in
/-- Algebraic closure of `n = 13`, `n_4 = 0` (`∀ b ∈ L, b.card ≤ 3`), `12 ≤ |L_3| ≤ 13`, `Δ_3 ≤ 3` via `hMcore`. -/
theorem absurd_of_all_triples_deg3_le_3 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter (fun b => 3 ≤ b.card), a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hge12 : 12 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hle13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hdeg3 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 3) :
    False := by
  set L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hunif : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have h1 := (mem_filter.mp hb).2; have h2 := hb3 b (mem_filter.mp hb).1; omega
  have hlin3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  have hdeg_L3 : ∀ a ∈ L3, ((L3.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ 6 := by
    intro a ha
    have hsub : (L3.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
        a.biUnion fun v => (L3.erase a).filter fun b => v ∈ b := by
      intro b hb
      obtain ⟨v, hv⟩ := (mem_filter.mp hb).2
      exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_inter.mp hv).2⟩⟩
    calc ((L3.erase a).filter fun b => (a ∩ b).Nonempty).card
        ≤ ∑ v ∈ a, ((L3.erase a).filter fun b => v ∈ b).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _v ∈ a, 2 := sum_le_sum fun v hva => by
            have heq : (L3.erase a).filter (fun b => v ∈ b) = (L3.filter fun b => v ∈ b).erase a := by
              ext b; simp only [mem_filter, mem_erase]; tauto
            rw [heq, card_erase_of_mem (mem_filter.mpr ⟨ha, hva⟩)]
            have := hdeg3 v; omega
      _ = 6 := by rw [sum_const, smul_eq_mul, hunif a ha]
  obtain ⟨c0, hc0⟩ := exists_six_coloring L3 hle13 hdeg_L3 (no_K7_of_deg3_le_3 L3 hunif hlin3 hge12 hdeg3)
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let d2 (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  have hd2_eq : ∀ v : Fin 13, d2 v + 2 * d3 v = 12 := by
    intro v
    let Lv := L.filter fun b => v ∈ b
    have hpw : (Lv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
      intro a ha b hb hne
      refine disjoint_left.mpr fun x hxa hxb => ?_
      have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
    have hcov_v : Lv.biUnion (fun b => b.erase v) = univ.erase v := by
      ext x; simp only [mem_biUnion, Lv, mem_filter, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨_, _, hxv, _⟩; exact hxv
      · intro hxv; obtain ⟨e, heL, hve, hxe⟩ := hcov v x hxv.symm
        exact ⟨e, ⟨heL, hve⟩, hxv, hxe⟩
    have h12 : ∑ b ∈ Lv, (b.erase v).card = 12 := by
      rw [← card_biUnion hpw, hcov_v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    let Lv2 := L.filter fun e => e.card = 2 ∧ v ∈ e
    let Lv3 := L3.filter fun b => v ∈ b
    have hLv_eq : Lv = Lv2 ∪ Lv3 := by
      ext b; simp only [Lv, Lv2, Lv3, L3, mem_union, mem_filter]
      constructor
      · rintro ⟨hbL, hvb⟩; have := hsize b hbL; have := hb3 b hbL
        by_cases h2 : b.card = 2
        · exact Or.inl ⟨hbL, h2, hvb⟩
        · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
      · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
    have hdisj : Disjoint Lv2 Lv3 := disjoint_left.mpr fun b h1 h2 => by
      have := (mem_filter.mp h1).2.1; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
    rw [hLv_eq, sum_union hdisj] at h12
    have hs2 : ∑ b ∈ Lv2, (b.erase v).card = d2 v := by
      calc _ = ∑ _b ∈ Lv2, 1 := sum_congr rfl fun b hb => by
              rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
        _ = d2 v := by simp [Lv2, d2]
    have hs3 : ∑ b ∈ Lv3, (b.erase v).card = 2 * d3 v := by
      calc _ = ∑ _b ∈ Lv3, 2 := sum_congr rfl fun b hb => by
              rw [card_erase_of_mem (mem_filter.mp hb).2, hunif b (mem_filter.mp hb).1]
        _ = 2 * d3 v := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hM2_le : ∀ v : Fin 13, (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ d2 v := fun v =>
    card_le_card (filter_subset_filter _ hML)
  have hsum_d3 : ∑ v : Fin 13, d3 v = 3 * L3.card := by
    calc ∑ v : Fin 13, d3 v = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by dsimp only [d3]; rw [card_filter]
      _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by rw [← card_filter]; simp
      _ = ∑ _b ∈ L3, 3 := sum_congr rfl hunif
      _ = 3 * L3.card := by rw [sum_const, smul_eq_mul, mul_comm]
  by_cases hL3_13 : L3.card = 13
  · apply hnoMAF
    refine ⟨6, c0, fun _ => ∅, hc0, fun _ _ h => (notMem_empty _ h).elim, fun _ _ h => (notMem_empty _ h).elim, ?_, ?_⟩
    · intro v
      have h3v : d3 v = 3 := by
        by_contra hne
        have hlt : d3 v ≤ 2 := by have : d3 v ≤ 3 := hdeg3 v; omega
        have hsum_lt : ∑ w : Fin 13, d3 w < 39 := by
          rw [← add_sum_erase univ d3 (mem_univ v)]
          have hrest : ∑ w ∈ univ.erase v, d3 w ≤ 36 := by
            calc _ ≤ ∑ _w ∈ univ.erase v, 3 := sum_le_sum fun w _ => hdeg3 w
              _ = 36 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
          omega
        omega
      have hbi : (Finset.univ.biUnion (fun _ : Fin 6 => (∅ : Finset Block13))) = ∅ := by ext e; simp
      rw [hbi, sdiff_empty]
      have := hM2_le v; have := hd2_eq v; omega
    · intro B hB ⟨v, hvB⟩
      have hv13 := (mem_filter.mp (hB hvB)).2
      have h3v : d3 v = 3 := by
        by_contra hne
        have hlt : d3 v ≤ 2 := by have : d3 v ≤ 3 := hdeg3 v; omega
        have hsum_lt : ∑ w : Fin 13, d3 w < 39 := by
          rw [← add_sum_erase univ d3 (mem_univ v)]
          have hrest : ∑ w ∈ univ.erase v, d3 w ≤ 36 := by
            calc _ ≤ ∑ _w ∈ univ.erase v, 3 := sum_le_sum fun w _ => hdeg3 w
              _ = 36 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
          omega
        omega
      have hbi : (Finset.univ.biUnion (fun _ : Fin 6 => (∅ : Finset Block13))) = ∅ := by ext e; simp
      rw [hbi, sdiff_empty] at hv13
      have := hM2_le v; have := hd2_eq v; omega
  have hL3_12 : L3.card = 12 := by omega
  obtain ⟨c3, hc3, hbal⟩ := exists_balanced_six_coloring L3 hunif hL3_12 c0 hc0
  let S (col : Fin 6) : Finset (Fin 13) := (L3.attach.filter fun A => c3 A = col).biUnion fun A => A.1
  have hS_card : ∀ col : Fin 6, (S col).card ≤ 9 := fun col => by
    calc (S col).card ≤ ∑ A ∈ L3.attach.filter (fun A => c3 A = col), A.1.card := card_biUnion_le
      _ = ∑ _A ∈ L3.attach.filter (fun A => c3 A = col), 3 := sum_congr rfl fun A _ => hunif A.1 A.2
      _ ≤ 9 := by rw [sum_const, smul_eq_mul]; have := hbal col; omega
  have hS_cnt_v : ∀ v : Fin 13, (univ.filter fun col : Fin 6 => v ∈ S col).card = d3 v := by
    intro v
    refine card_bij (fun col hcol => (Classical.choose (mem_biUnion.mp (mem_filter.mp hcol).2)).1) ?_ ?_ ?_
    · intro col hcol
      have hspec := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp hcol).2)
      exact mem_filter.mpr ⟨(Classical.choose (mem_biUnion.mp (mem_filter.mp hcol).2)).2, hspec.2⟩
    · intro c1 h1 c2 h2 heq
      have s1 := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp h1).2)
      have s2 := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp h2).2)
      have hAeq : Classical.choose (mem_biUnion.mp (mem_filter.mp h1).2) =
          Classical.choose (mem_biUnion.mp (mem_filter.mp h2).2) := Subtype.ext heq
      have hc1 := (mem_filter.mp s1.1).2
      have hc2 := (mem_filter.mp s2.1).2
      rw [← hc1, ← hc2, hAeq]
    · intro b hb
      have hbL3 := (mem_filter.mp hb).1
      have hvb := (mem_filter.mp hb).2
      let col := c3 ⟨b, hbL3⟩
      have hvS : v ∈ S col := mem_biUnion.mpr ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
      have hcol_mem : col ∈ univ.filter (fun c : Fin 6 => v ∈ S c) := mem_filter.mpr ⟨mem_univ col, hvS⟩
      refine ⟨col, hcol_mem, ?_⟩
      set A := Classical.choose (mem_biUnion.mp (mem_filter.mp hcol_mem).2)
      have hspec := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp hcol_mem).2)
      by_contra hne
      exact hc3 A ⟨b, hbL3⟩ (fun h => hne (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨hspec.2, hvb⟩⟩
        (mem_filter.mp hspec.1).2
  let G2N (v : Fin 13) : Finset (Fin 13) := (univ.erase v).filter fun w => ({v, w} : Block13) ∈ L
  have hG2N_card : ∀ v : Fin 13, (G2N v).card = d2 v := by
    intro v
    refine card_bij (fun w _ => ({v, w} : Block13)) ?_ ?_ ?_
    · intro w hw
      have hne : w ≠ v := (mem_erase.mp (mem_filter.mp hw).1).1
      exact mem_filter.mpr ⟨(mem_filter.mp hw).2, card_pair hne.symm, mem_insert_self v {w}⟩
    · intro w1 h1 w2 h2 heq
      have hne1 : w1 ≠ v := (mem_erase.mp (mem_filter.mp h1).1).1
      have hmem : w1 ∈ ({v, w2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self w1)
      rcases mem_insert.mp hmem with rfl | h
      · exact (hne1 rfl).elim
      · exact mem_singleton.mp h
    · intro e he
      obtain ⟨heL, he2, hve⟩ := mem_filter.mp he
      obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hve, he2] : (e.erase v).card = 1)
      have hwm : w ∈ e.erase v := hw_eq ▸ mem_singleton_self w
      have hwv : w ≠ v := (mem_erase.mp hwm).1
      have hwe : w ∈ e := (mem_erase.mp hwm).2
      have he_eq : ({v, w} : Block13) = e := by
        ext z; simp only [mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl); exact hve; exact hwe
        · intro hze; by_cases hzv : z = v; exact Or.inl hzv
          exact Or.inr (mem_singleton.mp (hw_eq ▸ mem_erase.mpr ⟨hzv, hze⟩))
      exact ⟨w, mem_filter.mpr ⟨mem_erase.mpr ⟨hwv, mem_univ w⟩, he_eq.symm ▸ heL⟩, he_eq⟩
  have hM2_sdiff_le : ∀ (N : Fin 6 → Finset Block13) (v : Fin 13) (E : Finset Block13),
      E ⊆ L.filter (fun e => e.card = 2 ∧ v ∈ e) →
      E ⊆ univ.biUnion N →
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ d2 v - E.card := by
    intro N v E hEL hEN
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ E := by
      intro e he
      exact mem_sdiff.mpr ⟨filter_subset_filter _ hML (mem_sdiff.mp he).1, fun h => (mem_sdiff.mp he).2 (hEN h)⟩
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset hEL] at hc
    exact hc
  have hdisj_of_notS : ∀ (N : Fin 6 → Finset Block13),
      (∀ col e, e ∈ N col → Disjoint e (S col)) →
      ∀ A e, e ∈ N (c3 A) → Disjoint A.1 e := by
    intro N hNS A e he
    have hsub : A.1 ⊆ S (c3 A) := fun x hx =>
      mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hx⟩
    exact (hNS (c3 A) e he).symm.mono_left hsub
  have hE2_rem : ∀ (N : Fin 6 → Finset Block13), ∀ e ∈ (M.filter fun e => e.card = 2) \ univ.biUnion N, e.card = 2 :=
    fun _ e he => (mem_filter.mp (mem_sdiff.mp he).1).2
  have hdef_sum : ∑ v : Fin 13, (3 - d3 v) = 3 := by
    have h1 : (∑ v : Fin 13, (3 - d3 v)) + ∑ v : Fin 13, d3 v = ∑ _v : Fin 13, 3 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => by have : d3 v ≤ 3 := hdeg3 v; omega
    have h39 : ∑ _v : Fin 13, (3 : ℕ) = 39 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    omega
  -- Profile (a): exists v0 with d3 v0 = 0
  by_cases hprof_a : ∃ v0 : Fin 13, d3 v0 = 0
  · obtain ⟨v0, hv0⟩ := hprof_a
    have hother3 : ∀ v : Fin 13, v ≠ v0 → d3 v = 3 := by
      intro v hne
      have h1 := add_sum_erase univ (fun w => 3 - d3 w) (mem_univ v0)
      rw [hv0] at h1
      have hrest0 : ∑ w ∈ univ.erase v0, (3 - d3 w) = 0 := by omega
      have hv0' : 3 - d3 v = 0 := (sum_eq_zero_iff.mp hrest0) v (mem_erase.mpr ⟨hne, mem_univ v⟩)
      have : d3 v ≤ 3 := hdeg3 v; omega
    have hG2N_v0 : G2N v0 = univ.erase v0 := eq_of_subset_of_card_le (filter_subset _ _) (by
      rw [hG2N_card v0, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]; have := hd2_eq v0; omega)
    let t : Fin 6 → Finset (Fin 13) := fun col => (univ.erase v0) \ S col
    have hv0_notS : ∀ col : Fin 6, v0 ∉ S col := fun col h => by
      have hpos : 0 < (univ.filter fun c : Fin 6 => v0 ∈ S c).card := card_pos.mpr ⟨col, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      rw [hS_cnt_v v0] at hpos; omega
    have hhall : ∀ A : Finset (Fin 6), A.card ≤ (A.biUnion t).card := by
      intro A
      by_cases hA0 : A.card = 0
      · omega
      · by_cases hA3 : A.card ≤ 3
        · obtain ⟨col, hcol⟩ := card_pos.mp (by omega : 0 < A.card)
          have hsub : t col ⊆ A.biUnion t := subset_biUnion_of_mem t hcol
          have htc : 3 ≤ (t col).card := by
            have hs : S col ⊆ univ.erase v0 := fun w hw => mem_erase.mpr ⟨fun h => hv0_notS col (h ▸ hw), mem_univ w⟩
            rw [show t col = (univ.erase v0) \ S col from rfl, card_sdiff_of_subset hs,
                card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
            have := hS_card col; omega
          have := card_le_card hsub; omega
        · have hbi_eq : A.biUnion t = univ.erase v0 := by
            refine Subset.antisymm (biUnion_subset.mpr fun _ _ => sdiff_subset) fun w hw => ?_
            have hwne : w ≠ v0 := (mem_erase.mp hw).1
            have hex_c : ∃ col ∈ A, w ∉ S col := by
              by_contra hall; push Not at hall
              have hsub : A ⊆ univ.filter fun col : Fin 6 => w ∈ S col := fun col hc =>
                mem_filter.mpr ⟨mem_univ _, hall col hc⟩
              have hc := card_le_card hsub
              rw [hS_cnt_v w, hother3 w hwne] at hc; omega
            obtain ⟨col, hcolA, hwnotS⟩ := hex_c
            exact mem_biUnion.mpr ⟨col, hcolA, mem_sdiff.mpr ⟨hw, hwnotS⟩⟩
          rw [hbi_eq, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
          have : A.card ≤ 6 := (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_fin])
          omega
    obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hhall
    let N : Fin 6 → Finset Block13 := fun col => {({v0, f col} : Block13)}
    have hE_card : (univ.image fun col : Fin 6 => ({v0, f col} : Block13)).card = 6 := by
      rw [card_image_of_injective]
      · rw [card_univ, Fintype.card_fin]
      · intro c1 c2 heq
        have h1ne : f c1 ≠ v0 := (mem_erase.mp (mem_sdiff.mp (hft c1)).1).1
        dsimp only at heq
        have hm : f c1 ∈ ({v0, f c2} : Block13) := by rw [← heq]; exact mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp hm with h | h
        · exact (h1ne h).elim
        · exact hfinj (mem_singleton.mp h)
    have hv0_deg : ((M.filter fun e => e.card = 2 ∧ v0 ∈ e) \ univ.biUnion N).card ≤ 6 := by
      have hEL : univ.image (fun col : Fin 6 => ({v0, f col} : Block13)) ⊆ L.filter (fun e => e.card = 2 ∧ v0 ∈ e) := by
        intro e he; obtain ⟨col, _, rfl⟩ := mem_image.mp he
        have hmem : f col ∈ G2N v0 := hG2N_v0.symm ▸ (mem_sdiff.mp (hft col)).1
        have hne : f col ≠ v0 := (mem_erase.mp (mem_filter.mp hmem).1).1
        exact mem_filter.mpr ⟨(mem_filter.mp hmem).2, card_pair hne.symm, mem_insert_self v0 _⟩
      have hEN : univ.image (fun col : Fin 6 => ({v0, f col} : Block13)) ⊆ univ.biUnion N := by
        intro e he; obtain ⟨col, _, rfl⟩ := mem_image.mp he
        exact mem_biUnion.mpr ⟨col, mem_univ col, mem_singleton_self _⟩
      have hle := hM2_sdiff_le N v0 _ hEL hEN
      rw [hE_card] at hle; have := hd2_eq v0; omega
    apply hnoMAF
    refine ⟨6, c3, N, hc3, ?_, ?_, ?_, ?_⟩
    · intro col e1 h1 e2 h2 hne; rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact (hne rfl).elim
    · refine hdisj_of_notS N fun col e he => ?_
      rw [mem_singleton.mp he]
      refine disjoint_left.mpr fun w hw hwS => ?_
      rcases mem_insert.mp hw with rfl | h
      · exact hv0_notS col hwS
      · exact (mem_sdiff.mp (hft col)).2 (mem_singleton.mp h ▸ hwS)
    · intro v
      by_cases hvv0 : v = v0
      · subst hvv0; omega
      · have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
        have := hother3 v hvv0; have := hd2_eq v; simp at hle; omega
    · intro B hB ⟨v, hvB⟩
      have hv13 := (mem_filter.mp (hB hvB)).2
      by_cases hvv0 : v = v0
      · subst hvv0; omega
      · have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
        have := hother3 v hvv0; have := hd2_eq v; simp at hle; omega
  have hfree_sum : ∀ (v : Fin 13) (C : Finset (Fin 6)),
      ∑ col ∈ C, (G2N v \ S col).card ≥ (G2N v).card * (C.card - 3) := by
    intro v C
    calc ∑ col ∈ C, (G2N v \ S col).card
        = ∑ col ∈ C, ∑ w ∈ G2N v, if w ∉ S col then 1 else 0 := sum_congr rfl fun col _ => by
            rw [← card_filter]; congr 1; ext w; simp [mem_sdiff]
      _ = ∑ w ∈ G2N v, ∑ col ∈ C, if w ∉ S col then 1 else 0 := sum_comm
      _ ≥ ∑ _w ∈ G2N v, (C.card - 3) := sum_le_sum fun w _ => by
            rw [← card_filter]
            have h1 : (C.filter fun col => w ∉ S col).card + (C.filter fun col => w ∈ S col).card = C.card := by
              have hdisj_c : Disjoint (C.filter fun col => w ∉ S col) (C.filter fun col => w ∈ S col) :=
                disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
              rw [← card_union_of_disjoint hdisj_c]
              congr 1; ext c; simp only [mem_union, mem_filter]; tauto
            have h2 : (C.filter fun col => w ∈ S col).card ≤ 3 := by
              calc _ ≤ (univ.filter fun col : Fin 6 => w ∈ S col).card := card_le_card (filter_subset_filter _ (subset_univ C))
                _ = d3 w := hS_cnt_v w
                _ ≤ 3 := hdeg3 w
            omega
      _ = (G2N v).card * (C.card - 3) := by rw [sum_const, smul_eq_mul]
  -- Profile (b): exists v0 with d3 v0 = 1 (and unique v1 != v0 with d3 v1 = 2)
  by_cases hprof_b : ∃ v0 : Fin 13, d3 v0 = 1
  · obtain ⟨v0, hv0⟩ := hprof_b
    have hrest1 : ∑ w ∈ univ.erase v0, (3 - d3 w) = 1 := by
      have h1 := add_sum_erase univ (fun w => 3 - d3 w) (mem_univ v0)
      rw [hv0] at h1; omega
    have hex_v1 : ∃ v1 ∈ univ.erase v0, d3 v1 = 2 := by
      by_contra hall; push Not at hall
      have hzero : ∑ w ∈ univ.erase v0, (3 - d3 w) = 0 := sum_eq_zero fun w hw => by
        have hne0 : d3 w ≠ 0 := fun h => hprof_a ⟨w, h⟩
        have hne1 : d3 w ≠ 1 := fun h => by
          have hle := single_le_sum (f := fun z => 3 - d3 z) (fun _ _ => Nat.zero_le _) hw
          rw [h] at hle; omega
        have hne2 : d3 w ≠ 2 := hall w hw
        have := hdeg3 w; omega
      omega
    obtain ⟨v1, hv1_er, hv1⟩ := hex_v1
    have hv10 : v1 ≠ v0 := (mem_erase.mp hv1_er).1
    have hother3 : ∀ v : Fin 13, v ≠ v0 → v ≠ v1 → d3 v = 3 := by
      intro v hv0' hv1'
      have h1 := add_sum_erase (univ.erase v0) (fun w => 3 - d3 w) hv1_er
      rw [hv1] at h1
      have hrest0 : ∑ w ∈ (univ.erase v0).erase v1, (3 - d3 w) = 0 := by omega
      have h0 := (sum_eq_zero_iff.mp hrest0) v (mem_erase.mpr ⟨hv1', mem_erase.mpr ⟨hv0', mem_univ v⟩⟩)
      have : d3 v ≤ 3 := hdeg3 v; omega
    let C1 := univ.filter fun col : Fin 6 => v1 ∉ S col
    have hC1_card : C1.card = 4 := by
      have h1 : C1.card + (univ.filter fun col : Fin 6 => v1 ∈ S col).card = 6 := by
        rw [← card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 =>
          (mem_filter.mp (show c ∈ univ.filter (fun col : Fin 6 => v1 ∉ S col) from h1)).2 (mem_filter.mp h2).2)]
        have hu : C1 ∪ (univ.filter fun col : Fin 6 => v1 ∈ S col) = univ := by ext c; simp only [C1, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em' _
        rw [hu, card_univ, Fintype.card_fin]
      rw [hS_cnt_v v1, hv1] at h1; omega
    have hsum1 := hfree_sum v1 C1
    rw [hG2N_card v1, hC1_card] at hsum1
    have hd2_v1 : d2 v1 = 8 := by have := hd2_eq v1; omega
    -- Pick c1 ∈ C1 and w1 ∈ (G2N v1 \ S c1).erase v0 (sum >= 8 - 4 = 4 >= 1!)
    have hex_c1w1 : ∃ c1 ∈ C1, ∃ w1 ∈ (G2N v1 \ S c1).erase v0, True := by
      by_contra hall; push Not at hall
      have hle4 : ∑ col ∈ C1, (G2N v1 \ S col).card ≤ 4 := by
        calc ∑ col ∈ C1, (G2N v1 \ S col).card
            ≤ ∑ _col ∈ C1, 1 := sum_le_sum fun col hcol => by
                have hsub : G2N v1 \ S col ⊆ {v0} := fun w hw => by
                  by_contra hne
                  exact hall col hcol w (mem_erase.mpr ⟨mem_singleton.not.mp hne, hw⟩)
                exact (card_le_card hsub).trans (by simp)
          _ = 4 := by rw [sum_const, smul_eq_mul, hC1_card]
      omega
    obtain ⟨c1, hc1C1, w1, hw1_er, _⟩ := hex_c1w1
    have hw1_ne_v0 : w1 ≠ v0 := (mem_erase.mp hw1_er).1
    have hw1 : w1 ∈ G2N v1 \ S c1 := (mem_erase.mp hw1_er).2
    have hw1_G2 : w1 ∈ G2N v1 := (mem_sdiff.mp hw1).1
    have hw1_notS : w1 ∉ S c1 := (mem_sdiff.mp hw1).2
    have hw1_ne_v1 : w1 ≠ v1 := (mem_erase.mp (mem_filter.mp hw1_G2).1).1
    let C0 := univ.filter fun col : Fin 6 => v0 ∉ S col
    have hC0_card : C0.card = 5 := by
      have h1 : C0.card + (univ.filter fun col : Fin 6 => v0 ∈ S col).card = 6 := by
        rw [← card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 =>
          (mem_filter.mp (show c ∈ univ.filter (fun col : Fin 6 => v0 ∉ S col) from h1)).2 (mem_filter.mp h2).2)]
        have hu : C0 ∪ (univ.filter fun col : Fin 6 => v0 ∈ S col) = univ := by ext c; simp only [C0, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em' _
        rw [hu, card_univ, Fintype.card_fin]
      rw [hS_cnt_v v0, hv0] at h1; omega
    have hd2_v0 : d2 v0 = 10 := by have := hd2_eq v0; omega
    let avail (col : Fin 6) : Finset (Fin 13) :=
      if col = c1 then (G2N v0 \ S col) \ {v1, w1} else G2N v0 \ S col
    let t15 : ↑C0 → Finset (Fin 15) := fun col =>
      (avail col.1).image (fun w => ⟨w.1, by omega⟩) ∪ {⟨13, by decide⟩, ⟨14, by decide⟩}
    have hhall15 : ∀ A : Finset ↑C0, A.card ≤ (A.biUnion t15).card := by
      intro A
      by_cases hA0 : A.card = 0
      · omega
      · by_cases hA2 : A.card ≤ 2
        · obtain ⟨col, hcol⟩ := card_pos.mp (by omega : 0 < A.card)
          have hsub : ({⟨13, by decide⟩, ⟨14, by decide⟩} : Finset (Fin 15)) ⊆ A.biUnion t15 :=
            subset_union_right.trans (subset_biUnion_of_mem t15 hcol)
          have hc := card_le_card hsub
          rw [card_pair (by decide)] at hc; omega
        · let Acols : Finset (Fin 6) := A.image Subtype.val
          have hAc_card : Acols.card = A.card := card_image_of_injective _ Subtype.val_injective
          have hbi_eq : (A.biUnion t15).card = (Acols.biUnion avail).card + 2 := by
            have h1 : A.biUnion t15 = (Acols.biUnion avail).image (fun w : Fin 13 => (⟨w.1, by omega⟩ : Fin 15)) ∪
                {⟨13, by decide⟩, ⟨14, by decide⟩} := by
              ext x; simp only [t15, Acols, mem_biUnion, mem_union, mem_image, mem_insert, mem_singleton]
              constructor
              · rintro ⟨a, haA, (⟨w, hw, rfl⟩ | h13 | h14)⟩
                · exact Or.inl ⟨w, ⟨a.1, ⟨a, haA, rfl⟩, hw⟩, rfl⟩
                · exact Or.inr (Or.inl h13)
                · exact Or.inr (Or.inr h14)
              · rintro (⟨w, ⟨col, ⟨a, haA, rfl⟩, hw⟩, rfl⟩ | h13 | h14)
                · exact ⟨a, haA, Or.inl ⟨w, hw, rfl⟩⟩
                · obtain ⟨a, haA⟩ := card_pos.mp (by omega : 0 < A.card); exact ⟨a, haA, Or.inr (Or.inl h13)⟩
                · obtain ⟨a, haA⟩ := card_pos.mp (by omega : 0 < A.card); exact ⟨a, haA, Or.inr (Or.inr h14)⟩
            have hd : Disjoint ((Acols.biUnion avail).image (fun w : Fin 13 => (⟨w.1, by omega⟩ : Fin 15)))
                {⟨13, by decide⟩, ⟨14, by decide⟩} := by
              refine disjoint_left.mpr fun x h1 h2 => ?_
              obtain ⟨w, _, rfl⟩ := mem_image.mp h1
              rcases mem_insert.mp h2 with h | h
              · have h13 : w.1 = 13 := congrArg (Fin.val : Fin 15 → ℕ) h; omega
              · have h14 : w.1 = 14 := congrArg (Fin.val : Fin 15 → ℕ) (mem_singleton.mp h); omega
            rw [h1, card_union_of_disjoint hd, card_pair (by decide), card_image_of_injective]
            intro a b h; exact Fin.ext (Fin.mk.inj h)
          rw [hbi_eq]
          have hAc_le5 : Acols.card ≤ 5 := by
            have : Acols ⊆ C0 := fun col hc => by obtain ⟨a, _, rfl⟩ := mem_image.mp hc; exact a.2
            exact (card_le_card this).trans (by omega)
          by_contra hlt
          let Ua := Acols.biUnion avail
          have hUa_le : Ua.card + 2 < Acols.card := by dsimp only [Ua]; omega
          let Rw := G2N v0 \ Ua
          have hRw_ge : 10 - Ua.card ≤ Rw.card := by
            have h1 : (G2N v0).card ≤ Rw.card + Ua.card := by
              have hsub : G2N v0 ⊆ Rw ∪ Ua := fun w hw => by
                by_cases h : w ∈ Ua; exact mem_union_right _ h; exact mem_union_left _ (mem_sdiff.mpr ⟨hw, h⟩)
              exact (card_le_card hsub).trans (card_union_le _ _)
            rw [hG2N_card v0] at h1; omega
          let A' := Acols.erase c1
          have hA'_ge : Acols.card - 1 ≤ A'.card := by
            by_cases hc1in : c1 ∈ Acols
            · rw [card_erase_of_mem hc1in]
            · dsimp only [A']; rw [erase_eq_of_notMem hc1in]; omega
          have hRw_in_all : ∀ col ∈ A', Rw ⊆ S col := by
            intro col hcol w hw
            have hcolA : col ∈ Acols := mem_of_mem_erase hcol
            have hcolne : col ≠ c1 := (mem_erase.mp hcol).1
            by_contra hwnotS
            have hwav : w ∈ avail col := by
              dsimp only [avail]; rw [if_neg hcolne]; exact mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1, hwnotS⟩
            exact (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨col, hcolA, hwav⟩)
          by_cases hA'4 : 4 ≤ A'.card
          · obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < Rw.card)
            have hsub : A' ⊆ univ.filter fun col : Fin 6 => w ∈ S col := fun col hc =>
              mem_filter.mpr ⟨mem_univ _, hRw_in_all col hc hw⟩
            have hc := card_le_card hsub
            rw [hS_cnt_v w] at hc; have : d3 w ≤ 3 := hdeg3 w; omega
          · by_cases hA'3 : A'.card = 3
            · by_cases hc1in : c1 ∈ Acols
              · have hRw_sub : (Rw \ {v1, w1}) ⊆ S c1 := by
                  intro w hw
                  have hwRw := (mem_sdiff.mp hw).1
                  have hwnot12 := (mem_sdiff.mp hw).2
                  by_contra hwnotS
                  have hwav : w ∈ avail c1 := by
                    dsimp only [avail]; rw [if_pos rfl]
                    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hwRw).1, hwnotS⟩, hwnot12⟩
                  exact (mem_sdiff.mp hwRw).2 (mem_biUnion.mpr ⟨c1, hc1in, hwav⟩)
                have hRw12_pos : 0 < (Rw \ {v1, w1}).card := by
                  have h1 : Rw.card ≤ (Rw \ {v1, w1}).card + ({v1, w1} : Finset (Fin 13)).card := by
                    have hsub : Rw ⊆ (Rw \ {v1, w1}) ∪ {v1, w1} := fun w hw => by
                      by_cases h : w ∈ ({v1, w1} : Finset (Fin 13)); exact mem_union_right _ h; exact mem_union_left _ (mem_sdiff.mpr ⟨hw, h⟩)
                    exact (card_le_card hsub).trans (card_union_le _ _)
                  have h2 : ({v1, w1} : Finset (Fin 13)).card ≤ 2 := card_insert_le _ _
                  omega
                obtain ⟨w, hw⟩ := card_pos.mp hRw12_pos
                have hsub : Acols ⊆ univ.filter fun col : Fin 6 => w ∈ S col := fun col hc => by
                  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                  by_cases hcc1 : col = c1
                  · exact hcc1 ▸ hRw_sub hw
                  · exact hRw_in_all col (mem_erase.mpr ⟨hcc1, hc⟩) (mem_sdiff.mp hw).1
                have hc := card_le_card hsub
                have hAc4 : Acols.card = 4 := by
                  have hce := card_erase_of_mem hc1in
                  dsimp only [A'] at hA'3; omega
                rw [hS_cnt_v w] at hc; have : d3 w ≤ 3 := hdeg3 w; omega
              · have hAeq : Acols.card = 3 := by dsimp only [A'] at hA'3; rw [erase_eq_of_notMem hc1in] at hA'3; exact hA'3
                obtain ⟨col, hcol⟩ := card_pos.mp (by omega : 0 < A'.card)
                have hc := (card_le_card (hRw_in_all col hcol)).trans (hS_card col)
                omega
            · obtain ⟨col, hcol⟩ := card_pos.mp (by omega : 0 < A'.card)
              have hc := (card_le_card (hRw_in_all col hcol)).trans (hS_card col)
              omega
    obtain ⟨f15, hf15_inj, hf15_mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t15).mp hhall15
    let goodC0 : Finset ↑C0 := univ.filter fun col => (f15 col).1 < 13
    have hgood_ge3 : 3 ≤ goodC0.card := by
      let badC0 := univ.filter fun col : ↑C0 => 13 ≤ (f15 col).1
      have hbad_le2 : badC0.card ≤ 2 := by
        have hsub : badC0.image f15 ⊆ {⟨13, by decide⟩, ⟨14, by decide⟩} := by
          intro x hx; obtain ⟨col, hcol, rfl⟩ := mem_image.mp hx
          have hge := (mem_filter.mp hcol).2
          have hlt := (f15 col).2
          have : (f15 col).1 = 13 ∨ (f15 col).1 = 14 := by omega
          rcases this with h | h
          · exact (Fin.ext h : f15 col = ⟨13, by decide⟩) ▸ mem_insert_self _ _
          · exact (Fin.ext h : f15 col = ⟨14, by decide⟩) ▸ mem_insert_of_mem (mem_singleton_self _)
        have hc := (card_le_card hsub).trans (card_insert_le _ _)
        rw [card_image_of_injective _ hf15_inj] at hc; simpa using hc
      have hsum : goodC0.card + badC0.card = C0.card := by
        rw [← card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
        have hu : goodC0 ∪ badC0 = univ := by
          ext x; simp only [goodC0, badC0, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
        rw [hu, card_univ, Fintype.card_coe]
      omega
    let wOf (col : Fin 6) : Option (Fin 13) :=
      if h : col ∈ C0 then
        if hlt : (f15 ⟨col, h⟩).1 < 13 then some ⟨(f15 ⟨col, h⟩).1, hlt⟩ else none
      else none
    have hwOf_avail : ∀ col w, wOf col = some w → col ∈ C0 ∧ w ∈ avail col := by
      intro col w hw
      dsimp only [wOf] at hw
      split_ifs at hw with hC hlt
      have heq : (⟨(f15 ⟨col, hC⟩).1, hlt⟩ : Fin 13) = w := Option.some.inj hw
      have hmem := hf15_mem ⟨col, hC⟩
      rcases mem_union.mp hmem with h1 | h2
      · obtain ⟨w', hw', hww'⟩ := mem_image.mp h1
        have hw'eq : w' = w := by
          apply Fin.ext; rw [← heq]
          exact (congrArg (Fin.val : Fin 15 → ℕ) hww' : w'.1 = (f15 ⟨col, hC⟩).1)
        exact ⟨hC, hw'eq ▸ hw'⟩
      · rcases mem_insert.mp h2 with h | h
        · have h13 : (f15 ⟨col, hC⟩).1 = 13 := congrArg (Fin.val : Fin 15 → ℕ) h; omega
        · have h14 : (f15 ⟨col, hC⟩).1 = 14 := congrArg (Fin.val : Fin 15 → ℕ) (mem_singleton.mp h); omega
    have hwOf_inj : ∀ c1' c2' w, wOf c1' = some w → wOf c2' = some w → c1' = c2' := by
      intro c1' c2' w h1 h2
      dsimp only [wOf] at h1 h2
      split_ifs at h1 with hC1 hlt1
      split_ifs at h2 with hC2 hlt2
      have hv1' : (f15 ⟨c1', hC1⟩).1 = w.1 := congrArg Fin.val (Option.some.inj h1)
      have hv2' : (f15 ⟨c2', hC2⟩).1 = w.1 := congrArg Fin.val (Option.some.inj h2)
      have hfeq : f15 ⟨c1', hC1⟩ = f15 ⟨c2', hC2⟩ := Fin.ext (hv1'.trans hv2'.symm)
      exact congrArg Subtype.val (hf15_inj hfeq)
    let N : Fin 6 → Finset Block13 := fun col =>
      (if col = c1 then {({v1, w1} : Block13)} else ∅) ∪
      (match wOf col with | some w => {({v0, w} : Block13)} | none => ∅)
    let Ev0' : Finset Block13 := goodC0.attach.image fun col =>
      ({v0, ⟨(f15 col.1).1, (mem_filter.mp col.2).2⟩} : Block13)
    have hEv0'_card : 3 ≤ Ev0'.card := by
      rw [card_image_of_injective]
      · rw [card_attach]; exact hgood_ge3
      · intro a b heq
        have hwa_av : (⟨(f15 a.1).1, (mem_filter.mp a.2).2⟩ : Fin 13) ∈ avail a.1.1 := by
          have hw : wOf a.1.1 = some ⟨(f15 a.1).1, (mem_filter.mp a.2).2⟩ := by
            dsimp only [wOf]; rw [dif_pos a.1.2, dif_pos (mem_filter.mp a.2).2]
          exact (hwOf_avail _ _ hw).2
        have hwa_G2 : (⟨(f15 a.1).1, (mem_filter.mp a.2).2⟩ : Fin 13) ∈ G2N v0 := by
          dsimp only [avail] at hwa_av; split_ifs at hwa_av
          · exact (mem_sdiff.mp (mem_sdiff.mp hwa_av).1).1
          · exact (mem_sdiff.mp hwa_av).1
        have hwa_ne : (⟨(f15 a.1).1, (mem_filter.mp a.2).2⟩ : Fin 13) ≠ v0 := (mem_erase.mp (mem_filter.mp hwa_G2).1).1
        dsimp only at heq
        have hmem : (⟨(f15 a.1).1, (mem_filter.mp a.2).2⟩ : Fin 13) ∈
            ({v0, ⟨(f15 b.1).1, (mem_filter.mp b.2).2⟩} : Block13) := by
          rw [← heq]; exact mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp hmem with h | h
        · exact (hwa_ne h).elim
        · have hEqFin : (⟨(f15 a.1).1, (mem_filter.mp a.2).2⟩ : Fin 13) =
              ⟨(f15 b.1).1, (mem_filter.mp b.2).2⟩ := mem_singleton.mp h
          have hval : (f15 a.1).1 = (f15 b.1).1 := congrArg (Fin.val : Fin 13 → ℕ) hEqFin
          exact Subtype.ext (hf15_inj (Fin.ext hval))
    have hv0_deg : ((M.filter fun e => e.card = 2 ∧ v0 ∈ e) \ univ.biUnion N).card ≤ 7 := by
      have hEL : Ev0' ⊆ L.filter (fun e => e.card = 2 ∧ v0 ∈ e) := by
        intro e he; obtain ⟨a, _, rfl⟩ := mem_image.mp he
        have hw : wOf a.1.1 = some ⟨(f15 a.1).1, (mem_filter.mp a.2).2⟩ := by
          dsimp only [wOf]; rw [dif_pos a.1.2, dif_pos (mem_filter.mp a.2).2]
        have hwa_av := (hwOf_avail _ _ hw).2
        have hwa_G2 : (⟨(f15 a.1).1, (mem_filter.mp a.2).2⟩ : Fin 13) ∈ G2N v0 := by
          dsimp only [avail] at hwa_av; split_ifs at hwa_av
          · exact (mem_sdiff.mp (mem_sdiff.mp hwa_av).1).1
          · exact (mem_sdiff.mp hwa_av).1
        have hne : (⟨(f15 a.1).1, (mem_filter.mp a.2).2⟩ : Fin 13) ≠ v0 := (mem_erase.mp (mem_filter.mp hwa_G2).1).1
        exact mem_filter.mpr ⟨(mem_filter.mp hwa_G2).2, card_pair hne.symm, mem_insert_self v0 _⟩
      have hEN : Ev0' ⊆ univ.biUnion N := by
        intro e he; obtain ⟨a, _, rfl⟩ := mem_image.mp he
        have hw : wOf a.1.1 = some ⟨(f15 a.1).1, (mem_filter.mp a.2).2⟩ := by
          dsimp only [wOf]; rw [dif_pos a.1.2, dif_pos (mem_filter.mp a.2).2]
        refine mem_biUnion.mpr ⟨a.1.1, mem_univ _, mem_union_right _ ?_⟩
        rw [hw]; exact mem_singleton_self _
      have hle := hM2_sdiff_le N v0 Ev0' hEL hEN
      omega
    have hv1_deg : ((M.filter fun e => e.card = 2 ∧ v1 ∈ e) \ univ.biUnion N).card ≤ 7 := by
      have hEL : ({({v1, w1} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v1 ∈ e) :=
        singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw1_G2).2, card_pair hw1_ne_v1.symm, mem_insert_self v1 _⟩)
      have hEN : ({({v1, w1} : Block13)} : Finset Block13) ⊆ univ.biUnion N :=
        singleton_subset_iff.mpr (mem_biUnion.mpr ⟨c1, mem_univ _, mem_union_left _ (by simp)⟩)
      have hle := hM2_sdiff_le N v1 _ hEL hEN
      rw [card_singleton] at hle; omega
    apply hnoMAF
    refine ⟨6, c3, N, hc3, ?_, ?_, ?_, ?_⟩
    · intro col e1 h1 e2 h2 hne
      rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_union.mp h2 with h2a | h2b
      · split_ifs at h1a h2a with hc
        · rw [mem_singleton.mp h1a, mem_singleton.mp h2a] at hne; exact (hne rfl).elim
        · exact (notMem_empty _ h1a).elim
      · split_ifs at h1a with hc
        · subst hc; rw [mem_singleton.mp h1a]
          cases hwo : wOf col with
          | none => simp [hwo] at h2b
          | some w =>
            simp only [hwo, mem_singleton] at h2b; rw [h2b]
            have ⟨_, hwav⟩ := hwOf_avail col w hwo
            dsimp only [avail] at hwav; rw [if_pos rfl] at hwav
            have hwnot12 := (mem_sdiff.mp hwav).2
            refine disjoint_left.mpr fun x hx1 hx2 => ?_
            rcases mem_insert.mp hx1 with rfl | hx1'
            · rcases mem_insert.mp hx2 with h | h
              · exact hv10 h
              · exact hwnot12 (mem_singleton.mp h ▸ mem_insert_self x {w1})
            · rw [mem_singleton.mp hx1'] at hx2
              rcases mem_insert.mp hx2 with h | h
              · exact hw1_ne_v0 h
              · exact hwnot12 (mem_singleton.mp h ▸ mem_insert_of_mem (mem_singleton_self w1))
        · exact (notMem_empty _ h1a).elim
      · split_ifs at h2a with hc
        · subst hc; rw [mem_singleton.mp h2a]
          cases hwo : wOf col with
          | none => simp [hwo] at h1b
          | some w =>
            simp only [hwo, mem_singleton] at h1b; rw [h1b]
            have ⟨_, hwav⟩ := hwOf_avail col w hwo
            dsimp only [avail] at hwav; rw [if_pos rfl] at hwav
            have hwnot12 := (mem_sdiff.mp hwav).2
            refine disjoint_right.mpr fun x hx1 hx2 => ?_
            rcases mem_insert.mp hx1 with rfl | hx1'
            · rcases mem_insert.mp hx2 with h | h
              · exact hv10 h
              · exact hwnot12 (mem_singleton.mp h ▸ mem_insert_self x {w1})
            · rw [mem_singleton.mp hx1'] at hx2
              rcases mem_insert.mp hx2 with h | h
              · exact hw1_ne_v0 h
              · exact hwnot12 (mem_singleton.mp h ▸ mem_insert_of_mem (mem_singleton_self w1))
        · exact (notMem_empty _ h2a).elim
      · cases hwo : wOf col with
        | none => simp [hwo] at h1b
        | some w => simp only [hwo, mem_singleton] at h1b h2b; rw [h1b, h2b] at hne; exact (hne rfl).elim
    · refine hdisj_of_notS N fun col e he => ?_
      rcases mem_union.mp he with h1 | h2
      · split_ifs at h1 with hc
        · subst hc; rw [mem_singleton.mp h1]
          refine disjoint_left.mpr fun x hx hxS => ?_
          rcases mem_insert.mp hx with rfl | hx'
          · exact (mem_filter.mp hc1C1).2 hxS
          · exact hw1_notS (mem_singleton.mp hx' ▸ hxS)
        · exact (notMem_empty _ h1).elim
      · cases hwo : wOf col with
        | none => simp [hwo] at h2
        | some w =>
          simp only [hwo, mem_singleton] at h2; rw [h2]
          have ⟨hC, hwav⟩ := hwOf_avail col w hwo
          have hwnotS : w ∉ S col := by
            dsimp only [avail] at hwav; split_ifs at hwav
            · exact (mem_sdiff.mp (mem_sdiff.mp hwav).1).2
            · exact (mem_sdiff.mp hwav).2
          refine disjoint_left.mpr fun x hx hxS => ?_
          rcases mem_insert.mp hx with rfl | hx'
          · exact (mem_filter.mp hC).2 hxS
          · exact hwnotS (mem_singleton.mp hx' ▸ hxS)
    · intro v
      by_cases hv0' : v = v0
      · subst hv0'; omega
      · by_cases hv1' : v = v1
        · subst hv1'; omega
        · have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
          have := hother3 v hv0' hv1'; have := hd2_eq v; simp at hle; omega
    · have hT_sub : (univ.filter fun v : Fin 13 =>
          6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) ⊆ {v0, v1} := by
        intro v hv
        have h13 := (mem_filter.mp hv).2
        by_contra hnot
        have hv0' : v ≠ v0 := fun h => hnot (by subst h; exact mem_insert_self v {v1})
        have hv1' : v ≠ v1 := fun h => hnot (by subst h; exact mem_insert_of_mem (mem_singleton_self v))
        have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
        have := hother3 v hv0' hv1'; have := hd2_eq v; simp at hle; omega
      have hT2 : (univ.filter fun v : Fin 13 =>
          6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13).card ≤ 2 :=
        (card_le_card hT_sub).trans (card_insert_le _ _)
      exact acyclic_of_card_le_two _ (hE2_rem N) _ hT2
  -- Profile (c): H0 = {v0, v1, v2}, all d3 = 2, all other vertices d3 = 3!
  · let H0 := univ.filter fun v : Fin 13 => d3 v = 2
    have hH0_eq : ∀ v : Fin 13, 3 - d3 v = if v ∈ H0 then 1 else 0 := by
      intro v
      have hne0 : d3 v ≠ 0 := fun h => hprof_a ⟨v, h⟩
      have hne1 : d3 v ≠ 1 := fun h => hprof_b ⟨v, h⟩
      have hle3 : d3 v ≤ 3 := hdeg3 v
      by_cases h2 : d3 v = 2
      · simp [H0, h2]
      · have h3 : d3 v = 3 := by omega
        simp [H0, h3]
    have hH0_card : H0.card = 3 := by
      have h1 : ∑ v : Fin 13, (3 - d3 v) = H0.card := by
        calc _ = ∑ v : Fin 13, if v ∈ H0 then 1 else 0 := sum_congr rfl fun v _ => hH0_eq v
          _ = H0.card := by rw [← card_filter]; simp
      omega
    obtain ⟨v0, v1, v2, hv01, hv02, hv12, hH0_3⟩ := card_eq_three.mp hH0_card
    have hv0_d3 : d3 v0 = 2 := (mem_filter.mp (by rw [hH0_3]; simp : v0 ∈ H0)).2
    have hv1_d3 : d3 v1 = 2 := (mem_filter.mp (by rw [hH0_3]; simp : v1 ∈ H0)).2
    have hv2_d3 : d3 v2 = 2 := (mem_filter.mp (by rw [hH0_3]; simp : v2 ∈ H0)).2
    have hother3 : ∀ v : Fin 13, v ≠ v0 → v ≠ v1 → v ≠ v2 → d3 v = 3 := by
      intro v h0 h1 h2
      have hvnot : v ∉ H0 := by rw [hH0_3]; simp [h0, h1, h2]
      have hne0 : d3 v ≠ 0 := fun h => hprof_a ⟨v, h⟩
      have hne1 : d3 v ≠ 1 := fun h => hprof_b ⟨v, h⟩
      have hne2 : d3 v ≠ 2 := fun h => hvnot (mem_filter.mpr ⟨mem_univ v, h⟩)
      have : d3 v ≤ 3 := hdeg3 v; omega
    let Cfree (v : Fin 13) : Finset (Fin 6) := univ.filter fun col : Fin 6 => v ∉ S col
    have hCf_card : ∀ v, d3 v = 2 → (Cfree v).card = 4 := by
      intro v hv
      have h1 : (Cfree v).card + (univ.filter fun col : Fin 6 => v ∈ S col).card = 6 := by
        rw [← card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 =>
          (mem_filter.mp (show c ∈ univ.filter (fun col : Fin 6 => v ∉ S col) from h1)).2 (mem_filter.mp h2).2)]
        have hu : Cfree v ∪ (univ.filter fun col : Fin 6 => v ∈ S col) = univ := by ext c; simp only [Cfree, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em' _
        rw [hu, card_univ, Fintype.card_fin]
      rw [hS_cnt_v v, hv] at h1; omega
    by_cases htri : ({v0, v1} : Block13) ∈ L ∧ ({v0, v2} : Block13) ∈ L ∧ ({v1, v2} : Block13) ∈ L
    · -- Subcase 4a: G2-triangle on {v0, v1, v2}: match {v0, v1} in c1, {v0, v2} in c2 != c1!
      have hc1_ex : (Cfree v0 ∩ Cfree v1).Nonempty := by
        have hu := card_union_add_card_inter (Cfree v0) (Cfree v1)
        have hle : (Cfree v0 ∪ Cfree v1).card ≤ 6 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
        rw [hCf_card v0 hv0_d3, hCf_card v1 hv1_d3] at hu; exact card_pos.mp (by omega)
      obtain ⟨c1, hc1⟩ := hc1_ex
      have hc2_ex : ((Cfree v2).erase c1 ∩ Cfree v0).Nonempty := by
        have hu := card_union_add_card_inter ((Cfree v2).erase c1) (Cfree v0)
        have hle : ((Cfree v2).erase c1 ∪ Cfree v0).card ≤ 6 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
        have her : 3 ≤ ((Cfree v2).erase c1).card := by
          have := hCf_card v2 hv2_d3
          by_cases h : c1 ∈ Cfree v2
          · rw [card_erase_of_mem h]; omega
          · rw [erase_eq_of_notMem h]; omega
        rw [hCf_card v0 hv0_d3] at hu; exact card_pos.mp (by omega)
      obtain ⟨c2, hc2⟩ := hc2_ex
      have hc21 : c2 ≠ c1 := (mem_erase.mp (mem_inter.mp hc2).1).1
      let N : Fin 6 → Finset Block13 := fun col =>
        if col = c1 then {({v0, v1} : Block13)} else if col = c2 then {({v0, v2} : Block13)} else ∅
      have hv0_deg : ((M.filter fun e => e.card = 2 ∧ v0 ∈ e) \ univ.biUnion N).card ≤ 6 := by
        have hne_e : ({v0, v1} : Block13) ≠ {v0, v2} := fun h => by
          have hm : v1 ∈ ({v0, v2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self v1)
          rcases mem_insert.mp hm with h1 | h2
          · exact hv01 h1.symm
          · exact hv12 (mem_singleton.mp h2)
        have hEL : ({({v0, v1} : Block13), {v0, v2}} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v0 ∈ e) := by
          intro e he; rcases mem_insert.mp he with rfl | h
          · exact mem_filter.mpr ⟨htri.1, card_pair hv01, mem_insert_self v0 _⟩
          · rw [mem_singleton.mp h]; exact mem_filter.mpr ⟨htri.2.1, card_pair hv02, mem_insert_self v0 _⟩
        have hEN : ({({v0, v1} : Block13), {v0, v2}} : Finset Block13) ⊆ univ.biUnion N := by
          intro e he; rcases mem_insert.mp he with rfl | h
          · exact mem_biUnion.mpr ⟨c1, mem_univ _, by simp [N]⟩
          · rw [mem_singleton.mp h]; exact mem_biUnion.mpr ⟨c2, mem_univ _, by simp [N, hc21]⟩
        have hle := hM2_sdiff_le N v0 _ hEL hEN
        rw [card_pair hne_e] at hle; have := hd2_eq v0; omega
      have hv1_deg : ((M.filter fun e => e.card = 2 ∧ v1 ∈ e) \ univ.biUnion N).card ≤ 7 := by
        have hEL : ({({v0, v1} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v1 ∈ e) :=
          singleton_subset_iff.mpr (mem_filter.mpr ⟨htri.1, card_pair hv01, mem_insert_of_mem (mem_singleton_self v1)⟩)
        have hEN : ({({v0, v1} : Block13)} : Finset Block13) ⊆ univ.biUnion N :=
          singleton_subset_iff.mpr (mem_biUnion.mpr ⟨c1, mem_univ _, by simp [N]⟩)
        have hle := hM2_sdiff_le N v1 _ hEL hEN
        rw [card_singleton] at hle; have := hd2_eq v1; omega
      have hv2_deg : ((M.filter fun e => e.card = 2 ∧ v2 ∈ e) \ univ.biUnion N).card ≤ 7 := by
        have hEL : ({({v0, v2} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v2 ∈ e) :=
          singleton_subset_iff.mpr (mem_filter.mpr ⟨htri.2.1, card_pair hv02, mem_insert_of_mem (mem_singleton_self v2)⟩)
        have hEN : ({({v0, v2} : Block13)} : Finset Block13) ⊆ univ.biUnion N :=
          singleton_subset_iff.mpr (mem_biUnion.mpr ⟨c2, mem_univ _, by simp [N, hc21]⟩)
        have hle := hM2_sdiff_le N v2 _ hEL hEN
        rw [card_singleton] at hle; have := hd2_eq v2; omega
      apply hnoMAF
      refine ⟨6, c3, N, hc3, ?_, ?_, ?_, ?_⟩
      · intro col e1 h1 e2 h2 hne
        dsimp only [N] at h1 h2; split_ifs at h1 h2
        · rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact (hne rfl).elim
        · rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact (hne rfl).elim
        · exact (notMem_empty _ h1).elim
      · refine hdisj_of_notS N fun col e he => ?_
        dsimp only [N] at he; split_ifs at he with h1 h2
        · subst h1; rw [mem_singleton.mp he]
          refine disjoint_left.mpr fun x hx hxS => ?_
          rcases mem_insert.mp hx with rfl | hx'
          · exact (mem_filter.mp (mem_inter.mp hc1).1).2 hxS
          · exact (mem_filter.mp (mem_inter.mp hc1).2).2 (mem_singleton.mp hx' ▸ hxS)
        · subst h2; rw [mem_singleton.mp he]
          refine disjoint_left.mpr fun x hx hxS => ?_
          rcases mem_insert.mp hx with rfl | hx'
          · exact (mem_filter.mp (mem_inter.mp hc2).2).2 hxS
          · exact (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hc2).1)).2 (mem_singleton.mp hx' ▸ hxS)
        · exact (notMem_empty _ he).elim
      · intro v
        by_cases h0 : v = v0; · subst h0; omega
        by_cases h1 : v = v1; · subst h1; omega
        by_cases h2 : v = v2; · subst h2; omega
        have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
        have := hother3 v h0 h1 h2; have := hd2_eq v; simp at hle; omega
      · have hT_sub : (univ.filter fun v : Fin 13 =>
            6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) ⊆ {v1, v2} := by
          intro v hv; have h13 := (mem_filter.mp hv).2
          by_contra hnot
          have h1 : v ≠ v1 := fun h => hnot (by subst h; simp)
          have h2 : v ≠ v2 := fun h => hnot (by subst h; simp)
          by_cases h0 : v = v0
          · subst h0; omega
          · have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
            have := hother3 v h0 h1 h2; have := hd2_eq v; simp at hle; omega
        have hT2 : (univ.filter fun v : Fin 13 =>
            6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13).card ≤ 2 :=
          (card_le_card hT_sub).trans (card_insert_le _ _)
        exact acyclic_of_card_le_two _ (hE2_rem N) _ hT2
    · -- Subcase 4b: NOT a G2-triangle on {v0, v1, v2}! Pick one G2-edge for each of v0, v1, v2 avoiding collisions!
      have hpick : ∀ (v : Fin 13) (bad : Fin 6 → Finset (Fin 13)),
          d3 v = 2 → (∀ col ∈ Cfree v, (bad col).card ≤ 2) → (univ.filter fun col => (bad col).Nonempty).card ≤ 2 →
          ∃ col ∈ Cfree v, ∃ w ∈ (G2N v \ S col) \ bad col, True := by
        intro v bad hdv hbad2 hbad_cnt
        have hsum := hfree_sum v (Cfree v)
        rw [hG2N_card v, hCf_card v hdv] at hsum
        have hd2v : d2 v = 8 := by have := hd2_eq v; omega
        have hbad_sum : ∑ col ∈ Cfree v, (bad col).card ≤ 4 := by
          let Bcols := (Cfree v).filter fun col => (bad col).Nonempty
          have hB_le2 : Bcols.card ≤ 2 := (card_le_card (filter_subset_filter _ (subset_univ _))).trans hbad_cnt
          calc ∑ col ∈ Cfree v, (bad col).card
              = ∑ col ∈ Bcols, (bad col).card := by
                  rw [← sum_filter_add_sum_filter_not (Cfree v) (fun col => (bad col).Nonempty)]
                  have h0 : ∑ col ∈ (Cfree v).filter (fun col => ¬ (bad col).Nonempty), (bad col).card = 0 :=
                    sum_eq_zero fun col hc => card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hc).2)
                  rw [h0, add_zero]
            _ ≤ ∑ _col ∈ Bcols, 2 := sum_le_sum fun col hc => hbad2 col (mem_filter.mp hc).1
            _ ≤ 4 := by rw [sum_const, smul_eq_mul]; omega
        by_contra hall; push Not at hall
        have hle_bad : ∀ col ∈ Cfree v, (G2N v \ S col).card ≤ (bad col).card := fun col hcol => by
          have hsub : G2N v \ S col ⊆ bad col := fun w hw => by
            by_contra hnot; exact hall col hcol w (mem_sdiff.mpr ⟨hw, hnot⟩)
          exact card_le_card hsub
        have htot : ∑ col ∈ Cfree v, (G2N v \ S col).card ≤ 4 := (sum_le_sum hle_bad).trans hbad_sum
        omega
      -- Helper to pick sequentially:
      -- Step 0: pick (c0', w0) for v0 with bad = ∅
      obtain ⟨c0', hc0'C, w0, hw0, _⟩ := hpick v0 (fun _ => ∅) hv0_d3 (fun _ _ => by simp) (by simp)
      have hw0_G2 : w0 ∈ G2N v0 := (mem_sdiff.mp (mem_sdiff.mp hw0).1).1
      have hw0_notS : w0 ∉ S c0' := (mem_sdiff.mp (mem_sdiff.mp hw0).1).2
      have hw0_ne : w0 ≠ v0 := (mem_erase.mp (mem_filter.mp hw0_G2).1).1
      -- Step 1: if v1 = w0, v1 is ALREADY covered by {v0, w0}; else pick (c1', w1) avoiding {v0, w0} in c0' (and avoiding v1? automatic since v1 ∈ G2N v1 is false!)
      -- Even simpler: avoid {v0, w0} in c0' ALWAYS for v1 (unless v1 = w0, wait: if v1 = w0, just set e1 = {v0, w0} in c0'!)
      let bad1 : Fin 6 → Finset (Fin 13) := fun col => if col = c0' then {v0, w0} else ∅
      have hbad1_2 : ∀ col ∈ Cfree v1, (bad1 col).card ≤ 2 := fun col _ => by
        dsimp only [bad1]; split_ifs; exact card_insert_le _ _; simp
      have hbad1_c : (univ.filter fun col => (bad1 col).Nonempty).card ≤ 2 := by
        have hsub : (univ.filter fun col => (bad1 col).Nonempty) ⊆ {c0'} := fun col hc => by
          have hne := (mem_filter.mp hc).2; dsimp only [bad1] at hne; split_ifs at hne with h
          · exact mem_singleton.mpr h
          · exact (not_nonempty_empty hne).elim
        exact (card_le_card hsub).trans (by simp)
      obtain ⟨c1', hc1'C, w1, hw1, _⟩ := hpick v1 bad1 hv1_d3 hbad1_2 hbad1_c
      have hw1_G2 : w1 ∈ G2N v1 := (mem_sdiff.mp (mem_sdiff.mp hw1).1).1
      have hw1_notS : w1 ∉ S c1' := (mem_sdiff.mp (mem_sdiff.mp hw1).1).2
      have hw1_ne : w1 ≠ v1 := (mem_erase.mp (mem_filter.mp hw1_G2).1).1
      -- Step 2: avoid {v0, w0} in c0' and {v1, w1} in c1' (Wait: if c1' = c0', bad2 could have 4 elements in c0'!
      -- Easy fix: just make bad2 be {v0, w0} at c0' if we ensure c1' != c0' OR handle c1' = c0' since 1 color has <= 4 -> sum <= 4 < 8 STILL!!)
      -- YES! Wait: if c1' = c0', then bad2 col = {v0, w0, v1, w1} ONLY at col = c0', so ∑_{col ∈ Cfree v2} (bad2 col).card <= 4 STILL!!
      have hpick2 : ∃ c2' ∈ Cfree v2, ∃ w2 ∈ (G2N v2 \ S c2') \
          ((if c2' = c0' then ({v0, w0} : Finset (Fin 13)) else ∅) ∪
           (if c2' = c1' then ({v1, w1} : Finset (Fin 13)) else ∅)), True := by
        let bad2 : Fin 6 → Finset (Fin 13) := fun col =>
          (if col = c0' then ({v0, w0} : Finset (Fin 13)) else ∅) ∪
          (if col = c1' then ({v1, w1} : Finset (Fin 13)) else ∅)
        have hsum2 := hfree_sum v2 (Cfree v2)
        rw [hG2N_card v2, hCf_card v2 hv2_d3] at hsum2
        have hd2v2 : d2 v2 = 8 := by have := hd2_eq v2; omega
        have hbad2_sum : ∑ col ∈ Cfree v2, (bad2 col).card ≤ 4 := by
          calc ∑ col ∈ Cfree v2, (bad2 col).card
              ≤ ∑ col ∈ Cfree v2, ((if col = c0' then ({v0, w0} : Finset (Fin 13)) else ∅).card +
                  (if col = c1' then ({v1, w1} : Finset (Fin 13)) else ∅).card) :=
                  sum_le_sum fun col _ => card_union_le _ _
            _ = (∑ col ∈ Cfree v2, (if col = c0' then ({v0, w0} : Finset (Fin 13)) else ∅).card) +
                (∑ col ∈ Cfree v2, (if col = c1' then ({v1, w1} : Finset (Fin 13)) else ∅).card) := sum_add_distrib
            _ ≤ 2 + 2 := Nat.add_le_add
                (by
                  calc ∑ col ∈ Cfree v2, (if col = c0' then ({v0, w0} : Finset (Fin 13)) else ∅).card
                      ≤ ∑ col : Fin 6, if col = c0' then ({v0, w0} : Finset (Fin 13)).card else 0 :=
                          (sum_le_sum fun col _ => by split_ifs <;> simp).trans (sum_le_sum_of_subset (subset_univ _))
                    _ = ({v0, w0} : Finset (Fin 13)).card := by simp
                    _ ≤ 2 := card_insert_le _ _)
                (by
                  calc ∑ col ∈ Cfree v2, (if col = c1' then ({v1, w1} : Finset (Fin 13)) else ∅).card
                      ≤ ∑ col : Fin 6, if col = c1' then ({v1, w1} : Finset (Fin 13)).card else 0 :=
                          (sum_le_sum fun col _ => by split_ifs <;> simp).trans (sum_le_sum_of_subset (subset_univ _))
                    _ = ({v1, w1} : Finset (Fin 13)).card := by simp
                    _ ≤ 2 := card_insert_le _ _)
            _ = 4 := rfl
        by_contra hall; push Not at hall
        have hle_bad : ∀ col ∈ Cfree v2, (G2N v2 \ S col).card ≤ (bad2 col).card := fun col hcol => by
          have hsub : G2N v2 \ S col ⊆ bad2 col := fun w hw => by
            by_contra hnot; exact hall col hcol w (mem_sdiff.mpr ⟨hw, hnot⟩)
          exact card_le_card hsub
        have htot : ∑ col ∈ Cfree v2, (G2N v2 \ S col).card ≤ 4 := (sum_le_sum hle_bad).trans hbad2_sum
        omega
      obtain ⟨c2', hc2'C, w2, hw2, _⟩ := hpick2
      have hw2_G2 : w2 ∈ G2N v2 := (mem_sdiff.mp (mem_sdiff.mp hw2).1).1
      have hw2_notS : w2 ∉ S c2' := (mem_sdiff.mp (mem_sdiff.mp hw2).1).2
      have hw2_ne : w2 ≠ v2 := (mem_erase.mp (mem_filter.mp hw2_G2).1).1
      -- Build N cleanly: include {v0, w0} at c0'; include {v1, w1} at c1' ONLY if v1 ∉ {v0, w0} (or c1' != c0');
      -- include {v2, w2} at c2' ONLY if (c2' != c0' ∨ v2 ∉ {v0, w0}) ∧ (c2' != c1' ∨ v2 ∉ {v1, w1})!
      -- Notice: if c1' = c0' and v1 ∈ {v0, w0}, then {v0, w0} ALREADY covers v1!
      let add1 : Prop := ¬ (c1' = c0' ∧ v1 ∈ ({v0, w0} : Block13))
      let add2 : Prop := ¬ (c2' = c0' ∧ v2 ∈ ({v0, w0} : Block13)) ∧ ¬ (c2' = c1' ∧ add1 ∧ v2 ∈ ({v1, w1} : Block13))
      let N : Fin 6 → Finset Block13 := fun col =>
        (if col = c0' then {({v0, w0} : Block13)} else ∅) ∪
        (if col = c1' ∧ add1 then {({v1, w1} : Block13)} else ∅) ∪
        (if col = c2' ∧ add2 then {({v2, w2} : Block13)} else ∅)
      -- Helper: each v_i has a G2-edge in univ.biUnion N!
      have he0_in : ({v0, w0} : Block13) ∈ univ.biUnion N :=
        mem_biUnion.mpr ⟨c0', mem_univ _, mem_union_left _ (mem_union_left _ (by simp))⟩
      have hv0_deg : ((M.filter fun e => e.card = 2 ∧ v0 ∈ e) \ univ.biUnion N).card ≤ 7 := by
        have hEL : ({({v0, w0} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v0 ∈ e) :=
          singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw0_G2).2, card_pair hw0_ne.symm, mem_insert_self v0 _⟩)
        have hle := hM2_sdiff_le N v0 _ hEL (singleton_subset_iff.mpr he0_in)
        rw [card_singleton] at hle; have := hd2_eq v0; omega
      have hv1_deg : ((M.filter fun e => e.card = 2 ∧ v1 ∈ e) \ univ.biUnion N).card ≤ 7 := by
        by_cases ha1 : add1
        · have he1_in : ({v1, w1} : Block13) ∈ univ.biUnion N :=
            mem_biUnion.mpr ⟨c1', mem_univ _, mem_union_left _ (mem_union_right _ (by simp [ha1]))⟩
          have hEL : ({({v1, w1} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v1 ∈ e) :=
            singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw1_G2).2, card_pair hw1_ne.symm, mem_insert_self v1 _⟩)
          have hle := hM2_sdiff_le N v1 _ hEL (singleton_subset_iff.mpr he1_in)
          rw [card_singleton] at hle; have := hd2_eq v1; omega
        · have hv1_in0 : v1 ∈ ({v0, w0} : Block13) := by dsimp only [add1] at ha1; push Not at ha1; exact ha1.2
          have hEL : ({({v0, w0} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v1 ∈ e) :=
            singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw0_G2).2, card_pair hw0_ne.symm, hv1_in0⟩)
          have hle := hM2_sdiff_le N v1 _ hEL (singleton_subset_iff.mpr he0_in)
          rw [card_singleton] at hle; have := hd2_eq v1; omega
      have hv2_deg : ((M.filter fun e => e.card = 2 ∧ v2 ∈ e) \ univ.biUnion N).card ≤ 7 := by
        by_cases ha2 : add2
        · have he2_in : ({v2, w2} : Block13) ∈ univ.biUnion N :=
            mem_biUnion.mpr ⟨c2', mem_univ _, mem_union_right _ (by simp [ha2])⟩
          have hEL : ({({v2, w2} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v2 ∈ e) :=
            singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw2_G2).2, card_pair hw2_ne.symm, mem_insert_self v2 _⟩)
          have hle := hM2_sdiff_le N v2 _ hEL (singleton_subset_iff.mpr he2_in)
          rw [card_singleton] at hle; have := hd2_eq v2; omega
        · dsimp only [add2] at ha2; push Not at ha2
          by_cases hc20 : c2' = c0' ∧ v2 ∈ ({v0, w0} : Block13)
          · have hEL : ({({v0, w0} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v2 ∈ e) :=
              singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw0_G2).2, card_pair hw0_ne.symm, hc20.2⟩)
            have hle := hM2_sdiff_le N v2 _ hEL (singleton_subset_iff.mpr he0_in)
            rw [card_singleton] at hle; have := hd2_eq v2; omega
          · have ⟨_, ha1_imp, hv2_in1⟩ := ha2 (fun h1 h2 => hc20 ⟨h1, h2⟩)
            have ha1 : add1 := fun ⟨h1, h2⟩ => ha1_imp h1 h2
            have he1_in : ({v1, w1} : Block13) ∈ univ.biUnion N :=
              mem_biUnion.mpr ⟨c1', mem_univ _, mem_union_left _ (mem_union_right _ (by simp [ha1]))⟩
            have hEL : ({({v1, w1} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v2 ∈ e) :=
              singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw1_G2).2, card_pair hw1_ne.symm, hv2_in1⟩)
            have hle := hM2_sdiff_le N v2 _ hEL (singleton_subset_iff.mpr he1_in)
            rw [card_singleton] at hle; have := hd2_eq v2; omega
      -- Pairwise disjointness inside each N col
      have hd01 : c1' = c0' → add1 → Disjoint ({v0, w0} : Block13) {v1, w1} := by
        intro hceq ha1
        have hv1not : v1 ∉ ({v0, w0} : Block13) := fun hm => ha1 ⟨hceq, hm⟩
        have hw1not : w1 ∉ ({v0, w0} : Block13) := by
          have hb := (mem_sdiff.mp hw1).2; dsimp only [bad1] at hb; rw [if_pos hceq] at hb; exact hb
        refine disjoint_right.mpr fun x hx1 hx0 => ?_
        rcases mem_insert.mp hx1 with rfl | h; exact hv1not hx0; exact hw1not (mem_singleton.mp h ▸ hx0)
      have hd02 : c2' = c0' → add2 → Disjoint ({v0, w0} : Block13) {v2, w2} := by
        intro hceq ha2
        have hv2not : v2 ∉ ({v0, w0} : Block13) := fun hm => ha2.1 ⟨hceq, hm⟩
        have hw2not : w2 ∉ ({v0, w0} : Block13) := fun hm =>
          (mem_sdiff.mp hw2).2 (mem_union_left _ (by rw [if_pos hceq]; exact hm))
        refine disjoint_right.mpr fun x hx2 hx0 => ?_
        rcases mem_insert.mp hx2 with rfl | h; exact hv2not hx0; exact hw2not (mem_singleton.mp h ▸ hx0)
      have hd12 : c2' = c1' → add1 → add2 → Disjoint ({v1, w1} : Block13) {v2, w2} := by
        intro hceq ha1 ha2
        have hv2not : v2 ∉ ({v1, w1} : Block13) := fun hm => ha2.2 ⟨hceq, ha1, hm⟩
        have hw2not : w2 ∉ ({v1, w1} : Block13) := fun hm =>
          (mem_sdiff.mp hw2).2 (mem_union_right _ (by rw [if_pos hceq]; exact hm))
        refine disjoint_right.mpr fun x hx2 hx1 => ?_
        rcases mem_insert.mp hx2 with rfl | h; exact hv2not hx1; exact hw2not (mem_singleton.mp h ▸ hx1)
      apply hnoMAF
      refine ⟨6, c3, N, hc3, ?_, ?_, ?_, ?_⟩
      · intro col e1 h1 e2 h2 hne
        have hmem_cases : ∀ e ∈ N col,
            (col = c0' ∧ e = {v0, w0}) ∨ (col = c1' ∧ add1 ∧ e = {v1, w1}) ∨ (col = c2' ∧ add2 ∧ e = {v2, w2}) := by
          intro e he
          rcases mem_union.mp he with h12 | h3
          · rcases mem_union.mp h12 with h1' | h2'
            · split_ifs at h1' with hc; exact Or.inl ⟨hc, mem_singleton.mp h1'⟩; exact (notMem_empty _ h1').elim
            · split_ifs at h2' with hc; exact Or.inr (Or.inl ⟨hc.1, hc.2, mem_singleton.mp h2'⟩); exact (notMem_empty _ h2').elim
          · split_ifs at h3 with hc; exact Or.inr (Or.inr ⟨hc.1, hc.2, mem_singleton.mp h3⟩); exact (notMem_empty _ h3).elim
        rcases hmem_cases e1 h1 with ⟨hc1, rfl⟩ | ⟨hc1, ha1, rfl⟩ | ⟨hc1, ha2, rfl⟩ <;>
        rcases hmem_cases e2 h2 with ⟨hc2, rfl⟩ | ⟨hc2, hb1, rfl⟩ | ⟨hc2, hb2, rfl⟩
        · exact (hne rfl).elim
        · exact hd01 (hc2.symm.trans hc1) hb1
        · exact hd02 (hc2.symm.trans hc1) hb2
        · exact (hd01 (hc1.symm.trans hc2) ha1).symm
        · exact (hne rfl).elim
        · exact hd12 (hc2.symm.trans hc1) ha1 hb2
        · exact (hd02 (hc1.symm.trans hc2) ha2).symm
        · exact (hd12 (hc1.symm.trans hc2) hb1 ha2).symm
        · exact (hne rfl).elim
      · refine hdisj_of_notS N fun col e he => ?_
        rcases mem_union.mp he with h12 | h3
        · rcases mem_union.mp h12 with h1' | h2'
          · split_ifs at h1' with hc
            · subst hc; rw [mem_singleton.mp h1']
              refine disjoint_left.mpr fun x hx hxS => ?_
              rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hc0'C).2 hxS; exact hw0_notS (mem_singleton.mp h ▸ hxS)
            · exact (notMem_empty _ h1').elim
          · split_ifs at h2' with hc
            · rcases hc with ⟨rfl, _⟩; rw [mem_singleton.mp h2']
              refine disjoint_left.mpr fun x hx hxS => ?_
              rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hc1'C).2 hxS; exact hw1_notS (mem_singleton.mp h ▸ hxS)
            · exact (notMem_empty _ h2').elim
        · split_ifs at h3 with hc
          · rcases hc with ⟨rfl, _⟩; rw [mem_singleton.mp h3]
            refine disjoint_left.mpr fun x hx hxS => ?_
            rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hc2'C).2 hxS; exact hw2_notS (mem_singleton.mp h ▸ hxS)
          · exact (notMem_empty _ h3).elim
      · intro v
        by_cases h0 : v = v0; · subst h0; omega
        by_cases h1 : v = v1; · subst h1; omega
        by_cases h2 : v = v2; · subst h2; omega
        have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
        have := hother3 v h0 h1 h2; have := hd2_eq v; simp at hle; omega
      · let Tset := univ.filter fun v : Fin 13 =>
          6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13
        have hT_sub : Tset ⊆ {v0, v1, v2} := by
          intro v hv; have h13 := (mem_filter.mp hv).2
          by_contra hnot
          have h0 : v ≠ v0 := fun h => hnot (by subst h; simp)
          have h1 : v ≠ v1 := fun h => hnot (by subst h; simp)
          have h2 : v ≠ v2 := fun h => hnot (by subst h; simp)
          have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
          have := hother3 v h0 h1 h2; have := hd2_eq v; simp at hle; omega
        have hT3 : Tset.card ≤ 3 :=
          (card_le_card hT_sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1))
        by_cases hT2 : Tset.card ≤ 2
        · exact acyclic_of_card_le_two _ (hE2_rem N) Tset hT2
        · have hTeq : Tset = {v0, v1, v2} := eq_of_subset_of_card_le hT_sub (by
            have hc3 : ({v0, v1, v2} : Finset (Fin 13)).card = 3 := by
              rw [card_insert_of_notMem (by simp [hv01, hv02]), card_pair hv12]
            omega)
          have hnotL : ({v0, v1} : Block13) ∉ L ∨ ({v0, v2} : Block13) ∉ L ∨ ({v1, v2} : Block13) ∉ L := by
            by_contra hall; push Not at hall; exact htri hall
          have hmiss_of : ∀ a b : Fin 13, ({a, b} : Block13) ∉ L →
              ({a, b} : Block13) ∉ (M.filter fun e => e.card = 2) \ univ.biUnion N := fun a b hna hm =>
            hna (hML (mem_filter.mp (mem_sdiff.mp hm).1).1)
          rcases hnotL with h01 | h02 | h12
          · exact acyclic_of_card_le_three_missing _ (hE2_rem N) Tset v0 v1
              (hTeq ▸ mem_insert_self v0 _) (hTeq ▸ mem_insert_of_mem (mem_insert_self v1 _))
              hv01 hT3 (hmiss_of v0 v1 h01)
          · exact acyclic_of_card_le_three_missing _ (hE2_rem N) Tset v0 v2
              (hTeq ▸ mem_insert_self v0 _) (hTeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self v2)))
              hv02 hT3 (hmiss_of v0 v2 h02)
          · exact acyclic_of_card_le_three_missing _ (hE2_rem N) Tset v1 v2
              (hTeq ▸ mem_insert_of_mem (mem_insert_self v1 _)) (hTeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self v2)))
              hv12 hT3 (hmiss_of v1 v2 h12)

end E19H42AllTriples

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- H1: `n = 13`, `n_4 = 0`, `Δ_3 = 6` (vertex in 6 triples, covering all 13 vertices), `hMcore`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  12 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 6) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, `n_4 = 0`, `Δ_3 = 5` (vertex in 5 triples, and `∀ v, d_3(v) ≤ 5`), `hMcore`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  12 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `n = 13`, `n_4 = 0`, `Δ_3 = 4` (vertex in 4 triples, and `∀ v, d_3(v) ≤ 4`), `hMcore`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  12 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hMcore hge12 hle13 hLlo hLhi _ hb3
  have hd_le6 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 6 := by
    intro v
    let Sv := L3.filter fun b => v ∈ b
    have hpw : (Sv : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := by
      intro a ha b hb hne
      refine disjoint_left.mpr fun x hxa hxb => ?_
      have hsub : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_filter.mp ha).1).1
        b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
    have hsub : Sv.biUnion (fun b => b.erase v) ⊆ univ.erase v := fun x hx => by
      obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, mem_univ x⟩
    have hc := card_le_card hsub
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    have h2Sv : ∑ b ∈ Sv, (b.erase v).card = 2 * Sv.card := by
      calc _ = ∑ _b ∈ Sv, 2 := sum_congr rfl fun b hb => by
              have h1 := (mem_filter.mp (mem_filter.mp hb).1).2
              have h2 := hb3 b (mem_filter.mp (mem_filter.mp hb).1).1
              rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
        _ = 2 * Sv.card := by rw [sum_const, smul_eq_mul, mul_comm]
    change Sv.card ≤ 6; omega
  by_cases h6 : ∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 6
  · exact h1 L hsize hlin hcov hMcore hge12 hle13 hLlo hLhi hb3 h6
  · have hd_le5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5 := fun v => by
      have := hd_le6 v; have : (L3.filter fun b => v ∈ b).card ≠ 6 := fun h => h6 ⟨v, h⟩; omega
    by_cases h5 : ∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5
    · exact h2 L hsize hlin hcov hMcore hge12 hle13 hLlo hLhi hb3 h5 hd_le5
    · have hd_le4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4 := fun v => by
        have := hd_le5 v; have : (L3.filter fun b => v ∈ b).card ≠ 5 := fun h => h5 ⟨v, h⟩; omega
      by_cases h4 : ∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4
      · exact h3 L hsize hlin hcov hMcore hge12 hle13 hLlo hLhi hb3 h4 hd_le4
      · have hd_le3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3 := fun v => by
          have := hd_le4 v; have : (L3.filter fun b => v ∈ b).card ≠ 4 := fun h => h4 ⟨v, h⟩; omega
        exact (E19H42AllTriples.absurd_of_all_triples_deg3_le_3 L hsize hlin hcov hMcore hge12 hle13 hb3 hd_le3).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
