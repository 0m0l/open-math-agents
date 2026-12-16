import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

/-! Incidence and Kempe restrictions for critical cores with at least six high points. -/

open private Block Space Frame CriticalCore E2 highPoints
  deg inc volume Colorable IsProper sum_pairs_in_subset counts
  Frame.size Frame.linear Frame.cover Frame.size_le Frame.card_le Frame.has_four
  CriticalCore.sub CriticalCore.degree_le CriticalCore.uncolorable CriticalCore.erase_colorable
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private IsLinSpace.mk min_core_bdeg_ge_12 bdeg_le_sum_deg_sub_one
  sum_inc_card_sub_one_eq_11 kempe_color_hits_partner_12
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open Finset
open scoped Classical

private lemma incident_sum (S : Space) (U : Block) :
    ∑ v ∈ U, deg S v = ∑ b ∈ S, (b ∩ U).card := by
  calc
    _ = ∑ v ∈ U, ∑ b ∈ S, (if v ∈ b then 1 else 0) := by
      exact sum_congr rfl fun v _ => card_filter _ _
    _ = ∑ b ∈ S, ∑ v ∈ U, (if v ∈ b then 1 else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun b _ => ?_
      rw [← card_filter]
      congr 1
      ext v
      simp [and_comm]

private lemma high_card_le_nine {L S : Space} (h : Frame L) (hc : CriticalCore L S) :
    (highPoints S).card ≤ 9 := by
  have hfull (v : Fin 12) : 4 ≤ deg L v := by
    have h11 : ∑ b ∈ inc L v, (b.card - 1) = 11 :=
      sum_inc_card_sub_one_eq_11 (IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)) v
    have hub : (∑ b ∈ inc L v, (b.card - 1)) ≤ 3 * deg L v := by
      calc
        _ ≤ ∑ _b ∈ inc L v, 3 :=
          sum_le_sum fun b hb => by have := Frame.size_le h b (mem_filter.mp hb).1; omega
        _ = _ := by simp [deg, Nat.mul_comm]
    omega
  let U := highPoints S
  have hhi : 8 * U.card ≤ ∑ v ∈ U, deg L v := by
    calc
      _ = ∑ _v ∈ U, 8 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun v hv =>
        (mem_filter.mp hv).2.trans (card_le_card (filter_subset_filter _ (CriticalCore.sub hc)))
  have hlo : 4 * (12 - U.card) ≤ ∑ v ∈ univ \ U, deg L v := by
    have hcard : (univ \ U).card = 12 - U.card := by
      rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
    calc
      _ = ∑ _v ∈ univ \ U, 4 := by simp [hcard, Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun v _ => hfull v
  have htot : ∑ v ∈ U, deg L v + ∑ v ∈ univ \ U, deg L v = volume L := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ U), incident_sum]
    simp [volume]
  have hvol : volume L ≤ 85 := by
    have hi := Frame.card_le h
    obtain ⟨b, hb, hb4⟩ := Frame.has_four h
    have hp : 0 < (L.filter fun a => a.card = 4).card :=
      card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hb4⟩⟩
    have he : 2 * volume L + (L.filter fun a => a.card = 4).card = 3 * L.card + 66 :=
      (counts h).2.2
    omega
  have hU : U.card ≤ 12 := (card_le_univ U).trans_eq (Fintype.card_fin 12)
  change U.card ≤ 9
  omega

private lemma incidence_bound {L S : Space} (h : Frame L) (hc : CriticalCore L S) :
    let U := highPoints S
    2 * (∑ v ∈ U, deg S v) +
      (S.filter fun b => (b ∩ U).card = 0 ∨ 3 ≤ (b ∩ U).card).card ≤
      2 * S.card + U.card * (U.card - 1) := by
  intro U
  have hi := sum_pairs_in_subset
    (fun a ha b hb hab => Frame.linear h a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb) hab) U
  have hp : ∀ b ∈ S,
      2 * (b ∩ U).card + (if (b ∩ U).card = 0 ∨ 3 ≤ (b ∩ U).card then 1 else 0) ≤
      2 + (b ∩ U).card * ((b ∩ U).card - 1) := by
    intro b hb
    have hle := (card_le_card (show b ∩ U ⊆ b from inter_subset_left)).trans
      (Frame.size_le h b (CriticalCore.sub hc hb))
    interval_cases (b ∩ U).card <;> decide
  have hsum := sum_le_sum hp
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const, smul_eq_mul] at hsum
  rw [incident_sum S U]
  omega

private lemma tight_edge_triangle {L S : Space} (hc : CriticalCore L S)
    {u v w : Fin 12} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (he : ({u, v} : Block) ∈ S) (hu : ({u, w} : Block) ∈ S)
    (hv : ({v, w} : Block) ∈ S) (ht : deg S u + deg S v = 14) : False := by
  let M := S.erase ({u, v} : Block)
  have heM : ({u, v} : Block) ∉ M := notMem_erase _ _
  have hnot : ¬ Colorable (insert ({u, v} : Block) M) := by
    rw [show insert ({u, v} : Block) M = S from insert_erase he]
    exact CriticalCore.uncolorable hc
  obtain ⟨c, hp⟩ := CriticalCore.erase_colorable hc _ he
  change IsProper M c at hp
  have huM : ({u, w} : Block) ∈ M := by
    refine mem_erase.mpr ⟨?_, hu⟩
    intro hEq
    have hw : w ∈ ({u, v} : Block) := hEq ▸ mem_insert_of_mem (mem_singleton_self w)
    simp [huw.symm, hvw.symm] at hw
  have hvM : ({v, w} : Block) ∈ M := by
    refine mem_erase.mpr ⟨?_, hv⟩
    intro hEq
    have hw : w ∈ ({u, v} : Block) := hEq ▸ mem_insert_of_mem (mem_singleton_self w)
    simp [huw.symm, hvw.symm] at hw
  let used (x : Fin 12) := (inc M x).image c
  have hinj (x : Fin 12) : Set.InjOn c (inc M x : Set Block) := by
    intro a ha b hb hab
    by_contra hn
    obtain ⟨haM, hxa⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨hbM, hxb⟩ := mem_filter.mp (mem_coe.mp hb)
    exact hp a haM b hbM hn ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩ hab
  have hcard (x : Fin 12) (hx : x ∈ ({u, v} : Block)) :
      (used x).card + 1 = deg S x := by
    have heq : inc M x = (inc S x).erase ({u, v} : Block) := by
      ext b
      simp only [inc, M, mem_filter, mem_erase]
      tauto
    rw [show (used x).card = (inc M x).card from card_image_of_injOn (hinj x), heq]
    exact card_erase_add_one (mem_filter.mpr ⟨he, hx⟩)
  have hfree {x : Fin 12} {i : Fin 12} (hi : i ∉ used x) :
      ∀ b ∈ M, x ∈ b → c b ≠ i := by
    intro b hb hxb heq
    exact hi (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hxb⟩, heq⟩)
  have hcover : used u ∪ used v = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    by_contra hn
    have hn' : (used u ∪ used v).card < 12 := by
      simpa only [card_univ, Fintype.card_fin] using Nat.lt_of_not_ge hn
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (univ \ (used u ∪ used v)).card from by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega)
    have hi' := (mem_sdiff.mp hi).2
    exact (kempe_color_hits_partner_12 huv heM hnot hp
      (hfree (fun hh => hi' (mem_union_left _ hh)))
      (hfree (fun hh => hi' (mem_union_right _ hh)))).1 rfl
  have hdisj : Disjoint (used u) (used v) := by
    have hs := card_union_add_card_inter (used u) (used v)
    have hu' := hcard u (mem_insert_self u {v})
    have hv' := hcard v (mem_insert_of_mem (mem_singleton_self v))
    rw [hcover, card_univ, Fintype.card_fin] at hs
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hit {x y : Fin 12} (hxy : x ≠ y) (hyx : ({x, y} : Block) ∉ M)
      (hn : ¬ Colorable (insert ({x, y} : Block) M))
      (hex : ({x, w} : Block) ∈ M)
      {i : Fin 12} (hix : i ∉ used x) (hj : c {x, w} ∉ used y) : i ∈ used w := by
    obtain ⟨_, X, hXM, hcX, hxX, _, _, _, _, z, hzX, Z, hZM, hcZ, hzZ⟩ :=
      kempe_color_hits_partner_12 hxy hyx hn hp (hfree hix) (hfree hj)
    have hX : X = ({x, w} : Block) :=
      hinj x (mem_coe.mpr (mem_filter.mpr ⟨hXM, hxX⟩))
        (mem_coe.mpr (mem_filter.mpr ⟨hex, mem_insert_self x {w}⟩)) hcX
    have hzw : z = w := by
      rw [hX] at hzX
      obtain ⟨hzx, hz⟩ := mem_erase.mp hzX
      rcases mem_insert.mp hz with h | h
      · exact (hzx h).elim
      · exact mem_singleton.mp h
    exact mem_image.mpr ⟨Z, mem_filter.mpr ⟨hZM, hzw ▸ hzZ⟩, hcZ⟩
  have hall : (univ : Finset (Fin 12)) ⊆ used w := by
    intro i _
    have hi : i ∈ used u ∨ i ∈ used v := mem_union.mp (hcover.symm ▸ mem_univ i)
    rcases hi with hi | hi
    · have hvi := (disjoint_left.mp hdisj) hi
      have hvc : c ({v, w} : Block) ∈ used v :=
        mem_image.mpr ⟨_, mem_filter.mpr ⟨hvM, mem_insert_self v {w}⟩, rfl⟩
      exact hit huv.symm (by rw [pair_comm v u]; exact heM)
        (by rw [pair_comm v u]; exact hnot) hvM
        hvi ((disjoint_left.mp hdisj.symm) hvc)
    · have hui := (disjoint_left.mp hdisj.symm) hi
      have huc : c ({u, w} : Block) ∈ used u :=
        mem_image.mpr ⟨_, mem_filter.mpr ⟨huM, mem_insert_self u {w}⟩, rfl⟩
      exact hit huv heM hnot huM hui ((disjoint_left.mp hdisj) huc)
  have h12 := card_le_card hall
  rw [card_univ, Fintype.card_fin] at h12
  have hle : (used w).card ≤ deg S w :=
    card_image_le.trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
  have := CriticalCore.degree_le hc w
  omega

private lemma quad_count_seven {L : Space} (h : Frame L) (hL : L.card = 35)
    (hU : (highPoints L).card = 7) :
    (L.filter fun b => b.card = 4).card = 1 ∨ (L.filter fun b => b.card = 4).card = 3 := by
  let Q := L.filter fun b => b.card = 4
  let U := highPoints L
  let W := univ \ U
  have hW : W.card = 5 := by
    rw [show W.card = 12 - U.card by
      rw [show W = univ \ U from rfl, card_sdiff_of_subset (subset_univ U),
        card_univ, Fintype.card_fin]]
    exact congrArg (fun n : ℕ => 12 - n) hU
  have hinc (v : Fin 12) (hv : v ∈ U) : deg Q v ≤ 1 := by
    have h8 : 8 ≤ deg L v := (mem_filter.mp hv).2
    have h11 : ∑ b ∈ inc L v, (b.card - 1) = 11 :=
      sum_inc_card_sub_one_eq_11 (IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)) v
    have hpt : ∀ b ∈ inc L v, 1 + 2 * (if b.card = 4 then 1 else 0) ≤ b.card - 1 := by
      intro b hb
      have hs := Frame.size h b (mem_filter.mp hb).1
      split_ifs <;> omega
    have hs := sum_le_sum hpt
    simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const,
      smul_eq_mul, mul_one, h11] at hs
    have heq : (inc L v).filter (fun b => b.card = 4) = inc Q v := by
      ext b
      simp only [inc, Q, mem_filter]
      tauto
    rw [heq] at hs
    change deg L v + 2 * deg Q v ≤ 11 at hs
    omega
  have hsum : (∑ b ∈ Q, (b ∩ U).card) ≤ 7 := by
    rw [← incident_sum]
    calc
      _ ≤ ∑ _v ∈ U, 1 := sum_le_sum hinc
      _ = 7 := by simpa using hU
  have hinter := sum_pairs_in_subset (S := Q)
    (fun a ha b hb hab => Frame.linear h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab) W
  rw [hW] at hinter
  have hp : ∀ b ∈ Q,
      10 ≤ 4 * (b ∩ U).card + (b ∩ W).card * ((b ∩ W).card - 1) := by
    intro b hb
    have hb4 : b.card = 4 := (mem_filter.mp hb).2
    have heq : b ∩ W = b \ U := by ext v; simp [W]
    have hs : (b ∩ U).card + (b ∩ W).card = 4 := by
      rw [heq, card_inter_add_card_sdiff, hb4]
    have hw4 : (b ∩ W).card ≤ 4 := by omega
    interval_cases (b ∩ W).card <;> norm_num at hs ⊢ <;> omega
  have hs := sum_le_sum hp
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at hs
  have hq : Q.card ≤ 4 := by omega
  have hl : L.card + 2 * ((L.filter fun b => 3 ≤ b.card).card) + 3 * Q.card = 66 :=
    (counts h).2.1
  change Q.card = 1 ∨ Q.card = 3
  omega

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

/-- Six high points leave at most two excess incidences above degree eight. -/
def H1 : Prop := ∀ (L S : Space), Frame L → CriticalCore L S →
  (highPoints S).card = 6 → 33 ≤ S.card →
  2 * (∑ v ∈ highPoints S, deg S v) +
    (S.filter fun b => (b ∩ highPoints S).card = 0 ∨ 3 ≤ (b ∩ highPoints S).card).card ≤
    2 * S.card + 30 →
  (∀ b ∈ S, 12 ≤ ∑ v ∈ b, (deg S v - 1)) →
  (∀ u v w : Fin 12, u ≠ v → u ≠ w → v ≠ w →
    ({u, v} : Block) ∈ S → ({u, w} : Block) ∈ S → ({v, w} : Block) ∈ S →
    deg S u + deg S v ≠ 14) → False

/-- Seven high points force the full 35-block space and one or two high points per block. -/
def H2 : Prop := ∀ (L S : Space), Frame L → CriticalCore L S →
  (highPoints S).card = 7 → S = L → L.card = 35 →
  ((L.filter fun b => b.card = 4).card = 1 ∨ (L.filter fun b => b.card = 4).card = 3) →
  (∀ v ∈ highPoints S, deg S v = 8) →
  (∀ b ∈ S, 1 ≤ (b ∩ highPoints S).card ∧ (b ∩ highPoints S).card ≤ 2) →
  (∀ b ∈ S, 12 ≤ ∑ v ∈ b, (deg S v - 1)) →
  (∀ u v w : Fin 12, u ≠ v → u ≠ w → v ≠ w →
    ({u, v} : Block) ∈ S → ({u, w} : Block) ∈ S → ({v, w} : Block) ∈ S →
    deg S u + deg S v ≠ 14) → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro h6 h7 L S h hc _ hge
  let U := highPoints S
  let F := S.filter fun b => (b ∩ U).card = 0 ∨ 3 ≤ (b ∩ U).card
  have hhi : 8 * U.card ≤ ∑ v ∈ U, deg S v := by
    calc
      _ = ∑ _v ∈ U, 8 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun _ hv => (mem_filter.mp hv).2
  have hbound : 2 * (∑ v ∈ U, deg S v) + F.card ≤ 2 * S.card + U.card * (U.card - 1) :=
    incidence_bound h hc
  have hS := card_le_card (CriticalCore.sub hc)
  have hL := Frame.card_le h
  have hle := high_card_le_nine h hc
  change 6 ≤ U.card at hge
  change U.card ≤ 9 at hle
  have hcases : U.card = 6 ∨ U.card = 7 := by
    by_contra hn
    rcases (show U.card = 8 ∨ U.card = 9 by omega) with hh | hh <;>
      rw [hh] at hhi hbound <;> omega
  have hmin (b : Block) (hb : b ∈ S) : 12 ≤ ∑ v ∈ b, (deg S v - 1) :=
    (min_core_bdeg_ge_12 (CriticalCore.uncolorable hc) (CriticalCore.erase_colorable hc) hb).trans
      (bdeg_le_sum_deg_sub_one b hb)
  have htri (u v w : Fin 12) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (huvS : ({u, v} : Block) ∈ S) (huwS : ({u, w} : Block) ∈ S)
      (hvwS : ({v, w} : Block) ∈ S) :
      deg S u + deg S v ≠ 14 :=
    tight_edge_triangle hc huv huw hvw huvS huwS hvwS
  rcases hcases with hU | hU
  · rw [hU] at hbound hhi
    exact h6 L S h hc hU (by omega) (by simpa [F, U] using hbound) hmin htri
  · rw [hU] at hbound hhi
    have hSe : S.card = 35 := by omega
    have hLe : L.card = 35 := by omega
    have hEq : S = L := eq_of_subset_of_card_le (CriticalCore.sub hc) (by omega)
    have hvertex : ∀ v ∈ U, deg S v = 8 := by
      intro v hv
      have hs : 8 * (U.erase v).card ≤ ∑ x ∈ U.erase v, deg S x := by
        calc
          _ = ∑ _x ∈ U.erase v, 8 := by simp [Nat.mul_comm]
          _ ≤ _ := sum_le_sum fun _ hx => (mem_filter.mp (mem_of_mem_erase hx)).2
      have hsplit := add_sum_erase U (deg S) hv
      have hv8 : 8 ≤ deg S v := (mem_filter.mp hv).2
      rw [card_erase_of_mem hv, hU] at hs
      omega
    have hblock : ∀ b ∈ S, 1 ≤ (b ∩ U).card ∧ (b ∩ U).card ≤ 2 := by
      intro b hb
      have hempty : F = ∅ := card_eq_zero.mp (by omega)
      by_contra hn
      have hbF : b ∈ F := mem_filter.mpr ⟨hb, by omega⟩
      simp [hempty] at hbF
    have hUL : (highPoints L).card = 7 := by
      rw [← hEq]
      exact hU
    have hquad := quad_count_seven h hLe hUL
    exact h7 L S h hc hU hEq hLe hquad hvertex hblock hmin htri

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
