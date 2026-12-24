import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

namespace E19H2K6

open Finset Function E19BatchAEngine E19H1Infra E19H1Closers1 E19H2K6Lib
open scoped Classical

abbrev permOk (tight2 A_last : Finset (Fin 13)) (N3 : Fin 13 → Finset (Fin 13))
    (S4 : Fin 4 → Finset (Fin 13)) (Sch : Fin 13 → Finset (Fin 4)) : Prop :=
  ∃ perm : Equiv.Perm (Fin 4), ∀ (j : Fin 4) (b : ℕ),
    ((Finset.univ.filter fun v : Fin 13 => perm j ∈ Sch v).filter fun v =>
      1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card +
        (if v ∈ A_last then 1 else 0) +
        (Finset.univ.filter fun j' : Fin 4 => j.1 < j'.1 ∧ perm j' ∈ Sch v).card ≤ b).card ≤ b


private lemma shift_chain_4_to_3 {rem : Fin 13 -> ℕ} {forb : Fin 13 -> Finset (Fin 4)}
   (n : ℕ) :
   ∀ (Sch : Fin 13 -> Finset (Fin 4))
     (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb v))
     (a b : Fin 4) (p : List (Fin 4)),
     p.length = n -> (a :: p ++ [b]).Nodup ->
     (univ.filter fun u => a ∈ Sch u).card = 4 ->
     (∀ c ∈ p ++ [b], (univ.filter fun u => c ∈ Sch u).card = 3) ->
     List.IsChain (fun x y => ∃ v : Fin 13, x ∈ Sch v /\ y ∉ Sch v /\ y ∉ forb v) (a :: p ++ [b]) ->
     ∃ Sch' : Fin 13 -> Finset (Fin 4),
       (∀ u, (Sch' u).card = rem u) /\
       (∀ u, Disjoint (Sch' u) (forb u)) /\
       (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) /\
       (∀ c : Fin 4, (univ.filter fun u => c ∈ Sch' u).card =
         if c = a then 3 else if c = b then 4 else (univ.filter fun u => c ∈ Sch u).card) /\
       (univ.filter fun u => b ∈ Sch u) ⊆ (univ.filter fun u => b ∈ Sch' u) /\
       (∀ c : Fin 4, c ∉ a :: p ++ [b] ->
         univ.filter (fun u => c ∈ Sch' u) = univ.filter (fun u => c ∈ Sch u)) := by
 induction n with
 | zero =>
   intro Sch hSc hSd a b p hlen hnd ha4 hrest hch
   have hp : p = [] := List.eq_nil_of_length_eq_zero hlen
   subst hp
   simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch
   obtain ⟨v, hva, hvb, hnfb⟩ := hch.1
   have hb3 : (univ.filter fun u => b ∈ Sch u).card = 3 := hrest b (by simp)
   have hm := move1_props hSc hSd hva hvb hnfb
   have hab : a ≠ b := fun h => hvb (h ▸ hva)
   refine ⟨_, hm.1, hm.2.1, hm.2.2.2.2.1 (by omega), fun c => ?_, fun u hu => ?_, fun c hc => ?_⟩
   . rw [hm.2.2.2.1 c]
     by_cases hca : c = a
     . subst hca; rw [if_pos rfl, if_pos rfl, ha4]
     . rw [if_neg hca, if_neg hca]
       by_cases hcb : c = b
       . subst hcb; rw [if_pos rfl, if_pos rfl, hb3]
       . rw [if_neg hcb, if_neg hcb]
   . rw [hm.2.2.1 b, if_neg hab.symm, if_pos rfl]; exact mem_insert_of_mem hu
   . simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
     rw [hm.2.2.1 c, if_neg hc.1, if_neg hc.2]
 | succ n ih =>
   intro Sch hSc hSd a b p hlen hnd ha4 hrest hch
   cases p with
   | nil => simp at hlen
   | cons x xs =>
     simp only [List.length_cons] at hlen
     simp only [List.cons_append, List.isChain_cons_cons] at hch
     obtain ⟨⟨v, hva, hvx, hnfx⟩, hch_rest⟩ := hch
     have hnd_tail : (x :: xs ++ [b]).Nodup := (List.nodup_cons.mp hnd).2
     have ha_ntail : a ∉ x :: xs ++ [b] := (List.nodup_cons.mp hnd).1
     have hax : a ≠ x := fun h => ha_ntail (by simp [h])
     have hab : a ≠ b := fun h => ha_ntail (by simp [h])
     have hx3 : (univ.filter fun u => x ∈ Sch u).card = 3 := hrest x (by simp)
     have hm := move1_props hSc hSd hva hvx hnfx
     let Sch1 := update Sch v (insert x ((Sch v).erase a))
     have hE1 : (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch1 v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) := hm.2.2.2.2.1 (by omega)
     have hx4 : (univ.filter fun u => x ∈ Sch1 u).card = 4 := by
       rw [hm.2.2.2.1 x, if_neg hax.symm, if_pos rfl, hx3]
     have hrest1 : ∀ c ∈ xs ++ [b], (univ.filter fun u => c ∈ Sch1 u).card = 3 := fun c hc => by
       have hca : c ≠ a := fun h => ha_ntail (List.mem_cons_of_mem x (h ▸ hc))
       have hcx : c ≠ x := fun h => (List.nodup_cons.mp hnd_tail).1 (h ▸ hc)
       rw [hm.2.2.2.1 c, if_neg hca, if_neg hcx]; exact hrest c (List.mem_cons_of_mem x hc)
     have hch1 : List.IsChain (fun u w => ∃ z : Fin 13, u ∈ Sch1 z /\ w ∉ Sch1 z /\ w ∉ forb z) (x :: xs ++ [b]) := by
       have hmono : ∀ (L : List (Fin 4)),
           List.IsChain (fun u w => ∃ z : Fin 13, u ∈ Sch z /\ w ∉ Sch z /\ w ∉ forb z) L ->
           a ∉ L -> x ∉ L.tail ->
           List.IsChain (fun u w => ∃ z : Fin 13, u ∈ Sch1 z /\ w ∉ Sch1 z /\ w ∉ forb z) L := by
         intro L; induction L with
         | nil => intro _ _ _; exact List.IsChain.nil
         | cons u us ihL =>
           cases us with
           | nil => intro _ _ _; exact List.IsChain.singleton u
           | cons w ws =>
             intro hc haL hxL
             simp only [List.isChain_cons_cons] at hc ⊢
             have ha_u : u ≠ a := fun h => haL (by simp [h])
             have ha_rest : a ∉ w :: ws := fun h => haL (List.mem_cons_of_mem u h)
             simp only [List.tail_cons, List.mem_cons, not_or] at hxL
             obtain ⟨z, hzu, hzw, hzf⟩ := hc.1
             refine ⟨⟨z, ?_, ?_, hzf⟩, ihL hc.2 ha_rest ?_⟩
             . by_cases hzv : z = v
               . subst hzv; dsimp only [Sch1]; rw [update_self]
                 exact mem_insert_of_mem (mem_erase.mpr ⟨ha_u, hzu⟩)
               . dsimp only [Sch1]; rw [update_of_ne hzv]; exact hzu
             . by_cases hzv : z = v
               . subst hzv; dsimp only [Sch1]; rw [update_self]
                 simp [Ne.symm hxL.1, hzw]
               . dsimp only [Sch1]; rw [update_of_ne hzv]; exact hzw
             . cases ws with
               | nil => exact List.not_mem_nil
               | cons _ _ => exact hxL.2
       exact hmono (x :: xs ++ [b]) hch_rest ha_ntail (by simpa using (List.nodup_cons.mp hnd_tail).1)
     obtain ⟨Sch', hSc', hSd', hE', hld', hb_sub', hoth'⟩ :=
       ih Sch1 hm.1 hm.2.1 x b xs (by omega) hnd_tail hx4 hrest1 hch1
     have hxb : x ≠ b := fun h => (List.nodup_cons.mp hnd_tail).1 (by simp [h])
     refine ⟨Sch', hSc', hSd', hE'.trans hE1, fun c => ?_, fun u hu => ?_, fun c hc => ?_⟩
     . rw [hld' c]
       by_cases hcx : c = x
       . subst hcx; rw [if_pos rfl, if_neg hax.symm, if_neg hxb, hx3]
       . rw [if_neg hcx]
         by_cases hcb : c = b
         . subst hcb; rw [if_pos rfl, if_neg hab.symm, if_pos rfl]
         . rw [if_neg hcb, hm.2.2.2.1 c]
           by_cases hca : c = a
           . subst hca; rw [if_pos rfl, if_pos rfl, ha4]
           . rw [if_neg hca, if_neg hca, if_neg hcb, if_neg hcx]
     . refine hb_sub' ?_
       rw [hm.2.2.1 b, if_neg hab.symm, if_neg hxb.symm]; exact hu
     . have hc_ntail : c ∉ x :: xs ++ [b] := fun h => hc (List.mem_cons_of_mem a h)
       have hca : c ≠ a := fun h => hc (by simp [h])
       have hcx : c ≠ x := fun h => hc_ntail (by simp [h])
       rw [hoth' c hc_ntail, hm.2.2.1 c, if_neg hca, if_neg hcx]
def C4_ok (B3 Good4 Good4_always : Finset (Fin 13))
   (N3 : Fin 13 -> Finset (Fin 13)) (S4 : Fin 4 -> Finset (Fin 13))
   (Sch : Fin 13 -> Finset (Fin 4)) : Prop :=
 ∃ p0 p1 : Fin 4, p0 ≠ p1 /\
   (∀ c : Fin 4, (univ.filter fun v => c ∈ Sch v).card = 4 -> c = p0 \/ c = p1) /\
   ((univ.filter fun v => p0 ∈ Sch v).card = 4 ->
     ((univ.filter fun v => p0 ∈ Sch v) ∩ Good4).Nonempty) /\
   ((univ.filter fun v => p1 ∈ Sch v).card = 4 ->
     (∃ g, p1 ∈ Sch g /\ (g ∈ Good4_always \/ (g ∈ Good4 /\ p0 ∉ Sch g))) /\
     (((univ.filter fun v => p1 ∈ Sch v) ∩ B3).filter fun v =>
       (N3 v ∩ S4 p1).card <= 1 /\ ∀ c : Fin 4, c ≠ p0 -> c ≠ p1 -> c ∉ Sch v).card <= 2)
noncomputable def lexG (tight2 A_last B3 Good4 Good4_always : Finset (Fin 13))
   (N3 : Fin 13 -> Finset (Fin 13)) (S4 : Fin 4 -> Finset (Fin 13))
   (Sch : Fin 13 -> Finset (Fin 4)) : ℕ :=
 (if permOk tight2 A_last N3 S4 Sch then 0 else 128) +
 (if C4_ok B3 Good4 Good4_always N3 S4 Sch then 0 else 32) +
 8 * (univ.filter fun c : Fin 4 =>
   (univ.filter fun v => c ∈ Sch v).card = 4 /\
   (univ.filter fun v => c ∈ Sch v) ∩ Good4 = ∅).card +
 (univ.filter fun c : Fin 4 =>
   (univ.filter fun v => c ∈ Sch v).card = 3 /\
   (univ.filter fun v => c ∈ Sch v) ⊆ B3).card
lemma lexG_le_196 (tight2 A_last B3 Good4 Good4_always : Finset (Fin 13))
   (N3 : Fin 13 -> Finset (Fin 13)) (S4 : Fin 4 -> Finset (Fin 13))
   (Sch : Fin 13 -> Finset (Fin 4)) :
   lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch <= 196 := by
 dsimp only [lexG]
 have h1 : (univ.filter fun c : Fin 4 =>
     (univ.filter fun v => c ∈ Sch v).card = 4 /\
     (univ.filter fun v => c ∈ Sch v) ∩ Good4 = ∅).card <= 4 :=
   (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
 have h2 : (univ.filter fun c : Fin 4 =>
     (univ.filter fun v => c ∈ Sch v).card = 3 /\
     (univ.filter fun v => c ∈ Sch v) ⊆ B3).card <= 4 :=
   (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
 split_ifs <;> omega
lemma B3_card_le4 {act A_last t5 B3 : Finset (Fin 13)}
   (hact_le9 : act.card <= 9) (ht5_3 : t5.card = 3)
   (hAl_sub : A_last ⊆ act \ t5) (hAl_5_or : A_last.card = 5 \/ (act \ t5).card <= A_last.card + 1)
   (hB3_sub : B3 ⊆ act) (hB3_disj : Disjoint B3 A_last) :
   B3.card <= 4 := by
 rcases hAl_5_or with h5 | hle
 . have h1 := card_le_card (union_subset hB3_sub (hAl_sub.trans sdiff_subset))
   rw [card_union_of_disjoint hB3_disj] at h1; omega
 . have hsd : B3 \ t5 ⊆ (act \ t5) \ A_last := fun v hv =>
     mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hB3_sub (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩,
       disjoint_left.mp hB3_disj (mem_sdiff.mp hv).1⟩
   have h1 := card_le_card hsd
   rw [card_sdiff_of_subset hAl_sub] at h1
   have h2 : (B3 ∩ t5).card <= 3 := (card_le_card inter_subset_right).trans (le_of_eq ht5_3)
   have hsp := card_sdiff_add_card_inter B3 t5
   omega
lemma exists_other2_fin4 (c1 c2 : Fin 4) (h12 : c1 ≠ c2) :
   ∃ c3 c4 : Fin 4, c1 ≠ c3 /\ c1 ≠ c4 /\ c2 ≠ c3 /\ c2 ≠ c4 /\ c3 ≠ c4 /\
     (univ : Finset (Fin 4)) = {c1, c2, c3, c4} := by
 have hc2 : ((univ.erase c1).erase c2).card = 2 := by
   rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, mem_univ c2⟩),
     card_erase_of_mem (mem_univ c1), card_univ, Fintype.card_fin]
 obtain ⟨c3, c4, h34, heq⟩ := card_eq_two.mp hc2
 have h3m : c3 ∈ (univ.erase c1).erase c2 := heq ▸ mem_insert_self c3 {c4}
 have h4m : c4 ∈ (univ.erase c1).erase c2 := heq ▸ mem_insert_of_mem (mem_singleton_self c4)
 have h23 : c2 ≠ c3 := (mem_erase.mp h3m).1.symm
 have h13 : c1 ≠ c3 := (mem_erase.mp (mem_erase.mp h3m).2).1.symm
 have h24 : c2 ≠ c4 := (mem_erase.mp h4m).1.symm
 have h14 : c1 ≠ c4 := (mem_erase.mp (mem_erase.mp h4m).2).1.symm
 refine ⟨c3, c4, h13, h14, h23, h24, h34, (eq_of_subset_of_card_le (subset_univ _) ?_).symm⟩
 rw [card_insert_of_notMem (by simp [h12, h13, h14]), card_insert_of_notMem (by simp [h23, h24]),
   card_pair h34, card_univ, Fintype.card_fin]
lemma exists_other3_fin4 (c1 : Fin 4) :
   ∃ c2 c3 c4 : Fin 4, c1 ≠ c2 /\ c1 ≠ c3 /\ c1 ≠ c4 /\ c2 ≠ c3 /\ c2 ≠ c4 /\ c3 ≠ c4 /\
     (univ : Finset (Fin 4)) = {c1, c2, c3, c4} := by
 obtain ⟨c2, hc2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_univ c1), card_univ, Fintype.card_fin]; omega : 0 < (univ.erase c1).card)
 have h12 : c1 ≠ c2 := (mem_erase.mp hc2).1.symm
 obtain ⟨c3, c4, h13, h14, h23, h24, h34, hu⟩ := exists_other2_fin4 c1 c2 h12
 exact ⟨c2, c3, c4, h12, h13, h14, h23, h24, h34, hu⟩
lemma tier1_c4_has_good4
   {act tight2 A_big A_last B3 Good4 Good4_always : Finset (Fin 13)}
   {d3 rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)}
   {S4 : Fin 4 -> Finset (Fin 13)} {forb4' : Fin 13 -> Finset (Fin 4)}
   (hsum20 : ∑ v ∈ act, (6 - 2 * d3 v) <= 20)
   (hd3_act : ∀ v ∈ act, d3 v <= 2)
   (hAbig_sub : A_big ⊆ act) (hAbig_d1 : ∀ v ∈ A_big, d3 v <= 1)
   (hAbig_ge2_of_G4_rem3 : ∀ g1 g2 : Fin 13, g1 ≠ g2 -> g1 ∈ Good4 -> g2 ∈ Good4 ->
     rem g1 = 3 -> rem g2 = 3 -> ∀ c : Fin 4, g1 ∈ S4 c -> g2 ∈ S4 c ->
     g1 ∉ A_big /\ g2 ∉ A_big /\ 2 <= A_big.card)
   (hG4a_sub : Good4_always ⊆ Good4)
   (hforb_iff : ∀ v c, c ∈ forb4' v ↔ v ∈ S4 c)
   (hforb_le2 : ∀ v ∈ act, (forb4' v).card <= 2)
   (hforb_d3_ge2 : ∀ v c1 c2, c1 ≠ c2 -> c1 ∈ forb4' v -> c2 ∈ forb4' v -> 2 <= d3 v)
   (hG4_d3_le1 : ∀ v ∈ Good4, d3 v <= 1)
   (hG4_S4_unique : ∀ v ∈ Good4, ∀ c1 c2 : Fin 4, c1 ≠ c2 -> v ∈ S4 c1 -> v ∉ S4 c2)
   (hG4_rem2_B3 : ∀ v ∈ act, v ∉ Good4 -> rem v <= 2 /\ (rem v = 2 -> v ∉ A_last /\ v ∈ B3))
   (hG4_rem_pos : ∀ v ∈ Good4, 1 <= rem v)
   (hB3_sum8 : ∑ v ∈ B3, rem v <= 8)
   (hF2_le2 : ((act.filter fun v => (forb4' v).card = 2) \ A_last).card <= 2)
   (hS4_le5 : ∀ c : Fin 4, (act ∩ S4 c).card <= 5)
   (hS12_le3 : ∀ i j : Fin 4, i ≠ j -> ((S4 i ∩ S4 j) ∩ act).card <= 3)
   (hsum_rem13 : ∑ v ∈ act, rem v <= 13)
   (hrem_le3 : ∀ v, rem v <= 3)
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   (Sch : Fin 13 -> Finset (Fin 4))
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   (hE_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) <= (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2))
   (hg_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
     lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch <=
       lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch')
   (hcut : ∀ c_hi c_lo : Fin 4,
     (univ.filter fun v => c_lo ∈ Sch v).card + 2 <= (univ.filter fun v => c_hi ∈ Sch v).card ->
     ∃ R : Finset (Fin 4), c_hi ∈ R /\ c_lo ∉ R /\
       (∀ c ∈ R, (univ.filter fun v => c_hi ∈ Sch v).card - 1 <= (univ.filter fun v => c ∈ Sch v).card) /\
       (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v -> ∀ c' ∉ R, c' ∈ Sch v \/ c' ∈ forb4' v))
   (hnot_perm : ¬ permOk tight2 A_last N3 S4 Sch)
   (hld_le4 : ∀ c : Fin 4, (univ.filter fun v => c ∈ Sch v).card <= 4)
   (hC4_le2 : (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch v).card = 4).card <= 2)
   (hG4_empty : Good4 = ∅ -> ∀ c : Fin 4, (univ.filter fun v => c ∈ Sch v).card <= 3)
   (hpair_nonG4 : ∀ c1 c2 c3 c4 : Fin 4, c1 ≠ c2 -> c1 ≠ c3 -> c1 ≠ c4 -> c2 ≠ c3 -> c2 ≠ c4 -> c3 ≠ c4 ->
     ∀ V : Finset (Fin 13), V ⊆ act \ Good4 ->
       (∀ v ∈ V, (c3 ∈ Sch v \/ c3 ∈ forb4' v) /\ (c4 ∈ Sch v \/ c4 ∈ forb4' v)) ->
       (∑ v ∈ V, ((if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0))) <= 6) :
   ∀ c : Fin 4, (univ.filter fun v => c ∈ Sch v).card = 4 ->
     ((univ.filter fun v => c ∈ Sch v) ∩ Good4).Nonempty := by
 let f : Fin 4 -> Finset (Fin 13) := fun c => univ.filter fun v => c ∈ Sch v
 have hld_le4' : ∀ c : Fin 4, (f c).card <= 4 := hld_le4
 let C4 := univ.filter fun c : Fin 4 => (f c).card = 4
 have hC4_le2' : C4.card <= 2 := hC4_le2
 let badC4 := fun S : Fin 13 -> Finset (Fin 4) => univ.filter fun c : Fin 4 =>
   (univ.filter fun v => c ∈ S v).card = 4 /\ (univ.filter fun v => c ∈ S v) ∩ Good4 = ∅
 have hact_of : ∀ v c, c ∈ Sch v -> v ∈ act := fun v c hc =>
   hSch_act v (by rw [← hSc v]; exact card_pos.mpr ⟨c, hc⟩)
 have hsum_loads : ∑ c : Fin 4, (f c).card <= 13 := by
   have h1 := sum_load_eq_sum_need Sch rem hSc
   have h2 : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v :=
     (sum_subset (subset_univ act) fun v _ hna => by by_contra h0; exact hna (hSch_act v (by omega))).symm
   change ∑ c : Fin 4, (f c).card = ∑ v : Fin 13, rem v at h1
   omega
 have hdrop : ∀ (c1 : Fin 4), (f c1).card = 4 -> f c1 ∩ Good4 = ∅ ->
     ∀ Sch' : Fin 13 -> Finset (Fin 4),
       (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
       (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
       (badC4 Sch').card < (badC4 Sch).card -> False := by
   intro c1 hc1_4 hc1_e Sch' hSc' hSd' hE' hlt
   have hnot_C4 : ¬ C4_ok B3 Good4 Good4_always N3 S4 Sch := by
     rintro ⟨p0, p1, _, hcov, hp0, hp1⟩
     rcases hcov c1 hc1_4 with rfl | rfl
     . obtain ⟨g, hg⟩ := hp0 hc1_4; exact notMem_empty g (hc1_e ▸ hg)
     . obtain ⟨⟨g, hg1, hga | ⟨hgg, _⟩⟩, _⟩ := hp1 hc1_4
       . exact notMem_empty g (hc1_e ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g, hg1⟩, hG4a_sub hga⟩)
       . exact notMem_empty g (hc1_e ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g, hg1⟩, hgg⟩)
   have hle := hg_min Sch' hSc' hSd' hE'
   dsimp only [lexG] at hle
   rw [if_neg hnot_perm, if_neg hnot_C4] at hle
   have h4' : (univ.filter fun c : Fin 4 =>
       (univ.filter fun v => c ∈ Sch' v).card = 3 /\
       (univ.filter fun v => c ∈ Sch' v) ⊆ B3).card <= 4 :=
     (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
   change 128 + 32 + 8 * (badC4 Sch).card + _ <=
     (if permOk tight2 A_last N3 S4 Sch' then 0 else 128) +
     (if C4_ok B3 Good4 Good4_always N3 S4 Sch' then 0 else 32) +
     8 * (badC4 Sch').card + _ at hle
   split_ifs at hle <;> omega
 intro c1 hc1_4
 change (f c1).card = 4 at hc1_4
 by_contra hc1_ne
 have hc1_e : f c1 ∩ Good4 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => hc1_ne ⟨v, hv⟩
 let step : Fin 4 -> Fin 4 -> Prop := fun a b => ∃ v : Fin 13, a ∈ Sch v /\ b ∉ Sch v /\ b ∉ forb4' v
 let R : Finset (Fin 4) := univ.filter fun c => Relation.ReflTransGen step c1 c
 have hc1_R : c1 ∈ R := mem_filter.mpr ⟨mem_univ c1, Relation.ReflTransGen.refl⟩
 have hR_cl : ∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v -> ∀ c' ∉ R, c' ∈ Sch v \/ c' ∈ forb4' v := fun c hc v hcv c' hc' => by
   by_contra hb; push Not at hb
   exact hc' (mem_filter.mpr ⟨mem_univ c', Relation.ReflTransGen.tail (mem_filter.mp hc).2 ⟨v, hcv, hb.1, hb.2⟩⟩)
 have hR_ge3 : ∀ c ∈ R, 3 <= (f c).card := fun c hc => by
   by_contra hlt; push Not at hlt
   obtain ⟨R0, hc1_R0, hc_nR0, _, hR0_cl⟩ := hcut c1 c (by change (f c).card + 2 <= (f c1).card; omega)
   have hR_sub_R0 : ∀ d, Relation.ReflTransGen step c1 d -> d ∈ R0 := fun d hrt => by
     induction hrt with
     | refl => exact hc1_R0
     | @tail x y _ hxy ih =>
       obtain ⟨v, hvx, hvny, hvnfy⟩ := hxy
       by_contra hynR0
       rcases hR0_cl x ih v hvx y hynR0 with h1 | h2; exact hvny h1; exact hvnfy h2
   exact hc_nR0 (hR_sub_R0 c (mem_filter.mp hc).2)
 have hex_G4_R : ∃ c ∈ R, (f c ∩ Good4).Nonempty := by
   by_contra hnone; push Not at hnone
   have hR_nG4 : ∀ c ∈ R, f c ∩ Good4 = ∅ := hnone
   have hR_le3 : R.card <= 3 := by
     by_contra h4; push Not at h4
     have hRu : R = univ := eq_of_subset_of_card_le (subset_univ R) (by rw [card_univ, Fintype.card_fin]; omega)
     have hG4_ne : Good4.Nonempty := by
       by_contra he; have := hG4_empty (eq_empty_iff_forall_notMem.mpr fun v hv => he ⟨v, hv⟩) c1; change (f c1).card <= 3 at this; omega
     obtain ⟨g, hg⟩ := hG4_ne
     obtain ⟨cg, hcg⟩ := card_pos.mp (by rw [hSc g]; exact hG4_rem_pos g hg : 0 < (Sch g).card)
     exact notMem_empty g (hR_nG4 cg (hRu ▸ mem_univ cg) ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g, hcg⟩, hg⟩)
   have hR_pos : 1 <= R.card := card_pos.mpr ⟨c1, hc1_R⟩
   by_cases hR1 : R.card = 1
   . have hReq : R = {c1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc1_R) (by rw [card_singleton]; omega)).symm
     have hle2 := nonG4_cut_r1 hforb_le2 (fun v hv hn => ⟨(hG4_rem2_B3 v hv hn).1, fun h2 => ((hG4_rem2_B3 v hv hn).2 h2).1⟩)
       hF2_le2 hSc c1 (f c1) (fun v hv => mem_sdiff.mpr ⟨hact_of v c1 (mem_filter.mp hv).2,
         fun hg => notMem_empty v (hc1_e ▸ mem_inter.mpr ⟨hv, hg⟩)⟩)
       (fun v hv => (mem_filter.mp hv).2) (fun v hv c' hc' => hR_cl c1 hc1_R v (mem_filter.mp hv).2 c' (by rw [hReq]; simp [hc']))
     omega
   . by_cases hR2 : R.card = 2
     . obtain ⟨c2, hc2⟩ := card_pos.mp (by rw [card_erase_of_mem hc1_R]; omega : 0 < (R.erase c1).card)
       have h12 : c1 ≠ c2 := (mem_erase.mp hc2).1.symm
       have hc2_R : c2 ∈ R := (mem_erase.mp hc2).2
       have hReq : R = {c1, c2} := (eq_of_subset_of_card_le (insert_subset hc1_R (singleton_subset_iff.mpr hc2_R)) (by rw [card_pair h12]; omega)).symm
       obtain ⟨c3, c4, h13, h14, h23, h24, h34, _⟩ := exists_other2_fin4 c1 c2 h12
       have hV := hpair_nonG4 c1 c2 c3 c4 h12 h13 h14 h23 h24 h34 (f c1 ∪ f c2)
         (fun v hv => by
           rcases mem_union.mp hv with h1 | h2
           . exact mem_sdiff.mpr ⟨hact_of v c1 (mem_filter.mp h1).2, fun hg => notMem_empty v (hc1_e ▸ mem_inter.mpr ⟨h1, hg⟩)⟩
           . exact mem_sdiff.mpr ⟨hact_of v c2 (mem_filter.mp h2).2, fun hg => notMem_empty v (hR_nG4 c2 hc2_R ▸ mem_inter.mpr ⟨h2, hg⟩)⟩)
         (fun v hv => by
           have h3n : c3 ∉ R := by rw [hReq]; simp [h13.symm, h23.symm]
           have h4n : c4 ∉ R := by rw [hReq]; simp [h14.symm, h24.symm]
           rcases mem_union.mp hv with h1 | h2
           . exact ⟨hR_cl c1 hc1_R v (mem_filter.mp h1).2 c3 h3n, hR_cl c1 hc1_R v (mem_filter.mp h1).2 c4 h4n⟩
           . exact ⟨hR_cl c2 hc2_R v (mem_filter.mp h2).2 c3 h3n, hR_cl c2 hc2_R v (mem_filter.mp h2).2 c4 h4n⟩)
       have hsum_eq : ∑ v ∈ f c1 ∪ f c2, ((if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0)) =
           (f c1).card + (f c2).card := by
         rw [sum_add_distrib, ← card_filter, ← card_filter]
         congr 1
         . congr 1; ext v; simp only [mem_filter, mem_union, f, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
         . congr 1; ext v; simp only [mem_filter, mem_union, f, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
       have := hR_ge3 c2 hc2_R; omega
     . have hR3 : R.card = 3 := by omega
       obtain ⟨c4, hc4⟩ := card_pos.mp (by rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]; omega : 0 < (univ \ R).card)
       have hc4_nR : c4 ∉ R := (mem_sdiff.mp hc4).2
       have hcut3 := nonG4_cut_r3 (fun v hv hn => ⟨(hG4_rem2_B3 v hv hn).1, fun h2 => ((hG4_rem2_B3 v hv hn).2 h2).2⟩)
         hB3_sum8 (hS4_le5 c4) c4 (fun v => hforb_iff v c4) Sch hSc R hc4_nR
         (fun v _ ⟨c, hc⟩ => hR_cl c (mem_inter.mp hc).2 v (mem_inter.mp hc).1 c4 hc4_nR)
       have hsum_ge10 : 10 <= ∑ v ∈ act \ Good4, (Sch v ∩ R).card := by
         have h1 : ∑ c ∈ R, (f c).card = ∑ v ∈ act \ Good4, (Sch v ∩ R).card := by
           calc ∑ c ∈ R, (f c).card
               = ∑ c ∈ R, ∑ v ∈ act \ Good4, (if c ∈ Sch v then 1 else 0) := sum_congr rfl fun c hc => by
                   rw [← card_filter]; congr 1; ext v; simp only [f, mem_filter, mem_univ, true_and, mem_sdiff]
                   exact ⟨fun h => ⟨⟨hact_of v c h, fun hg => notMem_empty v (hR_nG4 c hc ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, h⟩, hg⟩)⟩, h⟩, fun h => h.2⟩
             _ = ∑ v ∈ act \ Good4, ∑ c ∈ R, (if c ∈ Sch v then 1 else 0) := sum_comm
             _ = ∑ v ∈ act \ Good4, (Sch v ∩ R).card := sum_congr rfl fun v _ => by
                   rw [← card_filter]; congr 1; ext c; simp [and_comm]
         rw [← h1, ← add_sum_erase R (fun c => (f c).card) hc1_R]
         have hge6 : 6 <= ∑ c ∈ R.erase c1, (f c).card := by
           calc 6 = ∑ _c ∈ R.erase c1, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc1_R, hR3]
             _ <= _ := sum_le_sum fun c hc => hR_ge3 c (mem_erase.mp hc).2
         omega
       omega
 have hc1_C4 : c1 ∈ C4 := mem_filter.mpr ⟨mem_univ c1, hc1_4⟩
 by_cases hC4_1 : C4.card = 1
 . have hC4_eq : C4 = {c1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc1_C4) (by rw [card_singleton]; omega)).symm
   obtain ⟨cs, hcs_R, hcs_G4⟩ := hex_G4_R
   have h1s : c1 ≠ cs := fun h => by subst h; exact hc1_ne hcs_G4
   obtain ⟨p, hnd, hch⟩ := exists_nodup_chain_of_rtg (mem_filter.mp hcs_R).2 h1s
   have hrest3 : ∀ c ∈ p ++ [cs], (f c).card = 3 := fun c hc => by
     have hne : c ≠ c1 := fun h => by subst h; exact (List.nodup_cons.mp hnd).1 hc
     have hle3 : (f c).card <= 3 := by
       have := hld_le4' c
       have hnc4 : c ∉ C4 := by rw [hC4_eq]; simp [hne]
       have : (f c).card ≠ 4 := fun h4 => hnc4 (mem_filter.mpr ⟨mem_univ c, h4⟩)
       omega
     have hcR : c ∈ R := by
       have hreach_list : ∀ (L : List (Fin 4)) (a : Fin 4), List.IsChain step (a :: L) ->
           Relation.ReflTransGen step c1 a -> ∀ x ∈ L, Relation.ReflTransGen step c1 x := by
         intro L; induction L with
         | nil => intro _ _ _ x hx; exact absurd hx List.not_mem_nil
         | cons y ys ih =>
           intro a hcl ha x hx
           rw [List.isChain_cons_cons] at hcl
           have hy : Relation.ReflTransGen step c1 y := Relation.ReflTransGen.tail ha hcl.1
           rcases List.mem_cons.mp hx with rfl | hxs; exact hy; exact ih y hcl.2 hy x hxs
       exact mem_filter.mpr ⟨mem_univ c, hreach_list (p ++ [cs]) c1 hch Relation.ReflTransGen.refl c hc⟩
     have := hR_ge3 c hcR; omega
   obtain ⟨Sch', hSc', hSd', hE', hld', hbs, _⟩ := shift_chain_4_to_3 p.length Sch hSc hSd c1 cs p rfl hnd hc1_4 hrest3 hch
   have hbad0 : badC4 Sch' = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc => by
     have hc4' := (mem_filter.mp hc).2.1; have hce' := (mem_filter.mp hc).2.2
     rw [hld' c] at hc4'
     by_cases h1 : c = c1
     . rw [if_pos h1] at hc4'; omega
     . rw [if_neg h1] at hc4'
       by_cases h2 : c = cs
       . subst h2; obtain ⟨g, hg⟩ := hcs_G4
         exact notMem_empty g (hce' ▸ mem_inter.mpr ⟨hbs (mem_inter.mp hg).1, (mem_inter.mp hg).2⟩)
       . rw [if_neg h2] at hc4'
         have : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, hc4'⟩
         rw [hC4_eq] at this; exact h1 (mem_singleton.mp this)
   exact hdrop c1 hc1_4 hc1_e Sch' hSc' hSd' hE' (by rw [hbad0, card_empty]; exact card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, hc1_4, hc1_e⟩⟩)
 . have hC4_2 : C4.card = 2 := by have := card_pos.mpr ⟨c1, hc1_C4⟩; omega
   obtain ⟨c2, hc2⟩ := card_pos.mp (by rw [card_erase_of_mem hc1_C4]; omega : 0 < (C4.erase c1).card)
   have h12 : c1 ≠ c2 := (mem_erase.mp hc2).1.symm
   have hc2_4 : (f c2).card = 4 := (mem_filter.mp (mem_erase.mp hc2).2).2
   have hC4_eq : C4 = {c1, c2} := (eq_of_subset_of_card_le (insert_subset hc1_C4 (singleton_subset_iff.mpr (mem_erase.mp hc2).2)) (by rw [card_pair h12]; omega)).symm
   obtain ⟨c3a, c4a, h13a, h14a, h23a, h24a, h34a, hu4a⟩ := exists_other2_fin4 c1 c2 h12
   have hex_ord : ∃ c3 c4 : Fin 4, c1 ≠ c3 /\ c1 ≠ c4 /\ c2 ≠ c3 /\ c2 ≠ c4 /\ c3 ≠ c4 /\
       (univ : Finset (Fin 4)) = {c1, c2, c3, c4} /\ (f c4).card <= 2 /\ (f c3).card <= 3 := by
     have hsp : ∑ c : Fin 4, (f c).card = (f c1).card + (f c2).card + (f c3a).card + (f c4a).card := by
       rw [hu4a, sum_insert (by simp [h12, h13a, h14a]), sum_insert (by simp [h23a, h24a]), sum_pair h34a]; ring
     have h3le3 : (f c3a).card <= 3 := by
       have := hld_le4' c3a; have : c3a ∉ C4 := by rw [hC4_eq]; simp [h13a.symm, h23a.symm]
       have : (f c3a).card ≠ 4 := fun h => this (mem_filter.mpr ⟨mem_univ _, h⟩); omega
     have h4le3 : (f c4a).card <= 3 := by
       have := hld_le4' c4a; have : c4a ∉ C4 := by rw [hC4_eq]; simp [h14a.symm, h24a.symm]
       have : (f c4a).card ≠ 4 := fun h => this (mem_filter.mpr ⟨mem_univ _, h⟩); omega
     by_cases h4le2 : (f c4a).card <= 2
     . exact ⟨c3a, c4a, h13a, h14a, h23a, h24a, h34a, hu4a, h4le2, h3le3⟩
     . refine ⟨c4a, c3a, h14a, h13a, h24a, h23a, h34a.symm, ?_, by omega, h4le3⟩
       rw [hu4a]; ext c; simp only [mem_insert, mem_singleton]
       constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
   obtain ⟨c3, c4, h13, h14, h23, h24, h34, hu4, hc4_le2, hc3_le3⟩ := hex_ord
   have hc4_nR : c4 ∉ R := fun h => by have := hR_ge3 c4 h; omega
   have hR_sub3 : R ⊆ {c1, c2, c3} := fun c hc => by
     have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
     simp only [mem_insert, mem_singleton] at this ⊢
     rcases this with rfl | rfl | rfl | rfl
     . exact Or.inl rfl
     . exact Or.inr (Or.inl rfl)
     . exact Or.inr (Or.inr rfl)
     . exact absurd hc hc4_nR
   have hmove13 : (f c3).card = 3 -> (f c3 ∩ Good4).Nonempty ->
       ∀ v, c1 ∈ Sch v -> c3 ∉ Sch v -> c3 ∉ forb4' v -> False := fun hc3_3 h3G v hv1 hvn3 hvnf3 => by
     have hm := move1_props hSc hSd hv1 hvn3 hvnf3
     have hbad_sub : badC4 (update Sch v (insert c3 ((Sch v).erase c1))) ⊆ (badC4 Sch).erase c1 := fun c hc => by
       have hc4' := (mem_filter.mp hc).2.1; have hce' := (mem_filter.mp hc).2.2
       rw [hm.2.2.2.1 c] at hc4'
       by_cases hcc1 : c = c1
       . rw [if_pos hcc1] at hc4'; change (f c1).card - 1 = 4 at hc4'; omega
       . rw [if_neg hcc1] at hc4'
         by_cases hcc3 : c = c3
         . rw [hcc3] at hce'; obtain ⟨g, hg⟩ := h3G
           have hgf' : g ∈ univ.filter fun u => c3 ∈ update Sch v (insert c3 ((Sch v).erase c1)) u := by
             rw [hm.2.2.1 c3, if_neg h13.symm, if_pos rfl]; exact mem_insert_of_mem (mem_inter.mp hg).1
           exact absurd (hce' ▸ mem_inter.mpr ⟨hgf', (mem_inter.mp hg).2⟩) (notMem_empty g)
         . rw [if_neg hcc3] at hc4'
           have hfeq : univ.filter (fun u => c ∈ update Sch v (insert c3 ((Sch v).erase c1)) u) = f c := by
             rw [hm.2.2.1 c, if_neg hcc1, if_neg hcc3]
           rw [hfeq] at hce'
           exact mem_erase.mpr ⟨hcc1, mem_filter.mpr ⟨mem_univ c, hc4', hce'⟩⟩
     have hlt : (badC4 (update Sch v (insert c3 ((Sch v).erase c1)))).card < (badC4 Sch).card :=
       (card_le_card hbad_sub).trans_lt (card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ c1, hc1_4, hc1_e⟩))
     exact hdrop c1 hc1_4 hc1_e _ hm.1 hm.2.1 (hm.2.2.2.2.1 (by change (f c3).card + 1 = (f c1).card; omega)) hlt
   have hchain123 : (f c3).card = 3 -> (f c3 ∩ Good4).Nonempty ->
       ∀ v1 v2, v1 ≠ v2 -> c1 ∈ Sch v1 -> c2 ∉ Sch v1 -> c2 ∉ forb4' v1 ->
       c2 ∈ Sch v2 -> c3 ∉ Sch v2 -> c3 ∉ forb4' v2 ->
       (f c2 ∩ Good4 = ∅ \/ ((f c2).erase v2 ∩ Good4).Nonempty) -> False :=
       fun hc3_3 h3G v1 v2 hv12 h1a h1nb h1nfb h2b h2nc h2nfc h2keep => by
     have hc2p := chain2_props hSc hSd hv12 h12 h13 h23 h1a h1nb h1nfb h2b h2nc h2nfc
     let Sch' := update (update Sch v1 (insert c2 ((Sch v1).erase c1))) v2 (insert c3 ((update Sch v1 (insert c2 ((Sch v1).erase c1)) v2).erase c2))
     have hbad_sub : badC4 Sch' ⊆ (badC4 Sch).erase c1 := fun c hc => by
       have hc4' := (mem_filter.mp hc).2.1; have hce' := (mem_filter.mp hc).2.2
       rw [hc2p.2.2.2.1 c] at hc4'
       by_cases hcc1 : c = c1
       . rw [if_pos hcc1] at hc4'; change (f c1).card - 1 = 4 at hc4'; omega
       . rw [if_neg hcc1] at hc4'
         by_cases hcc3 : c = c3
         . rw [hcc3] at hce'; obtain ⟨g, hg⟩ := h3G
           have hgf' : g ∈ univ.filter fun u => c3 ∈ Sch' u := by
             rw [hc2p.2.2.1 c3, if_neg h13.symm, if_neg h23.symm, if_pos rfl]; exact mem_insert_of_mem (mem_inter.mp hg).1
           exact absurd (hce' ▸ mem_inter.mpr ⟨hgf', (mem_inter.mp hg).2⟩) (notMem_empty g)
         . rw [if_neg hcc3] at hc4'
           by_cases hcc2 : c = c2
           . rw [hcc2] at hce' ⊢
             rcases h2keep with h2e | ⟨g, hg⟩
             . exact mem_erase.mpr ⟨h12.symm, mem_filter.mpr ⟨mem_univ c2, hc2_4, h2e⟩⟩
             . have hgf' : g ∈ univ.filter fun u => c2 ∈ Sch' u := by
                 rw [hc2p.2.2.1 c2, if_neg h12.symm, if_pos rfl]; exact mem_insert_of_mem (mem_inter.mp hg).1
               exact absurd (hce' ▸ mem_inter.mpr ⟨hgf', (mem_inter.mp hg).2⟩) (notMem_empty g)
           . have hfeq : univ.filter (fun u => c ∈ Sch' u) = f c := by
               rw [hc2p.2.2.1 c, if_neg hcc1, if_neg hcc2, if_neg hcc3]
             rw [hfeq] at hce'
             exact mem_erase.mpr ⟨hcc1, mem_filter.mpr ⟨mem_univ c, hc4', hce'⟩⟩
     have hlt : (badC4 Sch').card < (badC4 Sch).card :=
       (card_le_card hbad_sub).trans_lt (card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ c1, hc1_4, hc1_e⟩))
     exact hdrop c1 hc1_4 hc1_e Sch' hc2p.1 hc2p.2.1 (hc2p.2.2.2.2 (by change (f c3).card + 1 = (f c1).card; omega)) hlt
   by_cases hCaseA : c3 ∈ R /\ (f c3 ∩ Good4).Nonempty
   . obtain ⟨hc3_R, h3G⟩ := hCaseA
     have hc3_3 : (f c3).card = 3 := by have := hR_ge3 c3 hc3_R; omega
     by_cases hdir13 : step c1 c3
     . obtain ⟨v, hv1, hvn3, hvnf3⟩ := hdir13; exact hmove13 hc3_3 h3G v hv1 hvn3 hvnf3
     . obtain ⟨p, hnd, hch⟩ := exists_nodup_chain_of_rtg (mem_filter.mp hc3_R).2 h13
       have hp_eq : p = [c2] := by
         cases p with
         | nil => simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch; exact absurd hch.1 hdir13
         | cons x xs =>
           have hx_ne1 : x ≠ c1 := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
           have hx_ne3 : x ≠ c3 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
           have hx_R : x ∈ R := by
             simp only [List.cons_append, List.isChain_cons_cons] at hch
             exact mem_filter.mpr ⟨mem_univ x, Relation.ReflTransGen.single hch.1⟩
           have hx_eq2 : x = c2 := by
             have := hR_sub3 hx_R; simp only [mem_insert, mem_singleton] at this
             rcases this with rfl | rfl | rfl; exact absurd rfl hx_ne1; rfl; exact absurd rfl hx_ne3
           rw [hx_eq2] at hnd hch ⊢
           cases xs with
           | nil => rfl
           | cons y ys =>
             exfalso
             simp only [List.cons_append, List.isChain_cons_cons] at hch
             have hy_R : y ∈ R := mem_filter.mpr ⟨mem_univ y, Relation.ReflTransGen.tail (Relation.ReflTransGen.single hch.1) hch.2.1⟩
             have hy_ne1 : y ≠ c1 := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
             have hy_ne2 : y ≠ c2 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
             have hy_ne3 : y ≠ c3 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h])
             have := hR_sub3 hy_R; simp only [mem_insert, mem_singleton] at this
             rcases this with rfl | rfl | rfl <;> contradiction
       subst hp_eq
       simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch
       obtain ⟨v1, h1a, h1nb, h1nfb⟩ := hch.1
       obtain ⟨v2, h2b, h2nc, h2nfc⟩ := hch.2.1
       have hv12 : v1 ≠ v2 := fun h => h1nb (h ▸ h2b)
       by_cases h2ok : f c2 ∩ Good4 = ∅ \/ ((f c2).erase v2 ∩ Good4).Nonempty
       . exact hchain123 hc3_3 h3G v1 v2 hv12 h1a h1nb h1nfb h2b h2nc h2nfc h2ok
       . push Not at h2ok
         have hv2_G4 : v2 ∈ Good4 := by
           by_contra hn
           obtain ⟨g, hg⟩ := h2ok.1
           have hgv2 : g ≠ v2 := fun h => hn (h ▸ (mem_inter.mp hg).2)
           exact notMem_empty g (h2ok.2 ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hgv2, (mem_inter.mp hg).1⟩, (mem_inter.mp hg).2⟩)
         have h2G4_eq : f c2 ∩ Good4 = {v2} := eq_singleton_iff_unique_mem.mpr
           ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v2, h2b⟩, hv2_G4⟩, fun g hg => by
             by_contra hne; exact notMem_empty g (h2ok.2 ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hne, (mem_inter.mp hg).1⟩, (mem_inter.mp hg).2⟩)⟩
         have hex_w : ∃ w ∈ f c2 \ Good4, c3 ∉ Sch w /\ c3 ∉ forb4' w := by
           by_contra hall; push Not at hall
           have h1_cl : ∀ v ∈ f c1, c3 ∈ Sch v \/ c3 ∈ forb4' v := fun v hv => by
             by_contra hb; push Not at hb; exact hdir13 ⟨v, (mem_filter.mp hv).2, hb.1, hb.2⟩
           have hc2_R : c2 ∈ R := mem_filter.mpr ⟨mem_univ c2, Relation.ReflTransGen.single ⟨v1, h1a, h1nb, h1nfb⟩⟩
           have hV := hpair_nonG4 c1 c2 c3 c4 h12 h13 h14 h23 h24 h34 ((f c1 ∪ f c2) \ Good4)
             (fun v hv => mem_sdiff.mpr ⟨by rcases mem_union.mp (mem_sdiff.mp hv).1 with h1 | h2; exact hact_of v c1 (mem_filter.mp h1).2; exact hact_of v c2 (mem_filter.mp h2).2, (mem_sdiff.mp hv).2⟩)
             (fun v hv => by
               rcases mem_union.mp (mem_sdiff.mp hv).1 with h1 | h2
               . exact ⟨h1_cl v h1, hR_cl c1 hc1_R v (mem_filter.mp h1).2 c4 hc4_nR⟩
               . exact ⟨by by_contra hb; push Not at hb; exact hb.2 (hall v (mem_sdiff.mpr ⟨h2, (mem_sdiff.mp hv).2⟩) hb.1),
                   hR_cl c2 hc2_R v (mem_filter.mp h2).2 c4 hc4_nR⟩)
           have hsum_eq : ∑ v ∈ (f c1 ∪ f c2) \ Good4, ((if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0)) =
               (f c1).card + (f c2 \ Good4).card := by
             rw [sum_add_distrib, ← card_filter, ← card_filter]
             congr 1
             . congr 1; ext v; simp only [mem_filter, mem_sdiff, mem_union, f, mem_univ, true_and]
               exact ⟨fun h => h.2, fun h => ⟨⟨Or.inl h, fun hg => notMem_empty v (hc1_e ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, h⟩, hg⟩)⟩, h⟩⟩
             . congr 1; ext v; simp only [mem_filter, mem_sdiff, mem_union, f, mem_univ, true_and]
               exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Or.inr h.1, h.2⟩, h.1⟩⟩
           have h2s : (f c2 \ Good4).card = 3 := by
             have := card_sdiff_add_card_inter (f c2) Good4; rw [h2G4_eq, card_singleton] at this; omega
           omega
         obtain ⟨w, hw, hwn3, hwnf3⟩ := hex_w
         have hv1w : v1 ≠ w := fun h => h1nb (h ▸ (mem_filter.mp (mem_sdiff.mp hw).1).2)
         have h2keep' : ((f c2).erase w ∩ Good4).Nonempty :=
           ⟨v2, mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => (mem_sdiff.mp hw).2 (h ▸ hv2_G4), mem_filter.mpr ⟨mem_univ v2, h2b⟩⟩, hv2_G4⟩⟩
         exact hchain123 hc3_3 h3G v1 w hv1w h1a h1nb h1nfb (mem_filter.mp (mem_sdiff.mp hw).1).2 hwn3 hwnf3 (Or.inr h2keep')
   . have hc2_R : c2 ∈ R /\ (f c2 ∩ Good4).Nonempty := by
       obtain ⟨cs, hcs_R, hcs_G4⟩ := hex_G4_R
       have := hR_sub3 hcs_R; simp only [mem_insert, mem_singleton] at this
       rcases this with rfl | rfl | rfl
       . exact absurd hcs_G4 hc1_ne
       . exact ⟨hcs_R, hcs_G4⟩
       . exact absurd ⟨hcs_R, hcs_G4⟩ hCaseA
     obtain ⟨hc2_inR, h2G⟩ := hc2_R
     have h2G_ge2 : 2 <= (f c2 ∩ Good4).card := by
       by_cases hc3_inR : c3 ∈ R
       . have hc3_e : f c3 ∩ Good4 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => hCaseA ⟨hc3_inR, ⟨v, hv⟩⟩
         have hc3_3 : (f c3).card = 3 := by have := hR_ge3 c3 hc3_inR; omega
         have hReq : R = {c1, c2, c3} := (eq_of_subset_of_card_le (insert_subset hc1_R (insert_subset hc2_inR (singleton_subset_iff.mpr hc3_inR))) (by
           have h1 := card_le_card hR_sub3; rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23] at h1 ⊢; omega)).symm
         have hcut3 := nonG4_cut_r3 (fun v hv hn => ⟨(hG4_rem2_B3 v hv hn).1, fun h2 => ((hG4_rem2_B3 v hv hn).2 h2).2⟩)
           hB3_sum8 (hS4_le5 c4) c4 (fun v => hforb_iff v c4) Sch hSc R hc4_nR
           (fun v _ ⟨c, hc⟩ => hR_cl c (mem_inter.mp hc).2 v (mem_inter.mp hc).1 c4 hc4_nR)
         have hsum_eq : ∑ v ∈ act \ Good4, (Sch v ∩ R).card = (f c1).card + (f c2 \ Good4).card + (f c3).card := by
           have h1 : ∑ v ∈ act \ Good4, (Sch v ∩ R).card = ∑ c ∈ R, (f c \ Good4).card := by
             calc ∑ v ∈ act \ Good4, (Sch v ∩ R).card
                 = ∑ v ∈ act \ Good4, ∑ c ∈ R, (if c ∈ Sch v then 1 else 0) := sum_congr rfl fun v _ => by
                     rw [← card_filter]; congr 1; ext c; simp [and_comm]
               _ = ∑ c ∈ R, ∑ v ∈ act \ Good4, (if c ∈ Sch v then 1 else 0) := sum_comm
               _ = ∑ c ∈ R, (f c \ Good4).card := sum_congr rfl fun c _ => by
                     rw [← card_filter]; congr 1; ext v; simp only [f, mem_filter, mem_sdiff, mem_univ, true_and]
                     exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hact_of v c h.1, h.2⟩, h.1⟩⟩
           rw [h1, hReq, sum_insert (by simp [h12, h13]), sum_pair h23]
           have hf1s : f c1 \ Good4 = f c1 := sdiff_eq_left.mpr (disjoint_iff_inter_eq_empty.mpr hc1_e)
           have hf3s : f c3 \ Good4 = f c3 := sdiff_eq_left.mpr (disjoint_iff_inter_eq_empty.mpr hc3_e)
           rw [hf1s, hf3s]; ring
         have := card_sdiff_add_card_inter (f c2) Good4; omega
       . have hV := hpair_nonG4 c1 c2 c3 c4 h12 h13 h14 h23 h24 h34 ((f c1 ∪ f c2) \ Good4)
           (fun v hv => mem_sdiff.mpr ⟨by rcases mem_union.mp (mem_sdiff.mp hv).1 with h1 | h2; exact hact_of v c1 (mem_filter.mp h1).2; exact hact_of v c2 (mem_filter.mp h2).2, (mem_sdiff.mp hv).2⟩)
           (fun v hv => by
             rcases mem_union.mp (mem_sdiff.mp hv).1 with h1 | h2
             . exact ⟨hR_cl c1 hc1_R v (mem_filter.mp h1).2 c3 hc3_inR, hR_cl c1 hc1_R v (mem_filter.mp h1).2 c4 hc4_nR⟩
             . exact ⟨hR_cl c2 hc2_inR v (mem_filter.mp h2).2 c3 hc3_inR, hR_cl c2 hc2_inR v (mem_filter.mp h2).2 c4 hc4_nR⟩)
         have hsum_eq : ∑ v ∈ (f c1 ∪ f c2) \ Good4, ((if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0)) =
             (f c1).card + (f c2 \ Good4).card := by
           rw [sum_add_distrib, ← card_filter, ← card_filter]
           congr 1
           . congr 1; ext v; simp only [mem_filter, mem_sdiff, mem_union, f, mem_univ, true_and]
             exact ⟨fun h => h.2, fun h => ⟨⟨Or.inl h, fun hg => notMem_empty v (hc1_e ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, h⟩, hg⟩)⟩, h⟩⟩
           . congr 1; ext v; simp only [mem_filter, mem_sdiff, mem_union, f, mem_univ, true_and]
             exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Or.inr h.1, h.2⟩, h.1⟩⟩
         have := card_sdiff_add_card_inter (f c2) Good4; omega
     obtain ⟨g1, hg1, g2, hg2, hg12⟩ := one_lt_card.mp (by omega : 1 < (f c2 ∩ Good4).card)
     have hg1_2 : c2 ∈ Sch g1 := (mem_filter.mp (mem_inter.mp hg1).1).2
     have hg2_2 : c2 ∈ Sch g2 := (mem_filter.mp (mem_inter.mp hg2).1).2
     have hg1_G : g1 ∈ Good4 := (mem_inter.mp hg1).2
     have hg2_G : g2 ∈ Good4 := (mem_inter.mp hg2).2
     have hg1_n1 : c1 ∉ Sch g1 := fun h => notMem_empty g1 (hc1_e ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g1, h⟩, hg1_G⟩)
     have hg2_n1 : c1 ∉ Sch g2 := fun h => notMem_empty g2 (hc1_e ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g2, h⟩, hg2_G⟩)
     have hreach12 : step c1 c2 \/ (c3 ∈ R /\ step c1 c3 /\ step c3 c2) := by
       by_cases h12s : step c1 c2
       . exact Or.inl h12s
       . obtain ⟨p, hnd, hch⟩ := exists_nodup_chain_of_rtg (mem_filter.mp hc2_inR).2 h12
         have hp_eq : p = [c3] := by
           cases p with
           | nil => simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch; exact absurd hch.1 h12s
           | cons x xs =>
             have hx_ne1 : x ≠ c1 := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
             have hx_ne2 : x ≠ c2 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
             have hx_R : x ∈ R := by simp only [List.cons_append, List.isChain_cons_cons] at hch; exact mem_filter.mpr ⟨mem_univ x, Relation.ReflTransGen.single hch.1⟩
             have hx_eq3 : x = c3 := by
               have := hR_sub3 hx_R; simp only [mem_insert, mem_singleton] at this
               rcases this with rfl | rfl | rfl; exact absurd rfl hx_ne1; exact absurd rfl hx_ne2; rfl
             rw [hx_eq3] at hnd hch ⊢
             cases xs with
             | nil => rfl
             | cons y ys =>
               exfalso
               simp only [List.cons_append, List.isChain_cons_cons] at hch
               have hy_R : y ∈ R := mem_filter.mpr ⟨mem_univ y, Relation.ReflTransGen.tail (Relation.ReflTransGen.single hch.1) hch.2.1⟩
               have hy_ne1 : y ≠ c1 := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
               have hy_ne3 : y ≠ c3 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
               have hy_ne2 : y ≠ c2 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h])
               have := hR_sub3 hy_R; simp only [mem_insert, mem_singleton] at this
               rcases this with rfl | rfl | rfl <;> contradiction
         subst hp_eq
         simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch
         exact Or.inr ⟨mem_filter.mpr ⟨mem_univ c3, Relation.ReflTransGen.single hch.1⟩, hch.1, hch.2.1⟩
     have hB1 : ∀ g go : Fin 13, g ≠ go -> c2 ∈ Sch g -> c2 ∈ Sch go -> g ∈ Good4 -> go ∈ Good4 ->
         c1 ∉ Sch g -> c1 ∉ forb4' g -> False := fun g go hggo hg2m hgo2m hgG hgoG hgn1 hgnf1 => by
       rcases hreach12 with ⟨v1, hv1_1, hv1_n2, hv1_nf2⟩ | ⟨hc3_R, ⟨v1, hv1_1, hv1_n3, hv1_nf3⟩, ⟨v3, hv3_3, hv3_n2, hv3_nf2⟩⟩
       . have hv1g : v1 ≠ g := fun h => hgn1 (h ▸ hv1_1)
         have hsw := swap2_props hSc hSd hv1g h12 hv1_1 hv1_n2 hv1_nf2 hg2m hgn1 hgnf1
         let Sch' := update (update Sch v1 (insert c2 ((Sch v1).erase c1))) g (insert c1 ((update Sch v1 (insert c2 ((Sch v1).erase c1)) g).erase c2))
         have hbad0 : badC4 Sch' = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc => by
           have hc4' := (mem_filter.mp hc).2.1; have hce' := (mem_filter.mp hc).2.2
           rw [hsw.2.2.2.1 c] at hc4'
           have hcC4 : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, hc4'⟩
           rw [hC4_eq] at hcC4; simp only [mem_insert, mem_singleton] at hcC4
           rcases hcC4 with hc_eq | hc_eq
           . rw [hc_eq] at hce'
             have hgm : g ∈ univ.filter fun u => c1 ∈ Sch' u := by rw [hsw.2.2.1 c1, if_pos rfl]; exact mem_insert_self g _
             exact notMem_empty g (hce' ▸ mem_inter.mpr ⟨hgm, hgG⟩)
           . rw [hc_eq] at hce'
             have hgom : go ∈ univ.filter fun u => c2 ∈ Sch' u := by
               rw [hsw.2.2.1 c2, if_neg h12.symm, if_pos rfl]
               exact mem_insert_of_mem (mem_erase.mpr ⟨hggo.symm, mem_filter.mpr ⟨mem_univ go, hgo2m⟩⟩)
             exact notMem_empty go (hce' ▸ mem_inter.mpr ⟨hgom, hgoG⟩)
         exact hdrop c1 hc1_4 hc1_e Sch' hsw.1 hsw.2.1 hsw.2.2.2.2 (by rw [hbad0, card_empty]; exact card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, hc1_4, hc1_e⟩⟩)
       . have hc3_e : f c3 ∩ Good4 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => hCaseA ⟨hc3_R, ⟨v, hv⟩⟩
         have hv1v3 : v1 ≠ v3 := fun h => hv1_n3 (h ▸ hv3_3)
         have hv1g : v1 ≠ g := fun h => hgn1 (h ▸ hv1_1)
         have hv3g : v3 ≠ g := fun h => notMem_empty g (hc3_e ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g, h ▸ hv3_3⟩, hgG⟩)
         have hcy := cycle3_props hSc hSd hv1v3 hv1g hv3g h13 h12 h23.symm hv1_1 hv1_n3 hv1_nf3 hv3_3 hv3_n2 hv3_nf2 hg2m hgn1 hgnf1
         let Sch' := update (update (update Sch v1 (insert c3 ((Sch v1).erase c1))) v3 (insert c2 ((update Sch v1 (insert c3 ((Sch v1).erase c1)) v3).erase c3))) g (insert c1 ((update (update Sch v1 (insert c3 ((Sch v1).erase c1))) v3 (insert c2 ((update Sch v1 (insert c3 ((Sch v1).erase c1)) v3).erase c3)) g).erase c2))
         have hbad0 : badC4 Sch' = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc => by
           have hc4' := (mem_filter.mp hc).2.1; have hce' := (mem_filter.mp hc).2.2
           rw [hcy.2.2.2.1 c] at hc4'
           have hcC4 : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, hc4'⟩
           rw [hC4_eq] at hcC4; simp only [mem_insert, mem_singleton] at hcC4
           rcases hcC4 with hc_eq | hc_eq
           . rw [hc_eq] at hce'
             have hgm : g ∈ univ.filter fun u => c1 ∈ Sch' u := by rw [hcy.2.2.1 c1, if_pos rfl]; exact mem_insert_self g _
             exact notMem_empty g (hce' ▸ mem_inter.mpr ⟨hgm, hgG⟩)
           . rw [hc_eq] at hce'
             have hgom : go ∈ univ.filter fun u => c2 ∈ Sch' u := by
               rw [hcy.2.2.1 c2, if_neg h12.symm, if_neg h23, if_pos rfl]
               exact mem_insert_of_mem (mem_erase.mpr ⟨hggo.symm, mem_filter.mpr ⟨mem_univ go, hgo2m⟩⟩)
             exact notMem_empty go (hce' ▸ mem_inter.mpr ⟨hgom, hgoG⟩)
         exact hdrop c1 hc1_4 hc1_e Sch' hcy.1 hcy.2.1 hcy.2.2.2.2 (by rw [hbad0, card_empty]; exact card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, hc1_4, hc1_e⟩⟩)
     by_cases hf1 : c1 ∉ forb4' g1
     . exact hB1 g1 g2 hg12 hg1_2 hg2_2 hg1_G hg2_G hg1_n1 hf1
     . by_cases hf2 : c1 ∉ forb4' g2
       . exact hB1 g2 g1 hg12.symm hg2_2 hg1_2 hg2_G hg1_G hg2_n1 hf2
       . push Not at hf1 hf2
         have hg1_nf3 : c3 ∉ forb4' g1 := fun h => hG4_S4_unique g1 hg1_G c1 c3 h13 ((hforb_iff g1 c1).mp hf1) ((hforb_iff g1 c3).mp h)
         have hg1_nf4 : c4 ∉ forb4' g1 := fun h => hG4_S4_unique g1 hg1_G c1 c4 h14 ((hforb_iff g1 c1).mp hf1) ((hforb_iff g1 c4).mp h)
         have hg2_nf3 : c3 ∉ forb4' g2 := fun h => hG4_S4_unique g2 hg2_G c1 c3 h13 ((hforb_iff g2 c1).mp hf2) ((hforb_iff g2 c3).mp h)
         have hg2_nf4 : c4 ∉ forb4' g2 := fun h => hG4_S4_unique g2 hg2_G c1 c4 h14 ((hforb_iff g2 c1).mp hf2) ((hforb_iff g2 c4).mp h)
         have hg1_4 : c4 ∈ Sch g1 := by
           by_contra hn; have hm := move1_props hSc hSd hg1_2 hn hg1_nf4
           have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
         have hg2_4 : c4 ∈ Sch g2 := by
           by_contra hn; have hm := move1_props hSc hSd hg2_2 hn hg2_nf4
           have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
         have hf4_eq : f c4 = {g1, g2} := (eq_of_subset_of_card_le
           (insert_subset (mem_filter.mpr ⟨mem_univ g1, hg1_4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ g2, hg2_4⟩)))
           (by rw [card_pair hg12]; exact hc4_le2)).symm
         have hB2_free3 : (f c3).card = 3 -> ∀ g go : Fin 13, g ≠ go -> c2 ∈ Sch g -> c2 ∈ Sch go ->
             g ∈ Good4 -> go ∈ Good4 -> c1 ∉ Sch g -> c3 ∉ Sch g -> c3 ∉ forb4' g -> False :=
             fun hc3_3 g go hggo hg2m hgo2m hgG hgoG hgn1 hgn3 hgnf3 => by
           rcases hreach12 with ⟨v1, hv1_1, hv1_n2, hv1_nf2⟩ | ⟨hc3_R, ⟨v1, hv1_1, hv1_n3, hv1_nf3⟩, ⟨v3, hv3_3, hv3_n2, hv3_nf2⟩⟩
           . have hv1g : v1 ≠ g := fun h => hgn1 (h ▸ hv1_1)
             have hc2p := chain2_props hSc hSd hv1g h12 h13 h23 hv1_1 hv1_n2 hv1_nf2 hg2m hgn3 hgnf3
             let Sch' := update (update Sch v1 (insert c2 ((Sch v1).erase c1))) g (insert c3 ((update Sch v1 (insert c2 ((Sch v1).erase c1)) g).erase c2))
             have hbad0 : badC4 Sch' = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc => by
               have hc4' := (mem_filter.mp hc).2.1; have hce' := (mem_filter.mp hc).2.2
               rw [hc2p.2.2.2.1 c] at hc4'
               by_cases hcc1 : c = c1; rw [if_pos hcc1] at hc4'; change (f c1).card - 1 = 4 at hc4'; omega
               by_cases hcc3 : c = c3
               . rw [hcc3] at hce'; have hgm : g ∈ univ.filter fun u => c3 ∈ Sch' u := by
                   rw [hc2p.2.2.1 c3, if_neg h13.symm, if_neg h23.symm, if_pos rfl]; exact mem_insert_self g _
                 exact notMem_empty g (hce' ▸ mem_inter.mpr ⟨hgm, hgG⟩)
               . rw [if_neg hcc1, if_neg hcc3] at hc4'
                 have hcC4 : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, hc4'⟩
                 rw [hC4_eq] at hcC4; simp only [mem_insert, mem_singleton] at hcC4
                 have hcc2 : c = c2 := hcC4.resolve_left hcc1; rw [hcc2] at hce'
                 have hgom : go ∈ univ.filter fun u => c2 ∈ Sch' u := by
                   rw [hc2p.2.2.1 c2, if_neg h12.symm, if_pos rfl]
                   exact mem_insert_of_mem (mem_erase.mpr ⟨hggo.symm, mem_filter.mpr ⟨mem_univ go, hgo2m⟩⟩)
                 exact notMem_empty go (hce' ▸ mem_inter.mpr ⟨hgom, hgoG⟩)
             exact hdrop c1 hc1_4 hc1_e Sch' hc2p.1 hc2p.2.1 (hc2p.2.2.2.2 (by change (f c3).card + 1 = (f c1).card; omega))
               (by rw [hbad0, card_empty]; exact card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, hc1_4, hc1_e⟩⟩)
           . have hc3_e : f c3 ∩ Good4 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => hCaseA ⟨hc3_R, ⟨v, hv⟩⟩
             have hv1v3 : v1 ≠ v3 := fun h => hv1_n3 (h ▸ hv3_3)
             have hv1g : v1 ≠ g := fun h => hgn1 (h ▸ hv1_1)
             have hv3g : v3 ≠ g := fun h => notMem_empty g (hc3_e ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g, h ▸ hv3_3⟩, hgG⟩)
             have hm1 := move1_props hSc hSd hv1_1 hv1_n3 hv1_nf3
             let Sch1 := update Sch v1 (insert c3 ((Sch v1).erase c1))
             have hv3_3' : c3 ∈ Sch1 v3 := by dsimp only [Sch1]; rw [update_of_ne hv1v3.symm]; exact hv3_3
             have hv3_n2' : c2 ∉ Sch1 v3 := by dsimp only [Sch1]; rw [update_of_ne hv1v3.symm]; exact hv3_n2
             have hg_2' : c2 ∈ Sch1 g := by dsimp only [Sch1]; rw [update_of_ne hv1g.symm]; exact hg2m
             have hg_n3' : c3 ∉ Sch1 g := by dsimp only [Sch1]; rw [update_of_ne hv1g.symm]; exact hgn3
             have hsw := swap2_props hm1.1 hm1.2.1 hv3g h23.symm hv3_3' hv3_n2' hv3_nf2 hg_2' hg_n3' hgnf3
             let Sch' := update (update Sch1 v3 (insert c2 ((Sch1 v3).erase c3))) g (insert c3 ((update Sch1 v3 (insert c2 ((Sch1 v3).erase c3)) g).erase c2))
             have hbad0 : badC4 Sch' = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc => by
               have hc4' := (mem_filter.mp hc).2.1; have hce' := (mem_filter.mp hc).2.2
               rw [hsw.2.2.2.1 c, hm1.2.2.2.1 c] at hc4'
               by_cases hcc1 : c = c1; rw [if_pos hcc1] at hc4'; change (f c1).card - 1 = 4 at hc4'; omega
               by_cases hcc3 : c = c3
               . rw [hcc3] at hce'; have hgm : g ∈ univ.filter fun u => c3 ∈ Sch' u := by
                   rw [hsw.2.2.1 c3, if_pos rfl]; exact mem_insert_self g _
                 exact notMem_empty g (hce' ▸ mem_inter.mpr ⟨hgm, hgG⟩)
               . rw [if_neg hcc1, if_neg hcc3] at hc4'
                 have hcC4 : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, hc4'⟩
                 rw [hC4_eq] at hcC4; simp only [mem_insert, mem_singleton] at hcC4
                 have hcc2 : c = c2 := hcC4.resolve_left hcc1; rw [hcc2] at hce'
                 have hgom : go ∈ univ.filter fun u => c2 ∈ Sch' u := by
                   rw [hsw.2.2.1 c2, if_neg h23, if_pos rfl]
                   refine mem_insert_of_mem (mem_erase.mpr ⟨hggo.symm, ?_⟩)
                   rw [hm1.2.2.1 c2, if_neg h12.symm, if_neg h23]; exact mem_filter.mpr ⟨mem_univ go, hgo2m⟩
                 exact notMem_empty go (hce' ▸ mem_inter.mpr ⟨hgom, hgoG⟩)
             exact hdrop c1 hc1_4 hc1_e Sch' hsw.1 hsw.2.1 (hsw.2.2.2.2.trans (hm1.2.2.2.2.1 (by change (f c3).card + 1 = (f c1).card; omega)))
               (by rw [hbad0, card_empty]; exact card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, hc1_4, hc1_e⟩⟩)
         by_cases hc3_le2 : (f c3).card <= 2
         . have hg1_3 : c3 ∈ Sch g1 := by
             by_contra hn; have hm := move1_props hSc hSd hg1_2 hn hg1_nf3
             have hlt := hm.2.2.2.2.2 (by change (f c3).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
           have hg2_3 : c3 ∈ Sch g2 := by
             by_contra hn; have hm := move1_props hSc hSd hg2_2 hn hg2_nf3
             have hlt := hm.2.2.2.2.2 (by change (f c3).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
           have hf3_eq : f c3 = {g1, g2} := (eq_of_subset_of_card_le
             (insert_subset (mem_filter.mpr ⟨mem_univ g1, hg1_3⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ g2, hg2_3⟩)))
             (by rw [card_pair hg12]; exact hc3_le2)).symm
           have hc3_nR : c3 ∉ R := fun h => by have := hR_ge3 c3 h; omega
           have hf1_sub : f c1 ⊆ (S4 c3 ∩ S4 c4) ∩ act := fun v hv => by
             have hv_n3 : c3 ∉ Sch v := fun h => by
               have : v ∈ ({g1, g2} : Finset (Fin 13)) := hf3_eq ▸ mem_filter.mpr ⟨mem_univ v, h⟩
               simp only [mem_insert, mem_singleton] at this
               rcases this with rfl | rfl; exact hg1_n1 (mem_filter.mp hv).2; exact hg2_n1 (mem_filter.mp hv).2
             have hv_n4 : c4 ∉ Sch v := fun h => by
               have : v ∈ ({g1, g2} : Finset (Fin 13)) := hf4_eq ▸ mem_filter.mpr ⟨mem_univ v, h⟩
               simp only [mem_insert, mem_singleton] at this
               rcases this with rfl | rfl; exact hg1_n1 (mem_filter.mp hv).2; exact hg2_n1 (mem_filter.mp hv).2
             have h3f := (hR_cl c1 hc1_R v (mem_filter.mp hv).2 c3 hc3_nR).resolve_left hv_n3
             have h4f := (hR_cl c1 hc1_R v (mem_filter.mp hv).2 c4 hc4_nR).resolve_left hv_n4
             exact mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff v c3).mp h3f, (hforb_iff v c4).mp h4f⟩, hact_of v c1 (mem_filter.mp hv).2⟩
           have := (card_le_card hf1_sub).trans (hS12_le3 c3 c4 h34); omega
         . have hc3_3 : (f c3).card = 3 := by omega
           by_cases h1n3 : c3 ∉ Sch g1
           . exact hB2_free3 hc3_3 g1 g2 hg12 hg1_2 hg2_2 hg1_G hg2_G hg1_n1 h1n3 hg1_nf3
           . by_cases h2n3 : c3 ∉ Sch g2
             . exact hB2_free3 hc3_3 g2 g1 hg12.symm hg2_2 hg1_2 hg2_G hg1_G hg2_n1 h2n3 hg2_nf3
             . push Not at h1n3 h2n3
               have hc3_nR : c3 ∉ R := fun h => hCaseA ⟨h, ⟨g1, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g1, h1n3⟩, hg1_G⟩⟩⟩
               have hr1_eq3 : rem g1 = 3 := by
                 have hge := card_le_card (insert_subset hg1_2 (insert_subset h1n3 (singleton_subset_iff.mpr hg1_4)) : ({c2, c3, c4} : Finset (Fin 4)) ⊆ Sch g1)
                 rw [card_insert_of_notMem (by simp [h23, h24]), card_pair h34, hSc g1] at hge
                 have hle : (Sch g1).card <= 3 := (card_le_card (fun c hc => mem_erase.mpr ⟨by intro h; subst h; exact hg1_n1 hc, mem_univ c⟩ : Sch g1 ⊆ univ.erase c1)).trans
                   (by rw [card_erase_of_mem (mem_univ c1), card_univ, Fintype.card_fin])
                 rw [hSc g1] at hle; omega
               have hr2_eq3 : rem g2 = 3 := by
                 have hge := card_le_card (insert_subset hg2_2 (insert_subset h2n3 (singleton_subset_iff.mpr hg2_4)) : ({c2, c3, c4} : Finset (Fin 4)) ⊆ Sch g2)
                 rw [card_insert_of_notMem (by simp [h23, h24]), card_pair h34, hSc g2] at hge
                 have hle : (Sch g2).card <= 3 := (card_le_card (fun c hc => mem_erase.mpr ⟨by intro h; subst h; exact hg2_n1 hc, mem_univ c⟩ : Sch g2 ⊆ univ.erase c1)).trans
                   (by rw [card_erase_of_mem (mem_univ c1), card_univ, Fintype.card_fin])
                 rw [hSc g2] at hle; omega
               obtain ⟨hg1_nAb, hg2_nAb, hAb_ge2⟩ := hAbig_ge2_of_G4_rem3 g1 g2 hg12 hg1_G hg2_G hr1_eq3 hr2_eq3 c1
                 ((hforb_iff g1 c1).mp hf1) ((hforb_iff g2 c1).mp hf2)
               let Q := f c1 \ f c3
               have hQ_ge3 : 3 <= Q.card := by
                 have h1 : f c1 ∩ f c3 ⊆ f c3 \ {g1, g2} := fun v hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).2, fun hm => by
                   simp only [mem_insert, mem_singleton] at hm
                   rcases hm with rfl | rfl; exact hg1_n1 (mem_filter.mp (mem_inter.mp hv).1).2; exact hg2_n1 (mem_filter.mp (mem_inter.mp hv).1).2⟩
                 have h2 : (f c3 \ {g1, g2}).card = 1 := by
                   have hsub : ({g1, g2} : Finset (Fin 13)) ⊆ f c3 :=
                     insert_subset (mem_filter.mpr ⟨mem_univ g1, h1n3⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ g2, h2n3⟩))
                   rw [card_sdiff_of_subset hsub, card_pair hg12, hc3_3]
                 have h3 := card_le_card h1
                 have hsp := card_sdiff_add_card_inter (f c1) (f c3)
                 change Q.card + (f c1 ∩ f c3).card = (f c1).card at hsp; omega
               have hQ_d2 : ∀ v ∈ Q, v ∈ act /\ d3 v = 2 := fun v hv => by
                 have hv1 := (mem_sdiff.mp hv).1; have hvn3 : c3 ∉ Sch v := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, h⟩)
                 have hvn4 : c4 ∉ Sch v := fun h => by
                   have : v ∈ ({g1, g2} : Finset (Fin 13)) := hf4_eq ▸ mem_filter.mpr ⟨mem_univ v, h⟩
                   simp only [mem_insert, mem_singleton] at this
                   rcases this with rfl | rfl; exact hg1_n1 (mem_filter.mp hv1).2; exact hg2_n1 (mem_filter.mp hv1).2
                 have h3f := (hR_cl c1 hc1_R v (mem_filter.mp hv1).2 c3 hc3_nR).resolve_left hvn3
                 have h4f := (hR_cl c1 hc1_R v (mem_filter.mp hv1).2 c4 hc4_nR).resolve_left hvn4
                 have hva := hact_of v c1 (mem_filter.mp hv1).2
                 exact ⟨hva, by have := hforb_d3_ge2 v c3 c4 h34 h3f h4f; have := hd3_act v hva; omega⟩
               have hdj_gA : Disjoint ({g1, g2} : Finset (Fin 13)) A_big := disjoint_left.mpr fun v hv hA => by
                 simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl; exact hg1_nAb hA; exact hg2_nAb hA
               have hdj_gQ : Disjoint ({g1, g2} : Finset (Fin 13)) Q := disjoint_left.mpr fun v hv hQ => by
                 simp only [mem_insert, mem_singleton] at hv
                 rcases hv with rfl | rfl; exact hg1_n1 (mem_filter.mp (mem_sdiff.mp hQ).1).2; exact hg2_n1 (mem_filter.mp (mem_sdiff.mp hQ).1).2
               have hdj_AQ : Disjoint A_big Q := disjoint_left.mpr fun v hA hQ => by
                 have := hAbig_d1 v hA; have := (hQ_d2 v hQ).2; omega
               have hsub_act : ({g1, g2} ∪ A_big) ∪ Q ⊆ act :=
                 union_subset (union_subset (insert_subset (hact_of g1 c2 hg1_2) (singleton_subset_iff.mpr (hact_of g2 c2 hg2_2))) hAbig_sub)
                   (fun v hv => (hQ_d2 v hv).1)
               have hsum_le := sum_le_sum_of_subset (f := fun v => 6 - 2 * d3 v) hsub_act
               rw [sum_union (disjoint_union_left.mpr ⟨hdj_gQ, hdj_AQ⟩), sum_union hdj_gA, sum_pair hg12] at hsum_le
               have hsg1 : 4 <= 6 - 2 * d3 g1 := by have := hG4_d3_le1 g1 hg1_G; omega
               have hsg2 : 4 <= 6 - 2 * d3 g2 := by have := hG4_d3_le1 g2 hg2_G; omega
               have hsA : 4 * A_big.card <= ∑ v ∈ A_big, (6 - 2 * d3 v) := by
                 calc 4 * A_big.card = ∑ _v ∈ A_big, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
                   _ <= _ := sum_le_sum fun v hv => by have := hAbig_d1 v hv; omega
               have hsQ : 2 * Q.card <= ∑ v ∈ Q, (6 - 2 * d3 v) := by
                 calc 2 * Q.card = ∑ _v ∈ Q, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                   _ <= _ := sum_le_sum fun v hv => by have := (hQ_d2 v hv).2; omega
               omega
lemma tier2_c4_ok
   {act Vstar OutStar tight2 A_big A_last t5 B3 Good4 Good4_always : Finset (Fin 13)}
   {d3 rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)}
   {S4 : Fin 4 -> Finset (Fin 13)} {forb4' : Fin 13 -> Finset (Fin 4)}
   (hact_le9 : act.card <= 9) (hsum20 : ∑ v ∈ act, (6 - 2 * d3 v) <= 20)
   (hd3_act : ∀ v ∈ act, d3 v <= 2)
   (hAbig_d1 : ∀ v ∈ A_big, d3 v <= 1)
   (hAl_sub : A_last ⊆ act \ t5)
   (hAl_5_or : A_last.card = 5 \/ (act \ t5).card <= A_last.card + 1)
   (hAl_d1 : ∀ v ∈ act \ t5, d3 v <= 1 -> v ∈ A_last)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_sum8 : ∑ v ∈ B3, rem v <= 8)
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hB3_1_O : ∀ v ∈ B3, rem v = 1 -> v ∈ OutStar)
   (hB3_2_V : ∀ v ∈ B3, rem v = 2 -> ∀ c : Fin 4, v ∈ S4 c -> v ∈ Vstar)
   (hG4_iff : ∀ v ∈ act, v ∈ Good4 ↔ rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4a_iff : ∀ v ∈ act, v ∈ Good4_always ↔ (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4_not_always : ∀ g ∈ Good4, g ∉ Good4_always ->
     (rem g = 2 /\ g ∈ A_last /\ d3 g = 1 /\ (forb4' g).card <= 1) \/
     (rem g = 3 /\ g ∈ t5 /\ d3 g = 1 /\ forb4' g = ∅ /\ 1 <= A_big.card /\ A_big ⊆ A_last))
   (ht5_d1_forb : ∀ v ∈ act, d3 v = 1 -> v ∈ t5 -> forb4' v = ∅)
   (hd2_t2_rem1 : ∀ v ∈ act, d3 v = 2 -> v ∈ tight2 -> rem v <= 1)
   (hforb_iff : ∀ v c, c ∈ forb4' v ↔ v ∈ S4 c)
   (hforb_d3_pos : ∀ v c, c ∈ forb4' v -> 1 <= d3 v)
   (hS4_le5 : ∀ c : Fin 4, (act ∩ S4 c).card <= 5)
   (hS4_t5_le1 : ∀ c : Fin 4, (act ∩ S4 c ∩ t5).card <= 1)
   (hS12_O : ∀ i j : Fin 4, i ≠ j -> ((S4 i ∩ S4 j) ∩ OutStar).card <= 1)
   (hno3 : ∀ i j c : Fin 4, i ≠ j -> ∀ K : Finset (Fin 13), K.card = 3 ->
     (∀ v ∈ K, v ∈ Vstar /\ v ∈ B3 /\ rem v = 2) ->
     Disjoint K (S4 i) -> Disjoint K (S4 j) ->
     (∀ v ∈ K, (N3 v ∩ S4 i).card <= 1 /\ (N3 v ∩ S4 j).card <= 1) -> ¬ K ⊆ S4 c)
   (hsum_rem13 : ∑ v ∈ act, rem v <= 13)
   (hrem_le3 : ∀ v, rem v <= 3)
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   (Sch : Fin 13 -> Finset (Fin 4))
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   (hE_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) <= (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2))
   (hg_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
     lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch <=
       lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch')
   (hnot_perm : ¬ permOk tight2 A_last N3 S4 Sch)
   (hld_le4 : ∀ c : Fin 4, (univ.filter fun v => c ∈ Sch v).card <= 4)
   (hC4_le2 : (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch v).card = 4).card <= 2)
   (hT1 : ∀ c : Fin 4, (univ.filter fun v => c ∈ Sch v).card = 4 ->
     ((univ.filter fun v => c ∈ Sch v) ∩ Good4).Nonempty) :
   C4_ok B3 Good4 Good4_always N3 S4 Sch := by
 let f : Fin 4 -> Finset (Fin 13) := fun c => univ.filter fun v => c ∈ Sch v
 let C4 := univ.filter fun c : Fin 4 => (f c).card = 4
 have hld_le4' : ∀ c : Fin 4, (f c).card <= 4 := hld_le4
 have hC4_le2' : C4.card <= 2 := hC4_le2
 have hact_of : ∀ v c, c ∈ Sch v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
   have hr : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨c, hc⟩
   exact ⟨hSch_act v hr, hr⟩
 have hsum_loads : ∑ c : Fin 4, (f c).card <= 13 := by
   have h1 := sum_load_eq_sum_need Sch rem hSc
   have h2 : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v :=
     (sum_subset (subset_univ act) fun v _ hna => by by_contra h0; exact hna (hSch_act v (by omega))).symm
   change ∑ c : Fin 4, (f c).card = ∑ v : Fin 13, rem v at h1; omega
 by_cases hC4_lt2 : C4.card <= 1
 . by_cases hC4_0 : C4.card = 0
   . refine ⟨(0 : Fin 4), (1 : Fin 4), by decide,
       fun c hc => absurd (card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩⟩ : 0 < C4.card) (by omega),
       fun h => absurd (card_pos.mpr ⟨(0 : Fin 4), mem_filter.mpr ⟨mem_univ (0 : Fin 4), h⟩⟩ : 0 < C4.card) (by omega),
       fun h => absurd (card_pos.mpr ⟨(1 : Fin 4), mem_filter.mpr ⟨mem_univ (1 : Fin 4), h⟩⟩ : 0 < C4.card) (by omega)⟩
   . obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp (by omega : C4.card = 1)
     have hc1_4 : (f c1).card = 4 := (mem_filter.mp (by rw [hc1_eq]; exact mem_singleton_self c1 : c1 ∈ C4)).2
     obtain ⟨c2, _, _, h12, _, _, _, _, _, _⟩ := exists_other3_fin4 c1
     have hc2_n4 : (f c2).card ≠ 4 := fun h => h12 (mem_singleton.mp (by rw [← hc1_eq]; exact mem_filter.mpr ⟨mem_univ c2, h⟩)).symm
     exact ⟨c1, c2, h12, fun c hc => Or.inl (mem_singleton.mp (by rw [← hc1_eq]; exact mem_filter.mpr ⟨mem_univ c, hc⟩)),
       fun h => hT1 c1 h, fun h => absurd h hc2_n4⟩
 . by_contra hnot_C4
   have hC4_2 : C4.card = 2 := by omega
   obtain ⟨c1, c2, h12, hC4_eq⟩ := card_eq_two.mp hC4_2
   have hc1_4 : (f c1).card = 4 := (mem_filter.mp (by rw [hC4_eq]; exact mem_insert_self c1 {c2} : c1 ∈ C4)).2
   have hc2_4 : (f c2).card = 4 := (mem_filter.mp (by rw [hC4_eq]; exact mem_insert_of_mem (mem_singleton_self c2) : c2 ∈ C4)).2
   obtain ⟨c3a, c4a, h13a, h14a, h23a, h24a, h34a, hu4a⟩ := exists_other2_fin4 c1 c2 h12
   have hex_ord : ∃ c3 c4 : Fin 4, c1 ≠ c3 /\ c1 ≠ c4 /\ c2 ≠ c3 /\ c2 ≠ c4 /\ c3 ≠ c4 /\
       (univ : Finset (Fin 4)) = {c1, c2, c3, c4} /\ (f c4).card <= 2 /\ (f c3).card <= 3 := by
     have hsp : ∑ c : Fin 4, (f c).card = (f c1).card + (f c2).card + (f c3a).card + (f c4a).card := by
       rw [hu4a, sum_insert (by simp [h12, h13a, h14a]), sum_insert (by simp [h23a, h24a]), sum_pair h34a]; ring
     have h3le3 : (f c3a).card <= 3 := by
       have := hld_le4' c3a; have : c3a ∉ C4 := by rw [hC4_eq]; simp [h13a.symm, h23a.symm]
       have : (f c3a).card ≠ 4 := fun h => this (mem_filter.mpr ⟨mem_univ _, h⟩); omega
     have h4le3 : (f c4a).card <= 3 := by
       have := hld_le4' c4a; have : c4a ∉ C4 := by rw [hC4_eq]; simp [h14a.symm, h24a.symm]
       have : (f c4a).card ≠ 4 := fun h => this (mem_filter.mpr ⟨mem_univ _, h⟩); omega
     by_cases h4le2 : (f c4a).card <= 2
     . exact ⟨c3a, c4a, h13a, h14a, h23a, h24a, h34a, hu4a, h4le2, h3le3⟩
     . refine ⟨c4a, c3a, h14a, h13a, h24a, h23a, h34a.symm, ?_, by omega, h4le3⟩
       rw [hu4a]; ext c; simp only [mem_insert, mem_singleton]
       constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
   obtain ⟨c3, c4, h13, h14, h23, h24, h34, hu4, hc4_le2, hc3_le3⟩ := hex_ord
   have hwin_C4 : ∀ Sch' : Fin 13 -> Finset (Fin 4),
       (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
       (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
       C4_ok B3 Good4 Good4_always N3 S4 Sch' -> False := fun Sch' hSc' hSd' hE' hC4' => by
     have hle := hg_min Sch' hSc' hSd' hE'
     dsimp only [lexG] at hle
     rw [if_neg hnot_perm, if_neg hnot_C4, if_pos hC4'] at hle
     have hbad0' : (univ.filter fun c : Fin 4 =>
         (univ.filter fun v => c ∈ Sch' v).card = 4 /\
         (univ.filter fun v => c ∈ Sch' v) ∩ Good4 = ∅).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun c hc => by
       obtain ⟨p0, p1, _, hcov, hp0, hp1⟩ := hC4'
       have hc4' := (mem_filter.mp hc).2.1; have hce' := (mem_filter.mp hc).2.2
       rcases hcov c hc4' with rfl | rfl
       . obtain ⟨g, hg⟩ := hp0 hc4'; exact notMem_empty g (hce' ▸ hg)
       . obtain ⟨⟨g, hg1, hga | ⟨hgg, _⟩⟩, _⟩ := hp1 hc4'
         . have hga_act : g ∈ act := hSch_act g (by rw [← hSc' g]; exact card_pos.mpr ⟨c, hg1⟩)
           have hgG : g ∈ Good4 := (hG4_iff g hga_act).mpr (by
             rcases (hG4a_iff g hga_act).mp hga with ⟨h3, _⟩ | hvt; exact Or.inl h3; exact Or.inr (Or.inr hvt))
           exact notMem_empty g (hce' ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g, hg1⟩, hgG⟩)
         . exact notMem_empty g (hce' ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g, hg1⟩, hgg⟩))
     have h4' : (univ.filter fun c : Fin 4 =>
         (univ.filter fun v => c ∈ Sch' v).card = 3 /\
         (univ.filter fun v => c ∈ Sch' v) ⊆ B3).card <= 4 :=
       (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
     rw [hbad0'] at hle; split_ifs at hle <;> omega
   let goodAt := fun p0 p1 : Fin 4 => ∃ g, p1 ∈ Sch g /\ (g ∈ Good4_always \/ (g ∈ Good4 /\ p0 ∉ Sch g))
   let badSet := fun p0 p1 : Fin 4 => ((f p1 ∩ B3).filter fun v =>
     (N3 v ∩ S4 p1).card <= 1 /\ ∀ c : Fin 4, c ≠ p0 -> c ≠ p1 -> c ∉ Sch v)
   have hfail12 : ¬ (goodAt c1 c2 /\ (badSet c1 c2).card <= 2) := fun ⟨hg, hb⟩ =>
     hnot_C4 ⟨c1, c2, h12, fun c hc => by
       have hm : c ∈ ({c1, c2} : Finset (Fin 4)) := by rw [← hC4_eq]; exact mem_filter.mpr ⟨mem_univ c, hc⟩
       simpa using hm,
       fun _ => hT1 c1 hc1_4, fun _ => ⟨hg, hb⟩⟩
   have hfail21 : ¬ (goodAt c2 c1 /\ (badSet c2 c1).card <= 2) := fun ⟨hg, hb⟩ =>
     hnot_C4 ⟨c2, c1, h12.symm, fun c hc => by
       have hm : c ∈ ({c1, c2} : Finset (Fin 4)) := by rw [← hC4_eq]; exact mem_filter.mpr ⟨mem_univ c, hc⟩
       simp only [mem_insert, mem_singleton] at hm; exact hm.symm,
       fun _ => hT1 c2 hc2_4, fun _ => ⟨hg, hb⟩⟩
   have hng_props : ∀ p0 p1 : Fin 4, (p0 = c1 /\ p1 = c2 \/ p0 = c2 /\ p1 = c1) -> ¬ goodAt p0 p1 ->
       (f c3).card = 3 /\ ∀ g ∈ f p1 ∩ Good4, p0 ∈ Sch g /\ g ∉ Good4_always /\ c3 ∉ Sch g /\ c3 ∉ forb4' g := by
     intro p0 p1 hp hng
     have hp0_4 : (f p0).card = 4 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
     have hp1_4 : (f p1).card = 4 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
     have hpne : p0 ≠ p1 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h12; exact h12.symm
     have hp13 : p1 ≠ c3 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h23; exact h13
     have hp14 : p1 ≠ c4 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h24; exact h14
     have hp03 : p0 ≠ c3 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h13; exact h23
     have hp04 : p0 ≠ c4 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h14; exact h24
     have hg_all : ∀ g ∈ f p1 ∩ Good4, p0 ∈ Sch g /\ g ∉ Good4_always /\ c3 ∉ Sch g /\ c3 ∉ forb4' g /\ (f c3).card = 3 := by
       intro g hg
       have hg1 : p1 ∈ Sch g := (mem_filter.mp (mem_inter.mp hg).1).2
       have hgG : g ∈ Good4 := (mem_inter.mp hg).2
       have hnga : g ∉ Good4_always := fun h => hng ⟨g, hg1, Or.inl h⟩
       have hg0 : p0 ∈ Sch g := by by_contra h; exact hng ⟨g, hg1, Or.inr ⟨hgG, h⟩⟩
       rcases hG4_not_always g hgG hnga with ⟨hr2, _, _, hfb1⟩ | ⟨hr3, _, _, hfb0, _, _⟩
       . have hSch_eq : Sch g = {p0, p1} := (eq_of_subset_of_card_le
           (insert_subset hg0 (singleton_subset_iff.mpr hg1)) (by rw [card_pair hpne, hSc g]; omega)).symm
         have hgn3 : c3 ∉ Sch g := by rw [hSch_eq]; simp [hp03.symm, hp13.symm]
         have hgn4 : c4 ∉ Sch g := by rw [hSch_eq]; simp [hp04.symm, hp14.symm]
         have hgf4 : c4 ∈ forb4' g := by
           by_contra hnf; have hm := move1_props hSc hSd hg1 hgn4 hnf
           have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f p1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
         have hgnf3 : c3 ∉ forb4' g := fun hgf3 => by
           have h2 := card_le_card (insert_subset hgf3 (singleton_subset_iff.mpr hgf4) : ({c3, c4} : Finset (Fin 4)) ⊆ forb4' g)
           rw [card_pair h34] at h2; omega
         have hc3_3 : (f c3).card = 3 := by
           by_contra hne3; have hm := move1_props hSc hSd hg1 hgn3 hgnf3
           have hlt := hm.2.2.2.2.2 (by change (f c3).card + 2 <= (f p1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
         exact ⟨hg0, hnga, hgn3, hgnf3, hc3_3⟩
       . have hgnf4 : c4 ∉ forb4' g := by rw [hfb0]; exact notMem_empty c4
         have hgnf3 : c3 ∉ forb4' g := by rw [hfb0]; exact notMem_empty c3
         have hg4 : c4 ∈ Sch g := by
           by_contra hgn4; have hm := move1_props hSc hSd hg1 hgn4 hgnf4
           have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f p1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
         have hSch_eq : Sch g = {p0, p1, c4} := (eq_of_subset_of_card_le
           (insert_subset hg0 (insert_subset hg1 (singleton_subset_iff.mpr hg4)))
           (by rw [card_insert_of_notMem (by simp [hpne, hp04]), card_pair hp14, hSc g]; omega)).symm
         have hgn3 : c3 ∉ Sch g := by rw [hSch_eq]; simp [hp03.symm, hp13.symm, h34]
         have hc3_3 : (f c3).card = 3 := by
           by_contra hne3; have hm := move1_props hSc hSd hg1 hgn3 hgnf3
           have hlt := hm.2.2.2.2.2 (by change (f c3).card + 2 <= (f p1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
         exact ⟨hg0, hnga, hgn3, hgnf3, hc3_3⟩
     obtain ⟨g0, hg0⟩ := hT1 p1 hp1_4
     exact ⟨(hg_all g0 hg0).2.2.2.2, fun g hg => ⟨(hg_all g hg).1, (hg_all g hg).2.1, (hg_all g hg).2.2.1, (hg_all g hg).2.2.2.1⟩⟩
   have hG4_nbad : ∀ p0 p1 : Fin 4, (p0 = c1 /\ p1 = c2 \/ p0 = c2 /\ p1 = c1) ->
       ∀ g ∈ Good4, g ∉ badSet p0 p1 := fun p0 p1 _ g hg hmb => by
     have hg1 := (mem_inter.mp (mem_filter.mp hmb).1).1
     have hgB := (mem_inter.mp (mem_filter.mp hmb).1).2
     have hnc := (mem_filter.mp hmb).2.2
     have hga := hact_of g p1 (mem_filter.mp hg1).2
     have hB := (hB3_iff g hga.1 hga.2).mp hgB
     rcases (hG4_iff g hga.1).mp hg with hr3 | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
     . have hsub : Sch g ⊆ {p0, p1} := fun c hc => by
         by_contra hn; simp only [mem_insert, mem_singleton, not_or] at hn; exact hnc c hn.1 hn.2 hc
       have hle := card_le_card hsub; rw [hSc g, hr3] at hle
       have h2 : ({p0, p1} : Finset (Fin 4)).card <= 2 := card_le_two; omega
     . exact hB.1 hA
     . exact hB.2 ⟨hV, ht⟩
   have hmix : ∀ p0 p1 : Fin 4, (p0 = c1 /\ p1 = c2 \/ p0 = c2 /\ p1 = c1) ->
       ¬ goodAt p0 p1 -> 3 <= (badSet p1 p0).card -> ¬ goodAt p1 p0 := fun p0 p1 hp hng h3b => by
     have hp0_4 : (f p0).card = 4 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
     have hp1_4 : (f p1).card = 4 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
     obtain ⟨g0, hg0⟩ := hT1 p1 hp1_4
     have hg0_p0 : p0 ∈ Sch g0 := ((hng_props p0 p1 hp hng).2 g0 hg0).1
     have hg0_na : g0 ∉ Good4_always := ((hng_props p0 p1 hp hng).2 g0 hg0).2.1
     have hg0_p1 : p1 ∈ Sch g0 := (mem_filter.mp (mem_inter.mp hg0).1).2
     have hsub : insert g0 (badSet p1 p0) ⊆ f p0 := insert_subset (mem_filter.mpr ⟨mem_univ g0, hg0_p0⟩)
       (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).1)
     have hp_sw : p1 = c1 /\ p0 = c2 \/ p1 = c2 /\ p0 = c1 := hp.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)
     have heq : insert g0 (badSet p1 p0) = f p0 := eq_of_subset_of_card_le hsub (by
       rw [card_insert_of_notMem (hG4_nbad p1 p0 hp_sw g0 (mem_inter.mp hg0).2)]; omega)
     rintro ⟨g, hgp0, hga | ⟨hgG, hgn1⟩⟩
     . have hgm : g ∈ insert g0 (badSet p1 p0) := heq ▸ mem_filter.mpr ⟨mem_univ g, hgp0⟩
       rcases mem_insert.mp hgm with rfl | hb; exact hg0_na hga
       have hgact := (hact_of g p0 hgp0).1
       have hgG : g ∈ Good4 := (hG4_iff g hgact).mpr (by
         rcases (hG4a_iff g hgact).mp hga with ⟨h3, _⟩ | hvt; exact Or.inl h3; exact Or.inr (Or.inr hvt))
       exact hG4_nbad p1 p0 hp_sw g hgG hb
     . have hgm : g ∈ insert g0 (badSet p1 p0) := heq ▸ mem_filter.mpr ⟨mem_univ g, hgp0⟩
       rcases mem_insert.mp hgm with rfl | hb; exact hgn1 hg0_p1
       exact hG4_nbad p1 p0 hp_sw g hgG hb
   by_cases hCase21 : ¬ goodAt c1 c2 \/ ¬ goodAt c2 c1
   . have hng_both : ¬ goodAt c1 c2 /\ ¬ goodAt c2 c1 := by
       rcases hCase21 with h1 | h2
       . refine ⟨h1, ?_⟩; by_contra hg21
         have h3b : 3 <= (badSet c2 c1).card := by by_contra hle; exact hfail21 ⟨hg21, by omega⟩
         exact hmix c1 c2 (Or.inl ⟨rfl, rfl⟩) h1 h3b hg21
       . refine ⟨?_, h2⟩; by_contra hg12
         have h3b : 3 <= (badSet c1 c2).card := by by_contra hle; exact hfail12 ⟨hg12, by omega⟩
         exact hmix c2 c1 (Or.inr ⟨rfl, rfl⟩) h2 h3b hg12
     obtain ⟨hc3_3, hng12⟩ := hng_props c1 c2 (Or.inl ⟨rfl, rfl⟩) hng_both.1
     obtain ⟨_, hng21⟩ := hng_props c2 c1 (Or.inr ⟨rfl, rfl⟩) hng_both.2
     by_cases h2g : 2 <= (f c1 ∩ Good4).card
     . obtain ⟨g1, hg1, g2, hg2, hg12⟩ := one_lt_card.mp (by omega : 1 < (f c1 ∩ Good4).card)
       have hg1_2 : c2 ∈ Sch g1 := (hng21 g1 hg1).1
       have hg1_n3 : c3 ∉ Sch g1 := (hng21 g1 hg1).2.2.1
       have hg1_nf3 : c3 ∉ forb4' g1 := (hng21 g1 hg1).2.2.2
       have hg2_2 : c2 ∈ Sch g2 := (hng21 g2 hg2).1
       have hg2_n3 : c3 ∉ Sch g2 := (hng21 g2 hg2).2.2.1
       have hm := move1_props hSc hSd hg1_2 hg1_n3 hg1_nf3
       let Sch' := update Sch g1 (insert c3 ((Sch g1).erase c2))
       refine hwin_C4 Sch' hm.1 hm.2.1 (hm.2.2.2.2.1 (by change (f c3).card + 1 = (f c2).card; omega)) ⟨c3, c1, h13.symm, fun c hc => ?_, fun _ => ?_, fun _ => ⟨?_, ?_⟩⟩
       . rw [hm.2.2.2.1 c] at hc
         by_cases hcc2 : c = c2; rw [if_pos hcc2] at hc; change (f c2).card - 1 = 4 at hc; omega
         by_cases hcc3 : c = c3; exact Or.inl hcc3
         rw [if_neg hcc2, if_neg hcc3] at hc
         have : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, hc⟩
         rw [hC4_eq] at this; simp only [mem_insert, mem_singleton] at this
         exact Or.inr (this.resolve_right hcc2)
       . exact ⟨g1, mem_inter.mpr ⟨by rw [hm.2.2.1 c3, if_neg h23.symm, if_pos rfl]; exact mem_insert_self g1 _, (mem_inter.mp hg1).2⟩⟩
       . refine ⟨g2, by dsimp only [Sch']; rw [update_of_ne hg12.symm]; exact (mem_filter.mp (mem_inter.mp hg2).1).2,
           Or.inr ⟨(mem_inter.mp hg2).2, by dsimp only [Sch']; rw [update_of_ne hg12.symm]; exact hg2_n3⟩⟩
       . have hf1' : (univ.filter fun v => c1 ∈ Sch' v) = f c1 := by rw [hm.2.2.1 c1, if_neg h12, if_neg h13]
         rw [hf1']
         have hsub : ((f c1 ∩ B3).filter fun v => (N3 v ∩ S4 c1).card <= 1 /\ ∀ c, c ≠ c3 -> c ≠ c1 -> c ∉ Sch' v) ⊆ f c1 \ {g1, g2} := fun v hv => by
           refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).1, fun hm2 => ?_⟩
           simp only [mem_insert, mem_singleton] at hm2
           rcases hm2 with hv_eq | hv_eq
           . rw [hv_eq] at hv
             rcases hG4_not_always g1 (mem_inter.mp hg1).2 (hng21 g1 hg1).2.1 with ⟨_, hA, _, _⟩ | ⟨_, _, _, hfb0, _, _⟩
             . have hga := hact_of g1 c1 (mem_filter.mp (mem_inter.mp hg1).1).2
               exact ((hB3_iff g1 hga.1 hga.2).mp (mem_inter.mp (mem_filter.mp hv).1).2).1 hA
             . have hg1_4 : c4 ∈ Sch g1 := by
                 by_contra hn4; have hgnf4 : c4 ∉ forb4' g1 := by rw [hfb0]; exact notMem_empty c4
                 have hm4 := move1_props hSc hSd hg1_2 hn4 hgnf4
                 have hlt := hm4.2.2.2.2.2 (by change (f c4).card + 2 <= (f c2).card; omega); have := hE_min _ hm4.1 hm4.2.1; omega
               have hg1_4' : c4 ∈ Sch' g1 := by
                 dsimp only [Sch']; rw [update_self]; exact mem_insert_of_mem (mem_erase.mpr ⟨h24.symm, hg1_4⟩)
               exact (mem_filter.mp hv).2.2 c4 h34.symm h14.symm hg1_4'
           . rw [hv_eq] at hv
             have hg2_2' : c2 ∈ Sch' g2 := by dsimp only [Sch']; rw [update_of_ne hg12.symm]; exact hg2_2
             exact (mem_filter.mp hv).2.2 c2 h23 h12.symm hg2_2'
         have hle := card_le_card hsub
         have hpair_sub : ({g1, g2} : Finset (Fin 13)) ⊆ f c1 := insert_subset (mem_inter.mp hg1).1 (singleton_subset_iff.mpr (mem_inter.mp hg2).1)
         rw [card_sdiff_of_subset hpair_sub, card_pair hg12, hc1_4] at hle; exact hle
     . obtain ⟨g, hg1⟩ := hT1 c1 hc1_4
       change g ∈ f c1 ∩ Good4 at hg1
       have hg_G : g ∈ Good4 := (mem_inter.mp hg1).2
       have hg_1 : c1 ∈ Sch g := (mem_filter.mp (mem_inter.mp hg1).1).2
       have hg_2 : c2 ∈ Sch g := (hng21 g hg1).1
       have hg_na : g ∉ Good4_always := (hng21 g hg1).2.1
       have hg_n3 : c3 ∉ Sch g := (hng21 g hg1).2.2.1
       have hg_nf3 : c3 ∉ forb4' g := (hng21 g hg1).2.2.2
       have hf1G_eq : f c1 ∩ Good4 = {g} := by
         have h1 : (f c1 ∩ Good4).card = 1 := by have := card_pos.mpr ⟨g, hg1⟩; omega
         obtain ⟨x, hx⟩ := card_eq_one.mp h1; have hgx : g = x := mem_singleton.mp (hx ▸ hg1); rw [hgx, hx]
       have hf2G_eq : f c2 ∩ Good4 = {g} := eq_singleton_iff_unique_mem.mpr
         ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g, hg_2⟩, hg_G⟩, fun x hx =>
           mem_singleton.mp (hf1G_eq ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, (hng12 x hx).1⟩, (mem_inter.mp hx).2⟩)⟩
       by_cases h3G : (f c3 ∩ Good4).Nonempty
       . obtain ⟨g3, hg3⟩ := h3G
         have hg3_n1 : c1 ∉ Sch g3 := fun h => by
           have heq : g3 = g := mem_singleton.mp (hf1G_eq ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g3, h⟩, (mem_inter.mp hg3).2⟩)
           exact hg_n3 (heq ▸ (mem_filter.mp (mem_inter.mp hg3).1).2)
         have hg3_n2 : c2 ∉ Sch g3 := fun h => by
           have heq : g3 = g := mem_singleton.mp (hf2G_eq ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ g3, h⟩, (mem_inter.mp hg3).2⟩)
           exact hg_n3 (heq ▸ (mem_filter.mp (mem_inter.mp hg3).1).2)
         have hgg3 : g ≠ g3 := fun h => hg_n3 (h ▸ (mem_filter.mp (mem_inter.mp hg3).1).2)
         have hm := move1_props hSc hSd hg_2 hg_n3 hg_nf3
         let Sch' := update Sch g (insert c3 ((Sch g).erase c2))
         refine hwin_C4 Sch' hm.1 hm.2.1 (hm.2.2.2.2.1 (by change (f c3).card + 1 = (f c2).card; omega)) ⟨c1, c3, h13, fun c hc => ?_, fun _ => ?_, fun _ => ⟨?_, ?_⟩⟩
         . rw [hm.2.2.2.1 c] at hc
           by_cases hcc2 : c = c2; rw [if_pos hcc2] at hc; change (f c2).card - 1 = 4 at hc; omega
           by_cases hcc3 : c = c3; exact Or.inr hcc3
           rw [if_neg hcc2, if_neg hcc3] at hc
           have : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, hc⟩
           rw [hC4_eq] at this; simp only [mem_insert, mem_singleton] at this
           exact Or.inl (this.resolve_right hcc2)
         . exact ⟨g, mem_inter.mpr ⟨by rw [hm.2.2.1 c1, if_neg h12, if_neg h13]; exact (mem_inter.mp hg1).1, hg_G⟩⟩
         . refine ⟨g3, by dsimp only [Sch']; rw [update_of_ne hgg3.symm]; exact (mem_filter.mp (mem_inter.mp hg3).1).2,
             Or.inr ⟨(mem_inter.mp hg3).2, by dsimp only [Sch']; rw [update_of_ne hgg3.symm]; exact hg3_n1⟩⟩
         . have hf3' : (univ.filter fun v => c3 ∈ Sch' v) = insert g (f c3) := by rw [hm.2.2.1 c3, if_neg h23.symm, if_pos rfl]
           rw [hf3']
           have hg3_nB : g3 ∉ B3 := fun hB => by
             have ha := hact_of g3 c3 (mem_filter.mp (mem_inter.mp hg3).1).2
             have hBp := (hB3_iff g3 ha.1 ha.2).mp hB
             rcases (hG4_iff g3 ha.1).mp (mem_inter.mp hg3).2 with hr3 | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
             . have hsub : Sch g3 ⊆ {c3, c4} := fun c hc => by
                 have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
                 simp only [mem_insert, mem_singleton] at this ⊢
                 rcases this with rfl | rfl | rfl | rfl; exact absurd hc hg3_n1; exact absurd hc hg3_n2; exact Or.inl rfl; exact Or.inr rfl
               have hle := card_le_card hsub; rw [hSc g3, hr3, card_pair h34] at hle; omega
             . exact hBp.1 hA
             . exact hBp.2 ⟨hV, ht⟩
           have hsub : ((insert g (f c3) ∩ B3).filter fun v => (N3 v ∩ S4 c3).card <= 1 /\ ∀ c, c ≠ c1 -> c ≠ c3 -> c ∉ Sch' v) ⊆ (f c3).erase g3 := fun v hv => by
             have hvm := (mem_inter.mp (mem_filter.mp hv).1).1
             have hvB := (mem_inter.mp (mem_filter.mp hv).1).2
             have hvn3 : v ≠ g3 := fun h => hg3_nB (h ▸ hvB)
             rcases mem_insert.mp hvm with hv_eq | hvf3
             . exfalso; rw [hv_eq] at hv hvB
               rcases hG4_not_always g hg_G hg_na with ⟨_, hA, _, _⟩ | ⟨_, _, _, hfb0, _, _⟩
               . have ha := hact_of g c1 hg_1; exact ((hB3_iff g ha.1 ha.2).mp hvB).1 hA
               . have hg4 : c4 ∈ Sch g := by
                   by_contra hn4; have hm4 := move1_props hSc hSd hg_2 hn4 (by rw [hfb0]; exact notMem_empty c4)
                   have hlt := hm4.2.2.2.2.2 (by change (f c4).card + 2 <= (f c2).card; omega); have := hE_min _ hm4.1 hm4.2.1; omega
                 have hg4' : c4 ∈ Sch' g := by dsimp only [Sch']; rw [update_self]; exact mem_insert_of_mem (mem_erase.mpr ⟨h24.symm, hg4⟩)
                 exact (mem_filter.mp hv).2.2 c4 h14.symm h34.symm hg4'
             . exact mem_erase.mpr ⟨hvn3, hvf3⟩
           exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_inter.mp hg3).1, hc3_3])
       . have hf3G_e : f c3 ∩ Good4 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => h3G ⟨v, hv⟩
         have hex_v3 : ∃ v ∈ f c3, c4 ∉ Sch v /\ c4 ∉ forb4' v := by
           by_contra hall; push Not at hall
           let V := (f c1 ∪ f c2 ∪ f c3).erase g
           have hV_sub : V ⊆ act \ Good4 := fun v hv => by
             have hne : v ≠ g := (mem_erase.mp hv).1
             rcases mem_union.mp (mem_erase.mp hv).2 with h12m | h3m
             . rcases mem_union.mp h12m with h1m | h2m
               . exact mem_sdiff.mpr ⟨(hact_of v c1 (mem_filter.mp h1m).2).1, fun hG => hne (mem_singleton.mp (hf1G_eq ▸ mem_inter.mpr ⟨h1m, hG⟩))⟩
               . exact mem_sdiff.mpr ⟨(hact_of v c2 (mem_filter.mp h2m).2).1, fun hG => hne (mem_singleton.mp (hf2G_eq ▸ mem_inter.mpr ⟨h2m, hG⟩))⟩
             . exact mem_sdiff.mpr ⟨(hact_of v c3 (mem_filter.mp h3m).2).1, fun hG => notMem_empty v (hf3G_e ▸ mem_inter.mpr ⟨h3m, hG⟩)⟩
           have hV_cl : ∀ v ∈ V, c4 ∈ Sch v \/ c4 ∈ forb4' v := fun v hv => by
             by_contra hb; push Not at hb
             rcases mem_union.mp (mem_erase.mp hv).2 with h12m | h3m
             . rcases mem_union.mp h12m with h1m | h2m
               . have hm := move1_props hSc hSd (mem_filter.mp h1m).2 hb.1 hb.2
                 have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
               . have hm := move1_props hSc hSd (mem_filter.mp h2m).2 hb.1 hb.2
                 have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
             . exact hb.2 (hall v h3m hb.1)
           have hV_rem2 : ∀ v ∈ V, rem v <= 2 /\ (rem v = 2 -> v ∉ A_last) := fun v hv => by
             have hvs := hV_sub hv; have hva := (mem_sdiff.mp hvs).1; have hvnG := (mem_sdiff.mp hvs).2
             refine ⟨?_, fun hr2 hA => hvnG ((hG4_iff v hva).mpr (Or.inr (Or.inl ⟨hr2, hA⟩)))⟩
             by_contra hgt; push Not at hgt
             exact hvnG ((hG4_iff v hva).mpr (Or.inl (by have := hrem_le3 v; omega)))
           let Vin4 := V ∩ f c4
           let VS4 := V \ f c4
           let V2 := VS4.filter fun v => rem v = 2
           have hVS4_sub : VS4 ⊆ (act \ Good4) ∩ S4 c4 := fun v hv =>
             mem_inter.mpr ⟨hV_sub (mem_sdiff.mp hv).1, (hforb_iff v c4).mp ((hV_cl v (mem_sdiff.mp hv).1).resolve_left (fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, h⟩)))⟩
           have hsum_V : ∑ v ∈ V, ((if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0) + (if c3 ∈ Sch v then 1 else 0)) = 9 := by
             rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter, ← card_filter]
             have h1e : V.filter (fun v => c1 ∈ Sch v) = (f c1).erase g := by
               ext v; simp only [V, f, mem_filter, mem_erase, mem_union, mem_univ, true_and]
               exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl (Or.inl h.2)⟩, h.2⟩⟩
             have h2e : V.filter (fun v => c2 ∈ Sch v) = (f c2).erase g := by
               ext v; simp only [V, f, mem_filter, mem_erase, mem_union, mem_univ, true_and]
               exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl (Or.inr h.2)⟩, h.2⟩⟩
             have h3e : V.filter (fun v => c3 ∈ Sch v) = f c3 := by
               ext v; simp only [V, f, mem_filter, mem_erase, mem_union, mem_univ, true_and]
               exact ⟨fun h => h.2, fun h => ⟨⟨fun he => hg_n3 (he ▸ h), Or.inr h⟩, h⟩⟩
             rw [h1e, h2e, h3e, card_erase_of_mem (mem_filter.mpr ⟨mem_univ g, hg_1⟩),
               card_erase_of_mem (mem_filter.mpr ⟨mem_univ g, hg_2⟩), hc1_4, hc2_4, hc3_3]
           have hsum_ub : ∑ v ∈ V, ((if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0) + (if c3 ∈ Sch v then 1 else 0)) <=
               Vin4.card + VS4.card + V2.card := by
             have hpt : ∀ v ∈ V, (if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0) + (if c3 ∈ Sch v then 1 else 0) <=
                 (if v ∈ Vin4 then 1 else 0) + (if v ∈ VS4 then 1 else 0) + (if v ∈ V2 then 1 else 0) := fun v hv => by
               have htot : (if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0) + (if c3 ∈ Sch v then 1 else 0) +
                   (if c4 ∈ Sch v then 1 else 0) = rem v := by
                 rw [← hSc v]
                 have heq : (Sch v).card = ∑ c : Fin 4, if c ∈ Sch v then 1 else 0 := by rw [← card_filter]; congr 1; ext c; simp
                 rw [heq, hu4, sum_insert (by simp [h12, h13, h14]), sum_insert (by simp [h23, h24]), sum_pair h34]; ring
               have hr2 := (hV_rem2 v hv).1
               by_cases h4v : c4 ∈ Sch v
               . have hvm : v ∈ Vin4 := mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ v, h4v⟩⟩
                 have hvnS : v ∉ VS4 := fun h => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ v, h4v⟩)
                 have hvn2 : v ∉ V2 := fun h => hvnS (mem_filter.mp h).1
                 rw [if_pos h4v] at htot; rw [if_pos hvm, if_neg hvnS, if_neg hvn2]; omega
               . have hvn : v ∉ Vin4 := fun h => h4v (mem_filter.mp (mem_inter.mp h).2).2
                 have hvS : v ∈ VS4 := mem_sdiff.mpr ⟨hv, fun h => h4v (mem_filter.mp h).2⟩
                 rw [if_neg h4v] at htot; rw [if_neg hvn, if_pos hvS]
                 by_cases hr : rem v = 2
                 . rw [if_pos (mem_filter.mpr ⟨hvS, hr⟩)]; omega
                 . have hvn2 : v ∉ V2 := fun h => hr (mem_filter.mp h).2; rw [if_neg hvn2]; omega
             calc _ <= ∑ v ∈ V, ((if v ∈ Vin4 then 1 else 0) + (if v ∈ VS4 then 1 else 0) + (if v ∈ V2 then 1 else 0)) := sum_le_sum hpt
               _ = Vin4.card + VS4.card + V2.card := by
                   rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter, ← card_filter]
                   have h1 : V.filter (fun v => v ∈ Vin4) = Vin4 := by ext v; simp only [mem_filter, Vin4, mem_inter]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
                   have h2 : V.filter (fun v => v ∈ VS4) = VS4 := by ext v; simp only [mem_filter, VS4, mem_sdiff]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
                   have h3 : V.filter (fun v => v ∈ V2) = V2 := by ext v; simp only [mem_filter, V2, VS4, mem_sdiff]; exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩
                   rw [h1, h2, h3]
           have hV2_djA : Disjoint V2 A_last := disjoint_left.mpr fun v hv hA =>
             (hV_rem2 v (mem_sdiff.mp (mem_filter.mp hv).1).1).2 (mem_filter.mp hv).2 hA
           have hAl_eq5 : 3 <= V2.card -> A_last.card = 5 := fun hV2_3 => by
             rcases hAl_5_or with h5 | hle
             . exact h5
             . exfalso
               have ht5_1 : (V2 ∩ t5).card <= 1 := (card_le_card (fun v hv => mem_inter.mpr ⟨mem_inter.mpr
                 ⟨(mem_sdiff.mp (mem_inter.mp (hVS4_sub (mem_filter.mp (mem_inter.mp hv).1).1)).1).1,
                  (mem_inter.mp (hVS4_sub (mem_filter.mp (mem_inter.mp hv).1).1)).2⟩, (mem_inter.mp hv).2⟩)).trans (hS4_t5_le1 c4)
               have hsd : V2 \ t5 ⊆ (act \ t5) \ A_last := fun v hv =>
                 mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (hV_sub (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hv).1).1).1)).1, (mem_sdiff.mp hv).2⟩,
                   disjoint_left.mp hV2_djA (mem_sdiff.mp hv).1⟩
               have h1 := card_le_card hsd; rw [card_sdiff_of_subset hAl_sub] at h1
               have := card_sdiff_add_card_inter V2 t5; omega
           rcases hG4_not_always g hg_G hg_na with ⟨hr2, _, _, _⟩ | ⟨_, hgt5, hgd1, hfb0, hAb2, hAb_subA⟩
           . have hg4n : c4 ∉ Sch g := by
               have hSch_eq : Sch g = {c1, c2} := (eq_of_subset_of_card_le (insert_subset hg_1 (singleton_subset_iff.mpr hg_2)) (by rw [card_pair h12, hSc g]; omega)).symm
               rw [hSch_eq]; simp [h14.symm, h24.symm]
             have hg_S4c4 : g ∈ S4 c4 := (hforb_iff g c4).mp (by
               by_contra hnf; have hm := move1_props hSc hSd hg_2 hg4n hnf
               have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega)
             have hVS4_le4 : VS4.card <= 4 := by
               have hsub : insert g VS4 ⊆ act ∩ S4 c4 := insert_subset (mem_inter.mpr ⟨(hact_of g c1 hg_1).1, hg_S4c4⟩)
                 (fun v hv => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp (hVS4_sub hv)).1).1, (mem_inter.mp (hVS4_sub hv)).2⟩)
               have hgn : g ∉ VS4 := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
               have h5 := (card_le_card hsub).trans (hS4_le5 c4); rw [card_insert_of_notMem hgn] at h5; omega
             have hVin4_le2 : Vin4.card <= 2 := (card_le_card inter_subset_right).trans hc4_le2
             have hAl5 : A_last.card = 5 := hAl_eq5 (by omega)
             have hVin4_djA : Disjoint Vin4 A_last := disjoint_left.mpr fun v hv hA => by
               have hvV := (mem_inter.mp hv).1; have hv4 := (mem_filter.mp (mem_inter.mp hv).2).2
               have hv123 : c1 ∈ Sch v \/ c2 ∈ Sch v \/ c3 ∈ Sch v := by
                 rcases mem_union.mp (mem_erase.mp hvV).2 with h12m | h3m
                 . rcases mem_union.mp h12m with h1m | h2m; exact Or.inl (mem_filter.mp h1m).2; exact Or.inr (Or.inl (mem_filter.mp h2m).2)
                 . exact Or.inr (Or.inr (mem_filter.mp h3m).2)
               have hrge2 : 2 <= rem v := by
                 rw [← hSc v]
                 rcases hv123 with h1 | h2 | h3
                 . exact (by rw [← card_pair h14]; exact card_le_card (insert_subset h1 (singleton_subset_iff.mpr hv4)))
                 . exact (by rw [← card_pair h24]; exact card_le_card (insert_subset h2 (singleton_subset_iff.mpr hv4)))
                 . exact (by rw [← card_pair h34]; exact card_le_card (insert_subset h3 (singleton_subset_iff.mpr hv4)))
               exact (hV_rem2 v hvV).2 (by have := (hV_rem2 v hvV).1; omega) hA
             have hdj_i2 : Disjoint Vin4 V2 := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_inter.mp h1).2
             have hsub_act : (A_last ∪ Vin4) ∪ V2 ⊆ act :=
               union_subset (union_subset (hAl_sub.trans sdiff_subset) (fun v hv => (mem_sdiff.mp (hV_sub (mem_inter.mp hv).1)).1))
                 (fun v hv => (mem_sdiff.mp (hV_sub (mem_sdiff.mp (mem_filter.mp hv).1).1)).1)
             have hle9 := (card_le_card hsub_act).trans hact_le9
             rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hV2_djA.symm, hdj_i2⟩),
               card_union_of_disjoint hVin4_djA.symm] at hle9
             omega
           . have hg4 : c4 ∈ Sch g := by
               by_contra hn4; have hm := move1_props hSc hSd hg_2 hn4 (by rw [hfb0]; exact notMem_empty c4)
               have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
             have hVin4_le1 : Vin4.card <= 1 := by
               have hsub : Vin4 ⊆ (f c4).erase g := fun v hv => mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hv).1).1, (mem_inter.mp hv).2⟩
               have h1 := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ g, hg4⟩)] at h1
               change Vin4.card <= (f c4).card - 1 at h1; omega
             have hVS4_le5 : VS4.card <= 5 := (card_le_card (fun v hv => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp (hVS4_sub hv)).1).1, (mem_inter.mp (hVS4_sub hv)).2⟩)).trans (hS4_le5 c4)
             have hV2_ge3 : 3 <= V2.card := by omega
             have hAl5 : A_last.card = 5 := hAl_eq5 hV2_ge3
             have hg_nA : g ∉ A_last := fun h => (mem_sdiff.mp (hAl_sub h)).2 hgt5
             have hg_nV2 : g ∉ V2 := fun h => (mem_erase.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1 rfl
             have hsub_act : (A_last ∪ {g}) ∪ V2 ⊆ act :=
               union_subset (union_subset (hAl_sub.trans sdiff_subset) (singleton_subset_iff.mpr (hact_of g c1 hg_1).1))
                 (fun v hv => (mem_sdiff.mp (hV_sub (mem_sdiff.mp (mem_filter.mp hv).1).1)).1)
             have hsum_le := sum_le_sum_of_subset (f := fun v => 6 - 2 * d3 v) hsub_act
             rw [sum_union (disjoint_union_left.mpr ⟨hV2_djA.symm, disjoint_singleton_left.mpr hg_nV2⟩),
               sum_union (disjoint_singleton_right.mpr hg_nA), sum_singleton] at hsum_le
             have hsA : 12 <= ∑ v ∈ A_last, (6 - 2 * d3 v) := by
               rw [← sum_sdiff hAb_subA]
               have h1 : 4 * A_big.card <= ∑ v ∈ A_big, (6 - 2 * d3 v) := by
                 calc 4 * A_big.card = ∑ _v ∈ A_big, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
                   _ <= _ := sum_le_sum fun v hv => by have := hAbig_d1 v hv; omega
               have h2 : 2 * (A_last \ A_big).card <= ∑ v ∈ A_last \ A_big, (6 - 2 * d3 v) := by
                 calc 2 * (A_last \ A_big).card = ∑ _v ∈ A_last \ A_big, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                   _ <= _ := sum_le_sum fun v hv => by have := hd3_act v (mem_sdiff.mp (hAl_sub (mem_sdiff.mp hv).1)).1; omega
               rw [card_sdiff_of_subset hAb_subA] at h2
               have := card_le_card hAb_subA; omega
             have hsV2 : 2 * V2.card <= ∑ v ∈ V2, (6 - 2 * d3 v) := by
               calc 2 * V2.card = ∑ _v ∈ V2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                 _ <= _ := sum_le_sum fun v hv => by have := hd3_act v (mem_sdiff.mp (hV_sub (mem_sdiff.mp (mem_filter.mp hv).1).1)).1; omega
             omega
         obtain ⟨v3, hv3, hv3_n4, hv3_nf4⟩ := hex_v3
         have hgv3 : g ≠ v3 := fun h => hg_n3 (h ▸ (mem_filter.mp hv3).2)
         have hc2p := chain2_props hSc hSd hgv3 h23 h24 h34 hg_2 hg_n3 hg_nf3 (mem_filter.mp hv3).2 hv3_n4 hv3_nf4
         have hlt := chain2_energy_lt hSc hSd hgv3 h23 h24 h34 hg_2 hg_n3 hg_nf3 (mem_filter.mp hv3).2 hv3_n4 hv3_nf4
           (by change (f c4).card + 2 <= (f c2).card; omega)
         have := hE_min _ hc2p.1 hc2p.2.1; omega
   . push Not at hCase21
     obtain ⟨hg12, hg21⟩ := hCase21
     have hX1_ge3 : 3 <= (badSet c2 c1).card := by by_contra h; exact hfail21 ⟨hg21, by omega⟩
     have hX2_ge3 : 3 <= (badSet c1 c2).card := by by_contra h; exact hfail12 ⟨hg12, by omega⟩
     let X1 := badSet c2 c1
     let X2 := badSet c1 c2
     change 3 <= X1.card at hX1_ge3
     change 3 <= X2.card at hX2_ge3
     obtain ⟨g1, hg1⟩ := hT1 c1 hc1_4
     obtain ⟨g2, hg2⟩ := hT1 c2 hc2_4
     have hX1_eq3 : X1.card = 3 := by
       have hsub : insert g1 X1 ⊆ f c1 := insert_subset (mem_inter.mp hg1).1 (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).1)
       have h4 := card_le_card hsub; rw [card_insert_of_notMem (hG4_nbad c2 c1 (Or.inr ⟨rfl, rfl⟩) g1 (mem_inter.mp hg1).2), hc1_4] at h4
       change X1.card + 1 <= 4 at h4; omega
     have hX2_eq3 : X2.card = 3 := by
       have hsub : insert g2 X2 ⊆ f c2 := insert_subset (mem_inter.mp hg2).1 (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).1)
       have h4 := card_le_card hsub; rw [card_insert_of_notMem (hG4_nbad c1 c2 (Or.inl ⟨rfl, rfl⟩) g2 (mem_inter.mp hg2).2), hc2_4] at h4
       change X2.card + 1 <= 4 at h4; omega
     have hf1_eq : f c1 = insert g1 X1 := (eq_of_subset_of_card_le
       (insert_subset (mem_inter.mp hg1).1 (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).1))
       (by rw [card_insert_of_notMem (hG4_nbad c2 c1 (Or.inr ⟨rfl, rfl⟩) g1 (mem_inter.mp hg1).2), hX1_eq3, hc1_4])).symm
     have hf2_eq : f c2 = insert g2 X2 := (eq_of_subset_of_card_le
       (insert_subset (mem_inter.mp hg2).1 (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).1))
       (by rw [card_insert_of_notMem (hG4_nbad c1 c2 (Or.inl ⟨rfl, rfl⟩) g2 (mem_inter.mp hg2).2), hX2_eq3, hc2_4])).symm
     have hX_props : ∀ v ∈ X1 ∪ X2, v ∈ B3 /\ c3 ∉ Sch v /\ c4 ∉ Sch v /\ c4 ∈ forb4' v /\
         rem v = (if v ∈ X1 then 1 else 0) + (if v ∈ X2 then 1 else 0) := fun v hv => by
       have hB : v ∈ B3 := by rcases mem_union.mp hv with h1 | h2; exact (mem_inter.mp (mem_filter.mp h1).1).2; exact (mem_inter.mp (mem_filter.mp h2).1).2
       have hnc : c3 ∉ Sch v /\ c4 ∉ Sch v := by
         rcases mem_union.mp hv with h1 | h2
         . exact ⟨(mem_filter.mp h1).2.2 c3 h23.symm h13.symm, (mem_filter.mp h1).2.2 c4 h24.symm h14.symm⟩
         . exact ⟨(mem_filter.mp h2).2.2 c3 h13.symm h23.symm, (mem_filter.mp h2).2.2 c4 h14.symm h24.symm⟩
       have h4f : c4 ∈ forb4' v := by
         by_contra hnf
         rcases mem_union.mp hv with h1 | h2
         . have hm := move1_props hSc hSd (mem_filter.mp (mem_inter.mp (mem_filter.mp h1).1).1).2 hnc.2 hnf
           have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
         . have hm := move1_props hSc hSd (mem_filter.mp (mem_inter.mp (mem_filter.mp h2).1).1).2 hnc.2 hnf
           have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
       have hrem : rem v = (if v ∈ X1 then 1 else 0) + (if v ∈ X2 then 1 else 0) := by
         rw [← hSc v]
         have h1e : v ∈ X1 ↔ c1 ∈ Sch v := ⟨fun h => (mem_filter.mp (mem_inter.mp (mem_filter.mp h).1).1).2, fun h => by
           have : v ∈ insert g1 X1 := hf1_eq ▸ mem_filter.mpr ⟨mem_univ v, h⟩
           exact (mem_insert.mp this).resolve_left (fun he => by
             subst he; rcases mem_union.mp hv with h1 | h2
             . exact hG4_nbad c2 c1 (Or.inr ⟨rfl, rfl⟩) v (mem_inter.mp hg1).2 h1
             . exact hG4_nbad c1 c2 (Or.inl ⟨rfl, rfl⟩) v (mem_inter.mp hg1).2 h2)⟩
         have h2e : v ∈ X2 ↔ c2 ∈ Sch v := ⟨fun h => (mem_filter.mp (mem_inter.mp (mem_filter.mp h).1).1).2, fun h => by
           have : v ∈ insert g2 X2 := hf2_eq ▸ mem_filter.mpr ⟨mem_univ v, h⟩
           exact (mem_insert.mp this).resolve_left (fun he => by
             subst he; rcases mem_union.mp hv with h1 | h2
             . exact hG4_nbad c2 c1 (Or.inr ⟨rfl, rfl⟩) v (mem_inter.mp hg2).2 h1
             . exact hG4_nbad c1 c2 (Or.inl ⟨rfl, rfl⟩) v (mem_inter.mp hg2).2 h2)⟩
         have heq : (Sch v).card = ∑ c : Fin 4, if c ∈ Sch v then 1 else 0 := by rw [← card_filter]; congr 1; ext c; simp
         rw [heq, hu4, sum_insert (by simp [h12, h13, h14]), sum_insert (by simp [h23, h24]), sum_pair h34,
           if_neg hnc.1, if_neg hnc.2]
         by_cases h1 : v ∈ X1 <;> by_cases h2 : v ∈ X2 <;> simp [h1, h2, h1e.mp, h2e.mp, mt h1e.mpr, mt h2e.mpr]
       exact ⟨hB, hnc.1, hnc.2, h4f, hrem⟩
     let K := X1 ∩ X2
     let B3_1 := B3.filter fun v => rem v = 1
     have hdiff_B31 : (X1 \ X2) ∪ (X2 \ X1) ⊆ B3_1 := fun v hv => by
       rcases mem_union.mp hv with h1 | h2
       . have hp := hX_props v (mem_union_left _ (mem_sdiff.mp h1).1)
         rw [if_pos (mem_sdiff.mp h1).1, if_neg (mem_sdiff.mp h1).2] at hp
         exact mem_filter.mpr ⟨hp.1, hp.2.2.2.2⟩
       . have hp := hX_props v (mem_union_right _ (mem_sdiff.mp h2).1)
         rw [if_neg (mem_sdiff.mp h2).2, if_pos (mem_sdiff.mp h2).1] at hp
         exact mem_filter.mpr ⟨hp.1, hp.2.2.2.2⟩
     have hK_ge2 : 2 <= K.card := by
       have hdj : Disjoint (X1 \ X2) (X2 \ X1) := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
       have hle := (card_le_card hdiff_B31).trans hB3_1_le2; rw [card_union_of_disjoint hdj] at hle
       have hsp1 := card_sdiff_add_card_inter X1 X2; have hsp2 := card_sdiff_add_card_inter X2 X1
       rw [inter_comm] at hsp2; change (X1 \ X2).card + K.card = X1.card at hsp1; change (X2 \ X1).card + K.card = X2.card at hsp2; omega
     have hK_ne3 : K.card ≠ 3 := fun hK3 => by
       refine hno3 c1 c2 c4 h12 K hK3 (fun v hv => ?_)
         (disjoint_left.mpr fun v hv hS => disjoint_left.mp (hSd v) (mem_filter.mp (mem_inter.mp (mem_filter.mp (mem_inter.mp hv).1).1).1).2 ((hforb_iff v c1).mpr hS))
         (disjoint_left.mpr fun v hv hS => disjoint_left.mp (hSd v) (mem_filter.mp (mem_inter.mp (mem_filter.mp (mem_inter.mp hv).2).1).1).2 ((hforb_iff v c2).mpr hS))
         (fun v hv => ⟨(mem_filter.mp (mem_inter.mp hv).1).2.1, (mem_filter.mp (mem_inter.mp hv).2).2.1⟩)
         (fun v hv => (hforb_iff v c4).mp (hX_props v (mem_union_left _ (mem_inter.mp hv).1)).2.2.2.1)
       have hp := hX_props v (mem_union_left _ (mem_inter.mp hv).1)
       rw [if_pos (mem_inter.mp hv).1, if_pos (mem_inter.mp hv).2] at hp
       exact ⟨hB3_2_V v hp.1 hp.2.2.2.2 c4 ((hforb_iff v c4).mp hp.2.2.2.1), hp.1, hp.2.2.2.2⟩
     have hK2 : K.card = 2 := by have := (card_le_card inter_subset_left : K.card <= X1.card); omega
     obtain ⟨a1, ha1_eq⟩ := card_eq_one.mp (by have := card_sdiff_add_card_inter X1 X2; change (X1 \ X2).card + K.card = X1.card at this; omega : (X1 \ X2).card = 1)
     obtain ⟨a2, ha2_eq⟩ := card_eq_one.mp (by have := card_sdiff_add_card_inter X2 X1; rw [inter_comm] at this; change (X2 \ X1).card + K.card = X2.card at this; omega : (X2 \ X1).card = 1)
     have ha1_m : a1 ∈ X1 \ X2 := ha1_eq ▸ mem_singleton_self a1
     have ha2_m : a2 ∈ X2 \ X1 := ha2_eq ▸ mem_singleton_self a2
     have ha12 : a1 ≠ a2 := fun h => (mem_sdiff.mp ha1_m).2 (h ▸ (mem_sdiff.mp ha2_m).1)
     have ha1_B31 : a1 ∈ B3_1 := hdiff_B31 (mem_union_left _ ha1_m)
     have ha2_B31 : a2 ∈ B3_1 := hdiff_B31 (mem_union_right _ ha2_m)
     have hB31_eq : B3_1 = {a1, a2} := (eq_of_subset_of_card_le (insert_subset ha1_B31 (singleton_subset_iff.mpr ha2_B31)) (by rw [card_pair ha12]; exact hB3_1_le2)).symm
     have ha1_O : a1 ∈ OutStar := hB3_1_O a1 (mem_filter.mp ha1_B31).1 (mem_filter.mp ha1_B31).2
     have ha2_O : a2 ∈ OutStar := hB3_1_O a2 (mem_filter.mp ha2_B31).1 (mem_filter.mp ha2_B31).2
     have ha_free3 : c3 ∉ forb4' a1 \/ c3 ∉ forb4' a2 := by
       by_contra hb; push Not at hb
       have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ (S4 c3 ∩ S4 c4) ∩ OutStar :=
         insert_subset (mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff a1 c3).mp hb.1, (hforb_iff a1 c4).mp (hX_props a1 (mem_union_left _ (mem_sdiff.mp ha1_m).1)).2.2.2.1⟩, ha1_O⟩)
           (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff a2 c3).mp hb.2, (hforb_iff a2 c4).mp (hX_props a2 (mem_union_right _ (mem_sdiff.mp ha2_m).1)).2.2.2.1⟩, ha2_O⟩))
       have h2 := (card_le_card hsub).trans (hS12_O c3 c4 h34); rw [card_pair ha12] at h2; omega
     have hc3_3 : (f c3).card = 3 := by
       by_contra hne3
       rcases ha_free3 with h1f | h2f
       . have hm := move1_props hSc hSd (mem_filter.mp (mem_inter.mp (mem_filter.mp (mem_sdiff.mp ha1_m).1).1).1).2
           (hX_props a1 (mem_union_left _ (mem_sdiff.mp ha1_m).1)).2.1 h1f
         have hlt := hm.2.2.2.2.2 (by change (f c3).card + 2 <= (f c1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
       . have hm := move1_props hSc hSd (mem_filter.mp (mem_inter.mp (mem_filter.mp (mem_sdiff.mp ha2_m).1).1).1).2
           (hX_props a2 (mem_union_right _ (mem_sdiff.mp ha2_m).1)).2.1 h2f
         have hlt := hm.2.2.2.2.2 (by change (f c3).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
     have hf3_B3_in4 : ∀ z ∈ f c3 ∩ B3, c4 ∈ Sch z := fun z hz => by
       have hz3 := (mem_filter.mp (mem_inter.mp hz).1).2; have hzB := (mem_inter.mp hz).2
       have hznX : z ∉ X1 ∪ X2 := fun h => (hX_props z h).2.1 hz3
       have hzn1 : z ≠ a1 := fun h => hznX (mem_union_left _ (h ▸ (mem_sdiff.mp ha1_m).1))
       have hzn2 : z ≠ a2 := fun h => hznX (mem_union_right _ (h ▸ (mem_sdiff.mp ha2_m).1))
       have hr_ne1 : rem z ≠ 1 := fun hr1 => by have : z ∈ ({a1, a2} : Finset (Fin 13)) := hB31_eq ▸ mem_filter.mpr ⟨hzB, hr1⟩; simp [hzn1, hzn2] at this
       have hge2 : 2 <= (Sch z).card := by have := (hact_of z c3 hz3).2; rw [hSc z]; omega
       by_contra hn4
       have hsub : Sch z ⊆ {c1, c2, c3} := fun c hc => by
         have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
         simp only [mem_insert, mem_singleton] at this ⊢
         rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact absurd hc hn4
       have h12m : c1 ∈ Sch z \/ c2 ∈ Sch z := by
         by_contra hb; push Not at hb
         have h1s : Sch z ⊆ {c3} := fun c hc => by
           have := hsub hc; simp only [mem_insert, mem_singleton] at this ⊢
           rcases this with rfl | rfl | rfl; exact absurd hc hb.1; exact absurd hc hb.2; rfl
         have := card_le_card h1s; rw [card_singleton] at this; omega
       rcases h12m with h1 | h2
       . have : z ∈ insert g1 X1 := hf1_eq ▸ mem_filter.mpr ⟨mem_univ z, h1⟩
         rcases mem_insert.mp this with rfl | hX1
         . have ha := hact_of z c3 hz3; have hBp := (hB3_iff z ha.1 ha.2).mp hzB
           rcases (hG4_iff z ha.1).mp (mem_inter.mp hg1).2 with _ | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
           . have hna : z ∉ Good4_always := fun hga => by
               rcases (hG4a_iff z ha.1).mp hga with ⟨_, hA | hVt⟩ | ⟨hV, ht, _, _⟩; exact hBp.1 hA; exact hBp.2 hVt; exact hBp.2 ⟨hV, ht⟩
             rcases hG4_not_always z (mem_inter.mp hg1).2 hna with ⟨_, hA, _, _⟩ | ⟨_, _, _, hfb0, _, _⟩
             . exact hBp.1 hA
             . have hm := move1_props hSc hSd h1 hn4 (by rw [hfb0]; exact notMem_empty c4)
               have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
           . exact hBp.1 hA
           . exact hBp.2 ⟨hV, ht⟩
         . exact hznX (mem_union_left _ hX1)
       . have : z ∈ insert g2 X2 := hf2_eq ▸ mem_filter.mpr ⟨mem_univ z, h2⟩
         rcases mem_insert.mp this with rfl | hX2
         . have ha := hact_of z c3 hz3; have hBp := (hB3_iff z ha.1 ha.2).mp hzB
           rcases (hG4_iff z ha.1).mp (mem_inter.mp hg2).2 with _ | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
           . have hna : z ∉ Good4_always := fun hga => by
               rcases (hG4a_iff z ha.1).mp hga with ⟨_, hA | hVt⟩ | ⟨hV, ht, _, _⟩; exact hBp.1 hA; exact hBp.2 hVt; exact hBp.2 ⟨hV, ht⟩
             rcases hG4_not_always z (mem_inter.mp hg2).2 hna with ⟨_, hA, _, _⟩ | ⟨_, _, _, hfb0, _, _⟩
             . exact hBp.1 hA
             . have hm := move1_props hSc hSd h2 hn4 (by rw [hfb0]; exact notMem_empty c4)
               have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
           . exact hBp.1 hA
           . exact hBp.2 ⟨hV, ht⟩
         . exact hznX (mem_union_right _ hX2)
     have hf3_B3_le1 : (f c3 ∩ B3).card <= 1 := by
       have hsum_B3 : ∑ c : Fin 4, (f c ∩ B3).card = ∑ v ∈ B3, rem v := by
         calc ∑ c : Fin 4, (f c ∩ B3).card = ∑ c : Fin 4, ∑ v ∈ B3, (if c ∈ Sch v then 1 else 0) :=
                 sum_congr rfl fun c _ => by rw [← card_filter]; congr 1; ext v; simp [f, and_comm]
           _ = ∑ v ∈ B3, ∑ c : Fin 4, (if c ∈ Sch v then 1 else 0) := sum_comm
           _ = ∑ v ∈ B3, rem v := sum_congr rfl fun v _ => by rw [← card_filter, ← hSc v]; congr 1; ext c; simp
       have hsp : ∑ c : Fin 4, (f c ∩ B3).card = (f c1 ∩ B3).card + (f c2 ∩ B3).card + (f c3 ∩ B3).card + (f c4 ∩ B3).card := by
         rw [hu4, sum_insert (by simp [h12, h13, h14]), sum_insert (by simp [h23, h24]), sum_pair h34]; ring
       have h1ge3 : 3 <= (f c1 ∩ B3).card := by rw [← hX1_eq3]; exact card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).1, (mem_inter.mp (mem_filter.mp hv).1).2⟩
       have h2ge3 : 3 <= (f c2 ∩ B3).card := by rw [← hX2_eq3]; exact card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).1, (mem_inter.mp (mem_filter.mp hv).1).2⟩
       have h3le4 : (f c3 ∩ B3).card <= (f c4 ∩ B3).card := card_le_card fun z hz => mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ z, hf3_B3_in4 z hz⟩, (mem_inter.mp hz).2⟩
       omega
     have hf3_nB_ge2 : 2 <= (f c3 \ B3).card := by have := card_sdiff_add_card_inter (f c3) B3; omega
     have hclose_22 : ∀ (ca cb : Fin 4) (aa ga : Fin 13),
         (ca = c1 /\ cb = c2 /\ aa = a1 /\ ga = g1 \/ ca = c2 /\ cb = c1 /\ aa = a2 /\ ga = g2) ->
         c3 ∉ forb4' aa -> False := by
       intro ca cb aa ga hp ha_nf3
       have hca_4 : (f ca).card = 4 := by rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> assumption
       have hcb_4 : (f cb).card = 4 := by rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> assumption
       have hcab : ca ≠ cb := by rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact h12; exact h12.symm
       have hca3 : ca ≠ c3 := by rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact h13; exact h23
       have hca4 : ca ≠ c4 := by rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact h14; exact h24
       have hcb3 : cb ≠ c3 := by rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact h23; exact h13
       have hcb4 : cb ≠ c4 := by rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact h24; exact h14
       have haa_in : ca ∈ Sch aa := by rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact (mem_filter.mp (mem_inter.mp (mem_filter.mp (mem_sdiff.mp ha1_m).1).1).1).2; exact (mem_filter.mp (mem_inter.mp (mem_filter.mp (mem_sdiff.mp ha2_m).1).1).1).2
       have haa_n3 : c3 ∉ Sch aa := by rcases hp with ⟨_, _, h3', _⟩ | ⟨_, _, h3', _⟩; rw [h3']; exact (hX_props a1 (mem_union_left _ (mem_sdiff.mp ha1_m).1)).2.1; rw [h3']; exact (hX_props a2 (mem_union_right _ (mem_sdiff.mp ha2_m).1)).2.1
       have haa_B : aa ∈ B3 := by rcases hp with ⟨_, _, h3', _⟩ | ⟨_, _, h3', _⟩; rw [h3']; exact (mem_filter.mp ha1_B31).1; rw [h3']; exact (mem_filter.mp ha2_B31).1
       have hga_G : ga ∈ Good4 := by rcases hp with ⟨_, _, _, h4'⟩ | ⟨_, _, _, h4'⟩; rw [h4']; exact (mem_inter.mp hg1).2; rw [h4']; exact (mem_inter.mp hg2).2
       have hga_in : ca ∈ Sch ga := by rcases hp with ⟨h1', _, _, h4'⟩ | ⟨h1', _, _, h4'⟩; rw [h1', h4']; exact (mem_filter.mp (mem_inter.mp hg1).1).2; rw [h1', h4']; exact (mem_filter.mp (mem_inter.mp hg2).1).2
       have haa_ne_ga : aa ≠ ga := by
         rcases hp with ⟨_, _, h3', h4'⟩ | ⟨_, _, h3', h4'⟩
         . rw [h3', h4']; exact fun h => hG4_nbad c2 c1 (Or.inr ⟨rfl, rfl⟩) g1 (mem_inter.mp hg1).2 (h ▸ (mem_sdiff.mp ha1_m).1)
         . rw [h3', h4']; exact fun h => hG4_nbad c1 c2 (Or.inl ⟨rfl, rfl⟩) g2 (mem_inter.mp hg2).2 (h ▸ (mem_sdiff.mp ha2_m).1)
       have hgood_ba : goodAt cb ca := by rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hg21; exact hg12
       by_cases hsw : ∃ w ∈ f c3 \ B3, ca ∉ Sch w /\ ca ∉ forb4' w
       . obtain ⟨w, hw, hwna, hwnfa⟩ := hsw
         have haaw : aa ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ haa_B)
         have hswp := swap2_props hSc hSd haaw hca3 haa_in haa_n3 ha_nf3 (mem_filter.mp (mem_sdiff.mp hw).1).2 hwna hwnfa
         let Sch' := update (update Sch aa (insert c3 ((Sch aa).erase ca))) w (insert ca ((update Sch aa (insert c3 ((Sch aa).erase ca)) w).erase c3))
         refine hwin_C4 Sch' hswp.1 hswp.2.1 hswp.2.2.2.2 ⟨cb, ca, hcab.symm, fun c hc => ?_, fun _ => ?_, fun _ => ⟨?_, ?_⟩⟩
         . rw [hswp.2.2.2.1 c] at hc
           have : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, hc⟩
           rw [hC4_eq] at this; simp only [mem_insert, mem_singleton] at this
           rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact this.symm; exact this
         . have hfb' : univ.filter (fun v => cb ∈ Sch' v) = f cb := by rw [hswp.2.2.1 cb, if_neg hcab.symm, if_neg hcb3]
           rw [hfb']; exact hT1 cb hcb_4
         . obtain ⟨g, hg_a, hg_ok⟩ := hgood_ba
           have hgn_aa : g ≠ aa := fun h => by
             subst h; rcases hg_ok with hga | ⟨hgG, _⟩
             . have ha := hact_of g ca hg_a
               have hgG : g ∈ Good4 := (hG4_iff g ha.1).mpr (by rcases (hG4a_iff g ha.1).mp hga with ⟨h3, _⟩ | hvt; exact Or.inl h3; exact Or.inr (Or.inr hvt))
               rcases hp with ⟨_, _, h3', _⟩ | ⟨_, _, h3', _⟩
               . exact hG4_nbad c2 c1 (Or.inr ⟨rfl, rfl⟩) g hgG (h3' ▸ (mem_sdiff.mp ha1_m).1)
               . exact hG4_nbad c1 c2 (Or.inl ⟨rfl, rfl⟩) g hgG (h3' ▸ (mem_sdiff.mp ha2_m).1)
             . rcases hp with ⟨_, _, h3', _⟩ | ⟨_, _, h3', _⟩
               . exact hG4_nbad c2 c1 (Or.inr ⟨rfl, rfl⟩) g hgG (h3' ▸ (mem_sdiff.mp ha1_m).1)
               . exact hG4_nbad c1 c2 (Or.inl ⟨rfl, rfl⟩) g hgG (h3' ▸ (mem_sdiff.mp ha2_m).1)
           have hgn_w : g ≠ w := fun h => hwna (h ▸ hg_a)
           refine ⟨g, by dsimp only [Sch']; rw [update_of_ne hgn_w, update_of_ne hgn_aa]; exact hg_a, ?_⟩
           rcases hg_ok with h1 | ⟨h1, h2⟩; exact Or.inl h1
           exact Or.inr ⟨h1, by dsimp only [Sch']; rw [update_of_ne hgn_w, update_of_ne hgn_aa]; exact h2⟩
         . have hfa' : univ.filter (fun v => ca ∈ Sch' v) = insert w ((f ca).erase aa) := by rw [hswp.2.2.1 ca, if_pos rfl]
           rw [hfa']
           have hsub : ((insert w ((f ca).erase aa) ∩ B3).filter fun v => (N3 v ∩ S4 ca).card <= 1 /\ ∀ c, c ≠ cb -> c ≠ ca -> c ∉ Sch' v) ⊆
               ((f ca).erase aa).erase ga := fun v hv => by
             have hvm := (mem_inter.mp (mem_filter.mp hv).1).1; have hvB := (mem_inter.mp (mem_filter.mp hv).1).2
             rcases mem_insert.mp hvm with rfl | hve
             . exact absurd hvB (mem_sdiff.mp hw).2
             . refine mem_erase.mpr ⟨fun h => ?_, hve⟩
               rw [h] at hv hvB; have ha := hact_of ga ca hga_in; have hBp := (hB3_iff ga ha.1 ha.2).mp hvB
               rcases (hG4_iff ga ha.1).mp hga_G with hr3 | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
               . have hsubg : Sch' ga ⊆ {cb, ca} := fun c hc => by
                   by_contra hn; simp only [mem_insert, mem_singleton, not_or] at hn; exact (mem_filter.mp hv).2.2 c hn.1 hn.2 hc
                 have hle := card_le_card hsubg; rw [hswp.1 ga, hr3] at hle
                 have h2 : ({cb, ca} : Finset (Fin 4)).card <= 2 := card_le_two; omega
               . exact hBp.1 hA
               . exact hBp.2 ⟨hV, ht⟩
           have hle := card_le_card hsub
           rw [card_erase_of_mem (mem_erase.mpr ⟨haa_ne_ga.symm, mem_filter.mpr ⟨mem_univ ga, hga_in⟩⟩),
             card_erase_of_mem (mem_filter.mpr ⟨mem_univ aa, haa_in⟩), hca_4] at hle; exact hle
       . have hmove1_win : ∀ g3 : Fin 13, c3 ∈ Sch g3 -> (g3 ∈ Good4_always \/ (g3 ∈ Good4 /\ cb ∉ Sch g3)) -> False := fun g3 hg3 hok => by
           have hga3 : aa ≠ g3 := fun h => haa_n3 (h ▸ hg3)
           have hm := move1_props hSc hSd haa_in haa_n3 ha_nf3
           let Sch' := update Sch aa (insert c3 ((Sch aa).erase ca))
           refine hwin_C4 Sch' hm.1 hm.2.1 (hm.2.2.2.2.1 (by change (f c3).card + 1 = (f ca).card; omega)) ⟨cb, c3, hcb3, fun c hc => ?_, fun _ => ?_, fun _ => ⟨?_, ?_⟩⟩
           . rw [hm.2.2.2.1 c] at hc
             by_cases hcca : c = ca; rw [if_pos hcca] at hc; change (f ca).card - 1 = 4 at hc; omega
             by_cases hcc3 : c = c3; exact Or.inr hcc3
             rw [if_neg hcca, if_neg hcc3] at hc
             have : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, hc⟩
             rw [hC4_eq] at this; simp only [mem_insert, mem_singleton] at this
             rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
             . exact Or.inl (this.resolve_left hcca)
             . exact Or.inl (this.resolve_right hcca)
           . have hfb' : univ.filter (fun v => cb ∈ Sch' v) = f cb := by rw [hm.2.2.1 cb, if_neg hcab.symm, if_neg hcb3]
             rw [hfb']; exact hT1 cb hcb_4
           . refine ⟨g3, by dsimp only [Sch']; rw [update_of_ne hga3.symm]; exact hg3, ?_⟩
             rcases hok with h1 | ⟨h1, h2⟩; exact Or.inl h1
             exact Or.inr ⟨h1, by dsimp only [Sch']; rw [update_of_ne hga3.symm]; exact h2⟩
           . have hf3' : univ.filter (fun v => c3 ∈ Sch' v) = insert aa (f c3) := by rw [hm.2.2.1 c3, if_neg hca3.symm, if_pos rfl]
             rw [hf3']
             have hsub : ((insert aa (f c3) ∩ B3).filter fun v => (N3 v ∩ S4 c3).card <= 1 /\ ∀ c, c ≠ cb -> c ≠ c3 -> c ∉ Sch' v) ⊆ {aa} := fun v hv => by
               have hvm := (mem_inter.mp (mem_filter.mp hv).1).1; have hvB := (mem_inter.mp (mem_filter.mp hv).1).2
               rcases mem_insert.mp hvm with rfl | hvf3
               . exact mem_singleton_self v
               . exfalso
                 have hvne : v ≠ aa := fun h => haa_n3 (h ▸ (mem_filter.mp hvf3).2)
                 have hv4 : c4 ∈ Sch v := hf3_B3_in4 v (mem_inter.mpr ⟨hvf3, hvB⟩)
                 have hv4' : c4 ∈ Sch' v := by dsimp only [Sch']; rw [update_of_ne hvne]; exact hv4
                 exact (mem_filter.mp hv).2.2 c4 hcb4.symm h34.symm hv4'
             exact (card_le_card hsub).trans (by rw [card_singleton]; omega)
         by_cases hga3 : c3 ∈ Sch ga
         . refine hmove1_win ga hga3 ?_
           by_cases hgb : cb ∉ Sch ga
           . exact Or.inr ⟨hga_G, hgb⟩
           . push Not at hgb
             by_cases hga_alw : ga ∈ Good4_always
             . exact Or.inl hga_alw
             . exfalso
               rcases hG4_not_always ga hga_G hga_alw with ⟨hr2, _, _, _⟩ | ⟨hr3, _, _, hfb0, _, _⟩
               . have h3 := card_le_card (insert_subset hga_in (insert_subset hgb (singleton_subset_iff.mpr hga3)) : ({ca, cb, c3} : Finset (Fin 4)) ⊆ Sch ga)
                 rw [card_insert_of_notMem (by simp [hcab, hca3]), card_pair hcb3, hSc ga] at h3; omega
               . have hgn4 : c4 ∉ Sch ga := fun h4 => by
                   have h4c := card_le_card (insert_subset hga_in (insert_subset hgb (insert_subset hga3 (singleton_subset_iff.mpr h4))) : ({ca, cb, c3, c4} : Finset (Fin 4)) ⊆ Sch ga)
                   rw [card_insert_of_notMem (by simp [hcab, hca3, hca4]), card_insert_of_notMem (by simp [hcb3, hcb4]), card_pair h34, hSc ga] at h4c; omega
                 have hm := move1_props hSc hSd hga_in hgn4 (by rw [hfb0]; exact notMem_empty c4)
                 have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f ca).card; omega); have := hE_min _ hm.1 hm.2.1; omega
         . push Not at hsw
           have hw_in_Sa : ∀ w ∈ f c3 \ B3, w ∈ S4 ca := fun w hw => by
             have hwna : ca ∉ Sch w := fun hwa => by
               have : w ∈ insert ga (if ca = c1 then X1 else X2) := by
                 rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
                 . rw [if_pos rfl, ← hf1_eq]; exact mem_filter.mpr ⟨mem_univ w, hwa⟩
                 . rw [if_neg h12.symm, ← hf2_eq]; exact mem_filter.mpr ⟨mem_univ w, hwa⟩
               rcases mem_insert.mp this with rfl | hX
               . exact hga3 (mem_filter.mp (mem_sdiff.mp hw).1).2
               . split_ifs at hX
                 . exact (mem_sdiff.mp hw).2 (mem_inter.mp (mem_filter.mp hX).1).2
                 . exact (mem_sdiff.mp hw).2 (mem_inter.mp (mem_filter.mp hX).1).2
             exact (hforb_iff w ca).mp (hsw w hw hwna)
           have hw_cl4 : ∀ w ∈ f c3 \ B3, c4 ∈ Sch w \/ w ∈ S4 c4 := fun w hw => by
             by_contra hb; push Not at hb
             have haaw : aa ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ haa_B)
             have hc2p := chain2_props hSc hSd haaw hca3 hca4 h34 haa_in haa_n3 ha_nf3
               (mem_filter.mp (mem_sdiff.mp hw).1).2 hb.1 (fun h => hb.2 ((hforb_iff w c4).mp h))
             have hlt := chain2_energy_lt hSc hSd haaw hca3 hca4 h34 haa_in haa_n3 ha_nf3
               (mem_filter.mp (mem_sdiff.mp hw).1).2 hb.1 (fun h => hb.2 ((hforb_iff w c4).mp h))
               (by change (f c4).card + 2 <= (f ca).card; omega)
             have := hE_min _ hc2p.1 hc2p.2.1; omega
           have hXun_4 : (X1 ∪ X2).card = 4 := by
             have := card_union_add_card_inter X1 X2; change (X1 ∪ X2).card + K.card = X1.card + X2.card at this; omega
           have hf3_S4_le1 : ((f c3 \ B3) ∩ S4 c4).card <= 1 := by
             have hdj : Disjoint (X1 ∪ X2) ((f c3 \ B3) ∩ S4 c4) := disjoint_left.mpr fun v h1 h2 =>
               (mem_sdiff.mp (mem_inter.mp h2).1).2 (hX_props v h1).1
             have hsub : (X1 ∪ X2) ∪ ((f c3 \ B3) ∩ S4 c4) ⊆ act ∩ S4 c4 := union_subset
               (fun v hv => mem_inter.mpr ⟨by rcases mem_union.mp hv with h1 | h2; exact (hact_of v c1 (mem_filter.mp (mem_inter.mp (mem_filter.mp h1).1).1).2).1; exact (hact_of v c2 (mem_filter.mp (mem_inter.mp (mem_filter.mp h2).1).1).2).1,
                 (hforb_iff v c4).mp (hX_props v hv).2.2.2.1⟩)
               (fun v hv => mem_inter.mpr ⟨(hact_of v c3 (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hv).1).1).2).1, (mem_inter.mp hv).2⟩)
             have h5 := (card_le_card hsub).trans (hS4_le5 c4)
             rw [card_union_of_disjoint hdj, hXun_4] at h5; omega
           obtain ⟨w, hw⟩ := card_pos.mp (by have := card_sdiff_add_card_inter (f c3 \ B3) (S4 c4); omega : 0 < ((f c3 \ B3) \ S4 c4).card)
           have hw3B := (mem_sdiff.mp hw).1
           have hw3 : c3 ∈ Sch w := (mem_filter.mp (mem_sdiff.mp hw3B).1).2
           have hw4 : c4 ∈ Sch w := (hw_cl4 w hw3B).resolve_right (mem_sdiff.mp hw).2
           have hwa := hact_of w c3 hw3
           have hrge2 : 2 <= rem w := by
             rw [← hSc w, ← card_pair h34]; exact card_le_card (insert_subset hw3 (singleton_subset_iff.mpr hw4))
           have hwA : w ∈ A_last := by
             by_contra hnA
             have hVt : w ∈ Vstar /\ w ∈ tight2 := by
               by_contra hnVt; exact (mem_sdiff.mp hw3B).2 ((hB3_iff w hwa.1 hwa.2).mpr ⟨hnA, hnVt⟩)
             have hd1 : d3 w <= 1 := by
               by_contra hgt; push Not at hgt
               have := hd2_t2_rem1 w hwa.1 (by have := hd3_act w hwa.1; omega) hVt.2; omega
             have hwt5 : w ∈ t5 := by by_contra hnt5; exact hnA (hAl_d1 w (mem_sdiff.mpr ⟨hwa.1, hnt5⟩) hd1)
             have hd1_eq : d3 w = 1 := by
               have := hforb_d3_pos w ca ((hforb_iff w ca).mpr (hw_in_Sa w hw3B)); omega
             have hfb0 := ht5_d1_forb w hwa.1 hd1_eq hwt5
             exact notMem_empty ca (hfb0 ▸ (hforb_iff w ca).mpr (hw_in_Sa w hw3B))
           have hwG : w ∈ Good4 := (hG4_iff w hwa.1).mpr (by
             by_cases hr3 : rem w = 3; exact Or.inl hr3
             exact Or.inr (Or.inl ⟨by
               have hle3 : rem w <= 3 := by
                 have hna : ca ∉ Sch w := fun h => disjoint_left.mp (hSd w) h ((hforb_iff w ca).mpr (hw_in_Sa w hw3B))
                 have hle := card_le_card (fun c hc => mem_erase.mpr ⟨fun h => hna (h ▸ hc), mem_univ c⟩ : Sch w ⊆ univ.erase ca)
                 rw [card_erase_of_mem (mem_univ ca), card_univ, Fintype.card_fin, hSc w] at hle; exact hle
               omega, hwA⟩))
           refine hmove1_win w hw3 ?_
           by_cases hwb : cb ∉ Sch w
           . exact Or.inr ⟨hwG, hwb⟩
           . push Not at hwb
             have hr3 : rem w = 3 := by
               have hge3 := card_le_card (insert_subset hwb (insert_subset hw3 (singleton_subset_iff.mpr hw4)) : ({cb, c3, c4} : Finset (Fin 4)) ⊆ Sch w)
               rw [card_insert_of_notMem (by simp [hcb3, hcb4]), card_pair h34, hSc w] at hge3
               have hna : ca ∉ Sch w := fun h => disjoint_left.mp (hSd w) h ((hforb_iff w ca).mpr (hw_in_Sa w hw3B))
               have hle := card_le_card (fun c hc => mem_erase.mpr ⟨fun h => hna (h ▸ hc), mem_univ c⟩ : Sch w ⊆ univ.erase ca)
               rw [card_erase_of_mem (mem_univ ca), card_univ, Fintype.card_fin, hSc w] at hle; omega
             exact Or.inl ((hG4a_iff w hwa.1).mpr (Or.inl ⟨hr3, Or.inl hwA⟩))
     rcases ha_free3 with h1f | h2f
     . exact hclose_22 c1 c2 a1 g1 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h1f
     . exact hclose_22 c2 c1 a2 g2 (Or.inr ⟨rfl, rfl, rfl, rfl⟩) h2f

lemma scoreMid_ge4_of_Good4
   {act Vstar OutStar tight2 A_last Good4 Good4_always : Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hG4_iff : ∀ v ∈ act, v ∈ Good4 ↔ rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4a_iff : ∀ v ∈ act, v ∈ Good4_always ↔ (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   {Sch : Fin 13 -> Finset (Fin 4)} (hSc : ∀ v, (Sch v).card = rem v)
   (perm : Equiv.Perm (Fin 4)) :
   (∀ g, perm 0 ∈ Sch g -> g ∈ Good4 -> 4 <= (1 + (if g ∈ tight2 then 1 else 0) + (N3 g ∩ S4 (perm 0)).card + (if g ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (0 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch g).card)) /\
   (∀ g, perm 1 ∈ Sch g -> (g ∈ Good4_always \/ (g ∈ Good4 /\ perm 0 ∉ Sch g)) ->
     4 <= (1 + (if g ∈ tight2 then 1 else 0) + (N3 g ∩ S4 (perm 1)).card + (if g ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (1 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch g).card)) := by
 have hbase : ∀ (j : Fin 4) (g : Fin 13), g ∈ act ->
     1 <= (if g ∈ tight2 then 1 else 0) + (N3 g ∩ S4 (perm j)).card := fun j g hg => by
   rcases hact_part g hg with hV | hO
   . have := hVstar_N3 g hV (perm j); omega
   . rw [if_pos (hOA_t2 g hg hO)]; omega
 have hfut0 : ∀ g, perm 0 ∈ Sch g -> (univ.filter fun j' : Fin 4 => (0 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch g).card = rem g - 1 := fun g hg => by
   have hbij : (univ.filter fun j' : Fin 4 => (0 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch g).card = ((Sch g).erase (perm 0)).card := by
     refine card_bij (fun j' _ => perm j') (fun j' hj' => ?_) (fun a _ b _ hab => perm.injective hab) (fun c hc => ?_)
     . have hp := (mem_filter.mp hj').2
       exact mem_erase.mpr ⟨fun heq => by have := perm.injective heq; omega, hp.2⟩
     . refine ⟨perm.symm c, mem_filter.mpr ⟨mem_univ _, ?_, by simpa using (mem_erase.mp hc).2⟩, perm.apply_symm_apply c⟩
       have hne : perm.symm c ≠ 0 := fun h => (mem_erase.mp hc).1 (by rw [← h, perm.apply_symm_apply])
       have : (perm.symm c).1 ≠ 0 := fun h0 => hne (Fin.ext h0)
       omega
   rw [hbij, card_erase_of_mem hg, hSc g]
 have hfut1 : ∀ g, perm 1 ∈ Sch g ->
     (univ.filter fun j' : Fin 4 => (1 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch g).card =
       rem g - 1 - (if perm 0 ∈ Sch g then 1 else 0) := fun g hg => by
   have hbij : (univ.filter fun j' : Fin 4 => (1 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch g).card =
       (((Sch g).erase (perm 1)).erase (perm 0)).card := by
     refine card_bij (fun j' _ => perm j') (fun j' hj' => ?_) (fun a _ b _ hab => perm.injective hab) (fun c hc => ?_)
     . have hp := (mem_filter.mp hj').2
       exact mem_erase.mpr ⟨fun heq => by have := perm.injective heq; omega,
         mem_erase.mpr ⟨fun heq => by have := perm.injective heq; omega, hp.2⟩⟩
     . refine ⟨perm.symm c, mem_filter.mpr ⟨mem_univ _, ?_, by simpa using (mem_erase.mp (mem_erase.mp hc).2).2⟩, perm.apply_symm_apply c⟩
       have h0 : perm.symm c ≠ 0 := fun h => (mem_erase.mp hc).1 (by rw [← h, perm.apply_symm_apply])
       have h1 : perm.symm c ≠ 1 := fun h => (mem_erase.mp (mem_erase.mp hc).2).1 (by rw [← h, perm.apply_symm_apply])
       have : (perm.symm c).1 ≠ 0 := fun h => h0 (Fin.ext h)
       have : (perm.symm c).1 ≠ 1 := fun h => h1 (Fin.ext h)
       omega
   rw [hbij]
   by_cases h0 : perm 0 ∈ Sch g
   . rw [if_pos h0, card_erase_of_mem (mem_erase.mpr ⟨fun h => by have := perm.injective h; omega, h0⟩),
       card_erase_of_mem hg, hSc g]
   . rw [if_neg h0, erase_eq_of_notMem (fun h => h0 (mem_erase.mp h).2), card_erase_of_mem hg, hSc g]; omega
 constructor
 . intro g hg0 hgG
   have hact : g ∈ act := hSch_act g (by rw [← hSc g]; exact card_pos.mpr ⟨perm 0, hg0⟩)
   rw [hfut0 g hg0]
   have hb := hbase 0 g hact
   rcases (hG4_iff g hact).mp hgG with hr3 | ⟨hr2, hA⟩ | ⟨hV, ht, hA, _⟩
   . omega
   . rw [if_pos hA]; omega
   . have := hVstar_N3 g hV (perm 0); rw [if_pos ht, if_pos hA]; omega
 . intro g hg1 hok
   have hact : g ∈ act := hSch_act g (by rw [← hSc g]; exact card_pos.mpr ⟨perm 1, hg1⟩)
   rw [hfut1 g hg1]
   have hb := hbase 1 g hact
   rcases hok with hga | ⟨hgG, hn0⟩
   . rcases (hG4a_iff g hact).mp hga with ⟨hr3, hA | ⟨hV, ht⟩⟩ | ⟨hV, ht, hA, _⟩
     . rw [if_pos hA]; by_cases h0 : perm 0 ∈ Sch g <;> simp only [h0, ite_true, ite_false] <;> omega
     . have := hVstar_N3 g hV (perm 1); rw [if_pos ht]; by_cases h0 : perm 0 ∈ Sch g <;> simp only [h0, ite_true, ite_false] <;> omega
     . have := hVstar_N3 g hV (perm 1); rw [if_pos ht, if_pos hA]; omega
   . rw [if_neg hn0]
     rcases (hG4_iff g hact).mp hgG with hr3 | ⟨hr2, hA⟩ | ⟨hV, ht, hA, _⟩
     . omega
     . rw [if_pos hA]; omega
     . have := hVstar_N3 g hV (perm 1); rw [if_pos ht, if_pos hA]; omega
lemma scoreMid_le2_j0
   {act Vstar OutStar tight2 A_last B3 : Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   {Sch : Fin 13 -> Finset (Fin 4)} (hSc : ∀ v, (Sch v).card = rem v)
   (perm : Equiv.Perm (Fin 4)) :
   ((univ.filter fun v => perm 0 ∈ Sch v).filter fun v =>
     (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm 0)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (0 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card) <= 2).card <= 2 := by
 have hsub : ((univ.filter fun v => perm 0 ∈ Sch v).filter fun v =>
     (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm 0)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (0 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card) <= 2) ⊆ B3.filter fun v => rem v = 1 := fun v hv => by
   have hv0 : perm 0 ∈ Sch v := (mem_filter.mp (mem_filter.mp hv).1).2
   have hle2 : (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm 0)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (0 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card) <= 2 := (mem_filter.mp hv).2
   have hr1 : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨perm 0, hv0⟩
   have hnot_ge3 : ¬ 3 <= (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm 0)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (0 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card) := by omega
   have hlb := (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff (fun u c hu => by
     have hr : 1 <= rem u := by rw [← hSc u]; exact card_pos.mpr ⟨c, hu⟩
     exact ⟨hSch_act u hr, hr⟩) perm 0 v hv0).2
   have hvB : v ∈ B3 := by by_contra hn; exact hnot_ge3 (hlb (Or.inl hn))
   have hrem1 : rem v = 1 := by
     by_contra hne
     have hge2 : 2 <= (Sch v).card := by rw [hSc v]; omega
     obtain ⟨c, hc⟩ := card_pos.mp (by rw [card_erase_of_mem hv0]; omega : 0 < ((Sch v).erase (perm 0)).card)
     have hne0 : perm.symm c ≠ 0 := fun h => (mem_erase.mp hc).1 (by rw [← h, perm.apply_symm_apply])
     have hgt0 : (0 : Fin 4).1 < (perm.symm c).1 := by have : (perm.symm c).1 ≠ 0 := fun h => hne0 (Fin.ext h); omega
     exact hnot_ge3 (hlb (Or.inr (Or.inr ⟨perm.symm c, hgt0, by simpa using (mem_erase.mp hc).2⟩)))
   exact mem_filter.mpr ⟨hvB, hrem1⟩
 exact (card_le_card hsub).trans hB3_1_le2
lemma scoreMid_le2_j1
   {act Vstar OutStar tight2 A_last B3 : Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   {Sch : Fin 13 -> Finset (Fin 4)} (hSc : ∀ v, (Sch v).card = rem v)
   (perm : Equiv.Perm (Fin 4))
   (hbad2 : (((univ.filter fun v => perm 1 ∈ Sch v) ∩ B3).filter fun v =>
     (N3 v ∩ S4 (perm 1)).card <= 1 /\ ∀ c : Fin 4, c ≠ perm 0 -> c ≠ perm 1 -> c ∉ Sch v).card <= 2) :
   ((univ.filter fun v => perm 1 ∈ Sch v).filter fun v =>
     (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm 1)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (1 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card) <= 2).card <= 2 := by
 have hsub : ((univ.filter fun v => perm 1 ∈ Sch v).filter fun v =>
     (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm 1)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (1 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card) <= 2) ⊆
     (((univ.filter fun v => perm 1 ∈ Sch v) ∩ B3).filter fun v =>
       (N3 v ∩ S4 (perm 1)).card <= 1 /\ ∀ c : Fin 4, c ≠ perm 0 -> c ≠ perm 1 -> c ∉ Sch v) := fun v hv => by
   have hv1 : perm 1 ∈ Sch v := (mem_filter.mp (mem_filter.mp hv).1).2
   have hle2 : (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm 1)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (1 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card) <= 2 := (mem_filter.mp hv).2
   have hnot_ge3 : ¬ 3 <= (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm 1)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (1 : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card) := by omega
   have hlb := (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff (fun u c hu => by
     have hr : 1 <= rem u := by rw [← hSc u]; exact card_pos.mpr ⟨c, hu⟩
     exact ⟨hSch_act u hr, hr⟩) perm 1 v hv1).2
   have hvB : v ∈ B3 := by by_contra hn; exact hnot_ge3 (hlb (Or.inl hn))
   have hN1 : (N3 v ∩ S4 (perm 1)).card <= 1 := by by_contra h2; exact hnot_ge3 (hlb (Or.inr (Or.inl (by omega))))
   have hnc : ∀ c : Fin 4, c ≠ perm 0 -> c ≠ perm 1 -> c ∉ Sch v := fun c hc0 hc1 hcv => by
     have hne0 : perm.symm c ≠ 0 := fun h => hc0 (by rw [← h, perm.apply_symm_apply])
     have hne1 : perm.symm c ≠ 1 := fun h => hc1 (by rw [← h, perm.apply_symm_apply])
     have hgt1 : (1 : Fin 4).1 < (perm.symm c).1 := by
       have : (perm.symm c).1 ≠ 0 := fun h => hne0 (Fin.ext h)
       have : (perm.symm c).1 ≠ 1 := fun h => hne1 (Fin.ext h)
       omega
     exact hnot_ge3 (hlb (Or.inr (Or.inr ⟨perm.symm c, hgt1, by simpa using hcv⟩)))
   exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hv).1, hvB⟩, hN1, hnc⟩
 exact (card_le_card hsub).trans hbad2
lemma permOk_of_4432
   {act Vstar OutStar tight2 A_last B3 Good4 Good4_always : Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hG4_iff : ∀ v ∈ act, v ∈ Good4 ↔ rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4a_iff : ∀ v ∈ act, v ∈ Good4_always ↔ (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   {Sch : Fin 13 -> Finset (Fin 4)} (hSc : ∀ v, (Sch v).card = rem v)
   (p0 p1 p2 p3 : Fin 4)
   (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
   (hl0 : (univ.filter fun v => p0 ∈ Sch v).card = 4)
   (hl1 : (univ.filter fun v => p1 ∈ Sch v).card = 4)
   (hl2 : (univ.filter fun v => p2 ∈ Sch v).card <= 3)
   (hl3 : (univ.filter fun v => p3 ∈ Sch v).card <= 2)
   (hg0 : ∃ g, p0 ∈ Sch g /\ g ∈ Good4)
   (hg1 : ∃ g, p1 ∈ Sch g /\ (g ∈ Good4_always \/ (g ∈ Good4 /\ p0 ∉ Sch g)))
   (hbad1 : (((univ.filter fun v => p1 ∈ Sch v) ∩ B3).filter fun v =>
     (N3 v ∩ S4 p1).card <= 1 /\ ∀ c : Fin 4, c ≠ p0 -> c ≠ p1 -> c ∉ Sch v).card <= 2)
   (h2ok : (univ.filter fun v => p2 ∈ Sch v).card <= 2 \/
     ∃ v, p2 ∈ Sch v /\ (v ∉ B3 \/ 2 <= (N3 v ∩ S4 p2).card \/ p3 ∈ Sch v)) :
   permOk tight2 A_last N3 S4 Sch := by
 obtain ⟨perm, hp0, hp1, hp2, hp3⟩ := exists_perm4 p0 p1 p2 p3 h01 h02 h03 h12 h13 h23
 have hact' : ∀ v c, c ∈ Sch v -> v ∈ act /\ 1 <= rem v := fun v c hv => by
   have hr : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨c, hv⟩
   exact ⟨hSch_act v hr, hr⟩
 have hsc4 := scoreMid_ge4_of_Good4 hact_part hOA_t2 hVstar_N3 hG4_iff hG4a_iff hSch_act hSc perm
 refine permOk_of_check perm (fun j v hv => (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm j v hv).1) (fun j => ?_)
 match j with
 | 0 =>
   obtain ⟨g, hgp0, hgG⟩ := hg0
   refine Or.inr (Or.inr ⟨by rw [hp0]; exact hl0, scoreMid_le2_j0 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hSch_act hSc perm,
     g, by rw [hp0]; exact hgp0, hsc4.1 g (by rw [hp0]; exact hgp0) hgG⟩)
 | 1 =>
   obtain ⟨g, hgp1, hgok⟩ := hg1
   refine Or.inr (Or.inr ⟨by rw [hp1]; exact hl1, scoreMid_le2_j1 hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc perm (by rw [hp0, hp1]; exact hbad1),
     g, by rw [hp1]; exact hgp1, hsc4.2 g (by rw [hp1]; exact hgp1) (by rw [hp0]; exact hgok)⟩)
 | 2 =>
   rcases h2ok with hle2 | ⟨v, hvp2, hvok⟩
   . exact Or.inl (by rw [hp2]; exact hle2)
   . by_cases hle2 : (univ.filter fun u => perm 2 ∈ Sch u).card <= 2
     . exact Or.inl hle2
     . refine Or.inr (Or.inl ⟨by rw [hp2] at hle2 ⊢; omega, v, by rw [hp2]; exact hvp2, ?_⟩)
       refine (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 2 v (by rw [hp2]; exact hvp2)).2 ?_
       rcases hvok with hnB | hN2 | hv3
       . exact Or.inl hnB
       . exact Or.inr (Or.inl (by rw [hp2]; exact hN2))
       . exact Or.inr (Or.inr ⟨3, by decide, by rw [hp3]; exact hv3⟩)
 | 3 => exact Or.inl (by rw [hp3]; exact hl3)
lemma permOk_of_4333
   {act Vstar OutStar tight2 A_last B3 Good4 Good4_always : Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hG4_iff : ∀ v ∈ act, v ∈ Good4 ↔ rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4a_iff : ∀ v ∈ act, v ∈ Good4_always ↔ (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   {Sch : Fin 13 -> Finset (Fin 4)} (hSc : ∀ v, (Sch v).card = rem v)
   (p0 p1 p2 p3 : Fin 4)
   (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
   (hl0 : (univ.filter fun v => p0 ∈ Sch v).card = 4)
   (hl1 : (univ.filter fun v => p1 ∈ Sch v).card <= 3)
   (hl2 : (univ.filter fun v => p2 ∈ Sch v).card <= 3)
   (hl3 : (univ.filter fun v => p3 ∈ Sch v).card <= 3)
   (hg0 : ∃ g, p0 ∈ Sch g /\ g ∈ Good4)
   (h1ok : (univ.filter fun v => p1 ∈ Sch v).card <= 2 \/
     ∃ v, p1 ∈ Sch v /\ (v ∉ B3 \/ 2 <= (N3 v ∩ S4 p1).card \/ p2 ∈ Sch v \/ p3 ∈ Sch v))
   (h2ok : (univ.filter fun v => p2 ∈ Sch v).card <= 2 \/
     ∃ v, p2 ∈ Sch v /\ (v ∉ B3 \/ 2 <= (N3 v ∩ S4 p2).card \/ p3 ∈ Sch v))
   (h3ok : (univ.filter fun v => p3 ∈ Sch v).card <= 2 \/
     ∃ v, p3 ∈ Sch v /\ (v ∉ B3 \/ 2 <= (N3 v ∩ S4 p3).card)) :
   permOk tight2 A_last N3 S4 Sch := by
 obtain ⟨perm, hp0, hp1, hp2, hp3⟩ := exists_perm4 p0 p1 p2 p3 h01 h02 h03 h12 h13 h23
 have hact' : ∀ v c, c ∈ Sch v -> v ∈ act /\ 1 <= rem v := fun v c hv => by
   have hr : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨c, hv⟩
   exact ⟨hSch_act v hr, hr⟩
 have hsc4 := scoreMid_ge4_of_Good4 hact_part hOA_t2 hVstar_N3 hG4_iff hG4a_iff hSch_act hSc perm
 refine permOk_of_check perm (fun j v hv => (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm j v hv).1) (fun j => ?_)
 match j with
 | 0 =>
   obtain ⟨g, hgp0, hgG⟩ := hg0
   refine Or.inr (Or.inr ⟨by rw [hp0]; exact hl0, scoreMid_le2_j0 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hSch_act hSc perm,
     g, by rw [hp0]; exact hgp0, hsc4.1 g (by rw [hp0]; exact hgp0) hgG⟩)
 | 1 =>
   rcases h1ok with hle2 | ⟨v, hvp1, hvok⟩
   . exact Or.inl (by rw [hp1]; exact hle2)
   . by_cases hle2 : (univ.filter fun u => perm 1 ∈ Sch u).card <= 2
     . exact Or.inl hle2
     . refine Or.inr (Or.inl ⟨by rw [hp1] at hle2 ⊢; omega, v, by rw [hp1]; exact hvp1, ?_⟩)
       refine (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 1 v (by rw [hp1]; exact hvp1)).2 ?_
       rcases hvok with hnB | hN2 | hv2 | hv3
       . exact Or.inl hnB
       . exact Or.inr (Or.inl (by rw [hp1]; exact hN2))
       . exact Or.inr (Or.inr ⟨2, by decide, by rw [hp2]; exact hv2⟩)
       . exact Or.inr (Or.inr ⟨3, by decide, by rw [hp3]; exact hv3⟩)
 | 2 =>
   rcases h2ok with hle2 | ⟨v, hvp2, hvok⟩
   . exact Or.inl (by rw [hp2]; exact hle2)
   . by_cases hle2 : (univ.filter fun u => perm 2 ∈ Sch u).card <= 2
     . exact Or.inl hle2
     . refine Or.inr (Or.inl ⟨by rw [hp2] at hle2 ⊢; omega, v, by rw [hp2]; exact hvp2, ?_⟩)
       refine (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 2 v (by rw [hp2]; exact hvp2)).2 ?_
       rcases hvok with hnB | hN2 | hv3
       . exact Or.inl hnB
       . exact Or.inr (Or.inl (by rw [hp2]; exact hN2))
       . exact Or.inr (Or.inr ⟨3, by decide, by rw [hp3]; exact hv3⟩)
 | 3 =>
   rcases h3ok with hle2 | ⟨v, hvp3, hvok⟩
   . exact Or.inl (by rw [hp3]; exact hle2)
   . by_cases hle2 : (univ.filter fun u => perm 3 ∈ Sch u).card <= 2
     . exact Or.inl hle2
     . refine Or.inr (Or.inl ⟨by rw [hp3] at hle2 ⊢; omega, v, by rw [hp3]; exact hvp3, ?_⟩)
       refine (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 3 v (by rw [hp3]; exact hvp3)).2 ?_
       rcases hvok with hnB | hN2
       . exact Or.inl hnB
       . exact Or.inr (Or.inl (by rw [hp3]; exact hN2))
set_option maxHeartbeats 1600000 in
lemma tier3_c4_eq2
   {act Vstar OutStar tight2 A_last t5 B3 Good4 Good4_always : Finset (Fin 13)}
   {d3 rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)}
   {S4 : Fin 4 -> Finset (Fin 13)} {forb4' : Fin 13 -> Finset (Fin 4)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hact_le9 : act.card <= 9) (ht5_3 : t5.card = 3)
   (hsum20 : ∑ v ∈ act, (6 - 2 * d3 v) <= 20)
   (hd3_act : ∀ v ∈ act, d3 v <= 2)
   (hAl_sub : A_last ⊆ act \ t5)
   (hAl_5_or : A_last.card = 5 \/ (act \ t5).card <= A_last.card + 1)
   (hAl_d1 : ∀ v ∈ act \ t5, d3 v <= 1 -> v ∈ A_last)
   (hB3_sub : B3 ⊆ act) (hB3_djA : Disjoint B3 A_last)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_sum8 : ∑ v ∈ B3, rem v <= 8)
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hG4_iff : ∀ v ∈ act, v ∈ Good4 ↔ rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4a_iff : ∀ v ∈ act, v ∈ Good4_always ↔ (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4_d3_le1 : ∀ v ∈ Good4, d3 v <= 1)
   (hD1_S4_unique : ∀ v ∈ act, d3 v = 1 -> ∀ c1 c2 : Fin 4, c1 ≠ c2 -> v ∈ S4 c1 -> v ∉ S4 c2)
   (hD1_pair_S4_rem2 : ∀ ga gb : Fin 13, ga ≠ gb -> ga ∈ act -> gb ∈ act ->
     (act.filter fun v => d3 v <= 1) = {ga, gb} -> ∀ c : Fin 4, ga ∈ S4 c -> gb ∈ S4 c ->
     rem ga <= 2 /\ rem gb <= 2)
   (hD1_sing_S4_nAlw : ∀ g : Fin 13, g ∈ act -> (act.filter fun v => d3 v <= 1) = {g} ->
     ∀ c : Fin 4, g ∈ S4 c -> 2 <= rem g -> g ∉ Good4_always)
   (hB3_rem3_forb : ∀ v ∈ B3, rem v = 3 -> forb4' v = ∅)
   (ht5_d1_forb : ∀ v ∈ act, d3 v = 1 -> v ∈ t5 -> forb4' v = ∅)
   (hd2_Al_rem1 : ∀ v ∈ A_last, d3 v = 2 -> rem v <= 1)
   (hd2_t2_rem1 : ∀ v ∈ act, d3 v = 2 -> v ∈ tight2 -> rem v <= 1)
   (hforb_iff : ∀ v c, c ∈ forb4' v ↔ v ∈ S4 c)
   (hforb_d3_pos : ∀ v c, c ∈ forb4' v -> 1 <= d3 v)
   (hforb_le2 : ∀ v ∈ act, (forb4' v).card <= 2)
   (hF2_le2 : ((act.filter fun v => (forb4' v).card = 2) \ A_last).card <= 2)
   (hS4_le5 : ∀ c : Fin 4, (act ∩ S4 c).card <= 5)
   (hS4_t5_le1 : ∀ c : Fin 4, (act ∩ S4 c ∩ t5).card <= 1)
   (hsum_rem13 : ∑ v ∈ act, rem v <= 13)
   (hrem_le3 : ∀ v, rem v <= 3)
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   (Sch : Fin 13 -> Finset (Fin 4))
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   (hE_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) <= (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2))
   (hg_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
     lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch <=
       lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch')
   (hnot_perm : ¬ permOk tight2 A_last N3 S4 Sch)
   (hld_le4 : ∀ c : Fin 4, (univ.filter fun v => c ∈ Sch v).card <= 4)
   (hC4_2 : (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch v).card = 4).card = 2)
   (hC4_ok : C4_ok B3 Good4 Good4_always N3 S4 Sch) :
   False := by
 let f : Fin 4 -> Finset (Fin 13) := fun c => univ.filter fun v => c ∈ Sch v
 let C4 := univ.filter fun c : Fin 4 => (f c).card = 4
 change C4.card = 2 at hC4_2
 have hld_le4' : ∀ c : Fin 4, (f c).card <= 4 := hld_le4
 have hB3_le4 : B3.card <= 4 := B3_card_le4 hact_le9 ht5_3 hAl_sub hAl_5_or hB3_sub hB3_djA
 have hact_of : ∀ v c, c ∈ Sch v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
   have hr : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨c, hc⟩
   exact ⟨hSch_act v hr, hr⟩
 have hG4a_sub : ∀ v ∈ act, v ∈ Good4_always -> v ∈ Good4 := fun v hv hga =>
   (hG4_iff v hv).mpr (by rcases (hG4a_iff v hv).mp hga with ⟨h3, _⟩ | hvt; exact Or.inl h3; exact Or.inr (Or.inr hvt))
 have hwin_perm : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
     permOk tight2 A_last N3 S4 Sch' -> False := fun Sch' hSc' hSd' hE' hp' => by
   have hle := hg_min Sch' hSc' hSd' hE'
   dsimp only [lexG] at hle; rw [if_neg hnot_perm, if_pos hp'] at hle
   have h1' : (univ.filter fun c : Fin 4 =>
       (univ.filter fun v => c ∈ Sch' v).card = 4 /\
       (univ.filter fun v => c ∈ Sch' v) ∩ Good4 = ∅).card <= 4 :=
     (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
   have h2' : (univ.filter fun c : Fin 4 =>
       (univ.filter fun v => c ∈ Sch' v).card = 3 /\
       (univ.filter fun v => c ∈ Sch' v) ⊆ B3).card <= 4 :=
     (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
   split_ifs at hle <;> omega
 obtain ⟨c1, c2, h12, hC4_cov, hc1_G, hc2_ok⟩ := hC4_ok
 have hC4_eq : C4 = {c1, c2} := (eq_of_subset_of_card_le
   (fun c hc => by rcases hC4_cov c (mem_filter.mp hc).2 with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _))
   (by rw [card_pair h12, hC4_2]))
 have hc1_4 : (f c1).card = 4 := (mem_filter.mp (by rw [hC4_eq]; exact mem_insert_self c1 {c2} : c1 ∈ C4)).2
 have hc2_4 : (f c2).card = 4 := (mem_filter.mp (by rw [hC4_eq]; exact mem_insert_of_mem (mem_singleton_self c2) : c2 ∈ C4)).2
 obtain ⟨g1, hg1⟩ := hc1_G hc1_4
 change g1 ∈ f c1 ∩ Good4 at hg1
 obtain ⟨⟨g2, hg2_2, hg2_ok⟩, hbad12⟩ := hc2_ok hc2_4
 have hg2_G : g2 ∈ Good4 := by
   rcases hg2_ok with hga | ⟨hgG, _⟩
   . exact hG4a_sub g2 (hact_of g2 c2 hg2_2).1 hga
   . exact hgG
 obtain ⟨c3a, c4a, h13a, h14a, h23a, h24a, h34a, hu4a⟩ := exists_other2_fin4 c1 c2 h12
 have hsum_loads : ∑ c : Fin 4, (f c).card <= 13 := by
   have h1 := sum_load_eq_sum_need Sch rem hSc
   have h2 : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v :=
     (sum_subset (subset_univ act) fun v _ hna => by by_contra h0; exact hna (hSch_act v (by omega))).symm
   change ∑ c : Fin 4, (f c).card = ∑ v : Fin 13, rem v at h1; omega
 have hex_ord : ∃ c3 c4 : Fin 4, c1 ≠ c3 /\ c1 ≠ c4 /\ c2 ≠ c3 /\ c2 ≠ c4 /\ c3 ≠ c4 /\
     (univ : Finset (Fin 4)) = {c1, c2, c3, c4} /\ (f c4).card <= 2 /\ (f c3).card <= 3 := by
   have hsp : ∑ c : Fin 4, (f c).card = (f c1).card + (f c2).card + (f c3a).card + (f c4a).card := by
     rw [hu4a, sum_insert (by simp [h12, h13a, h14a]), sum_insert (by simp [h23a, h24a]), sum_pair h34a]; ring
   have h3le3 : (f c3a).card <= 3 := by
     have := hld_le4' c3a; have : c3a ∉ C4 := by rw [hC4_eq]; simp [h13a.symm, h23a.symm]
     have : (f c3a).card ≠ 4 := fun h => this (mem_filter.mpr ⟨mem_univ _, h⟩); omega
   have h4le3 : (f c4a).card <= 3 := by
     have := hld_le4' c4a; have : c4a ∉ C4 := by rw [hC4_eq]; simp [h14a.symm, h24a.symm]
     have : (f c4a).card ≠ 4 := fun h => this (mem_filter.mpr ⟨mem_univ _, h⟩); omega
   by_cases h4le2 : (f c4a).card <= 2
   . exact ⟨c3a, c4a, h13a, h14a, h23a, h24a, h34a, hu4a, h4le2, h3le3⟩
   . refine ⟨c4a, c3a, h14a, h13a, h24a, h23a, h34a.symm, ?_, by omega, h4le3⟩
     rw [hu4a]; ext c; simp only [mem_insert, mem_singleton]
     constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
 obtain ⟨c3, c4, h13, h14, h23, h24, h34, hu4, hc4_le2, hc3_le3⟩ := hex_ord
 have hc3_bad : (f c3).card = 3 /\ ∀ v ∈ f c3, v ∈ B3 /\ (N3 v ∩ S4 c3).card <= 1 /\ c4 ∉ Sch v := by
   by_contra hnb
   have h2ok : (f c3).card <= 2 \/ ∃ v, c3 ∈ Sch v /\ (v ∉ B3 \/ 2 <= (N3 v ∩ S4 c3).card \/ c4 ∈ Sch v) := by
     by_cases hle2 : (f c3).card <= 2
     . exact Or.inl hle2
     . push Not at hnb
       obtain ⟨v, hv, hvb⟩ := hnb (by omega)
       refine Or.inr ⟨v, (mem_filter.mp hv).2, ?_⟩
       by_cases hB : v ∈ B3
       . by_cases hN : (N3 v ∩ S4 c3).card <= 1
         . exact Or.inr (Or.inr (by by_contra h4; exact h4 (hvb hB hN)))
         . exact Or.inr (Or.inl (by omega))
       . exact Or.inl hB
   exact hnot_perm (permOk_of_4432 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hSc
     c1 c2 c3 c4 h12 h13 h14 h23 h24 h34 hc1_4 hc2_4 hc3_le3 hc4_le2
     ⟨g1, (mem_filter.mp (mem_inter.mp hg1).1).2, (mem_inter.mp hg1).2⟩ ⟨g2, hg2_2, hg2_ok⟩ hbad12 h2ok)
 obtain ⟨hc3_3, hf3_bad⟩ := hc3_bad
 have hf3_subB3 : f c3 ⊆ B3 := fun v hv => (hf3_bad v hv).1
 have hf3_disj4 : Disjoint (f c3) (f c4) := disjoint_left.mpr fun v h3 h4 => (hf3_bad v h3).2.2 (mem_filter.mp h4).2
 have hf3_rem2 : ∀ v ∈ f c3, rem v <= 2 /\ v ∉ Good4 := fun v hv => by
   have hvB := (hf3_bad v hv).1; have hvn4 := (hf3_bad v hv).2.2
   have hva := hact_of v c3 (mem_filter.mp hv).2
   have hr2 : rem v <= 2 := by
     by_contra hgt; push Not at hgt
     have hr3 : rem v = 3 := by have := hrem_le3 v; omega
     have hfb0 := hB3_rem3_forb v hvB hr3
     have hv1 : c1 ∈ Sch v := by
       by_contra hn1
       have hsub : Sch v ⊆ {c2, c3} := fun c hc => by
         have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
         simp only [mem_insert, mem_singleton] at this ⊢
         rcases this with rfl | rfl | rfl | rfl; exact absurd hc hn1; exact Or.inl rfl; exact Or.inr rfl; exact absurd hc hvn4
       have := card_le_card hsub; rw [card_pair h23, hSc v] at this; omega
     have hm := move1_props hSc hSd hv1 hvn4 (by rw [hfb0]; exact notMem_empty c4)
     have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
   have hvnG : v ∉ Good4 := fun hG => by
     have hBp := (hB3_iff v hva.1 hva.2).mp hvB
     rcases (hG4_iff v hva.1).mp hG with h3 | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
     . omega
     . exact hBp.1 hA
     . exact hBp.2 ⟨hV, ht⟩
   exact ⟨hr2, hvnG⟩
 by_cases hfree4 : ∃ v ∈ f c3, c4 ∉ forb4' v
 . obtain ⟨v, hv3, hvnf4⟩ := hfree4
   have hm := move1_props hSc hSd (mem_filter.mp hv3).2 (hf3_bad v hv3).2.2 hvnf4
   by_cases hc4_le1 : (f c4).card <= 1
   . have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c3).card; omega); have := hE_min _ hm.1 hm.2.1; omega
   . have hc4_2 : (f c4).card = 2 := by omega
     have hf4_B1 : (f c4 ∩ B3).card <= 1 := by
       have hdj : Disjoint (f c3) (f c4 ∩ B3) := hf3_disj4.mono_right inter_subset_left
       have h4 : (f c3 ∪ (f c4 ∩ B3)).card <= 4 := (card_le_card (union_subset hf3_subB3 inter_subset_right)).trans hB3_le4
       rw [card_union_of_disjoint hdj, hc3_3] at h4; omega
     obtain ⟨w, hw⟩ := card_pos.mp (by have := card_sdiff_add_card_inter (f c4) B3; omega : 0 < (f c4 \ B3).card)
     let Sch' := update Sch v (insert c4 ((Sch v).erase c3))
     have hbad12' : (((univ.filter fun u => c2 ∈ Sch' u) ∩ B3).filter fun u =>
         (N3 u ∩ S4 c2).card <= 1 /\ ∀ c : Fin 4, c ≠ c1 -> c ≠ c2 -> c ∉ Sch' u).card <= 2 := by
       have hf2' : univ.filter (fun u => c2 ∈ Sch' u) = f c2 := by rw [hm.2.2.1 c2, if_neg h23, if_neg h24]
       rw [hf2']
       have hsub : (((f c2 ∩ B3).filter fun u => (N3 u ∩ S4 c2).card <= 1 /\ ∀ c : Fin 4, c ≠ c1 -> c ≠ c2 -> c ∉ Sch' u)) ⊆
           (((f c2 ∩ B3).filter fun u => (N3 u ∩ S4 c2).card <= 1 /\ ∀ c : Fin 4, c ≠ c1 -> c ≠ c2 -> c ∉ Sch u)) := fun u hu => by
         refine mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.1, fun c hc1 hc2 hcu => ?_⟩
         by_cases huv : u = v
         . subst huv
           have h4' : c4 ∈ Sch' u := by dsimp only [Sch']; rw [update_self]; exact mem_insert_self c4 _
           exact (mem_filter.mp hu).2.2 c4 h14.symm h24.symm h4'
         . exact (mem_filter.mp hu).2.2 c hc1 hc2 (by dsimp only [Sch']; rw [update_of_ne huv]; exact hcu)
       exact (card_le_card hsub).trans hbad12
     refine hwin_perm Sch' hm.1 hm.2.1 (hm.2.2.2.2.1 (by change (f c4).card + 1 = (f c3).card; omega))
       (permOk_of_4432 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hm.1
         c1 c2 c4 c3 h12 h14 h13 h24 h23 h34.symm
         (by rw [hm.2.2.2.1 c1, if_neg h13, if_neg h14]; exact hc1_4)
         (by rw [hm.2.2.2.1 c2, if_neg h23, if_neg h24]; exact hc2_4)
         (by rw [hm.2.2.2.1 c4, if_neg h34.symm, if_pos rfl]; change (f c4).card + 1 <= 3; omega)
         (by rw [hm.2.2.2.1 c3, if_pos rfl]; change (f c3).card - 1 <= 2; omega)
         ⟨g1, by dsimp only [Sch']; rw [update_of_ne (fun h : g1 = v => (hf3_rem2 v hv3).2 (h ▸ (mem_inter.mp hg1).2))]; exact (mem_filter.mp (mem_inter.mp hg1).1).2, (mem_inter.mp hg1).2⟩
         ⟨g2, by dsimp only [Sch']; rw [update_of_ne (fun h : g2 = v => (hf3_rem2 v hv3).2 (h ▸ hg2_G))]; exact hg2_2,
           by rcases hg2_ok with h1 | ⟨h1, h2⟩; exact Or.inl h1; exact Or.inr ⟨h1, by dsimp only [Sch']; rw [update_of_ne (fun h : g2 = v => (hf3_rem2 v hv3).2 (h ▸ h1))]; exact h2⟩⟩
         hbad12'
         (Or.inr ⟨w, by dsimp only [Sch']; rw [update_of_ne (fun h : w = v => (mem_sdiff.mp hw).2 (h ▸ (hf3_bad v hv3).1))]; exact (mem_filter.mp (mem_sdiff.mp hw).1).2, Or.inl (mem_sdiff.mp hw).2⟩))
 ·
   push Not at hfree4
   have hAl5 : A_last.card = 5 := by
     rcases hAl_5_or with h5 | hle
     . exact h5
     . exfalso
       have ht5_1 : (f c3 ∩ t5).card <= 1 := (card_le_card (fun v hv => mem_inter.mpr ⟨mem_inter.mpr
         ⟨hB3_sub (hf3_subB3 (mem_inter.mp hv).1), (hforb_iff v c4).mp (hfree4 v (mem_inter.mp hv).1)⟩, (mem_inter.mp hv).2⟩)).trans (hS4_t5_le1 c4)
       have hsd : f c3 \ t5 ⊆ (act \ t5) \ A_last := fun v hv =>
         mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hB3_sub (hf3_subB3 (mem_sdiff.mp hv).1), (mem_sdiff.mp hv).2⟩,
           disjoint_left.mp hB3_djA (hf3_subB3 (mem_sdiff.mp hv).1)⟩
       have h1 := card_le_card hsd; rw [card_sdiff_of_subset hAl_sub] at h1
       have := card_sdiff_add_card_inter (f c3) t5; omega
   let D1 := act.filter fun v => d3 v <= 1
   have hact_ge8 : 8 <= act.card := by
     have h1 := card_le_card (union_subset (hAl_sub.trans sdiff_subset) (hf3_subB3.trans hB3_sub))
     rw [card_union_of_disjoint (hB3_djA.symm.mono_right hf3_subB3), hAl5, hc3_3] at h1; exact h1
   have hD1_ub : D1.card + act.card <= 10 := by
     have hsp := sum_filter_add_sum_filter_not act (fun v => d3 v <= 1) (fun v => 6 - 2 * d3 v)
     have h1 : 4 * D1.card <= ∑ v ∈ D1, (6 - 2 * d3 v) := by
       calc 4 * D1.card = ∑ _v ∈ D1, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
         _ <= _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
     have h2 : 2 * (act.filter fun v => ¬ d3 v <= 1).card <= ∑ v ∈ act.filter (fun v => ¬ d3 v <= 1), (6 - 2 * d3 v) := by
       calc 2 * (act.filter fun v => ¬ d3 v <= 1).card = ∑ _v ∈ act.filter (fun v => ¬ d3 v <= 1), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
         _ <= _ := sum_le_sum fun v hv => by have := hd3_act v (mem_filter.mp hv).1; omega
     have hc := card_filter_add_card_filter_not (s := act) (p := fun v => d3 v <= 1)
     change D1.card + (act.filter fun v => ¬ d3 v <= 1).card = act.card at hc
     change ∑ v ∈ D1, (6 - 2 * d3 v) + ∑ v ∈ act.filter (fun v => ¬ d3 v <= 1), (6 - 2 * d3 v) = ∑ v ∈ act, (6 - 2 * d3 v) at hsp
     omega
   have hG4_in_D1 : ∀ v ∈ act, v ∈ Good4 -> v ∈ D1 := fun v hv hG => mem_filter.mpr ⟨hv, hG4_d3_le1 v hG⟩
   have hg1_D1 : g1 ∈ D1 := hG4_in_D1 g1 (hact_of g1 c1 (mem_filter.mp (mem_inter.mp hg1).1).2).1 (mem_inter.mp hg1).2
   have hg2_D1 : g2 ∈ D1 := hG4_in_D1 g2 (hact_of g2 c2 hg2_2).1 hg2_G
   have hD1_pos : 1 <= D1.card := card_pos.mpr ⟨g1, hg1_D1⟩
   have hD1_dj_f3 : Disjoint D1 (f c3) := disjoint_left.mpr fun v hD hv3 => by
     have hv_act := (mem_filter.mp hD).1; have hvd1 := (mem_filter.mp hD).2
     have hc4f := hfree4 v hv3
     have hd1 : d3 v = 1 := by have := hforb_d3_pos v c4 hc4f; omega
     by_cases ht : v ∈ t5
     . exact notMem_empty c4 (ht5_d1_forb v hv_act hd1 ht ▸ hc4f)
     . exact disjoint_left.mp hB3_djA (hf3_subB3 hv3) (hAl_d1 v (mem_sdiff.mpr ⟨hv_act, ht⟩) hvd1)
   have hw_nD1_rem1 : ∀ w ∈ act, w ∉ B3 -> w ∉ D1 -> 1 <= rem w -> rem w = 1 := fun w hw hnB hnD1 hr1 => by
     have hd2 : d3 w = 2 := by have := hd3_act w hw; have : ¬ d3 w <= 1 := fun h => hnD1 (mem_filter.mpr ⟨hw, h⟩); omega
     by_cases hA : w ∈ A_last
     . have := hd2_Al_rem1 w hA hd2; omega
     . have hVt : w ∈ Vstar /\ w ∈ tight2 := by by_contra hn; exact hnB ((hB3_iff w hw hr1).mpr ⟨hA, hn⟩)
       have := hd2_t2_rem1 w hw hd2 hVt.2; omega
   let W1 := f c1 \ B3
   let W2 := f c2 \ B3
   have hWnD1_props : ∀ w ∈ (W1 ∪ W2) \ D1, rem w = 1 /\ w ∉ Good4 /\ c4 ∈ forb4' w /\ ¬ (c1 ∈ Sch w /\ c2 ∈ Sch w) := fun w hw => by
     have hw12 := (mem_sdiff.mp hw).1; have hwnD1 := (mem_sdiff.mp hw).2
     have ⟨hw_act, hwnB, hr1, hc12⟩ : w ∈ act /\ w ∉ B3 /\ 1 <= rem w /\ (c1 ∈ Sch w \/ c2 ∈ Sch w) := by
       rcases mem_union.mp hw12 with h1 | h2
       . have ha := hact_of w c1 (mem_filter.mp (mem_sdiff.mp h1).1).2
         exact ⟨ha.1, (mem_sdiff.mp h1).2, ha.2, Or.inl (mem_filter.mp (mem_sdiff.mp h1).1).2⟩
       . have ha := hact_of w c2 (mem_filter.mp (mem_sdiff.mp h2).1).2
         exact ⟨ha.1, (mem_sdiff.mp h2).2, ha.2, Or.inr (mem_filter.mp (mem_sdiff.mp h2).1).2⟩
     have hr : rem w = 1 := hw_nD1_rem1 w hw_act hwnB hwnD1 hr1
     have hnG : w ∉ Good4 := fun hG => hwnD1 (hG4_in_D1 w hw_act hG)
     have hn12 : ¬ (c1 ∈ Sch w /\ c2 ∈ Sch w) := fun ⟨h1, h2⟩ => by
       have := card_le_card (insert_subset h1 (singleton_subset_iff.mpr h2))
       rw [card_pair h12, hSc w] at this; omega
     have hc4f : c4 ∈ forb4' w := by
       by_contra hnf4
       rcases hc12 with h1 | h2
       . have hwn4 : c4 ∉ Sch w := fun h4 => by
           have := card_le_card (insert_subset h1 (singleton_subset_iff.mpr h4))
           rw [card_pair h14, hSc w] at this; omega
         have hm := move1_props hSc hSd h1 hwn4 hnf4
         have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
       . have hwn4 : c4 ∉ Sch w := fun h4 => by
           have := card_le_card (insert_subset h2 (singleton_subset_iff.mpr h4))
           rw [card_pair h24, hSc w] at this; omega
         have hm := move1_props hSc hSd h2 hwn4 hnf4
         have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
     exact ⟨hr, hnG, hc4f, hn12⟩
   have hWnD1_le2 : ((W1 ∪ W2) \ D1).card <= 2 := by
     have hsub : (W1 ∪ W2) \ D1 ⊆ (act ∩ S4 c4) \ f c3 := fun w hw => by
       have hp := hWnD1_props w hw
       have ⟨hw_act, hwnB⟩ : w ∈ act /\ w ∉ B3 := by
         rcases mem_union.mp (mem_sdiff.mp hw).1 with h1 | h2
         . exact ⟨(hact_of w c1 (mem_filter.mp (mem_sdiff.mp h1).1).2).1, (mem_sdiff.mp h1).2⟩
         . exact ⟨(hact_of w c2 (mem_filter.mp (mem_sdiff.mp h2).1).2).1, (mem_sdiff.mp h2).2⟩
       exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hw_act, (hforb_iff w c4).mp hp.2.2.1⟩, fun h3 => hwnB (hf3_subB3 h3)⟩
     have hf3_inS4 : f c3 ⊆ act ∩ S4 c4 := fun v hv => mem_inter.mpr ⟨hB3_sub (hf3_subB3 hv), (hforb_iff v c4).mp (hfree4 v hv)⟩
     have h1 := card_le_card hsub; rw [card_sdiff_of_subset hf3_inS4, hc3_3] at h1
     have := hS4_le5 c4; omega
   have hWnD1_sum : (W1 \ D1).card + (W2 \ D1).card = ((W1 ∪ W2) \ D1).card := by
     have hdj : Disjoint (W1 \ D1) (W2 \ D1) := disjoint_left.mpr fun w h1 h2 =>
       (hWnD1_props w (mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp h1).1, (mem_sdiff.mp h1).2⟩)).2.2.2
         ⟨(mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h1).1).1).2, (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h2).1).1).2⟩
     rw [← card_union_of_disjoint hdj, ← union_sdiff_distrib]
   have hW12_ge3 : 3 <= W1.card + W2.card := by
     have hBsum : (f c1 ∩ B3).card + (f c2 ∩ B3).card + (f c3).card <= ∑ v ∈ B3, rem v := by
       have h1 : (f c1 ∩ B3).card = ∑ v ∈ B3, (if c1 ∈ Sch v then 1 else 0) := by
         rw [← card_filter]; congr 1; ext v; simp [f, and_comm]
       have h2 : (f c2 ∩ B3).card = ∑ v ∈ B3, (if c2 ∈ Sch v then 1 else 0) := by
         rw [← card_filter]; congr 1; ext v; simp [f, and_comm]
       have h3 : (f c3).card = ∑ v ∈ B3, (if c3 ∈ Sch v then 1 else 0) := by
         rw [← card_filter]; congr 1; ext v; simp only [mem_filter, f, mem_univ, true_and]
         exact ⟨fun h => ⟨hf3_subB3 (mem_filter.mpr ⟨mem_univ v, h⟩), h⟩, fun h => h.2⟩
       rw [h1, h2, h3, ← sum_add_distrib, ← sum_add_distrib]
       refine sum_le_sum fun v _ => ?_
       have hsub : (({c1, c2, c3} : Finset (Fin 4)).filter fun c => c ∈ Sch v) ⊆ Sch v := fun c hc => (mem_filter.mp hc).2
       have hc := (card_le_card hsub).trans (le_of_eq (hSc v))
       have heq : (({c1, c2, c3} : Finset (Fin 4)).filter fun c => c ∈ Sch v).card =
           (if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0) + (if c3 ∈ Sch v then 1 else 0) := by
         rw [card_filter, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
       omega
     have s1 := card_sdiff_add_card_inter (f c1) B3
     have s2 := card_sdiff_add_card_inter (f c2) B3
     change W1.card + (f c1 ∩ B3).card = (f c1).card at s1
     change W2.card + (f c2 ∩ B3).card = (f c2).card at s2
     omega
   obtain ⟨v0, hv0_3, hv0_f4⟩ : ∃ v0 ∈ f c3, forb4' v0 = {c4} := by
     have hsub : (f c3).filter (fun v => (forb4' v).card = 2) ⊆ (act.filter fun v => (forb4' v).card = 2) \ A_last := fun v hv =>
       mem_sdiff.mpr ⟨mem_filter.mpr ⟨hB3_sub (hf3_subB3 (mem_filter.mp hv).1), (mem_filter.mp hv).2⟩,
         disjoint_left.mp hB3_djA (hf3_subB3 (mem_filter.mp hv).1)⟩
     have hle2 := (card_le_card hsub).trans hF2_le2
     obtain ⟨v0, hv0⟩ := card_pos.mp (by have := card_filter_add_card_filter_not (s := f c3) (p := fun v => (forb4' v).card = 2); omega :
       0 < ((f c3).filter fun v => ¬ (forb4' v).card = 2).card)
     have hv03 := (mem_filter.mp hv0).1; have hne2 := (mem_filter.mp hv0).2
     have hle := hforb_le2 v0 (hB3_sub (hf3_subB3 hv03)); have hc4m := hfree4 v0 hv03
     have hc1 : (forb4' v0).card = 1 := by have := card_pos.mpr ⟨c4, hc4m⟩; omega
     exact ⟨v0, hv03, (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc4m) (by rw [card_singleton, hc1])).symm⟩
   have hwin_move1 : ∀ ca cb : Fin 4, ca ≠ cb -> ({ca, cb} : Finset (Fin 4)) = {c1, c2} ->
       ∀ g : Fin 13, ca ∈ Sch g -> g ∈ Good4 -> (g ∈ Good4_always \/ cb ∉ Sch g) ->
       g ∉ B3 -> c3 ∉ forb4' g -> 2 <= (f ca \ B3).card -> (f ca ∩ f c3).Nonempty -> False :=
     fun ca cb hab hset g hga hgG hgok hgnB hgnf3 hWa2 hmeet => by
       have ⟨hca3, hca4, hcb3, hcb4, hca_4, hcb_4, hcb_G⟩ :
           ca ≠ c3 /\ ca ≠ c4 /\ cb ≠ c3 /\ cb ≠ c4 /\ (f ca).card = 4 /\ (f cb).card = 4 /\ (f cb ∩ Good4).Nonempty := by
         have ha : ca = c1 \/ ca = c2 := by have : ca ∈ ({c1, c2} : Finset (Fin 4)) := hset ▸ mem_insert_self _ _; simpa using this
         have hb : cb = c1 \/ cb = c2 := by have : cb ∈ ({c1, c2} : Finset (Fin 4)) := hset ▸ mem_insert_of_mem (mem_singleton_self _); simpa using this
         rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
         . exact absurd rfl hab
         . exact ⟨h13, h14, h23, h24, hc1_4, hc2_4, ⟨g2, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hg2_2⟩, hg2_G⟩⟩⟩
         . exact ⟨h23, h24, h13, h14, hc2_4, hc1_4, ⟨g1, hg1⟩⟩
         . exact absurd rfl hab
       have hgn3 : c3 ∉ Sch g := fun h3 => hgnB (hf3_subB3 (mem_filter.mpr ⟨mem_univ g, h3⟩))
       have hm := move1_props hSc hSd hga hgn3 hgnf3
       let Sch' := update Sch g (insert c3 ((Sch g).erase ca))
       obtain ⟨gb0, hgb0⟩ := hcb_G
       obtain ⟨vm, hvm⟩ := hmeet
       have hvm_ne : vm ≠ g := fun h => hgnB (h ▸ hf3_subB3 (mem_inter.mp hvm).2)
       have hbad_c3 : (((univ.filter fun u => c3 ∈ Sch' u) ∩ B3).filter fun u =>
           (N3 u ∩ S4 c3).card <= 1 /\ ∀ c : Fin 4, c ≠ cb -> c ≠ c3 -> c ∉ Sch' u).card <= 2 := by
         have hsub : (((univ.filter fun u => c3 ∈ Sch' u) ∩ B3).filter fun u =>
             (N3 u ∩ S4 c3).card <= 1 /\ ∀ c : Fin 4, c ≠ cb -> c ≠ c3 -> c ∉ Sch' u) ⊆ (f c3).erase vm := fun u hu => by
           have hu3' := (mem_inter.mp (mem_filter.mp hu).1).1; have huB := (mem_inter.mp (mem_filter.mp hu).1).2
           rw [hm.2.2.1 c3, if_neg hca3.symm, if_pos rfl] at hu3'
           have hu3 : u ∈ f c3 := by rcases mem_insert.mp hu3' with rfl | h3; exact absurd huB hgnB; exact h3
           refine mem_erase.mpr ⟨fun heq => ?_, hu3⟩
           subst heq
           exact (mem_filter.mp hu).2.2 ca hab hca3 (by dsimp only [Sch']; rw [update_of_ne hvm_ne]; exact (mem_filter.mp (mem_inter.mp hvm).1).2)
         exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_inter.mp hvm).2, hc3_3])
       obtain ⟨wa, hwa⟩ := card_pos.mp (by
         have hgm : g ∈ f ca \ B3 := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ g, hga⟩, hgnB⟩
         rw [card_erase_of_mem hgm]; omega : 0 < ((f ca \ B3).erase g).card)
       refine hwin_perm Sch' hm.1 hm.2.1 (hm.2.2.2.2.1 (by change (f c3).card + 1 = (f ca).card; omega))
         (permOk_of_4432 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hm.1
           cb c3 ca c4 hcb3 hab.symm hcb4 hca3.symm h34 hca4
           (by rw [hm.2.2.2.1 cb, if_neg hab.symm, if_neg hcb3]; exact hcb_4)
           (by rw [hm.2.2.2.1 c3, if_neg hca3.symm, if_pos rfl]; change (f c3).card + 1 = 4; omega)
           (by rw [hm.2.2.2.1 ca, if_pos rfl]; change (f ca).card - 1 <= 3; omega)
           (by rw [hm.2.2.2.1 c4, if_neg hca4.symm, if_neg h34.symm]; exact hc4_le2)
           ⟨gb0, by
             have hgb0' : gb0 ∈ univ.filter fun u => cb ∈ Sch' u := by
               rw [hm.2.2.1 cb, if_neg hab.symm, if_neg hcb3]; exact (mem_inter.mp hgb0).1
             exact (mem_filter.mp hgb0').2, (mem_inter.mp hgb0).2⟩
           ⟨g, by dsimp only [Sch']; rw [update_self]; exact mem_insert_self c3 _,
             by rcases hgok with h1 | h2; exact Or.inl h1; exact Or.inr ⟨hgG, by
               dsimp only [Sch']; rw [update_self, mem_insert, mem_erase]; push Not; exact ⟨hcb3, fun _ => h2⟩⟩⟩
           hbad_c3
           (Or.inr ⟨wa, by dsimp only [Sch']; rw [update_of_ne (mem_erase.mp hwa).1]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hwa).2).1).2,
             Or.inl (mem_sdiff.mp (mem_erase.mp hwa).2).2⟩))
   have hwin_swap2 : ∀ ca : Fin 4, (ca = c1 \/ ca = c2) ->
       ∀ v w : Fin 13, v ∈ f c3 -> ca ∉ Sch v -> ca ∉ forb4' v ->
       ca ∈ Sch w -> w ∉ B3 -> w ∉ Good4 -> c3 ∉ forb4' w -> False :=
     fun ca hca12 v w hv3 hvna hvnfa hwa hwnB hwnG hwnf3 => by
       have hca3 : ca ≠ c3 := by rcases hca12 with rfl | rfl; exact h13; exact h23
       have hvw : v ≠ w := fun h => hwnB (h ▸ hf3_subB3 hv3)
       have hwn3 : c3 ∉ Sch w := fun h3 => hwnB (hf3_subB3 (mem_filter.mpr ⟨mem_univ w, h3⟩))
       have hsw := swap2_props hSc hSd hvw hca3.symm (mem_filter.mp hv3).2 hvna hvnfa hwa hwn3 hwnf3
       let Sch' := update (update Sch v (insert ca ((Sch v).erase c3))) w
         (insert c3 ((update Sch v (insert ca ((Sch v).erase c3)) w).erase ca))
       have hbad_c2 : (((univ.filter fun u => c2 ∈ Sch' u) ∩ B3).filter fun u =>
           (N3 u ∩ S4 c2).card <= 1 /\ ∀ c : Fin 4, c ≠ c1 -> c ≠ c2 -> c ∉ Sch' u).card <= 2 := by
         have hsub : (((univ.filter fun u => c2 ∈ Sch' u) ∩ B3).filter fun u =>
             (N3 u ∩ S4 c2).card <= 1 /\ ∀ c : Fin 4, c ≠ c1 -> c ≠ c2 -> c ∉ Sch' u) ⊆ insert v (B3 \ f c3) := fun u hu => by
           have huB := (mem_inter.mp (mem_filter.mp hu).1).2
           by_cases huv : u = v
           . exact huv.symm ▸ mem_insert_self v _
           . refine mem_insert_of_mem (mem_sdiff.mpr ⟨huB, fun hu3 => ?_⟩)
             have huw : u ≠ w := fun h => hwnB (h ▸ huB)
             have hc3' : c3 ∈ Sch' u := by
               dsimp only [Sch']; rw [update_of_ne huw, update_of_ne huv]; exact (mem_filter.mp hu3).2
             exact (mem_filter.mp hu).2.2 c3 h13.symm h23.symm hc3'
         have hle := card_le_card hsub
         have h4 : (insert v (B3 \ f c3)).card <= 2 := by
           have := card_insert_le v (B3 \ f c3); rw [card_sdiff_of_subset hf3_subB3, hc3_3] at this; omega
         omega
       have hg1_ne_v : g1 ≠ v := fun h => (hf3_rem2 v hv3).2 (h ▸ (mem_inter.mp hg1).2)
       have hg1_ne_w : g1 ≠ w := fun h => hwnG (h ▸ (mem_inter.mp hg1).2)
       have hg2_ne_v : g2 ≠ v := fun h => (hf3_rem2 v hv3).2 (h ▸ hg2_G)
       have hg2_ne_w : g2 ≠ w := fun h => hwnG (h ▸ hg2_G)
       refine hwin_perm Sch' hsw.1 hsw.2.1 hsw.2.2.2.2
         (permOk_of_4432 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hsw.1
           c1 c2 c3 c4 h12 h13 h14 h23 h24 h34
           (by rw [hsw.2.2.2.1 c1]; exact hc1_4)
           (by rw [hsw.2.2.2.1 c2]; exact hc2_4)
           (by rw [hsw.2.2.2.1 c3]; exact hc3_le3)
           (by rw [hsw.2.2.2.1 c4]; exact hc4_le2)
           ⟨g1, by dsimp only [Sch']; rw [update_of_ne hg1_ne_w, update_of_ne hg1_ne_v]; exact (mem_filter.mp (mem_inter.mp hg1).1).2, (mem_inter.mp hg1).2⟩
           ⟨g2, by dsimp only [Sch']; rw [update_of_ne hg2_ne_w, update_of_ne hg2_ne_v]; exact hg2_2,
             by rcases hg2_ok with h1 | ⟨h1, h2⟩; exact Or.inl h1; exact Or.inr ⟨h1, by dsimp only [Sch']; rw [update_of_ne hg2_ne_w, update_of_ne hg2_ne_v]; exact h2⟩⟩
           hbad_c2
           (Or.inr ⟨w, by dsimp only [Sch']; rw [update_self]; exact mem_insert_self c3 _, Or.inl hwnB⟩))
   have hwin_3move : ∀ ca cb : Fin 4, ca ≠ cb -> ({ca, cb} : Finset (Fin 4)) = {c1, c2} ->
       ∀ v w1 w2 g g0 : Fin 13,
       v ∈ f c3 -> cb ∈ Sch v -> ca ∉ Sch v -> ca ∉ forb4' v ->
       ca ∈ Sch w1 -> cb ∉ Sch w1 -> cb ∉ forb4' w1 -> w1 ∉ B3 ->
       ca ∈ Sch w2 -> w2 ∉ B3 -> w2 ≠ w1 -> w2 ≠ g ->
       ca ∈ Sch g -> g ∈ Good4 -> (g ∈ Good4_always \/ cb ∉ Sch g) -> g ∉ B3 -> c3 ∉ forb4' g -> g ≠ w1 ->
       cb ∈ Sch g0 -> g0 ∈ Good4 -> g0 ≠ v -> False :=
     fun ca cb hab hset v w1 w2 g g0 hv3 hv_cb hv_nca hv_nfca hw1_ca hw1_ncb hw1_nfcb hw1_nB
         hw2_ca hw2_nB hw21 hw2g hg_ca hgG hgok hg_nB hg_nf3 hgw1 hg0_cb hg0G hg0v => by
       have ⟨hca3, hca4, hcb3, hcb4, hca_4, hcb_4⟩ :
           ca ≠ c3 /\ ca ≠ c4 /\ cb ≠ c3 /\ cb ≠ c4 /\ (f ca).card = 4 /\ (f cb).card = 4 := by
         have ha : ca = c1 \/ ca = c2 := by have : ca ∈ ({c1, c2} : Finset (Fin 4)) := hset ▸ mem_insert_self _ _; simpa using this
         have hb : cb = c1 \/ cb = c2 := by have : cb ∈ ({c1, c2} : Finset (Fin 4)) := hset ▸ mem_insert_of_mem (mem_singleton_self _); simpa using this
         rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
         . exact absurd rfl hab
         . exact ⟨h13, h14, h23, h24, hc1_4, hc2_4⟩
         . exact ⟨h23, h24, h13, h14, hc2_4, hc1_4⟩
         . exact absurd rfl hab
       have hvw1 : v ≠ w1 := fun h => hw1_nB (h ▸ hf3_subB3 hv3)
       have hgv : g ≠ v := fun h => hg_nB (h ▸ hf3_subB3 hv3)
       have hsw := swap2_props hSc hSd hvw1 hab.symm hv_cb hv_nca hv_nfca hw1_ca hw1_ncb hw1_nfcb
       let Sch1 := update (update Sch v (insert ca ((Sch v).erase cb))) w1
         (insert cb ((update Sch v (insert ca ((Sch v).erase cb)) w1).erase ca))
       have hSch1_g : Sch1 g = Sch g := by dsimp only [Sch1]; rw [update_of_ne hgw1, update_of_ne hgv]
       have hgn3 : c3 ∉ Sch1 g := by rw [hSch1_g]; exact fun h3 => hg_nB (hf3_subB3 (mem_filter.mpr ⟨mem_univ g, h3⟩))
       have hm := move1_props hsw.1 hsw.2.1 (hSch1_g.symm ▸ hg_ca) hgn3 hg_nf3
       let Sch2 := update Sch1 g (insert c3 ((Sch1 g).erase ca))
       have hE2 : (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch2 v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) :=
         (hm.2.2.2.2.1 (by rw [hsw.2.2.2.1 c3, hsw.2.2.2.1 ca]; change (f c3).card + 1 = (f ca).card; omega)).trans hsw.2.2.2.2
       have hbad_c3 : (((univ.filter fun u => c3 ∈ Sch2 u) ∩ B3).filter fun u =>
           (N3 u ∩ S4 c3).card <= 1 /\ ∀ c : Fin 4, c ≠ cb -> c ≠ c3 -> c ∉ Sch2 u).card <= 2 := by
         have hsub : (((univ.filter fun u => c3 ∈ Sch2 u) ∩ B3).filter fun u =>
             (N3 u ∩ S4 c3).card <= 1 /\ ∀ c : Fin 4, c ≠ cb -> c ≠ c3 -> c ∉ Sch2 u) ⊆ (f c3).erase v := fun u hu => by
           have hu3' := (mem_inter.mp (mem_filter.mp hu).1).1; have huB := (mem_inter.mp (mem_filter.mp hu).1).2
           rw [hm.2.2.1 c3, if_neg hca3.symm, if_pos rfl, hsw.2.2.1 c3, if_neg hcb3.symm, if_neg hca3.symm] at hu3'
           have hu3 : u ∈ f c3 := by rcases mem_insert.mp hu3' with rfl | h3; exact absurd huB hg_nB; exact h3
           refine mem_erase.mpr ⟨fun heq => ?_, hu3⟩
           subst heq
           have hvca2 : ca ∈ Sch2 u := by
             dsimp only [Sch2, Sch1]
             rw [update_of_ne hgv.symm, update_of_ne hvw1, update_self]
             exact mem_insert_self ca _
           exact (mem_filter.mp hu).2.2 ca hab hca3 hvca2
         exact (card_le_card hsub).trans (by rw [card_erase_of_mem hv3, hc3_3])
       have hw2v : w2 ≠ v := fun h => hw2_nB (h ▸ hf3_subB3 hv3)
       refine hwin_perm Sch2 hm.1 hm.2.1 hE2
         (permOk_of_4432 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hm.1
           cb c3 ca c4 hcb3 hab.symm hcb4 hca3.symm h34 hca4
           (by rw [hm.2.2.2.1 cb, if_neg hab.symm, if_neg hcb3, hsw.2.2.2.1 cb]; exact hcb_4)
           (by rw [hm.2.2.2.1 c3, if_neg hca3.symm, if_pos rfl, hsw.2.2.2.1 c3]; change (f c3).card + 1 = 4; omega)
           (by rw [hm.2.2.2.1 ca, if_pos rfl, hsw.2.2.2.1 ca]; change (f ca).card - 1 <= 3; omega)
           (by rw [hm.2.2.2.1 c4, if_neg hca4.symm, if_neg h34.symm, hsw.2.2.2.1 c4]; exact hc4_le2)
           ⟨g0, by
             have hmem : g0 ∈ univ.filter fun u => cb ∈ Sch2 u := by
               rw [hm.2.2.1 cb, if_neg hab.symm, if_neg hcb3, hsw.2.2.1 cb, if_pos rfl]
               exact mem_insert_of_mem (mem_erase.mpr ⟨hg0v, mem_filter.mpr ⟨mem_univ _, hg0_cb⟩⟩)
             exact (mem_filter.mp hmem).2, hg0G⟩
           ⟨g, by dsimp only [Sch2]; rw [update_self]; exact mem_insert_self c3 _,
             by rcases hgok with h1 | h2; exact Or.inl h1; exact Or.inr ⟨hgG, by
               dsimp only [Sch2]; rw [update_self, mem_insert, mem_erase]; push Not; exact ⟨hcb3, fun _ => hSch1_g.symm ▸ h2⟩⟩⟩
           hbad_c3
           (Or.inr ⟨w2, by dsimp only [Sch2, Sch1]; rw [update_of_ne hw2g, update_of_ne hw21, update_of_ne hw2v]; exact hw2_ca, Or.inl hw2_nB⟩))
   have hD1_le2 : D1.card <= 2 := by omega
   by_cases hD1_1 : D1.card = 1
   . have hD1_eq : D1 = {g1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hg1_D1) (by rw [card_singleton, hD1_1])).symm
     have hg2_eq1 : g2 = g1 := mem_singleton.mp (hD1_eq ▸ hg2_D1)
     have hg1_1 : c1 ∈ Sch g1 := (mem_filter.mp (mem_inter.mp hg1).1).2
     have hg1_2 : c2 ∈ Sch g1 := hg2_eq1 ▸ hg2_2
     have hg1_alw : g1 ∈ Good4_always := by
       rw [hg2_eq1] at hg2_ok
       rcases hg2_ok with h1 | ⟨_, h2⟩; exact h1; exact absurd hg1_1 h2
     have hg1_act : g1 ∈ act := (hact_of g1 c1 hg1_1).1
     have hg1_nB : g1 ∉ B3 := fun hB => by
       have hBp := (hB3_iff g1 hg1_act (hact_of g1 c1 hg1_1).2).mp hB
       rcases (hG4a_iff g1 hg1_act).mp hg1_alw with ⟨_, hA | hVt⟩ | ⟨hV, ht, hA, _⟩
       . exact hBp.1 hA
       . exact hBp.2 hVt
       . exact hBp.1 hA
     have hg1_rem2 : 2 <= rem g1 := by
       have := card_le_card (insert_subset hg1_1 (singleton_subset_iff.mpr hg1_2))
       rw [card_pair h12, hSc g1] at this; exact this
     have hg1_nf3 : c3 ∉ forb4' g1 := fun hf3 =>
       hD1_sing_S4_nAlw g1 hg1_act hD1_eq c3 ((hforb_iff g1 c3).mp hf3) hg1_rem2 hg1_alw
     have hsolve_d1_1 : ∀ ca cb : Fin 4, ca ≠ cb -> ({ca, cb} : Finset (Fin 4)) = {c1, c2} ->
         2 <= (f ca \ B3).card -> False := fun ca cb hab hset hWa2 => by
       have hca12 : ca = c1 \/ ca = c2 := by have : ca ∈ ({c1, c2} : Finset (Fin 4)) := hset ▸ mem_insert_self _ _; simpa using this
       have hcb12 : cb = c1 \/ cb = c2 := by have : cb ∈ ({c1, c2} : Finset (Fin 4)) := hset ▸ mem_insert_of_mem (mem_singleton_self _); simpa using this
       have hg1_ca : ca ∈ Sch g1 := by rcases hca12 with rfl | rfl; exact hg1_1; exact hg1_2
       have hg1_cb : cb ∈ Sch g1 := by rcases hcb12 with rfl | rfl; exact hg1_1; exact hg1_2
       have hca_4 : (f ca).card = 4 := by rcases hca12 with rfl | rfl; exact hc1_4; exact hc2_4
       have hcb_4 : (f cb).card = 4 := by rcases hcb12 with rfl | rfl; exact hc1_4; exact hc2_4
       have hca4 : ca ≠ c4 := by rcases hca12 with rfl | rfl; exact h14; exact h24
       have hcb4 : cb ≠ c4 := by rcases hcb12 with rfl | rfl; exact h14; exact h24
       have hca3 : ca ≠ c3 := by rcases hca12 with rfl | rfl; exact h13; exact h23
       have hcb3 : cb ≠ c3 := by rcases hcb12 with rfl | rfl; exact h13; exact h23
       by_cases hmeet : (f ca ∩ f c3).Nonempty
       . exact hwin_move1 ca cb hab hset g1 hg1_ca (mem_inter.mp hg1).2 (Or.inl hg1_alw) hg1_nB hg1_nf3 hWa2 hmeet
       . rw [not_nonempty_iff_eq_empty] at hmeet
         have hv0_nca : ca ∉ Sch v0 := fun h => notMem_empty v0 (hmeet ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, hv0_3⟩)
         have hv0_nfca : ca ∉ forb4' v0 := by rw [hv0_f4, mem_singleton]; exact hca4
         have hWa_ge3 : 3 <= (f ca \ B3).card := by
           have hsub : f ca ∩ B3 ⊆ B3 \ f c3 := fun u hu => mem_sdiff.mpr ⟨(mem_inter.mp hu).2, fun h3 =>
             notMem_empty u (hmeet ▸ mem_inter.mpr ⟨(mem_inter.mp hu).1, h3⟩)⟩
           have h1 := card_le_card hsub; rw [card_sdiff_of_subset hf3_subB3, hc3_3] at h1
           have := card_sdiff_add_card_inter (f ca) B3; omega
         have hWa_nD1_ge2 : 2 <= ((f ca \ B3) \ D1).card := by
           have hsub : (f ca \ B3) ∩ D1 ⊆ {g1} := by rw [← hD1_eq]; exact inter_subset_right
           have h1 := card_le_card hsub; rw [card_singleton] at h1
           have := card_sdiff_add_card_inter (f ca \ B3) D1; omega
         by_cases hfree3 : ∃ w ∈ (f ca \ B3) \ D1, c3 ∉ forb4' w
         . obtain ⟨w, hw, hwnf3⟩ := hfree3
           have hwW : w ∈ (W1 ∪ W2) \ D1 := mem_sdiff.mpr ⟨by rcases hca12 with rfl | rfl; exact mem_union_left _ (mem_sdiff.mp hw).1; exact mem_union_right _ (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩
           exact hwin_swap2 ca hca12 v0 w hv0_3 hv0_nca hv0_nfca (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hw).1).1).2
             (mem_sdiff.mp (mem_sdiff.mp hw).1).2 (hWnD1_props w hwW).2.1 hwnf3
         . push Not at hfree3
           have hWa_nD1_eq2 : ((f ca \ B3) \ D1).card = 2 := by
             have hsub : (f ca \ B3) \ D1 ⊆ (W1 ∪ W2) \ D1 := fun u hu =>
               mem_sdiff.mpr ⟨by rcases hca12 with rfl | rfl; exact mem_union_left _ (mem_sdiff.mp hu).1; exact mem_union_right _ (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩
             have := (card_le_card hsub).trans hWnD1_le2; omega
           have hWb_nD1_0 : ((f cb \ B3) \ D1).card = 0 := by
             rcases hca12 with rfl | rfl <;> rcases hcb12 with rfl | rfl
             . exact absurd rfl hab
             . change (W1 \ D1).card = 2 at hWa_nD1_eq2; change (W2 \ D1).card = 0; omega
             . change (W2 \ D1).card = 2 at hWa_nD1_eq2; change (W1 \ D1).card = 0; omega
             . exact absurd rfl hab
           have hca_B1 : (f ca ∩ B3).card = 1 := by
             have hsub : f ca \ B3 ⊆ insert g1 ((f ca \ B3) \ D1) := fun u hu => by
               by_cases huD : u ∈ D1
               . rw [hD1_eq, mem_singleton] at huD; exact huD ▸ mem_insert_self _ _
               . exact mem_insert_of_mem (mem_sdiff.mpr ⟨hu, huD⟩)
             have hle3 := (card_le_card hsub).trans (card_insert_le _ _)
             have := card_sdiff_add_card_inter (f ca) B3; omega
           obtain ⟨b0, hb0_eq⟩ := card_eq_one.mp hca_B1
           have hb0_m := hb0_eq ▸ mem_singleton_self b0
           have hb0_ca : ca ∈ Sch b0 := (mem_filter.mp (mem_inter.mp hb0_m).1).2
           have hb0_B : b0 ∈ B3 := (mem_inter.mp hb0_m).2
           have hb0_nf3 : b0 ∉ f c3 := fun h3 => notMem_empty b0 (hmeet ▸ mem_inter.mpr ⟨(mem_inter.mp hb0_m).1, h3⟩)
           have hb0_nf4 : c4 ∉ forb4' b0 := fun hf4 => by
             have hsub : insert b0 (f c3 ∪ ((f ca \ B3) \ D1)) ⊆ act ∩ S4 c4 := fun u hu => by
               rcases mem_insert.mp hu with hu_eq | hrest
               . rw [hu_eq]; exact mem_inter.mpr ⟨hB3_sub hb0_B, (hforb_iff b0 c4).mp hf4⟩
               . rcases mem_union.mp hrest with h3 | hw
                 . exact mem_inter.mpr ⟨hB3_sub (hf3_subB3 h3), (hforb_iff u c4).mp (hfree4 u h3)⟩
                 . have hwW : u ∈ (W1 ∪ W2) \ D1 := mem_sdiff.mpr ⟨by rcases hca12 with rfl | rfl; exact mem_union_left _ (mem_sdiff.mp hw).1; exact mem_union_right _ (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩
                   exact mem_inter.mpr ⟨(hact_of u ca (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hw).1).1).2).1, (hforb_iff u c4).mp (hWnD1_props u hwW).2.2.1⟩
             have hb0_ni : b0 ∉ f c3 ∪ ((f ca \ B3) \ D1) := fun h => by
               rcases mem_union.mp h with h3 | hw; exact hb0_nf3 h3; exact (mem_sdiff.mp (mem_sdiff.mp hw).1).2 hb0_B
             have hdj : Disjoint (f c3) ((f ca \ B3) \ D1) := disjoint_left.mpr fun u h3 hw => (mem_sdiff.mp (mem_sdiff.mp hw).1).2 (hf3_subB3 h3)
             have hc6 := (card_le_card hsub).trans (hS4_le5 c4)
             rw [card_insert_of_notMem hb0_ni, card_union_of_disjoint hdj, hc3_3, hWa_nD1_eq2] at hc6; omega
           have hb0_4 : c4 ∈ Sch b0 := by
             by_contra hn4
             have hm := move1_props hSc hSd hb0_ca hn4 hb0_nf4
             have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f ca).card; omega); have := hE_min _ hm.1 hm.2.1; omega
           have hb0_r2 : rem b0 <= 2 := by
             by_contra hgt; push Not at hgt
             have hr3 : rem b0 = 3 := by have := hrem_le3 b0; omega
             have hG : b0 ∈ Good4 := (hG4_iff b0 (hB3_sub hb0_B)).mpr (Or.inl hr3)
             have hD := hG4_in_D1 b0 (hB3_sub hb0_B) hG
             rw [hD1_eq, mem_singleton] at hD; exact hg1_nB (hD ▸ hb0_B)
           have hb0_ncb : cb ∉ Sch b0 := fun hcb => by
             have hsub : ({ca, cb, c4} : Finset (Fin 4)) ⊆ Sch b0 := by
               intro c hc; simp only [mem_insert, mem_singleton] at hc
               rcases hc with rfl | rfl | rfl; exact hb0_ca; exact hcb; exact hb0_4
             have hc := card_le_card hsub
             rw [card_insert_of_notMem (by simp [hab, hca4]), card_pair hcb4, hSc b0] at hc; omega
           have hB3_eq : B3 = insert b0 (f c3) := (eq_of_subset_of_card_le (insert_subset hb0_B hf3_subB3)
             (by rw [card_insert_of_notMem hb0_nf3, hc3_3]; exact hB3_le4)).symm
           have hWb_le1 : (f cb \ B3).card <= 1 := by
             have hsub : f cb \ B3 ⊆ {g1} := fun u hu => by
               by_cases huD : u ∈ D1
               . exact hD1_eq ▸ huD
               . exfalso; exact notMem_empty u (card_eq_zero.mp hWb_nD1_0 ▸ mem_sdiff.mpr ⟨hu, huD⟩)
             exact (card_le_card hsub).trans (by rw [card_singleton])
           have hf3_sub_cb : f c3 ⊆ f cb := by
             have hsub : f cb ∩ B3 ⊆ f c3 := fun u hu => by
               have huB := (mem_inter.mp hu).2; rw [hB3_eq] at huB
               rcases mem_insert.mp huB with rfl | h3; exact absurd (mem_filter.mp (mem_inter.mp hu).1).2 hb0_ncb; exact h3
             have hge3 : 3 <= (f cb ∩ B3).card := by have := card_sdiff_add_card_inter (f cb) B3; omega
             have heq := eq_of_subset_of_card_le hsub (by rw [hc3_3]; exact hge3)
             rw [← heq]; exact inter_subset_left
           obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < ((f ca \ B3) \ D1).card)
           have hw1W : w1 ∈ (W1 ∪ W2) \ D1 := mem_sdiff.mpr ⟨by rcases hca12 with rfl | rfl; exact mem_union_left _ (mem_sdiff.mp hw1).1; exact mem_union_right _ (mem_sdiff.mp hw1).1, (mem_sdiff.mp hw1).2⟩
           have hw1_ca : ca ∈ Sch w1 := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hw1).1).1).2
           have hw1_ncb : cb ∉ Sch w1 := fun hcb => by
             have := card_le_card (insert_subset hw1_ca (singleton_subset_iff.mpr hcb))
             rw [card_pair hab, hSc w1, (hWnD1_props w1 hw1W).1] at this; omega
           have hw1_nfcb : cb ∉ forb4' w1 := fun hfcb => by
             have hsub : ({cb, c3, c4} : Finset (Fin 4)) ⊆ forb4' w1 := by
               intro c hc; simp only [mem_insert, mem_singleton] at hc
               rcases hc with rfl | rfl | rfl; exact hfcb; exact hfree3 w1 hw1; exact (hWnD1_props w1 hw1W).2.2.1
             have hc := (card_le_card hsub).trans (hforb_le2 w1 (hact_of w1 ca hw1_ca).1)
             rw [card_insert_of_notMem (by simp [hcb3, hcb4]), card_pair h34] at hc; omega
           have hw2g : w2 ≠ g1 := fun h => (mem_sdiff.mp hw2).2 (h ▸ hg1_D1)
           have hgw1 : g1 ≠ w1 := fun h => (mem_sdiff.mp hw1).2 (h.symm ▸ hg1_D1)
           exact hwin_3move ca cb hab hset v0 w1 w2 g1 g1 hv0_3 (mem_filter.mp (hf3_sub_cb hv0_3)).2 hv0_nca hv0_nfca
             hw1_ca hw1_ncb hw1_nfcb (mem_sdiff.mp (mem_sdiff.mp hw1).1).2
             (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hw2).1).1).2 (mem_sdiff.mp (mem_sdiff.mp hw2).1).2 hw12.symm hw2g
             hg1_ca (mem_inter.mp hg1).2 (Or.inl hg1_alw) hg1_nB hg1_nf3 hgw1
             hg1_cb (mem_inter.mp hg1).2 (fun h => hg1_nB (h ▸ hf3_subB3 hv0_3))
     by_cases hW1 : 2 <= W1.card
     . exact hsolve_d1_1 c1 c2 h12 rfl hW1
     . exact hsolve_d1_1 c2 c1 h12.symm (by ext c; simp [or_comm]) (by change 2 <= W2.card; omega)
   ·
     have hD1_2 : D1.card = 2 := by omega
     have hact_8 : act.card = 8 := by omega
     have hact_eq : act = A_last ∪ f c3 := (eq_of_subset_of_card_le (union_subset (hAl_sub.trans sdiff_subset) (hf3_subB3.trans hB3_sub))
       (by rw [card_union_of_disjoint (hB3_djA.symm.mono_right hf3_subB3), hAl5, hc3_3, hact_8])).symm
     have hB3_eq_f3 : B3 = f c3 := (eq_of_subset_of_card_le hf3_subB3 (by
       have h1 := card_le_card (union_subset (hAl_sub.trans sdiff_subset) hB3_sub)
       rw [card_union_of_disjoint hB3_djA.symm, hAl5, hact_8] at h1; omega)).symm
     have hD1_sub_Al : D1 ⊆ A_last := fun v hv => by
       have hvA := (mem_filter.mp hv).1; rw [hact_eq] at hvA
       rcases mem_union.mp hvA with hA | h3; exact hA; exact absurd h3 (disjoint_left.mp hD1_dj_f3 hv)
     have hD1_dj_B3 : Disjoint D1 B3 := hB3_djA.symm.mono_left hD1_sub_Al
     have hW12_ge5 : 5 <= W1.card + W2.card := by
       have hB6 : ∑ v ∈ f c3, rem v <= 6 := by
         calc ∑ v ∈ f c3, rem v <= ∑ _v ∈ f c3, 2 := sum_le_sum fun v hv => (hf3_rem2 v hv).1
           _ = 2 * (f c3).card := by rw [sum_const, smul_eq_mul, mul_comm]
           _ = 6 := by rw [hc3_3]
       have hBsum : (f c1 ∩ f c3).card + (f c2 ∩ f c3).card + (f c3).card <= ∑ v ∈ f c3, rem v := by
         have h1 : (f c1 ∩ f c3).card = ∑ v ∈ f c3, (if c1 ∈ Sch v then 1 else 0) := by
           rw [← card_filter]; congr 1; ext v; simp [f, and_comm]
         have h2 : (f c2 ∩ f c3).card = ∑ v ∈ f c3, (if c2 ∈ Sch v then 1 else 0) := by
           rw [← card_filter]; congr 1; ext v; simp [f, and_comm]
         have h3 : (f c3).card = ∑ v ∈ f c3, (if c3 ∈ Sch v then 1 else 0) := by
           rw [← card_filter]; congr 1; ext v; simp [f]
         rw [h1, h2, h3, ← sum_add_distrib, ← sum_add_distrib]
         refine sum_le_sum fun v _ => ?_
         have hsub : (({c1, c2, c3} : Finset (Fin 4)).filter fun c => c ∈ Sch v) ⊆ Sch v := fun c hc => (mem_filter.mp hc).2
         have hc := (card_le_card hsub).trans (le_of_eq (hSc v))
         have heq : (({c1, c2, c3} : Finset (Fin 4)).filter fun c => c ∈ Sch v).card =
             (if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0) + (if c3 ∈ Sch v then 1 else 0) := by
           rw [card_filter, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
         omega
       have s1 := card_sdiff_add_card_inter (f c1) B3
       have s2 := card_sdiff_add_card_inter (f c2) B3
       change W1.card + (f c1 ∩ B3).card = (f c1).card at s1
       change W2.card + (f c2 ∩ B3).card = (f c2).card at s2
       rw [hB3_eq_f3] at s1 s2
       omega
     obtain ⟨ga0, hga0, gb0, hgb0, hab0⟩ := one_lt_card.mp (by omega : 1 < D1.card)
     have hD1_eq0 : D1 = {ga0, gb0} := (eq_of_subset_of_card_le (insert_subset hga0 (singleton_subset_iff.mpr hgb0))
       (by rw [card_pair hab0, hD1_2])).symm
     have hWD_ge3 : 3 <= (W1 ∩ D1).card + (W2 ∩ D1).card := by
       have s1 := card_sdiff_add_card_inter W1 D1; have s2 := card_sdiff_add_card_inter W2 D1; omega
     obtain ⟨ga, gb, hgab, hD1_eq, hga_1, hga_2, hgb_12⟩ :
         ∃ ga gb : Fin 13, ga ≠ gb /\ D1 = {ga, gb} /\ c1 ∈ Sch ga /\ c2 ∈ Sch ga /\ (c1 ∈ Sch gb \/ c2 ∈ Sch gb) := by
       have e1 : (W1 ∩ D1).card = (if c1 ∈ Sch ga0 then 1 else 0) + (if c1 ∈ Sch gb0 then 1 else 0) := by
         have heq : W1 ∩ D1 = D1.filter fun u => c1 ∈ Sch u := by
           ext u; simp only [mem_inter, mem_filter, W1, mem_sdiff, f, mem_univ, true_and]
           exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, disjoint_left.mp hD1_dj_B3 h.1⟩, h.1⟩⟩
         rw [heq, hD1_eq0, card_filter, sum_pair hab0]
       have e2 : (W2 ∩ D1).card = (if c2 ∈ Sch ga0 then 1 else 0) + (if c2 ∈ Sch gb0 then 1 else 0) := by
         have heq : W2 ∩ D1 = D1.filter fun u => c2 ∈ Sch u := by
           ext u; simp only [mem_inter, mem_filter, W2, mem_sdiff, f, mem_univ, true_and]
           exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, disjoint_left.mp hD1_dj_B3 h.1⟩, h.1⟩⟩
         rw [heq, hD1_eq0, card_filter, sum_pair hab0]
       have ha_le : (if c1 ∈ Sch ga0 then 1 else 0) + (if c2 ∈ Sch ga0 then 1 else 0) <= 2 := by
         by_cases h1 : c1 ∈ Sch ga0 <;> by_cases h2 : c2 ∈ Sch ga0 <;> simp [h1, h2]
       have hb_le : (if c1 ∈ Sch gb0 then 1 else 0) + (if c2 ∈ Sch gb0 then 1 else 0) <= 2 := by
         by_cases h1 : c1 ∈ Sch gb0 <;> by_cases h2 : c2 ∈ Sch gb0 <;> simp [h1, h2]
       by_cases ha12 : c1 ∈ Sch ga0 /\ c2 ∈ Sch ga0
       . by_cases hb1 : c1 ∈ Sch gb0
         . exact ⟨ga0, gb0, hab0, hD1_eq0, ha12.1, ha12.2, Or.inl hb1⟩
         . by_cases hb2 : c2 ∈ Sch gb0
           . exact ⟨ga0, gb0, hab0, hD1_eq0, ha12.1, ha12.2, Or.inr hb2⟩
           . exfalso; simp only [hb1, hb2, ite_false, add_zero] at e1 e2; omega
       . have ha_le1 : (if c1 ∈ Sch ga0 then 1 else 0) + (if c2 ∈ Sch ga0 then 1 else 0) <= 1 := by
           by_cases h1 : c1 ∈ Sch ga0 <;> by_cases h2 : c2 ∈ Sch ga0
           . exact absurd ⟨h1, h2⟩ ha12
           . simp [h1, h2]
           . simp [h1, h2]
           . simp [h1, h2]
         have hb12 : c1 ∈ Sch gb0 /\ c2 ∈ Sch gb0 := by
           constructor
           . by_contra hb1; simp only [hb1, ite_false, add_zero] at e1; by_cases hb2 : c2 ∈ Sch gb0 <;> simp only [hb2, ite_true, ite_false] at e2 <;> omega
           . by_contra hb2; simp only [hb2, ite_false, add_zero] at e2; by_cases hb1 : c1 ∈ Sch gb0 <;> simp only [hb1, ite_true, ite_false] at e1 <;> omega
         have ha_or : c1 ∈ Sch ga0 \/ c2 ∈ Sch ga0 := by
           by_contra hno; push Not at hno; simp only [hno.1, hno.2, ite_false, zero_add] at e1 e2; omega
         exact ⟨gb0, ga0, hab0.symm, by rw [hD1_eq0]; ext u; simp [or_comm], hb12.1, hb12.2, ha_or⟩
     have hga_D1 : ga ∈ D1 := hD1_eq ▸ mem_insert_self _ _
     have hgb_D1 : gb ∈ D1 := hD1_eq ▸ mem_insert_of_mem (mem_singleton_self _)
     have hga_Al : ga ∈ A_last := hD1_sub_Al hga_D1
     have hgb_Al : gb ∈ A_last := hD1_sub_Al hgb_D1
     have hga_nB : ga ∉ B3 := disjoint_left.mp hD1_dj_B3 hga_D1
     have hgb_nB : gb ∉ B3 := disjoint_left.mp hD1_dj_B3 hgb_D1
     have hga_G : ga ∈ Good4 := (hG4_iff ga (mem_filter.mp hga_D1).1).mpr (by
       have hr2 : 2 <= rem ga := by
         have := card_le_card (insert_subset hga_1 (singleton_subset_iff.mpr hga_2))
         rw [card_pair h12, hSc ga] at this; exact this
       have := hrem_le3 ga
       by_cases h3 : rem ga = 3; exact Or.inl h3; exact Or.inr (Or.inl ⟨by omega, hga_Al⟩))
     have hnot_both_f3 : c3 ∉ forb4' ga \/ c3 ∉ forb4' gb := by
       by_contra hboth; push Not at hboth
       have hrem2 := hD1_pair_S4_rem2 ga gb hgab (mem_filter.mp hga_D1).1 (mem_filter.mp hgb_D1).1 hD1_eq c3
         ((hforb_iff ga c3).mp hboth.1) ((hforb_iff gb c3).mp hboth.2)
       have hga_n4 : c4 ∉ Sch ga := fun h4 => by
         have hsub : ({c1, c2, c4} : Finset (Fin 4)) ⊆ Sch ga := by
           intro c hc; simp only [mem_insert, mem_singleton] at hc
           rcases hc with rfl | rfl | rfl; exact hga_1; exact hga_2; exact h4
         have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [h12, h14]), card_pair h24, hSc ga] at hc; omega
       have hga_d1 : d3 ga = 1 := by have := hforb_d3_pos ga c3 hboth.1; have := (mem_filter.mp hga_D1).2; omega
       have hga_nf4 : c4 ∉ forb4' ga := fun hf4 =>
         hD1_S4_unique ga (mem_filter.mp hga_D1).1 hga_d1 c3 c4 h34 ((hforb_iff ga c3).mp hboth.1) ((hforb_iff ga c4).mp hf4)
       have hm := move1_props hSc hSd hga_1 hga_n4 hga_nf4
       have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
     have hsolve_2a : ∀ gx gy : Fin 13, gx ≠ gy -> D1 = {gx, gy} ->
         c1 ∈ Sch gx -> c2 ∈ Sch gx -> gx ∈ Good4 -> gx ∉ B3 -> c3 ∉ forb4' gx ->
         (c1 ∈ Sch gy \/ c2 ∈ Sch gy) -> gy ∉ B3 -> False :=
       fun gx gy hxy hDeq hgx1 hgx2 hgxG hgxnB hgxnf3 hgy12 hgynB => by
         by_cases hgx_alw : gx ∈ Good4_always
         ·
           have hrun : ∀ ca cb : Fin 4, ca ≠ cb -> ({ca, cb} : Finset (Fin 4)) = {c1, c2} ->
               3 <= (f ca \ B3).card -> False := fun ca cb hab hset hWa3 => by
             have hca12 : ca = c1 \/ ca = c2 := by have : ca ∈ ({c1, c2} : Finset (Fin 4)) := hset ▸ mem_insert_self _ _; simpa using this
             have hcb12 : cb = c1 \/ cb = c2 := by have : cb ∈ ({c1, c2} : Finset (Fin 4)) := hset ▸ mem_insert_of_mem (mem_singleton_self _); simpa using this
             have hgx_ca : ca ∈ Sch gx := by rcases hca12 with rfl | rfl; exact hgx1; exact hgx2
             have hgx_cb : cb ∈ Sch gx := by rcases hcb12 with rfl | rfl; exact hgx1; exact hgx2
             have hca_4 : (f ca).card = 4 := by rcases hca12 with rfl | rfl; exact hc1_4; exact hc2_4
             have hcb_4 : (f cb).card = 4 := by rcases hcb12 with rfl | rfl; exact hc1_4; exact hc2_4
             have hca4 : ca ≠ c4 := by rcases hca12 with rfl | rfl; exact h14; exact h24
             have hcb4 : cb ≠ c4 := by rcases hcb12 with rfl | rfl; exact h14; exact h24
             have hca3 : ca ≠ c3 := by rcases hca12 with rfl | rfl; exact h13; exact h23
             have hcb3 : cb ≠ c3 := by rcases hcb12 with rfl | rfl; exact h13; exact h23
             by_cases hmeet : (f ca ∩ f c3).Nonempty
             . exact hwin_move1 ca cb hab hset gx hgx_ca hgxG (Or.inl hgx_alw) hgxnB hgxnf3 (by omega) hmeet
             . rw [not_nonempty_iff_eq_empty] at hmeet
               have hWa4 : (f ca \ B3).card = 4 := by
                 have h0 : (f ca ∩ B3).card = 0 := by rw [hB3_eq_f3, hmeet, card_empty]
                 have := card_sdiff_add_card_inter (f ca) B3; omega
               have hWa_nD1_ge2 : 2 <= ((f ca \ B3) \ D1).card := by
                 have h1 : ((f ca \ B3) ∩ D1).card <= 2 := (card_le_card inter_subset_right).trans (le_of_eq hD1_2)
                 have := card_sdiff_add_card_inter (f ca \ B3) D1; omega
               have hv0_nca : ca ∉ Sch v0 := fun h => notMem_empty v0 (hmeet ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, hv0_3⟩)
               have hv0_nfca : ca ∉ forb4' v0 := by rw [hv0_f4, mem_singleton]; exact hca4
               by_cases hfree3 : ∃ w ∈ (f ca \ B3) \ D1, c3 ∉ forb4' w
               . obtain ⟨w, hw, hwnf3⟩ := hfree3
                 have hwW : w ∈ (W1 ∪ W2) \ D1 := mem_sdiff.mpr ⟨by rcases hca12 with rfl | rfl; exact mem_union_left _ (mem_sdiff.mp hw).1; exact mem_union_right _ (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩
                 exact hwin_swap2 ca hca12 v0 w hv0_3 hv0_nca hv0_nfca (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hw).1).1).2
                   (mem_sdiff.mp (mem_sdiff.mp hw).1).2 (hWnD1_props w hwW).2.1 hwnf3
               . push Not at hfree3
                 have hWa_nD1_eq2 : ((f ca \ B3) \ D1).card = 2 := by
                   have hsub : (f ca \ B3) \ D1 ⊆ (W1 ∪ W2) \ D1 := fun u hu =>
                     mem_sdiff.mpr ⟨by rcases hca12 with rfl | rfl; exact mem_union_left _ (mem_sdiff.mp hu).1; exact mem_union_right _ (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩
                   have := (card_le_card hsub).trans hWnD1_le2; omega
                 have hWb_nD1_0 : ((f cb \ B3) \ D1).card = 0 := by
                   rcases hca12 with rfl | rfl <;> rcases hcb12 with rfl | rfl
                   . exact absurd rfl hab
                   . change (W1 \ D1).card = 2 at hWa_nD1_eq2; change (W2 \ D1).card = 0; omega
                   . change (W2 \ D1).card = 2 at hWa_nD1_eq2; change (W1 \ D1).card = 0; omega
                   . exact absurd rfl hab
                 have hWb_le2 : (f cb \ B3).card <= 2 := by
                   have h1 : ((f cb \ B3) ∩ D1).card <= 2 := (card_le_card inter_subset_right).trans (le_of_eq hD1_2)
                   have := card_sdiff_add_card_inter (f cb \ B3) D1; omega
                 by_cases hWb2 : 2 <= (f cb \ B3).card
                 . have hmeet_b : (f cb ∩ f c3).Nonempty := card_pos.mp (by
                     have := card_sdiff_add_card_inter (f cb) B3
                     have hBi : (f cb ∩ B3).card = (f cb ∩ f c3).card := by rw [hB3_eq_f3]
                     omega)
                   exact hwin_move1 cb ca hab.symm (by rw [← hset]; ext c; simp [or_comm]) gx hgx_cb hgxG (Or.inl hgx_alw) hgxnB hgxnf3 hWb2 hmeet_b
                 ·
                   have hf3_sub_cb : f c3 ⊆ f cb := by
                     have h3 : 3 <= (f cb ∩ f c3).card := by
                       have := card_sdiff_add_card_inter (f cb) B3
                       have hBi : (f cb ∩ B3).card = (f cb ∩ f c3).card := by rw [hB3_eq_f3]
                       omega
                     have heq := eq_of_subset_of_card_le inter_subset_right (by rw [hc3_3]; exact h3)
                     rw [← heq]; exact inter_subset_left
                   obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < ((f ca \ B3) \ D1).card)
                   have hw1W : w1 ∈ (W1 ∪ W2) \ D1 := mem_sdiff.mpr ⟨by rcases hca12 with rfl | rfl; exact mem_union_left _ (mem_sdiff.mp hw1).1; exact mem_union_right _ (mem_sdiff.mp hw1).1, (mem_sdiff.mp hw1).2⟩
                   have hw1_ca : ca ∈ Sch w1 := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hw1).1).1).2
                   have hw1_ncb : cb ∉ Sch w1 := fun hcb => by
                     have := card_le_card (insert_subset hw1_ca (singleton_subset_iff.mpr hcb))
                     rw [card_pair hab, hSc w1, (hWnD1_props w1 hw1W).1] at this; omega
                   have hw1_nfcb : cb ∉ forb4' w1 := fun hfcb => by
                     have hsub : ({cb, c3, c4} : Finset (Fin 4)) ⊆ forb4' w1 := by
                       intro c hc; simp only [mem_insert, mem_singleton] at hc
                       rcases hc with rfl | rfl | rfl; exact hfcb; exact hfree3 w1 hw1; exact (hWnD1_props w1 hw1W).2.2.1
                     have hc := (card_le_card hsub).trans (hforb_le2 w1 (hact_of w1 ca hw1_ca).1)
                     rw [card_insert_of_notMem (by simp [hcb3, hcb4]), card_pair h34] at hc; omega
                   have hgx_D1 : gx ∈ D1 := hDeq ▸ mem_insert_self _ _
                   exact hwin_3move ca cb hab hset v0 w1 w2 gx gx hv0_3 (mem_filter.mp (hf3_sub_cb hv0_3)).2 hv0_nca hv0_nfca
                     hw1_ca hw1_ncb hw1_nfcb (mem_sdiff.mp (mem_sdiff.mp hw1).1).2
                     (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hw2).1).1).2 (mem_sdiff.mp (mem_sdiff.mp hw2).1).2 hw12.symm
                     (fun h : w2 = gx => (mem_sdiff.mp hw2).2 (h ▸ hgx_D1))
                     hgx_ca hgxG (Or.inl hgx_alw) hgxnB hgxnf3 (fun h : gx = w1 => (mem_sdiff.mp hw1).2 (h.symm ▸ hgx_D1))
                     hgx_cb hgxG (fun h : gx = v0 => hgxnB (h ▸ hf3_subB3 hv0_3))
           by_cases hW1 : 3 <= W1.card
           . exact hrun c1 c2 h12 rfl hW1
           . exact hrun c2 c1 h12.symm (by ext c; simp [or_comm]) (by change 3 <= W2.card; omega)
         ·
           have hg2_eqy : g2 = gy := by
             have : g2 ∈ ({gx, gy} : Finset (Fin 13)) := hDeq ▸ hg2_D1
             rcases mem_insert.mp this with rfl | h2
             . exfalso; rcases hg2_ok with h1 | ⟨_, h2⟩; exact hgx_alw h1; exact h2 hgx1
             . exact mem_singleton.mp h2
           have hgy_2 : c2 ∈ Sch gy := hg2_eqy ▸ hg2_2
           have hgy_G : gy ∈ Good4 := hg2_eqy ▸ hg2_G
           have hgy_n3 : c3 ∉ Sch gy := fun h3 => hgynB (hf3_subB3 (mem_filter.mpr ⟨mem_univ _, h3⟩))
           have hgx_n3 : c3 ∉ Sch gx := fun h3 => hgxnB (hf3_subB3 (mem_filter.mpr ⟨mem_univ _, h3⟩))
           have hW2_ge2 : 2 <= W2.card := by
             have hsub : ({gx, gy} : Finset (Fin 13)) ⊆ W2 :=
               insert_subset (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hgx2⟩, hgxnB⟩)
                 (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hgy_2⟩, hgynB⟩))
             have := card_le_card hsub; rw [card_pair hxy] at this; exact this
           by_cases hW1_2 : 2 <= W1.card
           ·
             have hm := move1_props hSc hSd hgx1 hgx_n3 hgxnf3
             let Sch' := update Sch gx (insert c3 ((Sch gx).erase c1))
             obtain ⟨w1, hw1⟩ := card_pos.mp (by
               have hgm : gx ∈ W1 := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hgx1⟩, hgxnB⟩
               rw [card_erase_of_mem hgm]; omega : 0 < (W1.erase gx).card)
             have hbad_c2 : (((univ.filter fun u => c2 ∈ Sch' u) ∩ B3).filter fun u =>
                 (N3 u ∩ S4 c2).card <= 1 /\ ∀ c : Fin 4, c ≠ c3 -> c ≠ c2 -> c ∉ Sch' u).card <= 2 := by
               have hf2' : univ.filter (fun u => c2 ∈ Sch' u) = f c2 := by rw [hm.2.2.1 c2, if_neg h12.symm, if_neg h23]
               rw [hf2']
               have hle : (((f c2 ∩ B3).filter fun u =>
                   (N3 u ∩ S4 c2).card <= 1 /\ ∀ c : Fin 4, c ≠ c3 -> c ≠ c2 -> c ∉ Sch' u)).card <= (f c2 ∩ B3).card :=
                 card_le_card (filter_subset _ _)
               have := card_sdiff_add_card_inter (f c2) B3
               change W2.card + (f c2 ∩ B3).card = (f c2).card at this; omega
             refine hwin_perm Sch' hm.1 hm.2.1 (hm.2.2.2.2.1 (by change (f c3).card + 1 = (f c1).card; omega))
               (permOk_of_4432 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hm.1
                 c3 c2 c1 c4 h23.symm h13.symm h34 h12.symm h24 h14
                 (by rw [hm.2.2.2.1 c3, if_neg h13.symm, if_pos rfl]; change (f c3).card + 1 = 4; omega)
                 (by rw [hm.2.2.2.1 c2, if_neg h12.symm, if_neg h23]; exact hc2_4)
                 (by rw [hm.2.2.2.1 c1, if_pos rfl]; change (f c1).card - 1 <= 3; omega)
                 (by rw [hm.2.2.2.1 c4, if_neg h14.symm, if_neg h34.symm]; exact hc4_le2)
                 ⟨gx, by dsimp only [Sch']; rw [update_self]; exact mem_insert_self c3 _, hgxG⟩
                 ⟨gy, by dsimp only [Sch']; rw [update_of_ne hxy.symm]; exact hgy_2,
                   Or.inr ⟨hgy_G, by dsimp only [Sch']; rw [update_of_ne hxy.symm]; exact hgy_n3⟩⟩
                 hbad_c2
                 (Or.inr ⟨w1, by dsimp only [Sch']; rw [update_of_ne (mem_erase.mp hw1).1]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hw1).2).1).2,
                   Or.inl (mem_sdiff.mp (mem_erase.mp hw1).2).2⟩))
           ·
             have hW2_4 : W2.card = 4 := by have := card_sdiff_add_card_inter (f c2) B3; change W2.card + (f c2 ∩ B3).card = (f c2).card at this; omega
             have h2_dj_3 : f c2 ∩ f c3 = ∅ := card_eq_zero.mp (by
               have := card_sdiff_add_card_inter (f c2) B3; change W2.card + (f c2 ∩ B3).card = (f c2).card at this; rw [hB3_eq_f3] at this; omega)
             have hf3_sub_1 : f c3 ⊆ f c1 := by
               have h3 : 3 <= (f c1 ∩ f c3).card := by
                 have := card_sdiff_add_card_inter (f c1) B3; change W1.card + (f c1 ∩ B3).card = (f c1).card at this; rw [hB3_eq_f3] at this; omega
               have heq := eq_of_subset_of_card_le inter_subset_right (by rw [hc3_3]; exact h3)
               rw [← heq]; exact inter_subset_left
             have hv0_n2 : c2 ∉ Sch v0 := fun h => notMem_empty v0 (h2_dj_3 ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, hv0_3⟩)
             have hv0_nf2 : c2 ∉ forb4' v0 := by rw [hv0_f4, mem_singleton]; exact h24
             have hW2_nD1_ge2 : 2 <= (W2 \ D1).card := by
               have h1 : (W2 ∩ D1).card <= 2 := (card_le_card inter_subset_right).trans (le_of_eq hD1_2)
               have := card_sdiff_add_card_inter W2 D1; omega
             by_cases hfree3 : ∃ w ∈ W2 \ D1, c3 ∉ forb4' w
             . obtain ⟨w, hw, hwnf3⟩ := hfree3
               have hwW : w ∈ (W1 ∪ W2) \ D1 := mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩
               exact hwin_swap2 c2 (Or.inr rfl) v0 w hv0_3 hv0_n2 hv0_nf2 (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hw).1).1).2
                 (mem_sdiff.mp (mem_sdiff.mp hw).1).2 (hWnD1_props w hwW).2.1 hwnf3
             . push Not at hfree3
               obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < (W2 \ D1).card)
               have hw1W : w1 ∈ (W1 ∪ W2) \ D1 := mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hw1).1, (mem_sdiff.mp hw1).2⟩
               have hw1_2 : c2 ∈ Sch w1 := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hw1).1).1).2
               have hw1_nB : w1 ∉ B3 := (mem_sdiff.mp (mem_sdiff.mp hw1).1).2
               have hw1_n1 : c1 ∉ Sch w1 := fun h1 => by
                 have := card_le_card (insert_subset h1 (singleton_subset_iff.mpr hw1_2))
                 rw [card_pair h12, hSc w1, (hWnD1_props w1 hw1W).1] at this; omega
               have hw1_nf1 : c1 ∉ forb4' w1 := fun hf1 => by
                 have hsub : ({c1, c3, c4} : Finset (Fin 4)) ⊆ forb4' w1 := by
                   intro c hc; simp only [mem_insert, mem_singleton] at hc
                   rcases hc with rfl | rfl | rfl; exact hf1; exact hfree3 w1 hw1; exact (hWnD1_props w1 hw1W).2.2.1
                 have hc := (card_le_card hsub).trans (hforb_le2 w1 (hact_of w1 c2 hw1_2).1)
                 rw [card_insert_of_notMem (by simp [h13, h14]), card_pair h34] at hc; omega
               have hv0w1 : v0 ≠ w1 := fun h => hw1_nB (h ▸ hf3_subB3 hv0_3)
               have hgx_D1 : gx ∈ D1 := hDeq ▸ mem_insert_self _ _
               have hgy_D1 : gy ∈ D1 := hDeq ▸ mem_insert_of_mem (mem_singleton_self _)
               have hgx_ne_w1 : gx ≠ w1 := fun h => (mem_sdiff.mp hw1).2 (h.symm ▸ hgx_D1)
               have hgy_ne_w1 : gy ≠ w1 := fun h => (mem_sdiff.mp hw1).2 (h.symm ▸ hgy_D1)
               have hgx_ne_v0 : gx ≠ v0 := fun h => hgxnB (h ▸ hf3_subB3 hv0_3)
               have hgy_ne_v0 : gy ≠ v0 := fun h => hgynB (h ▸ hf3_subB3 hv0_3)
               have hsw := swap2_props hSc hSd hv0w1 h12 (mem_filter.mp (hf3_sub_1 hv0_3)).2 hv0_n2 hv0_nf2 hw1_2 hw1_n1 hw1_nf1
               let Sch1 := update (update Sch v0 (insert c2 ((Sch v0).erase c1))) w1
                 (insert c1 ((update Sch v0 (insert c2 ((Sch v0).erase c1)) w1).erase c2))
               have hSch1_gx : Sch1 gx = Sch gx := by dsimp only [Sch1]; rw [update_of_ne hgx_ne_w1, update_of_ne hgx_ne_v0]
               have hSch1_gy : Sch1 gy = Sch gy := by dsimp only [Sch1]; rw [update_of_ne hgy_ne_w1, update_of_ne hgy_ne_v0]
               have hm := move1_props hsw.1 hsw.2.1 (by change c1 ∈ Sch1 gx; rw [hSch1_gx]; exact hgx1) (by change c3 ∉ Sch1 gx; rw [hSch1_gx]; exact hgx_n3) hgxnf3
               let Sch2 := update Sch1 gx (insert c3 ((Sch1 gx).erase c1))
               have hE2 : (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch2 v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) :=
                 (hm.2.2.2.2.1 (by rw [hsw.2.2.2.1 c3, hsw.2.2.2.1 c1]; change (f c3).card + 1 = (f c1).card; omega)).trans hsw.2.2.2.2
               have hbad_c2 : (((univ.filter fun u => c2 ∈ Sch2 u) ∩ B3).filter fun u =>
                   (N3 u ∩ S4 c2).card <= 1 /\ ∀ c : Fin 4, c ≠ c3 -> c ≠ c2 -> c ∉ Sch2 u).card <= 2 := by
                 have hsub : (((univ.filter fun u => c2 ∈ Sch2 u) ∩ B3).filter fun u =>
                     (N3 u ∩ S4 c2).card <= 1 /\ ∀ c : Fin 4, c ≠ c3 -> c ≠ c2 -> c ∉ Sch2 u) ⊆ {v0} := fun u hu => by
                   have hu2' := (mem_inter.mp (mem_filter.mp hu).1).1; have huB := (mem_inter.mp (mem_filter.mp hu).1).2
                   rw [hm.2.2.1 c2, if_neg h12.symm, if_neg h23, hsw.2.2.1 c2, if_neg h12.symm, if_pos rfl] at hu2'
                   rcases mem_insert.mp hu2' with rfl | hu2
                   . exact mem_singleton_self _
                   . exact absurd (mem_inter.mpr ⟨(mem_erase.mp hu2).2, hB3_eq_f3 ▸ huB⟩) (h2_dj_3 ▸ notMem_empty u)
                 exact (card_le_card hsub).trans (by rw [card_singleton]; omega)
               refine hwin_perm Sch2 hm.1 hm.2.1 hE2
                 (permOk_of_4432 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hm.1
                   c3 c2 c1 c4 h23.symm h13.symm h34 h12.symm h24 h14
                   (by rw [hm.2.2.2.1 c3, if_neg h13.symm, if_pos rfl, hsw.2.2.2.1 c3]; change (f c3).card + 1 = 4; omega)
                   (by rw [hm.2.2.2.1 c2, if_neg h12.symm, if_neg h23, hsw.2.2.2.1 c2]; exact hc2_4)
                   (by rw [hm.2.2.2.1 c1, if_pos rfl, hsw.2.2.2.1 c1]; change (f c1).card - 1 <= 3; omega)
                   (by rw [hm.2.2.2.1 c4, if_neg h14.symm, if_neg h34.symm, hsw.2.2.2.1 c4]; exact hc4_le2)
                   ⟨gx, by dsimp only [Sch2]; rw [update_self]; exact mem_insert_self c3 _, hgxG⟩
                   ⟨gy, by dsimp only [Sch2]; rw [update_of_ne hxy.symm, hSch1_gy]; exact hgy_2,
                     Or.inr ⟨hgy_G, by dsimp only [Sch2]; rw [update_of_ne hxy.symm, hSch1_gy]; exact hgy_n3⟩⟩
                   hbad_c2
                   (Or.inr ⟨w1, by dsimp only [Sch2, Sch1]; rw [update_of_ne hgx_ne_w1.symm, update_self]; exact mem_insert_self c1 _, Or.inl hw1_nB⟩))
     rcases hnot_both_f3 with hga_nf3 | hgb_nf3
     . exact hsolve_2a ga gb hgab hD1_eq hga_1 hga_2 hga_G hga_nB hga_nf3 hgb_12 hgb_nB
     ·
       by_cases hgb_both : c1 ∈ Sch gb /\ c2 ∈ Sch gb
       . have hgb_G : gb ∈ Good4 := (hG4_iff gb (mem_filter.mp hgb_D1).1).mpr (by
           have hr2 : 2 <= rem gb := by
             have := card_le_card (insert_subset hgb_both.1 (singleton_subset_iff.mpr hgb_both.2))
             rw [card_pair h12, hSc gb] at this; exact this
           have := hrem_le3 gb
           by_cases h3 : rem gb = 3; exact Or.inl h3; exact Or.inr (Or.inl ⟨by omega, hgb_Al⟩))
         exact hsolve_2a gb ga hgab.symm (by rw [hD1_eq]; ext u; simp [or_comm])
           hgb_both.1 hgb_both.2 hgb_G hgb_nB hgb_nf3 (Or.inl hga_1) hga_nB
       ·
         have hsolve_2b : ∀ ca cb : Fin 4, ca ≠ cb -> ({ca, cb} : Finset (Fin 4)) = {c1, c2} ->
             ca ∈ Sch gb -> cb ∉ Sch gb -> False := fun ca cb hab hset hgb_ca hgb_ncb => by
           have hca12 : ca = c1 \/ ca = c2 := by have : ca ∈ ({c1, c2} : Finset (Fin 4)) := hset ▸ mem_insert_self _ _; simpa using this
           have hcb12 : cb = c1 \/ cb = c2 := by have : cb ∈ ({c1, c2} : Finset (Fin 4)) := hset ▸ mem_insert_of_mem (mem_singleton_self _); simpa using this
           have hga_ca : ca ∈ Sch ga := by rcases hca12 with rfl | rfl; exact hga_1; exact hga_2
           have hga_cb : cb ∈ Sch ga := by rcases hcb12 with rfl | rfl; exact hga_1; exact hga_2
           have hca_4 : (f ca).card = 4 := by rcases hca12 with rfl | rfl; exact hc1_4; exact hc2_4
           have hcb_4 : (f cb).card = 4 := by rcases hcb12 with rfl | rfl; exact hc1_4; exact hc2_4
           have hca4 : ca ≠ c4 := by rcases hca12 with rfl | rfl; exact h14; exact h24
           have hcb4 : cb ≠ c4 := by rcases hcb12 with rfl | rfl; exact h14; exact h24
           have hcb3 : cb ≠ c3 := by rcases hcb12 with rfl | rfl; exact h13; exact h23
           by_cases hgb_G : gb ∈ Good4
           . have hWa_ge2 : 2 <= (f ca \ B3).card := by
               have hsub : ({ga, gb} : Finset (Fin 13)) ⊆ f ca \ B3 :=
                 insert_subset (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hga_ca⟩, hga_nB⟩)
                   (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hgb_ca⟩, hgb_nB⟩))
               have := card_le_card hsub; rw [card_pair hgab] at this; exact this
             by_cases hmeet : (f ca ∩ f c3).Nonempty
             . exact hwin_move1 ca cb hab hset gb hgb_ca hgb_G (Or.inr hgb_ncb) hgb_nB hgb_nf3 hWa_ge2 hmeet
             . rw [not_nonempty_iff_eq_empty] at hmeet
               have hWa4 : (f ca \ B3).card = 4 := by
                 have h0 : (f ca ∩ B3).card = 0 := by rw [hB3_eq_f3, hmeet, card_empty]
                 have := card_sdiff_add_card_inter (f ca) B3; omega
               have hWa_nD1_ge2 : 2 <= ((f ca \ B3) \ D1).card := by
                 have h1 : ((f ca \ B3) ∩ D1).card <= 2 := (card_le_card inter_subset_right).trans (le_of_eq hD1_2)
                 have := card_sdiff_add_card_inter (f ca \ B3) D1; omega
               have hv0_nca : ca ∉ Sch v0 := fun h => notMem_empty v0 (hmeet ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, hv0_3⟩)
               have hv0_nfca : ca ∉ forb4' v0 := by rw [hv0_f4, mem_singleton]; exact hca4
               by_cases hfree3 : ∃ w ∈ (f ca \ B3) \ D1, c3 ∉ forb4' w
               . obtain ⟨w, hw, hwnf3⟩ := hfree3
                 have hwW : w ∈ (W1 ∪ W2) \ D1 := mem_sdiff.mpr ⟨by rcases hca12 with rfl | rfl; exact mem_union_left _ (mem_sdiff.mp hw).1; exact mem_union_right _ (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩
                 exact hwin_swap2 ca hca12 v0 w hv0_3 hv0_nca hv0_nfca (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hw).1).1).2
                   (mem_sdiff.mp (mem_sdiff.mp hw).1).2 (hWnD1_props w hwW).2.1 hwnf3
               . push Not at hfree3
                 have hWa_nD1_eq2 : ((f ca \ B3) \ D1).card = 2 := by
                   have hsub : (f ca \ B3) \ D1 ⊆ (W1 ∪ W2) \ D1 := fun u hu =>
                     mem_sdiff.mpr ⟨by rcases hca12 with rfl | rfl; exact mem_union_left _ (mem_sdiff.mp hu).1; exact mem_union_right _ (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩
                   have := (card_le_card hsub).trans hWnD1_le2; omega
                 have hWb_nD1_0 : ((f cb \ B3) \ D1).card = 0 := by
                   rcases hca12 with rfl | rfl <;> rcases hcb12 with rfl | rfl
                   . exact absurd rfl hab
                   . change (W1 \ D1).card = 2 at hWa_nD1_eq2; change (W2 \ D1).card = 0; omega
                   . change (W2 \ D1).card = 2 at hWa_nD1_eq2; change (W1 \ D1).card = 0; omega
                   . exact absurd rfl hab
                 have hWb_le1 : (f cb \ B3).card <= 1 := by
                   have hsub : f cb \ B3 ⊆ {ga} := fun u hu => by
                     by_cases huD : u ∈ D1
                     . rw [hD1_eq] at huD
                       rcases mem_insert.mp huD with rfl | h2
                       . exact mem_singleton_self _
                       . exact absurd (mem_filter.mp (mem_sdiff.mp hu).1).2 (mem_singleton.mp h2 ▸ hgb_ncb)
                     . exfalso; exact notMem_empty u (card_eq_zero.mp hWb_nD1_0 ▸ mem_sdiff.mpr ⟨hu, huD⟩)
                   exact (card_le_card hsub).trans (by rw [card_singleton])
                 have hf3_sub_cb : f c3 ⊆ f cb := by
                   have h3 : 3 <= (f cb ∩ f c3).card := by
                     have := card_sdiff_add_card_inter (f cb) B3
                     have hBi : (f cb ∩ B3).card = (f cb ∩ f c3).card := by rw [hB3_eq_f3]
                     omega
                   have heq := eq_of_subset_of_card_le inter_subset_right (by rw [hc3_3]; exact h3)
                   rw [← heq]; exact inter_subset_left
                 obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < ((f ca \ B3) \ D1).card)
                 have hw1W : w1 ∈ (W1 ∪ W2) \ D1 := mem_sdiff.mpr ⟨by rcases hca12 with rfl | rfl; exact mem_union_left _ (mem_sdiff.mp hw1).1; exact mem_union_right _ (mem_sdiff.mp hw1).1, (mem_sdiff.mp hw1).2⟩
                 have hw1_ca : ca ∈ Sch w1 := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hw1).1).1).2
                 have hw1_ncb : cb ∉ Sch w1 := fun hcb => by
                   have := card_le_card (insert_subset hw1_ca (singleton_subset_iff.mpr hcb))
                   rw [card_pair hab, hSc w1, (hWnD1_props w1 hw1W).1] at this; omega
                 have hw1_nfcb : cb ∉ forb4' w1 := fun hfcb => by
                   have hsub : ({cb, c3, c4} : Finset (Fin 4)) ⊆ forb4' w1 := by
                     intro c hc; simp only [mem_insert, mem_singleton] at hc
                     rcases hc with rfl | rfl | rfl; exact hfcb; exact hfree3 w1 hw1; exact (hWnD1_props w1 hw1W).2.2.1
                   have hc := (card_le_card hsub).trans (hforb_le2 w1 (hact_of w1 ca hw1_ca).1)
                   rw [card_insert_of_notMem (by simp [hcb3, hcb4]), card_pair h34] at hc; omega
                 exact hwin_3move ca cb hab hset v0 w1 ga gb ga hv0_3 (mem_filter.mp (hf3_sub_cb hv0_3)).2 hv0_nca hv0_nfca
                   hw1_ca hw1_ncb hw1_nfcb (mem_sdiff.mp (mem_sdiff.mp hw1).1).2
                   hga_ca hga_nB (fun h : ga = w1 => (mem_sdiff.mp hw1).2 (h ▸ hga_D1)) hgab
                   hgb_ca hgb_G (Or.inr hgb_ncb) hgb_nB hgb_nf3 (fun h : gb = w1 => (mem_sdiff.mp hw1).2 (h.symm ▸ hgb_D1))
                   hga_cb hga_G (fun h : ga = v0 => hga_nB (h ▸ hf3_subB3 hv0_3))
           ·
             have hgb_r1 : rem gb = 1 := by
               have hr1 := (hact_of gb ca hgb_ca).2
               have hle3 := hrem_le3 gb
               by_contra hne
               exact hgb_G ((hG4_iff gb (mem_filter.mp hgb_D1).1).mpr (by
                 by_cases h3 : rem gb = 3; exact Or.inl h3; exact Or.inr (Or.inl ⟨by omega, hgb_Al⟩)))
             have hgb_n4 : c4 ∉ Sch gb := fun h4 => by
               have := card_le_card (insert_subset hgb_ca (singleton_subset_iff.mpr h4))
               rw [card_pair hca4, hSc gb, hgb_r1] at this; omega
             have hgb_f4 : c4 ∈ forb4' gb := by
               by_contra hnf4
               have hm := move1_props hSc hSd hgb_ca hgb_n4 hnf4
               have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f ca).card; omega); have := hE_min _ hm.1 hm.2.1; omega
             have hWD_le3 : (W1 ∩ D1).card + (W2 ∩ D1).card <= 3 := by
               have h1 : (W1 ∩ D1).card <= 2 := (card_le_card inter_subset_right).trans (le_of_eq hD1_2)
               have h2 : (W2 ∩ D1).card <= 2 := (card_le_card inter_subset_right).trans (le_of_eq hD1_2)
               have hcb_le1 : ((f cb \ B3) ∩ D1).card <= 1 := by
                 have hsub : (f cb \ B3) ∩ D1 ⊆ {ga} := fun u hu => by
                   have huD := (mem_inter.mp hu).2; rw [hD1_eq] at huD
                   rcases mem_insert.mp huD with rfl | h2
                   . exact mem_singleton_self _
                   . exact absurd (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hu).1).1).2 (mem_singleton.mp h2 ▸ hgb_ncb)
                 exact (card_le_card hsub).trans (by rw [card_singleton])
               rcases hcb12 with rfl | rfl
               . change (W1 ∩ D1).card <= 1 at hcb_le1; omega
               . change (W2 ∩ D1).card <= 1 at hcb_le1; omega
             have hUnD1_ge2 : 2 <= ((W1 ∪ W2) \ D1).card := by
               have s1 := card_sdiff_add_card_inter W1 D1; have s2 := card_sdiff_add_card_inter W2 D1; omega
             have hsub : insert gb (f c3 ∪ ((W1 ∪ W2) \ D1)) ⊆ act ∩ S4 c4 := fun u hu => by
               rcases mem_insert.mp hu with hu_eq | hrest
               . rw [hu_eq]; exact mem_inter.mpr ⟨(mem_filter.mp hgb_D1).1, (hforb_iff gb c4).mp hgb_f4⟩
               . rcases mem_union.mp hrest with h3 | hw
                 . exact mem_inter.mpr ⟨hB3_sub (hf3_subB3 h3), (hforb_iff u c4).mp (hfree4 u h3)⟩
                 . have hu_act : u ∈ act := by
                     rcases mem_union.mp (mem_sdiff.mp hw).1 with h1 | h2
                     . exact (hact_of u c1 (mem_filter.mp (mem_sdiff.mp h1).1).2).1
                     . exact (hact_of u c2 (mem_filter.mp (mem_sdiff.mp h2).1).2).1
                   exact mem_inter.mpr ⟨hu_act, (hforb_iff u c4).mp (hWnD1_props u hw).2.2.1⟩
             have hgb_ni : gb ∉ f c3 ∪ ((W1 ∪ W2) \ D1) := fun h => by
               rcases mem_union.mp h with h3 | hw
               . exact hgb_nB (hf3_subB3 h3)
               . exact (mem_sdiff.mp hw).2 hgb_D1
             have hdj : Disjoint (f c3) ((W1 ∪ W2) \ D1) := disjoint_left.mpr fun u h3 hw => by
               rcases mem_union.mp (mem_sdiff.mp hw).1 with h1 | h2
               . exact (mem_sdiff.mp h1).2 (hf3_subB3 h3)
               . exact (mem_sdiff.mp h2).2 (hf3_subB3 h3)
             have hc6 := (card_le_card hsub).trans (hS4_le5 c4)
             rw [card_insert_of_notMem hgb_ni, card_union_of_disjoint hdj, hc3_3] at hc6; omega
         rcases hgb_12 with h1 | h2
         . exact hsolve_2b c1 c2 h12 rfl h1 (fun h2 => hgb_both ⟨h1, h2⟩)
         . exact hsolve_2b c2 c1 h12.symm (by ext c; simp [or_comm]) h2 (fun h1 => hgb_both ⟨h1, h2⟩)

private lemma win_b3drop_of_lexG
   {tight2 A_last B3 Good4 Good4_always : Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)}
   {S4 : Fin 4 -> Finset (Fin 13)} {forb4' : Fin 13 -> Finset (Fin 4)}
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hg_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
     lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch <=
       lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch')
   (hnot_perm : ¬ permOk tight2 A_last N3 S4 Sch)
   (hC4_ok : C4_ok B3 Good4 Good4_always N3 S4 Sch)
   (hbad0 : (univ.filter fun c : Fin 4 =>
     (univ.filter fun v => c ∈ Sch v).card = 4 /\
     (univ.filter fun v => c ∈ Sch v) ∩ Good4 = ∅).card = 0)
   (Sch' : Fin 13 -> Finset (Fin 4))
   (hSc' : ∀ v, (Sch' v).card = rem v) (hSd' : ∀ v, Disjoint (Sch' v) (forb4' v))
   (hE' : (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2))
   (hC4_ok' : C4_ok B3 Good4 Good4_always N3 S4 Sch')
   (hbad0' : (univ.filter fun c : Fin 4 =>
     (univ.filter fun v => c ∈ Sch' v).card = 4 /\
     (univ.filter fun v => c ∈ Sch' v) ∩ Good4 = ∅).card = 0)
   (hdrop : (univ.filter fun c : Fin 4 =>
     (univ.filter fun v => c ∈ Sch' v).card = 3 /\
     (univ.filter fun v => c ∈ Sch' v) ⊆ B3).card <
     (univ.filter fun c : Fin 4 =>
     (univ.filter fun v => c ∈ Sch v).card = 3 /\
     (univ.filter fun v => c ∈ Sch v) ⊆ B3).card) :
   False := by
 have hle := hg_min Sch' hSc' hSd' hE'
 dsimp only [lexG] at hle
 rw [if_neg hnot_perm, if_pos hC4_ok, hbad0, if_pos hC4_ok', hbad0'] at hle
 by_cases hp' : permOk tight2 A_last N3 S4 Sch'
 . rw [if_pos hp'] at hle; omega
 . rw [if_neg hp'] at hle; omega
private lemma win_perm_of_lexG
   {tight2 A_last B3 Good4 Good4_always : Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)}
   {S4 : Fin 4 -> Finset (Fin 13)} {forb4' : Fin 13 -> Finset (Fin 4)}
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hg_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
     lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch <=
       lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch')
   (hnot_perm : ¬ permOk tight2 A_last N3 S4 Sch)
   (Sch' : Fin 13 -> Finset (Fin 4))
   (hSc' : ∀ v, (Sch' v).card = rem v) (hSd' : ∀ v, Disjoint (Sch' v) (forb4' v))
   (hE' : (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2))
   (hp' : permOk tight2 A_last N3 S4 Sch') : False := by
 have hle := hg_min Sch' hSc' hSd' hE'
 dsimp only [lexG] at hle; rw [if_neg hnot_perm, if_pos hp'] at hle
 have h1' : (univ.filter fun c : Fin 4 =>
     (univ.filter fun v => c ∈ Sch' v).card = 4 /\
     (univ.filter fun v => c ∈ Sch' v) ∩ Good4 = ∅).card <= 4 :=
   (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
 have h2' : (univ.filter fun c : Fin 4 =>
     (univ.filter fun v => c ∈ Sch' v).card = 3 /\
     (univ.filter fun v => c ∈ Sch' v) ⊆ B3).card <= 4 :=
   (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
 split_ifs at hle <;> omega
private lemma C4_ok_of_single4
   {B3 Good4 Good4_always : Finset (Fin 13)}
   {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   {Sch' : Fin 13 -> Finset (Fin 4)}
   (c0 : Fin 4)
   (hother : ∀ c : Fin 4, c ≠ c0 -> (univ.filter fun v => c ∈ Sch' v).card ≠ 4)
   (hG : ((univ.filter fun v => c0 ∈ Sch' v) ∩ Good4).Nonempty) :
   C4_ok B3 Good4 Good4_always N3 S4 Sch' /\
   (univ.filter fun c : Fin 4 =>
     (univ.filter fun v => c ∈ Sch' v).card = 4 /\
     (univ.filter fun v => c ∈ Sch' v) ∩ Good4 = ∅).card = 0 := by
 obtain ⟨c_oth, _, _, h0o, _, _, _, _, _, _⟩ := exists_other3_fin4 c0
 constructor
 . refine ⟨c0, c_oth, h0o, fun c hc4 => ?_, fun _ => hG, fun hc4 => absurd hc4 (hother c_oth h0o.symm)⟩
   by_contra hne; push Not at hne; exact hother c hne.1 hc4
 . rw [card_eq_zero, eq_empty_iff_forall_notMem]
   intro c hc
   have h4 := (mem_filter.mp hc).2.1; have he := (mem_filter.mp hc).2.2
   have hcc : c = c0 := by by_contra hne; exact hother c hne h4
   subst hcc; obtain ⟨g, hg⟩ := hG; exact notMem_empty g (he ▸ hg)
private lemma cycle3_fin4_props {rem : Fin 13 -> ℕ} {forb : Fin 13 -> Finset (Fin 4)}
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb v))
   {v1 v2 v3 : Fin 13} (hv12 : v1 ≠ v2) (hv13 : v1 ≠ v3) (hv23 : v2 ≠ v3)
   {ca cb cc : Fin 4} (hab : ca ≠ cb) (hac : ca ≠ cc) (hbc : cb ≠ cc)
   (h1a : ca ∈ Sch v1) (h1nb : cb ∉ Sch v1) (h1nfb : cb ∉ forb v1)
   (h2b : cb ∈ Sch v2) (h2nc : cc ∉ Sch v2) (h2nfc : cc ∉ forb v2)
   (h3c : cc ∈ Sch v3) (h3na : ca ∉ Sch v3) (h3nfa : ca ∉ forb v3) :
   let S1 := update Sch v1 (insert cb ((Sch v1).erase ca))
   let S2 := update S1 v2 (insert cc ((S1 v2).erase cb))
   let S3 := update S2 v3 (insert ca ((S2 v3).erase cc))
   (∀ u, (S3 u).card = rem u) /\
   (∀ u, Disjoint (S3 u) (forb u)) /\
   (∀ c : Fin 4, univ.filter (fun u => c ∈ S3 u) =
     if c = ca then insert v3 ((univ.filter fun u => ca ∈ Sch u).erase v1)
     else if c = cb then insert v1 ((univ.filter fun u => cb ∈ Sch u).erase v2)
     else if c = cc then insert v2 ((univ.filter fun u => cc ∈ Sch u).erase v3)
     else univ.filter fun u => c ∈ Sch u) /\
   (∀ c : Fin 4, (univ.filter fun u => c ∈ S3 u).card =
     (univ.filter fun u => c ∈ Sch u).card) /\
   (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ S3 v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) := by
 have hm1 := move1_props hSc hSd h1a h1nb h1nfb
 let S1 := update Sch v1 (insert cb ((Sch v1).erase ca))
 have hS1_v2 : S1 v2 = Sch v2 := update_of_ne hv12.symm _ _
 have hm2 := move1_props hm1.1 hm1.2.1 (by change cb ∈ S1 v2; rw [hS1_v2]; exact h2b)
   (by change cc ∉ S1 v2; rw [hS1_v2]; exact h2nc) h2nfc
 let S2 := update S1 v2 (insert cc ((S1 v2).erase cb))
 have hS2_v3 : S2 v3 = Sch v3 := by dsimp only [S2, S1]; rw [update_of_ne hv23.symm, update_of_ne hv13.symm]
 have hm3 := move1_props hm2.1 hm2.2.1 (by change cc ∈ S2 v3; rw [hS2_v3]; exact h3c)
   (by change ca ∉ S2 v3; rw [hS2_v3]; exact h3na) h3nfa
 let S3 := update S2 v3 (insert ca ((S2 v3).erase cc))
 have hfib : ∀ c : Fin 4, univ.filter (fun u => c ∈ S3 u) =
     if c = ca then insert v3 ((univ.filter fun u => ca ∈ Sch u).erase v1)
     else if c = cb then insert v1 ((univ.filter fun u => cb ∈ Sch u).erase v2)
     else if c = cc then insert v2 ((univ.filter fun u => cc ∈ Sch u).erase v3)
     else univ.filter fun u => c ∈ Sch u := fun c => by
   ext u
   simp only [mem_filter, mem_univ, true_and]
   by_cases hca : c = ca
   . subst hca; rw [if_pos rfl]
     simp only [mem_insert, mem_erase, mem_filter, mem_univ, true_and, S3, S2, S1]
     by_cases hu3 : u = v3
     . subst hu3; rw [update_self]; simp
     . rw [update_of_ne hu3]
       by_cases hu2 : u = v2
       . subst hu2; rw [update_self, update_of_ne hv12.symm]
         simp [hac, hab, hv12.symm, hu3]
       . rw [update_of_ne hu2]
         by_cases hu1 : u = v1
         . subst hu1; rw [update_self]; simp [hab, hu3]
         . rw [update_of_ne hu1]; simp [hu1, hu3]
   . rw [if_neg hca]
     by_cases hcb : c = cb
     . subst hcb; rw [if_pos rfl]
       simp only [mem_insert, mem_erase, mem_filter, mem_univ, true_and, S3, S2, S1]
       by_cases hu3 : u = v3
       . subst hu3; rw [update_self, update_of_ne hv23.symm, update_of_ne hv13.symm]
         simp [hab.symm, hbc, hv13.symm, hv23.symm]
       . rw [update_of_ne hu3]
         by_cases hu2 : u = v2
         . subst hu2; rw [update_self]; simp [hbc, hv12.symm]
         . rw [update_of_ne hu2]
           by_cases hu1 : u = v1
           . subst hu1; rw [update_self]; simp
           . rw [update_of_ne hu1]; simp [hu1, hu2]
     . rw [if_neg hcb]
       by_cases hcc : c = cc
       . subst hcc; rw [if_pos rfl]
         simp only [mem_insert, mem_erase, mem_filter, mem_univ, true_and, S3, S2, S1]
         by_cases hu3 : u = v3
         . subst hu3; rw [update_self]; simp [hac.symm, hv23.symm]
         . rw [update_of_ne hu3]
           by_cases hu2 : u = v2
           . subst hu2; rw [update_self]; simp
           . rw [update_of_ne hu2]
             by_cases hu1 : u = v1
             . subst hu1; rw [update_self]; simp [hbc.symm, hac.symm, hu2, hu3]
             . rw [update_of_ne hu1]; simp [hu2, hu3]
       . rw [if_neg hcc]
         simp only [S3, S2, S1]
         by_cases hu3 : u = v3
         . subst hu3; rw [update_self, update_of_ne hv23.symm, update_of_ne hv13.symm]; simp [hca, hcc]
         . rw [update_of_ne hu3]
           by_cases hu2 : u = v2
           . subst hu2; rw [update_self, update_of_ne hv12.symm]; simp [hcb, hcc]
           . rw [update_of_ne hu2]
             by_cases hu1 : u = v1
             . subst hu1; rw [update_self]; simp [hca, hcb]
             . rw [update_of_ne hu1]; simp
 have hload : ∀ c : Fin 4, (univ.filter fun u => c ∈ S3 u).card =
     (univ.filter fun u => c ∈ Sch u).card := fun c => by
   rw [hfib c]
   by_cases hca : c = ca
   . subst hca; rw [if_pos rfl]
     have hni : v3 ∉ (univ.filter fun u => c ∈ Sch u).erase v1 := fun h => h3na (mem_filter.mp (mem_erase.mp h).2).2
     have hm : v1 ∈ univ.filter fun u => c ∈ Sch u := mem_filter.mpr ⟨mem_univ _, h1a⟩
     rw [card_insert_of_notMem hni, card_erase_of_mem hm]
     have := card_pos.mpr ⟨v1, hm⟩; omega
   . rw [if_neg hca]
     by_cases hcb : c = cb
     . subst hcb; rw [if_pos rfl]
       have hni : v1 ∉ (univ.filter fun u => c ∈ Sch u).erase v2 := fun h => h1nb (mem_filter.mp (mem_erase.mp h).2).2
       have hm : v2 ∈ univ.filter fun u => c ∈ Sch u := mem_filter.mpr ⟨mem_univ _, h2b⟩
       rw [card_insert_of_notMem hni, card_erase_of_mem hm]
       have := card_pos.mpr ⟨v2, hm⟩; omega
     . rw [if_neg hcb]
       by_cases hcc : c = cc
       . subst hcc; rw [if_pos rfl]
         have hni : v2 ∉ (univ.filter fun u => c ∈ Sch u).erase v3 := fun h => h2nc (mem_filter.mp (mem_erase.mp h).2).2
         have hm : v3 ∈ univ.filter fun u => c ∈ Sch u := mem_filter.mpr ⟨mem_univ _, h3c⟩
         rw [card_insert_of_notMem hni, card_erase_of_mem hm]
         have := card_pos.mpr ⟨v3, hm⟩; omega
       . rw [if_neg hcc]
 have hE : (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ S3 v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) := by
   exact sum_congr rfl fun c _ => by rw [hload c]
 exact ⟨hm3.1, hm3.2.1, hfib, hload, hE⟩
private lemma tier3_c4_eq1_bad2
   {act Vstar OutStar tight2 A_last B3 Good4 Good4_always : Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)}
   {S4 : Fin 4 -> Finset (Fin 13)} {forb4' : Fin 13 -> Finset (Fin 4)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_le4 : B3.card <= 4)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_sum8 : ∑ v ∈ B3, rem v <= 8)
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hG4_iff : ∀ v ∈ act, v ∈ Good4 ↔ rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4a_iff : ∀ v ∈ act, v ∈ Good4_always ↔ (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4_S4_unique : ∀ v ∈ Good4, ∀ c1 c2 : Fin 4, c1 ≠ c2 -> v ∈ S4 c1 -> v ∉ S4 c2)
   (hG4_rem2_B3 : ∀ v ∈ act, v ∉ Good4 -> rem v <= 2 /\ (rem v = 2 -> v ∉ A_last /\ v ∈ B3))
   (hB3_rem3_forb : ∀ v ∈ B3, rem v = 3 -> forb4' v = ∅)
   (hforb_iff : ∀ v c, c ∈ forb4' v ↔ v ∈ S4 c)
   (hS12_le3 : ∀ i j : Fin 4, i ≠ j -> (S4 i ∩ S4 j ∩ act).card <= 3)
   (hrem_le3 : ∀ v, rem v <= 3)
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   (Sch : Fin 13 -> Finset (Fin 4))
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   (hE_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) <= (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2))
   (hg_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
     lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch <=
       lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch')
   (hnot_perm : ¬ permOk tight2 A_last N3 S4 Sch)
   (hC4_ok : C4_ok B3 Good4 Good4_always N3 S4 Sch)
   (hbad0 : (univ.filter fun c : Fin 4 =>
     (univ.filter fun v => c ∈ Sch v).card = 4 /\
     (univ.filter fun v => c ∈ Sch v) ∩ Good4 = ∅).card = 0)
   (c1 c2 c3 c4 : Fin 4)
   (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h14 : c1 ≠ c4) (h23 : c2 ≠ c3) (h24 : c2 ≠ c4) (h34 : c3 ≠ c4)
   (hu4 : (univ : Finset (Fin 4)) = {c1, c2, c3, c4})
   (hc1_4 : (univ.filter fun v => c1 ∈ Sch v).card = 4)
   (hc2_3 : (univ.filter fun v => c2 ∈ Sch v).card = 3)
   (hc3_3 : (univ.filter fun v => c3 ∈ Sch v).card = 3)
   (hc4_le3 : (univ.filter fun v => c4 ∈ Sch v).card <= 3)
   (hf2_B : (univ.filter fun v => c2 ∈ Sch v) ⊆ B3)
   (hf3_B : (univ.filter fun v => c3 ∈ Sch v) ⊆ B3)
   (hdj24 : Disjoint (univ.filter fun v => c2 ∈ Sch v) (univ.filter fun v => c4 ∈ Sch v))
   (hdj34 : Disjoint (univ.filter fun v => c3 ∈ Sch v) (univ.filter fun v => c4 ∈ Sch v))
   (hg1_ex : ((univ.filter fun v => c1 ∈ Sch v) ∩ Good4).Nonempty) :
   False := by
 let f : Fin 4 -> Finset (Fin 13) := fun c => univ.filter fun v => c ∈ Sch v
 change (f c1).card = 4 at hc1_4; change (f c2).card = 3 at hc2_3; change (f c3).card = 3 at hc3_3
 change (f c4).card <= 3 at hc4_le3; change f c2 ⊆ B3 at hf2_B; change f c3 ⊆ B3 at hf3_B
 change Disjoint (f c2) (f c4) at hdj24; change Disjoint (f c3) (f c4) at hdj34
 change (f c1 ∩ Good4).Nonempty at hg1_ex
 have hact_of : ∀ v c, c ∈ Sch v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
   have hr : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨c, hc⟩
   exact ⟨hSch_act v hr, hr⟩
 have hW1_ge2 : 2 <= (f c1 \ B3).card := by
   have hsum : (f c1 ∩ B3).card + (f c2).card + (f c3).card <= ∑ v ∈ B3, rem v := by
     have e1 : (f c1 ∩ B3).card = ∑ v ∈ B3, (if c1 ∈ Sch v then 1 else 0) := by
       rw [← card_filter]; congr 1; ext v; simp [f, and_comm]
     have e2 : (f c2).card = ∑ v ∈ B3, (if c2 ∈ Sch v then 1 else 0) := by
       rw [← card_filter]; congr 1; ext v; simp only [mem_filter, f, mem_univ, true_and]
       exact ⟨fun h => ⟨hf2_B (mem_filter.mpr ⟨mem_univ _, h⟩), h⟩, fun h => h.2⟩
     have e3 : (f c3).card = ∑ v ∈ B3, (if c3 ∈ Sch v then 1 else 0) := by
       rw [← card_filter]; congr 1; ext v; simp only [mem_filter, f, mem_univ, true_and]
       exact ⟨fun h => ⟨hf3_B (mem_filter.mpr ⟨mem_univ _, h⟩), h⟩, fun h => h.2⟩
     rw [e1, e2, e3, ← sum_add_distrib, ← sum_add_distrib]
     refine sum_le_sum fun v _ => ?_
     have hsub : (({c1, c2, c3} : Finset (Fin 4)).filter fun c => c ∈ Sch v) ⊆ Sch v := fun c hc => (mem_filter.mp hc).2
     have hc := (card_le_card hsub).trans (le_of_eq (hSc v))
     have heq : (({c1, c2, c3} : Finset (Fin 4)).filter fun c => c ∈ Sch v).card =
         (if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0) + (if c3 ∈ Sch v then 1 else 0) := by
       rw [card_filter, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
     omega
   have := card_sdiff_add_card_inter (f c1) B3; omega
 have hM1 : ∀ cb : Fin 4, (cb = c2 \/ cb = c3) -> ∀ g : Fin 13,
     c1 ∈ Sch g -> g ∈ Good4 -> cb ∉ Sch g -> cb ∉ forb4' g -> False := fun cb hcb g hg1 hgG hgncb hgnfcb => by
   have h1cb : c1 ≠ cb := by rcases hcb with rfl | rfl; exact h12; exact h13
   have hcb3 : (f cb).card = 3 := by rcases hcb with rfl | rfl; exact hc2_3; exact hc3_3
   have hcbB : f cb ⊆ B3 := by rcases hcb with rfl | rfl; exact hf2_B; exact hf3_B
   have hm := move1_props hSc hSd hg1 hgncb hgnfcb
   let Sch' := update Sch g (insert cb ((Sch g).erase c1))
   have hoth : ∀ c : Fin 4, c ≠ cb -> (univ.filter fun v => c ∈ Sch' v).card ≠ 4 := fun c hnc => by
     rw [hm.2.2.2.1 c]
     by_cases hc1 : c = c1
     . rw [if_pos hc1]; change (f c1).card - 1 ≠ 4; omega
     . rw [if_neg hc1, if_neg hnc]
       have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
       simp only [mem_insert, mem_singleton] at this
       rcases this with heq | heq | heq | heq
       . exact absurd heq hc1
       . rw [heq]; change (f c2).card ≠ 4; omega
       . rw [heq]; change (f c3).card ≠ 4; omega
       . rw [heq]; change (f c4).card ≠ 4; omega
   have hG' : ((univ.filter fun v => cb ∈ Sch' v) ∩ Good4).Nonempty :=
     ⟨g, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp only [Sch']; rw [update_self]; exact mem_insert_self _ _⟩, hgG⟩⟩
   have hok' := C4_ok_of_single4 (B3 := B3) (Good4 := Good4) (Good4_always := Good4_always) (N3 := N3) (S4 := S4) cb hoth hG'
   have hsub : (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch' v).card = 3 /\
       (univ.filter fun v => c ∈ Sch' v) ⊆ B3) ⊆
       (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch v).card = 3 /\
       (univ.filter fun v => c ∈ Sch v) ⊆ B3).erase cb := fun c hc => by
     have h3' := (mem_filter.mp hc).2.1; have hB' := (mem_filter.mp hc).2.2
     have hncb : c ≠ cb := fun h => by
       rw [h, hm.2.2.2.1 cb, if_neg h1cb.symm, if_pos rfl] at h3'; change (f cb).card + 1 = 3 at h3'; omega
     have hnc1 : c ≠ c1 := fun h => by
       rw [h] at hB'
       obtain ⟨w, hw⟩ := card_pos.mp (by
         by_cases hgB : g ∈ B3
         . have : (f c1 \ B3).erase g = f c1 \ B3 := erase_eq_of_notMem (fun hm => (mem_sdiff.mp hm).2 hgB)
           rw [this]; omega
         . have hgm : g ∈ f c1 \ B3 := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hg1⟩, hgB⟩
           rw [card_erase_of_mem hgm]; omega :
         0 < ((f c1 \ B3).erase g).card)
       have hw' : w ∈ univ.filter fun v => c1 ∈ Sch' v := by
         rw [hm.2.2.1 c1, if_pos rfl]; exact mem_erase.mpr ⟨(mem_erase.mp hw).1, (mem_sdiff.mp (mem_erase.mp hw).2).1⟩
       exact (mem_sdiff.mp (mem_erase.mp hw).2).2 (hB' hw')
     refine mem_erase.mpr ⟨hncb, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
     . rw [hm.2.2.2.1 c, if_neg hnc1, if_neg hncb] at h3'; exact h3'
     . rw [hm.2.2.1 c, if_neg hnc1, if_neg hncb] at hB'; exact hB'
   have hcb_in : cb ∈ univ.filter fun c : Fin 4 =>
       (univ.filter fun v => c ∈ Sch v).card = 3 /\ (univ.filter fun v => c ∈ Sch v) ⊆ B3 :=
     mem_filter.mpr ⟨mem_univ _, hcb3, hcbB⟩
   have hlt : (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch' v).card = 3 /\
       (univ.filter fun v => c ∈ Sch' v) ⊆ B3).card <
       (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch v).card = 3 /\
       (univ.filter fun v => c ∈ Sch v) ⊆ B3).card := by
     have h1 := card_le_card hsub; rw [card_erase_of_mem hcb_in] at h1
     have h2 := card_pos.mpr ⟨cb, hcb_in⟩; omega
   exact win_b3drop_of_lexG hg_min hnot_perm hC4_ok hbad0 Sch' hm.1 hm.2.1
     (hm.2.2.2.2.1 (by change (f cb).card + 1 = (f c1).card; omega)) hok'.1 hok'.2 hlt
 have hG4_in23 : ∀ g ∈ f c1 ∩ Good4, c2 ∈ Sch g /\ c3 ∈ Sch g := fun g hg => by
   have hg1 := (mem_filter.mp (mem_inter.mp hg).1).2; have hgG := (mem_inter.mp hg).2
   constructor
   . by_contra hn2
     by_cases hf2 : c2 ∈ forb4' g
     . have hnf3 : c3 ∉ forb4' g := fun hf3 => hG4_S4_unique g hgG c2 c3 h23 ((hforb_iff g c2).mp hf2) ((hforb_iff g c3).mp hf3)
       by_cases h3 : c3 ∈ Sch g
       ·
         have hgB : g ∈ B3 := hf3_B (mem_filter.mpr ⟨mem_univ _, h3⟩)
         have hha := hact_of g c1 hg1
         have hBp := (hB3_iff g hha.1 hha.2).mp hgB
         have hr3 : rem g = 3 := by
           rcases (hG4_iff g hha.1).mp hgG with h | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
           . exact h
           . exact absurd hA hBp.1
           . exact absurd ⟨hV, ht⟩ hBp.2
         exact notMem_empty c2 (hB3_rem3_forb g hgB hr3 ▸ hf2)
       . exact hM1 c3 (Or.inr rfl) g hg1 hgG h3 hnf3
     . exact hM1 c2 (Or.inl rfl) g hg1 hgG hn2 hf2
   . by_contra hn3
     by_cases hf3 : c3 ∈ forb4' g
     . have hnf2 : c2 ∉ forb4' g := fun hf2 => hG4_S4_unique g hgG c2 c3 h23 ((hforb_iff g c2).mp hf2) ((hforb_iff g c3).mp hf3)
       by_cases h2 : c2 ∈ Sch g
       . have hgB : g ∈ B3 := hf2_B (mem_filter.mpr ⟨mem_univ _, h2⟩)
         have hha := hact_of g c1 hg1
         have hBp := (hB3_iff g hha.1 hha.2).mp hgB
         have hr3 : rem g = 3 := by
           rcases (hG4_iff g hha.1).mp hgG with h | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
           . exact h
           . exact absurd hA hBp.1
           . exact absurd ⟨hV, ht⟩ hBp.2
         exact notMem_empty c3 (hB3_rem3_forb g hgB hr3 ▸ hf3)
       . exact hM1 c2 (Or.inl rfl) g hg1 hgG h2 hnf2
     . exact hM1 c3 (Or.inr rfl) g hg1 hgG hn3 hf3
 obtain ⟨g1, hg1⟩ := hg1_ex
 have hg1_1 : c1 ∈ Sch g1 := (mem_filter.mp (mem_inter.mp hg1).1).2
 have hg1_G : g1 ∈ Good4 := (mem_inter.mp hg1).2
 have ⟨hg1_2, hg1_3⟩ := hG4_in23 g1 hg1
 have hg1_B : g1 ∈ B3 := hf2_B (mem_filter.mpr ⟨mem_univ _, hg1_2⟩)
 have hg1_r3 : rem g1 = 3 := by
   have hsub : ({c1, c2, c3} : Finset (Fin 4)) ⊆ Sch g1 := by
     intro c hc; simp only [mem_insert, mem_singleton] at hc
     rcases hc with rfl | rfl | rfl; exact hg1_1; exact hg1_2; exact hg1_3
   have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23, hSc g1] at hc
   have := hrem_le3 g1; omega
 have hg1_fb0 : forb4' g1 = ∅ := hB3_rem3_forb g1 hg1_B hg1_r3
 have hg1_n4 : c4 ∉ Sch g1 := fun h4 => disjoint_left.mp hdj24 (mem_filter.mpr ⟨mem_univ _, hg1_2⟩) (mem_filter.mpr ⟨mem_univ _, h4⟩)
 have hc4_3 : (f c4).card = 3 := by
   by_contra hne
   have hm := move1_props hSc hSd hg1_1 hg1_n4 (by rw [hg1_fb0]; exact notMem_empty c4)
   have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
 have hW4_ge2 : 2 <= (f c4 \ B3).card := by
   have h1 : (f c2 ∪ (f c4 ∩ B3)).card <= 4 := (card_le_card (union_subset hf2_B inter_subset_right)).trans hB3_le4
   rw [card_union_of_disjoint (hdj24.mono_right inter_subset_left), hc2_3] at h1
   have := card_sdiff_add_card_inter (f c4) B3; omega
 have hW4_in23 : ∀ u ∈ f c4 \ B3, c2 ∈ forb4' u /\ c3 ∈ forb4' u := fun u hu => by
   have hu4m := (mem_filter.mp (mem_sdiff.mp hu).1).2; have hunB := (mem_sdiff.mp hu).2
   have hM3_cb : ∀ cb co : Fin 4, ({cb, co} : Finset (Fin 4)) = {c2, c3} -> cb ≠ co -> cb ∈ forb4' u :=
     fun cb co hset hcbco => by
       by_contra hunfcb
       have ⟨h1cb, h1co, hcb4, hco4, hcb_3, hco_3, hg1_cb, hcbB, hcoB⟩ :
           c1 ≠ cb /\ c1 ≠ co /\ cb ≠ c4 /\ co ≠ c4 /\ (f cb).card = 3 /\ (f co).card = 3 /\ cb ∈ Sch g1 /\ f cb ⊆ B3 /\ f co ⊆ B3 := by
         have hb : cb = c2 \/ cb = c3 := by have : cb ∈ ({c2, c3} : Finset (Fin 4)) := hset ▸ mem_insert_self _ _; simpa using this
         have ho : co = c2 \/ co = c3 := by have : co ∈ ({c2, c3} : Finset (Fin 4)) := hset ▸ mem_insert_of_mem (mem_singleton_self _); simpa using this
         rcases hb with rfl | rfl <;> rcases ho with rfl | rfl
         . exact absurd rfl hcbco
         . exact ⟨h12, h13, h24, h34, hc2_3, hc3_3, hg1_2, hf2_B, hf3_B⟩
         . exact ⟨h13, h12, h34, h24, hc3_3, hc2_3, hg1_3, hf3_B, hf2_B⟩
         . exact absurd rfl hcbco
       have hg1u : g1 ≠ u := fun h => hunB (h ▸ hg1_B)
       have huncb : cb ∉ Sch u := fun h => hunB (hcbB (mem_filter.mpr ⟨mem_univ _, h⟩))
       have hsw := swap2_props hSc hSd hg1u hcb4 hg1_cb hg1_n4 (by rw [hg1_fb0]; exact notMem_empty c4) hu4m huncb hunfcb
       let Sch' := update (update Sch g1 (insert c4 ((Sch g1).erase cb))) u
         (insert cb ((update Sch g1 (insert c4 ((Sch g1).erase cb)) u).erase c4))
       obtain ⟨u', hu'⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < ((f c4 \ B3).erase u).card)
       obtain ⟨x, hx⟩ := card_pos.mp (by
         have h1 := card_union_add_card_inter (f co) ((f cb).erase g1)
         have h2 : (f co ∪ (f cb).erase g1).card <= 4 := (card_le_card (union_subset hcoB ((erase_subset g1 (f cb)).trans hcbB))).trans hB3_le4
         have hgm : g1 ∈ f cb := mem_filter.mpr ⟨mem_univ _, hg1_cb⟩
         rw [card_erase_of_mem hgm, hco_3, hcb_3] at h1; omega :
         0 < (f co ∩ (f cb).erase g1).card)
       have hx_ne_g1 : x ≠ g1 := (mem_erase.mp (mem_inter.mp hx).2).1
       have hx_ne_u : x ≠ u := fun h => hunB (h ▸ hcoB (mem_inter.mp hx).1)
       refine win_perm_of_lexG hg_min hnot_perm Sch' hsw.1 hsw.2.1 hsw.2.2.2.2
         (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hsw.1
           c1 co c4 cb h1co h14 h1cb hco4 hcbco.symm hcb4.symm
           (by rw [hsw.2.2.2.1 c1]; exact hc1_4)
           (by rw [hsw.2.2.2.1 co]; change (f co).card <= 3; omega)
           (by rw [hsw.2.2.2.1 c4]; change (f c4).card <= 3; omega)
           (by rw [hsw.2.2.2.1 cb]; change (f cb).card <= 3; omega)
           ⟨g1, by
             have hm : g1 ∈ univ.filter fun v => c1 ∈ Sch' v := by
               rw [hsw.2.2.1 c1, if_neg h1cb, if_neg h14]; exact mem_filter.mpr ⟨mem_univ _, hg1_1⟩
             exact (mem_filter.mp hm).2, hg1_G⟩
           (Or.inr ⟨x, by dsimp only [Sch']; rw [update_of_ne hx_ne_u, update_of_ne hx_ne_g1]; exact (mem_filter.mp (mem_inter.mp hx).1).2,
             Or.inr (Or.inr (Or.inr (by dsimp only [Sch']; rw [update_of_ne hx_ne_u, update_of_ne hx_ne_g1]; exact (mem_filter.mp (mem_erase.mp (mem_inter.mp hx).2).2).2)))⟩)
           (Or.inr ⟨u', by
             have hu'g : u' ≠ g1 := fun h => (mem_sdiff.mp (mem_erase.mp hu').2).2 (h ▸ hg1_B)
             dsimp only [Sch']; rw [update_of_ne (mem_erase.mp hu').1, update_of_ne hu'g]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hu').2).1).2,
             Or.inl (mem_sdiff.mp (mem_erase.mp hu').2).2⟩)
           (Or.inr ⟨u, by dsimp only [Sch']; rw [update_self]; exact mem_insert_self cb _, Or.inl hunB⟩))
   exact ⟨hM3_cb c2 c3 rfl h23, hM3_cb c3 c2 (by ext c; simp [or_comm]) h23.symm⟩
 have hW1_dj_W4 : Disjoint (f c1 \ B3) (f c4 \ B3) := disjoint_left.mpr fun w h1 h4 => by
   have hw1 := (mem_filter.mp (mem_sdiff.mp h1).1).2; have hwnB := (mem_sdiff.mp h1).2
   have hw4 := (mem_filter.mp (mem_sdiff.mp h4).1).2
   have hwnG : w ∉ Good4 := fun hG => hwnB (hf2_B (mem_filter.mpr ⟨mem_univ _, (hG4_in23 w (mem_inter.mpr ⟨(mem_sdiff.mp h1).1, hG⟩)).1⟩))
   have hr := (hG4_rem2_B3 w (hact_of w c1 hw1).1 hwnG)
   have hge2 : 2 <= rem w := by
     have := card_le_card (insert_subset hw1 (singleton_subset_iff.mpr hw4))
     rw [card_pair h14, hSc w] at this; exact this
   exact hwnB (hr.2 (by omega)).2
 obtain ⟨w1, hw1, hw1_free⟩ : ∃ w1 ∈ f c1 \ B3, c2 ∉ forb4' w1 \/ c3 ∉ forb4' w1 := by
   by_contra hall; push Not at hall
   have hsub : (f c1 \ B3) ∪ (f c4 \ B3) ⊆ S4 c2 ∩ S4 c3 ∩ act := fun u hu => by
     rcases mem_union.mp hu with h1 | h4
     . exact mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff u c2).mp (hall u h1).1, (hforb_iff u c3).mp (hall u h1).2⟩, (hact_of u c1 (mem_filter.mp (mem_sdiff.mp h1).1).2).1⟩
     . exact mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff u c2).mp (hW4_in23 u h4).1, (hforb_iff u c3).mp (hW4_in23 u h4).2⟩, (hact_of u c4 (mem_filter.mp (mem_sdiff.mp h4).1).2).1⟩
   have hc := (card_le_card hsub).trans (hS12_le3 c2 c3 h23)
   rw [card_union_of_disjoint hW1_dj_W4] at hc; omega
 have hfin : ∀ cb co : Fin 4, ({cb, co} : Finset (Fin 4)) = {c2, c3} -> cb ≠ co -> cb ∉ forb4' w1 -> False :=
   fun cb co hset hcbco hnfcb => by
     have ⟨h1cb, h1co, hcb4, hco4, hcb_3, hco_3, hg1_cb, hg1_co, hcbB⟩ :
         c1 ≠ cb /\ c1 ≠ co /\ cb ≠ c4 /\ co ≠ c4 /\ (f cb).card = 3 /\ (f co).card = 3 /\ cb ∈ Sch g1 /\ co ∈ Sch g1 /\ f cb ⊆ B3 := by
       have hb : cb = c2 \/ cb = c3 := by have : cb ∈ ({c2, c3} : Finset (Fin 4)) := hset ▸ mem_insert_self _ _; simpa using this
       have ho : co = c2 \/ co = c3 := by have : co ∈ ({c2, c3} : Finset (Fin 4)) := hset ▸ mem_insert_of_mem (mem_singleton_self _); simpa using this
       rcases hb with rfl | rfl <;> rcases ho with rfl | rfl
       . exact absurd rfl hcbco
       . exact ⟨h12, h13, h24, h34, hc2_3, hc3_3, hg1_2, hg1_3, hf2_B⟩
       . exact ⟨h13, h12, h34, h24, hc3_3, hc2_3, hg1_3, hg1_2, hf3_B⟩
       . exact absurd rfl hcbco
     have hw1_1 := (mem_filter.mp (mem_sdiff.mp hw1).1).2; have hw1_nB := (mem_sdiff.mp hw1).2
     have hw1_ncb : cb ∉ Sch w1 := fun h => hw1_nB (hcbB (mem_filter.mpr ⟨mem_univ _, h⟩))
     have hm := move1_props hSc hSd hw1_1 hw1_ncb hnfcb
     let Sch' := update Sch w1 (insert cb ((Sch w1).erase c1))
     obtain ⟨w2, hw2⟩ := card_pos.mp (by rw [card_erase_of_mem hw1]; omega : 0 < ((f c1 \ B3).erase w1).card)
     obtain ⟨u4, hu4m⟩ := card_pos.mp (by omega : 0 < (f c4 \ B3).card)
     have hg1_ne_w1 : g1 ≠ w1 := fun h => hw1_nB (h ▸ hg1_B)
     have hu4_ne_w1 : u4 ≠ w1 := fun h => disjoint_left.mp hW1_dj_W4 hw1 (h ▸ hu4m)
     refine win_perm_of_lexG hg_min hnot_perm Sch' hm.1 hm.2.1 (hm.2.2.2.2.1 (by change (f cb).card + 1 = (f c1).card; omega))
       (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hm.1
         cb c4 co c1 hcb4 hcbco h1cb.symm hco4.symm h14.symm h1co.symm
         (by rw [hm.2.2.2.1 cb, if_neg h1cb.symm, if_pos rfl]; change (f cb).card + 1 = 4; omega)
         (by rw [hm.2.2.2.1 c4, if_neg h14.symm, if_neg hcb4.symm]; change (f c4).card <= 3; omega)
         (by rw [hm.2.2.2.1 co, if_neg h1co.symm, if_neg hcbco.symm]; change (f co).card <= 3; omega)
         (by rw [hm.2.2.2.1 c1, if_pos rfl]; change (f c1).card - 1 <= 3; omega)
         ⟨g1, by dsimp only [Sch']; rw [update_of_ne hg1_ne_w1]; exact hg1_cb, hg1_G⟩
         (Or.inr ⟨u4, by dsimp only [Sch']; rw [update_of_ne hu4_ne_w1]; exact (mem_filter.mp (mem_sdiff.mp hu4m).1).2, Or.inl (mem_sdiff.mp hu4m).2⟩)
         (Or.inr ⟨g1, by dsimp only [Sch']; rw [update_of_ne hg1_ne_w1]; exact hg1_co,
           Or.inr (Or.inr (by dsimp only [Sch']; rw [update_of_ne hg1_ne_w1]; exact hg1_1))⟩)
         (Or.inr ⟨w2, by dsimp only [Sch']; rw [update_of_ne (mem_erase.mp hw2).1]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hw2).2).1).2,
           Or.inl (mem_sdiff.mp (mem_erase.mp hw2).2).2⟩))
 rcases hw1_free with h2 | h3
 . exact hfin c2 c3 rfl h23 h2
 . exact hfin c3 c2 (by ext c; simp [or_comm]) h23.symm h3
private lemma tier3_eq1_win_M4
   {act Vstar OutStar tight2 A_last B3 Good4 Good4_always : Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)}
   {S4 : Fin 4 -> Finset (Fin 13)} {forb4' : Fin 13 -> Finset (Fin 4)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hG4_iff : ∀ v ∈ act, v ∈ Good4 ↔ rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4a_iff : ∀ v ∈ act, v ∈ Good4_always ↔ (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   {Sch : Fin 13 -> Finset (Fin 4)} (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   (hg_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
     lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch <=
       lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch')
   (hnot_perm : ¬ permOk tight2 A_last N3 S4 Sch)
   (c1 c2 cj co : Fin 4)
   (h12 : c1 ≠ c2) (h1j : c1 ≠ cj) (h1o : c1 ≠ co) (h2j : c2 ≠ cj) (h2o : c2 ≠ co) (hjo : cj ≠ co)
   (hc1_4 : (univ.filter fun u => c1 ∈ Sch u).card = 4)
   (hc2_3 : (univ.filter fun u => c2 ∈ Sch u).card = 3)
   (hcj_3 : (univ.filter fun u => cj ∈ Sch u).card = 3)
   (hco_le3 : (univ.filter fun u => co ∈ Sch u).card <= 3)
   (hco_good : (univ.filter fun u => co ∈ Sch u).card <= 2 \/
     ∃ u, co ∈ Sch u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 co).card))
   (v : Fin 13) (hv1 : c1 ∈ Sch v) (hvnj : cj ∉ Sch v) (hvnfj : cj ∉ forb4' v)
   (hjG : ((univ.filter fun u => cj ∈ Sch u) ∩ Good4).Nonempty \/ v ∈ Good4)
   (hv_keep_meet : ∃ v' ∈ (univ.filter fun u => c1 ∈ Sch u) ∩ (univ.filter fun u => c2 ∈ Sch u), v' ≠ v)
   (hv_keep_nB : ∃ w ∈ (univ.filter fun u => c1 ∈ Sch u) \ B3, w ≠ v) :
   False := by
 have hm := move1_props hSc hSd hv1 hvnj hvnfj
 let Sch' := update Sch v (insert cj ((Sch v).erase c1))
 obtain ⟨v', hv', hv'ne⟩ := hv_keep_meet
 obtain ⟨w, hw, hwne⟩ := hv_keep_nB
 have hco_good' : (univ.filter fun u => co ∈ Sch' u).card <= 2 \/
     ∃ u, co ∈ Sch' u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 co).card \/ c2 ∈ Sch' u \/ c1 ∈ Sch' u) := by
   rcases hco_good with hle2 | ⟨u, huo, huok⟩
   . exact Or.inl (by rw [hm.2.2.2.1 co, if_neg h1o.symm, if_neg hjo.symm]; exact hle2)
   . refine Or.inr ⟨u, ?_, ?_⟩
     . have : u ∈ univ.filter fun x => co ∈ Sch' x := by
         rw [hm.2.2.1 co, if_neg h1o.symm, if_neg hjo.symm]; exact mem_filter.mpr ⟨mem_univ _, huo⟩
       exact (mem_filter.mp this).2
     . rcases huok with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
 have hg0' : ∃ g, cj ∈ Sch' g /\ g ∈ Good4 := by
   rcases hjG with ⟨g, hg⟩ | hvG
   . refine ⟨g, ?_, (mem_inter.mp hg).2⟩
     have : g ∈ univ.filter fun x => cj ∈ Sch' x := by
       rw [hm.2.2.1 cj, if_neg h1j.symm, if_pos rfl]; exact mem_insert_of_mem (mem_inter.mp hg).1
     exact (mem_filter.mp this).2
   . exact ⟨v, by dsimp only [Sch']; rw [update_self]; exact mem_insert_self _ _, hvG⟩
 refine win_perm_of_lexG hg_min hnot_perm Sch' hm.1 hm.2.1 (hm.2.2.2.2.1 (by omega))
   (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hm.1
     cj co c2 c1 hjo h2j.symm h1j.symm h2o.symm h1o.symm h12.symm
     (by rw [hm.2.2.2.1 cj, if_neg h1j.symm, if_pos rfl]; omega)
     (by rw [hm.2.2.2.1 co, if_neg h1o.symm, if_neg hjo.symm]; exact hco_le3)
     (by rw [hm.2.2.2.1 c2, if_neg h12.symm, if_neg h2j]; omega)
     (by rw [hm.2.2.2.1 c1, if_pos rfl]; omega)
     hg0' hco_good'
     (Or.inr ⟨v', by dsimp only [Sch']; rw [update_of_ne hv'ne]; exact (mem_filter.mp (mem_inter.mp hv').2).2,
       Or.inr (Or.inr (by dsimp only [Sch']; rw [update_of_ne hv'ne]; exact (mem_filter.mp (mem_inter.mp hv').1).2))⟩)
     (Or.inr ⟨w, by dsimp only [Sch']; rw [update_of_ne hwne]; exact (mem_filter.mp (mem_sdiff.mp hw).1).2, Or.inl (mem_sdiff.mp hw).2⟩))
private lemma tier3_c4_eq1_bad1_case1
   {act Vstar OutStar tight2 A_big A_last t5 B3 Good4 Good4_always : Finset (Fin 13)}
   {d3 rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)}
   {S4 : Fin 4 -> Finset (Fin 13)} {forb4' : Fin 13 -> Finset (Fin 4)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hsum20 : ∑ v ∈ act, (6 - 2 * d3 v) <= 20)
   (hd3_act : ∀ v ∈ act, d3 v <= 2)
   (hAbig_sub : A_big ⊆ act) (hAbig_d1 : ∀ v ∈ A_big, d3 v <= 1)
   (hAbig_ge2_of_G4_rem3 : ∀ g1 g2 : Fin 13, g1 ≠ g2 -> g1 ∈ Good4 -> g2 ∈ Good4 ->
     rem g1 = 3 -> rem g2 = 3 -> ∀ c : Fin 4, g1 ∈ S4 c -> g2 ∈ S4 c -> g1 ∉ A_big /\ g2 ∉ A_big /\ 2 <= A_big.card)
   (hAl_d1 : ∀ v ∈ act \ t5, d3 v <= 1 -> v ∈ A_last)
   (hB3_sub : B3 ⊆ act) (hB3_djA : Disjoint B3 A_last)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hG4_iff : ∀ v ∈ act, v ∈ Good4 ↔ rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4a_iff : ∀ v ∈ act, v ∈ Good4_always ↔ (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4_d3_le1 : ∀ v ∈ Good4, d3 v <= 1)
   (hG4_S4_unique : ∀ v ∈ Good4, ∀ c1 c2 : Fin 4, c1 ≠ c2 -> v ∈ S4 c1 -> v ∉ S4 c2)
   (hG4_rem2_B3 : ∀ v ∈ act, v ∉ Good4 -> rem v <= 2 /\ (rem v = 2 -> v ∉ A_last /\ v ∈ B3))
   (hB3_rem3_forb : ∀ v ∈ B3, rem v = 3 -> forb4' v = ∅)
   (ht5_d1_forb : ∀ v ∈ act, d3 v = 1 -> v ∈ t5 -> forb4' v = ∅)
   (ht5_d3_pos : ∀ v ∈ t5, 1 <= d3 v)
   (ht5_D1_le1 : (t5.filter fun v => d3 v <= 1).card <= 1)
   (hD1_B3_rem2 : ∀ v ∈ B3, d3 v <= 1 -> 2 <= rem v)
   (hforb_iff : ∀ v c, c ∈ forb4' v ↔ v ∈ S4 c)
   (hforb_le2 : ∀ v ∈ act, (forb4' v).card <= 2)
   (hrem_le3 : ∀ v, rem v <= 3)
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   (Sch : Fin 13 -> Finset (Fin 4))
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   (hE_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) <= (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2))
   (hg_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
     lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch <=
       lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch')
   (hnot_perm : ¬ permOk tight2 A_last N3 S4 Sch)
   (hC4_ok : C4_ok B3 Good4 Good4_always N3 S4 Sch)
   (hbad0 : (univ.filter fun c : Fin 4 =>
     (univ.filter fun v => c ∈ Sch v).card = 4 /\
     (univ.filter fun v => c ∈ Sch v) ∩ Good4 = ∅).card = 0)
   (c1 c2 c3 c4 : Fin 4)
   (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h14 : c1 ≠ c4) (h23 : c2 ≠ c3) (h24 : c2 ≠ c4) (h34 : c3 ≠ c4)
   (hu4 : (univ : Finset (Fin 4)) = {c1, c2, c3, c4})
   (hc1_4 : (univ.filter fun v => c1 ∈ Sch v).card = 4)
   (hc2_3 : (univ.filter fun v => c2 ∈ Sch v).card = 3)
   (hc3_3 : (univ.filter fun v => c3 ∈ Sch v).card = 3)
   (hc4_le3 : (univ.filter fun v => c4 ∈ Sch v).card <= 3)
   (hf2_B : (univ.filter fun v => c2 ∈ Sch v) ⊆ B3)
   (hdj23 : Disjoint (univ.filter fun v => c2 ∈ Sch v) (univ.filter fun v => c3 ∈ Sch v))
   (hdj24 : Disjoint (univ.filter fun v => c2 ∈ Sch v) (univ.filter fun v => c4 ∈ Sch v))
   (hc4_good : (univ.filter fun u => c4 ∈ Sch u).card <= 2 \/
     ∃ u, c4 ∈ Sch u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 c4).card))
   (hc3_good : (univ.filter fun u => c3 ∈ Sch u).card <= 2 \/
     ∃ u, c3 ∈ Sch u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 c3).card))
   (hW1_ge2 : 2 <= ((univ.filter fun v => c1 ∈ Sch v) \ B3).card)
   (h12_ne : ((univ.filter fun v => c1 ∈ Sch v) ∩ (univ.filter fun v => c2 ∈ Sch v)).Nonempty)
   (hg1_ex : ((univ.filter fun v => c1 ∈ Sch v) ∩ Good4).Nonempty)
   (v0 : Fin 13) (hv0_2 : c2 ∈ Sch v0) (hv0_nf3 : c3 ∉ forb4' v0) :
   False := by
 let f : Fin 4 -> Finset (Fin 13) := fun c => univ.filter fun v => c ∈ Sch v
 change (f c1).card = 4 at hc1_4; change (f c2).card = 3 at hc2_3; change (f c3).card = 3 at hc3_3
 change (f c4).card <= 3 at hc4_le3; change f c2 ⊆ B3 at hf2_B
 change Disjoint (f c2) (f c3) at hdj23; change Disjoint (f c2) (f c4) at hdj24
 change 2 <= (f c1 \ B3).card at hW1_ge2; change (f c1 ∩ f c2).Nonempty at h12_ne
 change (f c1 ∩ Good4).Nonempty at hg1_ex
 have hact_of : ∀ v c, c ∈ Sch v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
   have hr : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨c, hc⟩
   exact ⟨hSch_act v hr, hr⟩
 have hf2_nG : ∀ v ∈ f c2, v ∉ Good4 := fun v hv hG => by
   have hvB := hf2_B hv; have hva := hact_of v c2 (mem_filter.mp hv).2
   have hBp := (hB3_iff v hva.1 hva.2).mp hvB
   have hsub : Sch v ⊆ {c1, c2} := fun c hc => by
     have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
     simp only [mem_insert, mem_singleton] at this ⊢
     rcases this with rfl | rfl | rfl | rfl
     . exact Or.inl rfl
     . exact Or.inr rfl
     . exact absurd (mem_filter.mpr ⟨mem_univ v, hc⟩) (disjoint_left.mp hdj23 hv)
     . exact absurd (mem_filter.mpr ⟨mem_univ v, hc⟩) (disjoint_left.mp hdj24 hv)
   have hr2 : rem v <= 2 := by have := card_le_card hsub; rw [card_pair h12, hSc v] at this; exact this
   rcases (hG4_iff v hva.1).mp hG with h3 | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
   . omega
   . exact hBp.1 hA
   . exact hBp.2 ⟨hV, ht⟩
 have hG4_f2 : ∀ g ∈ f c1 ∩ Good4, c2 ∈ forb4' g := fun g hg => by
   by_contra hnf2
   have hg1 := (mem_filter.mp (mem_inter.mp hg).1).2; have hgG := (mem_inter.mp hg).2
   have hgn2 : c2 ∉ Sch g := fun h2 => hf2_nG g (mem_filter.mpr ⟨mem_univ _, h2⟩) hgG
   have hm := move1_props hSc hSd hg1 hgn2 hnf2
   let Sch' := update Sch g (insert c2 ((Sch g).erase c1))
   have hoth : ∀ c : Fin 4, c ≠ c2 -> (univ.filter fun v => c ∈ Sch' v).card ≠ 4 := fun c hnc => by
     rw [hm.2.2.2.1 c]
     by_cases hc1 : c = c1
     . rw [if_pos hc1]; change (f c1).card - 1 ≠ 4; omega
     . rw [if_neg hc1, if_neg hnc]
       have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
       simp only [mem_insert, mem_singleton] at this
       rcases this with heq | heq | heq | heq
       . exact absurd heq hc1
       . exact absurd heq hnc
       . rw [heq]; change (f c3).card ≠ 4; omega
       . rw [heq]; change (f c4).card ≠ 4; omega
   have hG' : ((univ.filter fun v => c2 ∈ Sch' v) ∩ Good4).Nonempty :=
     ⟨g, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp only [Sch']; rw [update_self]; exact mem_insert_self _ _⟩, hgG⟩⟩
   have hok' := C4_ok_of_single4 (B3 := B3) (Good4 := Good4) (Good4_always := Good4_always) (N3 := N3) (S4 := S4) c2 hoth hG'
   have hsub : (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch' v).card = 3 /\
       (univ.filter fun v => c ∈ Sch' v) ⊆ B3) ⊆
       (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch v).card = 3 /\
       (univ.filter fun v => c ∈ Sch v) ⊆ B3).erase c2 := fun c hc => by
     have h3' := (mem_filter.mp hc).2.1; have hB' := (mem_filter.mp hc).2.2
     have hnc2 : c ≠ c2 := fun h => by
       rw [h, hm.2.2.2.1 c2, if_neg h12.symm, if_pos rfl] at h3'; change (f c2).card + 1 = 3 at h3'; omega
     have hnc1 : c ≠ c1 := fun h => by
       rw [h] at hB'
       obtain ⟨w, hw⟩ := card_pos.mp (by
         by_cases hgB : g ∈ B3
         . have : (f c1 \ B3).erase g = f c1 \ B3 := erase_eq_of_notMem (fun hm => (mem_sdiff.mp hm).2 hgB)
           rw [this]; omega
         . have hgm : g ∈ f c1 \ B3 := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hg1⟩, hgB⟩
           rw [card_erase_of_mem hgm]; omega : 0 < ((f c1 \ B3).erase g).card)
       have hw' : w ∈ univ.filter fun v => c1 ∈ Sch' v := by
         rw [hm.2.2.1 c1, if_pos rfl]; exact mem_erase.mpr ⟨(mem_erase.mp hw).1, (mem_sdiff.mp (mem_erase.mp hw).2).1⟩
       exact (mem_sdiff.mp (mem_erase.mp hw).2).2 (hB' hw')
     refine mem_erase.mpr ⟨hnc2, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
     . rw [hm.2.2.2.1 c, if_neg hnc1, if_neg hnc2] at h3'; exact h3'
     . rw [hm.2.2.1 c, if_neg hnc1, if_neg hnc2] at hB'; exact hB'
   have hc2_in : c2 ∈ univ.filter fun c : Fin 4 =>
       (univ.filter fun v => c ∈ Sch v).card = 3 /\ (univ.filter fun v => c ∈ Sch v) ⊆ B3 :=
     mem_filter.mpr ⟨mem_univ _, hc2_3, hf2_B⟩
   have hlt : (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch' v).card = 3 /\
       (univ.filter fun v => c ∈ Sch' v) ⊆ B3).card <
       (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch v).card = 3 /\
       (univ.filter fun v => c ∈ Sch v) ⊆ B3).card := by
     have h1 := card_le_card hsub; rw [card_erase_of_mem hc2_in] at h1
     have h2 := card_pos.mpr ⟨c2, hc2_in⟩; omega
   exact win_b3drop_of_lexG hg_min hnot_perm hC4_ok hbad0 Sch' hm.1 hm.2.1
     (hm.2.2.2.2.1 (by change (f c2).card + 1 = (f c1).card; omega)) hok'.1 hok'.2 hlt
 have hM10 : ∀ cj co : Fin 4, ({cj, co} : Finset (Fin 4)) = {c3, c4} -> cj ≠ co -> (f cj).card = 3 ->
     ∀ w ∈ f c1 \ B3, (w ∈ Good4 \/ (f cj ∩ Good4).Nonempty) -> cj ∉ Sch w -> cj ∉ forb4' w -> False :=
   fun cj co hset hjco hcj_3' w hw hGok hwnj hwnfj => by
     have ⟨h1j, h1o, h2j, h2o, hco_le3', hco_g'⟩ :
         c1 ≠ cj /\ c1 ≠ co /\ c2 ≠ cj /\ c2 ≠ co /\ (f co).card <= 3 /\
         ((f co).card <= 2 \/ ∃ u, co ∈ Sch u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 co).card)) := by
       have hj : cj = c3 \/ cj = c4 := by have : cj ∈ ({c3, c4} : Finset (Fin 4)) := hset ▸ mem_insert_self _ _; simpa using this
       have ho : co = c3 \/ co = c4 := by have : co ∈ ({c3, c4} : Finset (Fin 4)) := hset ▸ mem_insert_of_mem (mem_singleton_self _); simpa using this
       rcases hj with rfl | rfl <;> rcases ho with rfl | rfl
       . exact absurd rfl hjco
       . exact ⟨h13, h14, h23, h24, hc4_le3, hc4_good⟩
       . exact ⟨h14, h13, h24, h23, by omega, hc3_good⟩
       . exact absurd rfl hjco
     obtain ⟨v1, hv1⟩ := h12_ne
     obtain ⟨w2, hw2⟩ := card_pos.mp (by rw [card_erase_of_mem hw]; omega : 0 < ((f c1 \ B3).erase w).card)
     exact tier3_eq1_win_M4 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hSc hSd
       hg_min hnot_perm c1 c2 cj co h12 h1j h1o h2j h2o hjco hc1_4 hc2_3 hcj_3' hco_le3' hco_g'
       w (mem_filter.mp (mem_sdiff.mp hw).1).2 hwnj hwnfj (hGok.symm)
       ⟨v1, hv1, fun h => (mem_sdiff.mp hw).2 (hf2_B (h ▸ (mem_inter.mp hv1).2))⟩
       ⟨w2, (mem_erase.mp hw2).2, (mem_erase.mp hw2).1⟩
 have hG4_props : ∀ g ∈ f c1 ∩ Good4, g ∉ B3 /\ c2 ∈ forb4' g /\ c3 ∈ Sch g /\ c4 ∈ Sch g /\ rem g = 3 := fun g hg => by
   have hg1 := (mem_filter.mp (mem_inter.mp hg).1).2; have hgG := (mem_inter.mp hg).2
   have hgf2 := hG4_f2 g hg
   have hgnB : g ∉ B3 := fun hgB => by
     have hva := hact_of g c1 hg1; have hBp := (hB3_iff g hva.1 hva.2).mp hgB
     have hr3 : rem g = 3 := by
       rcases (hG4_iff g hva.1).mp hgG with h | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
       . exact h
       . exact absurd hA hBp.1
       . exact absurd ⟨hV, ht⟩ hBp.2
     exact notMem_empty c2 (hB3_rem3_forb g hgB hr3 ▸ hgf2)
   have hgnf3 : c3 ∉ forb4' g := fun hf3 => hG4_S4_unique g hgG c2 c3 h23 ((hforb_iff g c2).mp hgf2) ((hforb_iff g c3).mp hf3)
   have hgnf4 : c4 ∉ forb4' g := fun hf4 => hG4_S4_unique g hgG c2 c4 h24 ((hforb_iff g c2).mp hgf2) ((hforb_iff g c4).mp hf4)
   have hg3 : c3 ∈ Sch g := by
     by_contra hn3
     exact hM10 c3 c4 rfl h34 hc3_3 g (mem_sdiff.mpr ⟨(mem_inter.mp hg).1, hgnB⟩) (Or.inl hgG) hn3 hgnf3
   have hg4 : c4 ∈ Sch g := by
     by_contra hn4
     by_cases hc43 : (f c4).card = 3
     . exact hM10 c4 c3 (by ext c; simp [or_comm]) h34.symm hc43 g (mem_sdiff.mpr ⟨(mem_inter.mp hg).1, hgnB⟩) (Or.inl hgG) hn4 hgnf4
     . have hm := move1_props hSc hSd hg1 hn4 hgnf4
       have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
   have hr3 : rem g = 3 := by
     have hsub : ({c1, c3, c4} : Finset (Fin 4)) ⊆ Sch g := by
       intro c hc; simp only [mem_insert, mem_singleton] at hc
       rcases hc with rfl | rfl | rfl; exact hg1; exact hg3; exact hg4
     have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [h13, h14]), card_pair h34, hSc g] at hc
     have := hrem_le3 g; omega
   exact ⟨hgnB, hgf2, hg3, hg4, hr3⟩
 obtain ⟨g1, hg1⟩ := hg1_ex
 have hg1p := hG4_props g1 hg1
 have h3G : (f c3 ∩ Good4).Nonempty := ⟨g1, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hg1p.2.2.1⟩, (mem_inter.mp hg1).2⟩⟩
 have h4G : (f c4 ∩ Good4).Nonempty := ⟨g1, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hg1p.2.2.2.1⟩, (mem_inter.mp hg1).2⟩⟩
 by_cases hex_nG : ((f c1 \ B3) \ Good4).Nonempty
 . obtain ⟨w, hw⟩ := hex_nG
   have hw1 := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hw).1).1).2
   have hwnB := (mem_sdiff.mp (mem_sdiff.mp hw).1).2
   have hwnG := (mem_sdiff.mp hw).2
   have hwr1 : rem w = 1 := by
     have hva := hact_of w c1 hw1; have hr := hG4_rem2_B3 w hva.1 hwnG
     by_contra hne; exact hwnB (hr.2 (by omega)).2
   have hwn2 : c2 ∉ Sch w := fun h2 => hwnB (hf2_B (mem_filter.mpr ⟨mem_univ _, h2⟩))
   have hwn3 : c3 ∉ Sch w := fun h3 => by
     have := card_le_card (insert_subset hw1 (singleton_subset_iff.mpr h3)); rw [card_pair h13, hSc w, hwr1] at this; omega
   have hwn4 : c4 ∉ Sch w := fun h4 => by
     have := card_le_card (insert_subset hw1 (singleton_subset_iff.mpr h4)); rw [card_pair h14, hSc w, hwr1] at this; omega
   have hwf3 : c3 ∈ forb4' w := by
     by_contra hnf3; exact hM10 c3 c4 rfl h34 hc3_3 w (mem_sdiff.mp hw).1 (Or.inr h3G) hwn3 hnf3
   have hwf4 : c4 ∈ forb4' w := by
     by_contra hnf4
     by_cases hc43 : (f c4).card = 3
     . exact hM10 c4 c3 (by ext c; simp [or_comm]) h34.symm hc43 w (mem_sdiff.mp hw).1 (Or.inr h4G) hwn4 hnf4
     . have hm := move1_props hSc hSd hw1 hwn4 hnf4
       have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
   have hwnf2 : c2 ∉ forb4' w := fun hf2 => by
     have hsub : ({c2, c3, c4} : Finset (Fin 4)) ⊆ forb4' w := by
       intro c hc; simp only [mem_insert, mem_singleton] at hc
       rcases hc with rfl | rfl | rfl; exact hf2; exact hwf3; exact hwf4
     have hc := (card_le_card hsub).trans (hforb_le2 w (hact_of w c1 hw1).1)
     rw [card_insert_of_notMem (by simp [h23, h24]), card_pair h34] at hc; omega
   have hwv0 : w ≠ v0 := fun h => hwnB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
   have hv0_n3 : c3 ∉ Sch v0 := fun h3 => disjoint_left.mp hdj23 (mem_filter.mpr ⟨mem_univ _, hv0_2⟩) (mem_filter.mpr ⟨mem_univ _, h3⟩)
   have hch := chain2_props hSc hSd hwv0 h12 h13 h23 hw1 hwn2 hwnf2 hv0_2 hv0_n3 hv0_nf3
   let Sch' := update (update Sch w (insert c2 ((Sch w).erase c1))) v0
     (insert c3 ((update Sch w (insert c2 ((Sch w).erase c1)) v0).erase c2))
   obtain ⟨w2, hw2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_sdiff.mp hw).1]; omega : 0 < ((f c1 \ B3).erase w).card)
   have hw2v0 : w2 ≠ v0 := fun h => (mem_sdiff.mp (mem_erase.mp hw2).2).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
   have hg1_ne_w : g1 ≠ w := fun h => hwnG (h ▸ (mem_inter.mp hg1).2)
   have hg1_ne_v0 : g1 ≠ v0 := fun h => hg1p.1 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
   have hco_good' : (univ.filter fun u => c4 ∈ Sch' u).card <= 2 \/
       ∃ u, c4 ∈ Sch' u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 c4).card \/ c2 ∈ Sch' u \/ c1 ∈ Sch' u) := by
     rcases hc4_good with hle2 | ⟨u, hu4m, huok⟩
     . exact Or.inl (by rw [hch.2.2.2.1 c4, if_neg h14.symm, if_neg h34.symm]; exact hle2)
     . refine Or.inr ⟨u, ?_, ?_⟩
       . have : u ∈ univ.filter fun x => c4 ∈ Sch' x := by
           rw [hch.2.2.1 c4, if_neg h14.symm, if_neg h24.symm, if_neg h34.symm]; exact mem_filter.mpr ⟨mem_univ _, hu4m⟩
         exact (mem_filter.mp this).2
       . rcases huok with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
   refine win_perm_of_lexG hg_min hnot_perm Sch' hch.1 hch.2.1 (hch.2.2.2.2 (by change (f c3).card + 1 = (f c1).card; omega))
     (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hch.1
       c3 c4 c2 c1 h34 h23.symm h13.symm h24.symm h14.symm h12.symm
       (by rw [hch.2.2.2.1 c3, if_neg h13.symm, if_pos rfl]; change (f c3).card + 1 = 4; omega)
       (by rw [hch.2.2.2.1 c4, if_neg h14.symm, if_neg h34.symm]; exact hc4_le3)
       (by rw [hch.2.2.2.1 c2, if_neg h12.symm, if_neg h23]; change (f c2).card <= 3; omega)
       (by rw [hch.2.2.2.1 c1, if_pos rfl]; change (f c1).card - 1 <= 3; omega)
       ⟨g1, by dsimp only [Sch']; rw [update_of_ne hg1_ne_v0, update_of_ne hg1_ne_w]; exact hg1p.2.2.1, (mem_inter.mp hg1).2⟩
       hco_good'
       (Or.inr ⟨w, by dsimp only [Sch']; rw [update_of_ne hwv0, update_self]; exact mem_insert_self _ _, Or.inl hwnB⟩)
       (Or.inr ⟨w2, by dsimp only [Sch']; rw [update_of_ne hw2v0, update_of_ne (mem_erase.mp hw2).1]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hw2).2).1).2,
         Or.inl (mem_sdiff.mp (mem_erase.mp hw2).2).2⟩))
 ·
   rw [not_nonempty_iff_eq_empty] at hex_nG
   have hW1_subG : f c1 \ B3 ⊆ Good4 := fun u hu => by
     by_contra hnG; exact notMem_empty u (hex_nG ▸ mem_sdiff.mpr ⟨hu, hnG⟩)
   obtain ⟨ga, hga, gb, hgb, hgab⟩ := one_lt_card.mp (by omega : 1 < (f c1 \ B3).card)
   have hga_G : ga ∈ Good4 := hW1_subG hga; have hgb_G : gb ∈ Good4 := hW1_subG hgb
   have hgap := hG4_props ga (mem_inter.mpr ⟨(mem_sdiff.mp hga).1, hga_G⟩)
   have hgbp := hG4_props gb (mem_inter.mpr ⟨(mem_sdiff.mp hgb).1, hgb_G⟩)
   have hAb := hAbig_ge2_of_G4_rem3 ga gb hgab hga_G hgb_G hgap.2.2.2.2 hgbp.2.2.2.2 c2
     ((hforb_iff ga c2).mp hgap.2.1) ((hforb_iff gb c2).mp hgbp.2.1)
   let D1 := act.filter fun v => d3 v <= 1
   have hD1_ub : D1.card + act.card <= 10 := by
     have hsp := sum_filter_add_sum_filter_not act (fun v => d3 v <= 1) (fun v => 6 - 2 * d3 v)
     have h1 : 4 * D1.card <= ∑ v ∈ D1, (6 - 2 * d3 v) := by
       calc 4 * D1.card = ∑ _v ∈ D1, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
         _ <= _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
     have h2 : 2 * (act.filter fun v => ¬ d3 v <= 1).card <= ∑ v ∈ act.filter (fun v => ¬ d3 v <= 1), (6 - 2 * d3 v) := by
       calc 2 * (act.filter fun v => ¬ d3 v <= 1).card = ∑ _v ∈ act.filter (fun v => ¬ d3 v <= 1), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
         _ <= _ := sum_le_sum fun v hv => by have := hd3_act v (mem_filter.mp hv).1; omega
     have hc := card_filter_add_card_filter_not (s := act) (p := fun v => d3 v <= 1)
     change D1.card + (act.filter fun v => ¬ d3 v <= 1).card = act.card at hc
     change ∑ v ∈ D1, (6 - 2 * d3 v) + ∑ v ∈ act.filter (fun v => ¬ d3 v <= 1), (6 - 2 * d3 v) = ∑ v ∈ act, (6 - 2 * d3 v) at hsp
     omega
   have hAb_subD1 : A_big ⊆ D1 := fun v hv => mem_filter.mpr ⟨hAbig_sub hv, hAbig_d1 v hv⟩
   have hga_D1 : ga ∈ D1 := mem_filter.mpr ⟨(hact_of ga c1 (mem_filter.mp (mem_sdiff.mp hga).1).2).1, hG4_d3_le1 ga hga_G⟩
   have hgb_D1 : gb ∈ D1 := mem_filter.mpr ⟨(hact_of gb c1 (mem_filter.mp (mem_sdiff.mp hgb).1).2).1, hG4_d3_le1 gb hgb_G⟩
   have hD1_ge4 : 4 <= D1.card := by
     have hsub : insert ga (insert gb A_big) ⊆ D1 := insert_subset hga_D1 (insert_subset hgb_D1 hAb_subD1)
     have hc := card_le_card hsub
     rw [card_insert_of_notMem (by simp [hgab, hAb.1]), card_insert_of_notMem hAb.2.1] at hc; omega
   have hD1_f2_sub : D1 ∩ f c2 ⊆ t5.filter fun v => d3 v <= 1 := fun v hv => by
     have hvD := (mem_inter.mp hv).1; have hv2 := (mem_inter.mp hv).2
     have hvt : v ∈ t5 := by
       by_contra hnt
       exact disjoint_left.mp hB3_djA (hf2_B hv2) (hAl_d1 v (mem_sdiff.mpr ⟨(mem_filter.mp hvD).1, hnt⟩) (mem_filter.mp hvD).2)
     exact mem_filter.mpr ⟨hvt, (mem_filter.mp hvD).2⟩
   have hD1_f2_le1 : (D1 ∩ f c2).card <= 1 := (card_le_card hD1_f2_sub).trans ht5_D1_le1
   have hD1_f2_eq1 : (D1 ∩ f c2).card = 1 /\ D1.card = 4 /\ act.card = 6 := by
     have hf2_act : f c2 ⊆ act := hf2_B.trans hB3_sub
     have hu := card_union_add_card_inter D1 (f c2)
     have hle : (D1 ∪ f c2).card <= act.card := card_le_card (union_subset (filter_subset _ _) hf2_act)
     omega
   obtain ⟨vt, hvt_eq⟩ := card_eq_one.mp hD1_f2_eq1.1
   have hvt_m := hvt_eq ▸ mem_singleton_self vt
   have hvt_D1 : vt ∈ D1 := (mem_inter.mp hvt_m).1
   have hvt_2 : vt ∈ f c2 := (mem_inter.mp hvt_m).2
   have hvt_t5 : vt ∈ t5 := (mem_filter.mp (hD1_f2_sub hvt_m)).1
   have hvt_d1 : d3 vt = 1 := by have := ht5_d3_pos vt hvt_t5; have := (mem_filter.mp hvt_D1).2; omega
   have hvt_fb0 : forb4' vt = ∅ := ht5_d1_forb vt (mem_filter.mp hvt_D1).1 hvt_d1 hvt_t5
   have hvt_1 : c1 ∈ Sch vt := by
     have hr2 : 2 <= rem vt := hD1_B3_rem2 vt (hf2_B hvt_2) (mem_filter.mp hvt_D1).2
     by_contra hn1
     have hsub : Sch vt ⊆ {c2} := fun c hc => by
       have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
       simp only [mem_insert, mem_singleton] at this ⊢
       rcases this with rfl | rfl | rfl | rfl
       . exact absurd hc hn1
       . rfl
       . exact absurd (mem_filter.mpr ⟨mem_univ vt, hc⟩) (disjoint_left.mp hdj23 hvt_2)
       . exact absurd (mem_filter.mpr ⟨mem_univ vt, hc⟩) (disjoint_left.mp hdj24 hvt_2)
     have := card_le_card hsub; rw [card_singleton, hSc vt] at this; omega
   have hact_eq : act = D1 ∪ f c2 := (eq_of_subset_of_card_le (union_subset (filter_subset _ _) (hf2_B.trans hB3_sub))
     (by have h1 := card_union_add_card_inter D1 (f c2); change (D1 ∪ f c2).card + (D1 ∩ f c2).card = D1.card + (f c2).card at h1; change act.card <= (D1 ∪ f c2).card; omega)).symm
   have hact_sdiff3 : (act \ f c2).card = 3 := by
     rw [card_sdiff_of_subset (hf2_B.trans hB3_sub), hD1_f2_eq1.2.2, hc2_3]
   have hga_nf2 : ga ∉ f c2 := fun h => hgap.1 (hf2_B h)
   have hgb_nf2 : gb ∉ f c2 := fun h => hgbp.1 (hf2_B h)
   have hsub_ab : ({ga, gb} : Finset (Fin 13)) ⊆ act \ f c2 :=
     insert_subset (mem_sdiff.mpr ⟨(mem_filter.mp hga_D1).1, hga_nf2⟩)
       (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_filter.mp hgb_D1).1, hgb_nf2⟩))
   obtain ⟨u, hu_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hsub_ab, hact_sdiff3, card_pair hgab] : ((act \ f c2) \ {ga, gb}).card = 1)
   have hu_m := hu_eq ▸ mem_singleton_self u
   have hu_act : u ∈ act := (mem_sdiff.mp (mem_sdiff.mp hu_m).1).1
   have hu_nf2 : u ∉ f c2 := (mem_sdiff.mp (mem_sdiff.mp hu_m).1).2
   have hu_ne_a : u ≠ ga := fun h => (mem_sdiff.mp hu_m).2 (h ▸ mem_insert_self _ _)
   have hu_ne_b : u ≠ gb := fun h => (mem_sdiff.mp hu_m).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
   have hu_D1 : u ∈ D1 := by
     have := hact_eq ▸ hu_act; rcases mem_union.mp this with hD | h2; exact hD; exact absurd h2 hu_nf2
   have hu_nt5 : u ∉ t5 := fun ht => by
     have hsub : ({vt, u} : Finset (Fin 13)) ⊆ t5.filter fun v => d3 v <= 1 :=
       insert_subset (mem_filter.mpr ⟨hvt_t5, (mem_filter.mp hvt_D1).2⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht, (mem_filter.mp hu_D1).2⟩))
     have hne : vt ≠ u := fun h => hu_nf2 (h ▸ hvt_2)
     have := (card_le_card hsub).trans ht5_D1_le1; rw [card_pair hne] at this; omega
   have hu_nB : u ∉ B3 := Finset.disjoint_right.mp hB3_djA (hAl_d1 u (mem_sdiff.mpr ⟨hu_act, hu_nt5⟩) (mem_filter.mp hu_D1).2)
   have hu_n1 : c1 ∉ Sch u := fun hu1 => by
     have huW : u ∈ f c1 \ B3 := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu1⟩, hu_nB⟩
     have huG : u ∈ Good4 := hW1_subG huW
     have hup := hG4_props u (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu1⟩, huG⟩)
     have hAbu := hAbig_ge2_of_G4_rem3 ga u hu_ne_a.symm hga_G huG hgap.2.2.2.2 hup.2.2.2.2 c2
       ((hforb_iff ga c2).mp hgap.2.1) ((hforb_iff u c2).mp hup.2.1)
     have hsub : insert u (insert ga (insert gb A_big)) ⊆ D1 :=
       insert_subset hu_D1 (insert_subset hga_D1 (insert_subset hgb_D1 hAb_subD1))
     have hc := card_le_card hsub
     rw [card_insert_of_notMem (by simp [hu_ne_a, hu_ne_b, hAbu.2.1]),
       card_insert_of_notMem (by simp [hgab, hAb.1]), card_insert_of_notMem hAb.2.1] at hc; omega
   have hf12_ge2 : 2 <= (f c1 ∩ f c2).card := by
     have hsub : f c1 \ f c2 ⊆ {ga, gb} := fun v hv => by
       have hv1 := (mem_sdiff.mp hv).1; have hvn2 := (mem_sdiff.mp hv).2
       have hv_act := (hact_of v c1 (mem_filter.mp hv1).2).1
       by_contra hnab
       have hvu : v = u := mem_singleton.mp (hu_eq ▸ mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv_act, hvn2⟩, hnab⟩)
       exact hu_n1 (hvu ▸ (mem_filter.mp hv1).2)
     have hle := (card_le_card hsub).trans (by rw [card_pair hgab])
     have := card_sdiff_add_card_inter (f c1) (f c2); omega
   obtain ⟨v', hv'⟩ := card_pos.mp (by
     have hvm : vt ∈ f c1 ∩ f c2 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvt_1⟩, hvt_2⟩
     rw [card_erase_of_mem hvm]; omega : 0 < ((f c1 ∩ f c2).erase vt).card)
   exact tier3_eq1_win_M4 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hSc hSd
     hg_min hnot_perm c1 c2 c3 c4 h12 h13 h14 h23 h24 h34 hc1_4 hc2_3 hc3_3 hc4_le3 hc4_good
     vt hvt_1 (fun h3 => disjoint_left.mp hdj23 hvt_2 (mem_filter.mpr ⟨mem_univ _, h3⟩))
     (by rw [hvt_fb0]; exact notMem_empty c3) (Or.inl h3G)
     ⟨v', (mem_erase.mp hv').2, (mem_erase.mp hv').1⟩
     ⟨ga, hga, fun h => hgap.1 (hf2_B (h ▸ hvt_2))⟩
private lemma tier3_c4_eq1_bad1_case2A
   {act Vstar OutStar tight2 A_last B3 Good4 Good4_always : Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)}
   {S4 : Fin 4 -> Finset (Fin 13)} {forb4' : Fin 13 -> Finset (Fin 4)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hact_le9 : act.card <= 9)
   (hB3_sub : B3 ⊆ act) (hB3_le4 : B3.card <= 4)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hG4_iff : ∀ v ∈ act, v ∈ Good4 ↔ rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4a_iff : ∀ v ∈ act, v ∈ Good4_always ↔ (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4_rem2_B3 : ∀ v ∈ act, v ∉ Good4 -> rem v <= 2 /\ (rem v = 2 -> v ∉ A_last /\ v ∈ B3))
   (hforb_iff : ∀ v c, c ∈ forb4' v ↔ v ∈ S4 c)
   (hforb_le2 : ∀ v ∈ act, (forb4' v).card <= 2)
   (hS12_le3 : ∀ i j : Fin 4, i ≠ j -> (S4 i ∩ S4 j ∩ act).card <= 3)
   (hrem_le3 : ∀ v, rem v <= 3)
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   (Sch : Fin 13 -> Finset (Fin 4))
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   (hE_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) <= (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2))
   (hg_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
     lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch <=
       lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch')
   (hnot_perm : ¬ permOk tight2 A_last N3 S4 Sch)
   (c1 c2 c3 c4 : Fin 4)
   (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h14 : c1 ≠ c4) (h23 : c2 ≠ c3) (h24 : c2 ≠ c4) (h34 : c3 ≠ c4)
   (hu4 : (univ : Finset (Fin 4)) = {c1, c2, c3, c4})
   (hc1_4 : (univ.filter fun v => c1 ∈ Sch v).card = 4)
   (hc2_3 : (univ.filter fun v => c2 ∈ Sch v).card = 3)
   (hc3_3 : (univ.filter fun v => c3 ∈ Sch v).card = 3)
   (hc4_le3 : (univ.filter fun v => c4 ∈ Sch v).card <= 3)
   (hf2_B : (univ.filter fun v => c2 ∈ Sch v) ⊆ B3)
   (hdj23 : Disjoint (univ.filter fun v => c2 ∈ Sch v) (univ.filter fun v => c3 ∈ Sch v))
   (hdj24 : Disjoint (univ.filter fun v => c2 ∈ Sch v) (univ.filter fun v => c4 ∈ Sch v))
   (hc4_good : (univ.filter fun u => c4 ∈ Sch u).card <= 2 \/
     ∃ u, c4 ∈ Sch u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 c4).card))
   (hW1_eq1 : ((univ.filter fun v => c1 ∈ Sch v) \ B3).card = 1)
   (hg1_ex : ((univ.filter fun v => c1 ∈ Sch v) ∩ Good4).Nonempty)
   (hf3_W_S4 : ∀ w ∈ (univ.filter fun v => c3 ∈ Sch v) \ B3, c2 ∈ forb4' w)
   (v1 : Fin 13) (hv1_1 : c1 ∈ Sch v1) (hv1_2 : c2 ∈ Sch v1) (hv1_nf3 : c3 ∉ forb4' v1) :
   False := by
 let f : Fin 4 -> Finset (Fin 13) := fun c => univ.filter fun v => c ∈ Sch v
 change (f c1).card = 4 at hc1_4; change (f c2).card = 3 at hc2_3; change (f c3).card = 3 at hc3_3
 change (f c4).card <= 3 at hc4_le3; change f c2 ⊆ B3 at hf2_B
 change Disjoint (f c2) (f c3) at hdj23; change Disjoint (f c2) (f c4) at hdj24
 change (f c1 \ B3).card = 1 at hW1_eq1; change (f c1 ∩ Good4).Nonempty at hg1_ex
 change ∀ w ∈ f c3 \ B3, c2 ∈ forb4' w at hf3_W_S4
 have hact_of : ∀ v c, c ∈ Sch v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
   have hr : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨c, hc⟩
   exact ⟨hSch_act v hr, hr⟩
 have hf1_B3 : (f c1 ∩ B3).card = 3 := by have := card_sdiff_add_card_inter (f c1) B3; omega
 have hf12_ge2 : 2 <= (f c1 ∩ f c2).card := by
   have h1 := card_union_add_card_inter (f c1 ∩ B3) (f c2)
   have h2 : ((f c1 ∩ B3) ∪ f c2).card <= 4 := (card_le_card (union_subset inter_subset_right hf2_B)).trans hB3_le4
   have heq : (f c1 ∩ B3) ∩ f c2 = f c1 ∩ f c2 := by
     ext u; simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hf2_B h.2⟩, h.2⟩⟩
   rw [heq, hf1_B3, hc2_3] at h1; omega
 have hv1_n3 : c3 ∉ Sch v1 := fun h3 => disjoint_left.mp hdj23 (mem_filter.mpr ⟨mem_univ _, hv1_2⟩) (mem_filter.mpr ⟨mem_univ _, h3⟩)
 obtain ⟨v2, hv2⟩ := card_pos.mp (by
   have hm : v1 ∈ f c1 ∩ f c2 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv1_1⟩, mem_filter.mpr ⟨mem_univ _, hv1_2⟩⟩
   rw [card_erase_of_mem hm]; omega : 0 < ((f c1 ∩ f c2).erase v1).card)
 obtain ⟨x1, hx1_eq⟩ := card_eq_one.mp hW1_eq1
 have hx1_m := hx1_eq ▸ mem_singleton_self x1
 have hx1_1 : c1 ∈ Sch x1 := (mem_filter.mp (mem_sdiff.mp hx1_m).1).2
 have hx1_nB : x1 ∉ B3 := (mem_sdiff.mp hx1_m).2
 by_cases h3G : (f c3 ∩ Good4).Nonempty
 . exact tier3_eq1_win_M4 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hSc hSd
     hg_min hnot_perm c1 c2 c3 c4 h12 h13 h14 h23 h24 h34 hc1_4 hc2_3 hc3_3 hc4_le3 hc4_good
     v1 hv1_1 hv1_n3 hv1_nf3 (Or.inl h3G) ⟨v2, (mem_erase.mp hv2).2, (mem_erase.mp hv2).1⟩
     ⟨x1, hx1_m, fun h => hx1_nB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))⟩
 ·
   rw [not_nonempty_iff_eq_empty] at h3G
   have hg1_eq : x1 ∈ Good4 := by
     obtain ⟨g, hg⟩ := hg1_ex
     have hg1m := (mem_filter.mp (mem_inter.mp hg).1).2; have hgG := (mem_inter.mp hg).2
     by_cases hgB : g ∈ B3
     . exfalso
       have hva := hact_of g c1 hg1m; have hBp := (hB3_iff g hva.1 hva.2).mp hgB
       have hr3 : rem g = 3 := by
         rcases (hG4_iff g hva.1).mp hgG with h | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
         . exact h
         . exact absurd hA hBp.1
         . exact absurd ⟨hV, ht⟩ hBp.2
       have hg3 : c3 ∈ Sch g := by
         by_contra hn3
         have h2 : c2 ∈ Sch g := by
           by_contra hn2
           have hsub : Sch g ⊆ {c1, c4} := fun c hc => by
             have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
             simp only [mem_insert, mem_singleton] at this ⊢
             rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact absurd hc hn2; exact absurd hc hn3; exact Or.inr rfl
           have := card_le_card hsub; rw [card_pair h14, hSc g, hr3] at this; omega
         have hsub : Sch g ⊆ {c1, c2} := fun c hc => by
           have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
           simp only [mem_insert, mem_singleton] at this ⊢
           rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd hc hn3
           exact absurd (mem_filter.mpr ⟨mem_univ g, hc⟩) (disjoint_left.mp hdj24 (mem_filter.mpr ⟨mem_univ g, h2⟩))
         have := card_le_card hsub; rw [card_pair h12, hSc g, hr3] at this; omega
       exact notMem_empty g (h3G ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hg3⟩, hgG⟩)
     . have hgx : g = x1 := mem_singleton.mp (hx1_eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hg).1, hgB⟩)
       exact hgx ▸ hgG
   have hx1_n3 : c3 ∉ Sch x1 := fun h3 => notMem_empty x1 (h3G ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, hg1_eq⟩)
   have hW3_ge2 : 2 <= (f c3 \ B3).card := by
     have h1 : (f c2 ∪ (f c3 ∩ B3)).card <= 4 := (card_le_card (union_subset hf2_B inter_subset_right)).trans hB3_le4
     rw [card_union_of_disjoint (hdj23.mono_right inter_subset_left), hc2_3] at h1
     have := card_sdiff_add_card_inter (f c3) B3; omega
   have hW3_props : ∀ u ∈ f c3 \ B3, rem u = 1 /\ c1 ∉ Sch u /\ c4 ∉ Sch u /\ c1 ∈ forb4' u /\ c2 ∈ forb4' u /\ c4 ∉ forb4' u := fun u hu => by
     have hu3 := (mem_filter.mp (mem_sdiff.mp hu).1).2; have hunB := (mem_sdiff.mp hu).2
     have hunG : u ∉ Good4 := fun hG => notMem_empty u (h3G ▸ mem_inter.mpr ⟨(mem_sdiff.mp hu).1, hG⟩)
     have hr1 : rem u = 1 := by
       have hva := hact_of u c3 hu3; have hr := hG4_rem2_B3 u hva.1 hunG
       by_contra hne; exact hunB (hr.2 (by omega)).2
     have hun1 : c1 ∉ Sch u := fun h1 => by
       have := card_le_card (insert_subset h1 (singleton_subset_iff.mpr hu3)); rw [card_pair h13, hSc u, hr1] at this; omega
     have hun4 : c4 ∉ Sch u := fun h4 => by
       have := card_le_card (insert_subset hu3 (singleton_subset_iff.mpr h4)); rw [card_pair h34, hSc u, hr1] at this; omega
     have huf1 : c1 ∈ forb4' u := by
       by_contra hunf1
       have hv1u : v1 ≠ u := fun h => hunB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
       have hsw := swap2_props hSc hSd hv1u h13 hv1_1 hv1_n3 hv1_nf3 hu3 hun1 hunf1
       let Sch' := update (update Sch v1 (insert c3 ((Sch v1).erase c1))) u
         (insert c1 ((update Sch v1 (insert c3 ((Sch v1).erase c1)) u).erase c3))
       obtain ⟨u', hu'⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < ((f c3 \ B3).erase u).card)
       have hu'v1 : u' ≠ v1 := fun h => (mem_sdiff.mp (mem_erase.mp hu').2).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
       have hx1v1 : x1 ≠ v1 := fun h => hx1_nB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
       have hx1u : x1 ≠ u := fun h => hx1_n3 (h ▸ hu3)
       have hco_good' : (univ.filter fun w => c4 ∈ Sch' w).card <= 2 \/
           ∃ w, c4 ∈ Sch' w /\ (w ∉ B3 \/ 2 <= (N3 w ∩ S4 c4).card) := by
         rcases hc4_good with hle2 | ⟨w, hw4, hwok⟩
         . exact Or.inl (by rw [hsw.2.2.2.1 c4]; exact hle2)
         . refine Or.inr ⟨w, ?_, hwok⟩
           have : w ∈ univ.filter fun y => c4 ∈ Sch' y := by
             rw [hsw.2.2.1 c4, if_neg h14.symm, if_neg h34.symm]; exact mem_filter.mpr ⟨mem_univ _, hw4⟩
           exact (mem_filter.mp this).2
       exact win_perm_of_lexG hg_min hnot_perm Sch' hsw.1 hsw.2.1 hsw.2.2.2.2
         (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hsw.1
           c1 c2 c3 c4 h12 h13 h14 h23 h24 h34
           (by rw [hsw.2.2.2.1 c1]; exact hc1_4)
           (by rw [hsw.2.2.2.1 c2]; change (f c2).card <= 3; omega)
           (by rw [hsw.2.2.2.1 c3]; change (f c3).card <= 3; omega)
           (by rw [hsw.2.2.2.1 c4]; exact hc4_le3)
           ⟨x1, by dsimp only [Sch']; rw [update_of_ne hx1u, update_of_ne hx1v1]; exact hx1_1, hg1_eq⟩
           (Or.inr ⟨v1, by dsimp only [Sch']; rw [update_of_ne hv1u, update_self]; exact mem_insert_of_mem (mem_erase.mpr ⟨h12.symm, hv1_2⟩),
             Or.inr (Or.inr (Or.inl (by dsimp only [Sch']; rw [update_of_ne hv1u, update_self]; exact mem_insert_self _ _)))⟩)
           (Or.inr ⟨u', by dsimp only [Sch']; rw [update_of_ne (mem_erase.mp hu').1, update_of_ne hu'v1]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hu').2).1).2,
             Or.inl (mem_sdiff.mp (mem_erase.mp hu').2).2⟩)
           hco_good')
     have huf2 := hf3_W_S4 u hu
     have hunf4 : c4 ∉ forb4' u := fun hf4 => by
       have hsub : ({c1, c2, c4} : Finset (Fin 4)) ⊆ forb4' u := by
         intro c hc; simp only [mem_insert, mem_singleton] at hc
         rcases hc with rfl | rfl | rfl; exact huf1; exact huf2; exact hf4
       have hc := (card_le_card hsub).trans (hforb_le2 u (hact_of u c3 hu3).1)
       rw [card_insert_of_notMem (by simp [h12, h14]), card_pair h24] at hc; omega
     exact ⟨hr1, hun1, hun4, huf1, huf2, hunf4⟩
   obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (f c3 \ B3).card)
   have hu1p := hW3_props u1 hu1
   have hu1_3 := (mem_filter.mp (mem_sdiff.mp hu1).1).2
   have hv1u1 : v1 ≠ u1 := fun h => (mem_sdiff.mp hu1).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
   by_cases hc4_le2 : (f c4).card <= 2
   . have hlt := chain2_energy_lt hSc hSd hv1u1 h13 h14 h34 hv1_1 hv1_n3 hv1_nf3 hu1_3 hu1p.2.2.1 hu1p.2.2.2.2.2
       (by change (f c4).card + 2 <= (f c1).card; omega)
     have hch := chain2_props hSc hSd hv1u1 h13 h14 h34 hv1_1 hv1_n3 hv1_nf3 hu1_3 hu1p.2.2.1 hu1p.2.2.2.2.2
     have := hE_min _ hch.1 hch.2.1; omega
   . have hc4_3 : (f c4).card = 3 := by omega
     by_cases h4G : (f c4 ∩ Good4).Nonempty
     . have hch := chain2_props hSc hSd hv1u1 h13 h14 h34 hv1_1 hv1_n3 hv1_nf3 hu1_3 hu1p.2.2.1 hu1p.2.2.2.2.2
       let Sch' := update (update Sch v1 (insert c3 ((Sch v1).erase c1))) u1
         (insert c4 ((update Sch v1 (insert c3 ((Sch v1).erase c1)) u1).erase c3))
       obtain ⟨g4, hg4⟩ := h4G
       obtain ⟨u2, hu2⟩ := card_pos.mp (by rw [card_erase_of_mem hu1]; omega : 0 < ((f c3 \ B3).erase u1).card)
       have hu2v1 : u2 ≠ v1 := fun h => (mem_sdiff.mp (mem_erase.mp hu2).2).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
       have hv2u1 : v2 ≠ u1 := fun h => (mem_sdiff.mp hu1).2 (hf2_B (h ▸ (mem_inter.mp (mem_erase.mp hv2).2).2))
       have hx1v1 : x1 ≠ v1 := fun h => hx1_nB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
       have hx1u1 : x1 ≠ u1 := fun h => hx1_n3 (h ▸ hu1_3)
       refine win_perm_of_lexG hg_min hnot_perm Sch' hch.1 hch.2.1 (hch.2.2.2.2 (by change (f c4).card + 1 = (f c1).card; omega))
         (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hch.1
           c4 c3 c2 c1 h34.symm h24.symm h14.symm h23.symm h13.symm h12.symm
           (by rw [hch.2.2.2.1 c4, if_neg h14.symm, if_pos rfl]; change (f c4).card + 1 = 4; omega)
           (by rw [hch.2.2.2.1 c3, if_neg h13.symm, if_neg h34]; change (f c3).card <= 3; omega)
           (by rw [hch.2.2.2.1 c2, if_neg h12.symm, if_neg h24]; change (f c2).card <= 3; omega)
           (by rw [hch.2.2.2.1 c1, if_pos rfl]; change (f c1).card - 1 <= 3; omega)
           ⟨g4, by
             have : g4 ∈ univ.filter fun w => c4 ∈ Sch' w := by
               rw [hch.2.2.1 c4, if_neg h14.symm, if_neg h34.symm, if_pos rfl]; exact mem_insert_of_mem (mem_inter.mp hg4).1
             exact (mem_filter.mp this).2, (mem_inter.mp hg4).2⟩
           (Or.inr ⟨u2, by dsimp only [Sch']; rw [update_of_ne (mem_erase.mp hu2).1, update_of_ne hu2v1]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hu2).2).1).2,
             Or.inl (mem_sdiff.mp (mem_erase.mp hu2).2).2⟩)
           (Or.inr ⟨v2, by dsimp only [Sch']; rw [update_of_ne hv2u1, update_of_ne (mem_erase.mp hv2).1]; exact (mem_filter.mp (mem_inter.mp (mem_erase.mp hv2).2).2).2,
             Or.inr (Or.inr (by dsimp only [Sch']; rw [update_of_ne hv2u1, update_of_ne (mem_erase.mp hv2).1]; exact (mem_filter.mp (mem_inter.mp (mem_erase.mp hv2).2).1).2))⟩)
           (Or.inr ⟨x1, by dsimp only [Sch']; rw [update_of_ne hx1u1, update_of_ne hx1v1]; exact hx1_1, Or.inl hx1_nB⟩))
     ·
       rw [not_nonempty_iff_eq_empty] at h4G
       have hx1_n4 : c4 ∉ Sch x1 := fun h4 => notMem_empty x1 (h4G ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h4⟩, hg1_eq⟩)
       have hW4_ge2 : 2 <= (f c4 \ B3).card := by
         have h1 : (f c2 ∪ (f c4 ∩ B3)).card <= 4 := (card_le_card (union_subset hf2_B inter_subset_right)).trans hB3_le4
         rw [card_union_of_disjoint (hdj24.mono_right inter_subset_left), hc2_3] at h1
         have := card_sdiff_add_card_inter (f c4) B3; omega
       have hdj_W34 : Disjoint (f c3 \ B3) (f c4 \ B3) := disjoint_left.mpr fun u h3 h4 =>
         (hW3_props u h3).2.2.1 (mem_filter.mp (mem_sdiff.mp h4).1).2
       by_cases hb0_ex : (f c3 ∩ f c4 ∩ B3).Nonempty
       . obtain ⟨b0, hb0⟩ := hb0_ex
         have hb0_3 := (mem_filter.mp (mem_inter.mp (mem_inter.mp hb0).1).1).2
         have hb0_4 := (mem_filter.mp (mem_inter.mp (mem_inter.mp hb0).1).2).2
         have hb0_B := (mem_inter.mp hb0).2
         have hb0_n2 : c2 ∉ Sch b0 := fun h2 => disjoint_left.mp hdj23 (mem_filter.mpr ⟨mem_univ _, h2⟩) (mem_filter.mpr ⟨mem_univ _, hb0_3⟩)
         by_cases hb0_nf2 : c2 ∉ forb4' b0
         . have hv1b0 : v1 ≠ b0 := fun h => hb0_n2 (h ▸ hv1_2)
           have hsw := swap2_props hSc hSd hv1b0 h23 hv1_2 hv1_n3 hv1_nf3 hb0_3 hb0_n2 hb0_nf2
           let Sch' := update (update Sch v1 (insert c3 ((Sch v1).erase c2))) b0
             (insert c2 ((update Sch v1 (insert c3 ((Sch v1).erase c2)) b0).erase c3))
           obtain ⟨u4, hu4m⟩ := card_pos.mp (by omega : 0 < (f c4 \ B3).card)
           have hx1v1 : x1 ≠ v1 := fun h => hx1_nB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
           have hx1b0 : x1 ≠ b0 := fun h => hx1_nB (h ▸ hb0_B)
           have hu4v1 : u4 ≠ v1 := fun h => (mem_sdiff.mp hu4m).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
           have hu4b0 : u4 ≠ b0 := fun h => (mem_sdiff.mp hu4m).2 (h ▸ hb0_B)
           have hu1b0 : u1 ≠ b0 := fun h => (mem_sdiff.mp hu1).2 (h ▸ hb0_B)
           exact win_perm_of_lexG hg_min hnot_perm Sch' hsw.1 hsw.2.1 hsw.2.2.2.2
             (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hsw.1
               c1 c2 c4 c3 h12 h14 h13 h24 h23 h34.symm
               (by rw [hsw.2.2.2.1 c1]; exact hc1_4)
               (by rw [hsw.2.2.2.1 c2]; change (f c2).card <= 3; omega)
               (by rw [hsw.2.2.2.1 c4]; change (f c4).card <= 3; omega)
               (by rw [hsw.2.2.2.1 c3]; change (f c3).card <= 3; omega)
               ⟨x1, by dsimp only [Sch']; rw [update_of_ne hx1b0, update_of_ne hx1v1]; exact hx1_1, hg1_eq⟩
               (Or.inr ⟨b0, by dsimp only [Sch']; rw [update_self]; exact mem_insert_self _ _,
                 Or.inr (Or.inr (Or.inl (by dsimp only [Sch']; rw [update_self, update_of_ne hv1b0.symm]; exact mem_insert_of_mem (mem_erase.mpr ⟨h34.symm, hb0_4⟩))))⟩)
               (Or.inr ⟨u4, by dsimp only [Sch']; rw [update_of_ne hu4b0, update_of_ne hu4v1]; exact (mem_filter.mp (mem_sdiff.mp hu4m).1).2, Or.inl (mem_sdiff.mp hu4m).2⟩)
               (Or.inr ⟨u1, by dsimp only [Sch']; rw [update_of_ne hu1b0, update_of_ne hv1u1.symm]; exact hu1_3, Or.inl (mem_sdiff.mp hu1).2⟩))
         ·
           push Not at hb0_nf2
           by_cases hex_w4_nf2 : ∃ w ∈ f c4 \ B3, c2 ∉ forb4' w
           . obtain ⟨w, hw, hwnf2⟩ := hex_w4_nf2
             have hw4 := (mem_filter.mp (mem_sdiff.mp hw).1).2; have hwnB := (mem_sdiff.mp hw).2
             have hwn2 : c2 ∉ Sch w := fun h2 => hwnB (hf2_B (mem_filter.mpr ⟨mem_univ _, h2⟩))
             have hv1w : v1 ≠ w := fun h => hwnB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
             have hu1w : u1 ≠ w := fun h => (hW3_props u1 hu1).2.2.1 (h ▸ hw4)
             have hcy := cycle3_fin4_props hSc hSd hv1u1 hv1w hu1w h23 h24 h34 hv1_2 hv1_n3 hv1_nf3 hu1_3 hu1p.2.2.1 hu1p.2.2.2.2.2 hw4 hwn2 hwnf2
             let S1 := update Sch v1 (insert c3 ((Sch v1).erase c2))
             let S2 := update S1 u1 (insert c4 ((S1 u1).erase c3))
             let S3 := update S2 w (insert c2 ((S2 w).erase c4))
             obtain ⟨u2, hu2⟩ := card_pos.mp (by rw [card_erase_of_mem hu1]; omega : 0 < ((f c3 \ B3).erase u1).card)
             have hx1v1 : x1 ≠ v1 := fun h => hx1_nB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
             have hx1u1 : x1 ≠ u1 := fun h => hx1_n3 (h ▸ hu1_3)
             have hx1w : x1 ≠ w := fun h => hx1_n4 (h ▸ hw4)
             have hu2v1 : u2 ≠ v1 := fun h => (mem_sdiff.mp (mem_erase.mp hu2).2).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
             have hu2w : u2 ≠ w := fun h => (hW3_props u2 (mem_erase.mp hu2).2).2.2.1 (h ▸ hw4)
             exact win_perm_of_lexG hg_min hnot_perm S3 hcy.1 hcy.2.1 hcy.2.2.2.2
               (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hcy.1
                 c1 c2 c3 c4 h12 h13 h14 h23 h24 h34
                 (by rw [hcy.2.2.2.1 c1]; exact hc1_4)
                 (by rw [hcy.2.2.2.1 c2]; change (f c2).card <= 3; omega)
                 (by rw [hcy.2.2.2.1 c3]; change (f c3).card <= 3; omega)
                 (by rw [hcy.2.2.2.1 c4]; change (f c4).card <= 3; omega)
                 ⟨x1, by dsimp only [S3, S2, S1]; rw [update_of_ne hx1w, update_of_ne hx1u1, update_of_ne hx1v1]; exact hx1_1, hg1_eq⟩
                 (Or.inr ⟨w, by dsimp only [S3]; rw [update_self]; exact mem_insert_self _ _, Or.inl hwnB⟩)
                 (Or.inr ⟨u2, by dsimp only [S3, S2, S1]; rw [update_of_ne hu2w, update_of_ne (mem_erase.mp hu2).1, update_of_ne hu2v1]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hu2).2).1).2, Or.inl (mem_sdiff.mp (mem_erase.mp hu2).2).2⟩)
                 (Or.inr ⟨u1, by dsimp only [S3, S2]; rw [update_of_ne hu1w, update_self]; exact mem_insert_self _ _, Or.inl (mem_sdiff.mp hu1).2⟩))
           . push Not at hex_w4_nf2
             have hW4_f1 : ∀ w ∈ f c4 \ B3, c1 ∈ forb4' w := fun w hw => by
               by_contra hwnf1
               have hw4 := (mem_filter.mp (mem_sdiff.mp hw).1).2; have hwnB := (mem_sdiff.mp hw).2
               have hwn1 : c1 ∉ Sch w := fun h1 => by
                 have hwx : w = x1 := mem_singleton.mp (hx1_eq ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, hwnB⟩)
                 exact hx1_n4 (hwx ▸ hw4)
               have hv1w : v1 ≠ w := fun h => hwnB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
               have hu1w : u1 ≠ w := fun h => hu1p.2.2.1 (h ▸ hw4)
               have hcy := cycle3_fin4_props hSc hSd hv1u1 hv1w hu1w h13 h14 h34 hv1_1 hv1_n3 hv1_nf3 hu1_3 hu1p.2.2.1 hu1p.2.2.2.2.2 hw4 hwn1 hwnf1
               let S1 := update Sch v1 (insert c3 ((Sch v1).erase c1))
               let S2 := update S1 u1 (insert c4 ((S1 u1).erase c3))
               let S3 := update S2 w (insert c1 ((S2 w).erase c4))
               obtain ⟨u2, hu2⟩ := card_pos.mp (by rw [card_erase_of_mem hu1]; omega : 0 < ((f c3 \ B3).erase u1).card)
               have hx1v1 : x1 ≠ v1 := fun h => hx1_nB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
               have hx1u1 : x1 ≠ u1 := fun h => hx1_n3 (h ▸ hu1_3)
               have hx1w : x1 ≠ w := fun h => hx1_n4 (h ▸ hw4)
               have hu2v1 : u2 ≠ v1 := fun h => (mem_sdiff.mp (mem_erase.mp hu2).2).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv1_2⟩))
               have hu2w : u2 ≠ w := fun h => (hW3_props u2 (mem_erase.mp hu2).2).2.2.1 (h ▸ hw4)
               exact win_perm_of_lexG hg_min hnot_perm S3 hcy.1 hcy.2.1 hcy.2.2.2.2
                 (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hcy.1
                   c1 c2 c3 c4 h12 h13 h14 h23 h24 h34
                   (by rw [hcy.2.2.2.1 c1]; exact hc1_4)
                   (by rw [hcy.2.2.2.1 c2]; change (f c2).card <= 3; omega)
                   (by rw [hcy.2.2.2.1 c3]; change (f c3).card <= 3; omega)
                   (by rw [hcy.2.2.2.1 c4]; change (f c4).card <= 3; omega)
                   ⟨x1, by dsimp only [S3, S2, S1]; rw [update_of_ne hx1w, update_of_ne hx1u1, update_of_ne hx1v1]; exact hx1_1, hg1_eq⟩
                   (Or.inr ⟨v1, by dsimp only [S3, S2, S1]; rw [update_of_ne hv1w, update_of_ne hv1u1, update_self]; exact mem_insert_of_mem (mem_erase.mpr ⟨h12.symm, hv1_2⟩),
                     Or.inr (Or.inr (Or.inl (by dsimp only [S3, S2, S1]; rw [update_of_ne hv1w, update_of_ne hv1u1, update_self]; exact mem_insert_self _ _)))⟩)
                   (Or.inr ⟨u2, by dsimp only [S3, S2, S1]; rw [update_of_ne hu2w, update_of_ne (mem_erase.mp hu2).1, update_of_ne hu2v1]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hu2).2).1).2, Or.inl (mem_sdiff.mp (mem_erase.mp hu2).2).2⟩)
                   (Or.inr ⟨u1, by dsimp only [S3, S2]; rw [update_of_ne hu1w, update_self]; exact mem_insert_self _ _, Or.inl (mem_sdiff.mp hu1).2⟩))
             have hsub : (f c3 \ B3) ∪ (f c4 \ B3) ⊆ S4 c1 ∩ S4 c2 ∩ act := fun u hu => by
               rcases mem_union.mp hu with h3 | h4
               . have hp := hW3_props u h3
                 exact mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff u c1).mp hp.2.2.2.1, (hforb_iff u c2).mp hp.2.2.2.2.1⟩, (hact_of u c3 (mem_filter.mp (mem_sdiff.mp h3).1).2).1⟩
               . exact mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff u c1).mp (hW4_f1 u h4), (hforb_iff u c2).mp (hex_w4_nf2 u h4)⟩, (hact_of u c4 (mem_filter.mp (mem_sdiff.mp h4).1).2).1⟩
             have hc := (card_le_card hsub).trans (hS12_le3 c1 c2 h12)
             rw [card_union_of_disjoint hdj_W34] at hc; omega
       ·
         rw [not_nonempty_iff_eq_empty] at hb0_ex
         have hdj_B34 : Disjoint (f c3 ∩ B3) (f c4 ∩ B3) := disjoint_left.mpr fun u h3 h4 =>
           notMem_empty u (hb0_ex ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h3).1, (mem_inter.mp h4).1⟩, (mem_inter.mp h3).2⟩)
         have hB34_sum : (f c3 ∩ B3).card + (f c4 ∩ B3).card + 3 <= B3.card := by
           have hsub : f c2 ∪ ((f c3 ∩ B3) ∪ (f c4 ∩ B3)) ⊆ B3 := union_subset hf2_B (union_subset inter_subset_right inter_subset_right)
           have hc := card_le_card hsub
           rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdj23.mono_right inter_subset_left, hdj24.mono_right inter_subset_left⟩),
             card_union_of_disjoint hdj_B34, hc2_3] at hc; omega
         have hsub : insert x1 (B3 ∪ ((f c3 \ B3) ∪ (f c4 \ B3))) ⊆ act :=
           insert_subset (hact_of x1 c1 hx1_1).1 (union_subset hB3_sub (union_subset (fun u hu => (hact_of u c3 (mem_filter.mp (mem_sdiff.mp hu).1).2).1)
             (fun u hu => (hact_of u c4 (mem_filter.mp (mem_sdiff.mp hu).1).2).1)))
         have hx1_ni : x1 ∉ B3 ∪ ((f c3 \ B3) ∪ (f c4 \ B3)) := fun h => by
           rcases mem_union.mp h with hB | h34'
           . exact hx1_nB hB
           . rcases mem_union.mp h34' with h3 | h4
             . exact hx1_n3 (mem_filter.mp (mem_sdiff.mp h3).1).2
             . exact hx1_n4 (mem_filter.mp (mem_sdiff.mp h4).1).2
         have hdj_BW : Disjoint B3 ((f c3 \ B3) ∪ (f c4 \ B3)) :=
           disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, disjoint_sdiff_self_right⟩
         have hc := (card_le_card hsub).trans hact_le9
         rw [card_insert_of_notMem hx1_ni, card_union_of_disjoint hdj_BW, card_union_of_disjoint hdj_W34] at hc
         have s3 := card_sdiff_add_card_inter (f c3) B3
         have s4 := card_sdiff_add_card_inter (f c4) B3
         omega
private lemma tier3_c4_eq1_bad1_case2B
   {act Vstar OutStar tight2 A_last B3 Good4 Good4_always : Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)}
   {S4 : Fin 4 -> Finset (Fin 13)} {forb4' : Fin 13 -> Finset (Fin 4)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hact_le9 : act.card <= 9)
   (hB3_sub : B3 ⊆ act) (hB3_djA : Disjoint B3 A_last) (hB3_le4 : B3.card <= 4)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hG4_iff : ∀ v ∈ act, v ∈ Good4 ↔ rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4a_iff : ∀ v ∈ act, v ∈ Good4_always ↔ (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4_rem2_B3 : ∀ v ∈ act, v ∉ Good4 -> rem v <= 2 /\ (rem v = 2 -> v ∉ A_last /\ v ∈ B3))
   (hB3_rem3_forb : ∀ v ∈ B3, rem v = 3 -> forb4' v = ∅)
   (hforb_iff : ∀ v c, c ∈ forb4' v ↔ v ∈ S4 c)
   (hforb_le2 : ∀ v ∈ act, (forb4' v).card <= 2)
   (hF2_le2 : ((act.filter fun v => (forb4' v).card = 2) \ A_last).card <= 2)
   (hS4_le5 : ∀ c : Fin 4, (act ∩ S4 c).card <= 5)
   (hrem_le3 : ∀ v, rem v <= 3)
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   (Sch : Fin 13 -> Finset (Fin 4))
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   (hE_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) <= (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2))
   (hg_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
     lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch <=
       lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch')
   (hnot_perm : ¬ permOk tight2 A_last N3 S4 Sch)
   (c1 c2 c3 c4 : Fin 4)
   (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h14 : c1 ≠ c4) (h23 : c2 ≠ c3) (h24 : c2 ≠ c4) (h34 : c3 ≠ c4)
   (hu4 : (univ : Finset (Fin 4)) = {c1, c2, c3, c4})
   (hc1_4 : (univ.filter fun v => c1 ∈ Sch v).card = 4)
   (hc2_3 : (univ.filter fun v => c2 ∈ Sch v).card = 3)
   (hc3_3 : (univ.filter fun v => c3 ∈ Sch v).card = 3)
   (hc4_le3 : (univ.filter fun v => c4 ∈ Sch v).card <= 3)
   (hf2_B : (univ.filter fun v => c2 ∈ Sch v) ⊆ B3)
   (hdj23 : Disjoint (univ.filter fun v => c2 ∈ Sch v) (univ.filter fun v => c3 ∈ Sch v))
   (hdj24 : Disjoint (univ.filter fun v => c2 ∈ Sch v) (univ.filter fun v => c4 ∈ Sch v))
   (hc4_good : (univ.filter fun u => c4 ∈ Sch u).card <= 2 \/
     ∃ u, c4 ∈ Sch u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 c4).card))
   (hc3_good : (univ.filter fun u => c3 ∈ Sch u).card <= 2 \/
     ∃ u, c3 ∈ Sch u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 c3).card))
   (hW1_eq1 : ((univ.filter fun v => c1 ∈ Sch v) \ B3).card = 1)
   (hg1_ex : ((univ.filter fun v => c1 ∈ Sch v) ∩ Good4).Nonempty)
   (hf3_W_S4 : ∀ w ∈ (univ.filter fun v => c3 ∈ Sch v) \ B3, c2 ∈ forb4' w)
   (v0 : Fin 13) (hv0_2 : c2 ∈ Sch v0) (hv0_nf3 : c3 ∉ forb4' v0)
   (h12_f34 : ∀ v ∈ (univ.filter fun u => c1 ∈ Sch u) ∩ (univ.filter fun u => c2 ∈ Sch u),
     c3 ∈ forb4' v /\ c4 ∈ forb4' v) :
   False := by
 let f : Fin 4 -> Finset (Fin 13) := fun c => univ.filter fun v => c ∈ Sch v
 change (f c1).card = 4 at hc1_4; change (f c2).card = 3 at hc2_3; change (f c3).card = 3 at hc3_3
 change (f c4).card <= 3 at hc4_le3; change f c2 ⊆ B3 at hf2_B
 change Disjoint (f c2) (f c3) at hdj23; change Disjoint (f c2) (f c4) at hdj24
 change (f c1 \ B3).card = 1 at hW1_eq1; change (f c1 ∩ Good4).Nonempty at hg1_ex
 change ∀ w ∈ f c3 \ B3, c2 ∈ forb4' w at hf3_W_S4
 change ∀ v ∈ f c1 ∩ f c2, c3 ∈ forb4' v /\ c4 ∈ forb4' v at h12_f34
 have hact_of : ∀ v c, c ∈ Sch v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
   have hr : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨c, hc⟩
   exact ⟨hSch_act v hr, hr⟩
 have hf1_B3 : (f c1 ∩ B3).card = 3 := by have := card_sdiff_add_card_inter (f c1) B3; omega
 have hv0_n1 : c1 ∉ Sch v0 := fun h1 => hv0_nf3 (h12_f34 v0 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, hv0_2⟩⟩)).1
 have hv0_n3 : c3 ∉ Sch v0 := fun h3 => disjoint_left.mp hdj23 (mem_filter.mpr ⟨mem_univ _, hv0_2⟩) (mem_filter.mpr ⟨mem_univ _, h3⟩)
 have hv0_n4 : c4 ∉ Sch v0 := fun h4 => disjoint_left.mp hdj24 (mem_filter.mpr ⟨mem_univ _, hv0_2⟩) (mem_filter.mpr ⟨mem_univ _, h4⟩)
 have hf12_eq2 : (f c1 ∩ f c2).card = 2 := by
   have hge2 : 2 <= (f c1 ∩ f c2).card := by
     have h1 := card_union_add_card_inter (f c1 ∩ B3) (f c2)
     have h2 : ((f c1 ∩ B3) ∪ f c2).card <= 4 := (card_le_card (union_subset inter_subset_right hf2_B)).trans hB3_le4
     have heq : (f c1 ∩ B3) ∩ f c2 = f c1 ∩ f c2 := by
       ext u; simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hf2_B h.2⟩, h.2⟩⟩
     rw [heq, hf1_B3, hc2_3] at h1; omega
   have hle2 : (f c1 ∩ f c2).card <= 2 := by
     have hsub : f c1 ∩ f c2 ⊆ (f c2).erase v0 := fun u hu =>
       mem_erase.mpr ⟨fun h => hv0_n1 (h ▸ (mem_filter.mp (mem_inter.mp hu).1).2), (mem_inter.mp hu).2⟩
     have hm : v0 ∈ f c2 := mem_filter.mpr ⟨mem_univ v0, hv0_2⟩
     exact (card_le_card hsub).trans (by rw [card_erase_of_mem hm, hc2_3])
   omega
 obtain ⟨b0, hb0_eq⟩ := card_eq_one.mp (by
   have hsub : f c1 ∩ f c2 ⊆ f c1 ∩ B3 := fun u hu => mem_inter.mpr ⟨(mem_inter.mp hu).1, hf2_B (mem_inter.mp hu).2⟩
   rw [card_sdiff_of_subset hsub, hf1_B3, hf12_eq2] : ((f c1 ∩ B3) \ (f c1 ∩ f c2)).card = 1)
 have hb0_m := hb0_eq ▸ mem_singleton_self b0
 have hb0_1 : c1 ∈ Sch b0 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hb0_m).1).1).2
 have hb0_B : b0 ∈ B3 := (mem_inter.mp (mem_sdiff.mp hb0_m).1).2
 have hb0_n2 : c2 ∉ Sch b0 := fun h2 => (mem_sdiff.mp hb0_m).2 (mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hb0_m).1).1, mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
 have hb0_nf2m : b0 ∉ f c2 := fun h => hb0_n2 (mem_filter.mp h).2
 have hB3_eq : B3 = insert b0 (f c2) := (eq_of_subset_of_card_le (insert_subset hb0_B hf2_B)
   (by rw [card_insert_of_notMem hb0_nf2m, hc2_3]; exact hB3_le4)).symm
 obtain ⟨x1, hx1_eq⟩ := card_eq_one.mp hW1_eq1
 have hx1_m := hx1_eq ▸ mem_singleton_self x1
 have hx1_1 : c1 ∈ Sch x1 := (mem_filter.mp (mem_sdiff.mp hx1_m).1).2
 have hx1_nB : x1 ∉ B3 := (mem_sdiff.mp hx1_m).2
 have hb0_f_le1 : (forb4' b0).card <= 1 := by
   have hF2_sub : f c1 ∩ f c2 ⊆ (act.filter fun v => (forb4' v).card = 2) \ A_last := fun v hv => by
     have hp := h12_f34 v hv
     have hge2 : 2 <= (forb4' v).card := by
       have := card_le_card (insert_subset hp.1 (singleton_subset_iff.mpr hp.2)); rw [card_pair h34] at this; exact this
     have hle2 := hforb_le2 v (hB3_sub (hf2_B (mem_inter.mp hv).2))
     exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hB3_sub (hf2_B (mem_inter.mp hv).2), by omega⟩, disjoint_left.mp hB3_djA (hf2_B (mem_inter.mp hv).2)⟩
   have hb0_ni : b0 ∉ f c1 ∩ f c2 := fun h => hb0_n2 (mem_filter.mp (mem_inter.mp h).2).2
   by_contra hgt; push Not at hgt
   have hb0_f2 : (forb4' b0).card = 2 := by have := hforb_le2 b0 (hB3_sub hb0_B); omega
   have hsub : insert b0 (f c1 ∩ f c2) ⊆ (act.filter fun v => (forb4' v).card = 2) \ A_last :=
     insert_subset (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hB3_sub hb0_B, hb0_f2⟩, disjoint_left.mp hB3_djA hb0_B⟩) hF2_sub
   have hc := (card_le_card hsub).trans hF2_le2
   rw [card_insert_of_notMem hb0_ni, hf12_eq2] at hc; omega
 have hW3_ge2 : 2 <= (f c3 \ B3).card := by
   have h1 : (f c2 ∪ (f c3 ∩ B3)).card <= 4 := (card_le_card (union_subset hf2_B inter_subset_right)).trans hB3_le4
   rw [card_union_of_disjoint (hdj23.mono_right inter_subset_left), hc2_3] at h1
   have := card_sdiff_add_card_inter (f c3) B3; omega
 have hM9' : ∀ cj co : Fin 4, ({cj, co} : Finset (Fin 4)) = {c3, c4} -> cj ≠ co -> (f cj).card = 3 ->
     (f cj ∩ Good4).Nonempty -> c2 ∉ forb4' b0 -> cj ∉ forb4' v0 -> False :=
   fun cj co hset hjco hcj3' hjG hb0nf2 hv0nfj => by
     have ⟨h1j, h1o, h2j, h2o, hco_le3', hco_g', hv0nj⟩ :
         c1 ≠ cj /\ c1 ≠ co /\ c2 ≠ cj /\ c2 ≠ co /\ (f co).card <= 3 /\
         ((f co).card <= 2 \/ ∃ u, co ∈ Sch u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 co).card)) /\ cj ∉ Sch v0 := by
       have hj : cj = c3 \/ cj = c4 := by have : cj ∈ ({c3, c4} : Finset (Fin 4)) := hset ▸ mem_insert_self _ _; simpa using this
       have ho : co = c3 \/ co = c4 := by have : co ∈ ({c3, c4} : Finset (Fin 4)) := hset ▸ mem_insert_of_mem (mem_singleton_self _); simpa using this
       rcases hj with rfl | rfl <;> rcases ho with rfl | rfl
       . exact absurd rfl hjco
       . exact ⟨h13, h14, h23, h24, hc4_le3, hc4_good, hv0_n3⟩
       . exact ⟨h14, h13, h24, h23, by omega, hc3_good, hv0_n4⟩
       . exact absurd rfl hjco
     have hb0v0 : b0 ≠ v0 := fun h => hb0_n2 (h ▸ hv0_2)
     have hch := chain2_props hSc hSd hb0v0 h12 h1j h2j hb0_1 hb0_n2 hb0nf2 hv0_2 hv0nj hv0nfj
     let Sch' := update (update Sch b0 (insert c2 ((Sch b0).erase c1))) v0
       (insert cj ((update Sch b0 (insert c2 ((Sch b0).erase c1)) v0).erase c2))
     obtain ⟨g, hg⟩ := hjG
     obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < (f c1 ∩ f c2).card)
     have hv1_ne_b0 : v1 ≠ b0 := fun h => hb0_n2 (h ▸ (mem_filter.mp (mem_inter.mp hv1).2).2)
     have hv1_ne_v0 : v1 ≠ v0 := fun h => hv0_n1 (h ▸ (mem_filter.mp (mem_inter.mp hv1).1).2)
     have hx1_ne_b0 : x1 ≠ b0 := fun h => hx1_nB (h ▸ hb0_B)
     have hx1_ne_v0 : x1 ≠ v0 := fun h => hx1_nB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
     have hco_good' : (univ.filter fun u => co ∈ Sch' u).card <= 2 \/
         ∃ u, co ∈ Sch' u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 co).card \/ c2 ∈ Sch' u \/ c1 ∈ Sch' u) := by
       rcases hco_g' with hle2 | ⟨u, huo, huok⟩
       . exact Or.inl (by rw [hch.2.2.2.1 co, if_neg h1o.symm, if_neg hjco.symm]; exact hle2)
       . refine Or.inr ⟨u, ?_, ?_⟩
         . have : u ∈ univ.filter fun x => co ∈ Sch' x := by
             rw [hch.2.2.1 co, if_neg h1o.symm, if_neg h2o.symm, if_neg hjco.symm]; exact mem_filter.mpr ⟨mem_univ _, huo⟩
           exact (mem_filter.mp this).2
         . rcases huok with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
     exact win_perm_of_lexG hg_min hnot_perm Sch' hch.1 hch.2.1 (hch.2.2.2.2 (by change (f cj).card + 1 = (f c1).card; omega))
       (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hch.1
         cj co c2 c1 hjco h2j.symm h1j.symm h2o.symm h1o.symm h12.symm
         (by rw [hch.2.2.2.1 cj, if_neg h1j.symm, if_pos rfl]; change (f cj).card + 1 = 4; omega)
         (by rw [hch.2.2.2.1 co, if_neg h1o.symm, if_neg hjco.symm]; exact hco_le3')
         (by rw [hch.2.2.2.1 c2, if_neg h12.symm, if_neg h2j]; change (f c2).card <= 3; omega)
         (by rw [hch.2.2.2.1 c1, if_pos rfl]; change (f c1).card - 1 <= 3; omega)
         ⟨g, by
           have : g ∈ univ.filter fun x => cj ∈ Sch' x := by
             rw [hch.2.2.1 cj, if_neg h1j.symm, if_neg h2j.symm, if_pos rfl]; exact mem_insert_of_mem (mem_inter.mp hg).1
           exact (mem_filter.mp this).2, (mem_inter.mp hg).2⟩
         hco_good'
         (Or.inr ⟨v1, by dsimp only [Sch']; rw [update_of_ne hv1_ne_v0, update_of_ne hv1_ne_b0]; exact (mem_filter.mp (mem_inter.mp hv1).2).2,
           Or.inr (Or.inr (by dsimp only [Sch']; rw [update_of_ne hv1_ne_v0, update_of_ne hv1_ne_b0]; exact (mem_filter.mp (mem_inter.mp hv1).1).2))⟩)
         (Or.inr ⟨x1, by dsimp only [Sch']; rw [update_of_ne hx1_ne_v0, update_of_ne hx1_ne_b0]; exact hx1_1, Or.inl hx1_nB⟩))
 have hno3G_info : f c3 ∩ Good4 = ∅ ->
     x1 ∈ Good4 /\ c3 ∉ Sch x1 /\ ¬ (c3 ∈ Sch b0 /\ c4 ∈ Sch b0) /\
     ∀ u ∈ f c3 \ B3, rem u = 1 /\ c1 ∉ Sch u /\ c4 ∉ Sch u := fun h3G => by
   have hx1G : x1 ∈ Good4 := by
     obtain ⟨g, hg⟩ := hg1_ex
     have hg1m := (mem_filter.mp (mem_inter.mp hg).1).2; have hgG := (mem_inter.mp hg).2
     by_cases hgB : g ∈ B3
     . exfalso
       have hva := hact_of g c1 hg1m; have hBp := (hB3_iff g hva.1 hva.2).mp hgB
       have hr3 : rem g = 3 := by
         rcases (hG4_iff g hva.1).mp hgG with h | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
         . exact h
         . exact absurd hA hBp.1
         . exact absurd ⟨hV, ht⟩ hBp.2
       have hg3 : c3 ∈ Sch g := by
         by_contra hn3
         have h2 : c2 ∈ Sch g := by
           by_contra hn2
           have hsub : Sch g ⊆ {c1, c4} := fun c hc => by
             have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
             simp only [mem_insert, mem_singleton] at this ⊢
             rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact absurd hc hn2; exact absurd hc hn3; exact Or.inr rfl
           have := card_le_card hsub; rw [card_pair h14, hSc g, hr3] at this; omega
         have hsub : Sch g ⊆ {c1, c2} := fun c hc => by
           have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
           simp only [mem_insert, mem_singleton] at this ⊢
           rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd hc hn3
           exact absurd (mem_filter.mpr ⟨mem_univ g, hc⟩) (disjoint_left.mp hdj24 (mem_filter.mpr ⟨mem_univ g, h2⟩))
         have := card_le_card hsub; rw [card_pair h12, hSc g, hr3] at this; omega
       exact notMem_empty g (h3G ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hg3⟩, hgG⟩)
     . exact (mem_singleton.mp (hx1_eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hg).1, hgB⟩)) ▸ hgG
   have hx1n3 : c3 ∉ Sch x1 := fun h3 => notMem_empty x1 (h3G ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, hx1G⟩)
   have hb0n34 : ¬ (c3 ∈ Sch b0 /\ c4 ∈ Sch b0) := fun ⟨h3, h4⟩ => by
     have hr3 : rem b0 = 3 := by
       have hsub : ({c1, c3, c4} : Finset (Fin 4)) ⊆ Sch b0 := by
         intro c hc; simp only [mem_insert, mem_singleton] at hc
         rcases hc with rfl | rfl | rfl; exact hb0_1; exact h3; exact h4
       have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [h13, h14]), card_pair h34, hSc b0] at hc
       have := hrem_le3 b0; omega
     exact notMem_empty b0 (h3G ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, (hG4_iff b0 (hB3_sub hb0_B)).mpr (Or.inl hr3)⟩)
   refine ⟨hx1G, hx1n3, hb0n34, fun u hu => ?_⟩
   have hu3 := (mem_filter.mp (mem_sdiff.mp hu).1).2; have hunB := (mem_sdiff.mp hu).2
   have hunG : u ∉ Good4 := fun hG => notMem_empty u (h3G ▸ mem_inter.mpr ⟨(mem_sdiff.mp hu).1, hG⟩)
   have hr1 : rem u = 1 := by
     have hva := hact_of u c3 hu3; have hr := hG4_rem2_B3 u hva.1 hunG
     by_contra hne; exact hunB (hr.2 (by omega)).2
   refine ⟨hr1, fun h1 => ?_, fun h4 => ?_⟩
   . have := card_le_card (insert_subset h1 (singleton_subset_iff.mpr hu3)); rw [card_pair h13, hSc u, hr1] at this; omega
   . have := card_le_card (insert_subset hu3 (singleton_subset_iff.mpr h4)); rw [card_pair h34, hSc u, hr1] at this; omega
 have hboth_noG_absurd : (f c4).card = 3 -> f c3 ∩ Good4 = ∅ -> f c4 ∩ Good4 = ∅ -> False := fun hc43 h3G h4G => by
   obtain ⟨hx1G, hx1n3, hb0n34, hu3p⟩ := hno3G_info h3G
   have hx1n4 : c4 ∉ Sch x1 := fun h4 => notMem_empty x1 (h4G ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h4⟩, hx1G⟩)
   have hdj34W : Disjoint (f c3 \ B3) (f c4 \ B3) := disjoint_left.mpr fun u h3 h4 =>
     (hu3p u h3).2.2 (mem_filter.mp (mem_sdiff.mp h4).1).2
   have hB34_sum : (f c3 ∩ B3).card + (f c4 ∩ B3).card <= 1 := by
     have hsub3 : f c3 ∩ B3 ⊆ {b0} := fun u hu => by
       have huB := hB3_eq ▸ (mem_inter.mp hu).2
       rcases mem_insert.mp huB with rfl | h2; exact mem_singleton_self _; exact absurd (mem_inter.mp hu).1 (disjoint_left.mp hdj23 h2)
     have hsub4 : f c4 ∩ B3 ⊆ {b0} := fun u hu => by
       have huB := hB3_eq ▸ (mem_inter.mp hu).2
       rcases mem_insert.mp huB with rfl | h2; exact mem_singleton_self _; exact absurd (mem_inter.mp hu).1 (disjoint_left.mp hdj24 h2)
     by_cases h3b : c3 ∈ Sch b0
     . have h4b : c4 ∉ Sch b0 := fun h4 => hb0n34 ⟨h3b, h4⟩
       have h4e : f c4 ∩ B3 = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => h4b ((mem_singleton.mp (hsub4 hu)) ▸ (mem_filter.mp (mem_inter.mp hu).1).2)
       have := card_le_card hsub3; rw [card_singleton] at this; rw [h4e, card_empty]; omega
     . have h3e : f c3 ∩ B3 = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => h3b ((mem_singleton.mp (hsub3 hu)) ▸ (mem_filter.mp (mem_inter.mp hu).1).2)
       have := card_le_card hsub4; rw [card_singleton] at this; rw [h3e, card_empty]; omega
   have hB3_4 : B3.card = 4 := by rw [hB3_eq, card_insert_of_notMem hb0_nf2m, hc2_3]
   have hsub : insert x1 (B3 ∪ ((f c3 \ B3) ∪ (f c4 \ B3))) ⊆ act :=
     insert_subset (hact_of x1 c1 hx1_1).1 (union_subset hB3_sub (union_subset (fun u hu => (hact_of u c3 (mem_filter.mp (mem_sdiff.mp hu).1).2).1)
       (fun u hu => (hact_of u c4 (mem_filter.mp (mem_sdiff.mp hu).1).2).1)))
   have hx1_ni : x1 ∉ B3 ∪ ((f c3 \ B3) ∪ (f c4 \ B3)) := fun h => by
     rcases mem_union.mp h with hB | h34'
     . exact hx1_nB hB
     . rcases mem_union.mp h34' with h3 | h4
       . exact hx1n3 (mem_filter.mp (mem_sdiff.mp h3).1).2
       . exact hx1n4 (mem_filter.mp (mem_sdiff.mp h4).1).2
   have hdj_BW : Disjoint B3 ((f c3 \ B3) ∪ (f c4 \ B3)) :=
     disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, disjoint_sdiff_self_right⟩
   have hc := (card_le_card hsub).trans hact_le9
   rw [card_insert_of_notMem hx1_ni, card_union_of_disjoint hdj_BW, card_union_of_disjoint hdj34W] at hc
   have s3 := card_sdiff_add_card_inter (f c3) B3
   have s4 := card_sdiff_add_card_inter (f c4) B3
   omega
 by_cases hb0_nf2 : c2 ∉ forb4' b0
 ·
   by_cases h3G : (f c3 ∩ Good4).Nonempty
   . exact hM9' c3 c4 rfl h34 hc3_3 h3G hb0_nf2 hv0_nf3
   . rw [not_nonempty_iff_eq_empty] at h3G
     obtain ⟨hx1G, hx1n3, hb0n34, hu3p⟩ := hno3G_info h3G
     have hb0v0 : b0 ≠ v0 := fun h => hb0_n2 (h ▸ hv0_2)
     have hW3_f4 : ∀ u ∈ f c3 \ B3, c4 ∈ forb4' u := fun u hu => by
       by_contra hunf4
       have hu3 := (mem_filter.mp (mem_sdiff.mp hu).1).2; have hunB := (mem_sdiff.mp hu).2
       have hup := hu3p u hu
       have hb0u : b0 ≠ u := fun h => hunB (h ▸ hb0_B)
       have hv0u : v0 ≠ u := fun h => hunB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
       have hm1 := move1_props hSc hSd hb0_1 hb0_n2 hb0_nf2
       let S1 := update Sch b0 (insert c2 ((Sch b0).erase c1))
       have hS1_v0 : S1 v0 = Sch v0 := update_of_ne hb0v0.symm _ _
       have hS1_u : S1 u = Sch u := update_of_ne hb0u.symm _ _
       have hch := chain2_props hm1.1 hm1.2.1 hv0u h23 h24 h34
         (by change c2 ∈ S1 v0; rw [hS1_v0]; exact hv0_2)
         (by change c3 ∉ S1 v0; rw [hS1_v0]; exact hv0_n3) hv0_nf3
         (by change c3 ∈ S1 u; rw [hS1_u]; exact hu3)
         (by change c4 ∉ S1 u; rw [hS1_u]; exact hup.2.2) hunf4
       let S2 := update (update S1 v0 (insert c3 ((S1 v0).erase c2))) u
         (insert c4 ((update S1 v0 (insert c3 ((S1 v0).erase c2)) u).erase c3))
       have hload : ∀ c : Fin 4, (univ.filter fun w => c ∈ S2 w).card =
           if c = c1 then (f c1).card - 1 else if c = c4 then (f c4).card + 1 else (f c).card := fun c => by
         rw [hch.2.2.2.1 c]
         by_cases hc2 : c = c2
         . subst hc2; rw [if_pos rfl, if_neg h12.symm, if_neg h24, hm1.2.2.2.1 c, if_neg h12.symm, if_pos rfl]; change (f c).card + 1 - 1 = (f c).card; omega
         . rw [if_neg hc2]
           by_cases hc4 : c = c4
           . subst hc4; rw [if_pos rfl, if_neg h14.symm, if_pos rfl, hm1.2.2.2.1 c, if_neg h14.symm, if_neg h24.symm]
           . rw [if_neg hc4, hm1.2.2.2.1 c]
             by_cases hc1 : c = c1
             . subst hc1; rw [if_pos rfl, if_pos rfl]
             . rw [if_neg hc1, if_neg hc1, if_neg hc2, if_neg hc4]
       have hE_diff : ∀ c : Fin 4, (univ.filter fun w => c ∈ S2 w).card ^ 2 =
           if c = c1 then ((f c1).card - 1) ^ 2 else if c = c4 then ((f c4).card + 1) ^ 2 else (f c).card ^ 2 := fun c => by
         rw [hload c]; split_ifs <;> rfl
       have hE_eq_or_lt : ((f c4).card <= 2 -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ S2 v).card ^ 2) < (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2)) /\ ((f c4).card = 3 -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ S2 v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2)) := by
         have hS2E : (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ S2 v).card ^ 2) = ((f c1).card - 1) ^ 2 + (f c2).card ^ 2 + (f c3).card ^ 2 + ((f c4).card + 1) ^ 2 := by
           rw [hu4, sum_insert (by simp [h12, h13, h14]), sum_insert (by simp [h23, h24]), sum_pair h34]
           rw [hE_diff c1, hE_diff c2, hE_diff c3, hE_diff c4]
           simp only [ite_true, if_neg h12.symm, if_neg h13.symm, if_neg h14.symm, if_neg h24, if_neg h34]; ring
         have hSE : (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) = (f c1).card ^ 2 + (f c2).card ^ 2 + (f c3).card ^ 2 + (f c4).card ^ 2 := by
           rw [hu4, sum_insert (by simp [h12, h13, h14]), sum_insert (by simp [h23, h24]), sum_pair h34]; ring
         constructor <;> intro h <;> rw [hS2E, hSE, hc1_4] <;> nlinarith
       by_cases hc4_le2 : (f c4).card <= 2
       . have := hE_eq_or_lt.1 hc4_le2; have := hE_min S2 hch.1 hch.2.1; omega
       . have hc43 : (f c4).card = 3 := by omega
         by_cases h4G : (f c4 ∩ Good4).Nonempty
         . obtain ⟨g4, hg4⟩ := h4G
           obtain ⟨u2, hu2⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < ((f c3 \ B3).erase u).card)
           obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < (f c1 ∩ f c2).card)
           have hv1_ne_b0 : v1 ≠ b0 := fun h => hb0_n2 (h ▸ (mem_filter.mp (mem_inter.mp hv1).2).2)
           have hv1_ne_v0 : v1 ≠ v0 := fun h => hv0_n1 (h ▸ (mem_filter.mp (mem_inter.mp hv1).1).2)
           have hv1_ne_u : v1 ≠ u := fun h => hunB (hf2_B (h ▸ (mem_inter.mp hv1).2))
           have hu2_ne_b0 : u2 ≠ b0 := fun h => (mem_sdiff.mp (mem_erase.mp hu2).2).2 (h ▸ hb0_B)
           have hu2_ne_v0 : u2 ≠ v0 := fun h => (mem_sdiff.mp (mem_erase.mp hu2).2).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
           have hx1_ne_b0 : x1 ≠ b0 := fun h => hx1_nB (h ▸ hb0_B)
           have hx1_ne_v0 : x1 ≠ v0 := fun h => hx1_nB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
           have hx1_ne_u : x1 ≠ u := fun h => hx1n3 (h ▸ hu3)
           exact win_perm_of_lexG hg_min hnot_perm S2 hch.1 hch.2.1 (hE_eq_or_lt.2 hc43)
             (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hch.1
               c4 c3 c2 c1 h34.symm h24.symm h14.symm h23.symm h13.symm h12.symm
               (by rw [hload c4, if_neg h14.symm, if_pos rfl]; omega)
               (by rw [hload c3, if_neg h13.symm, if_neg h34]; omega)
               (by rw [hload c2, if_neg h12.symm, if_neg h24]; omega)
               (by rw [hload c1, if_pos rfl]; omega)
               ⟨g4, by
                 have : g4 ∈ univ.filter fun w => c4 ∈ S2 w := by
                   rw [hch.2.2.1 c4, if_neg h24.symm, if_neg h34.symm, if_pos rfl]
                   refine mem_insert_of_mem ?_
                   rw [hm1.2.2.1 c4, if_neg h14.symm, if_neg h24.symm]; exact (mem_inter.mp hg4).1
                 exact (mem_filter.mp this).2, (mem_inter.mp hg4).2⟩
               (Or.inr ⟨u2, by dsimp only [S2, S1]; rw [update_of_ne (mem_erase.mp hu2).1, update_of_ne hu2_ne_v0, update_of_ne hu2_ne_b0]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hu2).2).1).2, Or.inl (mem_sdiff.mp (mem_erase.mp hu2).2).2⟩)
               (Or.inr ⟨v1, by dsimp only [S2, S1]; rw [update_of_ne hv1_ne_u, update_of_ne hv1_ne_v0, update_of_ne hv1_ne_b0]; exact (mem_filter.mp (mem_inter.mp hv1).2).2,
                 Or.inr (Or.inr (by dsimp only [S2, S1]; rw [update_of_ne hv1_ne_u, update_of_ne hv1_ne_v0, update_of_ne hv1_ne_b0]; exact (mem_filter.mp (mem_inter.mp hv1).1).2))⟩)
               (Or.inr ⟨x1, by dsimp only [S2, S1]; rw [update_of_ne hx1_ne_u, update_of_ne hx1_ne_v0, update_of_ne hx1_ne_b0]; exact hx1_1, Or.inl hx1_nB⟩))
         . rw [not_nonempty_iff_eq_empty] at h4G; exact hboth_noG_absurd hc43 h3G h4G
     by_cases hb0_3 : c3 ∈ Sch b0
     ·
       obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (f c3 \ B3).card)
       have hu1_3 := (mem_filter.mp (mem_sdiff.mp hu1).1).2; have hu1_nB := (mem_sdiff.mp hu1).2
       have hu1p := hu3p u1 hu1
       have hu1_nf1 : c1 ∉ forb4' u1 := fun hf1 => by
         have hsub : ({c1, c2, c4} : Finset (Fin 4)) ⊆ forb4' u1 := by
           intro c hc; simp only [mem_insert, mem_singleton] at hc
           rcases hc with rfl | rfl | rfl; exact hf1; exact hf3_W_S4 u1 hu1; exact hW3_f4 u1 hu1
         have hc := (card_le_card hsub).trans (hforb_le2 u1 (hact_of u1 c3 hu1_3).1)
         rw [card_insert_of_notMem (by simp [h12, h14]), card_pair h24] at hc; omega
       have hb0u1 : b0 ≠ u1 := fun h => hu1_nB (h ▸ hb0_B)
       have hv0u1 : v0 ≠ u1 := fun h => hu1_nB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
       have hcy := cycle3_fin4_props hSc hSd hb0v0 hb0u1 hv0u1 h12 h13 h23 hb0_1 hb0_n2 hb0_nf2 hv0_2 hv0_n3 hv0_nf3 hu1_3 hu1p.2.1 hu1_nf1
       let S1 := update Sch b0 (insert c2 ((Sch b0).erase c1))
       let S2 := update S1 v0 (insert c3 ((S1 v0).erase c2))
       let S3 := update S2 u1 (insert c1 ((S2 u1).erase c3))
       obtain ⟨u2, hu2⟩ := card_pos.mp (by rw [card_erase_of_mem hu1]; omega : 0 < ((f c3 \ B3).erase u1).card)
       have hx1b0 : x1 ≠ b0 := fun h => hx1_nB (h ▸ hb0_B)
       have hx1v0 : x1 ≠ v0 := fun h => hx1_nB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
       have hx1u1 : x1 ≠ u1 := fun h => hx1n3 (h ▸ hu1_3)
       have hu2b0 : u2 ≠ b0 := fun h => (mem_sdiff.mp (mem_erase.mp hu2).2).2 (h ▸ hb0_B)
       have hu2v0 : u2 ≠ v0 := fun h => (mem_sdiff.mp (mem_erase.mp hu2).2).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
       have hco_good' : (univ.filter fun w => c4 ∈ S3 w).card <= 2 \/
           ∃ w, c4 ∈ S3 w /\ (w ∉ B3 \/ 2 <= (N3 w ∩ S4 c4).card \/ c2 ∈ S3 w \/ c3 ∈ S3 w) := by
         rcases hc4_good with hle2 | ⟨w, hw4, hwok⟩
         . exact Or.inl (by rw [hcy.2.2.2.1 c4]; exact hle2)
         . refine Or.inr ⟨w, ?_, ?_⟩
           . have : w ∈ univ.filter fun y => c4 ∈ S3 y := by
               rw [hcy.2.2.1 c4, if_neg h14.symm, if_neg h24.symm, if_neg h34.symm]; exact mem_filter.mpr ⟨mem_univ _, hw4⟩
             exact (mem_filter.mp this).2
           . rcases hwok with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
       exact win_perm_of_lexG hg_min hnot_perm S3 hcy.1 hcy.2.1 hcy.2.2.2.2
         (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hcy.1
           c1 c4 c2 c3 h14 h12 h13 h24.symm h34.symm h23
           (by rw [hcy.2.2.2.1 c1]; exact hc1_4)
           (by rw [hcy.2.2.2.1 c4]; exact hc4_le3)
           (by rw [hcy.2.2.2.1 c2]; change (f c2).card <= 3; omega)
           (by rw [hcy.2.2.2.1 c3]; change (f c3).card <= 3; omega)
           ⟨x1, by dsimp only [S3, S2, S1]; rw [update_of_ne hx1u1, update_of_ne hx1v0, update_of_ne hx1b0]; exact hx1_1, hx1G⟩
           hco_good'
           (Or.inr ⟨b0, by dsimp only [S3, S2, S1]; rw [update_of_ne hb0u1, update_of_ne hb0v0, update_self]; exact mem_insert_self _ _,
             Or.inr (Or.inr (by dsimp only [S3, S2, S1]; rw [update_of_ne hb0u1, update_of_ne hb0v0, update_self]; exact mem_insert_of_mem (mem_erase.mpr ⟨h13.symm, hb0_3⟩)))⟩)
           (Or.inr ⟨u2, by dsimp only [S3, S2, S1]; rw [update_of_ne (mem_erase.mp hu2).1, update_of_ne hu2v0, update_of_ne hu2b0]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hu2).2).1).2, Or.inl (mem_sdiff.mp (mem_erase.mp hu2).2).2⟩))
     ·
       have hW3_3 : (f c3 \ B3).card = 3 := by
         have h0 : f c3 ∩ B3 = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
           have huB := hB3_eq ▸ (mem_inter.mp hu).2
           rcases mem_insert.mp huB with rfl | h2
           . exact hb0_3 (mem_filter.mp (mem_inter.mp hu).1).2
           . exact disjoint_left.mp hdj23 h2 (mem_inter.mp hu).1
         have := card_sdiff_add_card_inter (f c3) B3; rw [h0, card_empty] at this; omega
       have hv0_nf4 : c4 ∉ forb4' v0 := fun hf4 => by
         have hsub : insert v0 ((f c1 ∩ f c2) ∪ (f c3 \ B3)) ⊆ act ∩ S4 c4 := fun u hu => by
           rcases mem_insert.mp hu with hu_eq | hrest
           . rw [hu_eq]; exact mem_inter.mpr ⟨hB3_sub (hf2_B (mem_filter.mpr ⟨mem_univ _, hv0_2⟩)), (hforb_iff v0 c4).mp hf4⟩
           . rcases mem_union.mp hrest with h12m | h3m
             . exact mem_inter.mpr ⟨hB3_sub (hf2_B (mem_inter.mp h12m).2), (hforb_iff u c4).mp (h12_f34 u h12m).2⟩
             . exact mem_inter.mpr ⟨(hact_of u c3 (mem_filter.mp (mem_sdiff.mp h3m).1).2).1, (hforb_iff u c4).mp (hW3_f4 u h3m)⟩
         have hv0_ni : v0 ∉ (f c1 ∩ f c2) ∪ (f c3 \ B3) := fun h => by
           rcases mem_union.mp h with h12m | h3m
           . exact hv0_n1 (mem_filter.mp (mem_inter.mp h12m).1).2
           . exact (mem_sdiff.mp h3m).2 (hf2_B (mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
         have hdj : Disjoint (f c1 ∩ f c2) (f c3 \ B3) := disjoint_left.mpr fun u h12m h3m =>
           (mem_sdiff.mp h3m).2 (hf2_B (mem_inter.mp h12m).2)
         have hc := (card_le_card hsub).trans (hS4_le5 c4)
         rw [card_insert_of_notMem hv0_ni, card_union_of_disjoint hdj, hf12_eq2, hW3_3] at hc; omega
       by_cases hc4_le2 : (f c4).card <= 2
       ·
         have hm := move1_props hSc hSd hv0_2 hv0_n4 hv0_nf4
         by_cases hc4_le1 : (f c4).card <= 1
         . have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
         . let Sch' := update Sch v0 (insert c4 ((Sch v0).erase c2))
           obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (f c3 \ B3).card)
           have hx1v0 : x1 ≠ v0 := fun h => hx1_nB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
           have hu1v0 : u1 ≠ v0 := fun h => (mem_sdiff.mp hu1).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
           have h4_peel : (univ.filter fun w => c4 ∈ Sch' w).card <= 2 \/
               ∃ w, c4 ∈ Sch' w /\ (w ∉ B3 \/ 2 <= (N3 w ∩ S4 c4).card \/ c2 ∈ Sch' w) := by
             by_cases h4B : f c4 ⊆ B3
             . exfalso
               have hsub : f c4 ⊆ {b0} := fun u hu => by
                 have huB := hB3_eq ▸ h4B hu
                 rcases mem_insert.mp huB with rfl | h2; exact mem_singleton_self _; exact absurd hu (disjoint_left.mp hdj24 h2)
               have := card_le_card hsub; rw [card_singleton] at this; omega
             . obtain ⟨w, hw4, hwnB⟩ : ∃ w ∈ f c4, w ∉ B3 := by
                 by_contra hall; push Not at hall; exact h4B hall
               have hwv0 : w ≠ v0 := fun h => hwnB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
               exact Or.inr ⟨w, by dsimp only [Sch']; rw [update_of_ne hwv0]; exact (mem_filter.mp hw4).2, Or.inl hwnB⟩
           exact win_perm_of_lexG hg_min hnot_perm Sch' hm.1 hm.2.1 (hm.2.2.2.2.1 (by change (f c4).card + 1 = (f c2).card; omega))
             (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hm.1
               c1 c3 c4 c2 h13 h14 h12 h34 h23.symm h24.symm
               (by rw [hm.2.2.2.1 c1, if_neg h12, if_neg h14]; exact hc1_4)
               (by rw [hm.2.2.2.1 c3, if_neg h23.symm, if_neg h34]; change (f c3).card <= 3; omega)
               (by rw [hm.2.2.2.1 c4, if_neg h24.symm, if_pos rfl]; change (f c4).card + 1 <= 3; omega)
               (by rw [hm.2.2.2.1 c2, if_pos rfl]; change (f c2).card - 1 <= 3; omega)
               ⟨x1, by dsimp only [Sch']; rw [update_of_ne hx1v0]; exact hx1_1, hx1G⟩
               (Or.inr ⟨u1, by dsimp only [Sch']; rw [update_of_ne hu1v0]; exact (mem_filter.mp (mem_sdiff.mp hu1).1).2, Or.inl (mem_sdiff.mp hu1).2⟩)
               h4_peel
               (Or.inl (by rw [hm.2.2.2.1 c2, if_pos rfl]; change (f c2).card - 1 <= 2; omega)))
       . have hc43 : (f c4).card = 3 := by omega
         by_cases h4G : (f c4 ∩ Good4).Nonempty
         . exact hM9' c4 c3 (by ext c; simp [or_comm]) h34.symm hc43 h4G hb0_nf2 hv0_nf4
         . rw [not_nonempty_iff_eq_empty] at h4G; exact hboth_noG_absurd hc43 h3G h4G
 ·
   push Not at hb0_nf2
   have hb0_feq : forb4' b0 = {c2} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb0_nf2) (by rw [card_singleton]; exact hb0_f_le1)).symm
   have hb0_nf3 : c3 ∉ forb4' b0 := by rw [hb0_feq, mem_singleton]; exact h23.symm
   have hb0_nf4 : c4 ∉ forb4' b0 := by rw [hb0_feq, mem_singleton]; exact h24.symm
   have hb0_n34 : ¬ (c3 ∈ Sch b0 /\ c4 ∈ Sch b0) := fun ⟨h3, h4⟩ => by
     have hr3 : rem b0 = 3 := by
       have hsub : ({c1, c3, c4} : Finset (Fin 4)) ⊆ Sch b0 := by
         intro c hc; simp only [mem_insert, mem_singleton] at hc
         rcases hc with rfl | rfl | rfl; exact hb0_1; exact h3; exact h4
       have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [h13, h14]), card_pair h34, hSc b0] at hc
       have := hrem_le3 b0; omega
     exact notMem_empty c2 (hB3_rem3_forb b0 hb0_B hr3 ▸ hb0_nf2)
   have hM4_b0 : ∀ cj co : Fin 4, ({cj, co} : Finset (Fin 4)) = {c3, c4} -> cj ≠ co -> (f cj).card = 3 ->
       (f cj ∩ Good4).Nonempty -> cj ∉ Sch b0 -> False := fun cj co hset hjco hcj3' hjG hb0nj => by
     have ⟨h1j, h1o, h2j, h2o, hco_le3', hco_g', hb0nfj⟩ :
         c1 ≠ cj /\ c1 ≠ co /\ c2 ≠ cj /\ c2 ≠ co /\ (f co).card <= 3 /\
         ((f co).card <= 2 \/ ∃ u, co ∈ Sch u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 co).card)) /\ cj ∉ forb4' b0 := by
       have hj : cj = c3 \/ cj = c4 := by have : cj ∈ ({c3, c4} : Finset (Fin 4)) := hset ▸ mem_insert_self _ _; simpa using this
       have ho : co = c3 \/ co = c4 := by have : co ∈ ({c3, c4} : Finset (Fin 4)) := hset ▸ mem_insert_of_mem (mem_singleton_self _); simpa using this
       rcases hj with rfl | rfl <;> rcases ho with rfl | rfl
       . exact absurd rfl hjco
       . exact ⟨h13, h14, h23, h24, hc4_le3, hc4_good, hb0_nf3⟩
       . exact ⟨h14, h13, h24, h23, by omega, hc3_good, hb0_nf4⟩
       . exact absurd rfl hjco
     obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < (f c1 ∩ f c2).card)
     exact tier3_eq1_win_M4 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hSc hSd
       hg_min hnot_perm c1 c2 cj co h12 h1j h1o h2j h2o hjco hc1_4 hc2_3 hcj3' hco_le3' hco_g'
       b0 hb0_1 hb0nj hb0nfj (Or.inl hjG)
       ⟨v1, hv1, fun h => hb0_n2 (h ▸ (mem_filter.mp (mem_inter.mp hv1).2).2)⟩
       ⟨x1, hx1_m, fun h => hx1_nB (h ▸ hb0_B)⟩
   by_cases hc4_le2 : (f c4).card <= 2
   . have hb0_4 : c4 ∈ Sch b0 := by
       by_contra hn4
       have hm := move1_props hSc hSd hb0_1 hn4 hb0_nf4
       have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
     have hb0_n3 : c3 ∉ Sch b0 := fun h3 => hb0_n34 ⟨h3, hb0_4⟩
     have h3G : f c3 ∩ Good4 = ∅ := by
       by_contra hne; exact hM4_b0 c3 c4 rfl h34 hc3_3 (nonempty_iff_ne_empty.mpr hne) hb0_n3
     obtain ⟨_, _, _, hu3p⟩ := hno3G_info h3G
     have hW3_3 : (f c3 \ B3).card = 3 := by
       have h0 : f c3 ∩ B3 = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
         have huB := hB3_eq ▸ (mem_inter.mp hu).2
         rcases mem_insert.mp huB with rfl | h2
         . exact hb0_n3 (mem_filter.mp (mem_inter.mp hu).1).2
         . exact disjoint_left.mp hdj23 h2 (mem_inter.mp hu).1
       have := card_sdiff_add_card_inter (f c3) B3; rw [h0, card_empty] at this; omega
     have hW3_f4 : ∀ u ∈ f c3 \ B3, c4 ∈ forb4' u := fun u hu => by
       by_contra hunf4
       have hu3 := (mem_filter.mp (mem_sdiff.mp hu).1).2; have hup := hu3p u hu
       have hb0u : b0 ≠ u := fun h => (mem_sdiff.mp hu).2 (h ▸ hb0_B)
       have hlt := chain2_energy_lt hSc hSd hb0u h13 h14 h34 hb0_1 hb0_n3 hb0_nf3 hu3 hup.2.2 hunf4
         (by change (f c4).card + 2 <= (f c1).card; omega)
       have hch := chain2_props hSc hSd hb0u h13 h14 h34 hb0_1 hb0_n3 hb0_nf3 hu3 hup.2.2 hunf4
       have := hE_min _ hch.1 hch.2.1; omega
     have hv0_nf4 : c4 ∉ forb4' v0 := fun hf4 => by
       have hsub : insert v0 ((f c1 ∩ f c2) ∪ (f c3 \ B3)) ⊆ act ∩ S4 c4 := fun u hu => by
         rcases mem_insert.mp hu with hu_eq | hrest
         . rw [hu_eq]; exact mem_inter.mpr ⟨hB3_sub (hf2_B (mem_filter.mpr ⟨mem_univ _, hv0_2⟩)), (hforb_iff v0 c4).mp hf4⟩
         . rcases mem_union.mp hrest with h12m | h3m
           . exact mem_inter.mpr ⟨hB3_sub (hf2_B (mem_inter.mp h12m).2), (hforb_iff u c4).mp (h12_f34 u h12m).2⟩
           . exact mem_inter.mpr ⟨(hact_of u c3 (mem_filter.mp (mem_sdiff.mp h3m).1).2).1, (hforb_iff u c4).mp (hW3_f4 u h3m)⟩
       have hv0_ni : v0 ∉ (f c1 ∩ f c2) ∪ (f c3 \ B3) := fun h => by
         rcases mem_union.mp h with h12m | h3m
         . exact hv0_n1 (mem_filter.mp (mem_inter.mp h12m).1).2
         . exact (mem_sdiff.mp h3m).2 (hf2_B (mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
       have hdj : Disjoint (f c1 ∩ f c2) (f c3 \ B3) := disjoint_left.mpr fun u h12m h3m =>
         (mem_sdiff.mp h3m).2 (hf2_B (mem_inter.mp h12m).2)
       have hc := (card_le_card hsub).trans (hS4_le5 c4)
       rw [card_insert_of_notMem hv0_ni, card_union_of_disjoint hdj, hf12_eq2, hW3_3] at hc; omega
     have hm := move1_props hSc hSd hv0_2 hv0_n4 hv0_nf4
     by_cases hc4_le1 : (f c4).card <= 1
     . have hlt := hm.2.2.2.2.2 (by change (f c4).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
     ·
       let Sch' := update Sch v0 (insert c4 ((Sch v0).erase c2))
       obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (f c3 \ B3).card)
       obtain ⟨hx1G, _, _, _⟩ := hno3G_info h3G
       have hx1v0 : x1 ≠ v0 := fun h => hx1_nB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
       have hu1v0 : u1 ≠ v0 := fun h => (mem_sdiff.mp hu1).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
       have h4_peel : (univ.filter fun w => c4 ∈ Sch' w).card <= 2 \/
           ∃ w, c4 ∈ Sch' w /\ (w ∉ B3 \/ 2 <= (N3 w ∩ S4 c4).card \/ c2 ∈ Sch' w) := by
         obtain ⟨w, hw4, hwnB⟩ : ∃ w ∈ f c4, w ∉ B3 := by
           by_contra hall; push Not at hall
           have hsub : f c4 ⊆ {b0} := fun u hu => by
             have huB := hB3_eq ▸ hall u hu
             rcases mem_insert.mp huB with rfl | h2; exact mem_singleton_self _; exact absurd hu (disjoint_left.mp hdj24 h2)
           have := card_le_card hsub; rw [card_singleton] at this; omega
         have hwv0 : w ≠ v0 := fun h => hwnB (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
         exact Or.inr ⟨w, by dsimp only [Sch']; rw [update_of_ne hwv0]; exact (mem_filter.mp hw4).2, Or.inl hwnB⟩
       exact win_perm_of_lexG hg_min hnot_perm Sch' hm.1 hm.2.1 (hm.2.2.2.2.1 (by change (f c4).card + 1 = (f c2).card; omega))
         (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hm.1
           c1 c3 c4 c2 h13 h14 h12 h34 h23.symm h24.symm
           (by rw [hm.2.2.2.1 c1, if_neg h12, if_neg h14]; exact hc1_4)
           (by rw [hm.2.2.2.1 c3, if_neg h23.symm, if_neg h34]; change (f c3).card <= 3; omega)
           (by rw [hm.2.2.2.1 c4, if_neg h24.symm, if_pos rfl]; change (f c4).card + 1 <= 3; omega)
           (by rw [hm.2.2.2.1 c2, if_pos rfl]; change (f c2).card - 1 <= 3; omega)
           ⟨x1, by dsimp only [Sch']; rw [update_of_ne hx1v0]; exact hx1_1, hx1G⟩
           (Or.inr ⟨u1, by dsimp only [Sch']; rw [update_of_ne hu1v0]; exact (mem_filter.mp (mem_sdiff.mp hu1).1).2, Or.inl (mem_sdiff.mp hu1).2⟩)
           h4_peel
           (Or.inl (by rw [hm.2.2.2.1 c2, if_pos rfl]; change (f c2).card - 1 <= 2; omega)))
   ·
     have hc43 : (f c4).card = 3 := by omega
     by_cases hb0_3 : c3 ∈ Sch b0
     . have hb0_n4 : c4 ∉ Sch b0 := fun h4 => hb0_n34 ⟨hb0_3, h4⟩
       have h4G : f c4 ∩ Good4 = ∅ := by
         by_contra hne; exact hM4_b0 c4 c3 (by ext c; simp [or_comm]) h34.symm hc43 (nonempty_iff_ne_empty.mpr hne) hb0_n4
       by_cases h3G : (f c3 ∩ Good4).Nonempty
       ·
         have hW4_3 : (f c4 \ B3).card = 3 := by
           have h0 : f c4 ∩ B3 = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
             have huB := hB3_eq ▸ (mem_inter.mp hu).2
             rcases mem_insert.mp huB with rfl | h2
             . exact hb0_n4 (mem_filter.mp (mem_inter.mp hu).1).2
             . exact disjoint_left.mp hdj24 h2 (mem_inter.mp hu).1
           have := card_sdiff_add_card_inter (f c4) B3; rw [h0, card_empty] at this; omega
         have hW4_n3 : ∀ u ∈ f c4 \ B3, c3 ∉ Sch u /\ c2 ∉ Sch u := fun u hu => by
           have hu4m := (mem_filter.mp (mem_sdiff.mp hu).1).2; have hunB := (mem_sdiff.mp hu).2
           have hunG : u ∉ Good4 := fun hG => notMem_empty u (h4G ▸ mem_inter.mpr ⟨(mem_sdiff.mp hu).1, hG⟩)
           have hr1 : rem u = 1 := by
             have hva := hact_of u c4 hu4m; have hr := hG4_rem2_B3 u hva.1 hunG
             by_contra hne; exact hunB (hr.2 (by omega)).2
           exact ⟨fun h3 => by have := card_le_card (insert_subset h3 (singleton_subset_iff.mpr hu4m)); rw [card_pair h34, hSc u, hr1] at this; omega,
             fun h2 => hunB (hf2_B (mem_filter.mpr ⟨mem_univ _, h2⟩))⟩
         have hW4_f3 : ∀ u ∈ f c4 \ B3, c3 ∈ forb4' u := fun u hu => by
           by_contra hunf3
           have hu4m := (mem_filter.mp (mem_sdiff.mp hu).1).2; have hunB := (mem_sdiff.mp hu).2
           have hb0u : b0 ≠ u := fun h => hunB (h ▸ hb0_B)
           have hch := chain2_props hSc hSd hb0u h14 h13 h34.symm hb0_1 hb0_n4 hb0_nf4 hu4m (hW4_n3 u hu).1 hunf3
           let Sch' := update (update Sch b0 (insert c4 ((Sch b0).erase c1))) u
             (insert c3 ((update Sch b0 (insert c4 ((Sch b0).erase c1)) u).erase c4))
           obtain ⟨g3, hg3⟩ := h3G
           obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < (f c1 ∩ f c2).card)
           obtain ⟨u', hu'⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < ((f c4 \ B3).erase u).card)
           have hv1b0 : v1 ≠ b0 := fun h => hb0_n2 (h ▸ (mem_filter.mp (mem_inter.mp hv1).2).2)
           have hv1u : v1 ≠ u := fun h => hunB (hf2_B (h ▸ (mem_inter.mp hv1).2))
           have hx1b0 : x1 ≠ b0 := fun h => hx1_nB (h ▸ hb0_B)
           have hx1u : x1 ≠ u := fun h => by
             have hx1G : x1 ∈ Good4 := by
               obtain ⟨g, hg⟩ := hg1_ex
               by_cases hgB : g ∈ B3
               . exfalso
                 have hg1m := (mem_filter.mp (mem_inter.mp hg).1).2; have hgG := (mem_inter.mp hg).2
                 have hva := hact_of g c1 hg1m; have hBp := (hB3_iff g hva.1 hva.2).mp hgB
                 have hr3 : rem g = 3 := by
                   rcases (hG4_iff g hva.1).mp hgG with h | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
                   . exact h
                   . exact absurd hA hBp.1
                   . exact absurd ⟨hV, ht⟩ hBp.2
                 have hg4 : c4 ∈ Sch g := by
                   by_contra hn4
                   have h2 : c2 ∈ Sch g := by
                     by_contra hn2
                     have hsub : Sch g ⊆ {c1, c3} := fun c hc => by
                       have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
                       simp only [mem_insert, mem_singleton] at this ⊢
                       rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact absurd hc hn2; exact Or.inr rfl; exact absurd hc hn4
                     have := card_le_card hsub; rw [card_pair h13, hSc g, hr3] at this; omega
                   have hsub : Sch g ⊆ {c1, c2} := fun c hc => by
                     have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := hu4 ▸ mem_univ c
                     simp only [mem_insert, mem_singleton] at this ⊢
                     rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
                     exact absurd (mem_filter.mpr ⟨mem_univ g, hc⟩) (disjoint_left.mp hdj23 (mem_filter.mpr ⟨mem_univ g, h2⟩))
                     exact absurd hc hn4
                   have := card_le_card hsub; rw [card_pair h12, hSc g, hr3] at this; omega
                 exact notMem_empty g (h4G ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hg4⟩, hgG⟩)
               . exact (mem_singleton.mp (hx1_eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hg).1, hgB⟩)) ▸ (mem_inter.mp hg).2
             exact notMem_empty x1 (h4G ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h ▸ hu4m⟩, hx1G⟩)
           have hu'b0 : u' ≠ b0 := fun h => (mem_sdiff.mp (mem_erase.mp hu').2).2 (h ▸ hb0_B)
           exact win_perm_of_lexG hg_min hnot_perm Sch' hch.1 hch.2.1 (hch.2.2.2.2 (by change (f c3).card + 1 = (f c1).card; omega))
             (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hch.1
               c3 c4 c2 c1 h34 h23.symm h13.symm h24.symm h14.symm h12.symm
               (by rw [hch.2.2.2.1 c3, if_neg h13.symm, if_pos rfl]; change (f c3).card + 1 = 4; omega)
               (by rw [hch.2.2.2.1 c4, if_neg h14.symm, if_neg h34.symm]; change (f c4).card <= 3; omega)
               (by rw [hch.2.2.2.1 c2, if_neg h12.symm, if_neg h23]; change (f c2).card <= 3; omega)
               (by rw [hch.2.2.2.1 c1, if_pos rfl]; change (f c1).card - 1 <= 3; omega)
               ⟨g3, by
                 have : g3 ∈ univ.filter fun w => c3 ∈ Sch' w := by
                   rw [hch.2.2.1 c3, if_neg h13.symm, if_neg h34, if_pos rfl]; exact mem_insert_of_mem (mem_inter.mp hg3).1
                 exact (mem_filter.mp this).2, (mem_inter.mp hg3).2⟩
               (Or.inr ⟨u', by dsimp only [Sch']; rw [update_of_ne (mem_erase.mp hu').1, update_of_ne hu'b0]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hu').2).1).2, Or.inl (mem_sdiff.mp (mem_erase.mp hu').2).2⟩)
               (Or.inr ⟨v1, by dsimp only [Sch']; rw [update_of_ne hv1u, update_of_ne hv1b0]; exact (mem_filter.mp (mem_inter.mp hv1).2).2,
                 Or.inr (Or.inr (by dsimp only [Sch']; rw [update_of_ne hv1u, update_of_ne hv1b0]; exact (mem_filter.mp (mem_inter.mp hv1).1).2))⟩)
               (Or.inr ⟨x1, by dsimp only [Sch']; rw [update_of_ne hx1u, update_of_ne hx1b0]; exact hx1_1, Or.inl hx1_nB⟩))
         obtain ⟨u, hu, hunf2⟩ : ∃ u ∈ f c4 \ B3, c2 ∉ forb4' u := by
           by_contra hall; push Not at hall
           have hdj34W : Disjoint (f c3 \ B3) (f c4 \ B3) := disjoint_left.mpr fun w h3 h4 =>
             (hW4_n3 w h4).1 (mem_filter.mp (mem_sdiff.mp h3).1).2
           have hsub : insert b0 ((f c3 \ B3) ∪ (f c4 \ B3)) ⊆ act ∩ S4 c2 := fun w hw => by
             rcases mem_insert.mp hw with hw_eq | hrest
             . rw [hw_eq]; exact mem_inter.mpr ⟨hB3_sub hb0_B, (hforb_iff b0 c2).mp hb0_nf2⟩
             . rcases mem_union.mp hrest with h3 | h4
               . exact mem_inter.mpr ⟨(hact_of w c3 (mem_filter.mp (mem_sdiff.mp h3).1).2).1, (hforb_iff w c2).mp (hf3_W_S4 w h3)⟩
               . exact mem_inter.mpr ⟨(hact_of w c4 (mem_filter.mp (mem_sdiff.mp h4).1).2).1, (hforb_iff w c2).mp (hall w h4)⟩
           have hb0_ni : b0 ∉ (f c3 \ B3) ∪ (f c4 \ B3) := fun h => by
             rcases mem_union.mp h with h3 | h4; exact (mem_sdiff.mp h3).2 hb0_B; exact (mem_sdiff.mp h4).2 hb0_B
           have hc := (card_le_card hsub).trans (hS4_le5 c2)
           rw [card_insert_of_notMem hb0_ni, card_union_of_disjoint hdj34W, hW4_3] at hc; omega
         have hv0b0 : v0 ≠ b0 := fun h => hb0_n2 (h ▸ hv0_2)
         have hv0u : v0 ≠ u := fun h => (mem_sdiff.mp hu).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
         have hb0u : b0 ≠ u := fun h => (mem_sdiff.mp hu).2 (h ▸ hb0_B)
         have hcy := cycle3_fin4_props hSc hSd hv0b0 hv0u hb0u h23 h24 h34 hv0_2 hv0_n3 hv0_nf3 hb0_3 hb0_n4 hb0_nf4
           (mem_filter.mp (mem_sdiff.mp hu).1).2 (hW4_n3 u hu).2 hunf2
         let S1 := update Sch v0 (insert c3 ((Sch v0).erase c2))
         let S2 := update S1 b0 (insert c4 ((S1 b0).erase c3))
         let S3 := update S2 u (insert c2 ((S2 u).erase c4))
         obtain ⟨g1, hg1⟩ := hg1_ex
         obtain ⟨u3, hu3m⟩ := card_pos.mp (by omega : 0 < (f c3 \ B3).card)
         obtain ⟨u4', hu4'⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < ((f c4 \ B3).erase u).card)
         have hu3_v0 : u3 ≠ v0 := fun h => (mem_sdiff.mp hu3m).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
         have hu3_b0 : u3 ≠ b0 := fun h => (mem_sdiff.mp hu3m).2 (h ▸ hb0_B)
         have hu3_u : u3 ≠ u := fun h => (hW4_n3 u hu).1 (h ▸ (mem_filter.mp (mem_sdiff.mp hu3m).1).2)
         have hu4'_v0 : u4' ≠ v0 := fun h => (mem_sdiff.mp (mem_erase.mp hu4').2).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
         have hu4'_b0 : u4' ≠ b0 := fun h => (mem_sdiff.mp (mem_erase.mp hu4').2).2 (h ▸ hb0_B)
         exact win_perm_of_lexG hg_min hnot_perm S3 hcy.1 hcy.2.1 hcy.2.2.2.2
           (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hcy.1
             c1 c2 c3 c4 h12 h13 h14 h23 h24 h34
             (by rw [hcy.2.2.2.1 c1]; exact hc1_4)
             (by rw [hcy.2.2.2.1 c2]; change (f c2).card <= 3; omega)
             (by rw [hcy.2.2.2.1 c3]; change (f c3).card <= 3; omega)
             (by rw [hcy.2.2.2.1 c4]; change (f c4).card <= 3; omega)
             ⟨g1, by
               have : g1 ∈ univ.filter fun w => c1 ∈ S3 w := by
                 rw [hcy.2.2.1 c1, if_neg h12, if_neg h13, if_neg h14]; exact (mem_inter.mp hg1).1
               exact (mem_filter.mp this).2, (mem_inter.mp hg1).2⟩
             (Or.inr ⟨u, by dsimp only [S3]; rw [update_self]; exact mem_insert_self _ _, Or.inl (mem_sdiff.mp hu).2⟩)
             (Or.inr ⟨u3, by dsimp only [S3, S2, S1]; rw [update_of_ne hu3_u, update_of_ne hu3_b0, update_of_ne hu3_v0]; exact (mem_filter.mp (mem_sdiff.mp hu3m).1).2, Or.inl (mem_sdiff.mp hu3m).2⟩)
             (Or.inr ⟨u4', by dsimp only [S3, S2, S1]; rw [update_of_ne (mem_erase.mp hu4').1, update_of_ne hu4'_b0, update_of_ne hu4'_v0]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hu4').2).1).2, Or.inl (mem_sdiff.mp (mem_erase.mp hu4').2).2⟩))
       . rw [not_nonempty_iff_eq_empty] at h3G; exact hboth_noG_absurd hc43 h3G h4G
     ·
       have h3G : f c3 ∩ Good4 = ∅ := by
         by_contra hne; exact hM4_b0 c3 c4 rfl h34 hc3_3 (nonempty_iff_ne_empty.mpr hne) hb0_3
       obtain ⟨hx1G, hx1n3, _, hu3p⟩ := hno3G_info h3G
       by_cases h4G : (f c4 ∩ Good4).Nonempty
       ·
         have hW3_3 : (f c3 \ B3).card = 3 := by
           have h0 : f c3 ∩ B3 = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
             have huB := hB3_eq ▸ (mem_inter.mp hu).2
             rcases mem_insert.mp huB with rfl | h2
             . exact hb0_3 (mem_filter.mp (mem_inter.mp hu).1).2
             . exact disjoint_left.mp hdj23 h2 (mem_inter.mp hu).1
           have := card_sdiff_add_card_inter (f c3) B3; rw [h0, card_empty] at this; omega
         have hW3_f4 : ∀ u ∈ f c3 \ B3, c4 ∈ forb4' u := fun u hu => by
           by_contra hunf4
           have hu3 := (mem_filter.mp (mem_sdiff.mp hu).1).2; have hunB := (mem_sdiff.mp hu).2
           have hb0u : b0 ≠ u := fun h => hunB (h ▸ hb0_B)
           have hch := chain2_props hSc hSd hb0u h13 h14 h34 hb0_1 hb0_3 hb0_nf3 hu3 (hu3p u hu).2.2 hunf4
           let Sch' := update (update Sch b0 (insert c3 ((Sch b0).erase c1))) u
             (insert c4 ((update Sch b0 (insert c3 ((Sch b0).erase c1)) u).erase c3))
           obtain ⟨g4, hg4⟩ := h4G
           obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < (f c1 ∩ f c2).card)
           obtain ⟨u2, hu2⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < ((f c3 \ B3).erase u).card)
           have hv1b0 : v1 ≠ b0 := fun h => hb0_n2 (h ▸ (mem_filter.mp (mem_inter.mp hv1).2).2)
           have hv1u : v1 ≠ u := fun h => hunB (hf2_B (h ▸ (mem_inter.mp hv1).2))
           have hx1b0 : x1 ≠ b0 := fun h => hx1_nB (h ▸ hb0_B)
           have hx1u : x1 ≠ u := fun h => hx1n3 (h ▸ hu3)
           have hu2b0 : u2 ≠ b0 := fun h => (mem_sdiff.mp (mem_erase.mp hu2).2).2 (h ▸ hb0_B)
           exact win_perm_of_lexG hg_min hnot_perm Sch' hch.1 hch.2.1 (hch.2.2.2.2 (by change (f c4).card + 1 = (f c1).card; omega))
             (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hch.1
               c4 c3 c2 c1 h34.symm h24.symm h14.symm h23.symm h13.symm h12.symm
               (by rw [hch.2.2.2.1 c4, if_neg h14.symm, if_pos rfl]; change (f c4).card + 1 = 4; omega)
               (by rw [hch.2.2.2.1 c3, if_neg h13.symm, if_neg h34]; change (f c3).card <= 3; omega)
               (by rw [hch.2.2.2.1 c2, if_neg h12.symm, if_neg h24]; change (f c2).card <= 3; omega)
               (by rw [hch.2.2.2.1 c1, if_pos rfl]; change (f c1).card - 1 <= 3; omega)
               ⟨g4, by
                 have : g4 ∈ univ.filter fun w => c4 ∈ Sch' w := by
                   rw [hch.2.2.1 c4, if_neg h14.symm, if_neg h34.symm, if_pos rfl]; exact mem_insert_of_mem (mem_inter.mp hg4).1
                 exact (mem_filter.mp this).2, (mem_inter.mp hg4).2⟩
               (Or.inr ⟨u2, by dsimp only [Sch']; rw [update_of_ne (mem_erase.mp hu2).1, update_of_ne hu2b0]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hu2).2).1).2, Or.inl (mem_sdiff.mp (mem_erase.mp hu2).2).2⟩)
               (Or.inr ⟨v1, by dsimp only [Sch']; rw [update_of_ne hv1u, update_of_ne hv1b0]; exact (mem_filter.mp (mem_inter.mp hv1).2).2,
                 Or.inr (Or.inr (by dsimp only [Sch']; rw [update_of_ne hv1u, update_of_ne hv1b0]; exact (mem_filter.mp (mem_inter.mp hv1).1).2))⟩)
               (Or.inr ⟨x1, by dsimp only [Sch']; rw [update_of_ne hx1u, update_of_ne hx1b0]; exact hx1_1, Or.inl hx1_nB⟩))
         have hv0_nf4 : c4 ∉ forb4' v0 := fun hf4 => by
           have hsub : insert v0 ((f c1 ∩ f c2) ∪ (f c3 \ B3)) ⊆ act ∩ S4 c4 := fun u hu => by
             rcases mem_insert.mp hu with hu_eq | hrest
             . rw [hu_eq]; exact mem_inter.mpr ⟨hB3_sub (hf2_B (mem_filter.mpr ⟨mem_univ _, hv0_2⟩)), (hforb_iff v0 c4).mp hf4⟩
             . rcases mem_union.mp hrest with h12m | h3m
               . exact mem_inter.mpr ⟨hB3_sub (hf2_B (mem_inter.mp h12m).2), (hforb_iff u c4).mp (h12_f34 u h12m).2⟩
               . exact mem_inter.mpr ⟨(hact_of u c3 (mem_filter.mp (mem_sdiff.mp h3m).1).2).1, (hforb_iff u c4).mp (hW3_f4 u h3m)⟩
           have hv0_ni : v0 ∉ (f c1 ∩ f c2) ∪ (f c3 \ B3) := fun h => by
             rcases mem_union.mp h with h12m | h3m
             . exact hv0_n1 (mem_filter.mp (mem_inter.mp h12m).1).2
             . exact (mem_sdiff.mp h3m).2 (hf2_B (mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
           have hdj : Disjoint (f c1 ∩ f c2) (f c3 \ B3) := disjoint_left.mpr fun u h12m h3m =>
             (mem_sdiff.mp h3m).2 (hf2_B (mem_inter.mp h12m).2)
           have hc := (card_le_card hsub).trans (hS4_le5 c4)
           rw [card_insert_of_notMem hv0_ni, card_union_of_disjoint hdj, hf12_eq2, hW3_3] at hc; omega
         have hW4_ge2 : 2 <= (f c4 \ B3).card := by
           have h1 : (f c2 ∪ (f c4 ∩ B3)).card <= 4 := (card_le_card (union_subset hf2_B inter_subset_right)).trans hB3_le4
           rw [card_union_of_disjoint (hdj24.mono_right inter_subset_left), hc2_3] at h1
           have := card_sdiff_add_card_inter (f c4) B3; omega
         obtain ⟨w, hw, hwnf2⟩ : ∃ w ∈ f c4 \ B3, c2 ∉ forb4' w := by
           by_contra hall; push Not at hall
           have hdj34W : Disjoint (f c3 \ B3) (f c4 \ B3) := disjoint_left.mpr fun u h3 h4 =>
             (hu3p u h3).2.2 (mem_filter.mp (mem_sdiff.mp h4).1).2
           have hsub : insert b0 ((f c3 \ B3) ∪ (f c4 \ B3)) ⊆ act ∩ S4 c2 := fun u hu => by
             rcases mem_insert.mp hu with hu_eq | hrest
             . rw [hu_eq]; exact mem_inter.mpr ⟨hB3_sub hb0_B, (hforb_iff b0 c2).mp hb0_nf2⟩
             . rcases mem_union.mp hrest with h3 | h4
               . exact mem_inter.mpr ⟨(hact_of u c3 (mem_filter.mp (mem_sdiff.mp h3).1).2).1, (hforb_iff u c2).mp (hf3_W_S4 u h3)⟩
               . exact mem_inter.mpr ⟨(hact_of u c4 (mem_filter.mp (mem_sdiff.mp h4).1).2).1, (hforb_iff u c2).mp (hall u h4)⟩
           have hb0_ni : b0 ∉ (f c3 \ B3) ∪ (f c4 \ B3) := fun h => by
             rcases mem_union.mp h with h3 | h4; exact (mem_sdiff.mp h3).2 hb0_B; exact (mem_sdiff.mp h4).2 hb0_B
           have hc := (card_le_card hsub).trans (hS4_le5 c2)
           rw [card_insert_of_notMem hb0_ni, card_union_of_disjoint hdj34W, hW3_3] at hc; omega
         have hv0w : v0 ≠ w := fun h => (mem_sdiff.mp hw).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
         have hwn2 : c2 ∉ Sch w := fun h2 => (mem_sdiff.mp hw).2 (hf2_B (mem_filter.mpr ⟨mem_univ _, h2⟩))
         have hsw := swap2_props hSc hSd hv0w h24 hv0_2 hv0_n4 hv0_nf4 (mem_filter.mp (mem_sdiff.mp hw).1).2 hwn2 hwnf2
         let Sch' := update (update Sch v0 (insert c4 ((Sch v0).erase c2))) w
           (insert c2 ((update Sch v0 (insert c4 ((Sch v0).erase c2)) w).erase c4))
         obtain ⟨g1, hg1⟩ := hg1_ex
         obtain ⟨u3, hu3m⟩ := card_pos.mp (by omega : 0 < (f c3 \ B3).card)
         obtain ⟨w', hw'⟩ := card_pos.mp (by rw [card_erase_of_mem hw]; omega : 0 < ((f c4 \ B3).erase w).card)
         have hu3_v0 : u3 ≠ v0 := fun h => (mem_sdiff.mp hu3m).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
         have hu3_w : u3 ≠ w := fun h => (hu3p u3 hu3m).2.2 (h ▸ (mem_filter.mp (mem_sdiff.mp hw).1).2)
         have hw'_v0 : w' ≠ v0 := fun h => (mem_sdiff.mp (mem_erase.mp hw').2).2 (hf2_B (h ▸ mem_filter.mpr ⟨mem_univ _, hv0_2⟩))
         exact win_perm_of_lexG hg_min hnot_perm Sch' hsw.1 hsw.2.1 hsw.2.2.2.2
           (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hsw.1
             c1 c2 c3 c4 h12 h13 h14 h23 h24 h34
             (by rw [hsw.2.2.2.1 c1]; exact hc1_4)
             (by rw [hsw.2.2.2.1 c2]; change (f c2).card <= 3; omega)
             (by rw [hsw.2.2.2.1 c3]; change (f c3).card <= 3; omega)
             (by rw [hsw.2.2.2.1 c4]; change (f c4).card <= 3; omega)
             ⟨g1, by
               have : g1 ∈ univ.filter fun u => c1 ∈ Sch' u := by
                 rw [hsw.2.2.1 c1, if_neg h12, if_neg h14]; exact (mem_inter.mp hg1).1
               exact (mem_filter.mp this).2, (mem_inter.mp hg1).2⟩
             (Or.inr ⟨w, by dsimp only [Sch']; rw [update_self]; exact mem_insert_self _ _, Or.inl (mem_sdiff.mp hw).2⟩)
             (Or.inr ⟨u3, by dsimp only [Sch']; rw [update_of_ne hu3_w, update_of_ne hu3_v0]; exact (mem_filter.mp (mem_sdiff.mp hu3m).1).2, Or.inl (mem_sdiff.mp hu3m).2⟩)
             (Or.inr ⟨w', by dsimp only [Sch']; rw [update_of_ne (mem_erase.mp hw').1, update_of_ne hw'_v0]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hw').2).1).2, Or.inl (mem_sdiff.mp (mem_erase.mp hw').2).2⟩))
       . rw [not_nonempty_iff_eq_empty] at h4G; exact hboth_noG_absurd hc43 h3G h4G
lemma tier3_c4_eq1
   {act Vstar OutStar tight2 A_big A_last t5 B3 Good4 Good4_always : Finset (Fin 13)}
   {d3 rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)}
   {S4 : Fin 4 -> Finset (Fin 13)} {forb4' : Fin 13 -> Finset (Fin 4)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hact_le9 : act.card <= 9) (ht5_3 : t5.card = 3)
   (hsum20 : ∑ v ∈ act, (6 - 2 * d3 v) <= 20)
   (hd3_act : ∀ v ∈ act, d3 v <= 2)
   (hAbig_sub : A_big ⊆ act) (hAbig_d1 : ∀ v ∈ A_big, d3 v <= 1)
   (hAbig_ge2_of_G4_rem3 : ∀ g1 g2 : Fin 13, g1 ≠ g2 -> g1 ∈ Good4 -> g2 ∈ Good4 ->
     rem g1 = 3 -> rem g2 = 3 -> ∀ c : Fin 4, g1 ∈ S4 c -> g2 ∈ S4 c -> g1 ∉ A_big /\ g2 ∉ A_big /\ 2 <= A_big.card)
   (hAl_sub : A_last ⊆ act \ t5)
   (hAl_5_or : A_last.card = 5 \/ (act \ t5).card <= A_last.card + 1)
   (hAl_d1 : ∀ v ∈ act \ t5, d3 v <= 1 -> v ∈ A_last)
   (hB3_sub : B3 ⊆ act) (hB3_djA : Disjoint B3 A_last)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_sum8 : ∑ v ∈ B3, rem v <= 8)
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hG4_iff : ∀ v ∈ act, v ∈ Good4 ↔ rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4a_iff : ∀ v ∈ act, v ∈ Good4_always ↔ (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v))
   (hG4_d3_le1 : ∀ v ∈ Good4, d3 v <= 1)
   (hG4_S4_unique : ∀ v ∈ Good4, ∀ c1 c2 : Fin 4, c1 ≠ c2 -> v ∈ S4 c1 -> v ∉ S4 c2)
   (hG4_rem2_B3 : ∀ v ∈ act, v ∉ Good4 -> rem v <= 2 /\ (rem v = 2 -> v ∉ A_last /\ v ∈ B3))
   (hB3_rem3_forb : ∀ v ∈ B3, rem v = 3 -> forb4' v = ∅)
   (ht5_d1_forb : ∀ v ∈ act, d3 v = 1 -> v ∈ t5 -> forb4' v = ∅)
   (ht5_d3_pos : ∀ v ∈ t5, 1 <= d3 v)
   (ht5_D1_le1 : (t5.filter fun v => d3 v <= 1).card <= 1)
   (hD1_B3_rem2 : ∀ v ∈ B3, d3 v <= 1 -> 2 <= rem v)
   (hforb_iff : ∀ v c, c ∈ forb4' v ↔ v ∈ S4 c)
   (hforb_le2 : ∀ v ∈ act, (forb4' v).card <= 2)
   (hF2_le2 : ((act.filter fun v => (forb4' v).card = 2) \ A_last).card <= 2)
   (hS4_le5 : ∀ c : Fin 4, (act ∩ S4 c).card <= 5)
   (hS12_le3 : ∀ i j : Fin 4, i ≠ j -> (S4 i ∩ S4 j ∩ act).card <= 3)
   (hrem_le3 : ∀ v, rem v <= 3)
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   (Sch : Fin 13 -> Finset (Fin 4))
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   (hE_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) <= (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2))
   (hg_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) ->
     lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch <=
       lexG tight2 A_last B3 Good4 Good4_always N3 S4 Sch')
   (hnot_perm : ¬ permOk tight2 A_last N3 S4 Sch)
   (hld_le4 : ∀ c : Fin 4, (univ.filter fun v => c ∈ Sch v).card <= 4)
   (hC4_1 : (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch v).card = 4).card = 1)
   (hC4_ok : C4_ok B3 Good4 Good4_always N3 S4 Sch) :
   False := by
 let f : Fin 4 -> Finset (Fin 13) := fun c => univ.filter fun v => c ∈ Sch v
 let C4 := univ.filter fun c : Fin 4 => (f c).card = 4
 change C4.card = 1 at hC4_1
 have hld_le4' : ∀ c : Fin 4, (f c).card <= 4 := hld_le4
 have hB3_le4 : B3.card <= 4 := B3_card_le4 hact_le9 ht5_3 hAl_sub hAl_5_or hB3_sub hB3_djA
 obtain ⟨c1, hC4_eq⟩ := card_eq_one.mp hC4_1
 have hc1_C4 : c1 ∈ C4 := hC4_eq ▸ mem_singleton_self c1
 have hc1_4 : (f c1).card = 4 := (mem_filter.mp hc1_C4).2
 obtain ⟨c2, c3, c4, h12, h13, h14, h23, h24, h34, hu4⟩ := exists_other3_fin4 c1
 have hc_le3 : ∀ c : Fin 4, c ≠ c1 -> (f c).card <= 3 := fun c hne => by
   have h4 := hld_le4' c
   have hne4 : (f c).card ≠ 4 := fun h => hne (mem_singleton.mp (hC4_eq ▸ mem_filter.mpr ⟨mem_univ c, h⟩))
   omega
 have hc2_le3 := hc_le3 c2 h12.symm
 have hc3_le3 := hc_le3 c3 h13.symm
 have hc4_le3 := hc_le3 c4 h14.symm
 have hg1_ex : (f c1 ∩ Good4).Nonempty := by
   obtain ⟨ca, cb, _, hcov, haG, hb_ok⟩ := hC4_ok
   rcases hcov c1 hc1_4 with rfl | rfl
   . exact haG hc1_4
   . obtain ⟨⟨g, hg, hgok⟩, _⟩ := hb_ok hc1_4
     have hgG : g ∈ Good4 := by
       rcases hgok with hga | ⟨hG, _⟩
       . have hr : 1 <= rem g := by rw [← hSc g]; exact card_pos.mpr ⟨c1, hg⟩
         exact (hG4_iff g (hSch_act g hr)).mpr (by rcases (hG4a_iff g (hSch_act g hr)).mp hga with ⟨h3, _⟩ | hvt; exact Or.inl h3; exact Or.inr (Or.inr hvt))
       . exact hG
     exact ⟨g, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hg⟩, hgG⟩⟩
 have hbad0 : (univ.filter fun c : Fin 4 =>
     (univ.filter fun v => c ∈ Sch v).card = 4 /\
     (univ.filter fun v => c ∈ Sch v) ∩ Good4 = ∅).card = 0 :=
   (C4_ok_of_single4 (B3 := B3) (Good4 := Good4) (Good4_always := Good4_always) (N3 := N3) (S4 := S4) c1
     (fun c hne h4 => by have := hc_le3 c hne; change (f c).card = 4 at h4; omega) hg1_ex).2
 let GoodAlone : Fin 4 -> Prop := fun c => (f c).card <= 2 \/ ∃ v, c ∈ Sch v /\ (v ∉ B3 \/ 2 <= (N3 v ∩ S4 c).card)
 have hbad_props : ∀ c : Fin 4, c ≠ c1 -> ¬ GoodAlone c -> (f c).card = 3 /\ f c ⊆ B3 := fun c hne hng => by
   have hle3 := hc_le3 c hne
   dsimp only [GoodAlone] at hng; push Not at hng
   exact ⟨by omega, fun v hv => (hng.2 v (mem_filter.mp hv).2).1⟩
 have hbad1_close : ∀ cb ca co : Fin 4,
     c1 ≠ cb -> c1 ≠ ca -> c1 ≠ co -> cb ≠ ca -> cb ≠ co -> ca ≠ co ->
     (univ : Finset (Fin 4)) = {c1, cb, ca, co} ->
     ¬ GoodAlone cb -> GoodAlone ca -> GoodAlone co -> False :=
   fun cb ca co h1b h1a h1o hba hbo hao hu4' hnb haG hoG => by
     have ⟨hcb3, hcbB⟩ := hbad_props cb h1b.symm hnb
     have hca_le3 := hc_le3 ca h1a.symm
     have hco_le3 := hc_le3 co h1o.symm
     have ⟨g1, hg1⟩ := hg1_ex
     by_cases hm_a : (f cb ∩ f ca).Nonempty
     . obtain ⟨v, hv⟩ := hm_a
       exact hnot_perm (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hSc
         c1 co cb ca h1o h1b h1a hbo.symm hao.symm hba hc1_4 hco_le3 (by change (f cb).card <= 3; omega) hca_le3
         ⟨g1, (mem_filter.mp (mem_inter.mp hg1).1).2, (mem_inter.mp hg1).2⟩
         (by rcases hoG with h | ⟨u, hu1, hu2⟩; exact Or.inl h; exact Or.inr ⟨u, hu1, hu2.imp id Or.inl⟩)
         (Or.inr ⟨v, (mem_filter.mp (mem_inter.mp hv).1).2, Or.inr (Or.inr (mem_filter.mp (mem_inter.mp hv).2).2)⟩)
         haG)
     . by_cases hm_o : (f cb ∩ f co).Nonempty
       . obtain ⟨v, hv⟩ := hm_o
         exact hnot_perm (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hSc
           c1 ca cb co h1a h1b h1o hba.symm hao hbo hc1_4 hca_le3 (by change (f cb).card <= 3; omega) hco_le3
           ⟨g1, (mem_filter.mp (mem_inter.mp hg1).1).2, (mem_inter.mp hg1).2⟩
           (by rcases haG with h | ⟨u, hu1, hu2⟩; exact Or.inl h; exact Or.inr ⟨u, hu1, hu2.imp id Or.inl⟩)
           (Or.inr ⟨v, (mem_filter.mp (mem_inter.mp hv).1).2, Or.inr (Or.inr (mem_filter.mp (mem_inter.mp hv).2).2)⟩)
           hoG)
       ·
         have hdj_ba : Disjoint (f cb) (f ca) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hm_a)
         have hdj_bo : Disjoint (f cb) (f co) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hm_o)
         have h1b_ne : (f c1 ∩ f cb).Nonempty := by
           by_contra he; rw [not_nonempty_iff_eq_empty] at he
           have hsub : f cb ⊆ B3.filter fun v => rem v = 1 := fun v hv => by
             refine mem_filter.mpr ⟨hcbB hv, ?_⟩
             have hsubS : Sch v ⊆ {cb} := fun c hc => by
               have : c ∈ ({c1, cb, ca, co} : Finset (Fin 4)) := hu4' ▸ mem_univ c
               simp only [mem_insert, mem_singleton] at this ⊢
               rcases this with rfl | rfl | rfl | rfl
               . exact absurd (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hc⟩, hv⟩) (he ▸ notMem_empty v)
               . rfl
               . exact absurd (mem_filter.mpr ⟨mem_univ v, hc⟩) (disjoint_left.mp hdj_ba hv)
               . exact absurd (mem_filter.mpr ⟨mem_univ v, hc⟩) (disjoint_left.mp hdj_bo hv)
             have h1 := card_le_card hsubS; rw [card_singleton, hSc v] at h1
             have hpos : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨cb, (mem_filter.mp hv).2⟩
             omega
           have := (card_le_card hsub).trans hB3_1_le2; omega
         have hW1_pos : 1 <= (f c1 \ B3).card := by
           by_contra h0; push Not at h0
           have h1B : f c1 ⊆ B3 := fun v hv => by
             by_contra hnB; have : 0 < (f c1 \ B3).card := card_pos.mpr ⟨v, mem_sdiff.mpr ⟨hv, hnB⟩⟩; omega
           have hB4 : f c1 = B3 := eq_of_subset_of_card_le h1B (by rw [hc1_4]; exact hB3_le4)
           have hg1_B : g1 ∈ B3 := hB4 ▸ (mem_inter.mp hg1).1
           have hg1_n2 : cb ∉ Sch g1 := fun h2 => by
             have hrg1 : 1 <= rem g1 := by rw [← hSc g1]; exact card_pos.mpr ⟨cb, h2⟩
             have hg1a : g1 ∈ act := hSch_act g1 hrg1
             have hBp := (hB3_iff g1 hg1a hrg1).mp hg1_B
             have hsubS : Sch g1 ⊆ {c1, cb} := fun c hc => by
               have : c ∈ ({c1, cb, ca, co} : Finset (Fin 4)) := hu4' ▸ mem_univ c
               simp only [mem_insert, mem_singleton] at this ⊢
               rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
               exact absurd (mem_filter.mpr ⟨mem_univ g1, hc⟩) (disjoint_left.mp hdj_ba (mem_filter.mpr ⟨mem_univ g1, h2⟩))
               exact absurd (mem_filter.mpr ⟨mem_univ g1, hc⟩) (disjoint_left.mp hdj_bo (mem_filter.mpr ⟨mem_univ g1, h2⟩))
             have hr2 : rem g1 <= 2 := by have := card_le_card hsubS; rw [card_pair h1b, hSc g1] at this; exact this
             rcases (hG4_iff g1 hg1a).mp (mem_inter.mp hg1).2 with h3 | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
             . omega
             . exact hBp.1 hA
             . exact hBp.2 ⟨hV, ht⟩
           have hg1_r3 : rem g1 = 3 := by
             have hrg1 : 1 <= rem g1 := by rw [← hSc g1]; exact card_pos.mpr ⟨c1, (mem_filter.mp (mem_inter.mp hg1).1).2⟩
             have hg1a : g1 ∈ act := hSch_act g1 hrg1
             have hBp := (hB3_iff g1 hg1a hrg1).mp hg1_B
             rcases (hG4_iff g1 hg1a).mp (mem_inter.mp hg1).2 with h3 | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
             . exact h3
             . exact absurd hA hBp.1
             . exact absurd ⟨hV, ht⟩ hBp.2
           have hg1_nfcb : g1 ∉ f cb := fun h => hg1_n2 (mem_filter.mp h).2
           have hB_eq : B3 = insert g1 (f cb) := (eq_of_subset_of_card_le (insert_subset hg1_B hcbB)
             (by rw [card_insert_of_notMem hg1_nfcb, hcb3]; exact hB3_le4)).symm
           have hsum9 : 9 <= ∑ v ∈ B3, rem v := by
             rw [hB_eq, sum_insert hg1_nfcb, hg1_r3]
             have h6 : 6 <= ∑ v ∈ f cb, rem v := by
               calc 6 = ∑ _v ∈ f cb, 2 := by rw [sum_const, smul_eq_mul, hcb3]
                 _ <= _ := sum_le_sum fun v hv => by
                   have hv_f1 : v ∈ f c1 := hB4.symm ▸ hcbB hv
                   have hv1 : c1 ∈ Sch v := (mem_filter.mp hv_f1).2
                   have := card_le_card (insert_subset hv1 (singleton_subset_iff.mpr (mem_filter.mp hv).2))
                   rw [card_pair h1b, hSc v] at this; exact this
             omega
           omega
         have hnonblock : ∀ cj ck : Fin 4, ({cj, ck} : Finset (Fin 4)) = {ca, co} -> cj ≠ ck ->
             (∃ v ∈ f cb, cj ∉ forb4' v) -> (f cj).card = 3 /\ ∀ w ∈ f cj \ B3, cb ∈ forb4' w :=
           fun cj ck hset hjck ⟨v, hv, hvnfj⟩ => by
             have ⟨h1j, h1k, hbj, hbk, hcj_le3, hck_le3, hdj_bj, hdj_bk, hckG⟩ :
                 c1 ≠ cj /\ c1 ≠ ck /\ cb ≠ cj /\ cb ≠ ck /\ (f cj).card <= 3 /\ (f ck).card <= 3 /\
                 Disjoint (f cb) (f cj) /\ Disjoint (f cb) (f ck) /\ GoodAlone ck := by
               have hj : cj = ca \/ cj = co := by have : cj ∈ ({ca, co} : Finset (Fin 4)) := hset ▸ mem_insert_self _ _; simpa using this
               have hk : ck = ca \/ ck = co := by have : ck ∈ ({ca, co} : Finset (Fin 4)) := hset ▸ mem_insert_of_mem (mem_singleton_self _); simpa using this
               rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
               . exact absurd rfl hjck
               . exact ⟨h1a, h1o, hba, hbo, hca_le3, hco_le3, hdj_ba, hdj_bo, hoG⟩
               . exact ⟨h1o, h1a, hbo, hba, hco_le3, hca_le3, hdj_bo, hdj_ba, haG⟩
               . exact absurd rfl hjck
             have hvnj : cj ∉ Sch v := fun hj => disjoint_left.mp hdj_bj hv (mem_filter.mpr ⟨mem_univ _, hj⟩)
             have hcj3 : (f cj).card = 3 := by
               by_contra hne
               have hm := move1_props hSc hSd (mem_filter.mp hv).2 hvnj hvnfj
               by_cases hle1 : (f cj).card <= 1
               . have hlt := hm.2.2.2.2.2 (by change (f cj).card + 2 <= (f cb).card; omega); have := hE_min _ hm.1 hm.2.1; omega
               ·
                 let Sch' := update Sch v (insert cj ((Sch v).erase cb))
                 have hg1v : g1 ≠ v := fun h => by
                   have hB := hcbB hv
                   have hrv : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨cb, (mem_filter.mp hv).2⟩
                   have hva : v ∈ act := hSch_act v hrv
                   have hBp := (hB3_iff v hva hrv).mp hB
                   have hsubS : Sch v ⊆ {c1, cb} := fun c hc => by
                     have : c ∈ ({c1, cb, ca, co} : Finset (Fin 4)) := hu4' ▸ mem_univ c
                     simp only [mem_insert, mem_singleton] at this ⊢
                     rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
                     exact absurd (mem_filter.mpr ⟨mem_univ v, hc⟩) (disjoint_left.mp hdj_ba hv)
                     exact absurd (mem_filter.mpr ⟨mem_univ v, hc⟩) (disjoint_left.mp hdj_bo hv)
                   have hr2 : rem v <= 2 := by have := card_le_card hsubS; rw [card_pair h1b, hSc v] at this; exact this
                   rcases (hG4_iff v hva).mp (h ▸ (mem_inter.mp hg1).2) with h3 | ⟨_, hA⟩ | ⟨hV, ht, _, _⟩
                   . omega
                   . exact hBp.1 hA
                   . exact hBp.2 ⟨hV, ht⟩
                 have hpeel_j : (univ.filter fun u => cj ∈ Sch' u).card <= 2 \/
                     ∃ u, cj ∈ Sch' u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 cj).card \/ ck ∈ Sch' u \/ cb ∈ Sch' u) := by
                   by_cases hsubB : f cj ⊆ B3
                   . exfalso
                     have h1 : (f cb ∪ f cj).card <= 4 := (card_le_card (union_subset hcbB hsubB)).trans hB3_le4
                     rw [card_union_of_disjoint hdj_bj, hcb3] at h1; omega
                   . obtain ⟨w, hwj, hwnB⟩ : ∃ w ∈ f cj, w ∉ B3 := by by_contra hall; push Not at hall; exact hsubB hall
                     have hwv : w ≠ v := fun h => hwnB (h ▸ hcbB hv)
                     exact Or.inr ⟨w, by dsimp only [Sch']; rw [update_of_ne hwv]; exact (mem_filter.mp hwj).2, Or.inl hwnB⟩
                 have hpeel_k : (univ.filter fun u => ck ∈ Sch' u).card <= 2 \/
                     ∃ u, ck ∈ Sch' u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 ck).card \/ cb ∈ Sch' u) := by
                   rcases hckG with hle2 | ⟨u, huk, huok⟩
                   . exact Or.inl (by rw [hm.2.2.2.1 ck, if_neg hbk.symm, if_neg hjck.symm]; exact hle2)
                   . refine Or.inr ⟨u, ?_, ?_⟩
                     . have : u ∈ univ.filter fun x => ck ∈ Sch' x := by
                         rw [hm.2.2.1 ck, if_neg hbk.symm, if_neg hjck.symm]; exact mem_filter.mpr ⟨mem_univ _, huk⟩
                       exact (mem_filter.mp this).2
                     . rcases huok with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
                 exact win_perm_of_lexG hg_min hnot_perm Sch' hm.1 hm.2.1 (hm.2.2.2.2.1 (by change (f cj).card + 1 = (f cb).card; omega))
                   (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hm.1
                     c1 cj ck cb h1j h1k h1b hjck hbj.symm hbk.symm
                     (by rw [hm.2.2.2.1 c1, if_neg h1b, if_neg h1j]; exact hc1_4)
                     (by rw [hm.2.2.2.1 cj, if_neg hbj.symm, if_pos rfl]; change (f cj).card + 1 <= 3; omega)
                     (by rw [hm.2.2.2.1 ck, if_neg hbk.symm, if_neg hjck.symm]; exact hck_le3)
                     (by rw [hm.2.2.2.1 cb, if_pos rfl]; change (f cb).card - 1 <= 3; omega)
                     ⟨g1, by dsimp only [Sch']; rw [update_of_ne hg1v]; exact (mem_filter.mp (mem_inter.mp hg1).1).2, (mem_inter.mp hg1).2⟩
                     hpeel_j hpeel_k
                     (Or.inl (by rw [hm.2.2.2.1 cb, if_pos rfl]; change (f cb).card - 1 <= 2; omega)))
             refine ⟨hcj3, fun w hw => ?_⟩
             by_contra hwnfb
             have hWj_ge2 : 2 <= (f cj \ B3).card := by
               have h1 : (f cb ∪ (f cj ∩ B3)).card <= 4 := (card_le_card (union_subset hcbB inter_subset_right)).trans hB3_le4
               rw [card_union_of_disjoint (hdj_bj.mono_right inter_subset_left), hcb3] at h1
               have := card_sdiff_add_card_inter (f cj) B3; omega
             have hvw : v ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ hcbB hv)
             have hwnb : cb ∉ Sch w := fun hb => (mem_sdiff.mp hw).2 (hcbB (mem_filter.mpr ⟨mem_univ _, hb⟩))
             have hsw := swap2_props hSc hSd hvw hbj (mem_filter.mp hv).2 hvnj hvnfj (mem_filter.mp (mem_sdiff.mp hw).1).2 hwnb hwnfb
             let Sch' := update (update Sch v (insert cj ((Sch v).erase cb))) w
               (insert cb ((update Sch v (insert cj ((Sch v).erase cb)) w).erase cj))
             obtain ⟨w', hw'⟩ := card_pos.mp (by rw [card_erase_of_mem hw]; omega : 0 < ((f cj \ B3).erase w).card)
             have hw'v : w' ≠ v := fun h => (mem_sdiff.mp (mem_erase.mp hw').2).2 (h ▸ hcbB hv)
             have hpeel_k : (univ.filter fun u => ck ∈ Sch' u).card <= 2 \/
                 ∃ u, ck ∈ Sch' u /\ (u ∉ B3 \/ 2 <= (N3 u ∩ S4 ck).card) := by
               rcases hckG with hle2 | ⟨u, huk, huok⟩
               . exact Or.inl (by rw [hsw.2.2.2.1 ck]; exact hle2)
               . refine Or.inr ⟨u, ?_, huok⟩
                 have : u ∈ univ.filter fun x => ck ∈ Sch' x := by
                   rw [hsw.2.2.1 ck, if_neg hbk.symm, if_neg hjck.symm]; exact mem_filter.mpr ⟨mem_univ _, huk⟩
                 exact (mem_filter.mp this).2
             exact win_perm_of_lexG hg_min hnot_perm Sch' hsw.1 hsw.2.1 hsw.2.2.2.2
               (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hsw.1
                 c1 cb cj ck h1b h1j h1k hbj hbk hjck
                 (by rw [hsw.2.2.2.1 c1]; exact hc1_4)
                 (by rw [hsw.2.2.2.1 cb]; change (f cb).card <= 3; omega)
                 (by rw [hsw.2.2.2.1 cj]; change (f cj).card <= 3; omega)
                 (by rw [hsw.2.2.2.1 ck]; exact hck_le3)
                 ⟨g1, by
                   have : g1 ∈ univ.filter fun x => c1 ∈ Sch' x := by
                     rw [hsw.2.2.1 c1, if_neg h1b, if_neg h1j]; exact (mem_inter.mp hg1).1
                   exact (mem_filter.mp this).2, (mem_inter.mp hg1).2⟩
                 (Or.inr ⟨w, by dsimp only [Sch']; rw [update_self]; exact mem_insert_self _ _, Or.inl (mem_sdiff.mp hw).2⟩)
                 (Or.inr ⟨w', by dsimp only [Sch']; rw [update_of_ne (mem_erase.mp hw').1, update_of_ne hw'v]; exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hw').2).1).2, Or.inl (mem_sdiff.mp (mem_erase.mp hw').2).2⟩)
                 hpeel_k)
         obtain ⟨v0, hv0, hv0_free⟩ : ∃ v0 ∈ f cb, ca ∉ forb4' v0 \/ co ∉ forb4' v0 := by
           by_contra hall; push Not at hall
           have hsub : f cb ⊆ (act.filter fun v => (forb4' v).card = 2) \ A_last := fun v hv => by
             have hge2 : 2 <= (forb4' v).card := by
               have := card_le_card (insert_subset (hall v hv).1 (singleton_subset_iff.mpr (hall v hv).2))
               rw [card_pair hao] at this; exact this
             have hle2 := hforb_le2 v (hB3_sub (hcbB hv))
             exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hB3_sub (hcbB hv), by omega⟩, disjoint_left.mp hB3_djA (hcbB hv)⟩
           have := (card_le_card hsub).trans hF2_le2; omega
         by_cases hW1_ge2 : 2 <= (f c1 \ B3).card
         . rcases hv0_free with hnf_a | hnf_o
           . have ⟨hca3, _⟩ := hnonblock ca co rfl hao ⟨v0, hv0, hnf_a⟩
             exact tier3_c4_eq1_bad1_case1 hact_part hOA_t2 hVstar_N3 hsum20 hd3_act hAbig_sub hAbig_d1
               hAbig_ge2_of_G4_rem3 hAl_d1 hB3_sub hB3_djA hB3_iff hB3_1_le2 hG4_iff hG4a_iff hG4_d3_le1
               hG4_S4_unique hG4_rem2_B3 hB3_rem3_forb ht5_d1_forb ht5_d3_pos ht5_D1_le1 hD1_B3_rem2
               hforb_iff hforb_le2 hrem_le3 hSch_act Sch hSc hSd hE_min hg_min hnot_perm hC4_ok hbad0
               c1 cb ca co h1b h1a h1o hba hbo hao hu4' hc1_4 hcb3 hca3 hco_le3 hcbB hdj_ba hdj_bo
               hoG haG hW1_ge2 h1b_ne hg1_ex v0 (mem_filter.mp hv0).2 hnf_a
           . have ⟨hco3, _⟩ := hnonblock co ca (by ext c; simp [or_comm]) hao.symm ⟨v0, hv0, hnf_o⟩
             have hu4'' : (univ : Finset (Fin 4)) = {c1, cb, co, ca} := by
               rw [hu4']; ext c; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
             exact tier3_c4_eq1_bad1_case1 hact_part hOA_t2 hVstar_N3 hsum20 hd3_act hAbig_sub hAbig_d1
               hAbig_ge2_of_G4_rem3 hAl_d1 hB3_sub hB3_djA hB3_iff hB3_1_le2 hG4_iff hG4a_iff hG4_d3_le1
               hG4_S4_unique hG4_rem2_B3 hB3_rem3_forb ht5_d1_forb ht5_d3_pos ht5_D1_le1 hD1_B3_rem2
               hforb_iff hforb_le2 hrem_le3 hSch_act Sch hSc hSd hE_min hg_min hnot_perm hC4_ok hbad0
               c1 cb co ca h1b h1o h1a hbo hba hao.symm hu4'' hc1_4 hcb3 hco3 hca_le3 hcbB hdj_bo hdj_ba
               haG hoG hW1_ge2 h1b_ne hg1_ex v0 (mem_filter.mp hv0).2 hnf_o
         . have hW1_eq1 : (f c1 \ B3).card = 1 := by omega
           by_cases hex_a : ∃ v1 ∈ f c1 ∩ f cb, ca ∉ forb4' v1
           . obtain ⟨v1, hv1, hnf_a⟩ := hex_a
             have ⟨hca3, hW_S4⟩ := hnonblock ca co rfl hao ⟨v1, (mem_inter.mp hv1).2, hnf_a⟩
             exact tier3_c4_eq1_bad1_case2A hact_part hOA_t2 hVstar_N3 hact_le9 hB3_sub hB3_le4 hB3_iff
               hB3_1_le2 hG4_iff hG4a_iff hG4_rem2_B3 hforb_iff hforb_le2 hS12_le3 hrem_le3 hSch_act
               Sch hSc hSd hE_min hg_min hnot_perm c1 cb ca co h1b h1a h1o hba hbo hao hu4'
               hc1_4 hcb3 hca3 hco_le3 hcbB hdj_ba hdj_bo hoG hW1_eq1 hg1_ex hW_S4
               v1 (mem_filter.mp (mem_inter.mp hv1).1).2 (mem_filter.mp (mem_inter.mp hv1).2).2 hnf_a
           . by_cases hex_o : ∃ v1 ∈ f c1 ∩ f cb, co ∉ forb4' v1
             . obtain ⟨v1, hv1, hnf_o⟩ := hex_o
               have ⟨hco3, hW_S4⟩ := hnonblock co ca (by ext c; simp [or_comm]) hao.symm ⟨v1, (mem_inter.mp hv1).2, hnf_o⟩
               have hu4'' : (univ : Finset (Fin 4)) = {c1, cb, co, ca} := by
                 rw [hu4']; ext c; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
               exact tier3_c4_eq1_bad1_case2A hact_part hOA_t2 hVstar_N3 hact_le9 hB3_sub hB3_le4 hB3_iff
                 hB3_1_le2 hG4_iff hG4a_iff hG4_rem2_B3 hforb_iff hforb_le2 hS12_le3 hrem_le3 hSch_act
                 Sch hSc hSd hE_min hg_min hnot_perm c1 cb co ca h1b h1o h1a hbo hba hao.symm hu4''
                 hc1_4 hcb3 hco3 hca_le3 hcbB hdj_bo hdj_ba haG hW1_eq1 hg1_ex hW_S4
                 v1 (mem_filter.mp (mem_inter.mp hv1).1).2 (mem_filter.mp (mem_inter.mp hv1).2).2 hnf_o
             . push Not at hex_a hex_o
               rcases hv0_free with hnf_a | hnf_o
               . have ⟨hca3, hW_S4⟩ := hnonblock ca co rfl hao ⟨v0, hv0, hnf_a⟩
                 exact tier3_c4_eq1_bad1_case2B hact_part hOA_t2 hVstar_N3 hact_le9 hB3_sub hB3_djA hB3_le4
                   hB3_iff hB3_1_le2 hG4_iff hG4a_iff hG4_rem2_B3 hB3_rem3_forb hforb_iff hforb_le2 hF2_le2
                   hS4_le5 hrem_le3 hSch_act Sch hSc hSd hE_min hg_min hnot_perm c1 cb ca co
                   h1b h1a h1o hba hbo hao hu4' hc1_4 hcb3 hca3 hco_le3 hcbB hdj_ba hdj_bo
                   hoG haG hW1_eq1 hg1_ex hW_S4 v0 (mem_filter.mp hv0).2 hnf_a (fun v hv => ⟨hex_a v hv, hex_o v hv⟩)
               . have ⟨hco3, hW_S4⟩ := hnonblock co ca (by ext c; simp [or_comm]) hao.symm ⟨v0, hv0, hnf_o⟩
                 have hu4'' : (univ : Finset (Fin 4)) = {c1, cb, co, ca} := by
                   rw [hu4']; ext c; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
                 exact tier3_c4_eq1_bad1_case2B hact_part hOA_t2 hVstar_N3 hact_le9 hB3_sub hB3_djA hB3_le4
                   hB3_iff hB3_1_le2 hG4_iff hG4a_iff hG4_rem2_B3 hB3_rem3_forb hforb_iff hforb_le2 hF2_le2
                   hS4_le5 hrem_le3 hSch_act Sch hSc hSd hE_min hg_min hnot_perm c1 cb co ca
                   h1b h1o h1a hbo hba hao.symm hu4'' hc1_4 hcb3 hco3 hca_le3 hcbB hdj_bo hdj_ba
                   haG hoG hW1_eq1 hg1_ex hW_S4 v0 (mem_filter.mp hv0).2 hnf_o (fun v hv => ⟨hex_o v hv, hex_a v hv⟩)
 have hbad2_close : ∀ ca cb co : Fin 4,
     c1 ≠ ca -> c1 ≠ cb -> c1 ≠ co -> ca ≠ cb -> ca ≠ co -> cb ≠ co ->
     (univ : Finset (Fin 4)) = {c1, ca, cb, co} ->
     ¬ GoodAlone ca -> ¬ GoodAlone cb -> GoodAlone co -> False :=
   fun ca cb co h1a h1b h1o hab hao hbo hu4' hna hnb hoG => by
     have ⟨hca3, hcaB⟩ := hbad_props ca h1a.symm hna
     have ⟨hcb3, hcbB⟩ := hbad_props cb h1b.symm hnb
     have hco_le3 := hc_le3 co h1o.symm
     have ⟨g1, hg1⟩ := hg1_ex
     have hm_ab : (f ca ∩ f cb).Nonempty := card_pos.mp (by
       have h1 := card_union_add_card_inter (f ca) (f cb)
       have h2 : (f ca ∪ f cb).card <= 4 := (card_le_card (union_subset hcaB hcbB)).trans hB3_le4
       omega)
     obtain ⟨vab, hvab⟩ := hm_ab
     by_cases hm_ao : (f ca ∩ f co).Nonempty
     . obtain ⟨v, hv⟩ := hm_ao
       exact hnot_perm (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hSc
         c1 cb ca co h1b h1a h1o hab.symm hbo hao hc1_4 (by change (f cb).card <= 3; omega) (by change (f ca).card <= 3; omega) hco_le3
         ⟨g1, (mem_filter.mp (mem_inter.mp hg1).1).2, (mem_inter.mp hg1).2⟩
         (Or.inr ⟨vab, (mem_filter.mp (mem_inter.mp hvab).2).2, Or.inr (Or.inr (Or.inl (mem_filter.mp (mem_inter.mp hvab).1).2))⟩)
         (Or.inr ⟨v, (mem_filter.mp (mem_inter.mp hv).1).2, Or.inr (Or.inr (mem_filter.mp (mem_inter.mp hv).2).2)⟩)
         hoG)
     . by_cases hm_bo : (f cb ∩ f co).Nonempty
       . obtain ⟨v, hv⟩ := hm_bo
         exact hnot_perm (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hSc
           c1 ca cb co h1a h1b h1o hab hao hbo hc1_4 (by change (f ca).card <= 3; omega) (by change (f cb).card <= 3; omega) hco_le3
           ⟨g1, (mem_filter.mp (mem_inter.mp hg1).1).2, (mem_inter.mp hg1).2⟩
           (Or.inr ⟨vab, (mem_filter.mp (mem_inter.mp hvab).1).2, Or.inr (Or.inr (Or.inl (mem_filter.mp (mem_inter.mp hvab).2).2))⟩)
           (Or.inr ⟨v, (mem_filter.mp (mem_inter.mp hv).1).2, Or.inr (Or.inr (mem_filter.mp (mem_inter.mp hv).2).2)⟩)
           hoG)
       . exact tier3_c4_eq1_bad2 hact_part hOA_t2 hVstar_N3 hB3_le4 hB3_iff hB3_sum8 hB3_1_le2
           hG4_iff hG4a_iff hG4_S4_unique hG4_rem2_B3 hB3_rem3_forb hforb_iff hS12_le3 hrem_le3 hSch_act
           Sch hSc hSd hE_min hg_min hnot_perm hC4_ok hbad0 c1 ca cb co h1a h1b h1o hab hao hbo hu4'
           hc1_4 hca3 hcb3 hco_le3 hcaB hcbB
           (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hm_ao))
           (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hm_bo)) hg1_ex
 by_cases g2 : GoodAlone c2
 . by_cases g3 : GoodAlone c3
   . by_cases g4 : GoodAlone c4
     . obtain ⟨g1, hg1⟩ := hg1_ex
       exact hnot_perm (permOk_of_4333 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hG4_iff hG4a_iff hSch_act hSc
         c1 c2 c3 c4 h12 h13 h14 h23 h24 h34 hc1_4 hc2_le3 hc3_le3 hc4_le3
         ⟨g1, (mem_filter.mp (mem_inter.mp hg1).1).2, (mem_inter.mp hg1).2⟩
         (by rcases g2 with h | ⟨u, hu1, hu2⟩; exact Or.inl h; exact Or.inr ⟨u, hu1, hu2.imp id Or.inl⟩)
         (by rcases g3 with h | ⟨u, hu1, hu2⟩; exact Or.inl h; exact Or.inr ⟨u, hu1, hu2.imp id Or.inl⟩)
         g4)
     . exact hbad1_close c4 c2 c3 h14 h12 h13 h24.symm h34.symm h23
         (by rw [hu4]; ext c; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
         g4 g2 g3
   . by_cases g4 : GoodAlone c4
     . exact hbad1_close c3 c2 c4 h13 h12 h14 h23.symm h34 h24
         (by rw [hu4]; ext c; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
         g3 g2 g4
     . exact hbad2_close c3 c4 c2 h13 h14 h12 h34 h23.symm h24.symm
         (by rw [hu4]; ext c; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
         g3 g4 g2
 . by_cases g3 : GoodAlone c3
   . by_cases g4 : GoodAlone c4
     . exact hbad1_close c2 c3 c4 h12 h13 h14 h23 h24 h34 hu4 g2 g3 g4
     . exact hbad2_close c2 c4 c3 h12 h14 h13 h24 h23 h34.symm
         (by rw [hu4]; ext c; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
         g2 g4 g3
   . by_cases g4 : GoodAlone c4
     . exact hbad2_close c2 c3 c4 h12 h13 h14 h23 h24 h34 hu4 g2 g3 g4
     ·
       have ⟨h23c, h2B⟩ := hbad_props c2 h12.symm g2
       have ⟨h33c, h3B⟩ := hbad_props c3 h13.symm g3
       have ⟨h43c, h4B⟩ := hbad_props c4 h14.symm g4
       have h9 : (f c2).card + (f c3).card + (f c4).card <= ∑ v ∈ B3, rem v := by
         have e2 : (f c2).card = ∑ v ∈ B3, (if c2 ∈ Sch v then 1 else 0) := by
           rw [← card_filter]; congr 1; ext v; simp only [mem_filter, f, mem_univ, true_and]
           exact ⟨fun h => ⟨h2B (mem_filter.mpr ⟨mem_univ _, h⟩), h⟩, fun h => h.2⟩
         have e3 : (f c3).card = ∑ v ∈ B3, (if c3 ∈ Sch v then 1 else 0) := by
           rw [← card_filter]; congr 1; ext v; simp only [mem_filter, f, mem_univ, true_and]
           exact ⟨fun h => ⟨h3B (mem_filter.mpr ⟨mem_univ _, h⟩), h⟩, fun h => h.2⟩
         have e4 : (f c4).card = ∑ v ∈ B3, (if c4 ∈ Sch v then 1 else 0) := by
           rw [← card_filter]; congr 1; ext v; simp only [mem_filter, f, mem_univ, true_and]
           exact ⟨fun h => ⟨h4B (mem_filter.mpr ⟨mem_univ _, h⟩), h⟩, fun h => h.2⟩
         rw [e2, e3, e4, ← sum_add_distrib, ← sum_add_distrib]
         refine sum_le_sum fun v _ => ?_
         have hsub : (({c2, c3, c4} : Finset (Fin 4)).filter fun c => c ∈ Sch v) ⊆ Sch v := fun c hc => (mem_filter.mp hc).2
         have hc := (card_le_card hsub).trans (le_of_eq (hSc v))
         have heq : (({c2, c3, c4} : Finset (Fin 4)).filter fun c => c ∈ Sch v).card =
             (if c2 ∈ Sch v then 1 else 0) + (if c3 ∈ Sch v then 1 else 0) + (if c4 ∈ Sch v then 1 else 0) := by
           rw [card_filter, sum_insert (by simp [h23, h24]), sum_pair h34]; ring
         omega
       omega

lemma permOk_of_3333
   {act Vstar OutStar tight2 A_last B3 : Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   {Sch : Fin 13 -> Finset (Fin 4)} (hSc : ∀ v, (Sch v).card = rem v)
   (c0 c1 c2 c3 : Fin 4)
   (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h03 : c0 ≠ c3) (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
   (h0_le3 : (univ.filter fun v => c0 ∈ Sch v).card <= 3)
   (h1_le3 : (univ.filter fun v => c1 ∈ Sch v).card <= 3)
   (h2_le3 : (univ.filter fun v => c2 ∈ Sch v).card <= 3)
   (h3_le3 : (univ.filter fun v => c3 ∈ Sch v).card <= 3)
   (h1_ok : (univ.filter fun v => c1 ∈ Sch v).card <= 2 \/
     ∃ v, c1 ∈ Sch v /\ (v ∉ B3 \/ 2 <= (N3 v ∩ S4 c1).card \/ c2 ∈ Sch v \/ c3 ∈ Sch v))
   (h2_ok : (univ.filter fun v => c2 ∈ Sch v).card <= 2 \/
     ∃ v, c2 ∈ Sch v /\ (v ∉ B3 \/ 2 <= (N3 v ∩ S4 c2).card \/ c3 ∈ Sch v))
   (h3_ok : (univ.filter fun v => c3 ∈ Sch v).card <= 2 \/
     ∃ v, c3 ∈ Sch v /\ (v ∉ B3 \/ 2 <= (N3 v ∩ S4 c3).card)) :
   permOk tight2 A_last N3 S4 Sch := by
 obtain ⟨perm, hp0, hp1, hp2, hp3⟩ := exists_perm4 c0 c1 c2 c3 h01 h02 h03 h12 h13 h23
 have hact_of : ∀ v c, c ∈ Sch v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
   have hr : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨c, hc⟩
   exact ⟨hSch_act v hr, hr⟩
 have hlb := scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact_of perm
 have hle2_of : ∀ (j : Fin 4), (univ.filter fun v => perm j ∈ Sch v).card <= 3 ->
     ((univ.filter fun v => perm j ∈ Sch v).card <= 2 \/
       ∃ v, perm j ∈ Sch v /\ 3 <= (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card)) ->
     ((univ.filter fun v => perm j ∈ Sch v).filter fun v =>
       (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card) <= 2).card <= 2 := fun j hj3 hok => by
   rcases hok with h2 | ⟨v, hv, h3⟩
   . exact (card_le_card (filter_subset _ _)).trans h2
   . have hsub : ((univ.filter fun u => perm j ∈ Sch u).filter fun u =>
         (1 + (if u ∈ tight2 then 1 else 0) + (N3 u ∩ S4 (perm j)).card + (if u ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch u).card) <= 2) ⊆
         (univ.filter fun u => perm j ∈ Sch u).erase v := fun u hu =>
       mem_erase.mpr ⟨fun heq => by have := (mem_filter.mp hu).2; rw [heq] at this; omega, (mem_filter.mp hu).1⟩
     have hle := card_le_card hsub
     rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ v, hv⟩)] at hle; omega
 refine ⟨perm, fun j b => ?_⟩
 by_cases hb1 : b <= 1
 . rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
     have h1 := (hlb j v (mem_filter.mp (mem_filter.mp hv).1).2).1
     have h2 := (mem_filter.mp hv).2; omega)]; omega
 . by_cases hb2 : b = 2
   . subst hb2
     fin_cases j
     . exact scoreMid_le2_j0 hact_part hOA_t2 hVstar_N3 hB3_iff hB3_1_le2 hSch_act hSc perm
     . refine hle2_of 1 (by rw [hp1]; exact h1_le3) (h1_ok.imp (by rw [hp1]; exact id) ?_)
       rintro ⟨v, hv, hcond⟩
       refine ⟨v, hp1.symm ▸ hv, (hlb 1 v (hp1.symm ▸ hv)).2 ?_⟩
       rcases hcond with h1 | h2 | h3 | h4
       . exact Or.inl h1
       . exact Or.inr (Or.inl (hp1.symm ▸ h2))
       . exact Or.inr (Or.inr ⟨2, by decide, hp2.symm ▸ h3⟩)
       . exact Or.inr (Or.inr ⟨3, by decide, hp3.symm ▸ h4⟩)
     . refine hle2_of 2 (by rw [hp2]; exact h2_le3) (h2_ok.imp (by rw [hp2]; exact id) ?_)
       rintro ⟨v, hv, hcond⟩
       refine ⟨v, hp2.symm ▸ hv, (hlb 2 v (hp2.symm ▸ hv)).2 ?_⟩
       rcases hcond with h1 | h2 | h3
       . exact Or.inl h1
       . exact Or.inr (Or.inl (hp2.symm ▸ h2))
       . exact Or.inr (Or.inr ⟨3, by decide, hp3.symm ▸ h3⟩)
     . refine hle2_of 3 (by rw [hp3]; exact h3_le3) (h3_ok.imp (by rw [hp3]; exact id) ?_)
       rintro ⟨v, hv, hcond⟩
       refine ⟨v, hp3.symm ▸ hv, (hlb 3 v (hp3.symm ▸ hv)).2 ?_⟩
       rcases hcond with h1 | h2
       . exact Or.inl h1
       . exact Or.inr (Or.inl (hp3.symm ▸ h2))
   . refine (card_le_card (filter_subset _ _)).trans ?_
     fin_cases j
     . change (univ.filter fun v => perm 0 ∈ Sch v).card <= b; rw [hp0]; omega
     . change (univ.filter fun v => perm 1 ∈ Sch v).card <= b; rw [hp1]; omega
     . change (univ.filter fun v => perm 2 ∈ Sch v).card <= b; rw [hp2]; omega
     . change (univ.filter fun v => perm 3 ∈ Sch v).card <= b; rw [hp3]; omega
set_option maxHeartbeats 1600000 in
lemma close_of_star5_322221_core (L : Finset (Finset (Fin 13)))
   (hsize : ∀ a ∈ L, 2 <= a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
   (hcov : ∀ i j : Fin 13, i ≠ j -> ∃ e ∈ L, i ∈ e /\ j ∈ e)
   (hb3 : ∀ b ∈ L, b.card <= 3)
   (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 <= b.card, a ∈ M) /\
     (∀ a ∈ M, 13 <= ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) /\
     ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 <= b.card) -> Fin k) (N : Fin k -> Finset (Finset (Fin 13))),
       (∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) /\
       (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ A e, e ∈ N (c3 A) -> Disjoint A.1 e) /\
       (∀ v, k + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card <= 13) /\
       ∀ B, B ⊆ univ.filter (fun v =>
           k + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card = 13) ->
         B.Nonempty ->
         ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
           fun e => x ∈ e /\ e ⊆ B).card <= 1)
   (hL12 : (L.filter fun b => 3 <= b.card).card = 12)
   (hd5 : ∀ v : Fin 13, ((L.filter fun b => 3 <= b.card).filter fun b => v ∈ b).card <= 5)
   (v0 : Fin 13)
   (c3 : ↑(L.filter fun b => 3 <= b.card) -> Fin 6)
   (S' : Fin 6 -> Finset (Fin 13))
   (c0 : Fin 5)
   (hv0_5 : ((L.filter fun b => 3 <= b.card).filter fun b => v0 ∈ b).card = 5)
   (hc3 : ∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B)
   (hS'_cov : ∀ A : ↑(L.filter fun b => 3 <= b.card), A.1 ⊆ S' (c3 A))
   (hS'_mem : ∀ c : Fin 6, ∀ v ∈ S' c, ∃ A : ↑(L.filter fun b => 3 <= b.card), c3 A = c /\ v ∈ A.1)
   (hv0_n5 : v0 ∉ S' 5)
   (hSc0_9 : (S' ⟨c0.1, by omega⟩).card = 9)
   (hS5_3 : (S' 5).card = 3)
   (hS_oth6 : ∀ c : Fin 5, c ≠ c0 -> (S' ⟨c.1, by omega⟩).card <= 6)
   (hhits5 : ∀ A : ↑(L.filter fun b => 3 <= b.card), c3 A = ⟨c0.1, by omega⟩ -> v0 ∉ A.1 -> (A.1 ∩ S' 5).Nonempty) :
   False := by
 let L3 := L.filter fun b => 3 <= b.card
 have hcard3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
   have h1 := (mem_filter.mp hb).2; have h2 := hb3 b (mem_filter.mp hb).1; omega
 have hlin3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b -> (a ∩ b).card <= 1 := fun a ha b hb hne =>
   hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
 have hstar_equiv := (L3.filter fun b => v0 ∈ b).equivFinOfCardEq hv0_5
 let sOf : Fin 5 -> (Finset (Fin 13)) := fun i => (hstar_equiv.symm i).1
 have hsOf_mem : ∀ i, sOf i ∈ L3 := fun i => (mem_filter.mp (hstar_equiv.symm i).2).1
 have hsOf_v0 : ∀ i, v0 ∈ sOf i := fun i => (mem_filter.mp (hstar_equiv.symm i).2).2
 have hsOf_inj : Function.Injective sOf := fun i j h =>
   hstar_equiv.symm.injective (Subtype.ext h)
 have hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf := by
   ext b; simp only [mem_image, mem_univ, true_and]
   constructor
   . intro hb; exact ⟨hstar_equiv ⟨b, hb⟩, congrArg Subtype.val (hstar_equiv.symm_apply_apply ⟨b, hb⟩)⟩
   . rintro ⟨i, rfl⟩; exact mem_filter.mpr ⟨hsOf_mem i, hsOf_v0 i⟩
 have hstar_lt5 : ∀ c : Fin 5, (c3 ⟨sOf c, hsOf_mem c⟩).1 < 5 := fun c => by
   by_contra hge; push Not at hge
   exact hv0_n5 ((Fin.ext (by omega) : c3 ⟨sOf c, hsOf_mem c⟩ = 5) ▸ hS'_cov ⟨sOf c, hsOf_mem c⟩ (hsOf_v0 c))
 have hstar_inj : Function.Injective (fun c : Fin 5 => (⟨(c3 ⟨sOf c, hsOf_mem c⟩).1, hstar_lt5 c⟩ : Fin 5)) := by
   intro a b heq; by_contra hne
   have hneA : (⟨sOf a, hsOf_mem a⟩ : ↑L3) ≠ ⟨sOf b, hsOf_mem b⟩ := fun h =>
     hne (hsOf_inj (congrArg (Subtype.val : ↑L3 -> (Finset (Fin 13))) h))
   exact hc3 _ _ hneA ⟨v0, mem_inter.mpr ⟨hsOf_v0 a, hsOf_v0 b⟩⟩ (Fin.ext (congrArg (fun x : Fin 5 => x.1) heq))
 obtain ⟨cs0, hcs0⟩ := Finite.injective_iff_surjective.mp hstar_inj c0
 have hcs0_eq : c3 ⟨sOf cs0, hsOf_mem cs0⟩ = ⟨c0.1, by omega⟩ := Fin.ext (congrArg (fun x : Fin 5 => x.1) hcs0)
 obtain ⟨v5, hv5⟩ := card_pos.mp (by omega : 0 < (S' 5).card)
 obtain ⟨A5, hA5_c, _⟩ := hS'_mem 5 v5 hv5
 let t5 := A5.1
 have ht5 : t5 ∈ L3 := A5.2
 have hS5_eq : S' 5 = t5 := (eq_of_subset_of_card_le (hA5_c ▸ hS'_cov A5) (by rw [hcard3 _ ht5, hS5_3])).symm
 have ht5_nv0 : v0 ∉ t5 := fun h => hv0_n5 (hS5_eq ▸ h)
 have ht5_c : c3 ⟨t5, ht5⟩ = 5 := hA5_c
 let C0ns := L3.attach.filter fun A : ↑L3 => c3 A = ⟨c0.1, by omega⟩ /\ v0 ∉ A.1
 have hC0_ge2 : 2 <= C0ns.card := by
   by_contra hlt; push Not at hlt
   have hsub_le6 : (S' ⟨c0.1, by omega⟩).card <= 6 := by
     by_cases h0 : C0ns.card = 0
     . have hsub : S' ⟨c0.1, by omega⟩ ⊆ sOf cs0 := fun v hv => by
         obtain ⟨A, hAc, hvA⟩ := hS'_mem ⟨c0.1, by omega⟩ v hv
         by_cases hv0A : v0 ∈ A.1
         . have hA_eq : A = ⟨sOf cs0, hsOf_mem cs0⟩ := by
             by_contra hne; exact hc3 A _ hne ⟨v0, mem_inter.mpr ⟨hv0A, hsOf_v0 cs0⟩⟩ (hAc.trans hcs0_eq.symm)
           have hAv : A.1 = sOf cs0 := congrArg Subtype.val hA_eq
           exact hAv ▸ hvA
         . exfalso
           have hpos : 0 < C0ns.card := card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach L3 A, hAc, hv0A⟩⟩
           omega
       exact (card_le_card hsub).trans (by rw [hcard3 _ (hsOf_mem cs0)]; omega)
     . obtain ⟨Aa, hAa_eq⟩ := card_eq_one.mp (by omega : C0ns.card = 1)
       have hsub : S' ⟨c0.1, by omega⟩ ⊆ sOf cs0 ∪ Aa.1 := fun v hv => by
         obtain ⟨A, hAc, hvA⟩ := hS'_mem ⟨c0.1, by omega⟩ v hv
         by_cases hv0A : v0 ∈ A.1
         . have hA_eq : A = ⟨sOf cs0, hsOf_mem cs0⟩ := by
             by_contra hne; exact hc3 A _ hne ⟨v0, mem_inter.mpr ⟨hv0A, hsOf_v0 cs0⟩⟩ (hAc.trans hcs0_eq.symm)
           have hAv : A.1 = sOf cs0 := congrArg Subtype.val hA_eq
           exact mem_union_left _ (hAv ▸ hvA)
         . have hA_eq : A = Aa := mem_singleton.mp (hAa_eq ▸ mem_filter.mpr ⟨mem_attach L3 A, hAc, hv0A⟩)
           have hAv : A.1 = Aa.1 := congrArg Subtype.val hA_eq
           exact mem_union_right _ (hAv ▸ hvA)
       exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [hcard3 _ (hsOf_mem cs0), hcard3 _ Aa.2]))
   omega
 obtain ⟨Aa, hAa, Ab, hAb, hAab⟩ := one_lt_card.mp (by omega : 1 < C0ns.card)
 let t_a := Aa.1; let t_b := Ab.1
 have hta : t_a ∈ L3 := Aa.2; have htb : t_b ∈ L3 := Ab.2
 have hta_c : c3 ⟨t_a, hta⟩ = ⟨c0.1, by omega⟩ := (mem_filter.mp hAa).2.1
 have hta_nv0 : v0 ∉ t_a := (mem_filter.mp hAa).2.2
 have htb_c : c3 ⟨t_b, htb⟩ = ⟨c0.1, by omega⟩ := (mem_filter.mp hAb).2.1
 have htb_nv0 : v0 ∉ t_b := (mem_filter.mp hAb).2.2
 have hd_sa : Disjoint (sOf cs0) t_a := disjoint_iff_inter_eq_empty.mpr (by
   by_contra hne; exact hc3 ⟨sOf cs0, hsOf_mem cs0⟩ Aa (fun h => by
     have he : sOf cs0 = t_a := congrArg Subtype.val h; exact hta_nv0 (he ▸ hsOf_v0 cs0))
     (nonempty_iff_ne_empty.mpr hne) (hcs0_eq.trans hta_c.symm))
 have hd_sb : Disjoint (sOf cs0) t_b := disjoint_iff_inter_eq_empty.mpr (by
   by_contra hne; exact hc3 ⟨sOf cs0, hsOf_mem cs0⟩ Ab (fun h => by
     have he : sOf cs0 = t_b := congrArg Subtype.val h; exact htb_nv0 (he ▸ hsOf_v0 cs0))
     (nonempty_iff_ne_empty.mpr hne) (hcs0_eq.trans htb_c.symm))
 have hd_ab : Disjoint t_a t_b := disjoint_iff_inter_eq_empty.mpr (by
   by_contra hne; exact hc3 Aa Ab hAab (nonempty_iff_ne_empty.mpr hne) (hta_c.trans htb_c.symm))
 have hSc0_eq : S' ⟨c0.1, by omega⟩ = sOf cs0 ∪ (t_a ∪ t_b) := (eq_of_subset_of_card_le
   (union_subset (hcs0_eq ▸ hS'_cov ⟨sOf cs0, hsOf_mem cs0⟩)
     (union_subset (hta_c ▸ hS'_cov Aa) (htb_c ▸ hS'_cov Ab)))
   (by rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd_sa, hd_sb⟩), card_union_of_disjoint hd_ab,
         hcard3 _ (hsOf_mem cs0), hcard3 _ hta, hcard3 _ htb, hSc0_9])).symm
 have hxa_ne : (t_a ∩ t5).Nonempty := hS5_eq ▸ hhits5 Aa hta_c hta_nv0
 have hxb_ne : (t_b ∩ t5).Nonempty := hS5_eq ▸ hhits5 Ab htb_c htb_nv0
 let d3 : Fin 13 -> ℕ := fun v => (L3.filter fun b => v ∈ b).card
 let act := univ.filter fun v : Fin 13 => d3 v <= 2
 let Vstar := (univ.biUnion sOf).erase v0
 let OutStar := (univ.erase v0) \ Vstar
 let N3 : Fin 13 -> Finset (Fin 13) := fun v => univ.filter fun w => w ≠ v /\ ∃ b ∈ L3, v ∈ b /\ w ∈ b
 let col4 : Fin 4 -> Fin 5 := c0.succAbove
 let S4 : Fin 4 -> Finset (Fin 13) := fun i => S' ⟨(col4 i).1, by omega⟩
 let forb4 : Fin 13 -> Finset (Fin 5) := fun v => univ.filter fun c : Fin 5 => c ≠ c0 /\ v ∈ S' ⟨c.1, by omega⟩
 let forb4' : Fin 13 -> Finset (Fin 4) := fun v => univ.filter fun i : Fin 4 => v ∈ S4 i
 have hforb_card_eq : ∀ v : Fin 13, (forb4' v).card = (forb4 v).card := fun v => by
   refine card_bij (fun i _ => col4 i) (fun i hi => mem_filter.mpr ⟨mem_univ _, Fin.succAbove_ne c0 i, (mem_filter.mp hi).2⟩)
     (fun a _ b _ hab => Fin.succAbove_right_injective hab) (fun c hc => ?_)
   obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (mem_filter.mp hc).2.1
   exact ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.2⟩, rfl⟩
 obtain ⟨tight2, A_big, A_last, ht2_sub, ht2_c, hOA_t2, hD0_t2, hAbig_sub, hAbig_le3,
   hAbig_d1o, hAbig_d1, hAbig_d3le1, hD0_Abig, hAbig_exact, hAlast_sub, hAlast_le5, hAlast_lo, hAlast_d1,
   hle_need, hfeas4, hsum_rem_le13, hB3_sum_le8, hB3_r1_le2, _hF2_in_Alast, hF2_sdiff_le2, hAlast_5_or⟩ :=
   build_Abig_Alast_322221 L3 hcard3 hlin3 hL12 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hd5
     c3 hc3 S' hS'_cov hS'_mem hv0_n5 c0 cs0 hcs0_eq t_a t_b t5 hta htb ht5 hta_nv0 htb_nv0 ht5_nv0
     hta_c htb_c ht5_c hd_sa hd_sb hd_ab hSc0_eq hSc0_9 hS5_eq hxa_ne hxb_ne
 let need : Fin 13 -> ℕ := fun v => if d3 v <= 2 then 6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0) else 0
 let rem : Fin 13 -> ℕ := fun v => need v - (if v ∈ A_big then 1 else 0) - (if v ∈ A_last then 1 else 0)
 let B3 := act.filter fun v => v ∉ A_last /\ 1 <= rem v /\ ¬ (v ∈ Vstar /\ v ∈ tight2)
 let Good4 := act.filter fun v => rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v)
 let Good4_always := act.filter fun v => (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v)
 obtain ⟨hS4_props, hS12_props, hrem_le3, hSch_bounds⟩ :=
   loads_322221_bounds L3 hcard3 hlin3 hL12 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hd5
     c3 hc3 S' hS'_cov hS'_mem hv0_n5 c0 cs0 hcs0_eq hS_oth6 t_a t_b t5 hta htb ht5 hta_nv0 htb_nv0 ht5_nv0
     hta_c htb_c ht5_c hd_sa hd_sb hd_ab hSc0_eq hSc0_9 hS5_eq hxa_ne hxb_ne
     tight2 A_big A_last ht2_sub ht2_c hOA_t2 hD0_t2 hAbig_sub hAbig_d3le1 hD0_Abig hAbig_exact
     hAlast_sub hAlast_d1 hsum_rem_le13 hB3_sum_le8 hF2_sdiff_le2 hAlast_5_or
 change ∀ v ∈ A_big, d3 v <= 1 at hAbig_d3le1
 change ∀ v ∈ act \ t5, d3 v <= 1 -> v ∈ A_last at hAlast_d1
 change ∀ v ∈ act, (if v ∈ A_big then 1 else 0) + (if v ∈ A_last then 1 else 0) <= need v at hle_need
 change ∑ v ∈ B3, rem v <= 8 at hB3_sum_le8
 change (B3.filter fun v => rem v = 1).card <= 2 at hB3_r1_le2
 change ∑ v ∈ act, rem v <= 13 at hsum_rem_le13
 change ∀ v : Fin 13, rem v <= 3 at hrem_le3
 have hfeas4' : ∀ v : Fin 13, rem v + (forb4' v).card <= 4 := fun v => by
   by_cases hv : v ∈ act
   . rw [hforb_card_eq v]; exact hfeas4 v hv
   . have hdgt : ¬ d3 v <= 2 := fun h => hv (mem_filter.mpr ⟨mem_univ v, h⟩)
     have hr0 : rem v = 0 := by dsimp only [rem, need]; rw [if_neg hdgt]; simp
     rw [hr0, zero_add]; exact (card_le_univ _).trans (by simp)
 obtain ⟨Sch, hSc, hSd, hE_min, hg_min, hcut⟩ :=
   exists_lex_balanced_schedule forb4' rem hfeas4'
     (lexG tight2 A_last B3 Good4 Good4_always N3 S4) 196
     (lexG_le_196 tight2 A_last B3 Good4 Good4_always N3 S4)
 obtain ⟨hld_le4, hC4_le2, hG4_empty, hpair_nonG4⟩ := hSch_bounds Sch hSc hSd hcut
 have hv0_d3 : d3 v0 = 5 := by
   dsimp only [d3]; rw [hStar_eq, card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin]
 have hact_sub_U12 : act ⊆ univ.erase v0 := fun v hv =>
   mem_erase.mpr ⟨fun h => by have := (mem_filter.mp (h ▸ hv)).2; omega, mem_univ v⟩
 have hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar := fun v hv => by
   by_cases hV : v ∈ Vstar; exact Or.inl hV; exact Or.inr (mem_sdiff.mpr ⟨hact_sub_U12 hv, hV⟩)
 have hOA_t2' : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2 := fun v hv hO => hOA_t2 (mem_inter.mpr ⟨hO, hv⟩)
 have hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card := fun v hv c => by
   obtain ⟨cs, _, hv_s⟩ := mem_biUnion.mp (mem_erase.mp hv).2
   have hvne0 : v ≠ v0 := (mem_erase.mp hv).1
   exact card_pos.mpr ⟨v0, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvne0.symm, sOf cs, hsOf_mem cs, hv_s, hsOf_v0 cs⟩, (hS4_props c).2.1⟩⟩
 have hsum_props := card_act_le_9_and_sum_raw_le L3 hcard3 hlin3 hL12 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hd5
 have hsum20 : ∑ v ∈ act, (6 - 2 * d3 v) <= 20 := hsum_props.1
 have hact_le9 : act.card <= 9 := hsum_props.2.1
 clear hsum_props
 have hd3_act : ∀ v ∈ act, d3 v <= 2 := fun v hv => (mem_filter.mp hv).2
 have hSch_act : ∀ v, 1 <= rem v -> v ∈ act := fun v hr => by
   by_contra hn; have hdgt : ¬ d3 v <= 2 := fun h => hn (mem_filter.mpr ⟨mem_univ v, h⟩)
   dsimp only [rem, need] at hr; rw [if_neg hdgt] at hr; omega
 have hforb_iff : ∀ v c, c ∈ forb4' v ↔ v ∈ S4 c := fun v c => by simp [forb4']
 have hforb_d3_pos : ∀ v c, c ∈ forb4' v -> 1 <= d3 v := fun v c hc => by
   obtain ⟨A, _, hvA⟩ := hS'_mem ⟨(col4 c).1, by omega⟩ v ((hforb_iff v c).mp hc)
   exact card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
 have hforb_d3_ge2 : ∀ v c1 c2, c1 ≠ c2 -> c1 ∈ forb4' v -> c2 ∈ forb4' v -> 2 <= d3 v := fun v c1 c2 hne h1 h2 => by
   obtain ⟨A1, hA1c, hv1⟩ := hS'_mem ⟨(col4 c1).1, by omega⟩ v ((hforb_iff v c1).mp h1)
   obtain ⟨A2, hA2c, hv2⟩ := hS'_mem ⟨(col4 c2).1, by omega⟩ v ((hforb_iff v c2).mp h2)
   have hAne : A1.1 ≠ A2.1 := fun heq => hne (Fin.succAbove_right_injective (Fin.ext (by
     have := congrArg (fun x : Fin 6 => x.1) (hA1c.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hA2c))
     exact this)))
   have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨A1.2, hv1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨A2.2, hv2⟩)) : ({A1.1, A2.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
   rwa [card_pair hAne] at h2
 have hforb_le2 : ∀ v ∈ act, (forb4' v).card <= 2 := fun v hv => by
   have hd := hd3_act v hv
   have hle : (forb4' v).card <= d3 v := by
     have hmap : ∀ c ∈ forb4' v, ∃ A : ↑L3, c3 A = ⟨(col4 c).1, by omega⟩ /\ v ∈ A.1 := fun c hc =>
       hS'_mem ⟨(col4 c).1, by omega⟩ v ((hforb_iff v c).mp hc)
     refine card_le_card_of_injOn (fun c => if h : c ∈ forb4' v then (hmap c h).choose.1 else ∅)
       (fun c hc => by
         have hc' : c ∈ forb4' v := mem_coe.mp hc; dsimp only; rw [dif_pos hc']
         exact mem_coe.mpr (mem_filter.mpr ⟨(hmap c hc').choose.2, (hmap c hc').choose_spec.2⟩))
       (fun c1 h1 c2 h2 heq => by
         have h1' : c1 ∈ forb4' v := mem_coe.mp h1; have h2' : c2 ∈ forb4' v := mem_coe.mp h2
         dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
         have hAe : (hmap c1 h1').choose = (hmap c2 h2').choose := Subtype.ext heq
         have hc_eq := (hmap c1 h1').choose_spec.1.symm.trans ((congrArg c3 hAe).trans (hmap c2 h2').choose_spec.1)
         exact Fin.succAbove_right_injective (Fin.ext (congrArg (fun x : Fin 6 => x.1) hc_eq)))
   omega
 have hF2_le2 : ((act.filter fun v => (forb4' v).card = 2) \ A_last).card <= 2 := by
   have heq : (act.filter fun v => (forb4' v).card = 2) = act.filter fun v => (forb4 v).card = 2 := by
     ext v; simp only [mem_filter, hforb_card_eq]
   rw [heq]; exact hF2_sdiff_le2
 have hS4_le5 : ∀ c : Fin 4, (act ∩ S4 c).card <= 5 := fun c => (hS4_props c).2.2.1
 have hS4_t5_le1 : ∀ c : Fin 4, (act ∩ S4 c ∩ t5).card <= 1 := fun c => (hS4_props c).2.2.2
 have hS12_O : ∀ i j : Fin 4, i ≠ j -> ((S4 i ∩ S4 j) ∩ OutStar).card <= 1 := fun i j hij => by
   have heq : (S4 i ∩ S4 j) ∩ OutStar = ((S4 i ∩ S4 j).erase v0) ∩ OutStar := by
     ext v; simp only [mem_inter, mem_erase, OutStar, mem_sdiff]
     exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2.1.1, h1⟩, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.2, h2⟩⟩
   rw [heq]; exact (hS12_props i j hij).2.1
 have hS12_le3 : ∀ i j : Fin 4, i ≠ j -> ((S4 i ∩ S4 j) ∩ act).card <= 3 := fun i j hij => by
   have hsub : (S4 i ∩ S4 j) ∩ act ⊆ (S4 i ∩ S4 j).erase v0 := fun v hv =>
     mem_erase.mpr ⟨(mem_erase.mp (hact_sub_U12 (mem_inter.mp hv).2)).1, (mem_inter.mp hv).1⟩
   exact (card_le_card hsub).trans (hS12_props i j hij).2.2
 have hB3_sub : B3 ⊆ act := filter_subset _ _
 have hB3_djA : Disjoint B3 A_last := disjoint_left.mpr fun v hv hA => (mem_filter.mp hv).2.1 hA
 have hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)) := fun v hv hr => by
   simp only [B3, mem_filter, hv, hr, true_and]
 have hG4_iff : ∀ v ∈ act, v ∈ Good4 ↔ rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v) := fun v hv => by
   simp only [Good4, mem_filter, hv, true_and]
 have hG4a_iff : ∀ v ∈ act, v ∈ Good4_always ↔ (rem v = 3 /\ (v ∈ A_last \/ (v ∈ Vstar /\ v ∈ tight2))) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v) := fun v hv => by
   simp only [Good4_always, mem_filter, hv, true_and]
 have hG4a_sub : Good4_always ⊆ Good4 := fun v hv => by
   have hva := (mem_filter.mp hv).1
   refine (hG4_iff v hva).mpr ?_
   rcases (hG4a_iff v hva).mp hv with ⟨h3, _⟩ | hvt; exact Or.inl h3; exact Or.inr (Or.inr hvt)
 have hG4_d3_le1 : ∀ v ∈ Good4, d3 v <= 1 := fun v hv => by
   have hva := (mem_filter.mp hv).1; have hd := hd3_act v hva
   rcases (hG4_iff v hva).mp hv with h3 | ⟨h2, hA⟩ | ⟨_, ht, hA, h1⟩
   . dsimp only [rem, need] at h3; rw [if_pos hd] at h3; omega
   . dsimp only [rem, need] at h2; rw [if_pos hd, if_pos hA] at h2; omega
   . dsimp only [rem, need] at h1; rw [if_pos hd, if_pos ht, if_pos hA] at h1; omega
 have hG4_S4_unique : ∀ v ∈ Good4, ∀ c1 c2 : Fin 4, c1 ≠ c2 -> v ∈ S4 c1 -> v ∉ S4 c2 := fun v hv c1 c2 hne h1 h2 => by
   have := hG4_d3_le1 v hv; have := hforb_d3_ge2 v c1 c2 hne ((hforb_iff v c1).mpr h1) ((hforb_iff v c2).mpr h2); omega
 have hG4_rem_pos : ∀ v ∈ Good4, 1 <= rem v := fun v hv => by
   rcases (hG4_iff v (mem_filter.mp hv).1).mp hv with h3 | ⟨h2, _⟩ | ⟨_, _, _, h1⟩ <;> omega
 have hVstar_t5_d2 : ∀ v ∈ Vstar, v ∈ t5 -> 2 <= d3 v := fun v hvV hvt5 => by
   obtain ⟨cs, _, hvs⟩ := mem_biUnion.mp (mem_erase.mp hvV).2
   have hne : sOf cs ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cs)
   have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨hsOf_mem cs, hvs⟩)
     (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hvt5⟩)) : ({sOf cs, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
   rwa [card_pair hne] at h2
 have hG4_rem2_B3 : ∀ v ∈ act, v ∉ Good4 -> rem v <= 2 /\ (rem v = 2 -> v ∉ A_last /\ v ∈ B3) := fun v hv hnG => by
   have hle3 := hrem_le3 v
   have hne3 : rem v ≠ 3 := fun h3 => hnG ((hG4_iff v hv).mpr (Or.inl h3))
   refine ⟨by omega, fun hr2 => ?_⟩
   have hnA : v ∉ A_last := fun hA => hnG ((hG4_iff v hv).mpr (Or.inr (Or.inl ⟨hr2, hA⟩)))
   have hnVt : ¬ (v ∈ Vstar /\ v ∈ tight2) := fun ⟨hV, ht⟩ => by
     have hd := hd3_act v hv
     have hd2 : d3 v = 2 := by
       by_contra hne
       have hnt5 : v ∉ t5 := fun h5 => by have := hVstar_t5_d2 v hV h5; omega
       exact hnA (hAlast_d1 v (mem_sdiff.mpr ⟨hv, hnt5⟩) (by omega))
     dsimp only [rem, need] at hr2; rw [if_pos hd, hd2, if_pos ht] at hr2; omega
   exact ⟨hnA, (hB3_iff v hv (by omega)).mpr ⟨hnA, hnVt⟩⟩
 have ht5_d1_forb : ∀ v ∈ act, d3 v = 1 -> v ∈ t5 -> forb4' v = ∅ := fun v _ hd1 hvt5 => by
   ext c; simp only [forb4', mem_filter, mem_univ, true_and, notMem_empty, iff_false]
   intro hvS; obtain ⟨A, hAc, hvA⟩ := hS'_mem ⟨(col4 c).1, by omega⟩ v hvS
   have hne : A.1 ≠ t5 := fun h => by
     have hEq : c3 A = 5 := (congrArg c3 (Subtype.ext h : A = ⟨t5, ht5⟩)).trans ht5_c
     have := congrArg (fun x : Fin 6 => x.1) (hAc.symm.trans hEq); dsimp only at this; omega
   have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨A.2, hvA⟩)
     (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hvt5⟩)) : ({A.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
   rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
 have ht5_d3_pos : ∀ v ∈ t5, 1 <= d3 v := fun v hv => card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5, hv⟩⟩
 have ht5_D1_le1 : (t5.filter fun v => d3 v <= 1).card <= 1 := by
   obtain ⟨⟨xa, xb, hxa, hxb, hxab, hxab_p⟩, _⟩ := lo5_and_F2_bounds_322221 L3 hcard3 hlin3 v0 sOf
     hsOf_mem hsOf_v0 hsOf_inj c3 hc3 S' hS'_cov hS'_mem hv0_n5 c0 cs0 hcs0_eq t_a t_b t5
     hta htb ht5 hta_nv0 htb_nv0 ht5_nv0 hta_c htb_c ht5_c hd_sa hd_sb hd_ab hSc0_eq hSc0_9
     hS5_eq hxa_ne hxb_ne tight2
   have hsub : t5.filter (fun v => d3 v <= 1) ⊆ t5 \ {xa, xb} := fun v hv => by
     have hvt := (mem_filter.mp hv).1; have hd1 := (mem_filter.mp hv).2
     refine mem_sdiff.mpr ⟨hvt, fun hm => ?_⟩
     have := (hxab_p v hm).2.1; change 2 <= d3 v at this; omega
   exact (card_le_card hsub).trans (by
     rw [card_sdiff_of_subset (insert_subset (mem_inter.mp hxa).2 (singleton_subset_iff.mpr (mem_inter.mp hxb).2)),
       card_pair hxab, hcard3 t5 ht5])
 have hB3_rem3_forb : ∀ v ∈ B3, rem v = 3 -> forb4' v = ∅ := fun v hv hr3 => by
   have hva := hB3_sub hv; have hd := hd3_act v hva
   have hd1 : d3 v <= 1 := by dsimp only [rem, need] at hr3; rw [if_pos hd] at hr3; omega
   have hvt5 : v ∈ t5 := by by_contra hn5; exact (mem_filter.mp hv).2.1 (hAlast_d1 v (mem_sdiff.mpr ⟨hva, hn5⟩) hd1)
   have hd1_eq : d3 v = 1 := by have := ht5_d3_pos v hvt5; omega
   exact ht5_d1_forb v hva hd1_eq hvt5
 have hD1_B3_rem2 : ∀ v ∈ B3, d3 v <= 1 -> 2 <= rem v := fun v hv hd1 => by
   have hnA := (mem_filter.mp hv).2.1
   dsimp only [rem, need]; rw [if_pos (by omega : d3 v <= 2), if_neg hnA]
   by_cases ht : v ∈ tight2 <;> by_cases hAb : v ∈ A_big <;> simp only [ht, hAb, ite_true, ite_false] <;> omega
 have hD1_S4_unique : ∀ v ∈ act, d3 v = 1 -> ∀ c1 c2 : Fin 4, c1 ≠ c2 -> v ∈ S4 c1 -> v ∉ S4 c2 := fun v _ hd1 c1 c2 hne h1 h2 => by
   have := hforb_d3_ge2 v c1 c2 hne ((hforb_iff v c1).mpr h1) ((hforb_iff v c2).mpr h2); omega
 have hd2_Al_rem1 : ∀ v ∈ A_last, d3 v = 2 -> rem v <= 1 := fun v hA hd2 => by
   dsimp only [rem, need]; rw [if_pos (by omega : d3 v <= 2), hd2, if_pos hA]; omega
 have hd2_t2_rem1 : ∀ v ∈ act, d3 v = 2 -> v ∈ tight2 -> rem v <= 1 := fun v _ hd2 ht => by
   dsimp only [rem, need]; rw [if_pos (by omega : d3 v <= 2), hd2, if_pos ht]; omega
 have hS4_d1_props : ∀ v ∈ act, d3 v = 1 -> ∀ c : Fin 4, v ∈ S4 c -> v ∉ S' ⟨c0.1, by omega⟩ /\ v ∉ t5 := fun v _ hd1 c hvS => by
   obtain ⟨A, hAc, hvA⟩ := hS'_mem ⟨(col4 c).1, by omega⟩ v hvS
   constructor
   . intro hSc0; obtain ⟨A0, hA0c, hv0A⟩ := hS'_mem ⟨c0.1, by omega⟩ v hSc0
     have hne : A.1 ≠ A0.1 := fun h => Fin.succAbove_ne c0 c (Fin.ext (congrArg (fun x : Fin 6 => x.1) (hAc.symm.trans ((congrArg c3 (Subtype.ext h)).trans hA0c))))
     have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨A.2, hvA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨A0.2, hv0A⟩)) : ({A.1, A0.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
     rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
   . intro hvt5
     have hne : A.1 ≠ t5 := fun h => by
       have hEq : c3 A = 5 := (congrArg c3 (Subtype.ext h : A = ⟨t5, ht5⟩)).trans ht5_c
       have := congrArg (fun x : Fin 6 => x.1) (hAc.symm.trans hEq); dsimp only at this; omega
     have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨A.2, hvA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hvt5⟩)) : ({A.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
     rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
 have hAbig_ge2_of_G4_rem3 : ∀ g1 g2 : Fin 13, g1 ≠ g2 -> g1 ∈ Good4 -> g2 ∈ Good4 ->
     rem g1 = 3 -> rem g2 = 3 -> ∀ c : Fin 4, g1 ∈ S4 c -> g2 ∈ S4 c ->
     g1 ∉ A_big /\ g2 ∉ A_big /\ 2 <= A_big.card := fun g1 g2 hne hg1 hg2 hr1 hr2 c hg1S hg2S => by
   have hgp : ∀ g, g ∈ Good4 -> rem g = 3 -> g ∈ S4 c ->
       g ∉ A_big /\ g ∈ (act.filter fun v => d3 v = 1 /\ v ∈ Vstar) \ S' ⟨c0.1, by omega⟩ := fun g hg hr hgS => by
     have hga := (mem_filter.mp hg).1
     have hd1 : d3 g = 1 := by have := hG4_d3_le1 g hg; have := hforb_d3_pos g c ((hforb_iff g c).mpr hgS); omega
     have ⟨hnc0, hnt5⟩ := hS4_d1_props g hga hd1 c hgS
     have hgA : g ∈ A_last := hAlast_d1 g (mem_sdiff.mpr ⟨hga, hnt5⟩) (by omega)
     have hnt2 : g ∉ tight2 := fun ht => by dsimp only [rem, need] at hr; rw [if_pos (by omega : d3 g <= 2), hd1, if_pos ht, if_pos hgA] at hr; omega
     have hnAb : g ∉ A_big := fun hAb => by dsimp only [rem, need] at hr; rw [if_pos (by omega : d3 g <= 2), hd1, if_pos hAb, if_pos hgA] at hr; omega
     have hgV : g ∈ Vstar := by rcases hact_part g hga with hV | hO; exact hV; exact absurd (hOA_t2' g hga hO) hnt2
     exact ⟨hnAb, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hga, hd1, hgV⟩, hnc0⟩⟩
   obtain ⟨hnAb1, h1m⟩ := hgp g1 hg1 hr1 hg1S
   obtain ⟨hnAb2, h2m⟩ := hgp g2 hg2 hr2 hg2S
   have hD1V_ge2 : 2 <= ((act.filter fun v => d3 v = 1 /\ v ∈ Vstar) \ S' ⟨c0.1, by omega⟩).card := by
     have := card_le_card (insert_subset h1m (singleton_subset_iff.mpr h2m)); rwa [card_pair hne] at this
   have har : ∀ a d0 d1o d1v : ℕ, a = d0 + min 1 d1o + min (min 2 (3 - d0) - min 1 d1o) d1v -> 2 <= d1v -> 2 <= a := by
     intro a d0 d1o d1v ha h2; omega
   exact ⟨hnAb1, hnAb2, har _ _ _ _ hAbig_exact hD1V_ge2⟩
 have hD1_pair_S4_rem2 : ∀ ga gb : Fin 13, ga ≠ gb -> ga ∈ act -> gb ∈ act ->
     (act.filter fun v => d3 v <= 1) = {ga, gb} -> ∀ c : Fin 4, ga ∈ S4 c -> gb ∈ S4 c ->
     rem ga <= 2 /\ rem gb <= 2 := fun ga gb hne hga hgb hD1eq c hgaS hgbS => by
   have hda1 : d3 ga = 1 := by have := hforb_d3_pos ga c ((hforb_iff ga c).mpr hgaS); have := (mem_filter.mp (hD1eq ▸ mem_insert_self ga {gb})).2; omega
   have hdb1 : d3 gb = 1 := by have := hforb_d3_pos gb c ((hforb_iff gb c).mpr hgbS); have := (mem_filter.mp (hD1eq ▸ mem_insert_of_mem (mem_singleton_self gb))).2; omega
   have ⟨hanc0, hant5⟩ := hS4_d1_props ga hga hda1 c hgaS
   have ⟨hbnc0, hbnt5⟩ := hS4_d1_props gb hgb hdb1 c hgbS
   have hgaA : ga ∈ A_last := hAlast_d1 ga (mem_sdiff.mpr ⟨hga, hant5⟩) (by omega)
   have hgbA : gb ∈ A_last := hAlast_d1 gb (mem_sdiff.mpr ⟨hgb, hbnt5⟩) (by omega)
   have hD0_0 : (act.filter fun v => d3 v = 0).card = 0 := card_eq_zero.mpr (by
     ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hva, h0⟩
     have : v ∈ ({ga, gb} : Finset (Fin 13)) := hD1eq ▸ mem_filter.mpr ⟨hva, by omega⟩
     simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> omega)
   have hAb_subD1 : A_big ⊆ {ga, gb} := fun v hv => hD1eq ▸ mem_filter.mpr ⟨(mem_sdiff.mp (hAbig_sub hv)).1, hAbig_d3le1 v hv⟩
   by_cases hBothO : ga ∈ OutStar /\ gb ∈ OutStar
   . constructor
     . dsimp only [rem, need]; rw [if_pos (by omega : d3 ga <= 2), hda1, if_pos (hOA_t2' ga hga hBothO.1), if_pos hgaA]; omega
     . dsimp only [rem, need]; rw [if_pos (by omega : d3 gb <= 2), hdb1, if_pos (hOA_t2' gb hgb hBothO.2), if_pos hgbA]; omega
   ·
     have hD1OV : ((act.filter fun v => d3 v = 1 /\ v ∈ OutStar) \ S' ⟨c0.1, by omega⟩).card +
         ((act.filter fun v => d3 v = 1 /\ v ∈ Vstar) \ S' ⟨c0.1, by omega⟩).card ≥ 2 := by
       have hdj : Disjoint ((act.filter fun v => d3 v = 1 /\ v ∈ OutStar) \ S' ⟨c0.1, by omega⟩)
           ((act.filter fun v => d3 v = 1 /\ v ∈ Vstar) \ S' ⟨c0.1, by omega⟩) :=
         disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp h1).1).2.2).2 (mem_filter.mp (mem_sdiff.mp h2).1).2.2
       have hsub : ({ga, gb} : Finset (Fin 13)) ⊆ ((act.filter fun v => d3 v = 1 /\ v ∈ OutStar) \ S' ⟨c0.1, by omega⟩) ∪
           ((act.filter fun v => d3 v = 1 /\ v ∈ Vstar) \ S' ⟨c0.1, by omega⟩) := by
         intro v hv; simp only [mem_insert, mem_singleton] at hv
         rcases hv with h1 | h2
         . rw [h1]; rcases hact_part ga hga with hV | hO
           . exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hga, hda1, hV⟩, hanc0⟩)
           . exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hga, hda1, hO⟩, hanc0⟩)
         . rw [h2]; rcases hact_part gb hgb with hV | hO
           . exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hgb, hdb1, hV⟩, hbnc0⟩)
           . exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hgb, hdb1, hO⟩, hbnc0⟩)
       have := card_le_card hsub; rwa [card_pair hne, card_union_of_disjoint hdj] at this
     have hD1V_pos : 1 <= ((act.filter fun v => d3 v = 1 /\ v ∈ Vstar) \ S' ⟨c0.1, by omega⟩).card := by
       by_cases haV : ga ∈ Vstar
       . exact card_pos.mpr ⟨ga, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hga, hda1, haV⟩, hanc0⟩⟩
       . have haO : ga ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hga, haV⟩
         have hbV : gb ∈ Vstar := by by_contra hnV; exact hBothO ⟨haO, mem_sdiff.mpr ⟨hact_sub_U12 hgb, hnV⟩⟩
         exact card_pos.mpr ⟨gb, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hgb, hdb1, hbV⟩, hbnc0⟩⟩
     have hAb2 : 2 <= A_big.card := by
       have har : ∀ a d1o d1v : ℕ, a = 0 + min 1 d1o + min (min 2 (3 - 0) - min 1 d1o) d1v -> 2 <= d1o + d1v -> 1 <= d1v -> 2 <= a := by
         intro a d1o d1v ha hsum hv; omega
       exact har _ _ _ (hD0_0 ▸ hAbig_exact) hD1OV hD1V_pos
     have hAb_eq : A_big = {ga, gb} := eq_of_subset_of_card_le hAb_subD1 (by rw [card_pair hne]; exact hAb2)
     have hgaAb : ga ∈ A_big := hAb_eq.symm ▸ mem_insert_self ga {gb}
     have hgbAb : gb ∈ A_big := hAb_eq.symm ▸ mem_insert_of_mem (mem_singleton_self gb)
     constructor
     . dsimp only [rem, need]; rw [if_pos (by omega : d3 ga <= 2), hda1, if_pos hgaAb, if_pos hgaA]; omega
     . dsimp only [rem, need]; rw [if_pos (by omega : d3 gb <= 2), hdb1, if_pos hgbAb, if_pos hgbA]; omega
 have hD1_sing_S4_nAlw : ∀ g : Fin 13, g ∈ act -> (act.filter fun v => d3 v <= 1) = {g} ->
     ∀ c : Fin 4, g ∈ S4 c -> 2 <= rem g -> g ∉ Good4_always := fun g hga hD1eq c hgS hr2 hgAlw => by
   have hd1 : d3 g = 1 := by have := hforb_d3_pos g c ((hforb_iff g c).mpr hgS); have := (mem_filter.mp (hD1eq ▸ mem_singleton_self g)).2; omega
   have ⟨hnc0, hnt5⟩ := hS4_d1_props g hga hd1 c hgS
   have hgA : g ∈ A_last := hAlast_d1 g (mem_sdiff.mpr ⟨hga, hnt5⟩) (by omega)
   have hD0_0 : (act.filter fun v => d3 v = 0).card = 0 := card_eq_zero.mpr (by
     ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hva, h0⟩
     have hv_eq : v = g := mem_singleton.mp (hD1eq ▸ mem_filter.mpr ⟨hva, by omega⟩)
     rw [hv_eq] at h0; omega)
   have hAb_pos : 1 <= A_big.card := by
     have h1 : 1 <= ((act.filter fun v => d3 v = 1 /\ v ∈ OutStar) \ S' ⟨c0.1, by omega⟩).card \/
         1 <= ((act.filter fun v => d3 v = 1 /\ v ∈ Vstar) \ S' ⟨c0.1, by omega⟩).card := by
       rcases hact_part g hga with hV | hO
       . exact Or.inr (card_pos.mpr ⟨g, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hga, hd1, hV⟩, hnc0⟩⟩)
       . exact Or.inl (card_pos.mpr ⟨g, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hga, hd1, hO⟩, hnc0⟩⟩)
     have har : ∀ a d1o d1v : ℕ, a = 0 + min 1 d1o + min (min 2 (3 - 0) - min 1 d1o) d1v -> (1 <= d1o \/ 1 <= d1v) -> 1 <= a := by
       intro a d1o d1v ha h; omega
     exact har _ _ _ (hD0_0 ▸ hAbig_exact) h1
   have hAb_eq : A_big = {g} := eq_of_subset_of_card_le
     (fun v hv => hD1eq ▸ mem_filter.mpr ⟨(mem_sdiff.mp (hAbig_sub hv)).1, hAbig_d3le1 v hv⟩)
     (by rw [card_singleton]; exact hAb_pos)
   have hgAb : g ∈ A_big := hAb_eq.symm ▸ mem_singleton_self g
   have hnt2 : g ∉ tight2 := fun ht => by
     dsimp only [rem, need] at hr2; rw [if_pos (by omega : d3 g <= 2), hd1, if_pos ht, if_pos hgAb, if_pos hgA] at hr2; omega
   have hr_le2 : rem g <= 2 := by
     dsimp only [rem, need]; rw [if_pos (by omega : d3 g <= 2), hd1, if_pos hgAb, if_pos hgA]; omega
   rcases (hG4a_iff g hga).mp hgAlw with ⟨h3, _⟩ | ⟨_, ht, _, _⟩
   . omega
   . exact hnt2 ht
 have hB3_1_O : ∀ v ∈ B3, rem v = 1 -> v ∈ OutStar := fun v hv hr1 => by
   have hva := hB3_sub hv; have hnA := (mem_filter.mp hv).2.1; have hnVt := (mem_filter.mp hv).2.2.2
   rcases hact_part v hva with hV | hO
   . exfalso
     have hnt2 : v ∉ tight2 := fun ht => hnVt ⟨hV, ht⟩
     have hd := hd3_act v hva
     by_cases hd2 : d3 v = 2
     . have hnAb : v ∉ A_big := fun hAb => by have := hAbig_d3le1 v hAb; omega
       dsimp only [rem, need] at hr1; rw [if_pos hd, hd2, if_neg hnt2, if_neg hnAb, if_neg hnA] at hr1; omega
     . have hnt5 : v ∉ t5 := fun h5 => by have := hVstar_t5_d2 v hV h5; omega
       exact hnA (hAlast_d1 v (mem_sdiff.mpr ⟨hva, hnt5⟩) (by omega))
   . exact hO
 have hB3_2_V : ∀ v ∈ B3, rem v = 2 -> ∀ c : Fin 4, v ∈ S4 c -> v ∈ Vstar := fun v hv hr2 c hvS => by
   have hva := hB3_sub hv; have hnA := (mem_filter.mp hv).2.1
   have hd := hd3_act v hva
   have hd2 : d3 v = 2 := by
     by_contra hne
     have hd1 : d3 v = 1 := by have := hforb_d3_pos v c ((hforb_iff v c).mpr hvS); omega
     have hnt5 := (hS4_d1_props v hva hd1 c hvS).2
     exact hnA (hAlast_d1 v (mem_sdiff.mpr ⟨hva, hnt5⟩) (by omega))
   have hnt2 : v ∉ tight2 := fun ht => by have := hd2_t2_rem1 v hva hd2 ht; omega
   rcases hact_part v hva with hV | hO
   . exact hV
   . exact absurd (hOA_t2' v hva hO) hnt2
 have hS12_rem1 : ∀ i j : Fin 4, i ≠ j -> ∀ w ∈ act, w ∉ B3 -> w ∈ S4 i -> w ∈ S4 j -> rem w <= 1 := fun i j hij w hw hnB hwi hwj => by
   have hd := hd3_act w hw
   have hd2 : d3 w = 2 := by have := hforb_d3_ge2 w i j hij ((hforb_iff w i).mpr hwi) ((hforb_iff w j).mpr hwj); omega
   by_cases hr0 : rem w = 0
   . omega
   . have hn := (hB3_iff w hw (by omega)).not.mp hnB; push Not at hn
     by_cases hA : w ∈ A_last
     . exact hd2_Al_rem1 w hA hd2
     . exact hd2_t2_rem1 w hw hd2 (hn hA).2
 have hno3 : ∀ i j c : Fin 4, i ≠ j -> ∀ K : Finset (Fin 13), K.card = 3 ->
     (∀ v ∈ K, v ∈ Vstar /\ v ∈ B3 /\ rem v = 2) ->
     Disjoint K (S4 i) -> Disjoint K (S4 j) ->
     (∀ v ∈ K, (N3 v ∩ S4 i).card <= 1 /\ (N3 v ∩ S4 j).card <= 1) -> ¬ K ⊆ S4 c := fun i j c hij K hK3 hKp hdi hdj hN1 =>
   no_3bad_vstar L3 hcard3 hlin3 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq c3 hc3 S' hS'_cov hS'_mem hv0_n5
     (col4 i) (col4 j) (fun h => hij (Fin.succAbove_right_injective h))
     (hS4_props i).1 (hS4_props j).1 (hS12_props i j hij).2.2 K hK3 (fun v hv => (hKp v hv).1)
     (fun v hv => by
       change d3 v = 2
       have hvB := (hKp v hv).2.1; have hva := hB3_sub hvB; have hd := hd3_act v hva
       by_contra hne
       have hnt5 : v ∉ t5 := fun h5 => by have := hVstar_t5_d2 v (hKp v hv).1 h5; omega
       exact (mem_filter.mp hvB).2.1 (hAlast_d1 v (mem_sdiff.mpr ⟨hva, hnt5⟩) (by omega)))
     hdi hdj (fun v hv => (hN1 v hv).1) (fun v hv => (hN1 v hv).2) (col4 c) (le_of_eq (hS4_props c).1)
 have hG4_not_always : ∀ g ∈ Good4, g ∉ Good4_always ->
     (rem g = 2 /\ g ∈ A_last /\ d3 g = 1 /\ (forb4' g).card <= 1) \/
     (rem g = 3 /\ g ∈ t5 /\ d3 g = 1 /\ forb4' g = ∅ /\ 1 <= A_big.card /\ A_big ⊆ A_last) := fun g hg hnga => by
   have hga := (mem_filter.mp hg).1; have hd := hG4_d3_le1 g hg
   rcases (hG4_iff g hga).mp hg with hr3 | ⟨hr2, hA⟩ | hvt
   . right
     have hnA : g ∉ A_last := fun hA => hnga ((hG4a_iff g hga).mpr (Or.inl ⟨hr3, Or.inl hA⟩))
     have hgt5 : g ∈ t5 := by by_contra hn5; exact hnA (hAlast_d1 g (mem_sdiff.mpr ⟨hga, hn5⟩) hd)
     have hgd1 : d3 g = 1 := by have := ht5_d3_pos g hgt5; omega
     have hfb0 : forb4' g = ∅ := ht5_d1_forb g hga hgd1 hgt5
     have hgO : g ∈ OutStar := by rcases hact_part g hga with hV | hO; exfalso; have := hVstar_t5_d2 g hV hgt5; omega; exact hO
     have hgnt : g ∈ tight2 := hOA_t2' g hga hgO
     have hgnAb : g ∉ A_big := fun hAb => by dsimp only [rem, need] at hr3; rw [if_pos (by omega : d3 g <= 2), hgd1, if_pos hgnt, if_pos hAb] at hr3; omega
     have hgnc0 : g ∉ S' ⟨c0.1, by omega⟩ := fun hSc0 => by
       obtain ⟨A, hAc, hgA⟩ := hS'_mem ⟨c0.1, by omega⟩ g hSc0
       have hne : A.1 ≠ t5 := fun h => by
         have hEq : c3 A = 5 := (congrArg c3 (Subtype.ext h : A = ⟨t5, ht5⟩)).trans ht5_c
         have := congrArg (fun x : Fin 6 => x.1) (hAc.symm.trans hEq); dsimp only at this; omega
       have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨A.2, hgA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hgt5⟩)) : ({A.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => g ∈ b)
       rw [card_pair hne] at h2; change 2 <= d3 g at h2; omega
     have hAb_pos : 1 <= A_big.card := by
       have h1 : 1 <= ((act.filter fun v => d3 v = 1 /\ v ∈ OutStar) \ S' ⟨c0.1, by omega⟩).card :=
         card_pos.mpr ⟨g, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hga, hgd1, hgO⟩, hgnc0⟩⟩
       have har : ∀ a d0 d1o d1v : ℕ, a = d0 + min 1 d1o + min (min 2 (3 - d0) - min 1 d1o) d1v -> 1 <= d1o -> 1 <= a := by
         intro a d0 d1o d1v ha ho; omega
       exact har _ _ _ _ hAbig_exact h1
     have hAb_subA : A_big ⊆ A_last := fun v hv => by
       have hva := (mem_sdiff.mp (hAbig_sub hv)).1; have hvd1 := hAbig_d3le1 v hv
       refine hAlast_d1 v (mem_sdiff.mpr ⟨hva, fun hvt5 => ?_⟩) hvd1
       have hne : v ≠ g := fun h => hgnAb (h ▸ hv)
       have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨hvt5, hvd1⟩)
         (singleton_subset_iff.mpr (mem_filter.mpr ⟨hgt5, by omega⟩)) : ({v, g} : Finset (Fin 13)) ⊆ t5.filter fun x => d3 x <= 1)
       rw [card_pair hne] at h2; omega
     exact ⟨hr3, hgt5, hgd1, hfb0, hAb_pos, hAb_subA⟩
   . left
     have hgd1 : d3 g = 1 := by
       by_contra hne; have h0 : d3 g = 0 := by omega
       dsimp only [rem, need] at hr2
       rw [if_pos (by omega : d3 g <= 2), h0, if_pos (hD0_t2 g hga h0), if_pos (hD0_Abig g hga h0), if_pos hA] at hr2; omega
     have hfb1 : (forb4' g).card <= 1 := by
       by_contra hgt; push Not at hgt
       obtain ⟨ca, hca, cb, hcb, hab⟩ := one_lt_card.mp hgt
       have := hforb_d3_ge2 g ca cb hab hca hcb; omega
     exact ⟨hr2, hA, hgd1, hfb1⟩
   . exact absurd ((hG4a_iff g hga).mpr (Or.inr hvt)) hnga
 have hperm_ok : permOk tight2 A_last N3 S4 Sch := by
   by_contra hnot_perm
   let f : Fin 4 -> Finset (Fin 13) := fun c => univ.filter fun v => c ∈ Sch v
   let C4 := univ.filter fun c : Fin 4 => (f c).card = 4
   change C4.card <= 2 at hC4_le2
   by_cases hC4_0 : C4.card = 0
   ·
     have hld_le3 : ∀ c : Fin 4, (f c).card <= 3 := fun c => by
       have h4 : (f c).card <= 4 := hld_le4 c
       have hne4 : (f c).card ≠ 4 := fun h => by
         have : 0 < C4.card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, h⟩⟩; omega
       omega
     let GoodAlone : Fin 4 -> Prop := fun c => (f c).card <= 2 \/ ∃ v, c ∈ Sch v /\ (v ∉ B3 \/ 2 <= (N3 v ∩ S4 c).card)
     have hbad_props : ∀ c : Fin 4, ¬ GoodAlone c -> (f c).card = 3 /\ ∀ v, c ∈ Sch v -> v ∈ B3 /\ (N3 v ∩ S4 c).card <= 1 := fun c hng => by
       have h3 := hld_le3 c; dsimp only [GoodAlone] at hng; push Not at hng
       exact ⟨by omega, fun v hv => ⟨(hng.2 v hv).1, by have := (hng.2 v hv).2; omega⟩⟩
     let Bad := univ.filter fun c : Fin 4 => ¬ GoodAlone c
     have hBad_le2 : Bad.card <= 2 := by
       by_contra hgt; push Not at hgt
       have hsum9 : 9 <= ∑ v ∈ B3, rem v := by
         have h1 : 3 * Bad.card <= ∑ c ∈ Bad, (f c).card := by
           calc 3 * Bad.card = ∑ _c ∈ Bad, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
             _ <= _ := sum_le_sum fun c hc => le_of_eq (hbad_props c (mem_filter.mp hc).2).1.symm
         have h2 : ∑ c ∈ Bad, (f c).card <= ∑ v ∈ B3, rem v := by
           have heq : ∀ c ∈ Bad, (f c).card = ∑ v ∈ B3, (if c ∈ Sch v then 1 else 0) := fun c hc => by
             rw [← card_filter]; congr 1; ext v; simp only [mem_filter, f, mem_univ, true_and]
             exact ⟨fun hv => ⟨((hbad_props c (mem_filter.mp hc).2).2 v hv).1, hv⟩, fun h => h.2⟩
           rw [sum_congr rfl heq, sum_comm]
           refine sum_le_sum fun v _ => ?_
           rw [← card_filter]; exact (card_le_card fun c hc => (mem_filter.mp hc).2).trans (le_of_eq (hSc v))
         omega
       omega
     by_cases hBad2 : Bad.card = 2
     . obtain ⟨ca, cb, hab, hBad_eq⟩ := card_eq_two.mp hBad2
       obtain ⟨cc, cd, hac, had, hbc, hbd, hcd, _⟩ := exists_other2_fin4 ca cb hab
       have hca_m : ca ∈ Bad := hBad_eq.symm ▸ mem_insert_self ca {cb}
       have hcb_m : cb ∈ Bad := hBad_eq.symm ▸ mem_insert_of_mem (mem_singleton_self cb)
       have hca_bad : ¬ GoodAlone ca := (mem_filter.mp hca_m).2
       have hcb_bad : ¬ GoodAlone cb := (mem_filter.mp hcb_m).2
       have hcc_good : GoodAlone cc := by
         by_contra hn; have : cc ∈ ({ca, cb} : Finset (Fin 4)) := hBad_eq ▸ mem_filter.mpr ⟨mem_univ _, hn⟩
         simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact hac rfl; exact hbc rfl
       have hcd_good : GoodAlone cd := by
         by_contra hn; have : cd ∈ ({ca, cb} : Finset (Fin 4)) := hBad_eq ▸ mem_filter.mpr ⟨mem_univ _, hn⟩
         simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact had rfl; exact hbd rfl
       have ⟨hca3, hcaB⟩ := hbad_props ca hca_bad
       have ⟨hcb3, hcbB⟩ := hbad_props cb hcb_bad
       have hto2 : ∀ c, GoodAlone c -> (f c).card <= 2 \/ ∃ v, c ∈ Sch v /\ (v ∉ B3 \/ 2 <= (N3 v ∩ S4 c).card \/ cd ∈ Sch v) := fun c hG => by
         rcases hG with h | ⟨v, hv, ho⟩; exact Or.inl h; exact Or.inr ⟨v, hv, ho.imp id Or.inl⟩
       have hto2' : ∀ c, GoodAlone c -> (f c).card <= 2 \/ ∃ v, c ∈ Sch v /\ (v ∉ B3 \/ 2 <= (N3 v ∩ S4 c).card \/ cc ∈ Sch v) := fun c hG => by
         rcases hG with h | ⟨v, hv, ho⟩; exact Or.inl h; exact Or.inr ⟨v, hv, ho.imp id Or.inl⟩
       by_cases hm_ac : (f ca ∩ f cc).Nonempty
       . obtain ⟨v, hv⟩ := hm_ac
         exact hnot_perm (permOk_of_3333 hact_part hOA_t2' hVstar_N3 hB3_iff hB3_r1_le2 hSch_act hSc
           cb ca cd cc hab.symm hbd hbc had hac hcd.symm (hld_le3 cb) (hld_le3 ca) (hld_le3 cd) (hld_le3 cc)
           (Or.inr ⟨v, (mem_filter.mp (mem_inter.mp hv).1).2, Or.inr (Or.inr (Or.inr (mem_filter.mp (mem_inter.mp hv).2).2))⟩)
           (hto2' cd hcd_good) hcc_good)
       . by_cases hm_ad : (f ca ∩ f cd).Nonempty
         . obtain ⟨v, hv⟩ := hm_ad
           exact hnot_perm (permOk_of_3333 hact_part hOA_t2' hVstar_N3 hB3_iff hB3_r1_le2 hSch_act hSc
             cb ca cc cd hab.symm hbc hbd hac had hcd (hld_le3 cb) (hld_le3 ca) (hld_le3 cc) (hld_le3 cd)
             (Or.inr ⟨v, (mem_filter.mp (mem_inter.mp hv).1).2, Or.inr (Or.inr (Or.inr (mem_filter.mp (mem_inter.mp hv).2).2))⟩)
             (hto2 cc hcc_good) hcd_good)
         . by_cases hm_bc : (f cb ∩ f cc).Nonempty
           . obtain ⟨v, hv⟩ := hm_bc
             exact hnot_perm (permOk_of_3333 hact_part hOA_t2' hVstar_N3 hB3_iff hB3_r1_le2 hSch_act hSc
               ca cb cd cc hab had hac hbd hbc hcd.symm (hld_le3 ca) (hld_le3 cb) (hld_le3 cd) (hld_le3 cc)
               (Or.inr ⟨v, (mem_filter.mp (mem_inter.mp hv).1).2, Or.inr (Or.inr (Or.inr (mem_filter.mp (mem_inter.mp hv).2).2))⟩)
               (hto2' cd hcd_good) hcc_good)
           . by_cases hm_bd : (f cb ∩ f cd).Nonempty
             . obtain ⟨v, hv⟩ := hm_bd
               exact hnot_perm (permOk_of_3333 hact_part hOA_t2' hVstar_N3 hB3_iff hB3_r1_le2 hSch_act hSc
                 ca cb cc cd hab hac had hbc hbd hcd (hld_le3 ca) (hld_le3 cb) (hld_le3 cc) (hld_le3 cd)
                 (Or.inr ⟨v, (mem_filter.mp (mem_inter.mp hv).1).2, Or.inr (Or.inr (Or.inr (mem_filter.mp (mem_inter.mp hv).2).2))⟩)
                 (hto2 cc hcc_good) hcd_good)
             . obtain ⟨Sch', hSc', hSd', hE', hok'⟩ := b3_pair_322221 hact_part hOA_t2' hVstar_N3 hB3_iff hB3_sum_le8 hB3_r1_le2
                 hB3_1_O hB3_2_V hF2_le2 hforb_iff hforb_le2 hS4_le5 hS12_O hS12_le3 hS12_rem1 hno3
                 Sch hSc hSd hSch_act hE_min hld_le3 ca cb cc cd hab hac had hbc hbd hcd hca3 hcb3 hcaB hcbB
                 (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hm_ac))
                 (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hm_ad))
                 (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hm_bc))
                 (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hm_bd))
               have hle := hg_min Sch' hSc' hSd' hE'
               dsimp only [lexG] at hle; rw [if_neg hnot_perm, if_pos hok'] at hle
               have h1 : (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch' v).card = 4 /\ (univ.filter fun v => c ∈ Sch' v) ∩ Good4 = ∅).card <= 4 :=
                 (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
               have h2 : (univ.filter fun c : Fin 4 => (univ.filter fun v => c ∈ Sch' v).card = 3 /\ (univ.filter fun v => c ∈ Sch' v) ⊆ B3).card <= 4 :=
                 (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
               by_cases hc1 : C4_ok B3 Good4 Good4_always N3 S4 Sch <;>
                 by_cases hc2 : C4_ok B3 Good4 Good4_always N3 S4 Sch' <;>
                 simp only [hc1, hc2, ite_true, ite_false] at hle <;> omega
     ·
       have hex0 : ∃ c0' : Fin 4, ∀ c : Fin 4, c ≠ c0' -> GoodAlone c := by
         by_cases h0 : Bad.card = 0
         . exact ⟨0, fun c _ => by by_contra hn; have hpos : 0 < Bad.card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hn⟩⟩; omega⟩
         . obtain ⟨cb, hcb_eq⟩ := card_eq_one.mp (by omega : Bad.card = 1)
           exact ⟨cb, fun c hne => by by_contra hn; exact hne (mem_singleton.mp (hcb_eq ▸ mem_filter.mpr ⟨mem_univ _, hn⟩))⟩
       obtain ⟨c0', hoth_good⟩ := hex0
       obtain ⟨c1', c2', c3', h01, h02, h03, h12, h13, h23, _⟩ := exists_other3_fin4 c0'
       exact hnot_perm (permOk_of_3333 hact_part hOA_t2' hVstar_N3 hB3_iff hB3_r1_le2 hSch_act hSc
         c0' c1' c2' c3' h01 h02 h03 h12 h13 h23 (hld_le3 c0') (hld_le3 c1') (hld_le3 c2') (hld_le3 c3')
         (by rcases hoth_good c1' h01.symm with h | ⟨v, hv, ho⟩; exact Or.inl h; exact Or.inr ⟨v, hv, ho.imp id Or.inl⟩)
         (by rcases hoth_good c2' h02.symm with h | ⟨v, hv, ho⟩; exact Or.inl h; exact Or.inr ⟨v, hv, ho.imp id Or.inl⟩)
         (hoth_good c3' h03.symm))
   ·
     have hT1 := tier1_c4_has_good4 hsum20 hd3_act (hAbig_sub.trans sdiff_subset) hAbig_d3le1
       hAbig_ge2_of_G4_rem3 hG4a_sub hforb_iff hforb_le2 hforb_d3_ge2 hG4_d3_le1 hG4_S4_unique
       hG4_rem2_B3 hG4_rem_pos hB3_sum_le8 hF2_le2 hS4_le5 hS12_le3 hsum_rem_le13 hrem_le3 hSch_act
       Sch hSc hSd hE_min hg_min hcut hnot_perm hld_le4 hC4_le2 hG4_empty hpair_nonG4
     have hC4_ok := tier2_c4_ok hact_le9 hsum20 hd3_act hAbig_d3le1 hAlast_sub hAlast_5_or hAlast_d1
       hB3_iff hB3_sum_le8 hB3_r1_le2 hB3_1_O hB3_2_V hG4_iff hG4a_iff hG4_not_always ht5_d1_forb
       hd2_t2_rem1 hforb_iff hforb_d3_pos hS4_le5 hS4_t5_le1 hS12_O hno3 hsum_rem_le13 hrem_le3 hSch_act
       Sch hSc hSd hE_min hg_min hnot_perm hld_le4 hC4_le2 hT1
     by_cases hC4_1 : C4.card = 1
     . exact tier3_c4_eq1 hact_part hOA_t2' hVstar_N3 hact_le9 (hcard3 t5 ht5) hsum20 hd3_act
         (hAbig_sub.trans sdiff_subset) hAbig_d3le1 hAbig_ge2_of_G4_rem3 hAlast_sub hAlast_5_or hAlast_d1
         hB3_sub hB3_djA hB3_iff hB3_sum_le8 hB3_r1_le2 hG4_iff hG4a_iff hG4_d3_le1 hG4_S4_unique
         hG4_rem2_B3 hB3_rem3_forb ht5_d1_forb ht5_d3_pos ht5_D1_le1 hD1_B3_rem2 hforb_iff hforb_le2
         hF2_le2 hS4_le5 hS12_le3 hrem_le3 hSch_act Sch hSc hSd hE_min hg_min hnot_perm hld_le4 hC4_1 hC4_ok
     . have hC4_2 : C4.card = 2 := by omega
       exact tier3_c4_eq2 hact_part hOA_t2' hVstar_N3 hact_le9 (hcard3 t5 ht5) hsum20 hd3_act
         hAlast_sub hAlast_5_or hAlast_d1 hB3_sub hB3_djA hB3_iff hB3_sum_le8 hB3_r1_le2 hG4_iff hG4a_iff
         hG4_d3_le1 hD1_S4_unique hD1_pair_S4_rem2 hD1_sing_S4_nAlw hB3_rem3_forb ht5_d1_forb
         hd2_Al_rem1 hd2_t2_rem1 hforb_iff hforb_d3_pos hforb_le2 hF2_le2 hS4_le5 hS4_t5_le1
         hsum_rem_le13 hrem_le3 hSch_act Sch hSc hSd hE_min hg_min hnot_perm hld_le4 hC4_2 hC4_ok
 obtain ⟨perm, hperm⟩ := hperm_ok
 let cols : Fin 6 -> Fin 6 := fun t =>
   if h0 : t.1 = 0 then ⟨c0.1, by omega⟩
   else if h5 : t.1 = 5 then 5
   else ⟨(col4 (perm ⟨t.1 - 1, by omega⟩)).1, by omega⟩
 have hcols_inj : Function.Injective cols := fun t1 t2 heq => by
   dsimp only [cols] at heq
   by_cases h10 : t1.1 = 0 <;> by_cases h20 : t2.1 = 0
   . exact Fin.ext (by omega)
   . rw [dif_pos h10, dif_neg h20] at heq
     by_cases h25 : t2.1 = 5
     . rw [dif_pos h25] at heq; have := congrArg (fun x : Fin 6 => x.1) heq; dsimp only at this; omega
     . rw [dif_neg h25] at heq
       exact absurd (Fin.ext (congrArg (fun x : Fin 6 => x.1) heq) : c0 = col4 _).symm (Fin.succAbove_ne c0 _)
   . rw [dif_neg h10, dif_pos h20] at heq
     by_cases h15 : t1.1 = 5
     . rw [dif_pos h15] at heq; have := congrArg (fun x : Fin 6 => x.1) heq; dsimp only at this; omega
     . rw [dif_neg h15] at heq
       exact absurd (Fin.ext (congrArg (fun x : Fin 6 => x.1) heq) : col4 _ = c0) (Fin.succAbove_ne c0 _)
   . rw [dif_neg h10, dif_neg h20] at heq
     by_cases h15 : t1.1 = 5 <;> by_cases h25 : t2.1 = 5
     . exact Fin.ext (by omega)
     . rw [dif_pos h15, dif_neg h25] at heq; have := congrArg (fun x : Fin 6 => x.1) heq; dsimp only at this; omega
     . rw [dif_neg h15, dif_pos h25] at heq; have := congrArg (fun x : Fin 6 => x.1) heq; dsimp only at this; omega
     . rw [dif_neg h15, dif_neg h25] at heq
       have hp := perm.injective (Fin.succAbove_right_injective (Fin.ext (congrArg (fun x : Fin 6 => x.1) heq)))
       have := congrArg (fun x : Fin 4 => x.1) hp; dsimp only at this
       exact Fin.ext (by omega)
 let A : Fin 6 -> Finset (Fin 13) := fun t =>
   if h0 : t.1 = 0 then A_big
   else if h5 : t.1 = 5 then A_last
   else univ.filter fun v => perm ⟨t.1 - 1, by omega⟩ ∈ Sch v
 let score : Fin 6 -> Fin 13 -> ℕ := fun t v =>
   if h0 : t.1 = 0 then (if d3 v = 0 then 3 else if v ∈ Vstar then 2 else 1)
   else if h5 : t.1 = 5 then 4 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ t5).card
   else (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm ⟨t.1 - 1, by omega⟩)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (⟨t.1 - 1, by omega⟩ : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card)
 have hneed_eq : ∀ v : Fin 13, (univ.filter fun t : Fin 6 => v ∈ A t).card = need v := fun v => by
   have hsum : (univ.filter fun t : Fin 6 => v ∈ A t).card =
       (if v ∈ A_big then 1 else 0) + (Sch v).card + (if v ∈ A_last then 1 else 0) := by
     have hmid : ((univ.filter fun t : Fin 6 => v ∈ A t).filter fun t => t.1 ≠ 0 /\ t.1 ≠ 5).card = (Sch v).card := by
       refine card_bij (fun t ht => perm ⟨t.1 - 1, by have := (mem_filter.mp ht).2; omega⟩)
         (fun t ht => by
           have hmem := (mem_filter.mp (mem_filter.mp ht).1).2
           have hne := (mem_filter.mp ht).2
           dsimp only [A] at hmem; rw [dif_neg hne.1, dif_neg hne.2] at hmem
           exact (mem_filter.mp hmem).2)
         (fun t1 h1 t2 h2 heq => by
           have hp := perm.injective heq
           have hne1 := (mem_filter.mp h1).2; have hne2 := (mem_filter.mp h2).2
           have := congrArg (fun x : Fin 4 => x.1) hp; dsimp only at this; exact Fin.ext (by omega))
         (fun c hc => by
           let j := perm.symm c
           have hj4 : j.1 < 4 := j.2
           refine ⟨⟨j.1 + 1, by omega⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, by dsimp; omega, by dsimp; omega⟩, by simp [j]⟩
           dsimp only [A]; rw [dif_neg (by omega), dif_neg (by omega)]
           refine mem_filter.mpr ⟨mem_univ v, ?_⟩
           have : (⟨j.1 + 1 - 1, by omega⟩ : Fin 4) = j := Fin.ext (by simp)
           rw [this]; exact perm.apply_symm_apply c ▸ hc)
     rw [← hmid]
     have hsp := card_filter_add_card_filter_not (s := univ.filter fun t : Fin 6 => v ∈ A t) (p := fun t => t.1 ≠ 0 /\ t.1 ≠ 5)
     have h05 : ((univ.filter fun t : Fin 6 => v ∈ A t).filter fun t => ¬ (t.1 ≠ 0 /\ t.1 ≠ 5)).card =
         (if v ∈ A_big then 1 else 0) + (if v ∈ A_last then 1 else 0) := by
       have heq : ((univ.filter fun t : Fin 6 => v ∈ A t).filter fun t => ¬ (t.1 ≠ 0 /\ t.1 ≠ 5)) =
           (if v ∈ A_big then {(0 : Fin 6)} else ∅) ∪ (if v ∈ A_last then {(5 : Fin 6)} else ∅) := by
         ext t; simp only [mem_filter, mem_univ, true_and, mem_union]
         constructor
         . rintro ⟨htA, hnot⟩
           have h05' : t = 0 \/ t = 5 := by
             by_cases h0 : t.1 = 0; exact Or.inl (Fin.ext h0)
             have h5 : t.1 = 5 := by by_contra h5; exact hnot ⟨h0, h5⟩
             exact Or.inr (Fin.ext h5)
           rcases h05' with rfl | rfl
           . left; dsimp only [A] at htA; rw [dif_pos (by simp)] at htA; rw [if_pos htA]; exact mem_singleton_self _
           . right; dsimp only [A] at htA; rw [dif_neg (by simp), dif_pos (by simp)] at htA; rw [if_pos htA]; exact mem_singleton_self _
         . intro hu
           rcases hu with h1 | h2
           . by_cases hAb : v ∈ A_big
             . rw [if_pos hAb, mem_singleton] at h1; subst h1
               refine ⟨?_, by simp⟩; dsimp only [A]; rw [dif_pos (by simp)]; exact hAb
             . rw [if_neg hAb] at h1; exact absurd h1 (notMem_empty _)
           . by_cases hAl : v ∈ A_last
             . rw [if_pos hAl, mem_singleton] at h2; subst h2
               refine ⟨?_, by simp⟩; dsimp only [A]; rw [dif_neg (by simp), dif_pos (by simp)]; exact hAl
             . rw [if_neg hAl] at h2; exact absurd h2 (notMem_empty _)
       rw [heq, card_union_of_disjoint (by
         refine disjoint_left.mpr fun t h1 h2 => ?_
         by_cases hAb : v ∈ A_big
         . rw [if_pos hAb, mem_singleton] at h1; subst h1
           by_cases hAl : v ∈ A_last
           . rw [if_pos hAl, mem_singleton] at h2; exact absurd h2 (by decide)
           . rw [if_neg hAl] at h2; exact notMem_empty _ h2
         . rw [if_neg hAb] at h1; exact notMem_empty _ h1)]
       by_cases hAb : v ∈ A_big <;> by_cases hAl : v ∈ A_last <;> simp [hAb, hAl]
     omega
   rw [hsum, hSc v]
   by_cases hv : v ∈ act
   . have hle := hle_need v hv; dsimp only [rem] at hle ⊢; omega
   . have hdgt : ¬ d3 v <= 2 := fun h => hv (mem_filter.mpr ⟨mem_univ v, h⟩)
     have hnAb : v ∉ A_big := fun h => hv (mem_sdiff.mp (hAbig_sub h)).1
     have hnAl : v ∉ A_last := fun h => hv (mem_sdiff.mp (hAlast_sub h)).1
     dsimp only [rem, need]; rw [if_neg hdgt, if_neg hnAb, if_neg hnAl]
 refine close_of_k6_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S' hS'_cov cols hcols_inj
   tight2 ((le_of_eq ht2_c).trans (min_le_left _ _)) A hneed_eq score (fun t v hv => ?_) (fun t b => ?_)
 ·
   have hvnotS : v ∉ S' (cols t) := by
     dsimp only [cols, A] at hv ⊢
     by_cases h0 : t.1 = 0
     . rw [dif_pos h0] at hv ⊢; exact (mem_sdiff.mp (hAbig_sub hv)).2
     . rw [dif_neg h0] at hv ⊢
       by_cases h5 : t.1 = 5
       . rw [dif_pos h5] at hv ⊢; rw [hS5_eq]; exact (mem_sdiff.mp (hAlast_sub hv)).2
       . rw [dif_neg h5] at hv ⊢
         exact fun hmem => disjoint_left.mp (hSd v) (mem_filter.mp hv).2 ((hforb_iff v _).mpr hmem)
   have hav := avail_lb_of_N3_inter L hsize hlin hcov hb3 (S' (cols t)) v hvnotS
   have hsd := card_sdiff_add_card_inter (S' (cols t)) (N3 v)
   rw [inter_comm] at hsd
   have hpf := pf_eq_need_sub_one_sub_fut A need v (hneed_eq v) t hv
   by_cases h0 : t.1 = 0
   . have ht0 : t = 0 := Fin.ext h0
     subst ht0
     have hp0 : (univ.filter fun t' : Fin 6 => t'.1 < (0 : Fin 6).1 /\ v ∈ A t').card = 0 :=
       card_eq_zero.mpr (by ext x; simp)
     have hvAb : v ∈ A_big := by dsimp only [A] at hv; rw [dif_pos (by simp)] at hv; exact hv
     have hvd1 := hAbig_d3le1 v hvAb
     have hcols0 : cols 0 = ⟨c0.1, by omega⟩ := by dsimp only [cols]; rw [dif_pos (by simp)]
     rw [hcols0] at hav hsd ⊢
     dsimp only [score]; rw [dif_pos (by simp), hp0, add_zero]
     rw [hSc0_9] at hsd
     by_cases hd0 : d3 v = 0
     . rw [if_pos hd0]
       refine le_trans ?_ hav
       change 3 <= 12 - 2 * d3 v - (S' ⟨c0.1, by omega⟩ \ N3 v).card; rw [hd0]; omega
     . rw [if_neg hd0]
       by_cases hV : v ∈ Vstar
       . rw [if_pos hV]
         obtain ⟨cs, _, hvs⟩ := mem_biUnion.mp (mem_erase.mp hV).2
         have hv0_in : v0 ∈ N3 v ∩ S' ⟨c0.1, by omega⟩ := mem_inter.mpr
           ⟨mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hV).1.symm, sOf cs, hsOf_mem cs, hvs, hsOf_v0 cs⟩,
             hSc0_eq.symm ▸ mem_union_left _ (hsOf_v0 cs0)⟩
         have h1 : 1 <= (N3 v ∩ S' ⟨c0.1, by omega⟩).card := card_pos.mpr ⟨v0, hv0_in⟩
         refine le_trans ?_ hav
         change 2 <= 12 - 2 * d3 v - (S' ⟨c0.1, by omega⟩ \ N3 v).card; omega
       . rw [if_neg hV]
         refine le_trans ?_ hav
         change 1 <= 12 - 2 * d3 v - (S' ⟨c0.1, by omega⟩ \ N3 v).card; omega
   . by_cases h5 : t.1 = 5
     . have ht5_eq : t = 5 := Fin.ext h5
       subst ht5_eq
       have hfut0 : (univ.filter fun t' : Fin 6 => (5 : Fin 6).1 < t'.1 /\ v ∈ A t').card = 0 :=
         card_eq_zero.mpr (by ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega)
       rw [hfut0, Nat.sub_zero] at hpf
       have hvAl : v ∈ A_last := by dsimp only [A] at hv; rw [dif_neg (by simp), dif_pos (by simp)] at hv; exact hv
       have hva : v ∈ act := (mem_sdiff.mp (hAlast_sub hvAl)).1
       have hd := hd3_act v hva
       have hneed_pos : 1 <= need v := by rw [← hneed_eq v]; exact card_pos.mpr ⟨5, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
       have hcols5 : cols 5 = 5 := by dsimp only [cols]; rw [dif_neg (by simp), dif_pos (by simp)]
       rw [hcols5] at hav hsd ⊢
       dsimp only [score]; rw [dif_neg (by simp), dif_pos (by simp)]
       rw [hS5_eq] at hav hsd ⊢; rw [hcard3 t5 ht5] at hsd
       dsimp only [need] at hpf hneed_pos; rw [if_pos hd] at hpf hneed_pos
       refine le_trans ?_ hav
       change 4 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ t5).card +
         (univ.filter fun t' : Fin 6 => t'.1 < (5 : Fin 6).1 /\ v ∈ A t').card <=
         12 - 2 * d3 v - (t5 \ N3 v).card
       omega
     ·
       let j : Fin 4 := ⟨t.1 - 1, by omega⟩
       have hvj : perm j ∈ Sch v := by dsimp only [A] at hv; rw [dif_neg h0, dif_neg h5] at hv; exact (mem_filter.mp hv).2
       have hva : v ∈ act := hSch_act v (by rw [← hSc v]; exact card_pos.mpr ⟨perm j, hvj⟩)
       have hd := hd3_act v hva
       have hneed_pos : 1 <= need v := by rw [← hneed_eq v]; exact card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
       have hfut_eq : (univ.filter fun t' : Fin 6 => t.1 < t'.1 /\ v ∈ A t').card =
           (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch v).card + (if v ∈ A_last then 1 else 0) := by
         have hsp := card_filter_add_card_filter_not (s := univ.filter fun t' : Fin 6 => t.1 < t'.1 /\ v ∈ A t') (p := fun t' => t'.1 = 5)
         have h5c : ((univ.filter fun t' : Fin 6 => t.1 < t'.1 /\ v ∈ A t').filter fun t' => t'.1 = 5).card =
             if v ∈ A_last then 1 else 0 := by
           by_cases hvA : v ∈ A_last
           . rw [if_pos hvA]; refine card_eq_one.mpr ⟨5, ?_⟩
             ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
             constructor
             . rintro ⟨_, hx5⟩; exact Fin.ext hx5
             . rintro rfl; refine ⟨⟨by omega, ?_⟩, rfl⟩; dsimp only [A]; rw [dif_neg (by simp), dif_pos (by simp)]; exact hvA
           . rw [if_neg hvA]; refine card_eq_zero.mpr ?_
             ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
             rintro ⟨⟨_, hxA⟩, hx5⟩; dsimp only [A] at hxA; rw [dif_neg (by omega), dif_pos hx5] at hxA; exact hvA hxA
         have hmc : ((univ.filter fun t' : Fin 6 => t.1 < t'.1 /\ v ∈ A t').filter fun t' => t'.1 ≠ 5).card =
             (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch v).card := by
           refine card_bij (fun t' ht' => ⟨t'.1 - 1, by have := (mem_filter.mp ht').2; omega⟩)
             (fun t' ht' => by
               have h1 := (mem_filter.mp (mem_filter.mp ht').1).2
               have h2 := (mem_filter.mp ht').2
               dsimp only [A] at h1; rw [dif_neg (by omega), dif_neg h2] at h1
               exact mem_filter.mpr ⟨mem_univ _, by dsimp only [j]; omega, (mem_filter.mp h1.2).2⟩)
             (fun a ha b hb heq => by
               have ha1 := (mem_filter.mp (mem_filter.mp ha).1).2.1; have hb1 := (mem_filter.mp (mem_filter.mp hb).1).2.1
               have := congrArg (fun x : Fin 4 => x.1) heq; dsimp only at this; exact Fin.ext (by omega))
             (fun j' hj' => by
               have hp := (mem_filter.mp hj').2
               have hj'4 : j'.1 < 4 := j'.2
               refine ⟨⟨j'.1 + 1, by omega⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp only [j] at hp ⊢; omega, ?_⟩, by dsimp; omega⟩, Fin.ext (by simp)⟩
               dsimp only [A]; rw [dif_neg (by omega), dif_neg (by omega)]
               refine mem_filter.mpr ⟨mem_univ v, ?_⟩
               have : (⟨j'.1 + 1 - 1, by omega⟩ : Fin 4) = j' := Fin.ext (by simp)
               rw [this]; exact hp.2)
         rw [← h5c, ← hmc]; rw [add_comm]; exact hsp.symm
       have hcols_t : cols t = ⟨(col4 (perm j)).1, by omega⟩ := by dsimp only [cols]; rw [dif_neg h0, dif_neg h5]
       rw [hcols_t] at hav hsd ⊢
       dsimp only [score]; rw [dif_neg h0, dif_neg h5]; 
       change (S4 (perm j) \ N3 v).card + (N3 v ∩ S4 (perm j)).card = (S4 (perm j)).card at hsd
       rw [(hS4_props (perm j)).1] at hsd
       change 12 - 2 * d3 v - (S4 (perm j) \ N3 v).card <= _ at hav
       dsimp only [need] at hpf hneed_pos; rw [if_pos hd] at hpf hneed_pos
       have hfut_lt : (univ.filter fun t' : Fin 6 => t.1 < t'.1 /\ v ∈ A t').card <=
           6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0) - 1 := by
         have hsub : (univ.filter fun t' : Fin 6 => t.1 < t'.1 /\ v ∈ A t') ⊆
             (univ.filter fun t' : Fin 6 => v ∈ A t').erase t := fun x hx =>
           mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hx).2.1; rw [h] at this; omega, mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.2⟩⟩
         have hle := card_le_card hsub
         have hmem_t : t ∈ univ.filter fun t' : Fin 6 => v ∈ A t' := mem_filter.mpr ⟨mem_univ t, hv⟩
         rw [card_erase_of_mem hmem_t, hneed_eq v] at hle
         dsimp only [need] at hle; rw [if_pos hd] at hle; exact hle
       refine le_trans ?_ hav
       change 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) +
         (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch v).card +
         (univ.filter fun t' : Fin 6 => t'.1 < t.1 /\ v ∈ A t').card <=
         12 - 2 * d3 v - (S4 (perm j) \ N3 v).card
       omega
 ·
   by_cases h0 : t.1 = 0
   . dsimp only [A, score]; rw [dif_pos h0]
     simp only [dif_pos h0]
     by_cases hb0 : b = 0
     . subst hb0; rw [card_eq_zero.mpr (by ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨_, h⟩; split_ifs at h <;> omega)]
     . by_cases hb1 : b = 1
       . subst hb1
         have hsub : (A_big.filter fun v => (if d3 v = 0 then 3 else if v ∈ Vstar then 2 else 1) <= 1) ⊆
             A_big.filter fun v => d3 v = 1 /\ v ∈ OutStar := fun v hv => by
           have hvA := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
           have hvd1 := hAbig_d3le1 v hvA; have hva := (mem_sdiff.mp (hAbig_sub hvA)).1
           have hd0 : d3 v ≠ 0 := fun h => by rw [if_pos h] at hsc; omega
           rw [if_neg hd0] at hsc
           have hnV : v ∉ Vstar := fun h => by rw [if_pos h] at hsc; omega
           exact mem_filter.mpr ⟨hvA, by omega, mem_sdiff.mpr ⟨hact_sub_U12 hva, hnV⟩⟩
         exact (card_le_card hsub).trans hAbig_d1o
       . by_cases hb2 : b = 2
         . subst hb2
           have hsub : (A_big.filter fun v => (if d3 v = 0 then 3 else if v ∈ Vstar then 2 else 1) <= 2) ⊆
               A_big.filter fun v => d3 v = 1 := fun v hv => by
             have hvA := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
             have hvd1 := hAbig_d3le1 v hvA
             have hd0 : d3 v ≠ 0 := fun h => by rw [if_pos h] at hsc; omega
             exact mem_filter.mpr ⟨hvA, by omega⟩
           exact (card_le_card hsub).trans (hAbig_d1.trans (min_le_left _ _))
         . exact (card_le_card (filter_subset _ _)).trans (hAbig_le3.trans (by omega))
   . by_cases h5 : t.1 = 5
     . dsimp only [A, score]; rw [dif_neg h0, dif_pos h5]
       simp only [dif_neg h0, dif_pos h5]
       by_cases hb3' : b <= 3
       . rw [card_eq_zero.mpr (by ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨_, h⟩; omega)]; omega
       . by_cases hb4 : b = 4
         . subst hb4
           have hsub : (A_last.filter fun v => 4 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ t5).card <= 4) ⊆
               A_last.filter fun v => v ∉ tight2 /\ ∀ b ∈ L3, v ∈ b -> Disjoint b t5 := fun v hv => by
             have hvA := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
             have hnt2 : v ∉ tight2 := fun ht => by rw [if_pos ht] at hsc; omega
             have hN0 : (N3 v ∩ t5).card = 0 := by omega
             refine mem_filter.mpr ⟨hvA, hnt2, fun b hb hvb => disjoint_left.mpr fun w hwb hwt5 => ?_⟩
             have hne : w ≠ v := fun h => (mem_sdiff.mp (hAlast_sub hvA)).2 (h ▸ hwt5)
             have : 0 < (N3 v ∩ t5).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne, b, hb, hvb, hwb⟩, hwt5⟩⟩
             omega
           exact (card_le_card hsub).trans hAlast_lo
         . exact (card_le_card (filter_subset _ _)).trans (hAlast_le5.trans (by omega))
     . dsimp only [A, score]; rw [dif_neg h0, dif_neg h5]
       simp only [dif_neg h0, dif_neg h5]
       exact hperm ⟨t.1 - 1, by omega⟩ b

end E19H2K6

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro L L3 hsize hlin hcov hb3 hMcore hL12 _hv5 hd5 _hnoK7 _hno3s hcol _hact
  obtain ⟨v0, c3, S, c0, hv0_5, hc3, hS_cov, hS_mem, hv0_n5, hSc0_9, hS5_3, hS_oth6, hhits5⟩ := hcol
  exact E19H2K6.close_of_star5_322221_core L hsize hlin hcov hb3 hMcore hL12 hd5
    v0 c3 S c0 hv0_5 hc3 hS_cov hS_mem hv0_n5 hSc0_9 hS5_3 hS_oth6 hhits5
