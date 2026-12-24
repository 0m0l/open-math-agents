import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

namespace E19H2K6Lib

open Finset Function E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical

lemma avail_lb_of_N3_inter (L : Finset (Finset (Fin 13)))
   (hsize : ∀ a ∈ L, 2 <= a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
   (hcov : ∀ i j : Fin 13, i ≠ j -> ∃ e ∈ L, i ∈ e /\ j ∈ e)
   (hb3 : ∀ b ∈ L, b.card <= 3)
   (Sc : Finset (Fin 13)) (v : Fin 13) (hvnotSc : v ∉ Sc) :
   let L3 := L.filter fun b => 3 <= b.card
   let N3v := univ.filter fun w : Fin 13 => w ≠ v /\ ∃ b ∈ L3, v ∈ b /\ w ∈ b
   12 - 2 * (L3.filter fun b => v ∈ b).card - (Sc \ N3v).card <=
     ((L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e Sc).card := by
 intro L3 N3v
 let Ev := L.filter fun e => e.card = 2 /\ v ∈ e
 have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
 have hEv_card : Ev.card + 2 * (L3.filter fun b => v ∈ b).card = 12 := h12
 let Ebad := Ev.filter fun e => ¬ Disjoint e Sc
 have hsplit : (Ev.filter fun e => Disjoint e Sc).card + Ebad.card = Ev.card :=
   card_filter_add_card_filter_not _
 have hbad_le : Ebad.card <= (Sc \ N3v).card := by
   have hmap : ∀ e ∈ Ebad, ∃ w ∈ Sc \ N3v, e = {v, w} := by
     intro e he
     have heEv : e ∈ Ev := (mem_filter.mp he).1
     obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
     have hwne_v : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
     have he_eq : e = {v, w} := (eq_of_subset_of_card_le
       (insert_subset (mem_filter.mp heEv).2.2 (singleton_subset_iff.mpr hwe))
       (by rw [card_pair hwne_v.symm, (mem_filter.mp heEv).2.1])).symm
     have hw_nN3 : w ∉ N3v := fun hwN => by
       obtain ⟨_, b, hbL3, hvb, hwb⟩ := (mem_filter.mp hwN).2
       have hene : e ≠ b := fun h => by
         have h2 := (mem_filter.mp heEv).2.1
         have h3 := (mem_filter.mp hbL3).2
         rw [h] at h2; omega
       have hsub : ({v, w} : (Finset (Fin 13))) ⊆ e ∩ b :=
         insert_subset (mem_inter.mpr ⟨(mem_filter.mp heEv).2.2, hvb⟩)
           (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwe, hwb⟩))
       have hle := (card_le_card hsub).trans (hlin e (mem_filter.mp heEv).1 b (mem_filter.mp hbL3).1 hene)
       rw [card_pair hwne_v.symm] at hle; omega
     exact ⟨w, mem_sdiff.mpr ⟨hwSc, hw_nN3⟩, he_eq⟩
   refine card_le_card_of_injOn (fun e => if h : e ∈ Ebad then (hmap e h).choose else v)
     (fun e he => by
       have he' : e ∈ Ebad := mem_coe.mp he
       dsimp only; rw [dif_pos he']; exact mem_coe.mpr (hmap e he').choose_spec.1)
     (fun e1 h1 e2 h2 heq => by
       have h1' : e1 ∈ Ebad := mem_coe.mp h1
       have h2' : e2 ∈ Ebad := mem_coe.mp h2
       dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
       rw [(hmap e1 h1').choose_spec.2, (hmap e2 h2').choose_spec.2, heq])
 change 12 - 2 * (L3.filter fun b => v ∈ b).card - (Sc \ N3v).card <=
   (Ev.filter fun e => Disjoint e Sc).card
 omega
lemma sum_need_raw_le_20_of_L12 (L3 : Finset (Finset (Fin 13)))
   (hcard3 : ∀ b ∈ L3, b.card = 3)
   (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b -> (a ∩ b).card <= 1)
   (hL12 : L3.card = 12)
   (v0 : Fin 13) (sOf : Fin 5 -> (Finset (Fin 13)))
   (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
   (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
   (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card <= 5) :
   let d3 : Fin 13 -> ℕ := fun v => (L3.filter fun b => v ∈ b).card
   ∑ v ∈ univ.filter (fun v : Fin 13 => d3 v <= 2), (6 - 2 * d3 v) <= 20 := by
 intro d3
 let T := L3.filter fun b => v0 ∉ b
 have hStar_c : (L3.filter fun b => v0 ∈ b).card = 5 := by
   rw [hStar_eq, card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin]
 have hT7 : T.card = 7 := by
   have hsp := card_filter_add_card_filter_not (s := L3) (p := fun b => v0 ∈ b)
   rw [hL12, hStar_c] at hsp; exact Nat.add_left_cancel (by omega : 5 + T.card = 5 + 7)
 let Vstar := (univ : Finset (Fin 5)).biUnion fun c => (sOf c).erase v0
 have hstar_disj : ∀ c1 c2 : Fin 5, c1 ≠ c2 -> Disjoint ((sOf c1).erase v0) ((sOf c2).erase v0) := fun c1 c2 h12 =>
   disjoint_left.mpr fun x h1 h2 => by
     have hxne : x ≠ v0 := (mem_erase.mp h1).1
     have hsub : ({v0, x} : (Finset (Fin 13))) ⊆ sOf c1 ∩ sOf c2 :=
       insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
         (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
     have hle := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => h12 (hsOf_inj h)))
     rw [card_pair hxne.symm] at hle; omega
 have hVstar_c : Vstar.card = 10 := by
   rw [card_biUnion (fun c1 _ c2 _ h => hstar_disj c1 c2 h)]
   calc ∑ c : Fin 5, ((sOf c).erase v0).card = ∑ _c : Fin 5, 2 := sum_congr rfl fun c _ => by
           rw [card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)]
     _ = 10 := by simp
 have hv0_nVstar : v0 ∉ Vstar := by
   simp only [Vstar, mem_biUnion, mem_univ, true_and, mem_erase]; rintro ⟨_, h, _⟩; exact h rfl
 have hsum_all : ∑ v : Fin 13, d3 v = 36 := by
   calc ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card
       = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
     _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
     _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by rw [← card_filter]; congr 1; ext v; simp
     _ = ∑ _b ∈ L3, 3 := sum_congr rfl fun b hb => hcard3 b hb
     _ = 36 := by rw [sum_const, smul_eq_mul, hL12]
 have hsum_nv0 : ∑ v ∈ univ.erase v0, d3 v = 31 := by
   have := add_sum_erase univ d3 (mem_univ v0)
   have hv0d : d3 v0 = 5 := hStar_c
   omega
 let U12 := univ.erase v0
 let H := U12.filter fun v => 4 <= d3 v
 have hd3_eq_dT_add : ∀ v ∈ U12, d3 v = (T.filter fun b => v ∈ b).card + (if v ∈ Vstar then 1 else 0) := by
   intro v hv
   have hvne : v ≠ v0 := (mem_erase.mp hv).1
   have hsp : (L3.filter fun b => v ∈ b) =
       ((L3.filter fun b => v0 ∈ b).filter fun b => v ∈ b) ∪ (T.filter fun b => v ∈ b) := by
     ext b; simp only [mem_union, mem_filter, T]; by_cases h : v0 ∈ b <;> simp [h]
   have hdj : Disjoint ((L3.filter fun b => v0 ∈ b).filter fun b => v ∈ b) (T.filter fun b => v ∈ b) :=
     disjoint_left.mpr fun b h1 h2 => (mem_filter.mp (mem_filter.mp h2).1).2 (mem_filter.mp (mem_filter.mp h1).1).2
   have hst : ((L3.filter fun b => v0 ∈ b).filter fun b => v ∈ b).card = if v ∈ Vstar then 1 else 0 := by
     by_cases hvs : v ∈ Vstar
     . rw [if_pos hvs]
       obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hvs
       have heq : ((L3.filter fun b => v0 ∈ b).filter fun b => v ∈ b) = {sOf c} := by
         ext b; simp only [mem_filter, mem_singleton, hStar_eq, mem_image, mem_univ, true_and]
         constructor
         . rintro ⟨⟨c', rfl⟩, hvb⟩
           by_contra hne
           have hcne : c' ≠ c := fun h => hne (congrArg sOf h)
           exact disjoint_left.mp (hstar_disj c' c hcne) (mem_erase.mpr ⟨hvne, hvb⟩) hvc
         . rintro rfl; exact ⟨⟨c, rfl⟩, (mem_erase.mp hvc).2⟩
       rw [heq, card_singleton]
     . rw [if_neg hvs]
       have heq : ((L3.filter fun b => v0 ∈ b).filter fun b => v ∈ b) = ∅ := by
         ext b; simp only [mem_filter, hStar_eq, mem_image, mem_univ, true_and, notMem_empty, iff_false, not_and]
         rintro ⟨c, rfl⟩ hvb
         exact hvs (mem_biUnion.mpr ⟨c, mem_univ c, mem_erase.mpr ⟨hvne, hvb⟩⟩)
       rw [heq, card_empty]
   dsimp only [d3]; rw [hsp, card_union_of_disjoint hdj, hst, add_comm]
 have hsum_dT_le : ∀ S : Finset (Fin 13), S ⊆ U12 ->
     2 * (∑ v ∈ S, (T.filter fun b => v ∈ b).card) <=
       21 + (S.offDiag.card / 2 - (univ.filter fun c : Fin 5 => (sOf c).erase v0 ⊆ S).card) := by
   intro S hSU
   have hpair_T : ∀ t ∈ T, (t ∩ S).offDiag ⊆ S.offDiag.filter fun p => p.1 ∈ t /\ p.2 ∈ t := fun t _ p hp => by
     have h1 := mem_offDiag.mp hp
     exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_inter.mp h1.1).2, (mem_inter.mp h1.2.1).2, h1.2.2⟩,
       (mem_inter.mp h1.1).1, (mem_inter.mp h1.2.1).1⟩
   have hdisj_T : (T : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => (t ∩ S).offDiag) := fun t1 ht1 t2 ht2 hne =>
     disjoint_left.mpr fun p h1 h2 => by
       have hp1 := mem_offDiag.mp h1; have hp2 := mem_offDiag.mp h2
       have hsub : ({p.1, p.2} : (Finset (Fin 13))) ⊆ t1 ∩ t2 :=
         insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp1.1).1, (mem_inter.mp hp2.1).1⟩)
           (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp1.2.1).1, (mem_inter.mp hp2.2.1).1⟩))
       have hle := (card_le_card hsub).trans (hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 hne)
       rw [card_pair hp1.2.2] at hle; omega
   let FullRays := univ.filter fun c : Fin 5 => (sOf c).erase v0 ⊆ S
   have hdisj_R : (FullRays : Set (Fin 5)).PairwiseDisjoint (fun c => ((sOf c).erase v0).offDiag) :=
     fun c1 _ c2 _ hne => disjoint_left.mpr fun p h1 h2 =>
       disjoint_left.mp (hstar_disj c1 c2 hne) (mem_offDiag.mp h1).1 (mem_offDiag.mp h2).1
   have hdisj_TR : Disjoint (T.biUnion fun t => (t ∩ S).offDiag)
       (FullRays.biUnion fun c => ((sOf c).erase v0).offDiag) :=
     disjoint_left.mpr fun p h1 h2 => by
       obtain ⟨t, ht, hpt⟩ := mem_biUnion.mp h1
       obtain ⟨c, _, hpc⟩ := mem_biUnion.mp h2
       have hp1 := mem_offDiag.mp hpt; have hp2 := mem_offDiag.mp hpc
       have htne : t ≠ sOf c := fun h => (mem_filter.mp ht).2 (h ▸ hsOf_v0 c)
       have hsub : ({p.1, p.2} : (Finset (Fin 13))) ⊆ t ∩ sOf c :=
         insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp1.1).1, (mem_erase.mp hp2.1).2⟩)
           (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp1.2.1).1, (mem_erase.mp hp2.2.1).2⟩))
       have hle := (card_le_card hsub).trans (hlin t (mem_filter.mp ht).1 (sOf c) (hsOf_mem c) htne)
       rw [card_pair hp1.2.2] at hle; omega
   have hsub_off : (T.biUnion fun t => (t ∩ S).offDiag) ∪ (FullRays.biUnion fun c => ((sOf c).erase v0).offDiag) ⊆ S.offDiag := by
     refine union_subset (biUnion_subset.mpr fun t _ p hp => ?_) (biUnion_subset.mpr fun c hc p hp => ?_)
     . have h := mem_offDiag.mp hp; exact mem_offDiag.mpr ⟨(mem_inter.mp h.1).2, (mem_inter.mp h.2.1).2, h.2.2⟩
     . have h := mem_offDiag.mp hp; have hsub := (mem_filter.mp hc).2
       exact mem_offDiag.mpr ⟨hsub h.1, hsub h.2.1, h.2.2⟩
   have hcard_off := card_le_card hsub_off
   rw [card_union_of_disjoint hdisj_TR, card_biUnion hdisj_T, card_biUnion hdisj_R] at hcard_off
   have hR_sum : ∑ c ∈ FullRays, (((sOf c).erase v0).offDiag).card = 2 * FullRays.card := by
     calc _ = ∑ _c ∈ FullRays, 2 := sum_congr rfl fun c _ => by
             rw [offDiag_card, card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)]
       _ = 2 * FullRays.card := by rw [sum_const, smul_eq_mul, mul_comm]
   rw [hR_sum] at hcard_off
   have hstep : ∀ t ∈ T, 4 * (t ∩ S).card <= 6 + ((t ∩ S).offDiag).card := fun t ht => by
     have hk_le3 : (t ∩ S).card <= 3 := (card_le_card inter_subset_left).trans (le_of_eq (hcard3 t (mem_filter.mp ht).1))
     rw [offDiag_card]
     set k := (t ∩ S).card
     interval_cases k <;> omega
   have hsum_dT_eq : ∑ v ∈ S, (T.filter fun b => v ∈ b).card = ∑ t ∈ T, (t ∩ S).card := by
     calc ∑ v ∈ S, (T.filter fun b => v ∈ b).card
         = ∑ v ∈ S, ∑ t ∈ T, if v ∈ t then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
       _ = ∑ t ∈ T, ∑ v ∈ S, if v ∈ t then 1 else 0 := sum_comm
       _ = ∑ t ∈ T, (t ∩ S).card := sum_congr rfl fun t _ => by
           rw [← card_filter]; congr 1; ext v; simp [and_comm]
   have h4 : 4 * (∑ t ∈ T, (t ∩ S).card) <= 42 + ∑ t ∈ T, ((t ∩ S).offDiag).card := by
     calc 4 * ∑ t ∈ T, (t ∩ S).card = ∑ t ∈ T, 4 * (t ∩ S).card := by rw [mul_sum]
       _ <= ∑ t ∈ T, (6 + ((t ∩ S).offDiag).card) := sum_le_sum hstep
       _ = ∑ _t ∈ T, 6 + ∑ t ∈ T, ((t ∩ S).offDiag).card := sum_add_distrib
       _ = 42 + ∑ t ∈ T, ((t ∩ S).offDiag).card := by rw [sum_const, smul_eq_mul, hT7]
   have heven : 2 ∣ S.offDiag.card := by
     rw [offDiag_card]
     obtain ⟨m, hm⟩ := Nat.even_mul_pred_self S.card
     refine ⟨m, ?_⟩
     have hsub_mul : S.card * S.card - S.card = S.card * (S.card - 1) := by
       rw [Nat.mul_sub_left_distrib, mul_one]
     omega
   have hFull_eq : FullRays.card = (univ.filter fun c : Fin 5 => (sOf c).erase v0 ⊆ S).card := rfl
   rw [hFull_eq] at hcard_off
   rw [hsum_dT_eq]; omega
 have hexcess_le5 : ∑ v ∈ H, (d3 v - 3) <= 5 := by
   have hH_sub : H ⊆ U12 := filter_subset _ _
   have hH_d3_ge4 : ∀ v ∈ H, 4 <= d3 v := fun v hv => (mem_filter.mp hv).2
   have hH_d3_le5 : ∀ v ∈ H, d3 v <= 5 := fun v _ => hd5 v
   have hH_card_le12 : H.card <= 12 := (card_le_card hH_sub).trans (by rw [card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin])
   have hH_dT_sum : ∑ v ∈ H, d3 v = ∑ v ∈ H, (T.filter fun b => v ∈ b).card + (H ∩ Vstar).card := by
     calc ∑ v ∈ H, d3 v = ∑ v ∈ H, ((T.filter fun b => v ∈ b).card + if v ∈ Vstar then 1 else 0) :=
             sum_congr rfl fun v hv => hd3_eq_dT_add v (hH_sub hv)
       _ = ∑ v ∈ H, (T.filter fun b => v ∈ b).card + ∑ v ∈ H, if v ∈ Vstar then 1 else 0 := sum_add_distrib
       _ = _ := by rw [← card_filter, filter_mem_eq_inter]
   have hsum_le_31 : ∑ v ∈ H, d3 v <= 31 := (sum_le_sum_of_subset hH_sub).trans (le_of_eq hsum_nv0)
   have h4H : 4 * H.card <= ∑ v ∈ H, d3 v := by
     calc 4 * H.card = ∑ _v ∈ H, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
       _ <= ∑ v ∈ H, d3 v := sum_le_sum hH_d3_ge4
   have hH_le7 : H.card <= 7 := by omega
   have hsub3 : ∑ v ∈ H, (d3 v - 3) + 3 * H.card = ∑ v ∈ H, d3 v := by
     calc ∑ v ∈ H, (d3 v - 3) + 3 * H.card
         = ∑ v ∈ H, (d3 v - 3) + ∑ _v ∈ H, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
       _ = ∑ v ∈ H, (d3 v - 3 + 3) := sum_add_distrib.symm
       _ = ∑ v ∈ H, d3 v := sum_congr rfl fun v hv => by have := hH_d3_ge4 v hv; omega
   have hle2H : ∑ v ∈ H, (d3 v - 3) <= 2 * H.card := by
     calc _ <= ∑ _v ∈ H, 2 := sum_le_sum fun v hv => by have := hH_d3_le5 v hv; omega
       _ = 2 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
   have hH_dT_le21 : ∑ v ∈ H, (T.filter fun b => v ∈ b).card <= 21 := by
     have hall : ∑ v ∈ U12, (T.filter fun b => v ∈ b).card = 21 := by
       calc ∑ v ∈ U12, (T.filter fun b => v ∈ b).card
           = ∑ v ∈ U12, ∑ t ∈ T, if v ∈ t then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
         _ = ∑ t ∈ T, ∑ v ∈ U12, if v ∈ t then 1 else 0 := sum_comm
         _ = ∑ t ∈ T, t.card := sum_congr rfl fun t ht => by
             rw [← card_filter]; congr 1; ext v; simp only [mem_filter, U12, mem_erase, mem_univ, and_true, and_iff_right_iff_imp]
             intro hvt hv0; exact (mem_filter.mp ht).2 (hv0 ▸ hvt)
         _ = 21 := by rw [sum_congr rfl fun t ht => hcard3 t (mem_filter.mp ht).1, sum_const, smul_eq_mul, hT7]
     exact (sum_le_sum_of_subset hH_sub).trans (le_of_eq hall)
   have hray_lb : 6 <= (H ∩ Vstar).card -> 1 <= (univ.filter fun c : Fin 5 => (sOf c).erase v0 ⊆ H).card := by
     intro h6
     by_contra h0; push Not at h0
     have hle1 : ∀ c : Fin 5, ((H ∩ Vstar) ∩ (sOf c).erase v0).card <= 1 := fun c => by
       by_contra hgt; push Not at hgt
       have hc2 : ((sOf c).erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)]
       have heq : (H ∩ Vstar) ∩ (sOf c).erase v0 = (sOf c).erase v0 := eq_of_subset_of_card_le inter_subset_right (by omega)
       have hsub : (sOf c).erase v0 ⊆ H := (heq.symm ▸ inter_subset_left).trans inter_subset_left
       have : 1 <= (univ.filter fun c : Fin 5 => (sOf c).erase v0 ⊆ H).card :=
         card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hsub⟩⟩
       omega
     have hbi : H ∩ Vstar = (univ : Finset (Fin 5)).biUnion fun c => (H ∩ Vstar) ∩ (sOf c).erase v0 := by
       ext v; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
       constructor
       . rintro ⟨hvH, hvV⟩; obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hvV; exact ⟨c, ⟨hvH, hvV⟩, hvc⟩
       . rintro ⟨_, h, _⟩; exact h
     have hpw : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint fun c => (H ∩ Vstar) ∩ (sOf c).erase v0 :=
       fun c1 _ c2 _ hne => (hstar_disj c1 c2 hne).mono inter_subset_right inter_subset_right
     have hcard := congrArg Finset.card hbi
     rw [card_biUnion hpw] at hcard
     have hle5 : ∑ c : Fin 5, ((H ∩ Vstar) ∩ (sOf c).erase v0).card <= 5 :=
       (sum_le_sum fun c _ => hle1 c).trans (by simp)
     omega
   have hHV_le : (H ∩ Vstar).card <= H.card := card_le_card inter_subset_left
   have hbound := hsum_dT_le H hH_sub
   rw [offDiag_card] at hbound
   have hHc := hH_le7
   set k := H.card with hk
   interval_cases k
   . omega
   . omega
   . omega
   ·
     have h3_tight : ∑ v ∈ H, (T.filter fun b => v ∈ b).card <= 10 := by
       have hsum_dT_eq : ∑ v ∈ H, (T.filter fun b => v ∈ b).card = ∑ t ∈ T, (t ∩ H).card := by
         calc ∑ v ∈ H, (T.filter fun b => v ∈ b).card
             = ∑ v ∈ H, ∑ t ∈ T, if v ∈ t then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
           _ = ∑ t ∈ T, ∑ v ∈ H, if v ∈ t then 1 else 0 := sum_comm
           _ = ∑ t ∈ T, (t ∩ H).card := sum_congr rfl fun t _ => by
               rw [← card_filter]; congr 1; ext v; simp [and_comm]
       have hdisj_T : (T : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => (t ∩ H).offDiag) := fun t1 ht1 t2 ht2 hne =>
         disjoint_left.mpr fun p h1 h2 => by
           have hp1 := mem_offDiag.mp h1; have hp2 := mem_offDiag.mp h2
           have hsub : ({p.1, p.2} : (Finset (Fin 13))) ⊆ t1 ∩ t2 :=
             insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp1.1).1, (mem_inter.mp hp2.1).1⟩)
               (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp1.2.1).1, (mem_inter.mp hp2.2.1).1⟩))
           have hle := (card_le_card hsub).trans (hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 hne)
           rw [card_pair hp1.2.2] at hle; omega
       have hsub_off : (T.biUnion fun t => (t ∩ H).offDiag) ⊆ H.offDiag :=
         biUnion_subset.mpr fun t _ p hp => by
           have h := mem_offDiag.mp hp; exact mem_offDiag.mpr ⟨(mem_inter.mp h.1).2, (mem_inter.mp h.2.1).2, h.2.2⟩
       have hoff_le6 : ∑ t ∈ T, ((t ∩ H).offDiag).card <= 6 := by
         have := card_le_card hsub_off
         rw [card_biUnion hdisj_T, offDiag_card, ← hk] at this; omega
       have h2m : ∀ t ∈ T, 2 * (t ∩ H).card <= 2 + ((t ∩ H).offDiag).card := fun t ht => by
         have hle3 : (t ∩ H).card <= 3 := (card_le_card inter_subset_left).trans (le_of_eq (hcard3 t (mem_filter.mp ht).1))
         rw [offDiag_card]; set m := (t ∩ H).card; interval_cases m <;> omega
       have h2s : 2 * ∑ t ∈ T, (t ∩ H).card <= 14 + ∑ t ∈ T, ((t ∩ H).offDiag).card := by
         calc 2 * ∑ t ∈ T, (t ∩ H).card = ∑ t ∈ T, 2 * (t ∩ H).card := by rw [mul_sum]
           _ <= ∑ t ∈ T, (2 + ((t ∩ H).offDiag).card) := sum_le_sum h2m
           _ = ∑ _t ∈ T, 2 + ∑ t ∈ T, ((t ∩ H).offDiag).card := sum_add_distrib
           _ = 14 + ∑ t ∈ T, ((t ∩ H).offDiag).card := by rw [sum_const, smul_eq_mul, hT7]
       rw [hsum_dT_eq]; omega
     omega
   ·
     omega
   ·
     omega
   ·
     by_cases h6 : 6 <= (H ∩ Vstar).card
     . have := hray_lb h6; omega
     . omega
   ·
     by_cases h6 : 6 <= (H ∩ Vstar).card
     . have := hray_lb h6; omega
     . omega
 have hpoint : ∀ v ∈ U12,
     (if d3 v <= 2 then 6 - 2 * d3 v else 0) + 2 * d3 v =
     6 + (if 4 <= d3 v then 2 * (d3 v - 3) else 0) := fun v _ => by
   by_cases h2 : d3 v <= 2
   . rw [if_pos h2, if_neg (by omega)]; omega
   . by_cases h4 : 4 <= d3 v
     . rw [if_neg h2, if_pos h4]; omega
     . rw [if_neg h2, if_neg h4]; omega
 have hsum_id := sum_congr rfl hpoint
 rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
   show U12.card = 12 by rw [card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin],
   ← mul_sum, hsum_nv0] at hsum_id
 have hLow_eq : (univ.filter fun v : Fin 13 => d3 v <= 2) = U12.filter fun v => d3 v <= 2 := by
   ext v; simp only [mem_filter, mem_univ, true_and, U12, mem_erase, and_true, iff_and_self]
   intro hle hv0; subst hv0; change (L3.filter fun b => v ∈ b).card <= 2 at hle; omega
 rw [hLow_eq]
 rw [← sum_filter] at hsum_id
 have hHigh_eq : ∑ v ∈ U12, (if 4 <= d3 v then 2 * (d3 v - 3) else 0) = 2 * ∑ v ∈ H, (d3 v - 3) := by
   rw [← sum_filter, ← mul_sum]
 rw [hHigh_eq] at hsum_id
 omega

set_option maxHeartbeats 1200000 in
lemma exists_lex_balanced_schedule {k m : ℕ}
   (forbid : Fin m -> Finset (Fin k)) (need : Fin m -> ℕ)
   (hfeas : ∀ i : Fin m, need i + (forbid i).card <= k)
   (g : (Fin m -> Finset (Fin k)) -> ℕ) (B : ℕ) (hgB : ∀ S, g S <= B) :
   ∃ S : Fin m -> Finset (Fin k),
     (∀ i, (S i).card = need i) /\
     (∀ i, Disjoint (S i) (forbid i)) /\
     (∀ S' : Fin m -> Finset (Fin k),
       (∀ i, (S' i).card = need i) -> (∀ i, Disjoint (S' i) (forbid i)) ->
       (∑ c : Fin k, (univ.filter fun i => c ∈ S i).card ^ 2) <=
         (∑ c : Fin k, (univ.filter fun i => c ∈ S' i).card ^ 2)) /\
     (∀ S' : Fin m -> Finset (Fin k),
       (∀ i, (S' i).card = need i) -> (∀ i, Disjoint (S' i) (forbid i)) ->
       (∑ c : Fin k, (univ.filter fun i => c ∈ S' i).card ^ 2) =
         (∑ c : Fin k, (univ.filter fun i => c ∈ S i).card ^ 2) ->
       g S <= g S') /\
     (∀ c_hi c_lo : Fin k,
       (univ.filter fun i => c_lo ∈ S i).card + 2 <=
         (univ.filter fun i => c_hi ∈ S i).card ->
       ∃ R : Finset (Fin k), c_hi ∈ R /\ c_lo ∉ R /\
         (∀ c ∈ R, (univ.filter fun i => c_hi ∈ S i).card - 1 <=
           (univ.filter fun i => c ∈ S i).card) /\
         (∀ c ∈ R, ∀ i : Fin m, c ∈ S i -> ∀ c' ∉ R, c' ∈ S i \/ c' ∈ forbid i)) := by
 let Valid := fun S : Fin m -> Finset (Fin k) =>
   (∀ i, (S i).card = need i) /\ (∀ i, Disjoint (S i) (forbid i))
 let energy := fun S : Fin m -> Finset (Fin k) =>
   ∑ c : Fin k, (univ.filter fun i => c ∈ S i).card ^ 2
 let M : ℕ := B + 1
 let pot := fun S : Fin m -> Finset (Fin k) => M * energy S + g S
 have hex0 : ∃ S, Valid S := by
   have h1 : ∀ i : Fin m, ∃ Si : Finset (Fin k), Si.card = need i /\ Disjoint Si (forbid i) := fun i => by
     have hcard : need i <= (univ \ forbid i).card := by
       have hsd := card_sdiff_add_card_inter (univ : Finset (Fin k)) (forbid i)
       rw [univ_inter, card_univ, Fintype.card_fin] at hsd
       have := hfeas i; omega
     obtain ⟨Si, hSi_sub, hSi_c⟩ := exists_subset_card_eq hcard
     exact ⟨Si, hSi_c, disjoint_left.mpr fun c hc => (mem_sdiff.mp (hSi_sub hc)).2⟩
   exact ⟨fun i => (h1 i).choose, fun i => (h1 i).choose_spec.1, fun i => (h1 i).choose_spec.2⟩
 let Vset : Finset (Fin m -> Finset (Fin k)) := univ.filter Valid
 have hVne : Vset.Nonempty := by
   obtain ⟨S0, hS0⟩ := hex0
   exact ⟨S0, mem_filter.mpr ⟨mem_univ _, hS0⟩⟩
 obtain ⟨S, hSV, hSmin⟩ := exists_min_image Vset pot hVne
 have hS_valid : Valid S := (mem_filter.mp hSV).2
 have hSc : ∀ i, (S i).card = need i := hS_valid.1
 have hSd : ∀ i, Disjoint (S i) (forbid i) := hS_valid.2
 have hE_min : ∀ S', (∀ i, (S' i).card = need i) -> (∀ i, Disjoint (S' i) (forbid i)) ->
     energy S <= energy S' := fun S' h1 h2 => by
   have hle := hSmin S' (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)
   have hg1 := hgB S; have hg2 := hgB S'
   dsimp only [pot, M] at hle
   by_contra hlt; push Not at hlt
   have : (B + 1) * (energy S' + 1) <= (B + 1) * energy S := Nat.mul_le_mul_left _ hlt
   nlinarith
 have hg_min : ∀ S', (∀ i, (S' i).card = need i) -> (∀ i, Disjoint (S' i) (forbid i)) ->
     energy S' = energy S -> g S <= g S' := fun S' h1 h2 hE => by
   have hle := hSmin S' (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)
   dsimp only [pot] at hle; rw [hE] at hle; omega
 let step : Fin k -> Fin k -> Prop := fun c1 c2 => ∃ i : Fin m, c1 ∈ S i /\ c2 ∉ S i /\ c2 ∉ forbid i
 have hchain_mono : ∀ (R R' : Fin k -> Fin k -> Prop) (a b : Fin k) (l : List (Fin k)),
     List.IsChain R l -> (∀ u v, u ≠ a -> v ≠ b -> R u v -> R' u v) ->
     a ∉ l.dropLast -> b ∉ l.tail -> List.IsChain R' l := by
   intro R R' a b l
   induction l with
   | nil => intro _ _ _ _; exact List.IsChain.nil
   | cons x xs ih =>
     cases xs with
     | nil => intro _ _ _ _; exact List.IsChain.singleton x
     | cons y ys =>
       intro hch hmono ha hb
       simp only [List.isChain_cons_cons] at hch ⊢
       simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y ys), List.mem_cons, not_or] at ha
       simp only [List.tail_cons, List.mem_cons, not_or] at hb
       refine ⟨hmono x y (Ne.symm ha.1) (Ne.symm hb.1) hch.1, ih hch.2 hmono ha.2 ?_⟩
       cases ys with
       | nil => exact List.not_mem_nil
       | cons z zs => simp only [List.tail_cons]; exact hb.2
 have hpath_no_gap : ∀ (c1 c2 : Fin k), Relation.ReflTransGen step c1 c2 ->
     (univ.filter fun j => c2 ∈ S j).card + 2 <= (univ.filter fun j => c1 ∈ S j).card -> False := by
   intro c1 c2 hrt hgap0
   have hgen : ∀ (n : ℕ), ∀ (S0 : Fin m -> Finset (Fin k)),
       (∀ j, (S0 j).card = need j) -> (∀ j, Disjoint (S0 j) (forbid j)) ->
       (∀ S', (∀ j, (S' j).card = need j) -> (∀ j, Disjoint (S' j) (forbid j)) -> energy S0 <= energy S') ->
       ∀ (p : List (Fin k)) (a b : Fin k), p.length = n ->
         List.IsChain (fun x y => ∃ i : Fin m, x ∈ S0 i /\ y ∉ S0 i /\ y ∉ forbid i) (a :: p ++ [b]) ->
         (univ.filter fun j => b ∈ S0 j).card + 2 <= (univ.filter fun j => a ∈ S0 j).card -> False := by
     intro n
     induction n using Nat.strongRecOn with
     | _ n ih =>
       intro S0 hSc0 hSd0 hmin0 p a b hlen hch hgap
       cases p with
       | nil =>
         simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch
         obtain ⟨i, h1, h2, hnf⟩ := hch.1
         have hab : a ≠ b := fun h => h2 (h ▸ h1)
         let S' := update S0 i (insert b ((S0 i).erase a))
         have hSc' : ∀ j, (S' j).card = need j := fun j => by
           by_cases hji : j = i
           . subst hji; dsimp only [S']; rw [update_self, card_insert_of_notMem (by simp [h2]), card_erase_of_mem h1, hSc0 j]
             have := card_pos.mpr ⟨a, h1⟩; rw [hSc0 j] at this; omega
           . dsimp only [S']; rw [update_of_ne hji]; exact hSc0 j
         have hSd' : ∀ j, Disjoint (S' j) (forbid j) := fun j => by
           by_cases hji : j = i
           . subst hji; dsimp only [S']; rw [update_self, disjoint_insert_left]; exact ⟨hnf, (hSd0 j).mono_left (erase_subset _ _)⟩
           . dsimp only [S']; rw [update_of_ne hji]; exact hSd0 j
         have hld' : ∀ c : Fin k, (univ.filter fun j => c ∈ S' j).card =
             if c = a then (univ.filter fun j => a ∈ S0 j).card - 1
             else if c = b then (univ.filter fun j => b ∈ S0 j).card + 1
             else (univ.filter fun j => c ∈ S0 j).card := fun c => by
           by_cases hca : c = a
           . subst hca; rw [if_pos rfl]
             have heq : (univ.filter fun j => c ∈ S' j) = (univ.filter fun j => c ∈ S0 j).erase i := by
               ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, S']
               by_cases hji : j = i
               . subst hji; rw [update_self]; simp [hab]
               . rw [update_of_ne hji]; simp [hji]
             rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ i, h1⟩)]
           . rw [if_neg hca]
             by_cases hcb : c = b
             . subst hcb; rw [if_pos rfl]
               have heq : (univ.filter fun j => c ∈ S' j) = insert i (univ.filter fun j => c ∈ S0 j) := by
                 ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, S']
                 by_cases hji : j = i
                 . subst hji; rw [update_self]; simp
                 . rw [update_of_ne hji]; simp [hji]
               rw [heq, card_insert_of_notMem (by simp [h2])]
             . rw [if_neg hcb]; congr 1; ext j; simp only [mem_filter, mem_univ, true_and, S']
               by_cases hji : j = i
               . subst hji; rw [update_self]; simp [hca, hcb]
               . rw [update_of_ne hji]
         have hE := hmin0 S' hSc' hSd'
         let ld := fun c : Fin k => (univ.filter fun j => c ∈ S0 j).card
         have hsp : ∀ f : Fin k -> ℕ, ∑ c : Fin k, f c = f a + f b + ∑ c ∈ (univ.erase a).erase b, f c := fun f => by
           rw [← add_sum_erase univ f (mem_univ a), ← add_sum_erase (univ.erase a) f (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), add_assoc]
         have hsame : ∑ c ∈ (univ.erase a).erase b, (univ.filter fun j => c ∈ S' j).card ^ 2 =
             ∑ c ∈ (univ.erase a).erase b, ld c ^ 2 := sum_congr rfl fun c hc => by
           have hcb := (mem_erase.mp hc).1; have hca := (mem_erase.mp (mem_erase.mp hc).2).1
           rw [hld' c, if_neg hca, if_neg hcb]
         have ha' := hld' a; rw [if_pos rfl] at ha'
         have hb' := hld' b; rw [if_neg hab.symm, if_pos rfl] at hb'
         have hsum1 : energy S' + ld a ^ 2 + ld b ^ 2 = energy S0 + (ld a - 1) ^ 2 + (ld b + 1) ^ 2 := by
           dsimp only [energy]; rw [hsp (fun c => (univ.filter fun j => c ∈ S' j).card ^ 2), hsp (fun c => ld c ^ 2), hsame, ha', hb']; ring
         have hpos : 1 <= ld a := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩⟩
         change ld b + 2 <= ld a at hgap
         have hsub1 : ld a = (ld a - 1) + 1 := by omega
         have hsq : (ld a - 1) ^ 2 + (ld b + 1) ^ 2 < ld a ^ 2 + ld b ^ 2 := by nlinarith
         omega
       | cons x xs =>
         simp only [List.length_cons] at hlen
         simp only [List.cons_append, List.isChain_cons_cons] at hch
         obtain ⟨hax, hch_rest⟩ := hch
         by_cases hlt1 : (univ.filter fun j => x ∈ S0 j).card + 2 <= (univ.filter fun j => a ∈ S0 j).card
         . exact ih 0 (by omega) S0 hSc0 hSd0 hmin0 [] a x rfl (List.isChain_cons_cons.mpr ⟨hax, List.IsChain.singleton x⟩) hlt1
         . by_cases hlt2 : (univ.filter fun j => b ∈ S0 j).card + 2 <= (univ.filter fun j => x ∈ S0 j).card
           . exact ih xs.length (by omega) S0 hSc0 hSd0 hmin0 xs x b rfl hch_rest hlt2
           . obtain ⟨i0, h1, h2, hnf⟩ := hax
             have hax_ne : a ≠ x := fun h => h2 (h ▸ h1)
             have hld_x : (univ.filter fun j => x ∈ S0 j).card + 1 = (univ.filter fun j => a ∈ S0 j).card := by omega
             let S' := update S0 i0 (insert x ((S0 i0).erase a))
             have hSc' : ∀ j, (S' j).card = need j := fun j => by
               by_cases hji : j = i0
               . subst hji; dsimp only [S']; rw [update_self, card_insert_of_notMem (by simp [h2]), card_erase_of_mem h1, hSc0 j]
                 have := card_pos.mpr ⟨a, h1⟩; rw [hSc0 j] at this; omega
               . dsimp only [S']; rw [update_of_ne hji]; exact hSc0 j
             have hSd' : ∀ j, Disjoint (S' j) (forbid j) := fun j => by
               by_cases hji : j = i0
               . subst hji; dsimp only [S']; rw [update_self, disjoint_insert_left]; exact ⟨hnf, (hSd0 j).mono_left (erase_subset _ _)⟩
               . dsimp only [S']; rw [update_of_ne hji]; exact hSd0 j
             have hld' : ∀ c : Fin k, (univ.filter fun j => c ∈ S' j).card =
                 if c = a then (univ.filter fun j => a ∈ S0 j).card - 1
                 else if c = x then (univ.filter fun j => x ∈ S0 j).card + 1
                 else (univ.filter fun j => c ∈ S0 j).card := fun c => by
               by_cases hca : c = a
               . subst hca; rw [if_pos rfl]
                 have heq : (univ.filter fun j => c ∈ S' j) = (univ.filter fun j => c ∈ S0 j).erase i0 := by
                   ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, S']
                   by_cases hji : j = i0
                   . subst hji; rw [update_self]; simp [hax_ne]
                   . rw [update_of_ne hji]; simp [hji]
                 rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ i0, h1⟩)]
               . rw [if_neg hca]
                 by_cases hcx : c = x
                 . subst hcx; rw [if_pos rfl]
                   have heq : (univ.filter fun j => c ∈ S' j) = insert i0 (univ.filter fun j => c ∈ S0 j) := by
                     ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, S']
                     by_cases hji : j = i0
                     . subst hji; rw [update_self]; simp
                     . rw [update_of_ne hji]; simp [hji]
                   rw [heq, card_insert_of_notMem (by simp [h2])]
                 . rw [if_neg hcx]; congr 1; ext j; simp only [mem_filter, mem_univ, true_and, S']
                   by_cases hji : j = i0
                   . subst hji; rw [update_self]; simp [hca, hcx]
                   . rw [update_of_ne hji]
             have hE_eq : energy S' = energy S0 := by
               let ld := fun c : Fin k => (univ.filter fun j => c ∈ S0 j).card
               have hsp : ∀ f : Fin k -> ℕ, ∑ c : Fin k, f c = f a + f x + ∑ c ∈ (univ.erase a).erase x, f c := fun f => by
                 rw [← add_sum_erase univ f (mem_univ a), ← add_sum_erase (univ.erase a) f (mem_erase.mpr ⟨hax_ne.symm, mem_univ x⟩), add_assoc]
               have hsame : ∑ c ∈ (univ.erase a).erase x, (univ.filter fun j => c ∈ S' j).card ^ 2 =
                   ∑ c ∈ (univ.erase a).erase x, ld c ^ 2 := sum_congr rfl fun c hc => by
                 have hcx := (mem_erase.mp hc).1; have hca := (mem_erase.mp (mem_erase.mp hc).2).1
                 rw [hld' c, if_neg hca, if_neg hcx]
               have ha' := hld' a; rw [if_pos rfl] at ha'
               have hx' := hld' x; rw [if_neg hax_ne.symm, if_pos rfl] at hx'
               dsimp only [energy]; rw [hsp (fun c => (univ.filter fun j => c ∈ S' j).card ^ 2), hsp (fun c => ld c ^ 2), hsame, ha', hx']
               change ld x + 1 = ld a at hld_x
               have h1a : ld a - 1 = ld x := by omega
               have h2x : ld x + 1 = ld a := by omega
               rw [h1a, h2x]; ring
             have hmin' : ∀ S'', (∀ j, (S'' j).card = need j) -> (∀ j, Disjoint (S'' j) (forbid j)) -> energy S' <= energy S'' :=
               fun S'' h1'' h2'' => hE_eq ▸ hmin0 S'' h1'' h2''
             have hxb : x ≠ b := fun h => by subst h; omega
             have hab : a ≠ b := fun h => by subst h; omega
             have hgap' : (univ.filter fun j => b ∈ S' j).card + 2 <= (univ.filter fun j => x ∈ S' j).card := by
               rw [hld' b, if_neg hab.symm, if_neg hxb.symm, hld' x, if_neg hax_ne.symm, if_pos rfl]; omega
             by_cases ha_in : a ∈ xs
             . obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha_in
               have hch_suf : List.IsChain (fun u v => ∃ i : Fin m, u ∈ S0 i /\ v ∉ S0 i /\ v ∉ forbid i) (a :: l2 ++ [b]) := by
                 have h1' : (x :: (l1 ++ a :: l2 ++ [b])) = (x :: l1) ++ (a :: l2 ++ [b]) := by simp [List.append_assoc]
                 rw [h1'] at hch_rest
                 exact (List.isChain_append.mp hch_rest).2.1
               exact ih l2.length (by simp at hlen ⊢; omega) S0 hSc0 hSd0 hmin0 l2 a b rfl hch_suf hgap
             . by_cases hx_in : x ∈ xs
               . obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hx_in
                 have hch_suf : List.IsChain (fun u v => ∃ i : Fin m, u ∈ S0 i /\ v ∉ S0 i /\ v ∉ forbid i) (x :: l2 ++ [b]) := by
                   have h1' : (x :: (l1 ++ x :: l2 ++ [b])) = (x :: l1) ++ (x :: l2 ++ [b]) := by simp [List.append_assoc]
                   rw [h1'] at hch_rest
                   exact (List.isChain_append.mp hch_rest).2.1
                 cases l1 with
                 | nil =>
                   simp only [List.nil_append, List.cons_append, List.isChain_cons_cons] at hch_rest
                   obtain ⟨j, hj1, hj2, _⟩ := hch_rest.1; exact hj2 hj1
                 | cons y ys =>
                   have hch_shorter : List.IsChain (fun u v => ∃ i : Fin m, u ∈ S0 i /\ v ∉ S0 i /\ v ∉ forbid i) (a :: (x :: l2) ++ [b]) := by
                     simpa [List.cons_append] using List.IsChain.cons_cons ⟨i0, h1, h2, hnf⟩ hch_suf
                   exact ih (x :: l2).length (by simp at hlen ⊢; omega) S0 hSc0 hSd0 hmin0 (x :: l2) a b rfl hch_shorter hgap
               . have hch' : List.IsChain (fun u v => ∃ i : Fin m, u ∈ S' i /\ v ∉ S' i /\ v ∉ forbid i) (x :: xs ++ [b]) := by
                   refine hchain_mono _ _ a x (x :: xs ++ [b]) hch_rest (fun u v hua hvx ⟨j, hj1, hj2, hjf⟩ => ⟨j, ?_, ?_, hjf⟩) ?_ ?_
                   . by_cases hji : j = i0
                     . subst hji; dsimp only [S']; rw [update_self]; exact mem_insert_of_mem (mem_erase.mpr ⟨hua, hj1⟩)
                     . dsimp only [S']; rw [update_of_ne hji]; exact hj1
                   . by_cases hji : j = i0
                     . subst hji; dsimp only [S']; rw [update_self]; simp [hvx, hj2]
                     . dsimp only [S']; rw [update_of_ne hji]; exact hj2
                   . have hdl : (x :: xs ++ [b]).dropLast = x :: xs := by
                       rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b [])]
                       simp
                     rw [hdl]; simp [hax_ne, ha_in]
                   . simp [hx_in, hxb]
                 exact ih xs.length (by omega) S' hSc' hSd' hmin' xs x b rfl hch' hgap'
   have hrt_chain : ∀ c, Relation.ReflTransGen step c1 c -> c1 ≠ c ->
       ∃ p : List (Fin k), List.IsChain step (c1 :: p ++ [c]) := by
     intro c hrt'
     induction hrt' with
     | refl => intro hne; exact absurd rfl hne
     | tail hprev hstep ih =>
       rename_i y z
       intro hne
       by_cases h1y : c1 = y
       . subst h1y; exact ⟨[], List.isChain_cons_cons.mpr ⟨hstep, List.IsChain.singleton z⟩⟩
       . obtain ⟨p, hp⟩ := ih h1y
         refine ⟨p ++ [y], ?_⟩
         have heq : c1 :: (p ++ [y]) ++ [z] = (c1 :: p ++ [y]) ++ [z] := by simp [List.append_assoc]
         rw [heq]
         exact List.isChain_append.mpr ⟨hp, List.IsChain.singleton z, fun u hu v hv => by
           have hu' : u = y := by
             have hl : (c1 :: p ++ [y]).getLast? = some y := by
               rw [show c1 :: p ++ [y] = (c1 :: p) ++ [y] from rfl, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y [])]
               rfl
             rw [hl] at hu; exact Option.some.inj hu.symm
           have hv' : v = z := Option.some.inj hv.symm
           rw [hu', hv']; exact hstep⟩
   have hne12 : c1 ≠ c2 := fun h => by subst h; omega
   obtain ⟨p, hp⟩ := hrt_chain c2 hrt hne12
   exact hgen p.length S hSc hSd hE_min p c1 c2 rfl hp hgap0
 refine ⟨S, hSc, hSd, hE_min, hg_min, fun c_hi c_lo hgap => ?_⟩
 let R : Finset (Fin k) := univ.filter fun c => Relation.ReflTransGen step c_hi c
 have hchi_R : c_hi ∈ R := mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
 have hclo_nR : c_lo ∉ R := fun h => hpath_no_gap c_hi c_lo (mem_filter.mp h).2 hgap
 have hR_ge : ∀ c ∈ R, (univ.filter fun i => c_hi ∈ S i).card - 1 <=
     (univ.filter fun i => c ∈ S i).card := fun c hc => by
   by_contra hlt; push Not at hlt
   exact hpath_no_gap c_hi c (mem_filter.mp hc).2 (by omega)
 have hR_closed : ∀ c ∈ R, ∀ i : Fin m, c ∈ S i -> ∀ c' ∉ R, c' ∈ S i \/ c' ∈ forbid i := fun c hc i hci c' hc'nR => by
   by_contra hnot; push Not at hnot
   exact hc'nR (mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail (mem_filter.mp hc).2 ⟨i, hci, hnot.1, hnot.2⟩⟩)
 exact ⟨R, hchi_R, hclo_nR, hR_ge, hR_closed⟩
set_option maxHeartbeats 800000 in
lemma card_act_le_9_and_sum_raw_le (L3 : Finset (Finset (Fin 13)))
   (hcard3 : ∀ b ∈ L3, b.card = 3)
   (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b -> (a ∩ b).card <= 1)
   (hL12 : L3.card = 12)
   (v0 : Fin 13) (sOf : Fin 5 -> (Finset (Fin 13)))
   (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
   (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
   (hDelta : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card <= 5) :
   let d3 : Fin 13 -> ℕ := fun v => (L3.filter fun b => v ∈ b).card
   let act := univ.filter fun v : Fin 13 => d3 v <= 2
   let T := L3.filter fun b => v0 ∉ b
   let sum_raw := ∑ v ∈ act, (6 - 2 * d3 v)
   sum_raw <= 20 /\
   act.card <= 9 /\
   sum_raw <= 10 + 4 * (12 - act.card) /\
   (act.card = 9 -> sum_raw = 20 -> ∀ t ∈ T, (t \ act).Nonempty) := by
 intro d3 act T sum_raw
 have hv0 : d3 v0 = 5 := by
   dsimp only [d3]; rw [hStar_eq, card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin]
 have hsum20 : sum_raw <= 20 := by
   have h1 := sum_need_raw_le_20_of_L12 L3 hcard3 hlin hL12 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hDelta
   have heq : univ.filter (fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2) = act := rfl
   simpa only [sum_raw, d3, act] using h1
 let U12 : Finset (Fin 13) := univ.erase v0
 have hU12_c : U12.card = 12 := by rw [card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
 have hact_sub : act ⊆ U12 := fun v hv => mem_erase.mpr ⟨fun h => by
   subst h; have := (mem_filter.mp hv).2; omega, mem_univ v⟩
 have hdeg_sum_all : ∑ v : Fin 13, d3 v = 36 := by
   have h1 : ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = ∑ b ∈ L3, b.card := by
     simp_rw [card_filter]
     rw [sum_comm]
     refine sum_congr rfl fun b _ => ?_
     rw [← card_filter]; congr 1; ext v; simp
   change ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = 36
   rw [h1, sum_congr rfl fun b hb => hcard3 b hb, sum_const, smul_eq_mul, hL12]
 have hdeg_sum_U12 : ∑ v ∈ U12, d3 v = 31 := by
   have h1 := add_sum_erase univ d3 (mem_univ v0)
   change d3 v0 + ∑ v ∈ U12, d3 v = ∑ v : Fin 13, d3 v at h1
   omega
 let High := U12 \ act
 have hHigh_c : High.card = 12 - act.card := by
   rw [card_sdiff_of_subset hact_sub, hU12_c]
 have hsplit_U12 : ∑ v ∈ act, d3 v + ∑ v ∈ High, d3 v = 31 := by
   rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hact_sub]; exact hdeg_sum_U12
 have hHigh_ge3 : ∀ v ∈ High, 3 <= d3 v := fun v hv => by
   have hna : v ∉ act := (mem_sdiff.mp hv).2
   by_contra hlt; push Not at hlt
   exact hna (mem_filter.mpr ⟨mem_univ v, by omega⟩)
 have hraw_eq : sum_raw + 2 * ∑ v ∈ act, d3 v = 6 * act.card := by
   have h1 : ∑ v ∈ act, ((6 - 2 * d3 v) + 2 * d3 v) = ∑ _v ∈ act, 6 := sum_congr rfl fun v hv => by
     have := (mem_filter.mp hv).2; omega
   rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h1
   change sum_raw + 2 * ∑ v ∈ act, d3 v = act.card * 6 at h1; omega
 have hHigh_sum_le : ∑ v ∈ High, d3 v <= 5 * High.card := by
   calc ∑ v ∈ High, d3 v <= ∑ _v ∈ High, 5 := sum_le_sum fun v _ => hDelta v
     _ = 5 * High.card := by rw [sum_const, smul_eq_mul, mul_comm]
 have hHigh_sum_ge : 3 * High.card <= ∑ v ∈ High, d3 v := by
   calc 3 * High.card = ∑ _v ∈ High, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
     _ <= ∑ v ∈ High, d3 v := sum_le_sum fun v hv => hHigh_ge3 v hv
 have hact_le_12 : act.card <= 12 := by rw [← hU12_c]; exact card_le_card hact_sub
 have hraw_le_high : sum_raw <= 10 + 4 * (12 - act.card) := by omega
 have hraw_ge_2act : 2 * act.card <= sum_raw := by
   calc 2 * act.card = ∑ _v ∈ act, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
     _ <= ∑ v ∈ act, (6 - 2 * d3 v) := sum_le_sum fun v hv => by
       have := (mem_filter.mp hv).2; omega
 have hact_le9 : act.card <= 9 := by omega
 refine ⟨hsum20, hact_le9, hraw_le_high, fun h9 h20 t ht => ?_⟩
 have hHigh3 : High.card = 3 := by omega
 have hHigh_sum14 : ∑ v ∈ High, d3 v = 14 := by omega
 let D5 := High.filter fun v => d3 v = 5
 have hD5_ge2 : 2 <= D5.card := by
   by_contra hlt; push Not at hlt
   have hrest : ∑ v ∈ High \ D5, d3 v <= 4 * (High \ D5).card := by
     calc ∑ v ∈ High \ D5, d3 v <= ∑ _v ∈ High \ D5, 4 := sum_le_sum fun v hv => by
           have h1 : d3 v <= 5 := hDelta v
           have h2 : d3 v ≠ 5 := fun he => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, he⟩)
           omega
       _ = 4 * (High \ D5).card := by rw [sum_const, smul_eq_mul, mul_comm]
   have hD5_sum : ∑ v ∈ D5, d3 v = 5 * D5.card := by
     rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
   have hsp := card_sdiff_add_card_inter High D5
   have hsub : D5 ⊆ High := filter_subset _ _
   rw [inter_eq_right.mpr hsub] at hsp
   have hsum_sp : ∑ v ∈ High \ D5, d3 v + ∑ v ∈ D5, d3 v = ∑ v ∈ High, d3 v := by
     rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hsub]
   omega
 obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < D5.card)
 have hw1_H : w1 ∈ High := (mem_filter.mp hw1).1
 have hw2_H : w2 ∈ High := (mem_filter.mp hw2).1
 have hw1_d5 : d3 w1 = 5 := (mem_filter.mp hw1).2
 have hw2_d5 : d3 w2 = 5 := (mem_filter.mp hw2).2
 have hT_c : T.card = 7 := by
   have hsp := card_filter_add_card_filter_not (s := L3) (p := fun b => v0 ∈ b)
   change d3 v0 + T.card = L3.card at hsp; omega
 have hTw_ge4 : ∀ w ∈ High, d3 w = 5 -> 4 <= (T.filter fun b => w ∈ b).card := fun w hw hd5 => by
   have hw_ne : w ≠ v0 := (mem_erase.mp (mem_sdiff.mp hw).1).1
   have hstar_le1 : ((L3.filter fun b => v0 ∈ b).filter fun b => w ∈ b).card <= 1 := by
     by_contra hgt; push Not at hgt
     obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < ((L3.filter fun b => v0 ∈ b).filter fun b => w ∈ b).card)
     have ha1 := (mem_filter.mp ha).1; have hb1 := (mem_filter.mp hb).1
     have hsub : ({v0, w} : (Finset (Fin 13))) ⊆ a ∩ b :=
       insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha1).2, (mem_filter.mp hb1).2⟩)
         (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩))
     have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha1).1 b (mem_filter.mp hb1).1 hab)
     rw [card_pair hw_ne.symm] at hle; omega
   have hsp : (L3.filter fun b => w ∈ b).card =
       ((L3.filter fun b => v0 ∈ b).filter fun b => w ∈ b).card + (T.filter fun b => w ∈ b).card := by
     have heq : L3.filter (fun b => w ∈ b) =
         ((L3.filter fun b => v0 ∈ b).filter fun b => w ∈ b) ∪ (T.filter fun b => w ∈ b) := by
       ext b; simp only [mem_filter, mem_union, T]; tauto
     rw [heq, card_union_of_disjoint]
     exact disjoint_left.mpr fun b h1 h2 => (mem_filter.mp (mem_filter.mp h2).1).2 (mem_filter.mp (mem_filter.mp h1).1).2
   dsimp only [d3] at hd5; omega
 have hTw1 := hTw_ge4 w1 hw1_H hw1_d5
 have hTw2 := hTw_ge4 w2 hw2_H hw2_d5
 have hinter_le1 : ((T.filter fun b => w1 ∈ b) ∩ (T.filter fun b => w2 ∈ b)).card <= 1 := by
   by_contra hgt; push Not at hgt
   obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < ((T.filter fun b => w1 ∈ b) ∩ (T.filter fun b => w2 ∈ b)).card)
   have ha1 := mem_filter.mp (mem_inter.mp ha).1; have ha2 := mem_filter.mp (mem_inter.mp ha).2
   have hb1 := mem_filter.mp (mem_inter.mp hb).1; have hb2 := mem_filter.mp (mem_inter.mp hb).2
   have hsub : ({w1, w2} : (Finset (Fin 13))) ⊆ a ∩ b :=
     insert_subset (mem_inter.mpr ⟨ha1.2, hb1.2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha2.2, hb2.2⟩))
   have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha1.1).1 b (mem_filter.mp hb1.1).1 hab)
   rw [card_pair hw12] at hle; omega
 have hunion_sub : (T.filter fun b => w1 ∈ b) ∪ (T.filter fun b => w2 ∈ b) ⊆ T :=
   union_subset (filter_subset _ _) (filter_subset _ _)
 have hunion_c := card_union_add_card_inter (T.filter fun b => w1 ∈ b) (T.filter fun b => w2 ∈ b)
 have hunion_eq : (T.filter fun b => w1 ∈ b) ∪ (T.filter fun b => w2 ∈ b) = T :=
   eq_of_subset_of_card_le hunion_sub (by omega)
 have ht_mem : t ∈ (T.filter fun b => w1 ∈ b) ∪ (T.filter fun b => w2 ∈ b) := by
   rw [hunion_eq]; exact ht
 rcases mem_union.mp ht_mem with h1 | h2
 . exact ⟨w1, mem_sdiff.mpr ⟨(mem_filter.mp h1).2, (mem_sdiff.mp hw1_H).2⟩⟩
 . exact ⟨w2, mem_sdiff.mpr ⟨(mem_filter.mp h2).2, (mem_sdiff.mp hw2_H).2⟩⟩

lemma exists_smart_tight2_avoid (Vstar : Finset (Fin 13)) (v0 : Fin 13)
   (hVstar_c : Vstar.card = 10) (hv0_nV : v0 ∉ Vstar)
   (d3 : Fin 13 -> ℕ) (hv0_d3 : 3 <= d3 v0) (hVstar_ge1 : ∀ v ∈ Vstar, 1 <= d3 v)
   (S5 : Finset (Fin 13)) :
   let act := univ.filter fun v : Fin 13 => d3 v <= 2
   let OutStar := (univ.erase v0) \ Vstar
   ∃ tight2 : Finset (Fin 13),
     tight2 ⊆ act /\ tight2.card = min 2 act.card /\
     (OutStar ∩ act) ⊆ tight2 /\
     (∀ v ∈ act, d3 v = 0 -> v ∈ tight2) /\
     (tight2 ⊆ S5 -> tight2.card = 2 ->
       (OutStar ∩ act).card = 2 \/ ((act \ OutStar) \ S5).card = 0) := by
 intro act OutStar
 have hOut_c : OutStar.card = 2 := by
   have hsub : Vstar ⊆ univ.erase v0 := fun v hv => mem_erase.mpr ⟨fun h => hv0_nV (h ▸ hv), mem_univ v⟩
   rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin, hVstar_c]
 have hOA_le2 : (OutStar ∩ act).card <= 2 := (card_le_card inter_subset_left).trans (le_of_eq hOut_c)
 let rem := min 2 act.card - (OutStar ∩ act).card
 have hrem_le : rem <= (act \ OutStar).card := by
   have hsp := card_sdiff_add_card_inter act OutStar
   rw [inter_comm] at hsp
   have : (OutStar ∩ act).card <= act.card := card_le_card inter_subset_right
   omega
 let Pool1 := (act \ OutStar) \ S5
 let Pool2 := (act \ OutStar) ∩ S5
 have hdj12 : Disjoint Pool1 Pool2 := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
 have hun12 : Pool1 ∪ Pool2 = act \ OutStar := sdiff_union_inter _ _
 let k1 := min rem Pool1.card
 let k2 := rem - k1
 have hk2_le : k2 <= Pool2.card := by
   have hcard := congrArg Finset.card hun12
   rw [card_union_of_disjoint hdj12] at hcard; omega
 obtain ⟨A1, hA1_sub, hA1_c⟩ := exists_subset_card_eq (Nat.min_le_right rem Pool1.card)
 obtain ⟨A2, hA2_sub, hA2_c⟩ := exists_subset_card_eq hk2_le
 let tight2 := (OutStar ∩ act) ∪ (A1 ∪ A2)
 have hA12_sub : A1 ∪ A2 ⊆ act \ OutStar := union_subset (hA1_sub.trans sdiff_subset) (hA2_sub.trans inter_subset_left)
 have hdj_OA : Disjoint (OutStar ∩ act) (A1 ∪ A2) := disjoint_left.mpr fun v h1 h2 =>
   (mem_sdiff.mp (hA12_sub h2)).2 (mem_inter.mp h1).1
 have hdj_A12 : Disjoint A1 A2 := hdj12.mono hA1_sub hA2_sub
 refine ⟨tight2, union_subset inter_subset_right (hA12_sub.trans sdiff_subset), ?_, subset_union_left, ?_, ?_⟩
 . dsimp only [tight2]
   rw [card_union_of_disjoint hdj_OA, card_union_of_disjoint hdj_A12, hA1_c, hA2_c]
   have : (OutStar ∩ act).card <= min 2 act.card := le_min hOA_le2 (card_le_card inter_subset_right)
   omega
 . intro v hv hd0
   have hvne : v ≠ v0 := fun h => by subst h; omega
   have hvnV : v ∉ Vstar := fun h => by have := hVstar_ge1 v h; omega
   exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvne, mem_univ v⟩, hvnV⟩, hv⟩)
 . intro ht2_S5 ht2_2
   by_contra hnot; push Not at hnot
   obtain ⟨hne2, hP1_pos⟩ := hnot
   have hrem_pos : 1 <= rem := by
     dsimp only [rem]
     have : min 2 act.card = 2 := by
       have h1 : tight2.card = min 2 act.card := by
         dsimp only [tight2]; rw [card_union_of_disjoint hdj_OA, card_union_of_disjoint hdj_A12, hA1_c, hA2_c]
         have : (OutStar ∩ act).card <= min 2 act.card := le_min hOA_le2 (card_le_card inter_subset_right)
         omega
       omega
     omega
   have hk1_pos : 1 <= A1.card := by
     have hP1 : 1 <= Pool1.card := by change Pool1.card ≠ 0 at hP1_pos; omega
     rw [hA1_c]; change 1 <= min rem Pool1.card; omega
   obtain ⟨v, hvA1⟩ := card_pos.mp hk1_pos
   have hvS5 : v ∈ S5 := ht2_S5 (mem_union_right _ (mem_union_left _ hvA1))
   exact (mem_sdiff.mp (hA1_sub hvA1)).2 hvS5
lemma card_D1_Vstar_ge3_of_Out_in_S5_no_N3 (L3 : Finset (Finset (Fin 13)))
   (hcard3 : ∀ b ∈ L3, b.card = 3)
   (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b -> (a ∩ b).card <= 1)
   (hL12 : L3.card = 12)
   (v0 : Fin 13) (sOf : Fin 5 -> (Finset (Fin 13)))
   (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
   (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
   (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card <= 5)
   (t5 : (Finset (Fin 13))) (ht5_L3 : t5 ∈ L3) (hv0_nt5 : v0 ∉ t5)
   (hOut_sub : ((univ.erase v0) \ ((univ : Finset (Fin 5)).biUnion fun c => (sOf c).erase v0)) ⊆ t5)
   (hOut_d2 : ∀ o ∈ (univ.erase v0) \ ((univ : Finset (Fin 5)).biUnion fun c => (sOf c).erase v0),
     (L3.filter fun b => o ∈ b).card = 2)
   (hno_N3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card <= 2 -> v ∉ t5 ->
     ∀ b ∈ L3, v ∈ b -> Disjoint b t5)
   (hsum20_in : ∑ v ∈ univ.filter (fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2),
     (6 - 2 * (L3.filter fun b => v ∈ b).card) = 20) :
   let d3 : Fin 13 -> ℕ := fun v => (L3.filter fun b => v ∈ b).card
   let Vstar := (univ : Finset (Fin 5)).biUnion fun c => (sOf c).erase v0
   3 <= ((univ.filter fun v : Fin 13 => d3 v = 1) ∩ Vstar).card := by
 intro d3 Vstar
 let T := L3.filter fun b => v0 ∉ b
 let OutStar := (univ.erase v0) \ Vstar
 let U12 := univ.erase v0
 let H := U12.filter fun v => 4 <= d3 v
 have hStar_c : (L3.filter fun b => v0 ∈ b).card = 5 := by
   rw [hStar_eq, card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin]
 have hT7 : T.card = 7 := by
   have hsp := card_filter_add_card_filter_not (s := L3) (p := fun b => v0 ∈ b)
   rw [hL12, hStar_c] at hsp; change 5 + T.card = 12 at hsp; omega
 have hstar_disj : ∀ c1 c2 : Fin 5, c1 ≠ c2 -> Disjoint ((sOf c1).erase v0) ((sOf c2).erase v0) := fun c1 c2 h12 =>
   disjoint_left.mpr fun x h1 h2 => by
     have hxne : x ≠ v0 := (mem_erase.mp h1).1
     have hsub : ({v0, x} : (Finset (Fin 13))) ⊆ sOf c1 ∩ sOf c2 :=
       insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
         (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
     have hle := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => h12 (hsOf_inj h)))
     rw [card_pair hxne.symm] at hle; omega
 have hVstar_c : Vstar.card = 10 := by
   rw [card_biUnion (fun c1 _ c2 _ h => hstar_disj c1 c2 h)]
   calc ∑ c : Fin 5, ((sOf c).erase v0).card = ∑ _c : Fin 5, 2 := sum_congr rfl fun c _ => by
           rw [card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)]
     _ = 10 := by simp
 have hv0_nVstar : v0 ∉ Vstar := by
   simp only [Vstar, mem_biUnion, mem_univ, true_and, mem_erase]; rintro ⟨_, h, _⟩; exact h rfl
 have hOut_c : OutStar.card = 2 := by
   have hsub : Vstar ⊆ U12 := fun v hv => mem_erase.mpr ⟨fun h => hv0_nVstar (h ▸ hv), mem_univ v⟩
   rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin, hVstar_c]
 obtain ⟨o1, o2, ho12, hOut_eq⟩ := card_eq_two.mp hOut_c
 have ho1_O : o1 ∈ OutStar := hOut_eq ▸ mem_insert_self o1 {o2}
 have ho2_O : o2 ∈ OutStar := hOut_eq ▸ mem_insert_of_mem (mem_singleton_self o2)
 have ho1_t5 : o1 ∈ t5 := hOut_sub ho1_O
 have ho2_t5 : o2 ∈ t5 := hOut_sub ho2_O
 have ht5_T : t5 ∈ T := mem_filter.mpr ⟨ht5_L3, hv0_nt5⟩
 have hsum20 : ∑ v ∈ univ.filter (fun v : Fin 13 => d3 v <= 2), (6 - 2 * d3 v) = 20 := hsum20_in
 have hsum_all : ∑ v : Fin 13, d3 v = 36 := by
   calc ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card
       = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
     _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
     _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by rw [← card_filter]; congr 1; ext v; simp
     _ = ∑ _b ∈ L3, 3 := sum_congr rfl fun b hb => hcard3 b hb
     _ = 36 := by rw [sum_const, smul_eq_mul, hL12]
 have hsum_nv0 : ∑ v ∈ U12, d3 v = 31 := by
   have h := add_sum_erase univ d3 (mem_univ v0); have hv0d : d3 v0 = 5 := hStar_c
   change d3 v0 + ∑ v ∈ U12, d3 v = ∑ v : Fin 13, d3 v at h; omega
 have hpoint : ∀ v ∈ U12,
     (if d3 v <= 2 then 6 - 2 * d3 v else 0) + 2 * d3 v =
     6 + (if 4 <= d3 v then 2 * (d3 v - 3) else 0) := fun v _ => by
   by_cases h2 : d3 v <= 2
   . rw [if_pos h2, if_neg (by omega)]; omega
   . by_cases h4 : 4 <= d3 v
     . rw [if_neg h2, if_pos h4]; omega
     . rw [if_neg h2, if_neg h4]; omega
 have hsum_id := sum_congr rfl hpoint
 rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
   show U12.card = 12 by rw [card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin],
   ← mul_sum, hsum_nv0, ← sum_filter, ← sum_filter, ← mul_sum] at hsum_id
 have hLow_eq : (univ.filter fun v : Fin 13 => d3 v <= 2) = U12.filter fun v => d3 v <= 2 := by
   ext v; simp only [mem_filter, mem_univ, true_and, U12, mem_erase, and_true, iff_and_self]
   intro hle hv0; subst hv0; change (L3.filter fun b => v ∈ b).card <= 2 at hle; omega
 have hsum20' : ∑ v ∈ U12.filter (fun v => d3 v <= 2), (6 - 2 * d3 v) = 20 := hLow_eq ▸ hsum20
 have hsum_id' : ∑ v ∈ U12.filter (fun v => d3 v <= 2), (6 - 2 * d3 v) + 2 * 31 =
     12 * 6 + 2 * ∑ v ∈ H, (d3 v - 3) := hsum_id
 have hex5 : ∑ v ∈ H, (d3 v - 3) = 5 := by omega
 have hH_sub_V : H ⊆ Vstar := fun v hv => by
   by_contra hnV
   have hvO : v ∈ OutStar := mem_sdiff.mpr ⟨(mem_filter.mp hv).1, hnV⟩
   have : d3 v = 2 := hOut_d2 v hvO; have := (mem_filter.mp hv).2; omega
 have hd3_H : ∀ v ∈ H, d3 v = (T.filter fun b => v ∈ b).card + 1 := fun v hv => by
   have hvV := hH_sub_V hv
   have hvne : v ≠ v0 := (mem_erase.mp (mem_filter.mp hv).1).1
   have hsp : (L3.filter fun b => v ∈ b) =
       ((L3.filter fun b => v0 ∈ b).filter fun b => v ∈ b) ∪ (T.filter fun b => v ∈ b) := by
     ext b; simp only [mem_union, mem_filter, T]; by_cases h : v0 ∈ b <;> simp [h]
   have hdj : Disjoint ((L3.filter fun b => v0 ∈ b).filter fun b => v ∈ b) (T.filter fun b => v ∈ b) :=
     disjoint_left.mpr fun b h1 h2 => (mem_filter.mp (mem_filter.mp h2).1).2 (mem_filter.mp (mem_filter.mp h1).1).2
   obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hvV
   have heq : ((L3.filter fun b => v0 ∈ b).filter fun b => v ∈ b) = {sOf c} := by
     ext b; simp only [mem_filter, mem_singleton, hStar_eq, mem_image, mem_univ, true_and]
     constructor
     . rintro ⟨⟨c', rfl⟩, hvb⟩; by_contra hne
       exact disjoint_left.mp (hstar_disj c' c (fun h => hne (congrArg sOf h))) (mem_erase.mpr ⟨hvne, hvb⟩) hvc
     . rintro rfl; exact ⟨⟨c, rfl⟩, (mem_erase.mp hvc).2⟩
   dsimp only [d3]; rw [hsp, card_union_of_disjoint hdj, heq, card_singleton, add_comm]
 have hH_dT_eq : ∑ t ∈ T, (t ∩ H).card = 5 + 2 * H.card := by
   have hsum_dT : ∑ v ∈ H, (T.filter fun b => v ∈ b).card = ∑ t ∈ T, (t ∩ H).card := by
     calc ∑ v ∈ H, (T.filter fun b => v ∈ b).card
         = ∑ v ∈ H, ∑ t ∈ T, if v ∈ t then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
       _ = ∑ t ∈ T, ∑ v ∈ H, if v ∈ t then 1 else 0 := sum_comm
       _ = ∑ t ∈ T, (t ∩ H).card := sum_congr rfl fun t _ => by rw [← card_filter]; congr 1; ext v; simp [and_comm]
   have h1 : ∑ v ∈ H, (d3 v - 3) + 3 * H.card = ∑ v ∈ H, d3 v := by
     calc _ = ∑ v ∈ H, (d3 v - 3) + ∑ _v ∈ H, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
       _ = ∑ v ∈ H, (d3 v - 3 + 3) := sum_add_distrib.symm
       _ = ∑ v ∈ H, d3 v := sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2; omega
   have h2 : ∑ v ∈ H, d3 v = ∑ v ∈ H, (T.filter fun b => v ∈ b).card + H.card := by
     calc ∑ v ∈ H, d3 v = ∑ v ∈ H, ((T.filter fun b => v ∈ b).card + 1) := sum_congr rfl hd3_H
       _ = ∑ v ∈ H, (T.filter fun b => v ∈ b).card + ∑ _v ∈ H, 1 := sum_add_distrib
       _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
   omega
 have ho1_nH : o1 ∉ H := fun h => by have : d3 o1 = 2 := hOut_d2 o1 ho1_O; have := (mem_filter.mp h).2; omega
 have ho2_nH : o2 ∉ H := fun h => by have : d3 o2 = 2 := hOut_d2 o2 ho2_O; have := (mem_filter.mp h).2; omega
 have ht5_H : (t5 ∩ H).card <= 1 := by
   have hsub : t5 ∩ H ⊆ (t5.erase o1).erase o2 := fun x hx =>
     mem_erase.mpr ⟨fun h => ho2_nH (h ▸ (mem_inter.mp hx).2),
       mem_erase.mpr ⟨fun h => ho1_nH (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩⟩
   have := card_le_card hsub
   rw [card_erase_of_mem (mem_erase.mpr ⟨ho12.symm, ho2_t5⟩), card_erase_of_mem ho1_t5, hcard3 t5 ht5_L3] at this; exact this
 have hact_le7 : (U12.filter fun v => d3 v <= 2).card <= 7 := by
   by_cases hH5 : 5 <= H.card
   . have hdj : Disjoint (U12.filter fun v => d3 v <= 2) H :=
       disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
     have hle := card_le_card (union_subset (filter_subset (fun v => d3 v <= 2) U12) (filter_subset (fun v => 4 <= d3 v) U12))
     rw [card_union_of_disjoint hdj, show U12.card = 12 by rw [card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]] at hle
     omega
   ·
     have hle2H : ∑ v ∈ H, (d3 v - 3) <= 2 * H.card := by
       calc _ <= ∑ _v ∈ H, 2 := sum_le_sum fun v _ => by have : d3 v <= 5 := hd5 v; omega
         _ = 2 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
     have hH_ge3 : 3 <= H.card := by omega
     have hH_ne3 : H.card ≠ 3 := by
       intro h3
       have h11 : ∑ t ∈ T, (t ∩ H).card = 11 := by omega
       by_cases h3t : ∃ t0 ∈ T, (t0 ∩ H).card = 3
       . obtain ⟨t0, ht0, h3c⟩ := h3t
         have hrest : ∀ t ∈ T.erase t0, (t ∩ H).card <= 1 := fun t ht => by
           by_contra hge2; push Not at hge2
           have heq0 : t0 ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by omega)
           have hsub : t ∩ H ⊆ t ∩ t0 := fun x hx =>
             mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp (heq0.symm ▸ (mem_inter.mp hx).2)).1⟩
           have := (card_le_card hsub).trans (hlin t (mem_filter.mp (mem_erase.mp ht).2).1 t0 (mem_filter.mp ht0).1 (mem_erase.mp ht).1)
           omega
         have hsum_le9 : ∑ t ∈ T, (t ∩ H).card <= 9 := by
           rw [← add_sum_erase T (fun t => (t ∩ H).card) ht0, h3c]
           have : ∑ t ∈ T.erase t0, (t ∩ H).card <= 6 := by
             calc _ <= ∑ _t ∈ T.erase t0, 1 := sum_le_sum hrest
               _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem ht0, hT7]
           omega
         omega
       . push Not at h3t
         have hle2 : ∀ t ∈ T, (t ∩ H).card <= 2 := fun t ht => by
           have := (card_le_card (inter_subset_left : t ∩ H ⊆ t)).trans (le_of_eq (hcard3 t (mem_filter.mp ht).1))
           have := h3t t ht; omega
         have hdisj_T : (T : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => (t ∩ H).offDiag) := fun t1 ht1 t2 ht2 hne =>
           disjoint_left.mpr fun p h1 h2 => by
             have hp1 := mem_offDiag.mp h1; have hp2 := mem_offDiag.mp h2
             have hsub : ({p.1, p.2} : (Finset (Fin 13))) ⊆ t1 ∩ t2 :=
               insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp1.1).1, (mem_inter.mp hp2.1).1⟩)
                 (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp1.2.1).1, (mem_inter.mp hp2.2.1).1⟩))
             have hle := (card_le_card hsub).trans (hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 hne)
             rw [card_pair hp1.2.2] at hle; omega
         have hoff_le : ∑ t ∈ T, ((t ∩ H).offDiag).card <= H.offDiag.card := by
           rw [← card_biUnion hdisj_T]
           exact card_le_card (biUnion_subset.mpr fun t _ p hp => by
             have h := mem_offDiag.mp hp; exact mem_offDiag.mpr ⟨(mem_inter.mp h.1).2, (mem_inter.mp h.2.1).2, h.2.2⟩)
         rw [offDiag_card, h3] at hoff_le
         have hpt : ∀ t ∈ T, 2 * (t ∩ H).card <= 2 + ((t ∩ H).offDiag).card := fun t ht => by
           rw [offDiag_card]; have := hle2 t ht; set m := (t ∩ H).card; interval_cases m <;> omega
         have h2 := sum_le_sum hpt
         rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hT7] at h2; omega
     have hH4 : H.card = 4 := by omega
     let FullRays := univ.filter fun c : Fin 5 => (sOf c).erase v0 ⊆ H
     have hdisj_T : (T : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => (t ∩ H).offDiag) := fun t1 ht1 t2 ht2 hne =>
       disjoint_left.mpr fun p h1 h2 => by
         have hp1 := mem_offDiag.mp h1; have hp2 := mem_offDiag.mp h2
         have hsub : ({p.1, p.2} : (Finset (Fin 13))) ⊆ t1 ∩ t2 :=
           insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp1.1).1, (mem_inter.mp hp2.1).1⟩)
             (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp1.2.1).1, (mem_inter.mp hp2.2.1).1⟩))
         have hle := (card_le_card hsub).trans (hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 hne)
         rw [card_pair hp1.2.2] at hle; omega
     have hdisj_R : (FullRays : Set (Fin 5)).PairwiseDisjoint (fun c => ((sOf c).erase v0).offDiag) :=
       fun c1 _ c2 _ hne => disjoint_left.mpr fun p h1 h2 =>
         disjoint_left.mp (hstar_disj c1 c2 hne) (mem_offDiag.mp h1).1 (mem_offDiag.mp h2).1
     have hdisj_TR : Disjoint (T.biUnion fun t => (t ∩ H).offDiag)
         (FullRays.biUnion fun c => ((sOf c).erase v0).offDiag) :=
       disjoint_left.mpr fun p h1 h2 => by
         obtain ⟨t, ht, hpt⟩ := mem_biUnion.mp h1; obtain ⟨c, _, hpc⟩ := mem_biUnion.mp h2
         have hp1 := mem_offDiag.mp hpt; have hp2 := mem_offDiag.mp hpc
         have htne : t ≠ sOf c := fun h => (mem_filter.mp ht).2 (h ▸ hsOf_v0 c)
         have hsub : ({p.1, p.2} : (Finset (Fin 13))) ⊆ t ∩ sOf c :=
           insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp1.1).1, (mem_erase.mp hp2.1).2⟩)
             (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp1.2.1).1, (mem_erase.mp hp2.2.1).2⟩))
         have hle := (card_le_card hsub).trans (hlin t (mem_filter.mp ht).1 (sOf c) (hsOf_mem c) htne)
         rw [card_pair hp1.2.2] at hle; omega
     have hsub_off : (T.biUnion fun t => (t ∩ H).offDiag) ∪ (FullRays.biUnion fun c => ((sOf c).erase v0).offDiag) ⊆ H.offDiag :=
       union_subset
         (biUnion_subset.mpr fun t _ p hp => by have h := mem_offDiag.mp hp; exact mem_offDiag.mpr ⟨(mem_inter.mp h.1).2, (mem_inter.mp h.2.1).2, h.2.2⟩)
         (biUnion_subset.mpr fun c hc p hp => by have h := mem_offDiag.mp hp; have hsub := (mem_filter.mp hc).2; exact mem_offDiag.mpr ⟨hsub h.1, hsub h.2.1, h.2.2⟩)
     have hcard_off := card_le_card hsub_off
     rw [card_union_of_disjoint hdisj_TR, card_biUnion hdisj_T, card_biUnion hdisj_R, offDiag_card, hH4] at hcard_off
     have hR_sum : ∑ c ∈ FullRays, (((sOf c).erase v0).offDiag).card = 2 * FullRays.card := by
       calc _ = ∑ _c ∈ FullRays, 2 := sum_congr rfl fun c _ => by
               rw [offDiag_card, card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)]
         _ = 2 * FullRays.card := by rw [sum_const, smul_eq_mul, mul_comm]
     rw [hR_sum] at hcard_off
     have hrest_4 : 4 * (∑ t ∈ T.erase t5, (t ∩ H).card) <= 36 + ∑ t ∈ T.erase t5, ((t ∩ H).offDiag).card := by
       have hstep : ∀ t ∈ T.erase t5, 4 * (t ∩ H).card <= 6 + ((t ∩ H).offDiag).card := fun t ht => by
         have hk3 : (t ∩ H).card <= 3 := (card_le_card inter_subset_left).trans (le_of_eq (hcard3 t (mem_filter.mp (mem_erase.mp ht).2).1))
         rw [offDiag_card]; set m := (t ∩ H).card; interval_cases m <;> omega
       have h := sum_le_sum hstep
       rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem ht5_T, hT7] at h; exact h
     have hsp1 := add_sum_erase T (fun t => (t ∩ H).card) ht5_T
     have hsp2 := add_sum_erase T (fun t => ((t ∩ H).offDiag).card) ht5_T
     have ht5_off : ((t5 ∩ H).offDiag).card = 0 := by rw [offDiag_card]; set m := (t5 ∩ H).card; interval_cases m <;> omega
     have hFR0 : FullRays.card = 0 := by omega
     have ht5_H1 : (t5 ∩ H).card = 1 := by omega
     obtain ⟨w, hw_t5H⟩ := card_pos.mp (by omega : 0 < (t5 ∩ H).card)
     have hw_t5 : w ∈ t5 := (mem_inter.mp hw_t5H).1
     have hw_H : w ∈ H := (mem_inter.mp hw_t5H).2
     obtain ⟨cw, _, hwcw⟩ := mem_biUnion.mp (hH_sub_V hw_H)
     have hcw_card : ((sOf cw).erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 cw), hcard3 _ (hsOf_mem cw)]
     obtain ⟨w', hw'_mem⟩ := card_pos.mp (show 0 < (((sOf cw).erase v0).erase w).card by rw [card_erase_of_mem hwcw, hcw_card]; omega)
     have hw'_ne_w : w' ≠ w := (mem_erase.mp hw'_mem).1
     have hw'_cw : w' ∈ (sOf cw).erase v0 := (mem_erase.mp hw'_mem).2
     have hw'_ne_v0 : w' ≠ v0 := (mem_erase.mp hw'_cw).1
     have hw'_Vstar : w' ∈ Vstar := mem_biUnion.mpr ⟨cw, mem_univ cw, hw'_cw⟩
     have hw'_nH : w' ∉ H := fun hw'H => by
       have hsub_ray : (sOf cw).erase v0 ⊆ H := fun x hx => by
         have h2eq : (sOf cw).erase v0 = {w, w'} := (eq_of_subset_of_card_le
           (insert_subset hwcw (singleton_subset_iff.mpr hw'_cw)) (by rw [card_pair hw'_ne_w.symm, hcw_card])).symm
         rcases mem_insert.mp (h2eq ▸ hx) with rfl | h'
         . exact hw_H
         . rw [mem_singleton.mp h']; exact hw'H
       have : 1 <= FullRays.card := card_pos.mpr ⟨cw, mem_filter.mpr ⟨mem_univ cw, hsub_ray⟩⟩
       omega
     have hw'_nt5 : w' ∉ t5 := fun hw't5 => by
       have hsub : ({w, w'} : (Finset (Fin 13))) ⊆ sOf cw ∩ t5 :=
         insert_subset (mem_inter.mpr ⟨(mem_erase.mp hwcw).2, hw_t5⟩)
           (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw'_cw).2, hw't5⟩))
       have hne : sOf cw ≠ t5 := fun h => hv0_nt5 (h ▸ hsOf_v0 cw)
       have := (card_le_card hsub).trans (hlin _ (hsOf_mem cw) t5 ht5_L3 hne)
       rw [card_pair hw'_ne_w.symm] at this; omega
     have hw'_gt2 : ¬ (d3 w' <= 2) := fun hle2 =>
       disjoint_left.mp (hno_N3 w' hle2 hw'_nt5 (sOf cw) (hsOf_mem cw) (mem_erase.mp hw'_cw).2)
         (mem_erase.mp hwcw).2 hw_t5
     have hw'_U12 : w' ∈ U12 := mem_erase.mpr ⟨hw'_ne_v0, mem_univ w'⟩
     have hdj1 : Disjoint (U12.filter fun v => d3 v <= 2) (insert w' H) :=
       disjoint_left.mpr fun v h1 h2 => by
         rcases mem_insert.mp h2 with rfl | hvH
         . exact hw'_gt2 (mem_filter.mp h1).2
         . have := (mem_filter.mp h1).2; have := (mem_filter.mp hvH).2; omega
     have hle := card_le_card (union_subset (filter_subset (fun v => d3 v <= 2) U12)
       (insert_subset hw'_U12 (filter_subset (fun v => 4 <= d3 v) U12)))
     rw [card_union_of_disjoint hdj1, card_insert_of_notMem hw'_nH, hH4,
       show U12.card = 12 by rw [card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]] at hle
     omega
 have hge1_U12 : ∀ v ∈ U12, 1 <= d3 v := fun v hv => by
   by_cases hvV : v ∈ Vstar
   . obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hvV
     exact card_pos.mpr ⟨sOf c, mem_filter.mpr ⟨hsOf_mem c, (mem_erase.mp hvc).2⟩⟩
   . have : d3 v = 2 := hOut_d2 v (mem_sdiff.mpr ⟨hv, hvV⟩); omega
 let Act := U12.filter fun v => d3 v <= 2
 let D1 := univ.filter fun v : Fin 13 => d3 v = 1
 have hD1_sub_V : D1 ⊆ Vstar := fun v hv => by
   have hd1 : d3 v = 1 := (mem_filter.mp hv).2
   have hvne : v ≠ v0 := fun h => by subst h; change (L3.filter fun b => v ∈ b).card = 1 at hd1; omega
   by_contra hnV
   have : d3 v = 2 := hOut_d2 v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvne, mem_univ v⟩, hnV⟩); omega
 have hD1_inter : D1 ∩ Vstar = D1 := inter_eq_left.mpr hD1_sub_V
 rw [hD1_inter]
 have hD1_sub_Act : D1 ⊆ Act := fun v hv => by
   have hd1 : d3 v = 1 := (mem_filter.mp hv).2
   have hvne : v ≠ v0 := fun h => by subst h; change (L3.filter fun b => v ∈ b).card = 1 at hd1; omega
   exact mem_filter.mpr ⟨mem_erase.mpr ⟨hvne, mem_univ v⟩, by omega⟩
 have hsum_split : ∑ v ∈ Act, (6 - 2 * d3 v) = 2 * D1.card + 2 * Act.card := by
   have hpt : ∀ v ∈ Act, 6 - 2 * d3 v = 2 + (if v ∈ D1 then 2 else 0) := fun v hv => by
     have h1 := hge1_U12 v (mem_filter.mp hv).1
     have h2 := (mem_filter.mp hv).2
     by_cases hd1 : d3 v = 1
     . have hmD1 : v ∈ D1 := mem_filter.mpr ⟨mem_univ v, hd1⟩; rw [if_pos hmD1]; omega
     . have hnD1 : v ∉ D1 := fun h => hd1 (mem_filter.mp h).2; rw [if_neg hnD1]; omega
   rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_comm Act.card 2,
     sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm _ 2,
     filter_mem_eq_inter, inter_eq_right.mpr hD1_sub_Act]; omega
 change Act.card <= 7 at hact_le7
 change ∑ v ∈ Act, (6 - 2 * d3 v) = 20 at hsum20'
 omega

set_option maxHeartbeats 800000 in
lemma lo5_and_F2_bounds_322221 (L3 : Finset (Finset (Fin 13)))
   (hcard3 : ∀ b ∈ L3, b.card = 3)
   (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b -> (a ∩ b).card <= 1)
   (v0 : Fin 13) (sOf : Fin 5 -> (Finset (Fin 13)))
   (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
   (c3 : ↑L3 -> Fin 6)
   (hc3 : ∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B)
   (S' : Fin 6 -> Finset (Fin 13))
   (hS'_cov : ∀ A : ↑L3, A.1 ⊆ S' (c3 A))
   (hS'_mem : ∀ c : Fin 6, ∀ v ∈ S' c, ∃ A : ↑L3, c3 A = c /\ v ∈ A.1)
   (hv0_n5 : v0 ∉ S' 5)
   (c0 cs0 : Fin 5) (hcs0_eq : c3 ⟨sOf cs0, hsOf_mem cs0⟩ = ⟨c0.1, by omega⟩)
   (t_a t_b t5 : (Finset (Fin 13))) (hta : t_a ∈ L3) (htb : t_b ∈ L3) (ht5 : t5 ∈ L3)
   (hta_nv0 : v0 ∉ t_a) (htb_nv0 : v0 ∉ t_b) (ht5_nv0 : v0 ∉ t5)
   (hta_c : c3 ⟨t_a, hta⟩ = ⟨c0.1, by omega⟩)
   (htb_c : c3 ⟨t_b, htb⟩ = ⟨c0.1, by omega⟩)
   (ht5_c : c3 ⟨t5, ht5⟩ = 5)
   (hd_sa : Disjoint (sOf cs0) t_a) (hd_sb : Disjoint (sOf cs0) t_b) (hd_ab : Disjoint t_a t_b)
   (hSc0_eq : S' ⟨c0.1, by omega⟩ = sOf cs0 ∪ (t_a ∪ t_b))
   (hSc0_9 : (S' ⟨c0.1, by omega⟩).card = 9)
   (hS5_eq : S' 5 = t5)
   (hxa_ne : (t_a ∩ t5).Nonempty) (hxb_ne : (t_b ∩ t5).Nonempty)
   (tight2 : Finset (Fin 13)) :
   let d3 : Fin 13 -> ℕ := fun v => (L3.filter fun b => v ∈ b).card
   let act := univ.filter fun v : Fin 13 => d3 v <= 2
   let Vstar := (univ.biUnion sOf).erase v0
   let Hi5 := (act \ t5).filter fun v => v ∈ tight2 \/ ∃ b ∈ L3, v ∈ b /\ (b ∩ t5).Nonempty
   let Lo5 := (act \ t5) \ Hi5
   let F2 := act.filter fun v => (univ.filter fun c : Fin 5 => c ≠ c0 /\ v ∈ S' ⟨c.1, by omega⟩).card = 2
   (∃ xa xb : Fin 13, xa ∈ t_a ∩ t5 /\ xb ∈ t_b ∩ t5 /\ xa ≠ xb /\
     (∀ x ∈ ({xa, xb} : Finset (Fin 13)),
       (x ∈ Vstar -> 3 <= d3 x) /\
       2 <= d3 x /\
       (x ∈ act -> ∀ c : Fin 5, c ≠ c0 -> x ∉ S' ⟨c.1, by omega⟩))) /\
   Lo5.card <= 5 /\
   (Lo5.card = 5 -> (sOf cs0).erase v0 ⊆ Lo5) /\
   (F2 ⊆ (univ.erase v0) \ (S' ⟨c0.1, by omega⟩ ∪ t5)) /\
   F2.card <= 4 := by
 intro d3 act Vstar Hi5 Lo5 F2
 obtain ⟨xa, hxa⟩ := hxa_ne
 obtain ⟨xb, hxb⟩ := hxb_ne
 have hxab : xa ≠ xb := fun h =>
   disjoint_left.mp hd_ab (mem_inter.mp hxa).1 (h ▸ (mem_inter.mp hxb).1)
 have hc0_ne5 : (⟨c0.1, by omega⟩ : Fin 6) ≠ 5 := fun h => by
   have := congrArg (fun x : Fin 6 => x.1) h; dsimp only at this; omega
 have hxa_prop : (xa ∈ Vstar -> 3 <= d3 xa) /\ 2 <= d3 xa /\
     (xa ∈ act -> ∀ c : Fin 5, c ≠ c0 -> xa ∉ S' ⟨c.1, by omega⟩) := by
   have hta_ne_t5 : t_a ≠ t5 := fun h => hc0_ne5 (hta_c.symm.trans ((congrArg c3 (Subtype.ext h : (⟨t_a, hta⟩ : ↑L3) = ⟨t5, ht5⟩)).trans ht5_c))
   have hd2 : 2 <= d3 xa := by
     have hsub : ({t_a, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => xa ∈ b :=
       insert_subset (mem_filter.mpr ⟨hta, (mem_inter.mp hxa).1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, (mem_inter.mp hxa).2⟩))
     have := card_le_card hsub; rw [card_pair hta_ne_t5] at this; exact this
   refine ⟨fun hV => ?_, hd2, fun hact c hne hmem => ?_⟩
   . obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hV).2
     have hne1 : sOf cv ≠ t_a := fun h => hta_nv0 (h ▸ hsOf_v0 cv)
     have hne2 : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
     have hsub : ({sOf cv, t_a, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => xa ∈ b := by
       intro b hb; simp only [mem_insert, mem_singleton] at hb
       rcases hb with rfl | rfl | rfl
       . exact mem_filter.mpr ⟨hsOf_mem cv, hcv⟩
       . exact mem_filter.mpr ⟨hta, (mem_inter.mp hxa).1⟩
       . exact mem_filter.mpr ⟨ht5, (mem_inter.mp hxa).2⟩
     have h3c : ({sOf cv, t_a, t5} : Finset (Finset (Fin 13))).card = 3 := by
       rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hta_ne_t5]
     exact h3c ▸ card_le_card hsub
   . obtain ⟨A, hAc, hxA⟩ := hS'_mem ⟨c.1, by omega⟩ xa hmem
     have hne1 : A.1 ≠ t_a := fun h => hne (Fin.ext (by
       have hEq : c3 A = ⟨c0.1, by omega⟩ := (congrArg c3 (Subtype.ext h : A = ⟨t_a, hta⟩)).trans hta_c
       exact congrArg (fun x : Fin 6 => x.1) (hAc.symm.trans hEq)))
     have hne2 : A.1 ≠ t5 := fun h => by
       have hEq : c3 A = 5 := (congrArg c3 (Subtype.ext h : A = ⟨t5, ht5⟩)).trans ht5_c
       have := congrArg (fun x : Fin 6 => x.1) (hAc.symm.trans hEq); dsimp only at this; omega
     have hsub : ({A.1, t_a, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => xa ∈ b := by
       intro b hb; simp only [mem_insert, mem_singleton] at hb
       rcases hb with rfl | rfl | rfl
       . exact mem_filter.mpr ⟨A.2, hxA⟩
       . exact mem_filter.mpr ⟨hta, (mem_inter.mp hxa).1⟩
       . exact mem_filter.mpr ⟨ht5, (mem_inter.mp hxa).2⟩
     have h3c : ({A.1, t_a, t5} : Finset (Finset (Fin 13))).card = 3 := by
       rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hta_ne_t5]
     have hle := (card_le_card hsub).trans (mem_filter.mp hact).2
     omega
 have hxb_prop : (xb ∈ Vstar -> 3 <= d3 xb) /\ 2 <= d3 xb /\
     (xb ∈ act -> ∀ c : Fin 5, c ≠ c0 -> xb ∉ S' ⟨c.1, by omega⟩) := by
   have htb_ne_t5 : t_b ≠ t5 := fun h => hc0_ne5 (htb_c.symm.trans ((congrArg c3 (Subtype.ext h : (⟨t_b, htb⟩ : ↑L3) = ⟨t5, ht5⟩)).trans ht5_c))
   have hd2 : 2 <= d3 xb := by
     have hsub : ({t_b, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => xb ∈ b :=
       insert_subset (mem_filter.mpr ⟨htb, (mem_inter.mp hxb).1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, (mem_inter.mp hxb).2⟩))
     have := card_le_card hsub; rw [card_pair htb_ne_t5] at this; exact this
   refine ⟨fun hV => ?_, hd2, fun hact c hne hmem => ?_⟩
   . obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hV).2
     have hne1 : sOf cv ≠ t_b := fun h => htb_nv0 (h ▸ hsOf_v0 cv)
     have hne2 : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
     have hsub : ({sOf cv, t_b, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => xb ∈ b := by
       intro b hb; simp only [mem_insert, mem_singleton] at hb
       rcases hb with rfl | rfl | rfl
       . exact mem_filter.mpr ⟨hsOf_mem cv, hcv⟩
       . exact mem_filter.mpr ⟨htb, (mem_inter.mp hxb).1⟩
       . exact mem_filter.mpr ⟨ht5, (mem_inter.mp hxb).2⟩
     have h3c : ({sOf cv, t_b, t5} : Finset (Finset (Fin 13))).card = 3 := by
       rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair htb_ne_t5]
     exact h3c ▸ card_le_card hsub
   . obtain ⟨A, hAc, hxA⟩ := hS'_mem ⟨c.1, by omega⟩ xb hmem
     have hne1 : A.1 ≠ t_b := fun h => hne (Fin.ext (by
       have hEq : c3 A = ⟨c0.1, by omega⟩ := (congrArg c3 (Subtype.ext h : A = ⟨t_b, htb⟩)).trans htb_c
       exact congrArg (fun x : Fin 6 => x.1) (hAc.symm.trans hEq)))
     have hne2 : A.1 ≠ t5 := fun h => by
       have hEq : c3 A = 5 := (congrArg c3 (Subtype.ext h : A = ⟨t5, ht5⟩)).trans ht5_c
       have := congrArg (fun x : Fin 6 => x.1) (hAc.symm.trans hEq); dsimp only at this; omega
     have hsub : ({A.1, t_b, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => xb ∈ b := by
       intro b hb; simp only [mem_insert, mem_singleton] at hb
       rcases hb with rfl | rfl | rfl
       . exact mem_filter.mpr ⟨A.2, hxA⟩
       . exact mem_filter.mpr ⟨htb, (mem_inter.mp hxb).1⟩
       . exact mem_filter.mpr ⟨ht5, (mem_inter.mp hxb).2⟩
     have h3c : ({A.1, t_b, t5} : Finset (Finset (Fin 13))).card = 3 := by
       rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair htb_ne_t5]
     have hle := (card_le_card hsub).trans (mem_filter.mp hact).2
     omega
 let U12 := univ.erase v0
 have hU12_c : U12.card = 12 := by rw [card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
 have ht5_sub_U12 : t5 ⊆ U12 := fun v hv => mem_erase.mpr ⟨fun h => ht5_nv0 (h ▸ hv), mem_univ v⟩
 have hU12_t5_c : (U12 \ t5).card = 9 := by rw [card_sdiff_of_subset ht5_sub_U12, hU12_c, hcard3 t5 ht5]
 have hv0_nLo5 : v0 ∉ Lo5 := fun h => by
   have hv0_act : v0 ∈ act := (mem_sdiff.mp (mem_sdiff.mp h).1).1
   have hv0_d : d3 v0 ≥ 5 := by
     have hsub : univ.image sOf ⊆ L3.filter fun b => v0 ∈ b := fun b hb => by
       obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨hsOf_mem c, hsOf_v0 c⟩
     have hle := card_le_card hsub
     rw [card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin] at hle; exact hle
   have := (mem_filter.mp hv0_act).2; omega
 have hLo5_sub : Lo5 ⊆ (U12 \ t5) \ ((t_a \ t5) ∪ (t_b \ t5)) := fun v hv => by
   have hv_at5 : v ∈ act \ t5 := (mem_sdiff.mp hv).1
   have hv_nHi : v ∉ Hi5 := (mem_sdiff.mp hv).2
   refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hv0_nLo5 (h ▸ hv), mem_univ v⟩, (mem_sdiff.mp hv_at5).2⟩, fun htab => ?_⟩
   rcases mem_union.mp htab with hva | hvb
   . exact hv_nHi (mem_filter.mpr ⟨hv_at5, Or.inr ⟨t_a, hta, (mem_sdiff.mp hva).1, ⟨xa, hxa⟩⟩⟩)
   . exact hv_nHi (mem_filter.mpr ⟨hv_at5, Or.inr ⟨t_b, htb, (mem_sdiff.mp hvb).1, ⟨xb, hxb⟩⟩⟩)
 have hta_t5_sub : t_a \ t5 ⊆ U12 \ t5 := fun v hv =>
   mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hta_nv0 (h ▸ (mem_sdiff.mp hv).1), mem_univ v⟩, (mem_sdiff.mp hv).2⟩
 have htb_t5_sub : t_b \ t5 ⊆ U12 \ t5 := fun v hv =>
   mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => htb_nv0 (h ▸ (mem_sdiff.mp hv).1), mem_univ v⟩, (mem_sdiff.mp hv).2⟩
 have htab_sub : (t_a \ t5) ∪ (t_b \ t5) ⊆ U12 \ t5 := union_subset hta_t5_sub htb_t5_sub
 have hta_sdiff_ge2 : 2 <= (t_a \ t5).card := by
   have h1 := card_sdiff_add_card_inter t_a t5
   have hne : t_a ≠ t5 := fun h => hc0_ne5 (hta_c.symm.trans ((congrArg c3 (Subtype.ext h : (⟨t_a, hta⟩ : ↑L3) = ⟨t5, ht5⟩)).trans ht5_c))
   have h2 : (t_a ∩ t5).card <= 1 := hlin t_a hta t5 ht5 hne
   rw [hcard3 t_a hta] at h1; omega
 have htb_sdiff_ge2 : 2 <= (t_b \ t5).card := by
   have h1 := card_sdiff_add_card_inter t_b t5
   have hne : t_b ≠ t5 := fun h => hc0_ne5 (htb_c.symm.trans ((congrArg c3 (Subtype.ext h : (⟨t_b, htb⟩ : ↑L3) = ⟨t5, ht5⟩)).trans ht5_c))
   have h2 : (t_b ∩ t5).card <= 1 := hlin t_b htb t5 ht5 hne
   rw [hcard3 t_b htb] at h1; omega
 have htab_c : 4 <= ((t_a \ t5) ∪ (t_b \ t5)).card := by
   rw [card_union_of_disjoint (hd_ab.mono sdiff_subset sdiff_subset)]; omega
 have hLo5_le5 : Lo5.card <= 5 := by
   calc Lo5.card <= ((U12 \ t5) \ ((t_a \ t5) ∪ (t_b \ t5))).card := card_le_card hLo5_sub
     _ = (U12 \ t5).card - ((t_a \ t5) ∪ (t_b \ t5)).card := card_sdiff_of_subset htab_sub
     _ <= 5 := by omega
 have hLo5_eq5 : Lo5.card = 5 -> (sOf cs0).erase v0 ⊆ Lo5 := fun h5 => by
   have hrem_c : ((U12 \ t5) \ ((t_a \ t5) ∪ (t_b \ t5))).card <= 5 := by
     rw [card_sdiff_of_subset htab_sub]; omega
   have hEq : Lo5 = (U12 \ t5) \ ((t_a \ t5) ∪ (t_b \ t5)) :=
     eq_of_subset_of_card_le hLo5_sub (by omega)
   intro v hv
   have hvne : v ≠ v0 := (mem_erase.mp hv).1
   have hvs0 : v ∈ sOf cs0 := (mem_erase.mp hv).2
   have hvn_a : v ∉ t_a := disjoint_left.mp hd_sa hvs0
   have hvn_b : v ∉ t_b := disjoint_left.mp hd_sb hvs0
   have hvn_t5 : v ∉ t5 := by
     intro hvt5
     have hcard_er : ((sOf cs0).erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 cs0), hcard3 _ (hsOf_mem cs0)]
     obtain ⟨u, hu⟩ := card_pos.mp (by
       have h1 : (((sOf cs0).erase v0).erase v).card = 1 := by rw [card_erase_of_mem hv, hcard_er]
       omega : 0 < (((sOf cs0).erase v0).erase v).card)
     have hune_v : u ≠ v := (mem_erase.mp hu).1
     have hune_v0 : u ≠ v0 := (mem_erase.mp (mem_erase.mp hu).2).1
     have hus0 : u ∈ sOf cs0 := (mem_erase.mp (mem_erase.mp hu).2).2
     have hun_t5 : u ∉ t5 := fun hut5 => by
       have hsub : ({v, u} : (Finset (Fin 13))) ⊆ sOf cs0 ∩ t5 :=
         insert_subset (mem_inter.mpr ⟨hvs0, hvt5⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hus0, hut5⟩))
       have hne : sOf cs0 ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cs0)
       have hle := (card_le_card hsub).trans (hlin _ (hsOf_mem cs0) t5 ht5 hne)
       rw [card_pair hune_v.symm] at hle; omega
     have hu_in_rhs : u ∈ (U12 \ t5) \ ((t_a \ t5) ∪ (t_b \ t5)) :=
       mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hune_v0, mem_univ u⟩, hun_t5⟩, fun h => by
         rcases mem_union.mp h with h1 | h2
         . exact disjoint_left.mp hd_sa hus0 (mem_sdiff.mp h1).1
         . exact disjoint_left.mp hd_sb hus0 (mem_sdiff.mp h2).1⟩
     have hu_Lo5 : u ∈ Lo5 := hEq ▸ hu_in_rhs
     exact (mem_sdiff.mp hu_Lo5).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu_Lo5).1,
       Or.inr ⟨sOf cs0, hsOf_mem cs0, hus0, ⟨v, mem_inter.mpr ⟨hvs0, hvt5⟩⟩⟩⟩)
   rw [hEq]
   exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvne, mem_univ v⟩, hvn_t5⟩, fun h => by
     rcases mem_union.mp h with h1 | h2
     . exact hvn_a (mem_sdiff.mp h1).1
     . exact hvn_b (mem_sdiff.mp h2).1⟩
 have hF2_sub : F2 ⊆ U12 \ (S' ⟨c0.1, by omega⟩ ∪ t5) := fun v hv => by
   have hv_act : v ∈ act := (mem_filter.mp hv).1
   have hv_f2 : (univ.filter fun c : Fin 5 => c ≠ c0 /\ v ∈ S' ⟨c.1, by omega⟩).card = 2 := (mem_filter.mp hv).2
   have hv_ne0 : v ≠ v0 := fun h => by
     have hv0_d : d3 v0 ≥ 5 := by
       have hsub : univ.image sOf ⊆ L3.filter fun b => v0 ∈ b := fun b hb => by
         obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨hsOf_mem c, hsOf_v0 c⟩
       have hle := card_le_card hsub
       rw [card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin] at hle; exact hle
     have := (mem_filter.mp (h ▸ hv_act)).2; omega
   refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv_ne0, mem_univ v⟩, fun hu => ?_⟩
   let C4 := univ.filter fun c : Fin 5 => c ≠ c0 /\ v ∈ S' ⟨c.1, by omega⟩
   let C6 := univ.filter fun c : Fin 6 => v ∈ S' c
   have hmap : ∀ c ∈ C6, ∃ A : ↑L3, c3 A = c /\ v ∈ A.1 := fun c hc => hS'_mem c v (mem_filter.mp hc).2
   have hC6_le_d3 : C6.card <= d3 v := by
     refine card_le_card_of_injOn (fun c => if h : c ∈ C6 then (hmap c h).choose.1 else ∅)
       (fun c hc => by
         have hc' : c ∈ C6 := mem_coe.mp hc; dsimp only; rw [dif_pos hc']
         exact mem_coe.mpr (mem_filter.mpr ⟨(hmap c hc').choose.2, (hmap c hc').choose_spec.2⟩))
       (fun c1 h1 c2 h2 heq => by
         have h1' : c1 ∈ C6 := mem_coe.mp h1; have h2' : c2 ∈ C6 := mem_coe.mp h2
         dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
         have hAeq : (hmap c1 h1').choose = (hmap c2 h2').choose := Subtype.ext heq
         rw [← (hmap c1 h1').choose_spec.1, ← (hmap c2 h2').choose_spec.1, hAeq])
   have hC4_sub : C4.image (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 6)) ⊆ C6 := fun c hc => by
     obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
     exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc').2.2⟩
   have hC4_img_c : (C4.image (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 6))).card = 2 := by
     have hinj : Function.Injective (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 6)) :=
       fun a b h => Fin.ext (congrArg (fun x : Fin 6 => x.1) h)
     rw [Finset.card_image_of_injective C4 hinj]; exact hv_f2
   rcases mem_union.mp hu with hvc0 | hvt5
   . have hc0_not : (⟨c0.1, by omega⟩ : Fin 6) ∉ C4.image (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 6)) := fun h => by
       obtain ⟨c', hc', heq⟩ := mem_image.mp h
       exact (mem_filter.mp hc').2.1 (Fin.ext (congrArg (fun x : Fin 6 => x.1) heq))
     have hsub : insert (⟨c0.1, by omega⟩ : Fin 6) (C4.image (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 6))) ⊆ C6 :=
       insert_subset (mem_filter.mpr ⟨mem_univ _, hvc0⟩) hC4_sub
     have h3 := card_le_card hsub
     rw [card_insert_of_notMem hc0_not, hC4_img_c] at h3
     have := (mem_filter.mp hv_act).2; omega
   . have h5_not : (5 : Fin 6) ∉ C4.image (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 6)) := fun h => by
       obtain ⟨c', _, heq⟩ := mem_image.mp h
       have := congrArg (fun x : Fin 6 => x.1) heq; dsimp only at this; omega
     have hsub : insert (5 : Fin 6) (C4.image (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 6))) ⊆ C6 :=
       insert_subset (mem_filter.mpr ⟨mem_univ _, hS5_eq ▸ hvt5⟩) hC4_sub
     have h3 := card_le_card hsub
     rw [card_insert_of_notMem h5_not, hC4_img_c] at h3
     have := (mem_filter.mp hv_act).2; omega
 have hF2_le4 : F2.card <= 4 := by
   have hsub : F2 ⊆ U12 \ (S' ⟨c0.1, by omega⟩).erase v0 := fun v hv => by
     have h1 := hF2_sub hv
     exact mem_sdiff.mpr ⟨(mem_sdiff.mp h1).1, fun h => (mem_sdiff.mp h1).2 (mem_union_left _ (mem_erase.mp h).2)⟩
   have hSc0_er_sub : (S' ⟨c0.1, by omega⟩).erase v0 ⊆ U12 := fun v hv =>
     mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ v⟩
   have hv0_Sc0 : v0 ∈ S' ⟨c0.1, by omega⟩ := by rw [hSc0_eq]; exact mem_union_left _ (hsOf_v0 cs0)
   calc F2.card <= (U12 \ (S' ⟨c0.1, by omega⟩).erase v0).card := card_le_card hsub
     _ = U12.card - ((S' ⟨c0.1, by omega⟩).erase v0).card := card_sdiff_of_subset hSc0_er_sub
     _ = 4 := by rw [hU12_c, card_erase_of_mem hv0_Sc0, hSc0_9]
 refine ⟨⟨xa, xb, hxa, hxb, hxab, fun x hx => ?_⟩, hLo5_le5, hLo5_eq5, hF2_sub, hF2_le4⟩
 simp only [mem_insert, mem_singleton] at hx
 rcases hx with rfl | rfl
 . exact hxa_prop
 . exact hxb_prop
private lemma greedy4_exact {p ph pl f1 f2 r1 r2 b1 b2 b3 b4 : ℕ}
   (hp5 : p <= 5) (hpl4 : pl <= 4) (hp : p = ph + pl)
   (hb1 : b1 = min (5 - p) f1)
   (hb2 : b2 = min (min (5 - p - b1) (4 - pl)) f2)
   (hb3 : b3 = min (5 - p - b1 - b2) r1)
   (hb4 : b4 = min (min (5 - p - b1 - b2 - b3) (4 - pl - b2)) r2) :
   p + b1 + b2 + b3 + b4 <= 5 /\
   pl + b2 + b4 <= 4 /\
   p + b1 + b2 + b3 + b4 = min 5 ((ph + f1 + r1) + min 4 (pl + f2 + r2)) := by
 have hb1_1 : b1 <= 5 - p := hb1 ▸ Nat.min_le_left _ _
 have hb1_2 : b1 <= f1 := hb1 ▸ Nat.min_le_right _ _
 have hb2_1 : b2 <= 5 - p - b1 := hb2 ▸ (Nat.min_le_left _ _).trans (Nat.min_le_left _ _)
 have hb2_2 : b2 <= 4 - pl := hb2 ▸ (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)
 have hb2_3 : b2 <= f2 := hb2 ▸ Nat.min_le_right _ _
 have hb3_1 : b3 <= 5 - p - b1 - b2 := hb3 ▸ Nat.min_le_left _ _
 have hb3_2 : b3 <= r1 := hb3 ▸ Nat.min_le_right _ _
 have hb4_1 : b4 <= 5 - p - b1 - b2 - b3 := hb4 ▸ (Nat.min_le_left _ _).trans (Nat.min_le_left _ _)
 have hb4_2 : b4 <= 4 - pl - b2 := hb4 ▸ (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)
 have hb4_3 : b4 <= r2 := hb4 ▸ Nat.min_le_right _ _
 have h5 : p + b1 + b2 + b3 + b4 <= 5 := by clear hb1 hb2 hb3 hb4; omega
 have h4 : pl + b2 + b4 <= 4 := by clear hb1 hb2 hb3 hb4; omega
 refine ⟨h5, h4, ?_⟩
 by_cases heq5 : p + b1 + b2 + b3 + b4 = 5
 . clear hb1 hb2 hb3 hb4; omega
 . have eb1 : b1 = f1 := by clear hb2 hb3 hb4; omega
   have eb3 : b3 = r1 := by clear hb1 hb2 hb4; omega
   have eb2 : b2 = f2 \/ pl + b2 = 4 := by clear hb1 hb3 hb4; omega
   have eb4 : b4 = r2 \/ pl + b2 + b4 = 4 := by clear hb1 hb2 hb3; omega
   clear hb1 hb2 hb3 hb4; omega
set_option maxHeartbeats 1200000 in
lemma build_Abig_Alast_322221 (L3 : Finset (Finset (Fin 13)))
   (hcard3 : ∀ b ∈ L3, b.card = 3)
   (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b -> (a ∩ b).card <= 1)
   (hL12 : L3.card = 12)
   (v0 : Fin 13) (sOf : Fin 5 -> (Finset (Fin 13)))
   (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
   (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
   (hDelta : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card <= 5)
   (c3 : ↑L3 -> Fin 6)
   (hc3 : ∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B)
   (S' : Fin 6 -> Finset (Fin 13))
   (hS'_cov : ∀ A : ↑L3, A.1 ⊆ S' (c3 A))
   (hS'_mem : ∀ c : Fin 6, ∀ v ∈ S' c, ∃ A : ↑L3, c3 A = c /\ v ∈ A.1)
   (hv0_n5 : v0 ∉ S' 5)
   (c0 cs0 : Fin 5) (hcs0_eq : c3 ⟨sOf cs0, hsOf_mem cs0⟩ = ⟨c0.1, by omega⟩)
   (t_a t_b t5 : (Finset (Fin 13))) (hta : t_a ∈ L3) (htb : t_b ∈ L3) (ht5 : t5 ∈ L3)
   (hta_nv0 : v0 ∉ t_a) (htb_nv0 : v0 ∉ t_b) (ht5_nv0 : v0 ∉ t5)
   (hta_c : c3 ⟨t_a, hta⟩ = ⟨c0.1, by omega⟩)
   (htb_c : c3 ⟨t_b, htb⟩ = ⟨c0.1, by omega⟩)
   (ht5_c : c3 ⟨t5, ht5⟩ = 5)
   (hd_sa : Disjoint (sOf cs0) t_a) (hd_sb : Disjoint (sOf cs0) t_b) (hd_ab : Disjoint t_a t_b)
   (hSc0_eq : S' ⟨c0.1, by omega⟩ = sOf cs0 ∪ (t_a ∪ t_b))
   (hSc0_9 : (S' ⟨c0.1, by omega⟩).card = 9)
   (hS5_eq : S' 5 = t5)
   (hxa_ne : (t_a ∩ t5).Nonempty) (hxb_ne : (t_b ∩ t5).Nonempty) :
   let d3 : Fin 13 -> ℕ := fun v => (L3.filter fun b => v ∈ b).card
   let act := univ.filter fun v : Fin 13 => d3 v <= 2
   let Vstar := (univ.biUnion sOf).erase v0
   let OutStar := (univ.erase v0) \ Vstar
   let forb4 : Fin 13 -> Finset (Fin 5) := fun v => univ.filter fun c : Fin 5 => c ≠ c0 /\ v ∈ S' ⟨c.1, by omega⟩
   let F2 := act.filter fun v => (forb4 v).card = 2
   ∃ (tight2 A_big A_last : Finset (Fin 13)),
     tight2 ⊆ act /\ tight2.card = min 2 act.card /\
     (OutStar ∩ act) ⊆ tight2 /\ (∀ v ∈ act, d3 v = 0 -> v ∈ tight2) /\
     A_big ⊆ act \ S' ⟨c0.1, by omega⟩ /\
     A_big.card <= 3 /\
     (A_big.filter fun v => d3 v = 1 /\ v ∈ OutStar).card <= 1 /\
     (A_big.filter fun v => d3 v = 1).card <= min 2 (3 - (act.filter fun v => d3 v = 0).card) /\
     (∀ v ∈ A_big, d3 v <= 1) /\
     (∀ v ∈ act, d3 v = 0 -> v ∈ A_big) /\
     (A_big.card = (act.filter fun v => d3 v = 0).card +
       min 1 ((act.filter fun v => d3 v = 1 /\ v ∈ OutStar) \ S' ⟨c0.1, by omega⟩).card +
       min (min 2 (3 - (act.filter fun v => d3 v = 0).card) -
         min 1 ((act.filter fun v => d3 v = 1 /\ v ∈ OutStar) \ S' ⟨c0.1, by omega⟩).card)
         ((act.filter fun v => d3 v = 1 /\ v ∈ Vstar) \ S' ⟨c0.1, by omega⟩).card) /\
     A_last ⊆ act \ t5 /\
     A_last.card <= 5 /\
     (A_last.filter fun v => v ∉ tight2 /\ ∀ b ∈ L3, v ∈ b -> Disjoint b t5).card <= 4 /\
     (∀ v ∈ act \ t5, d3 v <= 1 -> v ∈ A_last) /\
     (let need : Fin 13 -> ℕ := fun v => if d3 v <= 2 then 6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0) else 0
      let rem : Fin 13 -> ℕ := fun v => need v - (if v ∈ A_big then 1 else 0) - (if v ∈ A_last then 1 else 0)
      let B3 := act.filter fun v => v ∉ A_last /\ 1 <= rem v /\ ¬ (v ∈ Vstar /\ v ∈ tight2)
      (∀ v ∈ act, (if v ∈ A_big then 1 else 0) + (if v ∈ A_last then 1 else 0) <= need v) /\
      (∀ v ∈ act, rem v + (forb4 v).card <= 4) /\
      (∑ v ∈ act, rem v <= 13) /\
      (∑ v ∈ B3, rem v <= 8) /\
      ((B3.filter fun v => rem v = 1).card <= 2) /\
      ((act.filter fun v => d3 v <= 1 /\ v ∉ t5).card <= 1 -> F2 ⊆ A_last) /\
      ((F2 \ A_last).card <= 2) /\
      (A_last.card = 5 \/ (act \ t5).card <= A_last.card + 1)) := by
 intro d3 act Vstar OutStar forb4 F2
 have hVstar_c : Vstar.card = 10 := by
   have hdisj : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint (fun c => (sOf c).erase v0) := by
     intro c1 _ c2 _ hne
     rw [Function.onFun]
     refine disjoint_left.mpr fun v hv1 hv2 => ?_
     have hvne : v ≠ v0 := (mem_erase.mp hv1).1
     have hsub : ({v0, v} : (Finset (Fin 13))) ⊆ sOf c1 ∩ sOf c2 :=
       insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
         (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hv1).2, (mem_erase.mp hv2).2⟩))
     have hle := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => hne (hsOf_inj h)))
     rw [card_pair hvne.symm] at hle; omega
   have heq : Vstar = univ.biUnion fun c : Fin 5 => (sOf c).erase v0 := by
     ext v; simp only [Vstar, mem_erase, mem_biUnion, mem_univ, true_and]
     exact ⟨fun ⟨h1, c, hc⟩ => ⟨c, h1, hc⟩, fun ⟨c, h1, hc⟩ => ⟨h1, c, hc⟩⟩
   rw [heq, card_biUnion hdisj]
   have hterm : ∀ c ∈ (univ : Finset (Fin 5)), ((sOf c).erase v0).card = 2 := fun c _ => by
     rw [card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)]
   rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
 have hv0_nV : v0 ∉ Vstar := notMem_erase v0 _
 have hv0_d3 : d3 v0 = 5 := by
   dsimp only [d3]; rw [hStar_eq, card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin]
 have hVstar_ge1 : ∀ v ∈ Vstar, 1 <= d3 v := fun v hv => by
   obtain ⟨c, _, hvc⟩ := mem_biUnion.mp (mem_erase.mp hv).2
   exact card_pos.mpr ⟨sOf c, mem_filter.mpr ⟨hsOf_mem c, hvc⟩⟩
 have hOut_c : OutStar.card = 2 := by
   have hsub : Vstar ⊆ univ.erase v0 := fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ v⟩
   rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin, hVstar_c]
 have hact_sub_U12 : act ⊆ univ.erase v0 := fun v hv => mem_erase.mpr ⟨fun h => by
   have := (mem_filter.mp (h ▸ hv)).2; omega, mem_univ v⟩
 have hsum_props := card_act_le_9_and_sum_raw_le L3 hcard3 hlin hL12 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hDelta
 have hsum20 : ∑ v ∈ act, (6 - 2 * d3 v) <= 20 := hsum_props.1
 have hact_le9 : act.card <= 9 := hsum_props.2.1
 clear hsum_props
 obtain ⟨tight2, ht2_sub, ht2_c, hOA_t2, hD0_t2, ht2_avoid⟩ :=
   exists_smart_tight2_avoid Vstar v0 hVstar_c hv0_nV d3 (by omega) hVstar_ge1 t5
 change tight2 ⊆ act at ht2_sub
 change tight2.card = min 2 act.card at ht2_c
 change OutStar ∩ act ⊆ tight2 at hOA_t2
 change ∀ v ∈ act, d3 v = 0 -> v ∈ tight2 at hD0_t2
 change tight2 ⊆ t5 -> tight2.card = 2 -> (OutStar ∩ act).card = 2 \/ ((act \ OutStar) \ t5).card = 0 at ht2_avoid
 obtain ⟨⟨xa, xb, hxa, hxb, hxab, hxab_prop⟩, hLo5_le5, hLo5_eq5, hF2_sub, hF2_le4⟩ :=
   lo5_and_F2_bounds_322221 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj c3 hc3 S' hS'_cov hS'_mem hv0_n5
     c0 cs0 hcs0_eq t_a t_b t5 hta htb ht5 hta_nv0 htb_nv0 ht5_nv0 hta_c htb_c ht5_c
     hd_sa hd_sb hd_ab hSc0_eq hSc0_9 hS5_eq hxa_ne hxb_ne tight2
 change ∀ x ∈ ({xa, xb} : Finset (Fin 13)),
   (x ∈ Vstar -> 3 <= d3 x) /\ 2 <= d3 x /\ (x ∈ act -> ∀ c : Fin 5, c ≠ c0 -> x ∉ S' ⟨c.1, by omega⟩) at hxab_prop
 change F2 ⊆ (univ.erase v0) \ (S' ⟨c0.1, by omega⟩ ∪ t5) at hF2_sub
 change F2.card <= 4 at hF2_le4
 let D0 := act.filter fun v => d3 v = 0
 let D1O := act.filter fun v => d3 v = 1 /\ v ∈ OutStar
 let D1V := act.filter fun v => d3 v = 1 /\ v ∈ Vstar
 have hD0_sub_O : D0 ⊆ OutStar := fun v hv => mem_sdiff.mpr ⟨hact_sub_U12 (mem_filter.mp hv).1, fun hV => by
   have := hVstar_ge1 v hV; have := (mem_filter.mp hv).2; omega⟩
 have hD0_le2 : D0.card <= 2 := (card_le_card hD0_sub_O).trans (le_of_eq hOut_c)
 have hD0_nSc0 : Disjoint D0 (S' ⟨c0.1, by omega⟩) := disjoint_left.mpr fun v hv0 hvS => by
   obtain ⟨A, _, hvA⟩ := hS'_mem ⟨c0.1, by omega⟩ v hvS
   have : 1 <= d3 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
   have := (mem_filter.mp hv0).2; omega
 obtain ⟨A1o, hA1o_sub, hA1o_c⟩ := exists_subset_card_eq (Nat.min_le_right 1 (D1O \ S' ⟨c0.1, by omega⟩).card)
 obtain ⟨A1v, hA1v_sub, hA1v_c⟩ := exists_subset_card_eq
   (Nat.min_le_right (min 2 (3 - D0.card) - A1o.card) (D1V \ S' ⟨c0.1, by omega⟩).card)
 let A_big := D0 ∪ (A1o ∪ A1v)
 have hdj_0_1o : Disjoint D0 A1o := disjoint_left.mpr fun v h0 h1 => by
   have := (mem_filter.mp h0).2; have := (mem_filter.mp (mem_sdiff.mp (hA1o_sub h1)).1).2.1; omega
 have hdj_0_1v : Disjoint D0 A1v := disjoint_left.mpr fun v h0 h1 => by
   have := (mem_filter.mp h0).2; have := (mem_filter.mp (mem_sdiff.mp (hA1v_sub h1)).1).2.1; omega
 have hdj_1o_1v : Disjoint A1o A1v := disjoint_left.mpr fun v h1 h2 =>
   (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp (hA1o_sub h1)).1).2.2).2
     (mem_filter.mp (mem_sdiff.mp (hA1v_sub h2)).1).2.2
 have hAbig_c_raw : A_big.card = D0.card + A1o.card + A1v.card := by
   dsimp only [A_big]
   rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdj_0_1o, hdj_0_1v⟩),
     card_union_of_disjoint hdj_1o_1v]; ring
 have hA1o_le1 : A1o.card <= 1 := by rw [hA1o_c]; exact Nat.min_le_left _ _
 have hA1v_le1 : A1o.card + A1v.card <= 2 := by
   have h1 : A1v.card <= min 2 (3 - D0.card) - A1o.card := hA1v_c ▸ Nat.min_le_left _ _
   clear hA1o_c hA1v_c ht2_c; omega
 have hA1v_le2 : D0.card + A1o.card + A1v.card <= 3 := by
   have h1 : A1v.card <= min 2 (3 - D0.card) - A1o.card := hA1v_c ▸ Nat.min_le_left _ _
   clear hA1o_c hA1v_c ht2_c; omega
 have hAbig_sub : A_big ⊆ act \ S' ⟨c0.1, by omega⟩ := fun v hv => by
   rcases mem_union.mp hv with h0 | h12
   . exact mem_sdiff.mpr ⟨(mem_filter.mp h0).1, disjoint_left.mp hD0_nSc0 h0⟩
   . rcases mem_union.mp h12 with h1 | h2
     . exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp (hA1o_sub h1)).1).1, (mem_sdiff.mp (hA1o_sub h1)).2⟩
     . exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp (hA1v_sub h2)).1).1, (mem_sdiff.mp (hA1v_sub h2)).2⟩
 have hAbig_le3 : A_big.card <= 3 := by rw [hAbig_c_raw]; exact hA1v_le2
 have hAbig_d1o : (A_big.filter fun v => d3 v = 1 /\ v ∈ OutStar).card <= 1 := by
   have hsub : A_big.filter (fun v => d3 v = 1 /\ v ∈ OutStar) ⊆ A1o := fun v hv => by
     have hv1 := (mem_filter.mp hv).2.1
     have hvO := (mem_filter.mp hv).2.2
     rcases mem_union.mp (mem_filter.mp hv).1 with h0 | h12
     . exfalso; have := (mem_filter.mp h0).2; omega
     . rcases mem_union.mp h12 with h1 | h2
       . exact h1
       . exfalso; exact (mem_sdiff.mp hvO).2 (mem_filter.mp (mem_sdiff.mp (hA1v_sub h2)).1).2.2
   exact (card_le_card hsub).trans hA1o_le1
 have hAbig_d3le1 : ∀ v ∈ A_big, d3 v <= 1 := fun v hv => by
   rcases mem_union.mp hv with h0 | h12
   . have := (mem_filter.mp h0).2; omega
   . rcases mem_union.mp h12 with h1 | h2
     . have := (mem_filter.mp (mem_sdiff.mp (hA1o_sub h1)).1).2.1; omega
     . have := (mem_filter.mp (mem_sdiff.mp (hA1v_sub h2)).1).2.1; omega
 have hD0_Abig : ∀ v ∈ act, d3 v = 0 -> v ∈ A_big := fun v hv h0 =>
   mem_union_left _ (mem_filter.mpr ⟨hv, h0⟩)
 let Hi5 := (act \ t5).filter fun v => v ∈ tight2 \/ ∃ b ∈ L3, v ∈ b /\ (b ∩ t5).Nonempty
 let Lo5 := (act \ t5) \ Hi5
 change Lo5.card <= 5 at hLo5_le5
 change Lo5.card = 5 -> (sOf cs0).erase v0 ⊆ Lo5 at hLo5_eq5
 let prio1 := act.filter fun v => d3 v <= 1 /\ v ∉ t5
 have hprio1_sub : prio1 ⊆ act \ t5 := fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
 have hprio1_le5 : prio1.card <= 5 := by
   have h4 : 4 * prio1.card <= ∑ v ∈ prio1, (6 - 2 * d3 v) := by
     calc 4 * prio1.card = ∑ _v ∈ prio1, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
       _ <= ∑ v ∈ prio1, (6 - 2 * d3 v) := sum_le_sum fun v hv => by
           have := (mem_filter.mp hv).2.1; omega
   have hle : ∑ v ∈ prio1, (6 - 2 * d3 v) <= ∑ v ∈ act, (6 - 2 * d3 v) :=
     sum_le_sum_of_subset (filter_subset _ _)
   omega
 have hprio1_lo_le4 : (prio1 ∩ Lo5).card <= 4 := by
   by_contra hgt; push Not at hgt
   have h5 : prio1.card = 5 := by
     have : (prio1 ∩ Lo5).card <= prio1.card := card_le_card inter_subset_left
     omega
   have heq_p : prio1 ∩ Lo5 = prio1 := eq_of_subset_of_card_le inter_subset_left (by omega)
   have h4 : 4 * prio1.card <= ∑ v ∈ prio1, (6 - 2 * d3 v) := by
     calc 4 * prio1.card = ∑ _v ∈ prio1, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
       _ <= ∑ v ∈ prio1, (6 - 2 * d3 v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2.1; omega
   have hact_eq : act = prio1 := by
     by_contra hne
     have hsub : prio1 ⊂ act := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, Ne.symm hne⟩
     obtain ⟨w, hw_a, hw_np⟩ := exists_of_ssubset hsub
     have hw_pos : 2 <= 6 - 2 * d3 w := by have := (mem_filter.mp hw_a).2; omega
     have hsum_ge : ∑ v ∈ insert w prio1, (6 - 2 * d3 v) <= ∑ v ∈ act, (6 - 2 * d3 v) :=
       sum_le_sum_of_subset (insert_subset hw_a (filter_subset _ _))
     rw [sum_insert hw_np] at hsum_ge; omega
   have ht2_2 : tight2.card = 2 := by rw [ht2_c, hact_eq, h5]; rfl
   obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < tight2.card)
   have hw_p : w ∈ prio1 := hact_eq ▸ ht2_sub hw
   have hw_lo : w ∈ Lo5 := (mem_inter.mp (heq_p.symm ▸ hw_p)).2
   exact (mem_sdiff.mp hw_lo).2 (mem_filter.mpr ⟨hprio1_sub hw_p, Or.inl hw⟩)
 have hF2_sub_not5 : F2 ⊆ act \ t5 := fun v hv =>
   mem_sdiff.mpr ⟨(mem_filter.mp hv).1, fun h => (mem_sdiff.mp (hF2_sub hv)).2 (mem_union_right _ h)⟩
 obtain ⟨A_last, hAlast_sub, hAlast_le5, hAlast_lo_le4, hAlast_exact, hF2_in_Alast, hprio1_in_Alast, hF2_sdiff_le2⟩ :
     ∃ A_last : Finset (Fin 13),
       A_last ⊆ act \ t5 /\
       A_last.card <= 5 /\
       (A_last ∩ Lo5).card <= 4 /\
       A_last.card = min 5 (Hi5.card + min 4 Lo5.card) /\
       (prio1.card <= 1 -> F2 ⊆ A_last) /\
       prio1 ⊆ A_last /\
       (F2 \ A_last).card <= 2 := by
   let F2_hi := (F2 \ prio1) ∩ Hi5
   let F2_lo := (F2 \ prio1) ∩ Lo5
   let R_hi := (Hi5 \ prio1) \ F2
   let R_lo := (Lo5 \ prio1) \ F2
   obtain ⟨B1, hB1_sub, hB1_c⟩ := exists_subset_card_eq (Nat.min_le_right (5 - prio1.card) F2_hi.card)
   obtain ⟨B2, hB2_sub, hB2_c⟩ := exists_subset_card_eq
     (Nat.min_le_right (min (5 - prio1.card - B1.card) (4 - (prio1 ∩ Lo5).card)) F2_lo.card)
   obtain ⟨B3', hB3'_sub, hB3'_c⟩ := exists_subset_card_eq
     (Nat.min_le_right (5 - prio1.card - B1.card - B2.card) R_hi.card)
   obtain ⟨B4, hB4_sub, hB4_c⟩ := exists_subset_card_eq
     (Nat.min_le_right (min (5 - prio1.card - B1.card - B2.card - B3'.card) (4 - (prio1 ∩ Lo5).card - B2.card)) R_lo.card)
   let A_last := prio1 ∪ (B1 ∪ (B2 ∪ (B3' ∪ B4)))
   have hdj_HL : Disjoint Hi5 Lo5 := disjoint_sdiff_self_right
   have hd_p_1 : Disjoint prio1 B1 := disjoint_left.mpr fun v hp h1 => (mem_sdiff.mp (mem_inter.mp (hB1_sub h1)).1).2 hp
   have hd_p_2 : Disjoint prio1 B2 := disjoint_left.mpr fun v hp h2 => (mem_sdiff.mp (mem_inter.mp (hB2_sub h2)).1).2 hp
   have hd_p_3 : Disjoint prio1 B3' := disjoint_left.mpr fun v hp h3 => (mem_sdiff.mp (mem_sdiff.mp (hB3'_sub h3)).1).2 hp
   have hd_p_4 : Disjoint prio1 B4 := disjoint_left.mpr fun v hp h4 => (mem_sdiff.mp (mem_sdiff.mp (hB4_sub h4)).1).2 hp
   have hd_1_2 : Disjoint B1 B2 := hdj_HL.mono (hB1_sub.trans inter_subset_right) (hB2_sub.trans inter_subset_right)
   have hd_1_3 : Disjoint B1 B3' := disjoint_left.mpr fun v h1 h3 => (mem_sdiff.mp (hB3'_sub h3)).2 (mem_sdiff.mp (mem_inter.mp (hB1_sub h1)).1).1
   have hd_1_4 : Disjoint B1 B4 := hdj_HL.mono (hB1_sub.trans inter_subset_right) (hB4_sub.trans (sdiff_subset.trans sdiff_subset))
   have hd_2_3 : Disjoint B2 B3' := hdj_HL.symm.mono (hB2_sub.trans inter_subset_right) (hB3'_sub.trans (sdiff_subset.trans sdiff_subset))
   have hd_2_4 : Disjoint B2 B4 := disjoint_left.mpr fun v h2 h4 => (mem_sdiff.mp (hB4_sub h4)).2 (mem_sdiff.mp (mem_inter.mp (hB2_sub h2)).1).1
   have hd_3_4 : Disjoint B3' B4 := hdj_HL.mono (hB3'_sub.trans (sdiff_subset.trans sdiff_subset)) (hB4_sub.trans (sdiff_subset.trans sdiff_subset))
   have hAlast_c_eq : A_last.card = prio1.card + B1.card + B2.card + B3'.card + B4.card := by
     dsimp only [A_last]
     rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd_p_1, disjoint_union_right.mpr ⟨hd_p_2, disjoint_union_right.mpr ⟨hd_p_3, hd_p_4⟩⟩⟩),
       card_union_of_disjoint (disjoint_union_right.mpr ⟨hd_1_2, disjoint_union_right.mpr ⟨hd_1_3, hd_1_4⟩⟩),
       card_union_of_disjoint (disjoint_union_right.mpr ⟨hd_2_3, hd_2_4⟩),
       card_union_of_disjoint hd_3_4]
     simp only [add_assoc]
   have hAlast_sub : A_last ⊆ act \ t5 := fun v hv => by
     rcases mem_union.mp hv with hp | h1234
     . exact hprio1_sub hp
     . rcases mem_union.mp h1234 with h1 | h234
       . exact (mem_filter.mp (mem_inter.mp (hB1_sub h1)).2).1
       . rcases mem_union.mp h234 with h2 | h34
         . exact (mem_sdiff.mp (mem_inter.mp (hB2_sub h2)).2).1
         . rcases mem_union.mp h34 with h3 | h4
           . exact (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (hB3'_sub h3)).1).1).1
           . exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (hB4_sub h4)).1).1).1
   have hAlast_lo_eq : (A_last ∩ Lo5).card = (prio1 ∩ Lo5).card + B2.card + B4.card := by
     have heq : A_last ∩ Lo5 = (prio1 ∩ Lo5) ∪ (B2 ∪ B4) := by
       ext v; simp only [mem_inter, mem_union, A_last]
       constructor
       . rintro ⟨hp | h1 | h2 | h3 | h4, hvL⟩
         . exact Or.inl ⟨hp, hvL⟩
         . exact absurd hvL (disjoint_left.mp hdj_HL (mem_inter.mp (hB1_sub h1)).2)
         . exact Or.inr (Or.inl h2)
         . exact absurd hvL (disjoint_left.mp hdj_HL (mem_sdiff.mp (mem_sdiff.mp (hB3'_sub h3)).1).1)
         . exact Or.inr (Or.inr h4)
       . rintro (⟨hp, hvL⟩ | h2 | h4)
         . exact ⟨Or.inl hp, hvL⟩
         . exact ⟨Or.inr (Or.inr (Or.inl h2)), (mem_inter.mp (hB2_sub h2)).2⟩
         . exact ⟨Or.inr (Or.inr (Or.inr (Or.inr h4))), (mem_sdiff.mp (mem_sdiff.mp (hB4_sub h4)).1).1⟩
     rw [heq, card_union_of_disjoint (disjoint_union_right.mpr ⟨hd_p_2.mono_left inter_subset_left, hd_p_4.mono_left inter_subset_left⟩),
       card_union_of_disjoint hd_2_4]
     exact (add_assoc _ _ _).symm
   have hHi_split : Hi5.card = (prio1 ∩ Hi5).card + F2_hi.card + R_hi.card := by
     have heq : Hi5 = (prio1 ∩ Hi5) ∪ (F2_hi ∪ R_hi) := by
       ext v; simp only [mem_union, mem_inter, mem_sdiff, F2_hi, R_hi]
       constructor
       . intro hh
         by_cases hp : v ∈ prio1
         . exact Or.inl ⟨hp, hh⟩
         . by_cases hf : v ∈ F2
           . exact Or.inr (Or.inl ⟨⟨hf, hp⟩, hh⟩)
           . exact Or.inr (Or.inr ⟨⟨hh, hp⟩, hf⟩)
       . rintro (⟨_, hh⟩ | ⟨_, hh⟩ | ⟨⟨hh, _⟩, _⟩) <;> exact hh
     have hd1 : Disjoint (prio1 ∩ Hi5) (F2_hi ∪ R_hi) := disjoint_left.mpr fun v h1 h2 => by
       rcases mem_union.mp h2 with ha | hb
       . exact (mem_sdiff.mp (mem_inter.mp ha).1).2 (mem_inter.mp h1).1
       . exact (mem_sdiff.mp (mem_sdiff.mp hb).1).2 (mem_inter.mp h1).1
     have hd2 : Disjoint F2_hi R_hi := disjoint_left.mpr fun v h1 h2 =>
       (mem_sdiff.mp h2).2 (mem_sdiff.mp (mem_inter.mp h1).1).1
     nth_rw 1 [heq]
     rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2]
     exact (add_assoc _ _ _).symm
   have hLo_split : Lo5.card = (prio1 ∩ Lo5).card + F2_lo.card + R_lo.card := by
     have heq : Lo5 = (prio1 ∩ Lo5) ∪ (F2_lo ∪ R_lo) := by
       ext v; simp only [mem_union, mem_inter, mem_sdiff, F2_lo, R_lo]
       constructor
       . intro hl
         by_cases hp : v ∈ prio1
         . exact Or.inl ⟨hp, hl⟩
         . by_cases hf : v ∈ F2
           . exact Or.inr (Or.inl ⟨⟨hf, hp⟩, hl⟩)
           . exact Or.inr (Or.inr ⟨⟨hl, hp⟩, hf⟩)
       . rintro (⟨_, hl⟩ | ⟨_, hl⟩ | ⟨⟨hl, _⟩, _⟩) <;> exact hl
     have hd1 : Disjoint (prio1 ∩ Lo5) (F2_lo ∪ R_lo) := disjoint_left.mpr fun v h1 h2 => by
       rcases mem_union.mp h2 with ha | hb
       . exact (mem_sdiff.mp (mem_inter.mp ha).1).2 (mem_inter.mp h1).1
       . exact (mem_sdiff.mp (mem_sdiff.mp hb).1).2 (mem_inter.mp h1).1
     have hd2 : Disjoint F2_lo R_lo := disjoint_left.mpr fun v h1 h2 =>
       (mem_sdiff.mp h2).2 (mem_sdiff.mp (mem_inter.mp h1).1).1
     nth_rw 1 [heq]
     rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2]
     exact (add_assoc _ _ _).symm
   have hprio1_split : prio1.card = (prio1 ∩ Hi5).card + (prio1 ∩ Lo5).card := by
     have heq : prio1 = (prio1 ∩ Hi5) ∪ (prio1 ∩ Lo5) := by
       ext v; simp only [mem_union, mem_inter, Lo5, mem_sdiff]
       constructor
       . intro hp; by_cases hh : v ∈ Hi5
         . exact Or.inl ⟨hp, hh⟩
         . exact Or.inr ⟨hp, mem_sdiff.mp (hprio1_sub hp), hh⟩
       . rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
     nth_rw 1 [heq]
     rw [card_union_of_disjoint (hdj_HL.mono inter_subset_right inter_subset_right)]
   have hg4 := greedy4_exact hprio1_le5 hprio1_lo_le4 hprio1_split hB1_c hB2_c hB3'_c hB4_c
   have hAlast_le5 : A_last.card <= 5 := hAlast_c_eq ▸ hg4.1
   have hAlast_lo_le4 : (A_last ∩ Lo5).card <= 4 := hAlast_lo_eq ▸ hg4.2.1
   have hAlast_exact : A_last.card = min 5 (Hi5.card + min 4 Lo5.card) := by
     rw [hAlast_c_eq, hHi_split, hLo_split]; exact hg4.2.2
   have hF2_in_Alast : prio1.card <= 1 -> F2 ⊆ A_last := fun hp1 => by
     clear hB3'_c hB4_c hg4 hAlast_exact hA1o_c hA1v_c ht2_c
     have hF2_lo_le3 : F2_lo.card <= 3 \/ (prio1 ∩ Lo5).card + F2_lo.card <= 4 := by
       by_cases h5 : Lo5.card = 5
       . left
         have hs0_Lo : (sOf cs0).erase v0 ⊆ Lo5 := hLo5_eq5 h5
         have hs0_c : ((sOf cs0).erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 cs0), hcard3 _ (hsOf_mem cs0)]
         have hdj_sF : Disjoint ((sOf cs0).erase v0) F2_lo := disjoint_left.mpr fun v hs hf => by
           have hvF2 : v ∈ F2 := (mem_sdiff.mp (mem_inter.mp hf).1).1
           exact (mem_sdiff.mp (hF2_sub hvF2)).2 (mem_union_left _ (hSc0_eq ▸ mem_union_left _ (mem_erase.mp hs).2))
         have hun_sub : (sOf cs0).erase v0 ∪ F2_lo ⊆ Lo5 := union_subset hs0_Lo inter_subset_right
         have hle := card_le_card hun_sub
         rw [card_union_of_disjoint hdj_sF, hs0_c, h5] at hle; clear hB1_c hB2_c; omega
       . right
         clear hB1_c hB2_c; omega
     have hF2_sp : (F2 \ prio1).card = F2_hi.card + F2_lo.card := by
       have heq : F2 \ prio1 = F2_hi ∪ F2_lo := by
         ext v; simp only [mem_union, mem_inter, mem_sdiff, F2_hi, F2_lo, Lo5]
         constructor
         . rintro ⟨hvF, hnp⟩; by_cases hh : v ∈ Hi5
           . exact Or.inl ⟨⟨hvF, hnp⟩, hh⟩
           . exact Or.inr ⟨⟨hvF, hnp⟩, mem_sdiff.mp (hF2_sub_not5 hvF), hh⟩
         . rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
       rw [heq, card_union_of_disjoint (hdj_HL.mono inter_subset_right inter_subset_right)]
     have hF2d_le4 : (F2 \ prio1).card <= 4 := (card_le_card sdiff_subset).trans hF2_le4
     have hB1_eq : B1 = F2_hi := eq_of_subset_of_card_le hB1_sub (by clear hB2_c; omega)
     have hB2_eq : B2 = F2_lo := eq_of_subset_of_card_le hB2_sub (by
       have : (prio1 ∩ Lo5).card <= prio1.card := card_le_card inter_subset_left
       have hB1c : B1.card = F2_hi.card := congrArg Finset.card hB1_eq
       clear hB1_c; omega)
     intro v hvF
     by_cases hp : v ∈ prio1
     . exact mem_union_left _ hp
     . by_cases hh : v ∈ Hi5
       . exact mem_union_right _ (mem_union_left _ (hB1_eq.symm ▸ mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvF, hp⟩, hh⟩))
       . exact mem_union_right _ (mem_union_right _ (mem_union_left _ (hB2_eq.symm ▸ mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvF, hp⟩, mem_sdiff.mpr ⟨hF2_sub_not5 hvF, hh⟩⟩)))
   have hF2_sdiff_le2 : (F2 \ A_last).card <= 2 := by
     clear hB3'_c hB4_c hg4 hAlast_exact hA1o_c hA1v_c ht2_c
     have hF2_sp : (F2 \ prio1).card = F2_hi.card + F2_lo.card := by
       have heq : F2 \ prio1 = F2_hi ∪ F2_lo := by
         ext v; simp only [mem_union, mem_inter, mem_sdiff, F2_hi, F2_lo, Lo5]
         constructor
         . rintro ⟨hvF, hnp⟩; by_cases hh : v ∈ Hi5
           . exact Or.inl ⟨⟨hvF, hnp⟩, hh⟩
           . exact Or.inr ⟨⟨hvF, hnp⟩, mem_sdiff.mp (hF2_sub_not5 hvF), hh⟩
         . rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
       rw [heq, card_union_of_disjoint (hdj_HL.mono inter_subset_right inter_subset_right)]
     have hsub1 : F2 \ A_last ⊆ (F2 \ prio1) \ (B1 ∪ B2) := fun v hv => by
       have hvF := (mem_sdiff.mp hv).1; have hna := (mem_sdiff.mp hv).2
       refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvF, fun hp => hna (mem_union_left _ hp)⟩, fun h12 => ?_⟩
       rcases mem_union.mp h12 with h1 | h2
       . exact hna (mem_union_right _ (mem_union_left _ h1))
       . exact hna (mem_union_right _ (mem_union_right _ (mem_union_left _ h2)))
     have hB12_sub : B1 ∪ B2 ⊆ F2 \ prio1 :=
       union_subset (hB1_sub.trans inter_subset_left) (hB2_sub.trans inter_subset_left)
     have hdj_B12 : Disjoint B1 B2 := hdj_HL.mono (hB1_sub.trans inter_subset_right) (hB2_sub.trans inter_subset_right)
     have hle_sd : (F2 \ A_last).card <= (F2 \ prio1).card - (B1.card + B2.card) := by
       have h1 := card_le_card hsub1
       rwa [card_sdiff_of_subset hB12_sub, card_union_of_disjoint hdj_B12] at h1
     have hF2d_le4 : (F2 \ prio1).card <= 4 := (card_le_card sdiff_subset).trans hF2_le4
     have hraw_pf : 4 * prio1.card + 2 * (F2 \ prio1).card <= 20 := by
       have hsub_u : prio1 ∪ (F2 \ prio1) ⊆ act :=
         union_subset (fun v hv => (mem_filter.mp hv).1) (sdiff_subset.trans (filter_subset _ _))
       have h1 : 4 * prio1.card <= ∑ v ∈ prio1, (6 - 2 * d3 v) := by
         calc 4 * prio1.card = ∑ _v ∈ prio1, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
           _ <= ∑ v ∈ prio1, (6 - 2 * d3 v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2.1; omega
       have h2 : 2 * (F2 \ prio1).card <= ∑ v ∈ F2 \ prio1, (6 - 2 * d3 v) := by
         calc 2 * (F2 \ prio1).card = ∑ _v ∈ F2 \ prio1, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
           _ <= ∑ v ∈ F2 \ prio1, (6 - 2 * d3 v) := sum_le_sum fun v hv => by
                 have := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hv).1).1).2; omega
       have h3 := sum_le_sum_of_subset hsub_u (f := fun v => 6 - 2 * d3 v)
       rw [sum_union disjoint_sdiff_self_right] at h3; omega
     by_contra hgt; push Not at hgt
     have hB1_le : B1.card <= F2_hi.card := card_le_card hB1_sub
     have hB2_le : B2.card <= F2_lo.card := card_le_card hB2_sub
     by_cases h1 : B1.card < F2_hi.card
     . clear hB2_c; omega
     . clear hB1_c; omega
   exact ⟨A_last, hAlast_sub, hAlast_le5, hAlast_lo_le4, hAlast_exact, hF2_in_Alast, subset_union_left, hF2_sdiff_le2⟩
 let need : Fin 13 -> ℕ := fun v => if d3 v <= 2 then 6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0) else 0
 let rem : Fin 13 -> ℕ := fun v => need v - (if v ∈ A_big then 1 else 0) - (if v ∈ A_last then 1 else 0)
 let B3 := act.filter fun v => v ∉ A_last /\ 1 <= rem v /\ ¬ (v ∈ Vstar /\ v ∈ tight2)
 have hle_need : ∀ v ∈ act, (if v ∈ A_big then 1 else 0) + (if v ∈ A_last then 1 else 0) <= need v := fun v hv => by
   have hd : d3 v <= 2 := (mem_filter.mp hv).2
   dsimp only [need]; rw [if_pos hd]
   by_cases h0 : d3 v = 0
   . split_ifs <;> omega
   . by_cases h1 : d3 v = 1
     . split_ifs <;> omega
     . have h2 : d3 v = 2 := by omega
       have hnB : v ∉ A_big := fun h => by have := hAbig_d3le1 v h; omega
       rw [if_neg hnB]; split_ifs <;> omega
 have hforb4_le_d3 : ∀ v : Fin 13, (forb4 v).card <= d3 v := fun v => by
   let C6 := univ.filter fun c : Fin 6 => v ∈ S' c
   have hmap : ∀ c ∈ C6, ∃ A : ↑L3, c3 A = c /\ v ∈ A.1 := fun c hc => hS'_mem c v (mem_filter.mp hc).2
   have hC6_le : C6.card <= d3 v := card_le_card_of_injOn
     (fun c => if h : c ∈ C6 then (hmap c h).choose.1 else ∅)
     (fun c hc => by
       have hc' : c ∈ C6 := mem_coe.mp hc; dsimp only; rw [dif_pos hc']
       exact mem_coe.mpr (mem_filter.mpr ⟨(hmap c hc').choose.2, (hmap c hc').choose_spec.2⟩))
     (fun c1 h1 c2 h2 heq => by
       have h1' : c1 ∈ C6 := mem_coe.mp h1; have h2' : c2 ∈ C6 := mem_coe.mp h2
       dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
       have hAeq : (hmap c1 h1').choose = (hmap c2 h2').choose := Subtype.ext heq
       rw [← (hmap c1 h1').choose_spec.1, ← (hmap c2 h2').choose_spec.1, hAeq])
   have hinj : Function.Injective (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 6)) :=
     fun a b h => Fin.ext (congrArg (fun x : Fin 6 => x.1) h)
   have hsub : (forb4 v).image (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 6)) ⊆ C6 := fun c hc => by
     obtain ⟨c', hc', rfl⟩ := mem_image.mp hc; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc').2.2⟩
   have := (card_le_card hsub).trans hC6_le
   rwa [Finset.card_image_of_injective (forb4 v) hinj] at this
 have hfeas4 : ∀ v ∈ act, rem v + (forb4 v).card <= 4 := fun v hv => by
   have hd : d3 v <= 2 := (mem_filter.mp hv).2
   have hfb := hforb4_le_d3 v
   dsimp only [rem, need]; rw [if_pos hd]
   by_cases h0 : d3 v = 0
   . rw [if_pos (hD0_t2 v hv h0), if_pos (hD0_Abig v hv h0)]
     have hnt5 : v ∉ t5 := fun h => by have : 1 <= d3 v := card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5, h⟩⟩; omega
     rw [if_pos (hprio1_in_Alast (mem_filter.mpr ⟨hv, by omega, hnt5⟩))]; omega
   . by_cases h1 : d3 v = 1
     . by_cases ht5v : v ∈ t5
       ·
         have hvO : v ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hv, fun hV => by
           obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hV).2
           have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
           have hsub : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
             insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, ht5v⟩))
           have h2 := card_le_card hsub; rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega⟩
         have hfb0 : (forb4 v).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun c hc => by
           obtain ⟨A, hAc, hvA⟩ := hS'_mem ⟨c.1, by omega⟩ v (mem_filter.mp hc).2.2
           have hne : A.1 ≠ t5 := fun h => by
             have hEq : c3 A = 5 := (congrArg c3 (Subtype.ext h : A = ⟨t5, ht5⟩)).trans ht5_c
             have := congrArg (fun x : Fin 6 => x.1) (hAc.symm.trans hEq); dsimp only at this; omega
           have hsub : ({A.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
             insert_subset (mem_filter.mpr ⟨A.2, hvA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, ht5v⟩))
           have h2 := card_le_card hsub; rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega)
         rw [if_pos (hOA_t2 (mem_inter.mpr ⟨hvO, hv⟩)), hfb0]; omega
       . rw [if_pos (hprio1_in_Alast (mem_filter.mpr ⟨hv, by omega, ht5v⟩))]; omega
     . have h2 : d3 v = 2 := by omega
       omega
 have hsum_rem_eq : ∑ v ∈ act, rem v + A_big.card + A_last.card + tight2.card = ∑ v ∈ act, (6 - 2 * d3 v) := by
   have h1 : ∑ v ∈ act, (rem v + (if v ∈ A_big then 1 else 0) + (if v ∈ A_last then 1 else 0) + (if v ∈ tight2 then 1 else 0)) =
       ∑ v ∈ act, (6 - 2 * d3 v) := sum_congr rfl fun v hv => by
     have hd : d3 v <= 2 := (mem_filter.mp hv).2
     have hln := hle_need v hv
     dsimp only [rem, need] at hln ⊢
     rw [if_pos hd] at hln ⊢
     split_ifs at hln ⊢ <;> omega
   rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at h1
   have hAb : ∑ v ∈ act, (if v ∈ A_big then 1 else 0) = A_big.card := by
     rw [← card_filter]; congr 1; ext v; simp only [mem_filter]
     exact ⟨fun h => h.2, fun h => ⟨(mem_sdiff.mp (hAbig_sub h)).1, h⟩⟩
   have hAl : ∑ v ∈ act, (if v ∈ A_last then 1 else 0) = A_last.card := by
     rw [← card_filter]; congr 1; ext v; simp only [mem_filter]
     exact ⟨fun h => h.2, fun h => ⟨(mem_sdiff.mp (hAlast_sub h)).1, h⟩⟩
   have ht2s : ∑ v ∈ act, (if v ∈ tight2 then 1 else 0) = tight2.card := by
     rw [← card_filter]; congr 1; ext v; simp only [mem_filter]
     exact ⟨fun h => h.2, fun h => ⟨ht2_sub h, h⟩⟩
   rw [hAb, hAl, ht2s] at h1; exact h1
 have hsum_t5_le6 : ∑ v ∈ act ∩ t5, (6 - 2 * d3 v) <= 6 := by
   have ht5_sub : act ∩ t5 ⊆ t5 := inter_subset_right
   have hcard_t5 : (act ∩ t5).card <= 3 := (card_le_card ht5_sub).trans (le_of_eq (hcard3 t5 ht5))
   by_cases h1 : ∃ z ∈ act ∩ t5, d3 z <= 1
   . obtain ⟨z, hz, hzd1⟩ := h1
     have hzne_a : z ≠ xa := fun h => by
       have := (hxab_prop xa (by simp)).2.1; rw [h] at hzd1; omega
     have hzne_b : z ≠ xb := fun h => by
       have := (hxab_prop xb (by simp)).2.1; rw [h] at hzd1; omega
     have hz_d1 : d3 z = 1 := by
       have : 1 <= d3 z := card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5, (mem_inter.mp hz).2⟩⟩; omega
     have hz_O : z ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 (mem_inter.mp hz).1, fun hV => by
       obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hV).2
       have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
       have hsub : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => z ∈ b :=
         insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, (mem_inter.mp hz).2⟩))
       have h2 := card_le_card hsub; rw [card_pair hne] at h2; change 2 <= d3 z at h2; omega⟩
     have hnot_both : xa ∉ act \/ xb ∉ act := by
       by_contra hboth; push Not at hboth
       have hxa_O : xa ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hboth.1, fun hV => by
         have := (hxab_prop xa (by simp)).1 hV; have := (mem_filter.mp hboth.1).2; omega⟩
       have hxb_O : xb ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hboth.2, fun hV => by
         have := (hxab_prop xb (by simp)).1 hV; have := (mem_filter.mp hboth.2).2; omega⟩
       have hsub : ({z, xa, xb} : Finset (Fin 13)) ⊆ OutStar := by
         intro w hw; simp only [mem_insert, mem_singleton] at hw
         rcases hw with rfl | rfl | rfl <;> assumption
       have h3 : ({z, xa, xb} : Finset (Fin 13)).card = 3 := by
         rw [card_insert_of_notMem (by simp [hzne_a, hzne_b]), card_pair hxab]
       have hle := card_le_card hsub; rw [h3, hOut_c] at hle; omega
     have ht5_eq : t5 = {z, xa, xb} := by
       have hsub : ({z, xa, xb} : Finset (Fin 13)) ⊆ t5 := by
         intro w hw; simp only [mem_insert, mem_singleton] at hw
         rcases hw with rfl | rfl | rfl
         . exact (mem_inter.mp hz).2
         . exact (mem_inter.mp hxa).2
         . exact (mem_inter.mp hxb).2
       have h3 : ({z, xa, xb} : Finset (Fin 13)).card = 3 := by
         rw [card_insert_of_notMem (by simp [hzne_a, hzne_b]), card_pair hxab]
       exact (eq_of_subset_of_card_le hsub (by rw [h3, hcard3 t5 ht5])).symm
     have hcard_le2 : (act ∩ t5).card <= 2 := by
       rcases hnot_both with hna | hnb
       . have hsub : act ∩ t5 ⊆ t5.erase xa := fun w hw => mem_erase.mpr ⟨fun h => hna (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
         exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_inter.mp hxa).2, hcard3 t5 ht5])
       . have hsub : act ∩ t5 ⊆ t5.erase xb := fun w hw => mem_erase.mpr ⟨fun h => hnb (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
         exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_inter.mp hxb).2, hcard3 t5 ht5])
     rw [← add_sum_erase _ _ hz]
     have hrest : ∑ v ∈ (act ∩ t5).erase z, (6 - 2 * d3 v) <= 2 * ((act ∩ t5).erase z).card := by
       calc ∑ v ∈ (act ∩ t5).erase z, (6 - 2 * d3 v) <= ∑ _v ∈ (act ∩ t5).erase z, 2 := sum_le_sum fun v hv => by
             have hvt5 : v ∈ t5 := (mem_inter.mp (mem_erase.mp hv).2).2
             rw [ht5_eq] at hvt5; simp only [mem_insert, mem_singleton] at hvt5
             rcases hvt5 with rfl | h_a | h_b
             . exact absurd rfl (mem_erase.mp hv).1
             . rw [h_a]; have := (hxab_prop xa (mem_insert_self _ _)).2.1; omega
             . rw [h_b]; have := (hxab_prop xb (mem_insert_of_mem (mem_singleton_self _))).2.1; omega
         _ = 2 * ((act ∩ t5).erase z).card := by rw [sum_const, smul_eq_mul, mul_comm]
     rw [card_erase_of_mem hz] at hrest; omega
   . push Not at h1
     calc ∑ v ∈ act ∩ t5, (6 - 2 * d3 v) <= ∑ _v ∈ act ∩ t5, 2 := sum_le_sum fun v hv => by
           have := h1 v hv; omega
       _ = 2 * (act ∩ t5).card := by rw [sum_const, smul_eq_mul, mul_comm]
       _ <= 6 := by omega
 have ht2_2_of : 2 <= act.card -> tight2.card = 2 := fun h => ht2_c.trans (Nat.min_eq_left h)
 have hAlast_lt5_cases : A_last.card < 5 ->
     (Hi5.card = 0 /\ Lo5.card = 5 /\ A_last.card = 4) \/
     (Hi5.card + Lo5.card <= 4 /\ A_last.card = Hi5.card + Lo5.card) := fun hlt => by
   have h1 := hAlast_exact
   clear hA1o_c hA1v_c ht2_c hsum_rem_eq hsum_t5_le6
   omega
 have hA1o_pos_of : 1 <= (D1O \ S' ⟨c0.1, by omega⟩).card -> 1 <= A1o.card := fun h => by
   have := hA1o_c; clear hA1v_c ht2_c hAlast_exact; omega
 have hA1o_zero_of : A1o.card = 0 -> (D1O \ S' ⟨c0.1, by omega⟩).card = 0 := fun h => by
   have := hA1o_c; clear hA1v_c ht2_c hAlast_exact; omega
 have hA1v_pos_of : D0.card = 0 -> A1o.card = 0 -> 1 <= (D1V \ S' ⟨c0.1, by omega⟩).card -> 1 <= A1v.card := fun h1 h2 h3 => by
   have := hA1v_c; clear hA1o_c ht2_c hAlast_exact; omega
 have hA1v_zero_of : D0.card = 0 -> A1o.card = 0 -> A1v.card = 0 -> (D1V \ S' ⟨c0.1, by omega⟩).card = 0 := fun h1 h2 h3 => by
   have := hA1v_c; clear hA1o_c ht2_c hAlast_exact; omega
 have hsum_rem_le13 : ∑ v ∈ act, rem v <= 13 := by
   clear hA1o_c hA1v_c ht2_c hAlast_exact
   by_cases hA5 : A_last.card = 5
   . by_cases ha2 : 2 <= act.card
     . have := ht2_2_of ha2
       omega
     . have hraw_le : ∑ v ∈ act, (6 - 2 * d3 v) <= 6 := by
         calc ∑ v ∈ act, (6 - 2 * d3 v) <= ∑ _v ∈ act, 6 := sum_le_sum fun _ _ => by omega
           _ = 6 * act.card := by rw [sum_const, smul_eq_mul, mul_comm]
           _ <= 6 := by omega
       omega
   ·
     have hnot5_sp : (act \ t5).card = Hi5.card + Lo5.card := by
       have := card_sdiff_add_card_inter (act \ t5) Hi5
       rw [inter_eq_right.mpr (filter_subset _ _)] at this
       change Lo5.card + Hi5.card = (act \ t5).card at this; omega
     rcases hAlast_lt5_cases (by omega) with ⟨hHi0, hLo5, hAl4⟩ | ⟨hnot5_le4', hAl_eq'⟩
     ·
       have hact_ge5 : 5 <= act.card := by
         have : (act \ t5).card <= act.card := card_le_card sdiff_subset
         omega
       have ht2_2 : tight2.card = 2 := ht2_2_of (by omega)
       have ht2_t5 : tight2 ⊆ t5 := fun v hv => by
         by_contra hnt5
         have : v ∈ Hi5 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht2_sub hv, hnt5⟩, Or.inl hv⟩
         exact absurd (card_pos.mpr ⟨v, this⟩) (by omega)
       have hact_out_pos : ((act \ OutStar) \ t5).card ≠ 0 := by
         have hsub : (sOf cs0).erase v0 ⊆ (act \ OutStar) \ t5 := fun v hv => by
           have hvLo : v ∈ Lo5 := hLo5_eq5 hLo5 hv
           have hvV : v ∈ Vstar := mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_biUnion.mpr ⟨cs0, mem_univ _, (mem_erase.mp hv).2⟩⟩
           exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hvLo).1).1, fun hO => (mem_sdiff.mp hO).2 hvV⟩,
             (mem_sdiff.mp (mem_sdiff.mp hvLo).1).2⟩
         have hc2 : ((sOf cs0).erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 cs0), hcard3 _ (hsOf_mem cs0)]
         have := card_le_card hsub; omega
       have hOA2 : (OutStar ∩ act).card = 2 := (ht2_avoid ht2_t5 ht2_2).resolve_right hact_out_pos
       have hOut_act : OutStar ⊆ act := by
         have hsub : OutStar ∩ act ⊆ OutStar := inter_subset_left
         have heq : OutStar ∩ act = OutStar := eq_of_subset_of_card_le hsub (by omega)
         intro o ho; exact (mem_inter.mp (heq.symm ▸ ho)).2
       have hOut_t5 : OutStar ⊆ t5 := fun o ho => ht2_t5 (hOA_t2 (mem_inter.mpr ⟨ho, hOut_act ho⟩))
       by_cases hsum20_eq : ∑ v ∈ act, (6 - 2 * d3 v) = 20
       ·
         by_cases hO_d1 : ∃ o ∈ OutStar, d3 o = 1
         . obtain ⟨o, hoO, hod1⟩ := hO_d1
           have ho_t5 : o ∈ t5 := hOut_t5 hoO
           have ho_nSc0 : o ∉ S' ⟨c0.1, by omega⟩ := fun hmem => by
             obtain ⟨A, hAc, hoA⟩ := hS'_mem ⟨c0.1, by omega⟩ o hmem
             have hne : A.1 ≠ t5 := fun h => by
               have hEq : c3 A = 5 := (congrArg c3 (Subtype.ext h : A = ⟨t5, ht5⟩)).trans ht5_c
               have := congrArg (fun x : Fin 6 => x.1) (hAc.symm.trans hEq); dsimp only at this; omega
             have hsub : ({A.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => o ∈ b :=
               insert_subset (mem_filter.mpr ⟨A.2, hoA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, ho_t5⟩))
             have h2 := card_le_card hsub; rw [card_pair hne] at h2; change 2 <= d3 o at h2; omega
           have hp1o_1 : 1 <= A1o.card :=
             hA1o_pos_of (card_pos.mpr ⟨o, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hOut_act hoO, hod1, hoO⟩, ho_nSc0⟩⟩)
           omega
         . push Not at hO_d1
           have hOut_d2 : ∀ o ∈ OutStar, d3 o = 2 := fun o ho => by
             have hge1 : 1 <= d3 o := card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5, hOut_t5 ho⟩⟩
             have hle2 : d3 o <= 2 := (mem_filter.mp (hOut_act ho)).2
             have hne1 := hO_d1 o ho
             omega
           have hno_N3 : ∀ v : Fin 13, d3 v <= 2 -> v ∉ t5 -> ∀ b ∈ L3, v ∈ b -> Disjoint b t5 := fun v hv hnt5 b hb hvb => by
             by_contra hnd
             have hne : (b ∩ t5).Nonempty := by obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp hnd; exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
             have : v ∈ Hi5 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ v, hv⟩, hnt5⟩, Or.inr ⟨b, hb, hvb, hne⟩⟩
             exact absurd (card_pos.mpr ⟨v, this⟩) (by omega)
           have hV_eq : Vstar = (univ : Finset (Fin 5)).biUnion fun c => (sOf c).erase v0 := by
             ext v; simp only [Vstar, mem_erase, mem_biUnion, mem_univ, true_and]
             exact ⟨fun ⟨h1, c, hc⟩ => ⟨c, h1, hc⟩, fun ⟨c, h1, hc⟩ => ⟨h1, c, hc⟩⟩
           have hD1V_ge3 : 3 <= D1V.card := by
             have h1 := card_D1_Vstar_ge3_of_Out_in_S5_no_N3 L3 hcard3 hlin hL12 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hDelta
               t5 ht5 ht5_nv0 (hV_eq ▸ hOut_t5) (hV_eq ▸ hOut_d2) hno_N3 hsum20_eq
             have heq : ((univ.filter fun v : Fin 13 => d3 v = 1) ∩ Vstar) = D1V := by
               ext v; simp only [mem_inter, mem_filter, mem_univ, true_and, D1V, act]
               exact ⟨fun ⟨h1, hV⟩ => ⟨by omega, h1, hV⟩, fun ⟨_, h1, hV⟩ => ⟨h1, hV⟩⟩
             rw [← heq, hV_eq]; exact h1
           have hD1V_in_Sc0_le2 : (D1V ∩ S' ⟨c0.1, by omega⟩).card <= 2 := by
             have hsub : D1V ∩ S' ⟨c0.1, by omega⟩ ⊆ (sOf cs0).erase v0 := fun v hv => by
               have hvV : v ∈ Vstar := (mem_filter.mp (mem_inter.mp hv).1).2.2
               have hvd1 : d3 v = 1 := (mem_filter.mp (mem_inter.mp hv).1).2.1
               have hvS := (mem_inter.mp hv).2
               rw [hSc0_eq] at hvS
               rcases mem_union.mp hvS with hvs | hvab
               . exact mem_erase.mpr ⟨(mem_erase.mp hvV).1, hvs⟩
               . exfalso
                 obtain ⟨cv, _, hv_scv⟩ := mem_biUnion.mp (mem_erase.mp hvV).2
                 rcases mem_union.mp hvab with hva | hvb
                 . have hne : sOf cv ≠ t_a := fun h => hta_nv0 (h ▸ hsOf_v0 cv)
                   have hsub2 : ({sOf cv, t_a} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
                     insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hv_scv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hta, hva⟩))
                   have h2 := card_le_card hsub2; rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
                 . have hne : sOf cv ≠ t_b := fun h => htb_nv0 (h ▸ hsOf_v0 cv)
                   have hsub2 : ({sOf cv, t_b} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
                     insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hv_scv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨htb, hvb⟩))
                   have h2 := card_le_card hsub2; rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
             exact (card_le_card hsub).trans (by rw [card_erase_of_mem (hsOf_v0 cs0), hcard3 _ (hsOf_mem cs0)])
           have hD1V_free : 1 <= (D1V \ S' ⟨c0.1, by omega⟩).card := by
             have := card_sdiff_add_card_inter D1V (S' ⟨c0.1, by omega⟩); omega
           have hAbig_ge1 : 1 <= A_big.card := by
             by_cases h0 : D0.card = 0
             . by_cases h1 : A1o.card = 0
               . have := hA1v_pos_of h0 h1 hD1V_free; omega
               . omega
             . omega
           omega
       ·
         omega
     ·
       have hnot5_le4 : (act \ t5).card <= 4 := by omega
       have hAl_eq : A_last.card = (act \ t5).card := by omega
       by_cases hD0_pos : 1 <= D0.card
       ·
         have hsum_raw_split : ∑ v ∈ act, (6 - 2 * d3 v) =
             ∑ v ∈ act \ t5, (6 - 2 * d3 v) + ∑ v ∈ act ∩ t5, (6 - 2 * d3 v) := by
           rw [← sum_union (disjoint_sdiff_inter act t5), sdiff_union_inter]
         have hAbig_ge : D0.card <= A_big.card := by rw [hAbig_c_raw]; omega
         have hnot5_ub : ∑ v ∈ act \ t5, (6 - 2 * d3 v) <= 2 * D0.card + 4 * (act \ t5).card := by
           have hD0_sub : D0 ⊆ act \ t5 := fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp hv).1, fun h => by
             have : 1 <= d3 v := card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5, h⟩⟩; have := (mem_filter.mp hv).2; omega⟩
           have hsp : ∑ v ∈ act \ t5, (6 - 2 * d3 v) =
               ∑ v ∈ D0, (6 - 2 * d3 v) + ∑ v ∈ (act \ t5) \ D0, (6 - 2 * d3 v) := by
             rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hD0_sub]
           have h1 : ∑ v ∈ D0, (6 - 2 * d3 v) = 6 * D0.card := by
             calc ∑ v ∈ D0, (6 - 2 * d3 v) = ∑ _v ∈ D0, 6 := sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2; omega
               _ = 6 * D0.card := by rw [sum_const, smul_eq_mul, mul_comm]
           have h2 : ∑ v ∈ (act \ t5) \ D0, (6 - 2 * d3 v) <= 4 * ((act \ t5) \ D0).card := by
             calc ∑ v ∈ (act \ t5) \ D0, (6 - 2 * d3 v) <= ∑ _v ∈ (act \ t5) \ D0, 4 := sum_le_sum fun v hv => by
                   have hne0 : d3 v ≠ 0 := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hv).1).1, h⟩)
                   omega
               _ = 4 * ((act \ t5) \ D0).card := by rw [sum_const, smul_eq_mul, mul_comm]
           have hsc := card_sdiff_of_subset hD0_sub
           have hle_c := card_le_card hD0_sub
           omega
         have hsum_t5_d0 : ∑ v ∈ act ∩ t5, (6 - 2 * d3 v) <= 6 - 2 * D0.card := by
           by_cases h2 : D0.card = 2
           ·
             have hO_eq : D0 = OutStar := eq_of_subset_of_card_le hD0_sub_O (by omega)
             have hxa_na : xa ∉ act := fun h => by
               have hxa_O : xa ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 h, fun hV => by
                 have := (hxab_prop xa (by simp)).1 hV; have := (mem_filter.mp h).2; omega⟩
               have := (mem_filter.mp (hO_eq.symm ▸ hxa_O)).2
               have := (hxab_prop xa (by simp)).2.1; omega
             have hxb_na : xb ∉ act := fun h => by
               have hxb_O : xb ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 h, fun hV => by
                 have := (hxab_prop xb (by simp)).1 hV; have := (mem_filter.mp h).2; omega⟩
               have := (mem_filter.mp (hO_eq.symm ▸ hxb_O)).2
               have := (hxab_prop xb (by simp)).2.1; omega
             have hsub : act ∩ t5 ⊆ (t5.erase xa).erase xb := fun v hv =>
               mem_erase.mpr ⟨fun h => hxb_na (h ▸ (mem_inter.mp hv).1),
                 mem_erase.mpr ⟨fun h => hxa_na (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩⟩
             have hc1 : (act ∩ t5).card <= 1 := by
               have hle := card_le_card hsub
               rw [card_erase_of_mem (mem_erase.mpr ⟨hxab.symm, (mem_inter.mp hxb).2⟩),
                 card_erase_of_mem (mem_inter.mp hxa).2, hcard3 t5 ht5] at hle; exact hle
             have hall2 : ∀ v ∈ act ∩ t5, 2 <= d3 v := fun v hv => by
               have hvV : v ∈ Vstar := by
                 by_contra hnV
                 have hvO : v ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 (mem_inter.mp hv).1, hnV⟩
                 have := (mem_filter.mp (hO_eq.symm ▸ hvO)).2
                 have : 1 <= d3 v := card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5, (mem_inter.mp hv).2⟩⟩; omega
               obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hvV).2
               have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
               have hsub2 : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
                 insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, (mem_inter.mp hv).2⟩))
               have h2' := card_le_card hsub2; rw [card_pair hne] at h2'; exact h2'
             calc ∑ v ∈ act ∩ t5, (6 - 2 * d3 v) <= ∑ _v ∈ act ∩ t5, 2 := sum_le_sum fun v hv => by have := hall2 v hv; omega
               _ = 2 * (act ∩ t5).card := by rw [sum_const, smul_eq_mul, mul_comm]
               _ <= 6 - 2 * D0.card := by omega
           . have h1 : D0.card = 1 := by omega
             have hnot_both : xa ∉ act \/ xb ∉ act := by
               by_contra hboth; push Not at hboth
               have hxa_O : xa ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hboth.1, fun hV => by
                 have := (hxab_prop xa (by simp)).1 hV; have := (mem_filter.mp hboth.1).2; omega⟩
               have hxb_O : xb ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hboth.2, fun hV => by
                 have := (hxab_prop xb (by simp)).1 hV; have := (mem_filter.mp hboth.2).2; omega⟩
               obtain ⟨o0, ho0⟩ := card_pos.mp (by omega : 0 < D0.card)
               have ho0_O : o0 ∈ OutStar := hD0_sub_O ho0
               have hne_a : o0 ≠ xa := fun h => by
                 have := (mem_filter.mp ho0).2; have := (hxab_prop xa (by simp)).2.1; rw [h] at *; omega
               have hne_b : o0 ≠ xb := fun h => by
                 have := (mem_filter.mp ho0).2; have := (hxab_prop xb (by simp)).2.1; rw [h] at *; omega
               have hsub : ({o0, xa, xb} : Finset (Fin 13)) ⊆ OutStar := by
                 intro w hw; simp only [mem_insert, mem_singleton] at hw
                 rcases hw with rfl | rfl | rfl <;> assumption
               have h3 : ({o0, xa, xb} : Finset (Fin 13)).card = 3 := by
                 rw [card_insert_of_notMem (by simp [hne_a, hne_b]), card_pair hxab]
               have hle := card_le_card hsub; rw [h3, hOut_c] at hle; omega
             have hcard_le2 : (act ∩ t5).card <= 2 := by
               rcases hnot_both with hna | hnb
               . have hsub : act ∩ t5 ⊆ t5.erase xa := fun w hw => mem_erase.mpr ⟨fun h => hna (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
                 exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_inter.mp hxa).2, hcard3 t5 ht5])
               . have hsub : act ∩ t5 ⊆ t5.erase xb := fun w hw => mem_erase.mpr ⟨fun h => hnb (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
                 exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_inter.mp hxb).2, hcard3 t5 ht5])
             by_cases hz1 : ∃ z ∈ act ∩ t5, d3 z <= 1
             . obtain ⟨z, hz, hzd1⟩ := hz1
               have hz_d1 : d3 z = 1 := by
                 have : 1 <= d3 z := card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5, (mem_inter.mp hz).2⟩⟩; omega
               have hz_O : z ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 (mem_inter.mp hz).1, fun hV => by
                 obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hV).2
                 have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
                 have hsub2 : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => z ∈ b :=
                   insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, (mem_inter.mp hz).2⟩))
                 have h2' := card_le_card hsub2; rw [card_pair hne] at h2'; change 2 <= d3 z at h2'; omega⟩
               obtain ⟨o0, ho0⟩ := card_pos.mp (by omega : 0 < D0.card)
               have hne_z : o0 ≠ z := fun h => by have := (mem_filter.mp ho0).2; rw [h] at *; omega
               have hO_eq : OutStar = {o0, z} := (eq_of_subset_of_card_le
                 (insert_subset (hD0_sub_O ho0) (singleton_subset_iff.mpr hz_O))
                 (by rw [card_pair hne_z, hOut_c])).symm
               have hxa_na : xa ∉ act := fun h => by
                 have hxa_O : xa ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 h, fun hV => by
                   have := (hxab_prop xa (by simp)).1 hV; have := (mem_filter.mp h).2; omega⟩
                 rw [hO_eq] at hxa_O; simp only [mem_insert, mem_singleton] at hxa_O
                 rcases hxa_O with rfl | rfl
                 . have := (mem_filter.mp ho0).2; have := (hxab_prop xa (by simp)).2.1; omega
                 . have := (hxab_prop xa (by simp)).2.1; omega
               have hxb_na : xb ∉ act := fun h => by
                 have hxb_O : xb ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 h, fun hV => by
                   have := (hxab_prop xb (by simp)).1 hV; have := (mem_filter.mp h).2; omega⟩
                 rw [hO_eq] at hxb_O; simp only [mem_insert, mem_singleton] at hxb_O
                 rcases hxb_O with rfl | rfl
                 . have := (mem_filter.mp ho0).2; have := (hxab_prop xb (by simp)).2.1; omega
                 . have := (hxab_prop xb (by simp)).2.1; omega
               have hsub : act ∩ t5 ⊆ {z} := fun w hw => by
                 have hne_a : w ≠ xa := fun h => hxa_na (h ▸ (mem_inter.mp hw).1)
                 have hne_b : w ≠ xb := fun h => hxb_na (h ▸ (mem_inter.mp hw).1)
                 have hzne_a : z ≠ xa := fun h => by have := (hxab_prop xa (by simp)).2.1; rw [h] at hz_d1; omega
                 have hzne_b : z ≠ xb := fun h => by have := (hxab_prop xb (by simp)).2.1; rw [h] at hz_d1; omega
                 have ht5_eq : t5 = {z, xa, xb} := (eq_of_subset_of_card_le
                   (insert_subset (mem_inter.mp hz).2 (insert_subset (mem_inter.mp hxa).2 (singleton_subset_iff.mpr (mem_inter.mp hxb).2)))
                   (by rw [card_insert_of_notMem (by simp [hzne_a, hzne_b]), card_pair hxab, hcard3 t5 ht5])).symm
                 have hwt5 := (mem_inter.mp hw).2
                 rw [ht5_eq] at hwt5; simp only [mem_insert, mem_singleton] at hwt5
                 rcases hwt5 with rfl | hwa | hwb
                 . exact mem_singleton_self _
                 . exact absurd hwa hne_a
                 . exact absurd hwb hne_b
               have heq : act ∩ t5 = {z} := eq_of_subset_of_card_le hsub (by rw [card_singleton]; exact card_pos.mpr ⟨z, hz⟩)
               rw [heq, sum_singleton, hz_d1]; omega
             . push Not at hz1
               calc ∑ v ∈ act ∩ t5, (6 - 2 * d3 v) <= ∑ _v ∈ act ∩ t5, 2 := sum_le_sum fun v hv => by have := hz1 v hv; omega
                 _ = 2 * (act ∩ t5).card := by rw [sum_const, smul_eq_mul, mul_comm]
                 _ <= 6 - 2 * D0.card := by omega
         by_cases ha2 : 2 <= act.card
         . have : tight2.card = 2 := ht2_2_of ha2
           omega
         . have : (act \ t5).card <= 1 := (card_le_card sdiff_subset).trans (by omega)
           omega
       ·
         have hD0_0 : D0.card = 0 := by omega
         have hsum_raw_split : ∑ v ∈ act, (6 - 2 * d3 v) =
             ∑ v ∈ act \ t5, (6 - 2 * d3 v) + ∑ v ∈ act ∩ t5, (6 - 2 * d3 v) := by
           rw [← sum_union (disjoint_sdiff_inter act t5), sdiff_union_inter]
         have hnot5_ub : ∑ v ∈ act \ t5, (6 - 2 * d3 v) <= 4 * (act \ t5).card := by
           calc ∑ v ∈ act \ t5, (6 - 2 * d3 v) <= ∑ _v ∈ act \ t5, 4 := sum_le_sum fun v hv => by
                 have hne0 : d3 v ≠ 0 := fun h => by
                   have hmem : v ∈ D0 := mem_filter.mpr ⟨(mem_sdiff.mp hv).1, h⟩
                   have := card_pos.mpr ⟨v, hmem⟩; omega
                 omega
             _ = 4 * (act \ t5).card := by rw [sum_const, smul_eq_mul, mul_comm]
         by_cases hnot5_le2 : (act \ t5).card <= 2
         ·
           by_cases ha2 : 2 <= act.card
           . have : tight2.card = 2 := ht2_2_of ha2
             omega
           . have : ∑ v ∈ act, (6 - 2 * d3 v) <= 4 := by
               calc ∑ v ∈ act, (6 - 2 * d3 v) <= ∑ _v ∈ act, 4 := sum_le_sum fun v hv => by
                     have hne0 : d3 v ≠ 0 := fun h => by
                       have hmem : v ∈ D0 := mem_filter.mpr ⟨hv, h⟩
                       have := card_pos.mpr ⟨v, hmem⟩; omega
                     omega
                 _ = 4 * act.card := by rw [sum_const, smul_eq_mul, mul_comm]
                 _ <= 4 := by omega
             omega
         ·
           have ha3 : 3 <= act.card := (by omega : 3 <= (act \ t5).card).trans (card_le_card sdiff_subset)
           have ht2_2 : tight2.card = 2 := ht2_2_of (by omega)
           by_cases hAbig_pos : 1 <= A_big.card
           ·
             omega
           ·
             have hAb0 : A_big.card = 0 := by omega
             have hD1O_in : D1O ⊆ S' ⟨c0.1, by omega⟩ := by
               have hp0 : A1o.card = 0 := by omega
               have hsd0 : (D1O \ S' ⟨c0.1, by omega⟩).card = 0 := hA1o_zero_of hp0
               exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hsd0)
             have hD1V_in : D1V ⊆ S' ⟨c0.1, by omega⟩ := by
               have hp0 : A1v.card = 0 := by omega
               have hp1o0 : A1o.card = 0 := by omega
               have hsd0 : (D1V \ S' ⟨c0.1, by omega⟩).card = 0 := hA1v_zero_of hD0_0 hp1o0 hp0
               exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hsd0)
             have hD1V_le2 : D1V.card <= 2 := by
               have hsub : D1V ⊆ (sOf cs0).erase v0 := fun v hv => by
                 have hvS := hD1V_in hv
                 have hvV : v ∈ Vstar := (mem_filter.mp hv).2.2
                 have hvd1 : d3 v = 1 := (mem_filter.mp hv).2.1
                 rw [hSc0_eq] at hvS
                 rcases mem_union.mp hvS with hvs | hvab
                 . exact mem_erase.mpr ⟨(mem_erase.mp hvV).1, hvs⟩
                 . exfalso
                   obtain ⟨cv, _, hv_scv⟩ := mem_biUnion.mp (mem_erase.mp hvV).2
                   rcases mem_union.mp hvab with hva | hvb
                   . have hne : sOf cv ≠ t_a := fun h => hta_nv0 (h ▸ hsOf_v0 cv)
                     have hsub2 : ({sOf cv, t_a} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
                       insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hv_scv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hta, hva⟩))
                     have h2 := card_le_card hsub2; rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
                   . have hne : sOf cv ≠ t_b := fun h => htb_nv0 (h ▸ hsOf_v0 cv)
                     have hsub2 : ({sOf cv, t_b} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
                       insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hv_scv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨htb, hvb⟩))
                     have h2 := card_le_card hsub2; rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
               exact (card_le_card hsub).trans (by rw [card_erase_of_mem (hsOf_v0 cs0), hcard3 _ (hsOf_mem cs0)])
             have hD1O_nt5 : Disjoint D1O t5 := disjoint_left.mpr fun v hv hvt5 => by
               obtain ⟨A, hAc, hvA⟩ := hS'_mem ⟨c0.1, by omega⟩ v (hD1O_in hv)
               have hne : A.1 ≠ t5 := fun h => by
                 have hEq : c3 A = 5 := (congrArg c3 (Subtype.ext h : A = ⟨t5, ht5⟩)).trans ht5_c
                 have := congrArg (fun x : Fin 6 => x.1) (hAc.symm.trans hEq); dsimp only at this; omega
               have hsub2 : ({A.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
                 insert_subset (mem_filter.mpr ⟨A.2, hvA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hvt5⟩))
               have h2 := card_le_card hsub2; rw [card_pair hne] at h2; change 2 <= d3 v at h2; have := (mem_filter.mp hv).2.1; omega
             have hsum_t5_tight : ∑ v ∈ act ∩ t5, (6 - 2 * d3 v) <= 6 - 2 * D1O.card := by
               have hall2 : ∀ v ∈ act ∩ t5, 2 <= d3 v := fun v hv => by
                 by_contra hlt; push Not at hlt
                 have h1 : d3 v = 1 := by
                   have : 1 <= d3 v := card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5, (mem_inter.mp hv).2⟩⟩; omega
                 have hvO : v ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 (mem_inter.mp hv).1, fun hV => by
                   obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hV).2
                   have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
                   have hsub2 : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
                     insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, (mem_inter.mp hv).2⟩))
                   have h2 := card_le_card hsub2; rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega⟩
                 exact disjoint_left.mp hD1O_nt5 (mem_filter.mpr ⟨(mem_inter.mp hv).1, h1, hvO⟩) (mem_inter.mp hv).2
               have hcard_t5_le : (act ∩ t5).card <= 3 - D1O.card := by
                 have hsub_O : ({xa, xb} ∩ act : Finset (Fin 13)) ⊆ OutStar \ D1O := fun x hx => by
                   have hx_ab := (mem_inter.mp hx).1; have hx_act := (mem_inter.mp hx).2
                   have hx_O : x ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hx_act, fun hV => by
                     have := (hxab_prop x hx_ab).1 hV; have := (mem_filter.mp hx_act).2; omega⟩
                   exact mem_sdiff.mpr ⟨hx_O, fun h1 => by have := (mem_filter.mp h1).2.1; have := (hxab_prop x hx_ab).2.1; omega⟩
                 have hD1O_sub_O : D1O ⊆ OutStar := fun v hv => (mem_filter.mp hv).2.2
                 have hD1O_le2 : D1O.card <= 2 := (card_le_card hD1O_sub_O).trans (le_of_eq hOut_c)
                 have hle_ab : ({xa, xb} ∩ act : Finset (Fin 13)).card <= 2 - D1O.card :=
                   (card_le_card hsub_O).trans (by rw [card_sdiff_of_subset hD1O_sub_O, hOut_c])
                 have hsp : (act ∩ t5).card = ((act ∩ t5) ∩ {xa, xb}).card + ((act ∩ t5) \ {xa, xb}).card := by
                   have := card_sdiff_add_card_inter (act ∩ t5) {xa, xb}; omega
                 have h1 : ((act ∩ t5) ∩ {xa, xb}).card <= ({xa, xb} ∩ act : Finset (Fin 13)).card :=
                   card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp (mem_inter.mp hx).1).1⟩
                 have h2 : ((act ∩ t5) \ {xa, xb}).card <= (t5 \ {xa, xb}).card :=
                   card_le_card fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2, (mem_sdiff.mp hx).2⟩
                 have h3 : (t5 \ {xa, xb}).card = 1 := by
                   rw [card_sdiff_of_subset (insert_subset (mem_inter.mp hxa).2 (singleton_subset_iff.mpr (mem_inter.mp hxb).2)),
                     card_pair hxab, hcard3 t5 ht5]
                 omega
               calc ∑ v ∈ act ∩ t5, (6 - 2 * d3 v) <= ∑ _v ∈ act ∩ t5, 2 := sum_le_sum fun v hv => by have := hall2 v hv; omega
                 _ = 2 * (act ∩ t5).card := by rw [sum_const, smul_eq_mul, mul_comm]
                 _ <= 6 - 2 * D1O.card := by omega
             have hsum_not5_tight : ∑ v ∈ act \ t5, (6 - 2 * d3 v) <= 2 * (act \ t5).card + 2 * (D1V.card + D1O.card) := by
               have hD1_sub : D1V ∪ D1O ⊆ act \ t5 := union_subset
                 (fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp hv).1, fun hvt5 => by
                   obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp (mem_filter.mp hv).2.2).2
                   have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
                   have hsub2 : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
                     insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hvt5⟩))
                   have h2 := card_le_card hsub2; rw [card_pair hne] at h2; change 2 <= d3 v at h2; have := (mem_filter.mp hv).2.1; omega⟩)
                 (fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp hv).1, disjoint_left.mp hD1O_nt5 hv⟩)
               have hsp : ∑ v ∈ act \ t5, (6 - 2 * d3 v) =
                   ∑ v ∈ D1V ∪ D1O, (6 - 2 * d3 v) + ∑ v ∈ (act \ t5) \ (D1V ∪ D1O), (6 - 2 * d3 v) := by
                 rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hD1_sub]
               have h1 : ∑ v ∈ D1V ∪ D1O, (6 - 2 * d3 v) = 4 * (D1V ∪ D1O).card := by
                 calc ∑ v ∈ D1V ∪ D1O, (6 - 2 * d3 v) = ∑ _v ∈ D1V ∪ D1O, 4 := sum_congr rfl fun v hv => by
                       rcases mem_union.mp hv with h | h <;> (have := (mem_filter.mp h).2.1; omega)
                   _ = 4 * (D1V ∪ D1O).card := by rw [sum_const, smul_eq_mul, mul_comm]
               have h2 : ∑ v ∈ (act \ t5) \ (D1V ∪ D1O), (6 - 2 * d3 v) <= 2 * ((act \ t5) \ (D1V ∪ D1O)).card := by
                 calc ∑ v ∈ (act \ t5) \ (D1V ∪ D1O), (6 - 2 * d3 v) <= ∑ _v ∈ (act \ t5) \ (D1V ∪ D1O), 2 :=
                       sum_le_sum fun v hv => by
                         have hv_act := (mem_sdiff.mp (mem_sdiff.mp hv).1).1
                         have hne0 : d3 v ≠ 0 := fun h => by
                           have hmem : v ∈ D0 := mem_filter.mpr ⟨hv_act, h⟩
                           have := card_pos.mpr ⟨v, hmem⟩; omega
                         have hne1 : d3 v ≠ 1 := fun h => (mem_sdiff.mp hv).2 (by
                           by_cases hvV : v ∈ Vstar
                           . exact mem_union_left _ (mem_filter.mpr ⟨hv_act, h, hvV⟩)
                           . exact mem_union_right _ (mem_filter.mpr ⟨hv_act, h, mem_sdiff.mpr ⟨hact_sub_U12 hv_act, hvV⟩⟩))
                         omega
                   _ = 2 * ((act \ t5) \ (D1V ∪ D1O)).card := by rw [sum_const, smul_eq_mul, mul_comm]
               have hsc := card_sdiff_of_subset hD1_sub
               have hle_c := card_le_card hD1_sub
               have hdj_VO : Disjoint D1V D1O := disjoint_left.mpr fun v hV hO =>
                 (mem_sdiff.mp (mem_filter.mp hO).2.2).2 (mem_filter.mp hV).2.2
               rw [card_union_of_disjoint hdj_VO] at h1 hsc hle_c
               omega
             omega
 have hB3_r1_le2 : (B3.filter fun v => rem v = 1).card <= 2 := by
   have hsub : B3.filter (fun v => rem v = 1) ⊆ OutStar := fun v hv => by
     have hvB := (mem_filter.mp hv).1
     have hrem1 := (mem_filter.mp hv).2
     have hv_act := (mem_filter.mp hvB).1
     have hvnAl := (mem_filter.mp hvB).2.1
     have hnVt2 := (mem_filter.mp hvB).2.2.2
     have hvd : d3 v <= 2 := (mem_filter.mp hv_act).2
     refine mem_sdiff.mpr ⟨hact_sub_U12 hv_act, fun hvV => ?_⟩
     have hvnt2 : v ∉ tight2 := fun h => hnVt2 ⟨hvV, h⟩
     by_cases hd2 : d3 v = 2
     . have hvnAb : v ∉ A_big := fun h => by have := hAbig_d3le1 v h; omega
       dsimp only [rem, need] at hrem1
       rw [if_pos hvd, if_neg hvnt2, if_neg hvnAb, if_neg hvnAl] at hrem1; omega
     . have hnt5 : v ∉ t5 := fun hvt5 => by
         obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hvV).2
         have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
         have hsub2 : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
           insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hvt5⟩))
         have h2 := card_le_card hsub2; rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
       exact hvnAl (hprio1_in_Alast (mem_filter.mpr ⟨hv_act, by omega, hnt5⟩))
   exact (card_le_card hsub).trans (le_of_eq hOut_c)
 have hB3_sum_le8 : ∑ v ∈ B3, rem v <= 8 := by
   clear hA1o_c hA1v_c ht2_c hAlast_exact
   have hB3_sub : B3 ⊆ act \ A_last := fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
   have hB3_split : ∑ v ∈ B3, rem v = ∑ v ∈ B3 \ t5, rem v + ∑ v ∈ B3 ∩ t5, rem v := by
     rw [← sum_union (disjoint_sdiff_inter B3 t5), sdiff_union_inter]
   have hB3_nt5_le2 : ∀ v ∈ B3 \ t5, rem v <= 2 := fun v hv => by
     have hvB := (mem_sdiff.mp hv).1
     have hnt5 := (mem_sdiff.mp hv).2
     have hv_act := (mem_filter.mp hvB).1
     have hvnAl := (mem_filter.mp hvB).2.1
     have hd2 : d3 v = 2 := by
       by_contra hne
       have : d3 v <= 1 := by have := (mem_filter.mp hv_act).2; omega
       exact hvnAl (hprio1_in_Alast (mem_filter.mpr ⟨hv_act, this, hnt5⟩))
     dsimp only [rem, need]; rw [if_pos (by omega : d3 v <= 2), hd2]; omega
   have hB3_t5_sum_le4 : ∑ v ∈ B3 ∩ t5, rem v <= 4 := by
     have hsub : B3 ∩ t5 ⊆ act ∩ t5 := inter_subset_inter_right (filter_subset _ _)
     have hle_raw : ∑ v ∈ B3 ∩ t5, rem v <= ∑ v ∈ act ∩ t5, (6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0)) := by
       calc ∑ v ∈ B3 ∩ t5, rem v <= ∑ v ∈ B3 ∩ t5, (6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0)) :=
             sum_le_sum fun v hv => by
               have hd := (mem_filter.mp (mem_inter.mp (hsub hv)).1).2
               dsimp only [rem, need]; rw [if_pos hd]; omega
         _ <= ∑ v ∈ act ∩ t5, (6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0)) := sum_le_sum_of_subset hsub
     have htight_t5 : ∑ v ∈ act ∩ t5, (6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0)) <= 4 := by
       have hsp : ∑ v ∈ act ∩ t5, (6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0)) =
           ∑ v ∈ (act ∩ t5) ∩ {xa, xb}, (6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0)) +
           ∑ v ∈ (act ∩ t5) \ {xa, xb}, (6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0)) := by
         rw [← sum_union (disjoint_sdiff_inter (act ∩ t5) {xa, xb}).symm, union_comm, sdiff_union_inter]
       have hab_term : ∀ x ∈ (act ∩ t5) ∩ {xa, xb}, 6 - 2 * d3 x - (if x ∈ tight2 then 1 else 0) = 1 := fun x hx => by
         have hx_act := (mem_inter.mp (mem_inter.mp hx).1).1
         have hx_ab := (mem_inter.mp hx).2
         have hd2 : d3 x = 2 := by have := (mem_filter.mp hx_act).2; have := (hxab_prop x hx_ab).2.1; omega
         have hxO : x ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hx_act, fun hV => by
           have := (hxab_prop x hx_ab).1 hV; omega⟩
         rw [if_pos (hOA_t2 (mem_inter.mpr ⟨hxO, hx_act⟩)), hd2]
       have hab_sum : ∑ x ∈ (act ∩ t5) ∩ {xa, xb}, (6 - 2 * d3 x - (if x ∈ tight2 then 1 else 0)) =
           ((act ∩ t5) ∩ {xa, xb}).card := by
         rw [sum_congr rfl hab_term, sum_const, smul_eq_mul, mul_one]
       have hrem_c : ((act ∩ t5) \ {xa, xb}).card <= 1 := by
         have hsub2 : (act ∩ t5) \ {xa, xb} ⊆ t5 \ {xa, xb} := fun x hx =>
           mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2, (mem_sdiff.mp hx).2⟩
         exact (card_le_card hsub2).trans (by
           rw [card_sdiff_of_subset (insert_subset (mem_inter.mp hxa).2 (singleton_subset_iff.mpr (mem_inter.mp hxb).2)),
             card_pair hxab, hcard3 t5 ht5])
       by_cases hrem0 : ((act ∩ t5) \ {xa, xb}).card = 0
       . rw [card_eq_zero.mp hrem0, sum_empty, add_zero] at hsp
         have : ((act ∩ t5) ∩ {xa, xb}).card <= 2 := (card_le_card inter_subset_right).trans (by rw [card_pair hxab])
         omega
       . obtain ⟨z, hz_eq⟩ := card_eq_one.mp (by omega : ((act ∩ t5) \ {xa, xb}).card = 1)
         have hz_mem : z ∈ (act ∩ t5) \ {xa, xb} := hz_eq ▸ mem_singleton_self z
         have hz_act : z ∈ act := (mem_inter.mp (mem_sdiff.mp hz_mem).1).1
         have hz_t5 : z ∈ t5 := (mem_inter.mp (mem_sdiff.mp hz_mem).1).2
         rw [hz_eq, sum_singleton, hab_sum] at hsp
         by_cases hzd1 : d3 z <= 1
         . have hz_d1 : d3 z = 1 := by
             have : 1 <= d3 z := card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5, hz_t5⟩⟩; omega
           have hzO : z ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hz_act, fun hV => by
             obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hV).2
             have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
             have hsub2 : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => z ∈ b :=
               insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hz_t5⟩))
             have h2 := card_le_card hsub2; rw [card_pair hne] at h2; change 2 <= d3 z at h2; omega⟩
           have hab_le1 : ((act ∩ t5) ∩ {xa, xb}).card <= 1 := by
             have hsub2 : (act ∩ t5) ∩ {xa, xb} ⊆ OutStar.erase z := fun x hx => by
               have hx_act := (mem_inter.mp (mem_inter.mp hx).1).1
               have hx_ab := (mem_inter.mp hx).2
               have hxO : x ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hx_act, fun hV => by
                 have := (hxab_prop x hx_ab).1 hV; have := (mem_filter.mp hx_act).2; omega⟩
               have hne : x ≠ z := fun h => (mem_sdiff.mp hz_mem).2 (h ▸ hx_ab)
               exact mem_erase.mpr ⟨hne, hxO⟩
             exact (card_le_card hsub2).trans (by rw [card_erase_of_mem hzO, hOut_c])
           rw [if_pos (hOA_t2 (mem_inter.mpr ⟨hzO, hz_act⟩)), hz_d1] at hsp; omega
         . have hzd2 : d3 z = 2 := by have := (mem_filter.mp hz_act).2; omega
           have hab_le2 : ((act ∩ t5) ∩ {xa, xb}).card <= 2 := (card_le_card inter_subset_right).trans (by rw [card_pair hxab])
           rw [hzd2] at hsp; omega
     exact hle_raw.trans htight_t5
   by_cases hA5 : A_last.card = 5
   ·
     have hB3_le4 : B3.card <= 4 := by
       have hle := card_le_card hB3_sub
       rw [card_sdiff_of_subset (hAlast_sub.trans sdiff_subset), hA5] at hle; omega
     by_cases hrem3 : ∃ z ∈ B3 ∩ t5, 3 <= rem z
     . obtain ⟨z, hz, hrz3⟩ := hrem3
       have hz_act := (mem_filter.mp (mem_inter.mp hz).1).1
       have hz_t5 := (mem_inter.mp hz).2
       have hz_d1 : d3 z = 1 := by
         have h1 : 1 <= d3 z := card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5, hz_t5⟩⟩
         have hd := (mem_filter.mp hz_act).2
         dsimp only [rem, need] at hrz3; rw [if_pos hd] at hrz3; omega
       have hzO : z ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hz_act, fun hV => by
         obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hV).2
         have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
         have hsub2 : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => z ∈ b :=
           insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hz_t5⟩))
         have h2 := card_le_card hsub2; rw [card_pair hne] at h2; change 2 <= d3 z at h2; omega⟩
       have hz_nAb : z ∉ A_big := fun h => by
         dsimp only [rem, need] at hrz3
         rw [if_pos (by omega : d3 z <= 2), hz_d1, if_pos (hOA_t2 (mem_inter.mpr ⟨hzO, hz_act⟩)), if_pos h] at hrz3; omega
       have hz_nSc0 : z ∉ S' ⟨c0.1, by omega⟩ := fun hmem => by
         obtain ⟨A, hAc, hzA⟩ := hS'_mem ⟨c0.1, by omega⟩ z hmem
         have hne : A.1 ≠ t5 := fun h => by
           have hEq : c3 A = 5 := (congrArg c3 (Subtype.ext h : A = ⟨t5, ht5⟩)).trans ht5_c
           have := congrArg (fun x : Fin 6 => x.1) (hAc.symm.trans hEq); dsimp only at this; omega
         have hsub2 : ({A.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => z ∈ b :=
           insert_subset (mem_filter.mpr ⟨A.2, hzA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hz_t5⟩))
         have h2 := card_le_card hsub2; rw [card_pair hne] at h2; change 2 <= d3 z at h2; omega
       have hp1o1 : A1o.card = 1 := by
         have := hA1o_pos_of (card_pos.mpr ⟨z, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hz_act, hz_d1, hzO⟩, hz_nSc0⟩⟩)
         omega
       obtain ⟨o2, ho2⟩ := card_pos.mp (by omega : 0 < A1o.card)
       have ho2_ne : o2 ≠ z := fun h => hz_nAb (mem_union_right _ (mem_union_left _ (h ▸ ho2)))
       have ho2_act : o2 ∈ act := (mem_filter.mp (mem_sdiff.mp (hA1o_sub ho2)).1).1
       have ho2_d1 : d3 o2 = 1 := (mem_filter.mp (mem_sdiff.mp (hA1o_sub ho2)).1).2.1
       have hact_le8 : act.card <= 8 := by
         have hsub2 : ({z, o2} : Finset (Fin 13)) ⊆ act := insert_subset hz_act (singleton_subset_iff.mpr ho2_act)
         have hsp : ∑ v ∈ act, (6 - 2 * d3 v) =
             ∑ v ∈ ({z, o2} : Finset (Fin 13)), (6 - 2 * d3 v) + ∑ v ∈ act \ {z, o2}, (6 - 2 * d3 v) := by
           rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub2]
         have h1 : ∑ v ∈ ({z, o2} : Finset (Fin 13)), (6 - 2 * d3 v) = 8 := by
           rw [sum_pair ho2_ne.symm, hz_d1, ho2_d1]
         have h2 : 2 * (act \ {z, o2}).card <= ∑ v ∈ act \ {z, o2}, (6 - 2 * d3 v) := by
           calc 2 * (act \ {z, o2}).card = ∑ _v ∈ act \ {z, o2}, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
             _ <= ∑ v ∈ act \ {z, o2}, (6 - 2 * d3 v) := sum_le_sum fun v hv => by
                 have := (mem_filter.mp (mem_sdiff.mp hv).1).2; omega
         have hsc := card_sdiff_of_subset hsub2
         rw [card_pair ho2_ne.symm] at hsc
         have := card_le_card hsub2; rw [card_pair ho2_ne.symm] at this
         omega
       have hB3_le3 : B3.card <= 3 := by
         have hle := card_le_card hB3_sub
         rw [card_sdiff_of_subset (hAlast_sub.trans sdiff_subset), hA5] at hle; omega
       rw [← add_sum_erase _ _ (mem_inter.mp hz).1]
       have hrz_le3 : rem z <= 3 := by
         dsimp only [rem, need]; rw [if_pos (by omega : d3 z <= 2), hz_d1, if_pos (hOA_t2 (mem_inter.mpr ⟨hzO, hz_act⟩))]; omega
       have hrest_le : ∑ v ∈ B3.erase z, rem v <= 2 * (B3.erase z).card := by
         calc ∑ v ∈ B3.erase z, rem v <= ∑ _v ∈ B3.erase z, 2 := sum_le_sum fun v hv => by
               have hvB := (mem_erase.mp hv).2
               by_cases hvt5 : v ∈ t5
               . have hv_act := (mem_filter.mp hvB).1
                 have hne_z : v ≠ z := (mem_erase.mp hv).1
                 have hO_eq : OutStar = {z, o2} := (eq_of_subset_of_card_le
                   (insert_subset hzO (singleton_subset_iff.mpr (mem_filter.mp (mem_sdiff.mp (hA1o_sub ho2)).1).2.2))
                   (by rw [card_pair ho2_ne.symm, hOut_c])).symm
                 have hvV : v ∈ Vstar := by
                   by_contra hnV
                   have hvO : v ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hv_act, hnV⟩
                   rw [hO_eq] at hvO; simp only [mem_insert, mem_singleton] at hvO
                   rcases hvO with rfl | hv_o2
                   . exact hne_z rfl
                   . rw [hv_o2] at hvB
                     exact (mem_filter.mp hvB).2.1 (hprio1_in_Alast (mem_filter.mpr ⟨ho2_act, by omega, fun ht => by
                       have hne_a : o2 ≠ xa := fun h => by have := (hxab_prop xa (by simp)).2.1; rw [h] at ho2_d1; omega
                       have hne_b : o2 ≠ xb := fun h => by have := (hxab_prop xb (by simp)).2.1; rw [h] at ho2_d1; omega
                       have hzne_a : z ≠ xa := fun h => by have := (hxab_prop xa (by simp)).2.1; rw [h] at hz_d1; omega
                       have hzne_b : z ≠ xb := fun h => by have := (hxab_prop xb (by simp)).2.1; rw [h] at hz_d1; omega
                       have hsub4 : ({z, o2, xa, xb} : Finset (Fin 13)) ⊆ t5 := by
                         intro w hw; simp only [mem_insert, mem_singleton] at hw
                         rcases hw with rfl | rfl | rfl | rfl
                         . exact hz_t5
                         . exact ht
                         . exact (mem_inter.mp hxa).2
                         . exact (mem_inter.mp hxb).2
                       have h4 : ({z, o2, xa, xb} : Finset (Fin 13)).card = 4 := by
                         rw [card_insert_of_notMem (by simp [ho2_ne.symm, hzne_a, hzne_b]),
                           card_insert_of_notMem (by simp [hne_a, hne_b]), card_pair hxab]
                       have hle := card_le_card hsub4; rw [h4, hcard3 t5 ht5] at hle; omega⟩))
                 have hvd2 : d3 v = 2 := by
                   obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hvV).2
                   have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
                   have hsub2 : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
                     insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hvt5⟩))
                   have h2 := card_le_card hsub2; rw [card_pair hne] at h2; change 2 <= d3 v at h2
                   have := (mem_filter.mp hv_act).2; omega
                 dsimp only [rem, need]; rw [if_pos (by omega : d3 v <= 2), hvd2]; omega
               . exact hB3_nt5_le2 v (mem_sdiff.mpr ⟨hvB, hvt5⟩)
           _ = 2 * (B3.erase z).card := by rw [sum_const, smul_eq_mul, mul_comm]
       rw [card_erase_of_mem (mem_inter.mp hz).1] at hrest_le; omega
     . push Not at hrem3
       have hall_le2 : ∀ v ∈ B3, rem v <= 2 := fun v hv => by
         by_cases hvt5 : v ∈ t5
         . have := hrem3 v (mem_inter.mpr ⟨hv, hvt5⟩); omega
         . exact hB3_nt5_le2 v (mem_sdiff.mpr ⟨hv, hvt5⟩)
       calc ∑ v ∈ B3, rem v <= ∑ _v ∈ B3, 2 := sum_le_sum hall_le2
         _ = 2 * B3.card := by rw [sum_const, smul_eq_mul, mul_comm]
         _ <= 8 := by omega
   ·
     have hnot5_sp : (act \ t5).card = Hi5.card + Lo5.card := by
       have := card_sdiff_add_card_inter (act \ t5) Hi5
       rw [inter_eq_right.mpr (filter_subset _ _)] at this
       change Lo5.card + Hi5.card = (act \ t5).card at this; omega
     have hB3_nt5_le1 : (B3 \ t5).card <= 1 := by
       have hsub : B3 \ t5 ⊆ (act \ t5) \ A_last := fun v hv =>
         mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩,
           (mem_filter.mp (mem_sdiff.mp hv).1).2.1⟩
       have hle := card_le_card hsub
       rw [card_sdiff_of_subset hAlast_sub] at hle
       rcases hAlast_lt5_cases (by omega) with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
     have h1 : ∑ v ∈ B3 \ t5, rem v <= 2 := by
       calc ∑ v ∈ B3 \ t5, rem v <= ∑ _v ∈ B3 \ t5, 2 := sum_le_sum hB3_nt5_le2
         _ = 2 * (B3 \ t5).card := by rw [sum_const, smul_eq_mul, mul_comm]
         _ <= 2 := by omega
     omega
 have hAlast_5_or : A_last.card = 5 \/ (act \ t5).card <= A_last.card + 1 := by
   by_cases h5 : A_last.card = 5
   . exact Or.inl h5
   . right
     have hnot5_sp : (act \ t5).card = Hi5.card + Lo5.card := by
       have := card_sdiff_add_card_inter (act \ t5) Hi5
       rw [inter_eq_right.mpr (filter_subset _ _)] at this
       change Lo5.card + Hi5.card = (act \ t5).card at this; omega
     rcases hAlast_lt5_cases (by omega) with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
 refine ⟨tight2, A_big, A_last, ht2_sub, ht2_c, hOA_t2, hD0_t2, hAbig_sub, hAbig_le3,
   hAbig_d1o, ?_, hAbig_d3le1, hD0_Abig, ?_, hAlast_sub, hAlast_le5, ?_, ?_,
   hle_need, hfeas4, hsum_rem_le13, hB3_sum_le8, hB3_r1_le2, hF2_in_Alast, hF2_sdiff_le2, hAlast_5_or⟩
 . have hsub : A_big.filter (fun v => d3 v = 1) ⊆ A1o ∪ A1v := fun v hv => by
     rcases mem_union.mp (mem_filter.mp hv).1 with h0 | h12
     . exfalso; have := (mem_filter.mp h0).2; have := (mem_filter.mp hv).2; omega
     . exact h12
   calc (A_big.filter fun v => d3 v = 1).card <= (A1o ∪ A1v).card := card_le_card hsub
     _ = A1o.card + A1v.card := card_union_of_disjoint hdj_1o_1v
     _ <= min 2 (3 - D0.card) := by clear hA1o_c hA1v_c ht2_c hAlast_exact; omega
 . rw [hAbig_c_raw, hA1v_c, hA1o_c]
 ·
   have hsub : A_last.filter (fun v => v ∉ tight2 /\ ∀ b ∈ L3, v ∈ b -> Disjoint b t5) ⊆ A_last ∩ Lo5 := fun v hv => by
     have hvA := (mem_filter.mp hv).1
     have hvnt2 := (mem_filter.mp hv).2.1
     have hdj := (mem_filter.mp hv).2.2
     refine mem_inter.mpr ⟨hvA, mem_sdiff.mpr ⟨hAlast_sub hvA, fun hHi => ?_⟩⟩
     rcases (mem_filter.mp hHi).2 with ht2 | ⟨b, hb, hvb, hne⟩
     . exact hvnt2 ht2
     . obtain ⟨x, hx⟩ := hne
       exact disjoint_left.mp (hdj b hb hvb) (mem_inter.mp hx).1 (mem_inter.mp hx).2
   exact (card_le_card hsub).trans hAlast_lo_le4
 . intro v hv hd1
   exact hprio1_in_Alast (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hd1, (mem_sdiff.mp hv).2⟩)

set_option maxHeartbeats 800000 in
lemma no_3bad_vstar (L3 : Finset (Finset (Fin 13)))
   (hcard3 : ∀ b ∈ L3, b.card = 3)
   (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b -> (a ∩ b).card <= 1)
   (v0 : Fin 13) (sOf : Fin 5 -> (Finset (Fin 13)))
   (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
   (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
   (c3 : ↑L3 -> Fin 6) (hc3 : ∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B)
   (S' : Fin 6 -> Finset (Fin 13))
   (hS'_cov : ∀ A : ↑L3, A.1 ⊆ S' (c3 A))
   (hS'_mem : ∀ c : Fin 6, ∀ v ∈ S' c, ∃ A : ↑L3, c3 A = c /\ v ∈ A.1)
   (hv0_n5 : v0 ∉ S' 5)
   (c1 c2 : Fin 5) (h12 : c1 ≠ c2)
   (hS1_6 : (S' ⟨c1.1, by omega⟩).card = 6)
   (hS2_6 : (S' ⟨c2.1, by omega⟩).card = 6)
   (hinter3 : ((S' ⟨c1.1, by omega⟩ ∩ S' ⟨c2.1, by omega⟩).erase v0).card <= 3)
   (K : Finset (Fin 13)) (hK3 : K.card = 3)
   (hK_V : ∀ v ∈ K, v ∈ (univ.biUnion sOf).erase v0)
   (hK_d2 : ∀ v ∈ K, (L3.filter fun b => v ∈ b).card = 2)
   (hK_disj1 : Disjoint K (S' ⟨c1.1, by omega⟩))
   (hK_disj2 : Disjoint K (S' ⟨c2.1, by omega⟩))
   (hK_bad1 : ∀ v ∈ K, ((univ.filter fun w : Fin 13 => w ≠ v /\ ∃ b ∈ L3, v ∈ b /\ w ∈ b) ∩ S' ⟨c1.1, by omega⟩).card <= 1)
   (hK_bad2 : ∀ v ∈ K, ((univ.filter fun w : Fin 13 => w ≠ v /\ ∃ b ∈ L3, v ∈ b /\ w ∈ b) ∩ S' ⟨c2.1, by omega⟩).card <= 1)
   (c : Fin 5) (hSc6 : (S' ⟨c.1, by omega⟩).card <= 6) :
   ¬ K ⊆ S' ⟨c.1, by omega⟩ := by
 let S1 := S' ⟨c1.1, by omega⟩
 let S2 := S' ⟨c2.1, by omega⟩
 let Sc := S' ⟨c.1, by omega⟩
 let d3 : Fin 13 -> ℕ := fun v => (L3.filter fun b => v ∈ b).card
 let N3 : Fin 13 -> Finset (Fin 13) := fun v => univ.filter fun w => w ≠ v /\ ∃ b ∈ L3, v ∈ b /\ w ∈ b
 have hstar_lt5 : ∀ cs : Fin 5, (c3 ⟨sOf cs, hsOf_mem cs⟩).1 < 5 := fun cs => by
   by_contra hge; push Not at hge
   exact hv0_n5 ((Fin.ext (by omega) : c3 ⟨sOf cs, hsOf_mem cs⟩ = 5) ▸ hS'_cov ⟨sOf cs, hsOf_mem cs⟩ (hsOf_v0 cs))
 have hstar_inj : Function.Injective (fun cs : Fin 5 => (⟨(c3 ⟨sOf cs, hsOf_mem cs⟩).1, hstar_lt5 cs⟩ : Fin 5)) := by
   intro a b heq; by_contra hne
   have hneA : (⟨sOf a, hsOf_mem a⟩ : ↑L3) ≠ ⟨sOf b, hsOf_mem b⟩ := fun h => hne (hsOf_inj (congrArg Subtype.val h))
   exact hc3 _ _ hneA ⟨v0, mem_inter.mpr ⟨hsOf_v0 a, hsOf_v0 b⟩⟩ (Fin.ext (congrArg (fun x : Fin 5 => x.1) heq))
 have hstar_surj := Finite.injective_iff_surjective.mp hstar_inj
 have hv0_in5 : ∀ d : Fin 5, v0 ∈ S' ⟨d.1, by omega⟩ := fun d => by
   obtain ⟨cs, hcs⟩ := hstar_surj d
   have hcs_eq : c3 ⟨sOf cs, hsOf_mem cs⟩ = ⟨d.1, by omega⟩ := Fin.ext (congrArg (fun x : Fin 5 => x.1) hcs)
   exact hcs_eq ▸ hS'_cov ⟨sOf cs, hsOf_mem cs⟩ (hsOf_v0 cs)
 have hv0_S1 : v0 ∈ S1 := hv0_in5 c1
 have hv0_S2 : v0 ∈ S2 := hv0_in5 c2
 let W := (univ.erase v0) \ (S1 ∪ S2)
 have hW_le5 : W.card <= 5 := by
   have hU_c : ((S1 ∪ S2).erase v0).card ≥ 7 := by
     have hsp := card_union_add_card_inter (S1.erase v0) (S2.erase v0)
     have heq1 : S1.erase v0 ∪ S2.erase v0 = (S1 ∪ S2).erase v0 := by ext x; simp [and_or_left]
     have heq2 : S1.erase v0 ∩ S2.erase v0 = (S1 ∩ S2).erase v0 := by
       ext x; simp only [mem_inter, mem_erase]
       exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩⟩
     rw [heq1, heq2, card_erase_of_mem hv0_S1, card_erase_of_mem hv0_S2, hS1_6, hS2_6] at hsp
     change ((S1 ∩ S2).erase v0).card <= 3 at hinter3; omega
   have hsub : (S1 ∪ S2).erase v0 ⊆ univ.erase v0 := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
   have hW_eq : W = (univ.erase v0) \ ((S1 ∪ S2).erase v0) := by
     ext x; simp only [W, mem_sdiff, mem_erase, mem_univ, and_true]
     constructor
     . rintro ⟨hx, hnu⟩; exact ⟨hx, fun h => hnu h.2⟩
     . rintro ⟨hx, hnu⟩; exact ⟨hx, fun h => hnu ⟨hx, h⟩⟩
   rw [hW_eq, card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
   omega
 have hK_N3_W : ∀ v ∈ K, ∀ w ∈ N3 v, w ≠ v0 -> w ∈ W := fun v hv w hw hne0 => by
   have hv_V := hK_V v hv
   obtain ⟨cv, _, hv_scv⟩ := mem_biUnion.mp (mem_erase.mp hv_V).2
   have hvne0 : v ≠ v0 := (mem_erase.mp hv_V).1
   have hv0_N3 : v0 ∈ N3 v := mem_filter.mpr ⟨mem_univ _, hvne0.symm, sOf cv, hsOf_mem cv, hv_scv, hsOf_v0 cv⟩
   refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne0, mem_univ w⟩, fun h12' => ?_⟩
   rcases mem_union.mp h12' with hw1 | hw2
   . have hsub : ({v0, w} : Finset (Fin 13)) ⊆ N3 v ∩ S1 :=
       insert_subset (mem_inter.mpr ⟨hv0_N3, hv0_S1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw, hw1⟩))
     have h2 := card_le_card hsub; rw [card_pair hne0.symm] at h2
     have := hK_bad1 v hv; change (N3 v ∩ S1).card <= 1 at this; omega
   . have hsub : ({v0, w} : Finset (Fin 13)) ⊆ N3 v ∩ S2 :=
       insert_subset (mem_inter.mpr ⟨hv0_N3, hv0_S2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw, hw2⟩))
     have h2 := card_le_card hsub; rw [card_pair hne0.symm] at h2
     have := hK_bad2 v hv; change (N3 v ∩ S2).card <= 1 at this; omega
 have hK_sub_W : K ⊆ W := fun v hv =>
   mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (hK_V v hv)).1, mem_univ v⟩, fun h12' => by
     rcases mem_union.mp h12' with h1 | h2
     . exact disjoint_left.mp hK_disj1 hv h1
     . exact disjoint_left.mp hK_disj2 hv h2⟩
 have hK_decomp : ∀ v ∈ K, ∃ (cv : Fin 5) (pv : Fin 13) (bv : (Finset (Fin 13))),
     sOf cv = {v0, v, pv} /\ pv ∈ W /\ pv ≠ v /\ pv ∉ bv /\
     bv ∈ L3 /\ v0 ∉ bv /\ v ∈ bv /\ bv ⊆ W /\
     (∀ b ∈ L3, v ∈ b -> b = sOf cv \/ b = bv) := fun v hv => by
   have hv_V := hK_V v hv
   have hvne0 : v ≠ v0 := (mem_erase.mp hv_V).1
   obtain ⟨cv, _, hv_scv⟩ := mem_biUnion.mp (mem_erase.mp hv_V).2
   have hsp_c : (((sOf cv).erase v0).erase v).card = 1 := by
     rw [card_erase_of_mem (mem_erase.mpr ⟨hvne0, hv_scv⟩), card_erase_of_mem (hsOf_v0 cv), hcard3 _ (hsOf_mem cv)]
   obtain ⟨pv, hpv_eq⟩ := card_eq_one.mp hsp_c
   have hpv_mem : pv ∈ ((sOf cv).erase v0).erase v := hpv_eq ▸ mem_singleton_self pv
   have hpv_nev : pv ≠ v := (mem_erase.mp hpv_mem).1
   have hpv_ne0 : pv ≠ v0 := (mem_erase.mp (mem_erase.mp hpv_mem).2).1
   have hpv_scv : pv ∈ sOf cv := (mem_erase.mp (mem_erase.mp hpv_mem).2).2
   have hs_eq : sOf cv = {v0, v, pv} := (eq_of_subset_of_card_le
     (insert_subset (hsOf_v0 cv) (insert_subset hv_scv (singleton_subset_iff.mpr hpv_scv)))
     (by rw [card_insert_of_notMem (by simp [hvne0.symm, hpv_ne0.symm]), card_pair hpv_nev.symm, hcard3 _ (hsOf_mem cv)])).symm
   have hpv_W : pv ∈ W := hK_N3_W v hv pv (mem_filter.mpr ⟨mem_univ _, hpv_nev, sOf cv, hsOf_mem cv, hv_scv, hpv_scv⟩) hpv_ne0
   have hrem_c : ((L3.filter fun b => v ∈ b).erase (sOf cv)).card = 1 := by
     rw [card_erase_of_mem (mem_filter.mpr ⟨hsOf_mem cv, hv_scv⟩), hK_d2 v hv]
   obtain ⟨bv, hbv_eq⟩ := card_eq_one.mp hrem_c
   have hbv_mem : bv ∈ (L3.filter fun b => v ∈ b).erase (sOf cv) := hbv_eq ▸ mem_singleton_self bv
   have hbv_ne : bv ≠ sOf cv := (mem_erase.mp hbv_mem).1
   have hbv_L : bv ∈ L3 := (mem_filter.mp (mem_erase.mp hbv_mem).2).1
   have hbv_v : v ∈ bv := (mem_filter.mp (mem_erase.mp hbv_mem).2).2
   have hbv_nv0 : v0 ∉ bv := fun h0 => by
     have hsub : ({v0, v} : (Finset (Fin 13))) ⊆ bv ∩ sOf cv :=
       insert_subset (mem_inter.mpr ⟨h0, hsOf_v0 cv⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbv_v, hv_scv⟩))
     have hle := (card_le_card hsub).trans (hlin bv hbv_L (sOf cv) (hsOf_mem cv) hbv_ne)
     rw [card_pair hvne0.symm] at hle; omega
   have hpv_nbv : pv ∉ bv := fun hp => by
     have hsub : ({v, pv} : (Finset (Fin 13))) ⊆ bv ∩ sOf cv :=
       insert_subset (mem_inter.mpr ⟨hbv_v, hv_scv⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp, hpv_scv⟩))
     have hle := (card_le_card hsub).trans (hlin bv hbv_L (sOf cv) (hsOf_mem cv) hbv_ne)
     rw [card_pair hpv_nev.symm] at hle; omega
   have hbv_W : bv ⊆ W := fun w hw => by
     by_cases hwv : w = v
     . exact hwv ▸ hK_sub_W hv
     . exact hK_N3_W v hv w (mem_filter.mpr ⟨mem_univ _, hwv, bv, hbv_L, hbv_v, hw⟩) (fun h0 => hbv_nv0 (h0 ▸ hw))
   refine ⟨cv, pv, bv, hs_eq, hpv_W, hpv_nev, hpv_nbv, hbv_L, hbv_nv0, hbv_v, hbv_W, fun b hb hvb => ?_⟩
   by_cases hbs : b = sOf cv
   . exact Or.inl hbs
   . exact Or.inr (mem_singleton.mp (hbv_eq ▸ mem_erase.mpr ⟨hbs, mem_filter.mpr ⟨hb, hvb⟩⟩))
 intro hK_sub_Sc
 obtain ⟨cs, hcs⟩ := hstar_surj c
 have hcs_eq : c3 ⟨sOf cs, hsOf_mem cs⟩ = ⟨c.1, by omega⟩ := Fin.ext (congrArg (fun x : Fin 5 => x.1) hcs)
 let Cns := L3.attach.filter fun A : ↑L3 => c3 A = ⟨c.1, by omega⟩ /\ v0 ∉ A.1
 have hCns_le1 : Cns.card <= 1 := by
   by_contra hgt; push Not at hgt
   obtain ⟨A1, hA1, A2, hA2, hA12⟩ := one_lt_card.mp (by omega : 1 < Cns.card)
   have hA1c := (mem_filter.mp hA1).2.1; have hA2c := (mem_filter.mp hA2).2.1
   have hne1 : (⟨sOf cs, hsOf_mem cs⟩ : ↑L3) ≠ A1 := fun h => (mem_filter.mp hA1).2.2 (h ▸ hsOf_v0 cs)
   have hne2 : (⟨sOf cs, hsOf_mem cs⟩ : ↑L3) ≠ A2 := fun h => (mem_filter.mp hA2).2.2 (h ▸ hsOf_v0 cs)
   have hd01 : Disjoint (sOf cs) A1.1 := disjoint_iff_inter_eq_empty.mpr (by
     by_contra hne; exact hc3 _ _ hne1 (nonempty_iff_ne_empty.mpr hne) (hcs_eq.trans hA1c.symm))
   have hd02 : Disjoint (sOf cs) A2.1 := disjoint_iff_inter_eq_empty.mpr (by
     by_contra hne; exact hc3 _ _ hne2 (nonempty_iff_ne_empty.mpr hne) (hcs_eq.trans hA2c.symm))
   have hd12 : Disjoint A1.1 A2.1 := disjoint_iff_inter_eq_empty.mpr (by
     by_contra hne; exact hc3 _ _ hA12 (nonempty_iff_ne_empty.mpr hne) (hA1c.trans hA2c.symm))
   have hsub : sOf cs ∪ (A1.1 ∪ A2.1) ⊆ S' ⟨c.1, by omega⟩ :=
     union_subset (hcs_eq ▸ hS'_cov ⟨sOf cs, hsOf_mem cs⟩)
       (union_subset (hA1c ▸ hS'_cov A1) (hA2c ▸ hS'_cov A2))
   have hle := (card_le_card hsub).trans hSc6
   rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd01, hd02⟩), card_union_of_disjoint hd12,
     hcard3 _ (hsOf_mem cs), hcard3 _ A1.2, hcard3 _ A2.2] at hle; omega
 have hSc_decomp : ∃ tc : (Finset (Fin 13)), (tc = ∅ \/ (tc ∈ L3 /\ v0 ∉ tc /\ Disjoint (sOf cs) tc)) /\ Sc ⊆ sOf cs ∪ tc := by
   by_cases h0 : Cns.card = 0
   . refine ⟨∅, Or.inl rfl, fun v hv => ?_⟩
     obtain ⟨A, hAc, hvA⟩ := hS'_mem ⟨c.1, by omega⟩ v hv
     have hv0A : v0 ∈ A.1 := by
       by_contra hn
       have hmem : A ∈ Cns := mem_filter.mpr ⟨mem_attach _ _, hAc, hn⟩
       exact absurd (card_pos.mpr ⟨A, hmem⟩) (by omega)
     have hA_eq : A = ⟨sOf cs, hsOf_mem cs⟩ := by
       by_contra hne; exact hc3 A _ hne ⟨v0, mem_inter.mpr ⟨hv0A, hsOf_v0 cs⟩⟩ (hAc.trans hcs_eq.symm)
     rw [union_empty]; have hAv : A.1 = sOf cs := congrArg Subtype.val hA_eq; rw [← hAv]; exact hvA
   . obtain ⟨At, hAt_eq⟩ := card_eq_one.mp (by omega : Cns.card = 1)
     have hAt_mem : At ∈ Cns := hAt_eq ▸ mem_singleton_self At
     have hAt_c := (mem_filter.mp hAt_mem).2.1
     have hAt_nv0 := (mem_filter.mp hAt_mem).2.2
     have hne : (⟨sOf cs, hsOf_mem cs⟩ : ↑L3) ≠ At := fun h => hAt_nv0 (h ▸ hsOf_v0 cs)
     have hdj : Disjoint (sOf cs) At.1 := disjoint_iff_inter_eq_empty.mpr (by
       by_contra hne'; exact hc3 _ _ hne (nonempty_iff_ne_empty.mpr hne') (hcs_eq.trans hAt_c.symm))
     refine ⟨At.1, Or.inr ⟨At.2, hAt_nv0, hdj⟩, fun v hv => ?_⟩
     obtain ⟨A, hAc, hvA⟩ := hS'_mem ⟨c.1, by omega⟩ v hv
     by_cases hv0A : v0 ∈ A.1
     . have hA_eq : A = ⟨sOf cs, hsOf_mem cs⟩ := by
         by_contra hne'; exact hc3 A _ hne' ⟨v0, mem_inter.mpr ⟨hv0A, hsOf_v0 cs⟩⟩ (hAc.trans hcs_eq.symm)
       have hAv : A.1 = sOf cs := congrArg Subtype.val hA_eq
       exact mem_union_left _ (hAv ▸ hvA)
     . have hA_eq : A = At := mem_singleton.mp (hAt_eq ▸ mem_filter.mpr ⟨mem_attach _ _, hAc, hv0A⟩)
       have hAv : A.1 = At.1 := congrArg Subtype.val hA_eq
       exact mem_union_right _ (hAv ▸ hvA)
 obtain ⟨tc, htc_prop, hSc_sub⟩ := hSc_decomp
 have hK_cap_s_le2 : (K ∩ sOf cs).card <= 2 := by
   have hsub : K ∩ sOf cs ⊆ (sOf cs).erase v0 := fun v hv =>
     mem_erase.mpr ⟨(mem_erase.mp (hK_V v (mem_inter.mp hv).1)).1, (mem_inter.mp hv).2⟩
   exact (card_le_card hsub).trans (by rw [card_erase_of_mem (hsOf_v0 cs), hcard3 _ (hsOf_mem cs)])
 have hK_cap_tc_ne : (K ∩ tc).Nonempty := by
   by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
   have hsub : K ⊆ K ∩ sOf cs := fun v hv => by
     rcases mem_union.mp (hSc_sub (hK_sub_Sc hv)) with hs | ht
     . exact mem_inter.mpr ⟨hv, hs⟩
     . exact absurd (mem_inter.mpr ⟨hv, ht⟩) (hemp ▸ notMem_empty v)
   have h3 := card_le_card hsub; omega
 obtain ⟨vt, hvt⟩ := hK_cap_tc_ne
 have hvt_K : vt ∈ K := (mem_inter.mp hvt).1
 have hvt_tc : vt ∈ tc := (mem_inter.mp hvt).2
 rcases htc_prop with rfl | ⟨htc_L, htc_nv0, hdj_stc⟩
 . exact notMem_empty vt hvt_tc
 obtain ⟨cvt, pvt, bvt, hsvt, hpvt_W, hpvt_ne, hpvt_nbv, hbvt_L, hbvt_nv0, hbvt_v, hbvt_W, hvt_only⟩ := hK_decomp vt hvt_K
 have htc_eq : tc = bvt := by
   rcases hvt_only tc htc_L hvt_tc with h1 | h2
   . exact absurd (h1 ▸ hsOf_v0 cvt) htc_nv0
   . exact h2
 have htc_W : tc ⊆ W := htc_eq ▸ hbvt_W
 by_cases hK_tc : K ⊆ tc
 . have hK_eq_tc : K = tc := eq_of_subset_of_card_le hK_tc (by rw [hK3, hcard3 tc htc_L])
   let pMap : Fin 13 -> Fin 13 := fun v => if h : v ∈ K then (hK_decomp v h).choose_spec.choose else v
   have hp_W : ∀ v ∈ K, pMap v ∈ W \ K := fun v hv => by
     dsimp only [pMap]; rw [dif_pos hv]
     have hspec := (hK_decomp v hv).choose_spec.choose_spec
     obtain ⟨bv, _, hpW, _, hpnb, hbvL, hbvnv0, hbv_v, _, hvonly⟩ := hspec
     have hbv_eq : bv = tc := by
       rcases hvonly tc htc_L (hK_tc hv) with h1 | h2
       . exact absurd (h1 ▸ hsOf_v0 _) htc_nv0
       . exact h2.symm
     exact mem_sdiff.mpr ⟨hpW, fun hK' => hpnb (hbv_eq ▸ hK_tc hK')⟩
   have hp_inj : Set.InjOn pMap K := fun u hu v hv heq => by
     have hu' : u ∈ K := mem_coe.mp hu; have hv' : v ∈ K := mem_coe.mp hv
     dsimp only [pMap] at heq; rw [dif_pos hu', dif_pos hv'] at heq
     by_contra huv
     let cu := (hK_decomp u hu').choose
     let pu := (hK_decomp u hu').choose_spec.choose
     let cv := (hK_decomp v hv').choose
     let pv := (hK_decomp v hv').choose_spec.choose
     have hspec_u := (hK_decomp u hu').choose_spec.choose_spec
     have hspec_v := (hK_decomp v hv').choose_spec.choose_spec
     obtain ⟨bu, hsu, hpuW, _, _, _, _, _, _, _⟩ := hspec_u
     obtain ⟨bv, hsv, _, _, _, _, _, _, _, _⟩ := hspec_v
     have hp_eq : pu = pv := heq
     have hpu_in_su : pu ∈ sOf cu := by change sOf cu = {v0, u, pu} at hsu; rw [hsu]; simp
     have hpv_in_sv : pv ∈ sOf cv := by change sOf cv = {v0, v, pv} at hsv; rw [hsv]; simp
     have hcuv : cu = cv := by
       by_contra hne
       have hpne0 : pu ≠ v0 := (mem_erase.mp (mem_sdiff.mp hpuW).1).1
       have hsub : ({v0, pu} : (Finset (Fin 13))) ⊆ sOf cu ∩ sOf cv :=
         insert_subset (mem_inter.mpr ⟨hsOf_v0 cu, hsOf_v0 cv⟩)
           (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpu_in_su, hp_eq ▸ hpv_in_sv⟩))
       have hle := (card_le_card hsub).trans (hlin _ (hsOf_mem cu) _ (hsOf_mem cv) (fun h => hne (hsOf_inj h)))
       rw [card_pair hpne0.symm] at hle; omega
     have hu_in_sv : u ∈ sOf cv := by change sOf cu = {v0, u, pu} at hsu; rw [← hcuv, hsu]; simp
     have hv_in_sv : v ∈ sOf cv := by change sOf cv = {v0, v, pv} at hsv; rw [hsv]; simp
     have hsub : ({u, v} : (Finset (Fin 13))) ⊆ sOf cv ∩ tc :=
       insert_subset (mem_inter.mpr ⟨hu_in_sv, hK_tc hu'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv_in_sv, hK_tc hv'⟩))
     have hle := (card_le_card hsub).trans (hlin _ (hsOf_mem cv) tc htc_L (fun h => htc_nv0 (h ▸ hsOf_v0 cv)))
     rw [card_pair huv] at hle; omega
   have hle3 : K.card <= (W \ K).card := card_le_card_of_injOn pMap (fun v hv => mem_coe.mpr (hp_W v (mem_coe.mp hv))) hp_inj
   rw [card_sdiff_of_subset hK_sub_W, hK3] at hle3; omega
 . rw [subset_iff] at hK_tc; push Not at hK_tc
   obtain ⟨u, huK, hu_ntc⟩ := hK_tc
   have hu_scs : u ∈ sOf cs := by
     rcases mem_union.mp (hSc_sub (hK_sub_Sc huK)) with hs | ht
     . exact hs
     . exact absurd ht hu_ntc
   obtain ⟨cu, pu, bu, hsu, hpu_W, hpu_ne, hpu_nbu, hbu_L, hbu_nv0, hbu_u, hbu_W, _⟩ := hK_decomp u huK
   have hcu_eq : cu = cs := by
     by_contra hne
     have hune0 : u ≠ v0 := (mem_erase.mp (hK_V u huK)).1
     have hu_scu : u ∈ sOf cu := by rw [hsu]; simp
     have hsub : ({v0, u} : (Finset (Fin 13))) ⊆ sOf cu ∩ sOf cs :=
       insert_subset (mem_inter.mpr ⟨hsOf_v0 cu, hsOf_v0 cs⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu_scu, hu_scs⟩))
     have hle := (card_le_card hsub).trans (hlin _ (hsOf_mem cu) _ (hsOf_mem cs) (fun h => hne (hsOf_inj h)))
     rw [card_pair hune0.symm] at hle; omega
   have hpu_scs : pu ∈ sOf cs := by rw [← hcu_eq, hsu]; simp
   have hpu_ntc : pu ∉ tc := fun h => disjoint_left.mp hdj_stc hpu_scs h
   have hbu_ne_tc : bu ≠ tc := fun h => hu_ntc (h ▸ hbu_u)
   have hbu_tc_inter : (bu ∩ tc).card <= 1 := hlin bu hbu_L tc htc_L hbu_ne_tc
   have hun_sub : bu ∪ tc ⊆ W := union_subset hbu_W htc_W
   have hun_c := card_union_add_card_inter bu tc
   rw [hcard3 bu hbu_L, hcard3 tc htc_L] at hun_c
   have hW_eq5 : W.card = 5 := by have := card_le_card hun_sub; omega
   have hun_eq_W : bu ∪ tc = W := eq_of_subset_of_card_le hun_sub (by omega)
   have hpu_un : pu ∈ bu ∪ tc := hun_eq_W ▸ hpu_W
   rcases mem_union.mp hpu_un with h1 | h2
   . exact hpu_nbu h1
   . exact hpu_ntc h2
private lemma c4_le2_arith_322221
   {f_lo lo3 m m1 m2 m1v m1o mr3 md2 ab al oa : ℕ}
   (h1 : f_lo <= 1) (h2 : lo3 <= f_lo) (h3 : m <= 5) (h4 : m1 = m1v + m1o) (h5 : m = m1 + m2)
   (h6 : m1v <= 2) (h7 : m1o <= 2) (h8 : mr3 <= m1v) (h9 : md2 <= 2) (h10 : md2 <= m2)
   (h11 : ab + al + 12 + f_lo + 2 <= 20) (h12 : m1 <= al) (h13 : m <= al + 2)
   (h14 : mr3 = 0 \/ 2 <= ab) (h15 : m1 = 0 \/ 1 <= ab) (h16 : m1v = 0 \/ m1o = 0 \/ 2 <= ab)
   (h17 : oa <= m1o) (h18 : oa <= ab)
   (h19 : 12 <= (m + m1 + mr3 + md2 - oa) + f_lo + lo3)
   (h20 : ((m <= al + 1 \/ f_lo = 0) /\ 4 * (ab + m1 - (m1v - mr3) - oa) + 2 * m2 + 2 * lo3 <= 20) \/
     (f_lo = 1 /\ lo3 = 0 /\ 4 * (ab + m1 - (m1v - mr3) - oa) + 2 * m2 + 2 <= 20)) :
   False := by
 omega
set_option maxHeartbeats 2400000 in
lemma loads_322221_bounds (L3 : Finset (Finset (Fin 13)))
   (hcard3 : ∀ b ∈ L3, b.card = 3)
   (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b -> (a ∩ b).card <= 1)
   (hL12 : L3.card = 12)
   (v0 : Fin 13) (sOf : Fin 5 -> (Finset (Fin 13)))
   (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
   (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
   (hDelta : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card <= 5)
   (c3 : ↑L3 -> Fin 6) (hc3 : ∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B)
   (S' : Fin 6 -> Finset (Fin 13))
   (hS'_cov : ∀ A : ↑L3, A.1 ⊆ S' (c3 A))
   (hS'_mem : ∀ c : Fin 6, ∀ v ∈ S' c, ∃ A : ↑L3, c3 A = c /\ v ∈ A.1)
   (hv0_n5 : v0 ∉ S' 5)
   (c0 cs0 : Fin 5) (hcs0_eq : c3 ⟨sOf cs0, hsOf_mem cs0⟩ = ⟨c0.1, by omega⟩)
   (hS_oth6 : ∀ c : Fin 5, c ≠ c0 -> (S' ⟨c.1, by omega⟩).card <= 6)
   (t_a t_b t5 : (Finset (Fin 13))) (hta : t_a ∈ L3) (htb : t_b ∈ L3) (ht5 : t5 ∈ L3)
   (hta_nv0 : v0 ∉ t_a) (htb_nv0 : v0 ∉ t_b) (ht5_nv0 : v0 ∉ t5)
   (hta_c : c3 ⟨t_a, hta⟩ = ⟨c0.1, by omega⟩)
   (htb_c : c3 ⟨t_b, htb⟩ = ⟨c0.1, by omega⟩)
   (ht5_c : c3 ⟨t5, ht5⟩ = 5)
   (hd_sa : Disjoint (sOf cs0) t_a) (hd_sb : Disjoint (sOf cs0) t_b) (hd_ab : Disjoint t_a t_b)
   (hSc0_eq : S' ⟨c0.1, by omega⟩ = sOf cs0 ∪ (t_a ∪ t_b))
   (hSc0_9 : (S' ⟨c0.1, by omega⟩).card = 9)
   (hS5_eq : S' 5 = t5)
   (hxa_ne : (t_a ∩ t5).Nonempty) (hxb_ne : (t_b ∩ t5).Nonempty)
   (tight2 A_big A_last : Finset (Fin 13))
   (ht2_sub : tight2 ⊆ univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2)
   (ht2_c : tight2.card = min 2 (univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2).card)
   (hOA_t2 : ((univ.erase v0) \ (univ.biUnion sOf).erase v0) ∩
     (univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2) ⊆ tight2)
   (hD0_t2 : ∀ v ∈ univ.filter (fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2),
     (L3.filter fun b => v ∈ b).card = 0 -> v ∈ tight2)
   (hAbig_sub : A_big ⊆ (univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2) \ S' ⟨c0.1, by omega⟩)
   (hAbig_d3le1 : ∀ v ∈ A_big, (L3.filter fun b => v ∈ b).card <= 1)
   (hD0_Abig : ∀ v ∈ univ.filter (fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2),
     (L3.filter fun b => v ∈ b).card = 0 -> v ∈ A_big)
   (hAbig_exact : A_big.card =
     ((univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2).filter fun v => (L3.filter fun b => v ∈ b).card = 0).card +
     min 1 (((univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2).filter fun v =>
       (L3.filter fun b => v ∈ b).card = 1 /\ v ∈ (univ.erase v0) \ (univ.biUnion sOf).erase v0) \ S' ⟨c0.1, by omega⟩).card +
     min (min 2 (3 - ((univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2).filter fun v => (L3.filter fun b => v ∈ b).card = 0).card) -
       min 1 (((univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2).filter fun v =>
         (L3.filter fun b => v ∈ b).card = 1 /\ v ∈ (univ.erase v0) \ (univ.biUnion sOf).erase v0) \ S' ⟨c0.1, by omega⟩).card)
       (((univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2).filter fun v =>
         (L3.filter fun b => v ∈ b).card = 1 /\ v ∈ (univ.biUnion sOf).erase v0) \ S' ⟨c0.1, by omega⟩).card)
   (hAlast_sub : A_last ⊆ (univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2) \ t5)
   (hAlast_d1 : ∀ v ∈ (univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2) \ t5,
     (L3.filter fun b => v ∈ b).card <= 1 -> v ∈ A_last)
   (hsum_rem_le13 : ∑ v ∈ univ.filter (fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2),
     ((if (L3.filter fun b => v ∈ b).card <= 2 then 6 - 2 * (L3.filter fun b => v ∈ b).card - (if v ∈ tight2 then 1 else 0) else 0)
       - (if v ∈ A_big then 1 else 0) - (if v ∈ A_last then 1 else 0)) <= 13)
   (hB3_sum_le8 : ∑ v ∈ (univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2).filter (fun v =>
     v ∉ A_last /\ 1 <= ((if (L3.filter fun b => v ∈ b).card <= 2 then 6 - 2 * (L3.filter fun b => v ∈ b).card - (if v ∈ tight2 then 1 else 0) else 0)
       - (if v ∈ A_big then 1 else 0) - (if v ∈ A_last then 1 else 0)) /\
     ¬ (v ∈ (univ.biUnion sOf).erase v0 /\ v ∈ tight2)),
     ((if (L3.filter fun b => v ∈ b).card <= 2 then 6 - 2 * (L3.filter fun b => v ∈ b).card - (if v ∈ tight2 then 1 else 0) else 0)
       - (if v ∈ A_big then 1 else 0) - (if v ∈ A_last then 1 else 0)) <= 8)
   (hF2_sdiff_le2 : (((univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2).filter fun v =>
     (univ.filter fun c : Fin 5 => c ≠ c0 /\ v ∈ S' ⟨c.1, by omega⟩).card = 2) \ A_last).card <= 2)
   (hAlast_5_or : A_last.card = 5 \/
     ((univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card <= 2) \ t5).card <= A_last.card + 1) :
   let d3 : Fin 13 -> ℕ := fun v => (L3.filter fun b => v ∈ b).card
   let act := univ.filter fun v : Fin 13 => d3 v <= 2
   let Vstar := (univ.biUnion sOf).erase v0
   let OutStar := (univ.erase v0) \ Vstar
   let col4 : Fin 4 -> Fin 5 := c0.succAbove
   let S4 : Fin 4 -> Finset (Fin 13) := fun i => S' ⟨(col4 i).1, by omega⟩
   let forb4' : Fin 13 -> Finset (Fin 4) := fun v => univ.filter fun i : Fin 4 => v ∈ S4 i
   let need : Fin 13 -> ℕ := fun v => if d3 v <= 2 then 6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0) else 0
   let rem : Fin 13 -> ℕ := fun v => need v - (if v ∈ A_big then 1 else 0) - (if v ∈ A_last then 1 else 0)
   let Good4 := act.filter fun v => rem v = 3 \/ (rem v = 2 /\ v ∈ A_last) \/ (v ∈ Vstar /\ v ∈ tight2 /\ v ∈ A_last /\ 1 <= rem v)
   (∀ i : Fin 4, (S4 i).card = 6 /\ v0 ∈ S4 i /\ (act ∩ S4 i).card <= 5 /\ (act ∩ S4 i ∩ t5).card <= 1) /\
   (∀ i j : Fin 4, i ≠ j ->
     (((S4 i ∩ S4 j).erase v0) ∩ (Vstar ∩ act)).card <= 2 /\
     (((S4 i ∩ S4 j).erase v0) ∩ OutStar).card <= 1 /\
     ((S4 i ∩ S4 j).erase v0).card <= 3) /\
   (∀ v : Fin 13, rem v <= 3) /\
   (∀ Sch : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch v).card = rem v) ->
     (∀ v, Disjoint (Sch v) (forb4' v)) ->
     (∀ c_hi c_lo : Fin 4,
       (univ.filter fun v => c_lo ∈ Sch v).card + 2 <= (univ.filter fun v => c_hi ∈ Sch v).card ->
       ∃ R : Finset (Fin 4), c_hi ∈ R /\ c_lo ∉ R /\
         (∀ c ∈ R, (univ.filter fun v => c_hi ∈ Sch v).card - 1 <= (univ.filter fun v => c ∈ Sch v).card) /\
         (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v -> ∀ c' ∉ R, c' ∈ Sch v \/ c' ∈ forb4' v)) ->
     (∀ i : Fin 4, (univ.filter fun v => i ∈ Sch v).card <= 4) /\
     (univ.filter fun i : Fin 4 => (univ.filter fun v => i ∈ Sch v).card = 4).card <= 2 /\
     (Good4 = ∅ -> ∀ i : Fin 4, (univ.filter fun v => i ∈ Sch v).card <= 3) /\
     (∀ c1 c2 c3 c4 : Fin 4, c1 ≠ c2 -> c1 ≠ c3 -> c1 ≠ c4 -> c2 ≠ c3 -> c2 ≠ c4 -> c3 ≠ c4 ->
       ∀ V : Finset (Fin 13), V ⊆ act \ Good4 ->
         (∀ v ∈ V, (c3 ∈ Sch v \/ c3 ∈ forb4' v) /\ (c4 ∈ Sch v \/ c4 ∈ forb4' v)) ->
         (∑ v ∈ V, ((if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0))) <= 6)) := by
 intro d3 act Vstar OutStar col4 S4 forb4' need rem Good4
 change ∀ v ∈ A_big, d3 v <= 1 at hAbig_d3le1
 change ∀ v ∈ act \ t5, d3 v <= 1 -> v ∈ A_last at hAlast_d1
 have hv0_d3 : d3 v0 = 5 := by
   dsimp only [d3]; rw [hStar_eq, card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin]
 have hact_sub_U12 : act ⊆ univ.erase v0 := fun v hv => mem_erase.mpr ⟨fun h => by
   have := (mem_filter.mp (h ▸ hv)).2; omega, mem_univ v⟩
 have hVstar_ge1 : ∀ v ∈ Vstar, 1 <= d3 v := fun v hv => by
   obtain ⟨cs, _, hvc⟩ := mem_biUnion.mp (mem_erase.mp hv).2
   exact card_pos.mpr ⟨sOf cs, mem_filter.mpr ⟨hsOf_mem cs, hvc⟩⟩
 have hsum_props := card_act_le_9_and_sum_raw_le L3 hcard3 hlin hL12 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hDelta
 have hsum20 : ∑ v ∈ act, (6 - 2 * d3 v) <= 20 := hsum_props.1
 have hact_le9 : act.card <= 9 := hsum_props.2.1
 have hact9_t5 : act.card = 9 -> ∑ v ∈ act, (6 - 2 * d3 v) = 20 -> (t5 \ act).Nonempty := fun h9 h20 =>
   hsum_props.2.2.2 h9 h20 t5 (mem_filter.mpr ⟨ht5, ht5_nv0⟩)
 clear hsum_props
 have ht2_eq2_of : 2 <= act.card -> tight2.card = 2 := fun h => by
   have h0 : tight2.card = min 2 act.card := ht2_c
   exact h0.trans (min_eq_left h)
 have hAbig_arith_pos : ∀ a d0 d1o d1v : ℕ,
     a = d0 + min 1 d1o + min (min 2 (3 - d0) - min 1 d1o) d1v ->
     (1 <= d1v \/ 1 <= d1o) -> 1 <= a := by
   intro a d0 d1o d1v ha h1; omega
 have hAbig_arith_ge2 : ∀ a d0 d1o d1v : ℕ,
     a = d0 + min 1 d1o + min (min 2 (3 - d0) - min 1 d1o) d1v ->
     a < 2 -> d0 <= 1 ->
     (2 <= d1v -> False) /\ (d1v = 1 -> d0 = 0 /\ d1o = 0 /\ a = 1) := by
   intro a d0 d1o d1v ha hlt hd0; constructor <;> intro h <;> omega
 have hAbig_pos_of : ∀ v ∈ act, d3 v = 1 -> v ∉ S' ⟨c0.1, by omega⟩ -> 1 <= A_big.card := fun v hv hd1 hnc0 => by
   let D0s := act.filter fun w => d3 w = 0
   let D1Os := (act.filter fun w => d3 w = 1 /\ w ∈ OutStar) \ S' ⟨c0.1, by omega⟩
   let D1Vs := (act.filter fun w => d3 w = 1 /\ w ∈ Vstar) \ S' ⟨c0.1, by omega⟩
   apply hAbig_arith_pos A_big.card D0s.card D1Os.card D1Vs.card hAbig_exact
   by_cases hV : v ∈ Vstar
   . exact Or.inl (card_pos.mpr ⟨v, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv, hd1, hV⟩, hnc0⟩⟩)
   . exact Or.inr (card_pos.mpr ⟨v, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv, hd1, mem_sdiff.mpr ⟨hact_sub_U12 hv, hV⟩⟩, hnc0⟩⟩)
 have hAbig_ge2_of : ∀ S : Finset (Fin 13),
     (∀ v ∈ S, v ∈ (act.filter fun w => d3 w = 1 /\ w ∈ Vstar) \ S' ⟨c0.1, by omega⟩ /\ v ∉ A_big) ->
     1 <= S.card -> 2 <= A_big.card := fun S hS hpos => by
   by_contra hlt; push Not at hlt
   let D0s := act.filter fun v => d3 v = 0
   let D1Os := (act.filter fun v => d3 v = 1 /\ v ∈ OutStar) \ S' ⟨c0.1, by omega⟩
   let D1Vs := (act.filter fun v => d3 v = 1 /\ v ∈ Vstar) \ S' ⟨c0.1, by omega⟩
   have hD1Vs_ge : S.card + (D1Vs ∩ A_big).card <= D1Vs.card := by
     have hsub1 : S ∪ (D1Vs ∩ A_big) ⊆ D1Vs := union_subset (fun v hv => (hS v hv).1) inter_subset_left
     have hdj : Disjoint S (D1Vs ∩ A_big) := disjoint_left.mpr fun v h1 h2 => (hS v h1).2 (mem_inter.mp h2).2
     have := card_le_card hsub1; rwa [card_union_of_disjoint hdj] at this
   have hD0_le1 : D0s.card <= 1 := (card_le_card (fun v hv => hD0_Abig v (mem_filter.mp hv).1 (mem_filter.mp hv).2)).trans (Nat.le_of_lt_succ hlt)
   have har := hAbig_arith_ge2 A_big.card D0s.card D1Os.card D1Vs.card hAbig_exact hlt hD0_le1
   by_cases hD1V2 : 2 <= D1Vs.card
   . exact har.1 hD1V2
   . have hD1V1 : D1Vs.card = 1 := by omega
     have hinter0 : (D1Vs ∩ A_big).card = 0 := by omega
     obtain ⟨hD0_0, hD1O_0, hAb1⟩ := har.2 hD1V1
     obtain ⟨x, hxA⟩ := card_pos.mp (by omega : 0 < A_big.card)
     have hx_act := (mem_sdiff.mp (hAbig_sub hxA)).1; have hx_nc0 := (mem_sdiff.mp (hAbig_sub hxA)).2
     have hx_d1 : d3 x = 1 := by
       have hle1 : d3 x <= 1 := hAbig_d3le1 x hxA
       have hne0 : d3 x ≠ 0 := fun h0 => by
         have hp : 0 < D0s.card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx_act, h0⟩⟩
         omega
       omega
     have hx_V : x ∈ Vstar := by
       by_contra hnV
       have hp : 0 < D1Os.card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx_act, hx_d1, mem_sdiff.mpr ⟨hact_sub_U12 hx_act, hnV⟩⟩, hx_nc0⟩⟩
       omega
     have hp : 0 < (D1Vs ∩ A_big).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx_act, hx_d1, hx_V⟩, hx_nc0⟩, hxA⟩⟩
     omega
 have hAbig_ge2_VO : ∀ vV vO : Fin 13,
     vV ∈ (act.filter fun w => d3 w = 1 /\ w ∈ Vstar) \ S' ⟨c0.1, by omega⟩ ->
     vO ∈ (act.filter fun w => d3 w = 1 /\ w ∈ OutStar) \ S' ⟨c0.1, by omega⟩ ->
     2 <= A_big.card := fun vV vO hvV hvO => by
   let D0s := act.filter fun v => d3 v = 0
   let D1Os := (act.filter fun v => d3 v = 1 /\ v ∈ OutStar) \ S' ⟨c0.1, by omega⟩
   let D1Vs := (act.filter fun v => d3 v = 1 /\ v ∈ Vstar) \ S' ⟨c0.1, by omega⟩
   have h1 : 1 <= D1Vs.card := card_pos.mpr ⟨vV, hvV⟩
   have h2 : 1 <= D1Os.card := card_pos.mpr ⟨vO, hvO⟩
   have har : ∀ a d0 d1o d1v : ℕ, a = d0 + min 1 d1o + min (min 2 (3 - d0) - min 1 d1o) d1v -> 1 <= d1o -> 1 <= d1v -> 2 <= a := by
     intro a d0 d1o d1v ha ho hv; omega
   exact har A_big.card D0s.card D1Os.card D1Vs.card hAbig_exact h2 h1
 clear hAbig_arith_pos hAbig_arith_ge2 hAbig_exact ht2_c
 have hsum_rem_eq_raw : ∑ v ∈ act, rem v + A_big.card + A_last.card + tight2.card = ∑ v ∈ act, (6 - 2 * d3 v) := by
   have hpt : ∀ v ∈ act, rem v + (if v ∈ A_big then 1 else 0) + (if v ∈ A_last then 1 else 0) + (if v ∈ tight2 then 1 else 0) = 6 - 2 * d3 v := fun v hv => by
     have hd := (mem_filter.mp hv).2; dsimp only [rem, need]; rw [if_pos hd]
     by_cases h0 : d3 v = 0
     . split_ifs <;> omega
     . by_cases h1 : d3 v = 1
       . split_ifs <;> omega
       . have hnB : v ∉ A_big := fun h => by have : d3 v <= 1 := hAbig_d3le1 v h; omega
         rw [if_neg hnB]; split_ifs <;> omega
   have hs := sum_congr rfl hpt; rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at hs
   have hAb : ∑ v ∈ act, (if v ∈ A_big then 1 else 0) = A_big.card := by
     rw [← card_filter]; congr 1; ext v; simp only [mem_filter]
     exact ⟨fun h => h.2, fun h => ⟨(mem_sdiff.mp (hAbig_sub h)).1, h⟩⟩
   have hAl : ∑ v ∈ act, (if v ∈ A_last then 1 else 0) = A_last.card := by
     rw [← card_filter]; congr 1; ext v; simp only [mem_filter]
     exact ⟨fun h => h.2, fun h => ⟨(mem_sdiff.mp (hAlast_sub h)).1, h⟩⟩
   have ht2s : ∑ v ∈ act, (if v ∈ tight2 then 1 else 0) = tight2.card := by
     rw [← card_filter]; congr 1; ext v; simp only [mem_filter]
     exact ⟨fun h => h.2, fun h => ⟨ht2_sub h, h⟩⟩
   rw [hAb, hAl, ht2s] at hs; exact hs
 have hstar_lt5 : ∀ cs : Fin 5, (c3 ⟨sOf cs, hsOf_mem cs⟩).1 < 5 := fun cs => by
   by_contra hge; push Not at hge
   exact hv0_n5 ((Fin.ext (by omega) : c3 ⟨sOf cs, hsOf_mem cs⟩ = 5) ▸ hS'_cov ⟨sOf cs, hsOf_mem cs⟩ (hsOf_v0 cs))
 have hstar_inj : Function.Injective (fun cs : Fin 5 => (⟨(c3 ⟨sOf cs, hsOf_mem cs⟩).1, hstar_lt5 cs⟩ : Fin 5)) := by
   intro a b heq; by_contra hne
   have hneA : (⟨sOf a, hsOf_mem a⟩ : ↑L3) ≠ ⟨sOf b, hsOf_mem b⟩ := fun h => hne (hsOf_inj (congrArg Subtype.val h))
   exact hc3 _ _ hneA ⟨v0, mem_inter.mpr ⟨hsOf_v0 a, hsOf_v0 b⟩⟩ (Fin.ext (congrArg (fun x : Fin 5 => x.1) heq))
 have hstar_surj := Finite.injective_iff_surjective.mp hstar_inj
 have hS4_decomp : ∀ i : Fin 4, ∃ (cs : Fin 5) (ti : (Finset (Fin 13))),
     c3 ⟨sOf cs, hsOf_mem cs⟩ = ⟨(col4 i).1, by omega⟩ /\
     ∃ (hti : ti ∈ L3), v0 ∉ ti /\ c3 ⟨ti, hti⟩ = ⟨(col4 i).1, by omega⟩ /\
     Disjoint (sOf cs) ti /\ S4 i = sOf cs ∪ ti /\ (S4 i).card = 6 := by
   have hle1 : ∀ i : Fin 4, (L3.attach.filter fun A : ↑L3 => c3 A = ⟨(col4 i).1, by omega⟩ /\ v0 ∉ A.1).card <= 1 := fun i => by
     obtain ⟨cs, hcs⟩ := hstar_surj (col4 i)
     have hcs_eq : c3 ⟨sOf cs, hsOf_mem cs⟩ = ⟨(col4 i).1, by omega⟩ := Fin.ext (congrArg (fun x : Fin 5 => x.1) hcs)
     by_contra hgt; push Not at hgt
     obtain ⟨A1, hA1, A2, hA2, hA12⟩ := one_lt_card.mp (by omega : 1 < (L3.attach.filter fun A : ↑L3 => c3 A = ⟨(col4 i).1, by omega⟩ /\ v0 ∉ A.1).card)
     have hA1c := (mem_filter.mp hA1).2.1; have hA2c := (mem_filter.mp hA2).2.1
     have hne1 : (⟨sOf cs, hsOf_mem cs⟩ : ↑L3) ≠ A1 := fun h => (mem_filter.mp hA1).2.2 (h ▸ hsOf_v0 cs)
     have hne2 : (⟨sOf cs, hsOf_mem cs⟩ : ↑L3) ≠ A2 := fun h => (mem_filter.mp hA2).2.2 (h ▸ hsOf_v0 cs)
     have hd01 : Disjoint (sOf cs) A1.1 := disjoint_iff_inter_eq_empty.mpr (by
       by_contra hne; exact hc3 _ _ hne1 (nonempty_iff_ne_empty.mpr hne) (hcs_eq.trans hA1c.symm))
     have hd02 : Disjoint (sOf cs) A2.1 := disjoint_iff_inter_eq_empty.mpr (by
       by_contra hne; exact hc3 _ _ hne2 (nonempty_iff_ne_empty.mpr hne) (hcs_eq.trans hA2c.symm))
     have hd12 : Disjoint A1.1 A2.1 := disjoint_iff_inter_eq_empty.mpr (by
       by_contra hne; exact hc3 _ _ hA12 (nonempty_iff_ne_empty.mpr hne) (hA1c.trans hA2c.symm))
     have hsub : sOf cs ∪ (A1.1 ∪ A2.1) ⊆ S4 i :=
       union_subset (by rw [show S4 i = S' ⟨(col4 i).1, by omega⟩ from rfl, ← hcs_eq]; exact hS'_cov ⟨sOf cs, hsOf_mem cs⟩)
         (union_subset (by rw [show S4 i = S' ⟨(col4 i).1, by omega⟩ from rfl, ← hA1c]; exact hS'_cov A1)
           (by rw [show S4 i = S' ⟨(col4 i).1, by omega⟩ from rfl, ← hA2c]; exact hS'_cov A2))
     have hle := (card_le_card hsub).trans (hS_oth6 (col4 i) (Fin.succAbove_ne c0 i))
     rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd01, hd02⟩), card_union_of_disjoint hd12,
       hcard3 _ (hsOf_mem cs), hcard3 _ A1.2, hcard3 _ A2.2] at hle; omega
   have hT_c : (L3.attach.filter fun A : ↑L3 => v0 ∉ A.1).card = 7 := by
     have hsp := card_filter_add_card_filter_not (s := L3.attach) (p := fun A : ↑L3 => v0 ∈ A.1)
     have hst : (L3.attach.filter fun A : ↑L3 => v0 ∈ A.1).card = 5 := by
       have heq : (L3.attach.filter fun A : ↑L3 => v0 ∈ A.1).image Subtype.val = L3.filter fun b => v0 ∈ b := by
         ext b; simp only [mem_image, mem_filter, mem_attach, true_and]
         exact ⟨fun ⟨A, hA, hAb⟩ => ⟨hAb ▸ A.2, hAb ▸ hA⟩, fun ⟨hb, h0⟩ => ⟨⟨b, hb⟩, h0, rfl⟩⟩
       rw [← card_image_of_injective _ Subtype.val_injective, heq, hStar_eq,
         card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin]
     rw [card_attach, hL12, hst] at hsp; omega
   have hC0_le2 : (L3.attach.filter fun A : ↑L3 => c3 A = ⟨c0.1, by omega⟩ /\ v0 ∉ A.1).card <= 2 := by
     have hsub : L3.attach.filter (fun A : ↑L3 => c3 A = ⟨c0.1, by omega⟩ /\ v0 ∉ A.1) ⊆
         ({⟨t_a, hta⟩, ⟨t_b, htb⟩} : Finset ↑L3) := fun A hA => by
       have hAc := (mem_filter.mp hA).2.1; have hAnv := (mem_filter.mp hA).2.2
       by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
       have hne_s : A ≠ ⟨sOf cs0, hsOf_mem cs0⟩ := fun h => hAnv (h ▸ hsOf_v0 cs0)
       have hdj_s : Disjoint A.1 (sOf cs0) := disjoint_iff_inter_eq_empty.mpr (by
         by_contra hne; exact hc3 _ _ hne_s (nonempty_iff_ne_empty.mpr hne) (hAc.trans hcs0_eq.symm))
       have hdj_a : Disjoint A.1 t_a := disjoint_iff_inter_eq_empty.mpr (by
         by_contra hne; exact hc3 _ _ hnot.1 (nonempty_iff_ne_empty.mpr hne) (hAc.trans hta_c.symm))
       have hdj_b : Disjoint A.1 t_b := disjoint_iff_inter_eq_empty.mpr (by
         by_contra hne; exact hc3 _ _ hnot.2 (nonempty_iff_ne_empty.mpr hne) (hAc.trans htb_c.symm))
       have hsubA : A.1 ⊆ S' ⟨c0.1, by omega⟩ := hAc ▸ hS'_cov A
       have hneA : A.1.Nonempty := card_pos.mp (by rw [hcard3 _ A.2]; omega)
       obtain ⟨x, hx⟩ := hneA
       have hxU := hSc0_eq ▸ hsubA hx
       rcases mem_union.mp hxU with hs | hab
       . exact disjoint_left.mp hdj_s hx hs
       . rcases mem_union.mp hab with ha | hb
         . exact disjoint_left.mp hdj_a hx ha
         . exact disjoint_left.mp hdj_b hx hb
     exact (card_le_card hsub).trans (card_le_two)
   have hC5_le1 : (L3.attach.filter fun A : ↑L3 => c3 A = 5 /\ v0 ∉ A.1).card <= 1 := by
     have hsub : L3.attach.filter (fun A : ↑L3 => c3 A = 5 /\ v0 ∉ A.1) ⊆ {⟨t5, ht5⟩} := fun A hA => by
       have hAc := (mem_filter.mp hA).2.1
       rw [mem_singleton]; by_contra hne
       have hdj : Disjoint A.1 t5 := disjoint_iff_inter_eq_empty.mpr (by
         by_contra hne'; exact hc3 _ _ hne (nonempty_iff_ne_empty.mpr hne') (hAc.trans ht5_c.symm))
       obtain ⟨x, hx⟩ := card_pos.mp (by rw [hcard3 _ A.2]; omega : 0 < A.1.card)
       exact disjoint_left.mp hdj hx (hS5_eq ▸ hAc ▸ hS'_cov A hx)
     exact (card_le_card hsub).trans (by simp)
   have hsum_eq4 : ∑ i : Fin 4, (L3.attach.filter fun A : ↑L3 => c3 A = ⟨(col4 i).1, by omega⟩ /\ v0 ∉ A.1).card = 4 := by
     have hfib : (L3.attach.filter fun A : ↑L3 => v0 ∉ A.1).card =
         ∑ c : Fin 6, (L3.attach.filter fun A : ↑L3 => c3 A = c /\ v0 ∉ A.1).card := by
       rw [← card_biUnion]
       . congr 1; ext A; simp only [mem_filter, mem_attach, true_and, mem_biUnion, mem_univ]
         exact ⟨fun h => ⟨c3 A, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
       . intro a _ b _ hab; exact disjoint_left.mpr fun A h1 h2 => hab ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
     have hsum6 : ∑ c : Fin 6, (L3.attach.filter fun A : ↑L3 => c3 A = c /\ v0 ∉ A.1).card =
         (L3.attach.filter fun A : ↑L3 => c3 A = 5 /\ v0 ∉ A.1).card +
         (L3.attach.filter fun A : ↑L3 => c3 A = ⟨c0.1, by omega⟩ /\ v0 ∉ A.1).card +
         ∑ i : Fin 4, (L3.attach.filter fun A : ↑L3 => c3 A = ⟨(col4 i).1, by omega⟩ /\ v0 ∉ A.1).card := by
       rw [Fin.sum_univ_castSucc]
       have hcast : ∀ c : Fin 5, Fin.castSucc c = (⟨c.1, by omega⟩ : Fin 6) := fun _ => rfl
       have h5 : (Fin.last 5 : Fin 6) = 5 := rfl
       rw [h5]; simp_rw [hcast]
       rw [Fin.sum_univ_succAbove _ c0]; ring
     have hsum_le4 : ∑ i : Fin 4, (L3.attach.filter fun A : ↑L3 => c3 A = ⟨(col4 i).1, by omega⟩ /\ v0 ∉ A.1).card <= 4 := by
       calc _ <= ∑ _i : Fin 4, 1 := sum_le_sum fun i _ => hle1 i
         _ = 4 := by simp
     omega
   have heq1 : ∀ i : Fin 4, (L3.attach.filter fun A : ↑L3 => c3 A = ⟨(col4 i).1, by omega⟩ /\ v0 ∉ A.1).card = 1 := fun i => by
     by_contra hne
     have h0 : (L3.attach.filter fun A : ↑L3 => c3 A = ⟨(col4 i).1, by omega⟩ /\ v0 ∉ A.1).card = 0 := by have := hle1 i; omega
     have hrest : ∑ j ∈ univ.erase i, (L3.attach.filter fun A : ↑L3 => c3 A = ⟨(col4 j).1, by omega⟩ /\ v0 ∉ A.1).card <= 3 := by
       calc _ <= ∑ _j ∈ univ.erase i, 1 := sum_le_sum fun j _ => hle1 j
         _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
     have hsp := add_sum_erase univ (fun j : Fin 4 => (L3.attach.filter fun A : ↑L3 => c3 A = ⟨(col4 j).1, by omega⟩ /\ v0 ∉ A.1).card) (mem_univ i)
     omega
   intro i
   obtain ⟨cs, hcs⟩ := hstar_surj (col4 i)
   have hcs_eq : c3 ⟨sOf cs, hsOf_mem cs⟩ = ⟨(col4 i).1, by omega⟩ := Fin.ext (congrArg (fun x : Fin 5 => x.1) hcs)
   obtain ⟨At, hAt_eq⟩ := card_eq_one.mp (heq1 i)
   have hAt_mem : At ∈ L3.attach.filter fun A : ↑L3 => c3 A = ⟨(col4 i).1, by omega⟩ /\ v0 ∉ A.1 := hAt_eq ▸ mem_singleton_self At
   have hAt_c := (mem_filter.mp hAt_mem).2.1
   have hAt_nv0 := (mem_filter.mp hAt_mem).2.2
   have hne : (⟨sOf cs, hsOf_mem cs⟩ : ↑L3) ≠ At := fun h => hAt_nv0 (h ▸ hsOf_v0 cs)
   have hdj : Disjoint (sOf cs) At.1 := disjoint_iff_inter_eq_empty.mpr (by
     by_contra hne'; exact hc3 _ _ hne (nonempty_iff_ne_empty.mpr hne') (hcs_eq.trans hAt_c.symm))
   have hsub1 : sOf cs ∪ At.1 ⊆ S4 i :=
     union_subset (by rw [show S4 i = S' ⟨(col4 i).1, by omega⟩ from rfl, ← hcs_eq]; exact hS'_cov ⟨sOf cs, hsOf_mem cs⟩)
       (by rw [show S4 i = S' ⟨(col4 i).1, by omega⟩ from rfl, ← hAt_c]; exact hS'_cov At)
   have hsub2 : S4 i ⊆ sOf cs ∪ At.1 := fun v hv => by
     obtain ⟨A, hAc, hvA⟩ := hS'_mem ⟨(col4 i).1, by omega⟩ v hv
     by_cases hv0A : v0 ∈ A.1
     . have hA_eq : A = ⟨sOf cs, hsOf_mem cs⟩ := by
         by_contra hne'; exact hc3 A _ hne' ⟨v0, mem_inter.mpr ⟨hv0A, hsOf_v0 cs⟩⟩ (hAc.trans hcs_eq.symm)
       have hAv : A.1 = sOf cs := congrArg Subtype.val hA_eq
       exact mem_union_left _ (hAv ▸ hvA)
     . have hA_eq : A = At := mem_singleton.mp (hAt_eq ▸ mem_filter.mpr ⟨mem_attach _ _, hAc, hv0A⟩)
       have hAv : A.1 = At.1 := congrArg Subtype.val hA_eq
       exact mem_union_right _ (hAv ▸ hvA)
   have hEq : S4 i = sOf cs ∪ At.1 := Subset.antisymm hsub2 hsub1
   have hc6 : (S4 i).card = 6 := by rw [hEq, card_union_of_disjoint hdj, hcard3 _ (hsOf_mem cs), hcard3 _ At.2]
   exact ⟨cs, At.1, hcs_eq, At.2, hAt_nv0, hAt_c, hdj, hEq, hc6⟩
 have hS4_props : ∀ i : Fin 4, (S4 i).card = 6 /\ v0 ∈ S4 i /\ (act ∩ S4 i).card <= 5 /\ (act ∩ S4 i ∩ t5).card <= 1 := fun i => by
   obtain ⟨cs, ti, _, _, _, _, _, hEq, hc6⟩ := hS4_decomp i
   have hv0i : v0 ∈ S4 i := hEq ▸ mem_union_left _ (hsOf_v0 cs)
   have hle5 : (act ∩ S4 i).card <= 5 := by
     have hsub : act ∩ S4 i ⊆ (S4 i).erase v0 := fun v hv =>
       mem_erase.mpr ⟨(mem_erase.mp (hact_sub_U12 (mem_inter.mp hv).1)).1, (mem_inter.mp hv).2⟩
     exact (card_le_card hsub).trans (by rw [card_erase_of_mem hv0i, hc6])
   have ht5_le1 : (act ∩ S4 i ∩ t5).card <= 1 := by
     obtain ⟨xa, hxa⟩ := hxa_ne; obtain ⟨xb, hxb⟩ := hxb_ne
     have hxab : xa ≠ xb := fun h => disjoint_left.mp hd_ab (mem_inter.mp hxa).1 (h ▸ (mem_inter.mp hxb).1)
     have hna : xa ∉ act ∩ S4 i ∩ t5 := fun h => by
       have hv_act := (mem_inter.mp (mem_inter.mp h).1).1
       have hv_Si := (mem_inter.mp (mem_inter.mp h).1).2
       obtain ⟨Ai, hAi_c, hxa_Ai⟩ := hS'_mem ⟨(col4 i).1, by omega⟩ xa hv_Si
       have hne1 : Ai.1 ≠ t_a := fun he => by
         have : c3 Ai = ⟨c0.1, by omega⟩ := (congrArg c3 (Subtype.ext he : Ai = ⟨t_a, hta⟩)).trans hta_c
         exact Fin.succAbove_ne c0 i (Fin.ext (congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans this)))
       have hne2 : Ai.1 ≠ t5 := fun he => by
         have : c3 Ai = 5 := (congrArg c3 (Subtype.ext he : Ai = ⟨t5, ht5⟩)).trans ht5_c
         have := congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans this); dsimp only at this; omega
       have hne3 : t_a ≠ t5 := fun he => by
         have : c3 ⟨t_a, hta⟩ = 5 := (congrArg c3 (Subtype.ext he : (⟨t_a, hta⟩ : ↑L3) = ⟨t5, ht5⟩)).trans ht5_c
         have := congrArg (fun x : Fin 6 => x.1) (hta_c.symm.trans this); dsimp only at this; omega
       have hsub : ({Ai.1, t_a, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => xa ∈ b := by
         intro b hb; simp only [mem_insert, mem_singleton] at hb
         rcases hb with rfl | rfl | rfl
         . exact mem_filter.mpr ⟨Ai.2, hxa_Ai⟩
         . exact mem_filter.mpr ⟨hta, (mem_inter.mp hxa).1⟩
         . exact mem_filter.mpr ⟨ht5, (mem_inter.mp hxa).2⟩
       have h3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at h3
       change 3 <= d3 xa at h3; have := (mem_filter.mp hv_act).2; omega
     have hnb : xb ∉ act ∩ S4 i ∩ t5 := fun h => by
       have hv_act := (mem_inter.mp (mem_inter.mp h).1).1
       have hv_Si := (mem_inter.mp (mem_inter.mp h).1).2
       obtain ⟨Ai, hAi_c, hxb_Ai⟩ := hS'_mem ⟨(col4 i).1, by omega⟩ xb hv_Si
       have hne1 : Ai.1 ≠ t_b := fun he => by
         have : c3 Ai = ⟨c0.1, by omega⟩ := (congrArg c3 (Subtype.ext he : Ai = ⟨t_b, htb⟩)).trans htb_c
         exact Fin.succAbove_ne c0 i (Fin.ext (congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans this)))
       have hne2 : Ai.1 ≠ t5 := fun he => by
         have : c3 Ai = 5 := (congrArg c3 (Subtype.ext he : Ai = ⟨t5, ht5⟩)).trans ht5_c
         have := congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans this); dsimp only at this; omega
       have hne3 : t_b ≠ t5 := fun he => by
         have : c3 ⟨t_b, htb⟩ = 5 := (congrArg c3 (Subtype.ext he : (⟨t_b, htb⟩ : ↑L3) = ⟨t5, ht5⟩)).trans ht5_c
         have := congrArg (fun x : Fin 6 => x.1) (htb_c.symm.trans this); dsimp only at this; omega
       have hsub : ({Ai.1, t_b, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => xb ∈ b := by
         intro b hb; simp only [mem_insert, mem_singleton] at hb
         rcases hb with rfl | rfl | rfl
         . exact mem_filter.mpr ⟨Ai.2, hxb_Ai⟩
         . exact mem_filter.mpr ⟨htb, (mem_inter.mp hxb).1⟩
         . exact mem_filter.mpr ⟨ht5, (mem_inter.mp hxb).2⟩
       have h3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at h3
       change 3 <= d3 xb at h3; have := (mem_filter.mp hv_act).2; omega
     have hsub : act ∩ S4 i ∩ t5 ⊆ (t5.erase xa).erase xb := fun v hv =>
       mem_erase.mpr ⟨fun h => hnb (h ▸ hv), mem_erase.mpr ⟨fun h => hna (h ▸ hv), (mem_inter.mp hv).2⟩⟩
     exact (card_le_card hsub).trans (by
       rw [card_erase_of_mem (mem_erase.mpr ⟨hxab.symm, (mem_inter.mp hxb).2⟩),
         card_erase_of_mem (mem_inter.mp hxa).2, hcard3 t5 ht5])
   exact ⟨hc6, hv0i, hle5, ht5_le1⟩
 have hS4_inter : ∀ i j : Fin 4, i ≠ j ->
     (((S4 i ∩ S4 j).erase v0) ∩ (Vstar ∩ act)).card <= 2 /\
     (((S4 i ∩ S4 j).erase v0) ∩ OutStar).card <= 1 /\
     ((S4 i ∩ S4 j).erase v0).card <= 3 := fun i j hij => by
   obtain ⟨cs1, t1, hcs1, ht1L, ht1nv0, ht1c, _, hEq1, _⟩ := hS4_decomp i
   obtain ⟨cs2, t2, hcs2, ht2L, ht2nv0, ht2c, _, hEq2, _⟩ := hS4_decomp j
   have hcol_ne : col4 i ≠ col4 j := fun h => hij (Fin.succAbove_right_injective h)
   have hcs12 : cs1 ≠ cs2 := fun h => hcol_ne (Fin.ext (congrArg (fun x : Fin 6 => x.1) (hcs1.symm.trans (h ▸ hcs2))))
   have ht12 : t1 ≠ t2 := fun h => hcol_ne (Fin.ext (congrArg (fun x : Fin 6 => x.1)
     (ht1c.symm.trans ((congrArg c3 (Subtype.ext h : (⟨t1, ht1L⟩ : ↑L3) = ⟨t2, ht2L⟩)).trans ht2c))))
   have hs12_e : (sOf cs1 ∩ sOf cs2).erase v0 = ∅ := by
     ext v; simp only [mem_erase, mem_inter, notMem_empty, iff_false, not_and]
     intro hvne hv1 hv2
     have hsub : ({v0, v} : (Finset (Fin 13))) ⊆ sOf cs1 ∩ sOf cs2 :=
       insert_subset (mem_inter.mpr ⟨hsOf_v0 cs1, hsOf_v0 cs2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1, hv2⟩))
     have hle := (card_le_card hsub).trans (hlin _ (hsOf_mem cs1) _ (hsOf_mem cs2) (fun h => hcs12 (hsOf_inj h)))
     rw [card_pair hvne.symm] at hle; omega
   have hst12 : (sOf cs1 ∩ t2).card <= 1 := hlin _ (hsOf_mem cs1) t2 ht2L (fun h => ht2nv0 (h ▸ hsOf_v0 cs1))
   have hts12 : (t1 ∩ sOf cs2).card <= 1 := hlin t1 ht1L _ (hsOf_mem cs2) (fun h => ht1nv0 (h ▸ hsOf_v0 cs2))
   have htt12 : (t1 ∩ t2).card <= 1 := hlin t1 ht1L t2 ht2L ht12
   have hsub : (S4 i ∩ S4 j).erase v0 ⊆ (sOf cs1 ∩ t2) ∪ (t1 ∩ sOf cs2) ∪ (t1 ∩ t2) := fun v hv => by
     have hvne := (mem_erase.mp hv).1
     have h1 := hEq1 ▸ (mem_inter.mp (mem_erase.mp hv).2).1
     have h2 := hEq2 ▸ (mem_inter.mp (mem_erase.mp hv).2).2
     rcases mem_union.mp h1 with h1s | h1t <;> rcases mem_union.mp h2 with h2s | h2t
     . exfalso; have : v ∈ (sOf cs1 ∩ sOf cs2).erase v0 := mem_erase.mpr ⟨hvne, mem_inter.mpr ⟨h1s, h2s⟩⟩
       rw [hs12_e] at this; exact notMem_empty _ this
     . exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h1s, h2t⟩))
     . exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h1t, h2s⟩))
     . exact mem_union_right _ (mem_inter.mpr ⟨h1t, h2t⟩)
   have hle3 : ((S4 i ∩ S4 j).erase v0).card <= 3 :=
     (card_le_card hsub).trans ((card_union_le _ _).trans (by have := card_union_le (sOf cs1 ∩ t2) (t1 ∩ sOf cs2); omega))
   have hO_le1 : (((S4 i ∩ S4 j).erase v0) ∩ OutStar).card <= 1 := by
     have hsubO : ((S4 i ∩ S4 j).erase v0) ∩ OutStar ⊆ t1 ∩ t2 := fun v hv => by
       have hvne := (mem_erase.mp (mem_inter.mp hv).1).1
       have hnV := (mem_sdiff.mp (mem_inter.mp hv).2).2
       rcases mem_union.mp (hsub (mem_inter.mp hv).1) with h12' | h3
       . rcases mem_union.mp h12' with h1 | h2
         . exact absurd (mem_erase.mpr ⟨hvne, mem_biUnion.mpr ⟨cs1, mem_univ _, (mem_inter.mp h1).1⟩⟩) hnV
         . exact absurd (mem_erase.mpr ⟨hvne, mem_biUnion.mpr ⟨cs2, mem_univ _, (mem_inter.mp h2).2⟩⟩) hnV
       . exact h3
     exact (card_le_card hsubO).trans htt12
   have hV_le2 : (((S4 i ∩ S4 j).erase v0) ∩ (Vstar ∩ act)).card <= 2 := by
     have hsubV : ((S4 i ∩ S4 j).erase v0) ∩ (Vstar ∩ act) ⊆ (sOf cs1 ∩ t2) ∪ (t1 ∩ sOf cs2) := fun v hv => by
       rcases mem_union.mp (hsub (mem_inter.mp hv).1) with h12' | h3
       . exact h12'
       . exfalso
         obtain ⟨cv, _, hv_scv⟩ := mem_biUnion.mp (mem_erase.mp (mem_inter.mp (mem_inter.mp hv).2).1).2
         have hne1 : sOf cv ≠ t1 := fun h => ht1nv0 (h ▸ hsOf_v0 cv)
         have hne2 : sOf cv ≠ t2 := fun h => ht2nv0 (h ▸ hsOf_v0 cv)
         have hsub3 : ({sOf cv, t1, t2} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
           intro b hb; simp only [mem_insert, mem_singleton] at hb
           rcases hb with rfl | rfl | rfl
           . exact mem_filter.mpr ⟨hsOf_mem cv, hv_scv⟩
           . exact mem_filter.mpr ⟨ht1L, (mem_inter.mp h3).1⟩
           . exact mem_filter.mpr ⟨ht2L, (mem_inter.mp h3).2⟩
         have h3 := card_le_card hsub3
         rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair ht12] at h3
         change 3 <= d3 v at h3; have := (mem_filter.mp (mem_inter.mp (mem_inter.mp hv).2).2).2; omega
     exact (card_le_card hsubV).trans ((card_union_le _ _).trans (by omega))
   exact ⟨hV_le2, hO_le1, hle3⟩
 have hforb4'_eq : ∀ v : Fin 13, (forb4' v).card = (univ.filter fun c : Fin 5 => c ≠ c0 /\ v ∈ S' ⟨c.1, by omega⟩).card := fun v => by
   have heq : (forb4' v).image col4 = univ.filter fun c : Fin 5 => c ≠ c0 /\ v ∈ S' ⟨c.1, by omega⟩ := by
     ext c; simp only [mem_image, mem_filter, mem_univ, true_and, forb4', S4]
     constructor
     . rintro ⟨i, hi, rfl⟩; exact ⟨Fin.succAbove_ne c0 i, hi⟩
     . rintro ⟨hne, hv⟩; obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne; exact ⟨i, hv, rfl⟩
   rw [← heq, card_image_of_injective _ Fin.succAbove_right_injective]
 have hforb4'_le_d3 : ∀ v : Fin 13, (forb4' v).card <= d3 v := fun v => by
   let C6 := univ.filter fun c : Fin 6 => v ∈ S' c
   have hmap : ∀ c ∈ C6, ∃ A : ↑L3, c3 A = c /\ v ∈ A.1 := fun c hc => hS'_mem c v (mem_filter.mp hc).2
   have hC6_le : C6.card <= d3 v := card_le_card_of_injOn
     (fun c => if h : c ∈ C6 then (hmap c h).choose.1 else ∅)
     (fun c hc => by
       have hc' := mem_coe.mp hc; dsimp only; rw [dif_pos hc']
       exact mem_coe.mpr (mem_filter.mpr ⟨(hmap c hc').choose.2, (hmap c hc').choose_spec.2⟩))
     (fun c1 h1 c2 h2 heq => by
       have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
       dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
       have hAeq : (hmap c1 h1').choose = (hmap c2 h2').choose := Subtype.ext heq
       rw [← (hmap c1 h1').choose_spec.1, ← (hmap c2 h2').choose_spec.1, hAeq])
   have hinj : Function.Injective (fun i : Fin 4 => (⟨(col4 i).1, by omega⟩ : Fin 6)) := fun a b h =>
     Fin.succAbove_right_injective (Fin.ext (congrArg (fun x : Fin 6 => x.1) h))
   have hsub : (forb4' v).image (fun i : Fin 4 => (⟨(col4 i).1, by omega⟩ : Fin 6)) ⊆ C6 := fun c hc => by
     obtain ⟨i, hi, rfl⟩ := mem_image.mp hc; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
   have := (card_le_card hsub).trans hC6_le
   rwa [card_image_of_injective _ hinj] at this
 have hrem_le3 : ∀ v : Fin 13, rem v <= 3 := fun v => by
   dsimp only [rem, need]
   by_cases hv : d3 v <= 2
   . rw [if_pos hv]
     have hv_act : v ∈ act := mem_filter.mpr ⟨mem_univ v, hv⟩
     by_cases h0 : d3 v = 0
     . have hnt5 : v ∉ t5 := fun h => by have : 1 <= d3 v := card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5, h⟩⟩; omega
       rw [if_pos (hD0_t2 v hv_act h0), if_pos (hD0_Abig v hv_act h0),
         if_pos (hAlast_d1 v (mem_sdiff.mpr ⟨hv_act, hnt5⟩) (by omega))]; omega
     . by_cases h1 : d3 v = 1
       . by_cases ht5v : v ∈ t5
         . have hvO : v ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hv_act, fun hV => by
             obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hV).2
             have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
             have hsub : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
               insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, ht5v⟩))
             have h2 := card_le_card hsub; rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega⟩
           rw [if_pos (hOA_t2 (mem_inter.mpr ⟨hvO, hv_act⟩))]; omega
         . rw [if_pos (hAlast_d1 v (mem_sdiff.mpr ⟨hv_act, ht5v⟩) (by omega))]; omega
       . omega
   . rw [if_neg hv]; omega
 let B3 := act.filter fun v => v ∉ A_last /\ 1 <= rem v /\ ¬ (v ∈ Vstar /\ v ∈ tight2)
 have hnotG4_le2 : ∀ v ∈ act, v ∉ Good4 -> rem v <= 2 := fun v hv hnG => by
   by_contra hgt; push Not at hgt
   have h3 : rem v = 3 := by have := hrem_le3 v; omega
   exact hnG (mem_filter.mpr ⟨hv, Or.inl h3⟩)
 have hnotG4_r2_B3 : ∀ v ∈ act, v ∉ Good4 -> rem v = 2 -> v ∈ B3 := fun v hv hnG hr2 => by
   refine mem_filter.mpr ⟨hv, fun hAl => hnG (mem_filter.mpr ⟨hv, Or.inr (Or.inl ⟨hr2, hAl⟩)⟩), by omega, fun ⟨hV, ht2⟩ => ?_⟩
   have hd : d3 v <= 2 := (mem_filter.mp hv).2
   have hge1 : 1 <= d3 v := hVstar_ge1 v hV
   have hd1 : d3 v = 1 := by
     dsimp only [rem, need] at hr2; rw [if_pos hd, if_pos ht2] at hr2; omega
   have hnt5 : v ∉ t5 := fun h5 => by
     obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hV).2
     have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
     have hsub : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
       insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, h5⟩))
     have h2 := card_le_card hsub; rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
   exact hnG (mem_filter.mpr ⟨hv, Or.inr (Or.inl ⟨hr2, hAlast_d1 v (mem_sdiff.mpr ⟨hv, hnt5⟩) (by omega)⟩)⟩)
 let B3_2 := B3.filter fun v => rem v = 2
 have hB3_2_le4 : B3_2.card <= 4 := by
   have h1 : 2 * B3_2.card <= ∑ v ∈ B3, rem v := by
     calc 2 * B3_2.card = ∑ _v ∈ B3_2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
       _ = ∑ v ∈ B3_2, rem v := sum_congr rfl fun v hv => (mem_filter.mp hv).2.symm
       _ <= ∑ v ∈ B3, rem v := sum_le_sum_of_subset (filter_subset _ _)
   change ∑ v ∈ B3, rem v <= 8 at hB3_sum_le8; omega
 let F2 := act.filter fun v => (forb4' v).card = 2
 have hF2_sd_le2 : (F2 \ A_last).card <= 2 := by
   have heq : F2 = act.filter fun v => (univ.filter fun c : Fin 5 => c ≠ c0 /\ v ∈ S' ⟨c.1, by omega⟩).card = 2 := by
     ext v; simp only [mem_filter, F2, hforb4'_eq]
   rw [heq]; exact hF2_sdiff_le2
 let S_4 := act.filter fun v => rem v + (forb4' v).card = 4
 have hS4_notG4_sub : S_4 \ Good4 ⊆ F2 \ A_last := fun v hv => by
   have hvS4 := (mem_sdiff.mp hv).1; have hnG := (mem_sdiff.mp hv).2
   have hv_act := (mem_filter.mp hvS4).1; have hsum4 := (mem_filter.mp hvS4).2
   have hr_le2 := hnotG4_le2 v hv_act hnG
   have hf_le2 : (forb4' v).card <= 2 := (hforb4'_le_d3 v).trans (mem_filter.mp hv_act).2
   have hr2 : rem v = 2 := by omega
   have hf2 : (forb4' v).card = 2 := by omega
   have hvB3 := hnotG4_r2_B3 v hv_act hnG hr2
   exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv_act, hf2⟩, (mem_filter.mp hvB3).2.1⟩
 have hS4_le4 : S_4.card <= 4 := by
   let S4_1 := S_4.filter fun v => d3 v = 1
   let S4_2 := S_4.filter fun v => d3 v = 2
   have hS4_sp : S_4 = S4_1 ∪ S4_2 := by
     ext v; simp only [mem_union, mem_filter, S4_1, S4_2]
     constructor
     . intro hv
       have hd : d3 v <= 2 := (mem_filter.mp (mem_filter.mp hv).1).2
       have h4 := (mem_filter.mp hv).2
       have hfb := hforb4'_le_d3 v
       have hrl := hrem_le3 v
       by_cases h0 : d3 v = 0
       . exfalso; omega
       . by_cases h1 : d3 v = 1
         . exact Or.inl ⟨hv, h1⟩
         . exact Or.inr ⟨hv, by omega⟩
     . rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
   have hdj12 : Disjoint S4_1 S4_2 := disjoint_left.mpr fun v h1 h2 => by
     have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
   have hS4_2_sub : S4_2 ⊆ F2 \ A_last := fun v hv => by
     have hvS4 := (mem_filter.mp hv).1; have hd2 := (mem_filter.mp hv).2
     have hv_act := (mem_filter.mp hvS4).1; have h4 := (mem_filter.mp hvS4).2
     have hfb : (forb4' v).card <= 2 := (hforb4'_le_d3 v).trans (le_of_eq hd2)
     have hr2 : rem v <= 2 := by dsimp only [rem, need]; rw [if_pos (by omega : d3 v <= 2)]; omega
     have hna : v ∉ A_last := fun hA => by dsimp only [rem, need] at h4; rw [if_pos (by omega : d3 v <= 2), if_pos hA] at h4; omega
     exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv_act, by omega⟩, hna⟩
   have hS4_2_le2 : S4_2.card <= 2 := (card_le_card hS4_2_sub).trans hF2_sd_le2
   have hS4_1_props : ∀ v ∈ S4_1, v ∈ (act.filter fun w => d3 w = 1 /\ w ∈ Vstar) \ S' ⟨c0.1, by omega⟩ /\ v ∉ A_big := fun v hv => by
     have hvS4 := (mem_filter.mp hv).1; have hd1 := (mem_filter.mp hv).2
     have hv_act := (mem_filter.mp hvS4).1; have h4 := (mem_filter.mp hvS4).2
     have hfb1 : (forb4' v).card = 1 := by have := hforb4'_le_d3 v; have := hrem_le3 v; omega
     have hr3 : rem v = 3 := by omega
     obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (forb4' v).card)
     have hv_Si : v ∈ S4 i := (mem_filter.mp hi).2
     have hna_t5 : v ∉ t5 := fun h5 => by
       obtain ⟨Ai, hAi_c, hv_Ai⟩ := hS'_mem ⟨(col4 i).1, by omega⟩ v hv_Si
       have hne : Ai.1 ≠ t5 := fun he => by
         have : c3 Ai = 5 := (congrArg c3 (Subtype.ext he : Ai = ⟨t5, ht5⟩)).trans ht5_c
         have := congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans this); dsimp only at this; omega
       have hsub : ({Ai.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
         insert_subset (mem_filter.mpr ⟨Ai.2, hv_Ai⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, h5⟩))
       have h2 := card_le_card hsub; rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
     have hAl : v ∈ A_last := hAlast_d1 v (mem_sdiff.mpr ⟨hv_act, hna_t5⟩) (by omega)
     have hnB : v ∉ A_big := fun hB => by
       dsimp only [rem, need] at hr3; rw [if_pos (by omega : d3 v <= 2), hd1, if_pos hB, if_pos hAl] at hr3; omega
     have hnt2 : v ∉ tight2 := fun ht => by
       dsimp only [rem, need] at hr3; rw [if_pos (by omega : d3 v <= 2), hd1, if_pos ht, if_pos hAl] at hr3; omega
     have hvV : v ∈ Vstar := by
       by_contra hnV
       exact hnt2 (hOA_t2 (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hact_sub_U12 hv_act, hnV⟩, hv_act⟩))
     have hnc0 : v ∉ S' ⟨c0.1, by omega⟩ := fun hc0 => by
       obtain ⟨Ai, hAi_c, hv_Ai⟩ := hS'_mem ⟨(col4 i).1, by omega⟩ v hv_Si
       obtain ⟨A0, hA0_c, hv_A0⟩ := hS'_mem ⟨c0.1, by omega⟩ v hc0
       have hne : Ai.1 ≠ A0.1 := fun he =>
         Fin.succAbove_ne c0 i (Fin.ext (congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans ((congrArg c3 (Subtype.ext he)).trans hA0_c))))
       have hsub : ({Ai.1, A0.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
         insert_subset (mem_filter.mpr ⟨Ai.2, hv_Ai⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨A0.2, hv_A0⟩))
       have h2 := card_le_card hsub; rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
     exact ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv_act, hd1, hvV⟩, hnc0⟩, hnB⟩
   by_cases h1e : S4_1.card = 0
   . rw [hS4_sp, card_union_of_disjoint hdj12]; omega
   ·
     have hAbig_ge2 : 2 <= A_big.card := hAbig_ge2_of S4_1 hS4_1_props (by omega)
     have hdj_AB_1 : Disjoint A_big S4_1 := disjoint_left.mpr fun v hA h1 => (hS4_1_props v h1).2 hA
     have hdj_AB_2 : Disjoint A_big S4_2 := disjoint_left.mpr fun v hA h2 => by
       have := hAbig_d3le1 v hA; have := (mem_filter.mp h2).2; omega
     have hsub_u : A_big ∪ (S4_1 ∪ S4_2) ⊆ act :=
       union_subset (hAbig_sub.trans sdiff_subset) (union_subset ((filter_subset _ _).trans (filter_subset _ _)) ((filter_subset _ _).trans (filter_subset _ _)))
     have h1 : 4 * A_big.card <= ∑ v ∈ A_big, (6 - 2 * d3 v) := by
       calc 4 * A_big.card = ∑ _v ∈ A_big, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
         _ <= ∑ v ∈ A_big, (6 - 2 * d3 v) := sum_le_sum fun v hv => by have := hAbig_d3le1 v hv; omega
     have h2 : 4 * S4_1.card <= ∑ v ∈ S4_1, (6 - 2 * d3 v) := by
       calc 4 * S4_1.card = ∑ _v ∈ S4_1, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
         _ <= ∑ v ∈ S4_1, (6 - 2 * d3 v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
     have h3 : 2 * S4_2.card <= ∑ v ∈ S4_2, (6 - 2 * d3 v) := by
       calc 2 * S4_2.card = ∑ _v ∈ S4_2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
         _ <= ∑ v ∈ S4_2, (6 - 2 * d3 v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
     have h4 := sum_le_sum_of_subset hsub_u (f := fun v => 6 - 2 * d3 v)
     rw [sum_union (disjoint_union_right.mpr ⟨hdj_AB_1, hdj_AB_2⟩), sum_union hdj12] at h4
     rw [hS4_sp, card_union_of_disjoint hdj12]; omega
 have hpair_nonG4 : ∀ (Sch : Fin 13 -> Finset (Fin 4)),
     (∀ v, (Sch v).card = rem v) -> (∀ v, Disjoint (Sch v) (forb4' v)) ->
     ∀ c1 c2 c3 c4 : Fin 4, c1 ≠ c2 -> c1 ≠ c3 -> c1 ≠ c4 -> c2 ≠ c3 -> c2 ≠ c4 -> c3 ≠ c4 ->
     ∀ V : Finset (Fin 13), V ⊆ act \ Good4 ->
       (∀ v ∈ V, (c3 ∈ Sch v \/ c3 ∈ forb4' v) /\ (c4 ∈ Sch v \/ c4 ∈ forb4' v)) ->
       (∑ v ∈ V, ((if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0))) <= 6 := by
   intro Sch hSc hSd c1 c2 c3 c4 h12 h13 h14 h23 h24 h34 V hVsub hVblk
   let w : Fin 13 -> ℕ := fun v => (if c1 ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0)
   let S34 := S4 c3 ∩ S4 c4
   let V_i := V ∩ S34
   let V_r := V \ S34
   let V_r1 := V_r.filter fun v => 1 <= w v
   have hVr_sub : V_r1 ⊆ B3_2 \ S34 := fun v hv => by
     have hvVr := (mem_filter.mp hv).1; have hw1 := (mem_filter.mp hv).2
     have hvV := (mem_sdiff.mp hvVr).1; have hnS34 := (mem_sdiff.mp hvVr).2
     have hv_act := (mem_sdiff.mp (hVsub hvV)).1; have hnG := (mem_sdiff.mp (hVsub hvV)).2
     have h34_b := hVblk v hvV
     have h34_S : c3 ∈ Sch v \/ c4 ∈ Sch v := by
       by_contra hnot; push Not at hnot
       have hf3 : c3 ∈ forb4' v := h34_b.1.resolve_left hnot.1
       have hf4 : c4 ∈ forb4' v := h34_b.2.resolve_left hnot.2
       exact hnS34 (mem_inter.mpr ⟨(mem_filter.mp hf3).2, (mem_filter.mp hf4).2⟩)
     have hr2 : rem v = 2 := by
       have hle := hnotG4_le2 v hv_act hnG
       have hge : 2 <= (Sch v).card := by
         rcases h34_S with h3 | h4
         . by_cases h1 : c1 ∈ Sch v
           . have hsub : ({c1, c3} : Finset (Fin 4)) ⊆ Sch v := insert_subset h1 (singleton_subset_iff.mpr h3)
             have := card_le_card hsub; rwa [card_pair h13] at this
           . have h2 : c2 ∈ Sch v := by dsimp only [w] at hw1; rw [if_neg h1] at hw1; split_ifs at hw1 <;> omega
             have hsub : ({c2, c3} : Finset (Fin 4)) ⊆ Sch v := insert_subset h2 (singleton_subset_iff.mpr h3)
             have := card_le_card hsub; rwa [card_pair h23] at this
         . by_cases h1 : c1 ∈ Sch v
           . have hsub : ({c1, c4} : Finset (Fin 4)) ⊆ Sch v := insert_subset h1 (singleton_subset_iff.mpr h4)
             have := card_le_card hsub; rwa [card_pair h14] at this
           . have h2 : c2 ∈ Sch v := by dsimp only [w] at hw1; rw [if_neg h1] at hw1; split_ifs at hw1 <;> omega
             have hsub : ({c2, c4} : Finset (Fin 4)) ⊆ Sch v := insert_subset h2 (singleton_subset_iff.mpr h4)
             have := card_le_card hsub; rwa [card_pair h24] at this
       rw [hSc v] at hge; omega
     exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hnotG4_r2_B3 v hv_act hnG hr2, hr2⟩, hnS34⟩
   have hVr_w_le1 : ∀ v ∈ V_r, w v <= 1 := fun v hv => by
     by_contra hgt; push Not at hgt
     have hvV := (mem_sdiff.mp hv).1; have hnS34 := (mem_sdiff.mp hv).2
     have h1 : c1 ∈ Sch v := by dsimp only [w] at hgt; split_ifs at hgt <;> omega
     have h2 : c2 ∈ Sch v := by dsimp only [w] at hgt; split_ifs at hgt <;> omega
     have hr_le2 := hnotG4_le2 v (mem_sdiff.mp (hVsub hvV)).1 (mem_sdiff.mp (hVsub hvV)).2
     have h34_b := hVblk v hvV
     have hn3 : c3 ∉ Sch v := fun h3 => by
       have hsub : ({c1, c2, c3} : Finset (Fin 4)) ⊆ Sch v :=
         insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h3))
       have h3c := card_le_card hsub; rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23, hSc v] at h3c; omega
     have hn4 : c4 ∉ Sch v := fun h4 => by
       have hsub : ({c1, c2, c4} : Finset (Fin 4)) ⊆ Sch v :=
         insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h4))
       have h3c := card_le_card hsub; rw [card_insert_of_notMem (by simp [h12, h14]), card_pair h24, hSc v] at h3c; omega
     exact hnS34 (mem_inter.mpr ⟨(mem_filter.mp (h34_b.1.resolve_left hn3)).2, (mem_filter.mp (h34_b.2.resolve_left hn4)).2⟩)
   have hsum_Vr : ∑ v ∈ V_r, w v <= (B3_2 \ S34).card := by
     have h1 : ∑ v ∈ V_r, w v = ∑ v ∈ V_r1, w v := by
       rw [← sum_filter_add_sum_filter_not V_r (fun v => 1 <= w v) w]
       have h0 : ∑ v ∈ V_r.filter (fun v => ¬ 1 <= w v), w v = 0 := sum_eq_zero fun v hv => by
         have := (mem_filter.mp hv).2; omega
       rw [h0, add_zero]
     rw [h1]
     calc ∑ v ∈ V_r1, w v <= ∑ _v ∈ V_r1, 1 := sum_le_sum fun v hv => hVr_w_le1 v (mem_filter.mp hv).1
       _ = V_r1.card := by simp
       _ <= (B3_2 \ S34).card := card_le_card hVr_sub
   let V_iV := V_i ∩ Vstar
   let V_iO := V_i ∩ OutStar
   have hVi_sp : V_i = V_iV ∪ V_iO := by
     ext v; simp only [mem_union, mem_inter, V_iV, V_iO, OutStar, mem_sdiff]
     constructor
     . intro hv
       have hvU := hact_sub_U12 (mem_sdiff.mp (hVsub (mem_inter.mp hv).1)).1
       by_cases hV : v ∈ Vstar
       . exact Or.inl ⟨hv, hV⟩
       . exact Or.inr ⟨hv, hvU, hV⟩
     . rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
   have hdj_VO : Disjoint V_iV V_iO := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
   have hViV_le2 : V_iV.card <= 2 := by
     have hsub : V_iV ⊆ (S34.erase v0) ∩ (Vstar ∩ act) := fun v hv => by
       have hvVi := (mem_inter.mp hv).1; have hvV := (mem_inter.mp hv).2
       have hv_act := (mem_sdiff.mp (hVsub (mem_inter.mp hvVi).1)).1
       exact mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (hact_sub_U12 hv_act)).1, (mem_inter.mp hvVi).2⟩, mem_inter.mpr ⟨hvV, hv_act⟩⟩
     exact (card_le_card hsub).trans (hS4_inter c3 c4 h34).1
   let V_iV2 := V_iV.filter fun v => w v = 2
   have hViV2_sub : V_iV2 ⊆ B3_2 ∩ S34 := fun v hv => by
     have hv1 := (mem_filter.mp hv).1; have hw2 := (mem_filter.mp hv).2
     have hvVi := (mem_inter.mp hv1).1
     have hvV := (mem_inter.mp hvVi).1
     have hv_act := (mem_sdiff.mp (hVsub hvV)).1; have hnG := (mem_sdiff.mp (hVsub hvV)).2
     have h1 : c1 ∈ Sch v := by dsimp only [w] at hw2; split_ifs at hw2 <;> omega
     have h2 : c2 ∈ Sch v := by dsimp only [w] at hw2; split_ifs at hw2 <;> omega
     have hr_ge2 : 2 <= rem v := by
       rw [← hSc v]
       have := card_le_card (insert_subset h1 (singleton_subset_iff.mpr h2) : ({c1, c2} : Finset (Fin 4)) ⊆ Sch v)
       rwa [card_pair h12] at this
     have hr2 : rem v = 2 := by have := hnotG4_le2 v hv_act hnG; omega
     exact mem_inter.mpr ⟨mem_filter.mpr ⟨hnotG4_r2_B3 v hv_act hnG hr2, hr2⟩, (mem_inter.mp hvVi).2⟩
   have hsum_ViV : ∑ v ∈ V_iV, w v <= 2 + (B3_2 ∩ S34).card := by
     have hsp := sum_filter_add_sum_filter_not V_iV (fun v => w v = 2) w
     have h2 : ∑ v ∈ V_iV2, w v = 2 * V_iV2.card := by
       rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
     have h1 : ∑ v ∈ V_iV.filter (fun v => ¬ w v = 2), w v <= (V_iV.filter fun v => ¬ w v = 2).card := by
       calc _ <= ∑ _v ∈ V_iV.filter (fun v => ¬ w v = 2), 1 := sum_le_sum fun v hv => by
             have := (mem_filter.mp hv).2; dsimp only [w] at this ⊢; split_ifs at this ⊢ <;> omega
         _ = _ := by simp
     have hcard_sp := card_filter_add_card_filter_not (s := V_iV) (p := fun v => w v = 2)
     have hle_b := card_le_card hViV2_sub
     change ∑ v ∈ V_iV2, w v + ∑ v ∈ V_iV.filter (fun v => ¬ w v = 2), w v = ∑ v ∈ V_iV, w v at hsp
     change V_iV2.card + (V_iV.filter fun v => ¬ w v = 2).card = V_iV.card at hcard_sp
     omega
   let V_iO1 := V_iO.filter fun v => 1 <= w v
   have hViO1_sub_B3 : V_iO1 ⊆ B3 \ B3_2 := fun v hv => by
     have hv1 := (mem_filter.mp hv).1; have hw1 := (mem_filter.mp hv).2
     have hvVi := (mem_inter.mp hv1).1; have hvO := (mem_inter.mp hv1).2
     have hvV := (mem_inter.mp hvVi).1; have hvS34 := (mem_inter.mp hvVi).2
     have hv_act := (mem_sdiff.mp (hVsub hvV)).1
     have hfb2 : 2 <= (forb4' v).card := by
       have hsub : ({c3, c4} : Finset (Fin 4)) ⊆ forb4' v :=
         insert_subset (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hvS34).1⟩)
           (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hvS34).2⟩))
       have := card_le_card hsub; rwa [card_pair h34] at this
     have hd2 : d3 v = 2 := by have := hforb4'_le_d3 v; have := (mem_filter.mp hv_act).2; omega
     have ht2 : v ∈ tight2 := hOA_t2 (mem_inter.mpr ⟨hvO, hv_act⟩)
     have hr_ge1 : 1 <= rem v := by
       rw [← hSc v]
       by_cases h1 : c1 ∈ Sch v
       . exact card_pos.mpr ⟨c1, h1⟩
       . have h2 : c2 ∈ Sch v := by dsimp only [w] at hw1; rw [if_neg h1] at hw1; split_ifs at hw1 <;> omega
         exact card_pos.mpr ⟨c2, h2⟩
     have hr1 : rem v = 1 := by
       dsimp only [rem, need] at hr_ge1 ⊢; rw [if_pos (by omega : d3 v <= 2), hd2, if_pos ht2] at hr_ge1 ⊢; omega
     have hna : v ∉ A_last := fun hA => by
       dsimp only [rem, need] at hr1; rw [if_pos (by omega : d3 v <= 2), hd2, if_pos ht2, if_pos hA] at hr1; omega
     have hnV : v ∉ Vstar := (mem_sdiff.mp hvO).2
     exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv_act, hna, by omega, fun h => hnV h.1⟩, fun h => by have := (mem_filter.mp h).2; omega⟩
   have hViO1_le1 : V_iO1.card <= 1 := by
     have hsub : V_iO1 ⊆ (S34.erase v0) ∩ OutStar := fun v hv => by
       have hv1 := (mem_filter.mp hv).1
       have hvVi := (mem_inter.mp hv1).1; have hvO := (mem_inter.mp hv1).2
       exact mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hvO).1).1, (mem_inter.mp hvVi).2⟩, hvO⟩
     exact (card_le_card hsub).trans (hS4_inter c3 c4 h34).2.1
   have hsum_ViO : ∑ v ∈ V_iO, w v <= V_iO1.card := by
     have hsp := sum_filter_add_sum_filter_not V_iO (fun v => 1 <= w v) w
     have h0 : ∑ v ∈ V_iO.filter (fun v => ¬ 1 <= w v), w v = 0 := sum_eq_zero fun v hv => by have := (mem_filter.mp hv).2; omega
     have hle1 : ∀ v ∈ V_iO1, w v <= 1 := fun v hv => by
       have h1 : v ∈ B3 \ B3_2 := hViO1_sub_B3 hv
       have hr1 : rem v = 1 := by
         have hv1 := (mem_filter.mp hv).1; have hvO := (mem_inter.mp hv1).2
         have hv_act := (mem_sdiff.mp (hVsub (mem_inter.mp (mem_inter.mp hv1).1).1)).1
         have ht2 := hOA_t2 (mem_inter.mpr ⟨hvO, hv_act⟩)
         have hfb2 : 2 <= (forb4' v).card := by
           have hvS34 := (mem_inter.mp (mem_inter.mp hv1).1).2
           have := card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hvS34).1⟩)
             (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hvS34).2⟩)) : ({c3, c4} : Finset (Fin 4)) ⊆ forb4' v)
           rwa [card_pair h34] at this
         have hd2 : d3 v = 2 := by have := hforb4'_le_d3 v; have := (mem_filter.mp hv_act).2; omega
         have hge1 := (mem_filter.mp (mem_sdiff.mp h1).1).2.2.1
         dsimp only [rem, need] at hge1 ⊢; rw [if_pos (by omega : d3 v <= 2), hd2, if_pos ht2] at hge1 ⊢; omega
       by_contra hgt; push Not at hgt
       have hc1 : c1 ∈ Sch v := by dsimp only [w] at hgt; split_ifs at hgt <;> omega
       have hc2 : c2 ∈ Sch v := by dsimp only [w] at hgt; split_ifs at hgt <;> omega
       have h2 := card_le_card (insert_subset hc1 (singleton_subset_iff.mpr hc2) : ({c1, c2} : Finset (Fin 4)) ⊆ Sch v)
       rw [card_pair h12, hSc v] at h2; omega
     rw [h0, add_zero] at hsp; rw [← hsp]
     calc ∑ v ∈ V_iO1, w v <= ∑ _v ∈ V_iO1, 1 := sum_le_sum hle1
       _ = V_iO1.card := by simp
   have hB3_comb : 2 * B3_2.card + V_iO1.card <= 8 := by
     have hdj : Disjoint B3_2 V_iO1 := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (hViO1_sub_B3 h2)).2 h1
     have hsub : B3_2 ∪ V_iO1 ⊆ B3 := union_subset (filter_subset _ _) (hViO1_sub_B3.trans sdiff_subset)
     have h1 : 2 * B3_2.card = ∑ v ∈ B3_2, rem v := by
       rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
     have h2 : V_iO1.card <= ∑ v ∈ V_iO1, rem v := by
       calc V_iO1.card = ∑ _v ∈ V_iO1, 1 := by simp
         _ <= ∑ v ∈ V_iO1, rem v := sum_le_sum fun v hv => (mem_filter.mp (mem_sdiff.mp (hViO1_sub_B3 hv)).1).2.2.1
     have h3 := sum_le_sum_of_subset hsub (f := rem)
     rw [sum_union hdj] at h3
     change ∑ v ∈ B3, rem v <= 8 at hB3_sum_le8; omega
   have hB3_sp := card_sdiff_add_card_inter B3_2 S34
   have hV_sp : ∑ v ∈ V, w v = ∑ v ∈ V_r, w v + (∑ v ∈ V_iV, w v + ∑ v ∈ V_iO, w v) := by
     rw [← sum_union hdj_VO, ← hVi_sp, ← sum_union (disjoint_sdiff_inter V S34), sdiff_union_inter]
   change ∑ v ∈ V, w v <= 6; omega
 have hS4_sum_rem_le12 : ∀ i : Fin 4, ∑ v ∈ act ∩ S4 i, rem v <= 12 := fun i => by
   obtain ⟨cs, ti, _, hti, hti_nv0, hti_c, hdj, hEq, _⟩ := hS4_decomp i
   have hsp : act ∩ S4 i = (act ∩ (sOf cs).erase v0) ∪ (act ∩ ti) := by
     ext v; simp only [mem_inter, mem_union, mem_erase, hEq]
     constructor
     . rintro ⟨hv, hs | ht⟩
       . exact Or.inl ⟨hv, (mem_erase.mp (hact_sub_U12 hv)).1, hs⟩
       . exact Or.inr ⟨hv, ht⟩
     . rintro (⟨hv, _, hs⟩ | ⟨hv, ht⟩)
       . exact ⟨hv, Or.inl hs⟩
       . exact ⟨hv, Or.inr ht⟩
   have hdj_sp : Disjoint (act ∩ (sOf cs).erase v0) (act ∩ ti) :=
     hdj.mono (inter_subset_right.trans (erase_subset _ _)) inter_subset_right
   have hs_le6 : ∑ v ∈ act ∩ (sOf cs).erase v0, rem v <= 6 := by
     have hc2 : (act ∩ (sOf cs).erase v0).card <= 2 :=
       (card_le_card inter_subset_right).trans (by rw [card_erase_of_mem (hsOf_v0 cs), hcard3 _ (hsOf_mem cs)])
     calc ∑ v ∈ act ∩ (sOf cs).erase v0, rem v <= ∑ _v ∈ act ∩ (sOf cs).erase v0, 3 := sum_le_sum fun v _ => hrem_le3 v
       _ = 3 * (act ∩ (sOf cs).erase v0).card := by rw [sum_const, smul_eq_mul, mul_comm]
       _ <= 6 := by omega
   have hti_le2 : ∀ v ∈ act ∩ ti, rem v <= 2 := fun v hv => by
     have hv_act := (mem_inter.mp hv).1; have hv_ti := (mem_inter.mp hv).2
     have hd := (mem_filter.mp hv_act).2
     by_cases hvV : v ∈ Vstar
     . obtain ⟨cv, _, hv_scv⟩ := mem_biUnion.mp (mem_erase.mp hvV).2
       have hne : sOf cv ≠ ti := fun h => hti_nv0 (h ▸ hsOf_v0 cv)
       have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hv_scv⟩)
         (singleton_subset_iff.mpr (mem_filter.mpr ⟨hti, hv_ti⟩)) : ({sOf cv, ti} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
       rw [card_pair hne] at h2; change 2 <= d3 v at h2
       dsimp only [rem, need]; rw [if_pos hd]; omega
     . have hvO : v ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hv_act, hvV⟩
       have ht2 : v ∈ tight2 := hOA_t2 (mem_inter.mpr ⟨hvO, hv_act⟩)
       have hge1 : 1 <= d3 v := card_pos.mpr ⟨ti, mem_filter.mpr ⟨hti, hv_ti⟩⟩
       by_cases h5 : v ∈ t5
       . have hne : ti ≠ t5 := fun he => by
           have : c3 ⟨ti, hti⟩ = 5 := (congrArg c3 (Subtype.ext he : (⟨ti, hti⟩ : ↑L3) = ⟨t5, ht5⟩)).trans ht5_c
           have := congrArg (fun x : Fin 6 => x.1) (hti_c.symm.trans this); dsimp only at this; omega
         have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨hti, hv_ti⟩)
           (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, h5⟩)) : ({ti, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
         rw [card_pair hne] at h2; change 2 <= d3 v at h2
         dsimp only [rem, need]; rw [if_pos hd]; omega
       . by_cases hd1 : d3 v = 1
         . have hAl := hAlast_d1 v (mem_sdiff.mpr ⟨hv_act, h5⟩) (by omega)
           dsimp only [rem, need]; rw [if_pos hd, hd1, if_pos ht2, if_pos hAl]; omega
         . dsimp only [rem, need]; rw [if_pos hd]; omega
   have hti_le6 : ∑ v ∈ act ∩ ti, rem v <= 6 := by
     have hc3 : (act ∩ ti).card <= 3 := (card_le_card inter_subset_right).trans (by rw [hcard3 ti hti])
     calc ∑ v ∈ act ∩ ti, rem v <= ∑ _v ∈ act ∩ ti, 2 := sum_le_sum hti_le2
       _ = 2 * (act ∩ ti).card := by rw [sum_const, smul_eq_mul, mul_comm]
       _ <= 6 := by omega
   rw [hsp, sum_union hdj_sp]; omega
 refine ⟨hS4_props, hS4_inter, hrem_le3, fun Sch hSc hSd hcut => ?_⟩
 let f : Fin 4 -> Finset (Fin 13) := fun i => univ.filter fun v => i ∈ Sch v
 have hsum_loads : ∑ i : Fin 4, (f i).card = ∑ v ∈ act, rem v := by
   have h1 : ∑ i : Fin 4, (f i).card = ∑ v : Fin 13, (Sch v).card := by
     simp_rw [f, card_filter]; rw [sum_comm]
     refine sum_congr rfl fun v _ => ?_
     rw [← card_filter]; congr 1; ext i; simp
   rw [h1]
   have h0 : ∀ v : Fin 13, v ∉ act -> (Sch v).card = 0 := fun v hv => by
     rw [hSc v]; dsimp only [rem, need]; rw [if_neg (fun hd => hv (mem_filter.mpr ⟨mem_univ v, hd⟩))]; omega
   rw [← sum_subset (subset_univ act) (fun v _ hv => h0 v hv)]
   exact sum_congr rfl fun v _ => hSc v
 have hf_sub_act : ∀ i : Fin 4, f i ⊆ act := fun i v hv => by
   have hpos : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨i, (mem_filter.mp hv).2⟩
   by_contra hna
   dsimp only [rem, need] at hpos; rw [if_neg (fun hd => hna (mem_filter.mpr ⟨mem_univ v, hd⟩))] at hpos; omega
 have hcut_sum : ∀ R : Finset (Fin 4),
     ∑ i ∈ R, (f i).card = ∑ v ∈ act, (Sch v ∩ R).card := fun R => by
   simp_rw [f, card_filter]; rw [sum_comm]
   have h0 : ∀ v : Fin 13, v ∉ act -> ∑ i ∈ R, (if i ∈ Sch v then 1 else 0) = 0 := fun v hv =>
     sum_eq_zero fun i _ => if_neg fun hi => hv (hf_sub_act i (mem_filter.mpr ⟨mem_univ v, hi⟩))
   rw [← sum_subset (subset_univ act) (fun v _ hv => h0 v hv)]
   refine sum_congr rfl fun v _ => ?_
   rw [← card_filter]; congr 1; ext i; simp [and_comm]
 have hload_le4 : ∀ i : Fin 4, (f i).card <= 4 := fun c_hi => by
   by_contra hgt; push Not at hgt
   have hex_lo : ∃ c_lo : Fin 4, (f c_lo).card <= 2 := by
     by_contra hall; push Not at hall
     have hge : 14 <= ∑ i : Fin 4, (f i).card := by
       rw [← add_sum_erase univ (fun i => (f i).card) (mem_univ c_hi)]
       have hrest : 9 <= ∑ i ∈ univ.erase c_hi, (f i).card := by
         calc 9 = ∑ _i ∈ univ.erase c_hi, 3 := by
               rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ c_hi), card_univ, Fintype.card_fin]
           _ <= ∑ i ∈ univ.erase c_hi, (f i).card := sum_le_sum fun i _ => hall i
       omega
     change ∑ v ∈ act, rem v <= 13 at hsum_rem_le13; omega
   obtain ⟨c_lo, hlo2⟩ := hex_lo
   obtain ⟨R, hchi_R, hclo_nR, hR_ge, hR_closed⟩ := hcut c_hi c_lo (by change (f c_lo).card + 2 <= (f c_hi).card; omega)
   have hR_card_le3 : R.card <= 3 := by
     have hsub : R ⊆ univ.erase c_lo := fun c hc => mem_erase.mpr ⟨fun h => hclo_nR (h ▸ hc), mem_univ c⟩
     exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ c_lo), card_univ, Fintype.card_fin])
   have hR_pos : 1 <= R.card := card_pos.mpr ⟨c_hi, hchi_R⟩
   by_cases hR1 : R.card = 1
   . have hReq : R = {c_hi} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hchi_R) (by rw [hR1]; simp)).symm
     have hsub : f c_hi ⊆ S_4 := fun v hv => by
       have hv_act := hf_sub_act c_hi hv
       have hchi_v := (mem_filter.mp hv).2
       have hcov4 : Sch v ∪ forb4' v = univ := by
         ext c; simp only [mem_union, mem_univ, iff_true]
         by_cases hcc : c = c_hi
         . exact Or.inl (hcc ▸ hchi_v)
         . exact hR_closed c_hi hchi_R v hchi_v c (by rw [hReq, mem_singleton]; exact hcc)
       have hc4 := congrArg Finset.card hcov4
       rw [card_union_of_disjoint (hSd v), hSc v, card_univ, Fintype.card_fin] at hc4
       exact mem_filter.mpr ⟨hv_act, hc4⟩
     have := card_le_card hsub; omega
   . by_cases hR3 : R.card = 3
     ·
       have hL_ge13 : 13 <= ∑ c ∈ R, (f c).card := by
         rw [← add_sum_erase R (fun c => (f c).card) hchi_R]
         have hrest : 8 <= ∑ c ∈ R.erase c_hi, (f c).card := by
           calc 8 = ∑ _c ∈ R.erase c_hi, 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hchi_R, hR3]
             _ <= ∑ c ∈ R.erase c_hi, (f c).card := sum_le_sum fun c hc => by
                   have : (f c_hi).card - 1 <= (f c).card := hR_ge c (mem_erase.mp hc).2; omega
         omega
       have hReq : R = univ.erase c_lo := eq_of_subset_of_card_le
         (fun c hc => mem_erase.mpr ⟨fun h => hclo_nR (h ▸ hc), mem_univ c⟩)
         (by rw [card_erase_of_mem (mem_univ c_lo), card_univ, Fintype.card_fin, hR3])
       have hlo0 : (f c_lo).card = 0 := by
         have hsp := add_sum_erase univ (fun c => (f c).card) (mem_univ c_lo)
         rw [← hReq] at hsp; change ∑ v ∈ act, rem v <= 13 at hsum_rem_le13; omega
       have hL_le : ∑ c ∈ R, (f c).card <= ∑ v ∈ act ∩ S4 c_lo, rem v := by
         rw [hcut_sum R]
         have hzero : ∀ v ∈ act, v ∉ act ∩ S4 c_lo -> (Sch v ∩ R).card = 0 := fun v hv hn => by
           by_contra hpos
           obtain ⟨c, hc⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos)
           rcases hR_closed c (mem_inter.mp hc).2 v (mem_inter.mp hc).1 c_lo hclo_nR with hS | hF
           . have : 0 < (f c_lo).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hS⟩⟩; omega
           . exact hn (mem_inter.mpr ⟨hv, (mem_filter.mp hF).2⟩)
         rw [← sum_subset inter_subset_left (fun v hv hn => hzero v hv hn)]
         exact sum_le_sum fun v _ => (card_le_card inter_subset_left).trans (le_of_eq (hSc v))
       have := hS4_sum_rem_le12 c_lo; omega
     ·
       have hR2 : R.card = 2 := by omega
       obtain ⟨c2, hc2_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hchi_R, hR2] : (R.erase c_hi).card = 1)
       have hc2_mem : c2 ∈ R.erase c_hi := hc2_eq ▸ mem_singleton_self c2
       have hne_h2 : c_hi ≠ c2 := (mem_erase.mp hc2_mem).1.symm
       have hc2_R : c2 ∈ R := (mem_erase.mp hc2_mem).2
       have hL_ge9 : 9 <= (f c_hi).card + (f c2).card := by
         have : (f c_hi).card - 1 <= (f c2).card := hR_ge c2 hc2_R; omega
       have hRc2 : (univ \ R).card = 2 := by rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR2]
       have hclo_Rc : c_lo ∈ univ \ R := mem_sdiff.mpr ⟨mem_univ _, hclo_nR⟩
       obtain ⟨c4, hc4_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hclo_Rc, hRc2] : ((univ \ R).erase c_lo).card = 1)
       have hc4_mem : c4 ∈ (univ \ R).erase c_lo := hc4_eq ▸ mem_singleton_self c4
       have hne_l4 : c_lo ≠ c4 := (mem_erase.mp hc4_mem).1.symm
       have hc4_nR : c4 ∉ R := (mem_sdiff.mp (mem_erase.mp hc4_mem).2).2
       have hReq : R = {c_hi, c2} := (eq_of_subset_of_card_le (insert_subset hchi_R (singleton_subset_iff.mpr hc2_R))
         (by rw [card_pair hne_h2, hR2])).symm
       let S34 := S4 c_lo ∩ S4 c4
       let w : Fin 13 -> ℕ := fun v => (if c_hi ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0)
       have hw_le2 : ∀ v, w v <= 2 := fun v => by
         dsimp only [w]; by_cases h1 : c_hi ∈ Sch v <;> by_cases h2 : c2 ∈ Sch v <;> simp [h1, h2]
       have hw_eq2 : ∀ v, 2 <= w v -> c_hi ∈ Sch v /\ c2 ∈ Sch v := fun v hv => by
         dsimp only [w] at hv; by_cases h1 : c_hi ∈ Sch v <;> by_cases h2 : c2 ∈ Sch v <;> simp [h1, h2] at hv ⊢
       have hw_ge1 : ∀ v, 1 <= w v -> c_hi ∈ Sch v \/ c2 ∈ Sch v := fun v hv => by
         dsimp only [w] at hv; by_cases h1 : c_hi ∈ Sch v <;> by_cases h2 : c2 ∈ Sch v <;> simp [h1, h2] at hv ⊢
       let V_R := act.filter fun v => 1 <= w v
       let K1 := (V_R \ S34).filter fun v => w v = 2
       have hK1_sub_S4_1 : K1 ⊆ S_4.filter fun v => d3 v = 1 := fun v hv => by
         have hv1 := (mem_filter.mp hv).1; have hw2 := (mem_filter.mp hv).2
         have hvVR := (mem_sdiff.mp hv1).1; have hnS34 := (mem_sdiff.mp hv1).2
         have hv_act := (mem_filter.mp hvVR).1
         have h12' := hw_eq2 v (by omega)
         have h1 : c_hi ∈ Sch v := h12'.1
         have h2 : c2 ∈ Sch v := h12'.2
         have hclo_b := hR_closed c_hi hchi_R v h1 c_lo hclo_nR
         have hc4_b := hR_closed c_hi hchi_R v h1 c4 hc4_nR
         have hcov4 : Sch v ∪ forb4' v = univ := by
           ext c; simp only [mem_union, mem_univ, iff_true]
           by_cases hch : c = c_hi
           . exact Or.inl (hch ▸ h1)
           . by_cases hc2' : c = c2
             . exact Or.inl (hc2' ▸ h2)
             . exact hR_closed c_hi hchi_R v h1 c (by rw [hReq]; simp [hch, hc2'])
         have hc4_eq := congrArg Finset.card hcov4
         rw [card_union_of_disjoint (hSd v), hSc v, card_univ, Fintype.card_fin] at hc4_eq
         have h34_S : c_lo ∈ Sch v \/ c4 ∈ Sch v := by
           by_contra hnot; push Not at hnot
           exact hnS34 (mem_inter.mpr ⟨(mem_filter.mp (hclo_b.resolve_left hnot.1)).2, (mem_filter.mp (hc4_b.resolve_left hnot.2)).2⟩)
         have hr3 : rem v = 3 := by
           have hle := hrem_le3 v
           have hge3 : 3 <= (Sch v).card := by
             rcases h34_S with hl | h4'
             . have hne1 : c_hi ≠ c_lo := fun h => hclo_nR (h ▸ hchi_R)
               have hne2 : c2 ≠ c_lo := fun h => hclo_nR (h ▸ hc2_R)
               have hsub : ({c_hi, c2, c_lo} : Finset (Fin 4)) ⊆ Sch v := insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr hl))
               have := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne_h2, hne1]), card_pair hne2] at this; exact this
             . have hne1 : c_hi ≠ c4 := fun h => hc4_nR (h ▸ hchi_R)
               have hne2 : c2 ≠ c4 := fun h => hc4_nR (h ▸ hc2_R)
               have hsub : ({c_hi, c2, c4} : Finset (Fin 4)) ⊆ Sch v := insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h4'))
               have := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne_h2, hne1]), card_pair hne2] at this; exact this
           rw [hSc v] at hge3; omega
         have hd1 : d3 v = 1 := by
           have hf1 : (forb4' v).card = 1 := by omega
           have hge1 : 1 <= d3 v := by have := hforb4'_le_d3 v; omega
           have hne2 : d3 v ≠ 2 := fun h2' => by
             dsimp only [rem, need] at hr3; rw [if_pos (by omega : d3 v <= 2), h2'] at hr3; omega
           have := (mem_filter.mp hv_act).2; omega
         exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv_act, hc4_eq⟩, hd1⟩
       have hS34_sum_le : ∑ v ∈ act ∩ S34, w v <= 2 + ((act ∩ S34) \ A_last).card /\
           ∑ v ∈ act ∩ S34, w v <= 4 := by
         let S_V := (act ∩ S34) ∩ Vstar
         let S_O := (act ∩ S34) ∩ OutStar
         have hsp : act ∩ S34 = S_V ∪ S_O := by
           ext v; simp only [mem_union, mem_inter, S_V, S_O, OutStar, mem_sdiff]
           constructor
           . intro hv
             by_cases hV : v ∈ Vstar
             . exact Or.inl ⟨hv, hV⟩
             . exact Or.inr ⟨hv, hact_sub_U12 hv.1, hV⟩
           . rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
         have hdj : Disjoint S_V S_O := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
         have hSV_le2 : S_V.card <= 2 := by
           have hsub : S_V ⊆ (S34.erase v0) ∩ (Vstar ∩ act) := fun v hv =>
             mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (hact_sub_U12 (mem_inter.mp (mem_inter.mp hv).1).1)).1,
               (mem_inter.mp (mem_inter.mp hv).1).2⟩, mem_inter.mpr ⟨(mem_inter.mp hv).2, (mem_inter.mp (mem_inter.mp hv).1).1⟩⟩
           exact (card_le_card hsub).trans (hS4_inter c_lo c4 hne_l4).1
         have hSO_le1 : S_O.card <= 1 := by
           have hsub : S_O ⊆ (S34.erase v0) ∩ OutStar := fun v hv =>
             mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp (mem_inter.mp hv).2).1).1,
               (mem_inter.mp (mem_inter.mp hv).1).2⟩, (mem_inter.mp hv).2⟩
           exact (card_le_card hsub).trans (hS4_inter c_lo c4 hne_l4).2.1
         have hS34_sub_F2 : act ∩ S34 ⊆ F2 := fun v hv => by
           have hv_act := (mem_inter.mp hv).1; have hvS := (mem_inter.mp hv).2
           have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hvS).1⟩)
             (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hvS).2⟩)) : ({c_lo, c4} : Finset (Fin 4)) ⊆ forb4' v)
           rw [card_pair hne_l4] at h2
           have hle := (hforb4'_le_d3 v).trans (mem_filter.mp hv_act).2
           exact mem_filter.mpr ⟨hv_act, by omega⟩
         have hSV_sum : ∑ v ∈ S_V, w v <= S_V.card + (S_V \ A_last).card := by
           have hsp2 : S_V = (S_V \ A_last) ∪ (S_V ∩ A_last) := (sdiff_union_inter S_V A_last).symm
           have hdj2 : Disjoint (S_V \ A_last) (S_V ∩ A_last) := disjoint_sdiff_inter S_V A_last
           have h1 : ∑ v ∈ S_V ∩ A_last, w v <= (S_V ∩ A_last).card := by
             calc _ <= ∑ _v ∈ S_V ∩ A_last, 1 := sum_le_sum fun v hv => by
                   have hvS := (mem_inter.mp hv).1; have hvA := (mem_inter.mp hv).2
                   have hv_act := (mem_inter.mp (mem_inter.mp hvS).1).1
                   have hd2 : d3 v = 2 := by
                     have := (mem_filter.mp (hS34_sub_F2 (mem_inter.mp hvS).1)).2
                     have := hforb4'_le_d3 v; have := (mem_filter.mp hv_act).2; omega
                   have hr1 : rem v <= 1 := by dsimp only [rem, need]; rw [if_pos (by omega : d3 v <= 2), hd2, if_pos hvA]; omega
                   by_contra hgt; push Not at hgt
                   have h12' := hw_eq2 v hgt
                   have h2 := card_le_card (insert_subset h12'.1 (singleton_subset_iff.mpr h12'.2) : ({c_hi, c2} : Finset (Fin 4)) ⊆ Sch v)
                   rw [card_pair hne_h2, hSc v] at h2; omega
               _ = _ := by simp
           have h2 : ∑ v ∈ S_V \ A_last, w v <= 2 * (S_V \ A_last).card := by
             calc _ <= ∑ _v ∈ S_V \ A_last, 2 := sum_le_sum fun v _ => hw_le2 v
               _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
           have hcs := card_sdiff_add_card_inter S_V A_last
           have hsum_sp : ∑ v ∈ S_V, w v = ∑ v ∈ S_V \ A_last, w v + ∑ v ∈ S_V ∩ A_last, w v := by
             rw [← sum_union hdj2, sdiff_union_inter]
           omega
         have hSO_sum : ∑ v ∈ S_O, w v <= (S_O \ A_last).card := by
           have hsp2 : S_O = (S_O \ A_last) ∪ (S_O ∩ A_last) := (sdiff_union_inter S_O A_last).symm
           have hdj2 : Disjoint (S_O \ A_last) (S_O ∩ A_last) := disjoint_sdiff_inter S_O A_last
           have h1 : ∑ v ∈ S_O ∩ A_last, w v = 0 := sum_eq_zero fun v hv => by
             have hvS := (mem_inter.mp hv).1; have hvA := (mem_inter.mp hv).2
             have hv_act := (mem_inter.mp (mem_inter.mp hvS).1).1
             have ht2 := hOA_t2 (mem_inter.mpr ⟨(mem_inter.mp hvS).2, hv_act⟩)
             have hd2 : d3 v = 2 := by
               have := (mem_filter.mp (hS34_sub_F2 (mem_inter.mp hvS).1)).2
               have := hforb4'_le_d3 v; have := (mem_filter.mp hv_act).2; omega
             have hr0 : rem v = 0 := by dsimp only [rem, need]; rw [if_pos (by omega : d3 v <= 2), hd2, if_pos ht2, if_pos hvA]; omega
             have hSc0' : Sch v = ∅ := card_eq_zero.mp (by rw [hSc v, hr0])
             dsimp only [w]; rw [hSc0']; simp
           have h2 : ∑ v ∈ S_O \ A_last, w v <= (S_O \ A_last).card := by
             calc _ <= ∑ _v ∈ S_O \ A_last, 1 := sum_le_sum fun v hv => by
                   have hvS := (mem_sdiff.mp hv).1
                   have hv_act := (mem_inter.mp (mem_inter.mp hvS).1).1
                   have ht2 := hOA_t2 (mem_inter.mpr ⟨(mem_inter.mp hvS).2, hv_act⟩)
                   have hd2 : d3 v = 2 := by
                     have := (mem_filter.mp (hS34_sub_F2 (mem_inter.mp hvS).1)).2
                     have := hforb4'_le_d3 v; have := (mem_filter.mp hv_act).2; omega
                   have hr1 : rem v <= 1 := by dsimp only [rem, need]; rw [if_pos (by omega : d3 v <= 2), hd2, if_pos ht2]; omega
                   by_contra hgt; push Not at hgt
                   have h12' := hw_eq2 v hgt
                   have h2 := card_le_card (insert_subset h12'.1 (singleton_subset_iff.mpr h12'.2) : ({c_hi, c2} : Finset (Fin 4)) ⊆ Sch v)
                   rw [card_pair hne_h2, hSc v] at h2; omega
               _ = _ := by simp
           have hsum_sp : ∑ v ∈ S_O, w v = ∑ v ∈ S_O \ A_last, w v + ∑ v ∈ S_O ∩ A_last, w v := by
             rw [← sum_union hdj2, sdiff_union_inter]
           rw [hsum_sp, h1, add_zero]; exact h2
         have hsd_sp : ((act ∩ S34) \ A_last).card = (S_V \ A_last).card + (S_O \ A_last).card := by
           have heq : (act ∩ S34) \ A_last = (S_V \ A_last) ∪ (S_O \ A_last) := by rw [hsp, union_sdiff_distrib]
           rw [heq, card_union_of_disjoint (hdj.mono sdiff_subset sdiff_subset)]
         have hsd_le2 : ((act ∩ S34) \ A_last).card <= 2 :=
           (card_le_card (sdiff_subset_sdiff hS34_sub_F2 subset_rfl)).trans hF2_sd_le2
         have hsum_sp : ∑ v ∈ act ∩ S34, w v = ∑ v ∈ S_V, w v + ∑ v ∈ S_O, w v := by
           rw [← sum_union hdj, ← hsp]
         omega
       have hL_eq_sum : (f c_hi).card + (f c2).card = ∑ v ∈ act, w v := by
         have h1 : (f c_hi).card + (f c2).card = ∑ c ∈ R, (f c).card := by rw [hReq, sum_pair hne_h2]
         rw [h1, hcut_sum R]
         refine sum_congr rfl fun v _ => ?_
         have heq : Sch v ∩ R = (if c_hi ∈ Sch v then {c_hi} else ∅) ∪ (if c2 ∈ Sch v then {c2} else ∅) := by
           ext c; simp only [mem_inter, hReq, mem_insert, mem_singleton, mem_union]
           by_cases h1' : c_hi ∈ Sch v <;> by_cases h2' : c2 ∈ Sch v <;> simp only [h1', h2', ↓reduceIte, mem_singleton, notMem_empty, or_false, false_or]
           . exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.elim (fun e => e ▸ h1') (fun e => e ▸ h2'), h⟩⟩
           . exact ⟨fun ⟨h, h'⟩ => h'.elim id (fun e => absurd (e ▸ h) h2'), fun e => ⟨e ▸ h1', Or.inl e⟩⟩
           . exact ⟨fun ⟨h, h'⟩ => h'.elim (fun e => absurd (e ▸ h) h1') id, fun e => ⟨e ▸ h2', Or.inr e⟩⟩
           . exact ⟨fun ⟨h, h'⟩ => h'.elim (fun e => absurd (e ▸ h) h1') (fun e => absurd (e ▸ h) h2'), False.elim⟩
         rw [heq, card_union_of_disjoint]
         . dsimp only [w]; split_ifs <;> simp
         . split_ifs <;> simp [hne_h2]
       have hVR_rest_le : ∑ v ∈ act \ S34, w v <= K1.card + ((f c_lo).card + (f c4).card) := by
         have h1 : ∑ v ∈ act \ S34, w v = ∑ v ∈ V_R \ S34, w v := by
           have hsub : V_R \ S34 ⊆ act \ S34 := sdiff_subset_sdiff (filter_subset _ _) subset_rfl
           rw [← sum_subset hsub]
           intro v hv hn
           by_contra hne0
           exact hn (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hv).1, by omega⟩, (mem_sdiff.mp hv).2⟩)
         have h2 : ∑ v ∈ V_R \ S34, w v <= (V_R \ S34).card + K1.card := by
           have hsp := sum_filter_add_sum_filter_not (V_R \ S34) (fun v => w v = 2) w
           have ha : ∑ v ∈ K1, w v = 2 * K1.card := by
             rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
           have hb : ∑ v ∈ (V_R \ S34).filter (fun v => ¬ w v = 2), w v <= ((V_R \ S34).filter fun v => ¬ w v = 2).card := by
             calc _ <= ∑ _v ∈ (V_R \ S34).filter (fun v => ¬ w v = 2), 1 := sum_le_sum fun v hv => by
                   have hne := (mem_filter.mp hv).2; have hle := hw_le2 v; omega
               _ = _ := by simp
           have hc := card_filter_add_card_filter_not (s := V_R \ S34) (p := fun v => w v = 2)
           change ∑ v ∈ K1, w v + ∑ v ∈ (V_R \ S34).filter (fun v => ¬ w v = 2), w v = ∑ v ∈ V_R \ S34, w v at hsp
           change K1.card + ((V_R \ S34).filter fun v => ¬ w v = 2).card = (V_R \ S34).card at hc
           omega
         have h3 : (V_R \ S34).card <= (f c_lo).card + (f c4).card := by
           have hsub : V_R \ S34 ⊆ f c_lo ∪ f c4 := fun v hv => by
             have hvVR := (mem_sdiff.mp hv).1; have hnS := (mem_sdiff.mp hv).2
             have hw1 := (mem_filter.mp hvVR).2
             have h1' : c_hi ∈ Sch v \/ c2 ∈ Sch v := hw_ge1 v hw1
             have hclo_b : c_lo ∈ Sch v \/ c_lo ∈ forb4' v := by
               rcases h1' with h | h
               . exact hR_closed c_hi hchi_R v h c_lo hclo_nR
               . exact hR_closed c2 hc2_R v h c_lo hclo_nR
             have hc4_b : c4 ∈ Sch v \/ c4 ∈ forb4' v := by
               rcases h1' with h | h
               . exact hR_closed c_hi hchi_R v h c4 hc4_nR
               . exact hR_closed c2 hc2_R v h c4 hc4_nR
             by_cases hl : c_lo ∈ Sch v
             . exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hl⟩)
             . by_cases h4' : c4 ∈ Sch v
               . exact mem_union_right _ (mem_filter.mpr ⟨mem_univ v, h4'⟩)
               . exfalso; exact hnS (mem_inter.mpr ⟨(mem_filter.mp (hclo_b.resolve_left hl)).2, (mem_filter.mp (hc4_b.resolve_left h4')).2⟩)
           exact (card_le_card hsub).trans (card_union_le _ _)
         omega
       have hsum_all4 : (f c_hi).card + (f c2).card + ((f c_lo).card + (f c4).card) = ∑ v ∈ act, rem v := by
         have hdisj : Disjoint R (univ \ R) := disjoint_sdiff_self_right
         have hun : R ∪ (univ \ R) = univ := union_sdiff_of_subset (subset_univ R)
         have hRc_eq : univ \ R = {c_lo, c4} := (eq_of_subset_of_card_le
           (insert_subset hclo_Rc (singleton_subset_iff.mpr (mem_erase.mp hc4_mem).2)) (by rw [card_pair hne_l4, hRc2])).symm
         have := sum_union hdisj (f := fun c : Fin 4 => (f c).card)
         rw [hun, hsum_loads] at this
         rw [hRc_eq, hReq, sum_pair hne_h2, sum_pair hne_l4] at this; exact this.symm
       have hact_sp : ∑ v ∈ act, w v = ∑ v ∈ act \ S34, w v + ∑ v ∈ act ∩ S34, w v := by
         rw [← sum_union (disjoint_sdiff_inter act S34), sdiff_union_inter]
       have h18 : 18 <= (∑ v ∈ act ∩ S34, w v) + K1.card + ∑ v ∈ act, rem v := by omega
       by_cases hK1_0 : K1.card = 0
       . change ∑ v ∈ act, rem v <= 13 at hsum_rem_le13; omega
       ·
         have hK1_props : ∀ v ∈ K1, v ∈ (act.filter fun w => d3 w = 1 /\ w ∈ Vstar) \ S' ⟨c0.1, by omega⟩ /\ v ∉ A_big /\ v ∉ t5 := fun v hv => by
           have hv1 := hK1_sub_S4_1 hv
           have hvS4 := (mem_filter.mp hv1).1; have hd1 := (mem_filter.mp hv1).2
           have hv_act := (mem_filter.mp hvS4).1; have h4 := (mem_filter.mp hvS4).2
           have hfb1 : (forb4' v).card = 1 := by have := hforb4'_le_d3 v; have := hrem_le3 v; omega
           have hr3 : rem v = 3 := by omega
           obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (forb4' v).card)
           have hv_Si : v ∈ S4 i := (mem_filter.mp hi).2
           have hnt5 : v ∉ t5 := fun h5 => by
             obtain ⟨Ai, hAi_c, hv_Ai⟩ := hS'_mem ⟨(col4 i).1, by omega⟩ v hv_Si
             have hne : Ai.1 ≠ t5 := fun he => by
               have : c3 Ai = 5 := (congrArg c3 (Subtype.ext he : Ai = ⟨t5, ht5⟩)).trans ht5_c
               have := congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans this); dsimp only at this; omega
             have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨Ai.2, hv_Ai⟩)
               (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, h5⟩)) : ({Ai.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
             rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
           have hAl := hAlast_d1 v (mem_sdiff.mpr ⟨hv_act, hnt5⟩) (by omega)
           have hnB : v ∉ A_big := fun hB => by dsimp only [rem, need] at hr3; rw [if_pos (by omega : d3 v <= 2), hd1, if_pos hB, if_pos hAl] at hr3; omega
           have hnt2 : v ∉ tight2 := fun ht => by dsimp only [rem, need] at hr3; rw [if_pos (by omega : d3 v <= 2), hd1, if_pos ht, if_pos hAl] at hr3; omega
           have hvV : v ∈ Vstar := by
             by_contra hnV; exact hnt2 (hOA_t2 (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hact_sub_U12 hv_act, hnV⟩, hv_act⟩))
           have hnc0 : v ∉ S' ⟨c0.1, by omega⟩ := fun hc0 => by
             obtain ⟨Ai, hAi_c, hv_Ai⟩ := hS'_mem ⟨(col4 i).1, by omega⟩ v hv_Si
             obtain ⟨A0, hA0_c, hv_A0⟩ := hS'_mem ⟨c0.1, by omega⟩ v hc0
             have hne : Ai.1 ≠ A0.1 := fun he =>
               Fin.succAbove_ne c0 i (Fin.ext (congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans ((congrArg c3 (Subtype.ext he)).trans hA0_c))))
             have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨Ai.2, hv_Ai⟩)
               (singleton_subset_iff.mpr (mem_filter.mpr ⟨A0.2, hv_A0⟩)) : ({Ai.1, A0.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
             rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
           exact ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv_act, hd1, hvV⟩, hnc0⟩, hnB, hnt5⟩
         have hAbig_ge2 : 2 <= A_big.card := hAbig_ge2_of K1 (fun v hv => ⟨(hK1_props v hv).1, (hK1_props v hv).2.1⟩) (by omega)
         have hdj_AK : Disjoint A_big K1 := disjoint_left.mpr fun v hA hK => (hK1_props v hK).2.1 hA
         have hdj_AS : Disjoint A_big (act ∩ S34) := disjoint_left.mpr fun v hA hS => by
           have hd1 := hAbig_d3le1 v hA
           have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_inter.mp hS).2).1⟩)
             (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_inter.mp hS).2).2⟩)) : ({c_lo, c4} : Finset (Fin 4)) ⊆ forb4' v)
           rw [card_pair hne_l4] at h2; have := hforb4'_le_d3 v; omega
         have hdj_KS : Disjoint K1 (act ∩ S34) := disjoint_left.mpr fun v hK hS => (mem_sdiff.mp (mem_filter.mp hK).1).2 (mem_inter.mp hS).2
         have hraw_AKS : 4 * A_big.card + 4 * K1.card + 2 * (act ∩ S34).card <= 20 := by
           have hsub_u : A_big ∪ (K1 ∪ (act ∩ S34)) ⊆ act :=
             union_subset (hAbig_sub.trans sdiff_subset) (union_subset (fun v hv => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1) inter_subset_left)
           have h1 : 4 * A_big.card <= ∑ v ∈ A_big, (6 - 2 * d3 v) := by
             calc 4 * A_big.card = ∑ _v ∈ A_big, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
               _ <= _ := sum_le_sum fun v hv => by have := hAbig_d3le1 v hv; omega
           have h2 : 4 * K1.card <= ∑ v ∈ K1, (6 - 2 * d3 v) := by
             calc 4 * K1.card = ∑ _v ∈ K1, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
               _ <= _ := sum_le_sum fun v hv => by have := (mem_filter.mp (hK1_sub_S4_1 hv)).2; omega
           have h3 : 2 * (act ∩ S34).card <= ∑ v ∈ act ∩ S34, (6 - 2 * d3 v) := by
             calc 2 * (act ∩ S34).card = ∑ _v ∈ act ∩ S34, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
               _ <= _ := sum_le_sum fun v hv => by have := (mem_filter.mp (mem_inter.mp hv).1).2; omega
           have h4 := sum_le_sum_of_subset hsub_u (f := fun v => 6 - 2 * d3 v)
           rw [sum_union (disjoint_union_right.mpr ⟨hdj_AK, hdj_AS⟩), sum_union hdj_KS] at h4; omega
         have hsum_rem_ub : ∑ v ∈ act, rem v + A_big.card + A_last.card + tight2.card <= 20 := by omega
         have hact_ge3 : 3 <= act.card := by
           have hsub : A_big ∪ K1 ⊆ act := union_subset (hAbig_sub.trans sdiff_subset) (fun v hv => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1)
           have := card_le_card hsub; rw [card_union_of_disjoint hdj_AK] at this; omega
         have ht2_eq2 : tight2.card = 2 := ht2_eq2_of (by omega)
         have hS34_nt5 : act ∩ S34 ⊆ act \ t5 := fun v hv => by
           have hv_act := (mem_inter.mp hv).1; have hvS := (mem_inter.mp hv).2
           refine mem_sdiff.mpr ⟨hv_act, fun h5 => ?_⟩
           obtain ⟨A1, hA1c, hvA1⟩ := hS'_mem ⟨(col4 c_lo).1, by omega⟩ v (mem_inter.mp hvS).1
           obtain ⟨A2, hA2c, hvA2⟩ := hS'_mem ⟨(col4 c4).1, by omega⟩ v (mem_inter.mp hvS).2
           have hne12 : A1.1 ≠ A2.1 := fun he =>
             hne_l4 (Fin.succAbove_right_injective (Fin.ext (congrArg (fun x : Fin 6 => x.1)
               (hA1c.symm.trans ((congrArg c3 (Subtype.ext he)).trans hA2c)))))
           have hne15 : A1.1 ≠ t5 := fun he => by
             have : c3 A1 = 5 := (congrArg c3 (Subtype.ext he : A1 = ⟨t5, ht5⟩)).trans ht5_c
             have := congrArg (fun x : Fin 6 => x.1) (hA1c.symm.trans this); dsimp only at this; omega
           have hne25 : A2.1 ≠ t5 := fun he => by
             have : c3 A2 = 5 := (congrArg c3 (Subtype.ext he : A2 = ⟨t5, ht5⟩)).trans ht5_c
             have := congrArg (fun x : Fin 6 => x.1) (hA2c.symm.trans this); dsimp only at this; omega
           have h3 := card_le_card (insert_subset (mem_filter.mpr ⟨A1.2, hvA1⟩)
             (insert_subset (mem_filter.mpr ⟨A2.2, hvA2⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, h5⟩))) :
             ({A1.1, A2.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
           rw [card_insert_of_notMem (by simp [hne12, hne15]), card_pair hne25] at h3
           change 3 <= d3 v at h3; have := (mem_filter.mp hv_act).2; omega
         by_cases hK1_ge3 : 3 <= K1.card
         . have hS34_0 : (act ∩ S34).card = 0 := by omega
           have hS34_e : act ∩ S34 = ∅ := card_eq_zero.mp hS34_0
           rw [hS34_e, sum_empty] at h18
           change ∑ v ∈ act, rem v <= 13 at hsum_rem_le13; omega
         ·
           rcases hAlast_5_or with hAl5 | hAl_lt
           . omega
           . have hAl_lt' : (act \ t5).card <= A_last.card + 1 := hAl_lt
             have hsd_le1 : ((act ∩ S34) \ A_last).card <= 1 := by
               have hsub : (act ∩ S34) \ A_last ⊆ (act \ t5) \ A_last := sdiff_subset_sdiff hS34_nt5 subset_rfl
               have hle := card_le_card hsub
               rw [card_sdiff_of_subset hAlast_sub] at hle; omega
             by_cases hK1_1 : K1.card = 1
             . change ∑ v ∈ act, rem v <= 13 at hsum_rem_le13; omega
             ·
               have hS34_sum_le_card : ∑ v ∈ act ∩ S34, w v <= 2 * (act ∩ S34).card := by
                 calc _ <= ∑ _v ∈ act ∩ S34, 2 := sum_le_sum fun v _ => hw_le2 v
                   _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
               by_cases hS34_le1 : (act ∩ S34).card <= 1
               . change ∑ v ∈ act, rem v <= 13 at hsum_rem_le13; omega
               . have hAb_nt5_pos : 1 <= (A_big \ t5).card := by
                   obtain ⟨xa, hxa⟩ := hxa_ne; obtain ⟨xb, hxb⟩ := hxb_ne
                   have hxab : xa ≠ xb := fun h => disjoint_left.mp hd_ab (mem_inter.mp hxa).1 (h ▸ (mem_inter.mp hxb).1)
                   have hna : xa ∉ A_big ∩ t5 := fun h =>
                     (mem_sdiff.mp (hAbig_sub (mem_inter.mp h).1)).2 (hSc0_eq ▸ mem_union_right _ (mem_union_left _ (mem_inter.mp hxa).1))
                   have hnb : xb ∉ A_big ∩ t5 := fun h =>
                     (mem_sdiff.mp (hAbig_sub (mem_inter.mp h).1)).2 (hSc0_eq ▸ mem_union_right _ (mem_union_right _ (mem_inter.mp hxb).1))
                   have hsub : A_big ∩ t5 ⊆ (t5.erase xa).erase xb := fun v hv =>
                     mem_erase.mpr ⟨fun h => hnb (h ▸ hv), mem_erase.mpr ⟨fun h => hna (h ▸ hv), (mem_inter.mp hv).2⟩⟩
                   have hle1 : (A_big ∩ t5).card <= 1 := (card_le_card hsub).trans (by
                     rw [card_erase_of_mem (mem_erase.mpr ⟨hxab.symm, (mem_inter.mp hxb).2⟩),
                       card_erase_of_mem (mem_inter.mp hxa).2, hcard3 t5 ht5])
                   have := card_sdiff_add_card_inter A_big t5; omega
                 have hnot5_ge5 : 5 <= (act \ t5).card := by
                   have hsub : (A_big \ t5) ∪ (K1 ∪ (act ∩ S34)) ⊆ act \ t5 :=
                     union_subset (sdiff_subset_sdiff (hAbig_sub.trans sdiff_subset) subset_rfl)
                       (union_subset (fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1, (hK1_props v hv).2.2⟩) hS34_nt5)
                   have hle := card_le_card hsub
                   rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdj_AK.mono_left sdiff_subset, hdj_AS.mono_left sdiff_subset⟩),
                     card_union_of_disjoint hdj_KS] at hle; omega
                 omega
 have hC4_le2 : (univ.filter fun i : Fin 4 => (f i).card = 4).card <= 2 := by
   by_contra hgt; push Not at hgt
   let C4 := univ.filter fun i : Fin 4 => (f i).card = 4
   have hC4_le3 : C4.card <= 3 := by
     by_contra h4; push Not at h4
     have hC4_eq : C4 = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; omega)
     have h16 : ∑ i : Fin 4, (f i).card = 16 := by
       calc ∑ i : Fin 4, (f i).card = ∑ i ∈ C4, (f i).card := by rw [hC4_eq]
         _ = ∑ _i ∈ C4, 4 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
         _ = 16 := by rw [sum_const, smul_eq_mul, hC4_eq, card_univ, Fintype.card_fin]
     change ∑ v ∈ act, rem v <= 13 at hsum_rem_le13; omega
   have hC4_le4 : C4.card <= 4 := (card_le_univ C4).trans (by simp)
   have hgt' : 2 < C4.card := hgt
   have hC4_eq3 : C4.card = 3 := by omega
   obtain ⟨c_lo, hc_lo_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (subset_univ C4), card_univ, Fintype.card_fin, hC4_eq3] : (univ \ C4).card = 1)
   have hclo_nC4 : c_lo ∉ C4 := (mem_sdiff.mp (hc_lo_eq ▸ mem_singleton_self c_lo)).2
   have hC4_eq : C4 = univ.erase c_lo := eq_of_subset_of_card_le
     (fun c hc => mem_erase.mpr ⟨fun h => hclo_nC4 (h ▸ hc), mem_univ c⟩)
     (by rw [card_erase_of_mem (mem_univ c_lo), card_univ, Fintype.card_fin, hC4_eq3])
   have hC4_sum12 : ∑ c ∈ C4, (f c).card = 12 := by
     rw [sum_congr rfl fun c hc => (mem_filter.mp hc).2, sum_const, smul_eq_mul, hC4_eq3]
   have hlo_le1 : (f c_lo).card <= 1 := by
     have hsp := add_sum_erase univ (fun c => (f c).card) (mem_univ c_lo)
     rw [← hC4_eq, hC4_sum12, hsum_loads] at hsp
     change ∑ v ∈ act, rem v <= 13 at hsum_rem_le13; omega
   have hC4_blk_lo : ∀ c ∈ C4, ∀ v : Fin 13, c ∈ Sch v -> c_lo ∈ Sch v \/ c_lo ∈ forb4' v := fun c hc v hcv => by
     have hc4 : (f c).card = 4 := (mem_filter.mp hc).2
     obtain ⟨R, hcR, hclo_nR, _, hR_cl⟩ := hcut c c_lo (by change (f c_lo).card + 2 <= (f c).card; omega)
     exact hR_cl c hcR v hcv c_lo hclo_nR
   let M := act ∩ S4 c_lo
   have hM_le5 : M.card <= 5 := (hS4_props c_lo).2.2.1
   have hMt5_le1 : (M ∩ t5).card <= 1 := (hS4_props c_lo).2.2.2
   have h12_le : 12 <= (∑ v ∈ M, rem v) + (∑ v ∈ f c_lo, (rem v - 1)) := by
     have h1 : 12 = ∑ v ∈ act, (Sch v ∩ C4).card := hC4_sum12.symm.trans (hcut_sum C4)
     have hzero : ∀ v ∈ act, v ∉ M ∪ f c_lo -> (Sch v ∩ C4).card = 0 := fun v hv hn => by
       by_contra hpos
       obtain ⟨c, hc⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos)
       rcases hC4_blk_lo c (mem_inter.mp hc).2 v (mem_inter.mp hc).1 with hS | hF
       . exact hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ v, hS⟩))
       . exact hn (mem_union_left _ (mem_inter.mpr ⟨hv, (mem_filter.mp hF).2⟩))
     have hsub : M ∪ f c_lo ⊆ act := union_subset inter_subset_left (hf_sub_act c_lo)
     have hdj : Disjoint M (f c_lo) := disjoint_left.mpr fun v hM hlo =>
       disjoint_left.mp (hSd v) (mem_filter.mp hlo).2 (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hM).2⟩)
     rw [← sum_subset hsub (fun v hv hn => hzero v hv hn), sum_union hdj] at h1
     have hleM : ∑ v ∈ M, (Sch v ∩ C4).card <= ∑ v ∈ M, rem v :=
       sum_le_sum fun v _ => (card_le_card inter_subset_left).trans (le_of_eq (hSc v))
     have hlelo : ∑ v ∈ f c_lo, (Sch v ∩ C4).card <= ∑ v ∈ f c_lo, (rem v - 1) := sum_le_sum fun v hv => by
       have hlo_v : c_lo ∈ Sch v := (mem_filter.mp hv).2
       have hsub' : Sch v ∩ C4 ⊆ (Sch v).erase c_lo := fun c hc =>
         mem_erase.mpr ⟨fun h => hclo_nC4 (h ▸ (mem_inter.mp hc).2), (mem_inter.mp hc).1⟩
       exact (card_le_card hsub').trans (by rw [card_erase_of_mem hlo_v, hSc v])
     omega
   have hflo_le2 : ∑ v ∈ f c_lo, (rem v - 1) <= 2 * (f c_lo).card := by
     calc ∑ v ∈ f c_lo, (rem v - 1) <= ∑ _v ∈ f c_lo, 2 := sum_le_sum fun v _ => by have := hrem_le3 v; omega
       _ = 2 * (f c_lo).card := by rw [sum_const, smul_eq_mul, mul_comm]
   obtain ⟨cs_lo, t_lo, hcs_lo, htlo_L, htlo_nv0, htlo_c, hdj_st, hEq_lo, _⟩ := hS4_decomp c_lo
   have hsum_rem_ub : ∑ v ∈ act, rem v + A_big.card + A_last.card + tight2.card <= 20 := by omega
   have hact_ge4 : 4 <= act.card := by
     have : 12 <= 3 * act.card := by
       calc 12 <= ∑ v ∈ act, rem v := by rw [← hsum_loads, ← add_sum_erase univ (fun c => (f c).card) (mem_univ c_lo), ← hC4_eq, hC4_sum12]; omega
         _ <= ∑ _v ∈ act, 3 := sum_le_sum fun v _ => hrem_le3 v
         _ = 3 * act.card := by rw [sum_const, smul_eq_mul, mul_comm]
     omega
   have ht2_eq2 : tight2.card = 2 := ht2_eq2_of (by omega)
   have hsum_rem_ge12 : 12 <= ∑ v ∈ act, rem v := by
     rw [← hsum_loads, ← add_sum_erase univ (fun c => (f c).card) (mem_univ c_lo), ← hC4_eq, hC4_sum12]; omega
   let M_r3 := M.filter fun v => rem v = 3
   have hMr3_props : ∀ v ∈ M_r3, v ∈ (act.filter fun w => d3 w = 1 /\ w ∈ Vstar) \ S' ⟨c0.1, by omega⟩ /\ v ∉ A_big := fun v hv => by
     have hvM := (mem_filter.mp hv).1; have hr3 := (mem_filter.mp hv).2
     have hv_act := (mem_inter.mp hvM).1; have hvS := (mem_inter.mp hvM).2
     have hge1 : 1 <= d3 v := by obtain ⟨A, _, hvA⟩ := hS'_mem ⟨(col4 c_lo).1, by omega⟩ v hvS; exact card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
     have hd1 : d3 v = 1 := by
       have hd := (mem_filter.mp hv_act).2
       dsimp only [rem, need] at hr3; rw [if_pos hd] at hr3; omega
     have hnt5 : v ∉ t5 := fun h5 => by
       obtain ⟨Ai, hAi_c, hv_Ai⟩ := hS'_mem ⟨(col4 c_lo).1, by omega⟩ v hvS
       have hne : Ai.1 ≠ t5 := fun he => by
         have : c3 Ai = 5 := (congrArg c3 (Subtype.ext he : Ai = ⟨t5, ht5⟩)).trans ht5_c
         have := congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans this); dsimp only at this; omega
       have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨Ai.2, hv_Ai⟩)
         (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, h5⟩)) : ({Ai.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
       rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
     have hAl := hAlast_d1 v (mem_sdiff.mpr ⟨hv_act, hnt5⟩) (by omega)
     have hnB : v ∉ A_big := fun hB => by dsimp only [rem, need] at hr3; rw [if_pos (by omega : d3 v <= 2), hd1, if_pos hB, if_pos hAl] at hr3; omega
     have hnt2 : v ∉ tight2 := fun ht => by dsimp only [rem, need] at hr3; rw [if_pos (by omega : d3 v <= 2), hd1, if_pos ht, if_pos hAl] at hr3; omega
     have hvV : v ∈ Vstar := by by_contra hnV; exact hnt2 (hOA_t2 (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hact_sub_U12 hv_act, hnV⟩, hv_act⟩))
     have hnc0 : v ∉ S' ⟨c0.1, by omega⟩ := fun hc0 => by
       obtain ⟨Ai, hAi_c, hv_Ai⟩ := hS'_mem ⟨(col4 c_lo).1, by omega⟩ v hvS
       obtain ⟨A0, hA0_c, hv_A0⟩ := hS'_mem ⟨c0.1, by omega⟩ v hc0
       have hne : Ai.1 ≠ A0.1 := fun he =>
         Fin.succAbove_ne c0 c_lo (Fin.ext (congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans ((congrArg c3 (Subtype.ext he)).trans hA0_c))))
       have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨Ai.2, hv_Ai⟩)
         (singleton_subset_iff.mpr (mem_filter.mpr ⟨A0.2, hv_A0⟩)) : ({Ai.1, A0.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
       rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
     exact ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv_act, hd1, hvV⟩, hnc0⟩, hnB⟩
   rcases hAlast_5_or with hAl5 | hAl_lt
   ·
     have hAb_le1 : A_big.card <= 1 := by omega
     have hMr3_0 : M_r3.card = 0 := by
       by_contra hpos; have := hAbig_ge2_of M_r3 hMr3_props (by omega); omega
     have hM_le2 : ∀ v ∈ M, rem v <= 2 := fun v hv => by
       have h3 := hrem_le3 v
       have hne3 : rem v ≠ 3 := fun h => by
         have hp : 0 < M_r3.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h⟩⟩
         omega
       omega
     have hM_sum_le10 : ∑ v ∈ M, rem v <= 10 := by
       calc ∑ v ∈ M, rem v <= ∑ _v ∈ M, 2 := sum_le_sum hM_le2
         _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]
         _ <= 10 := by omega
     have hflo1 : (f c_lo).card = 1 := by omega
     have hM_eq5 : M.card = 5 := by
       have h1 : ∑ v ∈ M, rem v <= 2 * M.card := by
         calc _ <= ∑ _v ∈ M, 2 := sum_le_sum hM_le2
           _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
       omega
     have hM_all2 : ∀ v ∈ M, rem v = 2 := fun v hv => by
       by_contra hne
       have hle1 : rem v <= 1 := by have := hM_le2 v hv; omega
       have hrest : ∑ w ∈ M.erase v, rem w <= 8 := by
         calc _ <= ∑ _w ∈ M.erase v, 2 := sum_le_sum fun w hw => hM_le2 w (mem_erase.mp hw).2
           _ = 2 * (M.erase v).card := by rw [sum_const, smul_eq_mul, mul_comm]
           _ = 8 := by rw [card_erase_of_mem hv, hM_eq5]
       have hsp := add_sum_erase M rem hv; omega
     obtain ⟨v_lo, hvlo_eq⟩ := card_eq_one.mp hflo1
     have hvlo_mem : v_lo ∈ f c_lo := hvlo_eq ▸ mem_singleton_self v_lo
     have hvlo_act : v_lo ∈ act := hf_sub_act c_lo hvlo_mem
     have hvlo_r3 : rem v_lo = 3 := by
       have h1 : ∑ v ∈ f c_lo, (rem v - 1) = rem v_lo - 1 := by rw [hvlo_eq, sum_singleton]
       have h3 := hrem_le3 v_lo; omega
     have hAb0 : A_big.card = 0 := by
       have hsum13 : 13 <= ∑ v ∈ act, rem v := by
         have hsub : insert v_lo M ⊆ act := insert_subset hvlo_act inter_subset_left
         have hnM : v_lo ∉ M := fun hM => disjoint_left.mp (hSd v_lo) (mem_filter.mp hvlo_mem).2 (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hM).2⟩)
         have hle := sum_le_sum_of_subset hsub (f := rem)
         rw [sum_insert hnM] at hle; omega
       omega
     have hM_d2 : ∀ v ∈ M, d3 v = 2 := fun v hv => by
       have hv_act := (mem_inter.mp hv).1; have hvS := (mem_inter.mp hv).2
       have hge1 : 1 <= d3 v := by obtain ⟨A, _, hvA⟩ := hS'_mem ⟨(col4 c_lo).1, by omega⟩ v hvS; exact card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
       have hd := (mem_filter.mp hv_act).2
       by_contra hne2
       have hd1 : d3 v = 1 := by omega
       have hnc0 : v ∉ S' ⟨c0.1, by omega⟩ := fun hc0 => by
         obtain ⟨Ai, hAi_c, hv_Ai⟩ := hS'_mem ⟨(col4 c_lo).1, by omega⟩ v hvS
         obtain ⟨A0, hA0_c, hv_A0⟩ := hS'_mem ⟨c0.1, by omega⟩ v hc0
         have hne : Ai.1 ≠ A0.1 := fun he =>
           Fin.succAbove_ne c0 c_lo (Fin.ext (congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans ((congrArg c3 (Subtype.ext he)).trans hA0_c))))
         have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨Ai.2, hv_Ai⟩)
           (singleton_subset_iff.mpr (mem_filter.mpr ⟨A0.2, hv_A0⟩)) : ({Ai.1, A0.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
         rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
       have := hAbig_pos_of v hv_act hd1 hnc0; omega
     have hdj_MA : Disjoint M A_last := disjoint_left.mpr fun v hvM hvA => by
       have hd2 := hM_d2 v hvM; have hr2 := hM_all2 v hvM
       dsimp only [rem, need] at hr2; rw [if_pos (by omega : d3 v <= 2), hd2, if_pos hvA] at hr2; omega
     have h10 : 10 <= act.card := by
       have hsub : M ∪ A_last ⊆ act := union_subset inter_subset_left (hAlast_sub.trans sdiff_subset)
       have := card_le_card hsub; rw [card_union_of_disjoint hdj_MA, hM_eq5, hAl5] at this; exact this
     omega
   ·
     let M_d2_r2 := M.filter fun v => d3 v = 2 /\ rem v = 2
     have hMd2r2_le2 : M_d2_r2.card <= 2 := by
       have hsub : M_d2_r2 ⊆ (M ∩ t5) ∪ ((act \ t5) \ A_last) := fun v hv => by
         have hvM := (mem_filter.mp hv).1; have hd2 := (mem_filter.mp hv).2.1; have hr2 := (mem_filter.mp hv).2.2
         by_cases h5 : v ∈ t5
         . exact mem_union_left _ (mem_inter.mpr ⟨hvM, h5⟩)
         . have hna : v ∉ A_last := fun hA => by dsimp only [rem, need] at hr2; rw [if_pos (by omega : d3 v <= 2), hd2, if_pos hA] at hr2; omega
           exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hvM).1, h5⟩, hna⟩)
       have h1 := (card_le_card hsub).trans (card_union_le _ _)
       rw [card_sdiff_of_subset hAlast_sub] at h1; omega
     let M_1 := M.filter fun v => d3 v = 1
     let M_2 := M.filter fun v => d3 v = 2
     have hM_sp12 : M = M_1 ∪ M_2 := by
       ext v; simp only [mem_union, mem_filter, M_1, M_2]
       constructor
       . intro hv
         have hd := (mem_filter.mp (mem_inter.mp hv).1).2
         have hge1 : 1 <= d3 v := by obtain ⟨A, _, hvA⟩ := hS'_mem ⟨(col4 c_lo).1, by omega⟩ v (mem_inter.mp hv).2; exact card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
         by_cases h1 : d3 v = 1
         . exact Or.inl ⟨hv, h1⟩
         . exact Or.inr ⟨hv, by omega⟩
       . rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
     have hdj_M12 : Disjoint M_1 M_2 := disjoint_left.mpr fun v h1 h2 => by
       have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
     have hM1_props : ∀ v ∈ M_1, v ∉ t5 /\ v ∉ S' ⟨c0.1, by omega⟩ /\ v ∈ A_last := fun v hv => by
       have hvM := (mem_filter.mp hv).1; have hd1 := (mem_filter.mp hv).2
       have hv_act := (mem_inter.mp hvM).1; have hvS := (mem_inter.mp hvM).2
       have hnt5 : v ∉ t5 := fun h5 => by
         obtain ⟨Ai, hAi_c, hv_Ai⟩ := hS'_mem ⟨(col4 c_lo).1, by omega⟩ v hvS
         have hne : Ai.1 ≠ t5 := fun he => by
           have : c3 Ai = 5 := (congrArg c3 (Subtype.ext he : Ai = ⟨t5, ht5⟩)).trans ht5_c
           have := congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans this); dsimp only at this; omega
         have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨Ai.2, hv_Ai⟩)
           (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, h5⟩)) : ({Ai.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
         rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
       have hnc0 : v ∉ S' ⟨c0.1, by omega⟩ := fun hc0 => by
         obtain ⟨Ai, hAi_c, hv_Ai⟩ := hS'_mem ⟨(col4 c_lo).1, by omega⟩ v hvS
         obtain ⟨A0, hA0_c, hv_A0⟩ := hS'_mem ⟨c0.1, by omega⟩ v hc0
         have hne : Ai.1 ≠ A0.1 := fun he =>
           Fin.succAbove_ne c0 c_lo (Fin.ext (congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans ((congrArg c3 (Subtype.ext he)).trans hA0_c))))
         have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨Ai.2, hv_Ai⟩)
           (singleton_subset_iff.mpr (mem_filter.mpr ⟨A0.2, hv_A0⟩)) : ({Ai.1, A0.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
         rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
       exact ⟨hnt5, hnc0, hAlast_d1 v (mem_sdiff.mpr ⟨hv_act, hnt5⟩) (by omega)⟩
     have hM_sum_ub : ∑ v ∈ M, rem v <= M.card + M_1.card + M_r3.card + M_d2_r2.card := by
       have h1 : ∑ v ∈ M_1, rem v <= 2 * M_1.card + M_r3.card := by
         have hsp := sum_filter_add_sum_filter_not M_1 (fun v => rem v = 3) rem
         have hsub : M_1.filter (fun v => rem v = 3) ⊆ M_r3 := fun v hv => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
         have ha : ∑ v ∈ M_1.filter (fun v => rem v = 3), rem v = 3 * (M_1.filter fun v => rem v = 3).card := by
           rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
         have hb : ∑ v ∈ M_1.filter (fun v => ¬ rem v = 3), rem v <= 2 * (M_1.filter fun v => ¬ rem v = 3).card := by
           calc _ <= ∑ _v ∈ M_1.filter (fun v => ¬ rem v = 3), 2 := sum_le_sum fun v hv => by have := hrem_le3 v; have := (mem_filter.mp hv).2; omega
             _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
         have hc := card_filter_add_card_filter_not (s := M_1) (p := fun v => rem v = 3)
         have hle := card_le_card hsub; omega
       have h2 : ∑ v ∈ M_2, rem v <= M_2.card + M_d2_r2.card := by
         have hsp := sum_filter_add_sum_filter_not M_2 (fun v => rem v = 2) rem
         have heq : M_2.filter (fun v => rem v = 2) = M_d2_r2 := by ext v; simp [M_2, M_d2_r2, and_assoc]
         have ha : ∑ v ∈ M_2.filter (fun v => rem v = 2), rem v = 2 * M_d2_r2.card := by
           rw [heq, sum_congr rfl fun v hv => (mem_filter.mp hv).2.2, sum_const, smul_eq_mul, mul_comm]
         have hb : ∑ v ∈ M_2.filter (fun v => ¬ rem v = 2), rem v <= (M_2.filter fun v => ¬ rem v = 2).card := by
           calc _ <= ∑ _v ∈ M_2.filter (fun v => ¬ rem v = 2), 1 := sum_le_sum fun v hv => by
                 have hd2 := (mem_filter.mp (mem_filter.mp hv).1).2; have hne2 := (mem_filter.mp hv).2
                 dsimp only [rem, need] at hne2 ⊢; rw [if_pos (by omega : d3 v <= 2), hd2] at hne2 ⊢; omega
             _ = _ := by simp
         have hc := card_filter_add_card_filter_not (s := M_2) (p := fun v => rem v = 2)
         rw [heq] at hc; omega
       have hMc : M.card = M_1.card + M_2.card := by rw [hM_sp12, card_union_of_disjoint hdj_M12]
       have hsum_sp : ∑ v ∈ M, rem v = ∑ v ∈ M_1, rem v + ∑ v ∈ M_2, rem v := by rw [hM_sp12, sum_union hdj_M12]
       omega
     have hAl_ge_M : M.card <= A_last.card + 2 := by
       have h1 : (M \ t5).card <= (act \ t5).card := card_le_card (sdiff_subset_sdiff inter_subset_left subset_rfl)
       have h2 := card_sdiff_add_card_inter M t5
       have hAl_lt' : (act \ t5).card <= A_last.card + 1 := hAl_lt
       omega
     have hMr3_Abig : 1 <= M_r3.card -> 2 <= A_big.card := hAbig_ge2_of M_r3 hMr3_props
     have hMr3_le2 : M_r3.card <= 2 := by
       have hsub : M_r3 ⊆ (sOf cs_lo).erase v0 := fun v hv => by
         have hvM := (mem_filter.mp hv).1; have hvV := (mem_filter.mp (mem_sdiff.mp (hMr3_props v hv).1).1).2.2
         have hvne0 := (mem_erase.mp hvV).1
         rcases mem_union.mp (hEq_lo ▸ (mem_inter.mp hvM).2) with hs | ht
         . exact mem_erase.mpr ⟨hvne0, hs⟩
         . exfalso
           obtain ⟨cv, _, hv_scv⟩ := mem_biUnion.mp (mem_erase.mp hvV).2
           have hne : sOf cv ≠ t_lo := fun h => htlo_nv0 (h ▸ hsOf_v0 cv)
           have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hv_scv⟩)
             (singleton_subset_iff.mpr (mem_filter.mpr ⟨htlo_L, ht⟩)) : ({sOf cv, t_lo} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
           rw [card_pair hne] at h2; change 2 <= d3 v at h2
           have := (mem_filter.mp (mem_sdiff.mp (hMr3_props v hv).1).1).2.1; omega
       exact (card_le_card hsub).trans (by rw [card_erase_of_mem (hsOf_v0 cs_lo), hcard3 _ (hsOf_mem cs_lo)])
     have hM1_le_Al : M_1.card <= A_last.card := card_le_card fun v hv => (hM1_props v hv).2.2
     have hM1_Abig : 1 <= M_1.card -> 1 <= A_big.card := fun hpos => by
       obtain ⟨v, hv⟩ := card_pos.mp hpos
       exact hAbig_pos_of v (mem_inter.mp (mem_filter.mp hv).1).1 (mem_filter.mp hv).2 (hM1_props v hv).2.1
     have hMd2r2_le_M2 : M_d2_r2.card <= M_2.card := card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
     have hMr3_le_M1 : M_r3.card <= M_1.card := card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp (mem_sdiff.mp (hMr3_props v hv).1).1).2.1⟩
     have hMc_eq : M.card = M_1.card + M_2.card := by rw [hM_sp12, card_union_of_disjoint hdj_M12]
     have hsum_rem_exact : ∑ v ∈ act, rem v = 12 + (f c_lo).card := by
       rw [← hsum_loads, ← add_sum_erase univ (fun c => (f c).card) (mem_univ c_lo), ← hC4_eq, hC4_sum12]; omega
     let M_1O := M_1.filter fun v => v ∈ OutStar
     let M_1V := M_1.filter fun v => v ∈ Vstar
     have hM1_sp : M_1 = M_1V ∪ M_1O := by
       ext v; simp only [mem_union, mem_filter, M_1V, M_1O, OutStar, mem_sdiff]
       constructor
       . intro hv; by_cases hV : v ∈ Vstar
         . exact Or.inl ⟨hv, hV⟩
         . exact Or.inr ⟨hv, hact_sub_U12 (mem_inter.mp (mem_filter.mp hv).1).1, hV⟩
       . rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
     have hdj_M1VO : Disjoint M_1V M_1O := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).2).2 (mem_filter.mp h1).2
     have hM1V_le2 : M_1V.card <= 2 := by
       have hsub : M_1V ⊆ (sOf cs_lo).erase v0 := fun v hv => by
         have hv1 := (mem_filter.mp hv).1; have hvV := (mem_filter.mp hv).2
         have hvM := (mem_filter.mp hv1).1; have hd1 := (mem_filter.mp hv1).2
         rcases mem_union.mp (hEq_lo ▸ (mem_inter.mp hvM).2) with hs | ht
         . exact mem_erase.mpr ⟨(mem_erase.mp hvV).1, hs⟩
         . exfalso
           obtain ⟨cv, _, hv_scv⟩ := mem_biUnion.mp (mem_erase.mp hvV).2
           have hne : sOf cv ≠ t_lo := fun h => htlo_nv0 (h ▸ hsOf_v0 cv)
           have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hv_scv⟩)
             (singleton_subset_iff.mpr (mem_filter.mpr ⟨htlo_L, ht⟩)) : ({sOf cv, t_lo} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
           rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega
       exact (card_le_card hsub).trans (by rw [card_erase_of_mem (hsOf_v0 cs_lo), hcard3 _ (hsOf_mem cs_lo)])
     have hM1O_le2 : M_1O.card <= 2 := by
       have hsub : M_1O ⊆ OutStar := fun v hv => (mem_filter.mp hv).2
       have hO2 : OutStar.card = 2 := by
         have hV10 : Vstar.card = 10 := by
           have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin 5))) (fun cs : Fin 5 => (sOf cs).erase v0) := by
             intro c1 _ c2 _ hne
             refine disjoint_left.mpr fun v hv1 hv2 => ?_
             have hvne := (mem_erase.mp hv1).1
             have hsub' : ({v0, v} : (Finset (Fin 13))) ⊆ sOf c1 ∩ sOf c2 :=
               insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
                 (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hv1).2, (mem_erase.mp hv2).2⟩))
             have hle := (card_le_card hsub').trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => hne (hsOf_inj h)))
             rw [card_pair hvne.symm] at hle; omega
           have heq : Vstar = univ.biUnion fun cs : Fin 5 => (sOf cs).erase v0 := by
             ext v; simp only [Vstar, mem_erase, mem_biUnion, mem_univ, true_and]
             exact ⟨fun ⟨h1, cs, hc⟩ => ⟨cs, h1, hc⟩, fun ⟨cs, h1, hc⟩ => ⟨h1, cs, hc⟩⟩
           rw [heq, card_biUnion hdisj]
           rw [sum_congr rfl fun cs _ => by rw [card_erase_of_mem (hsOf_v0 cs), hcard3 _ (hsOf_mem cs)],
             sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
         have hsubV : Vstar ⊆ univ.erase v0 := fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ v⟩
         rw [card_sdiff_of_subset hsubV, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin, hV10]
       exact (card_le_card hsub).trans (le_of_eq hO2)
     have hM1_sum_sharp : ∑ v ∈ M_1, rem v + (M_1O ∩ A_big).card <= 2 * M_1.card + M_r3.card := by
       have hV_sum : ∑ v ∈ M_1V, rem v <= 2 * M_1V.card + M_r3.card := by
         have hsp := sum_filter_add_sum_filter_not M_1V (fun v => rem v = 3) rem
         have hsub : M_1V.filter (fun v => rem v = 3) ⊆ M_r3 := fun v hv =>
           mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1).1, (mem_filter.mp hv).2⟩
         have ha : ∑ v ∈ M_1V.filter (fun v => rem v = 3), rem v = 3 * (M_1V.filter fun v => rem v = 3).card := by
           rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
         have hb : ∑ v ∈ M_1V.filter (fun v => ¬ rem v = 3), rem v <= 2 * (M_1V.filter fun v => ¬ rem v = 3).card := by
           calc _ <= ∑ _v ∈ M_1V.filter (fun v => ¬ rem v = 3), 2 := sum_le_sum fun v hv => by have := hrem_le3 v; have := (mem_filter.mp hv).2; omega
             _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
         have hc := card_filter_add_card_filter_not (s := M_1V) (p := fun v => rem v = 3)
         have hle := card_le_card hsub; omega
       have hO_sum : ∑ v ∈ M_1O, rem v + (M_1O ∩ A_big).card <= 2 * M_1O.card := by
         have hsp : M_1O = (M_1O \ A_big) ∪ (M_1O ∩ A_big) := (sdiff_union_inter M_1O A_big).symm
         have hdj : Disjoint (M_1O \ A_big) (M_1O ∩ A_big) := disjoint_sdiff_inter M_1O A_big
         have h1 : ∑ v ∈ M_1O ∩ A_big, rem v <= (M_1O ∩ A_big).card := by
           calc _ <= ∑ _v ∈ M_1O ∩ A_big, 1 := sum_le_sum fun v hv => by
                 have hvO := (mem_inter.mp hv).1; have hvB := (mem_inter.mp hv).2
                 have hv1 := (mem_filter.mp hvO).1; have hO := (mem_filter.mp hvO).2
                 have hv_act := (mem_inter.mp (mem_filter.mp hv1).1).1
                 have hd1 := (mem_filter.mp hv1).2; have hAl := (hM1_props v hv1).2.2
                 have ht2 := hOA_t2 (mem_inter.mpr ⟨hO, hv_act⟩)
                 dsimp only [rem, need]; rw [if_pos (by omega : d3 v <= 2), hd1, if_pos ht2, if_pos hvB, if_pos hAl]
             _ = _ := by simp
         have h2 : ∑ v ∈ M_1O \ A_big, rem v <= 2 * (M_1O \ A_big).card := by
           calc _ <= ∑ _v ∈ M_1O \ A_big, 2 := sum_le_sum fun v hv => by
                 have hvO := (mem_sdiff.mp hv).1
                 have hv1 := (mem_filter.mp hvO).1; have hO := (mem_filter.mp hvO).2
                 have hv_act := (mem_inter.mp (mem_filter.mp hv1).1).1
                 have hd1 := (mem_filter.mp hv1).2; have hAl := (hM1_props v hv1).2.2
                 have ht2 := hOA_t2 (mem_inter.mpr ⟨hO, hv_act⟩)
                 dsimp only [rem, need]; rw [if_pos (by omega : d3 v <= 2), hd1, if_pos ht2, if_pos hAl]; omega
             _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
         have hcs := card_sdiff_add_card_inter M_1O A_big
         have hsum_sp : ∑ v ∈ M_1O, rem v = ∑ v ∈ M_1O \ A_big, rem v + ∑ v ∈ M_1O ∩ A_big, rem v := by
           rw [← sum_union hdj, sdiff_union_inter]
         omega
       have hM1c : M_1.card = M_1V.card + M_1O.card := by rw [hM1_sp, card_union_of_disjoint hdj_M1VO]
       have hsum_sp : ∑ v ∈ M_1, rem v = ∑ v ∈ M_1V, rem v + ∑ v ∈ M_1O, rem v := by
         rw [hM1_sp, sum_union hdj_M1VO]
       omega
     have hM_sum_sharp : ∑ v ∈ M, rem v + (M_1O ∩ A_big).card <= M.card + M_1.card + M_r3.card + M_d2_r2.card := by
       have h2 : ∑ v ∈ M_2, rem v <= M_2.card + M_d2_r2.card := by
         have hsp := sum_filter_add_sum_filter_not M_2 (fun v => rem v = 2) rem
         have heq : M_2.filter (fun v => rem v = 2) = M_d2_r2 := by ext v; simp [M_2, M_d2_r2, and_assoc]
         have ha : ∑ v ∈ M_2.filter (fun v => rem v = 2), rem v = 2 * M_d2_r2.card := by
           rw [heq, sum_congr rfl fun v hv => (mem_filter.mp hv).2.2, sum_const, smul_eq_mul, mul_comm]
         have hb : ∑ v ∈ M_2.filter (fun v => ¬ rem v = 2), rem v <= (M_2.filter fun v => ¬ rem v = 2).card := by
           calc _ <= ∑ _v ∈ M_2.filter (fun v => ¬ rem v = 2), 1 := sum_le_sum fun v hv => by
                 have hd2 := (mem_filter.mp (mem_filter.mp hv).1).2; have hne2 := (mem_filter.mp hv).2
                 dsimp only [rem, need] at hne2 ⊢; rw [if_pos (by omega : d3 v <= 2), hd2] at hne2 ⊢; omega
             _ = _ := by simp
         have hc := card_filter_add_card_filter_not (s := M_2) (p := fun v => rem v = 2)
         rw [heq] at hc; omega
       have hsum_sp : ∑ v ∈ M, rem v = ∑ v ∈ M_1, rem v + ∑ v ∈ M_2, rem v := by
         rw [hM_sp12, sum_union hdj_M12]
       omega
     let Lo3 := (f c_lo).filter fun v => rem v = 3
     have hLo3_le : Lo3.card <= (f c_lo).card := card_le_card (filter_subset _ _)
     have hlo_sum_sharp : ∑ v ∈ f c_lo, (rem v - 1) <= (f c_lo).card + Lo3.card := by
       have hsp := sum_filter_add_sum_filter_not (f c_lo) (fun v => rem v = 3) (fun v => rem v - 1)
       have h1 : ∑ v ∈ Lo3, (rem v - 1) = 2 * Lo3.card := by
         rw [sum_congr rfl fun v hv => (show rem v - 1 = 2 by have := (mem_filter.mp hv).2; omega),
           sum_const, smul_eq_mul, mul_comm]
       have h2 : ∑ v ∈ (f c_lo).filter (fun v => ¬ rem v = 3), (rem v - 1) <= ((f c_lo).filter fun v => ¬ rem v = 3).card := by
         calc _ <= ∑ _v ∈ (f c_lo).filter (fun v => ¬ rem v = 3), 1 := sum_le_sum fun v hv => by
               have := hrem_le3 v; have := (mem_filter.mp hv).2; omega
           _ = _ := by simp
       have hc := card_filter_add_card_filter_not (s := f c_lo) (p := fun v => rem v = 3)
       change ∑ v ∈ Lo3, (rem v - 1) + ∑ v ∈ (f c_lo).filter (fun v => ¬ rem v = 3), (rem v - 1) = ∑ v ∈ f c_lo, (rem v - 1) at hsp
       change Lo3.card + ((f c_lo).filter fun v => ¬ rem v = 3).card = (f c_lo).card at hc
       omega
     have hraw_AM_base : 4 * (A_big.card + M_1.card - (M_1V.card - M_r3.card) - (M_1O ∩ A_big).card) + 2 * M_2.card + 2 * Lo3.card <= 20 := by
       have hdj_AM2 : Disjoint (A_big ∪ M_1) M_2 := disjoint_left.mpr fun v h1 h2 => by
         have hd2 := (mem_filter.mp h2).2
         rcases mem_union.mp h1 with hA | hM1
         . have := hAbig_d3le1 v hA; omega
         . have := (mem_filter.mp hM1).2; omega
       have hsub : (A_big ∪ M_1) ∪ M_2 ⊆ act :=
         union_subset (union_subset (hAbig_sub.trans sdiff_subset) ((filter_subset _ _).trans inter_subset_left)) ((filter_subset _ _).trans inter_subset_left)
       have hLo3_extra : ∀ v ∈ Lo3, (d3 v = 0 /\ v ∈ A_big) \/ (d3 v = 1 /\ v ∉ (A_big ∪ M_1) ∪ M_2) := fun v hv => by
         have hvlo := (mem_filter.mp hv).1; have hr3 := (mem_filter.mp hv).2
         have hv_act := hf_sub_act c_lo hvlo
         have hnvM : v ∉ M := fun hM => disjoint_left.mp (hSd v) (mem_filter.mp hvlo).2 (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hM).2⟩)
         have hdle1 : d3 v <= 1 := by
           by_contra h2; have := (mem_filter.mp hv_act).2
           dsimp only [rem, need] at hr3; rw [if_pos (by omega : d3 v <= 2)] at hr3; omega
         by_cases h0 : d3 v = 0
         . exact Or.inl ⟨h0, hD0_Abig v hv_act h0⟩
         . have hd1 : d3 v = 1 := by omega
           have hnA : v ∉ A_big := fun hA => by
             by_cases h5 : v ∈ t5
             . have hO : v ∈ OutStar := mem_sdiff.mpr ⟨hact_sub_U12 hv_act, fun hV => by
                 obtain ⟨cv, _, hcv⟩ := mem_biUnion.mp (mem_erase.mp hV).2
                 have hne : sOf cv ≠ t5 := fun h => ht5_nv0 (h ▸ hsOf_v0 cv)
                 have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨hsOf_mem cv, hcv⟩)
                   (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, h5⟩)) : ({sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
                 rw [card_pair hne] at h2; change 2 <= d3 v at h2; omega⟩
               have ht2 := hOA_t2 (mem_inter.mpr ⟨hO, hv_act⟩)
               dsimp only [rem, need] at hr3; rw [if_pos (by omega : d3 v <= 2), hd1, if_pos ht2, if_pos hA] at hr3; omega
             . have hAl := hAlast_d1 v (mem_sdiff.mpr ⟨hv_act, h5⟩) (by omega)
               dsimp only [rem, need] at hr3; rw [if_pos (by omega : d3 v <= 2), hd1, if_pos hA, if_pos hAl] at hr3; omega
           refine Or.inr ⟨hd1, fun hu => ?_⟩
           rcases mem_union.mp hu with hAM1 | hM2
           . rcases mem_union.mp hAM1 with hA | hM1
             . exact hnA hA
             . exact hnvM (mem_filter.mp hM1).1
           . exact hnvM (mem_filter.mp hM2).1
       have h1 : 4 * (A_big ∪ M_1).card + 2 * (Lo3.filter fun v => d3 v = 0).card <= ∑ v ∈ A_big ∪ M_1, (6 - 2 * d3 v) := by
         have hsub0 : Lo3.filter (fun v => d3 v = 0) ⊆ A_big ∪ M_1 := fun v hv =>
           mem_union_left _ (hD0_Abig v (hf_sub_act c_lo (mem_filter.mp (mem_filter.mp hv).1).1) (mem_filter.mp hv).2)
         have hsp := sum_filter_add_sum_filter_not (A_big ∪ M_1) (fun v => v ∈ Lo3.filter fun w => d3 w = 0) (fun v => 6 - 2 * d3 v)
         have heq : (A_big ∪ M_1).filter (fun v => v ∈ Lo3.filter fun w => d3 w = 0) = Lo3.filter fun w => d3 w = 0 := by
           ext v; simp only [mem_filter, and_iff_right_iff_imp]; intro h; exact hsub0 (mem_filter.mpr h)
         have ha : 6 * (Lo3.filter fun v => d3 v = 0).card <= ∑ v ∈ Lo3.filter (fun v => d3 v = 0), (6 - 2 * d3 v) := by
           calc _ = ∑ _v ∈ Lo3.filter (fun v => d3 v = 0), 6 := by rw [sum_const, smul_eq_mul, mul_comm]
             _ <= _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
         have hb : 4 * ((A_big ∪ M_1).filter fun v => ¬ v ∈ Lo3.filter fun w => d3 w = 0).card <=
             ∑ v ∈ (A_big ∪ M_1).filter (fun v => ¬ v ∈ Lo3.filter fun w => d3 w = 0), (6 - 2 * d3 v) := by
           calc _ = ∑ _v ∈ (A_big ∪ M_1).filter (fun v => ¬ v ∈ Lo3.filter fun w => d3 w = 0), 4 := by rw [sum_const, smul_eq_mul, mul_comm]
             _ <= _ := sum_le_sum fun v hv => by
                   rcases mem_union.mp (mem_filter.mp hv).1 with hA | hM1
                   . have := hAbig_d3le1 v hA; omega
                   . have := (mem_filter.mp hM1).2; omega
         have hc := card_filter_add_card_filter_not (s := A_big ∪ M_1) (p := fun v => v ∈ Lo3.filter fun w => d3 w = 0)
         rw [heq] at hsp hc; omega
       have h2 : 2 * M_2.card <= ∑ v ∈ M_2, (6 - 2 * d3 v) := by
         calc _ = ∑ _v ∈ M_2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
           _ <= _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
       have h3 : 4 * (Lo3.filter fun v => ¬ d3 v = 0).card <= ∑ v ∈ Lo3.filter (fun v => ¬ d3 v = 0), (6 - 2 * d3 v) := by
         calc _ = ∑ _v ∈ Lo3.filter (fun v => ¬ d3 v = 0), 4 := by rw [sum_const, smul_eq_mul, mul_comm]
           _ <= _ := sum_le_sum fun v hv => by
                 rcases hLo3_extra v (mem_filter.mp hv).1 with ⟨h0, _⟩ | ⟨h1', _⟩
                 . exact absurd h0 (mem_filter.mp hv).2
                 . omega
       have hdj_Lo : Disjoint ((A_big ∪ M_1) ∪ M_2) (Lo3.filter fun v => ¬ d3 v = 0) :=
         Finset.disjoint_right.mpr fun v hv hu => by
           rcases hLo3_extra v (mem_filter.mp hv).1 with ⟨h0, _⟩ | ⟨_, hnu⟩
           . exact absurd h0 (mem_filter.mp hv).2
           . exact hnu hu
       have hsub_all : ((A_big ∪ M_1) ∪ M_2) ∪ (Lo3.filter fun v => ¬ d3 v = 0) ⊆ act :=
         union_subset hsub (fun v hv => hf_sub_act c_lo (mem_filter.mp (mem_filter.mp hv).1).1)
       have hsum_all := sum_le_sum_of_subset hsub_all (f := fun v => 6 - 2 * d3 v)
       rw [sum_union hdj_Lo, sum_union hdj_AM2] at hsum_all
       have hLo_sp := card_filter_add_card_filter_not (s := Lo3) (p := fun v => d3 v = 0)
       have hun_c := card_union_add_card_inter A_big M_1
       have hinter_sp : (A_big ∩ M_1).card = (M_1V ∩ A_big).card + (M_1O ∩ A_big).card := by
         have heq : A_big ∩ M_1 = (M_1V ∩ A_big) ∪ (M_1O ∩ A_big) := by
           rw [hM1_sp, inter_union_distrib_left, inter_comm A_big M_1V, inter_comm A_big M_1O]
         rw [heq, card_union_of_disjoint (hdj_M1VO.mono inter_subset_left inter_subset_left)]
       have hM1VA_le : (M_1V ∩ A_big).card <= M_1V.card - M_r3.card := by
         have hsub' : M_1V ∩ A_big ⊆ M_1V \ M_r3 := fun v hv =>
           mem_sdiff.mpr ⟨(mem_inter.mp hv).1, fun hr3 => (hMr3_props v hr3).2 (mem_inter.mp hv).2⟩
         have hsub_r : M_r3 ⊆ M_1V := fun v hv =>
           mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp (mem_sdiff.mp (hMr3_props v hv).1).1).2.1⟩,
             (mem_filter.mp (mem_sdiff.mp (hMr3_props v hv).1).1).2.2⟩
         have := card_le_card hsub'; rwa [card_sdiff_of_subset hsub_r] at this
       omega
     have hAb_VO : M_1V.card = 0 \/ M_1O.card = 0 \/ 2 <= A_big.card := by
       by_cases hV0 : M_1V.card = 0
       . exact Or.inl hV0
       . by_cases hO0 : M_1O.card = 0
         . exact Or.inr (Or.inl hO0)
         . obtain ⟨vV, hvV⟩ := card_pos.mp (Nat.pos_of_ne_zero hV0)
           obtain ⟨vO, hvO⟩ := card_pos.mp (Nat.pos_of_ne_zero hO0)
           have hvV1 := (mem_filter.mp hvV).1; have hvO1 := (mem_filter.mp hvO).1
           exact Or.inr (Or.inr (hAbig_ge2_VO vV vO
             (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hvV1).1).1, (mem_filter.mp hvV1).2, (mem_filter.mp hvV).2⟩, (hM1_props vV hvV1).2.1⟩)
             (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hvO1).1).1, (mem_filter.mp hvO1).2, (mem_filter.mp hvO).2⟩, (hM1_props vO hvO1).2.1⟩)))
     have hAb_r3 : M_r3.card = 0 \/ 2 <= A_big.card := by
       by_cases h : M_r3.card = 0; exact Or.inl h; exact Or.inr (hMr3_Abig (by omega))
     have hAb_m1 : M_1.card = 0 \/ 1 <= A_big.card := by
       by_cases h : M_1.card = 0; exact Or.inl h; exact Or.inr (hM1_Abig (by omega))
     have hM1c : M_1.card = M_1V.card + M_1O.card := by rw [hM1_sp, card_union_of_disjoint hdj_M1VO]
     have hMr3_le_M1V : M_r3.card <= M_1V.card := card_le_card fun v hv =>
       mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp (mem_sdiff.mp (hMr3_props v hv).1).1).2.1⟩,
         (mem_filter.mp (mem_sdiff.mp (hMr3_props v hv).1).1).2.2⟩
     have hoA_le_O : (M_1O ∩ A_big).card <= M_1O.card := card_le_card inter_subset_left
     have hoA_le_A : (M_1O ∩ A_big).card <= A_big.card := card_le_card inter_subset_right
     have hAl_lt' : (act \ t5).card <= A_last.card + 1 := hAl_lt
     have h12_comb : 12 <= (M.card + M_1.card + M_r3.card + M_d2_r2.card - (M_1O ∩ A_big).card) + (f c_lo).card + Lo3.card := by omega
     have hAbAl_ub : A_big.card + A_last.card + 12 + (f c_lo).card + 2 <= 20 := by omega
     by_cases hflo0 : (f c_lo).card = 0
     . exact c4_le2_arith_322221 hlo_le1 hLo3_le hM_le5 hM1c hMc_eq hM1V_le2 hM1O_le2
         hMr3_le_M1V hMd2r2_le2 hMd2r2_le_M2 hAbAl_ub hM1_le_Al hAl_ge_M hAb_r3 hAb_m1 hAb_VO
         hoA_le_O hoA_le_A h12_comb (Or.inl ⟨Or.inr hflo0, hraw_AM_base⟩)
     . have hflo1 : (f c_lo).card = 1 := by omega
       obtain ⟨v_lo, hvlo_eq⟩ := card_eq_one.mp hflo1
       have hvlo_mem : v_lo ∈ f c_lo := hvlo_eq ▸ mem_singleton_self v_lo
       have hvlo_act : v_lo ∈ act := hf_sub_act c_lo hvlo_mem
       have hvlo_nM : v_lo ∉ M := fun hM =>
         disjoint_left.mp (hSd v_lo) (mem_filter.mp hvlo_mem).2 (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hM).2⟩)
       by_cases hnt5 : v_lo ∉ t5
       . have hsub : (M \ t5) ∪ {v_lo} ⊆ act \ t5 :=
           union_subset (sdiff_subset_sdiff inter_subset_left subset_rfl) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hvlo_act, hnt5⟩))
         have hle := card_le_card hsub
         rw [card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (fun h => hvlo_nM (mem_sdiff.mp h).1)), card_singleton] at hle
         have hsp := card_sdiff_add_card_inter M t5
         have hM_le_Al1 : M.card <= A_last.card + 1 := by omega
         exact c4_le2_arith_322221 hlo_le1 hLo3_le hM_le5 hM1c hMc_eq hM1V_le2 hM1O_le2
           hMr3_le_M1V hMd2r2_le2 hMd2r2_le_M2 hAbAl_ub hM1_le_Al hAl_ge_M hAb_r3 hAb_m1 hAb_VO
           hoA_le_O hoA_le_A h12_comb (Or.inl ⟨Or.inl hM_le_Al1, hraw_AM_base⟩)
       . push Not at hnt5
         obtain ⟨xa, hxa⟩ := hxa_ne; obtain ⟨xb, hxb⟩ := hxb_ne
         have hxab : xa ≠ xb := fun h => disjoint_left.mp hd_ab (mem_inter.mp hxa).1 (h ▸ (mem_inter.mp hxb).1)
         by_cases hxv : v_lo = xa \/ v_lo = xb
         . have hvlo_c0 : v_lo ∈ S' ⟨c0.1, by omega⟩ := by
             rcases hxv with rfl | rfl
             . exact hSc0_eq ▸ mem_union_right _ (mem_union_left _ (mem_inter.mp hxa).1)
             . exact hSc0_eq ▸ mem_union_right _ (mem_union_right _ (mem_inter.mp hxb).1)
           have hvlo_nA : v_lo ∉ A_big := fun hA => (mem_sdiff.mp (hAbig_sub hA)).2 hvlo_c0
           have hvlo_d2 : d3 v_lo = 2 := by
             have hge2 : 2 <= d3 v_lo := by
               rcases hxv with rfl | rfl
               . have hne : t_a ≠ t5 := fun he => by
                   have : c3 ⟨t_a, hta⟩ = 5 := (congrArg c3 (Subtype.ext he : (⟨t_a, hta⟩ : ↑L3) = ⟨t5, ht5⟩)).trans ht5_c
                   have := congrArg (fun x : Fin 6 => x.1) (hta_c.symm.trans this); dsimp only at this; omega
                 have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨hta, (mem_inter.mp hxa).1⟩)
                   (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hnt5⟩)) : ({t_a, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v_lo ∈ b)
                 rwa [card_pair hne] at h2
               . have hne : t_b ≠ t5 := fun he => by
                   have : c3 ⟨t_b, htb⟩ = 5 := (congrArg c3 (Subtype.ext he : (⟨t_b, htb⟩ : ↑L3) = ⟨t5, ht5⟩)).trans ht5_c
                   have := congrArg (fun x : Fin 6 => x.1) (htb_c.symm.trans this); dsimp only at this; omega
                 have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨htb, (mem_inter.mp hxb).1⟩)
                   (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, hnt5⟩)) : ({t_b, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v_lo ∈ b)
                 rwa [card_pair hne] at h2
             have := (mem_filter.mp hvlo_act).2; omega
           have hLo3_0 : Lo3.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
             have hv_eq : v = v_lo := mem_singleton.mp (hvlo_eq ▸ (mem_filter.mp hv).1)
             have hr3 := (mem_filter.mp hv).2; subst hv_eq
             dsimp only [rem, need] at hr3; rw [if_pos (by omega : d3 v <= 2), hvlo_d2] at hr3; omega)
           have hraw_plus2 : 4 * (A_big.card + M_1.card - (M_1V.card - M_r3.card) - (M_1O ∩ A_big).card) + 2 * M_2.card + 2 <= 20 := by
             have hdj_AM2 : Disjoint (A_big ∪ M_1) M_2 := disjoint_left.mpr fun v h1 h2 => by
               have hd2 := (mem_filter.mp h2).2
               rcases mem_union.mp h1 with hA | hM1
               . have := hAbig_d3le1 v hA; omega
               . have := (mem_filter.mp hM1).2; omega
             have hdj_v : v_lo ∉ (A_big ∪ M_1) ∪ M_2 := fun hu => by
               rcases mem_union.mp hu with hAM1 | hM2
               . rcases mem_union.mp hAM1 with hA | hM1
                 . exact hvlo_nA hA
                 . exact hvlo_nM (mem_filter.mp hM1).1
               . exact hvlo_nM (mem_filter.mp hM2).1
             have hsub_all : insert v_lo ((A_big ∪ M_1) ∪ M_2) ⊆ act :=
               insert_subset hvlo_act (union_subset (union_subset (hAbig_sub.trans sdiff_subset) ((filter_subset _ _).trans inter_subset_left)) ((filter_subset _ _).trans inter_subset_left))
             have h1 : 4 * (A_big ∪ M_1).card <= ∑ v ∈ A_big ∪ M_1, (6 - 2 * d3 v) := by
               calc _ = ∑ _v ∈ A_big ∪ M_1, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
                 _ <= _ := sum_le_sum fun v hv => by
                       rcases mem_union.mp hv with hA | hM1
                       . have := hAbig_d3le1 v hA; omega
                       . have := (mem_filter.mp hM1).2; omega
             have h2 : 2 * M_2.card <= ∑ v ∈ M_2, (6 - 2 * d3 v) := by
               calc _ = ∑ _v ∈ M_2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                 _ <= _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
             have hsum_all := sum_le_sum_of_subset hsub_all (f := fun v => 6 - 2 * d3 v)
             rw [sum_insert hdj_v, sum_union hdj_AM2, hvlo_d2] at hsum_all
             have hun_c := card_union_add_card_inter A_big M_1
             have hinter_sp : (A_big ∩ M_1).card = (M_1V ∩ A_big).card + (M_1O ∩ A_big).card := by
               have heq : A_big ∩ M_1 = (M_1V ∩ A_big) ∪ (M_1O ∩ A_big) := by
                 rw [hM1_sp, inter_union_distrib_left, inter_comm A_big M_1V, inter_comm A_big M_1O]
               rw [heq, card_union_of_disjoint (hdj_M1VO.mono inter_subset_left inter_subset_left)]
             have hM1VA_le : (M_1V ∩ A_big).card <= M_1V.card - M_r3.card := by
               have hsub' : M_1V ∩ A_big ⊆ M_1V \ M_r3 := fun v hv =>
                 mem_sdiff.mpr ⟨(mem_inter.mp hv).1, fun hr3 => (hMr3_props v hr3).2 (mem_inter.mp hv).2⟩
               have hsub_r : M_r3 ⊆ M_1V := fun v hv =>
                 mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp (mem_sdiff.mp (hMr3_props v hv).1).1).2.1⟩,
                   (mem_filter.mp (mem_sdiff.mp (hMr3_props v hv).1).1).2.2⟩
               have := card_le_card hsub'; rwa [card_sdiff_of_subset hsub_r] at this
             omega
           exact c4_le2_arith_322221 hlo_le1 hLo3_le hM_le5 hM1c hMc_eq hM1V_le2 hM1O_le2
             hMr3_le_M1V hMd2r2_le2 hMd2r2_le_M2 hAbAl_ub hM1_le_Al hAl_ge_M hAb_r3 hAb_m1 hAb_VO
             hoA_le_O hoA_le_A h12_comb (Or.inr ⟨hflo1, hLo3_0, hraw_plus2⟩)
         ·
           push Not at hxv
           have hMt5_0 : (M ∩ t5).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
             have hvM := (mem_inter.mp hv).1; have hvt5 := (mem_inter.mp hv).2
             have hv_ne_vlo : v ≠ v_lo := fun h => hvlo_nM (h ▸ hvM)
             have ht5_eq : t5 = {xa, xb, v_lo} := (eq_of_subset_of_card_le
               (insert_subset (mem_inter.mp hxa).2 (insert_subset (mem_inter.mp hxb).2 (singleton_subset_iff.mpr hnt5)))
               (by rw [card_insert_of_notMem (by simp [hxab, hxv.1.symm]), card_pair hxv.2.symm, hcard3 t5 ht5])).symm
             rw [ht5_eq] at hvt5; simp only [mem_insert, mem_singleton] at hvt5
             rcases hvt5 with rfl | rfl | rfl
             . obtain ⟨Ai, hAi_c, hv_Ai⟩ := hS'_mem ⟨(col4 c_lo).1, by omega⟩ v (mem_inter.mp hvM).2
               have hne1 : Ai.1 ≠ t_a := fun he => Fin.succAbove_ne c0 c_lo (Fin.ext (congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans ((congrArg c3 (Subtype.ext he)).trans hta_c))))
               have hne2 : Ai.1 ≠ t5 := fun he => by have : c3 Ai = 5 := (congrArg c3 (Subtype.ext he : Ai = ⟨t5, ht5⟩)).trans ht5_c; have := congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans this); dsimp only at this; omega
               have hne3 : t_a ≠ t5 := fun he => by have : c3 ⟨t_a, hta⟩ = 5 := (congrArg c3 (Subtype.ext he : (⟨t_a, hta⟩ : ↑L3) = ⟨t5, ht5⟩)).trans ht5_c; have := congrArg (fun x : Fin 6 => x.1) (hta_c.symm.trans this); dsimp only at this; omega
               have h3 := card_le_card (insert_subset (mem_filter.mpr ⟨Ai.2, hv_Ai⟩) (insert_subset (mem_filter.mpr ⟨hta, (mem_inter.mp hxa).1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, (mem_inter.mp hxa).2⟩))) : ({Ai.1, t_a, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
               rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at h3
               change 3 <= d3 v at h3; have := (mem_filter.mp (mem_inter.mp hvM).1).2; omega
             . obtain ⟨Ai, hAi_c, hv_Ai⟩ := hS'_mem ⟨(col4 c_lo).1, by omega⟩ v (mem_inter.mp hvM).2
               have hne1 : Ai.1 ≠ t_b := fun he => Fin.succAbove_ne c0 c_lo (Fin.ext (congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans ((congrArg c3 (Subtype.ext he)).trans htb_c))))
               have hne2 : Ai.1 ≠ t5 := fun he => by have : c3 Ai = 5 := (congrArg c3 (Subtype.ext he : Ai = ⟨t5, ht5⟩)).trans ht5_c; have := congrArg (fun x : Fin 6 => x.1) (hAi_c.symm.trans this); dsimp only at this; omega
               have hne3 : t_b ≠ t5 := fun he => by have : c3 ⟨t_b, htb⟩ = 5 := (congrArg c3 (Subtype.ext he : (⟨t_b, htb⟩ : ↑L3) = ⟨t5, ht5⟩)).trans ht5_c; have := congrArg (fun x : Fin 6 => x.1) (htb_c.symm.trans this); dsimp only at this; omega
               have h3 := card_le_card (insert_subset (mem_filter.mpr ⟨Ai.2, hv_Ai⟩) (insert_subset (mem_filter.mpr ⟨htb, (mem_inter.mp hxb).1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, (mem_inter.mp hxb).2⟩))) : ({Ai.1, t_b, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b)
               rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at h3
               change 3 <= d3 v at h3; have := (mem_filter.mp (mem_inter.mp hvM).1).2; omega
             . exact hv_ne_vlo rfl)
           have h1 : (M \ t5).card <= (act \ t5).card := card_le_card (sdiff_subset_sdiff inter_subset_left subset_rfl)
           have h2 := card_sdiff_add_card_inter M t5
           have hM_le_Al1 : M.card <= A_last.card + 1 := by omega
           exact c4_le2_arith_322221 hlo_le1 hLo3_le hM_le5 hM1c hMc_eq hM1V_le2 hM1O_le2
             hMr3_le_M1V hMd2r2_le2 hMd2r2_le_M2 hAbAl_ub hM1_le_Al hAl_ge_M hAb_r3 hAb_m1 hAb_VO
             hoA_le_O hoA_le_A h12_comb (Or.inl ⟨Or.inl hM_le_Al1, hraw_AM_base⟩)
 have hGood4_empty : Good4 = ∅ -> ∀ i : Fin 4, (f i).card <= 3 := fun hG0 c_hi => by
   by_contra hgt; push Not at hgt
   have hhi4 : (f c_hi).card = 4 := by have := hload_le4 c_hi; omega
   have hall_le2 : ∀ v ∈ act, rem v <= 2 := fun v hv => hnotG4_le2 v hv (by rw [hG0]; exact notMem_empty v)
   have hall_r2_B3 : ∀ v ∈ act, rem v = 2 -> v ∈ B3_2 := fun v hv hr2 =>
     mem_filter.mpr ⟨hnotG4_r2_B3 v hv (by rw [hG0]; exact notMem_empty v) hr2, hr2⟩
   have hsum_le12 : ∑ v ∈ act, rem v <= 12 := by
     have hsp := sum_filter_add_sum_filter_not act (fun v => rem v = 2) rem
     have hsub2 : act.filter (fun v => rem v = 2) ⊆ B3_2 := fun v hv => hall_r2_B3 v (mem_filter.mp hv).1 (mem_filter.mp hv).2
     have h2 : ∑ v ∈ act.filter (fun v => rem v = 2), rem v = 2 * (act.filter fun v => rem v = 2).card := by
       rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
     have h1 : ∑ v ∈ act.filter (fun v => ¬ rem v = 2), rem v <= (act.filter fun v => ¬ rem v = 2).card := by
       calc _ <= ∑ _v ∈ act.filter (fun v => ¬ rem v = 2), 1 := sum_le_sum fun v hv => by have := hall_le2 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
         _ = _ := by simp
     have hc := card_filter_add_card_filter_not (s := act) (p := fun v => rem v = 2)
     have hle4 := (card_le_card hsub2).trans hB3_2_le4
     by_cases h9 : act.card <= 8
     . omega
     . have hact9 : act.card = 9 := by omega
       have ht5_le3 : (act ∩ t5).card <= 3 := (card_le_card inter_subset_right).trans (le_of_eq (hcard3 t5 ht5))
       have hnot5_ge6 : 6 <= (act \ t5).card := by have := card_sdiff_add_card_inter act t5; omega
       have hAl5 : 5 <= A_last.card := by
         rcases hAlast_5_or with h | h
         . omega
         . change (act \ t5).card <= A_last.card + 1 at h; omega
       have ht2_2 : tight2.card = 2 := ht2_eq2_of (by omega)
       by_contra h13; push Not at h13
       have hAb0 : A_big.card = 0 := by omega
       have hraw20 : ∑ v ∈ act, (6 - 2 * d3 v) = 20 := by omega
       have hex_d1 : ∃ w ∈ act, d3 w <= 1 := by
         by_contra hall2; push Not at hall2
         have h18 : ∑ v ∈ act, (6 - 2 * d3 v) <= 18 := by
           calc _ <= ∑ _v ∈ act, 2 := sum_le_sum fun v hv => by have := hall2 v hv; omega
             _ = 2 * act.card := by rw [sum_const, smul_eq_mul, mul_comm]
             _ = 18 := by omega
         omega
       obtain ⟨w, hw_act, hwd1⟩ := hex_d1
       have hw_nB : w ∉ A_big := fun h => absurd (card_pos.mpr ⟨w, h⟩) (by omega)
       have hwd_ne0 : d3 w ≠ 0 := fun h0 => hw_nB (hD0_Abig w hw_act h0)
       have hwd_eq1 : d3 w = 1 := by omega
       have hw_c0 : w ∈ S' ⟨c0.1, by omega⟩ := by
         by_contra hnc0; have := hAbig_pos_of w hw_act hwd_eq1 hnc0; omega
       have hw_nt5 : w ∉ t5 := fun h5 => by
         obtain ⟨A0, hA0c, hwA0⟩ := hS'_mem ⟨c0.1, by omega⟩ w hw_c0
         have hne : A0.1 ≠ t5 := fun he => by
           have : c3 A0 = 5 := (congrArg c3 (Subtype.ext he : A0 = ⟨t5, ht5⟩)).trans ht5_c
           have := congrArg (fun x : Fin 6 => x.1) (hA0c.symm.trans this); dsimp only at this; omega
         have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨A0.2, hwA0⟩)
           (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5, h5⟩)) : ({A0.1, t5} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => w ∈ b)
         rw [card_pair hne] at h2; change 2 <= d3 w at h2; omega
       have hw_Al : w ∈ A_last := hAlast_d1 w (mem_sdiff.mpr ⟨hw_act, hw_nt5⟩) (by omega)
       have hw_r : rem w = 3 \/ (rem w = 2 /\ w ∈ A_last) := by
         dsimp only [rem, need]; rw [if_pos (by omega : d3 w <= 2), hwd_eq1, if_neg hw_nB, if_pos hw_Al]
         by_cases ht : w ∈ tight2
         . rw [if_pos ht]; exact Or.inr ⟨by omega, hw_Al⟩
         . rw [if_neg ht]; exact Or.inl (by omega)
       have : w ∈ Good4 := mem_filter.mpr ⟨hw_act, hw_r.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
       rw [hG0] at this; exact notMem_empty w this
   have hex_lo : ∃ c_lo : Fin 4, (f c_lo).card <= 2 := by
     by_contra hall; push Not at hall
     have h13 : 13 <= ∑ i : Fin 4, (f i).card := by
       rw [← add_sum_erase univ (fun i => (f i).card) (mem_univ c_hi)]
       have h9 : 9 <= ∑ i ∈ univ.erase c_hi, (f i).card := by
         calc 9 = ∑ _i ∈ univ.erase c_hi, 3 := by
               rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ c_hi), card_univ, Fintype.card_fin]
           _ <= _ := sum_le_sum fun i _ => hall i
       omega
     omega
   obtain ⟨c_lo, hlo2⟩ := hex_lo
   obtain ⟨R, hchi_R, hclo_nR, hR_ge, hR_closed⟩ := hcut c_hi c_lo (by change (f c_lo).card + 2 <= (f c_hi).card; omega)
   have hR_le3 : R.card <= 3 := by
     have hsub : R ⊆ univ.erase c_lo := fun c hc => mem_erase.mpr ⟨fun h => hclo_nR (h ▸ hc), mem_univ c⟩
     exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ c_lo), card_univ, Fintype.card_fin])
   have hR_pos : 1 <= R.card := card_pos.mpr ⟨c_hi, hchi_R⟩
   by_cases hR1 : R.card = 1
   . have hReq : R = {c_hi} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hchi_R) (by rw [hR1]; simp)).symm
     have hsub : f c_hi ⊆ F2 \ A_last := fun v hv => by
       have hv_act := hf_sub_act c_hi hv; have hchi_v := (mem_filter.mp hv).2
       have hcov4 : Sch v ∪ forb4' v = univ := by
         ext c; simp only [mem_union, mem_univ, iff_true]
         by_cases hcc : c = c_hi
         . exact Or.inl (hcc ▸ hchi_v)
         . exact hR_closed c_hi hchi_R v hchi_v c (by rw [hReq, mem_singleton]; exact hcc)
       have hc4 := congrArg Finset.card hcov4
       rw [card_union_of_disjoint (hSd v), hSc v, card_univ, Fintype.card_fin] at hc4
       exact hS4_notG4_sub (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv_act, hc4⟩, by rw [hG0]; exact notMem_empty v⟩)
     have := card_le_card hsub; omega
   . by_cases hR2 : R.card = 2
     . obtain ⟨c2, hc2_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hchi_R, hR2] : (R.erase c_hi).card = 1)
       have hc2_mem := hc2_eq ▸ mem_singleton_self c2
       have hne_h2 : c_hi ≠ c2 := (mem_erase.mp hc2_mem).1.symm
       have hc2_R : c2 ∈ R := (mem_erase.mp hc2_mem).2
       have hReq : R = {c_hi, c2} := (eq_of_subset_of_card_le (insert_subset hchi_R (singleton_subset_iff.mpr hc2_R)) (by rw [card_pair hne_h2, hR2])).symm
       have hRc2 : (univ \ R).card = 2 := by rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR2]
       have hclo_Rc : c_lo ∈ univ \ R := mem_sdiff.mpr ⟨mem_univ _, hclo_nR⟩
       obtain ⟨c4, hc4_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hclo_Rc, hRc2] : ((univ \ R).erase c_lo).card = 1)
       have hc4_mem := hc4_eq ▸ mem_singleton_self c4
       have hne_l4 : c_lo ≠ c4 := (mem_erase.mp hc4_mem).1.symm
       have hc4_nR : c4 ∉ R := (mem_sdiff.mp (mem_erase.mp hc4_mem).2).2
       have hL7 : 7 <= (f c_hi).card + (f c2).card := by
         have : (f c_hi).card - 1 <= (f c2).card := hR_ge c2 hc2_R; omega
       let V_R := f c_hi ∪ f c2
       have hVR_sub : V_R ⊆ act \ Good4 := fun v hv => mem_sdiff.mpr ⟨by
         rcases mem_union.mp hv with h1 | h2
         . exact hf_sub_act c_hi h1
         . exact hf_sub_act c2 h2, by rw [hG0]; exact notMem_empty v⟩
       have hVR_blk : ∀ v ∈ V_R, (c_lo ∈ Sch v \/ c_lo ∈ forb4' v) /\ (c4 ∈ Sch v \/ c4 ∈ forb4' v) := fun v hv => by
         rcases mem_union.mp hv with h1 | h2
         . exact ⟨hR_closed c_hi hchi_R v (mem_filter.mp h1).2 c_lo hclo_nR, hR_closed c_hi hchi_R v (mem_filter.mp h1).2 c4 hc4_nR⟩
         . exact ⟨hR_closed c2 hc2_R v (mem_filter.mp h2).2 c_lo hclo_nR, hR_closed c2 hc2_R v (mem_filter.mp h2).2 c4 hc4_nR⟩
       have hle6 := hpair_nonG4 Sch hSc hSd c_hi c2 c_lo c4 hne_h2 (fun h => hclo_nR (h ▸ hchi_R))
         (fun h => hc4_nR (h ▸ hchi_R)) (fun h => hclo_nR (h ▸ hc2_R)) (fun h => hc4_nR (h ▸ hc2_R)) hne_l4 V_R hVR_sub hVR_blk
       have hL_eq : (f c_hi).card + (f c2).card = ∑ v ∈ V_R, ((if c_hi ∈ Sch v then 1 else 0) + (if c2 ∈ Sch v then 1 else 0)) := by
         rw [sum_add_distrib, ← card_filter, ← card_filter]
         have e1 : V_R.filter (fun v => c_hi ∈ Sch v) = f c_hi := by
           ext v; simp only [mem_filter, V_R, mem_union, f, mem_univ, true_and]
           exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
         have e2 : V_R.filter (fun v => c2 ∈ Sch v) = f c2 := by
           ext v; simp only [mem_filter, V_R, mem_union, f, mem_univ, true_and]
           exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
         rw [e1, e2]
       omega
     ·
       have hR3 : R.card = 3 := by omega
       have hReq : R = univ.erase c_lo := eq_of_subset_of_card_le
         (fun c hc => mem_erase.mpr ⟨fun h => hclo_nR (h ▸ hc), mem_univ c⟩)
         (by rw [card_erase_of_mem (mem_univ c_lo), card_univ, Fintype.card_fin, hR3])
       have hL10 : 10 <= ∑ c ∈ R, (f c).card := by
         rw [← add_sum_erase R (fun c => (f c).card) hchi_R]
         have hrest : 6 <= ∑ c ∈ R.erase c_hi, (f c).card := by
           calc 6 = ∑ _c ∈ R.erase c_hi, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hchi_R, hR3]
             _ <= _ := sum_le_sum fun c hc => by
                   have : (f c_hi).card - 1 <= (f c).card := hR_ge c (mem_erase.mp hc).2; omega
         omega
       let M := act ∩ S4 c_lo
       have hdj_Mlo : Disjoint M (f c_lo) := disjoint_left.mpr fun v hM hlo =>
         disjoint_left.mp (hSd v) (mem_filter.mp hlo).2 (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hM).2⟩)
       have hL_le : ∑ c ∈ R, (f c).card <= (∑ v ∈ M, rem v) + (∑ v ∈ f c_lo, (rem v - 1)) := by
         rw [hcut_sum R]
         have hzero : ∀ v ∈ act, v ∉ M ∪ f c_lo -> (Sch v ∩ R).card = 0 := fun v hv hn => by
           by_contra hpos; obtain ⟨c, hc⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos)
           rcases hR_closed c (mem_inter.mp hc).2 v (mem_inter.mp hc).1 c_lo hclo_nR with hS | hF
           . exact hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ v, hS⟩))
           . exact hn (mem_union_left _ (mem_inter.mpr ⟨hv, (mem_filter.mp hF).2⟩))
         rw [← sum_subset (union_subset inter_subset_left (hf_sub_act c_lo)) (fun v hv hn => hzero v hv hn), sum_union hdj_Mlo]
         refine add_le_add (sum_le_sum fun v _ => (card_le_card inter_subset_left).trans (le_of_eq (hSc v))) (sum_le_sum fun v hv => ?_)
         have hsub' : Sch v ∩ R ⊆ (Sch v).erase c_lo := fun c hc =>
           mem_erase.mpr ⟨fun h => hclo_nR (h ▸ (mem_inter.mp hc).2), (mem_inter.mp hc).1⟩
         exact (card_le_card hsub').trans (by rw [card_erase_of_mem (mem_filter.mp hv).2, hSc v])
       have hM_le : ∑ v ∈ M, rem v <= M.card + (M ∩ B3_2).card := by
         have hsp : M = (M \ B3_2) ∪ (M ∩ B3_2) := (sdiff_union_inter M B3_2).symm
         have h1 : ∑ v ∈ M ∩ B3_2, rem v = 2 * (M ∩ B3_2).card := by
           rw [sum_congr rfl fun v hv => (mem_filter.mp (mem_inter.mp hv).2).2, sum_const, smul_eq_mul, mul_comm]
         have h2 : ∑ v ∈ M \ B3_2, rem v <= (M \ B3_2).card := by
           calc _ <= ∑ _v ∈ M \ B3_2, 1 := sum_le_sum fun v hv => by
                 have hvM := (mem_sdiff.mp hv).1; have hn2 := (mem_sdiff.mp hv).2
                 have hle2 := hall_le2 v (mem_inter.mp hvM).1
                 have hne2 : rem v ≠ 2 := fun h => hn2 (hall_r2_B3 v (mem_inter.mp hvM).1 h)
                 omega
             _ = _ := by simp
         have hcs := card_sdiff_add_card_inter M B3_2
         have hsum_sp : ∑ v ∈ M, rem v = ∑ v ∈ M \ B3_2, rem v + ∑ v ∈ M ∩ B3_2, rem v := by
           rw [← sum_union (disjoint_sdiff_inter M B3_2), sdiff_union_inter]
         omega
       have hlo_le : ∑ v ∈ f c_lo, (rem v - 1) <= (f c_lo ∩ B3_2).card := by
         have h1 : ∑ v ∈ f c_lo ∩ B3_2, (rem v - 1) = (f c_lo ∩ B3_2).card := by
           rw [sum_congr rfl fun v hv => (show rem v - 1 = 1 by have := (mem_filter.mp (mem_inter.mp hv).2).2; omega), sum_const, smul_eq_mul, mul_one]
         have h2 : ∑ v ∈ f c_lo \ B3_2, (rem v - 1) = 0 := sum_eq_zero fun v hv => by
           have hvlo := (mem_sdiff.mp hv).1; have hn2 := (mem_sdiff.mp hv).2
           have hle2 := hall_le2 v (hf_sub_act c_lo hvlo)
           have hne2 : rem v ≠ 2 := fun h => hn2 (hall_r2_B3 v (hf_sub_act c_lo hvlo) h)
           omega
         have hsum_sp : ∑ v ∈ f c_lo, (rem v - 1) = ∑ v ∈ f c_lo \ B3_2, (rem v - 1) + ∑ v ∈ f c_lo ∩ B3_2, (rem v - 1) := by
           rw [← sum_union (disjoint_sdiff_inter (f c_lo) B3_2), sdiff_union_inter]
         omega
       have hb12 : (M ∩ B3_2).card + (f c_lo ∩ B3_2).card <= 4 := by
         have hsub : (M ∩ B3_2) ∪ (f c_lo ∩ B3_2) ⊆ B3_2 := union_subset inter_subset_right inter_subset_right
         have hle := card_le_card hsub
         rw [card_union_of_disjoint (hdj_Mlo.mono inter_subset_left inter_subset_left)] at hle; omega
       have hM5 : M.card <= 5 := (hS4_props c_lo).2.2.1
       omega
 exact ⟨hload_le4, hC4_le2, hGood4_empty, hpair_nonG4 Sch hSc hSd⟩

lemma move1_props {rem : Fin 13 -> ℕ} {forb : Fin 13 -> Finset (Fin 4)}
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb v))
   {v : Fin 13} {a b : Fin 4} (hva : a ∈ Sch v) (hvb : b ∉ Sch v) (hnfb : b ∉ forb v) :
   let Sch' := update Sch v (insert b ((Sch v).erase a))
   (∀ u, (Sch' u).card = rem u) /\
   (∀ u, Disjoint (Sch' u) (forb u)) /\
   (∀ c : Fin 4, univ.filter (fun u => c ∈ Sch' u) =
     if c = a then (univ.filter fun u => a ∈ Sch u).erase v
     else if c = b then insert v (univ.filter fun u => b ∈ Sch u)
     else univ.filter fun u => c ∈ Sch u) /\
   (∀ c : Fin 4, (univ.filter fun u => c ∈ Sch' u).card =
     if c = a then (univ.filter fun u => a ∈ Sch u).card - 1
     else if c = b then (univ.filter fun u => b ∈ Sch u).card + 1
     else (univ.filter fun u => c ∈ Sch u).card) /\
   (((univ.filter fun u => b ∈ Sch u).card + 1 = (univ.filter fun u => a ∈ Sch u).card ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2))) /\
   (((univ.filter fun u => b ∈ Sch u).card + 2 <= (univ.filter fun u => a ∈ Sch u).card ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) < (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2))) := by
 intro Sch'
 have hab : a ≠ b := fun h => hvb (h ▸ hva)
 have hSc' : ∀ u, (Sch' u).card = rem u := fun u => by
   by_cases huv : u = v
   . subst huv; dsimp only [Sch']; rw [update_self, card_insert_of_notMem (by simp [hvb]), card_erase_of_mem hva, hSc u]
     have := card_pos.mpr ⟨a, hva⟩; rw [hSc u] at this; omega
   . dsimp only [Sch']; rw [update_of_ne huv]; exact hSc u
 have hSd' : ∀ u, Disjoint (Sch' u) (forb u) := fun u => by
   by_cases huv : u = v
   . subst huv; dsimp only [Sch']; rw [update_self, disjoint_insert_left]
     exact ⟨hnfb, (hSd u).mono_left (erase_subset _ _)⟩
   . dsimp only [Sch']; rw [update_of_ne huv]; exact hSd u
 have hf' : ∀ c : Fin 4, univ.filter (fun u => c ∈ Sch' u) =
     if c = a then (univ.filter fun u => a ∈ Sch u).erase v
     else if c = b then insert v (univ.filter fun u => b ∈ Sch u)
     else univ.filter fun u => c ∈ Sch u := fun c => by
   by_cases hca : c = a
   . subst hca; rw [if_pos rfl]; ext u; simp only [mem_filter, mem_univ, true_and, mem_erase, Sch']
     by_cases huv : u = v
     . subst huv; rw [update_self]; simp [hab]
     . rw [update_of_ne huv]; simp [huv]
   . rw [if_neg hca]
     by_cases hcb : c = b
     . subst hcb; rw [if_pos rfl]; ext u; simp only [mem_filter, mem_univ, true_and, mem_insert, Sch']
       by_cases huv : u = v
       . subst huv; rw [update_self]; simp
       . rw [update_of_ne huv]; simp [huv]
     . rw [if_neg hcb]; ext u; simp only [mem_filter, mem_univ, true_and, Sch']
       by_cases huv : u = v
       . subst huv; rw [update_self]; simp [hca, hcb]
       . rw [update_of_ne huv]
 have hld' : ∀ c : Fin 4, (univ.filter fun u => c ∈ Sch' u).card =
     if c = a then (univ.filter fun u => a ∈ Sch u).card - 1
     else if c = b then (univ.filter fun u => b ∈ Sch u).card + 1
     else (univ.filter fun u => c ∈ Sch u).card := fun c => by
   rw [hf' c]
   by_cases hca : c = a
   . rw [if_pos hca, if_pos hca, card_erase_of_mem (mem_filter.mpr ⟨mem_univ v, hva⟩)]
   . rw [if_neg hca, if_neg hca]
     by_cases hcb : c = b
     . rw [if_pos hcb, if_pos hcb, card_insert_of_notMem (by simp [hvb])]
     . rw [if_neg hcb, if_neg hcb]
 let ld := fun c : Fin 4 => (univ.filter fun u => c ∈ Sch u).card
 have hsp : ∀ g : Fin 4 -> ℕ, ∑ c : Fin 4, g c = g a + g b + ∑ c ∈ (univ.erase a).erase b, g c := fun g => by
   rw [← add_sum_erase univ g (mem_univ a),
     ← add_sum_erase (univ.erase a) g (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), add_assoc]
 have hsame : ∑ c ∈ (univ.erase a).erase b, (univ.filter fun u => c ∈ Sch' u).card ^ 2 =
     ∑ c ∈ (univ.erase a).erase b, ld c ^ 2 := sum_congr rfl fun c hc => by
   have hcb := (mem_erase.mp hc).1; have hca := (mem_erase.mp (mem_erase.mp hc).2).1
   rw [hld' c, if_neg hca, if_neg hcb]
 have ha' := hld' a; rw [if_pos rfl] at ha'
 have hb' := hld' b; rw [if_neg hab.symm, if_pos rfl] at hb'
 have hE_rel : (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) + ld a ^ 2 + ld b ^ 2 = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) + (ld a - 1) ^ 2 + (ld b + 1) ^ 2 := by
   
   rw [hsp (fun c => (univ.filter fun u => c ∈ Sch' u).card ^ 2), hsp (fun c => ld c ^ 2), hsame, ha', hb']
   ring
 have hposa : 1 <= ld a := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hva⟩⟩
 refine ⟨hSc', hSd', hf', hld', fun heq => ?_, fun hle => ?_⟩
 . change ld b + 1 = ld a at heq
   have h1 : ld a - 1 = ld b := by omega
   have h2 : ld b + 1 = ld a := by omega
   rw [h1, h2] at hE_rel; omega
 . change ld b + 2 <= ld a at hle
   have hsub1 : ld a = (ld a - 1) + 1 := by omega
   have hsq : (ld a - 1) ^ 2 + (ld b + 1) ^ 2 < ld a ^ 2 + ld b ^ 2 := by nlinarith
   omega
lemma swap2_props {rem : Fin 13 -> ℕ} {forb : Fin 13 -> Finset (Fin 4)}
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb v))
   {v1 v2 : Fin 13} (hv12 : v1 ≠ v2) {a b : Fin 4} (hab : a ≠ b)
   (h1a : a ∈ Sch v1) (h1nb : b ∉ Sch v1) (h1nfb : b ∉ forb v1)
   (h2b : b ∈ Sch v2) (h2na : a ∉ Sch v2) (h2nfa : a ∉ forb v2) :
   let Sch1 := update Sch v1 (insert b ((Sch v1).erase a))
   let Sch' := update Sch1 v2 (insert a ((Sch1 v2).erase b))
   (∀ u, (Sch' u).card = rem u) /\
   (∀ u, Disjoint (Sch' u) (forb u)) /\
   (∀ c : Fin 4, univ.filter (fun u => c ∈ Sch' u) =
     if c = a then insert v2 ((univ.filter fun u => a ∈ Sch u).erase v1)
     else if c = b then insert v1 ((univ.filter fun u => b ∈ Sch u).erase v2)
     else univ.filter fun u => c ∈ Sch u) /\
   (∀ c : Fin 4, (univ.filter fun u => c ∈ Sch' u).card =
     (univ.filter fun u => c ∈ Sch u).card) /\
   (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) := by
 intro Sch1 Sch'
 have hm1 := move1_props hSc hSd h1a h1nb h1nfb
 have h2b1 : b ∈ Sch1 v2 := by dsimp only [Sch1]; rw [update_of_ne hv12.symm]; exact h2b
 have h2na1 : a ∉ Sch1 v2 := by dsimp only [Sch1]; rw [update_of_ne hv12.symm]; exact h2na
 have hm2 := move1_props hm1.1 hm1.2.1 h2b1 h2na1 h2nfa
 have hf' : ∀ c : Fin 4, univ.filter (fun u => c ∈ Sch' u) =
     if c = a then insert v2 ((univ.filter fun u => a ∈ Sch u).erase v1)
     else if c = b then insert v1 ((univ.filter fun u => b ∈ Sch u).erase v2)
     else univ.filter fun u => c ∈ Sch u := fun c => by
   rw [hm2.2.2.1 c]
   by_cases hca : c = a
   . subst hca; rw [if_neg hab, if_pos rfl, if_pos rfl, hm1.2.2.1 c, if_pos rfl]
   . rw [if_neg hca]
     by_cases hcb : c = b
     . subst hcb; rw [if_pos rfl, if_neg hab.symm, if_pos rfl, hm1.2.2.1 c, if_neg hab.symm, if_pos rfl]
       ext u; simp only [mem_erase, mem_insert]
       constructor
       . rintro ⟨hne2, rfl | hm⟩; exact Or.inl rfl; exact Or.inr ⟨hne2, hm⟩
       . rintro (rfl | ⟨hne2, hm⟩); exact ⟨hv12, Or.inl rfl⟩; exact ⟨hne2, Or.inr hm⟩
     . rw [if_neg hcb, if_neg hca, if_neg hcb, hm1.2.2.1 c, if_neg hca, if_neg hcb]
 have hld' : ∀ c : Fin 4, (univ.filter fun u => c ∈ Sch' u).card =
     (univ.filter fun u => c ∈ Sch u).card := fun c => by
   rw [hf' c]
   by_cases hca : c = a
   . subst hca; rw [if_pos rfl, card_insert_of_notMem (by simp [h2na]),
       card_erase_of_mem (mem_filter.mpr ⟨mem_univ v1, h1a⟩)]
     have hpos : 1 <= (univ.filter fun u => c ∈ Sch u).card := card_pos.mpr ⟨v1, mem_filter.mpr ⟨mem_univ v1, h1a⟩⟩
     omega
   . rw [if_neg hca]
     by_cases hcb : c = b
     . subst hcb; rw [if_pos rfl, card_insert_of_notMem (by simp [h1nb]),
         card_erase_of_mem (mem_filter.mpr ⟨mem_univ v2, h2b⟩)]
       have hpos : 1 <= (univ.filter fun u => c ∈ Sch u).card := card_pos.mpr ⟨v2, mem_filter.mpr ⟨mem_univ v2, h2b⟩⟩
       omega
     . rw [if_neg hcb]
 refine ⟨hm2.1, hm2.2.1, hf', hld', ?_⟩
 exact sum_congr rfl fun c _ => by rw [hld' c]
lemma exists_nodup_chain_of_rtg {step : Fin 4 -> Fin 4 -> Prop} {a b : Fin 4}
   (hrt : Relation.ReflTransGen step a b) (hab : a ≠ b) :
   ∃ p : List (Fin 4), (a :: p ++ [b]).Nodup /\ List.IsChain step (a :: p ++ [b]) := by
 have h1 : ∀ c, Relation.ReflTransGen step a c -> a ≠ c -> ∃ p : List (Fin 4), List.IsChain step (a :: p ++ [c]) := by
   intro c hrt'
   induction hrt' with
   | refl => intro hne; exact absurd rfl hne
   | @tail y z _ hst ih =>
     intro hne
     by_cases hay : a = y
     . subst hay; exact ⟨[], List.isChain_cons_cons.mpr ⟨hst, List.IsChain.singleton z⟩⟩
     . obtain ⟨p, hp⟩ := ih hay
       refine ⟨p ++ [y], ?_⟩
       rw [show a :: (p ++ [y]) ++ [z] = (a :: p ++ [y]) ++ [z] by simp [List.append_assoc]]
       exact List.isChain_append.mpr ⟨hp, List.IsChain.singleton z, fun u hu v hv => by
         have hl : (a :: p ++ [y]).getLast? = some y := by
           rw [show a :: p ++ [y] = (a :: p) ++ [y] from rfl,
             List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y [])]; rfl
         rw [hl] at hu; rw [Option.some.inj hu.symm, Option.some.inj hv.symm]; exact hst⟩
 suffices hmin : ∀ (n : ℕ) (p : List (Fin 4)), p.length = n -> List.IsChain step (a :: p ++ [b]) ->
     ∃ q : List (Fin 4), (a :: q ++ [b]).Nodup /\ List.IsChain step (a :: q ++ [b]) by
   obtain ⟨p, hp⟩ := h1 b hrt hab; exact hmin p.length p rfl hp
 intro n
 induction n using Nat.strongRecOn with
 | _ n ih =>
   intro p hlen hch
   by_cases hnd : (a :: p ++ [b]).Nodup
   . exact ⟨p, hnd, hch⟩
   ·
     have hdup : ∃ x, x ∈ a :: p ++ [b] /\ 2 <= (a :: p ++ [b]).count x := by
       by_contra hnone; push Not at hnone
       exact hnd (List.nodup_iff_count_le_one.mpr fun x => by
         by_cases hx : x ∈ a :: p ++ [b]
         . have := hnone x hx; omega
         . rw [List.count_eq_zero.mpr hx]; omega)
     by_cases hap : a ∈ p
     . obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hap
       have hch2 : List.IsChain step (a :: l2 ++ [b]) := by
         rw [show a :: (l1 ++ a :: l2) ++ [b] = (a :: l1) ++ (a :: l2 ++ [b]) by simp [List.append_assoc]] at hch
         exact (List.isChain_append.mp hch).2.1
       exact ih l2.length (by simp at hlen ⊢; omega) l2 rfl hch2
     . by_cases hbp : b ∈ p
       . obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hbp
         have hch2 : List.IsChain step (a :: l1 ++ [b]) := by
           rw [show a :: (l1 ++ b :: l2) ++ [b] = (a :: l1 ++ [b]) ++ (l2 ++ [b]) by simp [List.append_assoc]] at hch
           exact (List.isChain_append.mp hch).1
         exact ih l1.length (by simp at hlen ⊢; omega) l1 rfl hch2
       . have hp_nnd : ¬ p.Nodup := fun hpnd => hnd (by
           change (a :: (p ++ [b])).Nodup
           rw [List.nodup_cons]
           refine ⟨by simp [hap, hab], List.nodup_append.mpr ⟨hpnd, List.nodup_singleton b, fun u hu v hv huv => by
             simp only [List.mem_singleton] at hv; subst hv; subst huv; exact hbp hu⟩⟩)
         have hex_rep : ∃ l1 l2 l3 x, p = l1 ++ x :: l2 ++ x :: l3 := by
           clear hch hlen hap hbp hnd hdup
           induction p with
           | nil => exact absurd List.nodup_nil hp_nnd
           | cons y ys ihy =>
             by_cases hy : y ∈ ys
             . obtain ⟨m1, m2, rfl⟩ := List.append_of_mem hy
               exact ⟨[], m1, m2, y, by simp⟩
             . have hys : ¬ ys.Nodup := fun h => hp_nnd (List.nodup_cons.mpr ⟨hy, h⟩)
               obtain ⟨m1, m2, m3, x, rfl⟩ := ihy hys
               exact ⟨y :: m1, m2, m3, x, by simp⟩
         obtain ⟨l1, l2, l3, x, rfl⟩ := hex_rep
         have hch_pre : List.IsChain step (a :: l1 ++ [x]) := by
           rw [show a :: (l1 ++ x :: l2 ++ x :: l3) ++ [b] = (a :: l1 ++ [x]) ++ (l2 ++ x :: l3 ++ [b]) by simp [List.append_assoc]] at hch
           exact (List.isChain_append.mp hch).1
         have hch_suf : List.IsChain step (x :: (l3 ++ [b])) := by
           rw [show a :: (l1 ++ x :: l2 ++ x :: l3) ++ [b] = (a :: l1 ++ x :: l2) ++ (x :: (l3 ++ [b])) by simp [List.append_assoc]] at hch
           exact (List.isChain_append.mp hch).2.1
         have hch_short : List.IsChain step (a :: (l1 ++ x :: l3) ++ [b]) := by
           rw [show a :: (l1 ++ x :: l3) ++ [b] = (a :: l1 ++ [x]) ++ (l3 ++ [b]) by simp [List.append_assoc]]
           cases l3 with
           | nil =>
             simp only [List.nil_append, List.isChain_cons_cons] at hch_suf
             exact List.isChain_append.mpr ⟨hch_pre, List.IsChain.singleton b, fun u hu v hv => by
               have hl : (a :: l1 ++ [x]).getLast? = some x := by
                 rw [show a :: l1 ++ [x] = (a :: l1) ++ [x] from rfl,
                   List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x [])]; rfl
               rw [hl] at hu; rw [Option.some.inj hu.symm, Option.some.inj hv.symm]; exact hch_suf.1⟩
           | cons z zs =>
             simp only [List.cons_append, List.isChain_cons_cons] at hch_suf
             exact List.isChain_append.mpr ⟨hch_pre, hch_suf.2, fun u hu v hv => by
               have hl : (a :: l1 ++ [x]).getLast? = some x := by
                 rw [show a :: l1 ++ [x] = (a :: l1) ++ [x] from rfl,
                   List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x [])]; rfl
               rw [hl] at hu; rw [Option.some.inj hu.symm]
               rw [Option.some.inj hv.symm]; exact hch_suf.1⟩
         exact ih (l1 ++ x :: l3).length (by simp at hlen ⊢; omega) (l1 ++ x :: l3) rfl hch_short
lemma nonG4_cut_r1 {act A_last : Finset (Fin 13)}
   {forb4' : Fin 13 -> Finset (Fin 4)} {rem : Fin 13 -> ℕ}
   {Good4 : Finset (Fin 13)}
   (hforb_le2 : ∀ v ∈ act, (forb4' v).card <= 2)
   (hG4_def : ∀ v ∈ act, v ∉ Good4 -> rem v <= 2 /\ (rem v = 2 -> v ∉ A_last))
   (hF2_le2 : ((act.filter fun v => (forb4' v).card = 2) \ A_last).card <= 2)
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hSc : ∀ v, (Sch v).card = rem v)
   (c1 : Fin 4) (V : Finset (Fin 13)) (hV_sub : V ⊆ act \ Good4)
   (hV_in : ∀ v ∈ V, c1 ∈ Sch v)
   (hV_cl : ∀ v ∈ V, ∀ c' : Fin 4, c' ≠ c1 -> c' ∈ Sch v \/ c' ∈ forb4' v) :
   V.card <= 2 := by
 have hsub : V ⊆ (act.filter fun v => (forb4' v).card = 2) \ A_last := fun v hv => by
   have hv_act : v ∈ act := (mem_sdiff.mp (hV_sub hv)).1
   have hv_nG4 : v ∉ Good4 := (mem_sdiff.mp (hV_sub hv)).2
   obtain ⟨hr2, hr2_nA⟩ := hG4_def v hv_act hv_nG4
   have h1 : c1 ∈ Sch v := hV_in v hv
   have hout : univ.erase c1 ⊆ (Sch v).erase c1 ∪ forb4' v := fun c' hc' => by
     rcases hV_cl v hv c' (mem_erase.mp hc').1 with hS | hF
     . exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hc').1, hS⟩)
     . exact mem_union_right _ hF
   have h3 : 3 <= ((Sch v).erase c1).card + (forb4' v).card := by
     have := (card_le_card hout).trans (card_union_le _ _)
     rwa [card_erase_of_mem (mem_univ c1), card_univ, Fintype.card_fin] at this
   rw [card_erase_of_mem h1, hSc v] at h3
   have hfb := hforb_le2 v hv_act
   have hr_eq2 : rem v = 2 := by omega
   have hfb_eq2 : (forb4' v).card = 2 := by omega
   exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv_act, hfb_eq2⟩, hr2_nA hr_eq2⟩
 exact (card_le_card hsub).trans hF2_le2
lemma nonG4_cut_r3 {act B3 Good4 S4c4 : Finset (Fin 13)}
   {forb4' : Fin 13 -> Finset (Fin 4)} {rem : Fin 13 -> ℕ}
   (hG4_rem2_B3 : ∀ v ∈ act, v ∉ Good4 -> rem v <= 2 /\ (rem v = 2 -> v ∈ B3))
   (hB3_sum8 : ∑ v ∈ B3, rem v <= 8)
   (hS4c4_le5 : (act ∩ S4c4).card <= 5)
   (c4 : Fin 4) (hc4_iff : ∀ v, c4 ∈ forb4' v ↔ v ∈ S4c4)
   (Sch : Fin 13 -> Finset (Fin 4))
   (hSc : ∀ v, (Sch v).card = rem v)
   (R : Finset (Fin 4)) (hc4_nR : c4 ∉ R)
   (hcl : ∀ v ∈ act \ Good4, (Sch v ∩ R).Nonempty -> c4 ∈ Sch v \/ c4 ∈ forb4' v) :
   ∑ v ∈ act \ Good4, (Sch v ∩ R).card <=
     (act.filter fun v => v ∉ Good4 /\ rem v = 2).card + ((act \ Good4) ∩ S4c4).card /\
   (act.filter fun v => v ∉ Good4 /\ rem v = 2).card <= 4 /\
   ((act \ Good4) ∩ S4c4).card + ((Good4 ∩ act) ∩ S4c4).card <= 5 := by
 have hB2_le4 : (act.filter fun v => v ∉ Good4 /\ rem v = 2).card <= 4 := by
   let B2 := act.filter fun v => v ∉ Good4 /\ rem v = 2
   have hsub : B2 ⊆ B3 := fun v hv =>
     (hG4_rem2_B3 v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1).2 (mem_filter.mp hv).2.2
   have h2 : 2 * B2.card <= ∑ v ∈ B3, rem v := by
     calc 2 * B2.card = ∑ _v ∈ B2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
       _ = ∑ v ∈ B2, rem v := sum_congr rfl fun v hv => (mem_filter.mp hv).2.2.symm
       _ <= ∑ v ∈ B3, rem v := sum_le_sum_of_subset hsub
   change B2.card <= 4; omega
 have hS_sp : ((act \ Good4) ∩ S4c4).card + ((Good4 ∩ act) ∩ S4c4).card <= 5 := by
   have hdj : Disjoint ((act \ Good4) ∩ S4c4) ((Good4 ∩ act) ∩ S4c4) :=
     disjoint_left.mpr fun v h1 h2 =>
       (mem_sdiff.mp (mem_inter.mp h1).1).2 (mem_inter.mp (mem_inter.mp h2).1).1
   have hun : ((act \ Good4) ∩ S4c4) ∪ ((Good4 ∩ act) ∩ S4c4) ⊆ act ∩ S4c4 :=
     union_subset (inter_subset_inter sdiff_subset subset_rfl)
       (inter_subset_inter inter_subset_right subset_rfl)
   rw [← card_union_of_disjoint hdj]
   exact (card_le_card hun).trans hS4c4_le5
 refine ⟨?_, hB2_le4, hS_sp⟩
 have hpt : ∀ v ∈ act \ Good4, (Sch v ∩ R).card <=
     (if v ∈ act.filter (fun v => v ∉ Good4 /\ rem v = 2) then 1 else 0) +
     (if v ∈ (act \ Good4) ∩ S4c4 then 1 else 0) := fun v hv => by
   have hv_act := (mem_sdiff.mp hv).1; have hv_nG4 := (mem_sdiff.mp hv).2
   have hr2 := (hG4_rem2_B3 v hv_act hv_nG4).1
   by_cases hne : (Sch v ∩ R).Nonempty
   . have hsp := card_sdiff_add_card_inter (Sch v) R; rw [hSc v] at hsp
     rcases hcl v hv hne with hS4 | hF4
     . have h1 : 1 <= (Sch v \ R).card := card_pos.mpr ⟨c4, mem_sdiff.mpr ⟨hS4, hc4_nR⟩⟩
       by_cases heq2 : rem v = 2
       . rw [if_pos (mem_filter.mpr ⟨hv_act, hv_nG4, heq2⟩)]; omega
       . omega
     . have hmS : v ∈ (act \ Good4) ∩ S4c4 := mem_inter.mpr ⟨hv, (hc4_iff v).mp hF4⟩
       rw [if_pos hmS]
       by_cases heq2 : rem v = 2
       . rw [if_pos (mem_filter.mpr ⟨hv_act, hv_nG4, heq2⟩)]; omega
       . omega
   . rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
 have hs := sum_le_sum hpt; rw [sum_add_distrib] at hs
 have h1 : ∑ v ∈ act \ Good4, (if v ∈ act.filter (fun v => v ∉ Good4 /\ rem v = 2) then 1 else 0) =
     (act.filter fun v => v ∉ Good4 /\ rem v = 2).card := by
   rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_sdiff]
   exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩
 have h2 : ∑ v ∈ act \ Good4, (if v ∈ (act \ Good4) ∩ S4c4 then 1 else 0) = ((act \ Good4) ∩ S4c4).card := by
   rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter]
   exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
 rw [h1, h2] at hs; exact hs
lemma exists_perm4 (c0 c1 c2 c3 : Fin 4)
   (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h03 : c0 ≠ c3)
   (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) :
   ∃ perm : Equiv.Perm (Fin 4), perm 0 = c0 /\ perm 1 = c1 /\ perm 2 = c2 /\ perm 3 = c3 := by
 let fn : Fin 4 -> Fin 4 := ![c0, c1, c2, c3]
 have hinj : Function.Injective fn := fun i j hij => by
   fin_cases i <;> fin_cases j <;> simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢
   all_goals first | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 |
     exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23 |
     exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03 |
     exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h23
 refine ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩
lemma chain2_props {rem : Fin 13 -> ℕ} {forb : Fin 13 -> Finset (Fin 4)}
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb v))
   {v1 v2 : Fin 13} (hv12 : v1 ≠ v2) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
   (h1a : a ∈ Sch v1) (h1nb : b ∉ Sch v1) (h1nfb : b ∉ forb v1)
   (h2b : b ∈ Sch v2) (h2nc : c ∉ Sch v2) (h2nfc : c ∉ forb v2) :
   let Sch1 := update Sch v1 (insert b ((Sch v1).erase a))
   let Sch' := update Sch1 v2 (insert c ((Sch1 v2).erase b))
   (∀ u, (Sch' u).card = rem u) /\
   (∀ u, Disjoint (Sch' u) (forb u)) /\
   (∀ d : Fin 4, univ.filter (fun u => d ∈ Sch' u) =
     if d = a then (univ.filter fun u => a ∈ Sch u).erase v1
     else if d = b then insert v1 ((univ.filter fun u => b ∈ Sch u).erase v2)
     else if d = c then insert v2 (univ.filter fun u => c ∈ Sch u)
     else univ.filter fun u => d ∈ Sch u) /\
   (∀ d : Fin 4, (univ.filter fun u => d ∈ Sch' u).card =
     if d = a then (univ.filter fun u => a ∈ Sch u).card - 1
     else if d = c then (univ.filter fun u => c ∈ Sch u).card + 1
     else (univ.filter fun u => d ∈ Sch u).card) /\
   (((univ.filter fun u => c ∈ Sch u).card + 1 = (univ.filter fun u => a ∈ Sch u).card) ->
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2)) := by
 intro Sch1 Sch'
 have hm1 := move1_props hSc hSd h1a h1nb h1nfb
 have h2b1 : b ∈ Sch1 v2 := by dsimp only [Sch1]; rw [update_of_ne hv12.symm]; exact h2b
 have h2nc1 : c ∉ Sch1 v2 := by dsimp only [Sch1]; rw [update_of_ne hv12.symm]; exact h2nc
 have hm2 := move1_props hm1.1 hm1.2.1 h2b1 h2nc1 h2nfc
 have hf' : ∀ d : Fin 4, univ.filter (fun u => d ∈ Sch' u) =
     if d = a then (univ.filter fun u => a ∈ Sch u).erase v1
     else if d = b then insert v1 ((univ.filter fun u => b ∈ Sch u).erase v2)
     else if d = c then insert v2 (univ.filter fun u => c ∈ Sch u)
     else univ.filter fun u => d ∈ Sch u := fun d => by
   rw [hm2.2.2.1 d]
   by_cases hda : d = a
   . subst hda; rw [if_neg hab, if_neg hac, if_pos rfl, hm1.2.2.1 d, if_pos rfl]
   . rw [if_neg hda]
     by_cases hdb : d = b
     . subst hdb; rw [if_pos rfl, if_pos rfl, hm1.2.2.1 d, if_neg hab.symm, if_pos rfl]
       ext u; simp only [mem_erase, mem_insert]
       constructor
       . rintro ⟨hne2, rfl | hm⟩; exact Or.inl rfl; exact Or.inr ⟨hne2, hm⟩
       . rintro (rfl | ⟨hne2, hm⟩); exact ⟨hv12, Or.inl rfl⟩; exact ⟨hne2, Or.inr hm⟩
     . rw [if_neg hdb, if_neg hdb]
       by_cases hdc : d = c
       . subst hdc; rw [if_pos rfl, if_pos rfl, hm1.2.2.1 d, if_neg hac.symm, if_neg hbc.symm]
       . rw [if_neg hdc, if_neg hdc, hm1.2.2.1 d, if_neg hda, if_neg hdb]
 have hld' : ∀ d : Fin 4, (univ.filter fun u => d ∈ Sch' u).card =
     if d = a then (univ.filter fun u => a ∈ Sch u).card - 1
     else if d = c then (univ.filter fun u => c ∈ Sch u).card + 1
     else (univ.filter fun u => d ∈ Sch u).card := fun d => by
   rw [hf' d]
   by_cases hda : d = a
   . subst hda; rw [if_pos rfl, if_pos rfl, card_erase_of_mem (mem_filter.mpr ⟨mem_univ v1, h1a⟩)]
   . rw [if_neg hda, if_neg hda]
     by_cases hdb : d = b
     . subst hdb; rw [if_pos rfl, if_neg hbc, card_insert_of_notMem (by simp [h1nb]),
         card_erase_of_mem (mem_filter.mpr ⟨mem_univ v2, h2b⟩)]
       have hpos : 1 <= (univ.filter fun u => d ∈ Sch u).card := card_pos.mpr ⟨v2, mem_filter.mpr ⟨mem_univ v2, h2b⟩⟩
       omega
     . rw [if_neg hdb]
       by_cases hdc : d = c
       . subst hdc; rw [if_pos rfl, if_pos rfl, card_insert_of_notMem (by simp [h2nc])]
       . rw [if_neg hdc, if_neg hdc]
 refine ⟨hm2.1, hm2.2.1, hf', hld', fun heq => ?_⟩
 let ld := fun d : Fin 4 => (univ.filter fun u => d ∈ Sch u).card
 have hsp : ∀ g : Fin 4 -> ℕ, ∑ d : Fin 4, g d = g a + g c + ∑ d ∈ (univ.erase a).erase c, g d := fun g => by
   rw [← add_sum_erase univ g (mem_univ a),
     ← add_sum_erase (univ.erase a) g (mem_erase.mpr ⟨hac.symm, mem_univ c⟩), add_assoc]
 have hsame : ∑ d ∈ (univ.erase a).erase c, (univ.filter fun u => d ∈ Sch' u).card ^ 2 =
     ∑ d ∈ (univ.erase a).erase c, ld d ^ 2 := sum_congr rfl fun d hd => by
   have hdc := (mem_erase.mp hd).1; have hda := (mem_erase.mp (mem_erase.mp hd).2).1
   rw [hld' d, if_neg hda, if_neg hdc]
 have ha' := hld' a; rw [if_pos rfl] at ha'
 have hc' := hld' c; rw [if_neg hac.symm, if_pos rfl] at hc'
 
 rw [hsp (fun d => (univ.filter fun u => d ∈ Sch' u).card ^ 2), hsp (fun d => ld d ^ 2), hsame, ha', hc']
 change ld c + 1 = ld a at heq
 have h1 : ld a - 1 = ld c := by omega
 have h2 : ld c + 1 = ld a := by omega
 rw [h1, h2]; ring
lemma cycle3_props {rem : Fin 13 -> ℕ} {forb : Fin 13 -> Finset (Fin 4)}
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb v))
   {v1 v2 v3 : Fin 13} (hv12 : v1 ≠ v2) (hv13 : v1 ≠ v3) (hv23 : v2 ≠ v3)
   {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
   (h1a : a ∈ Sch v1) (h1nb : b ∉ Sch v1) (h1nfb : b ∉ forb v1)
   (h2b : b ∈ Sch v2) (h2nc : c ∉ Sch v2) (h2nfc : c ∉ forb v2)
   (h3c : c ∈ Sch v3) (h3na : a ∉ Sch v3) (h3nfa : a ∉ forb v3) :
   let Sch1 := update Sch v1 (insert b ((Sch v1).erase a))
   let Sch2 := update Sch1 v2 (insert c ((Sch1 v2).erase b))
   let Sch' := update Sch2 v3 (insert a ((Sch2 v3).erase c))
   (∀ u, (Sch' u).card = rem u) /\
   (∀ u, Disjoint (Sch' u) (forb u)) /\
   (∀ d : Fin 4, univ.filter (fun u => d ∈ Sch' u) =
     if d = a then insert v3 ((univ.filter fun u => a ∈ Sch u).erase v1)
     else if d = b then insert v1 ((univ.filter fun u => b ∈ Sch u).erase v2)
     else if d = c then insert v2 ((univ.filter fun u => c ∈ Sch u).erase v3)
     else univ.filter fun u => d ∈ Sch u) /\
   (∀ d : Fin 4, (univ.filter fun u => d ∈ Sch' u).card =
     (univ.filter fun u => d ∈ Sch u).card) /\
   (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) := by
 intro Sch1 Sch2 Sch'
 have hc2 := chain2_props hSc hSd hv12 hab hac hbc h1a h1nb h1nfb h2b h2nc h2nfc
 have h3c2 : c ∈ Sch2 v3 := by
   dsimp only [Sch2, Sch1]; rw [update_of_ne hv23.symm, update_of_ne hv13.symm]; exact h3c
 have h3na2 : a ∉ Sch2 v3 := by
   dsimp only [Sch2, Sch1]; rw [update_of_ne hv23.symm, update_of_ne hv13.symm]; exact h3na
 have hm3 := move1_props hc2.1 hc2.2.1 h3c2 h3na2 h3nfa
 have hf' : ∀ d : Fin 4, univ.filter (fun u => d ∈ Sch' u) =
     if d = a then insert v3 ((univ.filter fun u => a ∈ Sch u).erase v1)
     else if d = b then insert v1 ((univ.filter fun u => b ∈ Sch u).erase v2)
     else if d = c then insert v2 ((univ.filter fun u => c ∈ Sch u).erase v3)
     else univ.filter fun u => d ∈ Sch u := fun d => by
   rw [hm3.2.2.1 d]
   by_cases hda : d = a
   . subst hda; rw [if_neg hac, if_pos rfl, if_pos rfl, hc2.2.2.1 d, if_pos rfl]
   . by_cases hdb : d = b
     . subst hdb; rw [if_neg hbc, if_neg hda, if_neg hda, if_pos rfl, hc2.2.2.1 d, if_neg hda, if_pos rfl]
     . by_cases hdc : d = c
       . subst hdc; rw [if_pos rfl, if_neg hda, if_neg hdb, if_pos rfl, hc2.2.2.1 d, if_neg hda, if_neg hdb, if_pos rfl]
         ext u; simp only [mem_erase, mem_insert]
         constructor
         . rintro ⟨hne3, rfl | hm⟩; exact Or.inl rfl; exact Or.inr ⟨hne3, hm⟩
         . rintro (rfl | ⟨hne3, hm⟩); exact ⟨hv23, Or.inl rfl⟩; exact ⟨hne3, Or.inr hm⟩
       . rw [if_neg hdc, if_neg hda, if_neg hda, if_neg hdb, if_neg hdc, hc2.2.2.1 d, if_neg hda, if_neg hdb, if_neg hdc]
 have hld' : ∀ d : Fin 4, (univ.filter fun u => d ∈ Sch' u).card =
     (univ.filter fun u => d ∈ Sch u).card := fun d => by
   rw [hf' d]
   by_cases hda : d = a
   . subst hda; rw [if_pos rfl, card_insert_of_notMem (by simp [h3na]),
       card_erase_of_mem (mem_filter.mpr ⟨mem_univ v1, h1a⟩)]
     have hpos : 1 <= (univ.filter fun u => d ∈ Sch u).card := card_pos.mpr ⟨v1, mem_filter.mpr ⟨mem_univ v1, h1a⟩⟩
     omega
   . rw [if_neg hda]
     by_cases hdb : d = b
     . subst hdb; rw [if_pos rfl, card_insert_of_notMem (by simp [h1nb]),
         card_erase_of_mem (mem_filter.mpr ⟨mem_univ v2, h2b⟩)]
       have hpos : 1 <= (univ.filter fun u => d ∈ Sch u).card := card_pos.mpr ⟨v2, mem_filter.mpr ⟨mem_univ v2, h2b⟩⟩
       omega
     . rw [if_neg hdb]
       by_cases hdc : d = c
       . subst hdc; rw [if_pos rfl, card_insert_of_notMem (by simp [h2nc]),
           card_erase_of_mem (mem_filter.mpr ⟨mem_univ v3, h3c⟩)]
         have hpos : 1 <= (univ.filter fun u => d ∈ Sch u).card := card_pos.mpr ⟨v3, mem_filter.mpr ⟨mem_univ v3, h3c⟩⟩
         omega
       . rw [if_neg hdc]
 refine ⟨hm3.1, hm3.2.1, hf', hld', ?_⟩
 exact sum_congr rfl fun d _ => by rw [hld' d]
lemma permOk_of_check {tight2 A_last : Finset (Fin 13)} {N3 : Fin 13 -> Finset (Fin 13)}
   {S4 : Fin 4 -> Finset (Fin 13)} {Sch : Fin 13 -> Finset (Fin 4)}
   (perm : Equiv.Perm (Fin 4))
   (hge2 : ∀ j : Fin 4, ∀ v, perm j ∈ Sch v -> 2 <= (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card))
   (hcheck : ∀ j : Fin 4,
     (univ.filter fun v => perm j ∈ Sch v).card <= 2 \/
     ((univ.filter fun v => perm j ∈ Sch v).card = 3 /\
       ∃ v, perm j ∈ Sch v /\ 3 <= (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card)) \/
     ((univ.filter fun v => perm j ∈ Sch v).card = 4 /\
       ((univ.filter fun v => perm j ∈ Sch v).filter fun v =>
         (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card) <= 2).card <= 2 /\
       ∃ v, perm j ∈ Sch v /\ 4 <= (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card))) :
   (∃ perm : Equiv.Perm (Fin 4), ∀ (j : Fin 4) (b : ℕ), ((univ.filter fun v : Fin 13 => perm j ∈ Sch v).filter fun v => 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch v).card <= b).card <= b) := by
 refine ⟨perm, fun j b => ?_⟩
 set fc := univ.filter fun v : Fin 13 => perm j ∈ Sch v
 by_cases hb1 : b <= 1
 . have hemp : fc.filter (fun v => (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card) <= b) = ∅ :=
     eq_empty_iff_forall_notMem.mpr fun v hv => by
       have h1 := hge2 j v (mem_filter.mp (mem_filter.mp hv).1).2
       have h2 := (mem_filter.mp hv).2; omega
   rw [hemp, card_empty]; omega
 . rcases hcheck j with hle2 | ⟨h3, v, hv, hsc3⟩ | ⟨h4, hb2, v, hv, hsc4⟩
   . change fc.card <= 2 at hle2; exact (card_filter_le _ _).trans (by omega)
   . by_cases hb2 : b = 2
     . subst hb2
       have hsub : fc.filter (fun u => (1 + (if u ∈ tight2 then 1 else 0) + (N3 u ∩ S4 (perm j)).card + (if u ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch u).card) <= 2) ⊆ fc.erase v := fun u hu =>
         mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hu).2; rw [h] at this; omega, (mem_filter.mp hu).1⟩
       have hle := card_le_card hsub
       rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ v, hv⟩)] at hle
       change (fc.filter fun u => (1 + (if u ∈ tight2 then 1 else 0) + (N3 u ∩ S4 (perm j)).card + (if u ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch u).card) <= 2).card <= fc.card - 1 at hle
       change fc.card = 3 at h3; omega
     . change fc.card = 3 at h3; exact (card_filter_le _ _).trans (by omega)
   . by_cases hb2' : b = 2
     . subst hb2'; exact hb2
     . by_cases hb3 : b = 3
       . subst hb3
         have hsub : fc.filter (fun u => (1 + (if u ∈ tight2 then 1 else 0) + (N3 u ∩ S4 (perm j)).card + (if u ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch u).card) <= 3) ⊆ fc.erase v := fun u hu =>
           mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hu).2; rw [h] at this; omega, (mem_filter.mp hu).1⟩
         have hle := card_le_card hsub
         rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ v, hv⟩)] at hle
         change (fc.filter fun u => (1 + (if u ∈ tight2 then 1 else 0) + (N3 u ∩ S4 (perm j)).card + (if u ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch u).card) <= 3).card <= fc.card - 1 at hle
         change fc.card = 4 at h4; omega
       . change fc.card = 4 at h4; exact (card_filter_le _ _).trans (by omega)
lemma scoreMid_lbs {act Vstar OutStar tight2 A_last B3 : Finset (Fin 13)}
   {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   {rem : Fin 13 -> ℕ} {Sch : Fin 13 -> Finset (Fin 4)}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hSch_act : ∀ v c, c ∈ Sch v -> v ∈ act /\ 1 <= rem v)
   (perm : Equiv.Perm (Fin 4)) (j : Fin 4) (v : Fin 13) (hv : perm j ∈ Sch v) :
   2 <= (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card) /\
   ((v ∉ B3 \/ 2 <= (N3 v ∩ S4 (perm j)).card \/ ∃ j' : Fin 4, j.1 < j'.1 /\ perm j' ∈ Sch v) ->
     3 <= (1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => (j : Fin 4).1 < j'.1 /\ perm j' ∈ Sch v).card)) := by
 obtain ⟨hv_act, hr1⟩ := hSch_act v (perm j) hv
 have hbase : 2 <= 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card := by
   rcases hact_part v hv_act with hV | hO
   . have := hVstar_N3 v hV (perm j); omega
   . rw [if_pos (hOA_t2 v hv_act hO)]; omega
 refine ⟨by omega, fun h => ?_⟩
 
 rcases h with hnB | hN2 | ⟨j', hj', hv'⟩
 . have hnot := mt (hB3_iff v hv_act hr1).mpr hnB
   by_cases hA : v ∈ A_last
   . rw [if_pos hA]; omega
   . have hVt : v ∈ Vstar /\ v ∈ tight2 := by by_contra hc; exact hnot ⟨hA, hc⟩
     have := hVstar_N3 v hVt.1 (perm j); rw [if_pos hVt.2]; omega
 . omega
 . have h1 : 1 <= (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch v).card :=
     card_pos.mpr ⟨j', mem_filter.mpr ⟨mem_univ _, hj', hv'⟩⟩
   omega
private lemma of_mem_filter {c : Fin 4} {S : Fin 13 -> Finset (Fin 4)} {u : Fin 13}
   (h : u ∈ univ.filter fun x => c ∈ S x) : c ∈ S u := (mem_filter.mp h).2
private lemma b3_move1_ok
   {act Vstar OutStar tight2 A_last B3 : Finset (Fin 13)}
   {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   {forb4' : Fin 13 -> Finset (Fin 4)} {rem : Fin 13 -> ℕ}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   (hE_min : ∀ S' : Fin 13 -> Finset (Fin 4),
     (∀ v, (S' v).card = rem v) -> (∀ v, Disjoint (S' v) (forb4' v)) -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) <= (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ S' v).card ^ 2))
   {ca co12 cb co34 : Fin 4}
   (h1 : ca ≠ co12) (h2 : ca ≠ cb) (h3 : ca ≠ co34) (h4 : co12 ≠ cb) (h5 : co12 ≠ co34) (h6 : cb ≠ co34)
   (hca3 : (univ.filter fun u => ca ∈ Sch u).card = 3)
   (hco12_3 : (univ.filter fun u => co12 ∈ Sch u).card = 3)
   (hcb_le2 : (univ.filter fun u => cb ∈ Sch u).card <= 2)
   (hco34_ok : (univ.filter fun u => co34 ∈ Sch u).card <= 2 \/
     ((univ.filter fun u => co34 ∈ Sch u).card = 3 /\ ∃ g, co34 ∈ Sch g /\ g ∉ B3))
   {x k : Fin 13} (hkx : k ≠ x) (hxa : ca ∈ Sch x) (hxb : cb ∉ Sch x) (hxfb : cb ∉ forb4' x)
   (hka : ca ∈ Sch k) (hk_co12 : co12 ∈ Sch k)
   (hcb_good : co12 ∈ Sch x \/ ∃ g, cb ∈ Sch g /\ g ∉ B3) :
   ∃ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ u, (Sch' u).card = rem u) /\ (∀ u, Disjoint (Sch' u) (forb4' u)) /\
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) /\ (∃ perm : Equiv.Perm (Fin 4), ∀ (j : Fin 4) (b : ℕ), ((univ.filter fun v : Fin 13 => perm j ∈ Sch' v).filter fun v => 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch' v).card <= b).card <= b) := by
 have hm := move1_props hSc hSd hxa hxb hxfb
 by_cases hcb1 : (univ.filter fun u => cb ∈ Sch u).card <= 1
 . exfalso; have hlt := hm.2.2.2.2.2 (by omega); have hge := hE_min _ hm.1 hm.2.1; omega
 . have hcb2 : (univ.filter fun u => cb ∈ Sch u).card = 2 := by omega
   obtain ⟨perm, hp0, hp1, hp2, hp3⟩ := exists_perm4 co34 cb co12 ca h6.symm h5.symm h3.symm h4.symm h2.symm h1.symm
   let Sch' := update Sch x (insert cb ((Sch x).erase ca))
   have hact' : ∀ v c, c ∈ Sch' v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
     have hr1 : 1 <= rem v := by rw [← hm.1 v]; exact card_pos.mpr ⟨c, hc⟩
     exact ⟨hSch_act v hr1, hr1⟩
   refine ⟨Sch', hm.1, hm.2.1, hm.2.2.2.2.1 (by omega),
     permOk_of_check perm (fun j u hu => (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm j u hu).1) (fun j => ?_)⟩
   match j with
   | 0 =>
     have heq0 : univ.filter (fun u => perm 0 ∈ Sch' u) = univ.filter (fun u => co34 ∈ Sch u) := by
       rw [hp0, hm.2.2.1 co34, if_neg h3.symm, if_neg h6.symm]
     rw [heq0]
     rcases hco34_ok with hle2 | ⟨h3', g, hg, hgnB⟩
     . exact Or.inl hle2
     . have hgc : perm 0 ∈ Sch' g := of_mem_filter (heq0.symm ▸ mem_filter.mpr ⟨mem_univ g, hg⟩)
       exact Or.inr (Or.inl ⟨h3', g, hgc, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 0 g hgc).2 (Or.inl hgnB)⟩)
   | 1 =>
     have hld1 : (univ.filter fun u => perm 1 ∈ Sch' u).card = 3 := by
       rw [hp1, hm.2.2.2.1 cb, if_neg h2.symm, if_pos rfl, hcb2]
     rcases hcb_good with hx_co12 | ⟨g, hg, hgnB⟩
     . have hx1 : perm 1 ∈ Sch' x := by rw [hp1]; dsimp only [Sch']; rw [update_self]; exact mem_insert_self _ _
       have hx2 : perm 2 ∈ Sch' x := by rw [hp2]; dsimp only [Sch']; rw [update_self]; exact mem_insert_of_mem (mem_erase.mpr ⟨h1.symm, hx_co12⟩)
       exact Or.inr (Or.inl ⟨hld1, x, hx1, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 1 x hx1).2 (Or.inr (Or.inr ⟨2, by decide, hx2⟩))⟩)
     . have hgc : perm 1 ∈ Sch' g := by
         have h1' := hm.2.2.1 cb; rw [if_neg h2.symm, if_pos rfl] at h1'
         rw [hp1]; exact of_mem_filter (h1'.symm ▸ mem_insert_of_mem (mem_filter.mpr ⟨mem_univ g, hg⟩))
       exact Or.inr (Or.inl ⟨hld1, g, hgc, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 1 g hgc).2 (Or.inl hgnB)⟩)
   | 2 =>
     have hld2 : (univ.filter fun u => perm 2 ∈ Sch' u).card = 3 := by
       rw [hp2, hm.2.2.2.1 co12, if_neg h1.symm, if_neg h4]; exact hco12_3
     have hk2 : perm 2 ∈ Sch' k := by rw [hp2]; dsimp only [Sch']; rw [update_of_ne hkx]; exact hk_co12
     have hk3 : perm 3 ∈ Sch' k := by rw [hp3]; dsimp only [Sch']; rw [update_of_ne hkx]; exact hka
     exact Or.inr (Or.inl ⟨hld2, k, hk2, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 2 k hk2).2 (Or.inr (Or.inr ⟨3, by decide, hk3⟩))⟩)
   | 3 =>
     have hld3 : (univ.filter fun u => perm 3 ∈ Sch' u).card = 2 := by
       rw [hp3, hm.2.2.2.1 ca, if_pos rfl, hca3]
     exact Or.inl (by omega)
private lemma b3_swap2_ok
   {act Vstar OutStar tight2 A_last B3 : Finset (Fin 13)}
   {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   {forb4' : Fin 13 -> Finset (Fin 4)} {rem : Fin 13 -> ℕ}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   {ca co12 cb co34 : Fin 4}
   (h1 : ca ≠ co12) (h2 : ca ≠ cb) (h3 : ca ≠ co34) (h4 : co12 ≠ cb) (h5 : co12 ≠ co34) (h6 : cb ≠ co34)
   (hca3 : (univ.filter fun u => ca ∈ Sch u).card = 3)
   (hco12_3 : (univ.filter fun u => co12 ∈ Sch u).card = 3)
   (hcb3 : (univ.filter fun u => cb ∈ Sch u).card = 3)
   (hco34_ok : (univ.filter fun u => co34 ∈ Sch u).card <= 2 \/
     ((univ.filter fun u => co34 ∈ Sch u).card = 3 /\ ∃ g, co34 ∈ Sch g /\ g ∉ B3))
   {x w k : Fin 13} (hxw : x ≠ w) (hkx : k ≠ x)
   (hxa : ca ∈ Sch x) (hxb : cb ∉ Sch x) (hxfb : cb ∉ forb4' x)
   (hwb : cb ∈ Sch w) (hwa : ca ∉ Sch w) (hwfa : ca ∉ forb4' w) (hwnB : w ∉ B3)
   (hka : ca ∈ Sch k) (hk_co12 : co12 ∈ Sch k)
   (hcb_good : co12 ∈ Sch x \/ ∃ g, g ≠ w /\ cb ∈ Sch g /\ g ∉ B3) :
   ∃ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ u, (Sch' u).card = rem u) /\ (∀ u, Disjoint (Sch' u) (forb4' u)) /\
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) /\ (∃ perm : Equiv.Perm (Fin 4), ∀ (j : Fin 4) (b : ℕ), ((univ.filter fun v : Fin 13 => perm j ∈ Sch' v).filter fun v => 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch' v).card <= b).card <= b) := by
 have hs := swap2_props hSc hSd hxw h2 hxa hxb hxfb hwb hwa hwfa
 let Sch' := update (update Sch x (insert cb ((Sch x).erase ca))) w
   (insert ca ((update Sch x (insert cb ((Sch x).erase ca)) w).erase cb))
 have hact' : ∀ v c, c ∈ Sch' v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
   have hr1 : 1 <= rem v := by rw [← hs.1 v]; exact card_pos.mpr ⟨c, hc⟩
   exact ⟨hSch_act v hr1, hr1⟩
 obtain ⟨perm, hp0, hp1, hp2, hp3⟩ := exists_perm4 co34 cb co12 ca h6.symm h5.symm h3.symm h4.symm h2.symm h1.symm
 refine ⟨Sch', hs.1, hs.2.1, hs.2.2.2.2,
   permOk_of_check perm (fun j u hu => (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm j u hu).1) (fun j => ?_)⟩
 match j with
 | 0 =>
   have heq0 : univ.filter (fun u => perm 0 ∈ Sch' u) = univ.filter (fun u => co34 ∈ Sch u) := by
     rw [hp0, hs.2.2.1 co34, if_neg h3.symm, if_neg h6.symm]
   rw [heq0]
   rcases hco34_ok with hle2 | ⟨h3', g, hg, hgnB⟩
   . exact Or.inl hle2
   . have hgc : perm 0 ∈ Sch' g := of_mem_filter (heq0.symm ▸ mem_filter.mpr ⟨mem_univ g, hg⟩)
     exact Or.inr (Or.inl ⟨h3', g, hgc, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 0 g hgc).2 (Or.inl hgnB)⟩)
 | 1 =>
   have hld1 : (univ.filter fun u => perm 1 ∈ Sch' u).card = 3 := by rw [hp1, hs.2.2.2.1 cb]; exact hcb3
   rcases hcb_good with hx_co12 | ⟨g, hgw, hg, hgnB⟩
   . have hx1 : perm 1 ∈ Sch' x := by
       have hm := hs.2.2.1 cb; rw [if_neg h2.symm, if_pos rfl] at hm
       rw [hp1]; exact of_mem_filter (hm.symm ▸ mem_insert_self x _)
     have hx2 : perm 2 ∈ Sch' x := by
       have hm := hs.2.2.1 co12; rw [if_neg h1.symm, if_neg h4] at hm
       rw [hp2]; exact of_mem_filter (hm.symm ▸ mem_filter.mpr ⟨mem_univ x, hx_co12⟩)
     exact Or.inr (Or.inl ⟨hld1, x, hx1, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 1 x hx1).2 (Or.inr (Or.inr ⟨2, by decide, hx2⟩))⟩)
   . have hgc : perm 1 ∈ Sch' g := by
       have hm := hs.2.2.1 cb; rw [if_neg h2.symm, if_pos rfl] at hm
       rw [hp1]; exact of_mem_filter (hm.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hgw, mem_filter.mpr ⟨mem_univ g, hg⟩⟩))
     exact Or.inr (Or.inl ⟨hld1, g, hgc, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 1 g hgc).2 (Or.inl hgnB)⟩)
 | 2 =>
   have hld2 : (univ.filter fun u => perm 2 ∈ Sch' u).card = 3 := by rw [hp2, hs.2.2.2.1 co12]; exact hco12_3
   have hk2 : perm 2 ∈ Sch' k := by
     have hm := hs.2.2.1 co12; rw [if_neg h1.symm, if_neg h4] at hm
     rw [hp2]; exact of_mem_filter (hm.symm ▸ mem_filter.mpr ⟨mem_univ k, hk_co12⟩)
   have hk3 : perm 3 ∈ Sch' k := by
     have hm := hs.2.2.1 ca; rw [if_pos rfl] at hm
     rw [hp3]; exact of_mem_filter (hm.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hkx, mem_filter.mpr ⟨mem_univ k, hka⟩⟩))
   exact Or.inr (Or.inl ⟨hld2, k, hk2, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 2 k hk2).2 (Or.inr (Or.inr ⟨3, by decide, hk3⟩))⟩)
 | 3 =>
   have hld3 : (univ.filter fun u => perm 3 ∈ Sch' u).card = 3 := by rw [hp3, hs.2.2.2.1 ca]; exact hca3
   have hw3 : perm 3 ∈ Sch' w := by
     have hm := hs.2.2.1 ca; rw [if_pos rfl] at hm
     rw [hp3]; exact of_mem_filter (hm.symm ▸ mem_insert_self w _)
   exact Or.inr (Or.inl ⟨hld3, w, hw3, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 3 w hw3).2 (Or.inl hwnB)⟩)
private lemma b3_chain2_ok
   {act Vstar OutStar tight2 A_last B3 : Finset (Fin 13)}
   {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   {forb4' : Fin 13 -> Finset (Fin 4)} {rem : Fin 13 -> ℕ}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   (hE_min : ∀ S' : Fin 13 -> Finset (Fin 4),
     (∀ v, (S' v).card = rem v) -> (∀ v, Disjoint (S' v) (forb4' v)) -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) <= (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ S' v).card ^ 2))
   {ca co12 cb co : Fin 4}
   (h1 : ca ≠ co12) (h2 : ca ≠ cb) (h3 : ca ≠ co) (h4 : co12 ≠ cb) (h5 : co12 ≠ co) (h6 : cb ≠ co)
   (hca3 : (univ.filter fun u => ca ∈ Sch u).card = 3)
   (hco12_3 : (univ.filter fun u => co12 ∈ Sch u).card = 3)
   (hco3 : (univ.filter fun u => co ∈ Sch u).card = 3)
   (hcb_le2 : (univ.filter fun u => cb ∈ Sch u).card <= 2)
   {x w k g : Fin 13} (hxw : x ≠ w) (hkx : k ≠ x) (hgw : g ≠ w)
   (hxa : ca ∈ Sch x) (hxo : co ∉ Sch x) (hxfo : co ∉ forb4' x)
   (hwo : co ∈ Sch w) (hwb : cb ∉ Sch w) (hwfb : cb ∉ forb4' w) (hwnB : w ∉ B3)
   (hka : ca ∈ Sch k) (hk_co12 : co12 ∈ Sch k) (hgo : co ∈ Sch g) (hgnB : g ∉ B3) :
   ∃ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ u, (Sch' u).card = rem u) /\ (∀ u, Disjoint (Sch' u) (forb4' u)) /\
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) /\ (∃ perm : Equiv.Perm (Fin 4), ∀ (j : Fin 4) (b : ℕ), ((univ.filter fun v : Fin 13 => perm j ∈ Sch' v).filter fun v => 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch' v).card <= b).card <= b) := by
 by_cases hcb1 : (univ.filter fun u => cb ∈ Sch u).card <= 1
 . exfalso; have hm := move1_props hSc hSd hwo hwb hwfb
   have hlt := hm.2.2.2.2.2 (by omega); have hge := hE_min _ hm.1 hm.2.1; omega
 . have hcb2 : (univ.filter fun u => cb ∈ Sch u).card = 2 := by omega
   have hc2 := chain2_props hSc hSd hxw h3 h2 h6.symm hxa hxo hxfo hwo hwb hwfb
   let Sch' := update (update Sch x (insert co ((Sch x).erase ca))) w
     (insert cb ((update Sch x (insert co ((Sch x).erase ca)) w).erase co))
   have hact' : ∀ v c, c ∈ Sch' v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
     have hr1 : 1 <= rem v := by rw [← hc2.1 v]; exact card_pos.mpr ⟨c, hc⟩
     exact ⟨hSch_act v hr1, hr1⟩
   obtain ⟨perm, hp0, hp1, hp2, hp3⟩ := exists_perm4 co cb co12 ca h6.symm h5.symm h3.symm h4.symm h2.symm h1.symm
   refine ⟨Sch', hc2.1, hc2.2.1, hc2.2.2.2.2 (by omega),
     permOk_of_check perm (fun j u hu => (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm j u hu).1) (fun j => ?_)⟩
   match j with
   | 0 =>
     have hld0 : (univ.filter fun u => perm 0 ∈ Sch' u).card = 3 := by
       rw [hp0, hc2.2.2.2.1 co, if_neg h3.symm, if_neg h6.symm]; exact hco3
     have hgc : perm 0 ∈ Sch' g := by
       have hm := hc2.2.2.1 co; rw [if_neg h3.symm, if_pos rfl] at hm
       rw [hp0]; exact of_mem_filter (hm.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hgw, mem_filter.mpr ⟨mem_univ g, hgo⟩⟩))
     exact Or.inr (Or.inl ⟨hld0, g, hgc, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 0 g hgc).2 (Or.inl hgnB)⟩)
   | 1 =>
     have hld1 : (univ.filter fun u => perm 1 ∈ Sch' u).card = 3 := by
       rw [hp1, hc2.2.2.2.1 cb, if_neg h2.symm, if_pos rfl, hcb2]
     have hwc : perm 1 ∈ Sch' w := by
       have hm := hc2.2.2.1 cb; rw [if_neg h2.symm, if_neg h6, if_pos rfl] at hm
       rw [hp1]; exact of_mem_filter (hm.symm ▸ mem_insert_self w _)
     exact Or.inr (Or.inl ⟨hld1, w, hwc, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 1 w hwc).2 (Or.inl hwnB)⟩)
   | 2 =>
     have hld2 : (univ.filter fun u => perm 2 ∈ Sch' u).card = 3 := by
       rw [hp2, hc2.2.2.2.1 co12, if_neg h1.symm, if_neg h4]; exact hco12_3
     have hk2 : perm 2 ∈ Sch' k := by
       have hm := hc2.2.2.1 co12; rw [if_neg h1.symm, if_neg h5, if_neg h4] at hm
       rw [hp2]; exact of_mem_filter (hm.symm ▸ mem_filter.mpr ⟨mem_univ k, hk_co12⟩)
     have hk3 : perm 3 ∈ Sch' k := by
       have hm := hc2.2.2.1 ca; rw [if_pos rfl] at hm
       rw [hp3]; exact of_mem_filter (hm.symm ▸ mem_erase.mpr ⟨hkx, mem_filter.mpr ⟨mem_univ k, hka⟩⟩)
     exact Or.inr (Or.inl ⟨hld2, k, hk2, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 2 k hk2).2 (Or.inr (Or.inr ⟨3, by decide, hk3⟩))⟩)
   | 3 =>
     have hld3 : (univ.filter fun u => perm 3 ∈ Sch' u).card = 2 := by
       rw [hp3, hc2.2.2.2.1 ca, if_pos rfl, hca3]
     exact Or.inl (by omega)
private lemma b3_cycle3_ok
   {act Vstar OutStar tight2 A_last B3 : Finset (Fin 13)}
   {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   {forb4' : Fin 13 -> Finset (Fin 4)} {rem : Fin 13 -> ℕ}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   {ca co12 cb cc : Fin 4}
   (h1 : ca ≠ co12) (h2 : ca ≠ cb) (h3 : ca ≠ cc) (h4 : co12 ≠ cb) (h5 : co12 ≠ cc) (h6 : cb ≠ cc)
   (hca3 : (univ.filter fun u => ca ∈ Sch u).card = 3)
   (hco12_3 : (univ.filter fun u => co12 ∈ Sch u).card = 3)
   (hcb3 : (univ.filter fun u => cb ∈ Sch u).card = 3)
   (hcc3 : (univ.filter fun u => cc ∈ Sch u).card = 3)
   {x w1 w2 k gb gc : Fin 13}
   (hxw1 : x ≠ w1) (hxw2 : x ≠ w2) (hw12 : w1 ≠ w2) (hkx : k ≠ x) (hgbw1 : gb ≠ w1) (hgcw2 : gc ≠ w2)
   (hxa : ca ∈ Sch x) (hxb : cb ∉ Sch x) (hxfb : cb ∉ forb4' x)
   (hw1b : cb ∈ Sch w1) (hw1c : cc ∉ Sch w1) (hw1fc : cc ∉ forb4' w1)
   (hw2c : cc ∈ Sch w2) (hw2a : ca ∉ Sch w2) (hw2fa : ca ∉ forb4' w2) (hw2nB : w2 ∉ B3)
   (hka : ca ∈ Sch k) (hk_co12 : co12 ∈ Sch k)
   (hgbb : cb ∈ Sch gb) (hgbnB : gb ∉ B3) (hgcc : cc ∈ Sch gc) (hgcnB : gc ∉ B3) :
   ∃ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ u, (Sch' u).card = rem u) /\ (∀ u, Disjoint (Sch' u) (forb4' u)) /\
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) /\ (∃ perm : Equiv.Perm (Fin 4), ∀ (j : Fin 4) (b : ℕ), ((univ.filter fun v : Fin 13 => perm j ∈ Sch' v).filter fun v => 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch' v).card <= b).card <= b) := by
 have hc3 := cycle3_props hSc hSd hxw1 hxw2 hw12 h2 h3 h6 hxa hxb hxfb hw1b hw1c hw1fc hw2c hw2a hw2fa
 let Sch1 := update Sch x (insert cb ((Sch x).erase ca))
 let Sch2 := update Sch1 w1 (insert cc ((Sch1 w1).erase cb))
 let Sch' := update Sch2 w2 (insert ca ((Sch2 w2).erase cc))
 have hact' : ∀ v c, c ∈ Sch' v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
   have hr1 : 1 <= rem v := by rw [← hc3.1 v]; exact card_pos.mpr ⟨c, hc⟩
   exact ⟨hSch_act v hr1, hr1⟩
 obtain ⟨perm, hp0, hp1, hp2, hp3⟩ := exists_perm4 cc cb co12 ca h6.symm h5.symm h3.symm h4.symm h2.symm h1.symm
 refine ⟨Sch', hc3.1, hc3.2.1, hc3.2.2.2.2,
   permOk_of_check perm (fun j u hu => (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm j u hu).1) (fun j => ?_)⟩
 match j with
 | 0 =>
   have hld0 : (univ.filter fun u => perm 0 ∈ Sch' u).card = 3 := by rw [hp0, hc3.2.2.2.1 cc]; exact hcc3
   have hgc' : perm 0 ∈ Sch' gc := by
     have hm := hc3.2.2.1 cc; rw [if_neg h3.symm, if_neg h6.symm, if_pos rfl] at hm
     rw [hp0]; exact of_mem_filter (hm.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hgcw2, mem_filter.mpr ⟨mem_univ gc, hgcc⟩⟩))
   exact Or.inr (Or.inl ⟨hld0, gc, hgc', (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 0 gc hgc').2 (Or.inl hgcnB)⟩)
 | 1 =>
   have hld1 : (univ.filter fun u => perm 1 ∈ Sch' u).card = 3 := by rw [hp1, hc3.2.2.2.1 cb]; exact hcb3
   have hgb' : perm 1 ∈ Sch' gb := by
     have hm := hc3.2.2.1 cb; rw [if_neg h2.symm, if_pos rfl] at hm
     rw [hp1]; exact of_mem_filter (hm.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hgbw1, mem_filter.mpr ⟨mem_univ gb, hgbb⟩⟩))
   exact Or.inr (Or.inl ⟨hld1, gb, hgb', (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 1 gb hgb').2 (Or.inl hgbnB)⟩)
 | 2 =>
   have hld2 : (univ.filter fun u => perm 2 ∈ Sch' u).card = 3 := by rw [hp2, hc3.2.2.2.1 co12]; exact hco12_3
   have hk2 : perm 2 ∈ Sch' k := by
     have hm := hc3.2.2.1 co12; rw [if_neg h1.symm, if_neg h4, if_neg h5] at hm
     rw [hp2]; exact of_mem_filter (hm.symm ▸ mem_filter.mpr ⟨mem_univ k, hk_co12⟩)
   have hk3 : perm 3 ∈ Sch' k := by
     have hm := hc3.2.2.1 ca; rw [if_pos rfl] at hm
     rw [hp3]; exact of_mem_filter (hm.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hkx, mem_filter.mpr ⟨mem_univ k, hka⟩⟩))
   exact Or.inr (Or.inl ⟨hld2, k, hk2, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 2 k hk2).2 (Or.inr (Or.inr ⟨3, by decide, hk3⟩))⟩)
 | 3 =>
   have hld3 : (univ.filter fun u => perm 3 ∈ Sch' u).card = 3 := by rw [hp3, hc3.2.2.2.1 ca]; exact hca3
   have hw3 : perm 3 ∈ Sch' w2 := by
     have hm := hc3.2.2.1 ca; rw [if_pos rfl] at hm
     rw [hp3]; exact of_mem_filter (hm.symm ▸ mem_insert_self w2 _)
   exact Or.inr (Or.inl ⟨hld3, w2, hw3, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 3 w2 hw3).2 (Or.inl hw2nB)⟩)
private lemma b3_cycle4_ok
   {act Vstar OutStar tight2 A_last B3 : Finset (Fin 13)}
   {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   {forb4' : Fin 13 -> Finset (Fin 4)} {rem : Fin 13 -> ℕ}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   {ca co12 cb cc : Fin 4}
   (h1 : ca ≠ co12) (h2 : ca ≠ cb) (h3 : ca ≠ cc) (h4 : co12 ≠ cb) (h5 : co12 ≠ cc) (h6 : cb ≠ cc)
   (hld3 : ∀ d : Fin 4, (univ.filter fun u => d ∈ Sch u).card = 3)
   {ai ao wb wc gb gc : Fin 13}
   (haio : ai ≠ ao) (hai_wc : ai ≠ wc) (hai_wb : ai ≠ wb) (hao_wb : ao ≠ wb) (hao_wc : ao ≠ wc) (hwbc : wb ≠ wc)
   (hgb_wb : gb ≠ wb) (hgc_wc : gc ≠ wc)
   (hai_a : ca ∈ Sch ai) (hai_nc : cc ∉ Sch ai) (hai_fc : cc ∉ forb4' ai)
   (hwc_c : cc ∈ Sch wc) (hwc_no : co12 ∉ Sch wc) (hwc_fo : co12 ∉ forb4' wc) (hwc_nB : wc ∉ B3)
   (hao_o : co12 ∈ Sch ao) (hao_nb : cb ∉ Sch ao) (hao_fb : cb ∉ forb4' ao)
   (hwb_b : cb ∈ Sch wb) (hwb_na : ca ∉ Sch wb) (hwb_fa : ca ∉ forb4' wb) (hwb_nB : wb ∉ B3)
   (hgb_b : cb ∈ Sch gb) (hgb_nB : gb ∉ B3) (hgc_c : cc ∈ Sch gc) (hgc_nB : gc ∉ B3) :
   ∃ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ u, (Sch' u).card = rem u) /\ (∀ u, Disjoint (Sch' u) (forb4' u)) /\
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) /\ (∃ perm : Equiv.Perm (Fin 4), ∀ (j : Fin 4) (b : ℕ), ((univ.filter fun v : Fin 13 => perm j ∈ Sch' v).filter fun v => 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch' v).card <= b).card <= b) := by
 have hchA := chain2_props hSc hSd hai_wc h3 h1 h5.symm hai_a hai_nc hai_fc hwc_c hwc_no hwc_fo
 let SchA := update (update Sch ai (insert cc ((Sch ai).erase ca))) wc
   (insert co12 ((update Sch ai (insert cc ((Sch ai).erase ca)) wc).erase cc))
 have hao_inA : co12 ∈ SchA ao := by dsimp only [SchA]; rw [update_of_ne hao_wc, update_of_ne haio.symm]; exact hao_o
 have hao_nbA : cb ∉ SchA ao := by dsimp only [SchA]; rw [update_of_ne hao_wc, update_of_ne haio.symm]; exact hao_nb
 have hwb_inA : cb ∈ SchA wb := by dsimp only [SchA]; rw [update_of_ne hwbc, update_of_ne hai_wb.symm]; exact hwb_b
 have hwb_naA : ca ∉ SchA wb := by dsimp only [SchA]; rw [update_of_ne hwbc, update_of_ne hai_wb.symm]; exact hwb_na
 have hchB := chain2_props hchA.1 hchA.2.1 hao_wb h4 h1.symm h2.symm hao_inA hao_nbA hao_fb hwb_inA hwb_naA hwb_fa
 let Sch' := update (update SchA ao (insert cb ((SchA ao).erase co12))) wb
   (insert ca ((update SchA ao (insert cb ((SchA ao).erase co12)) wb).erase cb))
 have hld_eq : ∀ d : Fin 4, (univ.filter fun u => d ∈ Sch' u).card = 3 := fun d => by
   rw [hchB.2.2.2.1 d]
   by_cases hda : d = ca
   . subst hda; rw [if_neg h1, if_pos rfl, hchA.2.2.2.1 d, if_pos rfl, hld3 d]
   . by_cases hdo : d = co12
     . subst hdo; rw [if_pos rfl, hchA.2.2.2.1 d, if_neg hda, if_pos rfl, hld3 d]
     . rw [if_neg hdo, if_neg hda, hchA.2.2.2.1 d, if_neg hda, if_neg hdo, hld3 d]
 have hE_eq : (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) := by
   exact sum_congr rfl fun d _ => by rw [hld_eq d, hld3 d]
 have hact' : ∀ v c, c ∈ Sch' v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
   have hr1 : 1 <= rem v := by rw [← hchB.1 v]; exact card_pos.mpr ⟨c, hc⟩
   exact ⟨hSch_act v hr1, hr1⟩
 obtain ⟨perm, hp0, hp1, hp2, hp3⟩ := exists_perm4 ca co12 cb cc h1 h2 h3 h4 h5 h6
 refine ⟨Sch', hchB.1, hchB.2.1, hE_eq,
   permOk_of_check perm (fun j u hu => (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm j u hu).1) (fun j => ?_)⟩
 match j with
 | 0 =>
   have hwc0 : perm 0 ∈ Sch' wb := by
     have hm := hchB.2.2.1 ca; rw [if_neg h1, if_neg h2, if_pos rfl] at hm
     rw [hp0]; exact of_mem_filter (hm.symm ▸ mem_insert_self wb _)
   exact Or.inr (Or.inl ⟨hld_eq (perm 0), wb, hwc0, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 0 wb hwc0).2 (Or.inl hwb_nB)⟩)
 | 1 =>
   have hwc1 : perm 1 ∈ Sch' wc := by
     have hm := hchB.2.2.1 co12; rw [if_pos rfl] at hm
     have hmA := hchA.2.2.1 co12; rw [if_neg h1.symm, if_neg h5, if_pos rfl] at hmA
     rw [hp1]; exact of_mem_filter (hm.symm ▸ mem_erase.mpr ⟨hao_wc.symm, hmA.symm ▸ mem_insert_self wc _⟩)
   exact Or.inr (Or.inl ⟨hld_eq (perm 1), wc, hwc1, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 1 wc hwc1).2 (Or.inl hwc_nB)⟩)
 | 2 =>
   have hgb2 : perm 2 ∈ Sch' gb := by
     have hm := hchB.2.2.1 cb; rw [if_neg h4.symm, if_pos rfl] at hm
     have hmA := hchA.2.2.1 cb; rw [if_neg h2.symm, if_neg h6, if_neg h4.symm] at hmA
     rw [hp2]; exact of_mem_filter (hm.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hgb_wb, hmA.symm ▸ mem_filter.mpr ⟨mem_univ gb, hgb_b⟩⟩))
   exact Or.inr (Or.inl ⟨hld_eq (perm 2), gb, hgb2, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 2 gb hgb2).2 (Or.inl hgb_nB)⟩)
 | 3 =>
   have hgc3 : perm 3 ∈ Sch' gc := by
     have hm := hchB.2.2.1 cc; rw [if_neg h5.symm, if_neg h6.symm, if_neg h3.symm] at hm
     have hmA := hchA.2.2.1 cc; rw [if_neg h3.symm, if_pos rfl] at hmA
     rw [hp3]; exact of_mem_filter (hm.symm ▸ hmA.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hgc_wc, mem_filter.mpr ⟨mem_univ gc, hgc_c⟩⟩))
   exact Or.inr (Or.inl ⟨hld_eq (perm 3), gc, hgc3, (scoreMid_lbs hact_part hOA_t2 hVstar_N3 hB3_iff hact' perm 3 gc hgc3).2 (Or.inl hgc_nB)⟩)
lemma b3_pair_322221
   {act Vstar OutStar tight2 A_last B3 : Finset (Fin 13)}
   {N3 : Fin 13 -> Finset (Fin 13)} {S4 : Fin 4 -> Finset (Fin 13)}
   {forb4' : Fin 13 -> Finset (Fin 4)} {rem : Fin 13 -> ℕ}
   (hact_part : ∀ v ∈ act, v ∈ Vstar \/ v ∈ OutStar)
   (hOA_t2 : ∀ v ∈ act, v ∈ OutStar -> v ∈ tight2)
   (hVstar_N3 : ∀ v ∈ Vstar, ∀ c : Fin 4, 1 <= (N3 v ∩ S4 c).card)
   (hB3_iff : ∀ v ∈ act, 1 <= rem v -> (v ∈ B3 ↔ v ∉ A_last /\ ¬ (v ∈ Vstar /\ v ∈ tight2)))
   (hB3_sum8 : ∑ v ∈ B3, rem v <= 8)
   (hB3_1_le2 : (B3.filter fun v => rem v = 1).card <= 2)
   (hB3_1_O : ∀ v ∈ B3, rem v = 1 -> v ∈ OutStar)
   (hB3_2_V : ∀ v ∈ B3, rem v = 2 -> ∀ c : Fin 4, v ∈ S4 c -> v ∈ Vstar)
   (hF2_le2 : ((act.filter fun v => (forb4' v).card = 2) \ A_last).card <= 2)
   (hforb_iff : ∀ v c, c ∈ forb4' v ↔ v ∈ S4 c)
   (hforb_le2 : ∀ v ∈ act, (forb4' v).card <= 2)
   (hS4_act_le5 : ∀ c : Fin 4, (act ∩ S4 c).card <= 5)
   (hS12_O : ∀ i j : Fin 4, i ≠ j -> ((S4 i ∩ S4 j) ∩ OutStar).card <= 1)
   (hS12_3 : ∀ i j : Fin 4, i ≠ j -> ((S4 i ∩ S4 j) ∩ act).card <= 3)
   (hS12_rem1 : ∀ i j : Fin 4, i ≠ j -> ∀ w ∈ act, w ∉ B3 -> w ∈ S4 i -> w ∈ S4 j -> rem w <= 1)
   (hno3 : ∀ i j c : Fin 4, i ≠ j -> ∀ K : Finset (Fin 13), K.card = 3 ->
     (∀ v ∈ K, v ∈ Vstar /\ v ∈ B3 /\ rem v = 2) ->
     Disjoint K (S4 i) -> Disjoint K (S4 j) ->
     (∀ v ∈ K, (N3 v ∩ S4 i).card <= 1 /\ (N3 v ∩ S4 j).card <= 1) -> ¬ K ⊆ S4 c)
   (Sch : Fin 13 -> Finset (Fin 4))
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb4' v))
   (hSch_act : ∀ v, 1 <= rem v -> v ∈ act)
   (hE_min : ∀ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) -> (∀ v, Disjoint (Sch' v) (forb4' v)) -> (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) <= (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2))
   (hld_le3 : ∀ c : Fin 4, (univ.filter fun v => c ∈ Sch v).card <= 3)
   (c1 c2 c3 c4 : Fin 4)
   (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h14 : c1 ≠ c4) (h23 : c2 ≠ c3) (h24 : c2 ≠ c4) (h34 : c3 ≠ c4)
   (h1_3 : (univ.filter fun v => c1 ∈ Sch v).card = 3)
   (h2_3 : (univ.filter fun v => c2 ∈ Sch v).card = 3)
   (h1_B3 : ∀ v, c1 ∈ Sch v -> v ∈ B3 /\ (N3 v ∩ S4 c1).card <= 1)
   (h2_B3 : ∀ v, c2 ∈ Sch v -> v ∈ B3 /\ (N3 v ∩ S4 c2).card <= 1)
   (hdisj13 : Disjoint (univ.filter fun v => c1 ∈ Sch v) (univ.filter fun v => c3 ∈ Sch v))
   (hdisj14 : Disjoint (univ.filter fun v => c1 ∈ Sch v) (univ.filter fun v => c4 ∈ Sch v))
   (hdisj23 : Disjoint (univ.filter fun v => c2 ∈ Sch v) (univ.filter fun v => c3 ∈ Sch v))
   (hdisj24 : Disjoint (univ.filter fun v => c2 ∈ Sch v) (univ.filter fun v => c4 ∈ Sch v)) :
   ∃ Sch' : Fin 13 -> Finset (Fin 4),
     (∀ v, (Sch' v).card = rem v) /\ (∀ v, Disjoint (Sch' v) (forb4' v)) /\
     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) /\ (∃ perm : Equiv.Perm (Fin 4), ∀ (j : Fin 4) (b : ℕ), ((univ.filter fun v : Fin 13 => perm j ∈ Sch' v).filter fun v => 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch' v).card <= b).card <= b) := by
 let f : Fin 4 -> Finset (Fin 13) := fun c => univ.filter fun v => c ∈ Sch v
 let K := f c1 ∩ f c2
 let B3_1 := B3.filter fun v => rem v = 1
 have hld_le3' : ∀ c : Fin 4, (f c).card <= 3 := hld_le3
 have h1_3' : (f c1).card = 3 := h1_3
 have h2_3' : (f c2).card = 3 := h2_3
 have hact_of : ∀ v c, c ∈ Sch v -> v ∈ act /\ 1 <= rem v := fun v c hc => by
   have hr1 : 1 <= rem v := by rw [← hSc v]; exact card_pos.mpr ⟨c, hc⟩
   exact ⟨hSch_act v hr1, hr1⟩
 have huniv4 : (univ : Finset (Fin 4)) = {c1, c2, c3, c4} := (eq_of_subset_of_card_le (subset_univ _) (by
   rw [card_insert_of_notMem (by simp [h12, h13, h14]), card_insert_of_notMem (by simp [h23, h24]),
     card_pair h34, card_univ, Fintype.card_fin])).symm
 have h34_B3_le2 : (f c3 ∩ B3).card + (f c4 ∩ B3).card <= 2 := by
   have hsum_B3 : ∑ c : Fin 4, (f c ∩ B3).card = ∑ v ∈ B3, rem v := by
     calc ∑ c : Fin 4, (f c ∩ B3).card
         = ∑ c : Fin 4, ∑ v ∈ B3, (if c ∈ Sch v then 1 else 0) := sum_congr rfl fun c _ => by
             rw [← card_filter]; congr 1; ext v; simp [f, and_comm]
       _ = ∑ v ∈ B3, ∑ c : Fin 4, (if c ∈ Sch v then 1 else 0) := sum_comm
       _ = ∑ v ∈ B3, (Sch v).card := sum_congr rfl fun v _ => by rw [← card_filter]; congr 1; ext c; simp
       _ = ∑ v ∈ B3, rem v := sum_congr rfl fun v _ => hSc v
   have hsp : ∑ c : Fin 4, (f c ∩ B3).card = (f c1 ∩ B3).card + (f c2 ∩ B3).card + (f c3 ∩ B3).card + (f c4 ∩ B3).card := by
     rw [huniv4, sum_insert (by simp [h12, h13, h14]), sum_insert (by simp [h23, h24]), sum_pair h34]; ring
   have hf1B : f c1 ∩ B3 = f c1 := inter_eq_left.mpr fun v hv => (h1_B3 v (mem_filter.mp hv).2).1
   have hf2B : f c2 ∩ B3 = f c2 := inter_eq_left.mpr fun v hv => (h2_B3 v (mem_filter.mp hv).2).1
   rw [hf1B, hf2B] at hsp; omega
 have hco34_ok : ∀ c : Fin 4, (c = c3 \/ c = c4) ->
     (f c).card <= 2 \/ ((f c).card = 3 /\ ∃ g, c ∈ Sch g /\ g ∉ B3) := fun c hc => by
   by_cases hle2 : (f c).card <= 2
   . exact Or.inl hle2
   . have h3 : (f c).card = 3 := by have := hld_le3' c; omega
     have hB2 : (f c ∩ B3).card <= 2 := by rcases hc with rfl | rfl <;> omega
     obtain ⟨g, hg⟩ := card_pos.mp (by have := card_sdiff_add_card_inter (f c) B3; omega : 0 < (f c \ B3).card)
     exact Or.inr ⟨h3, g, (mem_filter.mp (mem_sdiff.mp hg).1).2, (mem_sdiff.mp hg).2⟩
 have hU_rem : ∀ v ∈ f c1 ∪ f c2, rem v = (if v ∈ f c1 then 1 else 0) + (if v ∈ f c2 then 1 else 0) := fun v hv => by
   have hsub : Sch v ⊆ {c1, c2} := fun c hc => by
     have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := huniv4 ▸ mem_univ c
     simp only [mem_insert, mem_singleton] at this ⊢
     rcases this with rfl | rfl | rfl | rfl
     . exact Or.inl rfl
     . exact Or.inr rfl
     . exfalso; rcases mem_union.mp hv with h1 | h2
       . exact disjoint_left.mp hdisj13 h1 (mem_filter.mpr ⟨mem_univ _, hc⟩)
       . exact disjoint_left.mp hdisj23 h2 (mem_filter.mpr ⟨mem_univ _, hc⟩)
     . exfalso; rcases mem_union.mp hv with h1 | h2
       . exact disjoint_left.mp hdisj14 h1 (mem_filter.mpr ⟨mem_univ _, hc⟩)
       . exact disjoint_left.mp hdisj24 h2 (mem_filter.mpr ⟨mem_univ _, hc⟩)
   rw [← hSc v]
   have heq : Sch v = (if v ∈ f c1 then {c1} else ∅) ∪ (if v ∈ f c2 then {c2} else ∅) := by
     ext c; simp only [mem_union]; constructor
     . intro hc; rcases mem_insert.mp (hsub hc) with rfl | h2
       . have hv1 : v ∈ f c := mem_filter.mpr ⟨mem_univ v, hc⟩
         exact Or.inl (by rw [if_pos hv1]; exact mem_singleton_self c)
       . rw [mem_singleton.mp h2] at hc ⊢
         have hv2 : v ∈ f c2 := mem_filter.mpr ⟨mem_univ v, hc⟩
         exact Or.inr (by rw [if_pos hv2]; exact mem_singleton_self c2)
     . rintro (h1 | h2)
       . split_ifs at h1 with hm
         . rw [mem_singleton.mp h1]; exact (mem_filter.mp hm).2
         . exact absurd h1 (notMem_empty c)
       . split_ifs at h2 with hm
         . rw [mem_singleton.mp h2]; exact (mem_filter.mp hm).2
         . exact absurd h2 (notMem_empty c)
   rw [heq, card_union_of_disjoint (disjoint_left.mpr fun c ha hb => by
     split_ifs at ha with h1 <;> split_ifs at hb with h2
     . exact h12 ((mem_singleton.mp ha).symm.trans (mem_singleton.mp hb))
     . exact notMem_empty c hb
     . exact notMem_empty c ha
     . exact notMem_empty c ha)]
   split_ifs <;> simp
 have hdiff_B31 : (f c1 \ f c2) ∪ (f c2 \ f c1) ⊆ B3_1 := fun v hv => by
   rcases mem_union.mp hv with h1 | h2
   . have hv1 := (mem_sdiff.mp h1).1; have hr := hU_rem v (mem_union_left _ hv1)
     rw [if_pos hv1, if_neg (mem_sdiff.mp h1).2] at hr; exact mem_filter.mpr ⟨(h1_B3 v (mem_filter.mp hv1).2).1, hr⟩
   . have hv2 := (mem_sdiff.mp h2).1; have hr := hU_rem v (mem_union_right _ hv2)
     rw [if_neg (mem_sdiff.mp h2).2, if_pos hv2] at hr; exact mem_filter.mpr ⟨(h2_B3 v (mem_filter.mp hv2).2).1, hr⟩
 have hK_ge2 : 2 <= K.card := by
   have hdj : Disjoint (f c1 \ f c2) (f c2 \ f c1) := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
   have hle := (card_le_card hdiff_B31).trans hB3_1_le2; rw [card_union_of_disjoint hdj] at hle
   have hsp1 := card_sdiff_add_card_inter (f c1) (f c2); have hsp2 := card_sdiff_add_card_inter (f c2) (f c1)
   rw [inter_comm] at hsp2; change (f c1 \ f c2).card + K.card = (f c1).card at hsp1
   change (f c2 \ f c1).card + K.card = (f c2).card at hsp2
   omega
 have hK_le3 : K.card <= 3 := (card_le_card inter_subset_left).trans (by omega)
 have hK_prop : ∀ v ∈ K, v ∈ B3 /\ rem v = 2 := fun v hv => by
   have hv1 := (mem_inter.mp hv).1; have hB := (h1_B3 v (mem_filter.mp hv1).2).1
   have hr := hU_rem v (mem_union_left _ hv1); rw [if_pos hv1, if_pos (mem_inter.mp hv).2] at hr
   exact ⟨hB, hr⟩
 have hK_other : ∀ v ∈ K, ∃ k ∈ K, k ≠ v := fun v hv => by
   obtain ⟨k, hk⟩ := card_pos.mp (by rw [card_erase_of_mem hv]; omega : 0 < (K.erase v).card)
   exact ⟨k, (mem_erase.mp hk).2, (mem_erase.mp hk).1⟩
 let S12 := (S4 c1 ∩ S4 c2) ∩ act
 by_cases hK3 : K.card = 3
 . have hK_free : ∀ c : Fin 4, ∃ v ∈ K, c ∉ forb4' v := fun c => by
     by_contra hall; push Not at hall
     exact hno3 c1 c2 c h12 K hK3 (fun v hv => ⟨hB3_2_V v (hK_prop v hv).1 (hK_prop v hv).2 c ((hforb_iff v c).mp (hall v hv)), hK_prop v hv⟩)
       (disjoint_left.mpr fun v hv hS => disjoint_left.mp (hSd v) (mem_filter.mp (mem_inter.mp hv).1).2 ((hforb_iff v c1).mpr hS))
       (disjoint_left.mpr fun v hv hS => disjoint_left.mp (hSd v) (mem_filter.mp (mem_inter.mp hv).2).2 ((hforb_iff v c2).mpr hS))
       (fun v hv => ⟨(h1_B3 v (mem_filter.mp (mem_inter.mp hv).1).2).2, (h2_B3 v (mem_filter.mp (mem_inter.mp hv).2).2).2⟩)
       (fun v hv => (hforb_iff v c).mp (hall v hv))
   by_cases h3_le2 : (f c3).card <= 2
   . obtain ⟨v, hvK, hnf⟩ := hK_free c3; obtain ⟨k, hkK, hkv⟩ := hK_other v hvK
     exact b3_move1_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd hE_min
       h12 h13 h14 h23 h24 h34 h1_3 h2_3 h3_le2 (hco34_ok c4 (Or.inr rfl)) hkv
       (mem_filter.mp (mem_inter.mp hvK).1).2 (fun h => disjoint_left.mp hdisj13 (mem_inter.mp hvK).1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnf
       (mem_filter.mp (mem_inter.mp hkK).1).2 (mem_filter.mp (mem_inter.mp hkK).2).2 (Or.inl (mem_filter.mp (mem_inter.mp hvK).2).2)
   . by_cases h4_le2 : (f c4).card <= 2
     . obtain ⟨v, hvK, hnf⟩ := hK_free c4; obtain ⟨k, hkK, hkv⟩ := hK_other v hvK
       exact b3_move1_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd hE_min
         h12 h14 h13 h24 h23 h34.symm h1_3 h2_3 h4_le2 (hco34_ok c3 (Or.inl rfl)) hkv
         (mem_filter.mp (mem_inter.mp hvK).1).2 (fun h => disjoint_left.mp hdisj14 (mem_inter.mp hvK).1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnf
         (mem_filter.mp (mem_inter.mp hkK).1).2 (mem_filter.mp (mem_inter.mp hkK).2).2 (Or.inl (mem_filter.mp (mem_inter.mp hvK).2).2)
     . have h3_3 : (f c3).card = 3 := by have := hld_le3' c3; omega
       have h4_3 : (f c4).card = 3 := by have := hld_le3' c4; omega
       have hge4 : 4 <= (f c3 \ B3).card + (f c4 \ B3).card := by
         have := card_sdiff_add_card_inter (f c3) B3; have := card_sdiff_add_card_inter (f c4) B3; omega
       have hdj_34 : Disjoint ((f c3 \ B3) ∩ S12) ((f c4 \ B3) ∩ S12) := disjoint_left.mpr fun w hw3 hw4 => by
         have hwS := (mem_inter.mp hw3).2
         have hr1 := hS12_rem1 c1 c2 h12 w (mem_inter.mp hwS).2 (mem_sdiff.mp (mem_inter.mp hw3).1).2
           (mem_inter.mp (mem_inter.mp hwS).1).1 (mem_inter.mp (mem_inter.mp hwS).1).2
         have h2 := card_le_card (insert_subset (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hw3).1).1).2
           (singleton_subset_iff.mpr (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hw4).1).1).2) : ({c3, c4} : Finset (Fin 4)) ⊆ Sch w)
         rw [card_pair h34, hSc w] at h2; omega
       have hun_le3 : ((f c3 \ B3) ∩ S12).card + ((f c4 \ B3) ∩ S12).card <= 3 := by
         rw [← card_union_of_disjoint hdj_34]
         exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (hS12_3 c1 c2 h12)
       have hex_free : (∃ w ∈ f c3 \ B3, w ∉ S12) \/ (∃ w ∈ f c4 \ B3, w ∉ S12) := by
         by_contra hn; push Not at hn
         have := card_le_card (fun w hw => mem_inter.mpr ⟨hw, hn.1 w hw⟩ : f c3 \ B3 ⊆ (f c3 \ B3) ∩ S12)
         have := card_le_card (fun w hw => mem_inter.mpr ⟨hw, hn.2 w hw⟩ : f c4 \ B3 ⊆ (f c4 \ B3) ∩ S12); omega
       rcases hex_free with ⟨w, hw, hwn⟩ | ⟨w, hw, hwn⟩
       . obtain ⟨v, hvK, hnf⟩ := hK_free c3; obtain ⟨k, hkK, hkv⟩ := hK_other v hvK
         have hvw : v ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ (hK_prop v hvK).1)
         have hw_act := (hact_of w c3 (mem_filter.mp (mem_sdiff.mp hw).1).2).1
         by_cases h1f : c1 ∈ forb4' w
         . have h2nf : c2 ∉ forb4' w := fun h2f => hwn (mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff w c1).mp h1f, (hforb_iff w c2).mp h2f⟩, hw_act⟩)
           exact b3_swap2_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h12.symm h23 h24 h13 h14 h34
             h2_3 h1_3 h3_3 (hco34_ok c4 (Or.inr rfl)) hvw hkv
             (mem_filter.mp (mem_inter.mp hvK).2).2 (fun h => disjoint_left.mp hdisj23 (mem_inter.mp hvK).2 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnf
             (mem_filter.mp (mem_sdiff.mp hw).1).2 (fun h => (mem_sdiff.mp hw).2 (h2_B3 w h).1) h2nf (mem_sdiff.mp hw).2
             (mem_filter.mp (mem_inter.mp hkK).2).2 (mem_filter.mp (mem_inter.mp hkK).1).2 (Or.inl (mem_filter.mp (mem_inter.mp hvK).1).2)
         . exact b3_swap2_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h12 h13 h14 h23 h24 h34
             h1_3 h2_3 h3_3 (hco34_ok c4 (Or.inr rfl)) hvw hkv
             (mem_filter.mp (mem_inter.mp hvK).1).2 (fun h => disjoint_left.mp hdisj13 (mem_inter.mp hvK).1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnf
             (mem_filter.mp (mem_sdiff.mp hw).1).2 (fun h => (mem_sdiff.mp hw).2 (h1_B3 w h).1) h1f (mem_sdiff.mp hw).2
             (mem_filter.mp (mem_inter.mp hkK).1).2 (mem_filter.mp (mem_inter.mp hkK).2).2 (Or.inl (mem_filter.mp (mem_inter.mp hvK).2).2)
       . obtain ⟨v, hvK, hnf⟩ := hK_free c4; obtain ⟨k, hkK, hkv⟩ := hK_other v hvK
         have hvw : v ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ (hK_prop v hvK).1)
         have hw_act := (hact_of w c4 (mem_filter.mp (mem_sdiff.mp hw).1).2).1
         by_cases h1f : c1 ∈ forb4' w
         . have h2nf : c2 ∉ forb4' w := fun h2f => hwn (mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff w c1).mp h1f, (hforb_iff w c2).mp h2f⟩, hw_act⟩)
           exact b3_swap2_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h12.symm h24 h23 h14 h13 h34.symm
             h2_3 h1_3 h4_3 (hco34_ok c3 (Or.inl rfl)) hvw hkv
             (mem_filter.mp (mem_inter.mp hvK).2).2 (fun h => disjoint_left.mp hdisj24 (mem_inter.mp hvK).2 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnf
             (mem_filter.mp (mem_sdiff.mp hw).1).2 (fun h => (mem_sdiff.mp hw).2 (h2_B3 w h).1) h2nf (mem_sdiff.mp hw).2
             (mem_filter.mp (mem_inter.mp hkK).2).2 (mem_filter.mp (mem_inter.mp hkK).1).2 (Or.inl (mem_filter.mp (mem_inter.mp hvK).1).2)
         . exact b3_swap2_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h12 h14 h13 h24 h23 h34.symm
             h1_3 h2_3 h4_3 (hco34_ok c3 (Or.inl rfl)) hvw hkv
             (mem_filter.mp (mem_inter.mp hvK).1).2 (fun h => disjoint_left.mp hdisj14 (mem_inter.mp hvK).1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnf
             (mem_filter.mp (mem_sdiff.mp hw).1).2 (fun h => (mem_sdiff.mp hw).2 (h1_B3 w h).1) h1f (mem_sdiff.mp hw).2
             (mem_filter.mp (mem_inter.mp hkK).1).2 (mem_filter.mp (mem_inter.mp hkK).2).2 (Or.inl (mem_filter.mp (mem_inter.mp hvK).2).2)
 . have hK2 : K.card = 2 := by omega
   obtain ⟨a1, ha1_eq⟩ := card_eq_one.mp (by have := card_sdiff_add_card_inter (f c1) (f c2); change (f c1 \ f c2).card + K.card = (f c1).card at this; omega : (f c1 \ f c2).card = 1)
   obtain ⟨a2, ha2_eq⟩ := card_eq_one.mp (by have := card_sdiff_add_card_inter (f c2) (f c1); rw [inter_comm] at this; change (f c2 \ f c1).card + K.card = (f c2).card at this; omega : (f c2 \ f c1).card = 1)
   have ha1_mem : a1 ∈ f c1 \ f c2 := ha1_eq ▸ mem_singleton_self a1
   have ha2_mem : a2 ∈ f c2 \ f c1 := ha2_eq ▸ mem_singleton_self a2
   have ha12 : a1 ≠ a2 := fun h => (mem_sdiff.mp ha1_mem).2 (h ▸ (mem_sdiff.mp ha2_mem).1)
   have ha1_B31 : a1 ∈ B3_1 := hdiff_B31 (mem_union_left _ ha1_mem)
   have ha2_B31 : a2 ∈ B3_1 := hdiff_B31 (mem_union_right _ ha2_mem)
   have hB31_eq : B3_1 = {a1, a2} := (eq_of_subset_of_card_le (insert_subset ha1_B31 (singleton_subset_iff.mpr ha2_B31)) (by rw [card_pair ha12]; exact hB3_1_le2)).symm
   have hB3_34_eq : f c3 ∩ B3 = f c4 ∩ B3 := by
     have hsub : ∀ ca cb, (ca = c3 /\ cb = c4 \/ ca = c4 /\ cb = c3) -> f ca ∩ B3 ⊆ f cb ∩ B3 := fun ca cb hp z hz => by
       have hza := (mem_inter.mp hz).1; have hzB := (mem_inter.mp hz).2
       have hn1 : z ≠ a1 := fun h => by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact disjoint_left.mp hdisj13 (mem_sdiff.mp ha1_mem).1 (h ▸ hza); exact disjoint_left.mp hdisj14 (mem_sdiff.mp ha1_mem).1 (h ▸ hza)
       have hn2 : z ≠ a2 := fun h => by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact disjoint_left.mp hdisj23 (mem_sdiff.mp ha2_mem).1 (h ▸ hza); exact disjoint_left.mp hdisj24 (mem_sdiff.mp ha2_mem).1 (h ▸ hza)
       have hr_ne1 : rem z ≠ 1 := fun hr1 => by have : z ∈ ({a1, a2} : Finset (Fin 13)) := hB31_eq ▸ mem_filter.mpr ⟨hzB, hr1⟩; simp [hn1, hn2] at this
       have hr2 : 2 <= (Sch z).card := by have := (hact_of z ca (mem_filter.mp hza).2).2; rw [hSc z]; omega
       have hsubz : Sch z ⊆ {c3, c4} := fun c hc => by
         have : c ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := huniv4 ▸ mem_univ c
         simp only [mem_insert, mem_singleton] at this ⊢
         rcases hp with ⟨hca, hcb⟩ | ⟨hca, hcb⟩
         . subst hca; subst hcb
           rcases this with rfl | rfl | rfl | rfl
           . exact absurd (mem_filter.mpr ⟨mem_univ z, hc⟩) (Finset.disjoint_right.mp hdisj13 hza)
           . exact absurd (mem_filter.mpr ⟨mem_univ z, hc⟩) (Finset.disjoint_right.mp hdisj23 hza)
           . exact Or.inl rfl
           . exact Or.inr rfl
         . subst hca; subst hcb
           rcases this with rfl | rfl | rfl | rfl
           . exact absurd (mem_filter.mpr ⟨mem_univ z, hc⟩) (Finset.disjoint_right.mp hdisj14 hza)
           . exact absurd (mem_filter.mpr ⟨mem_univ z, hc⟩) (Finset.disjoint_right.mp hdisj24 hza)
           . exact Or.inl rfl
           . exact Or.inr rfl
       have heq : Sch z = {c3, c4} := eq_of_subset_of_card_le hsubz (by rw [card_pair h34]; exact hr2)
       rcases hp with ⟨hca, hcb⟩ | ⟨hca, hcb⟩
       . rw [hcb]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ z, heq ▸ mem_insert_of_mem (mem_singleton_self c4)⟩, hzB⟩
       . rw [hcb]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ z, heq ▸ mem_insert_self c3 _⟩, hzB⟩
     exact subset_antisymm (hsub c3 c4 (Or.inl ⟨rfl, rfl⟩)) (hsub c4 c3 (Or.inr ⟨rfl, rfl⟩))
   have hB3_34_le1 : (f c3 ∩ B3).card <= 1 /\ (f c4 ∩ B3).card <= 1 := by rw [hB3_34_eq] at h34_B3_le2 ⊢; omega
   have hO_not_both : ¬ (c3 ∈ forb4' a1 /\ c4 ∈ forb4' a1 /\ c3 ∈ forb4' a2 /\ c4 ∈ forb4' a2) := fun ⟨h1, h2, h3, h4⟩ => by
     have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ (S4 c3 ∩ S4 c4) ∩ OutStar :=
       insert_subset (mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff a1 c3).mp h1, (hforb_iff a1 c4).mp h2⟩, hB3_1_O a1 (mem_filter.mp ha1_B31).1 (mem_filter.mp ha1_B31).2⟩)
         (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff a2 c3).mp h3, (hforb_iff a2 c4).mp h4⟩, hB3_1_O a2 (mem_filter.mp ha2_B31).1 (mem_filter.mp ha2_B31).2⟩))
     have hle := (card_le_card hsub).trans (hS12_O c3 c4 h34); rw [card_pair ha12] at hle; omega
   have hK_free_of_a : ∀ a_both : Fin 13, (a_both = a1 \/ a_both = a2) -> c3 ∈ forb4' a_both -> c4 ∈ forb4' a_both ->
       (∃ v ∈ K, c3 ∉ forb4' v) \/ (∃ v ∈ K, c4 ∉ forb4' v) := fun a_both hab h3f h4f => by
     by_contra hn; push Not at hn
     have hsub : insert a_both K ⊆ (act.filter fun v => (forb4' v).card = 2) \ A_last := fun v hv => by
       have hv_act : v ∈ act := by
         rcases mem_insert.mp hv with rfl | hvK
         . rcases hab with h1 | h2; rw [h1]; exact (hact_of a1 c1 (mem_filter.mp (mem_sdiff.mp ha1_mem).1).2).1; rw [h2]; exact (hact_of a2 c2 (mem_filter.mp (mem_sdiff.mp ha2_mem).1).2).1
         . exact (hact_of v c1 (mem_filter.mp (mem_inter.mp hvK).1).2).1
       have hv_B3 : v ∈ B3 := by
         rcases mem_insert.mp hv with rfl | hvK
         . rcases hab with h1 | h2; rw [h1]; exact (mem_filter.mp ha1_B31).1; rw [h2]; exact (mem_filter.mp ha2_B31).1
         . exact (hK_prop v hvK).1
       have hv_r1 : 1 <= rem v := by
         rcases mem_insert.mp hv with rfl | hvK
         . rcases hab with h1 | h2; rw [h1]; exact (hact_of a1 c1 (mem_filter.mp (mem_sdiff.mp ha1_mem).1).2).2; rw [h2]; exact (hact_of a2 c2 (mem_filter.mp (mem_sdiff.mp ha2_mem).1).2).2
         . exact (hact_of v c1 (mem_filter.mp (mem_inter.mp hvK).1).2).2
       have h2 := card_le_card (by
         rcases mem_insert.mp hv with rfl | hvK
         . exact insert_subset h3f (singleton_subset_iff.mpr h4f)
         . exact insert_subset (hn.1 v hvK) (singleton_subset_iff.mpr (hn.2 v hvK)) : ({c3, c4} : Finset (Fin 4)) ⊆ forb4' v)
       rw [card_pair h34] at h2; have := hforb_le2 v hv_act
       exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv_act, by omega⟩, ((hB3_iff v hv_act hv_r1).mp hv_B3).1⟩
     have ha_nK : a_both ∉ K := fun h => by rcases hab with rfl | rfl; exact (mem_sdiff.mp ha1_mem).2 (mem_inter.mp h).2; exact (mem_sdiff.mp ha2_mem).2 (mem_inter.mp h).1
     have h3 := (card_le_card hsub).trans hF2_le2; rw [card_insert_of_notMem ha_nK, hK2] at h3; omega
   obtain ⟨k0, hk0⟩ := card_pos.mp (by omega : 0 < K.card)
   have hk0_a1 : k0 ≠ a1 := fun h => (mem_sdiff.mp ha1_mem).2 (h ▸ (mem_inter.mp hk0).2)
   have hk0_a2 : k0 ≠ a2 := fun h => (mem_sdiff.mp ha2_mem).2 (h ▸ (mem_inter.mp hk0).1)
   have hsub2a : ∀ (cb co : Fin 4), (cb = c3 /\ co = c4 \/ cb = c4 /\ co = c3) -> (f cb).card <= 2 ->
       ∃ Sch' : Fin 13 -> Finset (Fin 4),
         (∀ u, (Sch' u).card = rem u) /\ (∀ u, Disjoint (Sch' u) (forb4' u)) /\
         (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) /\ (∃ perm : Equiv.Perm (Fin 4), ∀ (j : Fin 4) (b : ℕ), ((univ.filter fun v : Fin 13 => perm j ∈ Sch' v).filter fun v => 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch' v).card <= b).card <= b) := by
     intro cb co h34p hcb_le2
     have hne_b : cb ≠ co /\ c1 ≠ cb /\ c1 ≠ co /\ c2 ≠ cb /\ c2 ≠ co := by
       rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       . exact ⟨h34, h13, h14, h23, h24⟩
       . exact ⟨h34.symm, h14, h13, h24, h23⟩
     have hcb_B1 : (f cb ∩ B3).card <= 1 := by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hB3_34_le1.1; exact hB3_34_le1.2
     have hco_B1 : (f co ∩ B3).card <= 1 := by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hB3_34_le1.2; exact hB3_34_le1.1
     have ha_nb : ∀ ai c_i, (ai = a1 /\ c_i = c1 \/ ai = a2 /\ c_i = c2) -> cb ∉ Sch ai /\ co ∉ Sch ai := fun ai c_i hp => by
       rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       . exact ⟨fun h => disjoint_left.mp hdisj13 (mem_sdiff.mp ha1_mem).1 (mem_filter.mpr ⟨mem_univ _, h⟩), fun h => disjoint_left.mp hdisj14 (mem_sdiff.mp ha1_mem).1 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
       . exact ⟨fun h => disjoint_left.mp hdisj14 (mem_sdiff.mp ha1_mem).1 (mem_filter.mpr ⟨mem_univ _, h⟩), fun h => disjoint_left.mp hdisj13 (mem_sdiff.mp ha1_mem).1 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
       . exact ⟨fun h => disjoint_left.mp hdisj23 (mem_sdiff.mp ha2_mem).1 (mem_filter.mpr ⟨mem_univ _, h⟩), fun h => disjoint_left.mp hdisj24 (mem_sdiff.mp ha2_mem).1 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
       . exact ⟨fun h => disjoint_left.mp hdisj24 (mem_sdiff.mp ha2_mem).1 (mem_filter.mpr ⟨mem_univ _, h⟩), fun h => disjoint_left.mp hdisj23 (mem_sdiff.mp ha2_mem).1 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
     have hcb_g : 2 <= (f cb).card -> ∃ g, cb ∈ Sch g /\ g ∉ B3 := fun h2 => by
       obtain ⟨g, hg⟩ := card_pos.mp (by have := card_sdiff_add_card_inter (f cb) B3; omega : 0 < (f cb \ B3).card)
       exact ⟨g, (mem_filter.mp (mem_sdiff.mp hg).1).2, (mem_sdiff.mp hg).2⟩
     have htry_a : ∀ (ca co12 : Fin 4) (ai k : Fin 13) (h1' : ca ≠ co12) (h2' : ca ≠ cb) (h3' : ca ≠ co) (h4' : co12 ≠ cb) (h5' : co12 ≠ co),
         (ca = c1 /\ co12 = c2 /\ ai = a1 \/ ca = c2 /\ co12 = c1 /\ ai = a2) -> k ∈ K -> k ≠ ai -> cb ∉ forb4' ai ->
         ∃ Sch' : Fin 13 -> Finset (Fin 4),
           (∀ u, (Sch' u).card = rem u) /\ (∀ u, Disjoint (Sch' u) (forb4' u)) /\
           (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) /\ (∃ perm : Equiv.Perm (Fin 4), ∀ (j : Fin 4) (b : ℕ), ((univ.filter fun v : Fin 13 => perm j ∈ Sch' v).filter fun v => 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch' v).card <= b).card <= b) := by
       intro ca co12 ai k h1' h2' h3' h4' h5' hp hk hkai hnf
       have ha_in : ca ∈ Sch ai := by rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact (mem_filter.mp (mem_sdiff.mp ha1_mem).1).2; exact (mem_filter.mp (mem_sdiff.mp ha2_mem).1).2
       have ha_nb' : cb ∉ Sch ai := by rcases hp with ⟨_, _, h_ai⟩ | ⟨_, _, h_ai⟩; rw [h_ai]; exact (ha_nb a1 c1 (Or.inl ⟨rfl, rfl⟩)).1; rw [h_ai]; exact (ha_nb a2 c2 (Or.inr ⟨rfl, rfl⟩)).1
       have hca3 : (f ca).card = 3 := by rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
       have hco12_3 : (f co12).card = 3 := by rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
       by_cases hcb1 : (f cb).card <= 1
       . exfalso; have hm := move1_props hSc hSd ha_in ha_nb' hnf; have hlt := hm.2.2.2.2.2 (by change (f cb).card + 2 <= (f ca).card; omega); have := hE_min _ hm.1 hm.2.1; omega
       . exact b3_move1_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd hE_min
           h1' h2' h3' h4' h5' hne_b.1 hca3 hco12_3 hcb_le2 (hco34_ok co (h34p.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)))
           hkai ha_in ha_nb' hnf (by rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact (mem_filter.mp (mem_inter.mp hk).1).2; exact (mem_filter.mp (mem_inter.mp hk).2).2)
           (by rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact (mem_filter.mp (mem_inter.mp hk).2).2; exact (mem_filter.mp (mem_inter.mp hk).1).2) (Or.inr (hcb_g (by omega)))
     by_cases h1f : cb ∉ forb4' a1
     . exact htry_a c1 c2 a1 k0 h12 hne_b.2.1 hne_b.2.2.1 hne_b.2.2.2.1 hne_b.2.2.2.2 (Or.inl ⟨rfl, rfl, rfl⟩) hk0 hk0_a1 h1f
     . by_cases h2f : cb ∉ forb4' a2
       . exact htry_a c2 c1 a2 k0 h12.symm hne_b.2.2.2.1 hne_b.2.2.2.2 hne_b.2.1 hne_b.2.2.1 (Or.inr ⟨rfl, rfl, rfl⟩) hk0 hk0_a2 h2f
       . by_cases hKf : ∃ v ∈ K, cb ∉ forb4' v
         . obtain ⟨v, hvK, hvf⟩ := hKf; obtain ⟨k, hkK, hkv⟩ := hK_other v hvK
           have hvnb : cb ∉ Sch v := fun h => by
             rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
             . exact disjoint_left.mp hdisj13 (mem_inter.mp hvK).1 (mem_filter.mpr ⟨mem_univ _, h⟩)
             . exact disjoint_left.mp hdisj14 (mem_inter.mp hvK).1 (mem_filter.mpr ⟨mem_univ _, h⟩)
           exact b3_move1_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd hE_min
             h12 hne_b.2.1 hne_b.2.2.1 hne_b.2.2.2.1 hne_b.2.2.2.2 hne_b.1 h1_3 h2_3 hcb_le2
             (hco34_ok co (h34p.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))) hkv
             (mem_filter.mp (mem_inter.mp hvK).1).2 hvnb hvf
             (mem_filter.mp (mem_inter.mp hkK).1).2 (mem_filter.mp (mem_inter.mp hkK).2).2 (Or.inl (mem_filter.mp (mem_inter.mp hvK).2).2)
         . push Not at h1f h2f hKf
           have ha_free_co : co ∉ forb4' a1 \/ co ∉ forb4' a2 := by
             by_contra hb; push Not at hb
             rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hO_not_both ⟨h1f, hb.1, h2f, hb.2⟩; exact hO_not_both ⟨hb.1, h1f, hb.2, h2f⟩
           by_cases hco_le2 : (f co).card <= 2
           . rcases ha_free_co with h1o | h2o
             . by_cases hco1 : (f co).card <= 1
               . exfalso; have hm := move1_props hSc hSd (mem_filter.mp (mem_sdiff.mp ha1_mem).1).2 (ha_nb a1 c1 (Or.inl ⟨rfl, rfl⟩)).2 h1o
                 have hlt := hm.2.2.2.2.2 (by change (f co).card + 2 <= (f c1).card; omega); have := hE_min _ hm.1 hm.2.1; omega
               . obtain ⟨g, hg⟩ := card_pos.mp (by have := card_sdiff_add_card_inter (f co) B3; omega : 0 < (f co \ B3).card)
                 exact b3_move1_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd hE_min
                   h12 hne_b.2.2.1 hne_b.2.1 hne_b.2.2.2.2 hne_b.2.2.2.1 hne_b.1.symm h1_3 h2_3 hco_le2 (Or.inl hcb_le2) hk0_a1
                   (mem_filter.mp (mem_sdiff.mp ha1_mem).1).2 (ha_nb a1 c1 (Or.inl ⟨rfl, rfl⟩)).2 h1o
                   (mem_filter.mp (mem_inter.mp hk0).1).2 (mem_filter.mp (mem_inter.mp hk0).2).2 (Or.inr ⟨g, (mem_filter.mp (mem_sdiff.mp hg).1).2, (mem_sdiff.mp hg).2⟩)
             . by_cases hco1 : (f co).card <= 1
               . exfalso; have hm := move1_props hSc hSd (mem_filter.mp (mem_sdiff.mp ha2_mem).1).2 (ha_nb a2 c2 (Or.inr ⟨rfl, rfl⟩)).2 h2o
                 have hlt := hm.2.2.2.2.2 (by change (f co).card + 2 <= (f c2).card; omega); have := hE_min _ hm.1 hm.2.1; omega
               . obtain ⟨g, hg⟩ := card_pos.mp (by have := card_sdiff_add_card_inter (f co) B3; omega : 0 < (f co \ B3).card)
                 exact b3_move1_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd hE_min
                   h12.symm hne_b.2.2.2.2 hne_b.2.2.2.1 hne_b.2.2.1 hne_b.2.1 hne_b.1.symm h2_3 h1_3 hco_le2 (Or.inl hcb_le2) hk0_a2
                   (mem_filter.mp (mem_sdiff.mp ha2_mem).1).2 (ha_nb a2 c2 (Or.inr ⟨rfl, rfl⟩)).2 h2o
                   (mem_filter.mp (mem_inter.mp hk0).2).2 (mem_filter.mp (mem_inter.mp hk0).1).2 (Or.inr ⟨g, (mem_filter.mp (mem_sdiff.mp hg).1).2, (mem_sdiff.mp hg).2⟩)
           . have hco3 : (f co).card = 3 := by have := hld_le3' co; omega
             have hco_nB_ge2 : 2 <= (f co \ B3).card := by have := card_sdiff_add_card_inter (f co) B3; omega
             by_cases hsw1 : co ∉ forb4' a1 /\ ∃ w ∈ f co \ B3, c1 ∉ forb4' w
             . obtain ⟨h1o, w, hw, hwn1⟩ := hsw1
               obtain ⟨g, hg⟩ := card_pos.mp (by rw [card_erase_of_mem hw]; omega : 0 < ((f co \ B3).erase w).card)
               exact b3_swap2_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h12 hne_b.2.2.1 hne_b.2.1 hne_b.2.2.2.2 hne_b.2.2.2.1 hne_b.1.symm
                 h1_3 h2_3 hco3 (Or.inl hcb_le2) (by intro h; subst h; exact (mem_sdiff.mp hw).2 (mem_filter.mp ha1_B31).1) hk0_a1
                 (mem_filter.mp (mem_sdiff.mp ha1_mem).1).2 (ha_nb a1 c1 (Or.inl ⟨rfl, rfl⟩)).2 h1o
                 (mem_filter.mp (mem_sdiff.mp hw).1).2 (fun h => (mem_sdiff.mp hw).2 (h1_B3 w h).1) hwn1 (mem_sdiff.mp hw).2
                 (mem_filter.mp (mem_inter.mp hk0).1).2 (mem_filter.mp (mem_inter.mp hk0).2).2
                 (Or.inr ⟨g, (mem_erase.mp hg).1, (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hg).2).1).2, (mem_sdiff.mp (mem_erase.mp hg).2).2⟩)
             . by_cases hsw2 : co ∉ forb4' a2 /\ ∃ w ∈ f co \ B3, c2 ∉ forb4' w
               . obtain ⟨h2o, w, hw, hwn2⟩ := hsw2
                 obtain ⟨g, hg⟩ := card_pos.mp (by rw [card_erase_of_mem hw]; omega : 0 < ((f co \ B3).erase w).card)
                 exact b3_swap2_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h12.symm hne_b.2.2.2.2 hne_b.2.2.2.1 hne_b.2.2.1 hne_b.2.1 hne_b.1.symm
                   h2_3 h1_3 hco3 (Or.inl hcb_le2) (by intro h; subst h; exact (mem_sdiff.mp hw).2 (mem_filter.mp ha2_B31).1) hk0_a2
                   (mem_filter.mp (mem_sdiff.mp ha2_mem).1).2 (ha_nb a2 c2 (Or.inr ⟨rfl, rfl⟩)).2 h2o
                   (mem_filter.mp (mem_sdiff.mp hw).1).2 (fun h => (mem_sdiff.mp hw).2 (h2_B3 w h).1) hwn2 (mem_sdiff.mp hw).2
                   (mem_filter.mp (mem_inter.mp hk0).2).2 (mem_filter.mp (mem_inter.mp hk0).1).2
                   (Or.inr ⟨g, (mem_erase.mp hg).1, (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hg).2).1).2, (mem_sdiff.mp (mem_erase.mp hg).2).2⟩)
               . by_cases hch : ∃ w ∈ f co \ B3, cb ∉ Sch w /\ cb ∉ forb4' w
                 . obtain ⟨w, hw, hwnb, hwnfb⟩ := hch
                   obtain ⟨g, hg⟩ := card_pos.mp (by rw [card_erase_of_mem hw]; omega : 0 < ((f co \ B3).erase w).card)
                   rcases ha_free_co with h1o | h2o
                   . exact b3_chain2_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd hE_min
                       h12 hne_b.2.1 hne_b.2.2.1 hne_b.2.2.2.1 hne_b.2.2.2.2 hne_b.1 h1_3 h2_3 hco3 hcb_le2
                       (by intro h; subst h; exact (mem_sdiff.mp hw).2 (mem_filter.mp ha1_B31).1) hk0_a1 (mem_erase.mp hg).1
                       (mem_filter.mp (mem_sdiff.mp ha1_mem).1).2 (ha_nb a1 c1 (Or.inl ⟨rfl, rfl⟩)).2 h1o
                       (mem_filter.mp (mem_sdiff.mp hw).1).2 hwnb hwnfb (mem_sdiff.mp hw).2
                       (mem_filter.mp (mem_inter.mp hk0).1).2 (mem_filter.mp (mem_inter.mp hk0).2).2
                       (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hg).2).1).2 (mem_sdiff.mp (mem_erase.mp hg).2).2
                   . exact b3_chain2_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd hE_min
                       h12.symm hne_b.2.2.2.1 hne_b.2.2.2.2 hne_b.2.1 hne_b.2.2.1 hne_b.1 h2_3 h1_3 hco3 hcb_le2
                       (by intro h; subst h; exact (mem_sdiff.mp hw).2 (mem_filter.mp ha2_B31).1) hk0_a2 (mem_erase.mp hg).1
                       (mem_filter.mp (mem_sdiff.mp ha2_mem).1).2 (ha_nb a2 c2 (Or.inr ⟨rfl, rfl⟩)).2 h2o
                       (mem_filter.mp (mem_sdiff.mp hw).1).2 hwnb hwnfb (mem_sdiff.mp hw).2
                       (mem_filter.mp (mem_inter.mp hk0).2).2 (mem_filter.mp (mem_inter.mp hk0).1).2
                       (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hg).2).1).2 (mem_sdiff.mp (mem_erase.mp hg).2).2
                 ·
                   push Not at hch
                   have hex_w3 : ∃ w3 ∈ f co \ B3, cb ∈ forb4' w3 := by
                     by_contra hn; push Not at hn
                     have hsub : f co \ B3 ⊆ f cb := fun w hw => by by_contra hnb; exact hn w hw (hch w hw (fun hm => hnb (mem_filter.mpr ⟨mem_univ w, hm⟩)))
                     have heq : f co \ B3 = f cb := eq_of_subset_of_card_le hsub (by have := card_le_card hsub; omega)
                     have hcbB0 : (f cb ∩ B3).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun z hz =>
                       (mem_sdiff.mp (heq.symm ▸ (mem_inter.mp hz).1)).2 (mem_inter.mp hz).2)
                     have hcoB0 : (f co ∩ B3).card = 0 := by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rwa [← hB3_34_eq]; rwa [hB3_34_eq]
                     have := card_sdiff_add_card_inter (f co) B3; have := card_le_card hsub; omega
                   obtain ⟨w3, hw3, hw3_cb⟩ := hex_w3
                   have hnot_both_free : ¬ (co ∉ forb4' a1 /\ co ∉ forb4' a2) := fun ⟨h1o, h2o⟩ => by
                     have hw3_1 : c1 ∈ forb4' w3 := by by_contra h; exact hsw1 ⟨h1o, w3, hw3, h⟩
                     have hw3_2 : c2 ∈ forb4' w3 := by by_contra h; exact hsw2 ⟨h2o, w3, hw3, h⟩
                     have h3 := card_le_card (insert_subset hw3_1 (insert_subset hw3_2 (singleton_subset_iff.mpr hw3_cb)) : ({c1, c2, cb} : Finset (Fin 4)) ⊆ forb4' w3)
                     rw [card_insert_of_notMem (by simp [h12, hne_b.2.1]), card_pair hne_b.2.2.2.1] at h3
                     have := hforb_le2 w3 (hact_of w3 co (mem_filter.mp (mem_sdiff.mp hw3).1).2).1; omega
                   rcases ha_free_co with h1o | h2o
                   . have h2o' : co ∈ forb4' a2 := by by_contra h; exact hnot_both_free ⟨h1o, h⟩
                     have hw3_1 : c1 ∈ forb4' w3 := by by_contra h; exact hsw1 ⟨h1o, w3, hw3, h⟩
                     have hw3_n2 : c2 ∉ forb4' w3 := fun hw3_2 => by
                       have h3 := card_le_card (insert_subset hw3_1 (insert_subset hw3_2 (singleton_subset_iff.mpr hw3_cb)) : ({c1, c2, cb} : Finset (Fin 4)) ⊆ forb4' w3)
                       rw [card_insert_of_notMem (by simp [h12, hne_b.2.1]), card_pair hne_b.2.2.2.1] at h3
                       have := hforb_le2 w3 (hact_of w3 co (mem_filter.mp (mem_sdiff.mp hw3).1).2).1; omega
                     have hvo : ∃ v ∈ K, co ∉ forb4' v := by
                       rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                       . rcases hK_free_of_a a2 (Or.inr rfl) h2f h2o' with ⟨v, hv, h⟩ | ⟨v, hv, h⟩; exact absurd (hKf v hv) h; exact ⟨v, hv, h⟩
                       . rcases hK_free_of_a a2 (Or.inr rfl) h2o' h2f with ⟨v, hv, h⟩ | ⟨v, hv, h⟩; exact ⟨v, hv, h⟩; exact absurd (hKf v hv) h
                     obtain ⟨v, hvK, hvf⟩ := hvo; obtain ⟨k, hkK, hkv⟩ := hK_other v hvK
                     have hvno : co ∉ Sch v := fun h => by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact disjoint_left.mp hdisj24 (mem_inter.mp hvK).2 (mem_filter.mpr ⟨mem_univ _, h⟩); exact disjoint_left.mp hdisj23 (mem_inter.mp hvK).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
                     exact b3_swap2_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h12.symm hne_b.2.2.2.2 hne_b.2.2.2.1 hne_b.2.2.1 hne_b.2.1 hne_b.1.symm
                       h2_3 h1_3 hco3 (Or.inl hcb_le2) (by intro h; subst h; exact (mem_sdiff.mp hw3).2 (hK_prop v hvK).1) hkv
                       (mem_filter.mp (mem_inter.mp hvK).2).2 hvno hvf
                       (mem_filter.mp (mem_sdiff.mp hw3).1).2 (fun h => (mem_sdiff.mp hw3).2 (h2_B3 w3 h).1) hw3_n2 (mem_sdiff.mp hw3).2
                       (mem_filter.mp (mem_inter.mp hkK).2).2 (mem_filter.mp (mem_inter.mp hkK).1).2 (Or.inl (mem_filter.mp (mem_inter.mp hvK).1).2)
                   . have h1o' : co ∈ forb4' a1 := by by_contra h; exact hnot_both_free ⟨h, h2o⟩
                     have hw3_2 : c2 ∈ forb4' w3 := by by_contra h; exact hsw2 ⟨h2o, w3, hw3, h⟩
                     have hw3_n1 : c1 ∉ forb4' w3 := fun hw3_1 => by
                       have h3 := card_le_card (insert_subset hw3_1 (insert_subset hw3_2 (singleton_subset_iff.mpr hw3_cb)) : ({c1, c2, cb} : Finset (Fin 4)) ⊆ forb4' w3)
                       rw [card_insert_of_notMem (by simp [h12, hne_b.2.1]), card_pair hne_b.2.2.2.1] at h3
                       have := hforb_le2 w3 (hact_of w3 co (mem_filter.mp (mem_sdiff.mp hw3).1).2).1; omega
                     have hvo : ∃ v ∈ K, co ∉ forb4' v := by
                       rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                       . rcases hK_free_of_a a1 (Or.inl rfl) h1f h1o' with ⟨v, hv, h⟩ | ⟨v, hv, h⟩; exact absurd (hKf v hv) h; exact ⟨v, hv, h⟩
                       . rcases hK_free_of_a a1 (Or.inl rfl) h1o' h1f with ⟨v, hv, h⟩ | ⟨v, hv, h⟩; exact ⟨v, hv, h⟩; exact absurd (hKf v hv) h
                     obtain ⟨v, hvK, hvf⟩ := hvo; obtain ⟨k, hkK, hkv⟩ := hK_other v hvK
                     have hvno : co ∉ Sch v := fun h => by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact disjoint_left.mp hdisj14 (mem_inter.mp hvK).1 (mem_filter.mpr ⟨mem_univ _, h⟩); exact disjoint_left.mp hdisj13 (mem_inter.mp hvK).1 (mem_filter.mpr ⟨mem_univ _, h⟩)
                     exact b3_swap2_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h12 hne_b.2.2.1 hne_b.2.1 hne_b.2.2.2.2 hne_b.2.2.2.1 hne_b.1.symm
                       h1_3 h2_3 hco3 (Or.inl hcb_le2) (by intro h; subst h; exact (mem_sdiff.mp hw3).2 (hK_prop v hvK).1) hkv
                       (mem_filter.mp (mem_inter.mp hvK).1).2 hvno hvf
                       (mem_filter.mp (mem_sdiff.mp hw3).1).2 (fun h => (mem_sdiff.mp hw3).2 (h1_B3 w3 h).1) hw3_n1 (mem_sdiff.mp hw3).2
                       (mem_filter.mp (mem_inter.mp hkK).1).2 (mem_filter.mp (mem_inter.mp hkK).2).2 (Or.inl (mem_filter.mp (mem_inter.mp hvK).2).2)
   by_cases h3_le2 : (f c3).card <= 2
   . exact hsub2a c3 c4 (Or.inl ⟨rfl, rfl⟩) h3_le2
   . by_cases h4_le2 : (f c4).card <= 2
     . exact hsub2a c4 c3 (Or.inr ⟨rfl, rfl⟩) h4_le2
     ·
       have h3_3 : (f c3).card = 3 := by have := hld_le3' c3; omega
       have h4_3 : (f c4).card = 3 := by have := hld_le3' c4; omega
       have hld3_all : ∀ d : Fin 4, (univ.filter fun u => d ∈ Sch u).card = 3 := fun d => by
         have : d ∈ ({c1, c2, c3, c4} : Finset (Fin 4)) := huniv4 ▸ mem_univ d
         simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl | rfl <;> assumption
       have h3_nB : 2 <= (f c3 \ B3).card := by have := card_sdiff_add_card_inter (f c3) B3; have := hB3_34_le1.1; omega
       have h4_nB : 2 <= (f c4 \ B3).card := by have := card_sdiff_add_card_inter (f c4) B3; have := hB3_34_le1.2; omega
       have htry_sw : ∀ (ca co12 cb co34 : Fin 4) (h1' : ca ≠ co12) (h2' : ca ≠ cb) (h3' : ca ≠ co34) (h4' : co12 ≠ cb) (h5' : co12 ≠ co34) (h6' : cb ≠ co34),
           (ca = c1 /\ co12 = c2 \/ ca = c2 /\ co12 = c1) -> (cb = c3 /\ co34 = c4 \/ cb = c4 /\ co34 = c3) ->
           ∀ x ∈ f ca, cb ∉ forb4' x -> (∃ k ∈ K, k ≠ x) -> ∀ w ∈ f cb \ B3, ca ∉ forb4' w ->
           ∃ Sch' : Fin 13 -> Finset (Fin 4), (∀ u, (Sch' u).card = rem u) /\ (∀ u, Disjoint (Sch' u) (forb4' u)) /\
             (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) /\ (∃ perm : Equiv.Perm (Fin 4), ∀ (j : Fin 4) (b : ℕ), ((univ.filter fun v : Fin 13 => perm j ∈ Sch' v).filter fun v => 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch' v).card <= b).card <= b) := by
         intro ca co12 cb co34 h1' h2' h3' h4' h5' h6' h12p h34p x hx hxf ⟨k, hkK, hkx⟩ w hw hwf
         have hxB : x ∈ B3 := by rcases h12p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (h1_B3 x (mem_filter.mp hx).2).1; exact (h2_B3 x (mem_filter.mp hx).2).1
         have hxnb : cb ∉ Sch x := fun h => by
           rcases h12p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
           . exact disjoint_left.mp hdisj13 hx (mem_filter.mpr ⟨mem_univ _, h⟩)
           . exact disjoint_left.mp hdisj14 hx (mem_filter.mpr ⟨mem_univ _, h⟩)
           . exact disjoint_left.mp hdisj23 hx (mem_filter.mpr ⟨mem_univ _, h⟩)
           . exact disjoint_left.mp hdisj24 hx (mem_filter.mpr ⟨mem_univ _, h⟩)
         have hcb_nB : 2 <= (f cb \ B3).card := by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
         obtain ⟨g, hg⟩ := card_pos.mp (by rw [card_erase_of_mem hw]; omega : 0 < ((f cb \ B3).erase w).card)
         exact b3_swap2_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h1' h2' h3' h4' h5' h6'
           (hld3_all ca) (hld3_all co12) (hld3_all cb) (hco34_ok co34 (h34p.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)))
           (by intro h; subst h; exact (mem_sdiff.mp hw).2 hxB) hkx (mem_filter.mp hx).2 hxnb hxf
           (mem_filter.mp (mem_sdiff.mp hw).1).2 (fun h => (mem_sdiff.mp hw).2 (by rcases h12p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (h1_B3 w h).1; exact (h2_B3 w h).1)) hwf (mem_sdiff.mp hw).2
           (by rcases h12p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (mem_filter.mp (mem_inter.mp hkK).1).2; exact (mem_filter.mp (mem_inter.mp hkK).2).2)
           (by rcases h12p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (mem_filter.mp (mem_inter.mp hkK).2).2; exact (mem_filter.mp (mem_inter.mp hkK).1).2)
           (Or.inr ⟨g, (mem_erase.mp hg).1, (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hg).2).1).2, (mem_sdiff.mp (mem_erase.mp hg).2).2⟩)
       by_cases hs13 : (∃ x ∈ f c1, c3 ∉ forb4' x) /\ ∃ w ∈ f c3 \ B3, c1 ∉ forb4' w
       . obtain ⟨⟨x, hx, hxf⟩, w, hw, hwf⟩ := hs13
         have hk : ∃ k ∈ K, k ≠ x := by by_cases hK : x ∈ K; exact hK_other x hK; exact ⟨k0, hk0, fun h => hK (h ▸ hk0)⟩
         exact htry_sw c1 c2 c3 c4 h12 h13 h14 h23 h24 h34 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) x hx hxf hk w hw hwf
       . by_cases hs14 : (∃ x ∈ f c1, c4 ∉ forb4' x) /\ ∃ w ∈ f c4 \ B3, c1 ∉ forb4' w
         . obtain ⟨⟨x, hx, hxf⟩, w, hw, hwf⟩ := hs14
           have hk : ∃ k ∈ K, k ≠ x := by by_cases hK : x ∈ K; exact hK_other x hK; exact ⟨k0, hk0, fun h => hK (h ▸ hk0)⟩
           exact htry_sw c1 c2 c4 c3 h12 h14 h13 h24 h23 h34.symm (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) x hx hxf hk w hw hwf
         . by_cases hs23 : (∃ x ∈ f c2, c3 ∉ forb4' x) /\ ∃ w ∈ f c3 \ B3, c2 ∉ forb4' w
           . obtain ⟨⟨x, hx, hxf⟩, w, hw, hwf⟩ := hs23
             have hk : ∃ k ∈ K, k ≠ x := by by_cases hK : x ∈ K; exact hK_other x hK; exact ⟨k0, hk0, fun h => hK (h ▸ hk0)⟩
             exact htry_sw c2 c1 c3 c4 h12.symm h23 h24 h13 h14 h34 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) x hx hxf hk w hw hwf
           . by_cases hs24 : (∃ x ∈ f c2, c4 ∉ forb4' x) /\ ∃ w ∈ f c4 \ B3, c2 ∉ forb4' w
             . obtain ⟨⟨x, hx, hxf⟩, w, hw, hwf⟩ := hs24
               have hk : ∃ k ∈ K, k ≠ x := by by_cases hK : x ∈ K; exact hK_other x hK; exact ⟨k0, hk0, fun h => hK (h ▸ hk0)⟩
               exact htry_sw c2 c1 c4 c3 h12.symm h24 h23 h14 h13 h34.symm (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) x hx hxf hk w hw hwf
             . have hnot_both_S12 : ¬ ((∀ w ∈ f c3 \ B3, w ∈ S12) /\ (∀ w ∈ f c4 \ B3, w ∈ S12)) := fun ⟨h3s, h4s⟩ => by
                 have hdj : Disjoint (f c3 \ B3) (f c4 \ B3) := disjoint_left.mpr fun w hw3 hw4 => by
                   have hwS := h3s w hw3
                   have hr1 := hS12_rem1 c1 c2 h12 w (mem_inter.mp hwS).2 (mem_sdiff.mp hw3).2
                     (mem_inter.mp (mem_inter.mp hwS).1).1 (mem_inter.mp (mem_inter.mp hwS).1).2
                   have h2 := card_le_card (insert_subset (mem_filter.mp (mem_sdiff.mp hw3).1).2
                     (singleton_subset_iff.mpr (mem_filter.mp (mem_sdiff.mp hw4).1).2) : ({c3, c4} : Finset (Fin 4)) ⊆ Sch w)
                   rw [card_pair h34, hSc w] at h2; omega
                 have hle := (card_le_card (union_subset h3s h4s)).trans (hS12_3 c1 c2 h12)
                 rw [card_union_of_disjoint hdj] at hle; omega
               have hall_in_cb_imp : ∀ (cb cc : Fin 4), (cb = c3 /\ cc = c4 \/ cb = c4 /\ cc = c3) ->
                   (∀ x ∈ f c1, cb ∈ forb4' x) -> (∀ x ∈ f c2, cb ∈ forb4' x) -> ∀ w ∈ f cc \ B3, w ∈ S12 := fun cb cc h34p h1b h2b w hw => by
                 have h1_free : ∃ x ∈ f c1, cc ∉ forb4' x := by
                   by_contra hn; push Not at hn
                   have h1a := h1b a1 (mem_sdiff.mp ha1_mem).1; have h1a' := hn a1 (mem_sdiff.mp ha1_mem).1
                   rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                   . rcases hK_free_of_a a1 (Or.inl rfl) h1a h1a' with ⟨v, hv, h⟩ | ⟨v, hv, h⟩; exact h (h1b v (mem_inter.mp hv).1); exact h (hn v (mem_inter.mp hv).1)
                   . rcases hK_free_of_a a1 (Or.inl rfl) h1a' h1a with ⟨v, hv, h⟩ | ⟨v, hv, h⟩; exact h (hn v (mem_inter.mp hv).1); exact h (h1b v (mem_inter.mp hv).1)
                 have h2_free : ∃ x ∈ f c2, cc ∉ forb4' x := by
                   by_contra hn; push Not at hn
                   have h2a := h2b a2 (mem_sdiff.mp ha2_mem).1; have h2a' := hn a2 (mem_sdiff.mp ha2_mem).1
                   rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                   . rcases hK_free_of_a a2 (Or.inr rfl) h2a h2a' with ⟨v, hv, h⟩ | ⟨v, hv, h⟩; exact h (h2b v (mem_inter.mp hv).2); exact h (hn v (mem_inter.mp hv).2)
                   . rcases hK_free_of_a a2 (Or.inr rfl) h2a' h2a with ⟨v, hv, h⟩ | ⟨v, hv, h⟩; exact h (hn v (mem_inter.mp hv).2); exact h (h2b v (mem_inter.mp hv).2)
                 have h1w : c1 ∈ forb4' w := by by_contra h; rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hs14 ⟨h1_free, w, hw, h⟩; exact hs13 ⟨h1_free, w, hw, h⟩
                 have h2w : c2 ∈ forb4' w := by by_contra h; rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hs24 ⟨h2_free, w, hw, h⟩; exact hs23 ⟨h2_free, w, hw, h⟩
                 exact mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff w c1).mp h1w, (hforb_iff w c2).mp h2w⟩, (hact_of w cc (mem_filter.mp (mem_sdiff.mp hw).1).2).1⟩
               have hsolve_S12 : ∀ (cb cc : Fin 4), (cb = c3 /\ cc = c4 \/ cb = c4 /\ cc = c3) -> (∀ w ∈ f cb \ B3, w ∈ S12) ->
                   ∃ Sch' : Fin 13 -> Finset (Fin 4), (∀ u, (Sch' u).card = rem u) /\ (∀ u, Disjoint (Sch' u) (forb4' u)) /\
                     (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) /\ (∃ perm : Equiv.Perm (Fin 4), ∀ (j : Fin 4) (b : ℕ), ((univ.filter fun v : Fin 13 => perm j ∈ Sch' v).filter fun v => 1 + (if v ∈ tight2 then 1 else 0) + (N3 v ∩ S4 (perm j)).card + (if v ∈ A_last then 1 else 0) + (univ.filter fun j' : Fin 4 => j.1 < j'.1 /\ perm j' ∈ Sch' v).card <= b).card <= b) := by
                 intro cb cc h34p hcbS
                 have hex_cc : ∃ w2 ∈ f cc \ B3, c1 ∉ forb4' w2 \/ c2 ∉ forb4' w2 := by
                   by_contra hall; push Not at hall
                   have hccS : ∀ w ∈ f cc \ B3, w ∈ S12 := fun w hw =>
                     mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff w c1).mp (hall w hw).1, (hforb_iff w c2).mp (hall w hw).2⟩,
                       (hact_of w cc (mem_filter.mp (mem_sdiff.mp hw).1).2).1⟩
                   rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnot_both_S12 ⟨hcbS, hccS⟩; exact hnot_both_S12 ⟨hccS, hcbS⟩
                 obtain ⟨w2, hw2, hw2f⟩ := hex_cc
                 have hcb_nB : 2 <= (f cb \ B3).card := by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                 have hcc_nB : 2 <= (f cc \ B3).card := by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                 obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < (f cb \ B3).card)
                 obtain ⟨gb, hgb⟩ := card_pos.mp (by rw [card_erase_of_mem hw1]; omega : 0 < ((f cb \ B3).erase w1).card)
                 obtain ⟨gc, hgc⟩ := card_pos.mp (by rw [card_erase_of_mem hw2]; omega : 0 < ((f cc \ B3).erase w2).card)
                 have hw1S := hcbS w1 hw1; have hw1_act := (mem_inter.mp hw1S).2
                 have hr1 := hS12_rem1 c1 c2 h12 w1 hw1_act (mem_sdiff.mp hw1).2 (mem_inter.mp (mem_inter.mp hw1S).1).1 (mem_inter.mp (mem_inter.mp hw1S).1).2
                 have hbc : cb ≠ cc := by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h34; exact h34.symm
                 have hw1nc : cc ∉ Sch w1 := fun h => by
                   have h2 := card_le_card (insert_subset (mem_filter.mp (mem_sdiff.mp hw1).1).2 (singleton_subset_iff.mpr h) : ({cb, cc} : Finset (Fin 4)) ⊆ Sch w1)
                   rw [card_pair hbc, hSc w1] at h2; omega
                 have hw1nf : cc ∉ forb4' w1 := fun h => by
                   have hcc1 : cc ≠ c1 := by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h14.symm; exact h13.symm
                   have hcc2 : cc ≠ c2 := by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h24.symm; exact h23.symm
                   have h3 := card_le_card (insert_subset ((hforb_iff w1 c1).mpr (mem_inter.mp (mem_inter.mp hw1S).1).1)
                     (insert_subset ((hforb_iff w1 c2).mpr (mem_inter.mp (mem_inter.mp hw1S).1).2) (singleton_subset_iff.mpr h)) : ({c1, c2, cc} : Finset (Fin 4)) ⊆ forb4' w1)
                   rw [card_insert_of_notMem (by simp [h12, hcc1.symm]), card_pair hcc2.symm] at h3; have := hforb_le2 w1 hw1_act; omega
                 have hw12 : w1 ≠ w2 := fun h => hw1nc (h ▸ (mem_filter.mp (mem_sdiff.mp hw2).1).2)
                 rcases hw2f with hw2_1 | hw2_2
                 . have hex1 : ∃ x ∈ f c1, cb ∉ forb4' x := by
                     by_contra hall; push Not at hall
                     have h1a := hall a1 (mem_sdiff.mp ha1_mem).1
                     have h1a' : cc ∈ forb4' a1 := by by_contra h; rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hs14 ⟨⟨a1, (mem_sdiff.mp ha1_mem).1, h⟩, w2, hw2, hw2_1⟩; exact hs13 ⟨⟨a1, (mem_sdiff.mp ha1_mem).1, h⟩, w2, hw2, hw2_1⟩
                     have hK_cc : ∀ v ∈ K, cc ∈ forb4' v := fun v hv => by by_contra h; rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hs14 ⟨⟨v, (mem_inter.mp hv).1, h⟩, w2, hw2, hw2_1⟩; exact hs13 ⟨⟨v, (mem_inter.mp hv).1, h⟩, w2, hw2, hw2_1⟩
                     rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                     . rcases hK_free_of_a a1 (Or.inl rfl) h1a h1a' with ⟨v, hv, h⟩ | ⟨v, hv, h⟩; exact h (hall v (mem_inter.mp hv).1); exact h (hK_cc v hv)
                     . rcases hK_free_of_a a1 (Or.inl rfl) h1a' h1a with ⟨v, hv, h⟩ | ⟨v, hv, h⟩; exact h (hK_cc v hv); exact h (hall v (mem_inter.mp hv).1)
                   obtain ⟨x, hx, hxf⟩ := hex1
                   have hk : ∃ k ∈ K, k ≠ x := by by_cases hK : x ∈ K; exact hK_other x hK; exact ⟨k0, hk0, fun h => hK (h ▸ hk0)⟩
                   obtain ⟨k, hkK, hkx⟩ := hk
                   have hxnb : cb ∉ Sch x := fun h => by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact disjoint_left.mp hdisj13 hx (mem_filter.mpr ⟨mem_univ _, h⟩); exact disjoint_left.mp hdisj14 hx (mem_filter.mpr ⟨mem_univ _, h⟩)
                   have hne_1 : c1 ≠ cb /\ c1 ≠ cc /\ c2 ≠ cb /\ c2 ≠ cc := by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨h13, h14, h23, h24⟩; exact ⟨h14, h13, h24, h23⟩
                   exact b3_cycle3_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h12 hne_1.1 hne_1.2.1 hne_1.2.2.1 hne_1.2.2.2 hbc
                     h1_3 h2_3 (hld3_all cb) (hld3_all cc) (by intro h; subst h; exact (mem_sdiff.mp hw1).2 (h1_B3 x (mem_filter.mp hx).2).1)
                     (by intro h; subst h; exact (mem_sdiff.mp hw2).2 (h1_B3 x (mem_filter.mp hx).2).1) hw12 hkx (mem_erase.mp hgb).1 (mem_erase.mp hgc).1
                     (mem_filter.mp hx).2 hxnb hxf (mem_filter.mp (mem_sdiff.mp hw1).1).2 hw1nc hw1nf
                     (mem_filter.mp (mem_sdiff.mp hw2).1).2 (fun h => (mem_sdiff.mp hw2).2 (h1_B3 w2 h).1) hw2_1 (mem_sdiff.mp hw2).2
                     (mem_filter.mp (mem_inter.mp hkK).1).2 (mem_filter.mp (mem_inter.mp hkK).2).2
                     (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hgb).2).1).2 (mem_sdiff.mp (mem_erase.mp hgb).2).2
                     (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hgc).2).1).2 (mem_sdiff.mp (mem_erase.mp hgc).2).2
                 . have hex2 : ∃ x ∈ f c2, cb ∉ forb4' x := by
                     by_contra hall; push Not at hall
                     have h2a := hall a2 (mem_sdiff.mp ha2_mem).1
                     have h2a' : cc ∈ forb4' a2 := by by_contra h; rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hs24 ⟨⟨a2, (mem_sdiff.mp ha2_mem).1, h⟩, w2, hw2, hw2_2⟩; exact hs23 ⟨⟨a2, (mem_sdiff.mp ha2_mem).1, h⟩, w2, hw2, hw2_2⟩
                     have hK_cc : ∀ v ∈ K, cc ∈ forb4' v := fun v hv => by by_contra h; rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hs24 ⟨⟨v, (mem_inter.mp hv).2, h⟩, w2, hw2, hw2_2⟩; exact hs23 ⟨⟨v, (mem_inter.mp hv).2, h⟩, w2, hw2, hw2_2⟩
                     rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                     . rcases hK_free_of_a a2 (Or.inr rfl) h2a h2a' with ⟨v, hv, h⟩ | ⟨v, hv, h⟩; exact h (hall v (mem_inter.mp hv).2); exact h (hK_cc v hv)
                     . rcases hK_free_of_a a2 (Or.inr rfl) h2a' h2a with ⟨v, hv, h⟩ | ⟨v, hv, h⟩; exact h (hK_cc v hv); exact h (hall v (mem_inter.mp hv).2)
                   obtain ⟨x, hx, hxf⟩ := hex2
                   have hk : ∃ k ∈ K, k ≠ x := by by_cases hK : x ∈ K; exact hK_other x hK; exact ⟨k0, hk0, fun h => hK (h ▸ hk0)⟩
                   obtain ⟨k, hkK, hkx⟩ := hk
                   have hxnb : cb ∉ Sch x := fun h => by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact disjoint_left.mp hdisj23 hx (mem_filter.mpr ⟨mem_univ _, h⟩); exact disjoint_left.mp hdisj24 hx (mem_filter.mpr ⟨mem_univ _, h⟩)
                   have hne_2 : c2 ≠ cb /\ c2 ≠ cc /\ c1 ≠ cb /\ c1 ≠ cc := by rcases h34p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨h23, h24, h13, h14⟩; exact ⟨h24, h23, h14, h13⟩
                   exact b3_cycle3_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h12.symm hne_2.1 hne_2.2.1 hne_2.2.2.1 hne_2.2.2.2 hbc
                     h2_3 h1_3 (hld3_all cb) (hld3_all cc) (by intro h; subst h; exact (mem_sdiff.mp hw1).2 (h2_B3 x (mem_filter.mp hx).2).1)
                     (by intro h; subst h; exact (mem_sdiff.mp hw2).2 (h2_B3 x (mem_filter.mp hx).2).1) hw12 hkx (mem_erase.mp hgb).1 (mem_erase.mp hgc).1
                     (mem_filter.mp hx).2 hxnb hxf (mem_filter.mp (mem_sdiff.mp hw1).1).2 hw1nc hw1nf
                     (mem_filter.mp (mem_sdiff.mp hw2).1).2 (fun h => (mem_sdiff.mp hw2).2 (h2_B3 w2 h).1) hw2_2 (mem_sdiff.mp hw2).2
                     (mem_filter.mp (mem_inter.mp hkK).2).2 (mem_filter.mp (mem_inter.mp hkK).1).2
                     (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hgb).2).1).2 (mem_sdiff.mp (mem_erase.mp hgb).2).2
                     (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hgc).2).1).2 (mem_sdiff.mp (mem_erase.mp hgc).2).2
               by_cases h3S : ∀ w ∈ f c3 \ B3, w ∈ S12
               . exact hsolve_S12 c3 c4 (Or.inl ⟨rfl, rfl⟩) h3S
               . by_cases h4S : ∀ w ∈ f c4 \ B3, w ∈ S12
                 . exact hsolve_S12 c4 c3 (Or.inr ⟨rfl, rfl⟩) h4S
                 . push Not at h3S h4S; obtain ⟨w3, hw3, hw3n⟩ := h3S; obtain ⟨w4, hw4, hw4n⟩ := h4S
                   have hw3f : c1 ∉ forb4' w3 \/ c2 ∉ forb4' w3 := by
                     by_contra h; push Not at h
                     exact hw3n (mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff w3 c1).mp h.1, (hforb_iff w3 c2).mp h.2⟩, (hact_of w3 c3 (mem_filter.mp (mem_sdiff.mp hw3).1).2).1⟩)
                   have hw4f : c1 ∉ forb4' w4 \/ c2 ∉ forb4' w4 := by
                     by_contra h; push Not at h
                     exact hw4n (mem_inter.mpr ⟨mem_inter.mpr ⟨(hforb_iff w4 c1).mp h.1, (hforb_iff w4 c2).mp h.2⟩, (hact_of w4 c4 (mem_filter.mp (mem_sdiff.mp hw4).1).2).1⟩)
                   obtain ⟨g3, hg3⟩ := card_pos.mp (by rw [card_erase_of_mem hw3]; omega : 0 < ((f c3 \ B3).erase w3).card)
                   obtain ⟨g4, hg4⟩ := card_pos.mp (by rw [card_erase_of_mem hw4]; omega : 0 < ((f c4 \ B3).erase w4).card)
                   rcases hw3f with hw3_1 | hw3_2
                   . have h13_all : ∀ x ∈ f c1, c3 ∈ forb4' x := fun x hx => by by_contra h; exact hs13 ⟨⟨x, hx, h⟩, w3, hw3, hw3_1⟩
                     have h23nf : c3 ∉ forb4' a2 := fun h23f => by
                       have h23_all : ∀ x ∈ f c2, c3 ∈ forb4' x := fun x hx => by
                         by_cases hK : x ∈ K; exact h13_all x (mem_inter.mp hK).1
                         have heq : x = a2 := mem_singleton.mp (ha2_eq ▸ mem_sdiff.mpr ⟨hx, fun h1 => hK (mem_inter.mpr ⟨h1, hx⟩)⟩)
                         exact heq ▸ h23f
                       exact hw4n (hall_in_cb_imp c3 c4 (Or.inl ⟨rfl, rfl⟩) h13_all h23_all w4 hw4)
                     rcases hw4f with hw4_1 | hw4_2
                     . exfalso
                       have h14_all : ∀ x ∈ f c1, c4 ∈ forb4' x := fun x hx => by by_contra h; exact hs14 ⟨⟨x, hx, h⟩, w4, hw4, hw4_1⟩
                       rcases hK_free_of_a a1 (Or.inl rfl) (h13_all a1 (mem_sdiff.mp ha1_mem).1) (h14_all a1 (mem_sdiff.mp ha1_mem).1) with ⟨v, hv, h⟩ | ⟨v, hv, h⟩
                       . exact h (h13_all v (mem_inter.mp hv).1)
                       . exact h (h14_all v (mem_inter.mp hv).1)
                     . have h24_all : ∀ x ∈ f c2, c4 ∈ forb4' x := fun x hx => by by_contra h; exact hs24 ⟨⟨x, hx, h⟩, w4, hw4, hw4_2⟩
                       have h14nf : c4 ∉ forb4' a1 := fun h14f => by
                         rcases hK_free_of_a a1 (Or.inl rfl) (h13_all a1 (mem_sdiff.mp ha1_mem).1) h14f with ⟨v, hv, h⟩ | ⟨v, hv, h⟩
                         . exact h (h13_all v (mem_inter.mp hv).1)
                         . exact h (h24_all v (mem_inter.mp hv).2)
                       have hw4_1 : c1 ∈ forb4' w4 := by by_contra h; exact hs14 ⟨⟨a1, (mem_sdiff.mp ha1_mem).1, h14nf⟩, w4, hw4, h⟩
                       exact b3_cycle4_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h12 h13 h14 h23 h24 h34 hld3_all
                         ha12 (by intro h; subst h; exact (mem_sdiff.mp hw4).2 (mem_filter.mp ha1_B31).1) (by intro h; subst h; exact (mem_sdiff.mp hw3).2 (mem_filter.mp ha1_B31).1)
                         (by intro h; subst h; exact (mem_sdiff.mp hw3).2 (mem_filter.mp ha2_B31).1) (by intro h; subst h; exact (mem_sdiff.mp hw4).2 (mem_filter.mp ha2_B31).1)
                         (by intro h; subst h; exact hw3_1 hw4_1) (mem_erase.mp hg3).1 (mem_erase.mp hg4).1
                         (mem_filter.mp (mem_sdiff.mp ha1_mem).1).2 (fun h => disjoint_left.mp hdisj14 (mem_sdiff.mp ha1_mem).1 (mem_filter.mpr ⟨mem_univ _, h⟩)) h14nf
                         (mem_filter.mp (mem_sdiff.mp hw4).1).2 (fun h => (mem_sdiff.mp hw4).2 (h2_B3 w4 h).1) hw4_2 (mem_sdiff.mp hw4).2
                         (mem_filter.mp (mem_sdiff.mp ha2_mem).1).2 (fun h => disjoint_left.mp hdisj23 (mem_sdiff.mp ha2_mem).1 (mem_filter.mpr ⟨mem_univ _, h⟩)) h23nf
                         (mem_filter.mp (mem_sdiff.mp hw3).1).2 (fun h => (mem_sdiff.mp hw3).2 (h1_B3 w3 h).1) hw3_1 (mem_sdiff.mp hw3).2
                         (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hg3).2).1).2 (mem_sdiff.mp (mem_erase.mp hg3).2).2
                         (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hg4).2).1).2 (mem_sdiff.mp (mem_erase.mp hg4).2).2
                   . have h23_all : ∀ x ∈ f c2, c3 ∈ forb4' x := fun x hx => by by_contra h; exact hs23 ⟨⟨x, hx, h⟩, w3, hw3, hw3_2⟩
                     have h13nf : c3 ∉ forb4' a1 := fun h13f => by
                       have h13_all : ∀ x ∈ f c1, c3 ∈ forb4' x := fun x hx => by
                         by_cases hK : x ∈ K; exact h23_all x (mem_inter.mp hK).2
                         have heq : x = a1 := mem_singleton.mp (ha1_eq ▸ mem_sdiff.mpr ⟨hx, fun h2 => hK (mem_inter.mpr ⟨hx, h2⟩)⟩)
                         exact heq ▸ h13f
                       exact hw4n (hall_in_cb_imp c3 c4 (Or.inl ⟨rfl, rfl⟩) h13_all h23_all w4 hw4)
                     rcases hw4f with hw4_1 | hw4_2
                     . have h14_all : ∀ x ∈ f c1, c4 ∈ forb4' x := fun x hx => by by_contra h; exact hs14 ⟨⟨x, hx, h⟩, w4, hw4, hw4_1⟩
                       have h24nf : c4 ∉ forb4' a2 := fun h24f => by
                         rcases hK_free_of_a a2 (Or.inr rfl) (h23_all a2 (mem_sdiff.mp ha2_mem).1) h24f with ⟨v, hv, h⟩ | ⟨v, hv, h⟩
                         . exact h (h23_all v (mem_inter.mp hv).2)
                         . exact h (h14_all v (mem_inter.mp hv).1)
                       have hw4_2 : c2 ∈ forb4' w4 := by by_contra h; exact hs24 ⟨⟨a2, (mem_sdiff.mp ha2_mem).1, h24nf⟩, w4, hw4, h⟩
                       exact b3_cycle4_ok hact_part hOA_t2 hVstar_N3 hB3_iff hSch_act hSc hSd h12.symm h23 h24 h13 h14 h34 hld3_all
                         ha12.symm (by intro h; subst h; exact (mem_sdiff.mp hw4).2 (mem_filter.mp ha2_B31).1) (by intro h; subst h; exact (mem_sdiff.mp hw3).2 (mem_filter.mp ha2_B31).1)
                         (by intro h; subst h; exact (mem_sdiff.mp hw3).2 (mem_filter.mp ha1_B31).1) (by intro h; subst h; exact (mem_sdiff.mp hw4).2 (mem_filter.mp ha1_B31).1)
                         (by intro h; subst h; exact hw3_2 hw4_2) (mem_erase.mp hg3).1 (mem_erase.mp hg4).1
                         (mem_filter.mp (mem_sdiff.mp ha2_mem).1).2 (fun h => disjoint_left.mp hdisj24 (mem_sdiff.mp ha2_mem).1 (mem_filter.mpr ⟨mem_univ _, h⟩)) h24nf
                         (mem_filter.mp (mem_sdiff.mp hw4).1).2 (fun h => (mem_sdiff.mp hw4).2 (h1_B3 w4 h).1) hw4_1 (mem_sdiff.mp hw4).2
                         (mem_filter.mp (mem_sdiff.mp ha1_mem).1).2 (fun h => disjoint_left.mp hdisj13 (mem_sdiff.mp ha1_mem).1 (mem_filter.mpr ⟨mem_univ _, h⟩)) h13nf
                         (mem_filter.mp (mem_sdiff.mp hw3).1).2 (fun h => (mem_sdiff.mp hw3).2 (h2_B3 w3 h).1) hw3_2 (mem_sdiff.mp hw3).2
                         (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hg3).2).1).2 (mem_sdiff.mp (mem_erase.mp hg3).2).2
                         (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hg4).2).1).2 (mem_sdiff.mp (mem_erase.mp hg4).2).2
                     . exfalso
                       have h24_all : ∀ x ∈ f c2, c4 ∈ forb4' x := fun x hx => by by_contra h; exact hs24 ⟨⟨x, hx, h⟩, w4, hw4, hw4_2⟩
                       rcases hK_free_of_a a2 (Or.inr rfl) (h23_all a2 (mem_sdiff.mp ha2_mem).1) (h24_all a2 (mem_sdiff.mp ha2_mem).1) with ⟨v, hv, h⟩ | ⟨v, hv, h⟩
                       . exact h (h23_all v (mem_inter.mp hv).2)
                       . exact h (h24_all v (mem_inter.mp hv).2)
lemma chain2_energy_lt {rem : Fin 13 -> ℕ} {forb : Fin 13 -> Finset (Fin 4)}
   {Sch : Fin 13 -> Finset (Fin 4)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb v))
   {v1 v2 : Fin 13} (hv12 : v1 ≠ v2) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
   (h1a : a ∈ Sch v1) (h1nb : b ∉ Sch v1) (h1nfb : b ∉ forb v1)
   (h2b : b ∈ Sch v2) (h2nc : c ∉ Sch v2) (h2nfc : c ∉ forb v2)
   (hgap : (univ.filter fun u => c ∈ Sch u).card + 2 <= (univ.filter fun u => a ∈ Sch u).card) :
   let Sch1 := update Sch v1 (insert b ((Sch v1).erase a))
   let Sch' := update Sch1 v2 (insert c ((Sch1 v2).erase b))
   (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) < (∑ c : Fin 4, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) := by
 intro Sch1 Sch'
 have hc2 := chain2_props hSc hSd hv12 hab hac hbc h1a h1nb h1nfb h2b h2nc h2nfc
 let ld := fun d : Fin 4 => (univ.filter fun u => d ∈ Sch u).card
 have hsp : ∀ g : Fin 4 -> ℕ, ∑ d : Fin 4, g d = g a + g c + ∑ d ∈ (univ.erase a).erase c, g d := fun g => by
   rw [← add_sum_erase univ g (mem_univ a),
     ← add_sum_erase (univ.erase a) g (mem_erase.mpr ⟨hac.symm, mem_univ c⟩), add_assoc]
 have hsame : ∑ d ∈ (univ.erase a).erase c, (univ.filter fun u => d ∈ Sch' u).card ^ 2 =
     ∑ d ∈ (univ.erase a).erase c, ld d ^ 2 := sum_congr rfl fun d hd => by
   have hdc := (mem_erase.mp hd).1; have hda := (mem_erase.mp (mem_erase.mp hd).2).1
   rw [hc2.2.2.2.1 d, if_neg hda, if_neg hdc]
 have ha' := hc2.2.2.2.1 a; rw [if_pos rfl] at ha'
 have hc' := hc2.2.2.2.1 c; rw [if_neg hac.symm, if_pos rfl] at hc'
 
 rw [hsp (fun d => (univ.filter fun u => d ∈ Sch' u).card ^ 2), hsp (fun d => ld d ^ 2), hsame, ha', hc']
 change ld c + 2 <= ld a at hgap
 have h1 : ld a = (ld a - 1) + 1 := by omega
 nlinarith

end E19H2K6Lib

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

open Finset E19H2K6Lib

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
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
  L3.card = 12 →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  (∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) →
  (∀ s0 ∈ L3, ∃ t ∈ L3, Disjoint t s0) →
  (∃ (v0 : Fin 13) (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)) (c0 : Fin 5),
    (L3.filter fun b => v0 ∈ b).card = 5 ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧ (∀ c, ∀ v ∈ S c, ∃ A, c3 A = c ∧ v ∈ A.1) ∧
    v0 ∉ S 5 ∧ (S ⟨c0.1, by omega⟩).card = 9 ∧ (S 5).card = 3 ∧
    (∀ c : Fin 5, c ≠ c0 → (S ⟨c.1, by omega⟩).card ≤ 6) ∧
    ∀ A : ↑L3, c3 A = ⟨c0.1, by omega⟩ → v0 ∉ A.1 → (A.1 ∩ S 5).Nonempty) →
  (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card = 9 →
  False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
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
  L3.card = 12 →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  (∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) →
  (∀ s0 ∈ L3, ∃ t ∈ L3, Disjoint t s0) →
  (∃ (v0 : Fin 13) (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)) (c0 : Fin 5),
    (L3.filter fun b => v0 ∈ b).card = 5 ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧ (∀ c, ∀ v ∈ S c, ∃ A, c3 A = c ∧ v ∈ A.1) ∧
    v0 ∉ S 5 ∧ (S ⟨c0.1, by omega⟩).card = 9 ∧ (S 5).card = 3 ∧
    (∀ c : Fin 5, c ≠ c0 → (S ⟨c.1, by omega⟩).card ≤ 6) ∧
    ∀ A : ↑L3, c3 A = ⟨c0.1, by omega⟩ → v0 ∉ A.1 → (A.1 ∩ S 5).Nonempty) →
  (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card ≤ 8 →
  False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hb3 hMcore hL12 hv5 hd5 hnoK7 hno3s hcol
  obtain ⟨v0, c3, S, c0, hv0_5, hrest⟩ := hcol
  have hcard3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have h1' := (mem_filter.mp hb).2; have h2' := hb3 b (mem_filter.mp hb).1; omega
  have hlin3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hne =>
    hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  have hstar_equiv := (L3.filter fun b => v0 ∈ b).equivFinOfCardEq hv0_5
  let sOf : Fin 5 → Finset (Fin 13) := fun i => (hstar_equiv.symm i).1
  have hsOf_mem : ∀ i, sOf i ∈ L3 := fun i => (mem_filter.mp (hstar_equiv.symm i).2).1
  have hsOf_v0 : ∀ i, v0 ∈ sOf i := fun i => (mem_filter.mp (hstar_equiv.symm i).2).2
  have hsOf_inj : Function.Injective sOf := fun i j h => hstar_equiv.symm.injective (Subtype.ext h)
  have hStar_eq : L3.filter (fun b => v0 ∈ b) = Finset.univ.image sOf := by
    ext b; simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hb; exact ⟨hstar_equiv ⟨b, hb⟩, congrArg Subtype.val (hstar_equiv.symm_apply_apply ⟨b, hb⟩)⟩
    · rintro ⟨i, rfl⟩; exact mem_filter.mpr ⟨hsOf_mem i, hsOf_v0 i⟩
  have hact_le9 : (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).card ≤ 9 :=
    (card_act_le_9_and_sum_raw_le L3 hcard3 hlin3 hL12 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hd5).2.1
  by_cases h9 : (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).card = 9
  · exact h1 L hsize hlin hcov hb3 hMcore hL12 hv5 hd5 hnoK7 hno3s ⟨v0, c3, S, c0, hv0_5, hrest⟩ h9
  · exact h2 L hsize hlin hcov hb3 hMcore hL12 hv5 hd5 hnoK7 hno3s ⟨v0, c3, S, c0, hv0_5, hrest⟩ (by omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
