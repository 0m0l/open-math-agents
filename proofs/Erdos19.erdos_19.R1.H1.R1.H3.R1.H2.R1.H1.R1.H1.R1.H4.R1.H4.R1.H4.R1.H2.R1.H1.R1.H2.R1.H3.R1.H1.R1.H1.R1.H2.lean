import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Proof of Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2. -/

namespace E19H1BalK6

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


lemma move1_props {rem : Fin 13 -> ℕ} {forb : Fin 13 -> Finset (Fin 5)}
   {Sch : Fin 13 -> Finset (Fin 5)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb v))
   {v : Fin 13} {a b : Fin 5} (hva : a ∈ Sch v) (hvb : b ∉ Sch v) (hnfb : b ∉ forb v) :
   let Sch' := update Sch v (insert b ((Sch v).erase a))
   (∀ u, (Sch' u).card = rem u) /\
   (∀ u, Disjoint (Sch' u) (forb u)) /\
   (∀ c : Fin 5, univ.filter (fun u => c ∈ Sch' u) =
     if c = a then (univ.filter fun u => a ∈ Sch u).erase v
     else if c = b then insert v (univ.filter fun u => b ∈ Sch u)
     else univ.filter fun u => c ∈ Sch u) /\
   (∀ c : Fin 5, (univ.filter fun u => c ∈ Sch' u).card =
     if c = a then (univ.filter fun u => a ∈ Sch u).card - 1
     else if c = b then (univ.filter fun u => b ∈ Sch u).card + 1
     else (univ.filter fun u => c ∈ Sch u).card) /\
   (((univ.filter fun u => b ∈ Sch u).card + 1 = (univ.filter fun u => a ∈ Sch u).card ->
     (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2))) /\
   (((univ.filter fun u => b ∈ Sch u).card + 2 <= (univ.filter fun u => a ∈ Sch u).card ->
     (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) < (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2))) := by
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
 have hf' : ∀ c : Fin 5, univ.filter (fun u => c ∈ Sch' u) =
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
 have hld' : ∀ c : Fin 5, (univ.filter fun u => c ∈ Sch' u).card =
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
 let ld := fun c : Fin 5 => (univ.filter fun u => c ∈ Sch u).card
 have hsp : ∀ g : Fin 5 -> ℕ, ∑ c : Fin 5, g c = g a + g b + ∑ c ∈ (univ.erase a).erase b, g c := fun g => by
   rw [← add_sum_erase univ g (mem_univ a),
     ← add_sum_erase (univ.erase a) g (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), add_assoc]
 have hsame : ∑ c ∈ (univ.erase a).erase b, (univ.filter fun u => c ∈ Sch' u).card ^ 2 =
     ∑ c ∈ (univ.erase a).erase b, ld c ^ 2 := sum_congr rfl fun c hc => by
   have hcb := (mem_erase.mp hc).1; have hca := (mem_erase.mp (mem_erase.mp hc).2).1
   rw [hld' c, if_neg hca, if_neg hcb]
 have ha' := hld' a; rw [if_pos rfl] at ha'
 have hb' := hld' b; rw [if_neg hab.symm, if_pos rfl] at hb'
 have hE_rel : (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) + ld a ^ 2 + ld b ^ 2 = (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) + (ld a - 1) ^ 2 + (ld b + 1) ^ 2 := by
   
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


structure Bal6Ctx where
  L : Finset (Finset (Fin 13))
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hb3 : ∀ b ∈ L, b.card ≤ 3
  hL12 : (L.filter fun b => 3 ≤ b.card).card = 12
  hd5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5
  v0 : Fin 13
  c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6
  hc3_prop : ∀ A B : ↑(L.filter fun b => 3 ≤ b.card),
    A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  sOf : Fin 5 → Finset (Fin 13)
  bOf : Fin 5 → Finset (Fin 13)
  b5a : Finset (Fin 13)
  b5b : Finset (Fin 13)
  hsOf_mem : ∀ c : Fin 5, sOf c ∈ L.filter fun b => 3 ≤ b.card
  hbOf_mem : ∀ c : Fin 5, bOf c ∈ L.filter fun b => 3 ≤ b.card
  hb5a_mem : b5a ∈ L.filter fun b => 3 ≤ b.card
  hb5b_mem : b5b ∈ L.filter fun b => 3 ≤ b.card
  hsOf_v0 : ∀ c : Fin 5, v0 ∈ sOf c
  hbOf_nv0 : ∀ c : Fin 5, v0 ∉ bOf c
  hb5a_nv0 : v0 ∉ b5a
  hb5b_nv0 : v0 ∉ b5b
  hsOf_col : ∀ c : Fin 5, c3 ⟨sOf c, hsOf_mem c⟩ = c.castSucc
  hbOf_col : ∀ c : Fin 5, c3 ⟨bOf c, hbOf_mem c⟩ = c.castSucc
  hb5a_col : c3 ⟨b5a, hb5a_mem⟩ = 5
  hb5b_col : c3 ⟨b5b, hb5b_mem⟩ = 5
  hb5_ne : b5a ≠ b5b
  hL3_eq : ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
    (∃ c : Fin 5, b = sOf c ∨ b = bOf c) ∨ b = b5a ∨ b = b5b


namespace Bal6Ctx

abbrev L3 (ctx : Bal6Ctx) : Finset (Finset (Fin 13)) := ctx.L.filter fun b => 3 ≤ b.card


def d3 (ctx : Bal6Ctx) (v : Fin 13) : ℕ := (ctx.L3.filter fun b => v ∈ b).card


def U (ctx : Bal6Ctx) : Fin 6 → Finset (Fin 13) :=
  Fin.lastCases (ctx.b5a ∪ ctx.b5b) (fun c => ctx.sOf c ∪ ctx.bOf c)


def U5 (ctx : Bal6Ctx) (c : Fin 5) : Finset (Fin 13) := ctx.sOf c ∪ ctx.bOf c


def Ulast (ctx : Bal6Ctx) : Finset (Fin 13) := ctx.b5a ∪ ctx.b5b


def Vstar (ctx : Bal6Ctx) : Finset (Fin 13) := univ.biUnion fun c : Fin 5 => (ctx.sOf c).erase ctx.v0


def Out (ctx : Bal6Ctx) : Finset (Fin 13) := (univ.erase ctx.v0) \ ctx.Vstar


def W5 (ctx : Bal6Ctx) : Finset (Fin 13) := univ \ ctx.Ulast


def W5' (ctx : Bal6Ctx) : Finset (Fin 13) := ctx.W5.erase ctx.v0


def Act (ctx : Bal6Ctx) : Finset (Fin 13) := univ.filter fun v => ctx.d3 v ≤ 2


def A5 (ctx : Bal6Ctx) : Finset (Fin 13) := ctx.Act ∩ ctx.W5'


def Z (ctx : Bal6Ctx) : Finset (Fin 13) := ctx.W5'.filter fun v => ctx.d3 v ≤ 1


def K5 (ctx : Bal6Ctx) : Finset (Finset (Fin 13)) :=
  (ctx.L.filter fun e => e.card = 2).filter fun e => e ⊆ ctx.W5


def N3 (ctx : Bal6Ctx) (v : Fin 13) : Finset (Fin 13) :=
  univ.filter fun w => w ≠ v ∧ ∃ b ∈ ctx.L3, v ∈ b ∧ w ∈ b


lemma card3 (ctx : Bal6Ctx) {b : Finset (Fin 13)} (hb : b ∈ ctx.L3) : b.card = 3 := by
  have h1 := (mem_filter.mp hb).2
  have h2 := ctx.hb3 b (mem_filter.mp hb).1
  omega


lemma hlin3 (ctx : Bal6Ctx) {a b : Finset (Fin 13)} (ha : a ∈ ctx.L3) (hb : b ∈ ctx.L3)
    (hne : a ≠ b) : (a ∩ b).card ≤ 1 :=
  ctx.hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne


lemma disj_sOf_bOf (ctx : Bal6Ctx) (c : Fin 5) : Disjoint (ctx.sOf c) (ctx.bOf c) := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra hne
  have hne' : (ctx.sOf c ∩ ctx.bOf c).Nonempty := nonempty_iff_ne_empty.mpr hne
  have hneq : (⟨ctx.sOf c, ctx.hsOf_mem c⟩ : ↑ctx.L3) ≠ ⟨ctx.bOf c, ctx.hbOf_mem c⟩ := by
    intro h
    have : ctx.sOf c = ctx.bOf c := congrArg Subtype.val h
    exact ctx.hbOf_nv0 c (this ▸ ctx.hsOf_v0 c)
  have hc := ctx.hc3_prop ⟨ctx.sOf c, ctx.hsOf_mem c⟩ ⟨ctx.bOf c, ctx.hbOf_mem c⟩ hneq hne'
  rw [ctx.hsOf_col c, ctx.hbOf_col c] at hc
  exact hc rfl


lemma disj_b5 (ctx : Bal6Ctx) : Disjoint ctx.b5a ctx.b5b := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra hne
  have hne' : (ctx.b5a ∩ ctx.b5b).Nonempty := nonempty_iff_ne_empty.mpr hne
  have hneq : (⟨ctx.b5a, ctx.hb5a_mem⟩ : ↑ctx.L3) ≠ ⟨ctx.b5b, ctx.hb5b_mem⟩ := by
    intro h; exact ctx.hb5_ne (congrArg Subtype.val h)
  have hc := ctx.hc3_prop ⟨ctx.b5a, ctx.hb5a_mem⟩ ⟨ctx.b5b, ctx.hb5b_mem⟩ hneq hne'
  rw [ctx.hb5a_col, ctx.hb5b_col] at hc
  exact hc rfl


lemma sOf_inj (ctx : Bal6Ctx) : Injective ctx.sOf := by
  intro c1 c2 h
  have hsub : (⟨ctx.sOf c1, ctx.hsOf_mem c1⟩ : ↑(ctx.L.filter fun b => 3 ≤ b.card)) =
      ⟨ctx.sOf c2, ctx.hsOf_mem c2⟩ := Subtype.ext h
  have h1 := ctx.hsOf_col c1
  rw [hsub, ctx.hsOf_col c2] at h1
  exact Fin.castSucc_injective 5 h1.symm


lemma bOf_inj (ctx : Bal6Ctx) : Injective ctx.bOf := by
  intro c1 c2 h
  have hsub : (⟨ctx.bOf c1, ctx.hbOf_mem c1⟩ : ↑(ctx.L.filter fun b => 3 ≤ b.card)) =
      ⟨ctx.bOf c2, ctx.hbOf_mem c2⟩ := Subtype.ext h
  have h1 := ctx.hbOf_col c1
  rw [hsub, ctx.hbOf_col c2] at h1
  exact Fin.castSucc_injective 5 h1.symm


lemma card_U5 (ctx : Bal6Ctx) (c : Fin 5) : (ctx.U5 c).card = 6 := by
  rw [U5, card_union_of_disjoint (ctx.disj_sOf_bOf c),
    ctx.card3 (ctx.hsOf_mem c), ctx.card3 (ctx.hbOf_mem c)]


lemma card_Ulast (ctx : Bal6Ctx) : ctx.Ulast.card = 6 := by
  rw [Ulast, card_union_of_disjoint ctx.disj_b5,
    ctx.card3 ctx.hb5a_mem, ctx.card3 ctx.hb5b_mem]


lemma v0_notMem_Ulast (ctx : Bal6Ctx) : ctx.v0 ∉ ctx.Ulast := by
  simp [Ulast, ctx.hb5a_nv0, ctx.hb5b_nv0]


lemma v0_mem_U5 (ctx : Bal6Ctx) (c : Fin 5) : ctx.v0 ∈ ctx.U5 c :=
  mem_union_left _ (ctx.hsOf_v0 c)


lemma v0_mem_W5 (ctx : Bal6Ctx) : ctx.v0 ∈ ctx.W5 :=
  mem_sdiff.mpr ⟨mem_univ _, ctx.v0_notMem_Ulast⟩


lemma card_W5 (ctx : Bal6Ctx) : ctx.W5.card = 7 := by
  have h := card_sdiff_add_card_eq_card (subset_univ ctx.Ulast)
  rw [card_univ, Fintype.card_fin, ctx.card_Ulast] at h
  change (univ \ ctx.Ulast).card = 7; omega


lemma card_W5' (ctx : Bal6Ctx) : ctx.W5'.card = 6 := by
  rw [W5', card_erase_of_mem ctx.v0_mem_W5, ctx.card_W5]


lemma star_disj (ctx : Bal6Ctx) {c1 c2 : Fin 5} (hne : c1 ≠ c2) :
    Disjoint ((ctx.sOf c1).erase ctx.v0) ((ctx.sOf c2).erase ctx.v0) := by
  rw [disjoint_left]
  intro x h1 h2
  have hxne : x ≠ ctx.v0 := (mem_erase.mp h1).1
  have hsub : ({ctx.v0, x} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.sOf c2 :=
    insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 c1, ctx.hsOf_v0 c2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
  have hle := (card_le_card hsub).trans
    (ctx.hlin3 (ctx.hsOf_mem c1) (ctx.hsOf_mem c2) (fun h => hne (ctx.sOf_inj h)))
  rw [card_pair hxne.symm] at hle; omega


lemma card_Vstar (ctx : Bal6Ctx) : ctx.Vstar.card = 10 := by
  rw [Vstar, card_biUnion (fun c1 _ c2 _ hne => ctx.star_disj hne)]
  have h2 : ∀ c ∈ (univ : Finset (Fin 5)), ((ctx.sOf c).erase ctx.v0).card = 2 := fun c _ => by
    rw [card_erase_of_mem (ctx.hsOf_v0 c), ctx.card3 (ctx.hsOf_mem c)]
  rw [sum_congr rfl h2, sum_const, card_univ, Fintype.card_fin]; rfl


lemma v0_notMem_Vstar (ctx : Bal6Ctx) : ctx.v0 ∉ ctx.Vstar := by
  simp [Vstar]


lemma Vstar_sub_erase_v0 (ctx : Bal6Ctx) : ctx.Vstar ⊆ univ.erase ctx.v0 := by
  intro x hx
  exact mem_erase.mpr ⟨fun h => ctx.v0_notMem_Vstar (h ▸ hx), mem_univ x⟩


lemma card_Out (ctx : Bal6Ctx) : ctx.Out.card = 2 := by
  have h := card_sdiff_add_card_eq_card ctx.Vstar_sub_erase_v0
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, ctx.card_Vstar] at h
  change ((univ.erase ctx.v0) \ ctx.Vstar).card = 2; omega


lemma star_filter_eq (ctx : Bal6Ctx) :
    ctx.L3.filter (fun b => ctx.v0 ∈ b) = univ.image ctx.sOf := by
  ext b
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hbL, hv0b⟩
    rcases ctx.hL3_eq b hbL with ⟨c, rfl | rfl⟩ | rfl | rfl
    · exact ⟨c, mem_univ _, rfl⟩
    · exact absurd hv0b (ctx.hbOf_nv0 c)
    · exact absurd hv0b ctx.hb5a_nv0
    · exact absurd hv0b ctx.hb5b_nv0
  · rintro ⟨c, _, rfl⟩
    exact ⟨ctx.hsOf_mem c, ctx.hsOf_v0 c⟩


lemma d3_v0 (ctx : Bal6Ctx) : ctx.d3 ctx.v0 = 5 := by
  rw [d3, ctx.star_filter_eq, card_image_of_injective _ ctx.sOf_inj, card_univ, Fintype.card_fin]


lemma v0_notMem_Act (ctx : Bal6Ctx) : ctx.v0 ∉ ctx.Act := by
  simp [Act, ctx.d3_v0]


lemma v0_notMem_A5 (ctx : Bal6Ctx) : ctx.v0 ∉ ctx.A5 := fun h =>
  ctx.v0_notMem_Act (mem_inter.mp h).1


lemma v0_notMem_Z (ctx : Bal6Ctx) : ctx.v0 ∉ ctx.Z := by
  simp [Z, W5']


lemma Z_sub_A5 (ctx : Bal6Ctx) : ctx.Z ⊆ ctx.A5 := by
  intro v hv
  rcases mem_filter.mp hv with ⟨hvW, hd⟩
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, hvW⟩


lemma d3_ge_1_of_Vstar (ctx : Bal6Ctx) {v : Fin 13} (hv : v ∈ ctx.Vstar) : 1 ≤ ctx.d3 v := by
  obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hv
  exact card_pos.mpr ⟨ctx.sOf c, mem_filter.mpr ⟨ctx.hsOf_mem c, (mem_erase.mp hvc).2⟩⟩


lemma d3_ge_2_of_Vstar_Ulast (ctx : Bal6Ctx) {v : Fin 13}
    (hv : v ∈ ctx.Vstar) (hvu : v ∈ ctx.Ulast) : 2 ≤ ctx.d3 v := by
  obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hv
  have h1 : ctx.sOf c ∈ ctx.L3.filter fun b => v ∈ b :=
    mem_filter.mpr ⟨ctx.hsOf_mem c, (mem_erase.mp hvc).2⟩
  rcases mem_union.mp hvu with hba | hbb
  · have h2 : ctx.b5a ∈ ctx.L3.filter fun b => v ∈ b :=
      mem_filter.mpr ⟨ctx.hb5a_mem, hba⟩
    have hne : ctx.sOf c ≠ ctx.b5a := fun h => ctx.hb5a_nv0 (h ▸ ctx.hsOf_v0 c)
    have hsub : ({ctx.sOf c, ctx.b5a} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b :=
      insert_subset h1 (singleton_subset_iff.mpr h2)
    have hle := card_le_card hsub
    rw [card_pair hne] at hle; exact hle
  · have h2 : ctx.b5b ∈ ctx.L3.filter fun b => v ∈ b :=
      mem_filter.mpr ⟨ctx.hb5b_mem, hbb⟩
    have hne : ctx.sOf c ≠ ctx.b5b := fun h => ctx.hb5b_nv0 (h ▸ ctx.hsOf_v0 c)
    have hsub : ({ctx.sOf c, ctx.b5b} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b :=
      insert_subset h1 (singleton_subset_iff.mpr h2)
    have hle := card_le_card hsub
    rw [card_pair hne] at hle; exact hle


lemma pair_mem_K5_iff (ctx : Bal6Ctx) {x y : Fin 13} (hxy : x ≠ y)
    (hx : x ∈ ctx.W5) (hy : y ∈ ctx.W5) :
    ({x, y} : Finset (Fin 13)) ∈ ctx.K5 ↔ ¬ ∃ b ∈ ctx.L3, x ∈ b ∧ y ∈ b := by
  constructor
  · intro hmem ⟨b, hbL3, hxb, hyb⟩
    have hmemL : ({x, y} : Finset (Fin 13)) ∈ ctx.L := (mem_filter.mp (mem_filter.mp hmem).1).1
    have hne : ({x, y} : Finset (Fin 13)) ≠ b := by
      intro h
      have h2 : ({x, y} : Finset (Fin 13)).card = 2 := card_pair hxy
      have h3 := ctx.card3 hbL3
      rw [h] at h2; omega
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ {x, y} ∩ b :=
      insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, hxb⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hyb⟩))
    have hle := (card_le_card hsub).trans (ctx.hlin _ hmemL b (mem_filter.mp hbL3).1 hne)
    rw [card_pair hxy] at hle; omega
  · intro hno
    obtain ⟨e, heL, hxe, hye⟩ := ctx.hcov x y hxy
    have he2 : e.card = 2 := by
      have hge := ctx.hsize e heL
      have hle := ctx.hb3 e heL
      by_contra hne2
      have h3 : 3 ≤ e.card := by omega
      exact hno ⟨e, mem_filter.mpr ⟨heL, h3⟩, hxe, hye⟩
    have he_eq : e = {x, y} := (eq_of_subset_of_card_le
      (insert_subset hxe (singleton_subset_iff.mpr hye))
      (by rw [card_pair hxy, he2])).symm
    rw [← he_eq]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2⟩, ?_⟩
    rw [he_eq]; exact insert_subset hx (singleton_subset_iff.mpr hy)


lemma K5_mem_eq_pair (ctx : Bal6Ctx) {e : Finset (Fin 13)} (he : e ∈ ctx.K5) :
    ∃ x y : Fin 13, x ≠ y ∧ x ∈ ctx.W5 ∧ y ∈ ctx.W5 ∧ e = {x, y} := by
  have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp he).1).2
  have heW : e ⊆ ctx.W5 := (mem_filter.mp he).2
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
  exact ⟨x, y, hxy, heW (mem_insert_self _ _), heW (mem_insert_of_mem (mem_singleton_self _)), rfl⟩


lemma v0_pair_mem_K5_iff (ctx : Bal6Ctx) {y : Fin 13} (hy : y ∈ ctx.W5') :
    ({ctx.v0, y} : Finset (Fin 13)) ∈ ctx.K5 ↔ y ∈ ctx.Out := by
  have hne : ctx.v0 ≠ y := (mem_erase.mp hy).1.symm
  have hyW : y ∈ ctx.W5 := (mem_erase.mp hy).2
  rw [ctx.pair_mem_K5_iff hne ctx.v0_mem_W5 hyW]
  constructor
  · intro hno
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne.symm, mem_univ _⟩, ?_⟩
    intro hyV
    obtain ⟨c, _, hys⟩ := mem_biUnion.mp hyV
    exact hno ⟨ctx.sOf c, ctx.hsOf_mem c, ctx.hsOf_v0 c, (mem_erase.mp hys).2⟩
  · intro hyO ⟨b, hbL3, hv0b, hyb⟩
    have hb_im : b ∈ univ.image ctx.sOf := by
      rw [← ctx.star_filter_eq]; exact mem_filter.mpr ⟨hbL3, hv0b⟩
    obtain ⟨c, _, rfl⟩ := mem_image.mp hb_im
    have hyV : y ∈ ctx.Vstar :=
      mem_biUnion.mpr ⟨c, mem_univ _, mem_erase.mpr ⟨hne.symm, hyb⟩⟩
    exact (mem_sdiff.mp hyO).2 hyV


lemma N3_card_le (ctx : Bal6Ctx) (v : Fin 13) : (ctx.N3 v).card ≤ 2 * ctx.d3 v := by
  have hsub : ctx.N3 v ⊆ (ctx.L3.filter fun b => v ∈ b).biUnion (fun b => b.erase v) := by
    intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hwne, b, hbL3, hvb, hwb⟩
    exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩, mem_erase.mpr ⟨hwne, hwb⟩⟩
  calc (ctx.N3 v).card
      ≤ ((ctx.L3.filter fun b => v ∈ b).biUnion (fun b => b.erase v)).card := card_le_card hsub
    _ ≤ ∑ b ∈ ctx.L3.filter (fun b => v ∈ b), (b.erase v).card := card_biUnion_le
    _ = ∑ _b ∈ ctx.L3.filter (fun b => v ∈ b), 2 := sum_congr rfl fun b hb => by
        rw [card_erase_of_mem (mem_filter.mp hb).2, ctx.card3 (mem_filter.mp hb).1]
    _ = 2 * ctx.d3 v := by rw [sum_const, smul_eq_mul, mul_comm]; rfl


lemma N3_W5'_card_le_of_Vstar (ctx : Bal6Ctx) {v : Fin 13} (hv : v ∈ ctx.Vstar) :
    (ctx.N3 v ∩ ctx.W5').card ≤ 2 * ctx.d3 v - 1 := by
  have hv0N : ctx.v0 ∈ ctx.N3 v := by
    obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hv
    exact mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hvc).1.symm, ctx.sOf c, ctx.hsOf_mem c,
      (mem_erase.mp hvc).2, ctx.hsOf_v0 c⟩
  have hsub : ctx.N3 v ∩ ctx.W5' ⊆ (ctx.N3 v).erase ctx.v0 := by
    intro w hw
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩
  calc (ctx.N3 v ∩ ctx.W5').card
      ≤ ((ctx.N3 v).erase ctx.v0).card := card_le_card hsub
    _ = (ctx.N3 v).card - 1 := card_erase_of_mem hv0N
    _ ≤ 2 * ctx.d3 v - 1 := Nat.sub_le_sub_right (ctx.N3_card_le v) 1


lemma deg_K5_W5'_ge_of_Vstar (ctx : Bal6Ctx) {v : Fin 13}
    (hvW : v ∈ ctx.W5') (hvV : v ∈ ctx.Vstar) :
    6 - 2 * ctx.d3 v ≤ (ctx.W5'.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5).card := by
  have hsub : (ctx.W5'.erase v) \ (ctx.N3 v ∩ ctx.W5') ⊆
      ctx.W5'.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5 := by
    intro w hw
    rcases mem_sdiff.mp hw with ⟨hwE, hwN⟩
    rcases mem_erase.mp hwE with ⟨hwne, hwW'⟩
    refine mem_filter.mpr ⟨hwW', ?_⟩
    rw [ctx.pair_mem_K5_iff hwne.symm (mem_erase.mp hvW).2 (mem_erase.mp hwW').2]
    intro ⟨b, hbL3, hvb, hwb⟩
    exact hwN (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwne, b, hbL3, hvb, hwb⟩, hwW'⟩)
  have h1 := card_le_card hsub
  have h2 := card_sdiff_add_card_inter (ctx.W5'.erase v) (ctx.N3 v ∩ ctx.W5')
  have h3 : (ctx.W5'.erase v).card = 5 := by rw [card_erase_of_mem hvW, ctx.card_W5']
  have h4 : ((ctx.W5'.erase v) ∩ (ctx.N3 v ∩ ctx.W5')).card ≤ (ctx.N3 v ∩ ctx.W5').card :=
    card_le_card inter_subset_right
  have h5 := ctx.N3_W5'_card_le_of_Vstar hvV
  have hd1 := ctx.d3_ge_1_of_Vstar hvV
  omega


lemma deg_K5_W5'_ge_of_Out (ctx : Bal6Ctx) {v : Fin 13} (hvW : v ∈ ctx.W5') :
    5 - 2 * ctx.d3 v ≤ (ctx.W5'.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5).card := by
  have hsub : (ctx.W5'.erase v) \ ctx.N3 v ⊆
      ctx.W5'.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5 := by
    intro w hw
    rcases mem_sdiff.mp hw with ⟨hwE, hwN⟩
    rcases mem_erase.mp hwE with ⟨hwne, hwW'⟩
    refine mem_filter.mpr ⟨hwW', ?_⟩
    rw [ctx.pair_mem_K5_iff hwne.symm (mem_erase.mp hvW).2 (mem_erase.mp hwW').2]
    intro ⟨b, hbL3, hvb, hwb⟩
    exact hwN (mem_filter.mpr ⟨mem_univ _, hwne, b, hbL3, hvb, hwb⟩)
  have h1 := card_le_card hsub
  have h2 := card_sdiff_add_card_inter (ctx.W5'.erase v) (ctx.N3 v)
  have h3 : (ctx.W5'.erase v).card = 5 := by rw [card_erase_of_mem hvW, ctx.card_W5']
  have h4 : ((ctx.W5'.erase v) ∩ ctx.N3 v).card ≤ (ctx.N3 v).card := card_le_card inter_subset_right
  have h5 := ctx.N3_card_le v
  omega


lemma deg_K5_ge_of_W5' (ctx : Bal6Ctx) {v : Fin 13} (hvW : v ∈ ctx.W5') :
    6 - 2 * ctx.d3 v ≤ (ctx.W5.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5).card := by
  by_cases hvV : v ∈ ctx.Vstar
  · have h1 := ctx.deg_K5_W5'_ge_of_Vstar hvW hvV
    have hsub : ctx.W5'.filter (fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆
        ctx.W5.filter (fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5) :=
      fun w hw => mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hw).1).2, (mem_filter.mp hw).2⟩
    exact h1.trans (card_le_card hsub)
  · have hvO : v ∈ ctx.Out :=
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hvW).1, mem_univ _⟩, hvV⟩
    have h1 := ctx.deg_K5_W5'_ge_of_Out hvW
    have hv0K : ({v, ctx.v0} : Finset (Fin 13)) ∈ ctx.K5 := by
      rw [pair_comm]; exact (ctx.v0_pair_mem_K5_iff hvW).mpr hvO
    have hsub : insert ctx.v0 (ctx.W5'.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆
        ctx.W5.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5 := by
      refine insert_subset (mem_filter.mpr ⟨ctx.v0_mem_W5, hv0K⟩) ?_
      intro w hw
      exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hw).1).2, (mem_filter.mp hw).2⟩
    have hv0n : ctx.v0 ∉ ctx.W5'.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5 := by
      simp [W5']
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hv0n] at hle
    omega


lemma deg_K5_ge_4_of_Z (ctx : Bal6Ctx) {z : Fin 13} (hz : z ∈ ctx.Z) :
    4 ≤ (ctx.W5.filter fun w => ({z, w} : Finset (Fin 13)) ∈ ctx.K5).card := by
  rcases mem_filter.mp hz with ⟨hzW, hd⟩
  have h := ctx.deg_K5_ge_of_W5' hzW
  omega


lemma deg_K5_ge_2_of_A5 (ctx : Bal6Ctx) {a : Fin 13} (ha : a ∈ ctx.A5) :
    2 ≤ (ctx.W5.filter fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5).card := by
  rcases mem_inter.mp ha with ⟨haA, haW⟩
  have hd : ctx.d3 a ≤ 2 := (mem_filter.mp haA).2
  have h := ctx.deg_K5_ge_of_W5' haW
  omega


lemma no_5IS_with_two_A5 (ctx : Bal6Ctx) {I : Finset (Fin 13)}
    (hIW : I ⊆ ctx.W5) (hI5 : I.card = 5)
    (hIS : ∀ x ∈ I, ∀ y ∈ I, ({x, y} : Finset (Fin 13)) ∉ ctx.K5)
    {a1 a2 : Fin 13} (ha1 : a1 ∈ I) (ha2 : a2 ∈ I) (hne : a1 ≠ a2)
    (ha1A : a1 ∈ ctx.A5) (ha2A : a2 ∈ ctx.A5) : False := by
  have hd1 : ctx.d3 a1 ≤ 2 := (mem_filter.mp (mem_inter.mp ha1A).1).2
  have hd2 : ctx.d3 a2 ≤ 2 := (mem_filter.mp (mem_inter.mp ha2A).1).2
  have hN3_pair : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∃ b ∈ ctx.L3, x ∈ b ∧ y ∈ b := fun x hx y hy hxy => by
    by_contra hno
    exact hIS x hx y hy ((ctx.pair_mem_K5_iff hxy (hIW hx) (hIW hy)).mpr hno)
  -- Every vertex in `I \ {a1}` lies in `N3 a1`, so `4 ≤ (N3 a1 ∩ I).card`
  have hI_sub_N3 : ∀ a ∈ I, I.erase a ⊆ ctx.N3 a := fun a ha y hy => by
    rcases mem_erase.mp hy with ⟨hyne, hyI⟩
    exact mem_filter.mpr ⟨mem_univ _, hyne, hN3_pair a ha y hyI hyne.symm⟩
  have hN3_a1_ge4 : 4 ≤ (ctx.N3 a1).card := by
    have h := card_le_card (hI_sub_N3 a1 ha1)
    rw [card_erase_of_mem ha1, hI5] at h; exact h
  have hd1_eq2 : ctx.d3 a1 = 2 := by have := ctx.N3_card_le a1; omega
  have hN3_a2_ge4 : 4 ≤ (ctx.N3 a2).card := by
    have h := card_le_card (hI_sub_N3 a2 ha2)
    rw [card_erase_of_mem ha2, hI5] at h; exact h
  have hd2_eq2 : ctx.d3 a2 = 2 := by have := ctx.N3_card_le a2; omega
  -- So `a1` lies in exactly 2 triples `b1, b2 ∈ L3` whose 4 other vertices are EXACTLY `I.erase a1`!
  have hcard_f1 : (ctx.L3.filter fun b => a1 ∈ b).card = 2 := hd1_eq2
  obtain ⟨b1, b2, hb12, hf1_eq⟩ := card_eq_two.mp hcard_f1
  have hb1_in : b1 ∈ ctx.L3 ∧ a1 ∈ b1 := mem_filter.mp (hf1_eq ▸ mem_insert_self _ _)
  have hb2_in : b2 ∈ ctx.L3 ∧ a1 ∈ b2 :=
    mem_filter.mp (hf1_eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hcov1 : I.erase a1 ⊆ (b1.erase a1) ∪ (b2.erase a1) := by
    intro y hy
    rcases mem_erase.mp hy with ⟨hyne, hyI⟩
    obtain ⟨b, hbL3, ha1b, hyb⟩ := hN3_pair a1 ha1 y hyI hyne.symm
    have hbf : b ∈ ({b1, b2} : Finset (Finset (Fin 13))) :=
      hf1_eq ▸ mem_filter.mpr ⟨hbL3, ha1b⟩
    rcases mem_insert.mp hbf with rfl | hb2'
    · exact mem_union_left _ (mem_erase.mpr ⟨hyne, hyb⟩)
    · have hb_eq : b = b2 := mem_singleton.mp hb2'
      rw [hb_eq] at hyb; exact mem_union_right _ (mem_erase.mpr ⟨hyne, hyb⟩)
  have hcard_u : ((b1.erase a1) ∪ (b2.erase a1)).card ≤ 4 := by
    calc ((b1.erase a1) ∪ (b2.erase a1)).card
        ≤ (b1.erase a1).card + (b2.erase a1).card := card_union_le _ _
      _ = 2 + 2 := by
          rw [card_erase_of_mem hb1_in.2, ctx.card3 hb1_in.1,
              card_erase_of_mem hb2_in.2, ctx.card3 hb2_in.1]
  have hI_eq_u : I.erase a1 = (b1.erase a1) ∪ (b2.erase a1) :=
    eq_of_subset_of_card_le hcov1 (by rw [card_erase_of_mem ha1, hI5]; exact hcard_u)
  have hdisj_b12 : Disjoint (b1.erase a1) (b2.erase a1) := by
    rw [disjoint_left]
    intro x hx1 hx2
    have hxne : x ≠ a1 := (mem_erase.mp hx1).1
    have hsub : ({a1, x} : Finset (Fin 13)) ⊆ b1 ∩ b2 :=
      insert_subset (mem_inter.mpr ⟨hb1_in.2, hb2_in.2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
    have hle := (card_le_card hsub).trans (ctx.hlin3 hb1_in.1 hb2_in.1 hb12)
    rw [card_pair hxne.symm] at hle; omega
  -- `a2 ∈ I.erase a1`, so `a2 ∈ b1.erase a1` or `a2 ∈ b2.erase a1`. WLOG consider whichever contains `a2`:
  have hcontra : ∀ (ba bb : Finset (Fin 13)),
      ba ∈ ctx.L3 → bb ∈ ctx.L3 → ba ≠ bb → a1 ∈ ba → a1 ∈ bb →
      I.erase a1 = (ba.erase a1) ∪ (bb.erase a1) →
      Disjoint (ba.erase a1) (bb.erase a1) →
      a2 ∈ ba.erase a1 → False := by
    intro ba bb hba hbb hne_ab ha1_ba ha1_bb hI_eq hdisj ha2_ba
    -- `bb.erase a1` has 2 distinct elements `r, s ∈ I`, both `≠ a2` (by disjointness)
    have hcard_bb : (bb.erase a1).card = 2 := by rw [card_erase_of_mem ha1_bb, ctx.card3 hbb]
    obtain ⟨r, s, hrs, hbb_eq⟩ := card_eq_two.mp hcard_bb
    have hr_bb : r ∈ bb.erase a1 := hbb_eq ▸ mem_insert_self _ _
    have hs_bb : s ∈ bb.erase a1 := hbb_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hr_I : r ∈ I := (mem_erase.mp (hI_eq.symm ▸ mem_union_right _ hr_bb)).2
    have hs_I : s ∈ I := (mem_erase.mp (hI_eq.symm ▸ mem_union_right _ hs_bb)).2
    have ha2_ne_r : a2 ≠ r := fun h => disjoint_left.mp hdisj ha2_ba (h ▸ hr_bb)
    have ha2_ne_s : a2 ≠ s := fun h => disjoint_left.mp hdisj ha2_ba (h ▸ hs_bb)
    obtain ⟨br, hbrL, ha2_br, hr_br⟩ := hN3_pair a2 ha2 r hr_I ha2_ne_r
    obtain ⟨bs, hbsL, ha2_bs, hs_bs⟩ := hN3_pair a2 ha2 s hs_I ha2_ne_s
    -- `ba`, `br`, `bs` are 3 distinct triples containing `a2`!
    have hba_ne_br : ba ≠ br := by
      intro h; rw [← h] at hr_br
      exact disjoint_left.mp hdisj (mem_erase.mpr ⟨(mem_erase.mp hr_bb).1, hr_br⟩) hr_bb
    have hba_ne_bs : ba ≠ bs := by
      intro h; rw [← h] at hs_bs
      exact disjoint_left.mp hdisj (mem_erase.mpr ⟨(mem_erase.mp hs_bb).1, hs_bs⟩) hs_bb
    have hbr_ne_bs : br ≠ bs := by
      intro h; rw [← h] at hs_bs
      have hbr_ne_bb : br ≠ bb := by
        intro h2; rw [h2] at ha2_br
        exact disjoint_left.mp hdisj ha2_ba (mem_erase.mpr ⟨(mem_erase.mp ha2_ba).1, ha2_br⟩)
      have hsub : ({r, s} : Finset (Fin 13)) ⊆ br ∩ bb :=
        insert_subset (mem_inter.mpr ⟨hr_br, (mem_erase.mp hr_bb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hs_bs, (mem_erase.mp hs_bb).2⟩))
      have hle := (card_le_card hsub).trans (ctx.hlin3 hbrL hbb hbr_ne_bb)
      rw [card_pair hrs] at hle; omega
    have hsub3 : ({ba, br, bs} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => a2 ∈ b :=
      insert_subset (mem_filter.mpr ⟨hba, (mem_erase.mp ha2_ba).2⟩)
        (insert_subset (mem_filter.mpr ⟨hbrL, ha2_br⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hbsL, ha2_bs⟩)))
    have hcard3 : ({ba, br, bs} : Finset (Finset (Fin 13))).card = 3 := by
      rw [card_insert_of_notMem (by simp [hba_ne_br, hba_ne_bs]), card_pair hbr_ne_bs]
    have hle := card_le_card hsub3
    rw [hcard3] at hle
    change 3 ≤ ctx.d3 a2 at hle
    omega
  have ha2_u : a2 ∈ (b1.erase a1) ∪ (b2.erase a1) := hI_eq_u ▸ mem_erase.mpr ⟨hne.symm, ha2⟩
  rcases mem_union.mp ha2_u with h1 | h2
  · exact hcontra b1 b2 hb1_in.1 hb2_in.1 hb12 hb1_in.2 hb2_in.2 hI_eq_u hdisj_b12 h1
  · exact hcontra b2 b1 hb2_in.1 hb1_in.1 hb12.symm hb2_in.2 hb1_in.2
      (by rw [hI_eq_u, union_comm]) hdisj_b12.symm h2


def IsK5Matching (ctx : Bal6Ctx) (M : Finset (Finset (Fin 13))) : Prop :=
  M ⊆ ctx.K5 ∧ ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2


lemma card_biUnion_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) : (M.biUnion id).card = 2 * M.card := by
  have hpw : (M : Set (Finset (Fin 13))).PairwiseDisjoint id := fun e1 h1 e2 h2 hne =>
    hM.2 e1 (mem_coe.mp h1) e2 (mem_coe.mp h2) hne
  rw [card_biUnion hpw]
  have h2 : ∀ e ∈ M, (id e).card = 2 := fun e he => (mem_filter.mp (mem_filter.mp (hM.1 he)).1).2
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]


lemma card_matching_le_3 (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) : M.card ≤ 3 := by
  have hsub : M.biUnion id ⊆ ctx.W5 := by
    intro v hv
    obtain ⟨e, heM, hve⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp (hM.1 heM)).2 hve
  have hle := card_le_card hsub
  rw [ctx.card_biUnion_matching hM, ctx.card_W5] at hle
  omega


lemma isK5Matching_insert (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {x y : Fin 13}
    (hxy : ({x, y} : Finset (Fin 13)) ∈ ctx.K5)
    (hx : x ∉ M.biUnion id) (hy : y ∉ M.biUnion id) :
    ctx.IsK5Matching (insert {x, y} M) ∧
    (insert ({x, y} : Finset (Fin 13)) M).biUnion id = insert x (insert y (M.biUnion id)) := by
  have hdisj : ∀ e ∈ M, Disjoint ({x, y} : Finset (Fin 13)) e := fun e he => by
    rw [disjoint_left]
    intro z hz hze
    rcases mem_insert.mp hz with rfl | hzy
    · exact hx (mem_biUnion.mpr ⟨e, he, hze⟩)
    · rw [mem_singleton.mp hzy] at hze; exact hy (mem_biUnion.mpr ⟨e, he, hze⟩)
  refine ⟨⟨insert_subset hxy hM.1, ?_⟩, ?_⟩
  · intro e1 h1 e2 h2 hne
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact hdisj e2 h2'
    · exact (hdisj e1 h1').symm
    · exact hM.2 e1 h1' e2 h2' hne
  · rw [biUnion_insert, id_eq]; ext z; simp


lemma biUnion_erase_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {e : Finset (Fin 13)} (he : e ∈ M) :
    ctx.IsK5Matching (M.erase e) ∧
    (M.erase e).biUnion id = (M.biUnion id) \ e := by
  refine ⟨⟨(erase_subset _ _).trans hM.1, fun e1 h1 e2 h2 hne =>
    hM.2 e1 (mem_of_mem_erase h1) e2 (mem_of_mem_erase h2) hne⟩, ?_⟩
  ext z
  simp only [mem_biUnion, mem_erase, id_eq, mem_sdiff]
  constructor
  · rintro ⟨e', ⟨hne, he'M⟩, hze'⟩
    refine ⟨⟨e', he'M, hze'⟩, fun hze => ?_⟩
    exact disjoint_left.mp (hM.2 e' he'M e he hne) hze' hze
  · rintro ⟨⟨e', he'M, hze'⟩, hzne⟩
    refine ⟨e', ⟨fun h => hzne (h ▸ hze'), he'M⟩, hze'⟩


def matchScore (ctx : Bal6Ctx) (M : Finset (Finset (Fin 13))) : ℕ :=
  1000 * (ctx.Z ∩ M.biUnion id).card +
  100 * (ctx.A5 ∩ M.biUnion id).card +
  10 * M.card +
  if ctx.v0 ∈ M.biUnion id then 1 else 0


lemma exists_partner_of_mem_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {x : Fin 13} (hx : x ∈ M.biUnion id) :
    ∃ y : Fin 13, x ≠ y ∧ y ∈ ctx.W5 ∧ ({x, y} : Finset (Fin 13)) ∈ M := by
  obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx
  obtain ⟨a, b, hab, haW, hbW, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 heM)
  rcases mem_insert.mp hxe with rfl | hxb
  · exact ⟨b, hab, hbW, heM⟩
  · rw [mem_singleton.mp hxb]
    exact ⟨a, hab.symm, haW, by rwa [pair_comm]⟩


lemma swap1_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {a b c : Fin 13}
    (hab : ({a, b} : Finset (Fin 13)) ∈ M)
    (hc : c ∉ M.biUnion id) (hcb : ({c, b} : Finset (Fin 13)) ∈ ctx.K5) :
    let M' := insert ({c, b} : Finset (Fin 13)) (M.erase {a, b})
    ctx.IsK5Matching M' ∧ M'.card = M.card ∧
    M'.biUnion id = insert c ((M.biUnion id).erase a) := by
  intro M'
  have he1 := ctx.biUnion_erase_matching hM hab
  have hne_ab : a ≠ b := by
    obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hab)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
  have hc_e : c ∉ (M.erase {a, b}).biUnion id := fun h =>
    hc (mem_sdiff.mp (he1.2 ▸ h)).1
  have hb_e : b ∉ (M.erase {a, b}).biUnion id := fun h =>
    (mem_sdiff.mp (he1.2 ▸ h)).2 (mem_insert_of_mem (mem_singleton_self _))
  have hi := ctx.isK5Matching_insert he1.1 hcb hc_e hb_e
  have hcb_nm : ({c, b} : Finset (Fin 13)) ∉ M.erase {a, b} := fun h =>
    hc_e (mem_biUnion.mpr ⟨{c, b}, h, mem_insert_self _ _⟩)
  refine ⟨hi.1, ?_, ?_⟩
  · rw [card_insert_of_notMem hcb_nm, card_erase_of_mem hab]
    have hpos : 1 ≤ M.card := card_pos.mpr ⟨_, hab⟩; omega
  · rw [hi.2, he1.2]
    ext z
    simp only [mem_insert, mem_sdiff, mem_erase, mem_singleton]
    have hbM : b ∈ M.biUnion id := mem_biUnion.mpr ⟨{a, b}, hab, mem_insert_of_mem (mem_singleton_self _)⟩
    by_cases hzc : z = c
    · subst hzc; simp
    · by_cases hzb : z = b
      · subst hzb; simp [hne_ab.symm, hbM]
      · simp only [hzc, hzb, false_or, or_false]
        by_cases hza : z = a <;> simp [hza]


lemma aug1_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {a b c d : Fin 13}
    (hab : ({a, b} : Finset (Fin 13)) ∈ M) (hcd : c ≠ d)
    (hc : c ∉ M.biUnion id) (hd : d ∉ M.biUnion id)
    (hca : ({c, a} : Finset (Fin 13)) ∈ ctx.K5) (hdb : ({d, b} : Finset (Fin 13)) ∈ ctx.K5) :
    let M' := insert ({d, b} : Finset (Fin 13)) (insert ({c, a} : Finset (Fin 13)) (M.erase {a, b}))
    ctx.IsK5Matching M' ∧ M'.card = M.card + 1 ∧
    M'.biUnion id = insert d (insert c (M.biUnion id)) := by
  intro M'
  have he1 := ctx.biUnion_erase_matching hM hab
  have hne_ab : a ≠ b := by
    obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hab)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
  have hc_e : c ∉ (M.erase {a, b}).biUnion id := fun h => hc (mem_sdiff.mp (he1.2 ▸ h)).1
  have ha_e : a ∉ (M.erase {a, b}).biUnion id := fun h =>
    (mem_sdiff.mp (he1.2 ▸ h)).2 (mem_insert_self _ _)
  have hi1 := ctx.isK5Matching_insert he1.1 hca hc_e ha_e
  have hd_1 : d ∉ (insert ({c, a} : Finset (Fin 13)) (M.erase {a, b})).biUnion id := by
    rw [hi1.2, he1.2]; simp only [mem_insert, mem_sdiff, not_or]
    have haM : a ∈ M.biUnion id := mem_biUnion.mpr ⟨{a, b}, hab, mem_insert_self _ _⟩
    exact ⟨hcd.symm, fun h => hd (h ▸ haM), fun h => hd h.1⟩
  have hb_1 : b ∉ (insert ({c, a} : Finset (Fin 13)) (M.erase {a, b})).biUnion id := by
    rw [hi1.2, he1.2]; simp only [mem_insert, mem_sdiff, mem_singleton, not_or]
    have hbM : b ∈ M.biUnion id := mem_biUnion.mpr ⟨{a, b}, hab, mem_insert_of_mem (mem_singleton_self _)⟩
    exact ⟨fun h => hc (h ▸ hbM), hne_ab.symm, fun h => h.2.2 trivial⟩
  have hi2 := ctx.isK5Matching_insert hi1.1 hdb hd_1 hb_1
  have hca_nm : ({c, a} : Finset (Fin 13)) ∉ M.erase {a, b} := fun h =>
    hc_e (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  have hdb_nm : ({d, b} : Finset (Fin 13)) ∉ insert ({c, a} : Finset (Fin 13)) (M.erase {a, b}) :=
    fun h => hd_1 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  refine ⟨hi2.1, ?_, ?_⟩
  · rw [card_insert_of_notMem hdb_nm, card_insert_of_notMem hca_nm, card_erase_of_mem hab]
    have hpos : 1 ≤ M.card := card_pos.mpr ⟨_, hab⟩; omega
  · rw [hi2.2, hi1.2, he1.2]
    have haM : a ∈ M.biUnion id := mem_biUnion.mpr ⟨{a, b}, hab, mem_insert_self _ _⟩
    have hbM : b ∈ M.biUnion id := mem_biUnion.mpr ⟨{a, b}, hab, mem_insert_of_mem (mem_singleton_self _)⟩
    ext z; simp only [mem_insert, mem_sdiff, mem_singleton]
    by_cases hza : z = a
    · subst hza; simp [haM]
    · by_cases hzb : z = b
      · subst hzb; simp [hbM]
      · simp [hza, hzb]


lemma swap2_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {a b p q z : Fin 13}
    (hab : ({a, b} : Finset (Fin 13)) ∈ M) (hpq : ({p, q} : Finset (Fin 13)) ∈ M)
    (hne_e : ({a, b} : Finset (Fin 13)) ≠ {p, q})
    (hz : z ∉ M.biUnion id)
    (hbp : ({b, p} : Finset (Fin 13)) ∈ ctx.K5) (hzq : ({z, q} : Finset (Fin 13)) ∈ ctx.K5) :
    let M' := insert ({z, q} : Finset (Fin 13)) (insert ({b, p} : Finset (Fin 13))
      ((M.erase {a, b}).erase {p, q}))
    ctx.IsK5Matching M' ∧ M'.card = M.card ∧
    M'.biUnion id = insert z ((M.biUnion id).erase a) := by
  intro M'
  have hdisj_e : Disjoint ({a, b} : Finset (Fin 13)) {p, q} := hM.2 _ hab _ hpq hne_e
  have hne_ab : a ≠ b := by
    obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hab)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
  have hne_pq : p ≠ q := by
    obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hpq)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
  have ha_ne_p : a ≠ p := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
  have ha_ne_q : a ≠ q := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hb_ne_p : b ≠ p := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
  have hb_ne_q : b ≠ q := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_of_mem (mem_singleton_self _))
      (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have he1 := ctx.biUnion_erase_matching hM hab
  have hpq1 : ({p, q} : Finset (Fin 13)) ∈ M.erase {a, b} := mem_erase.mpr ⟨hne_e.symm, hpq⟩
  have he2 := ctx.biUnion_erase_matching he1.1 hpq1
  have hb_e2 : b ∉ ((M.erase {a, b}).erase {p, q}).biUnion id := by
    rw [he2.2, he1.2]; simp
  have hp_e2 : p ∉ ((M.erase {a, b}).erase {p, q}).biUnion id := by
    rw [he2.2, he1.2]; simp
  have hi1 := ctx.isK5Matching_insert he2.1 hbp hb_e2 hp_e2
  have hz_1 : z ∉ (insert ({b, p} : Finset (Fin 13)) ((M.erase {a, b}).erase {p, q})).biUnion id := by
    rw [hi1.2, he2.2, he1.2]
    have hbM : b ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hab, mem_insert_of_mem (mem_singleton_self _)⟩
    have hpM : p ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpq, mem_insert_self _ _⟩
    simp only [mem_insert, mem_sdiff, not_or]
    exact ⟨fun h => hz (h ▸ hbM), fun h => hz (h ▸ hpM), fun h => hz h.1.1⟩
  have hq_1 : q ∉ (insert ({b, p} : Finset (Fin 13)) ((M.erase {a, b}).erase {p, q})).biUnion id := by
    rw [hi1.2, he2.2, he1.2]
    simp [hb_ne_q.symm, hne_pq.symm]
  have hi2 := ctx.isK5Matching_insert hi1.1 hzq hz_1 hq_1
  have hbp_nm : ({b, p} : Finset (Fin 13)) ∉ (M.erase {a, b}).erase {p, q} := fun h =>
    hb_e2 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  have hzq_nm : ({z, q} : Finset (Fin 13)) ∉ insert ({b, p} : Finset (Fin 13))
      ((M.erase {a, b}).erase {p, q}) := fun h =>
    hz_1 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  refine ⟨hi2.1, ?_, ?_⟩
  · rw [card_insert_of_notMem hzq_nm, card_insert_of_notMem hbp_nm,
      card_erase_of_mem hpq1, card_erase_of_mem hab]
    have h2 : 2 ≤ M.card := by
      have hsub : ({({a, b} : Finset (Fin 13)), {p, q}} : Finset _) ⊆ M :=
        insert_subset hab (singleton_subset_iff.mpr hpq)
      have := card_le_card hsub; rwa [card_pair hne_e] at this
    omega
  · rw [hi2.2, hi1.2, he2.2, he1.2]
    have hbM : b ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hab, mem_insert_of_mem (mem_singleton_self _)⟩
    have hpM : p ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpq, mem_insert_self _ _⟩
    have hqM : q ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpq, mem_insert_of_mem (mem_singleton_self _)⟩
    ext x; simp only [mem_insert, mem_sdiff, mem_erase, mem_singleton]
    by_cases hxz : x = z
    · subst hxz; simp
    · by_cases hxb : x = b
      · subst hxb; simp [hne_ab.symm, hbM]
      · by_cases hxp : x = p
        · subst hxp; simp [ha_ne_p.symm, hpM]
        · by_cases hxq : x = q
          · subst hxq; simp [ha_ne_q.symm, hqM]
          · simp only [hxz, hxb, hxp, hxq, false_or, or_false]
            by_cases hxa : x = a <;> simp [hxa]


lemma matchScore_lt_of_Z_lt (ctx : Bal6Ctx) {M M' : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) (hZ : (ctx.Z ∩ M.biUnion id).card < (ctx.Z ∩ M'.biUnion id).card) :
    ctx.matchScore M < ctx.matchScore M' := by
  have hA : (ctx.A5 ∩ M.biUnion id).card ≤ 6 := by
    calc (ctx.A5 ∩ M.biUnion id).card ≤ ctx.W5'.card :=
          card_le_card (inter_subset_left.trans inter_subset_right)
      _ = 6 := ctx.card_W5'
  have hMc : M.card ≤ 3 := ctx.card_matching_le_3 hM
  dsimp only [matchScore]
  split_ifs <;> omega


lemma matchScore_lt_of_A5_lt (ctx : Bal6Ctx) {M M' : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hZ : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card)
    (hA : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card) :
    ctx.matchScore M < ctx.matchScore M' := by
  have hMc : M.card ≤ 3 := ctx.card_matching_le_3 hM
  dsimp only [matchScore]
  split_ifs <;> omega


lemma matchScore_lt_of_card_lt (ctx : Bal6Ctx) {M M' : Finset (Finset (Fin 13))}
    (hZ : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card)
    (hA : (ctx.A5 ∩ M.biUnion id).card ≤ (ctx.A5 ∩ M'.biUnion id).card)
    (hMc : M.card < M'.card) :
    ctx.matchScore M < ctx.matchScore M' := by
  dsimp only [matchScore]
  split_ifs <;> omega


lemma Z_subset_VM5 (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M) :
    ctx.Z ⊆ M.biUnion id := by
  intro z hz
  by_contra hznM
  have hzW' : z ∈ ctx.W5' := (mem_filter.mp hz).1
  have hzW : z ∈ ctx.W5 := (mem_erase.mp hzW').2
  have hzd1 : ctx.d3 z ≤ 1 := (mem_filter.mp hz).2
  -- No `K5`-neighbor of `z` can be outside `M.biUnion id`
  have hN_sub : ctx.W5.filter (fun w => ({z, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ M.biUnion id := by
    intro w hw
    by_contra hwnM
    have hi := ctx.isK5Matching_insert hM (mem_filter.mp hw).2 hznM hwnM
    have hZlt : (ctx.Z ∩ M.biUnion id).card <
        (ctx.Z ∩ (insert ({z, w} : Finset (Fin 13)) M).biUnion id).card := by
      rw [hi.2]
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro x hx
        exact mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hx).2)⟩
      · intro heq
        have hz_in : z ∈ ctx.Z ∩ insert z (insert w (M.biUnion id)) :=
          mem_inter.mpr ⟨hz, mem_insert_self _ _⟩
        rw [← heq] at hz_in
        exact hznM (mem_inter.mp hz_in).2
    exact absurd (hmax _ hi.1) (not_le_of_gt (ctx.matchScore_lt_of_Z_lt hM hZlt))
  have hdeg4 : 4 ≤ (ctx.W5.filter fun w => ({z, w} : Finset (Fin 13)) ∈ ctx.K5).card :=
    ctx.deg_K5_ge_4_of_Z hz
  have hVM_ge4 : 4 ≤ (M.biUnion id).card := hdeg4.trans (card_le_card hN_sub)
  rw [ctx.card_biUnion_matching hM] at hVM_ge4
  have hMc_le3 : M.card ≤ 3 := ctx.card_matching_le_3 hM
  -- Helper: swapping `a ∉ Z` out of `M` for `z ∈ Z` increases `|Z ∩ VM|`
  have hZ_swap_lt : ∀ {a : Fin 13}, a ∉ ctx.Z →
      (ctx.Z ∩ M.biUnion id).card < (ctx.Z ∩ insert z ((M.biUnion id).erase a)).card := by
    intro a haZ
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      rcases mem_inter.mp hx with ⟨hxZ, hxM⟩
      have hxa : x ≠ a := fun h => haZ (h ▸ hxZ)
      exact mem_inter.mpr ⟨hxZ, mem_insert_of_mem (mem_erase.mpr ⟨hxa, hxM⟩)⟩
    · intro heq
      have hzin : z ∈ ctx.Z ∩ insert z ((M.biUnion id).erase a) :=
        mem_inter.mpr ⟨hz, mem_insert_self _ _⟩
      rw [← heq] at hzin
      exact hznM (mem_inter.mp hzin).2
  -- Split on `M.card = 2` vs `M.card = 3`
  have hM23 : M.card = 2 ∨ M.card = 3 := by omega
  rcases hM23 with hM2 | hM3
  · -- Case `M.card = 2`: `|VM| = 4`, so `z` is `K5`-adj to ALL 4 vertices of `VM`!
    have hVM4 : (M.biUnion id).card = 4 := by rw [ctx.card_biUnion_matching hM, hM2]
    have hN_eq : ctx.W5.filter (fun w => ({z, w} : Finset (Fin 13)) ∈ ctx.K5) = M.biUnion id :=
      eq_of_subset_of_card_le hN_sub (by omega)
    have hz_adj_all : ∀ u ∈ M.biUnion id, ({z, u} : Finset (Fin 13)) ∈ ctx.K5 := fun u hu => by
      have hu' : u ∈ ctx.W5.filter (fun w => ({z, w} : Finset (Fin 13)) ∈ ctx.K5) := hN_eq.symm ▸ hu
      exact (mem_filter.mp hu').2
    -- Every `u ∈ M.biUnion id` must lie in `Z`!
    have hVM_sub_Z : M.biUnion id ⊆ ctx.Z := by
      intro u hu
      by_contra hunZ
      obtain ⟨w, _, _, huw⟩ := ctx.exists_partner_of_mem_matching hM hu
      have hwM : w ∈ M.biUnion id := mem_biUnion.mpr ⟨_, huw, mem_insert_of_mem (mem_singleton_self _)⟩
      have hsw := ctx.swap1_matching hM huw hznM (hz_adj_all w hwM)
      have hZlt : (ctx.Z ∩ M.biUnion id).card <
          (ctx.Z ∩ (insert ({z, w} : Finset (Fin 13)) (M.erase {u, w})).biUnion id).card := by
        rw [hsw.2.2]; exact hZ_swap_lt hunZ
      exact absurd (hmax _ hsw.1) (not_le_of_gt (ctx.matchScore_lt_of_Z_lt hM hZlt))
    -- In particular `v0 ∉ M.biUnion id`, so `W5 \ VM` has size 3 and contains `z` and `v0`
    have hv0nM : ctx.v0 ∉ M.biUnion id := fun h => ctx.v0_notMem_Z (hVM_sub_Z h)
    have hVM_sub_W5 : M.biUnion id ⊆ ctx.W5 := fun x hx => by
      obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact (mem_filter.mp (hM.1 heM)).2 hxe
    have hWdiff3 : (ctx.W5 \ M.biUnion id).card = 3 := by
      have h := card_sdiff_add_card_eq_card hVM_sub_W5
      rw [ctx.card_W5, hVM4] at h; omega
    have hz_d : z ∈ ctx.W5 \ M.biUnion id := mem_sdiff.mpr ⟨hzW, hznM⟩
    have hv0_d : ctx.v0 ∈ ctx.W5 \ M.biUnion id := mem_sdiff.mpr ⟨ctx.v0_mem_W5, hv0nM⟩
    have hznev0 : z ≠ ctx.v0 := (mem_erase.mp hzW').1
    have hrem1 : (((ctx.W5 \ M.biUnion id).erase z).erase ctx.v0).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hznev0.symm, hv0_d⟩), card_erase_of_mem hz_d, hWdiff3]
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp hrem1
    have hy_in : y ∈ ((ctx.W5 \ M.biUnion id).erase z).erase ctx.v0 := hy_eq ▸ mem_singleton_self y
    have hyv0 : y ≠ ctx.v0 := (mem_erase.mp hy_in).1
    have hyz : y ≠ z := (mem_erase.mp (mem_erase.mp hy_in).2).1
    have hyW : y ∈ ctx.W5 := (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hy_in).2).2).1
    have hynM : y ∉ M.biUnion id := (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hy_in).2).2).2
    -- `z` is NOT `K5`-adj to `v0` (else `v0 ∈ VM`, contradiction!), so `z ∈ Vstar`
    have hzv0_nK : ({z, ctx.v0} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
      hv0nM (hN_sub (mem_filter.mpr ⟨ctx.v0_mem_W5, h⟩))
    have hzy_nK : ({z, y} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
      hynM (hN_sub (mem_filter.mpr ⟨hyW, h⟩))
    obtain ⟨b1, hb1L, hzb1, hv0b1⟩ :=
      not_not.mp ((ctx.pair_mem_K5_iff hznev0 hzW ctx.v0_mem_W5).not.mp hzv0_nK)
    obtain ⟨b2, hb2L, hzb2, hyb2⟩ :=
      not_not.mp ((ctx.pair_mem_K5_iff hyz.symm hzW hyW).not.mp hzy_nK)
    have hb12 : b1 = b2 := by
      by_contra hne
      have hsub : ({b1, b2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => z ∈ b :=
        insert_subset (mem_filter.mpr ⟨hb1L, hzb1⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb2L, hzb2⟩))
      have hle := card_le_card hsub; rw [card_pair hne] at hle; change 2 ≤ ctx.d3 z at hle; omega
    subst hb12
    -- Every `u ∈ M.biUnion id` must lie in `Out`! (If `u ∈ Vstar`, `{u, y} ∈ K5`, giving an augmentation!)
    have hVM_sub_Out : M.biUnion id ⊆ ctx.Out := by
      intro u hu
      have huZ := hVM_sub_Z hu
      have huW' : u ∈ ctx.W5' := (mem_filter.mp huZ).1
      have hud1 : ctx.d3 u ≤ 1 := (mem_filter.mp huZ).2
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp huW').1, mem_univ _⟩, ?_⟩
      intro huV
      -- `u ∈ Vstar`, `d3 u = 1`, so its ONLY triple is `sOf cu`. Since `u ∉ b1` (as `u ∈ VM` and `b1 = {v0, z, y}`), `{u, y} ∈ K5`!
      have hb1_eq : b1 = {ctx.v0, z, y} := by
        refine (eq_of_subset_of_card_le
          (insert_subset hv0b1 (insert_subset hzb1 (singleton_subset_iff.mpr hyb2))) ?_).symm
        rw [card_insert_of_notMem (by simp [hznev0.symm, hyv0.symm]), card_pair hyz.symm, ctx.card3 hb1L]
      have huy_ne : u ≠ y := fun h => hynM (h ▸ hu)
      have huy_K : ({u, y} : Finset (Fin 13)) ∈ ctx.K5 := by
        rw [ctx.pair_mem_K5_iff huy_ne (mem_erase.mp huW').2 hyW]
        rintro ⟨bu, hbuL, hubu, hybu⟩
        obtain ⟨cu, _, hucu⟩ := mem_biUnion.mp huV
        have hbu_eq : bu = ctx.sOf cu := by
          by_contra hne
          have hsub : ({bu, ctx.sOf cu} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => u ∈ b :=
            insert_subset (mem_filter.mpr ⟨hbuL, hubu⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hsOf_mem cu, (mem_erase.mp hucu).2⟩))
          have hle := card_le_card hsub; rw [card_pair hne] at hle; change 2 ≤ ctx.d3 u at hle; omega
        subst hbu_eq
        have hsb : ctx.sOf cu = b1 := by
          by_contra hne
          have hsub : ({ctx.v0, y} : Finset (Fin 13)) ⊆ ctx.sOf cu ∩ b1 :=
            insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 cu, hv0b1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hybu, hyb2⟩))
          have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem cu) hb1L hne)
          rw [card_pair hyv0.symm] at hle; omega
        rw [hsb, hb1_eq] at hubu
        rcases mem_insert.mp hubu with rfl | h2'
        · exact hv0nM hu
        · rcases mem_insert.mp h2' with rfl | h3'
          · exact hznM hu
          · exact hynM (mem_singleton.mp h3' ▸ hu)
      -- Augment `M` with `{y, u}` and `{z, w}`!
      obtain ⟨w, _, _, huw⟩ := ctx.exists_partner_of_mem_matching hM hu
      have hwM : w ∈ M.biUnion id := mem_biUnion.mpr ⟨_, huw, mem_insert_of_mem (mem_singleton_self _)⟩
      have haug := ctx.aug1_matching hM huw hyz hynM hznM (by rwa [pair_comm]) (hz_adj_all w hwM)
      have hZlt : (ctx.Z ∩ M.biUnion id).card <
          (ctx.Z ∩ (insert ({z, w} : Finset (Fin 13))
            (insert ({y, u} : Finset (Fin 13)) (M.erase {u, w}))).biUnion id).card := by
        rw [haug.2.2]
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro x hx
          exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
            mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hx).2)⟩
        · intro heq
          have hzin : z ∈ ctx.Z ∩ insert z (insert y (M.biUnion id)) :=
            mem_inter.mpr ⟨hz, mem_insert_self _ _⟩
          rw [← heq] at hzin; exact hznM (mem_inter.mp hzin).2
      exact absurd (hmax _ haug.1) (not_le_of_gt (ctx.matchScore_lt_of_Z_lt hM hZlt))
    have hle := card_le_card hVM_sub_Out
    rw [hVM4, ctx.card_Out] at hle; omega
  · -- Case `M.card = 3`: `|VM| = 6`, so `W5 \ VM = {z}`, `v0 ∈ VM`
    have hVM6 : (M.biUnion id).card = 6 := by rw [ctx.card_biUnion_matching hM, hM3]
    have hVM_sub_W5 : M.biUnion id ⊆ ctx.W5 := fun x hx => by
      obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact (mem_filter.mp (hM.1 heM)).2 hxe
    have hWdiff1 : (ctx.W5 \ M.biUnion id).card = 1 := by
      have h := card_sdiff_add_card_eq_card hVM_sub_W5
      rw [ctx.card_W5, hVM6] at h; omega
    have hv0M : ctx.v0 ∈ M.biUnion id := by
      by_contra h
      have hsub : ({z, ctx.v0} : Finset (Fin 13)) ⊆ ctx.W5 \ M.biUnion id :=
        insert_subset (mem_sdiff.mpr ⟨hzW, hznM⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ctx.v0_mem_W5, h⟩))
      have hle := card_le_card hsub
      rw [card_pair (mem_erase.mp hzW').1, hWdiff1] at hle; omega
    obtain ⟨u, hv0u_ne, huW, hv0u_M⟩ := ctx.exists_partner_of_mem_matching hM hv0M
    have huW' : u ∈ ctx.W5' := mem_erase.mpr ⟨hv0u_ne.symm, huW⟩
    have huO : u ∈ ctx.Out := (ctx.v0_pair_mem_K5_iff huW').mp (hM.1 hv0u_M)
    -- `{z, u} ∉ K5` (else swap `{v0, u}` to `{z, u}`)
    have hzu_nK : ({z, u} : Finset (Fin 13)) ∉ ctx.K5 := by
      intro hzuK
      have hsw := ctx.swap1_matching hM hv0u_M hznM hzuK
      have hZlt : (ctx.Z ∩ M.biUnion id).card <
          (ctx.Z ∩ (insert ({z, u} : Finset (Fin 13)) (M.erase {ctx.v0, u})).biUnion id).card := by
        rw [hsw.2.2]; exact hZ_swap_lt ctx.v0_notMem_Z
      exact absurd (hmax _ hsw.1) (not_le_of_gt (ctx.matchScore_lt_of_Z_lt hM hZlt))
    have hzu_ne : z ≠ u := fun h => hznM (h ▸ mem_biUnion.mpr ⟨_, hv0u_M, mem_insert_of_mem (mem_singleton_self _)⟩)
    obtain ⟨bz, hbzL, hzbz, hubz⟩ :=
      not_not.mp ((ctx.pair_mem_K5_iff hzu_ne hzW huW).not.mp hzu_nK)
    have hv0_nbz : ctx.v0 ∉ bz := fun hv0bz => by
      have h1 : bz ∈ univ.image ctx.sOf := by
        rw [← ctx.star_filter_eq]; exact mem_filter.mpr ⟨hbzL, hv0bz⟩
      obtain ⟨c, _, rfl⟩ := mem_image.mp h1
      exact (mem_sdiff.mp huO).2 (mem_biUnion.mpr ⟨c, mem_univ _, mem_erase.mpr ⟨hv0u_ne.symm, hubz⟩⟩)
    -- Hence `z ∈ Out` (since `z ∈ Vstar` would give `d3 z ≥ 2`)!
    have hzO : z ∈ ctx.Out := by
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hzW').1, mem_univ _⟩, ?_⟩
      intro hzV
      obtain ⟨cz, _, hzsc⟩ := mem_biUnion.mp hzV
      have hne : ctx.sOf cz ≠ bz := fun h => hv0_nbz (h ▸ ctx.hsOf_v0 cz)
      have hsub : ({ctx.sOf cz, bz} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => z ∈ b :=
        insert_subset (mem_filter.mpr ⟨ctx.hsOf_mem cz, (mem_erase.mp hzsc).2⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hbzL, hzbz⟩))
      have hle := card_le_card hsub; rw [card_pair hne] at hle; change 2 ≤ ctx.d3 z at hle; omega
    -- So `Out = {z, u}`!
    have hOut_eq : ctx.Out = {z, u} :=
      (eq_of_subset_of_card_le (insert_subset hzO (singleton_subset_iff.mpr huO))
        (by rw [card_pair hzu_ne, ctx.card_Out])).symm
    -- `bz` has 1 third vertex `w` (`bz.erase z |>.erase u`). Among the 2 edges of `M.erase {v0, u}`,
    -- at least one edge `e = {a, b}` is disjoint from `bz`!
    have hbz_rem1 : ((bz.erase z).erase u).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hzu_ne.symm, hubz⟩),
        card_erase_of_mem hzbz, ctx.card3 hbzL]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hbz_rem1
    have hMrem2 : (M.erase {ctx.v0, u}).card = 2 := by rw [card_erase_of_mem hv0u_M, hM3]
    have hex_e : ∃ e ∈ M.erase {ctx.v0, u}, w ∉ e := by
      by_contra hall; push Not at hall
      obtain ⟨e1, e2, he12, hMeq⟩ := card_eq_two.mp hMrem2
      have h1 : e1 ∈ M.erase {ctx.v0, u} := hMeq ▸ mem_insert_self _ _
      have h2 : e2 ∈ M.erase {ctx.v0, u} := hMeq ▸ mem_insert_of_mem (mem_singleton_self _)
      exact disjoint_left.mp (hM.2 e1 (mem_of_mem_erase h1) e2 (mem_of_mem_erase h2) he12)
        (hall e1 h1) (hall e2 h2)
    obtain ⟨e, heM', hwn_e⟩ := hex_e
    have heM : e ∈ M := mem_of_mem_erase heM'
    have he_ne : e ≠ {ctx.v0, u} := (mem_erase.mp heM').1
    obtain ⟨a, b, hab_ne, haW, hbW, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 heM)
    have hdisj_e : Disjoint ({a, b} : Finset (Fin 13)) {ctx.v0, u} := hM.2 _ heM _ hv0u_M he_ne
    have ha_ne_v0 : a ≠ ctx.v0 := fun h =>
      disjoint_left.mp hdisj_e (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have ha_ne_u : a ≠ u := fun h =>
      disjoint_left.mp hdisj_e (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hb_ne_u : b ≠ u := fun h =>
      disjoint_left.mp hdisj_e (mem_insert_of_mem (mem_singleton_self _))
        (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have ha_ne_z : a ≠ z := fun h => hznM (h ▸ mem_biUnion.mpr ⟨_, heM, mem_insert_self _ _⟩)
    have hb_ne_z : b ≠ z := fun h =>
      hznM (h ▸ mem_biUnion.mpr ⟨_, heM, mem_insert_of_mem (mem_singleton_self _)⟩)
    have ha_nbz : a ∉ bz := fun habz => by
      have ha_in : a ∈ (bz.erase z).erase u := mem_erase.mpr ⟨ha_ne_u, mem_erase.mpr ⟨ha_ne_z, habz⟩⟩
      rw [hw_eq, mem_singleton] at ha_in
      exact hwn_e (ha_in ▸ mem_insert_self _ _)
    have hb_nbz : b ∉ bz := fun hbbz => by
      have hb_in : b ∈ (bz.erase z).erase u := mem_erase.mpr ⟨hb_ne_u, mem_erase.mpr ⟨hb_ne_z, hbbz⟩⟩
      rw [hw_eq, mem_singleton] at hb_in
      exact hwn_e (hb_in ▸ mem_insert_of_mem (mem_singleton_self _))
    -- `bz` is the unique triple containing `z`, so `{z, b} ∈ K5`!
    have hzb_K : ({z, b} : Finset (Fin 13)) ∈ ctx.K5 := by
      rw [ctx.pair_mem_K5_iff hb_ne_z.symm hzW hbW]
      rintro ⟨b', hb'L, hzb', hbb'⟩
      have hb'_eq : b' = bz := by
        by_contra hne
        have hsub : ({b', bz} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => z ∈ b :=
          insert_subset (mem_filter.mpr ⟨hb'L, hzb'⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hbzL, hzbz⟩))
        have hle := card_le_card hsub; rw [card_pair hne] at hle; change 2 ≤ ctx.d3 z at hle; omega
      exact hb_nbz (hb'_eq ▸ hbb')
    -- Hence `a ∈ Z` (else swap `{a, b}` to `{z, b}`)!
    have haZ : a ∈ ctx.Z := by
      by_contra hanZ
      have hsw := ctx.swap1_matching hM heM hznM hzb_K
      have hZlt : (ctx.Z ∩ M.biUnion id).card <
          (ctx.Z ∩ (insert ({z, b} : Finset (Fin 13)) (M.erase {a, b})).biUnion id).card := by
        rw [hsw.2.2]; exact hZ_swap_lt hanZ
      exact absurd (hmax _ hsw.1) (not_le_of_gt (ctx.matchScore_lt_of_Z_lt hM hZlt))
    -- Since `Out = {z, u}` and `a ≠ z, u, v0`, `a ∈ Vstar` with `d3 a = 1`, so `{u, a} ∈ K5`!
    have haV : a ∈ ctx.Vstar := by
      by_contra hanV
      have haO : a ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha_ne_v0, mem_univ _⟩, hanV⟩
      rw [hOut_eq] at haO
      rcases mem_insert.mp haO with rfl | h2
      · exact ha_ne_z rfl
      · exact ha_ne_u (mem_singleton.mp h2)
    have hua_K : ({u, a} : Finset (Fin 13)) ∈ ctx.K5 := by
      rw [ctx.pair_mem_K5_iff ha_ne_u.symm huW haW]
      rintro ⟨b', hb'L, hub', hab'⟩
      obtain ⟨ca, _, haca⟩ := mem_biUnion.mp haV
      have hb'_eq : b' = ctx.sOf ca := by
        by_contra hne
        have hsub : ({b', ctx.sOf ca} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => a ∈ b :=
          insert_subset (mem_filter.mpr ⟨hb'L, hab'⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hsOf_mem ca, (mem_erase.mp haca).2⟩))
        have hle := card_le_card hsub; rw [card_pair hne] at hle
        have had1 : ctx.d3 a ≤ 1 := (mem_filter.mp haZ).2
        change 2 ≤ ctx.d3 a at hle; omega
      rw [hb'_eq] at hub'
      exact (mem_sdiff.mp huO).2 (mem_biUnion.mpr ⟨ca, mem_univ _, mem_erase.mpr ⟨hv0u_ne.symm, hub'⟩⟩)
    -- Swap `{v0, u}, {a, b}` -> `{u, a}, {z, b}` (drops `v0 ∉ Z`, adds `z ∈ Z`)!
    have hsw2 := ctx.swap2_matching hM hv0u_M heM he_ne.symm hznM hua_K hzb_K
    have hZlt : (ctx.Z ∩ M.biUnion id).card <
        (ctx.Z ∩ (insert ({z, b} : Finset (Fin 13))
          (insert ({u, a} : Finset (Fin 13)) ((M.erase {ctx.v0, u}).erase {a, b}))).biUnion id).card := by
      rw [hsw2.2.2]; exact hZ_swap_lt ctx.v0_notMem_Z
    exact absurd (hmax _ hsw2.1) (not_le_of_gt (ctx.matchScore_lt_of_Z_lt hM hZlt))


lemma aug2_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {x1 y1 x2 y2 c d : Fin 13}
    (he1 : ({x1, y1} : Finset (Fin 13)) ∈ M) (he2 : ({x2, y2} : Finset (Fin 13)) ∈ M)
    (hne12 : ({x1, y1} : Finset (Fin 13)) ≠ {x2, y2}) (hcd : c ≠ d)
    (hc : c ∉ M.biUnion id) (hd : d ∉ M.biUnion id)
    (hcx1 : ({c, x1} : Finset (Fin 13)) ∈ ctx.K5)
    (hy1x2 : ({y1, x2} : Finset (Fin 13)) ∈ ctx.K5)
    (hdy2 : ({d, y2} : Finset (Fin 13)) ∈ ctx.K5) :
    let M' := insert ({d, y2} : Finset (Fin 13))
      (insert ({y1, x2} : Finset (Fin 13))
        (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2})))
    ctx.IsK5Matching M' ∧ M'.card = M.card + 1 ∧
    M'.biUnion id = insert d (insert c (M.biUnion id)) := by
  intro M'
  have hdisj_e : Disjoint ({x1, y1} : Finset (Fin 13)) {x2, y2} := hM.2 _ he1 _ he2 hne12
  have hne_1 : x1 ≠ y1 := by
    obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 he1)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
  have hne_2 : x2 ≠ y2 := by
    obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 he2)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
  have hx1_ne_x2 : x1 ≠ x2 := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
  have hx1_ne_y2 : x1 ≠ y2 := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hy1_ne_x2 : y1 ≠ x2 := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
  have hy1_ne_y2 : y1 ≠ y2 := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_of_mem (mem_singleton_self _))
      (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hx1M : x1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he1, mem_insert_self _ _⟩
  have hy1M : y1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he1, mem_insert_of_mem (mem_singleton_self _)⟩
  have hx2M : x2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he2, mem_insert_self _ _⟩
  have hy2M : y2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he2, mem_insert_of_mem (mem_singleton_self _)⟩
  have hrm1 := ctx.biUnion_erase_matching hM he1
  have he2' : ({x2, y2} : Finset (Fin 13)) ∈ M.erase {x1, y1} := mem_erase.mpr ⟨hne12.symm, he2⟩
  have hrm2 := ctx.biUnion_erase_matching hrm1.1 he2'
  have hc0 : c ∉ ((M.erase {x1, y1}).erase {x2, y2}).biUnion id := by
    rw [hrm2.2, hrm1.2]; simp [hc]
  have hx10 : x1 ∉ ((M.erase {x1, y1}).erase {x2, y2}).biUnion id := by
    rw [hrm2.2, hrm1.2]; simp
  have hi1 := ctx.isK5Matching_insert hrm2.1 hcx1 hc0 hx10
  have hy11 : y1 ∉ (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2})).biUnion id := by
    rw [hi1.2, hrm2.2, hrm1.2]
    simp only [mem_insert, mem_sdiff, mem_singleton, not_or]
    exact ⟨fun h => hc (h ▸ hy1M), hne_1.symm, fun h => h.1.2.2 trivial⟩
  have hx21 : x2 ∉ (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2})).biUnion id := by
    rw [hi1.2, hrm2.2, hrm1.2]
    simp only [mem_insert, mem_sdiff, mem_singleton, not_or]
    exact ⟨fun h => hc (h ▸ hx2M), hx1_ne_x2.symm, fun h => h.2.1 trivial⟩
  have hi2 := ctx.isK5Matching_insert hi1.1 hy1x2 hy11 hx21
  have hd2 : d ∉ (insert ({y1, x2} : Finset (Fin 13))
      (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2}))).biUnion id := by
    rw [hi2.2, hi1.2, hrm2.2, hrm1.2]
    simp only [mem_insert, mem_sdiff, not_or]
    exact ⟨fun h => hd (h ▸ hy1M), fun h => hd (h ▸ hx2M), hcd.symm, fun h => hd (h ▸ hx1M), fun h => hd h.1.1⟩
  have hy22 : y2 ∉ (insert ({y1, x2} : Finset (Fin 13))
      (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2}))).biUnion id := by
    rw [hi2.2, hi1.2, hrm2.2, hrm1.2]
    simp only [mem_insert, mem_sdiff, mem_singleton, not_or]
    exact ⟨hy1_ne_y2.symm, hne_2.symm, fun h => hc (h ▸ hy2M), hx1_ne_y2.symm, fun h => h.2.2 trivial⟩
  have hi3 := ctx.isK5Matching_insert hi2.1 hdy2 hd2 hy22
  have h1nm : ({c, x1} : Finset (Fin 13)) ∉ (M.erase {x1, y1}).erase {x2, y2} := fun h =>
    hc0 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  have h2nm : ({y1, x2} : Finset (Fin 13)) ∉ insert ({c, x1} : Finset (Fin 13))
      ((M.erase {x1, y1}).erase {x2, y2}) := fun h =>
    hy11 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  have h3nm : ({d, y2} : Finset (Fin 13)) ∉ insert ({y1, x2} : Finset (Fin 13))
      (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2})) := fun h =>
    hd2 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  refine ⟨hi3.1, ?_, ?_⟩
  · rw [card_insert_of_notMem h3nm, card_insert_of_notMem h2nm, card_insert_of_notMem h1nm,
      card_erase_of_mem he2', card_erase_of_mem he1]
    have h2 : 2 ≤ M.card := by
      have hsub : ({({x1, y1} : Finset (Fin 13)), {x2, y2}} : Finset _) ⊆ M :=
        insert_subset he1 (singleton_subset_iff.mpr he2)
      have := card_le_card hsub; rwa [card_pair hne12] at this
    omega
  · rw [hi3.2, hi2.2, hi1.2, hrm2.2, hrm1.2]
    ext z; simp only [mem_insert, mem_sdiff, mem_singleton]
    by_cases hzd : z = d; · subst hzd; simp
    by_cases hzc : z = c; · subst hzc; simp
    by_cases hzx1 : z = x1; · subst hzx1; simp [hx1M]
    by_cases hzy1 : z = y1; · subst hzy1; simp [hy1M]
    by_cases hzx2 : z = x2; · subst hzx2; simp [hx2M]
    by_cases hzy2 : z = y2; · subst hzy2; simp [hy2M]
    simp [hzd, hzc, hzx1, hzy1, hzx2, hzy2]


lemma isolated_3A5_structure (ctx : Bal6Ctx) {C : Finset (Fin 13)}
    (hCA : C ⊆ ctx.A5) (hC3 : C.card = 3)
    (hno : ∀ c ∈ C, ∀ d ∈ ctx.W5 \ C, ({c, d} : Finset (Fin 13)) ∉ ctx.K5) :
    let D := ctx.W5 \ C
    ctx.v0 ∈ D ∧ C ⊆ ctx.Vstar ∧ D.erase ctx.v0 ⊆ ctx.Vstar ∧
    ctx.Out ⊆ ctx.Ulast ∧ ctx.Z = ∅ ∧
    (∀ c ∈ C, ctx.d3 c = 2) ∧
    (∀ x ∈ D.erase ctx.v0, ∀ y ∈ D.erase ctx.v0, x ≠ y →
      ∃ c ∈ C, ({c, x, y} : Finset (Fin 13)) ∈ ctx.L3) ∧
    (∀ x ∈ D, ∀ y ∈ D, ({x, y} : Finset (Fin 13)) ∉ ctx.K5) := by
  intro D
  have hCW : C ⊆ ctx.W5 := fun c hc => (mem_erase.mp (mem_inter.mp (hCA hc)).2).2
  have hv0nC : ctx.v0 ∉ C := fun h => ctx.v0_notMem_A5 (hCA h)
  have hv0D : ctx.v0 ∈ D := mem_sdiff.mpr ⟨ctx.v0_mem_W5, hv0nC⟩
  have hD4 : D.card = 4 := by
    have h := card_sdiff_add_card_eq_card hCW
    rw [ctx.card_W5, hC3] at h; dsimp only [D]; omega
  have hD'3 : (D.erase ctx.v0).card = 3 := by rw [card_erase_of_mem hv0D, hD4]
  -- Every `c ∈ C` is `N3`-adjacent to every `d ∈ D`!
  have hcd_N3 : ∀ c ∈ C, ∀ d ∈ D, ∃ b ∈ ctx.L3, c ∈ b ∧ d ∈ b := fun c hc d hd => by
    have hne : c ≠ d := fun h => (mem_sdiff.mp hd).2 (h ▸ hc)
    exact not_not.mp ((ctx.pair_mem_K5_iff hne (hCW hc) (mem_sdiff.mp hd).1).not.mp (hno c hc d hd))
  -- Since `v0 ∈ D`, every `c ∈ C` is in `Vstar`!
  have hCV : C ⊆ ctx.Vstar := by
    intro c hc
    obtain ⟨b, hbL, hcb, hv0b⟩ := hcd_N3 c hc ctx.v0 hv0D
    have h1 : b ∈ univ.image ctx.sOf := by
      rw [← ctx.star_filter_eq]; exact mem_filter.mpr ⟨hbL, hv0b⟩
    obtain ⟨col, _, rfl⟩ := mem_image.mp h1
    exact mem_biUnion.mpr ⟨col, mem_univ _, mem_erase.mpr ⟨fun h => hv0nC (h ▸ hc), hcb⟩⟩
  -- Every `c ∈ C` has `D ⊆ N3 c`, hence `4 ≤ (N3 c).card`, hence `d3 c = 2`!
  have hCd2 : ∀ c ∈ C, ctx.d3 c = 2 := fun c hc => by
    have hsub : D ⊆ ctx.N3 c := fun d hd =>
      mem_filter.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hd).2 (h ▸ hc), hcd_N3 c hc d hd⟩
    have h4 : 4 ≤ (ctx.N3 c).card := hD4 ▸ card_le_card hsub
    have hle := ctx.N3_card_le c
    have hd2 : ctx.d3 c ≤ 2 := (mem_filter.mp (mem_inter.mp (hCA hc)).1).2
    omega
  -- For each `c ∈ C`, its 2 triples are `sOf (col c)` (hitting `v0` + 1 vertex `p(c) ∈ D'`)
  -- and ONE non-star triple `B(c) = {c} ∪ (D' \ {p(c)})`!
  have hC_decomp : ∀ c ∈ C, ∃ (col : Fin 5) (p : Fin 13),
      p ∈ D.erase ctx.v0 ∧ ctx.sOf col = {ctx.v0, c, p} ∧
      ∃ B ∈ ctx.L3, ctx.v0 ∉ B ∧ B = insert c ((D.erase ctx.v0).erase p) := by
    intro c hc
    obtain ⟨col, _, hcs⟩ := mem_biUnion.mp (hCV hc)
    have hcs_mem : ctx.sOf col ∈ ctx.L3.filter fun b => c ∈ b :=
      mem_filter.mpr ⟨ctx.hsOf_mem col, (mem_erase.mp hcs).2⟩
    have hf2 : (ctx.L3.filter fun b => c ∈ b).card = 2 := hCd2 c hc
    have hf1 : ((ctx.L3.filter fun b => c ∈ b).erase (ctx.sOf col)).card = 1 := by
      rw [card_erase_of_mem hcs_mem, hf2]
    obtain ⟨B, hBeq⟩ := card_eq_one.mp hf1
    have hB_in : B ∈ (ctx.L3.filter fun b => c ∈ b).erase (ctx.sOf col) :=
      hBeq ▸ mem_singleton_self B
    have hB_ne : B ≠ ctx.sOf col := (mem_erase.mp hB_in).1
    have hBL : B ∈ ctx.L3 := (mem_filter.mp (mem_erase.mp hB_in).2).1
    have hcB : c ∈ B := (mem_filter.mp (mem_erase.mp hB_in).2).2
    have hv0nB : ctx.v0 ∉ B := fun hv0B => by
      have hsub : ({ctx.v0, c} : Finset (Fin 13)) ⊆ B ∩ ctx.sOf col :=
        insert_subset (mem_inter.mpr ⟨hv0B, ctx.hsOf_v0 col⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hcB, (mem_erase.mp hcs).2⟩))
      have hle := (card_le_card hsub).trans (ctx.hlin3 hBL (ctx.hsOf_mem col) hB_ne)
      rw [card_pair (mem_erase.mp hcs).1.symm] at hle; omega
    -- `D' ⊆ (sOf col \ {v0, c}) ∪ (B \ {c})` (card ≤ 1 + 2 = 3 = |D'|)!
    have hD'sub : D.erase ctx.v0 ⊆ ((ctx.sOf col).erase ctx.v0).erase c ∪ (B.erase c) := by
      intro d hd
      rcases mem_erase.mp hd with ⟨hdv0, hdD⟩
      obtain ⟨b, hbL, hcb, hdb⟩ := hcd_N3 c hc d hdD
      have hbf : b ∈ ctx.L3.filter fun b => c ∈ b := mem_filter.mpr ⟨hbL, hcb⟩
      by_cases hb_eq : b = ctx.sOf col
      · rw [hb_eq] at hdb
        exact mem_union_left _ (mem_erase.mpr ⟨fun h => (mem_sdiff.mp hdD).2 (h ▸ hc),
          mem_erase.mpr ⟨hdv0, hdb⟩⟩)
      · have hbB : b = B := by
          have : b ∈ (ctx.L3.filter fun b => c ∈ b).erase (ctx.sOf col) :=
            mem_erase.mpr ⟨hb_eq, hbf⟩
          rw [hBeq, mem_singleton] at this; exact this
        rw [hbB] at hdb
        exact mem_union_right _ (mem_erase.mpr ⟨fun h => (mem_sdiff.mp hdD).2 (h ▸ hc), hdb⟩)
    have h1c : (((ctx.sOf col).erase ctx.v0).erase c).card = 1 := by
      rw [card_erase_of_mem hcs, card_erase_of_mem (ctx.hsOf_v0 col), ctx.card3 (ctx.hsOf_mem col)]
    have h2c : (B.erase c).card = 2 := by rw [card_erase_of_mem hcB, ctx.card3 hBL]
    obtain ⟨p, hpeq⟩ := card_eq_one.mp h1c
    have huc : (((ctx.sOf col).erase ctx.v0).erase c ∪ (B.erase c)).card ≤ 3 :=
      (card_union_le _ _).trans (by omega)
    have hD'eq : D.erase ctx.v0 = ((ctx.sOf col).erase ctx.v0).erase c ∪ (B.erase c) :=
      eq_of_subset_of_card_le hD'sub (by omega)
    have hp_in : p ∈ ((ctx.sOf col).erase ctx.v0).erase c := hpeq ▸ mem_singleton_self p
    have hpD' : p ∈ D.erase ctx.v0 := hD'eq.symm ▸ mem_union_left _ hp_in
    have hp_nB : p ∉ B.erase c := by
      intro hpB
      have hcard_lt : (((ctx.sOf col).erase ctx.v0).erase c ∪ (B.erase c)).card ≤ 2 := by
        rw [hpeq, singleton_union, insert_eq_of_mem hpB, h2c]
      rw [← hD'eq, hD'3] at hcard_lt; omega
    have hBeq_er : B.erase c = (D.erase ctx.v0).erase p := by
      rw [hD'eq, hpeq, singleton_union, erase_insert hp_nB]
    have hB_eq : B = insert c ((D.erase ctx.v0).erase p) := by
      rw [← hBeq_er, insert_erase hcB]
    have hsOf_eq : ctx.sOf col = {ctx.v0, c, p} := by
      have hp_mem : p ∈ ctx.sOf col := (mem_erase.mp (mem_erase.mp hp_in).2).2
      have hpc : p ≠ c := (mem_erase.mp hp_in).1
      have hpv0 : p ≠ ctx.v0 := (mem_erase.mp (mem_erase.mp hp_in).2).1
      have hcv0 : c ≠ ctx.v0 := (mem_erase.mp hcs).1
      refine (eq_of_subset_of_card_le
        (insert_subset (ctx.hsOf_v0 col) (insert_subset (mem_erase.mp hcs).2
          (singleton_subset_iff.mpr hp_mem))) ?_).symm
      rw [card_insert_of_notMem (by simp [hcv0.symm, hpv0.symm]), card_pair hpc.symm,
        ctx.card3 (ctx.hsOf_mem col)]
    exact ⟨col, p, hpD', hsOf_eq, B, hBL, hv0nB, hB_eq⟩
  -- The map `c ↦ p(c)` from `C` (size 3) to `D'` (size 3) is INJECTIVE (distinct `c1, c2` can't share `p`!)
  let pOf : Fin 13 → Fin 13 := fun c => if h : c ∈ C then (hC_decomp c h).choose_spec.choose else ctx.v0
  have hpOf_mem : ∀ c ∈ C, pOf c ∈ D.erase ctx.v0 := fun c hc => by
    dsimp only [pOf]; rw [dif_pos hc]; exact (hC_decomp c hc).choose_spec.choose_spec.1
  have hpOf_inj : Set.InjOn pOf C := by
    intro c1 h1 c2 h2 heq
    have h1' : c1 ∈ C := mem_coe.mp h1
    have h2' : c2 ∈ C := mem_coe.mp h2
    dsimp only [pOf] at heq; rw [dif_pos h1', dif_pos h2'] at heq
    set col1 := (hC_decomp c1 h1').choose
    set p1 := (hC_decomp c1 h1').choose_spec.choose
    set col2 := (hC_decomp c2 h2').choose
    set p2 := (hC_decomp c2 h2').choose_spec.choose
    have hs1 := (hC_decomp c1 h1').choose_spec.choose_spec.2.1
    have hs2 := (hC_decomp c2 h2').choose_spec.choose_spec.2.1
    have hp1_ne_v0 : p1 ≠ ctx.v0 := (mem_erase.mp (hC_decomp c1 h1').choose_spec.choose_spec.1).1
    have hcol : col1 = col2 := by
      by_contra hne
      have hsub : ({ctx.v0, p1} : Finset (Fin 13)) ⊆ ctx.sOf col1 ∩ ctx.sOf col2 :=
        insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 col1, ctx.hsOf_v0 col2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr
            ⟨hs1.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
             heq ▸ hs2.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩))
      have hle := (card_le_card hsub).trans
        (ctx.hlin3 (ctx.hsOf_mem col1) (ctx.hsOf_mem col2) (fun h => hne (ctx.sOf_inj h)))
      rw [card_pair hp1_ne_v0.symm] at hle; omega
    have hs1' : ctx.sOf col1 = {ctx.v0, c1, p1} := hs1
    have hs2' : ctx.sOf col2 = {ctx.v0, c2, p2} := hs2
    rw [hcol] at hs1'
    rw [hs1'] at hs2'
    -- `{v0, c1, p1} = {v0, c2, p1}` with `c1 ≠ v0, p1` and `c2 ≠ v0, p1` implies `c1 = c2`!
    have hc1_in : c1 ∈ ({ctx.v0, c2, p2} : Finset (Fin 13)) :=
      hs2' ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hc1_ne_v0 : c1 ≠ ctx.v0 := fun h => hv0nC (h ▸ h1')
    have hp2nC : p2 ∉ C := (mem_sdiff.mp (mem_erase.mp (hC_decomp c2 h2').choose_spec.choose_spec.1).2).2
    have hc1_ne_p2 : c1 ≠ p2 := fun h => hp2nC (h ▸ h1')
    rcases mem_insert.mp hc1_in with h | h
    · exact absurd h hc1_ne_v0
    · rcases mem_insert.mp h with h | h
      · exact h
      · exact absurd (mem_singleton.mp h) hc1_ne_p2
  -- Therefore `C.image pOf = D.erase ctx.v0` (surjective onto `D'`!)
  have him_eq : C.image pOf = D.erase ctx.v0 := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨c, hcC, rfl⟩ := mem_image.mp hx; exact hpOf_mem c hcC
    · rw [card_image_of_injOn hpOf_inj, hC3, hD'3]
  -- Hence every `p ∈ D'` lies in `sOf col`, so `D' ⊆ Vstar`!
  have hD'V : D.erase ctx.v0 ⊆ ctx.Vstar := by
    intro x hx
    obtain ⟨c, hcC, rfl⟩ := mem_image.mp (him_eq.symm ▸ hx)
    dsimp only [pOf]; rw [dif_pos hcC]
    set col := (hC_decomp c hcC).choose
    set p := (hC_decomp c hcC).choose_spec.choose
    have hs := (hC_decomp c hcC).choose_spec.choose_spec.2.1
    have hpv0 : p ≠ ctx.v0 := (mem_erase.mp (hC_decomp c hcC).choose_spec.choose_spec.1).1
    exact mem_biUnion.mpr ⟨col, mem_univ _,
      mem_erase.mpr ⟨hpv0, hs.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩⟩
  -- Since `W5' = C ∪ D' ⊆ Vstar`, `Out ⊆ Ulast`!
  have hW5'_V : ctx.W5' ⊆ ctx.Vstar := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact hCV hxC
    · exact hD'V (mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_sdiff.mpr ⟨(mem_erase.mp hx).2, hxC⟩⟩)
  have hOut_Ulast : ctx.Out ⊆ ctx.Ulast := by
    intro o ho
    by_contra honU
    have hoW' : o ∈ ctx.W5' := mem_erase.mpr
      ⟨(mem_erase.mp (mem_sdiff.mp ho).1).1, mem_sdiff.mpr ⟨mem_univ _, honU⟩⟩
    exact (mem_sdiff.mp ho).2 (hW5'_V hoW')
  -- Every pair `{x, y} ⊆ D'` (`x ≠ y`) is covered by `B(c)` where `pOf c` is the 3rd element of `D'`!
  have hD'_pairs : ∀ x ∈ D.erase ctx.v0, ∀ y ∈ D.erase ctx.v0, x ≠ y →
      ∃ c ∈ C, ({c, x, y} : Finset (Fin 13)) ∈ ctx.L3 := by
    intro x hx y hy hxy
    have hrem1 : (((D.erase ctx.v0).erase x).erase y).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hD'3]
    obtain ⟨z, hzeq⟩ := card_eq_one.mp hrem1
    have hz_in : z ∈ ((D.erase ctx.v0).erase x).erase y := hzeq ▸ mem_singleton_self z
    have hzy : z ≠ y := (mem_erase.mp hz_in).1
    have hzx : z ≠ x := (mem_erase.mp (mem_erase.mp hz_in).2).1
    have hzD' : z ∈ D.erase ctx.v0 := (mem_erase.mp (mem_erase.mp hz_in).2).2
    obtain ⟨c, hcC, hpc⟩ := mem_image.mp (him_eq.symm ▸ hzD')
    dsimp only [pOf] at hpc; rw [dif_pos hcC] at hpc
    obtain ⟨B, hBL, _, hBeq⟩ := (hC_decomp c hcC).choose_spec.choose_spec.2.2
    have hD'er : (D.erase ctx.v0).erase z = {x, y} := by
      refine (eq_of_subset_of_card_le
        (insert_subset (mem_erase.mpr ⟨hzx.symm, hx⟩)
          (singleton_subset_iff.mpr (mem_erase.mpr ⟨hzy.symm, hy⟩))) ?_).symm
      rw [card_pair hxy, card_erase_of_mem hzD', hD'3]
    rw [hpc, hD'er] at hBeq
    exact ⟨c, hcC, hBeq ▸ hBL⟩
  -- Every `x ∈ D'` has `d3 x ≥ 3` (1 star triple + 2 non-star triples with the other 2 of `D'`), so `Z = ∅`!
  have hD'_d3 : ∀ x ∈ D.erase ctx.v0, 3 ≤ ctx.d3 x := by
    intro x hx
    have hrem2 : ((D.erase ctx.v0).erase x).card = 2 := by rw [card_erase_of_mem hx, hD'3]
    obtain ⟨y1, y2, hy12, hreq⟩ := card_eq_two.mp hrem2
    have hy1_in : y1 ∈ (D.erase ctx.v0).erase x := hreq ▸ mem_insert_self _ _
    have hy2_in : y2 ∈ (D.erase ctx.v0).erase x := hreq ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨c1, hc1C, hB1⟩ := hD'_pairs x hx y1 (mem_erase.mp hy1_in).2 (mem_erase.mp hy1_in).1.symm
    obtain ⟨c2, hc2C, hB2⟩ := hD'_pairs x hx y2 (mem_erase.mp hy2_in).2 (mem_erase.mp hy2_in).1.symm
    obtain ⟨col, _, hxs⟩ := mem_biUnion.mp (hD'V hx)
    have hv0_nB1 : ctx.v0 ∉ ({c1, x, y1} : Finset (Fin 13)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hv0nC (h ▸ hc1C), (mem_erase.mp hx).1.symm,
        (mem_erase.mp (mem_erase.mp hy1_in).2).1.symm⟩
    have hv0_nB2 : ctx.v0 ∉ ({c2, x, y2} : Finset (Fin 13)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hv0nC (h ▸ hc2C), (mem_erase.mp hx).1.symm,
        (mem_erase.mp (mem_erase.mp hy2_in).2).1.symm⟩
    have hs_ne1 : ctx.sOf col ≠ {c1, x, y1} := fun h => hv0_nB1 (h ▸ ctx.hsOf_v0 col)
    have hs_ne2 : ctx.sOf col ≠ {c2, x, y2} := fun h => hv0_nB2 (h ▸ ctx.hsOf_v0 col)
    have hB1_ne2 : ({c1, x, y1} : Finset (Fin 13)) ≠ {c2, x, y2} := by
      intro heq
      have hy1_in2 : y1 ∈ ({c2, x, y2} : Finset (Fin 13)) :=
        heq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have hy1_ne_c2 : y1 ≠ c2 := fun h =>
        (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hy1_in).2).2).2 (h ▸ hc2C)
      rcases mem_insert.mp hy1_in2 with h | h
      · exact hy1_ne_c2 h
      · rcases mem_insert.mp h with h | h
        · exact (mem_erase.mp hy1_in).1 h
        · exact hy12 (mem_singleton.mp h)
    have hsub3 : ({ctx.sOf col, {c1, x, y1}, {c2, x, y2}} : Finset (Finset (Fin 13))) ⊆
        ctx.L3.filter fun b => x ∈ b :=
      insert_subset (mem_filter.mpr ⟨ctx.hsOf_mem col, (mem_erase.mp hxs).2⟩)
        (insert_subset (mem_filter.mpr ⟨hB1, mem_insert_of_mem (mem_insert_self _ _)⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hB2, mem_insert_of_mem (mem_insert_self _ _)⟩)))
    have hle := card_le_card hsub3
    rw [card_insert_of_notMem (by simp [hs_ne1, hs_ne2]), card_pair hB1_ne2] at hle
    exact hle
  have hZ_empty : ctx.Z = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    rcases mem_filter.mp hv with ⟨hvW', hvd1⟩
    by_cases hvC : v ∈ C
    · have := hCd2 v hvC; omega
    · have hvD' : v ∈ D.erase ctx.v0 :=
        mem_erase.mpr ⟨(mem_erase.mp hvW').1, mem_sdiff.mpr ⟨(mem_erase.mp hvW').2, hvC⟩⟩
      have := hD'_d3 v hvD'; omega
  -- Finally, `D` is an independent set in `K5`!
  have hD_IS : ∀ x ∈ D, ∀ y ∈ D, ({x, y} : Finset (Fin 13)) ∉ ctx.K5 := by
    intro x hx y hy hxyK
    have hne : x ≠ y := by
      obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair hxyK
      intro h; subst h; rw [pair_eq_singleton] at heq
      have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
    rw [ctx.pair_mem_K5_iff hne (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1] at hxyK
    by_cases hxv0 : x = ctx.v0
    · subst hxv0
      have hyD' : y ∈ D.erase ctx.v0 := mem_erase.mpr ⟨hne.symm, hy⟩
      obtain ⟨col, _, hys⟩ := mem_biUnion.mp (hD'V hyD')
      exact hxyK ⟨ctx.sOf col, ctx.hsOf_mem col, ctx.hsOf_v0 col, (mem_erase.mp hys).2⟩
    · by_cases hyv0 : y = ctx.v0
      · subst hyv0
        have hxD' : x ∈ D.erase ctx.v0 := mem_erase.mpr ⟨hxv0, hx⟩
        obtain ⟨col, _, hxs⟩ := mem_biUnion.mp (hD'V hxD')
        exact hxyK ⟨ctx.sOf col, ctx.hsOf_mem col, (mem_erase.mp hxs).2, ctx.hsOf_v0 col⟩
      · obtain ⟨c, _, hB⟩ := hD'_pairs x (mem_erase.mpr ⟨hxv0, hx⟩) y (mem_erase.mpr ⟨hyv0, hy⟩) hne
        exact hxyK ⟨{c, x, y}, hB, mem_insert_of_mem (mem_insert_self _ _),
          mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
  exact ⟨hv0D, hCV, hD'V, hOut_Ulast, hZ_empty, hCd2, hD'_pairs, hD_IS⟩


lemma A5_sdiff_VM5_le_1 (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M) :
    (ctx.A5 \ M.biUnion id).card ≤ 1 := by
  have hZsub : ctx.Z ⊆ M.biUnion id := ctx.Z_subset_VM5 hM hmax
  by_contra hgt; push Not at hgt
  obtain ⟨a1, ha1, a2, ha2, hne12⟩ := one_lt_card.mp hgt
  rcases mem_sdiff.mp ha1 with ⟨ha1A, ha1nM⟩
  rcases mem_sdiff.mp ha2 with ⟨ha2A, ha2nM⟩
  have hVM_sub_W5 : M.biUnion id ⊆ ctx.W5 := fun x hx => by
    obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact (mem_filter.mp (hM.1 heM)).2 hxe
  -- No `K5`-edge lies inside `W5 \ M.biUnion id`
  have hIS_out : ∀ x ∈ ctx.W5 \ M.biUnion id, ∀ y ∈ ctx.W5 \ M.biUnion id,
      ({x, y} : Finset (Fin 13)) ∉ ctx.K5 := by
    intro x hx y hy hxyK
    have hi := ctx.isK5Matching_insert hM hxyK (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
    have hsubM : M.biUnion id ⊆ (insert ({x, y} : Finset (Fin 13)) M).biUnion id := by
      rw [hi.2]; intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
    have hZle : (ctx.Z ∩ M.biUnion id).card ≤
        (ctx.Z ∩ (insert ({x, y} : Finset (Fin 13)) M).biUnion id).card :=
      card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
    have hAle : (ctx.A5 ∩ M.biUnion id).card ≤
        (ctx.A5 ∩ (insert ({x, y} : Finset (Fin 13)) M).biUnion id).card :=
      card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
    have hnm : ({x, y} : Finset (Fin 13)) ∉ M := fun h =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
    have hMlt : M.card < (insert ({x, y} : Finset (Fin 13)) M).card := by
      rw [card_insert_of_notMem hnm]; omega
    exact absurd (hmax _ hi.1) (not_le_of_gt (ctx.matchScore_lt_of_card_lt hZle hAle hMlt))
  have hN_sub : ∀ a ∈ ctx.A5 \ M.biUnion id,
      ctx.W5.filter (fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ M.biUnion id := by
    intro a ha w hw
    by_contra hwnM
    have haW : a ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp (mem_sdiff.mp ha).1).2).2
    exact hIS_out a (mem_sdiff.mpr ⟨haW, (mem_sdiff.mp ha).2⟩)
      w (mem_sdiff.mpr ⟨(mem_filter.mp hw).1, hwnM⟩) (mem_filter.mp hw).2
  have hdeg1 := ctx.deg_K5_ge_2_of_A5 ha1A
  have hdeg2 := ctx.deg_K5_ge_2_of_A5 ha2A
  have hVM_ge2 : 2 ≤ (M.biUnion id).card := hdeg1.trans (card_le_card (hN_sub a1 ha1))
  have hWdiff_ge2 : 2 ≤ (ctx.W5 \ M.biUnion id).card := by
    have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ ctx.W5 \ M.biUnion id :=
      insert_subset (mem_sdiff.mpr ⟨(mem_erase.mp (mem_inter.mp ha1A).2).2, ha1nM⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_erase.mp (mem_inter.mp ha2A).2).2, ha2nM⟩))
    have h := card_le_card hsub; rwa [card_pair hne12] at h
  have hsd := card_sdiff_add_card_eq_card hVM_sub_W5
  rw [ctx.card_W5, ctx.card_biUnion_matching hM] at hsd
  rw [ctx.card_biUnion_matching hM] at hVM_ge2
  -- Helper: augmenting on `{x, y} ∈ M` with `{c, x}` and `{d, y}` where `c ∈ {a1, a2}` or `d ∈ {a1, a2}`
  have hno_aug1_any : ∀ x y c d : Fin 13, ({x, y} : Finset (Fin 13)) ∈ M →
      c ≠ d → c ∉ M.biUnion id → d ∉ M.biUnion id → c ∈ ctx.A5 →
      ({c, x} : Finset (Fin 13)) ∈ ctx.K5 → ({d, y} : Finset (Fin 13)) ∈ ctx.K5 → False := by
    intro x y c d hxy hcd hcM hdM hcA hcx hdy
    have haug := ctx.aug1_matching hM hxy hcd hcM hdM hcx hdy
    let M' := insert ({d, y} : Finset (Fin 13)) (insert ({c, x} : Finset (Fin 13)) (M.erase {x, y}))
    have hsubM : M.biUnion id ⊆ M'.biUnion id := by
      rw [haug.2.2]; intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
    have hZle : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card :=
      card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
    have hAlt : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩, ?_⟩)
      intro heq
      have hcin : c ∈ ctx.A5 ∩ M'.biUnion id := by
        rw [haug.2.2]; exact mem_inter.mpr ⟨hcA, mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [← heq] at hcin; exact hcM (mem_inter.mp hcin).2
    exact absurd (hmax M' haug.1) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))
  have hno_aug2_any : ∀ x1 y1 x2 y2 c d : Fin 13,
      ({x1, y1} : Finset (Fin 13)) ∈ M → ({x2, y2} : Finset (Fin 13)) ∈ M →
      ({x1, y1} : Finset (Fin 13)) ≠ {x2, y2} → c ≠ d →
      c ∉ M.biUnion id → d ∉ M.biUnion id → c ∈ ctx.A5 →
      ({c, x1} : Finset (Fin 13)) ∈ ctx.K5 → ({y1, x2} : Finset (Fin 13)) ∈ ctx.K5 →
      ({d, y2} : Finset (Fin 13)) ∈ ctx.K5 → False := by
    intro x1 y1 x2 y2 c d he1 he2 hne hcd hcM hdM hcA h1 h2 h3
    have haug := ctx.aug2_matching hM he1 he2 hne hcd hcM hdM h1 h2 h3
    let M' := insert ({d, y2} : Finset (Fin 13))
      (insert ({y1, x2} : Finset (Fin 13))
        (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2})))
    have hsubM : M.biUnion id ⊆ M'.biUnion id := by
      rw [haug.2.2]; intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
    have hZle : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card :=
      card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
    have hAlt : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩, ?_⟩)
      intro heq
      have hcin : c ∈ ctx.A5 ∩ M'.biUnion id := by
        rw [haug.2.2]; exact mem_inter.mpr ⟨hcA, mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [← heq] at hcin; exact hcM (mem_inter.mp hcin).2
    exact absurd (hmax M' haug.1) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))
  have hswap1_A5 : ∀ x y c : Fin 13, ({x, y} : Finset (Fin 13)) ∈ M →
      c ∉ M.biUnion id → c ∈ ctx.A5 → ({c, y} : Finset (Fin 13)) ∈ ctx.K5 → x ∈ ctx.A5 := by
    intro x y c hxy hcM hcA hcy
    by_contra hxnA
    have hxnZ : x ∉ ctx.Z := fun h => hxnA (ctx.Z_sub_A5 h)
    have hsw := ctx.swap1_matching hM hxy hcM hcy
    have hZle : (ctx.Z ∩ M.biUnion id).card ≤
        (ctx.Z ∩ (insert ({c, y} : Finset (Fin 13)) (M.erase {x, y})).biUnion id).card := by
      rw [hsw.2.2]; refine card_le_card fun z hz => ?_
      rcases mem_inter.mp hz with ⟨hzZ, hzM⟩
      exact mem_inter.mpr ⟨hzZ, mem_insert_of_mem (mem_erase.mpr ⟨fun h => hxnZ (h ▸ hzZ), hzM⟩)⟩
    have hAlt : (ctx.A5 ∩ M.biUnion id).card <
        (ctx.A5 ∩ (insert ({c, y} : Finset (Fin 13)) (M.erase {x, y})).biUnion id).card := by
      rw [hsw.2.2]; refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, ?_⟩)
      · rcases mem_inter.mp hz with ⟨hzA, hzM⟩
        exact mem_inter.mpr ⟨hzA, mem_insert_of_mem (mem_erase.mpr ⟨fun h => hxnA (h ▸ hzA), hzM⟩)⟩
      · intro heq
        have hcin : c ∈ ctx.A5 ∩ insert c ((M.biUnion id).erase x) :=
          mem_inter.mpr ⟨hcA, mem_insert_self _ _⟩
        rw [← heq] at hcin; exact hcM (mem_inter.mp hcin).2
    exact absurd (hmax _ hsw.1) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))
  have hM12 : M.card = 1 ∨ M.card = 2 := by omega
  rcases hM12 with hM1 | hM2
  · obtain ⟨e, heq⟩ := card_eq_one.mp hM1
    have heM : e ∈ M := heq ▸ mem_singleton_self e
    obtain ⟨x, y, hxy, _, _, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 heM)
    have hVM_eq : M.biUnion id = {x, y} := by rw [heq, singleton_biUnion, id_eq]
    have hN1 : ctx.W5.filter (fun w => ({a1, w} : Finset (Fin 13)) ∈ ctx.K5) = {x, y} :=
      eq_of_subset_of_card_le (hVM_eq ▸ hN_sub a1 ha1) (by rw [card_pair hxy]; exact hdeg1)
    have hN2 : ctx.W5.filter (fun w => ({a2, w} : Finset (Fin 13)) ∈ ctx.K5) = {x, y} :=
      eq_of_subset_of_card_le (hVM_eq ▸ hN_sub a2 ha2) (by rw [card_pair hxy]; exact hdeg2)
    have hxN1 : x ∈ ctx.W5.filter (fun w => ({a1, w} : Finset (Fin 13)) ∈ ctx.K5) :=
      hN1.symm ▸ mem_insert_self _ _
    have hyN2 : y ∈ ctx.W5.filter (fun w => ({a2, w} : Finset (Fin 13)) ∈ ctx.K5) :=
      hN2.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact hno_aug1_any x y a1 a2 heM hne12 ha1nM ha2nM ha1A
      (mem_filter.mp hxN1).2 (mem_filter.mp hyN2).2
  · -- Case `M.card = 2`: `M = {{x1, y1}, {x2, y2}}`, `W5 \ VM = {a1, a2, w}`
    obtain ⟨e1, e2, he12, hMeq⟩ := card_eq_two.mp hM2
    have he1M : e1 ∈ M := hMeq ▸ mem_insert_self _ _
    have he2M : e2 ∈ M := hMeq ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨x1, y1, hxy1, hx1W, hy1W, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 he1M)
    obtain ⟨x2, y2, hxy2, hx2W, hy2W, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 he2M)
    have hdisj12 : Disjoint ({x1, y1} : Finset (Fin 13)) {x2, y2} := hM.2 _ he1M _ he2M he12
    have hx1M : x1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he1M, mem_insert_self _ _⟩
    have hy1M : y1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he1M, mem_insert_of_mem (mem_singleton_self _)⟩
    have hx2M : x2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he2M, mem_insert_self _ _⟩
    have hy2M : y2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he2M, mem_insert_of_mem (mem_singleton_self _)⟩
    have hVM_eq : M.biUnion id = {x1, y1, x2, y2} := by
      rw [hMeq, biUnion_insert, singleton_biUnion, id_eq, id_eq]; ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
    -- Helper: kill the symmetric case where `a1` hits BOTH `p1, q1` of one edge `ep` and `a2` hits BOTH `p2, q2` of the other `eq`
    have hkill_split : ∀ (p1 q1 p2 q2 : Fin 13),
        ({p1, q1} : Finset (Fin 13)) ∈ M → ({p2, q2} : Finset (Fin 13)) ∈ M →
        ({p1, q1} : Finset (Fin 13)) ≠ {p2, q2} →
        ({a1, p1} : Finset (Fin 13)) ∈ ctx.K5 → ({a1, q1} : Finset (Fin 13)) ∈ ctx.K5 →
        ({a2, p2} : Finset (Fin 13)) ∈ ctx.K5 → ({a2, q2} : Finset (Fin 13)) ∈ ctx.K5 → False := by
      intro p1 q1 p2 q2 hpM hqM hpq_ne h1p h1q h2p h2q
      have hpM' : ({q1, p1} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hpM
      have hqM' : ({q2, p2} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hqM
      have hpq_ne1 : ({q1, p1} : Finset (Fin 13)) ≠ {p2, q2} := by rw [pair_comm]; exact hpq_ne
      have hpq_ne2 : ({p1, q1} : Finset (Fin 13)) ≠ {q2, p2} := by rw [pair_comm q2 p2]; exact hpq_ne
      have hpq_ne3 : ({q1, p1} : Finset (Fin 13)) ≠ {q2, p2} := by rw [pair_comm q1 p1, pair_comm q2 p2]; exact hpq_ne
      have hp1A : p1 ∈ ctx.A5 := hswap1_A5 p1 q1 a1 hpM ha1nM ha1A h1q
      have hq1A : q1 ∈ ctx.A5 := hswap1_A5 q1 p1 a1 hpM' ha1nM ha1A h1p
      have hdisj_pq : Disjoint ({p1, q1} : Finset (Fin 13)) {p2, q2} := hM.2 _ hpM _ hqM hpq_ne
      have hp1q1_ne : p1 ≠ q1 := by
        obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hpM)
        intro h; subst h; rw [pair_eq_singleton] at heq
        have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
      have ha1_ne_p1 : a1 ≠ p1 := fun h => ha1nM (h ▸ mem_biUnion.mpr ⟨_, hpM, mem_insert_self _ _⟩)
      have ha1_ne_q1 : a1 ≠ q1 := fun h =>
        ha1nM (h ▸ mem_biUnion.mpr ⟨_, hpM, mem_insert_of_mem (mem_singleton_self _)⟩)
      let C : Finset (Fin 13) := {a1, p1, q1}
      have hCA : C ⊆ ctx.A5 := insert_subset ha1A (insert_subset hp1A (singleton_subset_iff.mpr hq1A))
      have hC3 : C.card = 3 := by
        rw [card_insert_of_notMem (by simp [ha1_ne_p1, ha1_ne_q1]), card_pair hp1q1_ne]
      have hnoC : ∀ c ∈ C, ∀ d ∈ ctx.W5 \ C, ({c, d} : Finset (Fin 13)) ∉ ctx.K5 := by
        intro c hc d hd hcdK
        have hdW : d ∈ ctx.W5 := (mem_sdiff.mp hd).1
        have hdnC : d ∉ C := (mem_sdiff.mp hd).2
        have hVM_eq' : M.biUnion id = {p1, q1, p2, q2} := by
          have hMeq' : M = {{p1, q1}, {p2, q2}} :=
            (eq_of_subset_of_card_le (insert_subset hpM (singleton_subset_iff.mpr hqM))
              (by rw [card_pair hpq_ne, hM2])).symm
          rw [hMeq', biUnion_insert, singleton_biUnion, id_eq, id_eq]; ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
        by_cases hdM : d ∈ M.biUnion id
        · have hd_p2q2 : d = p2 ∨ d = q2 := by
            rw [hVM_eq'] at hdM
            have h1 : d ≠ p1 := fun h => hdnC (h ▸ mem_insert_of_mem (mem_insert_self _ _))
            have h2 : d ≠ q1 := fun h => hdnC (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            simp only [mem_insert, mem_singleton] at hdM
            rcases hdM with rfl | rfl | rfl | rfl
            · exact absurd rfl h1
            · exact absurd rfl h2
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases mem_insert.mp hc with hc_a1 | hc'
          · rw [hc_a1] at hcdK
            rcases hd_p2q2 with hd_p2 | hd_q2
            · rw [hd_p2] at hcdK; exact hno_aug1_any p2 q2 a1 a2 hqM hne12 ha1nM ha2nM ha1A hcdK h2q
            · rw [hd_q2] at hcdK; exact hno_aug1_any q2 p2 a1 a2 hqM' hne12 ha1nM ha2nM ha1A hcdK h2p
          · rcases mem_insert.mp hc' with hc_p1 | hc''
            · rw [hc_p1] at hcdK
              rcases hd_p2q2 with hd_p2 | hd_q2
              · rw [hd_p2] at hcdK
                exact hno_aug2_any q1 p1 p2 q2 a1 a2 hpM' hqM hpq_ne1 hne12 ha1nM ha2nM ha1A h1q hcdK h2q
              · rw [hd_q2] at hcdK
                exact hno_aug2_any q1 p1 q2 p2 a1 a2 hpM' hqM' hpq_ne3 hne12 ha1nM ha2nM ha1A h1q hcdK h2p
            · rw [mem_singleton.mp hc''] at hcdK
              rcases hd_p2q2 with hd_p2 | hd_q2
              · rw [hd_p2] at hcdK
                exact hno_aug2_any p1 q1 p2 q2 a1 a2 hpM hqM hpq_ne hne12 ha1nM ha2nM ha1A h1p hcdK h2q
              · rw [hd_q2] at hcdK
                exact hno_aug2_any p1 q1 q2 p2 a1 a2 hpM hqM' hpq_ne2 hne12 ha1nM ha2nM ha1A h1p hcdK h2p
        · have hda1 : a1 ≠ d := fun h => hdnC (h ▸ mem_insert_self _ _)
          rcases mem_insert.mp hc with hc_a1 | hc'
          · rw [hc_a1] at hcdK
            exact hIS_out a1 (mem_sdiff.mpr ⟨(mem_erase.mp (mem_inter.mp ha1A).2).2, ha1nM⟩)
              d (mem_sdiff.mpr ⟨hdW, hdM⟩) hcdK
          · rcases mem_insert.mp hc' with hc_p1 | hc''
            · rw [hc_p1] at hcdK
              exact hno_aug1_any q1 p1 a1 d hpM' hda1 ha1nM hdM ha1A h1q (by rw [pair_comm]; exact hcdK)
            · rw [mem_singleton.mp hc''] at hcdK
              exact hno_aug1_any p1 q1 a1 d hpM hda1 ha1nM hdM ha1A h1p (by rw [pair_comm]; exact hcdK)
      have hiso := ctx.isolated_3A5_structure hCA hC3 hnoC
      have hp2D : p2 ∈ ctx.W5 \ C := mem_sdiff.mpr ⟨(mem_filter.mp (hM.1 hqM)).2 (mem_insert_self _ _), by
        simp only [C, mem_insert, mem_singleton, not_or]
        exact ⟨fun h => ha1nM (h ▸ mem_biUnion.mpr ⟨_, hqM, mem_insert_self _ _⟩),
          fun h => disjoint_left.mp hdisj_pq (h ▸ mem_insert_self _ _) (mem_insert_self _ _),
          fun h => disjoint_left.mp hdisj_pq (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)⟩⟩
      have hq2D : q2 ∈ ctx.W5 \ C := mem_sdiff.mpr
        ⟨(mem_filter.mp (hM.1 hqM)).2 (mem_insert_of_mem (mem_singleton_self _)), by
        simp only [C, mem_insert, mem_singleton, not_or]
        exact ⟨fun h => ha1nM (h ▸ mem_biUnion.mpr ⟨_, hqM, mem_insert_of_mem (mem_singleton_self _)⟩),
          fun h => disjoint_left.mp hdisj_pq (h ▸ mem_insert_self _ _)
            (mem_insert_of_mem (mem_singleton_self _)),
          fun h => disjoint_left.mp hdisj_pq (h ▸ mem_insert_of_mem (mem_singleton_self _))
            (mem_insert_of_mem (mem_singleton_self _))⟩⟩
      exact hiso.2.2.2.2.2.2.2 p2 hp2D q2 hq2D (hM.1 hqM)
    -- Helper: kill the symmetric case where `N(a1) = N(a2) = {p1, p2}` (`p1 ∈ e1`, `p2 ∈ e2`, `q1, q2` non-adj to `a1, a2`)
    have hkill_same : ∀ (p1 q1 p2 q2 : Fin 13),
        ({p1, q1} : Finset (Fin 13)) ∈ M → ({p2, q2} : Finset (Fin 13)) ∈ M →
        ({p1, q1} : Finset (Fin 13)) ≠ {p2, q2} →
        ({a1, p1} : Finset (Fin 13)) ∈ ctx.K5 → ({a1, p2} : Finset (Fin 13)) ∈ ctx.K5 →
        ({a2, p1} : Finset (Fin 13)) ∈ ctx.K5 → ({a2, p2} : Finset (Fin 13)) ∈ ctx.K5 → False := by
      intro p1 q1 p2 q2 hpM hqM hpq_ne h1p1 h1p2 h2p1 h2p2
      have hqM' : ({q2, p2} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hqM
      have hpq_ne2 : ({p1, q1} : Finset (Fin 13)) ≠ {q2, p2} := by rw [pair_comm q2 p2]; exact hpq_ne
      have hdisj_pq : Disjoint ({p1, q1} : Finset (Fin 13)) {p2, q2} := hM.2 _ hpM _ hqM hpq_ne
      have hq1_ne_q2 : q1 ≠ q2 := fun h =>
        disjoint_left.mp hdisj_pq (mem_insert_of_mem (mem_singleton_self _))
          (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hq1M : q1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpM, mem_insert_of_mem (mem_singleton_self _)⟩
      have hq2M : q2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hqM, mem_insert_of_mem (mem_singleton_self _)⟩
      have hq1W : q1 ∈ ctx.W5 := hVM_sub_W5 hq1M
      have hq2W : q2 ∈ ctx.W5 := hVM_sub_W5 hq2M
      let I : Finset (Fin 13) := insert q1 (insert q2 (ctx.W5 \ M.biUnion id))
      have hIW : I ⊆ ctx.W5 := insert_subset hq1W (insert_subset hq2W sdiff_subset)
      have hWdiff3 : (ctx.W5 \ M.biUnion id).card = 3 := by omega
      have hq1_nd : q1 ∉ ctx.W5 \ M.biUnion id := fun h => (mem_sdiff.mp h).2 hq1M
      have hq2_nd : q2 ∉ ctx.W5 \ M.biUnion id := fun h => (mem_sdiff.mp h).2 hq2M
      have hI5 : I.card = 5 := by
        rw [card_insert_of_notMem (by simp [hq1_ne_q2, hq1_nd]),
          card_insert_of_notMem hq2_nd, hWdiff3]
      have hq1_no : ∀ w ∈ ctx.W5 \ M.biUnion id, ({q1, w} : Finset (Fin 13)) ∉ ctx.K5 := by
        intro w hw hqwK
        have hwM : w ∉ M.biUnion id := (mem_sdiff.mp hw).2
        by_cases hwa1 : w = a1
        · have hqwK' : ({a1, q1} : Finset (Fin 13)) ∈ ctx.K5 := by rw [pair_comm, ← hwa1]; exact hqwK
          exact hno_aug1_any p1 q1 a2 a1 hpM hne12.symm ha2nM ha1nM ha2A h2p1 hqwK'
        · exact hno_aug1_any p1 q1 a1 w hpM (Ne.symm hwa1) ha1nM hwM ha1A h1p1 (by rw [pair_comm]; exact hqwK)
      have hq2_no : ∀ w ∈ ctx.W5 \ M.biUnion id, ({q2, w} : Finset (Fin 13)) ∉ ctx.K5 := by
        intro w hw hqwK
        have hwM : w ∉ M.biUnion id := (mem_sdiff.mp hw).2
        by_cases hwa1 : w = a1
        · have hqwK' : ({a1, q2} : Finset (Fin 13)) ∈ ctx.K5 := by rw [pair_comm, ← hwa1]; exact hqwK
          exact hno_aug1_any p2 q2 a2 a1 hqM hne12.symm ha2nM ha1nM ha2A h2p2 hqwK'
        · exact hno_aug1_any p2 q2 a1 w hqM (Ne.symm hwa1) ha1nM hwM ha1A h1p2 (by rw [pair_comm]; exact hqwK)
      have hq1q2_no : ({q1, q2} : Finset (Fin 13)) ∉ ctx.K5 := fun hq12 =>
        hno_aug2_any p1 q1 q2 p2 a1 a2 hpM hqM' hpq_ne2 hne12 ha1nM ha2nM ha1A h1p1 hq12 h2p2
      have hIIS : ∀ u ∈ I, ∀ v ∈ I, ({u, v} : Finset (Fin 13)) ∉ ctx.K5 := by
        intro u hu v hv huvK
        have hne_uv : u ≠ v := by
          obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair huvK
          intro h; subst h; rw [pair_eq_singleton] at heq
          have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
        rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
        · exact hne_uv rfl
        · rcases mem_insert.mp hv' with rfl | hv''
          · exact hq1q2_no huvK
          · exact hq1_no v hv'' huvK
        · rcases mem_insert.mp hu' with rfl | hu''
          · exact hq1q2_no (by rw [pair_comm]; exact huvK)
          · exact hq1_no u hu'' (by rw [pair_comm]; exact huvK)
        · rcases mem_insert.mp hu' with rfl | hu'' <;> rcases mem_insert.mp hv' with rfl | hv''
          · exact hne_uv rfl
          · exact hq2_no v hv'' huvK
          · exact hq2_no u hu'' (by rw [pair_comm]; exact huvK)
          · exact hIS_out u hu'' v hv'' huvK
      exact ctx.no_5IS_with_two_A5 hIW hI5 hIIS
        (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_erase.mp (mem_inter.mp ha1A).2).2, ha1nM⟩)))
        (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_erase.mp (mem_inter.mp ha2A).2).2, ha2nM⟩)))
        hne12 ha1A ha2A
    -- Clean 15-line dispatch (no 36-way blowup!):
    have hN_sub4 : ∀ a ∈ ctx.A5 \ M.biUnion id,
        ctx.W5.filter (fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ {x1, y1, x2, y2} :=
      fun a ha => hVM_eq ▸ hN_sub a ha
    have h2_of_miss2 : ∀ a ∈ ctx.A5 \ M.biUnion id,
        (2 ≤ (ctx.W5.filter fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5).card) →
        ∀ p q r s : Fin 13, ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {p, q, r, s} →
          ({a, p} : Finset (Fin 13)) ∉ ctx.K5 → ({a, q} : Finset (Fin 13)) ∉ ctx.K5 →
          ({a, r} : Finset (Fin 13)) ∈ ctx.K5 ∧ ({a, s} : Finset (Fin 13)) ∈ ctx.K5 := by
      intro a ha hd p q r s hsub4 hnp hnq
      have hsub2 : ctx.W5.filter (fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ {r, s} := by
        intro w hw
        have hm := hsub4 (hN_sub4 a ha hw)
        simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd (mem_filter.mp hw).2 hnp
        · exact absurd (mem_filter.mp hw).2 hnq
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hcard2 : ({r, s} : Finset (Fin 13)).card ≤ 2 := card_le_two
      have heq2 : ctx.W5.filter (fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5) = {r, s} :=
        eq_of_subset_of_card_le hsub2 (hcard2.trans hd)
      have hr_in : r ∈ ctx.W5.filter (fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5) :=
        heq2.symm ▸ mem_insert_self _ _
      have hs_in : s ∈ ctx.W5.filter (fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5) :=
        heq2.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      exact ⟨(mem_filter.mp hr_in).2, (mem_filter.mp hs_in).2⟩
    have he1M' : ({y1, x1} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact he1M
    have he2M' : ({y2, x2} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact he2M
    have he12_1 : ({y1, x1} : Finset (Fin 13)) ≠ {x2, y2} := by rw [pair_comm]; exact he12
    have he12_2 : ({x1, y1} : Finset (Fin 13)) ≠ {y2, x2} := by rw [pair_comm y2 x2]; exact he12
    have he12_3 : ({y1, x1} : Finset (Fin 13)) ≠ {y2, x2} := by rw [pair_comm y1 x1, pair_comm y2 x2]; exact he12
    have hboth_p1 : ∀ p1 q1 : Fin 13,
        ({p1, q1} : Finset (Fin 13)) ∈ M → ({p1, q1} : Finset (Fin 13)) ≠ {x2, y2} →
        ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {x2, y2, p1, q1} →
        ({a1, p1} : Finset (Fin 13)) ∈ ctx.K5 → ({a2, p1} : Finset (Fin 13)) ∈ ctx.K5 → False := by
      intro p1 q1 hpM hpne hsub4 h1p1 h2p1
      have hpne2 : ({p1, q1} : Finset (Fin 13)) ≠ {y2, x2} := by rw [pair_comm y2 x2]; exact hpne
      by_cases h1x2 : ({a1, x2} : Finset (Fin 13)) ∈ ctx.K5
      · by_cases h2y2 : ({a2, y2} : Finset (Fin 13)) ∈ ctx.K5
        · exact hno_aug1_any x2 y2 a1 a2 he2M hne12 ha1nM ha2nM ha1A h1x2 h2y2
        · by_cases h2x2 : ({a2, x2} : Finset (Fin 13)) ∈ ctx.K5
          · exact hkill_same p1 q1 x2 y2 hpM he2M hpne h1p1 h1x2 h2p1 h2x2
          · have h2q1 := (h2_of_miss2 a2 ha2 hdeg2 x2 y2 p1 q1 hsub4 h2x2 h2y2).2
            exact hno_aug1_any p1 q1 a1 a2 hpM hne12 ha1nM ha2nM ha1A h1p1 h2q1
      · by_cases h1y2 : ({a1, y2} : Finset (Fin 13)) ∈ ctx.K5
        · by_cases h2x2 : ({a2, x2} : Finset (Fin 13)) ∈ ctx.K5
          · exact hno_aug1_any y2 x2 a1 a2 he2M' hne12 ha1nM ha2nM ha1A h1y2 h2x2
          · by_cases h2y2 : ({a2, y2} : Finset (Fin 13)) ∈ ctx.K5
            · exact hkill_same p1 q1 y2 x2 hpM he2M' hpne2 h1p1 h1y2 h2p1 h2y2
            · have h2q1 := (h2_of_miss2 a2 ha2 hdeg2 x2 y2 p1 q1 hsub4 h2x2 h2y2).2
              exact hno_aug1_any p1 q1 a1 a2 hpM hne12 ha1nM ha2nM ha1A h1p1 h2q1
        · have h1q1 := (h2_of_miss2 a1 ha1 hdeg1 x2 y2 p1 q1 hsub4 h1x2 h1y2).2
          exact hno_aug1_any q1 p1 a1 a2 (by rw [pair_comm]; exact hpM) hne12 ha1nM ha2nM ha1A h1q1 h2p1
    have hsub_21 : ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {x2, y2, x1, y1} :=
      insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
        (insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
          (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _)))))
    have hsub_21' : ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {x2, y2, y1, x1} :=
      insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
        (insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
          (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _)))))
    have hsub_y1x2 : ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {y1, x2, x1, y2} :=
      insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
        (insert_subset (mem_insert_self _ _)
          (insert_subset (mem_insert_of_mem (mem_insert_self _ _))
            (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))))
    have hsub_x1x2 : ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {x1, x2, y1, y2} :=
      insert_subset (mem_insert_self _ _)
        (insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
          (insert_subset (mem_insert_of_mem (mem_insert_self _ _))
            (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))))
    by_cases h1x1 : ({a1, x1} : Finset (Fin 13)) ∈ ctx.K5
    · by_cases h2y1 : ({a2, y1} : Finset (Fin 13)) ∈ ctx.K5
      · exact hno_aug1_any x1 y1 a1 a2 he1M hne12 ha1nM ha2nM ha1A h1x1 h2y1
      · by_cases h2x1 : ({a2, x1} : Finset (Fin 13)) ∈ ctx.K5
        · exact hboth_p1 x1 y1 he1M he12 hsub_21 h1x1 h2x1
        · have ⟨h2x2, h2y2⟩ := h2_of_miss2 a2 ha2 hdeg2 x1 y1 x2 y2 Subset.rfl h2x1 h2y1
          by_cases h1y1 : ({a1, y1} : Finset (Fin 13)) ∈ ctx.K5
          · exact hkill_split x1 y1 x2 y2 he1M he2M he12 h1x1 h1y1 h2x2 h2y2
          · by_cases h1x2 : ({a1, x2} : Finset (Fin 13)) ∈ ctx.K5
            · exact hno_aug1_any x2 y2 a1 a2 he2M hne12 ha1nM ha2nM ha1A h1x2 h2y2
            · have h1y2 := (h2_of_miss2 a1 ha1 hdeg1 y1 x2 x1 y2 hsub_y1x2 h1y1 h1x2).2
              exact hno_aug1_any y2 x2 a1 a2 he2M' hne12 ha1nM ha2nM ha1A h1y2 h2x2
    · by_cases h1y1 : ({a1, y1} : Finset (Fin 13)) ∈ ctx.K5
      · by_cases h2x1 : ({a2, x1} : Finset (Fin 13)) ∈ ctx.K5
        · exact hno_aug1_any y1 x1 a1 a2 he1M' hne12 ha1nM ha2nM ha1A h1y1 h2x1
        · by_cases h2y1 : ({a2, y1} : Finset (Fin 13)) ∈ ctx.K5
          · exact hboth_p1 y1 x1 he1M' he12_1 hsub_21' h1y1 h2y1
          · have ⟨h2x2, h2y2⟩ := h2_of_miss2 a2 ha2 hdeg2 x1 y1 x2 y2 Subset.rfl h2x1 h2y1
            by_cases h1x2 : ({a1, x2} : Finset (Fin 13)) ∈ ctx.K5
            · exact hno_aug1_any x2 y2 a1 a2 he2M hne12 ha1nM ha2nM ha1A h1x2 h2y2
            · have h1y2 := (h2_of_miss2 a1 ha1 hdeg1 x1 x2 y1 y2 hsub_x1x2 h1x1 h1x2).2
              exact hno_aug1_any y2 x2 a1 a2 he2M' hne12 ha1nM ha2nM ha1A h1y2 h2x2
      · have ⟨h1x2, h1y2⟩ := h2_of_miss2 a1 ha1 hdeg1 x1 y1 x2 y2 Subset.rfl h1x1 h1y1
        by_cases h2x2 : ({a2, x2} : Finset (Fin 13)) ∈ ctx.K5
        · exact hno_aug1_any y2 x2 a1 a2 he2M' hne12 ha1nM ha2nM ha1A h1y2 h2x2
        · by_cases h2y2 : ({a2, y2} : Finset (Fin 13)) ∈ ctx.K5
          · exact hno_aug1_any x2 y2 a1 a2 he2M hne12 ha1nM ha2nM ha1A h1x2 h2y2
          · have ⟨h2x1, h2y1⟩ := h2_of_miss2 a2 ha2 hdeg2 x2 y2 x1 y1 hsub_21 h2x2 h2y2
            exact hkill_split x2 y2 x1 y1 he2M he1M he12.symm h1x2 h1y2 h2x1 h2y1


lemma no_4IS_in_A5 (ctx : Bal6Ctx) {I : Finset (Fin 13)}
    (hIA : I ⊆ ctx.A5) (hI4 : I.card = 4)
    (hIS : ∀ x ∈ I, ∀ y ∈ I, ({x, y} : Finset (Fin 13)) ∉ ctx.K5) : False := by
  have hIW : I ⊆ ctx.W5 := fun x hx => (mem_erase.mp (mem_inter.mp (hIA hx)).2).2
  have hN3_pair : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∃ b ∈ ctx.L3, x ∈ b ∧ y ∈ b := fun x hx y hy hxy => by
    by_contra hno
    exact hIS x hx y hy ((ctx.pair_mem_K5_iff hxy (hIW hx) (hIW hy)).mpr hno)
  by_cases hex : ∃ b ∈ ctx.L3, b ⊆ I
  · obtain ⟨b, hbL, hbI⟩ := hex
    have hdiff1 : (I \ b).card = 1 := by
      have h := card_sdiff_add_card_eq_card hbI
      rw [hI4, ctx.card3 hbL] at h; omega
    obtain ⟨s, hseq⟩ := card_eq_one.mp hdiff1
    have hs_in : s ∈ I \ b := hseq ▸ mem_singleton_self s
    have hsI : s ∈ I := (mem_sdiff.mp hs_in).1
    have hsn_b : s ∉ b := (mem_sdiff.mp hs_in).2
    let f : Fin 13 → Finset (Fin 13) := fun x =>
      if h : x ∈ b then (hN3_pair s hsI x (hbI h) (fun heq => hsn_b (heq ▸ h))).choose else ∅
    have hf_mem : ∀ x ∈ b, f x ∈ ctx.L3.filter fun t => s ∈ t := fun x hx => by
      dsimp only [f]; rw [dif_pos hx]
      have hsp := (hN3_pair s hsI x (hbI hx) (fun heq => hsn_b (heq ▸ hx))).choose_spec
      exact mem_filter.mpr ⟨hsp.1, hsp.2.1⟩
    have hf_inj : Set.InjOn f b := by
      intro x hx y hy heq
      have hx' : x ∈ b := mem_coe.mp hx
      have hy' : y ∈ b := mem_coe.mp hy
      dsimp only [f] at heq; rw [dif_pos hx', dif_pos hy'] at heq
      set tx := (hN3_pair s hsI x (hbI hx') (fun h => hsn_b (h ▸ hx'))).choose
      have htx := (hN3_pair s hsI x (hbI hx') (fun h => hsn_b (h ▸ hx'))).choose_spec
      have hty := (hN3_pair s hsI y (hbI hy') (fun h => hsn_b (h ▸ hy'))).choose_spec
      have hy_tx : y ∈ tx := heq ▸ hty.2.2
      have htx_ne_b : tx ≠ b := fun h => hsn_b (h ▸ htx.2.1)
      by_contra hxy
      have hsub : ({x, y} : Finset (Fin 13)) ⊆ tx ∩ b :=
        insert_subset (mem_inter.mpr ⟨htx.2.2, hx'⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy_tx, hy'⟩))
      have hle := (card_le_card hsub).trans (ctx.hlin3 htx.1 hbL htx_ne_b)
      rw [card_pair hxy] at hle; omega
    have hle := card_le_card (s := b.image f) (t := ctx.L3.filter fun t => s ∈ t) (fun t ht => by
      obtain ⟨x, hxb, rfl⟩ := mem_image.mp ht; exact hf_mem x hxb)
    rw [card_image_of_injOn hf_inj, ctx.card3 hbL] at hle
    have hsd2 : ctx.d3 s ≤ 2 := (mem_filter.mp (mem_inter.mp (hIA hsI)).1).2
    change 3 ≤ ctx.d3 s at hle; omega
  · push Not at hex
    obtain ⟨s, hsI⟩ := card_pos.mp (by omega : 0 < I.card)
    let f : Fin 13 → Finset (Fin 13) := fun x =>
      if h : x ∈ I.erase s then (hN3_pair s hsI x (mem_erase.mp h).2 (mem_erase.mp h).1.symm).choose else ∅
    have hf_mem : ∀ x ∈ I.erase s, f x ∈ ctx.L3.filter fun t => s ∈ t := fun x hx => by
      dsimp only [f]; rw [dif_pos hx]
      have hsp := (hN3_pair s hsI x (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm).choose_spec
      exact mem_filter.mpr ⟨hsp.1, hsp.2.1⟩
    have hf_inj : Set.InjOn f (I.erase s) := by
      intro x hx y hy heq
      have hx' : x ∈ I.erase s := mem_coe.mp hx
      have hy' : y ∈ I.erase s := mem_coe.mp hy
      dsimp only [f] at heq; rw [dif_pos hx', dif_pos hy'] at heq
      set tx := (hN3_pair s hsI x (mem_erase.mp hx').2 (mem_erase.mp hx').1.symm).choose
      have htx := (hN3_pair s hsI x (mem_erase.mp hx').2 (mem_erase.mp hx').1.symm).choose_spec
      have hty := (hN3_pair s hsI y (mem_erase.mp hy').2 (mem_erase.mp hy').1.symm).choose_spec
      have hy_tx : y ∈ tx := heq ▸ hty.2.2
      by_contra hxy
      have hsub3 : ({s, x, y} : Finset (Fin 13)) ⊆ tx :=
        insert_subset htx.2.1 (insert_subset htx.2.2 (singleton_subset_iff.mpr hy_tx))
      have htx_eq : tx = {s, x, y} := (eq_of_subset_of_card_le hsub3 (by
        rw [card_insert_of_notMem (by simp [(mem_erase.mp hx').1.symm, (mem_erase.mp hy').1.symm]),
            card_pair hxy, ctx.card3 htx.1])).symm
      exact hex tx htx.1 (htx_eq ▸ insert_subset hsI
        (insert_subset (mem_erase.mp hx').2 (singleton_subset_iff.mpr (mem_erase.mp hy').2)))
    have hle := card_le_card (s := (I.erase s).image f) (t := ctx.L3.filter fun t => s ∈ t) (fun t ht => by
      obtain ⟨x, hxb, rfl⟩ := mem_image.mp ht; exact hf_mem x hxb)
    rw [card_image_of_injOn hf_inj, card_erase_of_mem hsI, hI4] at hle
    have hsd2 : ctx.d3 s ≤ 2 := (mem_filter.mp (mem_inter.mp (hIA hsI)).1).2
    change 3 ≤ ctx.d3 s at hle; omega


lemma no_3Vstar_Out_4IS (ctx : Bal6Ctx) {a b c o : Fin 13}
    (haA : a ∈ ctx.A5) (hbA : b ∈ ctx.A5) (hcA : c ∈ ctx.A5)
    (haV : a ∈ ctx.Vstar) (hbV : b ∈ ctx.Vstar) (hcV : c ∈ ctx.Vstar)
    (hoO : o ∈ ctx.Out) (hoW : o ∈ ctx.W5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hno_ab : ({a, b} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_ac : ({a, c} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_bc : ({b, c} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_ao : ({a, o} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_bo : ({b, o} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_co : ({c, o} : Finset (Fin 13)) ∉ ctx.K5) : False := by
  have haW : a ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp haA).2).2
  have hbW : b ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp hbA).2).2
  have hcW : c ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp hcA).2).2
  have hao : a ≠ o := fun h => (mem_sdiff.mp hoO).2 (h ▸ haV)
  have hbo : b ≠ o := fun h => (mem_sdiff.mp hoO).2 (h ▸ hbV)
  have hco : c ≠ o := fun h => (mem_sdiff.mp hoO).2 (h ▸ hcV)
  have hdecomp : ∀ x ∈ ({a, b, c} : Finset (Fin 13)),
      x ∈ ctx.A5 → x ∈ ctx.Vstar → ({x, o} : Finset (Fin 13)) ∉ ctx.K5 →
      ∃ (col : Fin 5) (B : Finset (Fin 13)), B ∈ ctx.L3 ∧ ctx.v0 ∉ B ∧ x ∈ B ∧ o ∈ B ∧
        x ∈ (ctx.sOf col).erase ctx.v0 ∧
        ∀ t ∈ ctx.L3, x ∈ t → t = ctx.sOf col ∨ t = B := by
    intro x _ hxA hxV hno_xo
    have hxW : x ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp hxA).2).2
    have hxo : x ≠ o := fun h => (mem_sdiff.mp hoO).2 (h ▸ hxV)
    obtain ⟨col, _, hxs⟩ := mem_biUnion.mp hxV
    obtain ⟨B, hBL, hxB, hoB⟩ := not_not.mp ((ctx.pair_mem_K5_iff hxo hxW hoW).not.mp hno_xo)
    have hv0nB : ctx.v0 ∉ B := fun hv0B => by
      have h1 : B ∈ univ.image ctx.sOf := by
        rw [← ctx.star_filter_eq]; exact mem_filter.mpr ⟨hBL, hv0B⟩
      obtain ⟨c', _, rfl⟩ := mem_image.mp h1
      exact (mem_sdiff.mp hoO).2
        (mem_biUnion.mpr ⟨c', mem_univ _, mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hoO).1).1, hoB⟩⟩)
    have hBne : B ≠ ctx.sOf col := fun h => hv0nB (h ▸ ctx.hsOf_v0 col)
    refine ⟨col, B, hBL, hv0nB, hxB, hoB, hxs, fun t htL hxt => ?_⟩
    by_contra hneither; push Not at hneither
    have hsub3 : ({t, ctx.sOf col, B} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun u => x ∈ u :=
      insert_subset (mem_filter.mpr ⟨htL, hxt⟩)
        (insert_subset (mem_filter.mpr ⟨ctx.hsOf_mem col, (mem_erase.mp hxs).2⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hBL, hxB⟩)))
    have hle := card_le_card hsub3
    rw [card_insert_of_notMem (by simp [hneither.1, hneither.2]), card_pair hBne.symm] at hle
    have hxd2 : ctx.d3 x ≤ 2 := (mem_filter.mp (mem_inter.mp hxA).1).2
    change 3 ≤ ctx.d3 x at hle; omega
  obtain ⟨ca, Ba, hBaL, _, haBa, hoBa, hasa, ha_only⟩ :=
    hdecomp a (mem_insert_self _ _) haA haV hno_ao
  obtain ⟨cb, Bb, hBbL, _, hbBb, hoBb, hbsb, hb_only⟩ :=
    hdecomp b (mem_insert_of_mem (mem_insert_self _ _)) hbA hbV hno_bo
  obtain ⟨cc, Bc, hBcL, _, hcBc, hoBc, hcsc, hc_only⟩ :=
    hdecomp c (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hcA hcV hno_co
  obtain ⟨tab, htabL, ha_tab, hb_tab⟩ := not_not.mp ((ctx.pair_mem_K5_iff hab haW hbW).not.mp hno_ab)
  obtain ⟨tac, htacL, ha_tac, hc_tac⟩ := not_not.mp ((ctx.pair_mem_K5_iff hac haW hcW).not.mp hno_ac)
  obtain ⟨tbc, htbcL, hb_tbc, hc_tbc⟩ := not_not.mp ((ctx.pair_mem_K5_iff hbc hbW hcW).not.mp hno_bc)
  have htab_ne_tac : tab ≠ tac := by
    intro h; subst h
    rcases ha_only tab htabL ha_tab with h1 | h1
    · have hsub4 : ({ctx.v0, a, b, c} : Finset (Fin 13)) ⊆ ctx.sOf ca :=
        insert_subset (ctx.hsOf_v0 ca) (insert_subset (mem_erase.mp hasa).2
          (insert_subset (h1 ▸ hb_tab) (singleton_subset_iff.mpr (h1 ▸ hc_tac))))
      have hle := card_le_card hsub4
      rw [card_insert_of_notMem (by simp [(mem_erase.mp hasa).1.symm, (mem_erase.mp hbsb).1.symm, (mem_erase.mp hcsc).1.symm]),
          card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, ctx.card3 (ctx.hsOf_mem ca)] at hle
      omega
    · have hsub4 : ({o, a, b, c} : Finset (Fin 13)) ⊆ Ba :=
        insert_subset hoBa (insert_subset haBa
          (insert_subset (h1 ▸ hb_tab) (singleton_subset_iff.mpr (h1 ▸ hc_tac))))
      have hle := card_le_card hsub4
      rw [card_insert_of_notMem (by simp [hao.symm, hbo.symm, hco.symm]),
          card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, ctx.card3 hBaL] at hle
      omega
  have hkill : ∀ (p q : Fin 13) (cp cq : Fin 5) (Bp Bq : Finset (Fin 13)),
      p ≠ q → a ≠ p → a ≠ q → p ≠ o → q ≠ o →
      Bp ∈ ctx.L3 → Bq ∈ ctx.L3 → p ∈ Bp → o ∈ Bp → q ∈ Bq → o ∈ Bq →
      p ∈ (ctx.sOf cp).erase ctx.v0 → q ∈ (ctx.sOf cq).erase ctx.v0 →
      (∀ t ∈ ctx.L3, p ∈ t → t = ctx.sOf cp ∨ t = Bp) →
      (∀ t ∈ ctx.L3, q ∈ t → t = ctx.sOf cq ∨ t = Bq) →
      p ∈ ctx.sOf ca → q ∈ Ba →
      (∃ t ∈ ctx.L3, p ∈ t ∧ q ∈ t) → False := by
    intro p q cp cq Bp Bq hpq hap haq hpo hqo hBpL hBqL hpBp hoBp hqBq hoBq hpsp hqsq hp_only hq_only hp_sa hq_Ba ⟨tpq, htpqL, hp_tpq, hq_tpq⟩
    have hcp_eq : ctx.sOf cp = ctx.sOf ca := by
      by_contra hne
      have hsub : ({ctx.v0, p} : Finset (Fin 13)) ⊆ ctx.sOf cp ∩ ctx.sOf ca :=
        insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 cp, ctx.hsOf_v0 ca⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hpsp).2, hp_sa⟩))
      have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem cp) (ctx.hsOf_mem ca) hne)
      rw [card_pair (mem_erase.mp hpsp).1.symm] at hle; omega
    have hBq_eq : Bq = Ba := by
      by_contra hne
      have hsub : ({q, o} : Finset (Fin 13)) ⊆ Bq ∩ Ba :=
        insert_subset (mem_inter.mpr ⟨hqBq, hq_Ba⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hoBq, hoBa⟩))
      have hle := (card_le_card hsub).trans (ctx.hlin3 hBqL hBaL hne)
      rw [card_pair hqo] at hle; omega
    rcases hp_only tpq htpqL hp_tpq with htpq_s | htpq_B
    · rw [htpq_s, hcp_eq] at hq_tpq
      have hsub4 : ({ctx.v0, a, p, q} : Finset (Fin 13)) ⊆ ctx.sOf ca :=
        insert_subset (ctx.hsOf_v0 ca) (insert_subset (mem_erase.mp hasa).2
          (insert_subset hp_sa (singleton_subset_iff.mpr hq_tpq)))
      have hle := card_le_card hsub4
      rw [card_insert_of_notMem (by simp [(mem_erase.mp hasa).1.symm, (mem_erase.mp hpsp).1.symm, (mem_erase.mp hqsq).1.symm]),
          card_insert_of_notMem (by simp [hap, haq]), card_pair hpq, ctx.card3 (ctx.hsOf_mem ca)] at hle
      omega
    · rw [htpq_B] at hq_tpq
      rcases hq_only Bp hBpL hq_tpq with hBp_s | hBp_Bq
      · rw [hBp_s] at hoBp
        exact (mem_sdiff.mp hoO).2
          (mem_biUnion.mpr ⟨cq, mem_univ _, mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hoO).1).1, hoBp⟩⟩)
      · rw [hBp_Bq, hBq_eq] at hpBp
        have hsub4 : ({o, a, p, q} : Finset (Fin 13)) ⊆ Ba :=
          insert_subset hoBa (insert_subset haBa
            (insert_subset hpBp (singleton_subset_iff.mpr hq_Ba)))
        have hle := card_le_card hsub4
        rw [card_insert_of_notMem (by simp [hao.symm, hpo.symm, hqo.symm]),
            card_insert_of_notMem (by simp [hap, haq]), card_pair hpq, ctx.card3 hBaL] at hle
        omega
  rcases ha_only tab htabL ha_tab with h1 | h1 <;> rcases ha_only tac htacL ha_tac with h2 | h2
  · exact htab_ne_tac (h1.trans h2.symm)
  · exact hkill b c cb cc Bb Bc hbc hab hac hbo hco hBbL hBcL hbBb hoBb hcBc hoBc hbsb hcsc hb_only hc_only
      (h1 ▸ hb_tab) (h2 ▸ hc_tac) ⟨tbc, htbcL, hb_tbc, hc_tbc⟩
  · exact hkill c b cc cb Bc Bb hbc.symm hac hab hco hbo hBcL hBbL hcBc hoBc hbBb hoBb hcsc hbsb hc_only hb_only
      (h2 ▸ hc_tac) (h1 ▸ hb_tab) ⟨tbc, htbcL, hc_tbc, hb_tbc⟩
  · exact htab_ne_tac (h1.trans h2.symm)


lemma no_out_double_Vstar_miss (ctx : Bal6Ctx) {r v1 v2 o p2 q2 : Fin 13}
    (hrA : r ∈ ctx.A5) (hv1A : v1 ∈ ctx.A5) (hv2A : v2 ∈ ctx.A5)
    (hv1V : v1 ∈ ctx.Vstar) (hv2V : v2 ∈ ctx.Vstar)
    (hoO : o ∈ ctx.Out) (hoW : o ∈ ctx.W5)
    (hp2W : p2 ∈ ctx.W5) (hq2W : q2 ∈ ctx.W5)
    (hv12K : ({v1, v2} : Finset (Fin 13)) ∈ ctx.K5)
    (hpqK : ({p2, q2} : Finset (Fin 13)) ∈ ctx.K5)
    (hro : r ≠ o) (hrv1 : r ≠ v1) (hrv2 : r ≠ v2)
    (hrp2 : r ≠ p2) (hrq2 : r ≠ q2) (hop2 : o ≠ p2) (hoq2 : o ≠ q2)
    (hp2v0 : p2 ≠ ctx.v0) (hq2v0 : q2 ≠ ctx.v0)
    (hno_ro : ({o, r} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_rp2 : ({r, p2} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_rq2 : ({r, q2} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_v1o : ({o, v1} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_v1p2 : ({v1, p2} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_v1q2 : ({v1, q2} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_v2o : ({o, v2} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_v2p2 : ({v2, p2} : Finset (Fin 13)) ∉ ctx.K5)
    (hno_v2q2 : ({v2, q2} : Finset (Fin 13)) ∉ ctx.K5) : False := by
  have hrW : r ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp hrA).2).2
  have hv1W : v1 ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp hv1A).2).2
  have hv2W : v2 ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp hv2A).2).2
  have hv0o_ne : ctx.v0 ≠ o := (mem_erase.mp (mem_sdiff.mp hoO).1).1.symm
  have hv12_ne : v1 ≠ v2 := by
    obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair hv12K
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
  have hp2q2_ne : p2 ≠ q2 := by
    obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair hpqK
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
  have hcov_v : ∀ v : Fin 13, v ∈ ctx.A5 → v ∈ ctx.Vstar →
      ({o, v} : Finset (Fin 13)) ∉ ctx.K5 →
      ({v, p2} : Finset (Fin 13)) ∉ ctx.K5 → ({v, q2} : Finset (Fin 13)) ∉ ctx.K5 →
      ∃ col : Fin 5, v ∈ (ctx.sOf col).erase ctx.v0 ∧
        ((p2 ∈ ctx.sOf col ∧ ({v, o, q2} : Finset (Fin 13)) ∈ ctx.L3) ∨
         (q2 ∈ ctx.sOf col ∧ ({v, o, p2} : Finset (Fin 13)) ∈ ctx.L3)) := by
    intro v hvA hvV hno_ov hno_vp2 hno_vq2
    have hvW : v ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp hvA).2).2
    have hvo : v ≠ o := fun h => (mem_sdiff.mp hoO).2 (h ▸ hvV)
    have hvp2 : v ≠ p2 := fun h => hno_vq2 (h ▸ hpqK)
    have hvq2 : v ≠ q2 := fun h => hno_vp2 (h ▸ by rw [pair_comm]; exact hpqK)
    obtain ⟨col, _, hvs⟩ := mem_biUnion.mp hvV
    obtain ⟨Bo, hBoL, hvBo, hoBo⟩ := not_not.mp ((ctx.pair_mem_K5_iff hvo hvW hoW).not.mp (by rw [pair_comm]; exact hno_ov))
    have hv0_nBo : ctx.v0 ∉ Bo := fun hv0Bo => by
      have h1' : Bo ∈ univ.image ctx.sOf := by rw [← ctx.star_filter_eq]; exact mem_filter.mpr ⟨hBoL, hv0Bo⟩
      obtain ⟨c', _, rfl⟩ := mem_image.mp h1'
      exact (mem_sdiff.mp hoO).2 (mem_biUnion.mpr ⟨c', mem_univ _, mem_erase.mpr ⟨hv0o_ne.symm, hoBo⟩⟩)
    have hBone : Bo ≠ ctx.sOf col := fun h => hv0_nBo (h ▸ ctx.hsOf_v0 col)
    have hv_only : ∀ t ∈ ctx.L3, v ∈ t → t = ctx.sOf col ∨ t = Bo := fun t htL hvt => by
      by_contra hnei; push Not at hnei
      have hsub3 : ({t, ctx.sOf col, Bo} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b :=
        insert_subset (mem_filter.mpr ⟨htL, hvt⟩)
          (insert_subset (mem_filter.mpr ⟨ctx.hsOf_mem col, (mem_erase.mp hvs).2⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hBoL, hvBo⟩)))
      have hle := card_le_card hsub3
      rw [card_insert_of_notMem (by simp [hnei.1, hnei.2]), card_pair hBone.symm] at hle
      have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp (mem_inter.mp hvA).1).2
      change 3 ≤ ctx.d3 v at hle; omega
    obtain ⟨tp2, htp2L, hvtp2, hp2tp2⟩ := not_not.mp ((ctx.pair_mem_K5_iff hvp2 hvW hp2W).not.mp hno_vp2)
    obtain ⟨tq2, htq2L, hvtq2, hq2tq2⟩ := not_not.mp ((ctx.pair_mem_K5_iff hvq2 hvW hq2W).not.mp hno_vq2)
    have htp2_ne : tp2 ≠ tq2 := fun heq => by
      rw [heq] at hp2tp2
      exact (ctx.pair_mem_K5_iff hp2q2_ne hp2W hq2W).mp hpqK ⟨tq2, htq2L, hp2tp2, hq2tq2⟩
    have hBo_eq : ∀ z : Fin 13, z ≠ v → z ≠ o → z ∈ Bo → Bo = {v, o, z} := fun z hzv hzo hzBo =>
      (eq_of_subset_of_card_le (insert_subset hvBo (insert_subset hoBo (singleton_subset_iff.mpr hzBo))) (by
        rw [card_insert_of_notMem (by simp [hvo, hzv.symm]), card_pair hzo.symm, ctx.card3 hBoL])).symm
    rcases hv_only tp2 htp2L hvtp2 with h1' | h1' <;> rcases hv_only tq2 htq2L hvtq2 with h2' | h2'
    · exact absurd (h1'.trans h2'.symm) htp2_ne
    · refine ⟨col, hvs, Or.inl ⟨h1' ▸ hp2tp2, ?_⟩⟩
      rw [← hBo_eq q2 hvq2.symm hoq2.symm (h2' ▸ hq2tq2)]; exact hBoL
    · refine ⟨col, hvs, Or.inr ⟨h2' ▸ hq2tq2, ?_⟩⟩
      rw [← hBo_eq p2 hvp2.symm hop2.symm (h1' ▸ hp2tp2)]; exact hBoL
    · exact absurd (h1'.trans h2'.symm) htp2_ne
  obtain ⟨c1, hv1s, hdis1⟩ := hcov_v v1 hv1A hv1V hno_v1o hno_v1p2 hno_v1q2
  obtain ⟨c2, hv2s, hdis2⟩ := hcov_v v2 hv2A hv2V hno_v2o hno_v2p2 hno_v2q2
  have hc12 : c1 ≠ c2 := fun heq => by
    rw [← heq] at hv2s
    exact (ctx.pair_mem_K5_iff hv12_ne hv1W hv2W).mp hv12K
      ⟨ctx.sOf c1, ctx.hsOf_mem c1, (mem_erase.mp hv1s).2, (mem_erase.mp hv2s).2⟩
  have hboth_o : (∃ v ∈ ({v1, v2} : Finset (Fin 13)), ({v, o, p2} : Finset (Fin 13)) ∈ ctx.L3) ∧
      (∃ v ∈ ({v1, v2} : Finset (Fin 13)), ({v, o, q2} : Finset (Fin 13)) ∈ ctx.L3) := by
    rcases hdis1 with ⟨hp2_s1, hB_q2⟩ | ⟨hq2_s1, hB_p2⟩ <;>
      rcases hdis2 with ⟨hp2_s2, hB_q2'⟩ | ⟨hq2_s2, hB_p2'⟩
    · exfalso
      have hsub : ({ctx.v0, p2} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.sOf c2 :=
        insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 c1, ctx.hsOf_v0 c2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2_s1, hp2_s2⟩))
      have hle := (card_le_card hsub).trans
        (ctx.hlin3 (ctx.hsOf_mem c1) (ctx.hsOf_mem c2) (fun h => hc12 (ctx.sOf_inj h)))
      rw [card_pair hp2v0.symm] at hle; omega
    · exact ⟨⟨v2, mem_insert_of_mem (mem_singleton_self _), hB_p2'⟩, ⟨v1, mem_insert_self _ _, hB_q2⟩⟩
    · exact ⟨⟨v1, mem_insert_self _ _, hB_p2⟩, ⟨v2, mem_insert_of_mem (mem_singleton_self _), hB_q2'⟩⟩
    · exfalso
      have hsub : ({ctx.v0, q2} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.sOf c2 :=
        insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 c1, ctx.hsOf_v0 c2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hq2_s1, hq2_s2⟩))
      have hle := (card_le_card hsub).trans
        (ctx.hlin3 (ctx.hsOf_mem c1) (ctx.hsOf_mem c2) (fun h => hc12 (ctx.sOf_inj h)))
      rw [card_pair hq2v0.symm] at hle; omega
  obtain ⟨tro, htroL, hr_tro, ho_tro⟩ := not_not.mp ((ctx.pair_mem_K5_iff hro hrW hoW).not.mp (by rw [pair_comm]; exact hno_ro))
  obtain ⟨trp2, htrp2L, hr_trp2, hp2_trp2⟩ := not_not.mp ((ctx.pair_mem_K5_iff hrp2 hrW hp2W).not.mp hno_rp2)
  obtain ⟨trq2, htrq2L, hr_trq2, hq2_trq2⟩ := not_not.mp ((ctx.pair_mem_K5_iff hrq2 hrW hq2W).not.mp hno_rq2)
  have hne_op2 : tro ≠ trp2 := fun heq => by
    rw [← heq] at hp2_trp2
    obtain ⟨v, hv12, hBL⟩ := hboth_o.1
    have hne_v : tro ≠ {v, o, p2} := fun h2' => by
      rw [h2'] at hr_tro
      rcases mem_insert.mp hr_tro with rfl | h'
      · rcases mem_insert.mp hv12 with h'' | h''
        · exact hrv1 h''
        · exact hrv2 (mem_singleton.mp h'')
      · rcases mem_insert.mp h' with rfl | h''
        · exact hro rfl
        · exact hrp2 (mem_singleton.mp h'')
    have hsub : ({o, p2} : Finset (Fin 13)) ⊆ tro ∩ {v, o, p2} :=
      insert_subset (mem_inter.mpr ⟨ho_tro, mem_insert_of_mem (mem_insert_self _ _)⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2_trp2, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩))
    have hle := (card_le_card hsub).trans (ctx.hlin3 htroL hBL hne_v)
    rw [card_pair hop2] at hle; omega
  have hne_oq2 : tro ≠ trq2 := fun heq => by
    rw [← heq] at hq2_trq2
    obtain ⟨v, hv12, hBL⟩ := hboth_o.2
    have hne_v : tro ≠ {v, o, q2} := fun h2' => by
      rw [h2'] at hr_tro
      rcases mem_insert.mp hr_tro with rfl | h'
      · rcases mem_insert.mp hv12 with h'' | h''
        · exact hrv1 h''
        · exact hrv2 (mem_singleton.mp h'')
      · rcases mem_insert.mp h' with rfl | h''
        · exact hro rfl
        · exact hrq2 (mem_singleton.mp h'')
    have hsub : ({o, q2} : Finset (Fin 13)) ⊆ tro ∩ {v, o, q2} :=
      insert_subset (mem_inter.mpr ⟨ho_tro, mem_insert_of_mem (mem_insert_self _ _)⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hq2_trq2, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩))
    have hle := (card_le_card hsub).trans (ctx.hlin3 htroL hBL hne_v)
    rw [card_pair hoq2] at hle; omega
  have hne_p2q2 : trp2 ≠ trq2 := fun heq => by
    rw [heq] at hp2_trp2
    exact (ctx.pair_mem_K5_iff hp2q2_ne hp2W hq2W).mp hpqK ⟨trq2, htrq2L, hp2_trp2, hq2_trq2⟩
  have hsub3 : ({tro, trp2, trq2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => r ∈ b :=
    insert_subset (mem_filter.mpr ⟨htroL, hr_tro⟩)
      (insert_subset (mem_filter.mpr ⟨htrp2L, hr_trp2⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨htrq2L, hr_trq2⟩)))
  have hle := card_le_card hsub3
  rw [card_insert_of_notMem (by simp [hne_op2, hne_oq2]), card_pair hne_p2q2] at hle
  have hrd2 : ctx.d3 r ≤ 2 := (mem_filter.mp (mem_inter.mp hrA).1).2
  change 3 ≤ ctx.d3 r at hle; omega


lemma swap3_contra_A5 (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M)
    {u a b r1 s1 r2 s2 : Fin 13}
    (huA : u ∈ ctx.A5) (hunM : u ∉ M.biUnion id) (haA : a ∉ ctx.A5)
    (hMeq : M = {{a, b}, {r1, s1}, {r2, s2}})
    (hne01 : ({a, b} : Finset (Fin 13)) ≠ {r1, s1})
    (hne02 : ({a, b} : Finset (Fin 13)) ≠ {r2, s2})
    (hne12 : ({r1, s1} : Finset (Fin 13)) ≠ {r2, s2})
    (hus1 : ({u, s1} : Finset (Fin 13)) ∈ ctx.K5)
    (hr1r2 : ({r1, r2} : Finset (Fin 13)) ∈ ctx.K5)
    (hs2b : ({s2, b} : Finset (Fin 13)) ∈ ctx.K5) : False := by
  have haZ : a ∉ ctx.Z := fun h => haA (ctx.Z_sub_A5 h)
  have h0M : ({a, b} : Finset (Fin 13)) ∈ M := hMeq ▸ mem_insert_self _ _
  have h1M : ({r1, s1} : Finset (Fin 13)) ∈ M := hMeq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have h2M : ({r2, s2} : Finset (Fin 13)) ∈ M := hMeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hd01 : Disjoint ({a, b} : Finset (Fin 13)) {r1, s1} := hM.2 _ h0M _ h1M hne01
  have hd02 : Disjoint ({a, b} : Finset (Fin 13)) {r2, s2} := hM.2 _ h0M _ h2M hne02
  have hd12 : Disjoint ({r1, s1} : Finset (Fin 13)) {r2, s2} := hM.2 _ h1M _ h2M hne12
  have hab : a ≠ b := by
    obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 h0M)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
  have hr1s1 : r1 ≠ s1 := by
    obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 h1M)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
  have hr2s2 : r2 ≠ s2 := by
    obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 h2M)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
  have hMbi : M.biUnion id = {a, b, r1, s1, r2, s2} := by
    rw [hMeq, biUnion_insert, biUnion_insert, singleton_biUnion, id_eq, id_eq, id_eq]
    ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  let M' : Finset (Finset (Fin 13)) := {{u, s1}, {r1, r2}, {s2, b}}
  have h12' : Disjoint ({u, s1} : Finset (Fin 13)) {r1, r2} := by
    rw [disjoint_left]; intro z h1 h2
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact hunM (hMbi.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    · exact hunM (hMbi.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))))
    · exact hr1s1.symm rfl
    · exact disjoint_left.mp hd12 (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
  have h13' : Disjoint ({u, s1} : Finset (Fin 13)) {s2, b} := by
    rw [disjoint_left]; intro z h1 h2
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact hunM (hMbi.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))))
    · exact hunM (hMbi.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
    · exact disjoint_left.mp hd12 (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
    · exact disjoint_left.mp hd01 (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
  have h23' : Disjoint ({r1, r2} : Finset (Fin 13)) {s2, b} := by
    rw [disjoint_left]; intro z h1 h2
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact disjoint_left.mp hd12 (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    · exact disjoint_left.mp hd01 (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
    · exact hr2s2 rfl
    · exact disjoint_left.mp hd02 (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
  have hM'_ok : ctx.IsK5Matching M' := by
    refine ⟨insert_subset hus1 (insert_subset hr1r2 (singleton_subset_iff.mpr hs2b)), ?_⟩
    intro e1 h1 e2 h2 hne
    simp only [M', mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact h12'
    · exact h13'
    · exact h12'.symm
    · exact absurd rfl hne
    · exact h23'
    · exact h13'.symm
    · exact h23'.symm
    · exact absurd rfl hne
  have hVM'_eq : M'.biUnion id = insert u ((M.biUnion id).erase a) := by
    rw [hMbi]
    have ha_r1 : a ≠ r1 := fun h => disjoint_left.mp hd01 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have ha_s1 : a ≠ s1 := fun h => disjoint_left.mp hd01 (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have ha_r2 : a ≠ r2 := fun h => disjoint_left.mp hd02 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have ha_s2 : a ≠ s2 := fun h => disjoint_left.mp hd02 (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    dsimp only [M']
    rw [biUnion_insert, biUnion_insert, singleton_biUnion, id_eq, id_eq, id_eq]
    ext z; simp only [mem_union, mem_insert, mem_singleton, mem_erase]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr ⟨ha_s1.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact Or.inr ⟨ha_r1.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact Or.inr ⟨ha_r2.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      · exact Or.inr ⟨ha_s2.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
      · exact Or.inr ⟨hab.symm, Or.inr (Or.inl rfl)⟩
    · rintro (rfl | ⟨hza, rfl | rfl | rfl | rfl | rfl | rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact absurd rfl hza
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hZle : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card := by
    rw [hVM'_eq]; refine card_le_card fun z hz => ?_
    rcases mem_inter.mp hz with ⟨hzZ, hzM⟩
    exact mem_inter.mpr ⟨hzZ, mem_insert_of_mem (mem_erase.mpr ⟨fun h => haZ (h ▸ hzZ), hzM⟩)⟩
  have hAlt : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card := by
    rw [hVM'_eq]; refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, ?_⟩)
    · rcases mem_inter.mp hz with ⟨hzA, hzM⟩
      exact mem_inter.mpr ⟨hzA, mem_insert_of_mem (mem_erase.mpr ⟨fun h => haA (h ▸ hzA), hzM⟩)⟩
    · intro heq
      have huin : u ∈ ctx.A5 ∩ insert u ((M.biUnion id).erase a) := mem_inter.mpr ⟨huA, mem_insert_self _ _⟩
      rw [← heq] at huin; exact hunM (mem_inter.mp huin).2
  exact absurd (hmax M' hM'_ok) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))


lemma swap1_forces_A5 (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M)
    {u x y : Fin 13} (huA : u ∈ ctx.A5) (hunM : u ∉ M.biUnion id)
    (hxy : ({x, y} : Finset (Fin 13)) ∈ M) (huy : ({u, y} : Finset (Fin 13)) ∈ ctx.K5) :
    x ∈ ctx.A5 := by
  by_contra hxnA
  have hxnZ : x ∉ ctx.Z := fun h => hxnA (ctx.Z_sub_A5 h)
  have hsw := ctx.swap1_matching hM hxy hunM huy
  let M' := insert ({u, y} : Finset (Fin 13)) (M.erase {x, y})
  have hZle : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card := by
    rw [hsw.2.2]; refine card_le_card fun z hz => ?_
    rcases mem_inter.mp hz with ⟨hzZ, hzM⟩
    exact mem_inter.mpr ⟨hzZ, mem_insert_of_mem (mem_erase.mpr ⟨fun h => hxnZ (h ▸ hzZ), hzM⟩)⟩
  have hAlt : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card := by
    rw [hsw.2.2]; refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, ?_⟩)
    · rcases mem_inter.mp hz with ⟨hzA, hzM⟩
      exact mem_inter.mpr ⟨hzA, mem_insert_of_mem (mem_erase.mpr ⟨fun h => hxnA (h ▸ hzA), hzM⟩)⟩
    · intro heq
      have huin : u ∈ ctx.A5 ∩ insert u ((M.biUnion id).erase x) := mem_inter.mpr ⟨huA, mem_insert_self _ _⟩
      rw [← heq] at huin; exact hunM (mem_inter.mp huin).2
  exact absurd (hmax M' hsw.1) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))


lemma swap2_forces_A5 (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M)
    {u a b p q : Fin 13} (huA : u ∈ ctx.A5) (hunM : u ∉ M.biUnion id)
    (hab : ({a, b} : Finset (Fin 13)) ∈ M) (hpq : ({p, q} : Finset (Fin 13)) ∈ M)
    (hne : ({a, b} : Finset (Fin 13)) ≠ {p, q})
    (hbp : ({b, p} : Finset (Fin 13)) ∈ ctx.K5) (huq : ({u, q} : Finset (Fin 13)) ∈ ctx.K5) :
    a ∈ ctx.A5 := by
  by_contra hanA
  have hanZ : a ∉ ctx.Z := fun h => hanA (ctx.Z_sub_A5 h)
  have hsw := ctx.swap2_matching hM hab hpq hne hunM hbp huq
  let M' := insert ({u, q} : Finset (Fin 13)) (insert ({b, p} : Finset (Fin 13)) ((M.erase {a, b}).erase {p, q}))
  have hZle : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card := by
    rw [hsw.2.2]; refine card_le_card fun z hz => ?_
    rcases mem_inter.mp hz with ⟨hzZ, hzM⟩
    exact mem_inter.mpr ⟨hzZ, mem_insert_of_mem (mem_erase.mpr ⟨fun h => hanZ (h ▸ hzZ), hzM⟩)⟩
  have hAlt : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card := by
    rw [hsw.2.2]; refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, ?_⟩)
    · rcases mem_inter.mp hz with ⟨hzA, hzM⟩
      exact mem_inter.mpr ⟨hzA, mem_insert_of_mem (mem_erase.mpr ⟨fun h => hanA (h ▸ hzA), hzM⟩)⟩
    · intro heq
      have huin : u ∈ ctx.A5 ∩ insert u ((M.biUnion id).erase a) := mem_inter.mpr ⟨huA, mem_insert_self _ _⟩
      rw [← heq] at huin; exact hunM (mem_inter.mp huin).2
  exact absurd (hmax M' hsw.1) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))


lemma no_aug1_of_max (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M)
    {u x y w : Fin 13} (huA : u ∈ ctx.A5) (hunM : u ∉ M.biUnion id)
    (hxy : ({x, y} : Finset (Fin 13)) ∈ M) (huw : u ≠ w) (hwnM : w ∉ M.biUnion id)
    (hux : ({u, x} : Finset (Fin 13)) ∈ ctx.K5) (hwy : ({w, y} : Finset (Fin 13)) ∈ ctx.K5) :
    False := by
  have haug := ctx.aug1_matching hM hxy huw hunM hwnM hux hwy
  let M' := insert ({w, y} : Finset (Fin 13)) (insert ({u, x} : Finset (Fin 13)) (M.erase {x, y}))
  have hsubM : M.biUnion id ⊆ M'.biUnion id := by
    rw [haug.2.2]; intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
  have hZle : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card :=
    card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
  have hAlt : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩, ?_⟩)
    intro heq
    have huin : u ∈ ctx.A5 ∩ M'.biUnion id := by
      rw [haug.2.2]; exact mem_inter.mpr ⟨huA, mem_insert_of_mem (mem_insert_self _ _)⟩
    rw [← heq] at huin; exact hunM (mem_inter.mp huin).2
  exact absurd (hmax M' haug.1) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))


lemma no_aug2_of_max (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M)
    {u x1 y1 x2 y2 w : Fin 13} (huA : u ∈ ctx.A5) (hunM : u ∉ M.biUnion id)
    (he1 : ({x1, y1} : Finset (Fin 13)) ∈ M) (he2 : ({x2, y2} : Finset (Fin 13)) ∈ M)
    (hne : ({x1, y1} : Finset (Fin 13)) ≠ {x2, y2}) (huw : u ≠ w) (hwnM : w ∉ M.biUnion id)
    (h1 : ({u, x1} : Finset (Fin 13)) ∈ ctx.K5) (h2 : ({y1, x2} : Finset (Fin 13)) ∈ ctx.K5)
    (h3 : ({w, y2} : Finset (Fin 13)) ∈ ctx.K5) : False := by
  have haug := ctx.aug2_matching hM he1 he2 hne huw hunM hwnM h1 h2 h3
  let M' := insert ({w, y2} : Finset (Fin 13))
    (insert ({y1, x2} : Finset (Fin 13))
      (insert ({u, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2})))
  have hsubM : M.biUnion id ⊆ M'.biUnion id := by
    rw [haug.2.2]; intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
  have hZle : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card :=
    card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
  have hAlt : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩, ?_⟩)
    intro heq
    have huin : u ∈ ctx.A5 ∩ M'.biUnion id := by
      rw [haug.2.2]; exact mem_inter.mpr ⟨huA, mem_insert_of_mem (mem_insert_self _ _)⟩
    rw [← heq] at huin; exact hunM (mem_inter.mp huin).2
  exact absurd (hmax M' haug.1) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))


lemma A5_sdiff_case_M2 (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M)
    (hM2 : M.card = 2) {u : Fin 13} (huA : u ∈ ctx.A5) (hunM : u ∉ M.biUnion id) :
    4 ≤ (ctx.A5 ∩ M.biUnion id).card := by
  have huW : u ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp huA).2).2
  have hVM_sub_W5 : M.biUnion id ⊆ ctx.W5 := fun x hx => by
    obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact (mem_filter.mp (hM.1 heM)).2 hxe
  have hVM4 : (M.biUnion id).card = 4 := by rw [ctx.card_biUnion_matching hM, hM2]
  have hIS_out : ∀ x ∈ ctx.W5 \ M.biUnion id, ∀ y ∈ ctx.W5 \ M.biUnion id,
      ({x, y} : Finset (Fin 13)) ∉ ctx.K5 := by
    intro x hx y hy hxyK
    have hi := ctx.isK5Matching_insert hM hxyK (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
    let M' := insert ({x, y} : Finset (Fin 13)) M
    have hsubM : M.biUnion id ⊆ M'.biUnion id := by
      rw [hi.2]; intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
    have hZle : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card :=
      card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
    have hAle : (ctx.A5 ∩ M.biUnion id).card ≤ (ctx.A5 ∩ M'.biUnion id).card :=
      card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
    have hnm : ({x, y} : Finset (Fin 13)) ∉ M := fun h =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
    exact absurd (hmax M' hi.1) (not_le_of_gt (ctx.matchScore_lt_of_card_lt hZle hAle (by rw [card_insert_of_notMem hnm]; omega)))
  have hNu_sub : ctx.W5.filter (fun w => ({u, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ M.biUnion id := by
    intro w hw; by_contra hwnM
    exact hIS_out u (mem_sdiff.mpr ⟨huW, hunM⟩) w (mem_sdiff.mpr ⟨(mem_filter.mp hw).1, hwnM⟩) (mem_filter.mp hw).2
  have hdegu := ctx.deg_K5_ge_2_of_A5 huA
  obtain ⟨e1, e2, he12, hMeq⟩ := card_eq_two.mp hM2
  have he1M : e1 ∈ M := hMeq ▸ mem_insert_self _ _
  have he2M : e2 ∈ M := hMeq ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨x1, y1, _, _, _, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 he1M)
  obtain ⟨x2, y2, _, _, _, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 he2M)
  have hVM_eq : M.biUnion id = {x1, y1, x2, y2} := by
    rw [hMeq, biUnion_insert, singleton_biUnion, id_eq, id_eq]
    ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have hcaseA : ∀ (p1 q1 p2 q2 : Fin 13),
      ({p1, q1} : Finset (Fin 13)) ∈ M → ({p2, q2} : Finset (Fin 13)) ∈ M →
      ({p1, q1} : Finset (Fin 13)) ≠ {p2, q2} →
      ({u, p1} : Finset (Fin 13)) ∈ ctx.K5 → ({u, q1} : Finset (Fin 13)) ∈ ctx.K5 →
      4 ≤ (ctx.A5 ∩ M.biUnion id).card := by
    intro p1 q1 p2 q2 hpM hqM hpq_ne hup1 huq1
    have hpM' : ({q1, p1} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hpM
    have hp1A : p1 ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM hpM huq1
    have hq1A : q1 ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM hpM' hup1
    have hdisj_pq : Disjoint ({p1, q1} : Finset (Fin 13)) {p2, q2} := hM.2 _ hpM _ hqM hpq_ne
    have hp1q1_ne : p1 ≠ q1 := by
      obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hpM)
      intro h; subst h; rw [pair_eq_singleton] at heq
      have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
    have hu_ne_p1 : u ≠ p1 := fun h => hunM (h ▸ mem_biUnion.mpr ⟨_, hpM, mem_insert_self _ _⟩)
    have hu_ne_q1 : u ≠ q1 := fun h => hunM (h ▸ mem_biUnion.mpr ⟨_, hpM, mem_insert_of_mem (mem_singleton_self _)⟩)
    have hVM_eq' : M.biUnion id = {p1, q1, p2, q2} := by
      have hMeq' : M = {{p1, q1}, {p2, q2}} :=
        (eq_of_subset_of_card_le (insert_subset hpM (singleton_subset_iff.mpr hqM))
          (by rw [card_pair hpq_ne, hM2])).symm
      rw [hMeq', biUnion_insert, singleton_biUnion, id_eq, id_eq]
      ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
    let C : Finset (Fin 13) := {u, p1, q1}
    have hCA : C ⊆ ctx.A5 := insert_subset huA (insert_subset hp1A (singleton_subset_iff.mpr hq1A))
    have hC3 : C.card = 3 := by rw [card_insert_of_notMem (by simp [hu_ne_p1, hu_ne_q1]), card_pair hp1q1_ne]
    have hC_no_out : ∀ c ∈ C, ∀ w ∈ ctx.W5 \ M.biUnion id, w ≠ u → ({c, w} : Finset (Fin 13)) ∉ ctx.K5 := by
      intro c hc w hw hwu hcwK
      have hwM : w ∉ M.biUnion id := (mem_sdiff.mp hw).2
      rcases mem_insert.mp hc with hc_u | hc'
      · rw [hc_u] at hcwK; exact hIS_out u (mem_sdiff.mpr ⟨huW, hunM⟩) w hw hcwK
      · rcases mem_insert.mp hc' with hc_p | hc''
        · rw [hc_p] at hcwK; exact ctx.no_aug1_of_max hM hmax huA hunM hpM' hwu.symm hwM huq1 (by rw [pair_comm]; exact hcwK)
        · rw [mem_singleton.mp hc''] at hcwK; exact ctx.no_aug1_of_max hM hmax huA hunM hpM hwu.symm hwM hup1 (by rw [pair_comm]; exact hcwK)
    have hhit_rs : ∀ r s : Fin 13, ({r, s} : Finset (Fin 13)) = {p2, q2} →
        (∃ c ∈ C, ({c, r} : Finset (Fin 13)) ∈ ctx.K5) →
        s ∈ ctx.A5 ∧ ∀ w ∈ ctx.W5 \ M.biUnion id, w ≠ u → ({s, w} : Finset (Fin 13)) ∉ ctx.K5 := by
      intro r s hrs ⟨c, hc, hcrK⟩
      have hrsM : ({r, s} : Finset (Fin 13)) ∈ M := hrs ▸ hqM
      have hrsM' : ({s, r} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hrsM
      have hp_ne_rs : ({p1, q1} : Finset (Fin 13)) ≠ {r, s} := hrs ▸ hpq_ne
      have hp'_ne_rs : ({q1, p1} : Finset (Fin 13)) ≠ {r, s} := by rw [pair_comm]; exact hp_ne_rs
      have hp_ne_sr : ({p1, q1} : Finset (Fin 13)) ≠ {s, r} := by rw [pair_comm s r]; exact hp_ne_rs
      have hp'_ne_sr : ({q1, p1} : Finset (Fin 13)) ≠ {s, r} := by rw [pair_comm s r]; exact hp'_ne_rs
      rcases mem_insert.mp hc with hc_u | hc'
      · rw [hc_u] at hcrK
        exact ⟨ctx.swap1_forces_A5 hM hmax huA hunM hrsM' hcrK, fun w hw hwu hswK =>
          ctx.no_aug1_of_max hM hmax huA hunM hrsM hwu.symm (mem_sdiff.mp hw).2 hcrK (by rw [pair_comm]; exact hswK)⟩
      · rcases mem_insert.mp hc' with hc_p | hc''
        · rw [hc_p] at hcrK
          exact ⟨ctx.swap2_forces_A5 hM hmax huA hunM hrsM' hpM hp_ne_sr.symm (by rw [pair_comm]; exact hcrK) huq1,
            fun w hw hwu hswK => ctx.no_aug2_of_max hM hmax huA hunM hpM' hrsM hp'_ne_rs hwu.symm (mem_sdiff.mp hw).2 huq1 hcrK (by rw [pair_comm]; exact hswK)⟩
        · rw [mem_singleton.mp hc''] at hcrK
          exact ⟨ctx.swap2_forces_A5 hM hmax huA hunM hrsM' hpM' hp'_ne_sr.symm (by rw [pair_comm]; exact hcrK) hup1,
            fun w hw hwu hswK => ctx.no_aug2_of_max hM hmax huA hunM hpM hrsM hp_ne_rs hwu.symm (mem_sdiff.mp hw).2 hup1 hcrK (by rw [pair_comm]; exact hswK)⟩
    have hdeg_contra : ∀ r s : Fin 13, ({r, s} : Finset (Fin 13)) = {p2, q2} →
        s ∈ ctx.A5 → (∀ c ∈ C, ({c, s} : Finset (Fin 13)) ∉ ctx.K5) →
        (∀ w ∈ ctx.W5 \ M.biUnion id, w ≠ u → ({s, w} : Finset (Fin 13)) ∉ ctx.K5) → False := by
      intro r s hrs hsA hnoC hnoW
      have hsub1 : ctx.W5.filter (fun w => ({s, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ {r} := by
        intro w hw
        have hwW : w ∈ ctx.W5 := (mem_filter.mp hw).1
        have hswK : ({s, w} : Finset (Fin 13)) ∈ ctx.K5 := (mem_filter.mp hw).2
        have hsw_ne : s ≠ w := by
          obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair hswK
          intro h; subst h; rw [pair_eq_singleton] at heq
          have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
        by_cases hwC : w ∈ C
        · exact absurd (by rw [pair_comm]; exact hswK) (hnoC w hwC)
        · by_cases hwM : w ∈ M.biUnion id
          · rw [hVM_eq'] at hwM
            have h1 : w ≠ p1 := fun h => hwC (h ▸ mem_insert_of_mem (mem_insert_self _ _))
            have h2 : w ≠ q1 := fun h => hwC (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            have hw_pq : w ∈ ({p2, q2} : Finset (Fin 13)) := by simp only [mem_insert, mem_singleton] at hwM ⊢; tauto
            rw [← hrs] at hw_pq
            rcases mem_insert.mp hw_pq with rfl | hws
            · exact mem_singleton_self _
            · exact absurd (mem_singleton.mp hws).symm hsw_ne
          · exact absurd hswK (hnoW w (mem_sdiff.mpr ⟨hwW, hwM⟩) (fun h => hwC (h ▸ mem_insert_self _ _)))
      have hle := card_le_card hsub1; rw [card_singleton] at hle
      have := ctx.deg_K5_ge_2_of_A5 hsA; omega
    by_cases hhit_p2 : ∃ c ∈ C, ({c, p2} : Finset (Fin 13)) ∈ ctx.K5
    · obtain ⟨hq2A, hq2_noW⟩ := hhit_rs p2 q2 rfl hhit_p2
      by_cases hhit_q2 : ∃ c ∈ C, ({c, q2} : Finset (Fin 13)) ∈ ctx.K5
      · obtain ⟨hp2A, _⟩ := hhit_rs q2 p2 (pair_comm _ _) hhit_q2
        have hsub : M.biUnion id ⊆ ctx.A5 ∩ M.biUnion id := fun z hz => by
          refine mem_inter.mpr ⟨?_, hz⟩
          rw [hVM_eq'] at hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have := card_le_card hsub; omega
      · push Not at hhit_q2; exact absurd (hdeg_contra p2 q2 rfl hq2A hhit_q2 hq2_noW) id
    · push Not at hhit_p2
      by_cases hhit_q2 : ∃ c ∈ C, ({c, q2} : Finset (Fin 13)) ∈ ctx.K5
      · obtain ⟨hp2A, hp2_noW⟩ := hhit_rs q2 p2 (pair_comm _ _) hhit_q2
        exact absurd (hdeg_contra q2 p2 (pair_comm _ _) hp2A hhit_p2 hp2_noW) id
      · push Not at hhit_q2
        have hnoC : ∀ c ∈ C, ∀ d ∈ ctx.W5 \ C, ({c, d} : Finset (Fin 13)) ∉ ctx.K5 := by
          intro c hc d hd
          have hdW : d ∈ ctx.W5 := (mem_sdiff.mp hd).1
          have hdnC : d ∉ C := (mem_sdiff.mp hd).2
          by_cases hdM : d ∈ M.biUnion id
          · rw [hVM_eq'] at hdM
            have h1 : d ≠ p1 := fun h => hdnC (h ▸ mem_insert_of_mem (mem_insert_self _ _))
            have h2 : d ≠ q1 := fun h => hdnC (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            simp only [mem_insert, mem_singleton] at hdM
            rcases hdM with rfl | rfl | rfl | rfl
            · exact absurd rfl h1
            · exact absurd rfl h2
            · exact hhit_p2 c hc
            · exact hhit_q2 c hc
          · exact hC_no_out c hc d (mem_sdiff.mpr ⟨hdW, hdM⟩) (fun h => hdnC (h ▸ mem_insert_self _ _))
        have hiso := ctx.isolated_3A5_structure hCA hC3 hnoC
        have hp2D : p2 ∈ ctx.W5 \ C := mem_sdiff.mpr ⟨(mem_filter.mp (hM.1 hqM)).2 (mem_insert_self _ _), by
          simp only [C, mem_insert, mem_singleton, not_or]
          exact ⟨fun h => hunM (h ▸ mem_biUnion.mpr ⟨_, hqM, mem_insert_self _ _⟩),
            fun h => disjoint_left.mp hdisj_pq (h ▸ mem_insert_self _ _) (mem_insert_self _ _),
            fun h => disjoint_left.mp hdisj_pq (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)⟩⟩
        have hq2D : q2 ∈ ctx.W5 \ C := mem_sdiff.mpr
          ⟨(mem_filter.mp (hM.1 hqM)).2 (mem_insert_of_mem (mem_singleton_self _)), by
          simp only [C, mem_insert, mem_singleton, not_or]
          exact ⟨fun h => hunM (h ▸ mem_biUnion.mpr ⟨_, hqM, mem_insert_of_mem (mem_singleton_self _)⟩),
            fun h => disjoint_left.mp hdisj_pq (h ▸ mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)),
            fun h => disjoint_left.mp hdisj_pq (h ▸ mem_insert_of_mem (mem_singleton_self _))
              (mem_insert_of_mem (mem_singleton_self _))⟩⟩
        exact absurd (hiso.2.2.2.2.2.2.2 p2 hp2D q2 hq2D (hM.1 hqM)) id
  have hcaseB : ∀ (p1 q1 p2 q2 : Fin 13),
      ({p1, q1} : Finset (Fin 13)) ∈ M → ({p2, q2} : Finset (Fin 13)) ∈ M →
      ({p1, q1} : Finset (Fin 13)) ≠ {p2, q2} →
      ({u, p1} : Finset (Fin 13)) ∈ ctx.K5 → ({u, p2} : Finset (Fin 13)) ∈ ctx.K5 →
      ({u, q1} : Finset (Fin 13)) ∉ ctx.K5 → ({u, q2} : Finset (Fin 13)) ∉ ctx.K5 →
      4 ≤ (ctx.A5 ∩ M.biUnion id).card := by
    intro p1 q1 p2 q2 hpM hqM hpq_ne hup1 hup2 hnuq1 hnuq2
    have hpM' : ({q1, p1} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hpM
    have hqM' : ({q2, p2} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hqM
    have hq1A : q1 ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM hpM' hup1
    have hq2A : q2 ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM hqM' hup2
    have hdisj_pq : Disjoint ({p1, q1} : Finset (Fin 13)) {p2, q2} := hM.2 _ hpM _ hqM hpq_ne
    have hVM_eq' : M.biUnion id = {p1, q1, p2, q2} := by
      have hMeq' : M = {{p1, q1}, {p2, q2}} :=
        (eq_of_subset_of_card_le (insert_subset hpM (singleton_subset_iff.mpr hqM))
          (by rw [card_pair hpq_ne, hM2])).symm
      rw [hMeq', biUnion_insert, singleton_biUnion, id_eq, id_eq]
      ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
    by_cases hq12 : ({q1, q2} : Finset (Fin 13)) ∈ ctx.K5
    · have hp1A : p1 ∈ ctx.A5 := ctx.swap2_forces_A5 hM hmax huA hunM hpM hqM'
        (by rw [pair_comm q2 p2]; exact hpq_ne) hq12 hup2
      have hp2A : p2 ∈ ctx.A5 := ctx.swap2_forces_A5 hM hmax huA hunM hqM hpM'
        (by rw [pair_comm q1 p1]; exact hpq_ne.symm) (by rw [pair_comm]; exact hq12) hup1
      have hsub : M.biUnion id ⊆ ctx.A5 ∩ M.biUnion id := fun z hz => by
        refine mem_inter.mpr ⟨?_, hz⟩
        rw [hVM_eq'] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have := card_le_card hsub; omega
    · have hq1M : q1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpM, mem_insert_of_mem (mem_singleton_self _)⟩
      have hq2M : q2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hqM, mem_insert_of_mem (mem_singleton_self _)⟩
      have hq1_ne_q2 : q1 ≠ q2 := fun h => disjoint_left.mp hdisj_pq
        (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
      let I : Finset (Fin 13) := insert q1 (insert q2 (ctx.W5 \ M.biUnion id))
      have hIW : I ⊆ ctx.W5 := insert_subset (hVM_sub_W5 hq1M) (insert_subset (hVM_sub_W5 hq2M) sdiff_subset)
      have hWdiff3 : (ctx.W5 \ M.biUnion id).card = 3 := by
        have h := card_sdiff_add_card_eq_card hVM_sub_W5; rw [ctx.card_W5, hVM4] at h; omega
      have hq1_nd : q1 ∉ ctx.W5 \ M.biUnion id := fun h => (mem_sdiff.mp h).2 hq1M
      have hq2_nd : q2 ∉ ctx.W5 \ M.biUnion id := fun h => (mem_sdiff.mp h).2 hq2M
      have hI5 : I.card = 5 := by
        rw [card_insert_of_notMem (by simp [hq1_ne_q2, hq1_nd]), card_insert_of_notMem hq2_nd, hWdiff3]
      have hq1_no : ∀ w ∈ ctx.W5 \ M.biUnion id, ({q1, w} : Finset (Fin 13)) ∉ ctx.K5 := by
        intro w hw hqwK
        by_cases hwu : w = u
        · exact hnuq1 (by rw [pair_comm, ← hwu]; exact hqwK)
        · exact ctx.no_aug1_of_max hM hmax huA hunM hpM (Ne.symm hwu) (mem_sdiff.mp hw).2 hup1 (by rw [pair_comm]; exact hqwK)
      have hq2_no : ∀ w ∈ ctx.W5 \ M.biUnion id, ({q2, w} : Finset (Fin 13)) ∉ ctx.K5 := by
        intro w hw hqwK
        by_cases hwu : w = u
        · exact hnuq2 (by rw [pair_comm, ← hwu]; exact hqwK)
        · exact ctx.no_aug1_of_max hM hmax huA hunM hqM (Ne.symm hwu) (mem_sdiff.mp hw).2 hup2 (by rw [pair_comm]; exact hqwK)
      have hIIS : ∀ a ∈ I, ∀ b ∈ I, ({a, b} : Finset (Fin 13)) ∉ ctx.K5 := by
        intro a ha b hb habK
        have hne_ab : a ≠ b := by
          obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair habK
          intro h; subst h; rw [pair_eq_singleton] at heq
          have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact hne_ab rfl
        · rcases mem_insert.mp hb' with rfl | hb''
          · exact hq12 habK
          · exact hq1_no b hb'' habK
        · rcases mem_insert.mp ha' with rfl | ha''
          · exact hq12 (by rw [pair_comm]; exact habK)
          · exact hq1_no a ha'' (by rw [pair_comm]; exact habK)
        · rcases mem_insert.mp ha' with rfl | ha'' <;> rcases mem_insert.mp hb' with rfl | hb''
          · exact hne_ab rfl
          · exact hq2_no b hb'' habK
          · exact hq2_no a ha'' (by rw [pair_comm]; exact habK)
          · exact hIS_out a ha'' b hb'' habK
      exact absurd (ctx.no_5IS_with_two_A5 hIW hI5 hIIS
        (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨huW, hunM⟩)))
        (mem_insert_self _ _) (fun h => hunM (h ▸ hq1M)) huA hq1A) id
  have h2_of_miss2 : ∀ p q r s : Fin 13, ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {p, q, r, s} →
      ({u, p} : Finset (Fin 13)) ∉ ctx.K5 → ({u, q} : Finset (Fin 13)) ∉ ctx.K5 →
      ({u, r} : Finset (Fin 13)) ∈ ctx.K5 ∧ ({u, s} : Finset (Fin 13)) ∈ ctx.K5 := by
    intro p q r s hsub4 hnp hnq
    have hsub2 : ctx.W5.filter (fun w => ({u, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ {r, s} := by
      intro w hw
      have hm := hsub4 (hVM_eq ▸ hNu_sub hw)
      simp only [mem_insert, mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl
      · exact absurd (mem_filter.mp hw).2 hnp
      · exact absurd (mem_filter.mp hw).2 hnq
      · exact Or.inl rfl
      · exact Or.inr rfl
    have heq2 : ctx.W5.filter (fun w => ({u, w} : Finset (Fin 13)) ∈ ctx.K5) = {r, s} :=
      eq_of_subset_of_card_le hsub2 (card_le_two.trans hdegu)
    exact ⟨(mem_filter.mp (show r ∈ ctx.W5.filter _ from heq2.symm ▸ mem_insert_self _ _)).2,
           (mem_filter.mp (show s ∈ ctx.W5.filter _ from heq2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩
  have he1M' : ({y1, x1} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact he1M
  have he2M' : ({y2, x2} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact he2M
  have he12_1 : ({y1, x1} : Finset (Fin 13)) ≠ {x2, y2} := by rw [pair_comm]; exact he12
  have he12_2 : ({x1, y1} : Finset (Fin 13)) ≠ {y2, x2} := by rw [pair_comm y2 x2]; exact he12
  have he12_3 : ({y1, x1} : Finset (Fin 13)) ≠ {y2, x2} := by rw [pair_comm y1 x1, pair_comm y2 x2]; exact he12
  by_cases h1x1 : ({u, x1} : Finset (Fin 13)) ∈ ctx.K5
  · by_cases h1y1 : ({u, y1} : Finset (Fin 13)) ∈ ctx.K5
    · exact hcaseA x1 y1 x2 y2 he1M he2M he12 h1x1 h1y1
    · by_cases h1x2 : ({u, x2} : Finset (Fin 13)) ∈ ctx.K5
      · by_cases h1y2 : ({u, y2} : Finset (Fin 13)) ∈ ctx.K5
        · exact hcaseA x2 y2 x1 y1 he2M he1M he12.symm h1x2 h1y2
        · exact hcaseB x1 y1 x2 y2 he1M he2M he12 h1x1 h1x2 h1y1 h1y2
      · have hsub_y1x2 : ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {y1, x2, x1, y2} :=
          insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
            (insert_subset (mem_insert_self _ _)
              (insert_subset (mem_insert_of_mem (mem_insert_self _ _))
                (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))))
        exact hcaseB x1 y1 y2 x2 he1M he2M' he12_2 h1x1 (h2_of_miss2 y1 x2 x1 y2 hsub_y1x2 h1y1 h1x2).2 h1y1 h1x2
  · by_cases h1y1 : ({u, y1} : Finset (Fin 13)) ∈ ctx.K5
    · by_cases h1x2 : ({u, x2} : Finset (Fin 13)) ∈ ctx.K5
      · by_cases h1y2 : ({u, y2} : Finset (Fin 13)) ∈ ctx.K5
        · exact hcaseA x2 y2 x1 y1 he2M he1M he12.symm h1x2 h1y2
        · exact hcaseB y1 x1 x2 y2 he1M' he2M he12_1 h1y1 h1x2 h1x1 h1y2
      · have hsub_x1x2 : ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {x1, x2, y1, y2} :=
          insert_subset (mem_insert_self _ _)
            (insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
              (insert_subset (mem_insert_of_mem (mem_insert_self _ _))
                (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))))
        exact hcaseB y1 x1 y2 x2 he1M' he2M' he12_3 h1y1 (h2_of_miss2 x1 x2 y1 y2 hsub_x1x2 h1x1 h1x2).2 h1x1 h1x2
    · have ⟨h1x2, h1y2⟩ := h2_of_miss2 x1 y1 x2 y2 Subset.rfl h1x1 h1y1
      exact hcaseA x2 y2 x1 y1 he2M he1M he12.symm h1x2 h1y2


lemma A5_sdiff_case_M3_out_hit (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M)
    {u o p1 q1 p2 q2 : Fin 13}
    (huA : u ∈ ctx.A5) (hunM : u ∉ M.biUnion id) (huO : u ∈ ctx.Out)
    (hoO : o ∈ ctx.Out) (hoA : o ∈ ctx.A5)
    (hMeq : M = {{ctx.v0, o}, {p1, q1}, {p2, q2}})
    (hpne0 : ({p1, q1} : Finset (Fin 13)) ≠ {ctx.v0, o})
    (hqne0 : ({p2, q2} : Finset (Fin 13)) ≠ {ctx.v0, o})
    (hpq_ne : ({p1, q1} : Finset (Fin 13)) ≠ {p2, q2})
    (hp1V : p1 ∈ ctx.Vstar) (hq1V : q1 ∈ ctx.Vstar)
    (hup1 : ({u, p1} : Finset (Fin 13)) ∈ ctx.K5) :
    4 ≤ (ctx.A5 ∩ M.biUnion id).card := by
  have huW : u ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp huA).2).2
  have huW' : u ∈ ctx.W5' := (mem_inter.mp huA).2
  have hv0o_M : ({ctx.v0, o} : Finset (Fin 13)) ∈ M := hMeq ▸ mem_insert_self _ _
  have hpM : ({p1, q1} : Finset (Fin 13)) ∈ M := hMeq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hqM : ({p2, q2} : Finset (Fin 13)) ∈ M := hMeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hpM' : ({q1, p1} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hpM
  have hqM' : ({q2, p2} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hqM
  have hpne0' : ({q1, p1} : Finset (Fin 13)) ≠ {ctx.v0, o} := by rw [pair_comm]; exact hpne0
  have hqne0' : ({q2, p2} : Finset (Fin 13)) ≠ {ctx.v0, o} := by rw [pair_comm]; exact hqne0
  have hdisj_p0 : Disjoint ({p1, q1} : Finset (Fin 13)) {ctx.v0, o} := hM.2 _ hpM _ hv0o_M hpne0
  have hdisj_q0 : Disjoint ({p2, q2} : Finset (Fin 13)) {ctx.v0, o} := hM.2 _ hqM _ hv0o_M hqne0
  have hdisj_pq : Disjoint ({p1, q1} : Finset (Fin 13)) {p2, q2} := hM.2 _ hpM _ hqM hpq_ne
  have hVM_sub_W5 : M.biUnion id ⊆ ctx.W5 := fun x hx => by
    obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact (mem_filter.mp (hM.1 heM)).2 hxe
  have hoM : o ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hv0o_M, mem_insert_of_mem (mem_singleton_self _)⟩
  have hp1M : p1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpM, mem_insert_self _ _⟩
  have hq1M : q1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpM, mem_insert_of_mem (mem_singleton_self _)⟩
  have hp2M : p2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hqM, mem_insert_self _ _⟩
  have hq2M : q2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hqM, mem_insert_of_mem (mem_singleton_self _)⟩
  have hoW : o ∈ ctx.W5 := hVM_sub_W5 hoM
  have hq1W : q1 ∈ ctx.W5 := hVM_sub_W5 hq1M
  have hp2W : p2 ∈ ctx.W5 := hVM_sub_W5 hp2M
  have hq2W : q2 ∈ ctx.W5 := hVM_sub_W5 hq2M
  have hv0o_ne : ctx.v0 ≠ o := (mem_erase.mp (mem_sdiff.mp hoO).1).1.symm
  have huo_ne : u ≠ o := fun h => hunM (h ▸ hoM)
  have huo_nK : ({u, o} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
    ctx.v0_notMem_A5 (ctx.swap1_forces_A5 hM hmax huA hunM hv0o_M h)
  have hp1q1_ne : p1 ≠ q1 := by
    obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hpM)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
  have hp2q2_ne : p2 ≠ q2 := by
    obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hqM)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
  have hq1A : q1 ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM hpM' hup1
  have hoq1_nK : ({o, q1} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
    ctx.v0_notMem_A5 (ctx.swap2_forces_A5 hM hmax huA hunM hv0o_M hpM' hpne0'.symm h hup1)
  have h4_of : ∀ a b c d : Fin 13, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      a ∈ M.biUnion id → b ∈ M.biUnion id → c ∈ M.biUnion id → d ∈ M.biUnion id →
      a ∈ ctx.A5 → b ∈ ctx.A5 → c ∈ ctx.A5 → d ∈ ctx.A5 →
      4 ≤ (ctx.A5 ∩ M.biUnion id).card := fun a b c d hab hac had hbc hbd hcd haM hbM hcM hdM haA hbA hcA hdA => by
    have hsub : ({a, b, c, d} : Finset (Fin 13)) ⊆ ctx.A5 ∩ M.biUnion id :=
      insert_subset (mem_inter.mpr ⟨haA, haM⟩) (insert_subset (mem_inter.mpr ⟨hbA, hbM⟩)
        (insert_subset (mem_inter.mpr ⟨hcA, hcM⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hdA, hdM⟩))))
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hab, hac, had]),
        card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd] at hle; exact hle
  have hhit2 : ∀ r s : Fin 13, ({r, s} : Finset (Fin 13)) ∈ M →
      ({r, s} : Finset (Fin 13)) ≠ {ctx.v0, o} → ({p1, q1} : Finset (Fin 13)) ≠ {r, s} →
      ({u, r} : Finset (Fin 13)) ∈ ctx.K5 → 4 ≤ (ctx.A5 ∩ M.biUnion id).card := by
    intro r s hrsM hrs0 hprs hur
    have hrsM' : ({s, r} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hrsM
    have hrs0' : ({s, r} : Finset (Fin 13)) ≠ {ctx.v0, o} := by rw [pair_comm]; exact hrs0
    have hsA : s ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM hrsM' hur
    have hos_nK : ({o, s} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
      ctx.v0_notMem_A5 (ctx.swap2_forces_A5 hM hmax huA hunM hv0o_M hrsM' hrs0'.symm h hur)
    have hd_r0 : Disjoint ({r, s} : Finset (Fin 13)) {ctx.v0, o} := hM.2 _ hrsM _ hv0o_M hrs0
    have hd_pr : Disjoint ({p1, q1} : Finset (Fin 13)) {r, s} := hM.2 _ hpM _ hrsM hprs
    have hrM : r ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hrsM, mem_insert_self _ _⟩
    have hsM : s ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hrsM, mem_insert_of_mem (mem_singleton_self _)⟩
    have ho_p1 : o ≠ p1 := fun h => disjoint_left.mp hdisj_p0 (h ▸ mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    have ho_q1 : o ≠ q1 := fun h => disjoint_left.mp hdisj_p0 (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
    have ho_r : o ≠ r := fun h => disjoint_left.mp hd_r0 (h ▸ mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    have ho_s : o ≠ s := fun h => disjoint_left.mp hd_r0 (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
    have hp1_s : p1 ≠ s := fun h => disjoint_left.mp hd_pr (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hq1_r : q1 ≠ r := fun h => disjoint_left.mp hd_pr (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
    have hq1_s : q1 ≠ s := fun h => disjoint_left.mp hd_pr (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hrs_ne : r ≠ s := by
      obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hrsM)
      intro h; subst h; rw [pair_eq_singleton] at heq
      have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
    by_cases huq1 : ({u, q1} : Finset (Fin 13)) ∈ ctx.K5
    · exact h4_of o p1 q1 s ho_p1 ho_q1 ho_s hp1q1_ne hp1_s hq1_s hoM hp1M hq1M hsM hoA
        (ctx.swap1_forces_A5 hM hmax huA hunM hpM huq1) hq1A hsA
    · by_cases hus : ({u, s} : Finset (Fin 13)) ∈ ctx.K5
      · exact h4_of o q1 r s ho_q1 ho_r ho_s hq1_r hq1_s hrs_ne hoM hq1M hrM hsM hoA hq1A
          (ctx.swap1_forces_A5 hM hmax huA hunM hrsM hus) hsA
      · by_cases hq1s : ({q1, s} : Finset (Fin 13)) ∈ ctx.K5
        · exact h4_of o p1 q1 s ho_p1 ho_q1 ho_s hp1q1_ne hp1_s hq1_s hoM hp1M hq1M hsM hoA
            (ctx.swap2_forces_A5 hM hmax huA hunM hpM hrsM' (by rw [pair_comm s r]; exact hprs) hq1s hur) hq1A hsA
        · let I4 : Finset (Fin 13) := {u, o, q1, s}
          have hI4A : I4 ⊆ ctx.A5 := insert_subset huA (insert_subset hoA (insert_subset hq1A (singleton_subset_iff.mpr hsA)))
          have hu_q1 : u ≠ q1 := fun h => hunM (h ▸ hq1M)
          have hu_s : u ≠ s := fun h => hunM (h ▸ hsM)
          have hI4c : I4.card = 4 := by
            rw [card_insert_of_notMem (by simp [huo_ne, hu_q1, hu_s]),
                card_insert_of_notMem (by simp [ho_q1, ho_s]), card_pair hq1_s]
          have hI4IS : ∀ a ∈ I4, ∀ b ∈ I4, ({a, b} : Finset (Fin 13)) ∉ ctx.K5 := by
            intro a ha b hb habK
            have hne_ab : a ≠ b := by
              obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair habK
              intro h; subst h; rw [pair_eq_singleton] at heq
              have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
            simp only [I4, mem_insert, mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
            · exact hne_ab rfl
            · exact huo_nK habK
            · exact huq1 habK
            · exact hus habK
            · exact huo_nK (by rw [pair_comm]; exact habK)
            · exact hne_ab rfl
            · exact hoq1_nK habK
            · exact hos_nK habK
            · exact huq1 (by rw [pair_comm]; exact habK)
            · exact hoq1_nK (by rw [pair_comm]; exact habK)
            · exact hne_ab rfl
            · exact hq1s habK
            · exact hus (by rw [pair_comm]; exact habK)
            · exact hos_nK (by rw [pair_comm]; exact habK)
            · exact hq1s (by rw [pair_comm]; exact habK)
            · exact hne_ab rfl
          exact absurd (ctx.no_4IS_in_A5 hI4A hI4c hI4IS) id
  by_cases hup2 : ({u, p2} : Finset (Fin 13)) ∈ ctx.K5
  · exact hhit2 p2 q2 hqM hqne0 hpq_ne hup2
  · by_cases huq2 : ({u, q2} : Finset (Fin 13)) ∈ ctx.K5
    · exact hhit2 q2 p2 hqM' hqne0' (by rw [pair_comm q2 p2]; exact hpq_ne) huq2
    · have ho_p1 : o ≠ p1 := fun h => disjoint_left.mp hdisj_p0 (h ▸ mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
      have ho_q1 : o ≠ q1 := fun h => disjoint_left.mp hdisj_p0 (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      have ho_p2 : o ≠ p2 := fun h => disjoint_left.mp hdisj_q0 (h ▸ mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
      have ho_q2 : o ≠ q2 := fun h => disjoint_left.mp hdisj_q0 (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      have hu_p2 : u ≠ p2 := fun h => hunM (h ▸ hp2M)
      have hu_q2 : u ≠ q2 := fun h => hunM (h ▸ hq2M)
      have hu_q1 : u ≠ q1 := fun h => hunM (h ▸ hq1M)
      by_cases huq1 : ({u, q1} : Finset (Fin 13)) ∈ ctx.K5
      · have hp1A : p1 ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM hpM huq1
        have hop1_nK : ({o, p1} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
          ctx.v0_notMem_A5 (ctx.swap2_forces_A5 hM hmax huA hunM hv0o_M hpM hpne0.symm h huq1)
        have hp1_p2 : p1 ≠ p2 := fun h => disjoint_left.mp hdisj_pq (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
        have hp1_q2 : p1 ≠ q2 := fun h => disjoint_left.mp hdisj_pq (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hq1_p2 : q1 ≠ p2 := fun h => disjoint_left.mp hdisj_pq (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
        have hq1_q2 : q1 ≠ q2 := fun h => disjoint_left.mp hdisj_pq (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
        by_cases h1 : ({p1, p2} : Finset (Fin 13)) ∈ ctx.K5
        · exact h4_of o p1 q1 q2 ho_p1 ho_q1 ho_q2 hp1q1_ne hp1_q2 hq1_q2 hoM hp1M hq1M hq2M hoA hp1A hq1A
            (ctx.swap2_forces_A5 hM hmax huA hunM hqM' hpM (by rw [pair_comm q2 p2]; exact hpq_ne.symm) (by rw [pair_comm]; exact h1) huq1)
        by_cases h2 : ({p1, q2} : Finset (Fin 13)) ∈ ctx.K5
        · exact h4_of o p1 q1 p2 ho_p1 ho_q1 ho_p2 hp1q1_ne hp1_p2 hq1_p2 hoM hp1M hq1M hp2M hoA hp1A hq1A
            (ctx.swap2_forces_A5 hM hmax huA hunM hqM hpM hpq_ne.symm (by rw [pair_comm]; exact h2) huq1)
        by_cases h3 : ({q1, p2} : Finset (Fin 13)) ∈ ctx.K5
        · exact h4_of o p1 q1 q2 ho_p1 ho_q1 ho_q2 hp1q1_ne hp1_q2 hq1_q2 hoM hp1M hq1M hq2M hoA hp1A hq1A
            (ctx.swap2_forces_A5 hM hmax huA hunM hqM' hpM' (by rw [pair_comm q2 p2, pair_comm q1 p1]; exact hpq_ne.symm) (by rw [pair_comm]; exact h3) hup1)
        by_cases h4 : ({q1, q2} : Finset (Fin 13)) ∈ ctx.K5
        · exact h4_of o p1 q1 p2 ho_p1 ho_q1 ho_p2 hp1q1_ne hp1_p2 hq1_p2 hoM hp1M hq1M hp2M hoA hp1A hq1A
            (ctx.swap2_forces_A5 hM hmax huA hunM hqM hpM' (by rw [pair_comm q1 p1]; exact hpq_ne.symm) (by rw [pair_comm]; exact h4) hup1)
        exact absurd (ctx.no_out_double_Vstar_miss huA hp1A hq1A hp1V hq1V hoO hoW hp2W hq2W
          (hM.1 hpM) (hM.1 hqM) huo_ne (fun h => hunM (h ▸ hp1M)) hu_q1 hu_p2 hu_q2 ho_p2 ho_q2
          (fun h => disjoint_left.mp hdisj_q0 (mem_insert_self _ _) (h ▸ mem_insert_self _ _))
          (fun h => disjoint_left.mp hdisj_q0 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _))
          (by rw [pair_comm]; exact huo_nK) hup2 huq2 hop1_nK h1 h2 hoq1_nK h3 h4) id
      · -- `u` misses `q1, o, p2, q2`: `{q1, o, u} ∈ L3`, so `u` needs `{u, p2, q2} ∈ L3`, contradiction!
        obtain ⟨colq, _, hq1s⟩ := mem_biUnion.mp hq1V
        obtain ⟨Bo, hBoL, hq1Bo, hoBo⟩ := not_not.mp ((ctx.pair_mem_K5_iff ho_q1.symm hq1W hoW).not.mp (by rw [pair_comm]; exact hoq1_nK))
        obtain ⟨Bu, hBuL, hq1Bu, huBu⟩ := not_not.mp ((ctx.pair_mem_K5_iff hu_q1.symm hq1W huW).not.mp (by rw [pair_comm]; exact huq1))
        have hv0_nBo : ctx.v0 ∉ Bo := fun hv0Bo => by
          have h1' : Bo ∈ univ.image ctx.sOf := by rw [← ctx.star_filter_eq]; exact mem_filter.mpr ⟨hBoL, hv0Bo⟩
          obtain ⟨c', _, rfl⟩ := mem_image.mp h1'
          exact (mem_sdiff.mp hoO).2 (mem_biUnion.mpr ⟨c', mem_univ _, mem_erase.mpr ⟨hv0o_ne.symm, hoBo⟩⟩)
        have hv0_nBu : ctx.v0 ∉ Bu := fun hv0Bu => by
          have h1' : Bu ∈ univ.image ctx.sOf := by rw [← ctx.star_filter_eq]; exact mem_filter.mpr ⟨hBuL, hv0Bu⟩
          obtain ⟨c', _, rfl⟩ := mem_image.mp h1'
          exact (mem_sdiff.mp huO).2 (mem_biUnion.mpr ⟨c', mem_univ _, mem_erase.mpr ⟨(mem_erase.mp huW').1, huBu⟩⟩)
        have hBo_eq_Bu : Bo = Bu := by
          by_contra hne
          have h1' : ctx.sOf colq ≠ Bo := fun h => hv0_nBo (h ▸ ctx.hsOf_v0 colq)
          have h2' : ctx.sOf colq ≠ Bu := fun h => hv0_nBu (h ▸ ctx.hsOf_v0 colq)
          have hsub3 : ({ctx.sOf colq, Bo, Bu} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => q1 ∈ b :=
            insert_subset (mem_filter.mpr ⟨ctx.hsOf_mem colq, (mem_erase.mp hq1s).2⟩)
              (insert_subset (mem_filter.mpr ⟨hBoL, hq1Bo⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hBuL, hq1Bu⟩)))
          have hle := card_le_card hsub3
          rw [card_insert_of_notMem (by simp [h1', h2']), card_pair hne] at hle
          have hq1d2 : ctx.d3 q1 ≤ 2 := (mem_filter.mp (mem_inter.mp hq1A).1).2
          change 3 ≤ ctx.d3 q1 at hle; omega
        have hBu_eq : Bu = {q1, o, u} := (eq_of_subset_of_card_le
          (insert_subset hq1Bu (insert_subset (hBo_eq_Bu ▸ hoBo) (singleton_subset_iff.mpr huBu))) (by
            rw [card_insert_of_notMem (by simp [ho_q1.symm, hu_q1.symm]), card_pair huo_ne.symm, ctx.card3 hBuL])).symm
        obtain ⟨tp2, htp2L, hu_tp2, hp2_tp2⟩ := not_not.mp ((ctx.pair_mem_K5_iff hu_p2 huW hp2W).not.mp hup2)
        obtain ⟨tq2, htq2L, hu_tq2, hq2_tq2⟩ := not_not.mp ((ctx.pair_mem_K5_iff hu_q2 huW hq2W).not.mp huq2)
        have htp2_ne_Bu : tp2 ≠ Bu := fun h => by
          rw [h, hBu_eq] at hp2_tp2
          rcases mem_insert.mp hp2_tp2 with h' | h'
          · exact disjoint_left.mp hdisj_pq (mem_insert_of_mem (mem_singleton_self _)) (h' ▸ mem_insert_self _ _)
          · rcases mem_insert.mp h' with h'' | h''
            · exact ho_p2 h''.symm
            · exact hu_p2 (mem_singleton.mp h'').symm
        have htq2_ne_Bu : tq2 ≠ Bu := fun h => by
          rw [h, hBu_eq] at hq2_tq2
          rcases mem_insert.mp hq2_tq2 with h' | h'
          · exact disjoint_left.mp hdisj_pq (mem_insert_of_mem (mem_singleton_self _)) (h' ▸ mem_insert_of_mem (mem_singleton_self _))
          · rcases mem_insert.mp h' with h'' | h''
            · exact ho_q2 h''.symm
            · exact hu_q2 (mem_singleton.mp h'').symm
        have htp2_ne_tq2 : tp2 ≠ tq2 := fun heq => by
          rw [heq] at hp2_tp2
          exact (ctx.pair_mem_K5_iff hp2q2_ne hp2W hq2W).mp (hM.1 hqM) ⟨tq2, htq2L, hp2_tp2, hq2_tq2⟩
        have hsub3 : ({Bu, tp2, tq2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => u ∈ b :=
          insert_subset (mem_filter.mpr ⟨hBuL, huBu⟩)
            (insert_subset (mem_filter.mpr ⟨htp2L, hu_tp2⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨htq2L, hu_tq2⟩)))
        have hle := card_le_card hsub3
        rw [card_insert_of_notMem (by simp [htp2_ne_Bu.symm, htq2_ne_Bu.symm]), card_pair htp2_ne_tq2] at hle
        have hud2 : ctx.d3 u ≤ 2 := (mem_filter.mp (mem_inter.mp huA).1).2
        change 3 ≤ ctx.d3 u at hle; omega


lemma A5_sdiff_case_M3_vstar_A (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M)
    {u o p1 q1 p2 q2 : Fin 13}
    (huA : u ∈ ctx.A5) (hunM : u ∉ M.biUnion id) (huV : u ∈ ctx.Vstar) (hoO : o ∈ ctx.Out)
    (hMeq : M = {{ctx.v0, o}, {p1, q1}, {p2, q2}})
    (hpne0 : ({p1, q1} : Finset (Fin 13)) ≠ {ctx.v0, o})
    (hqne0 : ({p2, q2} : Finset (Fin 13)) ≠ {ctx.v0, o})
    (hpq_ne : ({p1, q1} : Finset (Fin 13)) ≠ {p2, q2})
    (hup1 : ({u, p1} : Finset (Fin 13)) ∈ ctx.K5) (huq1 : ({u, q1} : Finset (Fin 13)) ∈ ctx.K5) :
    4 ≤ (ctx.A5 ∩ M.biUnion id).card := by
  have huW : u ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp huA).2).2
  have huW' : u ∈ ctx.W5' := (mem_inter.mp huA).2
  have hv0o_M : ({ctx.v0, o} : Finset (Fin 13)) ∈ M := hMeq ▸ mem_insert_self _ _
  have hpM : ({p1, q1} : Finset (Fin 13)) ∈ M := hMeq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hqM : ({p2, q2} : Finset (Fin 13)) ∈ M := hMeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hpM' : ({q1, p1} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hpM
  have hpne0' : ({q1, p1} : Finset (Fin 13)) ≠ {ctx.v0, o} := by rw [pair_comm]; exact hpne0
  have hM3 : M.card = 3 := by
    rw [hMeq, card_insert_of_notMem (by simp [hpne0.symm, hqne0.symm]), card_pair hpq_ne]
  have hVM_sub_W5 : M.biUnion id ⊆ ctx.W5 := fun x hx => by
    obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact (mem_filter.mp (hM.1 heM)).2 hxe
  have hVM6 : (M.biUnion id).card = 6 := by rw [ctx.card_biUnion_matching hM, hM3]
  have hWdiff1 : ctx.W5 \ M.biUnion id = {u} := by
    have h1 : (ctx.W5 \ M.biUnion id).card = 1 := by
      have h := card_sdiff_add_card_eq_card hVM_sub_W5; rw [ctx.card_W5, hVM6] at h; omega
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨huW, hunM⟩)) (by rw [card_singleton, h1])).symm
  have hVM_eq : M.biUnion id = {ctx.v0, o, p1, q1, p2, q2} := by
    rw [hMeq, biUnion_insert, biUnion_insert, singleton_biUnion, id_eq, id_eq, id_eq]
    ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have hdisj_p0 : Disjoint ({p1, q1} : Finset (Fin 13)) {ctx.v0, o} := hM.2 _ hpM _ hv0o_M hpne0
  have hdisj_q0 : Disjoint ({p2, q2} : Finset (Fin 13)) {ctx.v0, o} := hM.2 _ hqM _ hv0o_M hqne0
  have hdisj_pq : Disjoint ({p1, q1} : Finset (Fin 13)) {p2, q2} := hM.2 _ hpM _ hqM hpq_ne
  have hp1q1_ne : p1 ≠ q1 := by
    obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hpM)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
  have hp2q2_ne : p2 ≠ q2 := by
    obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hqM)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
  have hp1M : p1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpM, mem_insert_self _ _⟩
  have hq1M : q1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpM, mem_insert_of_mem (mem_singleton_self _)⟩
  have hp2M : p2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hqM, mem_insert_self _ _⟩
  have hq2M : q2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hqM, mem_insert_of_mem (mem_singleton_self _)⟩
  have hoM : o ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hv0o_M, mem_insert_of_mem (mem_singleton_self _)⟩
  have hoW : o ∈ ctx.W5 := hVM_sub_W5 hoM
  have hp2W : p2 ∈ ctx.W5 := hVM_sub_W5 hp2M
  have hq2W : q2 ∈ ctx.W5 := hVM_sub_W5 hq2M
  have hp1A : p1 ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM hpM huq1
  have hq1A : q1 ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM hpM' hup1
  have huo_nK : ({u, o} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
    ctx.v0_notMem_A5 (ctx.swap1_forces_A5 hM hmax huA hunM hv0o_M h)
  have hop1_nK : ({o, p1} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
    ctx.v0_notMem_A5 (ctx.swap2_forces_A5 hM hmax huA hunM hv0o_M hpM hpne0.symm h huq1)
  have hoq1_nK : ({o, q1} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
    ctx.v0_notMem_A5 (ctx.swap2_forces_A5 hM hmax huA hunM hv0o_M hpM' hpne0'.symm h hup1)
  have huv0_nK : ({u, ctx.v0} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
    (mem_sdiff.mp ((ctx.v0_pair_mem_K5_iff huW').mp (by rw [pair_comm]; exact h))).2 huV
  let C : Finset (Fin 13) := {u, p1, q1}
  have hCA : C ⊆ ctx.A5 := insert_subset huA (insert_subset hp1A (singleton_subset_iff.mpr hq1A))
  have hu_p1 : u ≠ p1 := fun h => hunM (h ▸ hp1M)
  have hu_q1 : u ≠ q1 := fun h => hunM (h ▸ hq1M)
  have hC3 : C.card = 3 := by
    rw [card_insert_of_notMem (by simp [hu_p1, hu_q1]), card_pair hp1q1_ne]
  have h4_of : ∀ a b c d : Fin 13, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      a ∈ M.biUnion id → b ∈ M.biUnion id → c ∈ M.biUnion id → d ∈ M.biUnion id →
      a ∈ ctx.A5 → b ∈ ctx.A5 → c ∈ ctx.A5 → d ∈ ctx.A5 →
      4 ≤ (ctx.A5 ∩ M.biUnion id).card := fun a b c d hab hac had hbc hbd hcd haM hbM hcM hdM haA hbA hcA hdA => by
    have hsub : ({a, b, c, d} : Finset (Fin 13)) ⊆ ctx.A5 ∩ M.biUnion id :=
      insert_subset (mem_inter.mpr ⟨haA, haM⟩) (insert_subset (mem_inter.mpr ⟨hbA, hbM⟩)
        (insert_subset (mem_inter.mpr ⟨hcA, hcM⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hdA, hdM⟩))))
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hab, hac, had]),
        card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd] at hle; exact hle
  -- Symmetric helper: if `C` hits `r` and misses `s` (where `{r, s} = {p2, q2}`), derive `4 ≤ |A5 ∩ VM|`!
  have hhit_one_side : ∀ r s : Fin 13, ({r, s} : Finset (Fin 13)) = {p2, q2} →
      (∃ c ∈ C, ({c, r} : Finset (Fin 13)) ∈ ctx.K5) →
      (∀ c ∈ C, ({c, s} : Finset (Fin 13)) ∉ ctx.K5) →
      4 ≤ (ctx.A5 ∩ M.biUnion id).card := by
    intro r s hrs ⟨c, hc, hcrK⟩ hno_s
    have hrsM : ({r, s} : Finset (Fin 13)) ∈ M := hrs ▸ hqM
    have hrsM' : ({s, r} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hrsM
    have hrs0 : ({r, s} : Finset (Fin 13)) ≠ {ctx.v0, o} := hrs ▸ hqne0
    have hrs0' : ({s, r} : Finset (Fin 13)) ≠ {ctx.v0, o} := by rw [pair_comm]; exact hrs0
    have hp_rs : ({p1, q1} : Finset (Fin 13)) ≠ {r, s} := hrs ▸ hpq_ne
    have hp_sr : ({p1, q1} : Finset (Fin 13)) ≠ {s, r} := by rw [pair_comm s r]; exact hp_rs
    have hp'_sr : ({q1, p1} : Finset (Fin 13)) ≠ {s, r} := by rw [pair_comm q1 p1]; exact hp_sr
    have hsA : s ∈ ctx.A5 := by
      rcases mem_insert.mp hc with hc_u | hc'
      · rw [hc_u] at hcrK; exact ctx.swap1_forces_A5 hM hmax huA hunM hrsM' hcrK
      · rcases mem_insert.mp hc' with hc_p | hc''
        · rw [hc_p] at hcrK; exact ctx.swap2_forces_A5 hM hmax huA hunM hrsM' hpM hp_sr.symm (by rw [pair_comm]; exact hcrK) huq1
        · rw [mem_singleton.mp hc''] at hcrK; exact ctx.swap2_forces_A5 hM hmax huA hunM hrsM' hpM' hp'_sr.symm (by rw [pair_comm]; exact hcrK) hup1
    by_cases hoA : o ∈ ctx.A5
    · have hsM : s ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hrsM, mem_insert_of_mem (mem_singleton_self _)⟩
      exact h4_of o p1 q1 s
        (fun h => disjoint_left.mp hdisj_p0 (h ▸ mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))
        (fun h => disjoint_left.mp hdisj_p0 (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _)))
        (fun h => disjoint_left.mp (hrs ▸ hdisj_q0) (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _)))
        hp1q1_ne
        (fun h => disjoint_left.mp (hrs ▸ hdisj_pq) (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _)))
        (fun h => disjoint_left.mp (hrs ▸ hdisj_pq) (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _)))
        hoM hp1M hq1M hsM hoA hp1A hq1A hsA
    · exfalso
      have hs_sub : ctx.W5.filter (fun w => ({s, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ {ctx.v0, o, r} := by
        intro w hw
        have hwW : w ∈ ctx.W5 := (mem_filter.mp hw).1
        have hswK : ({s, w} : Finset (Fin 13)) ∈ ctx.K5 := (mem_filter.mp hw).2
        have hsw_ne : s ≠ w := by
          obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair hswK
          intro h; subst h; rw [pair_eq_singleton] at heq
          have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
        by_cases hwC : w ∈ C
        · exact absurd (by rw [pair_comm]; exact hswK) (hno_s w hwC)
        · have hwM : w ∈ M.biUnion id := by
            by_contra hwnM
            exact hwC (mem_singleton.mp (hWdiff1 ▸ mem_sdiff.mpr ⟨hwW, hwnM⟩) ▸ mem_insert_self _ _)
          rw [hVM_eq] at hwM
          have h1 : w ≠ p1 := fun h => hwC (h ▸ mem_insert_of_mem (mem_insert_self _ _))
          have h2 : w ≠ q1 := fun h => hwC (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          simp only [mem_insert, mem_singleton] at hwM ⊢
          rcases hwM with hw0 | hwo | hwp1 | hwq1 | hwp2 | hwq2
          · exact Or.inl hw0
          · exact Or.inr (Or.inl hwo)
          · exact absurd hwp1 h1
          · exact absurd hwq1 h2
          · have hmem : p2 ∈ ({r, s} : Finset (Fin 13)) := hrs.symm ▸ mem_insert_self _ _
            rcases mem_insert.mp hmem with h' | h'
            · exact Or.inr (Or.inr (hwp2.trans h'))
            · exact absurd (hwp2.trans (mem_singleton.mp h')).symm hsw_ne
          · have hmem : q2 ∈ ({r, s} : Finset (Fin 13)) := hrs.symm ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hmem with h' | h'
            · exact Or.inr (Or.inr (hwq2.trans h'))
            · exact absurd (hwq2.trans (mem_singleton.mp h')).symm hsw_ne
      have hs_hit : ({s, ctx.v0} : Finset (Fin 13)) ∈ ctx.K5 ∨ ({s, o} : Finset (Fin 13)) ∈ ctx.K5 := by
        by_contra hno; push Not at hno
        have hsub1 : ctx.W5.filter (fun w => ({s, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ {r} := fun w hw => by
          have hm := hs_sub hw; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact absurd (mem_filter.mp hw).2 hno.1
          · exact absurd (mem_filter.mp hw).2 hno.2
          · rfl
        have hle := card_le_card hsub1; rw [card_singleton] at hle
        have := ctx.deg_K5_ge_2_of_A5 hsA; omega
      have hkill_ab : ∀ a b : Fin 13, ({a, b} : Finset (Fin 13)) = {ctx.v0, o} →
          a ∉ ctx.A5 → ({s, b} : Finset (Fin 13)) ∈ ctx.K5 → False := by
        intro a b hab haA hsb
        rcases mem_insert.mp hc with hc_u | hc'
        · rw [hc_u] at hcrK
          exact haA (ctx.swap2_forces_A5 hM hmax huA hunM (hab ▸ hv0o_M) hrsM' (hab ▸ hrs0'.symm) (by rw [pair_comm]; exact hsb) hcrK)
        · rcases mem_insert.mp hc' with hc_p | hc''
          · rw [hc_p] at hcrK
            exact ctx.swap3_contra_A5 hM hmax huA hunM haA (by rw [hab, hrs]; exact hMeq)
              (hab ▸ hpne0.symm) (hab ▸ hrs0.symm) hp_rs huq1 hcrK hsb
          · rw [mem_singleton.mp hc''] at hcrK
            exact ctx.swap3_contra_A5 hM hmax huA hunM haA (by rw [hab, hrs, pair_comm q1 p1]; exact hMeq)
              (hab ▸ hpne0'.symm) (hab ▸ hrs0.symm) (by rw [pair_comm q1 p1]; exact hp_rs) hup1 hcrK hsb
      rcases hs_hit with hsv0 | hso
      · exact hkill_ab o ctx.v0 (pair_comm _ _) hoA hsv0
      · exact hkill_ab ctx.v0 o rfl ctx.v0_notMem_A5 hso
  by_cases hhit_p2 : ∃ c ∈ C, ({c, p2} : Finset (Fin 13)) ∈ ctx.K5
  · by_cases hhit_q2 : ∃ c ∈ C, ({c, q2} : Finset (Fin 13)) ∈ ctx.K5
    · -- Both `p2` and `q2` are hit by `C`, so `p1, q1, p2, q2 ∈ A5`!
      have hgetA : ∀ r s : Fin 13, ({r, s} : Finset (Fin 13)) = {p2, q2} →
          (∃ c ∈ C, ({c, r} : Finset (Fin 13)) ∈ ctx.K5) → s ∈ ctx.A5 := by
        intro r s hrs ⟨c, hc, hcrK⟩
        have hrsM' : ({s, r} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hrs ▸ hqM
        have hp_sr : ({p1, q1} : Finset (Fin 13)) ≠ {s, r} := by rw [pair_comm s r, hrs]; exact hpq_ne
        have hp'_sr : ({q1, p1} : Finset (Fin 13)) ≠ {s, r} := by rw [pair_comm q1 p1]; exact hp_sr
        rcases mem_insert.mp hc with hc_u | hc'
        · rw [hc_u] at hcrK; exact ctx.swap1_forces_A5 hM hmax huA hunM hrsM' hcrK
        · rcases mem_insert.mp hc' with hc_p | hc''
          · rw [hc_p] at hcrK; exact ctx.swap2_forces_A5 hM hmax huA hunM hrsM' hpM hp_sr.symm (by rw [pair_comm]; exact hcrK) huq1
          · rw [mem_singleton.mp hc''] at hcrK; exact ctx.swap2_forces_A5 hM hmax huA hunM hrsM' hpM' hp'_sr.symm (by rw [pair_comm]; exact hcrK) hup1
      exact h4_of p1 q1 p2 q2 hp1q1_ne
        (fun h => disjoint_left.mp hdisj_pq (mem_insert_self _ _) (h ▸ mem_insert_self _ _))
        (fun h => disjoint_left.mp hdisj_pq (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _)))
        (fun h => disjoint_left.mp hdisj_pq (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _))
        (fun h => disjoint_left.mp hdisj_pq (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _)))
        hp2q2_ne hp1M hq1M hp2M hq2M hp1A hq1A (hgetA q2 p2 (pair_comm _ _) hhit_q2) (hgetA p2 q2 rfl hhit_p2)
    · push Not at hhit_q2; exact hhit_one_side p2 q2 rfl hhit_p2 hhit_q2
  · push Not at hhit_p2
    by_cases hhit_q2 : ∃ c ∈ C, ({c, q2} : Finset (Fin 13)) ∈ ctx.K5
    · exact hhit_one_side q2 p2 (pair_comm _ _) hhit_q2 hhit_p2
    · push Not at hhit_q2
      exfalso
      -- `C` has NO edges to `{o, p2, q2}`. Either `C` misses `v0` (`isolated_3A5_structure` kills `{v0, o}`),
      -- or one of `{p1, q1}` is in `Out` (`no_out_double_Vstar_miss` kills it)!
      by_cases hex_v0 : ({p1, ctx.v0} : Finset (Fin 13)) ∈ ctx.K5 ∨ ({q1, ctx.v0} : Finset (Fin 13)) ∈ ctx.K5
      · have hkill_r : ∀ r s : Fin 13, ({r, s} : Finset (Fin 13)) = {p1, q1} →
            ({r, ctx.v0} : Finset (Fin 13)) ∈ ctx.K5 → False := by
          intro r s hrs hrv0
          have hrC : r ∈ C := mem_insert_of_mem (hrs ▸ mem_insert_self _ _)
          have hsC : s ∈ C := mem_insert_of_mem (hrs ▸ mem_insert_of_mem (mem_singleton_self _))
          have hrA : r ∈ ctx.A5 := hCA hrC
          have hsA : s ∈ ctx.A5 := hCA hsC
          have hrO : r ∈ ctx.Out := (ctx.v0_pair_mem_K5_iff (mem_inter.mp hrA).2).mp (by rw [pair_comm]; exact hrv0)
          have hro : r ≠ o := fun h => disjoint_left.mp hdisj_p0 (hrs ▸ mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
          have hOut_eq : ctx.Out = {r, o} :=
            (eq_of_subset_of_card_le (insert_subset hrO (singleton_subset_iff.mpr hoO)) (by rw [card_pair hro, ctx.card_Out])).symm
          have hrs_ne : r ≠ s := by
            intro h; subst h; rw [pair_eq_singleton] at hrs
            have h1 := congrArg Finset.card hrs; rw [card_singleton, card_pair hp1q1_ne] at h1; omega
          have hso : s ≠ o := fun h => disjoint_left.mp hdisj_p0 (hrs ▸ mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
          have hsV : s ∈ ctx.Vstar := by
            by_contra hsnV
            have hsO : s ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hsA).2).1, mem_univ _⟩, hsnV⟩
            rw [hOut_eq] at hsO; rcases mem_insert.mp hsO with h | h
            · exact hrs_ne.symm h
            · exact hso (mem_singleton.mp h)
          have husK : ({u, s} : Finset (Fin 13)) ∈ ctx.K5 := by
            have hsm : s ∈ ({p1, q1} : Finset (Fin 13)) := hrs ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hsm with rfl | h'; exact hup1; rw [mem_singleton.mp h']; exact huq1
          have hno_os : ({o, s} : Finset (Fin 13)) ∉ ctx.K5 := by
            have hsm : s ∈ ({p1, q1} : Finset (Fin 13)) := hrs ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hsm with rfl | h'; exact hop1_nK; rw [mem_singleton.mp h']; exact hoq1_nK
          have hno_or : ({o, r} : Finset (Fin 13)) ∉ ctx.K5 := by
            have hrm : r ∈ ({p1, q1} : Finset (Fin 13)) := hrs ▸ mem_insert_self _ _
            rcases mem_insert.mp hrm with rfl | h'; exact hop1_nK; rw [mem_singleton.mp h']; exact hoq1_nK
          exact ctx.no_out_double_Vstar_miss hrA huA hsA huV hsV hoO hoW hp2W hq2W
            husK (hM.1 hqM) hro (fun h => hunM (h ▸ mem_biUnion.mpr ⟨_, hrs ▸ hpM, mem_insert_self _ _⟩)) hrs_ne
            (fun h => disjoint_left.mp hdisj_pq (hrs ▸ mem_insert_self _ _) (h ▸ mem_insert_self _ _))
            (fun h => disjoint_left.mp hdisj_pq (hrs ▸ mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _)))
            (fun h => disjoint_left.mp hdisj_q0 (h ▸ mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))
            (fun h => disjoint_left.mp hdisj_q0 (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _)))
            (fun h => disjoint_left.mp hdisj_q0 (mem_insert_self _ _) (h ▸ mem_insert_self _ _))
            (fun h => disjoint_left.mp hdisj_q0 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _))
            hno_or (hhit_p2 r hrC) (hhit_q2 r hrC)
            (by rw [pair_comm]; exact huo_nK) (hhit_p2 u (mem_insert_self _ _)) (hhit_q2 u (mem_insert_self _ _))
            hno_os (hhit_p2 s hsC) (hhit_q2 s hsC)
        rcases hex_v0 with hp1v0 | hq1v0
        · exact hkill_r p1 q1 rfl hp1v0
        · exact hkill_r q1 p1 (pair_comm _ _) hq1v0
      · push Not at hex_v0
        have hnoC : ∀ c ∈ C, ∀ d ∈ ctx.W5 \ C, ({c, d} : Finset (Fin 13)) ∉ ctx.K5 := by
          intro c hc d hd
          have hdW : d ∈ ctx.W5 := (mem_sdiff.mp hd).1
          have hdnC : d ∉ C := (mem_sdiff.mp hd).2
          have hdM : d ∈ M.biUnion id := by
            by_contra hdnM
            exact hdnC (mem_singleton.mp (hWdiff1 ▸ mem_sdiff.mpr ⟨hdW, hdnM⟩) ▸ mem_insert_self _ _)
          rw [hVM_eq] at hdM
          have h1 : d ≠ p1 := fun h => hdnC (h ▸ mem_insert_of_mem (mem_insert_self _ _))
          have h2 : d ≠ q1 := fun h => hdnC (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          simp only [mem_insert, mem_singleton] at hdM
          rcases hdM with rfl | rfl | rfl | rfl | rfl | rfl
          · rcases mem_insert.mp hc with rfl | hc'
            · exact huv0_nK
            · rcases mem_insert.mp hc' with rfl | hc''
              · exact hex_v0.1
              · rw [mem_singleton.mp hc'']; exact hex_v0.2
          · rcases mem_insert.mp hc with rfl | hc'
            · exact huo_nK
            · rcases mem_insert.mp hc' with rfl | hc''
              · rw [pair_comm]; exact hop1_nK
              · rw [mem_singleton.mp hc'', pair_comm]; exact hoq1_nK
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact hhit_p2 c hc
          · exact hhit_q2 c hc
        have hiso := ctx.isolated_3A5_structure hCA hC3 hnoC
        have hv0D : ctx.v0 ∈ ctx.W5 \ C := mem_sdiff.mpr ⟨ctx.v0_mem_W5, fun h => ctx.v0_notMem_A5 (hCA h)⟩
        have hoD : o ∈ ctx.W5 \ C := mem_sdiff.mpr ⟨hoW, by
          simp only [C, mem_insert, mem_singleton, not_or]
          exact ⟨fun h => hunM (h ▸ hoM),
            fun h => disjoint_left.mp hdisj_p0 (h ▸ mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)),
            fun h => disjoint_left.mp hdisj_p0 (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))⟩⟩
        exact hiso.2.2.2.2.2.2.2 ctx.v0 hv0D o hoD (hM.1 hv0o_M)


lemma A5_sdiff_case_M3_vstar_B (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M)
    {u o p1 q1 p2 q2 : Fin 13}
    (huA : u ∈ ctx.A5) (hunM : u ∉ M.biUnion id) (huV : u ∈ ctx.Vstar) (hoO : o ∈ ctx.Out)
    (hMeq : M = {{ctx.v0, o}, {p1, q1}, {p2, q2}})
    (hpne0 : ({p1, q1} : Finset (Fin 13)) ≠ {ctx.v0, o})
    (hqne0 : ({p2, q2} : Finset (Fin 13)) ≠ {ctx.v0, o})
    (hpq_ne : ({p1, q1} : Finset (Fin 13)) ≠ {p2, q2})
    (hup1 : ({u, p1} : Finset (Fin 13)) ∈ ctx.K5) (hup2 : ({u, p2} : Finset (Fin 13)) ∈ ctx.K5)
    (hnuq1 : ({u, q1} : Finset (Fin 13)) ∉ ctx.K5) (hnuq2 : ({u, q2} : Finset (Fin 13)) ∉ ctx.K5) :
    4 ≤ (ctx.A5 ∩ M.biUnion id).card := by
  have hv0o_M : ({ctx.v0, o} : Finset (Fin 13)) ∈ M := hMeq ▸ mem_insert_self _ _
  have hpM : ({p1, q1} : Finset (Fin 13)) ∈ M := hMeq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hqM : ({p2, q2} : Finset (Fin 13)) ∈ M := hMeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hpM' : ({q1, p1} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hpM
  have hqM' : ({q2, p2} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hqM
  have hpne0' : ({q1, p1} : Finset (Fin 13)) ≠ {ctx.v0, o} := by rw [pair_comm]; exact hpne0
  have hqne0' : ({q2, p2} : Finset (Fin 13)) ≠ {ctx.v0, o} := by rw [pair_comm]; exact hqne0
  have hdisj_p0 : Disjoint ({p1, q1} : Finset (Fin 13)) {ctx.v0, o} := hM.2 _ hpM _ hv0o_M hpne0
  have hdisj_q0 : Disjoint ({p2, q2} : Finset (Fin 13)) {ctx.v0, o} := hM.2 _ hqM _ hv0o_M hqne0
  have hdisj_pq : Disjoint ({p1, q1} : Finset (Fin 13)) {p2, q2} := hM.2 _ hpM _ hqM hpq_ne
  have hVM_sub_W5 : M.biUnion id ⊆ ctx.W5 := fun x hx => by
    obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact (mem_filter.mp (hM.1 heM)).2 hxe
  have hp1M : p1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpM, mem_insert_self _ _⟩
  have hq1M : q1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpM, mem_insert_of_mem (mem_singleton_self _)⟩
  have hp2M : p2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hqM, mem_insert_self _ _⟩
  have hq2M : q2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hqM, mem_insert_of_mem (mem_singleton_self _)⟩
  have hoM : o ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hv0o_M, mem_insert_of_mem (mem_singleton_self _)⟩
  have hoW : o ∈ ctx.W5 := hVM_sub_W5 hoM
  have hp1q1_ne : p1 ≠ q1 := by
    obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hpM)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
  have hp2q2_ne : p2 ≠ q2 := by
    obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hqM)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
  have hq1A : q1 ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM hpM' hup1
  have hq2A : q2 ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM hqM' hup2
  have huo_nK : ({u, o} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
    ctx.v0_notMem_A5 (ctx.swap1_forces_A5 hM hmax huA hunM hv0o_M h)
  have hoq1_nK : ({o, q1} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
    ctx.v0_notMem_A5 (ctx.swap2_forces_A5 hM hmax huA hunM hv0o_M hpM' hpne0'.symm h hup1)
  have hoq2_nK : ({o, q2} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
    ctx.v0_notMem_A5 (ctx.swap2_forces_A5 hM hmax huA hunM hv0o_M hqM' hqne0'.symm h hup2)
  by_cases hq12 : ({q1, q2} : Finset (Fin 13)) ∈ ctx.K5
  · have hp1A : p1 ∈ ctx.A5 := ctx.swap2_forces_A5 hM hmax huA hunM hpM hqM' (by rw [pair_comm q2 p2]; exact hpq_ne) hq12 hup2
    have hp2A : p2 ∈ ctx.A5 := ctx.swap2_forces_A5 hM hmax huA hunM hqM hpM' (by rw [pair_comm q1 p1]; exact hpq_ne.symm) (by rw [pair_comm]; exact hq12) hup1
    have hsub : ({p1, q1, p2, q2} : Finset (Fin 13)) ⊆ ctx.A5 ∩ M.biUnion id :=
      insert_subset (mem_inter.mpr ⟨hp1A, hp1M⟩) (insert_subset (mem_inter.mpr ⟨hq1A, hq1M⟩)
        (insert_subset (mem_inter.mpr ⟨hp2A, hp2M⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hq2A, hq2M⟩))))
    have hle := card_le_card hsub
    have hp1_p2 : p1 ≠ p2 := fun h => disjoint_left.mp hdisj_pq (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hp1_q2 : p1 ≠ q2 := fun h => disjoint_left.mp hdisj_pq (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hq1_p2 : q1 ≠ p2 := fun h => disjoint_left.mp hdisj_pq (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
    have hq1_q2 : q1 ≠ q2 := fun h => disjoint_left.mp hdisj_pq (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    rw [card_insert_of_notMem (by simp [hp1q1_ne, hp1_p2, hp1_q2]),
        card_insert_of_notMem (by simp [hq1_p2, hq1_q2]), card_pair hp2q2_ne] at hle
    exact hle
  · exfalso
    have hu_q1 : u ≠ q1 := fun h => hunM (h ▸ hq1M)
    have hu_q2 : u ≠ q2 := fun h => hunM (h ▸ hq2M)
    have hq1_q2 : q1 ≠ q2 := fun h => disjoint_left.mp hdisj_pq
      (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    by_cases hoA : o ∈ ctx.A5
    · have huo : u ≠ o := fun h => hunM (h ▸ hoM)
      have ho_q1 : o ≠ q1 := fun h => disjoint_left.mp hdisj_p0 (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      have ho_q2 : o ≠ q2 := fun h => disjoint_left.mp hdisj_q0 (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      let I4 : Finset (Fin 13) := {u, o, q1, q2}
      have hI4A : I4 ⊆ ctx.A5 := insert_subset huA (insert_subset hoA (insert_subset hq1A (singleton_subset_iff.mpr hq2A)))
      have hI4c : I4.card = 4 := by
        rw [card_insert_of_notMem (by simp [huo, hu_q1, hu_q2]),
            card_insert_of_notMem (by simp [ho_q1, ho_q2]), card_pair hq1_q2]
      have hI4IS : ∀ a ∈ I4, ∀ b ∈ I4, ({a, b} : Finset (Fin 13)) ∉ ctx.K5 := by
        intro a ha b hb habK
        have hne_ab : a ≠ b := by
          obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair habK
          intro h; subst h; rw [pair_eq_singleton] at heq
          have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
        simp only [I4, mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact hne_ab rfl
        · exact huo_nK habK
        · exact hnuq1 habK
        · exact hnuq2 habK
        · exact huo_nK (by rw [pair_comm]; exact habK)
        · exact hne_ab rfl
        · exact hoq1_nK habK
        · exact hoq2_nK habK
        · exact hnuq1 (by rw [pair_comm]; exact habK)
        · exact hoq1_nK (by rw [pair_comm]; exact habK)
        · exact hne_ab rfl
        · exact hq12 habK
        · exact hnuq2 (by rw [pair_comm]; exact habK)
        · exact hoq2_nK (by rw [pair_comm]; exact habK)
        · exact hq12 (by rw [pair_comm]; exact habK)
        · exact hne_ab rfl
      exact ctx.no_4IS_in_A5 hI4A hI4c hI4IS
    · have hq1V : q1 ∈ ctx.Vstar := by
        by_contra hq1nV
        have hq1O : q1 ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hq1A).2).1, mem_univ _⟩, hq1nV⟩
        exact hoA (ctx.swap2_forces_A5 hM hmax huA hunM (by rw [pair_comm]; exact hv0o_M) hpM'
          (by rw [pair_comm]; exact hpne0'.symm) ((ctx.v0_pair_mem_K5_iff (mem_inter.mp hq1A).2).mpr hq1O) hup1)
      have hq2V : q2 ∈ ctx.Vstar := by
        by_contra hq2nV
        have hq2O : q2 ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hq2A).2).1, mem_univ _⟩, hq2nV⟩
        exact hoA (ctx.swap2_forces_A5 hM hmax huA hunM (by rw [pair_comm]; exact hv0o_M) hqM'
          (by rw [pair_comm]; exact hqne0'.symm) ((ctx.v0_pair_mem_K5_iff (mem_inter.mp hq2A).2).mpr hq2O) hup2)
      exact ctx.no_3Vstar_Out_4IS huA hq1A hq2A huV hq1V hq2V hoO hoW
        hu_q1 hu_q2 hq1_q2 hnuq1 hnuq2 hq12 huo_nK
        (by rw [pair_comm]; exact hoq1_nK) (by rw [pair_comm]; exact hoq2_nK)


lemma A5_sdiff_case_M3 (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M)
    (hM3 : M.card = 3) {u : Fin 13} (huA : u ∈ ctx.A5) (hunM : u ∉ M.biUnion id) :
    4 ≤ (ctx.A5 ∩ M.biUnion id).card := by
  have huW' : u ∈ ctx.W5' := (mem_inter.mp huA).2
  have huW : u ∈ ctx.W5 := (mem_erase.mp huW').2
  have hVM_sub_W5 : M.biUnion id ⊆ ctx.W5 := fun x hx => by
    obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact (mem_filter.mp (hM.1 heM)).2 hxe
  have hNu_sub : ctx.W5.filter (fun w => ({u, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ M.biUnion id := by
    intro w hw; by_contra hwnM
    have hi := ctx.isK5Matching_insert hM (mem_filter.mp hw).2 hunM hwnM
    let M' := insert ({u, w} : Finset (Fin 13)) M
    have hsubM : M.biUnion id ⊆ M'.biUnion id := by
      rw [hi.2]; intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
    have hZle : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card :=
      card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
    have hAlt : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩, ?_⟩)
      intro heq
      have huin : u ∈ ctx.A5 ∩ M'.biUnion id := by rw [hi.2]; exact mem_inter.mpr ⟨huA, mem_insert_self _ _⟩
      rw [← heq] at huin; exact hunM (mem_inter.mp huin).2
    exact absurd (hmax M' hi.1) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))
  have hdegu := ctx.deg_K5_ge_2_of_A5 huA
  have hVM6 : (M.biUnion id).card = 6 := by rw [ctx.card_biUnion_matching hM, hM3]
  have hWdiff1 : (ctx.W5 \ M.biUnion id).card = 1 := by
    have h := card_sdiff_add_card_eq_card hVM_sub_W5; rw [ctx.card_W5, hVM6] at h; omega
  have hv0M : ctx.v0 ∈ M.biUnion id := by
    by_contra h
    have hsub : ({u, ctx.v0} : Finset (Fin 13)) ⊆ ctx.W5 \ M.biUnion id :=
      insert_subset (mem_sdiff.mpr ⟨huW, hunM⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ctx.v0_mem_W5, h⟩))
    have hle := card_le_card hsub; rw [card_pair (mem_erase.mp huW').1, hWdiff1] at hle; omega
  obtain ⟨o, hv0o_ne, hoW, hv0o_M⟩ := ctx.exists_partner_of_mem_matching hM hv0M
  have hoO : o ∈ ctx.Out := (ctx.v0_pair_mem_K5_iff (mem_erase.mpr ⟨hv0o_ne.symm, hoW⟩)).mp (hM.1 hv0o_M)
  have huo_nK : ({u, o} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
    ctx.v0_notMem_A5 (ctx.swap1_forces_A5 hM hmax huA hunM hv0o_M h)
  have hMrem2 : (M.erase {ctx.v0, o}).card = 2 := by rw [card_erase_of_mem hv0o_M, hM3]
  obtain ⟨e1, e2, he12, hMeq2⟩ := card_eq_two.mp hMrem2
  have he1M'0 : e1 ∈ M.erase {ctx.v0, o} := hMeq2 ▸ mem_insert_self _ _
  have he2M'0 : e2 ∈ M.erase {ctx.v0, o} := hMeq2 ▸ mem_insert_of_mem (mem_singleton_self _)
  have he1M : e1 ∈ M := mem_of_mem_erase he1M'0
  have he2M : e2 ∈ M := mem_of_mem_erase he2M'0
  have he1_ne0 : e1 ≠ {ctx.v0, o} := (mem_erase.mp he1M'0).1
  have he2_ne0 : e2 ≠ {ctx.v0, o} := (mem_erase.mp he2M'0).1
  obtain ⟨x1, y1, _, _, _, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 he1M)
  obtain ⟨x2, y2, _, _, _, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 he2M)
  have hMeq3 : M = {{ctx.v0, o}, {x1, y1}, {x2, y2}} := by rw [← insert_erase hv0o_M, hMeq2]
  have hMeq3_swap12 : M = {{ctx.v0, o}, {x2, y2}, {x1, y1}} := by
    rw [hMeq3]; ext e; simp only [mem_insert, mem_singleton]; tauto
  have hVM_eq : M.biUnion id = {ctx.v0, o, x1, y1, x2, y2} := by
    rw [hMeq3, biUnion_insert, biUnion_insert, singleton_biUnion, id_eq, id_eq, id_eq]
    ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have hdisj_e1_0 : Disjoint ({x1, y1} : Finset (Fin 13)) {ctx.v0, o} := hM.2 _ he1M _ hv0o_M he1_ne0
  have hdisj_e2_0 : Disjoint ({x2, y2} : Finset (Fin 13)) {ctx.v0, o} := hM.2 _ he2M _ hv0o_M he2_ne0
  by_cases huO : u ∈ ctx.Out
  · have huv0K : ({u, ctx.v0} : Finset (Fin 13)) ∈ ctx.K5 := by
      rw [pair_comm]; exact (ctx.v0_pair_mem_K5_iff huW').mpr huO
    have hoA : o ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM (by rw [pair_comm]; exact hv0o_M) huv0K
    have huo_ne : u ≠ o := fun h => hunM (h ▸ mem_biUnion.mpr ⟨_, hv0o_M, mem_insert_of_mem (mem_singleton_self _)⟩)
    have hOut_eq : ctx.Out = {u, o} :=
      (eq_of_subset_of_card_le (insert_subset huO (singleton_subset_iff.mpr hoO)) (by rw [card_pair huo_ne, ctx.card_Out])).symm
    have hmem_Vstar : ∀ z ∈ ({x1, y1, x2, y2} : Finset (Fin 13)), z ∈ ctx.Vstar := by
      intro z hz
      have hzv0 : z ≠ ctx.v0 := by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact fun h => disjoint_left.mp hdisj_e1_0 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
        · exact fun h => disjoint_left.mp hdisj_e1_0 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
        · exact fun h => disjoint_left.mp hdisj_e2_0 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
        · exact fun h => disjoint_left.mp hdisj_e2_0 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
      have hzo : z ≠ o := by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact fun h => disjoint_left.mp hdisj_e1_0 (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
        · exact fun h => disjoint_left.mp hdisj_e1_0 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
        · exact fun h => disjoint_left.mp hdisj_e2_0 (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
        · exact fun h => disjoint_left.mp hdisj_e2_0 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hzu : z ≠ u := fun h => by
        apply hunM; rw [← h, hVM_eq]; exact mem_insert_of_mem (mem_insert_of_mem hz)
      by_contra hznV
      have hzO : z ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv0, mem_univ _⟩, hznV⟩
      rw [hOut_eq] at hzO; rcases mem_insert.mp hzO with h | h; exact hzu h; exact hzo (mem_singleton.mp h)
    have hdegW' := ctx.deg_K5_W5'_ge_of_Out huW'
    have hud2 : ctx.d3 u ≤ 2 := (mem_filter.mp (mem_inter.mp huA).1).2
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (ctx.W5'.filter fun w => ({u, w} : Finset (Fin 13)) ∈ ctx.K5).card)
    have hwW' : w ∈ ctx.W5' := (mem_filter.mp hw).1
    have huwK : ({u, w} : Finset (Fin 13)) ∈ ctx.K5 := (mem_filter.mp hw).2
    have hwM : w ∈ M.biUnion id := hNu_sub (mem_filter.mpr ⟨(mem_erase.mp hwW').2, huwK⟩)
    have hwv0 : w ≠ ctx.v0 := (mem_erase.mp hwW').1
    have hwo : w ≠ o := fun h => huo_nK (h ▸ huwK)
    rw [hVM_eq] at hwM; simp only [mem_insert, mem_singleton] at hwM
    have hx1V : x1 ∈ ctx.Vstar := hmem_Vstar x1 (mem_insert_self _ _)
    have hy1V : y1 ∈ ctx.Vstar := hmem_Vstar y1 (mem_insert_of_mem (mem_insert_self _ _))
    have hx2V : x2 ∈ ctx.Vstar := hmem_Vstar x2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    have hy2V : y2 ∈ ctx.Vstar := hmem_Vstar y2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    rcases hwM with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hwv0
    · exact absurd rfl hwo
    · exact ctx.A5_sdiff_case_M3_out_hit hM hmax huA hunM huO hoO hoA hMeq3 he1_ne0 he2_ne0 he12 hx1V hy1V huwK
    · exact ctx.A5_sdiff_case_M3_out_hit hM hmax huA hunM huO hoO hoA (by rw [pair_comm w x1]; exact hMeq3)
        (by rw [pair_comm]; exact he1_ne0) he2_ne0 (by rw [pair_comm]; exact he12) hy1V hx1V huwK
    · exact ctx.A5_sdiff_case_M3_out_hit hM hmax huA hunM huO hoO hoA hMeq3_swap12 he2_ne0 he1_ne0 he12.symm hx2V hy2V huwK
    · exact ctx.A5_sdiff_case_M3_out_hit hM hmax huA hunM huO hoO hoA (by rw [pair_comm w x2]; exact hMeq3_swap12)
        (by rw [pair_comm]; exact he2_ne0) he1_ne0 (by rw [pair_comm]; exact he12.symm) hy2V hx2V huwK
  · have huV : u ∈ ctx.Vstar := by
      by_contra hunV; exact huO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp huW').1, mem_univ _⟩, hunV⟩)
    have huv0_nK : ({u, ctx.v0} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
      huO ((ctx.v0_pair_mem_K5_iff huW').mp (by rw [pair_comm]; exact h))
    have hNu_sub4 : ctx.W5.filter (fun w => ({u, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ {x1, y1, x2, y2} := by
      intro w hw
      have hwM := hNu_sub hw
      rw [hVM_eq] at hwM; simp only [mem_insert, mem_singleton] at hwM ⊢
      rcases hwM with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (mem_filter.mp hw).2 huv0_nK
      · exact absurd (mem_filter.mp hw).2 huo_nK
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have h2_of_miss2 : ∀ p q r s : Fin 13, ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {p, q, r, s} →
        ({u, p} : Finset (Fin 13)) ∉ ctx.K5 → ({u, q} : Finset (Fin 13)) ∉ ctx.K5 →
        ({u, r} : Finset (Fin 13)) ∈ ctx.K5 ∧ ({u, s} : Finset (Fin 13)) ∈ ctx.K5 := by
      intro p q r s hsub4 hnp hnq
      have hsub2 : ctx.W5.filter (fun w => ({u, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ {r, s} := by
        intro w hw
        have hm := hsub4 (hNu_sub4 hw)
        simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd (mem_filter.mp hw).2 hnp
        · exact absurd (mem_filter.mp hw).2 hnq
        · exact Or.inl rfl
        · exact Or.inr rfl
      have heq2 : ctx.W5.filter (fun w => ({u, w} : Finset (Fin 13)) ∈ ctx.K5) = {r, s} :=
        eq_of_subset_of_card_le hsub2 (card_le_two.trans hdegu)
      exact ⟨(mem_filter.mp (show r ∈ ctx.W5.filter _ from heq2.symm ▸ mem_insert_self _ _)).2,
             (mem_filter.mp (show s ∈ ctx.W5.filter _ from heq2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩
    have he1_ne0' : ({y1, x1} : Finset (Fin 13)) ≠ {ctx.v0, o} := by rw [pair_comm]; exact he1_ne0
    have he2_ne0' : ({y2, x2} : Finset (Fin 13)) ≠ {ctx.v0, o} := by rw [pair_comm]; exact he2_ne0
    have he12_1 : ({y1, x1} : Finset (Fin 13)) ≠ {x2, y2} := by rw [pair_comm]; exact he12
    have he12_2 : ({x1, y1} : Finset (Fin 13)) ≠ {y2, x2} := by rw [pair_comm y2 x2]; exact he12
    have he12_3 : ({y1, x1} : Finset (Fin 13)) ≠ {y2, x2} := by rw [pair_comm y1 x1, pair_comm y2 x2]; exact he12
    by_cases h1x1 : ({u, x1} : Finset (Fin 13)) ∈ ctx.K5
    · by_cases h1y1 : ({u, y1} : Finset (Fin 13)) ∈ ctx.K5
      · exact ctx.A5_sdiff_case_M3_vstar_A hM hmax huA hunM huV hoO hMeq3 he1_ne0 he2_ne0 he12 h1x1 h1y1
      · by_cases h1x2 : ({u, x2} : Finset (Fin 13)) ∈ ctx.K5
        · by_cases h1y2 : ({u, y2} : Finset (Fin 13)) ∈ ctx.K5
          · exact ctx.A5_sdiff_case_M3_vstar_A hM hmax huA hunM huV hoO hMeq3_swap12 he2_ne0 he1_ne0 he12.symm h1x2 h1y2
          · exact ctx.A5_sdiff_case_M3_vstar_B hM hmax huA hunM huV hoO hMeq3 he1_ne0 he2_ne0 he12 h1x1 h1x2 h1y1 h1y2
        · have hsub_y1x2 : ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {y1, x2, x1, y2} :=
            insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
              (insert_subset (mem_insert_self _ _)
                (insert_subset (mem_insert_of_mem (mem_insert_self _ _))
                  (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))))
          exact ctx.A5_sdiff_case_M3_vstar_B hM hmax huA hunM huV hoO (by rw [pair_comm y2 x2]; exact hMeq3)
            he1_ne0 he2_ne0' he12_2 h1x1 (h2_of_miss2 y1 x2 x1 y2 hsub_y1x2 h1y1 h1x2).2 h1y1 h1x2
    · by_cases h1y1 : ({u, y1} : Finset (Fin 13)) ∈ ctx.K5
      · by_cases h1x2 : ({u, x2} : Finset (Fin 13)) ∈ ctx.K5
        · by_cases h1y2 : ({u, y2} : Finset (Fin 13)) ∈ ctx.K5
          · exact ctx.A5_sdiff_case_M3_vstar_A hM hmax huA hunM huV hoO hMeq3_swap12 he2_ne0 he1_ne0 he12.symm h1x2 h1y2
          · exact ctx.A5_sdiff_case_M3_vstar_B hM hmax huA hunM huV hoO (by rw [pair_comm y1 x1]; exact hMeq3)
              he1_ne0' he2_ne0 he12_1 h1y1 h1x2 h1x1 h1y2
        · have hsub_x1x2 : ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {x1, x2, y1, y2} :=
            insert_subset (mem_insert_self _ _)
              (insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                (insert_subset (mem_insert_of_mem (mem_insert_self _ _))
                  (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))))
          exact ctx.A5_sdiff_case_M3_vstar_B hM hmax huA hunM huV hoO (by rw [pair_comm y1 x1, pair_comm y2 x2]; exact hMeq3)
            he1_ne0' he2_ne0' he12_3 h1y1 (h2_of_miss2 x1 x2 y1 y2 hsub_x1x2 h1x1 h1x2).2 h1x1 h1x2
      · have ⟨h1x2, h1y2⟩ := h2_of_miss2 x1 y1 x2 y2 Subset.rfl h1x1 h1y1
        exact ctx.A5_sdiff_case_M3_vstar_A hM hmax huA hunM huV hoO hMeq3_swap12 he2_ne0 he1_ne0 he12.symm h1x2 h1y2


lemma A5_sdiff_VM5_cases (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M)
    (h1 : (ctx.A5 \ M.biUnion id).card = 1) :
    4 ≤ (ctx.A5 ∩ M.biUnion id).card ∨
    (ctx.A5.card = 3 ∧ (ctx.A5 ∩ M.biUnion id).card = 2 ∧ M.card = 1 ∧
      let D := ctx.W5 \ ctx.A5
      ctx.v0 ∈ D ∧ ctx.A5 ⊆ ctx.Vstar ∧ D.erase ctx.v0 ⊆ ctx.Vstar ∧
      ctx.Out ⊆ ctx.Ulast ∧ ctx.Z = ∅ ∧ (∀ c ∈ ctx.A5, ctx.d3 c = 2) ∧
      (∀ x ∈ D.erase ctx.v0, ∀ y ∈ D.erase ctx.v0, x ≠ y →
        ∃ c ∈ ctx.A5, ({c, x, y} : Finset (Fin 13)) ∈ ctx.L3)) := by
  obtain ⟨u, hueq⟩ := card_eq_one.mp h1
  have hu_sd : u ∈ ctx.A5 \ M.biUnion id := hueq ▸ mem_singleton_self u
  have huA : u ∈ ctx.A5 := (mem_sdiff.mp hu_sd).1
  have hunM : u ∉ M.biUnion id := (mem_sdiff.mp hu_sd).2
  have hNu_sub : ctx.W5.filter (fun w => ({u, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ M.biUnion id := by
    intro w hw; by_contra hwnM
    have hi := ctx.isK5Matching_insert hM (mem_filter.mp hw).2 hunM hwnM
    let M' := insert ({u, w} : Finset (Fin 13)) M
    have hsubM : M.biUnion id ⊆ M'.biUnion id := by
      rw [hi.2]; intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
    have hZle : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card :=
      card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
    have hAlt : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩, ?_⟩)
      intro heq
      have huin : u ∈ ctx.A5 ∩ M'.biUnion id := by rw [hi.2]; exact mem_inter.mpr ⟨huA, mem_insert_self _ _⟩
      rw [← heq] at huin; exact hunM (mem_inter.mp huin).2
    exact absurd (hmax M' hi.1) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))
  have hdegu := ctx.deg_K5_ge_2_of_A5 huA
  have hVM_ge2 : 2 ≤ (M.biUnion id).card := hdegu.trans (card_le_card hNu_sub)
  rw [ctx.card_biUnion_matching hM] at hVM_ge2
  have hMle3 : M.card ≤ 3 := ctx.card_matching_le_3 hM
  have hM123 : M.card = 1 ∨ M.card = 2 ∨ M.card = 3 := by omega
  rcases hM123 with hM1 | hM2 | hM3
  · obtain ⟨e, heq⟩ := card_eq_one.mp hM1
    have heM : e ∈ M := heq ▸ mem_singleton_self e
    obtain ⟨x, y, hxy, _, _, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 heM)
    have hVM_eq : M.biUnion id = {x, y} := by rw [heq, singleton_biUnion, id_eq]
    have hNu : ctx.W5.filter (fun w => ({u, w} : Finset (Fin 13)) ∈ ctx.K5) = {x, y} :=
      eq_of_subset_of_card_le (hVM_eq ▸ hNu_sub) (by rw [card_pair hxy]; exact hdegu)
    have hux : ({u, x} : Finset (Fin 13)) ∈ ctx.K5 :=
      (mem_filter.mp (show x ∈ ctx.W5.filter _ from hNu.symm ▸ mem_insert_self _ _)).2
    have huy : ({u, y} : Finset (Fin 13)) ∈ ctx.K5 :=
      (mem_filter.mp (show y ∈ ctx.W5.filter _ from hNu.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
    have hxA : x ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM heM huy
    have hyA : y ∈ ctx.A5 := ctx.swap1_forces_A5 hM hmax huA hunM (by rw [pair_comm]; exact heM) hux
    have hA5_eq : ctx.A5 = {u, x, y} := by
      ext z; constructor
      · intro hzA
        by_cases hzM : z ∈ M.biUnion id
        · rw [hVM_eq] at hzM; simp only [mem_insert, mem_singleton] at hzM ⊢; tauto
        · have hzsd : z ∈ ctx.A5 \ M.biUnion id := mem_sdiff.mpr ⟨hzA, hzM⟩
          rw [hueq, mem_singleton] at hzsd; subst hzsd; exact mem_insert_self _ _
      · intro hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
    have hux_ne : u ≠ x := fun h => hunM (h ▸ (hVM_eq.symm ▸ mem_insert_self _ _))
    have huy_ne : u ≠ y := fun h => hunM (h ▸ (hVM_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
    have hA5_3 : ctx.A5.card = 3 := by
      rw [hA5_eq, card_insert_of_notMem (by simp [hux_ne, huy_ne]), card_pair hxy]
    have hA5_int : (ctx.A5 ∩ M.biUnion id).card = 2 := by
      have : ctx.A5 ∩ M.biUnion id = {x, y} := by
        rw [hA5_eq, hVM_eq]; ext z; simp only [mem_inter, mem_insert, mem_singleton]
        constructor; · tauto
        · rintro (rfl | rfl) <;> tauto
      rw [this, card_pair hxy]
    have hno : ∀ c ∈ ctx.A5, ∀ d ∈ ctx.W5 \ ctx.A5, ({c, d} : Finset (Fin 13)) ∉ ctx.K5 := by
      intro c hc d hd hcdK
      have hdnM : d ∉ M.biUnion id := fun hdM => by
        rw [hVM_eq] at hdM; exact (mem_sdiff.mp hd).2 (hA5_eq.symm ▸ mem_insert_of_mem hdM)
      have hud : u ≠ d := fun h => (mem_sdiff.mp hd).2 (h ▸ huA)
      rw [hA5_eq] at hc
      rcases mem_insert.mp hc with hc_u | hc'
      · rw [hc_u] at hcdK; exact hdnM (hNu_sub (mem_filter.mpr ⟨(mem_sdiff.mp hd).1, hcdK⟩))
      · rcases mem_insert.mp hc' with hc_x | hc''
        · rw [hc_x] at hcdK
          exact ctx.no_aug1_of_max hM hmax huA hunM (by rw [pair_comm]; exact heM) hud hdnM huy (by rw [pair_comm]; exact hcdK)
        · rw [mem_singleton.mp hc''] at hcdK
          exact ctx.no_aug1_of_max hM hmax huA hunM heM hud hdnM hux (by rw [pair_comm]; exact hcdK)
    have hiso := ctx.isolated_3A5_structure Subset.rfl hA5_3 hno
    exact Or.inr ⟨hA5_3, hA5_int, hM1, hiso.1, hiso.2.1, hiso.2.2.1, hiso.2.2.2.1,
      hiso.2.2.2.2.1, hiso.2.2.2.2.2.1, hiso.2.2.2.2.2.2.1⟩
  · exact Or.inl (ctx.A5_sdiff_case_M2 hM hmax hM2 huA hunM)
  · exact Or.inl (ctx.A5_sdiff_case_M3 hM hmax hM3 huA hunM)


def need5 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M : Finset (Finset (Fin 13)))
    (v : Fin 13) : ℕ :=
  if v ∈ ctx.Act then
    6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) - (if v ∈ M.biUnion id then 1 else 0)
  else 0


def forb5 (ctx : Bal6Ctx) (v : Fin 13) : Finset (Fin 5) :=
  univ.filter fun c : Fin 5 => v ∈ ctx.U5 c


lemma d3_ge_1_of_Ulast (ctx : Bal6Ctx) {v : Fin 13} (hv : v ∈ ctx.Ulast) : 1 ≤ ctx.d3 v := by
  rcases mem_union.mp hv with ha | hb
  · exact card_pos.mpr ⟨ctx.b5a, mem_filter.mpr ⟨ctx.hb5a_mem, ha⟩⟩
  · exact card_pos.mpr ⟨ctx.b5b, mem_filter.mpr ⟨ctx.hb5b_mem, hb⟩⟩


lemma mem_W5'_iff (ctx : Bal6Ctx) {v : Fin 13} :
    v ∈ ctx.W5' ↔ v ≠ ctx.v0 ∧ v ∉ ctx.Ulast := by
  simp [W5', W5]


lemma mem_A5_iff (ctx : Bal6Ctx) {v : Fin 13} :
    v ∈ ctx.A5 ↔ v ∈ ctx.Act ∧ v ∈ ctx.W5' := mem_inter


lemma d3_eq_decomp (ctx : Bal6Ctx) {v : Fin 13} (hv : v ≠ ctx.v0) :
    ctx.d3 v =
      (univ.filter fun c : Fin 5 => v ∈ ctx.sOf c).card +
      (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card +
      (if v ∈ ctx.Ulast then 1 else 0) := by
  let Bv := ctx.L3.filter fun b => v ∈ b
  let B1 := (univ.filter fun c : Fin 5 => v ∈ ctx.sOf c).image ctx.sOf
  let B2 := (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).image ctx.bOf
  let B3 : Finset (Finset (Fin 13)) := if v ∈ ctx.b5a then {ctx.b5a} else if v ∈ ctx.b5b then {ctx.b5b} else ∅
  have hB1 : B1.card = (univ.filter fun c : Fin 5 => v ∈ ctx.sOf c).card :=
    card_image_of_injective _ ctx.sOf_inj
  have hB2 : B2.card = (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card :=
    card_image_of_injective _ ctx.bOf_inj
  have hB3 : B3.card = if v ∈ ctx.Ulast then 1 else 0 := by
    by_cases ha : v ∈ ctx.b5a
    · have hU : v ∈ ctx.Ulast := mem_union_left _ ha
      simp [B3, ha, hU]
    · by_cases hb : v ∈ ctx.b5b
      · have hU : v ∈ ctx.Ulast := mem_union_right _ hb
        simp [B3, ha, hb, hU]
      · have hU : v ∉ ctx.Ulast := fun h => by rcases mem_union.mp h with h1 | h2 <;> contradiction
        simp [B3, ha, hb, hU]
  have hd12 : Disjoint B1 B2 := disjoint_left.mpr fun b h1 h2 => by
    obtain ⟨c1, _, rfl⟩ := mem_image.mp h1
    obtain ⟨c2, _, hEq⟩ := mem_image.mp h2
    exact ctx.hbOf_nv0 c2 (hEq ▸ ctx.hsOf_v0 c1)
  have hd13 : Disjoint B1 B3 := disjoint_left.mpr fun b h1 h3 => by
    obtain ⟨c1, _, rfl⟩ := mem_image.mp h1
    by_cases ha : v ∈ ctx.b5a
    · simp only [B3, if_pos ha, mem_singleton] at h3
      exact ctx.hb5a_nv0 (h3 ▸ ctx.hsOf_v0 c1)
    · by_cases hb : v ∈ ctx.b5b
      · simp only [B3, if_neg ha, if_pos hb, mem_singleton] at h3
        exact ctx.hb5b_nv0 (h3 ▸ ctx.hsOf_v0 c1)
      · simp only [B3, if_neg ha, if_neg hb] at h3
        exact notMem_empty _ h3
  have hd23 : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    obtain ⟨c2, _, rfl⟩ := mem_image.mp h2
    by_cases ha : v ∈ ctx.b5a
    · simp only [B3, if_pos ha, mem_singleton] at h3
      have hcol := ctx.hbOf_col c2
      have hsub : (⟨ctx.bOf c2, ctx.hbOf_mem c2⟩ : ↑ctx.L3) = ⟨ctx.b5a, ctx.hb5a_mem⟩ :=
        Subtype.ext h3
      rw [hsub, ctx.hb5a_col] at hcol
      have hv := congrArg Fin.val hcol; simp at hv; omega
    · by_cases hb : v ∈ ctx.b5b
      · simp only [B3, if_neg ha, if_pos hb, mem_singleton] at h3
        have hcol := ctx.hbOf_col c2
        have hsub : (⟨ctx.bOf c2, ctx.hbOf_mem c2⟩ : ↑ctx.L3) = ⟨ctx.b5b, ctx.hb5b_mem⟩ :=
          Subtype.ext h3
        rw [hsub, ctx.hb5b_col] at hcol
        have hv := congrArg Fin.val hcol; simp at hv; omega
      · simp only [B3, if_neg ha, if_neg hb] at h3
        exact notMem_empty _ h3
  have hBv_eq : Bv = (B1 ∪ B2) ∪ B3 := by
    ext b; constructor
    · intro hb
      obtain ⟨hbL3, hvb⟩ := mem_filter.mp hb
      rcases ctx.hL3_eq b hbL3 with ⟨c, rfl | rfl⟩ | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hvb⟩, rfl⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hvb⟩, rfl⟩))
      · exact mem_union_right _ (by simp [B3, hvb])
      · have hna : v ∉ ctx.b5a := fun ha => disjoint_left.mp ctx.disj_b5 ha hvb
        exact mem_union_right _ (by simp [B3, hna, hvb])
    · intro hb
      rcases mem_union.mp hb with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · obtain ⟨c, hc, rfl⟩ := mem_image.mp h1
          exact mem_filter.mpr ⟨ctx.hsOf_mem c, (mem_filter.mp hc).2⟩
        · obtain ⟨c, hc, rfl⟩ := mem_image.mp h2
          exact mem_filter.mpr ⟨ctx.hbOf_mem c, (mem_filter.mp hc).2⟩
      · by_cases ha : v ∈ ctx.b5a
        · simp only [B3, if_pos ha, mem_singleton] at h3; subst h3
          exact mem_filter.mpr ⟨ctx.hb5a_mem, ha⟩
        · by_cases hb' : v ∈ ctx.b5b
          · simp only [B3, if_neg ha, if_pos hb', mem_singleton] at h3; subst h3
            exact mem_filter.mpr ⟨ctx.hb5b_mem, hb'⟩
          · simp only [B3, if_neg ha, if_neg hb'] at h3
            exact absurd h3 (notMem_empty _)
  change Bv.card = _
  rw [hBv_eq, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩),
    card_union_of_disjoint hd12, hB1, hB2, hB3]


lemma star_filter_card_eq (ctx : Bal6Ctx) {v : Fin 13} (hv : v ≠ ctx.v0) :
    (univ.filter fun c : Fin 5 => v ∈ ctx.sOf c).card = if v ∈ ctx.Vstar then 1 else 0 := by
  by_cases hV : v ∈ ctx.Vstar
  · rw [if_pos hV]
    obtain ⟨c0, _, hvc0⟩ := mem_biUnion.mp hV
    have hmem : v ∈ ctx.sOf c0 := (mem_erase.mp hvc0).2
    have heq : (univ.filter fun c : Fin 5 => v ∈ ctx.sOf c) = {c0} := by
      ext c; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hvc
        by_contra hne
        exact disjoint_left.mp (ctx.star_disj hne) (mem_erase.mpr ⟨hv, hvc⟩) hvc0
      · rintro rfl; exact hmem
    rw [heq, card_singleton]
  · rw [if_neg hV]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c _ hvc
    exact hV (mem_biUnion.mpr ⟨c, mem_univ _, mem_erase.mpr ⟨hv, hvc⟩⟩)


lemma sum_d3_erase_v0 (ctx : Bal6Ctx) :
    ∑ v ∈ univ.erase ctx.v0, ctx.d3 v = 31 := by
  have htot : ∑ v : Fin 13, ctx.d3 v = 36 := by
    have h1 : ∑ v : Fin 13, ctx.d3 v = ∑ b ∈ ctx.L3, b.card := by
      simp only [d3, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      simp [card_filter]
    rw [h1, sum_congr rfl fun b hb => ctx.card3 hb, sum_const, smul_eq_mul, ctx.hL12]
  have hsp := add_sum_erase (univ : Finset (Fin 13)) ctx.d3 (mem_univ ctx.v0)
  rw [ctx.d3_v0, htot] at hsp
  omega


lemma sum_need_raw_eq_10_add_2E (ctx : Bal6Ctx) :
    (∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v)) =
      10 + 2 * (∑ v ∈ (univ.erase ctx.v0).filter (fun v => 4 ≤ ctx.d3 v), (ctx.d3 v - 3)) := by
  let W := univ.erase ctx.v0
  let H4 := W.filter fun v => 4 ≤ ctx.d3 v
  have hAct_sub : ctx.Act ⊆ W := fun v hv =>
    mem_erase.mpr ⟨fun h => ctx.v0_notMem_Act (h ▸ hv), mem_univ _⟩
  have h1 : ∑ v ∈ W, (ctx.d3 v + (if v ∈ ctx.Act then 3 - ctx.d3 v else 0)) =
      ∑ v ∈ W, (3 + (if v ∈ H4 then ctx.d3 v - 3 else 0)) := by
    refine sum_congr rfl fun v hv => ?_
    by_cases hA : v ∈ ctx.Act
    · have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hA).2
      have hnH : v ∉ H4 := fun h => by have := (mem_filter.mp h).2; omega
      simp only [if_pos hA, if_neg hnH]; omega
    · have hd3 : 3 ≤ ctx.d3 v := by
        have : ¬ ctx.d3 v ≤ 2 := fun h => hA (mem_filter.mpr ⟨mem_univ _, h⟩)
        omega
      by_cases hH : v ∈ H4
      · have hd4 : 4 ≤ ctx.d3 v := (mem_filter.mp hH).2
        simp only [if_neg hA, if_pos hH]; omega
      · have hd3eq : ctx.d3 v = 3 := by
          have : ¬ 4 ≤ ctx.d3 v := fun h => hH (mem_filter.mpr ⟨hv, h⟩)
          omega
        simp only [if_neg hA, if_neg hH]; omega
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hAct_sub,
    sum_ite_mem, inter_eq_right.mpr (filter_subset _ _), ctx.sum_d3_erase_v0,
    sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
  have h2 : ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) = 2 * ∑ v ∈ ctx.Act, (3 - ctx.d3 v) := by
    rw [mul_sum]
    refine sum_congr rfl fun v hv => ?_
    have := (mem_filter.mp hv).2; omega
  dsimp only [H4, W] at h1
  omega


lemma E5_implies_H4_Ulast_ge3 (ctx : Bal6Ctx)
    (h20 : ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) = 20) :
    3 ≤ (ctx.Ulast ∩ ((univ.erase ctx.v0).filter fun v => 4 ≤ ctx.d3 v)).card := by
  let W := univ.erase ctx.v0
  let H4 := W.filter fun v => 4 ≤ ctx.d3 v
  have hE5 : ∑ v ∈ H4, (ctx.d3 v - 3) = 5 := by
    have h := ctx.sum_need_raw_eq_10_add_2E
    change (∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v)) = 10 + 2 * (∑ v ∈ H4, (ctx.d3 v - 3)) at h
    omega
  let T := ctx.L3.filter fun b => ctx.v0 ∉ b
  have hT7 : T.card = 7 := by
    have hsp := card_filter_add_card_filter_not (s := ctx.L3) (p := fun b => ctx.v0 ∈ b)
    have hS5 : (ctx.L3.filter fun b => ctx.v0 ∈ b).card = 5 := by
      rw [ctx.star_filter_eq, card_image_of_injective _ ctx.sOf_inj, card_univ, Fintype.card_fin]
    change _ + T.card = ctx.L3.card at hsp
    rw [ctx.hL12, hS5] at hsp; omega
  -- Every v ∈ H4 has d3 v ≤ 5, so d3 v - 3 ≤ 2, hence 3 ≤ H4.card.
  have hH4_ge3 : 3 ≤ H4.card := by
    have hle : ∑ v ∈ H4, (ctx.d3 v - 3) ≤ ∑ _v ∈ H4, 2 :=
      sum_le_sum fun v _ => by have : ctx.d3 v ≤ 5 := ctx.hd5 v; omega
    rw [sum_const, smul_eq_mul, hE5] at hle; omega
  -- Also d3 v ≥ 4 for v ∈ H4, so |H4| ≤ 5 because ∑ (d3 v - 3) = 5.
  have hH4_le5 : H4.card ≤ 5 := by
    have hge : ∑ _v ∈ H4, 1 ≤ ∑ v ∈ H4, (ctx.d3 v - 3) :=
      sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
    rw [sum_const, smul_eq_mul, hE5] at hge; omega
  -- For every v ∈ H4, T-degree is ≥ d3 v - 1.
  have hTdeg_sum : 2 * H4.card + 5 ≤ ∑ b ∈ T, (b ∩ H4).card := by
    have hswap : ∑ b ∈ T, (b ∩ H4).card = ∑ v ∈ H4, (T.filter fun b => v ∈ b).card := by
      have h1 : ∀ b ∈ T, (b ∩ H4).card = ∑ v ∈ H4, if v ∈ b then 1 else 0 := fun b _ => by
        rw [← card_filter]; congr 1; ext v; simp [and_comm]
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun v _ => by rw [card_filter]
    rw [hswap]
    have hpt : ∀ v ∈ H4, 2 + (ctx.d3 v - 3) ≤ (T.filter fun b => v ∈ b).card := by
      intro v hv
      have hv0 : v ≠ ctx.v0 := (mem_erase.mp (mem_filter.mp hv).1).1
      have hd4 : 4 ≤ ctx.d3 v := (mem_filter.mp hv).2
      have hsp := card_filter_add_card_filter_not (s := ctx.L3.filter fun b => v ∈ b)
        (p := fun b => ctx.v0 ∈ b)
      have hT_eq : ((ctx.L3.filter fun b => v ∈ b).filter fun b => ctx.v0 ∉ b) =
          T.filter fun b => v ∈ b := by ext b; simp [T, and_left_comm, and_comm]
      have hS_le1 : ((ctx.L3.filter fun b => v ∈ b).filter fun b => ctx.v0 ∈ b).card ≤ 1 := by
        refine card_le_one.mpr fun a ha b hb => ?_
        by_contra hne
        have haL := (mem_filter.mp (mem_filter.mp ha).1).1
        have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
        have hsub : ({ctx.v0, v} : Finset (Fin 13)) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).2,
              (mem_filter.mp (mem_filter.mp hb).1).2⟩))
        have hle := (card_le_card hsub).trans (ctx.hlin3 haL hbL hne)
        rw [card_pair hv0.symm] at hle; omega
      change _ ≤ _
      rw [hT_eq] at hsp
      change _ = ctx.d3 v at hsp
      omega
    calc 2 * H4.card + 5
        = ∑ v ∈ H4, (2 + (ctx.d3 v - 3)) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, hE5]; ring
      _ ≤ ∑ v ∈ H4, (T.filter fun b => v ∈ b).card := sum_le_sum hpt
  -- Pairwise linear-space bound: ∑_{b ∈ T} x_b * (x_b - 1) ≤ |H4| * (|H4| - 1).
  -- Each ordered pair (u, w) in H4 × H4 with u ≠ w lies in at most 1 triple b ∈ T.
  have hpair_le : ∑ b ∈ T, (b ∩ H4).card * ((b ∩ H4).card - 1) ≤ H4.card * (H4.card - 1) := by
    let P := H4.offDiag
    have hP_card : P.card = H4.card * (H4.card - 1) := by
      rw [offDiag_card]; cases H4.card with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel]
        have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        omega
    have h1 : ∀ b ∈ T, (b ∩ H4).card * ((b ∩ H4).card - 1) = ((b ∩ H4).offDiag).card := fun b _ => by
      rw [offDiag_card]; cases (b ∩ H4).card with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel]
        have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        omega
    rw [sum_congr rfl h1, ← hP_card]
    have hdisj : (T : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => (b ∩ H4).offDiag) := by
      intro a ha b hb hne
      change Disjoint (a ∩ H4).offDiag (b ∩ H4).offDiag
      rw [Finset.disjoint_left]
      intro p hpa hpb
      obtain ⟨hu1, hw1, huw⟩ := mem_offDiag.mp hpa
      obtain ⟨hu2, hw2, _⟩ := mem_offDiag.mp hpb
      have hsub : ({p.1, p.2} : Finset (Fin 13)) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu1).1, (mem_inter.mp hu2).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩))
      have hle := (card_le_card hsub).trans (ctx.hlin3 (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne)
      rw [card_pair huw] at hle; omega
    rw [← card_biUnion hdisj]
    refine card_le_card (biUnion_subset.mpr fun b _ p hp => ?_)
    obtain ⟨hu, hw, hne⟩ := mem_offDiag.mp hp
    exact mem_offDiag.mpr ⟨(mem_inter.mp hu).2, (mem_inter.mp hw).2, hne⟩
  -- Kill |H4| = 3 via 2 * x ≤ 2 + x * (x - 1) for x ∈ {0, 1, 2, 3}.
  have hH4_ne3 : H4.card ≠ 3 := by
    intro h3
    have hpt : ∀ b ∈ T, 2 * (b ∩ H4).card ≤ 2 + (b ∩ H4).card * ((b ∩ H4).card - 1) := by
      intro b hb
      have hx3 : (b ∩ H4).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [ctx.card3 (mem_filter.mp hb).1])
      interval_cases (b ∩ H4).card <;> omega
    have hsum := sum_le_sum hpt
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hT7] at hsum
    rw [h3] at hTdeg_sum hpair_le
    omega
  -- So |H4| ∈ {4, 5}. Now suppose (Ulast ∩ H4).card ≤ 2 and derive a contradiction via 4*x - x*(x-1) ≤ 6!
  change 3 ≤ (ctx.Ulast ∩ H4).card
  by_contra hlt3
  have hU_le2 : (ctx.Ulast ∩ H4).card ≤ 2 := by omega
  have hb5aT : ctx.b5a ∈ T := mem_filter.mpr ⟨ctx.hb5a_mem, ctx.hb5a_nv0⟩
  have hb5bT : ctx.b5b ∈ T := mem_filter.mpr ⟨ctx.hb5b_mem, ctx.hb5b_nv0⟩
  have h5ab_sum : (ctx.b5a ∩ H4).card + (ctx.b5b ∩ H4).card = (ctx.Ulast ∩ H4).card := by
    rw [← card_union_of_disjoint (ctx.disj_b5.mono inter_subset_left inter_subset_left)]
    congr 1; simp [Ulast, union_inter_distrib_right]
  let T' := (T.erase ctx.b5a).erase ctx.b5b
  have hT'_card : T'.card = 5 := by
    have hb5b_in : ctx.b5b ∈ T.erase ctx.b5a := mem_erase.mpr ⟨ctx.hb5_ne.symm, hb5bT⟩
    rw [card_erase_of_mem hb5b_in, card_erase_of_mem hb5aT, hT7]
  have hsplit_sum : ∀ f : Finset (Fin 13) → ℕ,
      ∑ b ∈ T, f b = f ctx.b5a + f ctx.b5b + ∑ b ∈ T', f b := fun f => by
    have hb5b_in : ctx.b5b ∈ T.erase ctx.b5a := mem_erase.mpr ⟨ctx.hb5_ne.symm, hb5bT⟩
    have h1 := add_sum_erase T f hb5aT
    have h2 := add_sum_erase (T.erase ctx.b5a) f hb5b_in
    change f ctx.b5b + ∑ b ∈ T', f b = _ at h2
    omega
  have hT'_pt : ∀ b ∈ T', 4 * (b ∩ H4).card ≤ 6 + (b ∩ H4).card * ((b ∩ H4).card - 1) := by
    intro b hb
    have hbT : b ∈ T := mem_of_mem_erase (mem_of_mem_erase hb)
    have hx3 : (b ∩ H4).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [ctx.card3 (mem_filter.mp hbT).1])
    interval_cases (b ∩ H4).card <;> omega
  have hT'_sum := sum_le_sum hT'_pt
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hT'_card] at hT'_sum
  have hsp1 := hsplit_sum (fun b => (b ∩ H4).card)
  have hsp2 := hsplit_sum (fun b => (b ∩ H4).card * ((b ∩ H4).card - 1))
  -- Total: 4 * ∑_T x_b ≤ 8 + 30 + ∑_T x_b*(x_b-1) = 38 + |H4|*(|H4|-1).
  -- On the other hand, 4 * (2*|H4| + 5) = 8*|H4| + 20.
  -- For |H4| = 4: 52 ≤ 38 + 12 = 50 (contra!). For |H4| = 5: 60 ≤ 38 + 20 = 58 (contra!).
  have hH4_45 : H4.card = 4 ∨ H4.card = 5 := by omega
  rcases hH4_45 with h4 | h5
  · rw [h4] at hTdeg_sum hpair_le; omega
  · rw [h5] at hTdeg_sum hpair_le; omega


lemma sum_need_raw_Ulast_le (ctx : Bal6Ctx) :
    ∑ v ∈ ctx.Act ∩ ctx.Ulast, (6 - 2 * ctx.d3 v) ≤
      2 * (ctx.Act ∩ ctx.Ulast).card + 2 * (ctx.Out ∩ ctx.Ulast).card := by
  have hpt : ∀ v ∈ ctx.Act ∩ ctx.Ulast,
      6 - 2 * ctx.d3 v ≤ 2 + (if v ∈ ctx.Out ∩ ctx.Ulast then 2 else 0) := by
    intro v hv
    have hvU : v ∈ ctx.Ulast := (mem_inter.mp hv).2
    have hv0 : v ≠ ctx.v0 := fun h => ctx.v0_notMem_Ulast (h ▸ hvU)
    have hd1 : 1 ≤ ctx.d3 v := ctx.d3_ge_1_of_Ulast hvU
    by_cases hO : v ∈ ctx.Out
    · rw [if_pos (mem_inter.mpr ⟨hO, hvU⟩)]; omega
    · have hvV : v ∈ ctx.Vstar := by
        by_contra hnV; exact hO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
      have hd2 := ctx.d3_ge_2_of_Vstar_Ulast hvV hvU
      rw [if_neg (fun h => hO (mem_inter.mp h).1)]; omega
  calc ∑ v ∈ ctx.Act ∩ ctx.Ulast, (6 - 2 * ctx.d3 v)
      ≤ ∑ v ∈ ctx.Act ∩ ctx.Ulast, (2 + if v ∈ ctx.Out ∩ ctx.Ulast then 2 else 0) := sum_le_sum hpt
    _ = 2 * (ctx.Act ∩ ctx.Ulast).card + 2 * ((ctx.Act ∩ ctx.Ulast) ∩ (ctx.Out ∩ ctx.Ulast)).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm _ 2, sum_ite_mem, sum_const, smul_eq_mul, mul_comm _ 2]
    _ ≤ 2 * (ctx.Act ∩ ctx.Ulast).card + 2 * (ctx.Out ∩ ctx.Ulast).card := by
        have hle := card_le_card (inter_subset_right (s₁ := ctx.Act ∩ ctx.Ulast) (s₂ := ctx.Out ∩ ctx.Ulast))
        omega


lemma sum_need_raw_A5_le (ctx : Bal6Ctx) :
    ∑ v ∈ ctx.A5, (6 - 2 * ctx.d3 v) ≤ 4 * ctx.A5.card + 2 * (ctx.Out ∩ ctx.W5').card := by
  have hpt : ∀ v ∈ ctx.A5,
      6 - 2 * ctx.d3 v ≤ 4 + (if v ∈ ctx.Out ∩ ctx.W5' then 2 else 0) := by
    intro v hv
    have hvW' : v ∈ ctx.W5' := (mem_inter.mp hv).2
    have hv0 : v ≠ ctx.v0 := (ctx.mem_W5'_iff.mp hvW').1
    by_cases hO : v ∈ ctx.Out
    · rw [if_pos (mem_inter.mpr ⟨hO, hvW'⟩)]; omega
    · have hvV : v ∈ ctx.Vstar := by
        by_contra hnV; exact hO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
      have hd1 := ctx.d3_ge_1_of_Vstar hvV
      rw [if_neg (fun h => hO (mem_inter.mp h).1)]; omega
  calc ∑ v ∈ ctx.A5, (6 - 2 * ctx.d3 v)
      ≤ ∑ v ∈ ctx.A5, (4 + if v ∈ ctx.Out ∩ ctx.W5' then 2 else 0) := sum_le_sum hpt
    _ = 4 * ctx.A5.card + 2 * (ctx.A5 ∩ (ctx.Out ∩ ctx.W5')).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm _ 4, sum_ite_mem, sum_const, smul_eq_mul, mul_comm _ 2]
    _ ≤ 4 * ctx.A5.card + 2 * (ctx.Out ∩ ctx.W5').card := by
        have hle := card_le_card (inter_subset_right (s₁ := ctx.A5) (s₂ := ctx.Out ∩ ctx.W5'))
        omega


lemma sum_need_raw_split (ctx : Bal6Ctx) :
    ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) =
      (∑ v ∈ ctx.Act ∩ ctx.Ulast, (6 - 2 * ctx.d3 v)) + (∑ v ∈ ctx.A5, (6 - 2 * ctx.d3 v)) := by
  have hsp : ctx.Act = (ctx.Act ∩ ctx.Ulast) ∪ ctx.A5 := by
    ext v; simp only [mem_union, mem_inter, A5, ctx.mem_W5'_iff]
    constructor
    · intro hv
      have hv0 : v ≠ ctx.v0 := fun h => ctx.v0_notMem_Act (h ▸ hv)
      by_cases hU : v ∈ ctx.Ulast
      · exact Or.inl ⟨hv, hU⟩
      · exact Or.inr ⟨hv, hv0, hU⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hdisj : Disjoint (ctx.Act ∩ ctx.Ulast) ctx.A5 :=
    disjoint_left.mpr fun v h1 h2 =>
      (ctx.mem_W5'_iff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
  conv_lhs => rw [hsp]
  exact sum_union hdisj


lemma card_Out_split (ctx : Bal6Ctx) :
    (ctx.Out ∩ ctx.Ulast).card + (ctx.Out ∩ ctx.W5').card = 2 := by
  have hsp : ctx.Out = (ctx.Out ∩ ctx.Ulast) ∪ (ctx.Out ∩ ctx.W5') := by
    ext v; simp only [mem_union, mem_inter, ctx.mem_W5'_iff]
    constructor
    · intro hO
      have hv0 : v ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp hO).1).1
      by_cases hU : v ∈ ctx.Ulast
      · exact Or.inl ⟨hO, hU⟩
      · exact Or.inr ⟨hO, hv0, hU⟩
    · rintro (⟨hO, _⟩ | ⟨hO, _⟩) <;> exact hO
  have hdisj : Disjoint (ctx.Out ∩ ctx.Ulast) (ctx.Out ∩ ctx.W5') :=
    disjoint_left.mpr fun v h1 h2 =>
      (ctx.mem_W5'_iff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
  rw [← card_union_of_disjoint hdisj, ← hsp, ctx.card_Out]


lemma sum_need_raw_le_20 (ctx : Bal6Ctx) :
    ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) ≤ 20 := by
  exact sum_need_raw_le_20_of_L12 ctx.L3 (fun _ hb => ctx.card3 hb)
    (fun _ ha _ hb hne => ctx.hlin3 ha hb hne) ctx.hL12 ctx.v0 ctx.sOf
    ctx.hsOf_mem ctx.hsOf_v0 ctx.sOf_inj ctx.star_filter_eq ctx.hd5


lemma sum_need_raw_even (ctx : Bal6Ctx) :
    2 ∣ ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) := by
  have h := ctx.sum_need_raw_eq_10_add_2E
  omega


lemma E5_forces_A5_ge3_and_sum_A5_ge10 (ctx : Bal6Ctx)
    (h20 : ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) = 20) :
    3 ≤ ctx.A5.card ∧ 10 ≤ ∑ v ∈ ctx.A5, (6 - 2 * ctx.d3 v) := by
  have hH4 := ctx.E5_implies_H4_Ulast_ge3 h20
  let H4 := (univ.erase ctx.v0).filter fun v => 4 ≤ ctx.d3 v
  have hdisj : Disjoint (ctx.Act ∩ ctx.Ulast) (ctx.Ulast ∩ H4) :=
    disjoint_left.mpr fun v h1 h2 => by
      have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp (mem_inter.mp h1).1).2
      have hd4 : 4 ≤ ctx.d3 v := (mem_filter.mp (mem_inter.mp h2).2).2
      omega
  have hsub : (ctx.Act ∩ ctx.Ulast) ∪ (ctx.Ulast ∩ H4) ⊆ ctx.Ulast :=
    union_subset inter_subset_right inter_subset_left
  have hAU_le3 : (ctx.Act ∩ ctx.Ulast).card ≤ 3 := by
    have := (card_le_card hsub).trans_eq ctx.card_Ulast
    rw [card_union_of_disjoint hdisj] at this
    change 3 ≤ (ctx.Ulast ∩ H4).card at hH4
    omega
  have hU_le := ctx.sum_need_raw_Ulast_le
  have hA_le := ctx.sum_need_raw_A5_le
  have hsp := ctx.sum_need_raw_split
  have hO := ctx.card_Out_split
  omega


lemma sum_need_raw_le_18_of_iso3 (ctx : Bal6Ctx)
    (hA5_3 : ctx.A5.card = 3) (hZ0 : ctx.Z = ∅) :
    ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) ≤ 18 := by
  have hle20 := ctx.sum_need_raw_le_20
  have hev := ctx.sum_need_raw_even
  by_contra hgt
  have h20 : ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) = 20 := by omega
  have hge10 := (ctx.E5_forces_A5_ge3_and_sum_A5_ge10 h20).2
  have hsum6 : ∑ v ∈ ctx.A5, (6 - 2 * ctx.d3 v) = 6 := by
    have hpt : ∀ v ∈ ctx.A5, 6 - 2 * ctx.d3 v = 2 := by
      intro v hv
      have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp (mem_inter.mp hv).1).2
      have hvW' : v ∈ ctx.W5' := (mem_inter.mp hv).2
      have hgt1 : ¬ ctx.d3 v ≤ 1 := fun h => by
        have hvZ : v ∈ ctx.Z := mem_filter.mpr ⟨hvW', h⟩
        rw [hZ0] at hvZ; exact notMem_empty _ hvZ
      omega
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hA5_3]
  omega


lemma sum_need5_le_raw_minus (ctx : Bal6Ctx) {tight2 : Finset (Fin 13)}
    {M : Finset (Finset (Fin 13))} (ht2_sub : tight2 ⊆ ctx.Act) (hM : ctx.IsK5Matching M) :
    ∑ v : Fin 13, ctx.need5 tight2 M v ≤
      (∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v)) - tight2.card - (ctx.A5 ∩ M.biUnion id).card := by
  have hAct_sum : ∑ v : Fin 13, ctx.need5 tight2 M v =
      ∑ v ∈ ctx.Act, ctx.need5 tight2 M v := by
    rw [← sum_subset (subset_univ ctx.Act)]
    intro v _ hv; simp [need5, hv]
  rw [hAct_sum]
  have hVM_sub : M.biUnion id ⊆ ctx.W5 := biUnion_subset.mpr fun e he => (mem_filter.mp (hM.1 he)).2
  have hAM_eq : ctx.Act ∩ M.biUnion id = ctx.A5 ∩ M.biUnion id := by
    ext v; simp only [mem_inter, A5, ctx.mem_W5'_iff]
    constructor
    · rintro ⟨hvA, hvM⟩
      have hv0 : v ≠ ctx.v0 := fun h => ctx.v0_notMem_Act (h ▸ hvA)
      have hvW : v ∈ ctx.W5 := hVM_sub hvM
      exact ⟨⟨hvA, hv0, (mem_sdiff.mp hvW).2⟩, hvM⟩
    · rintro ⟨⟨hvA, _⟩, hvM⟩; exact ⟨hvA, hvM⟩
  have hpt : ∀ v ∈ ctx.Act,
      ctx.need5 tight2 M v + (if v ∈ tight2 then 1 else 0) + (if v ∈ M.biUnion id then 1 else 0) ≤
        6 - 2 * ctx.d3 v := by
    intro v hv
    have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hv).2
    simp only [need5, if_pos hv]
    split_ifs <;> omega
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem,
    inter_eq_right.mpr ht2_sub, hAM_eq] at hsum
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  omega


def isWeakM5 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M : Finset (Finset (Fin 13)))
    (v : Fin 13) (c : Fin 5) : Prop :=
  v ∉ ctx.U5 c ∧
  (v ∈ ctx.Vstar → v ∉ tight2) ∧
  ¬ (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).Nonempty ∧
  ¬ (∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (ctx.U5 c))


lemma avail_M5_bounds (ctx : Bal6Ctx) {tight2 : Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (hOA : ctx.Out ∩ ctx.Act ⊆ tight2) (hM : ctx.IsK5Matching M)
    {v : Fin 13} (hvA : v ∈ ctx.Act) {c : Fin 5} (hvnc : v ∉ ctx.U5 c) :
    let avail := (((ctx.L \ M).filter fun e => e.card = 2 ∧ v ∈ e).filter
      fun e => Disjoint e (ctx.U5 c)).card
    ctx.need5 tight2 M v + 1 ≤ avail ∧
    (¬ ctx.isWeakM5 tight2 M v c → ctx.need5 tight2 M v + 2 ≤ avail) := by
  intro avail
  have hv0 : v ≠ ctx.v0 := fun h => hvnc (h ▸ ctx.v0_mem_U5 c)
  have hlb0 := avail_lb_of_N3_inter ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb3 (ctx.U5 c) v hvnc
  dsimp only at hlb0
  let E0 := (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (ctx.U5 c)
  let EM := E0 ∩ M
  have hav_eq : avail = (E0 \ M).card := by
    dsimp only [avail]; congr 1; ext e; simp [E0, and_assoc, and_left_comm, and_comm]
  have hsplit : (E0 \ M).card + EM.card = E0.card := card_sdiff_add_card_inter E0 M
  -- EM has card ≤ 1 (M is a matching), and = 0 if v ∉ VM or if v's M-edge hits U5 c.
  have hEM_le1 : EM.card ≤ 1 := card_le_one.mpr fun e1 h1 e2 h2 => by
    by_contra hne
    have hdisj := hM.2 e1 (mem_inter.mp h1).2 e2 (mem_inter.mp h2).2 hne
    exact disjoint_left.mp hdisj (mem_filter.mp (mem_filter.mp (mem_inter.mp h1).1).1).2.2
      (mem_filter.mp (mem_filter.mp (mem_inter.mp h2).1).1).2.2
  have hEM_zero_of_nvM : v ∉ M.biUnion id → EM.card = 0 := fun hnvM => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro e he
    exact hnvM (mem_biUnion.mpr ⟨e, (mem_inter.mp he).2,
      (mem_filter.mp (mem_filter.mp (mem_inter.mp he).1).1).2.2⟩)
  have hEM_zero_of_hit : (∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (ctx.U5 c)) → EM.card = 0 := by
    rintro ⟨e0, he0M, hve0, hhit⟩
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro e he
    have heM : e ∈ M := (mem_inter.mp he).2
    have hve : v ∈ e := (mem_filter.mp (mem_filter.mp (mem_inter.mp he).1).1).2.2
    have he_eq : e = e0 := by
      by_contra hne
      exact disjoint_left.mp (hM.2 e heM e0 he0M hne) hve hve0
    exact hhit (he_eq ▸ (mem_filter.mp (mem_inter.mp he).1).2)
  have hEM_le_m5 : EM.card ≤ if v ∈ M.biUnion id then 1 else 0 := by
    by_cases hvM : v ∈ M.biUnion id
    · rw [if_pos hvM]; exact hEM_le1
    · rw [if_neg hvM, hEM_zero_of_nvM hvM]
  -- Card of U5 c \ N3 v:
  have hU_sd : (ctx.U5 c \ ctx.N3 v).card + (ctx.U5 c ∩ ctx.N3 v).card = 6 := by
    rw [card_sdiff_add_card_inter, ctx.card_U5 c]
  have hv0_mem_U : ctx.v0 ∈ ctx.U5 c := ctx.v0_mem_U5 c
  have hN3_split : (ctx.U5 c ∩ ctx.N3 v).card =
      (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).card + (if ctx.v0 ∈ ctx.N3 v then 1 else 0) := by
    by_cases hv0N : ctx.v0 ∈ ctx.N3 v
    · rw [if_pos hv0N]
      have hmem : ctx.v0 ∈ ctx.U5 c ∩ ctx.N3 v := mem_inter.mpr ⟨hv0_mem_U, hv0N⟩
      have heq : (ctx.U5 c ∩ ctx.N3 v).erase ctx.v0 = (ctx.U5 c).erase ctx.v0 ∩ ctx.N3 v := by
        ext x; simp [and_assoc]
      have h := card_erase_add_one hmem
      rw [heq] at h; omega
    · rw [if_neg hv0N, add_zero]
      congr 1; ext x; simp only [mem_inter, mem_erase]
      constructor
      · rintro ⟨hxU, hxN⟩; exact ⟨⟨fun h => hv0N (h ▸ hxN), hxU⟩, hxN⟩
      · rintro ⟨⟨_, hxU⟩, hxN⟩; exact ⟨hxU, hxN⟩
  have hE0_lb : 12 - 2 * ctx.d3 v - (ctx.U5 c \ ctx.N3 v).card ≤ E0.card := hlb0
  have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
  by_cases hV : v ∈ ctx.Vstar
  · -- v0 ∈ N3 v
    have hv0N : ctx.v0 ∈ ctx.N3 v := by
      obtain ⟨c0, _, hvc0⟩ := mem_biUnion.mp hV
      exact mem_filter.mpr ⟨mem_univ _, hv0.symm, ctx.sOf c0, ctx.hsOf_mem c0,
        (mem_erase.mp hvc0).2, ctx.hsOf_v0 c0⟩
    rw [if_pos hv0N] at hN3_split
    constructor
    · simp only [need5, if_pos hvA]
      split_ifs at hEM_le_m5 ⊢ <;> omega
    · intro hnW
      have hor : v ∈ tight2 ∨ (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).Nonempty ∨
          (∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (ctx.U5 c)) := by
        by_contra h
        exact hnW ⟨hvnc, fun _ hv => h (Or.inl hv), fun hne => h (Or.inr (Or.inl hne)),
          fun hm => h (Or.inr (Or.inr hm))⟩
      rcases hor with hvt | hN3ne | hMhit
      · simp only [need5, if_pos hvA, if_pos hvt]; split_ifs at hEM_le_m5 ⊢ <;> omega
      · have hpos : 1 ≤ (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).card := card_pos.mpr hN3ne
        simp only [need5, if_pos hvA]; split_ifs at hEM_le_m5 ⊢ <;> omega
      · have hEM0 := hEM_zero_of_hit hMhit
        obtain ⟨e, heM, hve, _⟩ := hMhit
        have hvM : v ∈ M.biUnion id := mem_biUnion.mpr ⟨e, heM, hve⟩
        simp only [need5, if_pos hvA, if_pos hvM]; split_ifs <;> omega
  · -- v ∈ Out, so v ∈ tight2!
    have hvO : v ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩
    have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
    constructor
    · simp only [need5, if_pos hvA, if_pos hvt]; omega
    · intro hnW
      have hor : (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).Nonempty ∨
          (∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (ctx.U5 c)) := by
        by_contra h
        exact hnW ⟨hvnc, fun hV' => absurd hV' hV, fun hne => h (Or.inl hne),
          fun hm => h (Or.inr hm)⟩
      rcases hor with hN3ne | hMhit
      · have hpos : 1 ≤ (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).card := card_pos.mpr hN3ne
        simp only [need5, if_pos hvA, if_pos hvt]; omega
      · have hEM0 := hEM_zero_of_hit hMhit
        obtain ⟨e, heM, hve, _⟩ := hMhit
        have hvM : v ∈ M.biUnion id := mem_biUnion.mpr ⟨e, heM, hve⟩
        simp only [need5, if_pos hvA, if_pos hvt, if_pos hvM]; omega


lemma matching_cover_3_of_deg_ge_2 (E : Finset (Finset (Fin 13)))
    (hE2 : ∀ e ∈ E, e.card = 2)
    (A : Finset (Fin 13)) (hA3 : A.card = 3)
    (hdeg : ∀ v ∈ A, 2 ≤ (E.filter fun e => v ∈ e).card) :
    (∃ M0 ⊆ E, (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ A ⊆ M0.biUnion id) ∨
    ((∀ u ∈ A, ∀ v ∈ A, u ≠ v → ({u, v} : Finset (Fin 13)) ∈ E) ∧
     (∀ u ∈ A, ∀ w : Fin 13, w ∉ A → ({u, w} : Finset (Fin 13)) ∉ E)) ∨
    (∃ B : Finset (Fin 13), B.card = 2 ∧ Disjoint A B ∧
     ∀ u ∈ A, ∀ w : Fin 13, ({u, w} : Finset (Fin 13)) ∈ E ↔ w ∈ B) := by
  obtain ⟨a, b, c, hab, hac, hbc, hAeq⟩ := card_eq_three.mp hA3
  have haA : a ∈ A := hAeq ▸ mem_insert_self _ _
  have hbA : b ∈ A := hAeq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hcA : c ∈ A := hAeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  -- Helper: every e ∈ E containing v has the form {v, w} with w ≠ v.
  have hnbr : ∀ v : Fin 13, ∀ e ∈ E.filter (fun e => v ∈ e), ∃ w : Fin 13, w ≠ v ∧ e = {v, w} := by
    intro v e he
    obtain ⟨heE, hve⟩ := mem_filter.mp he
    have h1 : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, hE2 e heE]
    obtain ⟨w, hw⟩ := card_eq_one.mp h1
    have hwne : w ≠ v := (mem_erase.mp (hw.symm ▸ mem_singleton_self w)).1
    have hwe : w ∈ e := (mem_erase.mp (hw.symm ▸ mem_singleton_self w)).2
    refine ⟨w, hwne, eq_of_subset_of_card_le ?_ (by rw [card_pair hwne.symm, hE2 e heE])⟩
    intro x hx
    by_cases hxv : x = v
    · subst hxv; exact mem_insert_self _ _
    · have : x ∈ e.erase v := mem_erase.mpr ⟨hxv, hx⟩
      rw [hw, mem_singleton] at this; subst this; exact mem_insert_of_mem (mem_singleton_self _)
  -- Neighbor set N(v) := {w | {v, w} ∈ E} has card = deg(v) ≥ 2 for v ∈ A.
  let N : Fin 13 → Finset (Fin 13) := fun v => univ.filter fun w => ({v, w} : Finset (Fin 13)) ∈ E
  have hN_card : ∀ v ∈ A, 2 ≤ (N v).card := by
    intro v hvA
    have hle : (E.filter fun e => v ∈ e).card ≤ (N v).card := by
      refine card_le_card_of_injOn (fun e => if h : e ∈ E.filter (fun e => v ∈ e) then (hnbr v e h).choose else v)
        (fun e he => by
          have he' : e ∈ E.filter (fun e => v ∈ e) := mem_coe.mp he
          dsimp only; rw [dif_pos he']
          have hsp := (hnbr v e he').choose_spec
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hsp.2 ▸ (mem_filter.mp he').1⟩))
        (fun e1 h1 e2 h2 heq => by
          have h1' : e1 ∈ E.filter (fun e => v ∈ e) := mem_coe.mp h1
          have h2' : e2 ∈ E.filter (fun e => v ∈ e) := mem_coe.mp h2
          dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
          rw [(hnbr v e1 h1').choose_spec.2, (hnbr v e2 h2').choose_spec.2, heq])
    exact (hdeg v hvA).trans hle
  have hN_irrefl : ∀ v w : Fin 13, w ∈ N v → w ≠ v := fun v w hw hEq => by
    subst hEq
    have h2 := hE2 _ (mem_filter.mp hw).2
    rw [pair_eq_singleton, card_singleton] at h2; omega
  have hN_symm : ∀ u v : Fin 13, v ∈ N u → u ∈ N v := fun u v hv =>
    mem_filter.mpr ⟨mem_univ _, by rw [pair_comm]; exact (mem_filter.mp hv).2⟩
  -- Helper: if {x, y} ∈ E (x, y ∈ A) and z ∈ A \ {x, y} has w ∈ N z \ A, we get a 2-edge matching!
  have hpair_ext : ∀ x y z : Fin 13, x ≠ y → x ≠ z → y ≠ z → A = {x, y, z} →
      ({x, y} : Finset (Fin 13)) ∈ E → (∃ w ∈ N z, w ∉ A) →
      ∃ M0 ⊆ E, (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ A ⊆ M0.biUnion id := by
    intro x y z hxy hxz hyz hEq hxyE ⟨w, hwN, hwnA⟩
    refine ⟨{{x, y}, {z, w}}, ?_, ?_, ?_⟩
    · exact insert_subset hxyE (singleton_subset_iff.mpr (mem_filter.mp hwN).2)
    · have hdisj : Disjoint ({x, y} : Finset (Fin 13)) {z, w} :=
        disjoint_left.mpr fun t ht1 ht2 => by
          simp only [mem_insert, mem_singleton] at ht1 ht2
          rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
          · exact hxz rfl
          · exact hwnA (hEq ▸ mem_insert_self _ _)
          · exact hyz rfl
          · exact hwnA (hEq ▸ mem_insert_of_mem (mem_insert_self _ _))
      intro e1 h1 e2 h2 hne
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hne
    · rw [hEq, biUnion_insert, singleton_biUnion, id_eq, id_eq]
      intro t ht; simp only [mem_union, mem_insert, mem_singleton] at ht ⊢; tauto
  by_cases h_int : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ({x, y} : Finset (Fin 13)) ∈ E
  · -- Case 1: there is an edge inside A.
    by_cases hO1 : (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ({u, v} : Finset (Fin 13)) ∈ E) ∧
        (∀ u ∈ A, ∀ w : Fin 13, w ∉ A → ({u, w} : Finset (Fin 13)) ∉ E)
    · exact Or.inr (Or.inl hO1)
    · left
      -- Pick any edge inside A; we can match A unless all 3 edges exist and no external edge exists.
      -- Check each of the 3 pairs {a,b}, {a,c}, {b,c}:
      have htry : ∀ x y z : Fin 13, x ≠ y → x ≠ z → y ≠ z → A = {x, y, z} →
          ({x, y} : Finset (Fin 13)) ∈ E →
          (∃ M0 ⊆ E, (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ A ⊆ M0.biUnion id) ∨
          (({x, z} : Finset (Fin 13)) ∈ E ∧ ({y, z} : Finset (Fin 13)) ∈ E ∧
            ∀ w, w ∉ A → ({z, w} : Finset (Fin 13)) ∉ E) := by
        intro x y z hxy hxz hyz hEq hxyE
        by_cases hw : ∃ w ∈ N z, w ∉ A
        · exact Or.inl (hpair_ext x y z hxy hxz hyz hEq hxyE hw)
        · push Not at hw
          have hNz_sub : N z ⊆ {x, y} := fun w hwN => by
            have hwA := hw w hwN
            have hwne := hN_irrefl z w hwN
            rw [hEq] at hwA; simp only [mem_insert, mem_singleton] at hwA ⊢; tauto
          have hNz_eq : N z = {x, y} :=
            eq_of_subset_of_card_le hNz_sub (by rw [card_pair hxy]; exact hN_card z (hEq ▸ by simp))
          have hxzE : ({x, z} : Finset (Fin 13)) ∈ E := by
            rw [pair_comm]; exact (mem_filter.mp (show x ∈ N z from hNz_eq.symm ▸ mem_insert_self _ _)).2
          have hyzE : ({y, z} : Finset (Fin 13)) ∈ E := by
            rw [pair_comm]; exact (mem_filter.mp (show y ∈ N z from hNz_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
          exact Or.inr ⟨hxzE, hyzE, fun w hwnA hzwE => hwnA (hw w (mem_filter.mpr ⟨mem_univ _, hzwE⟩))⟩
      obtain ⟨x, hxA, y, hyA, hxy, hxyE⟩ := h_int
      have hA_other : ∃ z ∈ A, x ≠ z ∧ y ≠ z ∧ A = {x, y, z} := by
        rw [hAeq] at hxA hyA; simp only [mem_insert, mem_singleton] at hxA hyA
        rcases hxA with rfl | rfl | rfl <;> rcases hyA with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact ⟨c, hcA, hac, hbc, hAeq⟩
        · exact ⟨b, hbA, hab, hbc.symm, by rw [hAeq]; ext t; simp; tauto⟩
        · exact ⟨c, hcA, hbc, hac, by rw [hAeq]; ext t; simp; tauto⟩
        · exact absurd rfl hxy
        · exact ⟨a, haA, hab.symm, hac.symm, by rw [hAeq]; ext t; simp; tauto⟩
        · exact ⟨b, hbA, hbc.symm, hab, by rw [hAeq]; ext t; simp; tauto⟩
        · exact ⟨a, haA, hac.symm, hab.symm, by rw [hAeq]; ext t; simp; tauto⟩
        · exact absurd rfl hxy
      obtain ⟨z, _, hxz, hyz, hEq⟩ := hA_other
      rcases htry x y z hxy hxz hyz hEq hxyE with hM | ⟨hxzE, hyzE, hzno⟩
      · exact hM
      · rcases htry x z y hxz hxy hyz.symm (by rw [hEq]; ext t; simp; tauto) hxzE with hM | ⟨_, _, hyno⟩
        · exact hM
        · rcases htry y z x hyz hxy.symm hxz.symm (by rw [hEq]; ext t; simp; tauto) hyzE with hM | ⟨_, _, hxno⟩
          · exact hM
          · exfalso; apply hO1; constructor
            · intro u hu v hv huv
              rw [hEq] at hu hv; simp only [mem_insert, mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exact absurd rfl huv
              · exact hxyE
              · exact hxzE
              · rw [pair_comm]; exact hxyE
              · exact absurd rfl huv
              · exact hyzE
              · rw [pair_comm]; exact hxzE
              · rw [pair_comm]; exact hyzE
              · exact absurd rfl huv
            · intro u hu w hwnA
              rw [hEq] at hu; simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · exact hxno w hwnA
              · exact hyno w hwnA
              · exact hzno w hwnA
  · -- Case 2: A is an independent set in E.
    push Not at h_int
    have hN_disj : ∀ u ∈ A, Disjoint (N u) A := fun u hu =>
      disjoint_left.mpr fun w hwN hwA =>
        h_int u hu w hwA (hN_irrefl u w hwN).symm (mem_filter.mp hwN).2
    let U := N a ∪ N b ∪ N c
    have hU_disj : Disjoint A U :=
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨(hN_disj a haA).symm, (hN_disj b hbA).symm⟩,
        (hN_disj c hcA).symm⟩
    by_cases hU3 : 3 ≤ U.card
    · left
      -- Since |N a|, |N b|, |N c| ≥ 2 and |N a ∪ N b ∪ N c| ≥ 3, find distinct w1 ∈ Na, w2 ∈ Nb, w3 ∈ Nc!
      have h3m : ∃ w1 ∈ N a, ∃ w2 ∈ N b, ∃ w3 ∈ N c, w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 := by
        -- Pick w1 ∈ Na, w2 ∈ Nb \ {w1} (exists since |Nb| ≥ 2). If Nc \ {w1, w2} is nonempty, done!
        -- Otherwise Nc = {w1, w2} (since |Nc| ≥ 2), and since |U| ≥ 3, either Na or Nb has a 3rd vertex w3 ∉ {w1, w2}!
        obtain ⟨w1, hw1a⟩ := card_pos.mp (by have := hN_card a haA; omega : 0 < (N a).card)
        obtain ⟨w2, hw2b⟩ := card_pos.mp (by
          have h1 := hN_card b hbA
          have h2 := card_erase_le (s := N b) (a := w1)
          by_cases hm : w1 ∈ N b
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega : 0 < ((N b).erase w1).card)
        obtain ⟨hw21, hw2b'⟩ := mem_erase.mp hw2b
        by_cases h3 : ((N c).erase w1 |>.erase w2).Nonempty
        · obtain ⟨w3, hw3⟩ := h3
          obtain ⟨hw32, hw3'⟩ := mem_erase.mp hw3
          obtain ⟨hw31, hw3c⟩ := mem_erase.mp hw3'
          exact ⟨w1, hw1a, w2, hw2b', w3, hw3c, hw21.symm, hw31.symm, hw32.symm⟩
        · rw [not_nonempty_iff_eq_empty] at h3
          have hNc_sub : N c ⊆ {w1, w2} := fun x hx => by
            by_contra hnot
            simp only [mem_insert, mem_singleton, not_or] at hnot
            exact notMem_empty x (h3 ▸ mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, hx⟩⟩)
          have hNc_eq : N c = {w1, w2} :=
            eq_of_subset_of_card_le hNc_sub (by rw [card_pair hw21.symm]; exact hN_card c hcA)
          have hw1c : w1 ∈ N c := hNc_eq.symm ▸ mem_insert_self _ _
          have hw2c : w2 ∈ N c := hNc_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          have hU_ext : (U \ {w1, w2}).Nonempty := by
            by_contra hE
            rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hE
            have := (card_le_card hE).trans (by rw [card_pair hw21.symm])
            omega
          obtain ⟨w3, hw3⟩ := hU_ext
          obtain ⟨hw3U, hw3n⟩ := mem_sdiff.mp hw3
          simp only [mem_insert, mem_singleton, not_or] at hw3n
          rcases mem_union.mp hw3U with h3ab | h3c
          · rcases mem_union.mp h3ab with h3a | h3b
            · exact ⟨w3, h3a, w2, hw2b', w1, hw1c, hw3n.2, hw3n.1, hw21⟩
            · exact ⟨w1, hw1a, w3, h3b, w2, hw2c, Ne.symm hw3n.1, hw21.symm, hw3n.2⟩
          · exact absurd (hNc_sub h3c) (by simp [hw3n])
      obtain ⟨w1, hw1, w2, hw2, w3, hw3, h12, h13, h23⟩ := h3m
      have hw1nA : w1 ∉ A := disjoint_left.mp (hN_disj a haA) hw1
      have hw2nA : w2 ∉ A := disjoint_left.mp (hN_disj b hbA) hw2
      have hw3nA : w3 ∉ A := disjoint_left.mp (hN_disj c hcA) hw3
      refine ⟨{{a, w1}, {b, w2}, {c, w3}}, ?_, ?_, ?_⟩
      · exact insert_subset (mem_filter.mp hw1).2
          (insert_subset (mem_filter.mp hw2).2 (singleton_subset_iff.mpr (mem_filter.mp hw3).2))
      · have hd12 : Disjoint ({a, w1} : Finset (Fin 13)) {b, w2} :=
          disjoint_left.mpr fun t h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hab rfl
            · exact hw2nA haA
            · exact hw1nA hbA
            · exact h12 rfl
        have hd13 : Disjoint ({a, w1} : Finset (Fin 13)) {c, w3} :=
          disjoint_left.mpr fun t h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hac rfl
            · exact hw3nA haA
            · exact hw1nA hcA
            · exact h13 rfl
        have hd23 : Disjoint ({b, w2} : Finset (Fin 13)) {c, w3} :=
          disjoint_left.mpr fun t h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hbc rfl
            · exact hw3nA hbA
            · exact hw2nA hcA
            · exact h23 rfl
        intro e1 h1 e2 h2 hne
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact hd12
        · exact hd13
        · exact hd12.symm
        · exact absurd rfl hne
        · exact hd23
        · exact hd13.symm
        · exact hd23.symm
        · exact absurd rfl hne
      · rw [hAeq, biUnion_insert, biUnion_insert, singleton_biUnion, id_eq, id_eq, id_eq]
        intro t ht; simp only [mem_union, mem_insert, mem_singleton] at ht ⊢; tauto
    · -- O2: |U| = 2 and N a = N b = N c = U!
      right; right
      have hU2 : U.card = 2 := by
        have hsub_a : N a ⊆ U := subset_union_left.trans subset_union_left
        have hge : 2 ≤ U.card := (hN_card a haA).trans (card_le_card hsub_a)
        omega
      have hNaU : N a = U := eq_of_subset_of_card_le (subset_union_left.trans subset_union_left)
        (by rw [hU2]; exact hN_card a haA)
      have hNbU : N b = U := eq_of_subset_of_card_le (subset_union_right.trans subset_union_left)
        (by rw [hU2]; exact hN_card b hbA)
      have hNcU : N c = U := eq_of_subset_of_card_le subset_union_right
        (by rw [hU2]; exact hN_card c hcA)
      refine ⟨U, hU2, hU_disj, fun u hu w => ?_⟩
      rw [hAeq] at hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rw [← hNaU]; simp [N]
      · rw [← hNbU]; simp [N]
      · rw [← hNcU]; simp [N]


noncomputable def schedAux (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M5 : Finset (Finset (Fin 13)))
    (S : Fin 13 → Finset (Fin 5)) : ℕ :=
  100 * (univ.filter fun c : Fin 5 =>
      (univ.filter fun v => c ∈ S v).card = 3 ∧
      ∀ v, c ∈ S v → ctx.isWeakM5 tight2 M5 v c).card +
  ∑ c : Fin 5, (univ.filter fun v => c ∈ S v ∧ ctx.isWeakM5 tight2 M5 v c).card


def schedEnergy (S : Fin 13 → Finset (Fin 5)) : ℕ :=
  ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card ^ 2


lemma rule1_move_props (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {S : Fin 13 → Finset (Fin 5)}
    (hScard : ∀ v, (S v).card = ctx.need5 tight2 M5 v)
    (hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v))
    (hEmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S ≤ schedEnergy S')
    (hGmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S' = schedEnergy S →
      ctx.schedAux tight2 M5 S ≤ ctx.schedAux tight2 M5 S')
    {c c' : Fin 5} (hcc' : c ≠ c')
    (hc3 : (univ.filter fun u => c ∈ S u).card = 3)
    (hcw : ∀ u, c ∈ S u → ctx.isWeakM5 tight2 M5 u c)
    {v : Fin 13} (hvc : c ∈ S v) (hvc' : c' ∉ S v) (hvnf : c' ∉ ctx.forb5 v) :
    2 ≤ (univ.filter fun u => c' ∈ S u).card ∧
    ((univ.filter fun u => c' ∈ S u).card = 2 →
      ctx.isWeakM5 tight2 M5 v c' ∧
      ∀ w, c' ∈ S w → ctx.isWeakM5 tight2 M5 w c') := by
  have hm := move1_props hScard hSdisj hvc hvc' hvnf
  set S' := update S v (insert c' ((S v).erase c))
  have hSc' := hm.1
  have hSd' := hm.2.1
  have hf' := hm.2.2.1
  have hld' := hm.2.2.2.1
  have hEeq := hm.2.2.2.2.1
  have hElt := hm.2.2.2.2.2
  have hge2 : 2 ≤ (univ.filter fun u => c' ∈ S u).card := by
    by_contra hlt
    have hE1 := hEmin S' hSc' hSd'
    have hE2 := hElt (by omega)
    dsimp only [schedEnergy] at hE1; omega
  refine ⟨hge2, fun h2 => ?_⟩
  have hEeq' : schedEnergy S' = schedEnergy S := hEeq (by omega)
  have hGle := hGmin S' hSc' hSd' hEeq'
  by_contra hnot
  let isF : (Fin 13 → Finset (Fin 5)) → Fin 5 → Prop := fun Sch k =>
    (univ.filter fun u => k ∈ Sch u).card = 3 ∧ ∀ u, k ∈ Sch u → ctx.isWeakM5 tight2 M5 u k
  have hc_inF : isF S c := ⟨hc3, hcw⟩
  have hc'_ninF : ¬ isF S c' := fun h => by omega
  have hc_ninF' : ¬ isF S' c := fun h => by
    have h1 := h.1; rw [hld' c, if_pos rfl, hc3] at h1; omega
  have hc'_ninF' : ¬ isF S' c' := fun h => by
    apply hnot
    refine ⟨?_, ?_⟩
    · apply h.2 v
      have : v ∈ univ.filter fun u => c' ∈ S' u := by rw [hf' c', if_neg hcc'.symm, if_pos rfl]; simp
      exact (mem_filter.mp this).2
    · intro w hwc'
      apply h.2 w
      have : w ∈ univ.filter fun u => c' ∈ S' u := by
        rw [hf' c', if_neg hcc'.symm, if_pos rfl]
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hwc'⟩)
      exact (mem_filter.mp this).2
  have hF_same : ∀ k ∈ (univ.erase c).erase c', (if isF S' k then 1 else 0) = (if isF S k then 1 else 0) := by
    intro k hk
    have hkc' := (mem_erase.mp hk).1
    have hkc := (mem_erase.mp (mem_erase.mp hk).2).1
    have hfk : univ.filter (fun u => k ∈ S' u) = univ.filter (fun u => k ∈ S u) := by
      rw [hf' k, if_neg hkc, if_neg hkc']
    have hiff : isF S' k ↔ isF S k := by
      simp only [isF, hfk]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun u hu => h2 u ?_⟩
        have : u ∈ univ.filter fun w => k ∈ S' w := hfk.symm ▸ mem_filter.mpr ⟨mem_univ _, hu⟩
        exact (mem_filter.mp this).2
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun u hu => h2 u ?_⟩
        have : u ∈ univ.filter fun w => k ∈ S w := hfk ▸ mem_filter.mpr ⟨mem_univ _, hu⟩
        exact (mem_filter.mp this).2
    by_cases h : isF S k
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  have hsp : ∀ g : Fin 5 → ℕ, ∑ k : Fin 5, g k = g c + g c' + ∑ k ∈ (univ.erase c).erase c', g k := fun g => by
    rw [← add_sum_erase univ g (mem_univ c),
      ← add_sum_erase (univ.erase c) g (mem_erase.mpr ⟨hcc'.symm, mem_univ c'⟩), add_assoc]
  have hFcard_eq : (univ.filter (isF S')).card + 1 = (univ.filter (isF S)).card := by
    have h1 : (univ.filter (isF S')).card = ∑ k : Fin 5, if isF S' k then 1 else 0 := card_filter _ _
    have h2 : (univ.filter (isF S)).card = ∑ k : Fin 5, if isF S k then 1 else 0 := card_filter _ _
    rw [h1, h2, hsp, hsp, sum_congr rfl hF_same]
    simp only [if_pos hc_inF, if_neg hc'_ninF, if_neg hc_ninF', if_neg hc'_ninF']
    omega
  have hW_le : ∑ k : Fin 5, (univ.filter fun u => k ∈ S' u ∧ ctx.isWeakM5 tight2 M5 u k).card ≤ 65 := by
    calc ∑ k : Fin 5, (univ.filter fun u => k ∈ S' u ∧ ctx.isWeakM5 tight2 M5 u k).card
        ≤ ∑ _k : Fin 5, 13 := sum_le_sum fun _ _ => (card_filter_le _ _).trans (by simp)
      _ = 65 := by simp
  dsimp only [schedAux] at hGle
  change 100 * (univ.filter (isF S)).card + _ ≤ 100 * (univ.filter (isF S')).card + _ at hGle
  omega


lemma F1_A0_vertex_props (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {S : Fin 13 → Finset (Fin 5)} {c0 : Fin 5}
    (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (hM5 : ctx.IsK5Matching M5)
    (hScard : ∀ v, (S v).card = ctx.need5 tight2 M5 v)
    (hA0_weak : ∀ v, c0 ∈ S v → ctx.isWeakM5 tight2 M5 v c0)
    (hc0_only : ∀ v, c0 ∈ S v → S v = {c0})
    {v : Fin 13} (hvc0 : c0 ∈ S v) :
    v ∈ ctx.Act ∧ v ≠ ctx.v0 ∧ ctx.d3 v = 2 ∧
    (v ∈ ctx.Vstar → v ∈ ctx.A5 ∩ M5.biUnion id ∧ v ∉ tight2 ∧ v ∉ ctx.Ulast) ∧
    (v ∈ ctx.Out → v ∈ tight2 ∧ v ∉ M5.biUnion id) := by
  have hneed1 : ctx.need5 tight2 M5 v = 1 := by
    rw [← hScard v, hc0_only v hvc0, card_singleton]
  have hvA : v ∈ ctx.Act := by by_contra h; simp [need5, h] at hneed1
  have hv0 : v ≠ ctx.v0 := fun h => ctx.v0_notMem_Act (h ▸ hvA)
  have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
  have hw := hA0_weak v hvc0
  simp only [need5, if_pos hvA] at hneed1
  by_cases hvV : v ∈ ctx.Vstar
  · have hnt2 : v ∉ tight2 := hw.2.1 hvV
    have hvM : v ∈ M5.biUnion id := by
      by_contra hnM; simp only [if_neg hnt2, if_neg hnM] at hneed1; omega
    have hdeq : ctx.d3 v = 2 := by
      simp only [if_neg hnt2, if_pos hvM] at hneed1; omega
    have hvW : v ∈ ctx.W5 := (biUnion_subset.mpr fun e he => (mem_filter.mp (hM5.1 he)).2) hvM
    have hvW' : v ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨hv0, (mem_sdiff.mp hvW).2⟩
    refine ⟨hvA, hv0, hdeq, fun _ => ⟨mem_inter.mpr ⟨ctx.mem_A5_iff.mpr ⟨hvA, hvW'⟩, hvM⟩, hnt2, (mem_sdiff.mp hvW).2⟩,
      fun hO => absurd hvV (mem_sdiff.mp hO).2⟩
  · have hvO : v ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hvV⟩
    have hvt2 : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
    have hnM : v ∉ M5.biUnion id := by
      by_contra hM; simp only [if_pos hvt2, if_pos hM] at hneed1; omega
    have hdeq : ctx.d3 v = 2 := by
      simp only [if_pos hvt2, if_neg hnM] at hneed1; omega
    exact ⟨hvA, hv0, hdeq, fun h => absurd h hvV, fun _ => ⟨hvt2, hnM⟩⟩


lemma q_eq_5_of_F1_contra (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {S : Fin 13 → Finset (Fin 5)} {c0 : Fin 5}
    (ht2_sub : tight2 ⊆ ctx.Act) (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (ht2_card : tight2.card = min 2 ctx.Act.card)
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    (hScard : ∀ v, (S v).card = ctx.need5 tight2 M5 v)
    (hA0_3 : (univ.filter fun v => c0 ∈ S v).card = 3)
    (hA0_weak : ∀ v, c0 ∈ S v → ctx.isWeakM5 tight2 M5 v c0)
    (hc0_only : ∀ v, c0 ∈ S v → S v = {c0})
    (hsum15 : ∑ v : Fin 13, ctx.need5 tight2 M5 v = 15) : False := by
  let A0 := univ.filter fun v => c0 ∈ S v
  have hA0_sub_Act : A0 ⊆ ctx.Act := fun v hv =>
    (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hv).2).1
  have ht2_eq2 : tight2.card = 2 := by
    have h3 : 3 ≤ ctx.Act.card := hA0_3 ▸ card_le_card hA0_sub_Act
    rw [ht2_card, min_eq_left (by omega)]
  have hA0_part : (A0 ∩ ctx.Vstar).card + (A0 ∩ ctx.Out).card = 3 := by
    have hsp : A0 = (A0 ∩ ctx.Vstar) ∪ (A0 ∩ ctx.Out) := by
      ext v; simp only [mem_union, mem_inter]
      constructor
      · intro hv
        have hv0 := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hv).2).2.1
        by_cases hV : v ∈ ctx.Vstar
        · exact Or.inl ⟨hv, hV⟩
        · exact Or.inr ⟨hv, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj : Disjoint (A0 ∩ ctx.Vstar) (A0 ∩ ctx.Out) :=
      disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    rw [← card_union_of_disjoint hdisj, ← hsp]; exact hA0_3
  have hA0O_le2 : (A0 ∩ ctx.Out).card ≤ 2 := (card_le_card inter_subset_right).trans_eq ctx.card_Out
  have hA0V_sub : A0 ∩ ctx.Vstar ⊆ ctx.A5 ∩ M5.biUnion id := fun v hv =>
    ((ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp (mem_inter.mp hv).1).2).2.2.2.1
      (mem_inter.mp hv).2).1
  have hk_ge1 : 1 ≤ (A0 ∩ ctx.Vstar).card := by omega
  have hAM_ge_k : (A0 ∩ ctx.Vstar).card ≤ (ctx.A5 ∩ M5.biUnion id).card := card_le_card hA0V_sub
  have hraw_lb := ctx.sum_need5_le_raw_minus ht2_sub hM5
  have hraw_le20 := ctx.sum_need_raw_le_20
  have hraw_even := ctx.sum_need_raw_even
  have hraw_cases : ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) = 18 ∨ ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) = 20 := by
    omega
  rcases hraw_cases with h18 | h20
  · have hAM_eq1 : (ctx.A5 ∩ M5.biUnion id).card = 1 := by omega
    have hk_eq1 : (A0 ∩ ctx.Vstar).card = 1 := by omega
    have hA0O_eq2 : (A0 ∩ ctx.Out).card = 2 := by omega
    have hO_sub_A0 : ctx.Out ⊆ A0 := by
      have heq : A0 ∩ ctx.Out = ctx.Out := eq_of_subset_of_card_le inter_subset_right (by rw [ctx.card_Out, hA0O_eq2])
      exact heq ▸ inter_subset_left
    have hAM_eq : A0 ∩ ctx.Vstar = ctx.A5 ∩ M5.biUnion id :=
      eq_of_subset_of_card_le hA0V_sub (by omega)
    have hU_le12 : ∑ v ∈ ctx.Act ∩ ctx.Ulast, (6 - 2 * ctx.d3 v) ≤ 12 := by
      calc ∑ v ∈ ctx.Act ∩ ctx.Ulast, (6 - 2 * ctx.d3 v)
          ≤ ∑ _v ∈ ctx.Act ∩ ctx.Ulast, 2 := sum_le_sum fun v hv => by
            have hvU := (mem_inter.mp hv).2
            have hv0 : v ≠ ctx.v0 := fun h => ctx.v0_notMem_Ulast (h ▸ hvU)
            by_cases hO : v ∈ ctx.Out
            · have hdeq := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only
                (mem_filter.mp (hO_sub_A0 hO)).2).2.2.1
              omega
            · have hvV : v ∈ ctx.Vstar := by
                by_contra h; exact hO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, h⟩)
              have := ctx.d3_ge_2_of_Vstar_Ulast hvV hvU; omega
        _ = 2 * (ctx.Act ∩ ctx.Ulast).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * ctx.Ulast.card := by have := card_le_card (inter_subset_right (s₁ := ctx.Act) (s₂ := ctx.Ulast)); omega
        _ = 12 := by rw [ctx.card_Ulast]
    have hA5_le2 : ctx.A5.card ≤ 2 := by
      have hsp := card_sdiff_add_card_inter ctx.A5 (M5.biUnion id)
      have hsd := ctx.A5_sdiff_VM5_le_1 hM5 hmax
      omega
    have hZ_sub := ctx.Z_subset_VM5 hM5 hmax
    have hA5_sum_le4 : ∑ v ∈ ctx.A5, (6 - 2 * ctx.d3 v) ≤ 4 := by
      calc ∑ v ∈ ctx.A5, (6 - 2 * ctx.d3 v)
          ≤ ∑ _v ∈ ctx.A5, 2 := sum_le_sum fun v hv => by
            by_cases hvM : v ∈ M5.biUnion id
            · have hvA0 : v ∈ A0 := (mem_inter.mp (hAM_eq.symm ▸ mem_inter.mpr ⟨hv, hvM⟩)).1
              have hdeq := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only
                (mem_filter.mp hvA0).2).2.2.1
              omega
            · have hnZ : v ∉ ctx.Z := fun h => hvM (hZ_sub h)
              have hvW' : v ∈ ctx.W5' := (mem_inter.mp hv).2
              have hgt1 : ¬ ctx.d3 v ≤ 1 := fun h => hnZ (mem_filter.mpr ⟨hvW', h⟩)
              omega
        _ = 2 * ctx.A5.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 4 := by omega
    have hsp := ctx.sum_need_raw_split
    omega
  · have hAM_le3 : (ctx.A5 ∩ M5.biUnion id).card ≤ 3 := by omega
    have hA5_sub_M : ctx.A5 ⊆ M5.biUnion id := by
      have hsd_le1 := ctx.A5_sdiff_VM5_le_1 hM5 hmax
      by_contra hnsub
      have hsd_eq1 : (ctx.A5 \ M5.biUnion id).card = 1 := by
        have hpos : 0 < (ctx.A5 \ M5.biUnion id).card := by
          rw [card_pos, sdiff_nonempty]; exact hnsub
        omega
      rcases ctx.A5_sdiff_VM5_cases hM5 hmax hsd_eq1 with hge4 | ⟨hA5_3, _, _, _, _, _, _, hZ0, _, _⟩
      · omega
      · have hle18 := ctx.sum_need_raw_le_18_of_iso3 hA5_3 hZ0; omega
    have hA5_le3 : ctx.A5.card ≤ 3 := by
      have heq : ctx.A5 ∩ M5.biUnion id = ctx.A5 := inter_eq_left.mpr hA5_sub_M
      rw [heq] at hAM_le3; exact hAM_le3
    have hH4 := ctx.E5_implies_H4_Ulast_ge3 h20
    let H4 := (univ.erase ctx.v0).filter fun v => 4 ≤ ctx.d3 v
    have hAU_le3 : (ctx.Act ∩ ctx.Ulast).card ≤ 3 := by
      have hdisj : Disjoint (ctx.Act ∩ ctx.Ulast) (ctx.Ulast ∩ H4) :=
        disjoint_left.mpr fun v h1 h2 => by
          have := (mem_filter.mp (mem_inter.mp h1).1).2
          have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
      have hsub : (ctx.Act ∩ ctx.Ulast) ∪ (ctx.Ulast ∩ H4) ⊆ ctx.Ulast :=
        union_subset inter_subset_right inter_subset_left
      have := (card_le_card hsub).trans_eq ctx.card_Ulast
      rw [card_union_of_disjoint hdisj] at this
      change 3 ≤ (ctx.Ulast ∩ H4).card at hH4; omega
    have hU_sum : ∑ v ∈ ctx.Act ∩ ctx.Ulast, (6 - 2 * ctx.d3 v) ≤
        6 + 2 * ((ctx.Out \ A0) ∩ ctx.Ulast).card := by
      have hpt : ∀ v ∈ ctx.Act ∩ ctx.Ulast,
          6 - 2 * ctx.d3 v ≤ 2 + if v ∈ (ctx.Out \ A0) ∩ ctx.Ulast then 2 else 0 := fun v hv => by
        have hvU := (mem_inter.mp hv).2
        have hv0 : v ≠ ctx.v0 := fun h => ctx.v0_notMem_Ulast (h ▸ hvU)
        have hd1 := ctx.d3_ge_1_of_Ulast hvU
        by_cases hOA0 : v ∈ (ctx.Out \ A0) ∩ ctx.Ulast
        · rw [if_pos hOA0]; omega
        · rw [if_neg hOA0]
          by_cases hO : v ∈ ctx.Out
          · have hvA0 : v ∈ A0 := by
              by_contra hn; exact hOA0 (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hO, hn⟩, hvU⟩)
            have := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hvA0).2).2.2.1
            omega
          · have hvV : v ∈ ctx.Vstar := by
              by_contra h; exact hO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, h⟩)
            have := ctx.d3_ge_2_of_Vstar_Ulast hvV hvU; omega
      calc ∑ v ∈ ctx.Act ∩ ctx.Ulast, (6 - 2 * ctx.d3 v)
          ≤ ∑ v ∈ ctx.Act ∩ ctx.Ulast, (2 + if v ∈ (ctx.Out \ A0) ∩ ctx.Ulast then 2 else 0) := sum_le_sum hpt
        _ = 2 * (ctx.Act ∩ ctx.Ulast).card + 2 * ((ctx.Act ∩ ctx.Ulast) ∩ ((ctx.Out \ A0) ∩ ctx.Ulast)).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm _ 2, sum_ite_mem, sum_const, smul_eq_mul, mul_comm _ 2]
        _ ≤ 6 + 2 * ((ctx.Out \ A0) ∩ ctx.Ulast).card := by
            have := card_le_card (inter_subset_right (s₁ := ctx.Act ∩ ctx.Ulast) (s₂ := (ctx.Out \ A0) ∩ ctx.Ulast))
            omega
    have hA0V_sub_A5 : A0 ∩ ctx.Vstar ⊆ ctx.A5 := hA0V_sub.trans inter_subset_left
    have hA5_sum : ∑ v ∈ ctx.A5, (6 - 2 * ctx.d3 v) + 2 * (A0 ∩ ctx.Vstar).card ≤
        12 + 2 * ((ctx.Out \ A0) ∩ ctx.W5').card := by
      have hpt : ∀ v ∈ ctx.A5,
          (6 - 2 * ctx.d3 v) + (if v ∈ A0 ∩ ctx.Vstar then 2 else 0) ≤
            4 + (if v ∈ (ctx.Out \ A0) ∩ ctx.W5' then 2 else 0) := fun v hv => by
        have hvW' := (mem_inter.mp hv).2
        have hv0 := (ctx.mem_W5'_iff.mp hvW').1
        by_cases hvAV : v ∈ A0 ∩ ctx.Vstar
        · have hvA0 := (mem_inter.mp hvAV).1
          have hnO : v ∉ (ctx.Out \ A0) ∩ ctx.W5' := fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 hvA0
          have hdeq := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hvA0).2).2.2.1
          rw [if_pos hvAV, if_neg hnO]; omega
        · rw [if_neg hvAV]
          by_cases hOW : v ∈ (ctx.Out \ A0) ∩ ctx.W5'
          · rw [if_pos hOW]; omega
          · rw [if_neg hOW]
            by_cases hO : v ∈ ctx.Out
            · have hvA0 : v ∈ A0 := by
                by_contra hn; exact hOW (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hO, hn⟩, hvW'⟩)
              have hdeq := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hvA0).2).2.2.1
              omega
            · have hvV : v ∈ ctx.Vstar := by
                by_contra h; exact hO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, h⟩)
              have := ctx.d3_ge_1_of_Vstar hvV; omega
      have hsum := sum_le_sum hpt
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm _ 4,
        sum_ite_mem, sum_ite_mem, inter_eq_right.mpr hA0V_sub_A5,
        sum_const, smul_eq_mul, mul_comm _ 2, sum_const, smul_eq_mul, mul_comm _ 2] at hsum
      have hle := card_le_card (inter_subset_right (s₁ := ctx.A5) (s₂ := (ctx.Out \ A0) ∩ ctx.W5'))
      omega
    have hOut_sdiff_split : ((ctx.Out \ A0) ∩ ctx.Ulast).card + ((ctx.Out \ A0) ∩ ctx.W5').card =
        (ctx.Out \ A0).card := by
      have hsp : ctx.Out \ A0 = ((ctx.Out \ A0) ∩ ctx.Ulast) ∪ ((ctx.Out \ A0) ∩ ctx.W5') := by
        ext v; simp only [mem_union, mem_inter, mem_sdiff, ctx.mem_W5'_iff]
        constructor
        · rintro ⟨hO, hnA⟩
          have hv0 : v ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp hO).1).1
          by_cases hU : v ∈ ctx.Ulast
          · exact Or.inl ⟨⟨hO, hnA⟩, hU⟩
          · exact Or.inr ⟨⟨hO, hnA⟩, hv0, hU⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint ((ctx.Out \ A0) ∩ ctx.Ulast) ((ctx.Out \ A0) ∩ ctx.W5') :=
        disjoint_left.mpr fun v h1 h2 => (ctx.mem_W5'_iff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      rw [← card_union_of_disjoint hdisj, ← hsp]
    have hOut_sdiff_card : (ctx.Out \ A0).card + (A0 ∩ ctx.Out).card = 2 := by
      have := card_sdiff_add_card_inter ctx.Out A0
      rw [inter_comm, ctx.card_Out] at this; exact this
    have hsp := ctx.sum_need_raw_split
    omega


lemma not_mem_E0_imp_N3_or_M5 (ctx : Bal6Ctx) {M5 : Finset (Finset (Fin 13))} {c0 : Fin 5}
    {u w : Fin 13} (huw : u ≠ w) (hu : u ∉ ctx.U5 c0) (hw : w ∉ ctx.U5 c0)
    (hnE0 : ({u, w} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)) :
    w ∈ ctx.N3 u ∨ ({u, w} : Finset (Fin 13)) ∈ M5 := by
  obtain ⟨e, heL, hue, hwe⟩ := ctx.hcov u w huw
  have he2 : 2 ≤ e.card := by
    have hsub : ({u, w} : Finset (Fin 13)) ⊆ e := fun x hx => by
      rcases mem_insert.mp hx with rfl | h
      · exact hue
      · exact mem_singleton.mp h ▸ hwe
    exact (card_pair huw).symm.le.trans (card_le_card hsub)
  have he3 := ctx.hb3 e heL
  by_cases h3 : e.card = 3
  · left
    exact mem_filter.mpr ⟨mem_univ _, huw.symm, e, mem_filter.mpr ⟨heL, by omega⟩, hue, hwe⟩
  · right
    have heq2 : e.card = 2 := by omega
    have he_eq : e = {u, w} := by
      have hsub : ({u, w} : Finset (Fin 13)) ⊆ e := fun x hx => by
        rcases mem_insert.mp hx with rfl | h
        · exact hue
        · exact mem_singleton.mp h ▸ hwe
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair huw, heq2])).symm
    subst he_eq
    by_contra hnM
    apply hnE0
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL, hnM⟩, heq2⟩, ?_⟩
    refine disjoint_left.mpr fun x hx => ?_
    rcases mem_insert.mp hx with rfl | h
    · exact hu
    · exact mem_singleton.mp h ▸ hw


lemma mem_E0_imp_not_N3_and_not_M5 (ctx : Bal6Ctx) {M5 : Finset (Finset (Fin 13))} {c0 : Fin 5}
    {u w : Fin 13} (huw : u ≠ w)
    (hE0 : ({u, w} : Finset (Fin 13)) ∈
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)) :
    w ∉ ctx.N3 u ∧ ({u, w} : Finset (Fin 13)) ∉ M5 := by
  have h1 := mem_filter.mp (mem_filter.mp hE0).1
  have hL : ({u, w} : Finset (Fin 13)) ∈ ctx.L := (mem_sdiff.mp h1.1).1
  have hnM : ({u, w} : Finset (Fin 13)) ∉ M5 := (mem_sdiff.mp h1.1).2
  refine ⟨fun hN3 => ?_, hnM⟩
  obtain ⟨_, b, hbL3, hub, hwb⟩ := (mem_filter.mp hN3).2
  have hbL := (mem_filter.mp hbL3).1
  have hb3 := ctx.card3 hbL3
  have hne : b ≠ {u, w} := fun h => by rw [h, card_pair huw] at hb3; omega
  have hle1 := ctx.hlin b hbL {u, w} hL hne
  have hsub : ({u, w} : Finset (Fin 13)) ⊆ b ∩ {u, w} := fun x hx =>
    mem_inter.mpr ⟨by rcases mem_insert.mp hx with rfl | h; exact hub; exact mem_singleton.mp h ▸ hwb, hx⟩
  have := (card_pair huw).symm.le.trans ((card_le_card hsub).trans hle1)
  omega


lemma not_weak_of_hit_U5 (ctx : Bal6Ctx) {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {v u : Fin 13} {c : Fin 5} (hu : u ∈ (ctx.U5 c).erase ctx.v0)
    (hrel : u ∈ ctx.N3 v ∨ ({v, u} : Finset (Fin 13)) ∈ M5) :
    ¬ ctx.isWeakM5 tight2 M5 v c := by
  intro hw
  rcases hrel with hN3 | hM
  · exact hw.2.2.1 ⟨u, mem_inter.mpr ⟨hu, hN3⟩⟩
  · refine hw.2.2.2 ⟨{v, u}, hM, mem_insert_self _ _, ?_⟩
    intro hdisj
    exact disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self u)) (mem_of_mem_erase hu)


lemma exists_star_partner (ctx : Bal6Ctx) {c : Fin 5} {v : Fin 13}
    (hv : v ∈ (ctx.sOf c).erase ctx.v0) :
    ∃ u : Fin 13, u ∈ (ctx.sOf c).erase ctx.v0 ∧ u ≠ v ∧ u ∈ ctx.N3 v ∧
      (ctx.sOf c).erase ctx.v0 = {v, u} := by
  have hcard : ((ctx.sOf c).erase ctx.v0).card = 2 := by
    rw [card_erase_of_mem (ctx.hsOf_v0 c), ctx.card3 (ctx.hsOf_mem c)]
  have hcard1 : (((ctx.sOf c).erase ctx.v0).erase v).card = 1 := by
    rw [card_erase_of_mem hv, hcard]
  obtain ⟨u, hu_eq⟩ := card_eq_one.mp hcard1
  have hu_mem : u ∈ ((ctx.sOf c).erase ctx.v0).erase v := hu_eq ▸ mem_singleton_self u
  have huv : u ≠ v := (mem_erase.mp hu_mem).1
  have hus : u ∈ (ctx.sOf c).erase ctx.v0 := mem_of_mem_erase hu_mem
  have huN3 : u ∈ ctx.N3 v :=
    mem_filter.mpr ⟨mem_univ _, huv, ctx.sOf c, ctx.hsOf_mem c, mem_of_mem_erase hv, mem_of_mem_erase hus⟩
  refine ⟨u, hus, huv, huN3, ?_⟩
  ext x; simp only [mem_insert, mem_singleton]
  constructor
  · intro hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · right; exact mem_singleton.mp (hu_eq ▸ mem_erase.mpr ⟨hxv, hx⟩)
  · rintro (rfl | rfl)
    · exact hv
    · exact hus


lemma O2_EU0B_le2 (ctx : Bal6Ctx)
    {S_ub : Finset (Fin 13)} {C0 : Finset (Fin 5)}
    (hC0_card : C0.card = 2)
    (hv0_nS : ctx.v0 ∉ S_ub)
    (hdisj_C0 : ∀ v ∈ S_ub, ∀ c ∈ C0, v ∉ ctx.bOf c) :
    ∑ v ∈ S_ub, (ctx.d3 v - 3) ≤ 2 := by
  set C3 := univ \ C0
  have hC3_card : C3.card = 3 := by
    have h := card_sdiff_add_card_eq_card (subset_univ C0)
    rw [card_univ, Fintype.card_fin, hC0_card] at h
    change C3.card + 2 = 5 at h; omega
  obtain ⟨ca, cb, cc, hab, hac, hbc, hC3_eq⟩ := card_eq_three.mp hC3_card
  have hpt : ∀ v ∈ S_ub,
      ctx.d3 v - 3 ≤
        (if v ∈ ctx.bOf ca ∩ ctx.bOf cb then 1 else 0) +
        (if v ∈ ctx.bOf ca ∩ ctx.bOf cc then 1 else 0) +
        (if v ∈ ctx.bOf cb ∩ ctx.bOf cc then 1 else 0) := fun v hv => by
    have hv0 : v ≠ ctx.v0 := fun h => hv0_nS (h ▸ hv)
    have hdecomp := ctx.d3_eq_decomp hv0
    have hsf := ctx.star_filter_card_eq hv0
    have hbf_eq : univ.filter (fun c : Fin 5 => v ∈ ctx.bOf c) = C3.filter (fun c : Fin 5 => v ∈ ctx.bOf c) := by
      ext c; simp only [mem_filter, mem_univ, true_and, C3, mem_sdiff]
      exact ⟨fun h => ⟨fun hc => hdisj_C0 v hv c hc h, h⟩, fun h => h.2⟩
    have hbf_card : (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card =
        (if v ∈ ctx.bOf ca then 1 else 0) + (if v ∈ ctx.bOf cb then 1 else 0) +
        (if v ∈ ctx.bOf cc then 1 else 0) := by
      rw [hbf_eq, hC3_eq, filter_insert, filter_insert, filter_singleton]
      by_cases ha : v ∈ ctx.bOf ca <;> by_cases hb : v ∈ ctx.bOf cb <;> by_cases hc : v ∈ ctx.bOf cc <;>
        simp [ha, hb, hc, hab, hac, hbc]
    rw [hsf, hbf_card] at hdecomp
    by_cases ha : v ∈ ctx.bOf ca <;> by_cases hb : v ∈ ctx.bOf cb <;> by_cases hc : v ∈ ctx.bOf cc <;>
      simp only [mem_inter, ha, hb, hc, and_self, and_true, and_false, ite_true, ite_false] at hdecomp ⊢ <;>
      split_ifs at hdecomp <;> omega
  have h1_le : (S_ub ∩ (ctx.bOf ca ∩ ctx.bOf cb)).card ≤ 1 :=
    (card_le_card inter_subset_right).trans
      (ctx.hlin3 (ctx.hbOf_mem ca) (ctx.hbOf_mem cb) (fun h => hab (ctx.bOf_inj h)))
  have h2_le : (S_ub ∩ (ctx.bOf ca ∩ ctx.bOf cc)).card ≤ 1 :=
    (card_le_card inter_subset_right).trans
      (ctx.hlin3 (ctx.hbOf_mem ca) (ctx.hbOf_mem cc) (fun h => hac (ctx.bOf_inj h)))
  have h3_le : (S_ub ∩ (ctx.bOf cb ∩ ctx.bOf cc)).card ≤ 1 :=
    (card_le_card inter_subset_right).trans
      (ctx.hlin3 (ctx.hbOf_mem cb) (ctx.hbOf_mem cc) (fun h => hbc (ctx.bOf_inj h)))
  have hrhs_eq : ∑ v ∈ S_ub, ((if v ∈ ctx.bOf ca ∩ ctx.bOf cb then 1 else 0) +
      (if v ∈ ctx.bOf ca ∩ ctx.bOf cc then 1 else 0) +
      (if v ∈ ctx.bOf cb ∩ ctx.bOf cc then 1 else 0)) =
      (S_ub ∩ (ctx.bOf ca ∩ ctx.bOf cb)).card +
      (S_ub ∩ (ctx.bOf ca ∩ ctx.bOf cc)).card +
      (S_ub ∩ (ctx.bOf cb ∩ ctx.bOf cc)).card := by
    simp only [sum_add_distrib, sum_ite_mem, sum_const, smul_eq_mul, mul_one]
  have hsum_le := sum_le_sum hpt
  by_contra hgt2
  have heq3 : ∑ v ∈ S_ub, (ctx.d3 v - 3) = 3 := by omega
  have hsum_eq : ∑ v ∈ S_ub, (ctx.d3 v - 3) =
      ∑ v ∈ S_ub, ((if v ∈ ctx.bOf ca ∩ ctx.bOf cb then 1 else 0) +
        (if v ∈ ctx.bOf ca ∩ ctx.bOf cc then 1 else 0) +
        (if v ∈ ctx.bOf cb ∩ ctx.bOf cc then 1 else 0)) := by omega
  have hpt_eq : ∀ v ∈ S_ub, ctx.d3 v - 3 =
      (if v ∈ ctx.bOf ca ∩ ctx.bOf cb then 1 else 0) +
      (if v ∈ ctx.bOf ca ∩ ctx.bOf cc then 1 else 0) +
      (if v ∈ ctx.bOf cb ∩ ctx.bOf cc then 1 else 0) :=
    fun v hv => (sum_eq_sum_iff_of_le hpt).mp hsum_eq v hv
  obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (S_ub ∩ (ctx.bOf ca ∩ ctx.bOf cb)).card)
  obtain ⟨u2, hu2⟩ := card_pos.mp (by omega : 0 < (S_ub ∩ (ctx.bOf ca ∩ ctx.bOf cc)).card)
  obtain ⟨u3, hu3⟩ := card_pos.mp (by omega : 0 < (S_ub ∩ (ctx.bOf cb ∩ ctx.bOf cc)).card)
  have hno3 : ∀ v ∈ S_ub, ¬ (v ∈ ctx.bOf ca ∧ v ∈ ctx.bOf cb ∧ v ∈ ctx.bOf cc) := by
    intro v hv ⟨ha, hb, hc⟩
    have heq := hpt_eq v hv
    simp only [mem_inter, ha, hb, hc, and_self, ite_true] at heq
    have hd5 : ctx.d3 v ≤ 5 := ctx.hd5 v
    omega
  have hmem_U : ∀ v ∈ S_ub,
      ((v ∈ ctx.bOf ca ∧ v ∈ ctx.bOf cb ∧ v ∉ ctx.bOf cc) ∨
       (v ∈ ctx.bOf ca ∧ v ∈ ctx.bOf cc ∧ v ∉ ctx.bOf cb) ∨
       (v ∈ ctx.bOf cb ∧ v ∈ ctx.bOf cc ∧ v ∉ ctx.bOf ca)) →
      v ∈ ctx.Ulast := by
    intro v hv hcase
    have hv0 : v ≠ ctx.v0 := fun h => hv0_nS (h ▸ hv)
    have hdecomp := ctx.d3_eq_decomp hv0
    have hsf := ctx.star_filter_card_eq hv0
    have hbf_eq : univ.filter (fun c : Fin 5 => v ∈ ctx.bOf c) = C3.filter (fun c : Fin 5 => v ∈ ctx.bOf c) := by
      ext c; simp only [mem_filter, mem_univ, true_and, C3, mem_sdiff]
      exact ⟨fun h => ⟨fun hc => hdisj_C0 v hv c hc h, h⟩, fun h => h.2⟩
    have hbf_card : (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card =
        (if v ∈ ctx.bOf ca then 1 else 0) + (if v ∈ ctx.bOf cb then 1 else 0) +
        (if v ∈ ctx.bOf cc then 1 else 0) := by
      rw [hbf_eq, hC3_eq, filter_insert, filter_insert, filter_singleton]
      by_cases ha : v ∈ ctx.bOf ca <;> by_cases hb : v ∈ ctx.bOf cb <;> by_cases hc : v ∈ ctx.bOf cc <;>
        simp [ha, hb, hc, hab, hac, hbc]
    have heq := hpt_eq v hv
    rw [hsf, hbf_card] at hdecomp
    rcases hcase with ⟨ha, hb, hnc⟩ | ⟨ha, hc, hnb⟩ | ⟨hb, hc, hna⟩
    · simp only [mem_inter, ha, hb, hnc, and_self, and_false, ite_true, ite_false] at heq hdecomp
      by_contra hnU; rw [if_neg hnU] at hdecomp; split_ifs at hdecomp <;> omega
    · simp only [mem_inter, ha, hc, hnb, and_self, and_false, false_and, ite_true, ite_false] at heq hdecomp
      by_contra hnU; rw [if_neg hnU] at hdecomp; split_ifs at hdecomp <;> omega
    · simp only [mem_inter, hb, hc, hna, and_self, false_and, ite_true, ite_false] at heq hdecomp
      by_contra hnU; rw [if_neg hnU] at hdecomp; split_ifs at hdecomp <;> omega
  have hu1_U : u1 ∈ ctx.Ulast := hmem_U u1 (mem_inter.mp hu1).1 (Or.inl
    ⟨(mem_inter.mp (mem_inter.mp hu1).2).1, (mem_inter.mp (mem_inter.mp hu1).2).2,
      fun hc => hno3 u1 (mem_inter.mp hu1).1 ⟨(mem_inter.mp (mem_inter.mp hu1).2).1, (mem_inter.mp (mem_inter.mp hu1).2).2, hc⟩⟩)
  have hu2_U : u2 ∈ ctx.Ulast := hmem_U u2 (mem_inter.mp hu2).1 (Or.inr (Or.inl
    ⟨(mem_inter.mp (mem_inter.mp hu2).2).1, (mem_inter.mp (mem_inter.mp hu2).2).2,
      fun hb => hno3 u2 (mem_inter.mp hu2).1 ⟨(mem_inter.mp (mem_inter.mp hu2).2).1, hb, (mem_inter.mp (mem_inter.mp hu2).2).2⟩⟩))
  have hu3_U : u3 ∈ ctx.Ulast := hmem_U u3 (mem_inter.mp hu3).1 (Or.inr (Or.inr
    ⟨(mem_inter.mp (mem_inter.mp hu3).2).1, (mem_inter.mp (mem_inter.mp hu3).2).2,
      fun ha => hno3 u3 (mem_inter.mp hu3).1 ⟨ha, (mem_inter.mp (mem_inter.mp hu3).2).1, (mem_inter.mp (mem_inter.mp hu3).2).2⟩⟩))
  have hu12 : u1 ≠ u2 := fun h => hno3 u1 (mem_inter.mp hu1).1
    ⟨(mem_inter.mp (mem_inter.mp hu1).2).1, (mem_inter.mp (mem_inter.mp hu1).2).2,
      h ▸ (mem_inter.mp (mem_inter.mp hu2).2).2⟩
  have hu13 : u1 ≠ u3 := fun h => hno3 u1 (mem_inter.mp hu1).1
    ⟨(mem_inter.mp (mem_inter.mp hu1).2).1, (mem_inter.mp (mem_inter.mp hu1).2).2,
      h ▸ (mem_inter.mp (mem_inter.mp hu3).2).2⟩
  have hu23 : u2 ≠ u3 := fun h => hno3 u2 (mem_inter.mp hu2).1
    ⟨(mem_inter.mp (mem_inter.mp hu2).2).1, h ▸ (mem_inter.mp (mem_inter.mp hu3).2).1,
      (mem_inter.mp (mem_inter.mp hu2).2).2⟩
  have hcontra_b5 : ∀ (b5 : Finset (Fin 13)), (b5 = ctx.b5a ∨ b5 = ctx.b5b) →
      ∀ (c : Fin 5) (x y : Fin 13), x ≠ y → x ∈ b5 → y ∈ b5 → x ∈ ctx.bOf c → y ∈ ctx.bOf c → False := by
    intro b5 hb5 c x y hxy hxb hyb hxc hyc
    have hb5L3 : b5 ∈ ctx.L3 := by rcases hb5 with rfl | rfl; exact ctx.hb5a_mem; exact ctx.hb5b_mem
    have hne : ctx.bOf c ≠ b5 := fun h => by
      have hcol := ctx.hbOf_col c
      have hsub : (⟨ctx.bOf c, ctx.hbOf_mem c⟩ : ↑ctx.L3) = ⟨b5, hb5L3⟩ := Subtype.ext h
      rw [hsub] at hcol
      rcases hb5 with rfl | rfl
      · rw [ctx.hb5a_col] at hcol; have := congrArg Fin.val hcol; simp at this; omega
      · rw [ctx.hb5b_col] at hcol; have := congrArg Fin.val hcol; simp at this; omega
    have hle := ctx.hlin3 (ctx.hbOf_mem c) hb5L3 hne
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ ctx.bOf c ∩ b5 := fun z hz => by
      rcases mem_insert.mp hz with rfl | h
      · exact mem_inter.mpr ⟨hxc, hxb⟩
      · rw [mem_singleton.mp h]; exact mem_inter.mpr ⟨hyc, hyb⟩
    have := (card_pair hxy).symm.le.trans ((card_le_card hsub).trans hle); omega
  rcases mem_union.mp hu1_U with h1a | h1b <;>
    rcases mem_union.mp hu2_U with h2a | h2b <;>
    rcases mem_union.mp hu3_U with h3a | h3b
  · exact hcontra_b5 ctx.b5a (Or.inl rfl) ca u1 u2 hu12 h1a h2a
      (mem_inter.mp (mem_inter.mp hu1).2).1 (mem_inter.mp (mem_inter.mp hu2).2).1
  · exact hcontra_b5 ctx.b5a (Or.inl rfl) ca u1 u2 hu12 h1a h2a
      (mem_inter.mp (mem_inter.mp hu1).2).1 (mem_inter.mp (mem_inter.mp hu2).2).1
  · exact hcontra_b5 ctx.b5a (Or.inl rfl) cb u1 u3 hu13 h1a h3a
      (mem_inter.mp (mem_inter.mp hu1).2).2 (mem_inter.mp (mem_inter.mp hu3).2).1
  · exact hcontra_b5 ctx.b5b (Or.inr rfl) cc u2 u3 hu23 h2b h3b
      (mem_inter.mp (mem_inter.mp hu2).2).2 (mem_inter.mp (mem_inter.mp hu3).2).2
  · exact hcontra_b5 ctx.b5a (Or.inl rfl) cc u2 u3 hu23 h2a h3a
      (mem_inter.mp (mem_inter.mp hu2).2).2 (mem_inter.mp (mem_inter.mp hu3).2).2
  · exact hcontra_b5 ctx.b5b (Or.inr rfl) cb u1 u3 hu13 h1b h3b
      (mem_inter.mp (mem_inter.mp hu1).2).2 (mem_inter.mp (mem_inter.mp hu3).2).1
  · exact hcontra_b5 ctx.b5b (Or.inr rfl) ca u1 u2 hu12 h1b h2b
      (mem_inter.mp (mem_inter.mp hu1).2).1 (mem_inter.mp (mem_inter.mp hu2).2).1
  · exact hcontra_b5 ctx.b5b (Or.inr rfl) ca u1 u2 hu12 h1b h2b
      (mem_inter.mp (mem_inter.mp hu1).2).1 (mem_inter.mp (mem_inter.mp hu2).2).1


lemma mem_M5_props (ctx : Bal6Ctx) {M5 : Finset (Finset (Fin 13))} (hM5 : ctx.IsK5Matching M5)
    {e : Finset (Fin 13)} (he : e ∈ M5) :
    e ∈ ctx.L ∧ e.card = 2 ∧ e ⊆ ctx.W5 := by
  have hK := hM5.1 he
  exact ⟨(mem_filter.mp (mem_filter.mp hK).1).1, (mem_filter.mp (mem_filter.mp hK).1).2, (mem_filter.mp hK).2⟩


lemma not_subset_L3_of_mem_M5 (ctx : Bal6Ctx) {M5 : Finset (Finset (Fin 13))} (hM5 : ctx.IsK5Matching M5)
    {e b : Finset (Fin 13)} (he : e ∈ M5) (hb : b ∈ ctx.L3) {u v : Fin 13} (huv : u ≠ v)
    (hue : u ∈ e) (hve : v ∈ e) (hub : u ∈ b) (hvb : v ∈ b) : False := by
  have ⟨heL, he2, _⟩ := ctx.mem_M5_props hM5 he
  have hne : b ≠ e := fun h => by have := ctx.card3 hb; rw [h, he2] at this; omega
  have hle := ctx.hlin b (mem_filter.mp hb).1 e heL hne
  have hsub : ({u, v} : Finset (Fin 13)) ⊆ b ∩ e := fun z hz => by
    rcases mem_insert.mp hz with rfl | h
    · exact mem_inter.mpr ⟨hub, hue⟩
    · rw [mem_singleton.mp h]; exact mem_inter.mpr ⟨hvb, hve⟩
  have := (card_pair huv).symm.le.trans ((card_le_card hsub).trans hle); omega


lemma close_bal6_H1_O1 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {S : Fin 13 → Finset (Fin 5)} {c0 : Fin 5}
    (ht2_sub : tight2 ⊆ ctx.Act) (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (ht2_card : tight2.card = min 2 ctx.Act.card)
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    (hScard : ∀ v, (S v).card = ctx.need5 tight2 M5 v)
    (hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v))
    (hload3 : ∀ c : Fin 5, (univ.filter fun v => c ∈ S v).card ≤ 3)
    (hEmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S ≤ schedEnergy S')
    (hGmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S' = schedEnergy S →
      ctx.schedAux tight2 M5 S ≤ ctx.schedAux tight2 M5 S')
    (hA0_3 : (univ.filter fun v => c0 ∈ S v).card = 3)
    (hA0_weak : ∀ v, c0 ∈ S v → ctx.isWeakM5 tight2 M5 v c0)
    (hc0_only : ∀ v, c0 ∈ S v → S v = {c0})
    (hO1_in : ∀ u ∈ (univ.filter fun v => c0 ∈ S v), ∀ v ∈ (univ.filter fun v => c0 ∈ S v), u ≠ v →
      ({u, v} : Finset (Fin 13)) ∈ ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    (hO1_out : ∀ u ∈ (univ.filter fun v => c0 ∈ S v), ∀ w : Fin 13, w ∉ (univ.filter fun v => c0 ∈ S v) →
      ({u, w} : Finset (Fin 13)) ∉ ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)) :
    False := by
  set A0 := univ.filter fun v => c0 ∈ S v
  have hall3 : ∀ c : Fin 5, (univ.filter fun u => c ∈ S u).card = 3 := by
    intro c
    by_cases hcc0 : c = c0
    · exact hcc0 ▸ hA0_3
    · have hA0_no_N3 : ∀ u ∈ A0, ∀ v ∈ A0, u ≠ v → v ∉ ctx.N3 u := fun u hu v hv huv =>
        (ctx.mem_E0_imp_not_N3_and_not_M5 huv (hO1_in u hu v hv huv)).1
      have hAs_le1 : (A0 ∩ ctx.sOf c).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        by_contra hxy
        exact hA0_no_N3 x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 hxy
          (mem_filter.mpr ⟨mem_univ _, Ne.symm hxy, ctx.sOf c, ctx.hsOf_mem c,
            (mem_inter.mp hx).2, (mem_inter.mp hy).2⟩)
      have hAb_le1 : (A0 ∩ ctx.bOf c).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        by_contra hxy
        exact hA0_no_N3 x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 hxy
          (mem_filter.mpr ⟨mem_univ _, Ne.symm hxy, ctx.bOf c, ctx.hbOf_mem c,
            (mem_inter.mp hx).2, (mem_inter.mp hy).2⟩)
      have hAU_le2 : (A0 ∩ ctx.U5 c).card ≤ 2 := by
        have : A0 ∩ ctx.U5 c = (A0 ∩ ctx.sOf c) ∪ (A0 ∩ ctx.bOf c) := inter_union_distrib_left _ _ _
        rw [this]; exact (card_union_le _ _).trans (by omega)
      have hv_ex : (A0 \ ctx.U5 c).Nonempty := by
        rw [← card_pos]; have := card_sdiff_add_card_inter A0 (ctx.U5 c); omega
      obtain ⟨v, hv⟩ := hv_ex
      have hvA0 := (mem_sdiff.mp hv).1
      have hvnc := (mem_sdiff.mp hv).2
      have hs_card : ((ctx.sOf c).erase ctx.v0).card = 2 := by
        rw [card_erase_of_mem (ctx.hsOf_v0 c), ctx.card3 (ctx.hsOf_mem c)]
      have hs_inter_U0_le1 : (((ctx.sOf c).erase ctx.v0) ∩ ctx.U5 c0).card ≤ 1 := by
        have hsub : ((ctx.sOf c).erase ctx.v0) ∩ ctx.U5 c0 ⊆ ctx.sOf c ∩ ctx.bOf c0 := fun x hx => by
          have hx1 := (mem_inter.mp hx).1
          have hx2 := (mem_inter.mp hx).2
          refine mem_inter.mpr ⟨mem_of_mem_erase hx1, ?_⟩
          rcases mem_union.mp hx2 with hs0 | hb0
          · exfalso
            exact disjoint_left.mp (ctx.star_disj hcc0) hx1 (mem_erase.mpr ⟨(mem_erase.mp hx1).1, hs0⟩)
          · exact hb0
        have hne : ctx.sOf c ≠ ctx.bOf c0 := fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 c)
        exact (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem c) (ctx.hbOf_mem c0) hne)
      have hw_ex : (((ctx.sOf c).erase ctx.v0) \ ctx.U5 c0).Nonempty := by
        rw [← card_pos]; have := card_sdiff_add_card_inter ((ctx.sOf c).erase ctx.v0) (ctx.U5 c0); omega
      obtain ⟨w, hw⟩ := hw_ex
      have hws := (mem_sdiff.mp hw).1
      have hwn0 := (mem_sdiff.mp hw).2
      obtain ⟨u, hus, hun0, hunA0⟩ : ∃ u ∈ (ctx.sOf c).erase ctx.v0, u ∉ ctx.U5 c0 ∧ u ∉ A0 := by
        by_cases hwA : w ∈ A0
        · obtain ⟨u, hus, huw, huN3, _⟩ := ctx.exists_star_partner hws
          have hun0 : u ∉ ctx.U5 c0 := fun hu0 =>
            (hA0_weak w (mem_filter.mp hwA).2).2.2.1
              ⟨u, mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hus).1, hu0⟩, huN3⟩⟩
          have hunA : u ∉ A0 := fun huA => hA0_no_N3 w hwA u huA huw.symm huN3
          exact ⟨u, hus, hun0, hunA⟩
        · exact ⟨w, hws, hwn0, hwA⟩
      have hvu : v ≠ u := fun h => hunA0 (h ▸ hvA0)
      have hvn0 : v ∉ ctx.U5 c0 := (hA0_weak v (mem_filter.mp hvA0).2).1
      have hrel := ctx.not_mem_E0_imp_N3_or_M5 hvu hvn0 hun0 (hO1_out v hvA0 u hunA0)
      have huU5 : u ∈ (ctx.U5 c).erase ctx.v0 :=
        mem_erase.mpr ⟨(mem_erase.mp hus).1, mem_union_left _ (mem_of_mem_erase hus)⟩
      have hvstr := ctx.not_weak_of_hit_U5 (tight2 := tight2) huU5 hrel
      have hvc0 : c0 ∈ S v := (mem_filter.mp hvA0).2
      have hvc : c ∉ S v := by rw [hc0_only v hvc0]; simp [hcc0]
      have hvnf : c ∉ ctx.forb5 v := by simp [forb5, hvnc]
      have ⟨hge2, h2imp⟩ := ctx.rule1_move_props hScard hSdisj hEmin hGmin (Ne.symm hcc0) hA0_3 hA0_weak hvc0 hvc hvnf
      have hle3 := hload3 c
      by_contra hne3; exact hvstr (h2imp (by omega)).1
  have hsum_load : ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card = ∑ v : Fin 13, ctx.need5 tight2 M5 v := by
    have hswap : ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card = ∑ v : Fin 13, (S v).card := by
      simp only [card_filter]; rw [sum_comm]
      refine sum_congr rfl fun v _ => by rw [← card_filter]; congr 1; ext c; simp
    rw [hswap, sum_congr rfl fun v _ => hScard v]
  have h15 : ∑ v : Fin 13, ctx.need5 tight2 M5 v = 15 := by
    rw [← hsum_load, sum_congr rfl fun c _ => hall3 c]; simp
  exact ctx.q_eq_5_of_F1_contra ht2_sub hOA ht2_card hM5 hmax hScard hA0_3 hA0_weak hc0_only h15

set_option maxHeartbeats 800000 in


lemma close_bal6_H1_O2 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {S : Fin 13 → Finset (Fin 5)} {c0 : Fin 5}
    (ht2_sub : tight2 ⊆ ctx.Act) (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (ht2_card : tight2.card = min 2 ctx.Act.card)
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    (hScard : ∀ v, (S v).card = ctx.need5 tight2 M5 v)
    (hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v))
    (hload3 : ∀ c : Fin 5, (univ.filter fun v => c ∈ S v).card ≤ 3)
    (hEmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S ≤ schedEnergy S')
    (hGmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S' = schedEnergy S →
      ctx.schedAux tight2 M5 S ≤ ctx.schedAux tight2 M5 S')
    (hA0_3 : (univ.filter fun v => c0 ∈ S v).card = 3)
    (hA0_weak : ∀ v, c0 ∈ S v → ctx.isWeakM5 tight2 M5 v c0)
    (hc0_only : ∀ v, c0 ∈ S v → S v = {c0})
    (B : Finset (Fin 13)) (hB2 : B.card = 2)
    (hAB_disj : Disjoint (univ.filter fun v => c0 ∈ S v) B)
    (hO2_iff : ∀ u ∈ univ.filter fun v => c0 ∈ S v, ∀ w : Fin 13,
      ({u, w} : Finset (Fin 13)) ∈
        ((ctx.L \ M5).filter fun e => e.card = 2).filter (fun e => Disjoint e (ctx.U5 c0)) ↔ w ∈ B) :
    False := by
  set E0 := ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)
  set A0 := univ.filter fun v => c0 ∈ S v
  set W0 := univ \ ctx.U5 c0
  set R := (W0 \ A0) \ B
  have hA0_disj_U5 : Disjoint A0 (ctx.U5 c0) :=
    disjoint_left.mpr fun v hv => (hA0_weak v (mem_filter.mp hv).2).1
  have hsum_load : ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card = ∑ v : Fin 13, ctx.need5 tight2 M5 v := by
    have hswap : ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card = ∑ v : Fin 13, (S v).card := by
      simp only [card_filter]; rw [sum_comm]
      refine sum_congr rfl fun v _ => by rw [← card_filter]; congr 1; ext c; simp
    rw [hswap, sum_congr rfl fun v _ => hScard v]
  have hstrong_load3 : ∀ c : Fin 5, c ≠ c0 →
      (∃ v ∈ A0, v ∉ ctx.U5 c ∧ ¬ ctx.isWeakM5 tight2 M5 v c) →
      (univ.filter fun u => c ∈ S u).card = 3 := by
    intro c hcc0 ⟨v, hvA0, hvnc, hvstr⟩
    have hvc0 : c0 ∈ S v := (mem_filter.mp hvA0).2
    have hvc : c ∉ S v := by rw [hc0_only v hvc0]; simp [hcc0]
    have hvnf : c ∉ ctx.forb5 v := by simp [forb5, hvnc]
    have ⟨hge2, h2imp⟩ := ctx.rule1_move_props hScard hSdisj hEmin hGmin hcc0.symm hA0_3 hA0_weak hvc0 hvc hvnf
    have hle3 := hload3 c
    by_contra hne3; exact hvstr (h2imp (by omega)).1
  have hA0_sub_W0 : A0 ⊆ W0 := fun v hv => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hA0_disj_U5 hv⟩
  have hB_sub_W0 : B ⊆ W0 := fun w hw => by
    obtain ⟨u, huA0⟩ := card_pos.mp (by omega : 0 < A0.card)
    have hE0 := (hO2_iff u huA0 w).mpr hw
    exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (mem_filter.mp hE0).2 (mem_insert_of_mem (mem_singleton_self w))⟩
  have hW0_card : W0.card = 7 := by
    have h := card_sdiff_add_card_eq_card (subset_univ (ctx.U5 c0))
    rw [card_univ, Fintype.card_fin, ctx.card_U5 c0] at h
    change W0.card + 6 = 13 at h; omega
  have hR_card : R.card = 2 := by
    have h1 := card_sdiff_add_card_eq_card hA0_sub_W0
    have hB_sub : B ⊆ W0 \ A0 := fun w hw => mem_sdiff.mpr ⟨hB_sub_W0 hw, disjoint_right.mp hAB_disj hw⟩
    have h2 := card_sdiff_add_card_eq_card hB_sub
    change R.card + B.card = (W0 \ A0).card at h2; omega
  have hAR_disj : Disjoint A0 R := disjoint_left.mpr fun v hv1 hv2 => (mem_sdiff.mp (mem_sdiff.mp hv2).1).2 hv1
  have hAR_card : (A0 ∪ R).card = 5 := by rw [card_union_of_disjoint hAR_disj, hA0_3, hR_card]
  have hrel_AR : ∀ u ∈ A0, ∀ w ∈ A0 ∪ R, u ≠ w → w ∈ ctx.N3 u ∨ ({u, w} : Finset (Fin 13)) ∈ M5 := by
    intro u hu w hw huw
    have hu0 : u ∉ ctx.U5 c0 := (mem_sdiff.mp (hA0_sub_W0 hu)).2
    have hw0 : w ∉ ctx.U5 c0 := by
      rcases mem_union.mp hw with h | h
      · exact (mem_sdiff.mp (hA0_sub_W0 h)).2
      · exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1).2
    have hwnB : w ∉ B := by
      rcases mem_union.mp hw with h | h
      · exact disjoint_left.mp hAB_disj h
      · exact (mem_sdiff.mp h).2
    exact ctx.not_mem_E0_imp_N3_or_M5 huw hu0 hw0 (fun h => hwnB ((hO2_iff u hu w).mp h))
  have hN3_sub_AR : ∀ u ∈ A0, ∀ w ∈ ctx.N3 u, w ≠ ctx.v0 → w ∈ A0 ∪ R := by
    intro u hu w hw hw0
    have hwn0 : w ∉ ctx.U5 c0 := fun h =>
      (hA0_weak u (mem_filter.mp hu).2).2.2.1 ⟨w, mem_inter.mpr ⟨mem_erase.mpr ⟨hw0, h⟩, hw⟩⟩
    have huw : u ≠ w := (mem_filter.mp hw).2.1.symm
    have hwnB : w ∉ B := fun hwB =>
      (ctx.mem_E0_imp_not_N3_and_not_M5 huw ((hO2_iff u hu w).mpr hwB)).1 hw
    by_cases hwA : w ∈ A0
    · exact mem_union_left _ hwA
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hwn0⟩, hwA⟩, hwnB⟩)
  have hM5_partner_AR : ∀ u ∈ A0, ∀ e ∈ M5, u ∈ e → ∀ w ∈ e, w ≠ u → w ∈ A0 ∪ R := by
    intro u hu e heM hue w hwe hwu
    have hwn0 : w ∉ ctx.U5 c0 := fun h =>
      (hA0_weak u (mem_filter.mp hu).2).2.2.2 ⟨e, heM, hue, fun hd => disjoint_left.mp hd hwe h⟩
    have he2 := (ctx.mem_M5_props hM5 heM).2.1
    have he_eq : e = {u, w} := by
      have hsub : ({u, w} : Finset (Fin 13)) ⊆ e := fun x hx => by
        rcases mem_insert.mp hx with rfl | h
        · exact hue
        · exact mem_singleton.mp h ▸ hwe
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hwu.symm, he2])).symm
    have hwnB : w ∉ B := fun hwB =>
      (ctx.mem_E0_imp_not_N3_and_not_M5 hwu.symm ((hO2_iff u hu w).mpr hwB)).2 (he_eq ▸ heM)
    by_cases hwA : w ∈ A0
    · exact mem_union_left _ hwA
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hwn0⟩, hwA⟩, hwnB⟩)
  set T := ctx.L3.filter fun b => ctx.v0 ∉ b
  set T0 := T.filter fun b => (b ∩ A0).Nonempty
  have hT0_sub_AR : ∀ b ∈ T0, b ⊆ A0 ∪ R := fun b hb w hwb => by
    have hbT := (mem_filter.mp hb).1
    have hbL3 := (mem_filter.mp hbT).1
    have hbnv0 := (mem_filter.mp hbT).2
    obtain ⟨u, hu⟩ := (mem_filter.mp hb).2
    have hub := (mem_inter.mp hu).1
    have huA := (mem_inter.mp hu).2
    by_cases hwu : w = u
    · exact mem_union_left _ (hwu ▸ huA)
    · have hwN3 : w ∈ ctx.N3 u := mem_filter.mpr ⟨mem_univ _, hwu, b, hbL3, hub, hwb⟩
      exact hN3_sub_AR u huA w hwN3 (fun h => hbnv0 (h ▸ hwb))
  have hT0_le2 : T0.card ≤ 2 := by
    by_contra hgt
    obtain ⟨s3, hs3_sub, hs3_card⟩ := exists_subset_card_eq (by omega : 3 ≤ T0.card)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hs3_card
    have ha : a ∈ T0 := hs3_sub (by simp)
    have hb : b ∈ T0 := hs3_sub (by simp)
    have hc : c ∈ T0 := hs3_sub (by simp)
    have haL3 := (mem_filter.mp (mem_filter.mp ha).1).1
    have hbL3 := (mem_filter.mp (mem_filter.mp hb).1).1
    have hcL3 := (mem_filter.mp (mem_filter.mp hc).1).1
    have h1 := ctx.hlin3 haL3 hbL3 hab
    have h2 := ctx.hlin3 haL3 hcL3 hac
    have h3 := ctx.hlin3 hbL3 hcL3 hbc
    have hab_eq : (a ∩ b).card = 1 := by
      have hu := card_union_add_card_inter a b
      have hle := (card_le_card (union_subset (hT0_sub_AR a ha) (hT0_sub_AR b hb))).trans_eq hAR_card
      rw [ctx.card3 haL3, ctx.card3 hbL3] at hu; omega
    have huni : a ∪ b = A0 ∪ R := eq_of_subset_of_card_le
      (union_subset (hT0_sub_AR a ha) (hT0_sub_AR b hb))
      (by have hu := card_union_add_card_inter a b; rw [ctx.card3 haL3, ctx.card3 hbL3, hab_eq] at hu; omega)
    have hc_sub : c ⊆ a ∪ b := huni ▸ hT0_sub_AR c hc
    have hcs : c = (c ∩ a) ∪ (c ∩ b) := by rw [← inter_union_distrib_left, inter_eq_left.mpr hc_sub]
    have hc3 := ctx.card3 hcL3
    have := card_union_le (c ∩ a) (c ∩ b)
    rw [← hcs, inter_comm c a, inter_comm c b] at this; omega
  have hT0_deg : ∀ u ∈ A0, (T0.filter fun b => u ∈ b).card = if u ∈ ctx.Vstar then 1 else 2 := fun u hu => by
    have ⟨_, hu0, hd2, _, _⟩ := ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hu).2
    have hsp := card_filter_add_card_filter_not (s := ctx.L3.filter fun b => u ∈ b) (p := fun b => ctx.v0 ∈ b)
    have hT_eq : (ctx.L3.filter fun b => u ∈ b).filter (fun b => ctx.v0 ∉ b) = T0.filter (fun b => u ∈ b) := by
      ext b; simp only [T0, T, mem_filter]
      constructor
      · rintro ⟨⟨hbL3, hub⟩, hnv0⟩; exact ⟨⟨⟨hbL3, hnv0⟩, ⟨u, mem_inter.mpr ⟨hub, hu⟩⟩⟩, hub⟩
      · rintro ⟨⟨⟨hbL3, hnv0⟩, _⟩, hub⟩; exact ⟨⟨hbL3, hub⟩, hnv0⟩
    have hS_eq : ((ctx.L3.filter fun b => u ∈ b).filter fun b => ctx.v0 ∈ b).card =
        (univ.filter fun c : Fin 5 => u ∈ ctx.sOf c).card := by
      have hbi : (ctx.L3.filter fun b => u ∈ b).filter (fun b => ctx.v0 ∈ b) =
          (univ.filter fun c : Fin 5 => u ∈ ctx.sOf c).image ctx.sOf := by
        ext b; simp only [mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨hbL3, hub⟩, hv0b⟩
          have : b ∈ ctx.L3.filter fun b => ctx.v0 ∈ b := mem_filter.mpr ⟨mem_filter.mpr hbL3, hv0b⟩
          rw [ctx.star_filter_eq] at this
          obtain ⟨c, _, rfl⟩ := mem_image.mp this
          exact ⟨c, hub, rfl⟩
        · rintro ⟨c, huc, rfl⟩; exact ⟨⟨mem_filter.mp (ctx.hsOf_mem c), huc⟩, ctx.hsOf_v0 c⟩
      rw [hbi, card_image_of_injective _ ctx.sOf_inj]
    rw [hT_eq, hS_eq] at hsp
    have hsf := ctx.star_filter_card_eq hu0
    change _ = ctx.d3 u at hsp
    by_cases hV : u ∈ ctx.Vstar
    · rw [if_pos hV]; rw [if_pos hV] at hsf; omega
    · rw [if_neg hV]; rw [if_neg hV] at hsf; omega
  have hT0_eq2 : T0.card = 2 := by
    have hpos : 1 ≤ T0.card := by
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < A0.card)
      have hd := hT0_deg u hu
      have : 1 ≤ (T0.filter fun b => u ∈ b).card := by split_ifs at hd <;> omega
      exact this.trans (card_filter_le _ _)
    by_contra hne2
    obtain ⟨t1, ht1_eq⟩ := card_eq_one.mp (by omega : T0.card = 1)
    have ht1_mem : t1 ∈ T0 := ht1_eq ▸ mem_singleton_self t1
    have ht1L3 := (mem_filter.mp (mem_filter.mp ht1_mem).1).1
    have hA0_sub_t1 : A0 ⊆ t1 := fun u hu => by
      have hd := hT0_deg u hu
      obtain ⟨b, hb⟩ := card_pos.mp (by split_ifs at hd <;> omega : 0 < (T0.filter fun b => u ∈ b).card)
      exact (mem_singleton.mp (ht1_eq ▸ (mem_filter.mp hb).1)) ▸ (mem_filter.mp hb).2
    have ht1_eq_A0 : t1 = A0 := (eq_of_subset_of_card_le hA0_sub_t1 (by rw [ctx.card3 ht1L3, hA0_3])).symm
    have hA0_sub_V : A0 ⊆ ctx.Vstar := fun u hu => by
      have hd := hT0_deg u hu
      have hle1 : (T0.filter fun b => u ∈ b).card ≤ 1 := (card_filter_le _ _).trans (by omega)
      by_contra h; rw [if_neg h] at hd; omega
    have hpartner : ∀ u ∈ A0, ∃ r ∈ R, ({u, r} : Finset (Fin 13)) ∈ M5 := fun u hu => by
      have huM := ((ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hu).2).2.2.2.1
        (hA0_sub_V hu)).1
      obtain ⟨e, heM, hue⟩ := mem_biUnion.mp (mem_inter.mp huM).2
      change u ∈ e at hue
      have he2 := (ctx.mem_M5_props hM5 heM).2.1
      obtain ⟨r, hr_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hue, he2] : (e.erase u).card = 1)
      have hrm := hr_eq ▸ mem_singleton_self r
      have hru : r ≠ u := (mem_erase.mp hrm).1
      have hre : r ∈ e := mem_of_mem_erase hrm
      have hrAR := hM5_partner_AR u hu e heM hue r hre hru
      have he_pair : e = {u, r} := (eq_of_subset_of_card_le
        (fun x hx => by rcases mem_insert.mp hx with rfl | h; exact hue; exact mem_singleton.mp h ▸ hre)
        (by rw [card_pair hru.symm, he2])).symm
      have hrnA : r ∉ A0 := fun hrA =>
        ctx.not_subset_L3_of_mem_M5 hM5 heM ht1L3 hru.symm hue hre (ht1_eq_A0.symm ▸ hu) (ht1_eq_A0.symm ▸ hrA)
      exact ⟨r, (mem_union.mp hrAR).resolve_left hrnA, he_pair ▸ heM⟩
    let f : Fin 13 → Fin 13 := fun u => if h : u ∈ A0 then (hpartner u h).choose else u
    have hf_mem : ∀ u ∈ A0, f u ∈ R := fun u hu => by dsimp only [f]; rw [dif_pos hu]; exact (hpartner u hu).choose_spec.1
    have hf_inj : Set.InjOn f A0 := fun u hu v hv heq => by
      by_contra huv
      have hu' : u ∈ A0 := hu; have hv' : v ∈ A0 := hv
      have h1 : ({u, f u} : Finset (Fin 13)) ∈ M5 := by dsimp only [f]; rw [dif_pos hu']; exact (hpartner u hu').choose_spec.2
      have h2 : ({v, f v} : Finset (Fin 13)) ∈ M5 := by dsimp only [f]; rw [dif_pos hv']; exact (hpartner v hv').choose_spec.2
      have hne : ({u, f u} : Finset (Fin 13)) ≠ {v, f v} := fun h => by
        have : u ∈ ({v, f v} : Finset (Fin 13)) := h ▸ mem_insert_self _ _
        rcases mem_insert.mp this with rfl | huf
        · exact huv rfl
        · exact disjoint_left.mp hAR_disj hu' (mem_singleton.mp huf ▸ hf_mem v hv')
      have hdisj := hM5.2 _ h1 _ h2 hne
      have hmem2 : f u ∈ ({v, f v} : Finset (Fin 13)) := by rw [heq]; simp
      exact disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self (f u))) hmem2
    have hle := card_le_card_of_injOn f hf_mem hf_inj; omega
  obtain ⟨t1, t2, ht12, hT0_pair⟩ := card_eq_two.mp hT0_eq2
  have ht1_T0 : t1 ∈ T0 := hT0_pair ▸ by simp
  have ht2_T0 : t2 ∈ T0 := hT0_pair ▸ by simp
  have ht1L3 := (mem_filter.mp (mem_filter.mp ht1_T0).1).1
  have ht2L3 := (mem_filter.mp (mem_filter.mp ht2_T0).1).1
  have ht12_inter1 : (t1 ∩ t2).card = 1 := by
    have h1 := ctx.hlin3 ht1L3 ht2L3 ht12
    have hu := card_union_add_card_inter t1 t2
    have hle := (card_le_card (union_subset (hT0_sub_AR t1 ht1_T0) (hT0_sub_AR t2 ht2_T0))).trans_eq hAR_card
    rw [ctx.card3 ht1L3, ctx.card3 ht2L3] at hu; omega
  have ht12_union : t1 ∪ t2 = A0 ∪ R := eq_of_subset_of_card_le
    (union_subset (hT0_sub_AR t1 ht1_T0) (hT0_sub_AR t2 ht2_T0))
    (by have hu := card_union_add_card_inter t1 t2; rw [ctx.card3 ht1L3, ctx.card3 ht2L3, ht12_inter1] at hu; omega)
  have hA0O_sub_inter : A0 ∩ ctx.Out ⊆ t1 ∩ t2 := fun o ho => by
    have hoA := (mem_inter.mp ho).1
    have hoV : o ∉ ctx.Vstar := (mem_sdiff.mp (mem_inter.mp ho).2).2
    have hd := hT0_deg o hoA; rw [if_neg hoV] at hd
    have hfeq : T0.filter (fun b => o ∈ b) = T0 := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have ht1m : t1 ∈ T0.filter (fun b => o ∈ b) := hfeq.symm ▸ ht1_T0
    have ht2m : t2 ∈ T0.filter (fun b => o ∈ b) := hfeq.symm ▸ ht2_T0
    exact mem_inter.mpr ⟨(mem_filter.mp ht1m).2, (mem_filter.mp ht2m).2⟩
  have hA0O_le1 : (A0 ∩ ctx.Out).card ≤ 1 := (card_le_card hA0O_sub_inter).trans_eq ht12_inter1
  have hA0V_ge2 : 2 ≤ (A0 ∩ ctx.Vstar).card := by
    have hsp : A0 = (A0 ∩ ctx.Vstar) ∪ (A0 ∩ ctx.Out) := by
      ext v; simp only [mem_union, mem_inter]
      constructor
      · intro hv
        have hv0 := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hv).2).2.1
        by_cases hV : v ∈ ctx.Vstar
        · exact Or.inl ⟨hv, hV⟩
        · exact Or.inr ⟨hv, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj : Disjoint (A0 ∩ ctx.Vstar) (A0 ∩ ctx.Out) :=
      disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have := card_union_of_disjoint hdisj
    rw [← hsp, hA0_3] at this; omega
  have hb5_notMem_T0 : ∀ b5 : Finset (Fin 13), b5 ∈ T0 → b5 ⊆ ctx.Ulast → False := by
    intro b5 hb5T0 hb5U
    have hb5_disj_AV : Disjoint b5 (A0 ∩ ctx.Vstar) := disjoint_left.mpr fun v hvb hvAV =>
      ((ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only
        (mem_filter.mp (mem_inter.mp hvAV).1).2).2.2.2.1 (mem_inter.mp hvAV).2).2.2 (hb5U hvb)
    have hb5_sub : b5 ⊆ (A0 ∩ ctx.Out) ∪ R := fun v hvb => by
      rcases mem_union.mp (hT0_sub_AR b5 hb5T0 hvb) with hvA | hvR
      · have hv0 := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hvA).2).2.1
        by_cases hV : v ∈ ctx.Vstar
        · exact absurd (mem_inter.mpr ⟨hvA, hV⟩) (disjoint_left.mp hb5_disj_AV hvb)
        · exact mem_union_left _ (mem_inter.mpr ⟨hvA, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩⟩)
      · exact mem_union_right _ hvR
    have hb5L3 := (mem_filter.mp (mem_filter.mp hb5T0).1).1
    have hcard_OR : ((A0 ∩ ctx.Out) ∪ R).card ≤ 3 := (card_union_le _ _).trans (by omega)
    have hb5_eq : b5 = (A0 ∩ ctx.Out) ∪ R := eq_of_subset_of_card_le hb5_sub (by rw [ctx.card3 hb5L3]; omega)
    have hR_sub_U : R ⊆ ctx.Ulast := (hb5_eq ▸ subset_union_right).trans hb5U
    obtain ⟨t', ht'T0, ht'ne⟩ : ∃ t' ∈ T0, t' ≠ b5 := by
      rcases mem_insert.mp (hT0_pair ▸ hb5T0) with rfl | h
      · exact ⟨t2, ht2_T0, ht12.symm⟩
      · exact ⟨t1, ht1_T0, mem_singleton.mp h ▸ ht12⟩
    have ht'L3 := (mem_filter.mp (mem_filter.mp ht'T0).1).1
    have hA0_sub_t' : A0 ⊆ t' := fun v hvA => by
      by_cases hV : v ∈ ctx.Vstar
      · have hv_u : v ∈ t1 ∪ t2 := ht12_union.symm ▸ mem_union_left _ hvA
        have hvn : v ∉ b5 := disjoint_right.mp hb5_disj_AV (mem_inter.mpr ⟨hvA, hV⟩)
        have hT0_eq' : ({b5, t'} : Finset (Finset (Fin 13))) = {t1, t2} :=
          eq_of_subset_of_card_le (fun z hz => by
            rcases mem_insert.mp hz with rfl | h
            · exact hT0_pair ▸ hb5T0
            · exact mem_singleton.mp h ▸ (hT0_pair ▸ ht'T0))
            (by rw [card_pair ht12, card_pair ht'ne.symm])
        have : v ∈ b5 ∪ t' := by
          rcases mem_union.mp hv_u with h1 | h2
          · have : t1 ∈ ({b5, t'} : Finset (Finset (Fin 13))) := hT0_eq'.symm ▸ by simp
            rcases mem_insert.mp this with rfl | h; exact mem_union_left _ h1
            exact mem_singleton.mp h ▸ mem_union_right _ h1
          · have : t2 ∈ ({b5, t'} : Finset (Finset (Fin 13))) := hT0_eq'.symm ▸ by simp
            rcases mem_insert.mp this with rfl | h; exact mem_union_left _ h2
            exact mem_singleton.mp h ▸ mem_union_right _ h2
        exact (mem_union.mp this).resolve_left hvn
      · have hv0 := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hvA).2).2.1
        have hvO : v ∈ A0 ∩ ctx.Out := mem_inter.mpr ⟨hvA, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩⟩
        have hv_inter := hA0O_sub_inter hvO
        rcases mem_insert.mp (hT0_pair ▸ ht'T0) with rfl | h
        · exact (mem_inter.mp hv_inter).1
        · exact (mem_singleton.mp h) ▸ (mem_inter.mp hv_inter).2
    have ht'_eq_A0 : t' = A0 := (eq_of_subset_of_card_le hA0_sub_t' (by rw [ctx.card3 ht'L3, hA0_3])).symm
    obtain ⟨v, hvAV⟩ := card_pos.mp (by omega : 0 < (A0 ∩ ctx.Vstar).card)
    have hvA := (mem_inter.mp hvAV).1
    have hvM := ((ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hvA).2).2.2.2.1
      (mem_inter.mp hvAV).2).1
    obtain ⟨e, heM, hve⟩ := mem_biUnion.mp (mem_inter.mp hvM).2
    change v ∈ e at hve
    have ⟨_, he2, heW5⟩ := ctx.mem_M5_props hM5 heM
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hve, he2] : (e.erase v).card = 1)
    have hwm := hw_eq ▸ mem_singleton_self w
    have hwv : w ≠ v := (mem_erase.mp hwm).1
    have hwe : w ∈ e := mem_of_mem_erase hwm
    rcases mem_union.mp (hM5_partner_AR v hvA e heM hve w hwe hwv) with hwA | hwR
    · exact ctx.not_subset_L3_of_mem_M5 hM5 heM ht'L3 hwv.symm hve hwe (ht'_eq_A0.symm ▸ hvA) (ht'_eq_A0.symm ▸ hwA)
    · exact (mem_sdiff.mp (heW5 hwe)).2 (hR_sub_U hwR)
  have hb5a_nT0 : ctx.b5a ∉ T0 := fun h => hb5_notMem_T0 ctx.b5a h subset_union_left
  have hb5b_nT0 : ctx.b5b ∉ T0 := fun h => hb5_notMem_T0 ctx.b5b h subset_union_right
  set C0 := univ.filter fun c : Fin 5 => ctx.bOf c ∈ T0
  have hT0_eq_img : T0 = C0.image ctx.bOf := by
    ext b; simp only [C0, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hb
      have hbL3 := (mem_filter.mp (mem_filter.mp hb).1).1
      have hbnv0 := (mem_filter.mp (mem_filter.mp hb).1).2
      rcases ctx.hL3_eq b hbL3 with ⟨c, rfl | rfl⟩ | rfl | rfl
      · exact absurd (ctx.hsOf_v0 c) hbnv0
      · exact ⟨c, hb, rfl⟩
      · exact absurd hb hb5a_nT0
      · exact absurd hb hb5b_nT0
    · rintro ⟨c, hc, rfl⟩; exact hc
  have hC0_card : C0.card = 2 := by
    have := hT0_eq2; rw [hT0_eq_img, card_image_of_injective _ ctx.bOf_inj] at this; exact this
  have hc0_nC0 : c0 ∉ C0 := fun h => by
    obtain ⟨v, hv⟩ := (mem_filter.mp (mem_filter.mp h).2).2
    exact disjoint_left.mp hA0_disj_U5 (mem_inter.mp hv).2 (mem_union_right _ (mem_inter.mp hv).1)
  obtain ⟨c1, c2, hc12, hC0_eq⟩ := card_eq_two.mp hC0_card
  have hc1_C0 : c1 ∈ C0 := hC0_eq ▸ by simp
  have hc2_C0 : c2 ∈ C0 := hC0_eq ▸ by simp
  have hb12_union : ctx.bOf c1 ∪ ctx.bOf c2 = A0 ∪ R := by
    have hset : ({ctx.bOf c1, ctx.bOf c2} : Finset (Finset (Fin 13))) = {t1, t2} := by
      rw [← hT0_pair, hT0_eq_img, hC0_eq]; simp
    have h1 : ctx.bOf c1 ∈ ({t1, t2} : Finset (Finset (Fin 13))) := hset ▸ by simp
    have h2 : ctx.bOf c2 ∈ ({t1, t2} : Finset (Finset (Fin 13))) := hset ▸ by simp
    have hne : ctx.bOf c1 ≠ ctx.bOf c2 := fun h => hc12 (ctx.bOf_inj h)
    rcases mem_insert.mp h1 with h1a | h1b <;> rcases mem_insert.mp h2 with h2a | h2b
    · exact absurd (h1a.trans h2a.symm) hne
    · rw [h1a, mem_singleton.mp h2b]; exact ht12_union
    · rw [mem_singleton.mp h1b, h2a, union_comm]; exact ht12_union
    · exact absurd ((mem_singleton.mp h1b).trans (mem_singleton.mp h2b).symm) hne
  have hsOf_disj_A0_of_C0 : ∀ c ∈ C0, Disjoint (ctx.sOf c) A0 := by
    intro c hc
    refine disjoint_left.mpr fun v hvs hvA => ?_
    have hv0 := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hvA).2).2.1
    obtain ⟨u, hus, huv, huN3, _⟩ := ctx.exists_star_partner (mem_erase.mpr ⟨hv0, hvs⟩)
    have huAR : u ∈ A0 ∪ R := hN3_sub_AR v hvA u huN3 (mem_erase.mp hus).1
    obtain ⟨c', _, hcb_uni⟩ : ∃ c' : Fin 5, c' ≠ c ∧ ctx.bOf c ∪ ctx.bOf c' = A0 ∪ R := by
      rcases mem_insert.mp (hC0_eq ▸ hc) with rfl | h
      · exact ⟨c2, hc12.symm, hb12_union⟩
      · rw [mem_singleton.mp h]; exact ⟨c1, hc12, by rw [union_comm]; exact hb12_union⟩
    have hvn : v ∉ ctx.bOf c := disjoint_left.mp (ctx.disj_sOf_bOf c) hvs
    have hv_in' : v ∈ ctx.bOf c' := (mem_union.mp (hcb_uni.symm ▸ mem_union_left _ hvA)).resolve_left hvn
    have hun : u ∉ ctx.bOf c := disjoint_left.mp (ctx.disj_sOf_bOf c) (mem_of_mem_erase hus)
    have hu_in' : u ∈ ctx.bOf c' := (mem_union.mp (hcb_uni.symm ▸ huAR)).resolve_left hun
    have hne : ctx.sOf c ≠ ctx.bOf c' := fun h => ctx.hbOf_nv0 c' (h ▸ ctx.hsOf_v0 c)
    have hle := ctx.hlin3 (ctx.hsOf_mem c) (ctx.hbOf_mem c') hne
    have hsub : ({v, u} : Finset (Fin 13)) ⊆ ctx.sOf c ∩ ctx.bOf c' := fun z hz => by
      rcases mem_insert.mp hz with rfl | h
      · exact mem_inter.mpr ⟨hvs, hv_in'⟩
      · rw [mem_singleton.mp h]; exact mem_inter.mpr ⟨mem_of_mem_erase hus, hu_in'⟩
    have := (card_pair huv.symm).symm.le.trans ((card_le_card hsub).trans hle); omega
  have hEU0B_le2 : ∑ v ∈ ((ctx.U5 c0).erase ctx.v0) ∪ B, (ctx.d3 v - 3) ≤ 2 := by
    refine ctx.O2_EU0B_le2 hC0_card ?_ ?_
    · intro h; rcases mem_union.mp h with h1 | h2
      · exact (mem_erase.mp h1).1 rfl
      · exact (mem_sdiff.mp (hB_sub_W0 h2)).2 (ctx.v0_mem_U5 c0)
    · intro v hv c hc hvb
      have hvAR := hT0_sub_AR (ctx.bOf c) (mem_filter.mp hc).2 hvb
      rcases mem_union.mp hv with hvU | hvB
      · rcases mem_union.mp hvAR with hvA | hvR
        · exact (mem_sdiff.mp (hA0_sub_W0 hvA)).2 (mem_of_mem_erase hvU)
        · exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hvR).1).1).2 (mem_of_mem_erase hvU)
      · rcases mem_union.mp hvAR with hvA | hvR
        · exact disjoint_left.mp hAB_disj hvA hvB
        · exact (mem_sdiff.mp hvR).2 hvB
  have hclose_of_12_and_R3 : 12 ≤ ∑ v : Fin 13, ctx.need5 tight2 M5 v →
      (∀ r ∈ R, ctx.d3 r ≤ 3) → False := by
    intro h12 hR3
    have hE_le2 : ∑ v ∈ (univ.erase ctx.v0).filter (fun v => 4 ≤ ctx.d3 v), (ctx.d3 v - 3) ≤ 2 := by
      have hsub : (univ.erase ctx.v0).filter (fun v => 4 ≤ ctx.d3 v) ⊆ ((ctx.U5 c0).erase ctx.v0) ∪ B := by
        intro v hv
        have hv0 := (mem_erase.mp (mem_filter.mp hv).1).1
        have hd4 := (mem_filter.mp hv).2
        by_cases hU0 : v ∈ ctx.U5 c0
        · exact mem_union_left _ (mem_erase.mpr ⟨hv0, hU0⟩)
        · by_cases hA : v ∈ A0
          · have hdeq := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hA).2).2.2.1
            omega
          · by_cases hB : v ∈ B
            · exact mem_union_right _ hB
            · exfalso
              have := hR3 v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hU0⟩, hA⟩, hB⟩); omega
      exact (sum_le_sum_of_subset hsub).trans hEU0B_le2
    have hraw_le14 : ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) ≤ 14 := by
      have := ctx.sum_need_raw_eq_10_add_2E; omega
    have ht2_eq2 : tight2.card = 2 := by
      have h3 : 3 ≤ ctx.Act.card := hA0_3 ▸ card_le_card (fun v hv =>
        (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hv).2).1)
      rw [ht2_card, min_eq_left (by omega)]
    have hAM_ge2 : 2 ≤ (ctx.A5 ∩ M5.biUnion id).card := hA0V_ge2.trans (card_le_card fun v hv =>
      ((ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only
        (mem_filter.mp (mem_inter.mp hv).1).2).2.2.2.1 (mem_inter.mp hv).2).1)
    have hlb := ctx.sum_need5_le_raw_minus ht2_sub hM5; omega
  have hO2_weak_or : ∀ c : Fin 5, c ≠ c0 → (univ.filter fun u => c ∈ S u).card < 3 →
      A0 ⊆ ctx.U5 c ∨ Disjoint (ctx.U5 c) (A0 ∪ R) := by
    intro c hcc0 hlt3
    by_contra hnot; push Not at hnot
    obtain ⟨hnsub, hndisj⟩ := hnot
    rw [not_subset] at hnsub; obtain ⟨v, hvA0, hvnc⟩ := hnsub
    rw [not_disjoint_iff] at hndisj; obtain ⟨w, hwUc, hwAR⟩ := hndisj
    have hvw : v ≠ w := fun h => hvnc (h ▸ hwUc)
    have hw0 : w ≠ ctx.v0 := fun h => by
      rcases mem_union.mp hwAR with hA | hR
      · exact (mem_sdiff.mp (hA0_sub_W0 hA)).2 (h ▸ ctx.v0_mem_U5 c0)
      · exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hR).1).1).2 (h ▸ ctx.v0_mem_U5 c0)
    have h3 := hstrong_load3 c hcc0 ⟨v, hvA0, hvnc,
      ctx.not_weak_of_hit_U5 (mem_erase.mpr ⟨hw0, hwUc⟩) (hrel_AR v hvA0 w hwAR hvw)⟩
    omega
  by_cases h5a : ∃ c4 : Fin 5, c4 ≠ c0 ∧ A0 ⊆ ctx.U5 c4
  · obtain ⟨c4, hc40, hA0_sub_c4⟩ := h5a
    have hA0_eq_bOf4 : A0 = ctx.bOf c4 := by
      by_contra hne
      have hAs_pos : (A0 ∩ ctx.sOf c4).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        have hsub : A0 ⊆ ctx.bOf c4 := fun v hv => (mem_union.mp (hA0_sub_c4 hv)).resolve_left
          (fun hs => by have : v ∈ A0 ∩ ctx.sOf c4 := mem_inter.mpr ⟨hv, hs⟩; rw [hemp] at this; exact notMem_empty _ this)
        exact hne (eq_of_subset_of_card_le hsub (by rw [ctx.card3 (ctx.hbOf_mem c4), hA0_3]))
      have hb4_nT0 : ctx.bOf c4 ∉ T0 := fun h => by
        obtain ⟨v, hv⟩ := hAs_pos
        exact disjoint_left.mp (hsOf_disj_A0_of_C0 c4 (mem_filter.mpr ⟨mem_univ _, h⟩))
          (mem_inter.mp hv).2 (mem_inter.mp hv).1
      have hsub : A0 ⊆ (ctx.sOf c4).erase ctx.v0 := fun v hv => by
        have hv0 := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hv).2).2.1
        refine mem_erase.mpr ⟨hv0, (mem_union.mp (hA0_sub_c4 hv)).resolve_right fun hb => ?_⟩
        exact hb4_nT0 (mem_filter.mpr ⟨mem_filter.mpr ⟨ctx.hbOf_mem c4, ctx.hbOf_nv0 c4⟩,
          ⟨v, mem_inter.mpr ⟨hb, hv⟩⟩⟩)
      have hle2 : A0.card ≤ 2 := (card_le_card hsub).trans (by
        rw [card_erase_of_mem (ctx.hsOf_v0 c4), ctx.card3 (ctx.hsOf_mem c4)])
      omega
    have hc4_C0 : c4 ∈ C0 := mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨mem_filter.mpr ⟨ctx.hbOf_mem c4, ctx.hbOf_nv0 c4⟩, by
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A0.card)
        exact ⟨v, mem_inter.mpr ⟨hA0_eq_bOf4 ▸ hv, hv⟩⟩⟩⟩
    obtain ⟨c5, hc54, hC0_45⟩ : ∃ c5 : Fin 5, c5 ≠ c4 ∧ C0 = {c4, c5} := by
      rcases mem_insert.mp (hC0_eq ▸ hc4_C0) with rfl | h
      · exact ⟨c2, hc12.symm, hC0_eq⟩
      · rw [mem_singleton.mp h]; exact ⟨c1, hc12, by rw [hC0_eq, pair_comm]⟩
    have hc5_C0 : c5 ∈ C0 := hC0_45 ▸ by simp
    have hc50 : c5 ≠ c0 := fun h => hc0_nC0 (h ▸ hc5_C0)
    have hAV_star_in_R : ∀ v ∈ A0 ∩ ctx.Vstar, ∃ c : Fin 5, c ∉ ({c0, c4, c5} : Finset (Fin 5)) ∧
        v ∈ ctx.sOf c ∧ ∃ r ∈ R, r ∈ ctx.sOf c := by
      intro v hv
      have hvA := (mem_inter.mp hv).1
      obtain ⟨c, _, hvs⟩ := mem_biUnion.mp (mem_inter.mp hv).2
      have hc_ne0 : c ≠ c0 := fun h => disjoint_left.mp hA0_disj_U5 hvA (mem_union_left _ (h ▸ mem_of_mem_erase hvs))
      have hc_ne4 : c ≠ c4 := fun h => disjoint_left.mp (hsOf_disj_A0_of_C0 c4 hc4_C0) (h ▸ mem_of_mem_erase hvs) hvA
      have hc_ne5 : c ≠ c5 := fun h => disjoint_left.mp (hsOf_disj_A0_of_C0 c5 hc5_C0) (h ▸ mem_of_mem_erase hvs) hvA
      obtain ⟨r, hrs, hrv, hrN3, _⟩ := ctx.exists_star_partner hvs
      have hrAR := hN3_sub_AR v hvA r hrN3 (mem_erase.mp hrs).1
      have hrnA : r ∉ A0 := fun hrA => by
        have hne : ctx.sOf c ≠ ctx.bOf c4 := fun h => ctx.hbOf_nv0 c4 (h ▸ ctx.hsOf_v0 c)
        have hle := ctx.hlin3 (ctx.hsOf_mem c) (ctx.hbOf_mem c4) hne
        have hsub : ({v, r} : Finset (Fin 13)) ⊆ ctx.sOf c ∩ ctx.bOf c4 := fun z hz => by
          rcases mem_insert.mp hz with rfl | h
          · exact mem_inter.mpr ⟨mem_of_mem_erase hvs, hA0_eq_bOf4 ▸ hvA⟩
          · rw [mem_singleton.mp h]; exact mem_inter.mpr ⟨mem_of_mem_erase hrs, hA0_eq_bOf4 ▸ hrA⟩
        have := (card_pair hrv.symm).symm.le.trans ((card_le_card hsub).trans hle); omega
      exact ⟨c, by simp [hc_ne0, hc_ne4, hc_ne5], mem_of_mem_erase hvs, r, (mem_union.mp hrAR).resolve_left hrnA, mem_of_mem_erase hrs⟩
    obtain ⟨s2, hs2_sub, hs2_card⟩ := exists_subset_card_eq hA0V_ge2
    obtain ⟨v1, v2, hv12, rfl⟩ := card_eq_two.mp hs2_card
    have hv1 : v1 ∈ A0 ∩ ctx.Vstar := hs2_sub (by simp)
    have hv2 : v2 ∈ A0 ∩ ctx.Vstar := hs2_sub (by simp)
    obtain ⟨k1, hk1_out, hv1_s1, r1, hr1R, hr1_s1⟩ := hAV_star_in_R v1 hv1
    obtain ⟨k2, hk2_out, hv2_s2, r2, hr2R, hr2_s2⟩ := hAV_star_in_R v2 hv2
    have hk12 : k1 ≠ k2 := fun h => by
      have hne : ctx.sOf k1 ≠ ctx.bOf c4 := fun h' => ctx.hbOf_nv0 c4 (h' ▸ ctx.hsOf_v0 k1)
      have hle := ctx.hlin3 (ctx.hsOf_mem k1) (ctx.hbOf_mem c4) hne
      have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ ctx.sOf k1 ∩ ctx.bOf c4 := fun z hz => by
        rcases mem_insert.mp hz with rfl | h'
        · exact mem_inter.mpr ⟨hv1_s1, hA0_eq_bOf4 ▸ (mem_inter.mp hv1).1⟩
        · rw [mem_singleton.mp h']; exact mem_inter.mpr ⟨h ▸ hv2_s2, hA0_eq_bOf4 ▸ (mem_inter.mp hv2).1⟩
      have := (card_pair hv12).symm.le.trans ((card_le_card hsub).trans hle); omega
    have hr12 : r1 ≠ r2 := fun h => by
      have hr1_0 : r1 ≠ ctx.v0 := fun h0 => (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hr1R).1).1).2 (h0 ▸ ctx.v0_mem_U5 c0)
      exact disjoint_left.mp (ctx.star_disj hk12) (mem_erase.mpr ⟨hr1_0, hr1_s1⟩) (mem_erase.mpr ⟨hr1_0, h ▸ hr2_s2⟩)
    have hR_pair : R = {r1, r2} := (eq_of_subset_of_card_le
      (fun z hz => by rcases mem_insert.mp hz with rfl | h; exact hr1R; exact mem_singleton.mp h ▸ hr2R)
      (by rw [card_pair hr12, hR_card])).symm
    have hload_eq3_not4 : ∀ c : Fin 5, c ≠ c4 → (univ.filter fun u => c ∈ S u).card = 3 := by
      intro c hc4'
      by_cases hc0' : c = c0
      · exact hc0' ▸ hA0_3
      · by_contra hne3
        have hlt3 : (univ.filter fun u => c ∈ S u).card < 3 := by have := hload3 c; omega
        rcases hO2_weak_or c hc0' hlt3 with hsub | hdisj
        · have h1 : (A0 ∩ ctx.sOf c).card ≤ 1 := by
            rw [hA0_eq_bOf4, inter_comm]
            exact ctx.hlin3 (ctx.hsOf_mem c) (ctx.hbOf_mem c4) (fun h => ctx.hbOf_nv0 c4 (h ▸ ctx.hsOf_v0 c))
          have h2 : (A0 ∩ ctx.bOf c).card ≤ 1 := by
            rw [hA0_eq_bOf4]
            exact ctx.hlin3 (ctx.hbOf_mem c4) (ctx.hbOf_mem c) (fun h => hc4' (ctx.bOf_inj h).symm)
          have h3 : A0.card ≤ (A0 ∩ ctx.sOf c).card + (A0 ∩ ctx.bOf c).card := by
            have heq : A0 = (A0 ∩ ctx.sOf c) ∪ (A0 ∩ ctx.bOf c) := by
              rw [← inter_union_distrib_left]; exact (inter_eq_left.mpr hsub).symm
            calc A0.card = ((A0 ∩ ctx.sOf c) ∪ (A0 ∩ ctx.bOf c)).card := congrArg Finset.card heq
              _ ≤ (A0 ∩ ctx.sOf c).card + (A0 ∩ ctx.bOf c).card := card_union_le _ _
          omega
        · have hk1_ne : k1 ≠ c0 ∧ k1 ≠ c4 ∧ k1 ≠ c5 := by
            simp only [mem_insert, mem_singleton, not_or] at hk1_out; exact hk1_out
          have hk2_ne : k2 ≠ c0 ∧ k2 ≠ c4 ∧ k2 ≠ c5 := by
            simp only [mem_insert, mem_singleton, not_or] at hk2_out; exact hk2_out
          have hfin5 : ({c0, c4, c5, k1, k2} : Finset (Fin 5)) = univ :=
            eq_of_subset_of_card_le (subset_univ _) (by
              rw [card_univ, Fintype.card_fin,
                card_insert_of_notMem (by simp [hc40.symm, hc50.symm, hk1_ne.1.symm, hk2_ne.1.symm]),
                card_insert_of_notMem (by simp [hc54.symm, hk1_ne.2.1.symm, hk2_ne.2.1.symm]),
                card_insert_of_notMem (by simp [hk1_ne.2.2.symm, hk2_ne.2.2.symm]),
                card_pair hk12])
          have hc_mem : c ∈ ({c0, c4, c5, k1, k2} : Finset (Fin 5)) := hfin5.symm ▸ mem_univ c
          simp only [mem_insert, mem_singleton, hc0', hc4', false_or] at hc_mem
          rcases hc_mem with rfl | rfl | rfl
          · obtain ⟨z, hz⟩ := (mem_filter.mp (mem_filter.mp hc5_C0).2).2
            exact disjoint_left.mp hdisj (mem_union_right _ (mem_inter.mp hz).1) (mem_union_left _ (mem_inter.mp hz).2)
          · exact disjoint_left.mp hdisj (mem_union_left _ hr1_s1) (mem_union_right _ hr1R)
          · exact disjoint_left.mp hdisj (mem_union_left _ hr2_s2) (mem_union_right _ hr2R)
    have h12 : 12 ≤ ∑ v : Fin 13, ctx.need5 tight2 M5 v := by
      rw [← hsum_load]
      have hsp := add_sum_erase (univ : Finset (Fin 5)) (fun c => (univ.filter fun v => c ∈ S v).card) (mem_univ c4)
      have h4 : ∑ c ∈ (univ : Finset (Fin 5)).erase c4, (univ.filter fun v => c ∈ S v).card = 12 := by
        rw [sum_congr rfl fun c hc => hload_eq3_not4 c (mem_erase.mp hc).1,
          sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    have hr2_M : r2 ∈ M5.biUnion id := by
      have hv1M := ((ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp (mem_inter.mp hv1).1).2).2.2.2.1
        (mem_inter.mp hv1).2).1
      obtain ⟨e, heM, hve⟩ := mem_biUnion.mp (mem_inter.mp hv1M).2
      change v1 ∈ e at hve
      have he2 := (ctx.mem_M5_props hM5 heM).2.1
      obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hve, he2] : (e.erase v1).card = 1)
      have hwm := hw_eq ▸ mem_singleton_self w
      have hwv : w ≠ v1 := (mem_erase.mp hwm).1
      have hwe : w ∈ e := mem_of_mem_erase hwm
      have hwnA : w ∉ A0 := fun hwA =>
        ctx.not_subset_L3_of_mem_M5 hM5 heM (ctx.hbOf_mem c4) hwv.symm hve hwe
          (hA0_eq_bOf4 ▸ (mem_inter.mp hv1).1) (hA0_eq_bOf4 ▸ hwA)
      have hwR : w ∈ R := (mem_union.mp (hM5_partner_AR v1 (mem_inter.mp hv1).1 e heM hve w hwe hwv)).resolve_left hwnA
      rw [hR_pair] at hwR
      rcases mem_insert.mp hwR with rfl | h
      · exact absurd (ctx.not_subset_L3_of_mem_M5 hM5 heM (ctx.hsOf_mem k1) hwv.symm hve hwe hv1_s1 hr1_s1) id
      · exact mem_biUnion.mpr ⟨e, heM, mem_singleton.mp h ▸ hwe⟩
    have hr1_M : r1 ∈ M5.biUnion id := by
      have hv2M := ((ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp (mem_inter.mp hv2).1).2).2.2.2.1
        (mem_inter.mp hv2).2).1
      obtain ⟨e, heM, hve⟩ := mem_biUnion.mp (mem_inter.mp hv2M).2
      change v2 ∈ e at hve
      have he2 := (ctx.mem_M5_props hM5 heM).2.1
      obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hve, he2] : (e.erase v2).card = 1)
      have hwm := hw_eq ▸ mem_singleton_self w
      have hwv : w ≠ v2 := (mem_erase.mp hwm).1
      have hwe : w ∈ e := mem_of_mem_erase hwm
      have hwnA : w ∉ A0 := fun hwA =>
        ctx.not_subset_L3_of_mem_M5 hM5 heM (ctx.hbOf_mem c4) hwv.symm hve hwe
          (hA0_eq_bOf4 ▸ (mem_inter.mp hv2).1) (hA0_eq_bOf4 ▸ hwA)
      have hwR : w ∈ R := (mem_union.mp (hM5_partner_AR v2 (mem_inter.mp hv2).1 e heM hve w hwe hwv)).resolve_left hwnA
      rw [hR_pair] at hwR
      rcases mem_insert.mp hwR with rfl | h
      · exact mem_biUnion.mpr ⟨e, heM, hwe⟩
      · exact absurd (ctx.not_subset_L3_of_mem_M5 hM5 heM (ctx.hsOf_mem k2) hwv.symm hve hwe hv2_s2 (mem_singleton.mp h ▸ hr2_s2)) id
    have hR3 : ∀ r ∈ R, ctx.d3 r ≤ 3 := by
      intro r hr
      have hr0 : r ≠ ctx.v0 := fun h => (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hr).1).1).2 (h ▸ ctx.v0_mem_U5 c0)
      have hdecomp := ctx.d3_eq_decomp hr0
      have hsf := ctx.star_filter_card_eq hr0
      have hrM : r ∈ M5.biUnion id := by
        rw [hR_pair] at hr; rcases mem_insert.mp hr with rfl | h; exact hr1_M; exact mem_singleton.mp h ▸ hr2_M
      have hrnU : r ∉ ctx.Ulast :=
        (mem_sdiff.mp ((biUnion_subset.mpr fun e he => (ctx.mem_M5_props hM5 he).2.2) hrM)).2
      have hrn0 : r ∉ ctx.bOf c0 := fun h =>
        (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hr).1).1).2 (mem_union_right _ h)
      have hrn4 : r ∉ ctx.bOf c4 := fun h => disjoint_right.mp hAR_disj hr (hA0_eq_bOf4.symm ▸ h)
      have hbf_le2 : (univ.filter fun c : Fin 5 => r ∈ ctx.bOf c).card ≤ 2 := by
        have hpair : r = r1 ∨ r = r2 := by rw [hR_pair] at hr; simpa using hr
        rcases hpair with hrr1 | hrr2
        · have hrnk : r ∉ ctx.bOf k1 := hrr1 ▸ disjoint_left.mp (ctx.disj_sOf_bOf k1) hr1_s1
          have hsub : univ.filter (fun c : Fin 5 => r ∈ ctx.bOf c) ⊆ univ \ {c0, c4, k1} := fun c hc => by
            refine mem_sdiff.mpr ⟨mem_univ _, fun h3 => ?_⟩
            simp only [mem_insert, mem_singleton] at h3
            rcases h3 with rfl | rfl | rfl
            · exact hrn0 (mem_filter.mp hc).2
            · exact hrn4 (mem_filter.mp hc).2
            · exact hrnk (mem_filter.mp hc).2
          have hk1_ne : k1 ≠ c0 ∧ k1 ≠ c4 := by
            simp only [mem_insert, mem_singleton, not_or] at hk1_out; exact ⟨hk1_out.1, hk1_out.2.1⟩
          have hcard3 : ({c0, c4, k1} : Finset (Fin 5)).card = 3 := by
            rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hc40.symm, hk1_ne.1.symm⟩),
              card_pair hk1_ne.2.symm]
          have hsd := card_sdiff_add_card_eq_card (subset_univ ({c0, c4, k1} : Finset (Fin 5)))
          rw [card_univ, Fintype.card_fin, hcard3] at hsd
          exact (card_le_card hsub).trans (by omega)
        · have hrnk : r ∉ ctx.bOf k2 := hrr2 ▸ disjoint_left.mp (ctx.disj_sOf_bOf k2) hr2_s2
          have hsub : univ.filter (fun c : Fin 5 => r ∈ ctx.bOf c) ⊆ univ \ {c0, c4, k2} := fun c hc => by
            refine mem_sdiff.mpr ⟨mem_univ _, fun h3 => ?_⟩
            simp only [mem_insert, mem_singleton] at h3
            rcases h3 with rfl | rfl | rfl
            · exact hrn0 (mem_filter.mp hc).2
            · exact hrn4 (mem_filter.mp hc).2
            · exact hrnk (mem_filter.mp hc).2
          have hk2_ne : k2 ≠ c0 ∧ k2 ≠ c4 := by
            simp only [mem_insert, mem_singleton, not_or] at hk2_out; exact ⟨hk2_out.1, hk2_out.2.1⟩
          have hcard3 : ({c0, c4, k2} : Finset (Fin 5)).card = 3 := by
            rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hc40.symm, hk2_ne.1.symm⟩),
              card_pair hk2_ne.2.symm]
          have hsd := card_sdiff_add_card_eq_card (subset_univ ({c0, c4, k2} : Finset (Fin 5)))
          rw [card_univ, Fintype.card_fin, hcard3] at hsd
          exact (card_le_card hsub).trans (by omega)
      rw [hsf, if_neg hrnU] at hdecomp; split_ifs at hdecomp <;> omega
    exact hclose_of_12_and_R3 h12 hR3
  · push Not at h5a
    set Low := univ.filter fun c : Fin 5 => (univ.filter fun u => c ∈ S u).card < 3
    have hLow_disj_C0 : ∀ c ∈ Low, c ≠ c0 ∧ c ∉ C0 ∧ Disjoint (ctx.U5 c) (A0 ∪ R) := by
      intro c hc
      have hlt3 := (mem_filter.mp hc).2
      have hcc0 : c ≠ c0 := fun h => by rw [h, hA0_3] at hlt3; omega
      have hdisj := (hO2_weak_or c hcc0 hlt3).resolve_left (h5a c hcc0)
      have hnC0 : c ∉ C0 := fun hcC0 => by
        obtain ⟨v, hv⟩ := (mem_filter.mp (mem_filter.mp hcC0).2).2
        exact disjoint_left.mp hdisj (mem_union_right _ (mem_inter.mp hv).1) (mem_union_left _ (mem_inter.mp hv).2)
      exact ⟨hcc0, hnC0, hdisj⟩
    by_cases hLow0 : Low.card = 0
    · have hall3 : ∀ c : Fin 5, (univ.filter fun u => c ∈ S u).card = 3 := fun c => by
        have hle := hload3 c
        by_contra hne
        have : c ∈ Low := mem_filter.mpr ⟨mem_univ _, by omega⟩
        rw [card_eq_zero.mp hLow0] at this; exact notMem_empty _ this
      have h15 : ∑ v : Fin 13, ctx.need5 tight2 M5 v = 15 := by
        rw [← hsum_load, sum_congr rfl fun c _ => hall3 c]; simp
      exact ctx.q_eq_5_of_F1_contra ht2_sub hOA ht2_card hM5 hmax hScard hA0_3 hA0_weak hc0_only h15
    · have hLow_le1 : Low.card ≤ 1 := by
        by_contra hgt1
        have hsub : Low ⊆ univ \ insert c0 C0 := fun c hc => by
          have ⟨h1, h2, _⟩ := hLow_disj_C0 c hc
          exact mem_sdiff.mpr ⟨mem_univ _, by simp [h1, h2]⟩
        have hc0C0_card : (insert c0 C0).card = 3 := by rw [card_insert_of_notMem hc0_nC0, hC0_card]
        have hrem_card : (univ \ insert c0 C0).card = 2 := by
          have := card_sdiff_add_card_eq_card (subset_univ (insert c0 C0))
          rw [card_univ, Fintype.card_fin, hc0C0_card] at this; omega
        have hLow_eq : Low = univ \ insert c0 C0 := eq_of_subset_of_card_le hsub (by omega)
        obtain ⟨v, hvAV⟩ := card_pos.mp (by omega : 0 < (A0 ∩ ctx.Vstar).card)
        obtain ⟨c, _, hvs⟩ := mem_biUnion.mp (mem_inter.mp hvAV).2
        have hvA := (mem_inter.mp hvAV).1
        by_cases hc_in : c ∈ insert c0 C0
        · rcases mem_insert.mp hc_in with rfl | hcC0
          · exact disjoint_left.mp hA0_disj_U5 hvA (mem_union_left _ (mem_of_mem_erase hvs))
          · exact disjoint_left.mp (hsOf_disj_A0_of_C0 c hcC0) (mem_of_mem_erase hvs) hvA
        · have hcLow : c ∈ Low := hLow_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ _, hc_in⟩
          exact disjoint_left.mp (hLow_disj_C0 c hcLow).2.2 (mem_union_left _ (mem_of_mem_erase hvs))
            (mem_union_left _ hvA)
      obtain ⟨c4, hLow_eq⟩ := card_eq_one.mp (by omega : Low.card = 1)
      have hc4_Low : c4 ∈ Low := hLow_eq ▸ mem_singleton_self c4
      have ⟨hc40, hc4_nC0, hc4_disj⟩ := hLow_disj_C0 c4 hc4_Low
      have h12 : 12 ≤ ∑ v : Fin 13, ctx.need5 tight2 M5 v := by
        rw [← hsum_load]
        have hsp := add_sum_erase (univ : Finset (Fin 5)) (fun c => (univ.filter fun v => c ∈ S v).card) (mem_univ c4)
        have h4 : ∑ c ∈ (univ : Finset (Fin 5)).erase c4, (univ.filter fun v => c ∈ S v).card = 12 := by
          have heq : ∀ c ∈ (univ : Finset (Fin 5)).erase c4, (univ.filter fun v => c ∈ S v).card = 3 := fun c hc => by
            have hle := hload3 c
            by_contra hne
            have : c ∈ Low := mem_filter.mpr ⟨mem_univ _, by omega⟩
            rw [hLow_eq, mem_singleton] at this; exact (mem_erase.mp hc).1 this
          rw [sum_congr rfl heq, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      have hS4_card : (insert c4 (insert c0 C0)).card = 4 := by
        rw [card_insert_of_notMem (by simp [hc40, hc4_nC0]), card_insert_of_notMem hc0_nC0, hC0_card]
      have hrem1 : (univ \ insert c4 (insert c0 C0)).card = 1 := by
        have := card_sdiff_add_card_eq_card (subset_univ (insert c4 (insert c0 C0)))
        rw [card_univ, Fintype.card_fin, hS4_card] at this; omega
      obtain ⟨c3, hc3_eq⟩ := card_eq_one.mp hrem1
      have hAV_sub_s3 : A0 ∩ ctx.Vstar ⊆ (ctx.sOf c3).erase ctx.v0 := fun v hv => by
        have hvA := (mem_inter.mp hv).1
        obtain ⟨c, _, hvs⟩ := mem_biUnion.mp (mem_inter.mp hv).2
        have hc_eq3 : c = c3 := by
          have : c ∈ univ \ insert c4 (insert c0 C0) := by
            refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
            simp only [mem_insert] at h
            rcases h with rfl | rfl | hcC0
            · exact disjoint_left.mp hc4_disj (mem_union_left _ (mem_of_mem_erase hvs)) (mem_union_left _ hvA)
            · exact disjoint_left.mp hA0_disj_U5 hvA (mem_union_left _ (mem_of_mem_erase hvs))
            · exact disjoint_left.mp (hsOf_disj_A0_of_C0 c hcC0) (mem_of_mem_erase hvs) hvA
          exact mem_singleton.mp (hc3_eq ▸ this)
        exact hc_eq3 ▸ hvs
      have hs3_card : ((ctx.sOf c3).erase ctx.v0).card = 2 := by
        rw [card_erase_of_mem (ctx.hsOf_v0 c3), ctx.card3 (ctx.hsOf_mem c3)]
      have hAV_eq_s3 : A0 ∩ ctx.Vstar = (ctx.sOf c3).erase ctx.v0 := eq_of_subset_of_card_le hAV_sub_s3 (by omega)
      obtain ⟨v1, v2, hv12, hv12_eq⟩ := card_eq_two.mp (by rw [hAV_eq_s3, hs3_card] : (A0 ∩ ctx.Vstar).card = 2)
      have hv1 : v1 ∈ A0 ∩ ctx.Vstar := hv12_eq ▸ by simp
      have hv2 : v2 ∈ A0 ∩ ctx.Vstar := hv12_eq ▸ by simp
      have hA0O_eq1 : (A0 ∩ ctx.Out).card = 1 := by
        have hsp : A0 = (A0 ∩ ctx.Vstar) ∪ (A0 ∩ ctx.Out) := by
          ext v; simp only [mem_union, mem_inter]
          constructor
          · intro hv
            have hv0 := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hv).2).2.1
            by_cases hV : v ∈ ctx.Vstar
            · exact Or.inl ⟨hv, hV⟩
            · exact Or.inr ⟨hv, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩⟩
          · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
        have hdisj : Disjoint (A0 ∩ ctx.Vstar) (A0 ∩ ctx.Out) :=
          disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        have := card_union_of_disjoint hdisj
        rw [← hsp, hA0_3, hAV_eq_s3, hs3_card] at this; omega
      obtain ⟨o, ho_eq⟩ := card_eq_one.mp hA0O_eq1
      have hoO : o ∈ A0 ∩ ctx.Out := ho_eq ▸ mem_singleton_self o
      have ho_b12 : o ∈ ctx.bOf c1 ∧ o ∈ ctx.bOf c2 := by
        have h1 := hA0O_sub_inter hoO
        have hset : ({ctx.bOf c1, ctx.bOf c2} : Finset (Finset (Fin 13))) = {t1, t2} := by
          rw [← hT0_pair, hT0_eq_img, hC0_eq]; simp
        have hmem : ∀ b ∈ ({ctx.bOf c1, ctx.bOf c2} : Finset (Finset (Fin 13))), o ∈ b := fun b hb => by
          rcases mem_insert.mp (hset ▸ hb) with rfl | h
          · exact (mem_inter.mp h1).1
          · exact mem_singleton.mp h ▸ (mem_inter.mp h1).2
        exact ⟨hmem _ (by simp), hmem _ (by simp)⟩
      have hv_matches_R : ∀ v ∈ A0 ∩ ctx.Vstar, ∃ r ∈ R, ({v, r} : Finset (Fin 13)) ∈ M5 := by
        intro v hv
        have hvA := (mem_inter.mp hv).1
        have hvM := ((ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hvA).2).2.2.2.1
          (mem_inter.mp hv).2).1
        obtain ⟨e, heM, hve⟩ := mem_biUnion.mp (mem_inter.mp hvM).2
        change v ∈ e at hve
        have he2 := (ctx.mem_M5_props hM5 heM).2.1
        obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hve, he2] : (e.erase v).card = 1)
        have hwm := hw_eq ▸ mem_singleton_self w
        have hwv : w ≠ v := (mem_erase.mp hwm).1
        have hwe : w ∈ e := mem_of_mem_erase hwm
        have hwAR := hM5_partner_AR v hvA e heM hve w hwe hwv
        have hwnA : w ∉ A0 := fun hwA => by
          by_cases hwV : w ∈ ctx.Vstar
          · exact ctx.not_subset_L3_of_mem_M5 hM5 heM (ctx.hsOf_mem c3) hwv.symm hve hwe
              (mem_of_mem_erase (hAV_sub_s3 hv)) (mem_of_mem_erase (hAV_sub_s3 (mem_inter.mpr ⟨hwA, hwV⟩)))
          · have hw0 := (ctx.F1_A0_vertex_props hOA hM5 hScard hA0_weak hc0_only (mem_filter.mp hwA).2).2.1
            have hwo : w = o := mem_singleton.mp (ho_eq ▸ mem_inter.mpr ⟨hwA, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hw0, mem_univ _⟩, hwV⟩⟩)
            subst hwo
            rcases mem_union.mp (hb12_union.symm ▸ mem_union_left _ hvA) with hv1b | hv2b
            · exact ctx.not_subset_L3_of_mem_M5 hM5 heM (ctx.hbOf_mem c1) hwv.symm hve hwe hv1b ho_b12.1
            · exact ctx.not_subset_L3_of_mem_M5 hM5 heM (ctx.hbOf_mem c2) hwv.symm hve hwe hv2b ho_b12.2
        have he_eq : e = {v, w} := (eq_of_subset_of_card_le
          (fun z hz => by rcases mem_insert.mp hz with rfl | h; exact hve; exact mem_singleton.mp h ▸ hwe)
          (by rw [card_pair hwv.symm, he2])).symm
        exact ⟨w, (mem_union.mp hwAR).resolve_left hwnA, he_eq ▸ heM⟩
      obtain ⟨r1, hr1R, hr1M⟩ := hv_matches_R v1 hv1
      obtain ⟨r2, hr2R, hr2M⟩ := hv_matches_R v2 hv2
      have hr12 : r1 ≠ r2 := fun h => by
        have hne : ({v1, r1} : Finset (Fin 13)) ≠ {v2, r2} := fun heq => by
          have : v1 ∈ ({v2, r2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with rfl | h'
          · exact hv12 rfl
          · exact disjoint_left.mp hAR_disj (mem_inter.mp hv1).1 (mem_singleton.mp h' ▸ hr2R)
        have hdisj := hM5.2 _ hr1M _ hr2M hne
        have hmem2 : r1 ∈ ({v2, r2} : Finset (Fin 13)) := by rw [h]; simp
        exact disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self r1)) hmem2
      have hR_pair : R = {r1, r2} := (eq_of_subset_of_card_le
        (fun z hz => by rcases mem_insert.mp hz with rfl | h; exact hr1R; exact mem_singleton.mp h ▸ hr2R)
        (by rw [card_pair hr12, hR_card])).symm
      have hR_sub_M : R ⊆ M5.biUnion id := fun r hr => by
        rw [hR_pair] at hr
        rcases mem_insert.mp hr with hrr1 | hrr2
        · rw [hrr1]; exact mem_biUnion.mpr ⟨{v1, r1}, hr1M, by simp⟩
        · rw [mem_singleton.mp hrr2]; exact mem_biUnion.mpr ⟨{v2, r2}, hr2M, by simp⟩
      have hR3 : ∀ r ∈ R, ctx.d3 r ≤ 3 := by
        intro r hr
        have hr0 : r ≠ ctx.v0 := fun h => (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hr).1).1).2 (h ▸ ctx.v0_mem_U5 c0)
        have hdecomp := ctx.d3_eq_decomp hr0
        have hsf := ctx.star_filter_card_eq hr0
        have hrnU : r ∉ ctx.Ulast :=
          (mem_sdiff.mp ((biUnion_subset.mpr fun e he => (ctx.mem_M5_props hM5 he).2.2) (hR_sub_M hr))).2
        have hrn0 : r ∉ ctx.bOf c0 := fun h =>
          (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hr).1).1).2 (mem_union_right _ h)
        have hrn4 : r ∉ ctx.bOf c4 := fun h =>
          disjoint_left.mp hc4_disj (mem_union_right _ h) (mem_union_right _ hr)
        have hr_not_both : ¬ (r ∈ ctx.bOf c1 ∧ r ∈ ctx.bOf c2) := by
          rintro ⟨h1, h2⟩
          have hro : r ≠ o := fun h => disjoint_right.mp hAR_disj hr (h ▸ (mem_inter.mp hoO).1)
          have hle := ctx.hlin3 (ctx.hbOf_mem c1) (ctx.hbOf_mem c2) (fun h => hc12 (ctx.bOf_inj h))
          have hsub : ({r, o} : Finset (Fin 13)) ⊆ ctx.bOf c1 ∩ ctx.bOf c2 := fun z hz => by
            rcases mem_insert.mp hz with rfl | h
            · exact mem_inter.mpr ⟨h1, h2⟩
            · rw [mem_singleton.mp h]; exact mem_inter.mpr ho_b12
          have := (card_pair hro).symm.le.trans ((card_le_card hsub).trans hle); omega
        have hbf_le2 : (univ.filter fun c : Fin 5 => r ∈ ctx.bOf c).card ≤ 2 := by
          by_cases hr1b : r ∈ ctx.bOf c1
          · have hr2b : r ∉ ctx.bOf c2 := fun h => hr_not_both ⟨hr1b, h⟩
            have hsub : univ.filter (fun c : Fin 5 => r ∈ ctx.bOf c) ⊆ univ \ {c0, c4, c2} := fun c hc => by
              refine mem_sdiff.mpr ⟨mem_univ _, fun h3 => ?_⟩
              simp only [mem_insert, mem_singleton] at h3
              rcases h3 with rfl | rfl | rfl
              · exact hrn0 (mem_filter.mp hc).2
              · exact hrn4 (mem_filter.mp hc).2
              · exact hr2b (mem_filter.mp hc).2
            have hc20 : c2 ≠ c0 := fun h => hc0_nC0 (h ▸ hc2_C0)
            have hc24 : c2 ≠ c4 := fun h => hc4_nC0 (h ▸ hc2_C0)
            have hcard3 : ({c0, c4, c2} : Finset (Fin 5)).card = 3 := by
              rw [card_insert_of_notMem (by simp [hc40.symm, hc20.symm]), card_pair hc24.symm]
            have hsd := card_sdiff_add_card_eq_card (subset_univ ({c0, c4, c2} : Finset (Fin 5)))
            rw [card_univ, Fintype.card_fin, hcard3] at hsd
            exact (card_le_card hsub).trans (by omega)
          · have hsub : univ.filter (fun c : Fin 5 => r ∈ ctx.bOf c) ⊆ univ \ {c0, c4, c1} := fun c hc => by
              refine mem_sdiff.mpr ⟨mem_univ _, fun h3 => ?_⟩
              simp only [mem_insert, mem_singleton] at h3
              rcases h3 with rfl | rfl | rfl
              · exact hrn0 (mem_filter.mp hc).2
              · exact hrn4 (mem_filter.mp hc).2
              · exact hr1b (mem_filter.mp hc).2
            have hc10 : c1 ≠ c0 := fun h => hc0_nC0 (h ▸ hc1_C0)
            have hc14 : c1 ≠ c4 := fun h => hc4_nC0 (h ▸ hc1_C0)
            have hcard3 : ({c0, c4, c1} : Finset (Fin 5)).card = 3 := by
              rw [card_insert_of_notMem (by simp [hc40.symm, hc10.symm]), card_pair hc14.symm]
            have hsd := card_sdiff_add_card_eq_card (subset_univ ({c0, c4, c1} : Finset (Fin 5)))
            rw [card_univ, Fintype.card_fin, hcard3] at hsd
            exact (card_le_card hsub).trans (by omega)
        rw [hsf, if_neg hrnU] at hdecomp; split_ifs at hdecomp <;> omega
      exact hclose_of_12_and_R3 h12 hR3


lemma close_bal6_H1 (ctx : Bal6Ctx)
    (tight2 : Finset (Fin 13)) (M5 : Finset (Finset (Fin 13)))
    (S : Fin 13 → Finset (Fin 5)) (c0 : Fin 5)
    (ht2_sub : tight2 ⊆ ctx.Act) (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (ht2_card : tight2.card = min 2 ctx.Act.card)
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    (hScard : ∀ v, (S v).card = ctx.need5 tight2 M5 v)
    (hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v))
    (hload3 : ∀ c : Fin 5, (univ.filter fun v => c ∈ S v).card ≤ 3)
    (hEmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S ≤ schedEnergy S')
    (hGmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S' = schedEnergy S →
      ctx.schedAux tight2 M5 S ≤ ctx.schedAux tight2 M5 S')
    (hA0_3 : (univ.filter fun v => c0 ∈ S v).card = 3)
    (hA0_weak : ∀ v, c0 ∈ S v → ctx.isWeakM5 tight2 M5 v c0)
    (hc0_only : ∀ v, c0 ∈ S v → S v = {c0})
    (hObs :
      let E0 := ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)
      let A0 := univ.filter fun v => c0 ∈ S v
      (((∀ u ∈ A0, ∀ v ∈ A0, u ≠ v → ({u, v} : Finset (Fin 13)) ∈ E0) ∧
        (∀ u ∈ A0, ∀ w : Fin 13, w ∉ A0 → ({u, w} : Finset (Fin 13)) ∉ E0)) ∨
       (∃ B : Finset (Fin 13), B.card = 2 ∧ Disjoint A0 B ∧
        ∀ u ∈ A0, ∀ w : Fin 13, ({u, w} : Finset (Fin 13)) ∈ E0 ↔ w ∈ B))) :
    False := by
  dsimp only at hObs
  rcases hObs with ⟨hO1_in, hO1_out⟩ | ⟨B, hB2, hAB, hO2⟩
  · exact ctx.close_bal6_H1_O1 ht2_sub hOA ht2_card hM5 hmax hScard hSdisj hload3 hEmin hGmin
      hA0_3 hA0_weak hc0_only hO1_in hO1_out
  · exact ctx.close_bal6_H1_O2 ht2_sub hOA ht2_card hM5 hmax hScard hSdisj hload3 hEmin hGmin
      hA0_3 hA0_weak hc0_only B hB2 hAB hO2


end Bal6Ctx



noncomputable def mkBal6Ctx
    (L : Finset (Finset (Fin 13))) (v0 : Fin 13) (s b : Fin 5 → Finset (Fin 13)) (a5 b5 : Finset (Fin 13))
    (hsz : ∀ e ∈ L, 2 ≤ #e ∧ #e ≤ 3)
    (hlin : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → #(x ∩ y) ≤ 1)
    (hcov : ∀ i j, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL12 : #(L.filter (3 ≤ #·)) = 12)
    (hd5 : ∀ v, #((L.filter (3 ≤ #·)).filter (v ∈ ·)) ≤ 5)
    (hsb : ∀ c, s c ∈ L.filter (3 ≤ #·) ∧ v0 ∈ s c ∧ b c ∈ L.filter (3 ≤ #·) ∧
      Disjoint (s c) (b c) ∧ b c ≠ a5 ∧ b c ≠ b5)
    (ha5 : a5 ∈ L.filter (3 ≤ #·)) (hb5 : b5 ∈ L.filter (3 ≤ #·))
    (hd5ab : Disjoint a5 b5) (hva5 : v0 ∉ a5) (hvb5 : v0 ∉ b5)
    (hsj : Injective s) (hbj : Injective b) : Bal6Ctx := by
  let T := L.filter (3 ≤ #·)
  have hb_nv0 : ∀ c : Fin 5, v0 ∉ b c := fun c hv =>
    disjoint_left.mp (hsb c).2.2.2.1 (hsb c).2.1 hv
  have hab_ne : a5 ≠ b5 := fun h => by
    have hpos : 0 < #a5 := by have := (mem_filter.mp ha5).2; omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact disjoint_left.mp hd5ab hx (h ▸ hx)
  have hL3_eq : ∀ e ∈ T, (∃ c : Fin 5, e = s c ∨ e = b c) ∨ e = a5 ∨ e = b5 := by
    let S' := univ.image s ∪ univ.image b ∪ {a5, b5}
    have hS'_sub : S' ⊆ T := by
      intro e he
      rcases mem_union.mp he with he1 | he2
      · rcases mem_union.mp he1 with hes | heb
        · obtain ⟨c, _, rfl⟩ := mem_image.mp hes; exact (hsb c).1
        · obtain ⟨c, _, rfl⟩ := mem_image.mp heb; exact (hsb c).2.2.1
      · rcases mem_insert.mp he2 with rfl | hb'
        · exact ha5
        · rw [mem_singleton.mp hb']; exact hb5
    have hd_sb : Disjoint (univ.image s) (univ.image b) := disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨c1, _, rfl⟩ := mem_image.mp h1
      obtain ⟨c2, _, hEq⟩ := mem_image.mp h2
      exact hb_nv0 c2 (hEq ▸ (hsb c1).2.1)
    have hd_5 : Disjoint (univ.image s ∪ univ.image b) {a5, b5} := disjoint_left.mpr fun e h1 h2 => by
      rcases mem_union.mp h1 with hes | heb
      · obtain ⟨c, _, rfl⟩ := mem_image.mp hes
        rcases mem_insert.mp h2 with h | h
        · exact hva5 (h ▸ (hsb c).2.1)
        · exact hvb5 (mem_singleton.mp h ▸ (hsb c).2.1)
      · obtain ⟨c, _, rfl⟩ := mem_image.mp heb
        rcases mem_insert.mp h2 with h | h
        · exact (hsb c).2.2.2.2.1 h
        · exact (hsb c).2.2.2.2.2 (mem_singleton.mp h)
    have hS'_card : #S' = 12 := by
      dsimp only [S']
      rw [card_union_of_disjoint hd_5, card_union_of_disjoint hd_sb,
        card_image_of_injective _ hsj, card_image_of_injective _ hbj,
        card_pair hab_ne, card_univ, Fintype.card_fin]
    have hEq : S' = T := eq_of_subset_of_card_le hS'_sub (by rw [hL12, hS'_card])
    intro e he
    rw [← hEq] at he
    rcases mem_union.mp he with he1 | he2
    · rcases mem_union.mp he1 with hes | heb
      · obtain ⟨c, _, rfl⟩ := mem_image.mp hes; exact Or.inl ⟨c, Or.inl rfl⟩
      · obtain ⟨c, _, rfl⟩ := mem_image.mp heb; exact Or.inl ⟨c, Or.inr rfl⟩
    · rcases mem_insert.mp he2 with rfl | hb'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_singleton.mp hb'))
  let c3 : ↑T → Fin 6 := fun x =>
    if h : ∃ c : Fin 5, x.1 = s c ∨ x.1 = b c then (Classical.choose h).castSucc else 5
  have hc3_s : ∀ c : Fin 5, c3 ⟨s c, (hsb c).1⟩ = c.castSucc := fun c => by
    have hex : ∃ c' : Fin 5, s c = s c' ∨ s c = b c' := ⟨c, Or.inl rfl⟩
    dsimp only [c3]; rw [dif_pos hex]
    rcases Classical.choose_spec hex with h1 | h2
    · exact congrArg Fin.castSucc (hsj h1).symm
    · exfalso; exact hb_nv0 _ (h2 ▸ (hsb c).2.1)
  have hc3_b : ∀ c : Fin 5, c3 ⟨b c, (hsb c).2.2.1⟩ = c.castSucc := fun c => by
    have hex : ∃ c' : Fin 5, b c = s c' ∨ b c = b c' := ⟨c, Or.inr rfl⟩
    dsimp only [c3]; rw [dif_pos hex]
    rcases Classical.choose_spec hex with h1 | h2
    · exfalso; exact hb_nv0 c (h1 ▸ (hsb _).2.1)
    · exact congrArg Fin.castSucc (hbj h2).symm
  have hc3_a5 : c3 ⟨a5, ha5⟩ = 5 := by
    have hno : ¬ ∃ c : Fin 5, a5 = s c ∨ a5 = b c := fun ⟨c, h⟩ =>
      h.elim (fun h1 => hva5 (h1 ▸ (hsb c).2.1)) (fun h2 => (hsb c).2.2.2.2.1 h2.symm)
    dsimp only [c3]; rw [dif_neg hno]
  have hc3_b5 : c3 ⟨b5, hb5⟩ = 5 := by
    have hno : ¬ ∃ c : Fin 5, b5 = s c ∨ b5 = b c := fun ⟨c, h⟩ =>
      h.elim (fun h1 => hvb5 (h1 ▸ (hsb c).2.1)) (fun h2 => (hsb c).2.2.2.2.2 h2.symm)
    dsimp only [c3]; rw [dif_neg hno]
  have hc3_prop : ∀ x y : ↑T, x ≠ y → (x.1 ∩ y.1).Nonempty → c3 x ≠ c3 y := by
    intro x y hxy hinter hEq
    have hmem_pair : ∀ z : ↑T, ∀ c : Fin 5, c3 z = c.castSucc → z.1 = s c ∨ z.1 = b c := by
      intro z c hzc
      rcases hL3_eq z.1 z.2 with ⟨c', hc'⟩ | h1 | h2
      · have hcc' : c' = c := by
          have hz' : c3 z = c'.castSucc := by
            rcases hc' with h1 | h2
            · have : z = ⟨s c', (hsb c').1⟩ := Subtype.ext h1; rw [this]; exact hc3_s c'
            · have : z = ⟨b c', (hsb c').2.2.1⟩ := Subtype.ext h2; rw [this]; exact hc3_b c'
          exact Fin.castSucc_injective 5 (hz'.symm.trans hzc)
        exact hcc' ▸ hc'
      · exfalso
        have : z = ⟨a5, ha5⟩ := Subtype.ext h1
        rw [this, hc3_a5] at hzc
        have := congrArg Fin.val hzc; simp at this; omega
      · exfalso
        have : z = ⟨b5, hb5⟩ := Subtype.ext h2
        rw [this, hc3_b5] at hzc
        have := congrArg Fin.val hzc; simp at this; omega
    have hmem_5 : ∀ z : ↑T, c3 z = 5 → z.1 = a5 ∨ z.1 = b5 := by
      intro z hz5
      rcases hL3_eq z.1 z.2 with ⟨c', hc'⟩ | h1 | h2
      · exfalso
        have hz' : c3 z = c'.castSucc := by
          rcases hc' with h1 | h2
          · have : z = ⟨s c', (hsb c').1⟩ := Subtype.ext h1; rw [this]; exact hc3_s c'
          · have : z = ⟨b c', (hsb c').2.2.1⟩ := Subtype.ext h2; rw [this]; exact hc3_b c'
        rw [hz'] at hz5
        have := congrArg Fin.val hz5; simp at this; omega
      · exact Or.inl h1
      · exact Or.inr h2
    by_cases hx5 : c3 x = 5
    · have hy5 : c3 y = 5 := hEq.symm.trans hx5
      rcases hmem_5 x hx5 with hx1 | hx2 <;> rcases hmem_5 y hy5 with hy1 | hy2
      · exact hxy (Subtype.ext (hx1.trans hy1.symm))
      · obtain ⟨u, hu⟩ := hinter; exact disjoint_left.mp hd5ab (hx1 ▸ (mem_inter.mp hu).1) (hy2 ▸ (mem_inter.mp hu).2)
      · obtain ⟨u, hu⟩ := hinter; exact disjoint_left.mp hd5ab (hy1 ▸ (mem_inter.mp hu).2) (hx2 ▸ (mem_inter.mp hu).1)
      · exact hxy (Subtype.ext (hx2.trans hy2.symm))
    · have hlt : (c3 x).1 < 5 := by have := (c3 x).2; by_contra h; exact hx5 (Fin.ext (by omega))
      let c : Fin 5 := ⟨(c3 x).1, hlt⟩
      have hxc : c3 x = c.castSucc := Fin.ext rfl
      have hyc : c3 y = c.castSucc := hEq.symm.trans hxc
      rcases hmem_pair x c hxc with hx1 | hx2 <;> rcases hmem_pair y c hyc with hy1 | hy2
      · exact hxy (Subtype.ext (hx1.trans hy1.symm))
      · obtain ⟨u, hu⟩ := hinter; exact disjoint_left.mp (hsb c).2.2.2.1 (hx1 ▸ (mem_inter.mp hu).1) (hy2 ▸ (mem_inter.mp hu).2)
      · obtain ⟨u, hu⟩ := hinter; exact disjoint_left.mp (hsb c).2.2.2.1 (hy1 ▸ (mem_inter.mp hu).2) (hx2 ▸ (mem_inter.mp hu).1)
      · exact hxy (Subtype.ext (hx2.trans hy2.symm))
  exact {
    L := L, hsize := fun e he => (hsz e he).1, hlin := hlin, hcov := hcov, hb3 := fun e he => (hsz e he).2,
    hL12 := hL12, hd5 := hd5, v0 := v0, c3 := c3, hc3_prop := hc3_prop,
    sOf := s, bOf := b, b5a := a5, b5b := b5,
    hsOf_mem := fun c => (hsb c).1, hbOf_mem := fun c => (hsb c).2.2.1,
    hb5a_mem := ha5, hb5b_mem := hb5,
    hsOf_v0 := fun c => (hsb c).2.1, hbOf_nv0 := hb_nv0, hb5a_nv0 := hva5, hb5b_nv0 := hvb5,
    hsOf_col := hc3_s, hbOf_col := hc3_b, hb5a_col := hc3_a5, hb5b_col := hc3_b5,
    hb5_ne := hab_ne, hL3_eq := hL3_eq
  }


lemma isWeakM5_iff_raw (ctx : Bal6Ctx) {t : Finset (Fin 13)} {M : Finset (Finset (Fin 13))} {v : Fin 13} {c : Fin 5} :
    ctx.isWeakM5 t M v c ↔
      v ∉ ctx.U5 c ∧ (v ∈ ctx.Vstar → v ∉ t) ∧
      (∀ w ∈ (ctx.U5 c).erase ctx.v0, w ≠ v → ¬ ∃ e ∈ ctx.L3, v ∈ e ∧ w ∈ e) ∧
      ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (ctx.U5 c) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun w hw hne ⟨e, he, hve, hwe⟩ => h3 ⟨w, mem_inter.mpr ⟨hw, mem_filter.mpr ⟨mem_univ _, hne, e, he, hve, hwe⟩⟩⟩, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun ⟨w, hw⟩ => ?_, h4⟩
    have hwU := (mem_inter.mp hw).1
    obtain ⟨hne, e, he, hve, hwe⟩ := (mem_filter.mp (mem_inter.mp hw).2).2
    exact h3 w hwU hne ⟨e, he, hve, hwe⟩

lemma disj_forb5_iff_raw (ctx : Bal6Ctx) {S : Fin 13 → Finset (Fin 5)} {v : Fin 13} :
    Disjoint (S v) (ctx.forb5 v) ↔ ∀ c ∈ S v, v ∉ ctx.U5 c := by
  rw [disjoint_left]
  exact ⟨fun h c hc hvU => h hc (mem_filter.mpr ⟨mem_univ _, hvU⟩),
         fun h c hc hcf => h c hc (mem_filter.mp hcf).2⟩

end E19H1BalK6

open Finset Function E19H1BalK6 E19H1BalK6.Bal6Ctx
open scoped Classical

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro L v0 s b a5 b5 _E _P _T _d _U _VS _O _W _A _dis
    hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
    t M S c0 _K _sc _V _nd _wk _ld _ok _En _G
    htA hOA ht_card hMK hMdis hMmax hSok hSld hSlex hc0_3 hc0_all
  let ctx := mkBal6Ctx L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
  have hM5 : ctx.IsK5Matching M := ⟨hMK, hMdis⟩
  have hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M :=
    fun M' hM' => hMmax M' hM'.1 hM'.2
  have hScard : ∀ v, (S v).card = ctx.need5 t M v := fun v => (hSok v).1
  have hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v) := fun v => (disj_forb5_iff_raw ctx).mpr (hSok v).2
  have hwk_eq : ∀ v c, (v ∉ s c ∪ b c ∧ (v ∈ univ.biUnion (fun c => (s c).erase v0) → v ∉ t) ∧
      (∀ w ∈ (s c ∪ b c).erase v0, w ≠ v → ¬ ∃ e ∈ L.filter (3 ≤ #·), v ∈ e ∧ w ∈ e) ∧
      ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (s c ∪ b c)) ↔ ctx.isWeakM5 t M v c :=
    fun v c => (isWeakM5_iff_raw ctx).symm
  have hG_eq : ∀ S' : Fin 13 → Finset (Fin 5),
      (100 * #(univ.filter fun c => #(univ.filter (c ∈ S' ·)) = 3 ∧ ∀ v, c ∈ S' v →
        (v ∉ s c ∪ b c ∧ (v ∈ univ.biUnion (fun c => (s c).erase v0) → v ∉ t) ∧
          (∀ w ∈ (s c ∪ b c).erase v0, w ≠ v → ¬ ∃ e ∈ L.filter (3 ≤ #·), v ∈ e ∧ w ∈ e) ∧
          ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (s c ∪ b c))) +
       ∑ c : Fin 5, #(univ.filter fun v => c ∈ S' v ∧
        (v ∉ s c ∪ b c ∧ (v ∈ univ.biUnion (fun c => (s c).erase v0) → v ∉ t) ∧
          (∀ w ∈ (s c ∪ b c).erase v0, w ≠ v → ¬ ∃ e ∈ L.filter (3 ≤ #·), v ∈ e ∧ w ∈ e) ∧
          ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (s c ∪ b c)))) = ctx.schedAux t M S' := by
    intro S'; unfold schedAux; simp only [hwk_eq]
  have hEmin : ∀ S' : Fin 13 → Finset (Fin 5), (∀ v, (S' v).card = ctx.need5 t M v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) → schedEnergy S ≤ schedEnergy S' :=
    fun S' hc hd => (hSlex S' (fun v => ⟨hc v, (disj_forb5_iff_raw ctx).mp (hd v)⟩)).1
  have hGmin : ∀ S' : Fin 13 → Finset (Fin 5), (∀ v, (S' v).card = ctx.need5 t M v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) → schedEnergy S' = schedEnergy S →
      ctx.schedAux t M S ≤ ctx.schedAux t M S' := fun S' hc hd hEq => by
    have h := (hSlex S' (fun v => ⟨hc v, (disj_forb5_iff_raw ctx).mp (hd v)⟩)).2 hEq
    rw [← hG_eq S, ← hG_eq S']; exact h
  have hc0w : ∀ v, c0 ∈ S v → ctx.isWeakM5 t M v c0 := fun v hv => (hwk_eq v c0).mp (hc0_all v hv).1
  have hc0s : ∀ v, c0 ∈ S v → S v = {c0} := fun v hv => (hc0_all v hv).2
  let E0 := ((ctx.L \ M).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)
  let A0 := univ.filter fun v => c0 ∈ S v
  have hE0_2 : ∀ e ∈ E0, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hdeg2 : ∀ v ∈ A0, 2 ≤ (E0.filter fun e => v ∈ e).card := by
    intro v hv
    have hvc : c0 ∈ S v := (mem_filter.mp hv).2
    have hn1 : 1 ≤ ctx.need5 t M v := by rw [← hScard v]; exact card_pos.mpr ⟨c0, hvc⟩
    have hvA : v ∈ ctx.Act := by by_contra h; have : ctx.need5 t M v = 0 := (by simp [need5, h]); omega
    have hav := (ctx.avail_M5_bounds hOA hM5 hvA (hc0w v hvc).1).1
    have heq : E0.filter (fun e => v ∈ e) =
        ((ctx.L \ M).filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (ctx.U5 c0) := by
      ext e; simp only [E0, mem_filter]; tauto
    rw [heq]; omega
  rcases matching_cover_3_of_deg_ge_2 E0 hE0_2 A0 hc0_3 hdeg2 with ⟨M0, hsub, hmatch, hcov3⟩ | hO1 | hO2
  · exact ⟨M0, hsub, hmatch, fun v hv => hcov3 (mem_filter.mpr ⟨mem_univ _, hv⟩)⟩
  · exact False.elim (ctx.close_bal6_H1 t M S c0 htA hOA ht_card hM5 hmax hScard hSdisj hSld hEmin hGmin hc0_3 hc0w hc0s (Or.inl hO1))
  · exact False.elim (ctx.close_bal6_H1 t M S c0 htA hOA ht_card hM5 hmax hScard hSdisj hSld hEmin hGmin hc0_3 hc0w hc0s (Or.inr hO2))
