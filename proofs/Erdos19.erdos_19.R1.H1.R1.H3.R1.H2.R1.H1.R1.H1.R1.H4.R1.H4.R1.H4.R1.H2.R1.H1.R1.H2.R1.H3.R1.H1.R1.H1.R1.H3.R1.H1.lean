import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Proof of Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3.R1.H1. -/

namespace E19H1BalK6

open Finset Function E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical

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


lemma mem_M5_props (ctx : Bal6Ctx) {M5 : Finset (Finset (Fin 13))} (hM5 : ctx.IsK5Matching M5)
    {e : Finset (Fin 13)} (he : e ∈ M5) :
    e ∈ ctx.L ∧ e.card = 2 ∧ e ⊆ ctx.W5 := by
  have hK := hM5.1 he
  exact ⟨(mem_filter.mp (mem_filter.mp hK).1).1, (mem_filter.mp (mem_filter.mp hK).1).2, (mem_filter.mp hK).2⟩


lemma weak_triple_disj (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {v : Fin 13} {c : Fin 5} {b : Finset (Fin 13)}
    (hb : b ∈ ctx.L3) (hvb : v ∈ b) (_hv0 : v ≠ ctx.v0)
    (hw : ctx.isWeakM5 tight2 M5 v c) :
    Disjoint (b.erase ctx.v0) (ctx.U5 c) := by
  rw [disjoint_left]
  intro w hw_er hwU
  have hw0 : w ≠ ctx.v0 := (mem_erase.mp hw_er).1
  have hwb : w ∈ b := (mem_erase.mp hw_er).2
  by_cases hvw : w = v
  · exact hw.1 (hvw ▸ hwU)
  · apply hw.2.2.1
    refine ⟨w, mem_inter.mpr ⟨mem_erase.mpr ⟨hw0, hwU⟩, ?_⟩⟩
    exact mem_filter.mpr ⟨mem_univ _, hvw, b, hb, hvb, hwb⟩


lemma bOf_starWeak_bound (ctx : Bal6Ctx) (c : Fin 5) :
    let StarWeak := univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c)
    c ∈ StarWeak ∧ StarWeak.card ≤ 2 + (ctx.bOf c ∩ ctx.Out).card := by
  intro StarWeak
  refine ⟨mem_filter.mpr ⟨mem_univ _, (ctx.disj_sOf_bOf c).mono_left (erase_subset _ _)⟩, ?_⟩
  -- Each w ∈ bOf c ∩ Vstar belongs to a unique star k ∉ StarWeak.
  have hhit_le : (ctx.bOf c ∩ ctx.Vstar).card ≤ (univ \ StarWeak).card := by
    have hmap : ∀ w ∈ ctx.bOf c ∩ ctx.Vstar, ∃ k : Fin 5, w ∈ (ctx.sOf k).erase ctx.v0 := by
      intro w hw
      have := mem_biUnion.mp (mem_inter.mp hw).2
      obtain ⟨k, _, hwk⟩ := this
      exact ⟨k, hwk⟩
    choose f hf using hmap
    let g : Fin 13 → Fin 5 := fun w => if h : w ∈ ctx.bOf c ∩ ctx.Vstar then f w h else 0
    have hsub : (ctx.bOf c ∩ ctx.Vstar).image g ⊆ univ \ StarWeak := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hk
      simp only [g, dif_pos hw]
      refine mem_sdiff.mpr ⟨mem_univ _, fun hsw => ?_⟩
      have hdisj := (mem_filter.mp hsw).2
      exact disjoint_left.mp hdisj (hf w hw) (mem_inter.mp hw).1
    have hinj : Set.InjOn g (↑(ctx.bOf c ∩ ctx.Vstar) : Set (Fin 13)) := by
      intro w1 hw1 w2 hw2 hEq
      have hw1' : w1 ∈ ctx.bOf c ∩ ctx.Vstar := mem_coe.mp hw1
      have hw2' : w2 ∈ ctx.bOf c ∩ ctx.Vstar := mem_coe.mp hw2
      simp only [g, dif_pos hw1', dif_pos hw2'] at hEq
      have h1s : w1 ∈ ctx.sOf (f w1 hw1') := (mem_erase.mp (hf w1 hw1')).2
      have h2s : w2 ∈ ctx.sOf (f w1 hw1') := hEq ▸ (mem_erase.mp (hf w2 hw2')).2
      have hne : ctx.bOf c ≠ ctx.sOf (f w1 hw1') := fun heq =>
        ctx.hbOf_nv0 c (heq ▸ ctx.hsOf_v0 (f w1 hw1'))
      have hle1 := ctx.hlin3 (ctx.hbOf_mem c) (ctx.hsOf_mem (f w1 hw1')) hne
      by_contra hne12
      have h2 : ({w1, w2} : Finset (Fin 13)) ⊆ ctx.bOf c ∩ ctx.sOf (f w1 hw1') := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨(mem_inter.mp hw1').1, h1s⟩
        · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨(mem_inter.mp hw2').1, h2s⟩
      have := card_le_card h2; rw [card_pair hne12] at this; omega
    calc (ctx.bOf c ∩ ctx.Vstar).card
        = ((ctx.bOf c ∩ ctx.Vstar).image g).card := (card_image_of_injOn hinj).symm
      _ ≤ (univ \ StarWeak).card := card_le_card hsub
  have hpart : (ctx.bOf c ∩ ctx.Vstar).card + (ctx.bOf c ∩ ctx.Out).card = 3 := by
    have hsp : ctx.bOf c = (ctx.bOf c ∩ ctx.Vstar) ∪ (ctx.bOf c ∩ ctx.Out) := by
      ext w; simp only [mem_union, mem_inter]
      constructor
      · intro hw
        have hw0 : w ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c (h ▸ hw)
        by_cases hV : w ∈ ctx.Vstar
        · exact Or.inl ⟨hw, hV⟩
        · exact Or.inr ⟨hw, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hw0, mem_univ _⟩, hV⟩⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hdisj : Disjoint (ctx.bOf c ∩ ctx.Vstar) (ctx.bOf c ∩ ctx.Out) :=
      disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    rw [← card_union_of_disjoint hdisj, ← hsp]; exact ctx.card3 (ctx.hbOf_mem c)
  have hcomp : (univ \ StarWeak).card + StarWeak.card = 5 := by
    have h := card_sdiff_add_card_eq_card (subset_univ StarWeak)
    rw [card_univ, Fintype.card_fin] at h; exact h
  omega


lemma weak_star_disj_bOf (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {k c : Fin 5} {v : Fin 13}
    (hvk : v ∈ (ctx.sOf k).erase ctx.v0) (hw : ctx.isWeakM5 tight2 M5 v c) :
    Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c) := by
  have hdisj := ctx.weak_triple_disj (ctx.hsOf_mem k) (mem_erase.mp hvk).2 (mem_erase.mp hvk).1 hw
  exact hdisj.mono_right subset_union_right


lemma sum_bOf_deg_act_eq (ctx : Bal6Ctx) :
    (∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v)) +
    2 * (∑ v ∈ ctx.Act, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card) =
    4 * ctx.A5.card + 2 * (ctx.Act ∩ ctx.Ulast).card + 2 * (ctx.Out ∩ ctx.Act).card := by
  have hpt : ∀ v ∈ ctx.Act,
      (6 - 2 * ctx.d3 v) + 2 * (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card =
      (if v ∈ ctx.Ulast then 2 else 4) + (if v ∈ ctx.Out then 2 else 0) := by
    intro v hv
    have hv0 : v ≠ ctx.v0 := fun h => ctx.v0_notMem_Act (h ▸ hv)
    have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hv).2
    have hdec := ctx.d3_eq_decomp hv0
    rw [ctx.star_filter_card_eq hv0] at hdec
    have hV_iff : v ∈ ctx.Vstar ↔ v ∉ ctx.Out := by
      constructor
      · intro hV hO; exact (mem_sdiff.mp hO).2 hV
      · intro hno; by_contra hV
        exact hno (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩)
    by_cases hU : v ∈ ctx.Ulast <;> by_cases hO : v ∈ ctx.Out
    · have hnV : v ∉ ctx.Vstar := fun h => (hV_iff.mp h) hO
      simp only [if_pos hU, if_pos hO, if_neg hnV] at hdec ⊢; omega
    · have hV : v ∈ ctx.Vstar := hV_iff.mpr hO
      simp only [if_pos hU, if_neg hO, if_pos hV] at hdec ⊢; omega
    · have hnV : v ∉ ctx.Vstar := fun h => (hV_iff.mp h) hO
      simp only [if_neg hU, if_pos hO, if_neg hnV] at hdec ⊢; omega
    · have hV : v ∈ ctx.Vstar := hV_iff.mpr hO
      simp only [if_neg hU, if_neg hO, if_pos hV] at hdec ⊢; omega
  have hsum := sum_congr rfl hpt
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib] at hsum
  have h1 : ∑ v ∈ ctx.Act, (if v ∈ ctx.Ulast then (2 : ℕ) else 4) =
      4 * ctx.A5.card + 2 * (ctx.Act ∩ ctx.Ulast).card := by
    have hsp : ctx.Act = ctx.A5 ∪ (ctx.Act ∩ ctx.Ulast) := by
      ext v; simp only [mem_union, mem_inter, A5, ctx.mem_W5'_iff]
      constructor
      · intro hv
        have hv0 : v ≠ ctx.v0 := fun h => ctx.v0_notMem_Act (h ▸ hv)
        by_cases hU : v ∈ ctx.Ulast
        · exact Or.inr ⟨hv, hU⟩
        · exact Or.inl ⟨hv, hv0, hU⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj : Disjoint ctx.A5 (ctx.Act ∩ ctx.Ulast) :=
      disjoint_left.mpr fun v h1 h2 => (ctx.mem_W5'_iff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have ha : ∑ v ∈ ctx.A5, (if v ∈ ctx.Ulast then (2 : ℕ) else 4) = 4 * ctx.A5.card := by
      have h1 : ∀ v ∈ ctx.A5, (if v ∈ ctx.Ulast then (2 : ℕ) else 4) = 4 := fun v hv =>
        if_neg (ctx.mem_W5'_iff.mp (mem_inter.mp hv).2).2
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]
    have hb : ∑ v ∈ ctx.Act ∩ ctx.Ulast, (if v ∈ ctx.Ulast then (2 : ℕ) else 4) =
        2 * (ctx.Act ∩ ctx.Ulast).card := by
      rw [sum_congr rfl fun v hv => if_pos (mem_inter.mp hv).2,
        sum_const, smul_eq_mul, mul_comm]
    conv_lhs => rw [hsp]
    rw [sum_union hdisj, ha, hb]
  have h2 : ∑ v ∈ ctx.Act, (if v ∈ ctx.Out then (2 : ℕ) else 0) = 2 * (ctx.Out ∩ ctx.Act).card := by
    rw [sum_ite_mem, inter_comm, sum_const, smul_eq_mul, mul_comm]
  rw [h1, h2] at hsum; exact hsum


lemma card_bOf_subset_bound (ctx : Bal6Ctx) (S : Finset (Fin 13)) :
    let B := univ.filter fun c : Fin 5 => ctx.bOf c ⊆ S
    3 * B.card ≤ S.card * ((S.card - 1) / 2) := by
  intro B
  have hswap : ∑ c ∈ B, (ctx.bOf c).card = ∑ w ∈ S, (B.filter fun c => w ∈ ctx.bOf c).card := by
    have h1 : ∑ c ∈ B, (ctx.bOf c).card = ∑ c ∈ B, ∑ w ∈ S, if w ∈ ctx.bOf c then 1 else 0 := by
      refine sum_congr rfl fun c hc => ?_
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_filter.mp hc).2]
    rw [h1, sum_comm]
    refine sum_congr rfl fun w _ => by rw [← card_filter]
  have hlhs : ∑ c ∈ B, (ctx.bOf c).card = 3 * B.card := by
    rw [sum_congr rfl fun c _ => ctx.card3 (ctx.hbOf_mem c), sum_const, smul_eq_mul, mul_comm]
  have hrhs : ∑ w ∈ S, (B.filter fun c => w ∈ ctx.bOf c).card ≤ S.card * ((S.card - 1) / 2) := by
    calc ∑ w ∈ S, (B.filter fun c => w ∈ ctx.bOf c).card
        ≤ ∑ _w ∈ S, ((S.card - 1) / 2) := sum_le_sum fun w hw => ?_
      _ = S.card * ((S.card - 1) / 2) := by rw [sum_const, smul_eq_mul]
    let Bw := B.filter fun c => w ∈ ctx.bOf c
    have hdisj : (Bw : Set (Fin 5)).PairwiseDisjoint (fun c => (ctx.bOf c).erase w) := by
      intro c1 hc1 c2 hc2 hne
      rw [Function.onFun, disjoint_left]
      intro x hx1 hx2
      have hxw : x ≠ w := (mem_erase.mp hx1).1
      have hsub : ({w, x} : Finset (Fin 13)) ⊆ ctx.bOf c1 ∩ ctx.bOf c2 := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp hc1)).2, (mem_filter.mp (mem_coe.mp hc2)).2⟩
        · rw [mem_singleton.mp hz]
          exact mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩
      have hne_b : ctx.bOf c1 ≠ ctx.bOf c2 := fun h => hne (ctx.bOf_inj h)
      have := (card_pair hxw.symm).symm.le.trans
        ((card_le_card hsub).trans (ctx.hlin3 (ctx.hbOf_mem c1) (ctx.hbOf_mem c2) hne_b))
      omega
    have hsub : Bw.biUnion (fun c => (ctx.bOf c).erase w) ⊆ S.erase w := by
      intro x hx; obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
      have hcB := (mem_filter.mp hc).1
      exact mem_erase.mpr ⟨(mem_erase.mp hxc).1, (mem_filter.mp hcB).2 (mem_erase.mp hxc).2⟩
    have hle := card_le_card hsub
    rw [card_biUnion hdisj, card_erase_of_mem hw] at hle
    have h2 : ∑ c ∈ Bw, ((ctx.bOf c).erase w).card = 2 * Bw.card := by
      rw [sum_congr rfl fun c hc => by
        rw [card_erase_of_mem (mem_filter.mp hc).2, ctx.card3 (ctx.hbOf_mem c)],
        sum_const, smul_eq_mul, mul_comm]
    rw [h2] at hle; change Bw.card ≤ (S.card - 1) / 2; omega
  omega


lemma S_inact_6_n0_eq_0 (ctx : Bal6Ctx)
    (hAct6 : ctx.Act.card = 6) (hOut_sub : ctx.Out ⊆ ctx.Act)
    (hB4 : 4 ≤ (univ.filter fun c : Fin 5 => ctx.bOf c ⊆ (univ.erase ctx.v0) \ ctx.Act).card) :
    ∀ k0 : Fin 5, ¬ ((ctx.sOf k0).erase ctx.v0 ⊆ ctx.Act) := by
  intro k0 hk0
  let S := (univ.erase ctx.v0) \ ctx.Act
  let B := univ.filter fun c : Fin 5 => ctx.bOf c ⊆ S
  change 4 ≤ B.card at hB4
  have hAct_sub : ctx.Act ⊆ univ.erase ctx.v0 := fun v hv =>
    mem_erase.mpr ⟨fun h => ctx.v0_notMem_Act (h ▸ hv), mem_univ _⟩
  have hS6 : S.card = 6 := by
    have h := card_sdiff_add_card_eq_card hAct_sub
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hAct6] at h
    change S.card + 6 = 12 at h; omega
  have hS_Vstar : S ⊆ ctx.Vstar := fun v hv => by
    by_contra hV
    have hvOut : v ∈ ctx.Out := mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hV⟩
    exact (mem_sdiff.mp hv).2 (hOut_sub hvOut)
  -- At least 2 distinct stars k1, k2 ≠ k0 lie completely inside S.
  let FullS := (univ.erase k0).filter fun k : Fin 5 => (ctx.sOf k).erase ctx.v0 ⊆ S
  have hFullS_ge2 : 2 ≤ FullS.card := by
    have hS_sum : ∑ k ∈ univ.erase k0, (S ∩ (ctx.sOf k).erase ctx.v0).card = 6 := by
      have hbi : S = (univ.erase k0).biUnion (fun k => S ∩ (ctx.sOf k).erase ctx.v0) := by
        ext v; simp only [mem_biUnion, mem_inter, mem_erase, mem_univ, and_true]
        constructor
        · intro hv
          obtain ⟨k, _, hvk⟩ := mem_biUnion.mp (hS_Vstar hv)
          have hne : k ≠ k0 := fun h => (mem_sdiff.mp hv).2 (hk0 (h ▸ hvk))
          exact ⟨k, hne, hv, (mem_erase.mp hvk).1, (mem_erase.mp hvk).2⟩
        · rintro ⟨_, _, hv, _⟩; exact hv
      have hdisj : (↑(univ.erase k0) : Set (Fin 5)).PairwiseDisjoint (fun k => S ∩ (ctx.sOf k).erase ctx.v0) := by
        intro a _ b _ hab
        exact (ctx.star_disj hab).mono inter_subset_right inter_subset_right
      have hcard := congrArg Finset.card hbi
      rw [hS6, card_biUnion hdisj] at hcard; exact hcard.symm
    have hub : ∑ k ∈ univ.erase k0, (S ∩ (ctx.sOf k).erase ctx.v0).card ≤ FullS.card + 4 := by
      have hpt : ∀ k ∈ univ.erase k0,
          (S ∩ (ctx.sOf k).erase ctx.v0).card ≤ 1 + if k ∈ FullS then 1 else 0 := fun k hk => by
        have hle2 : (S ∩ (ctx.sOf k).erase ctx.v0).card ≤ 2 := by
          have := card_le_card (inter_subset_right (s₁ := S) (s₂ := (ctx.sOf k).erase ctx.v0))
          rw [card_erase_of_mem (ctx.hsOf_v0 k), ctx.card3 (ctx.hsOf_mem k)] at this; exact this
        by_cases hF : k ∈ FullS
        · rw [if_pos hF]; omega
        · rw [if_neg hF]
          by_contra hgt
          have h2 : (S ∩ (ctx.sOf k).erase ctx.v0).card = 2 := by omega
          have heq : S ∩ (ctx.sOf k).erase ctx.v0 = (ctx.sOf k).erase ctx.v0 :=
            eq_of_subset_of_card_le inter_subset_right (by
              rw [h2, card_erase_of_mem (ctx.hsOf_v0 k), ctx.card3 (ctx.hsOf_mem k)])
          exact hF (mem_filter.mpr ⟨hk, heq ▸ inter_subset_left⟩)
      calc ∑ k ∈ univ.erase k0, (S ∩ (ctx.sOf k).erase ctx.v0).card
          ≤ ∑ k ∈ univ.erase k0, (1 + if k ∈ FullS then 1 else 0) := sum_le_sum hpt
        _ = (univ.erase k0).card + ((univ.erase k0) ∩ FullS).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite_mem, sum_const, smul_eq_mul, mul_one]
        _ = 4 + FullS.card := by
            rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
              inter_eq_right.mpr (filter_subset _ _)]
        _ = FullS.card + 4 := add_comm _ _
    omega
  obtain ⟨k1, hk1, k2, hk2, hk12⟩ := one_lt_card.mp (by omega : 1 < FullS.card)
  have hk1S : (ctx.sOf k1).erase ctx.v0 ⊆ S := (mem_filter.mp hk1).2
  have hk2S : (ctx.sOf k2).erase ctx.v0 ⊆ S := (mem_filter.mp hk2).2
  -- Pick one of {k1, k2} that lies in B (since B.card ≥ 4 out of 5).
  have h12_in_B : k1 ∈ B ∨ k2 ∈ B := by
    by_contra hnot; push Not at hnot
    have hsub : B ⊆ (univ : Finset (Fin 5)) \ {k1, k2} := fun c hc =>
      mem_sdiff.mpr ⟨mem_univ _, by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hnot.1 (h ▸ hc), fun h => hnot.2 (h ▸ hc)⟩⟩
    have h1 := card_le_card hsub
    have h2 := card_sdiff_add_card_eq_card (subset_univ ({k1, k2} : Finset (Fin 5)))
    rw [card_univ, Fintype.card_fin, card_pair hk12] at h2; omega
  -- Swap k1, k2 WLOG so k1 ∈ B.
  suffices hcontra : ∀ a b : Fin 5, a ≠ b →
      (ctx.sOf a).erase ctx.v0 ⊆ S → (ctx.sOf b).erase ctx.v0 ⊆ S → a ∈ B → False by
    rcases h12_in_B with h1 | h2
    · exact hcontra k1 k2 hk12 hk1S hk2S h1
    · exact hcontra k2 k1 hk12.symm hk2S hk1S h2
  intro a b hab haS hbS haB
  let Uab := (ctx.sOf a).erase ctx.v0 ∪ (ctx.sOf b).erase ctx.v0
  let R := S \ Uab
  have hUab_sub : Uab ⊆ S := union_subset haS hbS
  have hUab4 : Uab.card = 4 := by
    rw [card_union_of_disjoint (ctx.star_disj hab),
      card_erase_of_mem (ctx.hsOf_v0 a), card_erase_of_mem (ctx.hsOf_v0 b),
      ctx.card3 (ctx.hsOf_mem a), ctx.card3 (ctx.hsOf_mem b)]
  have hR2 : R.card = 2 := by
    have h := card_sdiff_add_card_eq_card hUab_sub
    change R.card + Uab.card = S.card at h; omega
  -- Lower bound: ∑_{c ∈ B} |bOf c ∩ R| ≥ 2 + (|B| - 1) * 1 ≥ 5.
  have hlb_a : 2 ≤ (ctx.bOf a ∩ R).card := by
    have hbaS : ctx.bOf a ⊆ S := (mem_filter.mp haB).2
    have hinter : ctx.bOf a ∩ Uab ⊆ ctx.bOf a ∩ ctx.sOf b := fun x hx => by
      have hxb := (mem_inter.mp hx).1
      rcases mem_union.mp (mem_inter.mp hx).2 with hxa | hxsb
      · exact absurd (mem_erase.mp hxa).2 (disjoint_left.mp (ctx.disj_sOf_bOf a).symm hxb)
      · exact mem_inter.mpr ⟨hxb, (mem_erase.mp hxsb).2⟩
    have hne_ab : ctx.bOf a ≠ ctx.sOf b := fun h => ctx.hbOf_nv0 a (h ▸ ctx.hsOf_v0 b)
    have hle1 := (card_le_card hinter).trans (ctx.hlin3 (ctx.hbOf_mem a) (ctx.hsOf_mem b) hne_ab)
    have hsp := card_sdiff_add_card_inter (ctx.bOf a) Uab
    have heq : ctx.bOf a \ Uab = ctx.bOf a ∩ R := by
      ext x; simp only [mem_sdiff, mem_inter, R]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hbaS h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    rw [heq, ctx.card3 (ctx.hbOf_mem a)] at hsp; omega
  have hlb_all : ∀ c ∈ B, 1 ≤ (ctx.bOf c ∩ R).card := fun c hc => by
    have hbcS : ctx.bOf c ⊆ S := (mem_filter.mp hc).2
    have hinter : ctx.bOf c ∩ Uab ⊆ (ctx.bOf c ∩ ctx.sOf a) ∪ (ctx.bOf c ∩ ctx.sOf b) := fun x hx => by
      have hxb := (mem_inter.mp hx).1
      rcases mem_union.mp (mem_inter.mp hx).2 with hxa | hxsb
      · exact mem_union_left _ (mem_inter.mpr ⟨hxb, (mem_erase.mp hxa).2⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxb, (mem_erase.mp hxsb).2⟩)
    have hne_ca : ctx.bOf c ≠ ctx.sOf a := fun h => ctx.hbOf_nv0 c (h ▸ ctx.hsOf_v0 a)
    have hne_cb : ctx.bOf c ≠ ctx.sOf b := fun h => ctx.hbOf_nv0 c (h ▸ ctx.hsOf_v0 b)
    have hle2 : (ctx.bOf c ∩ Uab).card ≤ 2 :=
      (card_le_card hinter).trans ((card_union_le _ _).trans
        (Nat.add_le_add (ctx.hlin3 (ctx.hbOf_mem c) (ctx.hsOf_mem a) hne_ca)
          (ctx.hlin3 (ctx.hbOf_mem c) (ctx.hsOf_mem b) hne_cb)))
    have hsp := card_sdiff_add_card_inter (ctx.bOf c) Uab
    have heq : ctx.bOf c \ Uab = ctx.bOf c ∩ R := by
      ext x; simp only [mem_sdiff, mem_inter, R]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hbcS h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    rw [heq, ctx.card3 (ctx.hbOf_mem c)] at hsp; omega
  have hlb : 5 ≤ ∑ c ∈ B, (ctx.bOf c ∩ R).card := by
    rw [← add_sum_erase B (fun c => (ctx.bOf c ∩ R).card) haB]
    have hrest : (B.erase a).card ≤ ∑ c ∈ B.erase a, (ctx.bOf c ∩ R).card := by
      calc (B.erase a).card = ∑ _c ∈ B.erase a, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ c ∈ B.erase a, (ctx.bOf c ∩ R).card := sum_le_sum fun c hc => hlb_all c (mem_of_mem_erase hc)
    rw [card_erase_of_mem haB] at hrest; omega
  -- Upper bound: swap sum -> ∑_{w ∈ R} deg_B(w) ≤ 2 * 2 = 4.
  have hub : ∑ c ∈ B, (ctx.bOf c ∩ R).card ≤ 4 := by
    have hswap : ∑ c ∈ B, (ctx.bOf c ∩ R).card = ∑ w ∈ R, (B.filter fun c => w ∈ ctx.bOf c).card := by
      have h1 : ∑ c ∈ B, (ctx.bOf c ∩ R).card = ∑ c ∈ B, ∑ w ∈ R, if w ∈ ctx.bOf c then 1 else 0 :=
        sum_congr rfl fun c _ => by rw [← card_filter, filter_mem_eq_inter, inter_comm]
      rw [h1, sum_comm]
      exact sum_congr rfl fun w _ => by rw [← card_filter]
    rw [hswap]
    calc ∑ w ∈ R, (B.filter fun c => w ∈ ctx.bOf c).card
        ≤ ∑ _w ∈ R, 2 := sum_le_sum fun w hw => ?_
      _ = 4 := by rw [sum_const, smul_eq_mul, hR2]
    have hwS : w ∈ S := (mem_sdiff.mp hw).1
    let Bw := B.filter fun c => w ∈ ctx.bOf c
    have hdisj : (Bw : Set (Fin 5)).PairwiseDisjoint (fun c => (ctx.bOf c).erase w) := by
      intro c1 hc1 c2 hc2 hne
      rw [Function.onFun, disjoint_left]
      intro x hx1 hx2
      have hxw : x ≠ w := (mem_erase.mp hx1).1
      have hsub : ({w, x} : Finset (Fin 13)) ⊆ ctx.bOf c1 ∩ ctx.bOf c2 := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp hc1)).2, (mem_filter.mp (mem_coe.mp hc2)).2⟩
        · rw [mem_singleton.mp hz]
          exact mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩
      have hne_b : ctx.bOf c1 ≠ ctx.bOf c2 := fun h => hne (ctx.bOf_inj h)
      have := (card_pair hxw.symm).symm.le.trans
        ((card_le_card hsub).trans (ctx.hlin3 (ctx.hbOf_mem c1) (ctx.hbOf_mem c2) hne_b))
      omega
    have hsub : Bw.biUnion (fun c => (ctx.bOf c).erase w) ⊆ S.erase w := by
      intro x hx; obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxc).1, (mem_filter.mp (mem_filter.mp hc).1).2 (mem_erase.mp hxc).2⟩
    have hle := card_le_card hsub
    rw [card_biUnion hdisj, card_erase_of_mem hwS, hS6] at hle
    have h2 : ∑ c ∈ Bw, ((ctx.bOf c).erase w).card = 2 * Bw.card := by
      rw [sum_congr rfl fun c hc => by
        rw [card_erase_of_mem (mem_filter.mp hc).2, ctx.card3 (ctx.hbOf_mem c)],
        sum_const, smul_eq_mul, mul_comm]
    rw [h2] at hle; change Bw.card ≤ 2; omega
  omega


lemma card_bOf_in_Sinact_ge (ctx : Bal6Ctx) :
    5 - (∑ v ∈ ctx.Act, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card) ≤
    (univ.filter fun c : Fin 5 => ctx.bOf c ⊆ (univ.erase ctx.v0) \ ctx.Act).card := by
  let S := (univ.erase ctx.v0) \ ctx.Act
  let B := univ.filter fun c : Fin 5 => ctx.bOf c ⊆ S
  have hcomp : (univ \ B).card + B.card = 5 := by
    have h := card_sdiff_add_card_eq_card (subset_univ B)
    rw [card_univ, Fintype.card_fin] at h; exact h
  have hhit : (univ \ B).card ≤ ∑ v ∈ ctx.Act, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card := by
    have hswap : ∑ v ∈ ctx.Act, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card =
        ∑ c : Fin 5, (ctx.Act ∩ ctx.bOf c).card := by
      have h1 : ∑ v ∈ ctx.Act, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card =
          ∑ v ∈ ctx.Act, ∑ c : Fin 5, if v ∈ ctx.bOf c then 1 else 0 :=
        sum_congr rfl fun v _ => card_filter _ _
      rw [h1, sum_comm]
      exact sum_congr rfl fun c _ => by rw [← card_filter, filter_mem_eq_inter]
    rw [hswap]
    calc (univ \ B).card
        = ∑ _c ∈ univ \ B, 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ c ∈ univ \ B, (ctx.Act ∩ ctx.bOf c).card := sum_le_sum fun c hc => by
          have hnB : c ∉ B := (mem_sdiff.mp hc).2
          have hnsub : ¬ ctx.bOf c ⊆ S := fun h => hnB (mem_filter.mpr ⟨mem_univ _, h⟩)
          rw [not_subset] at hnsub
          obtain ⟨v, hvb, hvnS⟩ := hnsub
          have hv0 : v ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c (h ▸ hvb)
          have hvA : v ∈ ctx.Act := by
            by_contra hnA; exact hvnS (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnA⟩)
          exact card_pos.mpr ⟨v, mem_inter.mpr ⟨hvA, hvb⟩⟩
      _ ≤ ∑ c : Fin 5, (ctx.Act ∩ ctx.bOf c).card := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  change 5 - _ ≤ B.card; omega

set_option maxHeartbeats 800000 in


lemma close_H2_q5 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {S : Fin 13 → Finset (Fin 5)} {F : Finset (Fin 5)}
    (ht2_sub : tight2 ⊆ ctx.Act) (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (ht2_card : tight2.card = min 2 ctx.Act.card)
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    (hScard : ∀ v, (S v).card = ctx.need5 tight2 M5 v)
    (_hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v))
    (hFge2 : 2 ≤ F.card)
    (hFfrag : ∀ c ∈ F, (univ.filter fun v => c ∈ S v).card = 3 ∧ ∀ v, c ∈ S v → ctx.isWeakM5 tight2 M5 v c)
    (hFclosed : ∀ c ∈ F, ∀ v, c ∈ S v → S v ⊆ F)
    (hsum15 : ∑ v : Fin 13, ctx.need5 tight2 M5 v = 15) : False := by
  have hAct_ge3 : 3 ≤ ctx.Act.card := by
    obtain ⟨c0, hc0F⟩ := card_pos.mp (by omega : 0 < F.card)
    have hsub : (univ.filter fun v => c0 ∈ S v) ⊆ ctx.Act := fun v hv => by
      by_contra h
      have h0 : (S v).card = 0 := by rw [hScard v]; simp [need5, h]
      have hpos : 0 < (S v).card := card_pos.mpr ⟨c0, (mem_filter.mp hv).2⟩
      omega
    exact (hFfrag c0 hc0F).1 ▸ card_le_card hsub
  have ht2_eq2 : tight2.card = 2 := by rw [ht2_card, min_eq_left (by omega)]
  have hraw_lb := ctx.sum_need5_le_raw_minus ht2_sub hM5
  have hraw_le20 := ctx.sum_need_raw_le_20
  have hraw_even := ctx.sum_need_raw_even
  have hraw_cases : ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) = 18 ∨ ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) = 20 := by
    omega
  have hbid := ctx.sum_bOf_deg_act_eq
  let Sinact := (univ.erase ctx.v0) \ ctx.Act
  have hBin : 5 - (∑ v ∈ ctx.Act, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card) ≤
      (univ.filter fun c : Fin 5 => ctx.bOf c ⊆ Sinact).card := ctx.card_bOf_in_Sinact_ge
  have hAct_sub : ctx.Act ⊆ univ.erase ctx.v0 := fun v hv =>
    mem_erase.mpr ⟨fun h => ctx.v0_notMem_Act (h ▸ hv), mem_univ _⟩
  have hAct_part : ctx.Act.card = ctx.A5.card + (ctx.Act ∩ ctx.Ulast).card := by
    have hsp : ctx.Act = ctx.A5 ∪ (ctx.Act ∩ ctx.Ulast) := by
      ext v; simp only [mem_union, mem_inter, A5, ctx.mem_W5'_iff]
      constructor
      · intro hv
        have hv0 : v ≠ ctx.v0 := fun h => ctx.v0_notMem_Act (h ▸ hv)
        by_cases hU : v ∈ ctx.Ulast
        · exact Or.inr ⟨hv, hU⟩
        · exact Or.inl ⟨hv, hv0, hU⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj : Disjoint ctx.A5 (ctx.Act ∩ ctx.Ulast) :=
      disjoint_left.mpr fun v h1 h2 => (ctx.mem_W5'_iff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    rw [← card_union_of_disjoint hdisj, ← hsp]
  have hSinact_card : Sinact.card + ctx.Act.card = 12 := by
    have h := card_sdiff_add_card_eq_card hAct_sub
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h; exact h
  have hOutA_le2 : (ctx.Out ∩ ctx.Act).card ≤ 2 :=
    (card_le_card inter_subset_left).trans_eq ctx.card_Out
  -- Eliminate sum_raw = 18 first.
  have hraw20 : ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) = 20 := by
    rcases hraw_cases with h18 | h20
    · exfalso
      have hAM_le1 : (ctx.A5 ∩ M5.biUnion id).card ≤ 1 := by omega
      have hA5_sub_M : ctx.A5 ⊆ M5.biUnion id := by
        have hsd_le1 := ctx.A5_sdiff_VM5_le_1 hM5 hmax
        by_contra hnsub
        have hsd_eq1 : (ctx.A5 \ M5.biUnion id).card = 1 := by
          have hpos : 0 < (ctx.A5 \ M5.biUnion id).card := by rw [card_pos, sdiff_nonempty]; exact hnsub
          omega
        rcases ctx.A5_sdiff_VM5_cases hM5 hmax hsd_eq1 with hge4 | ⟨hA5_3, _, _, _, _, _, _, _, _, _⟩
        · omega
        · have := card_sdiff_add_card_inter ctx.A5 (M5.biUnion id); omega
      have hA5_le1 : ctx.A5.card ≤ 1 := by rw [← inter_eq_left.mpr hA5_sub_M]; exact hAM_le1
      have hAU_le6 : (ctx.Act ∩ ctx.Ulast).card ≤ 6 :=
        (card_le_card inter_subset_right).trans_eq ctx.card_Ulast
      have hAU_ge5 : 5 ≤ (ctx.Act ∩ ctx.Ulast).card := by omega
      have hA5_eq1 : ctx.A5.card = 1 := by omega
      have hbnd := ctx.card_bOf_subset_bound Sinact
      have hAU_cases : (ctx.Act ∩ ctx.Ulast).card = 5 ∨ (ctx.Act ∩ ctx.Ulast).card = 6 := by omega
      rcases hAU_cases with h5 | h6
      · have hS6 : Sinact.card = 6 := by omega
        rw [hS6] at hbnd; omega
      · have hS5 : Sinact.card = 5 := by omega
        rw [hS5] at hbnd; omega
    · exact h20
  -- Now sum_raw = 20: A5 ⊆ VM5, |A5| = 3, |Act ∩ Ulast| ≤ 3, Out ⊆ Act, tight2 = Out!
  have hAM_le3 : (ctx.A5 ∩ M5.biUnion id).card ≤ 3 := by omega
  have hA5_sub_M : ctx.A5 ⊆ M5.biUnion id := by
    have hsd_le1 := ctx.A5_sdiff_VM5_le_1 hM5 hmax
    by_contra hnsub
    have hsd_eq1 : (ctx.A5 \ M5.biUnion id).card = 1 := by
      have hpos : 0 < (ctx.A5 \ M5.biUnion id).card := by rw [card_pos, sdiff_nonempty]; exact hnsub
      omega
    rcases ctx.A5_sdiff_VM5_cases hM5 hmax hsd_eq1 with hge4 | ⟨hA5_3, _, _, _, _, _, _, hZ0, _, _⟩
    · omega
    · have hle18 := ctx.sum_need_raw_le_18_of_iso3 hA5_3 hZ0; omega
  have hA5_le3 : ctx.A5.card ≤ 3 := by rw [← inter_eq_left.mpr hA5_sub_M]; exact hAM_le3
  have hA5_ge3 : 3 ≤ ctx.A5.card := (ctx.E5_forces_A5_ge3_and_sum_A5_ge10 hraw20).1
  have hA5_eq3 : ctx.A5.card = 3 := by omega
  have hH4 := ctx.E5_implies_H4_Ulast_ge3 hraw20
  have hAU_le3 : (ctx.Act ∩ ctx.Ulast).card ≤ 3 := by
    let H4 := (univ.erase ctx.v0).filter fun v => 4 ≤ ctx.d3 v
    have hdisj : Disjoint (ctx.Act ∩ ctx.Ulast) (ctx.Ulast ∩ H4) :=
      disjoint_left.mpr fun v h1 h2 => by
        have := (mem_filter.mp (mem_inter.mp h1).1).2
        have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
    have hsub : (ctx.Act ∩ ctx.Ulast) ∪ (ctx.Ulast ∩ H4) ⊆ ctx.Ulast :=
      union_subset inter_subset_right inter_subset_left
    have := (card_le_card hsub).trans_eq ctx.card_Ulast
    rw [card_union_of_disjoint hdisj] at this
    change 3 ≤ (ctx.Ulast ∩ H4).card at hH4; omega
  have hOutA_eq2 : (ctx.Out ∩ ctx.Act).card = 2 := by
    by_contra hne2
    have h1 : (ctx.Out ∩ ctx.Act).card = 1 := by omega
    have hAU3 : (ctx.Act ∩ ctx.Ulast).card = 3 := by omega
    have hS6 : Sinact.card = 6 := by omega
    have hbnd := ctx.card_bOf_subset_bound Sinact
    rw [hS6] at hbnd; omega
  have hOut_sub_Act : ctx.Out ⊆ ctx.Act := by
    have heq : ctx.Out ∩ ctx.Act = ctx.Out :=
      eq_of_subset_of_card_le inter_subset_left (by rw [ctx.card_Out, hOutA_eq2])
    exact heq ▸ inter_subset_right
  have ht2_eq_Out : tight2 = ctx.Out := eq_of_subset_of_card_le
    (fun v hv => hOA (mem_inter.mpr ⟨hv, hOut_sub_Act hv⟩))
    (by rw [ht2_eq2, ctx.card_Out]) |>.symm
  -- Exact need5 formula on every v ∈ Act!
  have hneed_exact : ∀ v ∈ ctx.Act,
      ctx.need5 tight2 M5 v + 2 * (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card =
      (if v ∈ ctx.Ulast then 2 else 3) + (if v ∈ ctx.Out then 1 else 0) := by
    intro v hv
    have hv0 : v ≠ ctx.v0 := fun h => ctx.v0_notMem_Act (h ▸ hv)
    have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hv).2
    have hdec := ctx.d3_eq_decomp hv0
    rw [ctx.star_filter_card_eq hv0] at hdec
    have hV_iff : v ∈ ctx.Vstar ↔ v ∉ ctx.Out :=
      ⟨fun hV hO => (mem_sdiff.mp hO).2 hV,
       fun hno => by by_contra hV; exact hno (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩)⟩
    have hvM_iff : v ∈ M5.biUnion id ↔ v ∉ ctx.Ulast := by
      constructor
      · intro hM hU
        obtain ⟨e, heM, hve⟩ := mem_biUnion.mp hM
        exact (mem_sdiff.mp ((ctx.mem_M5_props hM5 heM).2.2 hve)).2 hU
      · intro hnU; exact hA5_sub_M (mem_inter.mpr ⟨hv, ctx.mem_W5'_iff.mpr ⟨hv0, hnU⟩⟩)
    simp only [need5, if_pos hv, ht2_eq_Out]
    by_cases hU : v ∈ ctx.Ulast <;> by_cases hO : v ∈ ctx.Out
    · have hnV : v ∉ ctx.Vstar := fun h => (hV_iff.mp h) hO
      have hnM : v ∉ M5.biUnion id := fun h => (hvM_iff.mp h) hU
      simp only [if_pos hU, if_pos hO, if_neg hnV, if_neg hnM] at hdec ⊢; omega
    · have hV : v ∈ ctx.Vstar := hV_iff.mpr hO
      have hnM : v ∉ M5.biUnion id := fun h => (hvM_iff.mp h) hU
      simp only [if_pos hU, if_neg hO, if_pos hV, if_neg hnM] at hdec ⊢; omega
    · have hnV : v ∉ ctx.Vstar := fun h => (hV_iff.mp h) hO
      have hM : v ∈ M5.biUnion id := hvM_iff.mpr hU
      simp only [if_neg hU, if_pos hO, if_neg hnV, if_pos hM] at hdec ⊢; omega
    · have hV : v ∈ ctx.Vstar := hV_iff.mpr hO
      have hM : v ∈ M5.biUnion id := hvM_iff.mpr hU
      simp only [if_neg hU, if_neg hO, if_pos hV, if_pos hM] at hdec ⊢; omega
  -- Helper: if c ∈ F and bOf c ⊆ Sinact, then all vertices of A(c) ∩ Vstar share a SINGLE star!
  have hsingle_star : ∀ c ∈ F, ctx.bOf c ⊆ Sinact →
      ∀ u ∈ (univ.filter fun v => c ∈ S v) ∩ ctx.Vstar,
      ∀ w ∈ (univ.filter fun v => c ∈ S v) ∩ ctx.Vstar,
      ∀ ku kw : Fin 5, u ∈ (ctx.sOf ku).erase ctx.v0 → w ∈ (ctx.sOf kw).erase ctx.v0 → ku = kw := by
    intro c hcF hbcS u hu w hw ku kw huku hwkw
    by_contra hne
    have huS : c ∈ S u := (mem_filter.mp (mem_inter.mp hu).1).2
    have hwS : c ∈ S w := (mem_filter.mp (mem_inter.mp hw).1).2
    have hu_wk := (hFfrag c hcF).2 u huS
    have hw_wk := (hFfrag c hcF).2 w hwS
    have hku_ne_c : ku ≠ c := fun h => hu_wk.1 (mem_union_left _ (h ▸ (mem_erase.mp huku).2))
    have hkw_ne_c : kw ≠ c := fun h => hw_wk.1 (mem_union_left _ (h ▸ (mem_erase.mp hwkw).2))
    have hbO0 : (ctx.bOf c ∩ ctx.Out).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro o ho; exact (mem_sdiff.mp (hbcS (mem_inter.mp ho).1)).2 (hOut_sub_Act (mem_inter.mp ho).2)
    have hsw := (ctx.bOf_starWeak_bound c).2
    rw [hbO0] at hsw
    have h3sub : ({c, ku, kw} : Finset (Fin 5)) ⊆
        univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c) := by
      intro k hk; simp only [mem_insert, mem_singleton] at hk
      rcases hk with hkc | h1 | h2
      · rw [hkc]; exact (ctx.bOf_starWeak_bound c).1
      · rw [h1]; exact mem_filter.mpr ⟨mem_univ _, ctx.weak_star_disj_bOf huku hu_wk⟩
      · rw [h2]; exact mem_filter.mpr ⟨mem_univ _, ctx.weak_star_disj_bOf hwkw hw_wk⟩
    have h3c : ({c, ku, kw} : Finset (Fin 5)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hku_ne_c.symm, hkw_ne_c.symm]), card_pair hne]
    have := card_le_card h3sub; rw [h3c] at this; omega
  -- Helper: load(c) = 3 for all c : Fin 5 (since sum_need5 = 15 and load ≤ 3? Actually check!)
  -- Wait: we didn't pass hload3! Instead we only need: ∑ v ∈ Act, need5 v = 15.
  -- Split on F.card = 4 first (works for both |Act|=5 and |Act|=6!).
  by_cases hF4 : F.card = 4
  · have hAct_le6 : ctx.Act.card ≤ 6 := by omega
    obtain ⟨c4, hc4nF, hFeq⟩ : ∃ c4 : Fin 5, c4 ∉ F ∧ F = univ.erase c4 := by
      have h1 : (univ \ F).card = 1 := by
        have h := card_sdiff_add_card_eq_card (subset_univ F)
        rw [card_univ, Fintype.card_fin, hF4] at h; omega
      obtain ⟨c4, hc4eq⟩ := card_eq_one.mp h1
      have hc4m : c4 ∈ univ \ F := hc4eq ▸ mem_singleton_self c4
      refine ⟨c4, (mem_sdiff.mp hc4m).2, ?_⟩
      ext k; simp only [mem_erase, mem_univ, and_true]
      constructor
      · intro hk h; exact (mem_sdiff.mp hc4m).2 (h ▸ hk)
      · intro hne; by_contra hnF
        have : k ∈ univ \ F := mem_sdiff.mpr ⟨mem_univ _, hnF⟩
        rw [hc4eq, mem_singleton] at this; exact hne this
    let VF := univ.filter fun v : Fin 13 => ∃ c ∈ F, c ∈ S v
    have hVF_sub_Act : VF ⊆ ctx.Act := fun v hv => by
      obtain ⟨c, _, hvc⟩ := (mem_filter.mp hv).2
      by_contra h; have h0 : (S v).card = 0 := by rw [hScard v]; simp [need5, h]
      have := card_pos.mpr ⟨c, hvc⟩; omega
    have hVF_sum : ∑ v ∈ VF, ctx.need5 tight2 M5 v = 12 := by
      have h1 : ∑ v ∈ VF, (S v).card = ∑ c ∈ F, (univ.filter fun v => c ∈ S v).card := by
        have h2 : ∑ v ∈ VF, (S v).card = ∑ v ∈ VF, ∑ c ∈ F, if c ∈ S v then 1 else 0 :=
          sum_congr rfl fun v hv => by
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr]
            obtain ⟨c, hcF, hvc⟩ := (mem_filter.mp hv).2
            exact hFclosed c hcF v hvc
        rw [h2, sum_comm]
        refine sum_congr rfl fun c hcF => ?_
        rw [← card_filter]; congr 1; ext v
        simp only [mem_filter, mem_univ, true_and, VF]
        exact ⟨fun ⟨_, hvc⟩ => hvc, fun hvc => ⟨⟨c, hcF, hvc⟩, hvc⟩⟩
      rw [← sum_congr rfl fun v _ => hScard v, h1,
        sum_congr rfl fun c hc => (hFfrag c hc).1, sum_const, smul_eq_mul, hF4]
    have hA4_disj : Disjoint VF (univ.filter fun v => c4 ∈ S v) :=
      disjoint_left.mpr fun v h1 h2 => by
        obtain ⟨c, hcF, hvc⟩ := (mem_filter.mp h1).2
        exact hc4nF (hFclosed c hcF v hvc (mem_filter.mp h2).2)
    have hA4_card : (univ.filter fun v => c4 ∈ S v).card = 3 := by
      have htot : ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card = 15 := by
        have hswap : ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card = ∑ v : Fin 13, (S v).card := by
          have h1 : ∀ c : Fin 5, (univ.filter fun v => c ∈ S v).card = ∑ v : Fin 13, if c ∈ S v then 1 else 0 :=
            fun c => card_filter _ _
          rw [sum_congr rfl fun c _ => h1 c, sum_comm]
          exact sum_congr rfl fun v _ => by rw [← card_filter, filter_mem_eq_inter, univ_inter]
        rw [hswap, sum_congr rfl fun v _ => hScard v, hsum15]
      rw [← add_sum_erase univ (fun c => (univ.filter fun v => c ∈ S v).card) (mem_univ c4), ← hFeq,
        sum_congr rfl fun c hc => (hFfrag c hc).1, sum_const, smul_eq_mul, hF4] at htot
      omega
    have hA4_sub_Act : (univ.filter fun v => c4 ∈ S v) ⊆ ctx.Act := fun v hv => by
      by_contra h; have h0 : (S v).card = 0 := by rw [hScard v]; simp [need5, h]
      have := card_pos.mpr ⟨c4, (mem_filter.mp hv).2⟩; omega
    have hVF_le3 : VF.card ≤ 3 := by
      have := card_le_card (union_subset hVF_sub_Act hA4_sub_Act)
      rw [card_union_of_disjoint hA4_disj, hA4_card] at this; omega
    -- Every v ∈ VF has need5 v ≤ 3 unless v ∈ Out (at most 2 vertices, need5 ≤ 4)!
    have hVF_ub : ∑ v ∈ VF, ctx.need5 tight2 M5 v ≤ 3 * VF.card + (VF ∩ ctx.Out).card := by
      calc ∑ v ∈ VF, ctx.need5 tight2 M5 v
          ≤ ∑ v ∈ VF, (3 + if v ∈ ctx.Out then 1 else 0) := sum_le_sum fun v hv => by
            have hex := hneed_exact v (hVF_sub_Act hv)
            by_cases hU : v ∈ ctx.Ulast <;> by_cases hO : v ∈ ctx.Out
            · simp only [if_pos hU, if_pos hO] at hex ⊢; omega
            · simp only [if_pos hU, if_neg hO] at hex ⊢; omega
            · simp only [if_neg hU, if_pos hO] at hex ⊢; omega
            · simp only [if_neg hU, if_neg hO] at hex ⊢; omega
        _ = 3 * VF.card + (VF ∩ ctx.Out).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm _ 3, sum_ite_mem, sum_const, smul_eq_mul, mul_one]
    have hVFO_le2 : (VF ∩ ctx.Out).card ≤ 2 := (card_le_card inter_subset_right).trans_eq ctx.card_Out
    omega
  -- Now F.card ∈ {2, 3, 5}. Split into Subcase 20a (|Act ∩ Ulast| = 3, ∑ bOf_deg = 1) vs Subcase 20b (|Act ∩ Ulast| = 2, ∑ bOf_deg = 0).
  have h20ab : ((ctx.Act ∩ ctx.Ulast).card = 3 ∧
      ∑ v ∈ ctx.Act, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card = 1) ∨
      ((ctx.Act ∩ ctx.Ulast).card = 2 ∧
      ∑ v ∈ ctx.Act, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card = 0) := by
    omega
  rcases h20ab with ⟨hAU3, hbdeg1⟩ | ⟨hAU2, hbdeg0⟩
  · -- Subcase 20a: |Act| = 6, ∑ bOf_deg = 1, n_0 = 0!
    have hAct6 : ctx.Act.card = 6 := by omega
    have hB4 : 4 ≤ (univ.filter fun c : Fin 5 => ctx.bOf c ⊆ Sinact).card := by omega
    have hn0 := ctx.S_inact_6_n0_eq_0 hAct6 hOut_sub_Act hB4
    -- For EVERY c ∈ F with bOf c ⊆ Sinact, |A(c) ∩ Vstar| ≤ 1, so Out ⊆ A(c)!
    have hOut_in_Ac : ∀ c ∈ F, ctx.bOf c ⊆ Sinact → ctx.Out ⊆ univ.filter fun v => c ∈ S v := by
      intro c hcF hbcS
      have hAV_le1 : ((univ.filter fun v => c ∈ S v) ∩ ctx.Vstar).card ≤ 1 := by
        rw [card_le_one]
        intro u hu w hw
        obtain ⟨ku, _, huku⟩ := mem_biUnion.mp (mem_inter.mp hu).2
        obtain ⟨kw, _, hwkw⟩ := mem_biUnion.mp (mem_inter.mp hw).2
        have hkeq := hsingle_star c hcF hbcS u hu w hw ku kw huku hwkw
        subst hkeq
        by_contra hne
        apply hn0 ku
        have hpair : ({u, w} : Finset (Fin 13)) = (ctx.sOf ku).erase ctx.v0 :=
          eq_of_subset_of_card_le
            (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact huku; rw [mem_singleton.mp hx]; exact hwkw)
            (by rw [card_erase_of_mem (ctx.hsOf_v0 ku), ctx.card3 (ctx.hsOf_mem ku), card_pair hne])
        rw [← hpair]
        intro x hx; rcases mem_insert.mp hx with hxu | hx
        · rw [hxu]; by_contra hnA
          have h0 : (S u).card = 0 := by rw [hScard u]; simp [need5, hnA]
          have := card_pos.mpr ⟨c, (mem_filter.mp (mem_inter.mp hu).1).2⟩; omega
        · rw [mem_singleton.mp hx]; by_contra hnA
          have h0 : (S w).card = 0 := by rw [hScard w]; simp [need5, hnA]
          have := card_pos.mpr ⟨c, (mem_filter.mp (mem_inter.mp hw).1).2⟩; omega
      have hAc_part : ((univ.filter fun v => c ∈ S v) ∩ ctx.Vstar).card +
          ((univ.filter fun v => c ∈ S v) ∩ ctx.Out).card = 3 := by
        have hsp : (univ.filter fun v => c ∈ S v) =
            ((univ.filter fun v => c ∈ S v) ∩ ctx.Vstar) ∪ ((univ.filter fun v => c ∈ S v) ∩ ctx.Out) := by
          ext v; simp only [mem_union, mem_inter]
          constructor
          · intro hv
            have hv0 : v ≠ ctx.v0 := fun h => ((hFfrag c hcF).2 v (mem_filter.mp hv).2).1 (h ▸ ctx.v0_mem_U5 c)
            by_cases hV : v ∈ ctx.Vstar
            · exact Or.inl ⟨hv, hV⟩
            · exact Or.inr ⟨hv, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩⟩
          · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
        have hdisj : Disjoint ((univ.filter fun v => c ∈ S v) ∩ ctx.Vstar)
            ((univ.filter fun v => c ∈ S v) ∩ ctx.Out) :=
          disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        rw [← card_union_of_disjoint hdisj, ← hsp]; exact (hFfrag c hcF).1
      have hAO_eq2 : ((univ.filter fun v => c ∈ S v) ∩ ctx.Out).card = 2 := by
        have := (card_le_card (inter_subset_right (s₁ := univ.filter fun v => c ∈ S v) (s₂ := ctx.Out))).trans_eq ctx.card_Out
        omega
      have heq : (univ.filter fun v => c ∈ S v) ∩ ctx.Out = ctx.Out :=
        eq_of_subset_of_card_le inter_subset_right (by rw [ctx.card_Out, hAO_eq2])
      exact heq ▸ inter_subset_left
    -- At least F.card - 1 colors in F have bOf c ⊆ Sinact.
    let BF := F.filter fun c => ctx.bOf c ⊆ Sinact
    have hBF_ge : F.card - 1 ≤ BF.card := by
      have h1 : (F \ BF).card ≤ (univ \ (univ.filter fun c : Fin 5 => ctx.bOf c ⊆ Sinact)).card :=
        card_le_card fun c hc => mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hc).2
          (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, (mem_filter.mp h).2⟩)⟩
      have h2 := card_sdiff_add_card_eq_card (subset_univ (univ.filter fun c : Fin 5 => ctx.bOf c ⊆ Sinact))
      rw [card_univ, Fintype.card_fin] at h2
      have h3 := card_sdiff_add_card_eq_card (filter_subset (fun c => ctx.bOf c ⊆ Sinact) F)
      change (F \ BF).card + BF.card = F.card at h3
      omega
    obtain ⟨c0, hc0BF⟩ := card_pos.mp (by omega : 0 < BF.card)
    have hOut_in_c0 := hOut_in_Ac c0 (mem_filter.mp hc0BF).1 (mem_filter.mp hc0BF).2
    -- Every o ∈ Out has c0 ∈ S o, so S o ⊆ F!
    have hOut_sub_F : ∀ o ∈ ctx.Out, S o ⊆ F := fun o ho =>
      hFclosed c0 (mem_filter.mp hc0BF).1 o (mem_filter.mp (hOut_in_c0 ho)).2
    have hF_cases : F.card = 2 ∨ F.card = 3 ∨ F.card = 5 := by
      have hle5 : F.card ≤ 5 := (card_le_card (subset_univ F)).trans (by simp)
      omega
    rcases hF_cases with hF2 | hF3 | hF5
    · -- f = 2: both o ∈ Out have need5 o = |S o| ≤ |F| = 2, forcing bOf_deg o ≥ 1 for both -> sum ≥ 2 > 1!
      have hOut_bdeg : 2 ≤ ∑ v ∈ ctx.Out, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card := by
        calc 2 = ∑ _o ∈ ctx.Out, 1 := by rw [sum_const, smul_eq_mul, ctx.card_Out]
          _ ≤ ∑ o ∈ ctx.Out, (univ.filter fun c : Fin 5 => o ∈ ctx.bOf c).card := sum_le_sum fun o ho => by
              have hle2 : ctx.need5 tight2 M5 o ≤ 2 := by
                rw [← hScard o]; exact (card_le_card (hOut_sub_F o ho)).trans_eq hF2
              have hex := hneed_exact o (hOut_sub_Act ho)
              by_cases hU : o ∈ ctx.Ulast
              · simp only [if_pos ho, if_pos hU] at hex; omega
              · simp only [if_pos ho, if_neg hU] at hex; omega
      have hle1 : ∑ v ∈ ctx.Out, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card ≤
          ∑ v ∈ ctx.Act, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card :=
        sum_le_sum_of_subset hOut_sub_Act
      omega
    · -- f = 3: Out ⊆ V_F, V_{univ \ F} ⊆ Act \ Out has sum_need5 = 6 (need5 ≤ 2 each) -> |V_{univ\F}| ≥ 3
      -- -> |V_F ∩ Vstar| ≤ 1, so |V_F| ≤ 3, sum_{V_F} = 9 -> need5 = 3 on o1, o2 -> Out ⊆ Ulast -> A5 ⊆ Vstar (3 vertices)
      -- -> ≥ 2 vertices of A5 have need5 = 3 -> both in V_F -> |V_F ∩ Vstar| ≥ 2, contradiction!
      let VF := univ.filter fun v : Fin 13 => ∃ c ∈ F, c ∈ S v
      let VG := univ.filter fun v : Fin 13 => ∃ c ∈ univ \ F, c ∈ S v
      have hdisj_FG : Disjoint VF VG := disjoint_left.mpr fun v h1 h2 => by
        obtain ⟨c1, hc1F, hvc1⟩ := (mem_filter.mp h1).2
        obtain ⟨c2, hc2nF, hvc2⟩ := (mem_filter.mp h2).2
        exact (mem_sdiff.mp hc2nF).2 (hFclosed c1 hc1F v hvc1 hvc2)
      have hVF_sub_Act : VF ⊆ ctx.Act := fun v hv => by
        obtain ⟨c, _, hvc⟩ := (mem_filter.mp hv).2
        by_contra h; have h0 : (S v).card = 0 := by rw [hScard v]; simp [need5, h]
        have := card_pos.mpr ⟨c, hvc⟩; omega
      have hVG_sub_Act : VG ⊆ ctx.Act := fun v hv => by
        obtain ⟨c, _, hvc⟩ := (mem_filter.mp hv).2
        by_contra h; have h0 : (S v).card = 0 := by rw [hScard v]; simp [need5, h]
        have := card_pos.mpr ⟨c, hvc⟩; omega
      have hVF_sum : ∑ v ∈ VF, ctx.need5 tight2 M5 v = 9 := by
        have h1 : ∑ v ∈ VF, (S v).card = ∑ c ∈ F, (univ.filter fun v => c ∈ S v).card := by
          have h2 : ∑ v ∈ VF, (S v).card = ∑ v ∈ VF, ∑ c ∈ F, if c ∈ S v then 1 else 0 :=
            sum_congr rfl fun v hv => by
              rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr]
              obtain ⟨c, hcF, hvc⟩ := (mem_filter.mp hv).2
              exact hFclosed c hcF v hvc
          rw [h2, sum_comm]
          refine sum_congr rfl fun c hcF => ?_
          rw [← card_filter]; congr 1; ext v
          simp only [mem_filter, mem_univ, true_and, VF]
          exact ⟨fun ⟨_, hvc⟩ => hvc, fun hvc => ⟨⟨c, hcF, hvc⟩, hvc⟩⟩
        rw [← sum_congr rfl fun v _ => hScard v, h1,
          sum_congr rfl fun c hc => (hFfrag c hc).1, sum_const, smul_eq_mul, hF3]
      have hVG_sum : ∑ v ∈ VG, ctx.need5 tight2 M5 v = 6 := by
        have hsub : VF ∪ VG ⊆ ctx.Act := union_subset hVF_sub_Act hVG_sub_Act
        have hzero : ∀ v ∈ univ \ (VF ∪ VG), ctx.need5 tight2 M5 v = 0 := fun v hv => by
          rw [← hScard v, card_eq_zero, eq_empty_iff_forall_notMem]
          intro c hvc
          by_cases hcF : c ∈ F
          · exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, c, hcF, hvc⟩))
          · exact (mem_sdiff.mp hv).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c, mem_sdiff.mpr ⟨mem_univ _, hcF⟩, hvc⟩))
        have htot : ∑ v : Fin 13, ctx.need5 tight2 M5 v =
            ∑ v ∈ VF, ctx.need5 tight2 M5 v + ∑ v ∈ VG, ctx.need5 tight2 M5 v := by
          rw [← sum_union hdisj_FG, ← sum_sdiff (subset_univ (VF ∪ VG))]
          rw [sum_eq_zero hzero, zero_add]
        omega
      have hVG_le2 : ∀ v ∈ VG, ctx.need5 tight2 M5 v ≤ 2 := fun v hv => by
        rw [← hScard v]
        have hsub : S v ⊆ univ \ F := fun c hvc => mem_sdiff.mpr ⟨mem_univ _, fun hcF =>
          disjoint_left.mp hdisj_FG (mem_filter.mpr ⟨mem_univ _, c, hcF, hvc⟩) hv⟩
        have h2 := card_sdiff_add_card_eq_card (subset_univ F)
        rw [card_univ, Fintype.card_fin, hF3] at h2
        exact (card_le_card hsub).trans (by omega)
      have hVG_ge3 : 3 ≤ VG.card := by
        have h6 : ∑ v ∈ VG, ctx.need5 tight2 M5 v ≤ 2 * VG.card := by
          calc ∑ v ∈ VG, ctx.need5 tight2 M5 v ≤ ∑ _v ∈ VG, 2 := sum_le_sum hVG_le2
            _ = 2 * VG.card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      have hVF_le3 : VF.card ≤ 3 := by
        have := card_le_card (union_subset hVF_sub_Act hVG_sub_Act)
        rw [card_union_of_disjoint hdisj_FG, hAct6] at this; omega
      have hVF_le3_v : ∀ v ∈ VF, ctx.need5 tight2 M5 v ≤ 3 := fun v hv => by
        rw [← hScard v]
        obtain ⟨c, hcF, hvc⟩ := (mem_filter.mp hv).2
        exact (card_le_card (hFclosed c hcF v hvc)).trans_eq hF3
      have hVF_eq3_v : ∀ v ∈ VF, ctx.need5 tight2 M5 v = 3 := by
        intro v hv
        by_contra hne
        have hle2 : ctx.need5 tight2 M5 v ≤ 2 := by have := hVF_le3_v v hv; omega
        have hsum : ∑ u ∈ VF, ctx.need5 tight2 M5 u ≤ 2 + 3 * (VF.card - 1) := by
          rw [← add_sum_erase VF _ hv]
          have hr : ∑ u ∈ VF.erase v, ctx.need5 tight2 M5 u ≤ 3 * (VF.erase v).card := by
            calc ∑ u ∈ VF.erase v, ctx.need5 tight2 M5 u ≤ ∑ _u ∈ VF.erase v, 3 :=
                  sum_le_sum fun u hu => hVF_le3_v u (mem_of_mem_erase hu)
              _ = 3 * (VF.erase v).card := by rw [sum_const, smul_eq_mul, mul_comm]
          rw [card_erase_of_mem hv] at hr; omega
        omega
      have hOut_sub_VF : ctx.Out ⊆ VF := fun o ho =>
        mem_filter.mpr ⟨mem_univ _, c0, (mem_filter.mp hc0BF).1, (mem_filter.mp (hOut_in_c0 ho)).2⟩
      have hOut_sub_Ulast : ctx.Out ⊆ ctx.Ulast := fun o ho => by
        have h3 := hVF_eq3_v o (hOut_sub_VF ho)
        have hex := hneed_exact o (hOut_sub_Act ho)
        by_contra hnU
        simp only [if_pos ho, if_neg hnU] at hex; omega
      -- Since Out ⊆ Ulast, A5 ∩ Out = ∅, so all 3 vertices of A5 are outside Out; at least 2 have bOf_deg = 0 -> need5 = 3 -> in VF!
      have hA5_disj_Out : Disjoint ctx.A5 ctx.Out :=
        disjoint_left.mpr fun v h1 h2 => (ctx.mem_W5'_iff.mp (mem_inter.mp h1).2).2 (hOut_sub_Ulast h2)
      let A5_zero := ctx.A5.filter fun v => (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card = 0
      have hA5z_ge2 : 2 ≤ A5_zero.card := by
        have h1 : (ctx.A5 \ A5_zero).card ≤ ∑ v ∈ ctx.Act, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card := by
          calc (ctx.A5 \ A5_zero).card
              = ∑ _v ∈ ctx.A5 \ A5_zero, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ v ∈ ctx.A5 \ A5_zero, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card := sum_le_sum fun v hv => by
                have hne0 : (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card ≠ 0 := fun h =>
                  (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, h⟩)
                omega
            _ ≤ ∑ v ∈ ctx.Act, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card :=
                sum_le_sum_of_subset ((sdiff_subset).trans inter_subset_left)
        have hsp := card_sdiff_add_card_eq_card (filter_subset (fun v => (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card = 0) ctx.A5)
        change (ctx.A5 \ A5_zero).card + A5_zero.card = ctx.A5.card at hsp
        omega
      have hA5z_sub_VF : A5_zero ⊆ VF := fun v hv => by
        have hvA5 := (mem_filter.mp hv).1
        have hbd0 := (mem_filter.mp hv).2
        have hvAct := (mem_inter.mp hvA5).1
        have hvnU : v ∉ ctx.Ulast := (ctx.mem_W5'_iff.mp (mem_inter.mp hvA5).2).2
        have hvnO : v ∉ ctx.Out := disjoint_left.mp hA5_disj_Out hvA5
        have hex := hneed_exact v hvAct
        simp only [if_neg hvnU, if_neg hvnO, hbd0] at hex
        have h3 : (S v).card = 3 := by rw [hScard v]; omega
        by_contra hnvF
        have hsub : S v ⊆ univ \ F := fun c hvc => mem_sdiff.mpr ⟨mem_univ _, fun hcF =>
          hnvF (mem_filter.mpr ⟨mem_univ _, c, hcF, hvc⟩)⟩
        have h2 := card_sdiff_add_card_eq_card (subset_univ F)
        rw [card_univ, Fintype.card_fin, hF3] at h2
        have := card_le_card hsub; omega
      have h4 : 4 ≤ VF.card := by
        have hsub : ctx.Out ∪ A5_zero ⊆ VF := union_subset hOut_sub_VF hA5z_sub_VF
        have hdisj : Disjoint ctx.Out A5_zero := hA5_disj_Out.symm.mono_right (filter_subset _ _)
        have := card_le_card hsub
        rw [card_union_of_disjoint hdisj, ctx.card_Out] at this; omega
      omega
    · -- f = 5: F = univ, BF.card ≥ 4 -> every o ∈ Out has need5 o ≥ 4 -> bOf_deg o = 0 -> bOf c ∩ Out = ∅ for ALL c -> need5 o ≥ 5 > 4!
      have hFeq : F = univ := eq_univ_of_card F (by rw [hF5, Fintype.card_fin])
      have hBF4 : 4 ≤ BF.card := by omega
      have hOut_ge4 : ∀ o ∈ ctx.Out, 4 ≤ ctx.need5 tight2 M5 o := fun o ho => by
        rw [← hScard o]
        have hsub : BF ⊆ S o := fun c hc =>
          (mem_filter.mp (hOut_in_Ac c (mem_filter.mp hc).1 (mem_filter.mp hc).2 ho)).2
        exact hBF4.trans (card_le_card hsub)
      have hOut_bdeg0 : ∀ o ∈ ctx.Out, (univ.filter fun c : Fin 5 => o ∈ ctx.bOf c).card = 0 := fun o ho => by
        have h4 := hOut_ge4 o ho
        have hex := hneed_exact o (hOut_sub_Act ho)
        by_cases hU : o ∈ ctx.Ulast
        · simp only [if_pos ho, if_pos hU] at hex; omega
        · simp only [if_pos ho, if_neg hU] at hex; omega
      -- Now EVERY c : Fin 5 has bOf c ∩ Out = ∅, so |A(c) ∩ Vstar| ≤ 1, so Out ⊆ A(c) for ALL 5 colors!
      obtain ⟨o1, ho1⟩ := card_pos.mp (by rw [ctx.card_Out]; omega : 0 < ctx.Out.card)
      have h5_le : 5 ≤ (S o1).card := by
        have hsub : (univ : Finset (Fin 5)) ⊆ S o1 := fun c _ => by
          have hbO0 : (ctx.bOf c ∩ ctx.Out).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro o ho
            have h0 := hOut_bdeg0 o (mem_inter.mp ho).2
            have hpos : 0 < (univ.filter fun k : Fin 5 => o ∈ ctx.bOf k).card :=
              card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp ho).1⟩⟩
            omega
          have hcF : c ∈ F := hFeq ▸ mem_univ c
          have hAV_le1 : ((univ.filter fun v => c ∈ S v) ∩ ctx.Vstar).card ≤ 1 := by
            rw [card_le_one]; intro u hu w hw
            obtain ⟨ku, _, huku⟩ := mem_biUnion.mp (mem_inter.mp hu).2
            obtain ⟨kw, _, hwkw⟩ := mem_biUnion.mp (mem_inter.mp hw).2
            have hkeq : ku = kw := by
              by_contra hne
              have hu_wk := (hFfrag c hcF).2 u (mem_filter.mp (mem_inter.mp hu).1).2
              have hw_wk := (hFfrag c hcF).2 w (mem_filter.mp (mem_inter.mp hw).1).2
              have hku_ne_c : ku ≠ c := fun h => hu_wk.1 (mem_union_left _ (h ▸ (mem_erase.mp huku).2))
              have hkw_ne_c : kw ≠ c := fun h => hw_wk.1 (mem_union_left _ (h ▸ (mem_erase.mp hwkw).2))
              have hsw := (ctx.bOf_starWeak_bound c).2
              rw [hbO0] at hsw
              have h3sub : ({c, ku, kw} : Finset (Fin 5)) ⊆
                  univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c) := by
                intro k hk; simp only [mem_insert, mem_singleton] at hk
                rcases hk with hkc | h1 | h2
                · rw [hkc]; exact (ctx.bOf_starWeak_bound c).1
                · rw [h1]; exact mem_filter.mpr ⟨mem_univ _, ctx.weak_star_disj_bOf huku hu_wk⟩
                · rw [h2]; exact mem_filter.mpr ⟨mem_univ _, ctx.weak_star_disj_bOf hwkw hw_wk⟩
              have h3c : ({c, ku, kw} : Finset (Fin 5)).card = 3 := by
                rw [card_insert_of_notMem (by simp [hku_ne_c.symm, hkw_ne_c.symm]), card_pair hne]
              have := card_le_card h3sub; rw [h3c] at this; omega
            subst hkeq; by_contra hne
            apply hn0 ku
            have hpair : ({u, w} : Finset (Fin 13)) = (ctx.sOf ku).erase ctx.v0 :=
              eq_of_subset_of_card_le
                (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact huku; rw [mem_singleton.mp hx]; exact hwkw)
                (by rw [card_erase_of_mem (ctx.hsOf_v0 ku), ctx.card3 (ctx.hsOf_mem ku), card_pair hne])
            rw [← hpair]; intro x hx; rcases mem_insert.mp hx with hxu | hx
            · rw [hxu]; by_contra hnA
              have h0 : (S u).card = 0 := by rw [hScard u]; simp [need5, hnA]
              have := card_pos.mpr ⟨c, (mem_filter.mp (mem_inter.mp hu).1).2⟩; omega
            · rw [mem_singleton.mp hx]; by_contra hnA
              have h0 : (S w).card = 0 := by rw [hScard w]; simp [need5, hnA]
              have := card_pos.mpr ⟨c, (mem_filter.mp (mem_inter.mp hw).1).2⟩; omega
          have hAc_part : ((univ.filter fun v => c ∈ S v) ∩ ctx.Vstar).card +
              ((univ.filter fun v => c ∈ S v) ∩ ctx.Out).card = 3 := by
            have hsp : (univ.filter fun v => c ∈ S v) =
                ((univ.filter fun v => c ∈ S v) ∩ ctx.Vstar) ∪ ((univ.filter fun v => c ∈ S v) ∩ ctx.Out) := by
              ext v; simp only [mem_union, mem_inter]
              constructor
              · intro hv
                have hv0 : v ≠ ctx.v0 := fun h => ((hFfrag c hcF).2 v (mem_filter.mp hv).2).1 (h ▸ ctx.v0_mem_U5 c)
                by_cases hV : v ∈ ctx.Vstar
                · exact Or.inl ⟨hv, hV⟩
                · exact Or.inr ⟨hv, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩⟩
              · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
            have hdisj : Disjoint ((univ.filter fun v => c ∈ S v) ∩ ctx.Vstar)
                ((univ.filter fun v => c ∈ S v) ∩ ctx.Out) :=
              disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
            rw [← card_union_of_disjoint hdisj, ← hsp]; exact (hFfrag c hcF).1
          have hAO_eq2 : ((univ.filter fun v => c ∈ S v) ∩ ctx.Out).card = 2 := by
            have := (card_le_card (inter_subset_right (s₁ := univ.filter fun v => c ∈ S v) (s₂ := ctx.Out))).trans_eq ctx.card_Out
            omega
          have heq : (univ.filter fun v => c ∈ S v) ∩ ctx.Out = ctx.Out :=
            eq_of_subset_of_card_le inter_subset_right (by rw [ctx.card_Out, hAO_eq2])
          have ho1_in : o1 ∈ (univ.filter fun v => c ∈ S v) ∩ ctx.Out := heq.symm ▸ ho1
          exact (mem_filter.mp (mem_inter.mp ho1_in).1).2
        have hle := card_le_card hsub; rw [card_univ, Fintype.card_fin] at hle; exact hle
      have hex := hneed_exact o1 (hOut_sub_Act ho1)
      rw [hScard o1] at h5_le
      by_cases hU : o1 ∈ ctx.Ulast
      · simp only [if_pos ho1, if_pos hU] at hex; omega
      · simp only [if_pos ho1, if_neg hU] at hex; omega
  · -- Subcase 20b: |Act| = 5, ∑ bOf_deg = 0!
    have hAct5 : ctx.Act.card = 5 := by omega
    have hbdeg_zero : ∀ v ∈ ctx.Act, (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card = 0 := fun v hv => by
      have hle := single_le_sum (f := fun u => (univ.filter fun c : Fin 5 => u ∈ ctx.bOf c).card)
        (fun _ _ => Nat.zero_le _) hv
      omega
    have hAll_bOf_Sinact : ∀ c : Fin 5, ctx.bOf c ⊆ Sinact := fun c v hvb => by
      have hv0 : v ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c (h ▸ hvb)
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, fun hvA => ?_⟩
      have h0 := hbdeg_zero v hvA
      have hpos : 0 < (univ.filter fun k : Fin 5 => v ∈ ctx.bOf k).card :=
        card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hvb⟩⟩
      omega
    have hF_cases : F.card = 2 ∨ F.card = 3 ∨ F.card = 5 := by
      have hle5 : F.card ≤ 5 := (card_le_card (subset_univ F)).trans (by simp)
      omega
    rcases hF_cases with hF2 | hF3 | hF5
    · -- f = 2 or f = 3: EVERY v ∈ Act has need5 v ≤ 3, so sum = 15 over 5 vertices forces need5 v = 3 for ALL v ∈ Act!
      -- Impossible since the smaller side of F vs univ \ F has size 2!
      have hmax3 : ∀ v ∈ ctx.Act, ctx.need5 tight2 M5 v ≤ 3 := fun v hv => by
        rw [← hScard v]
        by_cases hVF : ∃ c ∈ F, c ∈ S v
        · obtain ⟨c, hcF, hvc⟩ := hVF
          exact (card_le_card (hFclosed c hcF v hvc)).trans (by omega)
        · push Not at hVF
          have hsub : S v ⊆ univ \ F := fun c hvc => mem_sdiff.mpr ⟨mem_univ _, fun hcF => hVF c hcF hvc⟩
          have h2 := card_sdiff_add_card_eq_card (subset_univ F)
          rw [card_univ, Fintype.card_fin, hF2] at h2
          exact (card_le_card hsub).trans (by omega)
      have hall3 : ∀ v ∈ ctx.Act, ctx.need5 tight2 M5 v = 3 := fun v hv => by
        by_contra hne
        have hle2 : ctx.need5 tight2 M5 v ≤ 2 := by have := hmax3 v hv; omega
        have htot : ∑ u ∈ ctx.Act, ctx.need5 tight2 M5 u = 15 := by
          rw [← hsum15, ← sum_sdiff (subset_univ ctx.Act)]
          have hz : ∑ u ∈ univ \ ctx.Act, ctx.need5 tight2 M5 u = 0 :=
            sum_eq_zero fun u hu => by simp [need5, (mem_sdiff.mp hu).2]
          rw [hz, zero_add]
        rw [← add_sum_erase ctx.Act _ hv] at htot
        have hr : ∑ u ∈ ctx.Act.erase v, ctx.need5 tight2 M5 u ≤ 3 * (ctx.Act.erase v).card := by
          calc ∑ u ∈ ctx.Act.erase v, ctx.need5 tight2 M5 u ≤ ∑ _u ∈ ctx.Act.erase v, 3 :=
                sum_le_sum fun u hu => hmax3 u (mem_of_mem_erase hu)
            _ = 3 * (ctx.Act.erase v).card := by rw [sum_const, smul_eq_mul, mul_comm]
        rw [card_erase_of_mem hv, hAct5] at hr; omega
      obtain ⟨c0, hc0F⟩ := card_pos.mp (by omega : 0 < F.card)
      obtain ⟨v0, hv0c0⟩ := card_pos.mp (by rw [(hFfrag c0 hc0F).1]; omega : 0 < (univ.filter fun v => c0 ∈ S v).card)
      have hv0S : c0 ∈ S v0 := (mem_filter.mp hv0c0).2
      have hv0Act : v0 ∈ ctx.Act := by
        by_contra h; have h0 : (S v0).card = 0 := by rw [hScard v0]; simp [need5, h]
        have := card_pos.mpr ⟨c0, hv0S⟩; omega
      have h3 := hall3 v0 hv0Act
      rw [← hScard v0] at h3
      have hle2 := (card_le_card (hFclosed c0 hc0F v0 hv0S)).trans_eq hF2
      omega
    · have hmax3 : ∀ v ∈ ctx.Act, ctx.need5 tight2 M5 v ≤ 3 := fun v hv => by
        rw [← hScard v]
        by_cases hVF : ∃ c ∈ F, c ∈ S v
        · obtain ⟨c, hcF, hvc⟩ := hVF
          exact (card_le_card (hFclosed c hcF v hvc)).trans (by omega)
        · push Not at hVF
          have hsub : S v ⊆ univ \ F := fun c hvc => mem_sdiff.mpr ⟨mem_univ _, fun hcF => hVF c hcF hvc⟩
          have h2 := card_sdiff_add_card_eq_card (subset_univ F)
          rw [card_univ, Fintype.card_fin, hF3] at h2
          exact (card_le_card hsub).trans (by omega)
      have hall3 : ∀ v ∈ ctx.Act, ctx.need5 tight2 M5 v = 3 := fun v hv => by
        by_contra hne
        have hle2 : ctx.need5 tight2 M5 v ≤ 2 := by have := hmax3 v hv; omega
        have htot : ∑ u ∈ ctx.Act, ctx.need5 tight2 M5 u = 15 := by
          rw [← hsum15, ← sum_sdiff (subset_univ ctx.Act)]
          have hz : ∑ u ∈ univ \ ctx.Act, ctx.need5 tight2 M5 u = 0 :=
            sum_eq_zero fun u hu => by simp [need5, (mem_sdiff.mp hu).2]
          rw [hz, zero_add]
        rw [← add_sum_erase ctx.Act _ hv] at htot
        have hr : ∑ u ∈ ctx.Act.erase v, ctx.need5 tight2 M5 u ≤ 3 * (ctx.Act.erase v).card := by
          calc ∑ u ∈ ctx.Act.erase v, ctx.need5 tight2 M5 u ≤ ∑ _u ∈ ctx.Act.erase v, 3 :=
                sum_le_sum fun u hu => hmax3 u (mem_of_mem_erase hu)
            _ = 3 * (ctx.Act.erase v).card := by rw [sum_const, smul_eq_mul, mul_comm]
        rw [card_erase_of_mem hv, hAct5] at hr; omega
      -- Every v ∈ Act has need5 = 3 -> S v ⊆ F (since |univ \ F| = 2 < 3) -> sum_{F} load = 15 > 9!
      have htotF : ∑ v ∈ ctx.Act, (S v).card ≤ 9 := by
        have hsub : ∀ v ∈ ctx.Act, S v ⊆ F := fun v hv => by
          by_contra hnsub
          have hdisj : ∀ c ∈ F, c ∉ S v := fun c hcF hvc => hnsub (hFclosed c hcF v hvc)
          have hsub2 : S v ⊆ univ \ F := fun c hvc => mem_sdiff.mpr ⟨mem_univ _, fun hcF => hdisj c hcF hvc⟩
          have h2 := card_sdiff_add_card_eq_card (subset_univ F)
          rw [card_univ, Fintype.card_fin, hF3] at h2
          have h3 := hall3 v hv; rw [← hScard v] at h3
          have := card_le_card hsub2; omega
        have h1 : ∑ v ∈ ctx.Act, (S v).card = ∑ c ∈ F, (ctx.Act.filter fun v => c ∈ S v).card := by
          have h2 : ∑ v ∈ ctx.Act, (S v).card = ∑ v ∈ ctx.Act, ∑ c ∈ F, if c ∈ S v then 1 else 0 :=
            sum_congr rfl fun v hv => by rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub v hv)]
          rw [h2, sum_comm]; exact sum_congr rfl fun c _ => by rw [← card_filter]
        rw [h1]
        calc ∑ c ∈ F, (ctx.Act.filter fun v => c ∈ S v).card
            ≤ ∑ c ∈ F, (univ.filter fun v => c ∈ S v).card := sum_le_sum fun c _ =>
              card_le_card (filter_subset_filter _ (subset_univ _))
          _ = 9 := by rw [sum_congr rfl fun c hc => (hFfrag c hc).1, sum_const, smul_eq_mul, hF3]
      have h15 : ∑ v ∈ ctx.Act, (S v).card = 15 := by
        rw [sum_congr rfl fun v _ => hScard v, sum_congr rfl hall3, sum_const, smul_eq_mul, hAct5]
      omega
    · -- f = 5, |Act| = 5, ∑ bOf_deg = 0!
      have hFeq : F = univ := eq_univ_of_card F (by rw [hF5, Fintype.card_fin])
      by_cases hex_full : ∃ k0 : Fin 5, (ctx.sOf k0).erase ctx.v0 ⊆ ctx.Act
      · obtain ⟨k0, hk0⟩ := hex_full
        -- Act \ (Out ∪ (sOf k0).erase v0) has 5 - 2 - 2 = 1 vertex u3 ∈ sOf k3 (k3 ≠ k0) with need5 u3 ≥ 2.
        have hdisj_Ok0 : Disjoint ctx.Out ((ctx.sOf k0).erase ctx.v0) :=
          disjoint_left.mpr fun v hO hs => (mem_sdiff.mp hO).2 (mem_biUnion.mpr ⟨k0, mem_univ _, hs⟩)
        have hrem1 : (ctx.Act \ (ctx.Out ∪ (ctx.sOf k0).erase ctx.v0)).card = 1 := by
          have hsub : ctx.Out ∪ (ctx.sOf k0).erase ctx.v0 ⊆ ctx.Act := union_subset hOut_sub_Act hk0
          have h := card_sdiff_add_card_eq_card hsub
          rw [card_union_of_disjoint hdisj_Ok0, ctx.card_Out,
            card_erase_of_mem (ctx.hsOf_v0 k0), ctx.card3 (ctx.hsOf_mem k0), hAct5] at h; omega
        obtain ⟨u3, hu3eq⟩ := card_eq_one.mp hrem1
        have hu3m : u3 ∈ ctx.Act \ (ctx.Out ∪ (ctx.sOf k0).erase ctx.v0) := hu3eq ▸ mem_singleton_self u3
        have hu3Act := (mem_sdiff.mp hu3m).1
        have hu3_not := (mem_sdiff.mp hu3m).2
        have hu3nO : u3 ∉ ctx.Out := fun h => hu3_not (mem_union_left _ h)
        have hu3ns0 : u3 ∉ (ctx.sOf k0).erase ctx.v0 := fun h => hu3_not (mem_union_right _ h)
        have hu30 : u3 ≠ ctx.v0 := fun h => ctx.v0_notMem_Act (h ▸ hu3Act)
        have hu3V : u3 ∈ ctx.Vstar := by
          by_contra h; exact hu3nO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu30, mem_univ _⟩, h⟩)
        obtain ⟨k3, _, hu3k3⟩ := mem_biUnion.mp hu3V
        have hk30 : k3 ≠ k0 := fun h => hu3ns0 (h ▸ hu3k3)
        have hu3_ge2 : 2 ≤ (S u3).card := by
          rw [hScard u3]
          have hex := hneed_exact u3 hu3Act
          have hbd0 := hbdeg_zero u3 hu3Act
          by_cases hU : u3 ∈ ctx.Ulast
          · simp only [if_neg hu3nO, if_pos hU, hbd0] at hex; omega
          · simp only [if_neg hu3nO, if_neg hU, hbd0] at hex; omega
        have hex_cb : ∃ cb ∈ S u3, cb ≠ k0 := by
          have hne : ((S u3).erase k0).Nonempty := by
            rw [← card_pos]; have := card_erase_le (s := S u3) (a := k0)
            by_cases h : k0 ∈ S u3
            · rw [card_erase_of_mem h]; omega
            · rw [erase_eq_of_notMem h]; omega
          obtain ⟨cb, hcb⟩ := hne
          exact ⟨cb, (mem_erase.mp hcb).2, (mem_erase.mp hcb).1⟩
        obtain ⟨cb, hcbS, hcb_ne_k0⟩ := hex_cb
        have hcbF : cb ∈ F := hFeq ▸ mem_univ cb
        have hu3_wk := (hFfrag cb hcbF).2 u3 hcbS
        have hcb_ne_k3 : cb ≠ k3 := fun h => hu3_wk.1 (mem_union_left _ (h ▸ (mem_erase.mp hu3k3).2))
        have hbO0 : (ctx.bOf cb ∩ ctx.Out).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro o ho; exact (mem_sdiff.mp (hAll_bOf_Sinact cb (mem_inter.mp ho).1)).2 (hOut_sub_Act (mem_inter.mp ho).2)
        have hsw := (ctx.bOf_starWeak_bound cb).2
        rw [hbO0] at hsw
        have h3sub : ({cb, k0, k3} : Finset (Fin 5)) ⊆
            univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf cb) := by
          intro k hk; simp only [mem_insert, mem_singleton] at hk
          rcases hk with hkcb | h1 | h2
          · rw [hkcb]; exact (ctx.bOf_starWeak_bound cb).1
          · rw [h1]; exact mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr fun x hxs hxb =>
              (mem_sdiff.mp (hAll_bOf_Sinact cb hxb)).2 (hk0 hxs)⟩
          · rw [h2]; exact mem_filter.mpr ⟨mem_univ _, ctx.weak_star_disj_bOf hu3k3 hu3_wk⟩
        have h3c : ({cb, k0, k3} : Finset (Fin 5)).card = 3 := by
          rw [card_insert_of_notMem (by simp [hcb_ne_k0, hcb_ne_k3]), card_pair hk30.symm]
        have := card_le_card h3sub; rw [h3c] at this; omega
      · -- No full star in Act -> |A(c) ∩ Vstar| ≤ 1 for all 5 colors -> Out ⊆ A(c) for all 5 -> need5 o ≥ 5 > 4!
        push Not at hex_full
        obtain ⟨o1, ho1⟩ := card_pos.mp (by rw [ctx.card_Out]; omega : 0 < ctx.Out.card)
        have h5_le : 5 ≤ (S o1).card := by
          have hsub : (univ : Finset (Fin 5)) ⊆ S o1 := fun c _ => by
            have hcF : c ∈ F := hFeq ▸ mem_univ c
            have hAV_le1 : ((univ.filter fun v => c ∈ S v) ∩ ctx.Vstar).card ≤ 1 := by
              rw [card_le_one]; intro u hu w hw
              obtain ⟨ku, _, huku⟩ := mem_biUnion.mp (mem_inter.mp hu).2
              obtain ⟨kw, _, hwkw⟩ := mem_biUnion.mp (mem_inter.mp hw).2
              have hkeq := hsingle_star c hcF (hAll_bOf_Sinact c) u hu w hw ku kw huku hwkw
              subst hkeq; by_contra hne
              apply hex_full ku
              have hpair : ({u, w} : Finset (Fin 13)) = (ctx.sOf ku).erase ctx.v0 :=
                eq_of_subset_of_card_le
                  (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact huku; rw [mem_singleton.mp hx]; exact hwkw)
                  (by rw [card_erase_of_mem (ctx.hsOf_v0 ku), ctx.card3 (ctx.hsOf_mem ku), card_pair hne])
              rw [← hpair]; intro x hx; rcases mem_insert.mp hx with hxu | hx
              · rw [hxu]; by_contra hnA
                have h0 : (S u).card = 0 := by rw [hScard u]; simp [need5, hnA]
                have := card_pos.mpr ⟨c, (mem_filter.mp (mem_inter.mp hu).1).2⟩; omega
              · rw [mem_singleton.mp hx]; by_contra hnA
                have h0 : (S w).card = 0 := by rw [hScard w]; simp [need5, hnA]
                have := card_pos.mpr ⟨c, (mem_filter.mp (mem_inter.mp hw).1).2⟩; omega
            have hAc_part : ((univ.filter fun v => c ∈ S v) ∩ ctx.Vstar).card +
                ((univ.filter fun v => c ∈ S v) ∩ ctx.Out).card = 3 := by
              have hsp : (univ.filter fun v => c ∈ S v) =
                  ((univ.filter fun v => c ∈ S v) ∩ ctx.Vstar) ∪ ((univ.filter fun v => c ∈ S v) ∩ ctx.Out) := by
                ext v; simp only [mem_union, mem_inter]
                constructor
                · intro hv
                  have hv0 : v ≠ ctx.v0 := fun h => ((hFfrag c hcF).2 v (mem_filter.mp hv).2).1 (h ▸ ctx.v0_mem_U5 c)
                  by_cases hV : v ∈ ctx.Vstar
                  · exact Or.inl ⟨hv, hV⟩
                  · exact Or.inr ⟨hv, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩⟩
                · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
              have hdisj : Disjoint ((univ.filter fun v => c ∈ S v) ∩ ctx.Vstar)
                  ((univ.filter fun v => c ∈ S v) ∩ ctx.Out) :=
                disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
              rw [← card_union_of_disjoint hdisj, ← hsp]; exact (hFfrag c hcF).1
            have hAO_eq2 : ((univ.filter fun v => c ∈ S v) ∩ ctx.Out).card = 2 := by
              have := (card_le_card (inter_subset_right (s₁ := univ.filter fun v => c ∈ S v) (s₂ := ctx.Out))).trans_eq ctx.card_Out
              omega
            have heq : (univ.filter fun v => c ∈ S v) ∩ ctx.Out = ctx.Out :=
              eq_of_subset_of_card_le inter_subset_right (by rw [ctx.card_Out, hAO_eq2])
            have ho1_in : o1 ∈ (univ.filter fun v => c ∈ S v) ∩ ctx.Out := heq.symm ▸ ho1
            exact (mem_filter.mp (mem_inter.mp ho1_in).1).2
          have hle := card_le_card hsub; rw [card_univ, Fintype.card_fin] at hle; exact hle
        have hex := hneed_exact o1 (hOut_sub_Act ho1)
        rw [hScard o1] at h5_le
        by_cases hU : o1 ∈ ctx.Ulast
        · simp only [if_pos ho1, if_pos hU] at hex; omega
        · simp only [if_pos ho1, if_neg hU] at hex; omega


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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro L v0 s b a5 b5 _E _P _T _d _U _VS _O _W _A _dis
    hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
    t M S F _K _sc _V _nd _wk _ld _ok _En _G
    htA hOA ht_card hMK hMdis hMmax hSok _hSld _hSlex hFge2 hFprop hall3
  let ctx := mkBal6Ctx L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
  have hM5 : ctx.IsK5Matching M := ⟨hMK, hMdis⟩
  have hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M :=
    fun M' hM' => hMmax M' hM'.1 hM'.2
  have hScard : ∀ v, (S v).card = ctx.need5 t M v := fun v => (hSok v).1
  have hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v) := fun v => (disj_forb5_iff_raw ctx).mpr (hSok v).2
  have hsum15 : ∑ v : Fin 13, ctx.need5 t M v = 15 := by
    have h1 : ∑ v : Fin 13, (S v).card = ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card := by
      simp only [card_eq_sum_ones]
      trans ∑ v : Fin 13, ∑ c : Fin 5, if c ∈ S v then 1 else 0
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_filter]
    have h2 : ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card = 15 := by
      have hall3' : ∀ c : Fin 5, (univ.filter fun v => c ∈ S v).card = 3 := hall3
      simp [hall3']
    have h3 : ∑ v : Fin 13, ctx.need5 t M v = ∑ v : Fin 13, (S v).card :=
      Finset.sum_congr rfl fun v _ => (hScard v).symm
    omega
  exact ctx.close_H2_q5 htA hOA ht_card hM5 hmax hScard hSdisj hFge2
    (fun c hc => ⟨(hFprop c hc).1, fun v hvc => (isWeakM5_iff_raw ctx).mpr ((hFprop c hc).2 v hvc).1⟩)
    (fun c hc v hvc => ((hFprop c hc).2 v hvc).2) hsum15
