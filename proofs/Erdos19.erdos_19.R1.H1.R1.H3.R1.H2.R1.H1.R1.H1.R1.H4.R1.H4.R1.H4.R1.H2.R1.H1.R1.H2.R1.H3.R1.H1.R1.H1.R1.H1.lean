import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Proof of Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1. -/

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


lemma exists_tight2 (ctx : Bal6Ctx) :
    ∃ tight2 : Finset (Fin 13),
      tight2 ⊆ ctx.Act ∧
      ctx.Out ∩ ctx.Act ⊆ tight2 ∧
      tight2.card = min 2 ctx.Act.card := by
  have hOA_sub : ctx.Out ∩ ctx.Act ⊆ ctx.Act := inter_subset_right
  have hOA_le : (ctx.Out ∩ ctx.Act).card ≤ 2 :=
    (card_le_card inter_subset_left).trans (by rw [ctx.card_Out])
  by_cases hA2 : 2 ≤ ctx.Act.card
  · have hrem : 2 - (ctx.Out ∩ ctx.Act).card ≤ (ctx.Act \ (ctx.Out ∩ ctx.Act)).card := by
      have hcard := card_sdiff_add_card_eq_card hOA_sub
      omega
    obtain ⟨extra, hextra_sub, hextra_card⟩ :=
      exists_subset_card_eq hrem
    refine ⟨(ctx.Out ∩ ctx.Act) ∪ extra, ?_, subset_union_left, ?_⟩
    · exact union_subset hOA_sub (hextra_sub.trans sdiff_subset)
    · have hdisj : Disjoint (ctx.Out ∩ ctx.Act) extra :=
        disjoint_sdiff.mono_right hextra_sub
      rw [card_union_of_disjoint hdisj, hextra_card, min_eq_left hA2]
      omega
  · refine ⟨ctx.Act, Subset.rfl, hOA_sub, ?_⟩
    rw [min_eq_right (by omega)]


def need5 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M : Finset (Finset (Fin 13)))
    (v : Fin 13) : ℕ :=
  if v ∈ ctx.Act then
    6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) - (if v ∈ M.biUnion id then 1 else 0)
  else 0


def forb5 (ctx : Bal6Ctx) (v : Fin 13) : Finset (Fin 5) :=
  univ.filter fun c : Fin 5 => v ∈ ctx.U5 c


lemma need5_v0 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M : Finset (Finset (Fin 13))) :
    ctx.need5 tight2 M ctx.v0 = 0 := by
  simp [need5, ctx.v0_notMem_Act]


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


lemma forb5_card_eq (ctx : Bal6Ctx) {v : Fin 13} (hv : v ≠ ctx.v0) :
    (ctx.forb5 v).card = ctx.d3 v - (if v ∈ ctx.Ulast then 1 else 0) := by
  have hsp : ctx.forb5 v =
      (univ.filter fun c : Fin 5 => v ∈ ctx.sOf c) ∪
      (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c) := by
    ext c; simp [forb5, U5]
  have hdisj : Disjoint (univ.filter fun c : Fin 5 => v ∈ ctx.sOf c)
      (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c) :=
    disjoint_left.mpr fun c h1 h2 =>
      disjoint_left.mp (ctx.disj_sOf_bOf c) (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hd := ctx.d3_eq_decomp hv
  rw [hsp, card_union_of_disjoint hdisj]
  omega


lemma forb5_Q_split (ctx : Bal6Ctx) (Q : Finset (Fin 5)) {v : Fin 13} (hv : v ≠ ctx.v0) :
    (Q ∩ ctx.forb5 v).card =
      (Q.filter fun c => v ∈ ctx.sOf c).card + (Q.filter fun c => v ∈ ctx.bOf c).card := by
  have hsp : Q ∩ ctx.forb5 v =
      (Q.filter fun c => v ∈ ctx.sOf c) ∪ (Q.filter fun c => v ∈ ctx.bOf c) := by
    ext c; simp [forb5, U5, and_or_left]
  have hdisj : Disjoint (Q.filter fun c => v ∈ ctx.sOf c)
      (Q.filter fun c => v ∈ ctx.bOf c) :=
    disjoint_left.mpr fun c h1 h2 =>
      disjoint_left.mp (ctx.disj_sOf_bOf c) (mem_filter.mp h1).2 (mem_filter.mp h2).2
  rw [hsp, card_union_of_disjoint hdisj]


lemma slack5_ge_1 (ctx : Bal6Ctx) {tight2 : Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (hOA : ctx.Out ∩ ctx.Act ⊆ tight2) (hZM : ctx.Z ⊆ M.biUnion id)
    {v : Fin 13} (hpos : 0 < ctx.need5 tight2 M v) :
    ctx.need5 tight2 M v + (ctx.forb5 v).card ≤ 4 := by
  have hvA : v ∈ ctx.Act := by
    by_contra h; simp [need5, h] at hpos
  have hv0 : v ≠ ctx.v0 := fun h => ctx.v0_notMem_Act (h ▸ hvA)
  have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
  have hf := ctx.forb5_card_eq hv0
  by_cases hU : v ∈ ctx.Ulast
  · have hd1 : 1 ≤ ctx.d3 v := ctx.d3_ge_1_of_Ulast hU
    rw [if_pos hU] at hf
    by_cases hd1eq : ctx.d3 v = 1
    · have hvO : v ∈ ctx.Out := by
        by_contra hnO
        have hvV : v ∈ ctx.Vstar := by
          by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
        have := ctx.d3_ge_2_of_Vstar_Ulast hvV hU; omega
      have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
      simp only [need5, if_pos hvA, if_pos hvt] at *
      omega
    · simp only [need5, if_pos hvA] at *
      omega
  · have hvW' : v ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨hv0, hU⟩
    rw [if_neg hU] at hf
    by_cases hd0 : ctx.d3 v = 0
    · have hvO : v ∈ ctx.Out := by
        by_contra hnO
        have hvV : v ∈ ctx.Vstar := by
          by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
        have := ctx.d3_ge_1_of_Vstar hvV; omega
      have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
      have hvM : v ∈ M.biUnion id := hZM (mem_filter.mpr ⟨hvW', by omega⟩)
      simp only [need5, if_pos hvA, if_pos hvt, if_pos hvM] at *
      omega
    · by_cases hd1 : ctx.d3 v = 1
      · have hvM : v ∈ M.biUnion id := hZM (mem_filter.mpr ⟨hvW', by omega⟩)
        simp only [need5, if_pos hvA, if_pos hvM] at *
        omega
      · simp only [need5, if_pos hvA] at *
        omega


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


lemma sum_need5_le_15 (ctx : Bal6Ctx) {tight2 : Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (ht2_sub : tight2 ⊆ ctx.Act) (ht2_card : tight2.card = min 2 ctx.Act.card)
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M) :
    ∑ v : Fin 13, ctx.need5 tight2 M v ≤ 15 := by
  by_cases hA2 : ctx.Act.card ≤ 1
  · have hsum_le : ∑ v : Fin 13, ctx.need5 tight2 M v ≤ ∑ v ∈ ctx.Act, 6 := by
      have hAct_sum : ∑ v : Fin 13, ctx.need5 tight2 M v = ∑ v ∈ ctx.Act, ctx.need5 tight2 M v := by
        rw [← sum_subset (subset_univ ctx.Act)]
        intro v _ hv; simp [need5, hv]
      rw [hAct_sum]
      exact sum_le_sum fun v hv => by simp only [need5, if_pos hv]; omega
    rw [sum_const, smul_eq_mul] at hsum_le; omega
  · have ht2_2 : tight2.card = 2 := by rw [ht2_card, min_eq_left (by omega)]
    have hbase := ctx.sum_need5_le_raw_minus ht2_sub hM
    rw [ht2_2] at hbase
    have hle20 := ctx.sum_need_raw_le_20
    have hev := ctx.sum_need_raw_even
    by_cases hle16 : ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) ≤ 16
    · omega
    · by_cases h18 : ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) = 18
      · -- Since ∑_{Ulast} raw ≤ 16, A5 is nonempty!
        have hA5_ne : ctx.A5.Nonempty := by
          by_contra hE
          rw [not_nonempty_iff_eq_empty] at hE
          have hsp := ctx.sum_need_raw_split
          rw [hE, sum_empty, add_zero] at hsp
          have hU := ctx.sum_need_raw_Ulast_le
          have hAU : (ctx.Act ∩ ctx.Ulast).card ≤ 6 :=
            (card_le_card inter_subset_right).trans_eq ctx.card_Ulast
          have hOU : (ctx.Out ∩ ctx.Ulast).card ≤ 2 :=
            (card_le_card inter_subset_left).trans_eq ctx.card_Out
          omega
        by_cases hsd : (ctx.A5 \ M.biUnion id).Nonempty
        · have hsd1 : (ctx.A5 \ M.biUnion id).card = 1 := by
            have hle := ctx.A5_sdiff_VM5_le_1 hM hmax
            have hpos := card_pos.mpr hsd; omega
          have hcases := ctx.A5_sdiff_VM5_cases hM hmax hsd1
          rcases hcases with hge4 | ⟨_, h2, _⟩ <;> omega
        · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hsd
          have hge1 : 1 ≤ (ctx.A5 ∩ M.biUnion id).card := by
            rw [inter_eq_left.mpr hsd]; exact card_pos.mpr hA5_ne
          omega
      · have h20 : ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) = 20 := by omega
        have ⟨hA5_3, _⟩ := ctx.E5_forces_A5_ge3_and_sum_A5_ge10 h20
        by_cases hsd : (ctx.A5 \ M.biUnion id).Nonempty
        · have hsd1 : (ctx.A5 \ M.biUnion id).card = 1 := by
            have hle := ctx.A5_sdiff_VM5_le_1 hM hmax
            have hpos := card_pos.mpr hsd; omega
          rcases ctx.A5_sdiff_VM5_cases hM hmax hsd1 with hge4 | ⟨h3, _, _, _, _, _, _, hZ0, _⟩
          · omega
          · have := ctx.sum_need_raw_le_18_of_iso3 h3 hZ0; omega
        · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hsd
          have hge3 : 3 ≤ (ctx.A5 ∩ M.biUnion id).card := by
            rw [inter_eq_left.mpr hsd]; exact hA5_3
          omega


lemma sum_starP_eq (ctx : Bal6Ctx) (P : Finset (Fin 5)) :
    ∑ v ∈ univ.erase ctx.v0, (P.filter fun c => v ∈ ctx.sOf c).card = 2 * P.card := by
  have h1 : ∀ v ∈ univ.erase ctx.v0,
      (P.filter fun c => v ∈ ctx.sOf c).card = ∑ c ∈ P, if v ∈ ctx.sOf c then 1 else 0 :=
    fun v _ => by rw [card_filter]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ c ∈ P, (∑ v ∈ univ.erase ctx.v0, if v ∈ ctx.sOf c then 1 else 0) = 2 := by
    intro c _
    rw [← card_filter]
    have heq : (univ.erase ctx.v0).filter (fun v => v ∈ ctx.sOf c) = (ctx.sOf c).erase ctx.v0 := by
      ext v; simp [and_comm]
    rw [heq, card_erase_of_mem (ctx.hsOf_v0 c), ctx.card3 (ctx.hsOf_mem c)]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]


lemma sum_forbP_eq (ctx : Bal6Ctx) (P : Finset (Fin 5)) :
    ∑ v ∈ univ.erase ctx.v0, (P ∩ ctx.forb5 v).card = 5 * P.card := by
  have h1 : ∀ v ∈ univ.erase ctx.v0,
      (P ∩ ctx.forb5 v).card = ∑ c ∈ P, if v ∈ ctx.U5 c then 1 else 0 := fun v _ => by
    rw [← card_filter]; congr 1; ext c; simp [forb5]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ c ∈ P, (∑ v ∈ univ.erase ctx.v0, if v ∈ ctx.U5 c then 1 else 0) = 5 := by
    intro c _
    rw [← card_filter]
    have heq : (univ.erase ctx.v0).filter (fun v => v ∈ ctx.U5 c) = (ctx.U5 c).erase ctx.v0 := by
      ext v; simp [and_comm]
    rw [heq, card_erase_of_mem (ctx.v0_mem_U5 c), ctx.card_U5 c]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]


lemma sum_Ulast_bOf_le (ctx : Bal6Ctx) (Q : Finset (Fin 5)) :
    ∑ v ∈ ctx.Ulast, (Q.filter fun c => v ∈ ctx.bOf c).card ≤ 2 * Q.card := by
  have h1 : ∀ v ∈ ctx.Ulast,
      (Q.filter fun c => v ∈ ctx.bOf c).card = ∑ c ∈ Q, if v ∈ ctx.bOf c then 1 else 0 :=
    fun v _ => by rw [card_filter]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ c ∈ Q, (∑ v ∈ ctx.Ulast, if v ∈ ctx.bOf c then 1 else 0) ≤ 2 := by
    intro c _
    rw [← card_filter]
    have hsub : ctx.Ulast.filter (fun v => v ∈ ctx.bOf c) =
        (ctx.b5a ∩ ctx.bOf c) ∪ (ctx.b5b ∩ ctx.bOf c) := by
      ext v; simp [Ulast, or_and_right]
    rw [hsub]
    have hne_a : ctx.b5a ≠ ctx.bOf c := fun h => by
      have hcol := ctx.hbOf_col c
      have hsub' : (⟨ctx.bOf c, ctx.hbOf_mem c⟩ : ↑ctx.L3) = ⟨ctx.b5a, ctx.hb5a_mem⟩ := Subtype.ext h.symm
      rw [hsub', ctx.hb5a_col] at hcol
      have hv := congrArg Fin.val hcol; simp at hv; omega
    have hne_b : ctx.b5b ≠ ctx.bOf c := fun h => by
      have hcol := ctx.hbOf_col c
      have hsub' : (⟨ctx.bOf c, ctx.hbOf_mem c⟩ : ↑ctx.L3) = ⟨ctx.b5b, ctx.hb5b_mem⟩ := Subtype.ext h.symm
      rw [hsub', ctx.hb5b_col] at hcol
      have hv := congrArg Fin.val hcol; simp at hv; omega
    have hca := ctx.hlin3 ctx.hb5a_mem (ctx.hbOf_mem c) hne_a
    have hcb := ctx.hlin3 ctx.hb5b_mem (ctx.hbOf_mem c) hne_b
    exact (card_union_le _ _).trans (by omega)
  calc ∑ c ∈ Q, ∑ v ∈ ctx.Ulast, (if v ∈ ctx.bOf c then 1 else 0)
      ≤ ∑ _c ∈ Q, 2 := sum_le_sum h2
    _ = 2 * Q.card := by rw [sum_const, smul_eq_mul, mul_comm]


lemma load5_le_3 (ctx : Bal6Ctx) {tight2 : Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (ht2_sub : tight2 ⊆ ctx.Act) (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (ht2_card : tight2.card = min 2 ctx.Act.card)
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M)
    (Q : Finset (Fin 5)) :
    ∑ v : Fin 13, (ctx.need5 tight2 M v - ((univ \ Q) \ ctx.forb5 v).card) ≤ 3 * Q.card := by
  have hZM : ctx.Z ⊆ M.biUnion id := ctx.Z_subset_VM5 hM hmax
  have hsd_le1 : (ctx.A5 \ M.biUnion id).card ≤ 1 := ctx.A5_sdiff_VM5_le_1 hM hmax
  have hVM_sub : M.biUnion id ⊆ ctx.W5 := biUnion_subset.mpr fun e he => (mem_filter.mp (hM.1 he)).2
  let P := univ \ Q
  have hP_card : P.card = 5 - Q.card := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ Q)
    change P.card + Q.card = (univ : Finset (Fin 5)).card at h1
    rw [card_univ, Fintype.card_fin] at h1; omega
  have hQ_le5 : Q.card ≤ 5 := (card_le_card (subset_univ Q)).trans_eq (by simp)
  -- Rewrite term for each v: kv = need5 v - (P \ forb5 v).card, and kv = 0 at v0.
  let kv : Fin 13 → ℕ := fun v => ctx.need5 tight2 M v - (P \ ctx.forb5 v).card
  change ∑ v : Fin 13, kv v ≤ 3 * Q.card
  have hkv_v0 : kv ctx.v0 = 0 := by simp [kv, ctx.need5_v0]
  have hsum_W : ∑ v : Fin 13, kv v = ∑ v ∈ univ.erase ctx.v0, kv v := by
    have h := add_sum_erase (univ : Finset (Fin 13)) kv (mem_univ ctx.v0)
    omega
  rw [hsum_W]
  -- Useful relation: (P \ forb5 v).card + (P ∩ forb5 v).card = P.card
  have hP_split : ∀ v : Fin 13, (P \ ctx.forb5 v).card + (P ∩ ctx.forb5 v).card = P.card := fun v => by
    have h := card_sdiff_add_card_inter P (ctx.forb5 v); omega
  have hforbP_le : ∀ v : Fin 13, (P ∩ ctx.forb5 v).card ≤ (ctx.forb5 v).card := fun v =>
    card_le_card inter_subset_right
  -- Handle Q.card = 0, 5, 1 first.
  by_cases hQ0 : Q.card = 0
  · have hP5 : P.card = 5 := by omega
    have hzero : ∀ v ∈ univ.erase ctx.v0, kv v = 0 := by
      intro v _
      by_cases hpos : 0 < ctx.need5 tight2 M v
      · have hsl := ctx.slack5_ge_1 hOA hZM hpos
        have := hP_split v; have := hforbP_le v
        change ctx.need5 tight2 M v - (P \ ctx.forb5 v).card = 0; omega
      · change ctx.need5 tight2 M v - (P \ ctx.forb5 v).card = 0; omega
    rw [sum_eq_zero hzero]; omega
  by_cases hQ5 : Q.card = 5
  · have hle15 := ctx.sum_need5_le_15 ht2_sub ht2_card hM hmax
    have hle : ∑ v ∈ univ.erase ctx.v0, kv v ≤ ∑ v : Fin 13, ctx.need5 tight2 M v := by
      calc ∑ v ∈ univ.erase ctx.v0, kv v
          ≤ ∑ v ∈ univ.erase ctx.v0, ctx.need5 tight2 M v := sum_le_sum fun v _ => Nat.sub_le _ _
        _ ≤ ∑ v : Fin 13, ctx.need5 tight2 M v := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  by_cases hQ1 : Q.card = 1
  · have hP4 : P.card = 4 := by omega
    have hzero : ∀ v ∈ univ.erase ctx.v0, kv v = 0 := by
      intro v _
      by_cases hpos : 0 < ctx.need5 tight2 M v
      · have hsl := ctx.slack5_ge_1 hOA hZM hpos
        have := hP_split v; have := hforbP_le v
        change ctx.need5 tight2 M v - (P \ ctx.forb5 v).card = 0; omega
      · change ctx.need5 tight2 M v - (P \ ctx.forb5 v).card = 0; omega
    rw [sum_eq_zero hzero]; omega
  -- If Act.card ≤ 1, then ∑ kv ≤ ∑ need5 ≤ 6 ≤ 3 * Q.card (since Q.card ≥ 2).
  by_cases hA1 : ctx.Act.card ≤ 1
  · have hle6 : ∑ v ∈ univ.erase ctx.v0, kv v ≤ 6 := by
      have hsub : ctx.Act ⊆ univ.erase ctx.v0 := fun v hv =>
        mem_erase.mpr ⟨fun h => ctx.v0_notMem_Act (h ▸ hv), mem_univ _⟩
      have hzero : ∀ v ∈ univ.erase ctx.v0, v ∉ ctx.Act → kv v = 0 := fun v _ hv => by
        simp [kv, need5, hv]
      rw [← sum_subset hsub hzero]
      calc ∑ v ∈ ctx.Act, kv v
          ≤ ∑ _v ∈ ctx.Act, 6 := sum_le_sum fun v hv => by
            simp only [kv, need5, if_pos hv]; omega
        _ = 6 * ctx.Act.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 6 := by omega
    omega
  -- Now 2 ≤ Q.card ≤ 4 and 2 ≤ Act.card (so tight2.card = 2).
  have ht2_2 : tight2.card = 2 := by rw [ht2_card, min_eq_left (by omega)]
  have hAct_sub : ctx.Act ⊆ univ.erase ctx.v0 := fun v hv =>
    mem_erase.mpr ⟨fun h => ctx.v0_notMem_Act (h ▸ hv), mem_univ _⟩
  have hraw_eq : ∑ v ∈ univ.erase ctx.v0, (if v ∈ ctx.Act then 6 - 2 * ctx.d3 v else 0) =
      ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) := by
    rw [sum_ite_mem, inter_eq_right.mpr hAct_sub]
  have ht2_sum : ∑ v ∈ univ.erase ctx.v0, (if v ∈ tight2 then 1 else 0) = 2 := by
    rw [sum_ite_mem, inter_eq_right.mpr (ht2_sub.trans hAct_sub), sum_const, smul_eq_mul, mul_one, ht2_2]
  have huncov_sub : ctx.A5 \ M.biUnion id ⊆ univ.erase ctx.v0 :=
    sdiff_subset.trans (inter_subset_left.trans hAct_sub)
  have huncov_sum : ∑ v ∈ univ.erase ctx.v0, (if v ∈ ctx.A5 \ M.biUnion id then 1 else 0) =
      (ctx.A5 \ M.biUnion id).card := by
    rw [sum_ite_mem, inter_eq_right.mpr huncov_sub, sum_const, smul_eq_mul, mul_one]
  -- Case Q.card = 2 or Q.card = 3: uniform pointwise bound!
  -- For Q.card = 2 (P.card = 3): 4*kv ≤ raw - 2*t2 + 2*uncov (sums to ≤ 20 - 4 + 2 = 18 ≤ 24).
  -- For Q.card = 3 (P.card = 2): 2*kv ≤ raw - 2*t2 + 2*uncov (sums to ≤ 20 - 4 + 2 = 18 ≤ 18).
  by_cases hQ23 : Q.card = 2 ∨ Q.card = 3
  · have hpt : ∀ v ∈ univ.erase ctx.v0,
        2 * kv v + 2 * (if v ∈ tight2 then 1 else 0) ≤
          (if v ∈ ctx.Act then 6 - 2 * ctx.d3 v else 0) +
          2 * (if v ∈ ctx.A5 \ M.biUnion id then 1 else 0) := by
      intro v hv
      have hv0 : v ≠ ctx.v0 := (mem_erase.mp hv).1
      have hPs := hP_split v
      have hfl := hforbP_le v
      have hf := ctx.forb5_card_eq hv0
      by_cases hvA : v ∈ ctx.Act
      · have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
        by_cases hU : v ∈ ctx.Ulast
        · have hd1 := ctx.d3_ge_1_of_Ulast hU
          have hnU : v ∉ ctx.A5 \ M.biUnion id := fun h =>
            (ctx.mem_W5'_iff.mp (mem_inter.mp (mem_sdiff.mp h).1).2).2 hU
          rw [if_pos hU] at hf
          simp only [kv, need5, if_pos hvA, if_neg hnU]
          by_cases hd1eq : ctx.d3 v = 1
          · have hvO : v ∈ ctx.Out := by
              by_contra hnO
              have hvV : v ∈ ctx.Vstar := by
                by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
              have := ctx.d3_ge_2_of_Vstar_Ulast hvV hU; omega
            have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
            have hnvM : v ∉ M.biUnion id := fun hm => (mem_sdiff.mp (hVM_sub hm)).2 hU
            simp only [if_pos hvt, if_neg hnvM]; omega
          · have hnvM : v ∉ M.biUnion id := fun hm => (mem_sdiff.mp (hVM_sub hm)).2 hU
            simp only [if_neg hnvM]
            split_ifs <;> omega
        · have hvW' : v ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨hv0, hU⟩
          have hvA5 : v ∈ ctx.A5 := mem_inter.mpr ⟨hvA, hvW'⟩
          rw [if_neg hU] at hf
          by_cases hvM : v ∈ M.biUnion id
          · have hnU : v ∉ ctx.A5 \ M.biUnion id := fun h => (mem_sdiff.mp h).2 hvM
            simp only [kv, need5, if_pos hvA, if_pos hvM, if_neg hnU]
            by_cases hd0 : ctx.d3 v = 0
            · have hvO : v ∈ ctx.Out := by
                by_contra hnO
                have hvV : v ∈ ctx.Vstar := by
                  by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
                have := ctx.d3_ge_1_of_Vstar hvV; omega
              have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
              simp only [if_pos hvt]; omega
            · split_ifs <;> omega
          · have hd2eq : ctx.d3 v = 2 := by
              by_contra hne
              exact hvM (hZM (mem_filter.mpr ⟨hvW', by omega⟩))
            have hU' : v ∈ ctx.A5 \ M.biUnion id := mem_sdiff.mpr ⟨hvA5, hvM⟩
            simp only [kv, need5, if_pos hvA, if_neg hvM, if_pos hU']
            split_ifs <;> omega
      · have hnt : v ∉ tight2 := fun h => hvA (ht2_sub h)
        have hnU : v ∉ ctx.A5 \ M.biUnion id := fun h => hvA (mem_inter.mp (mem_sdiff.mp h).1).1
        simp only [kv, need5, if_neg hvA, if_neg hnt, if_neg hnU]; omega
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      hraw_eq, ht2_sum, huncov_sum] at hsum
    have h20 := ctx.sum_need_raw_le_20
    rcases hQ23 with hQ2 | hQ3
    · -- Wait: for Q.card = 2, 2*∑ kv + 4 ≤ 20 + 2 = 22 -> ∑ kv ≤ 9? Wait: need ≤ 6!
      -- Use 4*kv for Q.card = 2 (P.card = 3): tighter pointwise bound!
      have hpt2 : ∀ v ∈ univ.erase ctx.v0,
          4 * kv v + 2 * (if v ∈ tight2 then 1 else 0) ≤
            (if v ∈ ctx.Act then 6 - 2 * ctx.d3 v else 0) +
            2 * (if v ∈ ctx.A5 \ M.biUnion id then 1 else 0) := by
        intro v hv
        have hv0 : v ≠ ctx.v0 := (mem_erase.mp hv).1
        have hPs := hP_split v
        have hfl := hforbP_le v
        have hf := ctx.forb5_card_eq hv0
        have hP3 : P.card = 3 := by omega
        by_cases hvA : v ∈ ctx.Act
        · have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
          by_cases hU : v ∈ ctx.Ulast
          · have hd1 := ctx.d3_ge_1_of_Ulast hU
            have hnU : v ∉ ctx.A5 \ M.biUnion id := fun h =>
              (ctx.mem_W5'_iff.mp (mem_inter.mp (mem_sdiff.mp h).1).2).2 hU
            have hnvM : v ∉ M.biUnion id := fun hm => (mem_sdiff.mp (hVM_sub hm)).2 hU
            rw [if_pos hU] at hf
            simp only [kv, need5, if_pos hvA, if_neg hnU, if_neg hnvM]
            by_cases hd1eq : ctx.d3 v = 1
            · have hvO : v ∈ ctx.Out := by
                by_contra hnO
                have hvV : v ∈ ctx.Vstar := by
                  by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
                have := ctx.d3_ge_2_of_Vstar_Ulast hvV hU; omega
              have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
              simp only [if_pos hvt]; omega
            · split_ifs <;> omega
          · have hvW' : v ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨hv0, hU⟩
            have hvA5 : v ∈ ctx.A5 := mem_inter.mpr ⟨hvA, hvW'⟩
            rw [if_neg hU] at hf
            by_cases hvM : v ∈ M.biUnion id
            · have hnU : v ∉ ctx.A5 \ M.biUnion id := fun h => (mem_sdiff.mp h).2 hvM
              simp only [kv, need5, if_pos hvA, if_pos hvM, if_neg hnU]
              by_cases hd0 : ctx.d3 v = 0
              · have hvO : v ∈ ctx.Out := by
                  by_contra hnO
                  have hvV : v ∈ ctx.Vstar := by
                    by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
                  have := ctx.d3_ge_1_of_Vstar hvV; omega
                have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
                simp only [if_pos hvt]; omega
              · split_ifs <;> omega
            · have hd2eq : ctx.d3 v = 2 := by
                by_contra hne
                exact hvM (hZM (mem_filter.mpr ⟨hvW', by omega⟩))
              have hU' : v ∈ ctx.A5 \ M.biUnion id := mem_sdiff.mpr ⟨hvA5, hvM⟩
              simp only [kv, need5, if_pos hvA, if_neg hvM, if_pos hU']
              split_ifs <;> omega
        · have hnt : v ∉ tight2 := fun h => hvA (ht2_sub h)
          have hnU : v ∉ ctx.A5 \ M.biUnion id := fun h => hvA (mem_inter.mp (mem_sdiff.mp h).1).1
          simp only [kv, need5, if_neg hvA, if_neg hnt, if_neg hnU]; omega
      have hsum2 := sum_le_sum hpt2
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
        hraw_eq, ht2_sum, huncov_sum] at hsum2
      omega
    · omega
  -- Remaining case: Q.card = 4 (so P.card = 1).
  have hQ4 : Q.card = 4 := by omega
  have hP1 : P.card = 1 := by omega
  by_cases hsd : (ctx.A5 \ M.biUnion id).Nonempty
  · have hsd1 : (ctx.A5 \ M.biUnion id).card = 1 := by
      have hpos := card_pos.mpr hsd; omega
    rcases ctx.A5_sdiff_VM5_cases hM hmax hsd1 with hM5_ge4 | ⟨hA5_3, hM5_2, _, _, _, _, _, hZ0, _⟩
    · have hA5_ge5 : 5 ≤ ctx.A5.card := by
        have := card_sdiff_add_card_inter ctx.A5 (M.biUnion id); omega
      -- Pointwise: 2*kv + 2*Ulast + d3 + t2 + A5 + 2*(A5∩VM) ≤ 4 + forbP + starP + raw + Ulast*bOfQ
      have hptC : ∀ v ∈ univ.erase ctx.v0,
          2 * kv v + 2 * (if v ∈ ctx.Ulast then 1 else 0) + ctx.d3 v +
            (if v ∈ tight2 then 1 else 0) + (if v ∈ ctx.A5 then 1 else 0) +
            2 * (if v ∈ ctx.A5 ∩ M.biUnion id then 1 else 0) ≤
          4 + (P ∩ ctx.forb5 v).card + (P.filter fun c => v ∈ ctx.sOf c).card +
            (if v ∈ ctx.Act then 6 - 2 * ctx.d3 v else 0) +
            (if v ∈ ctx.Ulast then (Q.filter fun c => v ∈ ctx.bOf c).card else 0) := by
        intro v hv
        have hv0 : v ≠ ctx.v0 := (mem_erase.mp hv).1
        have hPs := hP_split v
        have hfl := hforbP_le v
        have hf := ctx.forb5_card_eq hv0
        have hfp_le1 : (P ∩ ctx.forb5 v).card ≤ 1 := (card_le_card inter_subset_left).trans_eq hP1
        have hsp_le_fp : (P.filter fun c => v ∈ ctx.sOf c).card ≤ (P ∩ ctx.forb5 v).card := by
          have := ctx.forb5_Q_split P hv0; omega
        -- Relate (Q.filter bOf) + (P.filter bOf) + star = d3 - Ulast
        have hPQ_bOf : (P.filter fun c => v ∈ ctx.bOf c).card + (Q.filter fun c => v ∈ ctx.bOf c).card =
            (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card := by
          have hu : (P.filter fun c => v ∈ ctx.bOf c) ∪ (Q.filter fun c => v ∈ ctx.bOf c) =
              univ.filter fun c : Fin 5 => v ∈ ctx.bOf c := by
            ext c; simp only [mem_union, mem_filter, mem_univ, true_and, P, mem_sdiff]
            by_cases hc : c ∈ Q <;> simp [hc]
          have hd : Disjoint (P.filter fun c => v ∈ ctx.bOf c) (Q.filter fun c => v ∈ ctx.bOf c) :=
            disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
          rw [← card_union_of_disjoint hd, hu]
        have hPQ_forb : (P ∩ ctx.forb5 v).card + (Q ∩ ctx.forb5 v).card = (ctx.forb5 v).card := by
          have hu : (P ∩ ctx.forb5 v) ∪ (Q ∩ ctx.forb5 v) = ctx.forb5 v := by
            ext c; simp only [mem_union, mem_inter, P, mem_sdiff, mem_univ, true_and]
            by_cases hc : c ∈ Q <;> simp [hc]
          have hd : Disjoint (P ∩ ctx.forb5 v) (Q ∩ ctx.forb5 v) :=
            disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).1).2 (mem_inter.mp h2).1
          rw [← card_union_of_disjoint hd, hu]
        have hQ_forb_le4 : (Q ∩ ctx.forb5 v).card ≤ 4 := (card_le_card inter_subset_left).trans_eq hQ4
        have hPQ_sOf : (P.filter fun c => v ∈ ctx.sOf c).card ≤
            (univ.filter fun c : Fin 5 => v ∈ ctx.sOf c).card :=
          card_le_card (filter_subset_filter _ (subset_univ P))
        have hstar_eq := ctx.star_filter_card_eq hv0
        have hd_dec := ctx.d3_eq_decomp hv0
        have hP_sp := ctx.forb5_Q_split P hv0
        have hd_le5 : ctx.d3 v ≤ 5 := ctx.hd5 v
        by_cases hU : v ∈ ctx.Ulast
        · have hd1 := ctx.d3_ge_1_of_Ulast hU
          have hnA5 : v ∉ ctx.A5 := fun h => (ctx.mem_W5'_iff.mp (mem_inter.mp h).2).2 hU
          have hnAM : v ∉ ctx.A5 ∩ M.biUnion id := fun h => hnA5 (mem_inter.mp h).1
          have hnvM : v ∉ M.biUnion id := fun hm => (mem_sdiff.mp (hVM_sub hm)).2 hU
          rw [if_pos hU] at hf hd_dec
          simp only [kv, need5, if_pos hU, if_neg hnA5, if_neg hnAM, if_neg hnvM]
          by_cases hvA : v ∈ ctx.Act
          · have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
            simp only [if_pos hvA]
            by_cases hd1eq : ctx.d3 v = 1
            · have hvO : v ∈ ctx.Out := by
                by_contra hnO
                have hvV : v ∈ ctx.Vstar := by
                  by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
                have := ctx.d3_ge_2_of_Vstar_Ulast hvV hU; omega
              have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
              simp only [if_pos hvt]; omega
            · -- d3 v = 2 on Ulast
              by_cases hV : v ∈ ctx.Vstar
              · rw [if_pos hV] at hstar_eq
                split_ifs <;> omega
              · rw [if_neg hV] at hstar_eq
                have hvO : v ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩
                have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
                simp only [if_pos hvt]; omega
          · have hnt : v ∉ tight2 := fun h => hvA (ht2_sub h)
            have hd3ge : 3 ≤ ctx.d3 v := by
              have : ¬ ctx.d3 v ≤ 2 := fun h => hvA (mem_filter.mpr ⟨mem_univ _, h⟩); omega
            simp only [if_neg hvA, if_neg hnt]
            by_cases hV : v ∈ ctx.Vstar
            · rw [if_pos hV] at hstar_eq; omega
            · rw [if_neg hV] at hstar_eq; omega
        · have hvW' : v ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨hv0, hU⟩
          rw [if_neg hU] at hf hd_dec
          simp only [kv, need5, if_neg hU]
          by_cases hvA : v ∈ ctx.Act
          · have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
            have hvA5 : v ∈ ctx.A5 := mem_inter.mpr ⟨hvA, hvW'⟩
            simp only [if_pos hvA, if_pos hvA5]
            by_cases hvM : v ∈ M.biUnion id
            · have hvAM : v ∈ ctx.A5 ∩ M.biUnion id := mem_inter.mpr ⟨hvA5, hvM⟩
              simp only [if_pos hvM, if_pos hvAM]
              by_cases hd0 : ctx.d3 v = 0
              · have hvO : v ∈ ctx.Out := by
                  by_contra hnO
                  have hvV : v ∈ ctx.Vstar := by
                    by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
                  have := ctx.d3_ge_1_of_Vstar hvV; omega
                have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
                simp only [if_pos hvt]; omega
              · by_cases hd1 : ctx.d3 v = 1
                · by_cases hV : v ∈ ctx.Vstar
                  · rw [if_pos hV] at hstar_eq; split_ifs <;> omega
                  · rw [if_neg hV] at hstar_eq
                    have hvO : v ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩
                    have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
                    simp only [if_pos hvt]; omega
                · split_ifs <;> omega
            · have hnAM : v ∉ ctx.A5 ∩ M.biUnion id := fun h => hvM (mem_inter.mp h).2
              have hd2eq : ctx.d3 v = 2 := by
                by_contra hne; exact hvM (hZM (mem_filter.mpr ⟨hvW', by omega⟩))
              simp only [if_neg hvM, if_neg hnAM]
              split_ifs <;> omega
          · have hnt : v ∉ tight2 := fun h => hvA (ht2_sub h)
            have hnA5 : v ∉ ctx.A5 := fun h => hvA (mem_inter.mp h).1
            have hnAM : v ∉ ctx.A5 ∩ M.biUnion id := fun h => hnA5 (mem_inter.mp h).1
            simp only [if_neg hvA, if_neg hnt, if_neg hnA5, if_neg hnAM]; omega
      have hsumC := sum_le_sum hptC
      simp only [sum_add_distrib, ← mul_sum] at hsumC
      have hU_sub : ctx.Ulast ⊆ univ.erase ctx.v0 := fun v hv =>
        mem_erase.mpr ⟨fun h => ctx.v0_notMem_Ulast (h ▸ hv), mem_univ _⟩
      have hA5_sub : ctx.A5 ⊆ univ.erase ctx.v0 := inter_subset_left.trans hAct_sub
      have hAM_sub : ctx.A5 ∩ M.biUnion id ⊆ univ.erase ctx.v0 := inter_subset_left.trans hA5_sub
      have h1_U : ∑ v ∈ univ.erase ctx.v0, (if v ∈ ctx.Ulast then 1 else 0) = 6 := by
        rw [sum_ite_mem, inter_eq_right.mpr hU_sub, sum_const, smul_eq_mul, mul_one, ctx.card_Ulast]
      have h1_A5 : ∑ v ∈ univ.erase ctx.v0, (if v ∈ ctx.A5 then 1 else 0) = ctx.A5.card := by
        rw [sum_ite_mem, inter_eq_right.mpr hA5_sub, sum_const, smul_eq_mul, mul_one]
      have h1_AM : ∑ v ∈ univ.erase ctx.v0, (if v ∈ ctx.A5 ∩ M.biUnion id then 1 else 0) =
          (ctx.A5 ∩ M.biUnion id).card := by
        rw [sum_ite_mem, inter_eq_right.mpr hAM_sub, sum_const, smul_eq_mul, mul_one]
      have h1_c4 : ∑ _v ∈ univ.erase ctx.v0, (4 : ℕ) = 48 := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; decide
      have h1_bOfQ : ∑ v ∈ univ.erase ctx.v0, (if v ∈ ctx.Ulast then (Q.filter fun c => v ∈ ctx.bOf c).card else 0) ≤ 8 := by
        rw [sum_ite_mem, inter_eq_right.mpr hU_sub]
        exact (ctx.sum_Ulast_bOf_le Q).trans (by omega)
      have h1_fP := ctx.sum_forbP_eq P
      have h1_sP := ctx.sum_starP_eq P
      have h1_d3 := ctx.sum_d3_erase_v0
      have h20 := ctx.sum_need_raw_le_20
      rw [h1_U, h1_d3, ht2_sum, h1_A5, h1_AM, h1_c4, h1_fP, h1_sP, hraw_eq] at hsumC
      omega
    · -- Case B: isolated K_3 (raw ≤ 18, Z = ∅, |A5 ∩ VM| = 2).
      -- Pointwise: 2*kv + 2*(A5 ∩ VM) ≤ raw + 2*forbP.
      have hle18 := ctx.sum_need_raw_le_18_of_iso3 hA5_3 hZ0
      have hptB : ∀ v ∈ univ.erase ctx.v0,
          2 * kv v + 2 * (if v ∈ ctx.A5 ∩ M.biUnion id then 1 else 0) ≤
            (if v ∈ ctx.Act then 6 - 2 * ctx.d3 v else 0) + 2 * (P ∩ ctx.forb5 v).card := by
        intro v hv
        have hv0 : v ≠ ctx.v0 := (mem_erase.mp hv).1
        have hPs := hP_split v
        have hfl := hforbP_le v
        have hf := ctx.forb5_card_eq hv0
        by_cases hvA : v ∈ ctx.Act
        · have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
          by_cases hU : v ∈ ctx.Ulast
          · have hd1 := ctx.d3_ge_1_of_Ulast hU
            have hnAM : v ∉ ctx.A5 ∩ M.biUnion id := fun h =>
              (ctx.mem_W5'_iff.mp (mem_inter.mp (mem_inter.mp h).1).2).2 hU
            have hnvM : v ∉ M.biUnion id := fun hm => (mem_sdiff.mp (hVM_sub hm)).2 hU
            rw [if_pos hU] at hf
            simp only [kv, need5, if_pos hvA, if_neg hnAM, if_neg hnvM]
            by_cases hd1eq : ctx.d3 v = 1
            · have hvO : v ∈ ctx.Out := by
                by_contra hnO
                have hvV : v ∈ ctx.Vstar := by
                  by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
                have := ctx.d3_ge_2_of_Vstar_Ulast hvV hU; omega
              have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
              simp only [if_pos hvt]; omega
            · split_ifs <;> omega
          · have hvW' : v ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨hv0, hU⟩
            have hvA5 : v ∈ ctx.A5 := mem_inter.mpr ⟨hvA, hvW'⟩
            have hd2eq : ctx.d3 v = 2 := by
              by_contra hne
              have hvZ : v ∈ ctx.Z := mem_filter.mpr ⟨hvW', by omega⟩
              rw [hZ0] at hvZ; exact notMem_empty _ hvZ
            by_cases hvM : v ∈ M.biUnion id
            · have hvAM : v ∈ ctx.A5 ∩ M.biUnion id := mem_inter.mpr ⟨hvA5, hvM⟩
              simp only [kv, need5, if_pos hvA, if_pos hvM, if_pos hvAM]
              split_ifs <;> omega
            · have hnAM : v ∉ ctx.A5 ∩ M.biUnion id := fun h => hvM (mem_inter.mp h).2
              simp only [kv, need5, if_pos hvA, if_neg hvM, if_neg hnAM]
              split_ifs <;> omega
        · have hnAM : v ∉ ctx.A5 ∩ M.biUnion id := fun h => hvA (mem_inter.mp (mem_inter.mp h).1).1
          simp only [kv, need5, if_neg hvA, if_neg hnAM]; omega
      have hsumB := sum_le_sum hptB
      simp only [sum_add_distrib, ← mul_sum] at hsumB
      have hAM_sub : ctx.A5 ∩ M.biUnion id ⊆ univ.erase ctx.v0 :=
        inter_subset_left.trans (inter_subset_left.trans hAct_sub)
      have h1_AM : ∑ v ∈ univ.erase ctx.v0, (if v ∈ ctx.A5 ∩ M.biUnion id then 1 else 0) =
          (ctx.A5 ∩ M.biUnion id).card := by
        rw [sum_ite_mem, inter_eq_right.mpr hAM_sub, sum_const, smul_eq_mul, mul_one]
      have h1_fP := ctx.sum_forbP_eq P
      rw [h1_AM, hraw_eq, h1_fP] at hsumB
      omega
  · -- Case A: A5 \ VM = ∅. Pointwise: 2*kv ≤ raw + 2*starP!
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hsd
    have hptA : ∀ v ∈ univ.erase ctx.v0,
        2 * kv v ≤
          (if v ∈ ctx.Act then 6 - 2 * ctx.d3 v else 0) +
          2 * (P.filter fun c => v ∈ ctx.sOf c).card := by
      intro v hv
      have hv0 : v ≠ ctx.v0 := (mem_erase.mp hv).1
      have hPs := hP_split v
      have hfl := hforbP_le v
      have hf := ctx.forb5_card_eq hv0
      have hP_sp := ctx.forb5_Q_split P hv0
      have hstar_eq := ctx.star_filter_card_eq hv0
      have hd_dec := ctx.d3_eq_decomp hv0
      have hPQ_bOf : (P.filter fun c => v ∈ ctx.bOf c).card ≤
          (univ.filter fun c : Fin 5 => v ∈ ctx.bOf c).card :=
        card_le_card (filter_subset_filter _ (subset_univ P))
      by_cases hvA : v ∈ ctx.Act
      · have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
        by_cases hU : v ∈ ctx.Ulast
        · have hd1 := ctx.d3_ge_1_of_Ulast hU
          have hnvM : v ∉ M.biUnion id := fun hm => (mem_sdiff.mp (hVM_sub hm)).2 hU
          rw [if_pos hU] at hf hd_dec
          simp only [kv, need5, if_pos hvA, if_neg hnvM]
          by_cases hd1eq : ctx.d3 v = 1
          · have hvO : v ∈ ctx.Out := by
              by_contra hnO
              have hvV : v ∈ ctx.Vstar := by
                by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
              have := ctx.d3_ge_2_of_Vstar_Ulast hvV hU; omega
            have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
            simp only [if_pos hvt]; omega
          · by_cases hV : v ∈ ctx.Vstar
            · rw [if_pos hV] at hstar_eq
              -- d3 v = 2 on Vstar ∩ Ulast ⇒ bOf count = 0 ⇒ (P ∩ forb5 v) = (P.filter sOf)!
              split_ifs <;> omega
            · rw [if_neg hV] at hstar_eq
              have hvO : v ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩
              have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
              simp only [if_pos hvt]; omega
        · have hvW' : v ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨hv0, hU⟩
          have hvM : v ∈ M.biUnion id := hsd (mem_inter.mpr ⟨hvA, hvW'⟩)
          rw [if_neg hU] at hf hd_dec
          simp only [kv, need5, if_pos hvA, if_pos hvM]
          by_cases hd0 : ctx.d3 v = 0
          · have hvO : v ∈ ctx.Out := by
              by_contra hnO
              have hvV : v ∈ ctx.Vstar := by
                by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
              have := ctx.d3_ge_1_of_Vstar hvV; omega
            have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
            simp only [if_pos hvt]; omega
          · by_cases hd1 : ctx.d3 v = 1
            · by_cases hV : v ∈ ctx.Vstar
              · rw [if_pos hV] at hstar_eq
                -- d3 v = 1 on Vstar ∩ W5' ⇒ bOf count = 0 ⇒ (P ∩ forb5 v) = (P.filter sOf)!
                split_ifs <;> omega
              · rw [if_neg hV] at hstar_eq
                have hvO : v ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩
                have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
                simp only [if_pos hvt]; omega
            · split_ifs <;> omega
      · simp only [kv, need5, if_neg hvA]; omega
    have hsumA := sum_le_sum hptA
    simp only [sum_add_distrib, ← mul_sum] at hsumA
    have h1_sP := ctx.sum_starP_eq P
    have h20 := ctx.sum_need_raw_le_20
    rw [hraw_eq, h1_sP] at hsumA
    omega


def isWeakM5 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M : Finset (Finset (Fin 13)))
    (v : Fin 13) (c : Fin 5) : Prop :=
  v ∉ ctx.U5 c ∧
  (v ∈ ctx.Vstar → v ∉ tight2) ∧
  ¬ (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).Nonempty ∧
  ¬ (∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (ctx.U5 c))


noncomputable def schedAux (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M5 : Finset (Finset (Fin 13)))
    (S : Fin 13 → Finset (Fin 5)) : ℕ :=
  100 * (univ.filter fun c : Fin 5 =>
      (univ.filter fun v => c ∈ S v).card = 3 ∧
      ∀ v, c ∈ S v → ctx.isWeakM5 tight2 M5 v c).card +
  ∑ c : Fin 5, (univ.filter fun v => c ∈ S v ∧ ctx.isWeakM5 tight2 M5 v c).card


def schedEnergy (S : Fin 13 → Finset (Fin 5)) : ℕ :=
  ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card ^ 2


lemma schedAux_le_600 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M5 : Finset (Finset (Fin 13)))
    (S : Fin 13 → Finset (Fin 5)) :
    ctx.schedAux tight2 M5 S ≤ 600 := by
  have h1 : (univ.filter fun c : Fin 5 =>
      (univ.filter fun v => c ∈ S v).card = 3 ∧
      ∀ v, c ∈ S v → ctx.isWeakM5 tight2 M5 v c).card ≤ 5 :=
    (card_filter_le _ _).trans (by simp)
  have h2 : ∑ c : Fin 5, (univ.filter fun v => c ∈ S v ∧ ctx.isWeakM5 tight2 M5 v c).card ≤
      ∑ _c : Fin 5, 13 :=
    sum_le_sum fun _ _ => (card_filter_le _ _).trans (by simp)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at h2
  dsimp only [schedAux]; omega


lemma exists_lex_balanced_M5_sched (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (ht2_sub : tight2 ⊆ ctx.Act) (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (ht2_card : tight2.card = min 2 ctx.Act.card)
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5) :
    ∃ S : Fin 13 → Finset (Fin 5),
      (∀ v, (S v).card = ctx.need5 tight2 M5 v) ∧
      (∀ v, Disjoint (S v) (ctx.forb5 v)) ∧
      (∀ c : Fin 5, (univ.filter fun v => c ∈ S v).card ≤ 3) ∧
      (∀ S' : Fin 13 → Finset (Fin 5),
        (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
        (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
        schedEnergy S ≤ schedEnergy S') ∧
      (∀ S' : Fin 13 → Finset (Fin 5),
        (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
        (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
        schedEnergy S' = schedEnergy S →
        ctx.schedAux tight2 M5 S ≤ ctx.schedAux tight2 M5 S') := by
  have hZM : ctx.Z ⊆ M5.biUnion id := ctx.Z_subset_VM5 hM5 hmax
  have hfeas : ∀ v : Fin 13, ctx.need5 tight2 M5 v + (ctx.forb5 v).card ≤ 5 := by
    intro v
    by_cases hpos : 0 < ctx.need5 tight2 M5 v
    · exact (ctx.slack5_ge_1 hOA hZM hpos).trans (by omega)
    · have h0 : ctx.need5 tight2 M5 v = 0 := by omega
      have hle : (ctx.forb5 v).card ≤ 5 := (card_filter_le _ _).trans (by simp)
      omega
  obtain ⟨S, hScard, hSdisj, hEmin, hGmin, hflow⟩ :=
    exists_lex_balanced_schedule ctx.forb5 (ctx.need5 tight2 M5) hfeas
      (ctx.schedAux tight2 M5) 600 (ctx.schedAux_le_600 tight2 M5)
  have hload3 : ∀ c : Fin 5, (univ.filter fun v => c ∈ S v).card ≤ 3 := by
    intro c_hi
    by_contra hgt
    have h4 : 4 ≤ (univ.filter fun v => c_hi ∈ S v).card := by omega
    have hsum_load : ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card ≤ 15 := by
      have hswap : ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card = ∑ v : Fin 13, (S v).card := by
        simp only [card_filter]; rw [sum_comm]
        refine sum_congr rfl fun v _ => by rw [← card_filter]; congr 1; ext c; simp
      rw [hswap, sum_congr rfl fun v _ => hScard v]
      exact ctx.sum_need5_le_15 ht2_sub ht2_card hM5 hmax
    have hex_lo : ∃ c_lo : Fin 5, (univ.filter fun v => c_lo ∈ S v).card ≤ 2 := by
      by_contra hall; push Not at hall
      have hge : ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card ≥ 16 := by
        have h1 := add_sum_erase (univ : Finset (Fin 5)) (fun c => (univ.filter fun v => c ∈ S v).card) (mem_univ c_hi)
        have h2 : ∑ c ∈ (univ : Finset (Fin 5)).erase c_hi, (univ.filter fun v => c ∈ S v).card ≥
            ∑ _c ∈ (univ : Finset (Fin 5)).erase c_hi, 3 :=
          sum_le_sum fun c _ => hall c
        rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h2
        omega
      omega
    obtain ⟨c_lo, hlo2⟩ := hex_lo
    obtain ⟨R, hc_hiR, _, hRge, hRclosed⟩ := hflow c_hi c_lo (by omega)
    -- Lower bound: 3 * R.card + 1 ≤ ∑ c ∈ R, load S c
    have hR_lb : 3 * R.card + 1 ≤ ∑ c ∈ R, (univ.filter fun v => c ∈ S v).card := by
      have hsp := add_sum_erase R (fun c => (univ.filter fun v => c ∈ S v).card) hc_hiR
      have hrest : ∑ _c ∈ R.erase c_hi, 3 ≤ ∑ c ∈ R.erase c_hi, (univ.filter fun v => c ∈ S v).card :=
        sum_le_sum fun c hc => by have := hRge c (mem_of_mem_erase hc); omega
      rw [sum_const, smul_eq_mul, card_erase_of_mem hc_hiR] at hrest
      have hRpos : 1 ≤ R.card := card_pos.mpr ⟨c_hi, hc_hiR⟩
      omega
    -- Upper bound: ∑ c ∈ R, load S c ≤ ∑ v, (need5 v - ((univ \ R) \ forb5 v).card) ≤ 3 * R.card
    have hR_ub : ∑ c ∈ R, (univ.filter fun v => c ∈ S v).card ≤
        ∑ v : Fin 13, (ctx.need5 tight2 M5 v - ((univ \ R) \ ctx.forb5 v).card) := by
      have hswap : ∑ c ∈ R, (univ.filter fun v => c ∈ S v).card = ∑ v : Fin 13, (S v ∩ R).card := by
        simp only [card_filter]; rw [sum_comm]
        refine sum_congr rfl fun v _ => by
          rw [← card_filter]; congr 1; ext c; simp [and_comm]
      rw [hswap]
      refine sum_le_sum fun v _ => ?_
      by_cases hne : (S v ∩ R).Nonempty
      · obtain ⟨c0, hc0⟩ := hne
        have hc0S : c0 ∈ S v := (mem_inter.mp hc0).1
        have hc0R : c0 ∈ R := (mem_inter.mp hc0).2
        have hsub : (univ \ R) \ ctx.forb5 v ⊆ S v \ R := by
          intro c' hc'
          have hc'nR : c' ∉ R := (mem_sdiff.mp (mem_sdiff.mp hc').1).2
          have hc'nf : c' ∉ ctx.forb5 v := (mem_sdiff.mp hc').2
          rcases hRclosed c0 hc0R v hc0S c' hc'nR with hc'S | hc'f
          · exact mem_sdiff.mpr ⟨hc'S, hc'nR⟩
          · exact absurd hc'f hc'nf
        have hsp := card_sdiff_add_card_inter (S v) R
        have hle := card_le_card hsub
        rw [hScard v] at hsp
        omega
      · rw [not_nonempty_iff_eq_empty] at hne; rw [hne, card_empty]; exact Nat.zero_le _
    have hhall := ctx.load5_le_3 ht2_sub hOA ht2_card hM5 hmax R
    omega
  exact ⟨S, hScard, hSdisj, hload3, hEmin, hGmin⟩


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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro L v0 s b a5 b5 _E _P _T _d _U _VS _O _W _A _dis
    hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
  let ctx := mkBal6Ctx L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
  obtain ⟨t, htA, hOA, ht_card⟩ := ctx.exists_tight2
  have hM_ne : (univ.filter fun M : Finset (Finset (Fin 13)) => ctx.IsK5Matching M).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, empty_subset _, fun _ h => absurd h (notMem_empty _)⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := exists_max_image _ ctx.matchScore hM_ne
  have hM5 : ctx.IsK5Matching M := (mem_filter.mp hM_mem).2
  have hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M :=
    fun M' hM' => hM_max M' (mem_filter.mpr ⟨mem_univ _, hM'⟩)
  obtain ⟨S, hScard, hSdisj, hload3, hEmin, hGmin⟩ := ctx.exists_lex_balanced_M5_sched htA hOA ht_card hM5 hmax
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
  refine ⟨t, M, S, htA, hOA, ht_card, hM5.1, hM5.2, fun N hNK hNdis => hmax N ⟨hNK, hNdis⟩,
    fun v => ⟨hScard v, (disj_forb5_iff_raw ctx).mp (hSdisj v)⟩, hload3, fun S' hS' => ?_⟩
  have hS'c : ∀ v, (S' v).card = ctx.need5 t M v := fun v => (hS' v).1
  have hS'd : ∀ v, Disjoint (S' v) (ctx.forb5 v) := fun v => (disj_forb5_iff_raw ctx).mpr (hS' v).2
  refine ⟨hEmin S' hS'c hS'd, fun hEeq => ?_⟩
  calc _ = ctx.schedAux t M S := hG_eq S
    _ ≤ ctx.schedAux t M S' := hGmin S' hS'c hS'd hEeq
    _ = _ := (hG_eq S').symm
