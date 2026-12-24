import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace E19Leaf2H1

open Finset Function E19BatchAEngine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
open scoped Classical



/-- Exact Type 2 (`9,6,6,6,6,6`) or Type 3 (`9,9,6,6,6,3`) star-5 6-coloring predicate. -/
def HasStar5T2OrT3 (L3 : Finset (Finset (Fin 13))) (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13))) : Prop :=
  ∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
    (∀ c : Fin 5, sOf c ⊆ S c.castSucc) ∧
    v0 ∉ S (Fin.last 5) ∧
    ((∃ r : Fin 5, (S r.castSucc).card = 9 ∧
        (∀ c : Fin 5, c ≠ r → (S c.castSucc).card = 6) ∧
        (S (Fin.last 5)).card = 6) ∨
     (∃ r1 r2 : Fin 5, r1 ≠ r2 ∧ (S r1.castSucc).card = 9 ∧ (S r2.castSucc).card = 9 ∧
        (∀ c : Fin 5, c ≠ r1 → c ≠ r2 → (S c.castSucc).card = 6) ∧
        (S (Fin.last 5)).card = 3))

lemma build_T2_coloring (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (r : Fin 5) (p q a b : (Finset (Fin 13)))
    (hpT : p ∈ T) (hqT : q ∈ T) (haT : a ∈ T) (hbT : b ∈ T)
    (hpq : Disjoint p q) (hab : Disjoint a b)
    (hp_ne_q : p ≠ q) (ha_ne_b : a ≠ b)
    (ha_npq : a ≠ p ∧ a ≠ q) (hb_npq : b ≠ p ∧ b ≠ q)
    (hp_r : Disjoint p (sOf r)) (hq_r : Disjoint q (sOf r))
    (g : Fin 5 → (Finset (Fin 13)))
    (hg_mem : ∀ c ∈ univ.erase r, g c ∈ (((T.erase p).erase q).erase a).erase b ∧ Disjoint (g c) (sOf c))
    (hg_inj : Set.InjOn g (univ.erase r)) :
    HasStar5T2OrT3 L3 v0 sOf := by
  let R4 : Finset (Finset (Fin 13)) := (((T.erase p).erase q).erase a).erase b
  have hR4_card : R4.card = 4 := by
    have hq1 : q ∈ T.erase p := mem_erase.mpr ⟨hp_ne_q.symm, hqT⟩
    have ha1 : a ∈ (T.erase p).erase q := mem_erase.mpr ⟨ha_npq.2, mem_erase.mpr ⟨ha_npq.1, haT⟩⟩
    have hb1 : b ∈ ((T.erase p).erase q).erase a :=
      mem_erase.mpr ⟨ha_ne_b.symm, mem_erase.mpr ⟨hb_npq.2, mem_erase.mpr ⟨hb_npq.1, hbT⟩⟩⟩
    rw [card_erase_of_mem hb1, card_erase_of_mem ha1, card_erase_of_mem hq1, card_erase_of_mem hpT, hT8]
  have hg_img : (univ.erase r).image g = R4 := eq_of_subset_of_card_le
    (fun t ht => by obtain ⟨c, hc, rfl⟩ := mem_image.mp ht; exact (hg_mem c hc).1)
    (by rw [card_image_of_injOn hg_inj, card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin, hR4_card])
  have hg_ne4 : ∀ c ∈ univ.erase r, g c ≠ p ∧ g c ≠ q ∧ g c ≠ a ∧ g c ≠ b := fun c hc => by
    have hm := (hg_mem c hc).1
    exact ⟨(mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).2).1,
           (mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).1,
           (mem_erase.mp (mem_erase.mp hm).2).1, (mem_erase.mp hm).1⟩
  let fT : (Finset (Fin 13)) → Fin 6 := fun t =>
    if t = p ∨ t = q then r.castSucc
    else if t = a ∨ t = b then Fin.last 5
    else if h : ∃ c ∈ univ.erase r, g c = t then h.choose.castSucc
    else Fin.last 5
  have hfT_p : fT p = r.castSucc := by simp [fT]
  have hfT_q : fT q = r.castSucc := by simp [fT]
  have hfT_a : fT a = Fin.last 5 := by simp [fT, ha_npq.1, ha_npq.2]
  have hfT_b : fT b = Fin.last 5 := by simp [fT, hb_npq.1, hb_npq.2]
  have hfT_g : ∀ c ∈ univ.erase r, fT (g c) = c.castSucc := fun c hc => by
    have hn4 := hg_ne4 c hc
    dsimp only [fT]
    rw [if_neg (not_or.mpr ⟨hn4.1, hn4.2.1⟩), if_neg (not_or.mpr ⟨hn4.2.2.1, hn4.2.2.2⟩)]
    have hex : ∃ c' ∈ univ.erase r, g c' = g c := ⟨c, hc, rfl⟩
    rw [dif_pos hex]
    have hspec := hex.choose_spec
    exact congrArg Fin.castSucc (hg_inj hspec.1 hc hspec.2)
  have hT_part : ∀ t ∈ T, t = p ∨ t = q ∨ t = a ∨ t = b ∨ ∃ c ∈ univ.erase r, g c = t := fun t ht => by
    by_cases h1 : t = p ∨ t = q ∨ t = a ∨ t = b
    · rcases h1 with rfl | rfl | rfl | rfl <;> tauto
    · push Not at h1
      have htR : t ∈ R4 := mem_erase.mpr ⟨h1.2.2.2, mem_erase.mpr ⟨h1.2.2.1, mem_erase.mpr ⟨h1.2.1, mem_erase.mpr ⟨h1.1, ht⟩⟩⟩⟩
      rw [← hg_img] at htR
      obtain ⟨c, hc, rfl⟩ := mem_image.mp htR
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩)))
  obtain ⟨c3, S, hc3, hScov, hsOfS, hv05, hScard, hS5card⟩ :=
    build_star5_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def fT
      (fun t ht c hfc => by
        rcases hT_part t ht with rfl | rfl | rfl | rfl | ⟨c', hc', rfl⟩
        · rw [hfT_p] at hfc; have : c = r := Fin.ext (Fin.mk.inj hfc).symm; exact this ▸ hp_r
        · rw [hfT_q] at hfc; have : c = r := Fin.ext (Fin.mk.inj hfc).symm; exact this ▸ hq_r
        · rw [hfT_a] at hfc; exact absurd (Fin.mk.inj hfc) (by omega)
        · rw [hfT_b] at hfc; exact absurd (Fin.mk.inj hfc) (by omega)
        · rw [hfT_g c' hc'] at hfc; have : c = c' := Fin.ext (Fin.mk.inj hfc).symm; exact this ▸ (hg_mem c' hc').2)
      (fun t1 ht1 t2 ht2 hne heq => by
        rcases hT_part t1 ht1 with rfl | rfl | rfl | rfl | ⟨c1, hc1, rfl⟩ <;>
        rcases hT_part t2 ht2 with rfl | rfl | rfl | rfl | ⟨c2, hc2, rfl⟩
        all_goals try exact absurd rfl hne
        all_goals try exact hpq
        all_goals try exact hpq.symm
        all_goals try exact hab
        all_goals try exact hab.symm
        all_goals try (rw [hfT_p, hfT_a] at heq; exact absurd (Fin.mk.inj heq) (by omega))
        all_goals try (rw [hfT_p, hfT_b] at heq; exact absurd (Fin.mk.inj heq) (by omega))
        all_goals try (rw [hfT_q, hfT_a] at heq; exact absurd (Fin.mk.inj heq) (by omega))
        all_goals try (rw [hfT_q, hfT_b] at heq; exact absurd (Fin.mk.inj heq) (by omega))
        all_goals try (first
          | (rw [hfT_p, hfT_g c2 hc2] at heq; exact absurd (Fin.ext (Fin.mk.inj heq).symm) (mem_erase.mp hc2).1)
          | (rw [hfT_q, hfT_g c2 hc2] at heq; exact absurd (Fin.ext (Fin.mk.inj heq).symm) (mem_erase.mp hc2).1)
          | (rw [hfT_a, hfT_g c2 hc2] at heq; exact absurd (Fin.mk.inj heq) (by omega))
          | (rw [hfT_b, hfT_g c2 hc2] at heq; exact absurd (Fin.mk.inj heq) (by omega))
          | (rw [hfT_g c1 hc1, hfT_p] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)) (mem_erase.mp hc1).1)
          | (rw [hfT_g c1 hc1, hfT_q] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)) (mem_erase.mp hc1).1)
          | (rw [hfT_g c1 hc1, hfT_a] at heq; exact absurd (Fin.mk.inj heq) (by omega))
          | (rw [hfT_g c1 hc1, hfT_b] at heq; exact absurd (Fin.mk.inj heq) (by omega))
          | (rw [hfT_g c1 hc1, hfT_g c2 hc2] at heq; exact absurd (congrArg g (Fin.ext (Fin.mk.inj heq))) hne)))
  refine ⟨c3, S, hc3, hScov, hsOfS, hv05, Or.inl ⟨r, ?_, ?_, ?_⟩⟩
  · have hfilt : T.filter (fun t => fT t = r.castSucc) = {p, q} := by
      ext t; simp only [mem_filter, mem_insert, mem_singleton]; constructor
      · rintro ⟨ht, hft⟩
        rcases hT_part t ht with rfl | rfl | rfl | rfl | ⟨c', hc', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hfT_a] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · rw [hfT_b] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · rw [hfT_g c' hc'] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)) (mem_erase.mp hc').1
      · rintro (rfl | rfl)
        · exact ⟨hpT, hfT_p⟩
        · exact ⟨hqT, hfT_q⟩
    have hc := hScard r; change (S r.castSucc).card = 3 + 3 * (T.filter fun t => fT t = r.castSucc).card at hc
    rw [hc, hfilt, card_pair hp_ne_q]
  · intro c hcr
    have hc_er : c ∈ univ.erase r := mem_erase.mpr ⟨hcr, mem_univ _⟩
    have hfilt : T.filter (fun t => fT t = c.castSucc) = {g c} := by
      ext t; simp only [mem_filter, mem_singleton]; constructor
      · rintro ⟨ht, hft⟩
        rcases hT_part t ht with rfl | rfl | rfl | rfl | ⟨c', hc', rfl⟩
        · rw [hfT_p] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)).symm hcr
        · rw [hfT_q] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)).symm hcr
        · rw [hfT_a] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · rw [hfT_b] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · rw [hfT_g c' hc'] at hft; exact congrArg g (Fin.ext (Fin.mk.inj hft))
      · rintro rfl
        have hgm : g c ∈ T := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hg_mem c hc_er).1)))
        exact ⟨hgm, hfT_g c hc_er⟩
    have hc := hScard c; change (S c.castSucc).card = 3 + 3 * (T.filter fun t => fT t = c.castSucc).card at hc
    rw [hc, hfilt, card_singleton]
  · have hfilt : T.filter (fun t => fT t = Fin.last 5) = {a, b} := by
      ext t; simp only [mem_filter, mem_insert, mem_singleton]; constructor
      · rintro ⟨ht, hft⟩
        rcases hT_part t ht with rfl | rfl | rfl | rfl | ⟨c', hc', rfl⟩
        · rw [hfT_p] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · rw [hfT_q] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hfT_g c' hc'] at hft; exact absurd (Fin.mk.inj hft) (by omega)
      · rintro (rfl | rfl)
        · exact ⟨haT, hfT_a⟩
        · exact ⟨hbT, hfT_b⟩
    change (S (Fin.last 5)).card = 3 * (T.filter fun t => fT t = Fin.last 5).card at hS5card
    rw [hS5card, hfilt, card_pair ha_ne_b]

/-- Build a Type 3 `(9,9,6,6,6,3)` coloring from `(r1, p, q)`, `(r2, a, b)` (`r1 ≠ r2`),
    and a 3-matching `g` of `(univ.erase r1).erase r2` into `T \ {p, q, a, b}` (size 4, leaving 1 triple for color 5). -/
lemma build_T3_coloring (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (r1 r2 : Fin 5) (hr12 : r1 ≠ r2) (p q a b : (Finset (Fin 13)))
    (hpT : p ∈ T) (hqT : q ∈ T) (haT : a ∈ T) (hbT : b ∈ T)
    (hpq : Disjoint p q) (hab : Disjoint a b)
    (hp_ne_q : p ≠ q) (ha_ne_b : a ≠ b)
    (ha_npq : a ≠ p ∧ a ≠ q) (hb_npq : b ≠ p ∧ b ≠ q)
    (hp_r1 : Disjoint p (sOf r1)) (hq_r1 : Disjoint q (sOf r1))
    (ha_r2 : Disjoint a (sOf r2)) (hb_r2 : Disjoint b (sOf r2))
    (g : Fin 5 → (Finset (Fin 13)))
    (hg_mem : ∀ c ∈ (univ.erase r1).erase r2, g c ∈ (((T.erase p).erase q).erase a).erase b ∧ Disjoint (g c) (sOf c))
    (hg_inj : Set.InjOn g ((univ.erase r1).erase r2)) :
    HasStar5T2OrT3 L3 v0 sOf := by
  let B3 : Finset (Fin 5) := (univ.erase r1).erase r2
  let R4 : Finset (Finset (Fin 13)) := (((T.erase p).erase q).erase a).erase b
  have hB3_card : B3.card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hr12.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ r1), card_univ, Fintype.card_fin]
  have hR4_card : R4.card = 4 := by
    have hq1 : q ∈ T.erase p := mem_erase.mpr ⟨hp_ne_q.symm, hqT⟩
    have ha1 : a ∈ (T.erase p).erase q := mem_erase.mpr ⟨ha_npq.2, mem_erase.mpr ⟨ha_npq.1, haT⟩⟩
    have hb1 : b ∈ ((T.erase p).erase q).erase a :=
      mem_erase.mpr ⟨ha_ne_b.symm, mem_erase.mpr ⟨hb_npq.2, mem_erase.mpr ⟨hb_npq.1, hbT⟩⟩⟩
    rw [card_erase_of_mem hb1, card_erase_of_mem ha1, card_erase_of_mem hq1, card_erase_of_mem hpT, hT8]
  have hImg_sub : B3.image g ⊆ R4 := fun t ht => by obtain ⟨c, hc, rfl⟩ := mem_image.mp ht; exact (hg_mem c hc).1
  have hImg_card : (B3.image g).card = 3 := by rw [card_image_of_injOn hg_inj, hB3_card]
  have hDiff_card : (R4 \ B3.image g).card = 1 := by
    rw [card_sdiff_of_subset hImg_sub, hR4_card, hImg_card]
  obtain ⟨z, hz_eq⟩ := card_eq_one.mp hDiff_card
  have hzR4 : z ∈ R4 := (mem_sdiff.mp (hz_eq.symm ▸ mem_singleton_self z)).1
  have hznImg : z ∉ B3.image g := (mem_sdiff.mp (hz_eq.symm ▸ mem_singleton_self z)).2
  have hzT : z ∈ T := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hzR4)))
  have hz_ne4 : z ≠ p ∧ z ≠ q ∧ z ≠ a ∧ z ≠ b :=
    ⟨(mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hzR4).2).2).2).1,
     (mem_erase.mp (mem_erase.mp (mem_erase.mp hzR4).2).2).1,
     (mem_erase.mp (mem_erase.mp hzR4).2).1, (mem_erase.mp hzR4).1⟩
  have hg_ne4 : ∀ c ∈ B3, g c ≠ p ∧ g c ≠ q ∧ g c ≠ a ∧ g c ≠ b := fun c hc => by
    have hm := (hg_mem c hc).1
    exact ⟨(mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).2).1,
           (mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).1,
           (mem_erase.mp (mem_erase.mp hm).2).1, (mem_erase.mp hm).1⟩
  let fT : (Finset (Fin 13)) → Fin 6 := fun t =>
    if t = p ∨ t = q then r1.castSucc
    else if t = a ∨ t = b then r2.castSucc
    else if h : ∃ c ∈ B3, g c = t then h.choose.castSucc
    else Fin.last 5
  have hfT_p : fT p = r1.castSucc := by simp [fT]
  have hfT_q : fT q = r1.castSucc := by simp [fT]
  have hfT_a : fT a = r2.castSucc := by simp [fT, ha_npq.1, ha_npq.2]
  have hfT_b : fT b = r2.castSucc := by simp [fT, hb_npq.1, hb_npq.2]
  have hfT_z : fT z = Fin.last 5 := by
    dsimp only [fT]
    rw [if_neg (not_or.mpr ⟨hz_ne4.1, hz_ne4.2.1⟩), if_neg (not_or.mpr ⟨hz_ne4.2.2.1, hz_ne4.2.2.2⟩),
        dif_neg (fun ⟨c, hc, hgc⟩ => hznImg (mem_image.mpr ⟨c, hc, hgc⟩))]
  have hfT_g : ∀ c ∈ B3, fT (g c) = c.castSucc := fun c hc => by
    have hn4 := hg_ne4 c hc
    dsimp only [fT]
    rw [if_neg (not_or.mpr ⟨hn4.1, hn4.2.1⟩), if_neg (not_or.mpr ⟨hn4.2.2.1, hn4.2.2.2⟩)]
    have hex : ∃ c' ∈ B3, g c' = g c := ⟨c, hc, rfl⟩
    rw [dif_pos hex]
    exact congrArg Fin.castSucc (hg_inj hex.choose_spec.1 hc hex.choose_spec.2)
  have hT_part : ∀ t ∈ T, t = p ∨ t = q ∨ t = a ∨ t = b ∨ t = z ∨ ∃ c ∈ B3, g c = t := fun t ht => by
    by_cases h1 : t = p ∨ t = q ∨ t = a ∨ t = b
    · rcases h1 with rfl | rfl | rfl | rfl <;> tauto
    · push Not at h1
      have htR : t ∈ R4 := mem_erase.mpr ⟨h1.2.2.2, mem_erase.mpr ⟨h1.2.2.1, mem_erase.mpr ⟨h1.2.1, mem_erase.mpr ⟨h1.1, ht⟩⟩⟩⟩
      by_cases htg : t ∈ B3.image g
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp htg
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩))))
      · have htz : t = z := mem_singleton.mp (hz_eq ▸ mem_sdiff.mpr ⟨htR, htg⟩)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htz))))
  obtain ⟨c3, S, hc3, hScov, hsOfS, hv05, hScard, hS5card⟩ :=
    build_star5_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def fT
      (fun t ht c hfc => by
        rcases hT_part t ht with rfl | rfl | rfl | rfl | rfl | ⟨c', hc', rfl⟩
        · rw [hfT_p] at hfc; exact (Fin.ext (Fin.mk.inj hfc).symm : c = r1) ▸ hp_r1
        · rw [hfT_q] at hfc; exact (Fin.ext (Fin.mk.inj hfc).symm : c = r1) ▸ hq_r1
        · rw [hfT_a] at hfc; exact (Fin.ext (Fin.mk.inj hfc).symm : c = r2) ▸ ha_r2
        · rw [hfT_b] at hfc; exact (Fin.ext (Fin.mk.inj hfc).symm : c = r2) ▸ hb_r2
        · rw [hfT_z] at hfc; exact absurd (Fin.mk.inj hfc) (by omega)
        · rw [hfT_g c' hc'] at hfc; exact (Fin.ext (Fin.mk.inj hfc).symm : c = c') ▸ (hg_mem c' hc').2)
      (fun t1 ht1 t2 ht2 hne heq => by
        rcases hT_part t1 ht1 with rfl | rfl | rfl | rfl | rfl | ⟨c1, hc1, rfl⟩ <;>
        rcases hT_part t2 ht2 with rfl | rfl | rfl | rfl | rfl | ⟨c2, hc2, rfl⟩
        all_goals try exact absurd rfl hne
        all_goals try exact hpq
        all_goals try exact hpq.symm
        all_goals try exact hab
        all_goals try exact hab.symm
        all_goals try (first
          | (rw [hfT_p, hfT_a] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)) hr12)
          | (rw [hfT_p, hfT_b] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)) hr12)
          | (rw [hfT_q, hfT_a] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)) hr12)
          | (rw [hfT_q, hfT_b] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)) hr12)
          | (rw [hfT_a, hfT_p] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)).symm hr12)
          | (rw [hfT_a, hfT_q] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)).symm hr12)
          | (rw [hfT_b, hfT_p] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)).symm hr12)
          | (rw [hfT_b, hfT_q] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)).symm hr12)
          | (rw [hfT_p, hfT_z] at heq; exact absurd (Fin.mk.inj heq) (by omega))
          | (rw [hfT_q, hfT_z] at heq; exact absurd (Fin.mk.inj heq) (by omega))
          | (rw [hfT_a, hfT_z] at heq; exact absurd (Fin.mk.inj heq) (by omega))
          | (rw [hfT_b, hfT_z] at heq; exact absurd (Fin.mk.inj heq) (by omega))
          | (rw [hfT_p, hfT_g c2 hc2] at heq; exact absurd (Fin.ext (Fin.mk.inj heq).symm) (mem_erase.mp (mem_erase.mp hc2).2).1)
          | (rw [hfT_q, hfT_g c2 hc2] at heq; exact absurd (Fin.ext (Fin.mk.inj heq).symm) (mem_erase.mp (mem_erase.mp hc2).2).1)
          | (rw [hfT_a, hfT_g c2 hc2] at heq; exact absurd (Fin.ext (Fin.mk.inj heq).symm) (mem_erase.mp hc2).1)
          | (rw [hfT_b, hfT_g c2 hc2] at heq; exact absurd (Fin.ext (Fin.mk.inj heq).symm) (mem_erase.mp hc2).1)
          | (rw [hfT_z, hfT_g c2 hc2] at heq; exact absurd (Fin.mk.inj heq) (by omega))
          | (rw [hfT_g c1 hc1, hfT_p] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)) (mem_erase.mp (mem_erase.mp hc1).2).1)
          | (rw [hfT_g c1 hc1, hfT_q] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)) (mem_erase.mp (mem_erase.mp hc1).2).1)
          | (rw [hfT_g c1 hc1, hfT_a] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)) (mem_erase.mp hc1).1)
          | (rw [hfT_g c1 hc1, hfT_b] at heq; exact absurd (Fin.ext (Fin.mk.inj heq)) (mem_erase.mp hc1).1)
          | (rw [hfT_g c1 hc1, hfT_z] at heq; exact absurd (Fin.mk.inj heq) (by omega))
          | (rw [hfT_g c1 hc1, hfT_g c2 hc2] at heq; exact absurd (congrArg g (Fin.ext (Fin.mk.inj heq))) hne)))
  refine ⟨c3, S, hc3, hScov, hsOfS, hv05, Or.inr ⟨r1, r2, hr12, ?_, ?_, ?_, ?_⟩⟩
  · have hfilt : T.filter (fun t => fT t = r1.castSucc) = {p, q} := by
      ext t; simp only [mem_filter, mem_insert, mem_singleton]; constructor
      · rintro ⟨ht, hft⟩
        rcases hT_part t ht with rfl | rfl | rfl | rfl | rfl | ⟨c', hc', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hfT_a] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)).symm hr12
        · rw [hfT_b] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)).symm hr12
        · rw [hfT_z] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · rw [hfT_g c' hc'] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)) (mem_erase.mp (mem_erase.mp hc').2).1
      · rintro (rfl | rfl) <;> [exact ⟨hpT, hfT_p⟩; exact ⟨hqT, hfT_q⟩]
    have hc := hScard r1; change (S r1.castSucc).card = 3 + 3 * (T.filter fun t => fT t = r1.castSucc).card at hc
    rw [hc, hfilt, card_pair hp_ne_q]
  · have hfilt : T.filter (fun t => fT t = r2.castSucc) = {a, b} := by
      ext t; simp only [mem_filter, mem_insert, mem_singleton]; constructor
      · rintro ⟨ht, hft⟩
        rcases hT_part t ht with rfl | rfl | rfl | rfl | rfl | ⟨c', hc', rfl⟩
        · rw [hfT_p] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)) hr12
        · rw [hfT_q] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)) hr12
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hfT_z] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · rw [hfT_g c' hc'] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)) (mem_erase.mp hc').1
      · rintro (rfl | rfl) <;> [exact ⟨haT, hfT_a⟩; exact ⟨hbT, hfT_b⟩]
    have hc := hScard r2; change (S r2.castSucc).card = 3 + 3 * (T.filter fun t => fT t = r2.castSucc).card at hc
    rw [hc, hfilt, card_pair ha_ne_b]
  · intro c hcr1 hcr2
    have hcB3 : c ∈ B3 := mem_erase.mpr ⟨hcr2, mem_erase.mpr ⟨hcr1, mem_univ _⟩⟩
    have hfilt : T.filter (fun t => fT t = c.castSucc) = {g c} := by
      ext t; simp only [mem_filter, mem_singleton]; constructor
      · rintro ⟨ht, hft⟩
        rcases hT_part t ht with rfl | rfl | rfl | rfl | rfl | ⟨c', hc', rfl⟩
        · rw [hfT_p] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)).symm hcr1
        · rw [hfT_q] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)).symm hcr1
        · rw [hfT_a] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)).symm hcr2
        · rw [hfT_b] at hft; exact absurd (Fin.ext (Fin.mk.inj hft)).symm hcr2
        · rw [hfT_z] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · rw [hfT_g c' hc'] at hft; exact congrArg g (Fin.ext (Fin.mk.inj hft))
      · rintro rfl
        exact ⟨mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hg_mem c hcB3).1))), hfT_g c hcB3⟩
    have hc := hScard c; change (S c.castSucc).card = 3 + 3 * (T.filter fun t => fT t = c.castSucc).card at hc
    rw [hc, hfilt, card_singleton]
  · have hfilt : T.filter (fun t => fT t = Fin.last 5) = {z} := by
      ext t; simp only [mem_filter, mem_singleton]; constructor
      · rintro ⟨ht, hft⟩
        rcases hT_part t ht with rfl | rfl | rfl | rfl | rfl | ⟨c', hc', rfl⟩
        · rw [hfT_p] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · rw [hfT_q] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · rw [hfT_a] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · rw [hfT_b] at hft; exact absurd (Fin.mk.inj hft) (by omega)
        · rfl
        · rw [hfT_g c' hc'] at hft; exact absurd (Fin.mk.inj hft) (by omega)
      · rintro rfl; exact ⟨hzT, hfT_z⟩
    change (S (Fin.last 5)).card = 3 * (T.filter fun t => fT t = Fin.last 5).card at hS5card
    rw [hS5card, hfilt, card_singleton]

lemma exists_T2_or_T3_of_d2_disj (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hL13 : L3.card = 13) (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (hnocl3 : ∀ C : Finset (Fin 5), C.card = 3 → (T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)).card ≤ 2)
    (c0 : Fin 5) (p q : (Finset (Fin 13))) (hpT : p ∈ T) (hqT : q ∈ T) (hpq_ne : p ≠ q) (hpq : Disjoint p q)
    (hDc0 : T.filter (fun t => Disjoint t (sOf c0)) = {p, q}) :
    HasStar5T2OrT3 L3 v0 sOf := by
  have hp_c0 : Disjoint p (sOf c0) :=
    (mem_filter.mp (show p ∈ T.filter (fun t => Disjoint t (sOf c0)) by rw [hDc0]; exact mem_insert_self p {q})).2
  have hq_c0 : Disjoint q (sOf c0) :=
    (mem_filter.mp (show q ∈ T.filter (fun t => Disjoint t (sOf c0)) by rw [hDc0]; exact mem_insert_of_mem (mem_singleton_self q))).2
  let Rem6 : Finset (Finset (Fin 13)) := (T.erase p).erase q
  have hRem6_card : Rem6.card = 6 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq_ne.symm, hqT⟩), card_erase_of_mem hpT, hT8]
  -- Every t ∈ Rem6 hits sOf c0! By star5_no_K5_in_Hit1, Rem6 (size 6 ≥ 5) is NOT pairwise intersecting!
  have hRem6_hit : ∀ t ∈ Rem6, ¬ Disjoint t (sOf c0) := fun t ht hdj => by
    have htT := mem_of_mem_erase (mem_of_mem_erase ht)
    have hmem : t ∈ ({p, q} : Finset (Finset (Fin 13))) := hDc0 ▸ mem_filter.mpr ⟨htT, hdj⟩
    rcases mem_insert.mp hmem with rfl | h
    · exact (mem_erase.mp (mem_erase.mp ht).2).1 rfl
    · exact (mem_erase.mp ht).1 (mem_singleton.mp h)
  have hex_ab : ∃ a ∈ Rem6, ∃ b ∈ Rem6, a ≠ b ∧ Disjoint a b := by
    by_contra hnone; push Not at hnone
    obtain ⟨t, htR, hdj⟩ := star5_no_K5_in_Hit1 L3 hcard3 hlin hd5 v0 sOf hsOf_mem hsOf_v0 T hT_def c0 Rem6
      (fun t ht => mem_of_mem_erase (mem_of_mem_erase ht)) (by omega)
      (fun a ha b hb => by
        by_cases hab : a = b
        · subst hab; exact card_pos.mp (by rw [inter_self, hcard3 a (mem_filter.mp (show a ∈ L3.filter fun x => v0 ∉ x from hT_def ▸ mem_of_mem_erase (mem_of_mem_erase ha))).1]; omega)
        · exact not_disjoint_iff_nonempty_inter.mp (hnone a ha b hb hab))
    exact hRem6_hit t htR hdj
  obtain ⟨a, haR, b, hbR, hab_ne, hab⟩ := hex_ab
  let R4 : Finset (Finset (Fin 13)) := (Rem6.erase a).erase b
  let B4 : Finset (Fin 5) := univ.erase c0
  have ha_npq : a ≠ p ∧ a ≠ q := ⟨(mem_erase.mp (mem_erase.mp haR).2).1, (mem_erase.mp haR).1⟩
  have hb_npq : b ≠ p ∧ b ≠ q := ⟨(mem_erase.mp (mem_erase.mp hbR).2).1, (mem_erase.mp hbR).1⟩
  have haT : a ∈ T := mem_of_mem_erase (mem_of_mem_erase haR)
  have hbT : b ∈ T := mem_of_mem_erase (mem_of_mem_erase hbR)
  -- Key neighborhood lower bound in Rem6: for ANY A ⊆ B4, N_{Rem6}(A) = N_T(insert c0 A) \ {p, q}!
  have hN_Rem6 : ∀ A ⊆ B4,
      (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card =
      (T.filter fun t => ∃ c ∈ insert c0 A, Disjoint t (sOf c)).card - 2 := by
    intro A hAB4
    have hdisj_pq : Disjoint (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) {p, q} :=
      disjoint_left.mpr fun t ht hpq' => by
        have htR := (mem_filter.mp ht).1
        rcases mem_insert.mp hpq' with rfl | h
        · exact (mem_erase.mp (mem_erase.mp htR).2).1 rfl
        · exact (mem_erase.mp htR).1 (mem_singleton.mp h)
    have hunion : (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {p, q} =
        T.filter fun t => ∃ c ∈ insert c0 A, Disjoint t (sOf c) := by
      ext t; simp only [mem_union, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro (⟨htR, c, hcA, hdj⟩ | rfl | rfl)
        · exact ⟨mem_of_mem_erase (mem_of_mem_erase htR), c, Or.inr hcA, hdj⟩
        · exact ⟨hpT, c0, Or.inl rfl, hp_c0⟩
        · exact ⟨hqT, c0, Or.inl rfl, hq_c0⟩
      · rintro ⟨htT, c, rfl | hcA, hdj⟩
        · have : t ∈ ({p, q} : Finset (Finset (Fin 13))) := hDc0 ▸ mem_filter.mpr ⟨htT, hdj⟩
          rcases mem_insert.mp this with rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (mem_singleton.mp h))
        · by_cases hpq' : t = p ∨ t = q
          · exact Or.inr hpq'
          · push Not at hpq'
            exact Or.inl ⟨mem_erase.mpr ⟨hpq'.2, mem_erase.mpr ⟨hpq'.1, htT⟩⟩, c, hcA, hdj⟩
    have hcard := card_union_of_disjoint hdisj_pq
    rw [hunion, card_pair hpq_ne] at hcard; omega
  have hNT := star5_NT_nocl3 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def hT8 hnocl3
  -- Notice: for A ⊆ B4 with |A| ≥ 2, |N_{R4}(A)| ≥ |N_{Rem6}(A)| - 2 ≥ |A| ALWAYS!
  have hR4_ge_sub2 : ∀ A ⊆ B4,
      (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card - 2 ≤
      (R4.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := by
    intro A _
    have hsub : (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) \ {a, b} ⊆
        R4.filter fun t => ∃ c ∈ A, Disjoint t (sOf c) := fun t ht => by
      have ht1 := (mem_sdiff.mp ht).1; have ht2 := (mem_sdiff.mp ht).2
      have hna : t ≠ a := fun h => ht2 (by rw [h]; exact mem_insert_self a {b})
      have hnb : t ≠ b := fun h => ht2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self b))
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hnb, mem_erase.mpr ⟨hna, (mem_filter.mp ht1).1⟩⟩, (mem_filter.mp ht1).2⟩
    have hle := card_le_card hsub
    have hsp := card_sdiff_add_card_inter (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) {a, b}
    have hi : ((Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∩ {a, b}).card ≤ 2 :=
      (card_le_card inter_subset_right).trans (by rw [card_pair hab_ne])
    omega
  have hHall_ge2 : ∀ A ⊆ B4, 2 ≤ A.card → A.card ≤ (R4.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := by
    intro A hAB4 hA2
    have hc0A : c0 ∉ A := fun h => (mem_erase.mp (hAB4 h)).1 rfl
    have hins_card : (insert c0 A).card = A.card + 1 := card_insert_of_notMem hc0A
    have hA_le4 : A.card ≤ 4 := (card_le_card hAB4).trans (by rw [card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin])
    have hNR := hN_Rem6 A hAB4
    have hR4 := hR4_ge_sub2 A hAB4
    by_cases h2 : A.card = 2
    · have := (hNT (insert c0 A)).2.1 (by omega); omega
    · have := (hNT (insert c0 A)).2.2 (by omega); omega
  -- Case split on whether |A| = 1 holds for all c ∈ B4!
  by_cases h1 : ∀ c ∈ B4, 1 ≤ (R4.filter fun t => Disjoint t (sOf c)).card
  · -- Type 2 holds!
    obtain ⟨g, hg_mem, hg_inj⟩ := exists_matching_of_hall sOf B4 R4 (fun A hAB4 => by
      by_cases h0 : A.card = 0
      · omega
      · by_cases ha1 : A.card = 1
        · obtain ⟨c, rfl⟩ := card_eq_one.mp ha1
          have hcB4 : c ∈ B4 := hAB4 (mem_singleton_self c)
          simpa using h1 c hcB4
        · exact hHall_ge2 A hAB4 (by omega))
    exact build_T2_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      c0 p q a b hpT hqT haT hbT hpq hab hpq_ne hab_ne ha_npq hb_npq hp_c0 hq_c0 g hg_mem hg_inj
  · -- Some c1 ∈ B4 has N_{R4}(c1) = ∅! Since |N_{Rem6}(c1)| ≥ 4 - 2 = 2, N_{Rem6}(c1) = {a, b} => Type 3!
    push Not at h1
    obtain ⟨c1, hc1B4, hc1_zero⟩ := h1
    have hc10 : c1 ≠ c0 := (mem_erase.mp hc1B4).1
    have hN_c1_ge2 : 2 ≤ (Rem6.filter fun t => Disjoint t (sOf c1)).card := by
      have hNR := hN_Rem6 {c1} (singleton_subset_iff.mpr hc1B4)
      have h2 := (hNT (insert c0 {c1})).1 (card_pair hc10.symm)
      have hfilt : (Rem6.filter fun t => ∃ c ∈ ({c1} : Finset (Fin 5)), Disjoint t (sOf c)) =
          Rem6.filter fun t => Disjoint t (sOf c1) := by ext t; simp
      rw [hfilt] at hNR; omega
    have hsub_ab : (Rem6.filter fun t => Disjoint t (sOf c1)) ⊆ {a, b} := fun t ht => by
      by_contra hnab
      have hna : t ≠ a := fun h => hnab (by rw [h]; exact mem_insert_self a {b})
      have hnb : t ≠ b := fun h => hnab (by rw [h]; exact mem_insert_of_mem (mem_singleton_self b))
      have htR4 : t ∈ R4.filter fun x => Disjoint x (sOf c1) :=
        mem_filter.mpr ⟨mem_erase.mpr ⟨hnb, mem_erase.mpr ⟨hna, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩
      have := card_pos.mpr ⟨t, htR4⟩; omega
    have heq_ab : Rem6.filter (fun t => Disjoint t (sOf c1)) = {a, b} :=
      eq_of_subset_of_card_le hsub_ab (by rw [card_pair hab_ne]; exact hN_c1_ge2)
    have ha_c1 : Disjoint a (sOf c1) :=
      (mem_filter.mp (show a ∈ Rem6.filter (fun t => Disjoint t (sOf c1)) by rw [heq_ab]; exact mem_insert_self a {b})).2
    have hb_c1 : Disjoint b (sOf c1) :=
      (mem_filter.mp (show b ∈ Rem6.filter (fun t => Disjoint t (sOf c1)) by rw [heq_ab]; exact mem_insert_of_mem (mem_singleton_self b))).2
    -- Match B3 = B4.erase c1 into R4!
    let B3 : Finset (Fin 5) := B4.erase c1
    obtain ⟨g, hg_mem, hg_inj⟩ := exists_matching_of_hall sOf B3 R4 (fun A hAB3 => by
      by_cases h0 : A.card = 0
      · omega
      · have hAB4 : A ⊆ B4 := hAB3.trans (erase_subset _ _)
        have hc1A : c1 ∉ A := fun h => (mem_erase.mp (hAB3 h)).1 rfl
        have hc0A : c0 ∉ A := fun h => (mem_erase.mp (hAB4 h)).1 rfl
        -- N_{R4}(A) = N_{R4}(insert c1 A) since N_{R4}(c1) = ∅!
        have heq_c1 : (R4.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) =
            R4.filter fun t => ∃ c ∈ insert c1 A, Disjoint t (sOf c) := by
          ext t; simp only [mem_filter, mem_insert]; constructor
          · rintro ⟨htR4, c, hcA, hdj⟩; exact ⟨htR4, c, Or.inr hcA, hdj⟩
          · rintro ⟨htR4, c, hc_eq | hcA, hdj⟩
            · have ht_f : t ∈ R4.filter fun x => Disjoint x (sOf c1) := mem_filter.mpr ⟨htR4, hc_eq ▸ hdj⟩
              have := card_pos.mpr ⟨t, ht_f⟩; omega
            · exact ⟨htR4, c, hcA, hdj⟩
        rw [heq_c1]
        have hins_sub : insert c1 A ⊆ B4 := insert_subset hc1B4 hAB4
        have hins_c : (insert c1 A).card = A.card + 1 := card_insert_of_notMem hc1A
        have hge := hHall_ge2 (insert c1 A) hins_sub (by omega)
        omega)
    exact build_T3_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      c0 c1 hc10.symm p q a b hpT hqT haT hbT hpq hab hpq_ne hab_ne ha_npq hb_npq hp_c0 hq_c0 ha_c1 hb_c1 g hg_mem hg_inj

/-- Part A Case 1 (3-clone: `∃ C0, |C0| = 3 ∧ |Hit3(C0)| = 3`):
    always yields a Type 2 star-5 6-coloring! -/
lemma exists_T2_or_T3_of_3clone (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (hno3s : ∀ s0 ∈ L3, ∃ t ∈ L3, Disjoint t s0)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (C0 : Finset (Fin 5)) (hC0 : C0.card = 3)
    (K0 : Finset (Finset (Fin 13))) (hK0_def : K0 = T.filter fun t => ∀ c ∈ C0, ¬ Disjoint t (sOf c))
    (hK0 : K0.card = 3) :
    HasStar5T2OrT3 L3 v0 sOf := by
  have hK0_sub : K0 ⊆ T := hK0_def ▸ filter_subset _ _
  have hK0_hit : ∀ k ∈ K0, ∀ c ∈ C0, ¬ Disjoint k (sOf c) := fun k hk =>
    (mem_filter.mp (show k ∈ T.filter (fun t => ∀ c ∈ C0, ¬ Disjoint t (sOf c)) by rw [← hK0_def]; exact hk)).2
  -- Pairwise disjointness of (sOf c).erase v0
  have hpw_all : ∀ c1 c2 : Fin 5, c1 ≠ c2 → Disjoint ((sOf c1).erase v0) ((sOf c2).erase v0) := fun c1 c2 hne =>
    disjoint_left.mpr fun x h1 h2 => by
      have hsub : ({v0, x} : Finset (Fin 13)) ⊆ sOf c1 ∩ sOf c2 :=
        insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
      have := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => hne (hsOf_inj h)))
      rw [card_pair (mem_erase.mp h1).1.symm] at this; omega
  let D2 : Finset (Fin 5) := univ \ C0
  have hD2_c : D2.card = 2 := by
    rw [card_sdiff_of_subset (subset_univ C0), card_univ, Fintype.card_fin, hC0]
  obtain ⟨d1_0, d2_0, hd12_0, hD2_eq⟩ := card_eq_two.mp hD2_c
  let R5 : Finset (Finset (Fin 13)) := T \ K0
  have hR5_c : R5.card = 5 := by rw [card_sdiff_of_subset hK0_sub, hT8, hK0]
  -- Every k ∈ K0 is disjoint from sOf d for every d ∈ D2 (since k hits all 3 of C0 and |k|=3, v0 ∉ k)
  let U6 : Finset (Fin 13) := C0.biUnion fun c => (sOf c).erase v0
  have hK0_sub_U6 : ∀ k ∈ K0, k ⊆ U6 := fun k hk => by
    have hkT : k ∈ L3.filter fun b => v0 ∉ b := hT_def ▸ hK0_sub hk
    have hkL := (mem_filter.mp hkT).1; have hkv0 := (mem_filter.mp hkT).2
    have hmap : ∀ c ∈ C0, ∃ x ∈ k ∩ U6, x ∈ (sOf c).erase v0 := fun c hc => by
      obtain ⟨x, hxk, hxsc⟩ := not_disjoint_iff.mp (hK0_hit k hk c hc)
      have hxv0 : x ≠ v0 := fun h => hkv0 (h ▸ hxk)
      exact ⟨x, mem_inter.mpr ⟨hxk, mem_biUnion.mpr ⟨c, hc, mem_erase.mpr ⟨hxv0, hxsc⟩⟩⟩, mem_erase.mpr ⟨hxv0, hxsc⟩⟩
    have h1 := card_le_card_of_injOn (fun c => if h : c ∈ C0 then (hmap c h).choose else v0)
      (fun c hc => by have hc' : c ∈ C0 := mem_coe.mp hc; dsimp only; rw [dif_pos hc']; exact mem_coe.mpr (hmap c hc').choose_spec.1)
      (fun c1 h1 c2 h2 heq => by
        have h1' : c1 ∈ C0 := mem_coe.mp h1; have h2' : c2 ∈ C0 := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        exact disjoint_left.mp (hpw_all c1 c2 hne) (hmap c1 h1').choose_spec.2 (heq ▸ (hmap c2 h2').choose_spec.2))
    rw [hC0] at h1
    exact (eq_of_subset_of_card_le inter_subset_left (by rw [hcard3 k hkL]; exact h1)) ▸ inter_subset_right
  have hK0_disj_D2 : ∀ k ∈ K0, ∀ d ∈ D2, Disjoint k (sOf d) := fun k hk d hd =>
    disjoint_left.mpr fun x hxk hxsd => by
      have hkT : k ∈ L3.filter fun b => v0 ∉ b := hT_def ▸ hK0_sub hk
      have hxv0 : x ≠ v0 := fun h => (mem_filter.mp hkT).2 (h ▸ hxk)
      obtain ⟨c, hcC0, hxc⟩ := mem_biUnion.mp (hK0_sub_U6 k hk hxk)
      have hcd : c ≠ d := fun h => (mem_sdiff.mp hd).2 (h ▸ hcC0)
      exact disjoint_left.mp (hpw_all c d hcd) hxc (mem_erase.mpr ⟨hxv0, hxsd⟩)
  -- Every c ∈ C0 has D(c) ⊆ R5
  have hDc_sub_R5 : ∀ c ∈ C0, T.filter (fun t => Disjoint t (sOf c)) ⊆ R5 := fun c hc t ht =>
    mem_sdiff.mpr ⟨(mem_filter.mp ht).1, fun hk => hK0_hit t hk c hc (mem_filter.mp ht).2⟩
  -- Pick u1 ∈ R5 ∩ (D(d1_0) ∪ D(d2_0)) such that ∀ c ∈ C0, ∃ t ∈ R5.erase u1, Disjoint t (sOf c)
  let DR : Finset (Finset (Fin 13)) := R5.filter fun t => Disjoint t (sOf d1_0) ∨ Disjoint t (sOf d2_0)
  have hDR_pos : 1 ≤ DR.card := by
    have hlb := star5_NT2_lb L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def d1_0 d2_0 hd12_0
    rw [hT8] at hlb
    have hsub : T.filter (fun t => Disjoint t (sOf d1_0) ∨ Disjoint t (sOf d2_0)) ⊆ K0 ∪ DR := fun t ht => by
      by_cases hk : t ∈ K0
      · exact mem_union_left _ hk
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp ht).1, hk⟩, (mem_filter.mp ht).2⟩)
    have := (card_le_card hsub).trans (card_union_le K0 DR); rw [hK0] at this; omega
  have hex_u1 : ∃ u1 ∈ DR, ∀ c ∈ C0, ∃ t ∈ R5.erase u1, Disjoint t (sOf c) := by
    by_cases hDR1 : DR.card = 1
    · obtain ⟨u1, hDR_eq⟩ := card_eq_one.mp hDR1
      refine ⟨u1, hDR_eq ▸ mem_singleton_self u1, fun c hc => ?_⟩
      by_contra hnone; push Not at hnone
      -- Every t ∈ R5.erase u1 (size 4) hits sOf c, sOf d1_0, sOf d2_0 -> contradicts star5_hit3_le3!
      let C' : Finset (Fin 5) := {c, d1_0, d2_0}
      have hc_nd1 : c ≠ d1_0 := fun h => (mem_sdiff.mp (show d1_0 ∈ D2 by rw [hD2_eq]; exact mem_insert_self _ _)).2 (h ▸ hc)
      have hc_nd2 : c ≠ d2_0 := fun h => (mem_sdiff.mp (show d2_0 ∈ D2 by rw [hD2_eq]; exact mem_insert_of_mem (mem_singleton_self _))).2 (h ▸ hc)
      have hC'3 : C'.card = 3 := by
        rw [card_insert_of_notMem (by simp [hc_nd1, hc_nd2]), card_pair hd12_0]
      have hle3 := star5_hit3_le3 L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C' hC'3
      have hsub4 : R5.erase u1 ⊆ T.filter fun t => ∀ x ∈ C', ¬ Disjoint t (sOf x) := fun t ht => by
        have htu1 : t ≠ u1 := (mem_erase.mp ht).1
        have htR5 : t ∈ R5 := (mem_erase.mp ht).2
        refine mem_filter.mpr ⟨(mem_sdiff.mp htR5).1, fun x hx => ?_⟩
        rcases mem_insert.mp hx with rfl | hx2
        · exact hnone t ht
        · have hnotDR : t ∉ DR := by rw [hDR_eq]; exact fun h => htu1 (mem_singleton.mp h)
          intro hdj
          apply hnotDR; refine mem_filter.mpr ⟨htR5, ?_⟩
          rcases mem_insert.mp hx2 with rfl | hxd2
          · exact Or.inl hdj
          · rw [mem_singleton.mp hxd2] at hdj; exact Or.inr hdj
      have hu1R5 : u1 ∈ R5 := (mem_filter.mp (show u1 ∈ DR by rw [hDR_eq]; exact mem_singleton_self u1)).1
      have h4 := card_le_card hsub4
      rw [card_erase_of_mem hu1R5, hR5_c] at h4; omega
    · -- |DR| ≥ 2: pick two distinct u1, u1' ∈ DR; at most one can be the unique element of a singleton D(c)
      obtain ⟨u1, hu1, u1', hu1', hne⟩ := one_lt_card.mp (by omega : 1 < DR.card)
      by_cases hok1 : ∀ c ∈ C0, ∃ t ∈ R5.erase u1, Disjoint t (sOf c)
      · exact ⟨u1, hu1, hok1⟩
      · push Not at hok1; obtain ⟨c_bad, hc_bad, hbad1⟩ := hok1
        refine ⟨u1', hu1', fun c hc => ?_⟩
        by_contra hnone; push Not at hnone
        by_cases hcc : c = c_bad
        · subst hcc
          have hge1 := star5_NT1_ge1 L3 v0 sOf hsOf_mem hsOf_v0 hno3s T hT_def c
          obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (T.filter fun x => Disjoint x (sOf c)).card)
          have htR5 := hDc_sub_R5 c hc ht
          have htdj := (mem_filter.mp ht).2
          have htu1 : t = u1 := by by_contra h; exact hbad1 t (mem_erase.mpr ⟨h, htR5⟩) htdj
          have htu1' : t = u1' := by by_contra h; exact hnone t (mem_erase.mpr ⟨h, htR5⟩) htdj
          exact hne (htu1.symm.trans htu1')
        · have hlb := star5_NT2_lb L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c c_bad hcc
          rw [hT8] at hlb
          have hsub : T.filter (fun t => Disjoint t (sOf c) ∨ Disjoint t (sOf c_bad)) ⊆ {u1, u1'} := fun t ht => by
            rcases (mem_filter.mp ht).2 with h1 | h2
            · have htR5 := hDc_sub_R5 c hc (mem_filter.mpr ⟨(mem_filter.mp ht).1, h1⟩)
              have htu : t = u1' := by by_contra h; exact hnone t (mem_erase.mpr ⟨h, htR5⟩) h1
              rw [htu]; exact mem_insert_of_mem (mem_singleton_self u1')
            · have htR5 := hDc_sub_R5 c_bad hc_bad (mem_filter.mpr ⟨(mem_filter.mp ht).1, h2⟩)
              have htu : t = u1 := by by_contra h; exact hbad1 t (mem_erase.mpr ⟨h, htR5⟩) h2
              rw [htu]; exact mem_insert_self u1 {u1'}
          have := (card_le_card hsub).trans (by rw [card_pair hne])
          omega
  obtain ⟨u1, hu1DR, hu1_good⟩ := hex_u1
  have hu1R5 : u1 ∈ R5 := (mem_filter.mp hu1DR).1
  have hu1T : u1 ∈ T := (mem_sdiff.mp hu1R5).1
  -- Orient d1, d2 so Disjoint u1 (sOf d1)
  have hex_d12 : ∃ d1 d2 : Fin 5, d1 ≠ d2 ∧ D2 = {d1, d2} ∧ Disjoint u1 (sOf d1) := by
    rcases (mem_filter.mp hu1DR).2 with h1 | h2
    · exact ⟨d1_0, d2_0, hd12_0, hD2_eq, h1⟩
    · exact ⟨d2_0, d1_0, hd12_0.symm, by rw [hD2_eq, pair_comm], h2⟩
  obtain ⟨d1, d2, hd12, hD2_eq', hu1_d1⟩ := hex_d12
  have hd1D2 : d1 ∈ D2 := hD2_eq' ▸ mem_insert_self d1 {d2}
  have hd2D2 : d2 ∈ D2 := hD2_eq' ▸ mem_insert_of_mem (mem_singleton_self d2)
  -- Pick k1 ∈ K0 disjoint from u1 (by star5_3clone_disj)
  obtain ⟨k1, hk1K0, hu1_k1⟩ := star5_3clone_disj L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C0 hC0 K0 hK0_def hK0 u1 hu1R5
  have hK0_er_c : (K0.erase k1).card = 2 := by rw [card_erase_of_mem hk1K0, hK0]
  obtain ⟨k2, k3, hk23, hK0_er_eq⟩ := card_eq_two.mp hK0_er_c
  have hk2K0 : k2 ∈ K0 := mem_of_mem_erase (show k2 ∈ K0.erase k1 by rw [hK0_er_eq]; exact mem_insert_self _ _)
  have hk3K0 : k3 ∈ K0 := mem_of_mem_erase (show k3 ∈ K0.erase k1 by rw [hK0_er_eq]; exact mem_insert_of_mem (mem_singleton_self _))
  have hk2_ne1 : k2 ≠ k1 := (mem_erase.mp (show k2 ∈ K0.erase k1 by rw [hK0_er_eq]; exact mem_insert_self _ _)).1
  have hk3_ne1 : k3 ≠ k1 := (mem_erase.mp (show k3 ∈ K0.erase k1 by rw [hK0_er_eq]; exact mem_insert_of_mem (mem_singleton_self _))).1
  have hk1T : k1 ∈ T := hK0_sub hk1K0
  have hk2T : k2 ∈ T := hK0_sub hk2K0
  have hk3T : k3 ∈ T := hK0_sub hk3K0
  have hk1L : k1 ∈ L3 := (mem_filter.mp (show k1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hk1T)).1
  have hk2L : k2 ∈ L3 := (mem_filter.mp (show k2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hk2T)).1
  have hk3L : k3 ∈ L3 := (mem_filter.mp (show k3 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hk3T)).1
  -- Pairwise intersections of k1, k2, k3 inside U6
  have hK0_pw := star5_hit3_pairwise_inter L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C0 hC0 K0 hK0_sub hK0_hit (by omega)
  obtain ⟨p12, hp12⟩ := hK0_pw k1 hk1K0 k2 hk2K0
  obtain ⟨p13, hp13⟩ := hK0_pw k1 hk1K0 k3 hk3K0
  obtain ⟨p23, hp23⟩ := hK0_pw k2 hk2K0 k3 hk3K0
  -- No vertex is in all three of k1, k2, k3
  have hp_not3 : ∀ x : Fin 13, ¬ (x ∈ k1 ∧ x ∈ k2 ∧ x ∈ k3) := fun x ⟨hx1, hx2, hx3⟩ => by
    obtain ⟨cx, hcxC0, hxcx⟩ := mem_biUnion.mp (hK0_sub_U6 k1 hk1K0 hx1)
    obtain ⟨c', hc'⟩ := card_pos.mp (by rw [card_erase_of_mem hcxC0, hC0]; decide : 0 < (C0.erase cx).card)
    have hc'ne : c' ≠ cx := (mem_erase.mp hc').1; have hc'C0 := (mem_erase.mp hc').2
    have hmap : ∀ k ∈ K0, ∃ y ∈ (sOf c').erase v0, y ∈ k := fun k hk => by
      obtain ⟨y, hyk, hysc⟩ := not_disjoint_iff.mp (hK0_hit k hk c' hc'C0)
      have hyv0 : y ≠ v0 := fun h => (mem_filter.mp (show k ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hK0_sub hk)).2 (h ▸ hyk)
      exact ⟨y, mem_erase.mpr ⟨hyv0, hysc⟩, hyk⟩
    have h2 : ((sOf c').erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 c'), hcard3 _ (hsOf_mem c')]
    have hnotinj : ¬ Set.InjOn (fun k => if h : k ∈ K0 then (hmap k h).choose else v0) (K0 : Set (Finset (Fin 13))) := fun hinj => by
      have := card_le_card_of_injOn (fun k => if h : k ∈ K0 then (hmap k h).choose else v0)
        (fun k hk => by have hk' : k ∈ K0 := mem_coe.mp hk; dsimp only; rw [dif_pos hk']; exact mem_coe.mpr (hmap k hk').choose_spec.1) hinj
      rw [hK0, h2] at this; omega
    simp only [Set.InjOn, mem_coe, not_forall] at hnotinj
    obtain ⟨ka, hka, kb, hkb, heq, hkab⟩ := hnotinj
    rw [dif_pos hka, dif_pos hkb] at heq
    set y := (hmap ka hka).choose
    have hyka : y ∈ ka := (hmap ka hka).choose_spec.2
    have hykb : y ∈ kb := heq ▸ (hmap kb hkb).choose_spec.2
    have hy_ne_x : y ≠ x := fun h => disjoint_left.mp (hpw_all c' cx hc'ne) (hmap ka hka).choose_spec.1 (by rw [show (hmap ka hka).choose = x from h]; exact hxcx)
    have hK0_eq3 : K0 = {k1, k2, k3} := by
      ext k; simp only [mem_insert, mem_singleton]; constructor
      · intro hk
        by_cases h1 : k = k1
        · exact Or.inl h1
        · have : k ∈ K0.erase k1 := mem_erase.mpr ⟨h1, hk⟩
          rw [hK0_er_eq] at this; exact Or.inr (mem_insert.mp this |>.imp id mem_singleton.mp)
      · rintro (rfl | rfl | rfl) <;> assumption
    have hxka : x ∈ ka := by rcases (show ka ∈ ({k1, k2, k3} : Finset (Finset (Fin 13))) from hK0_eq3 ▸ hka) |> mem_insert.mp with rfl | h <;> [exact hx1; rcases mem_insert.mp h with rfl | h2 <;> [exact hx2; exact (mem_singleton.mp h2) ▸ hx3]]
    have hxkb : x ∈ kb := by rcases (show kb ∈ ({k1, k2, k3} : Finset (Finset (Fin 13))) from hK0_eq3 ▸ hkb) |> mem_insert.mp with rfl | h <;> [exact hx1; rcases mem_insert.mp h with rfl | h2 <;> [exact hx2; exact (mem_singleton.mp h2) ▸ hx3]]
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ ka ∩ kb :=
      insert_subset (mem_inter.mpr ⟨hxka, hxkb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyka, hykb⟩))
    have hkaL := (mem_filter.mp (show ka ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hK0_sub hka)).1
    have hkbL := (mem_filter.mp (show kb ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hK0_sub hkb)).1
    have := (card_le_card hsub).trans (hlin ka hkaL kb hkbL hkab)
    rw [card_pair hy_ne_x.symm] at this; omega
  -- Identify the 3 colors c0, c1, c2 of C0 via p12, p13, p23!
  obtain ⟨c2, hc2C0, hp23_c2⟩ := mem_biUnion.mp (hK0_sub_U6 k2 hk2K0 (mem_inter.mp hp23).1)
  obtain ⟨c0, hc0C0, hp12_c0⟩ := mem_biUnion.mp (hK0_sub_U6 k1 hk1K0 (mem_inter.mp hp12).1)
  obtain ⟨c1, hc1C0, hp13_c1⟩ := mem_biUnion.mp (hK0_sub_U6 k1 hk1K0 (mem_inter.mp hp13).1)
  have hp12_ne13 : p12 ≠ p13 := fun h => hp_not3 p12 ⟨(mem_inter.mp hp12).1, (mem_inter.mp hp12).2, h ▸ (mem_inter.mp hp13).2⟩
  have hp12_ne23 : p12 ≠ p23 := fun h => hp_not3 p12 ⟨(mem_inter.mp hp12).1, (mem_inter.mp hp12).2, h ▸ (mem_inter.mp hp23).2⟩
  have hp13_ne23 : p13 ≠ p23 := fun h => hp_not3 p13 ⟨(mem_inter.mp hp13).1, h ▸ (mem_inter.mp hp23).1, (mem_inter.mp hp13).2⟩
  have hc01 : c0 ≠ c1 := fun h => by
    have hsub : ({p12, p13} : Finset (Fin 13)) ⊆ k1 ∩ sOf c0 :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp12).1, (mem_erase.mp hp12_c0).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp13).1, (mem_erase.mp (h ▸ hp13_c1)).2⟩))
    have hne : k1 ≠ sOf c0 := fun heq => (mem_filter.mp (show k1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hk1T)).2 (heq ▸ hsOf_v0 c0)
    have := (card_le_card hsub).trans (hlin k1 hk1L (sOf c0) (hsOf_mem c0) hne)
    rw [card_pair hp12_ne13] at this; omega
  have hc02 : c0 ≠ c2 := fun h => by
    have hsub : ({p12, p23} : Finset (Fin 13)) ⊆ k2 ∩ sOf c0 :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp12).2, (mem_erase.mp hp12_c0).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp23).1, (mem_erase.mp (h ▸ hp23_c2)).2⟩))
    have hne : k2 ≠ sOf c0 := fun heq => (mem_filter.mp (show k2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hk2T)).2 (heq ▸ hsOf_v0 c0)
    have := (card_le_card hsub).trans (hlin k2 hk2L (sOf c0) (hsOf_mem c0) hne)
    rw [card_pair hp12_ne23] at this; omega
  have hc12 : c1 ≠ c2 := fun h => by
    have hsub : ({p13, p23} : Finset (Fin 13)) ⊆ k3 ∩ sOf c1 :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp13).2, (mem_erase.mp hp13_c1).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp23).2, (mem_erase.mp (h ▸ hp23_c2)).2⟩))
    have hne : k3 ≠ sOf c1 := fun heq => (mem_filter.mp (show k3 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hk3T)).2 (heq ▸ hsOf_v0 c1)
    have := (card_le_card hsub).trans (hlin k3 hk3L (sOf c1) (hsOf_mem c1) hne)
    rw [card_pair hp13_ne23] at this; omega
  -- Extract the 2nd vertex of sOf c0 (called a2, in k3) and sOf c1 (called b2, in k2)!
  obtain ⟨b2, hb2_k2, hb2_c1⟩ := not_disjoint_iff.mp (hK0_hit k2 hk2K0 c1 hc1C0)
  obtain ⟨a2, ha2_k3, ha2_c0⟩ := not_disjoint_iff.mp (hK0_hit k3 hk3K0 c0 hc0C0)
  have hb2_ne_v0 : b2 ≠ v0 := fun h => (mem_filter.mp (show k2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hk2T)).2 (h ▸ hb2_k2)
  have ha2_ne_v0 : a2 ≠ v0 := fun h => (mem_filter.mp (show k3 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hk3T)).2 (h ▸ ha2_k3)
  have hb2_ne_p13 : b2 ≠ p13 := fun h => hp_not3 p13 ⟨(mem_inter.mp hp13).1, h ▸ hb2_k2, (mem_inter.mp hp13).2⟩
  have ha2_ne_p12 : a2 ≠ p12 := fun h => hp_not3 p12 ⟨(mem_inter.mp hp12).1, (mem_inter.mp hp12).2, h ▸ ha2_k3⟩
  have hb2_ne_p12 : b2 ≠ p12 := fun h => disjoint_left.mp (hpw_all c1 c0 hc01.symm) (mem_erase.mpr ⟨hb2_ne_v0, hb2_c1⟩) (h ▸ hp12_c0)
  have hb2_ne_p23 : b2 ≠ p23 := fun h => disjoint_left.mp (hpw_all c1 c2 hc12) (mem_erase.mpr ⟨hb2_ne_v0, hb2_c1⟩) (h ▸ hp23_c2)
  have ha2_ne_p13 : a2 ≠ p13 := fun h => disjoint_left.mp (hpw_all c0 c1 hc01) (mem_erase.mpr ⟨ha2_ne_v0, ha2_c0⟩) (h ▸ hp13_c1)
  have ha2_ne_p23 : a2 ≠ p23 := fun h => disjoint_left.mp (hpw_all c0 c2 hc02) (mem_erase.mpr ⟨ha2_ne_v0, ha2_c0⟩) (h ▸ hp23_c2)
  have ha2_ne_b2 : a2 ≠ b2 := fun h => disjoint_left.mp (hpw_all c0 c1 hc01) (mem_erase.mpr ⟨ha2_ne_v0, ha2_c0⟩) (h ▸ mem_erase.mpr ⟨hb2_ne_v0, hb2_c1⟩)
  -- Explicit sets: k2 = {p12, b2, p23}, k3 = {a2, p13, p23}, (sOf c0).erase v0 = {p12, a2}, (sOf c1).erase v0 = {p13, b2}!
  have hk2_eq : k2 = {p12, b2, p23} := by
    refine (eq_of_subset_of_card_le (insert_subset (mem_inter.mp hp12).2 (insert_subset hb2_k2 (singleton_subset_iff.mpr (mem_inter.mp hp23).1))) ?_).symm
    rw [card_insert_of_notMem (by simp [hb2_ne_p12.symm, hp12_ne23]), card_pair hb2_ne_p23, hcard3 k2 hk2L]
  have hk3_eq : k3 = {a2, p13, p23} := by
    refine (eq_of_subset_of_card_le (insert_subset ha2_k3 (insert_subset (mem_inter.mp hp13).2 (singleton_subset_iff.mpr (mem_inter.mp hp23).2))) ?_).symm
    rw [card_insert_of_notMem (by simp [ha2_ne_p13, ha2_ne_p23]), card_pair hp13_ne23, hcard3 k3 hk3L]
  have hsc0_er : (sOf c0).erase v0 = {p12, a2} := by
    refine (eq_of_subset_of_card_le (insert_subset hp12_c0 (singleton_subset_iff.mpr (mem_erase.mpr ⟨ha2_ne_v0, ha2_c0⟩))) ?_).symm
    rw [card_pair ha2_ne_p12.symm, card_erase_of_mem (hsOf_v0 c0), hcard3 _ (hsOf_mem c0)]
  have hsc1_er : (sOf c1).erase v0 = {p13, b2} := by
    refine (eq_of_subset_of_card_le (insert_subset hp13_c1 (singleton_subset_iff.mpr (mem_erase.mpr ⟨hb2_ne_v0, hb2_c1⟩))) ?_).symm
    rw [card_pair hb2_ne_p13.symm, card_erase_of_mem (hsOf_v0 c1), hcard3 _ (hsOf_mem c1)]
  -- Define Bad = {t ∈ R5.erase u1 | ¬ Disjoint t k2 ∧ ¬ Disjoint t k3}, Good = (R5.erase u1) \ Bad
  let R4' : Finset (Finset (Fin 13)) := R5.erase u1
  have hR4'_c : R4'.card = 4 := by rw [card_erase_of_mem hu1R5, hR5_c]
  let Bad : Finset (Finset (Fin 13)) := R4'.filter fun t => ¬ Disjoint t k2 ∧ ¬ Disjoint t k3
  let BadP : Finset (Finset (Fin 13)) := Bad.filter fun t => p23 ∈ t
  let BadQ : Finset (Finset (Fin 13)) := Bad.filter fun t => p23 ∉ t
  -- Bound |BadP| ≤ 2 (d_3(p23) ≤ 5 and sOf c2, k2, k3 already contain p23)
  have hBadP_le2 : BadP.card ≤ 2 := by
    have hdisj : Disjoint BadP {sOf c2, k2, k3} := disjoint_left.mpr fun t ht h3 => by
      have htR5 : t ∈ R5 := (mem_erase.mp (mem_filter.mp (mem_filter.mp ht).1).1).2
      have htT : t ∈ T := (mem_sdiff.mp htR5).1
      rcases mem_insert.mp h3 with rfl | h2
      · exact (mem_filter.mp (show sOf c2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2 (hsOf_v0 c2)
      · rcases mem_insert.mp h2 with rfl | h1
        · exact (mem_sdiff.mp htR5).2 hk2K0
        · exact (mem_sdiff.mp htR5).2 ((mem_singleton.mp h1) ▸ hk3K0)
    have hsub : BadP ∪ {sOf c2, k2, k3} ⊆ L3.filter fun b => p23 ∈ b := fun t ht => by
      rcases mem_union.mp ht with ht | ht
      · have htT : t ∈ T := (mem_sdiff.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp ht).1).1).2).1
        exact mem_filter.mpr ⟨(mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1, (mem_filter.mp ht).2⟩
      · rcases mem_insert.mp ht with rfl | h2
        · exact mem_filter.mpr ⟨hsOf_mem c2, (mem_erase.mp hp23_c2).2⟩
        · rcases mem_insert.mp h2 with rfl | h1
          · exact mem_filter.mpr ⟨hk2L, (mem_inter.mp hp23).1⟩
          · rw [mem_singleton.mp h1]; exact mem_filter.mpr ⟨hk3L, (mem_inter.mp hp23).2⟩
    have hsc2_nk2 : sOf c2 ≠ k2 := fun h => (mem_filter.mp (show k2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hk2T)).2 (h ▸ hsOf_v0 c2)
    have hsc2_nk3 : sOf c2 ≠ k3 := fun h => (mem_filter.mp (show k3 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hk3T)).2 (h ▸ hsOf_v0 c2)
    have h3c : ({sOf c2, k2, k3} : Finset (Finset (Fin 13))).card = 3 := by
      rw [card_insert_of_notMem (by simp [hsc2_nk2, hsc2_nk3]), card_pair hk23]
    have := (card_union_of_disjoint hdisj).symm ▸ (card_le_card hsub).trans (hd5 p23)
    rw [h3c] at this; omega
  -- Every t ∈ BadP is disjoint from sOf c0 AND sOf c1 (since p23 ∈ t and linearity with k2, k3)
  have hBadP_disj : ∀ t ∈ BadP, Disjoint t (sOf c0) ∧ Disjoint t (sOf c1) := fun t ht => by
    have htR5 : t ∈ R5 := (mem_erase.mp (mem_filter.mp (mem_filter.mp ht).1).1).2
    have htT : t ∈ T := (mem_sdiff.mp htR5).1
    have htL : t ∈ L3 := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1
    have htv0 : v0 ∉ t := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2
    have hp23t : p23 ∈ t := (mem_filter.mp ht).2
    have htnk2 : t ≠ k2 := fun h => (mem_sdiff.mp htR5).2 (h ▸ hk2K0)
    have htnk3 : t ≠ k3 := fun h => (mem_sdiff.mp htR5).2 (h ▸ hk3K0)
    have hno_k2 : ∀ x ∈ k2, x ≠ p23 → x ∉ t := fun x hxk2 hxne hxt => by
      have hsub : ({p23, x} : Finset (Fin 13)) ⊆ t ∩ k2 :=
        insert_subset (mem_inter.mpr ⟨hp23t, (mem_inter.mp hp23).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt, hxk2⟩))
      have := (card_le_card hsub).trans (hlin t htL k2 hk2L htnk2)
      rw [card_pair hxne.symm] at this; omega
    have hno_k3 : ∀ x ∈ k3, x ≠ p23 → x ∉ t := fun x hxk3 hxne hxt => by
      have hsub : ({p23, x} : Finset (Fin 13)) ⊆ t ∩ k3 :=
        insert_subset (mem_inter.mpr ⟨hp23t, (mem_inter.mp hp23).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt, hxk3⟩))
      have := (card_le_card hsub).trans (hlin t htL k3 hk3L htnk3)
      rw [card_pair hxne.symm] at this; omega
    constructor
    · refine disjoint_left.mpr fun x hxt hxsc => ?_
      have hxv0 : x ≠ v0 := fun h => htv0 (h ▸ hxt)
      have hx2 : x ∈ ({p12, a2} : Finset (Fin 13)) := hsc0_er ▸ mem_erase.mpr ⟨hxv0, hxsc⟩
      rcases mem_insert.mp hx2 with hx_eq | h
      · exact hno_k2 p12 (mem_inter.mp hp12).2 hp12_ne23 (hx_eq ▸ hxt)
      · exact hno_k3 a2 ha2_k3 ha2_ne_p23 ((mem_singleton.mp h) ▸ hxt)
    · refine disjoint_left.mpr fun x hxt hxsc => ?_
      have hxv0 : x ≠ v0 := fun h => htv0 (h ▸ hxt)
      have hx2 : x ∈ ({p13, b2} : Finset (Fin 13)) := hsc1_er ▸ mem_erase.mpr ⟨hxv0, hxsc⟩
      rcases mem_insert.mp hx2 with hx_eq | h
      · exact hno_k3 p13 (mem_inter.mp hp13).2 hp13_ne23 (hx_eq ▸ hxt)
      · exact hno_k2 b2 hb2_k2 hb2_ne_p23 ((mem_singleton.mp h) ▸ hxt)
  -- Every t ∈ BadQ must contain {a2, b2}, so |BadQ| ≤ 1 and t is disjoint from sOf c2!
  have hBadQ_a2b2 : ∀ t ∈ BadQ, a2 ∈ t ∧ b2 ∈ t ∧ Disjoint t (sOf c2) := fun t ht => by
    have htB := (mem_filter.mp ht).1
    have hnp23 : p23 ∉ t := (mem_filter.mp ht).2
    have htR5 : t ∈ R5 := (mem_erase.mp (mem_filter.mp htB).1).2
    have htT : t ∈ T := (mem_sdiff.mp htR5).1
    have htL : t ∈ L3 := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1
    have htv0 : v0 ∉ t := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2
    obtain ⟨x2, hx2t, hx2k2⟩ := not_disjoint_iff.mp (mem_filter.mp htB).2.1
    obtain ⟨x3, hx3t, hx3k3⟩ := not_disjoint_iff.mp (mem_filter.mp htB).2.2
    have hx2_cases : x2 = p12 ∨ x2 = b2 := by
      rw [hk2_eq] at hx2k2; rcases mem_insert.mp hx2k2 with rfl | h
      · exact Or.inl rfl
      · rcases mem_insert.mp h with rfl | h1
        · exact Or.inr rfl
        · exact absurd ((mem_singleton.mp h1) ▸ hx2t) hnp23
    have hx3_cases : x3 = a2 ∨ x3 = p13 := by
      rw [hk3_eq] at hx3k3; rcases mem_insert.mp hx3k3 with rfl | h
      · exact Or.inl rfl
      · rcases mem_insert.mp h with rfl | h1
        · exact Or.inr rfl
        · exact absurd ((mem_singleton.mp h1) ▸ hx3t) hnp23
    have htnk1 : t ≠ k1 := fun h => (mem_sdiff.mp htR5).2 (h ▸ hk1K0)
    have htnsc0 : t ≠ sOf c0 := fun h => htv0 (h ▸ hsOf_v0 c0)
    have htnsc1 : t ≠ sOf c1 := fun h => htv0 (h ▸ hsOf_v0 c1)
    have ha2b2 : a2 ∈ t ∧ b2 ∈ t := by
      rcases hx2_cases with hx2e | hx2e <;> rcases hx3_cases with hx3e | hx3e
      · exfalso
        have hsub : ({p12, a2} : Finset (Fin 13)) ⊆ t ∩ sOf c0 :=
          insert_subset (mem_inter.mpr ⟨hx2e ▸ hx2t, (mem_erase.mp hp12_c0).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx3e ▸ hx3t, ha2_c0⟩))
        have := (card_le_card hsub).trans (hlin t htL (sOf c0) (hsOf_mem c0) htnsc0)
        rw [card_pair ha2_ne_p12.symm] at this; omega
      · exfalso
        have hsub : ({p12, p13} : Finset (Fin 13)) ⊆ t ∩ k1 :=
          insert_subset (mem_inter.mpr ⟨hx2e ▸ hx2t, (mem_inter.mp hp12).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx3e ▸ hx3t, (mem_inter.mp hp13).1⟩))
        have := (card_le_card hsub).trans (hlin t htL k1 hk1L htnk1)
        rw [card_pair hp12_ne13] at this; omega
      · exact ⟨hx3e ▸ hx3t, hx2e ▸ hx2t⟩
      · exfalso
        have hsub : ({b2, p13} : Finset (Fin 13)) ⊆ t ∩ sOf c1 :=
          insert_subset (mem_inter.mpr ⟨hx2e ▸ hx2t, hb2_c1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx3e ▸ hx3t, (mem_erase.mp hp13_c1).2⟩))
        have := (card_le_card hsub).trans (hlin t htL (sOf c1) (hsOf_mem c1) htnsc1)
        rw [card_pair hb2_ne_p13] at this; omega
    refine ⟨ha2b2.1, ha2b2.2, ?_⟩
    by_contra hhit_c2
    have hhit_all : ∀ c ∈ C0, ¬ Disjoint t (sOf c) := fun c hc => by
      have hC0_eq : C0 = {c0, c1, c2} := by
        refine (eq_of_subset_of_card_le (insert_subset hc0C0 (insert_subset hc1C0 (singleton_subset_iff.mpr hc2C0))) ?_).symm
        rw [card_insert_of_notMem (by simp [hc01, hc02]), card_pair hc12, hC0]
      rw [hC0_eq] at hc
      rcases mem_insert.mp hc with rfl | hc2
      · exact not_disjoint_iff.mpr ⟨a2, ha2b2.1, ha2_c0⟩
      · rcases mem_insert.mp hc2 with rfl | hc1
        · exact not_disjoint_iff.mpr ⟨b2, ha2b2.2, hb2_c1⟩
        · rw [mem_singleton.mp hc1]; exact hhit_c2
    exact (mem_sdiff.mp htR5).2 (hK0_def.symm ▸ mem_filter.mpr ⟨htT, hhit_all⟩)
  have hBadQ_le1 : BadQ.card ≤ 1 := by
    by_contra hgt1
    obtain ⟨t1, ht1, t2, ht2, hne⟩ := one_lt_card.mp (by omega : 1 < BadQ.card)
    have ht1T := (mem_sdiff.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp ht1).1).1).2).1
    have ht2T := (mem_sdiff.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp ht2).1).1).2).1
    have ht1L := (mem_filter.mp (show t1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ ht1T)).1
    have ht2L := (mem_filter.mp (show t2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ ht2T)).1
    have h1 := hBadQ_a2b2 t1 ht1; have h2 := hBadQ_a2b2 t2 ht2
    have hsub : ({a2, b2} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
      insert_subset (mem_inter.mpr ⟨h1.1, h2.1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1.2.1, h2.2.1⟩))
    have := (card_le_card hsub).trans (hlin t1 ht1L t2 ht2L hne)
    rw [card_pair ha2_ne_b2] at this; omega
  have hBad_c : Bad.card = BadP.card + BadQ.card := (card_filter_add_card_filter_not (s := Bad) (fun t => p23 ∈ t)).symm
  have hBad_le3 : Bad.card ≤ 3 := by omega
  let Good : Finset (Finset (Fin 13)) := R4' \ Bad
  have hGood_c : Good.card = 4 - Bad.card := by
    rw [card_sdiff_of_subset (filter_subset _ _), hR4'_c]
  -- Helper: given u2 ∈ Good such that ∀ c ∈ C0, ∃ t ∈ R4'.erase u2, Disjoint t (sOf c), close via build_T2_coloring!
  have hclose_u2 : ∀ u2 ∈ Good, (∀ c ∈ C0, ∃ t ∈ R4'.erase u2, Disjoint t (sOf c)) → HasStar5T2OrT3 L3 v0 sOf := fun u2 hu2 hC0_1 => by
    have hu2R4' : u2 ∈ R4' := (mem_sdiff.mp hu2).1
    have hu2R5 : u2 ∈ R5 := (mem_erase.mp hu2R4').2
    have hu2_nu1 : u2 ≠ u1 := (mem_erase.mp hu2R4').1
    have hu2T : u2 ∈ T := (mem_sdiff.mp hu2R5).1
    have hu2_nBad : ¬ (¬ Disjoint u2 k2 ∧ ¬ Disjoint u2 k3) := fun h => (mem_sdiff.mp hu2).2 (mem_filter.mpr ⟨hu2R4', h⟩)
    -- Pick k_pair ∈ {k2, k3} disjoint from u2, and k_other the other one
    have hex_kp : ∃ kp ko : (Finset (Fin 13)), kp ∈ K0 ∧ ko ∈ K0 ∧ kp ≠ k1 ∧ ko ≠ k1 ∧ kp ≠ ko ∧ Disjoint u2 kp := by
      by_cases hd2 : Disjoint u2 k2
      · exact ⟨k2, k3, hk2K0, hk3K0, hk2_ne1, hk3_ne1, hk23, hd2⟩
      · have hd3 : Disjoint u2 k3 := by by_contra h; exact hu2_nBad ⟨hd2, h⟩
        exact ⟨k3, k2, hk3K0, hk2K0, hk3_ne1, hk2_ne1, hk23.symm, hd3⟩
    obtain ⟨kp, ko, hkpK0, hkoK0, hkp_n1, hko_n1, hkp_no, hu2_kp⟩ := hex_kp
    let R3 : Finset (Finset (Fin 13)) := R4'.erase u2
    -- Hall for C0 into R3!
    obtain ⟨g0, hg0_mem, hg0_inj⟩ := exists_matching_of_hall sOf C0 R3 (fun A hAC0 => by
      by_cases h0 : A.card = 0
      · omega
      · by_cases h1 : A.card = 1
        · obtain ⟨c, rfl⟩ := card_eq_one.mp h1
          obtain ⟨t, htR3, htdj⟩ := hC0_1 c (hAC0 (mem_singleton_self c))
          exact card_pos.mpr ⟨t, mem_filter.mpr ⟨htR3, c, mem_singleton_self c, htdj⟩⟩
        · by_cases h2 : A.card = 2
          · obtain ⟨ca, cb, hne, rfl⟩ := card_eq_two.mp h2
            have hlb := star5_NT2_lb L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def ca cb hne
            rw [hT8] at hlb
            have hsub : T.filter (fun t => Disjoint t (sOf ca) ∨ Disjoint t (sOf cb)) ⊆
                (R3.filter fun t => ∃ c ∈ ({ca, cb} : Finset (Fin 5)), Disjoint t (sOf c)) ∪ {u1, u2} := fun t ht => by
              by_cases h12 : t = u1 ∨ t = u2
              · rcases h12 with ht1 | ht2
                · rw [ht1]; exact mem_union_right _ (mem_insert_self u1 {u2})
                · rw [ht2]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self u2))
              · push Not at h12
                have htR5 : t ∈ R5 := by
                  rcases (mem_filter.mp ht).2 with ha | hb
                  · exact hDc_sub_R5 ca (hAC0 (mem_insert_self ca {cb})) (mem_filter.mpr ⟨(mem_filter.mp ht).1, ha⟩)
                  · exact hDc_sub_R5 cb (hAC0 (mem_insert_of_mem (mem_singleton_self cb))) (mem_filter.mpr ⟨(mem_filter.mp ht).1, hb⟩)
                refine mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, htR5⟩⟩, ?_⟩)
                rcases (mem_filter.mp ht).2 with ha | hb
                · exact ⟨ca, mem_insert_self ca {cb}, ha⟩
                · exact ⟨cb, mem_insert_of_mem (mem_singleton_self cb), hb⟩
            have := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_pair hu2_nu1.symm] at this; omega
          · have hA_eq : A = C0 := eq_of_subset_of_card_le hAC0 (by have := card_le_card hAC0; omega)
            rw [hA_eq]
            have hfilt : R3.filter (fun t => ∃ c ∈ C0, Disjoint t (sOf c)) = R3 := by
              refine eq_of_subset_of_card_le (filter_subset _ _) (card_le_card fun t ht => mem_filter.mpr ⟨ht, ?_⟩)
              have htR5 : t ∈ R5 := (mem_erase.mp (mem_erase.mp ht).2).2
              by_contra hnone; push Not at hnone
              exact (mem_sdiff.mp htR5).2 (hK0_def.symm ▸ mem_filter.mpr ⟨(mem_sdiff.mp htR5).1, hnone⟩)
            rw [hfilt, card_erase_of_mem hu2R4', hR4'_c, hC0])
    -- Extend g0 to B4 = univ.erase d1 -> R4 = (((T.erase u1).erase k1).erase u2).erase kp by sending d2 -> ko!
    let B4 : Finset (Fin 5) := univ.erase d1
    let R4 : Finset (Finset (Fin 13)) := (((T.erase u1).erase k1).erase u2).erase kp
    have hu1_nk1 : u1 ≠ k1 := fun h => (mem_sdiff.mp hu1R5).2 (h ▸ hk1K0)
    have hu2_nkp : u2 ≠ kp := fun h => (mem_sdiff.mp hu2R5).2 (h ▸ hkpK0)
    have hu2_nk1 : u2 ≠ k1 := fun h => (mem_sdiff.mp hu2R5).2 (h ▸ hk1K0)
    have hkp_nu1 : kp ≠ u1 := fun h => (mem_sdiff.mp hu1R5).2 (h ▸ hkpK0)
    have hko_nu1 : ko ≠ u1 := fun h => (mem_sdiff.mp hu1R5).2 (h ▸ hkoK0)
    have hko_nu2 : ko ≠ u2 := fun h => (mem_sdiff.mp hu2R5).2 (h ▸ hkoK0)
    have hR3_sub_R4 : R3 ⊆ R4 := fun t ht => by
      have htR5 : t ∈ R5 := (mem_erase.mp (mem_erase.mp ht).2).2
      exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp htR5).2 (h ▸ hkpK0),
        mem_erase.mpr ⟨(mem_erase.mp ht).1,
          mem_erase.mpr ⟨fun h => (mem_sdiff.mp htR5).2 (h ▸ hk1K0),
            mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp ht).2).1, (mem_sdiff.mp htR5).1⟩⟩⟩⟩
    have hkoR4 : ko ∈ R4 :=
      mem_erase.mpr ⟨hkp_no.symm, mem_erase.mpr ⟨hko_nu2, mem_erase.mpr ⟨hko_n1, mem_erase.mpr ⟨hko_nu1, hK0_sub hkoK0⟩⟩⟩⟩
    let g : Fin 5 → (Finset (Fin 13)) := fun c => if c = d2 then ko else g0 c
    have hg_mem : ∀ c ∈ B4, g c ∈ R4 ∧ Disjoint (g c) (sOf c) := fun c hc => by
      dsimp only [g]; split_ifs with hcd2
      · rw [hcd2]; exact ⟨hkoR4, hK0_disj_D2 ko hkoK0 d2 hd2D2⟩
      · have hcC0 : c ∈ C0 := by
          by_contra hnot
          have hcD2 : c ∈ ({d1, d2} : Finset (Fin 5)) := hD2_eq' ▸ mem_sdiff.mpr ⟨mem_univ c, hnot⟩
          rcases mem_insert.mp hcD2 with rfl | h
          · exact (mem_erase.mp hc).1 rfl
          · exact hcd2 (mem_singleton.mp h)
        exact ⟨hR3_sub_R4 (hg0_mem c hcC0).1, (hg0_mem c hcC0).2⟩
    have hg_inj : Set.InjOn g (B4 : Set (Fin 5)) := fun c1 h1 c2 h2 heq => by
      have h1' : c1 ∈ B4 := mem_coe.mp h1; have h2' : c2 ∈ B4 := mem_coe.mp h2
      dsimp only [g] at heq
      split_ifs at heq with h1d h2d h2d
      · exact h1d.trans h2d.symm
      · exfalso
        have hc2C0 : c2 ∈ C0 := by
          by_contra hnot
          rcases mem_insert.mp (show c2 ∈ ({d1, d2} : Finset (Fin 5)) from hD2_eq' ▸ mem_sdiff.mpr ⟨mem_univ c2, hnot⟩) with rfl | h
          · exact (mem_erase.mp h2').1 rfl
          · exact h2d (mem_singleton.mp h)
        have : ko ∈ R5 := (mem_erase.mp (mem_erase.mp (heq ▸ (hg0_mem c2 hc2C0).1)).2).2
        exact (mem_sdiff.mp this).2 hkoK0
      · exfalso
        have hc1C0 : c1 ∈ C0 := by
          by_contra hnot
          rcases mem_insert.mp (show c1 ∈ ({d1, d2} : Finset (Fin 5)) from hD2_eq' ▸ mem_sdiff.mpr ⟨mem_univ c1, hnot⟩) with rfl | h
          · exact (mem_erase.mp h1').1 rfl
          · exact h1d (mem_singleton.mp h)
        have : ko ∈ R5 := (mem_erase.mp (mem_erase.mp (heq.symm ▸ (hg0_mem c1 hc1C0).1)).2).2
        exact (mem_sdiff.mp this).2 hkoK0
      · have hc1C0 : c1 ∈ C0 := by
          by_contra hnot
          rcases mem_insert.mp (show c1 ∈ ({d1, d2} : Finset (Fin 5)) from hD2_eq' ▸ mem_sdiff.mpr ⟨mem_univ c1, hnot⟩) with rfl | h
          · exact (mem_erase.mp h1').1 rfl
          · exact h1d (mem_singleton.mp h)
        have hc2C0 : c2 ∈ C0 := by
          by_contra hnot
          rcases mem_insert.mp (show c2 ∈ ({d1, d2} : Finset (Fin 5)) from hD2_eq' ▸ mem_sdiff.mpr ⟨mem_univ c2, hnot⟩) with rfl | h
          · exact (mem_erase.mp h2').1 rfl
          · exact h2d (mem_singleton.mp h)
        exact hg0_inj (mem_coe.mpr hc1C0) (mem_coe.mpr hc2C0) heq
    exact build_T2_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      d1 u1 k1 u2 kp hu1T hk1T hu2T (hK0_sub hkpK0) hu1_k1 hu2_kp hu1_nk1 hu2_nkp
      ⟨hu2_nu1, hu2_nk1⟩ ⟨hkp_nu1, hkp_n1⟩ hu1_d1 (hK0_disj_D2 k1 hk1K0 d1 hd1D2) g hg_mem hg_inj
  -- Now split on |Bad| = 3 vs |Bad| ≤ 2!
  by_cases hBad3 : Bad.card = 3
  · have hGood1 : Good.card = 1 := by omega
    obtain ⟨u2, hGood_eq⟩ := card_eq_one.mp hGood1
    have hu2G : u2 ∈ Good := hGood_eq ▸ mem_singleton_self u2
    have hBad_sub : Bad ⊆ R4'.erase u2 := fun t ht =>
      mem_erase.mpr ⟨fun h => (mem_sdiff.mp hu2G).2 (h ▸ ht), (mem_filter.mp ht).1⟩
    have hBadP_pos : 0 < BadP.card := by omega
    have hBadQ_pos : 0 < BadQ.card := by omega
    obtain ⟨tp, htp⟩ := card_pos.mp hBadP_pos
    obtain ⟨tq, htq⟩ := card_pos.mp hBadQ_pos
    have hC0_eq : C0 = {c0, c1, c2} := by
      refine (eq_of_subset_of_card_le (insert_subset hc0C0 (insert_subset hc1C0 (singleton_subset_iff.mpr hc2C0))) ?_).symm
      rw [card_insert_of_notMem (by simp [hc01, hc02]), card_pair hc12, hC0]
    refine hclose_u2 u2 hu2G fun c hc => ?_
    rw [hC0_eq] at hc
    rcases mem_insert.mp hc with rfl | hc2
    · exact ⟨tp, hBad_sub (mem_filter.mp htp).1, (hBadP_disj tp htp).1⟩
    · rcases mem_insert.mp hc2 with rfl | hc1
      · exact ⟨tp, hBad_sub (mem_filter.mp htp).1, (hBadP_disj tp htp).2⟩
      · rw [mem_singleton.mp hc1]; exact ⟨tq, hBad_sub (mem_filter.mp htq).1, (hBadQ_a2b2 tq htq).2.2⟩
  · -- |Bad| ≤ 2 ⇒ |Good| ≥ 2: pick two distinct u2, u2' ∈ Good; at least one works!
    obtain ⟨u2, hu2, u2', hu2', hne2⟩ := one_lt_card.mp (by omega : 1 < Good.card)
    by_cases hok : ∀ c ∈ C0, ∃ t ∈ R4'.erase u2, Disjoint t (sOf c)
    · exact hclose_u2 u2 hu2 hok
    · push Not at hok; obtain ⟨ca, hcaC0, hbad2⟩ := hok
      refine hclose_u2 u2' hu2' fun cb hcbC0 => ?_
      by_contra hnone; push Not at hnone
      by_cases hcab : ca = cb
      · subst hcab
        obtain ⟨t, htR4', htdj⟩ := hu1_good ca hcaC0
        have htu2 : t = u2 := by by_contra h; exact hbad2 t (mem_erase.mpr ⟨h, htR4'⟩) htdj
        have htu2' : t = u2' := by by_contra h; exact hnone t (mem_erase.mpr ⟨h, htR4'⟩) htdj
        exact hne2 (htu2.symm.trans htu2')
      · have hlb := star5_NT2_lb L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def ca cb hcab
        rw [hT8] at hlb
        have hsub : T.filter (fun t => Disjoint t (sOf ca) ∨ Disjoint t (sOf cb)) ⊆ {u1, u2, u2'} := fun t ht => by
          by_cases htu1 : t = u1
          · exact htu1 ▸ mem_insert_self u1 {u2, u2'}
          · rcases (mem_filter.mp ht).2 with ha | hb
            · have htR4' : t ∈ R4' := mem_erase.mpr ⟨htu1, hDc_sub_R5 ca hcaC0 (mem_filter.mpr ⟨(mem_filter.mp ht).1, ha⟩)⟩
              have htu : t = u2 := by by_contra h; exact hbad2 t (mem_erase.mpr ⟨h, htR4'⟩) ha
              rw [htu]; exact mem_insert_of_mem (mem_insert_self u2 {u2'})
            · have htR4' : t ∈ R4' := mem_erase.mpr ⟨htu1, hDc_sub_R5 cb hcbC0 (mem_filter.mpr ⟨(mem_filter.mp ht).1, hb⟩)⟩
              have htu : t = u2' := by by_contra h; exact hnone t (mem_erase.mpr ⟨h, htR4'⟩) hb
              rw [htu]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self u2'))
        have h3 : ({u1, u2, u2'} : Finset (Finset (Fin 13))).card ≤ 3 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1 |>.trans (by simp))
        have := (card_le_card hsub).trans h3; omega

/-- Part A Case 3 (no 3-clone, `∃ c0, D(c0) = {t0}`):
    always yields a Type 2 or Type 3 star-5 6-coloring! -/
lemma exists_T2_or_T3_of_d1 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hL13 : L3.card = 13) (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (hnocl3 : ∀ C : Finset (Fin 5), C.card = 3 → (T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)).card ≤ 2)
    (c0 : Fin 5) (t0 : (Finset (Fin 13))) (ht0T : t0 ∈ T)
    (hDc0 : T.filter (fun t => Disjoint t (sOf c0)) = {t0}) :
    HasStar5T2OrT3 L3 v0 sOf := by
  have ht0_c0 : Disjoint t0 (sOf c0) :=
    (mem_filter.mp (show t0 ∈ T.filter (fun t => Disjoint t (sOf c0)) by rw [hDc0]; exact mem_singleton_self t0)).2
  let T7 : Finset (Finset (Fin 13)) := T.erase t0
  have hT7_c : T7.card = 7 := by rw [card_erase_of_mem ht0T, hT8]
  let B4 : Finset (Fin 5) := univ.erase c0
  have hB4_c : B4.card = 4 := by rw [card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
  have hT7_hit : ∀ t ∈ T7, ¬ Disjoint t (sOf c0) := fun t ht hdj => by
    have hmem : t ∈ ({t0} : Finset (Finset (Fin 13))) := hDc0 ▸ mem_filter.mpr ⟨(mem_erase.mp ht).2, hdj⟩
    exact (mem_erase.mp ht).1 (mem_singleton.mp hmem)
  have hpw_all : ∀ c1 c2 : Fin 5, c1 ≠ c2 → Disjoint ((sOf c1).erase v0) ((sOf c2).erase v0) := fun c1 c2 hne =>
    disjoint_left.mpr fun x h1 h2 => by
      have hsub : ({v0, x} : Finset (Fin 13)) ⊆ sOf c1 ∩ sOf c2 :=
        insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
      have := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => hne (hsOf_inj h)))
      rw [card_pair (mem_erase.mp h1).1.symm] at this; omega
  -- Neighborhood lower bounds in T7 for A ⊆ B4
  have hN_T7 : ∀ A ⊆ B4,
      (T7.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card =
      (T.filter fun t => ∃ c ∈ insert c0 A, Disjoint t (sOf c)).card - 1 := fun A hAB4 => by
    have hdisj : Disjoint (T7.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) {t0} :=
      disjoint_left.mpr fun t ht h0 => (mem_erase.mp (mem_filter.mp ht).1).1 (mem_singleton.mp h0)
    have hunion : (T7.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {t0} =
        T.filter fun t => ∃ c ∈ insert c0 A, Disjoint t (sOf c) := by
      ext t; simp only [mem_union, mem_filter, mem_insert, mem_singleton]; constructor
      · rintro (⟨ht7, c, hcA, hdj⟩ | rfl)
        · exact ⟨(mem_erase.mp ht7).2, c, Or.inr hcA, hdj⟩
        · exact ⟨ht0T, c0, Or.inl rfl, ht0_c0⟩
      · rintro ⟨htT, c, rfl | hcA, hdj⟩
        · exact Or.inr (mem_singleton.mp (hDc0 ▸ mem_filter.mpr ⟨htT, hdj⟩))
        · by_cases h0 : t = t0
          · exact Or.inr h0
          · exact Or.inl ⟨mem_erase.mpr ⟨h0, htT⟩, c, hcA, hdj⟩
    have := card_union_of_disjoint hdisj
    rw [hunion, card_singleton] at this; omega
  have hNT := star5_NT_nocl3 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def hT8 hnocl3
  have hT7_ge1 : ∀ c ∈ B4, 3 ≤ (T7.filter fun t => Disjoint t (sOf c)).card := fun c hc => by
    have h1 := hN_T7 {c} (singleton_subset_iff.mpr hc)
    have hfilt : (T7.filter fun t => ∃ x ∈ ({c} : Finset (Fin 5)), Disjoint t (sOf x)) =
        T7.filter fun t => Disjoint t (sOf c) := by ext t; simp
    have h2 := (hNT (insert c0 {c})).1 (card_pair (mem_erase.mp hc).1.symm)
    rw [hfilt] at h1; omega
  have hT7_ge2 : ∀ A ⊆ B4, A.card = 2 → 5 ≤ (T7.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := fun A hAB4 hA2 => by
    have hc0A : c0 ∉ A := fun h => (mem_erase.mp (hAB4 h)).1 rfl
    have h1 := hN_T7 A hAB4
    have h2 := (hNT (insert c0 A)).2.1 (by rw [card_insert_of_notMem hc0A, hA2])
    omega
  have hT7_ge3 : ∀ A ⊆ B4, 3 ≤ A.card → (T7.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) = T7 := fun A hAB4 hA3 => by
    have hc0A : c0 ∉ A := fun h => (mem_erase.mp (hAB4 h)).1 rfl
    have h1 := hN_T7 A hAB4
    have h2 := (hNT (insert c0 A)).2.2 (by rw [card_insert_of_notMem hc0A]; omega)
    exact eq_of_subset_of_card_le (filter_subset _ _) (by rw [hT7_c]; omega)
  -- Partition T7 = U_u ∪ U_w along (sOf c0).erase v0 = {u, w}, oriented so |U_u| = 4, |U_w| = 3!
  have hsc0_c : ((sOf c0).erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 c0), hcard3 _ (hsOf_mem c0)]
  obtain ⟨u0, w0, huw0, hsc0_eq0⟩ := card_eq_two.mp hsc0_c
  have hstar_le4 : ∀ x ∈ (sOf c0).erase v0, (T7.filter fun t => x ∈ t).card ≤ 4 := fun x hx => by
    have hdisj : Disjoint (T7.filter fun t => x ∈ t) {sOf c0} := disjoint_left.mpr fun t ht h0 => by
      have htT := (mem_erase.mp (mem_filter.mp ht).1).2
      rw [mem_singleton.mp h0] at htT
      exact (mem_filter.mp (show sOf c0 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2 (hsOf_v0 c0)
    have hsub : (T7.filter fun t => x ∈ t) ∪ {sOf c0} ⊆ L3.filter fun b => x ∈ b := fun t ht => by
      rcases mem_union.mp ht with ht | ht
      · have htT := (mem_erase.mp (mem_filter.mp ht).1).2
        exact mem_filter.mpr ⟨(mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1, (mem_filter.mp ht).2⟩
      · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨hsOf_mem c0, (mem_erase.mp hx).2⟩
    have := (card_union_of_disjoint hdisj).symm ▸ (card_le_card hsub).trans (hd5 x)
    rw [card_singleton] at this; omega
  have hpart_0 : ∀ t ∈ T7, (u0 ∈ t ∧ w0 ∉ t) ∨ (w0 ∈ t ∧ u0 ∉ t) := fun t ht => by
    have htT := (mem_erase.mp ht).2
    have htL := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1
    have htv0 := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2
    have hnotboth : ¬ (u0 ∈ t ∧ w0 ∈ t) := fun ⟨hu, hw⟩ => by
      have hsub : ({u0, w0} : Finset (Fin 13)) ⊆ t ∩ sOf c0 :=
        insert_subset (mem_inter.mpr ⟨hu, (mem_erase.mp (hsc0_eq0.symm ▸ mem_insert_self u0 {w0})).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw, (mem_erase.mp (hsc0_eq0.symm ▸ mem_insert_of_mem (mem_singleton_self w0))).2⟩))
      have hne : t ≠ sOf c0 := fun h => htv0 (h ▸ hsOf_v0 c0)
      have := (card_le_card hsub).trans (hlin t htL (sOf c0) (hsOf_mem c0) hne)
      rw [card_pair huw0] at this; omega
    obtain ⟨x, hxt, hxsc⟩ := not_disjoint_iff.mp (hT7_hit t ht)
    have hxv0 : x ≠ v0 := fun h => htv0 (h ▸ hxt)
    have hx2 : x ∈ ({u0, w0} : Finset (Fin 13)) := hsc0_eq0 ▸ mem_erase.mpr ⟨hxv0, hxsc⟩
    rcases mem_insert.mp hx2 with rfl | h
    · exact Or.inl ⟨hxt, fun hw => hnotboth ⟨hxt, hw⟩⟩
    · rw [mem_singleton.mp h] at hxt; exact Or.inr ⟨hxt, fun hu => hnotboth ⟨hu, hxt⟩⟩
  have hsum_0 : (T7.filter fun t => u0 ∈ t).card + (T7.filter fun t => w0 ∈ t).card = 7 := by
    have hdisj : Disjoint (T7.filter fun t => u0 ∈ t) (T7.filter fun t => w0 ∈ t) :=
      disjoint_left.mpr fun t h1 h2 => by
        rcases hpart_0 t (mem_filter.mp h1).1 with ⟨_, hnw⟩ | ⟨_, hnu⟩
        · exact hnw (mem_filter.mp h2).2
        · exact hnu (mem_filter.mp h1).2
    have hunion : (T7.filter fun t => u0 ∈ t) ∪ (T7.filter fun t => w0 ∈ t) = T7 := by
      ext t; simp only [mem_union, mem_filter]; constructor
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
      · intro ht; rcases hpart_0 t ht with ⟨hu, _⟩ | ⟨hw, _⟩
        · exact Or.inl ⟨ht, hu⟩
        · exact Or.inr ⟨ht, hw⟩
    rw [← card_union_of_disjoint hdisj, hunion, hT7_c]
  have hu0_le4 := hstar_le4 u0 (hsc0_eq0.symm ▸ mem_insert_self u0 {w0})
  have hw0_le4 := hstar_le4 w0 (hsc0_eq0.symm ▸ mem_insert_of_mem (mem_singleton_self w0))
  have hex_uw : ∃ u w : Fin 13, u ≠ w ∧ (sOf c0).erase v0 = {u, w} ∧
      (T7.filter fun t => u ∈ t).card = 4 ∧ (T7.filter fun t => w ∈ t).card = 3 := by
    by_cases h4 : (T7.filter fun t => u0 ∈ t).card = 4
    · exact ⟨u0, w0, huw0, hsc0_eq0, h4, by omega⟩
    · exact ⟨w0, u0, huw0.symm, by rw [hsc0_eq0, pair_comm], by omega, by omega⟩
  obtain ⟨u, w, huw, hsc0_eq, hUu_c, hUw_c⟩ := hex_uw
  let Uu : Finset (Finset (Fin 13)) := T7.filter fun t => u ∈ t
  let Uw : Finset (Finset (Fin 13)) := T7.filter fun t => w ∈ t
  change Uu.card = 4 at hUu_c
  change Uw.card = 3 at hUw_c
  have hUu_sub : Uu ⊆ T7 := filter_subset _ _
  have hUw_sub : Uw ⊆ T7 := filter_subset _ _
  have hUu_disj_Uw : Disjoint Uu Uw := disjoint_left.mpr fun t h1 h2 => by
    have htT := (mem_erase.mp (mem_filter.mp h1).1).2
    have htL := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1
    have htv0 := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2
    have hsub : ({u, w} : Finset (Fin 13)) ⊆ t ∩ sOf c0 :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_erase.mp (hsc0_eq.symm ▸ mem_insert_self u {w})).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, (mem_erase.mp (hsc0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self w))).2⟩))
    have := (card_le_card hsub).trans (hlin t htL (sOf c0) (hsOf_mem c0) (fun h => htv0 (h ▸ hsOf_v0 c0)))
    rw [card_pair huw] at this; omega
  have hUu_union_Uw : Uu ∪ Uw = T7 := eq_of_subset_of_card_le (union_subset hUu_sub hUw_sub) (by rw [card_union_of_disjoint hUu_disj_Uw, hUu_c, hUw_c, hT7_c])
  -- Helper: any 2-set S2 (disjoint from {x}) hits at most 2 triples of a star at x!
  have hhit_star_le2 : ∀ (x : Fin 13) (St : Finset (Finset (Fin 13))), St ⊆ T7 → (∀ t ∈ St, x ∈ t) →
      ∀ (S2 : Finset (Fin 13)), S2.card ≤ 2 → x ∉ S2 →
      (St.filter fun t => ¬ Disjoint t S2).card ≤ 2 := fun x St hStT hxSt S2 hS2c hxS2 => by
    have hmap : ∀ t ∈ St.filter (fun t => ¬ Disjoint t S2), ∃ y ∈ S2, y ∈ t := fun t ht => by
      obtain ⟨y, hyt, hyS⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2; exact ⟨y, hyS, hyt⟩
    have hinj : Set.InjOn (fun t => if h : t ∈ St.filter (fun t => ¬ Disjoint t S2) then (hmap t h).choose else x)
        ((St.filter fun t => ¬ Disjoint t S2) : Set (Finset (Fin 13))) := fun t1 h1 t2 h2 heq => by
      have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      by_contra hne
      set y := (hmap t1 h1').choose
      have hy1 : y ∈ t1 := (hmap t1 h1').choose_spec.2
      have hy2 : y ∈ t2 := heq ▸ (hmap t2 h2').choose_spec.2
      have hyne : y ≠ x := fun h => hxS2 (h ▸ (hmap t1 h1').choose_spec.1)
      have hsub : ({x, y} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
        insert_subset (mem_inter.mpr ⟨hxSt t1 (mem_filter.mp h1').1, hxSt t2 (mem_filter.mp h2').1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1, hy2⟩))
      have ht1L := (mem_filter.mp (show t1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ (mem_erase.mp (hStT (mem_filter.mp h1').1)).2)).1
      have ht2L := (mem_filter.mp (show t2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ (mem_erase.mp (hStT (mem_filter.mp h2').1)).2)).1
      have := (card_le_card hsub).trans (hlin t1 ht1L t2 ht2L hne)
      rw [card_pair hyne.symm] at this; omega
    have hle : (St.filter fun t => ¬ Disjoint t S2).card ≤ S2.card :=
      card_le_card_of_injOn (fun t => if h : t ∈ St.filter (fun t => ¬ Disjoint t S2) then (hmap t h).choose else x)
        (fun t ht => by
          have ht' := mem_coe.mp ht; dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hmap t ht').choose_spec.1) hinj
    exact hle.trans hS2c
  -- Step 1: Every r ∈ B4 has |D(r) ∩ Uu| ≥ 2 and |D(r) ∩ Uw| ≥ 1; and SOME r ∈ B4 has a disjoint pair in D(r) ∩ T7!
  have hDr_Uu_ge2 : ∀ r ∈ B4, 2 ≤ (Uu.filter fun t => Disjoint t (sOf r)).card := fun r hr => by
    have hrc0 : r ≠ c0 := (mem_erase.mp hr).1
    have hu_n : u ∉ (sOf r).erase v0 := fun h =>
      disjoint_left.mp (hpw_all r c0 hrc0) h (hsc0_eq.symm ▸ mem_insert_self u {w})
    have hhit := hhit_star_le2 u Uu hUu_sub (fun t ht => (mem_filter.mp ht).2) ((sOf r).erase v0)
      (by rw [card_erase_of_mem (hsOf_v0 r), hcard3 _ (hsOf_mem r)]) hu_n
    have hEq : (Uu.filter fun t => ¬ Disjoint t (sOf r)) = Uu.filter fun t => ¬ Disjoint t ((sOf r).erase v0) := by
      ext t; simp only [mem_filter, and_congr_right_iff]; intro ht
      have htv0 : v0 ∉ t := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ (mem_erase.mp (hUu_sub ht)).2)).2
      constructor <;> (intro h hdj; apply h; refine disjoint_left.mpr fun x hxt hx2 => ?_)
      · exact disjoint_left.mp hdj hxt (mem_erase.mpr ⟨fun he => htv0 (he ▸ hxt), hx2⟩)
      · exact disjoint_left.mp hdj hxt (mem_erase.mp hx2).2
    have hsp := card_filter_add_card_filter_not (s := Uu) (fun t => Disjoint t (sOf r))
    rw [hEq, hUu_c] at hsp; omega
  have hDr_Uw_ge1 : ∀ r ∈ B4, 1 ≤ (Uw.filter fun t => Disjoint t (sOf r)).card := fun r hr => by
    have hrc0 : r ≠ c0 := (mem_erase.mp hr).1
    have hw_n : w ∉ (sOf r).erase v0 := fun h =>
      disjoint_left.mp (hpw_all r c0 hrc0) h (hsc0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self w))
    have hhit := hhit_star_le2 w Uw hUw_sub (fun t ht => (mem_filter.mp ht).2) ((sOf r).erase v0)
      (by rw [card_erase_of_mem (hsOf_v0 r), hcard3 _ (hsOf_mem r)]) hw_n
    have hEq : (Uw.filter fun t => ¬ Disjoint t (sOf r)) = Uw.filter fun t => ¬ Disjoint t ((sOf r).erase v0) := by
      ext t; simp only [mem_filter, and_congr_right_iff]; intro ht
      have htv0 : v0 ∉ t := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ (mem_erase.mp (hUw_sub ht)).2)).2
      constructor <;> (intro h hdj; apply h; refine disjoint_left.mpr fun x hxt hx2 => ?_)
      · exact disjoint_left.mp hdj hxt (mem_erase.mpr ⟨fun he => htv0 (he ▸ hxt), hx2⟩)
      · exact disjoint_left.mp hdj hxt (mem_erase.mp hx2).2
    have hsp := card_filter_add_card_filter_not (s := Uw) (fun t => Disjoint t (sOf r))
    rw [hEq, hUw_c] at hsp; omega
  -- Helper: any t ∈ Uw hits at most 2 triples of any subset St ⊆ Uu!
  have hUw_hit_Uu_le2 : ∀ t ∈ Uw, ∀ St ⊆ Uu, (St.filter fun a => ¬ Disjoint a t).card ≤ 2 := fun t ht St hSt => by
    have htT := (mem_erase.mp (hUw_sub ht)).2
    have htL := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1
    have hwt : w ∈ t := (mem_filter.mp ht).2
    have hut : u ∉ t := fun hu => disjoint_left.mp hUu_disj_Uw (mem_filter.mpr ⟨hUw_sub ht, hu⟩) ht
    have hhit := hhit_star_le2 u St (hSt.trans hUu_sub) (fun a ha => (mem_filter.mp (hSt ha)).2) (t.erase w)
      (by rw [card_erase_of_mem hwt, hcard3 t htL]) (fun h => hut (mem_erase.mp h).2)
    have hEq : (St.filter fun a => ¬ Disjoint a t) = St.filter fun a => ¬ Disjoint a (t.erase w) := by
      ext a; simp only [mem_filter, and_congr_right_iff]; intro ha
      have haw : w ∉ a := fun hw => disjoint_left.mp hUu_disj_Uw (hSt ha) (mem_filter.mpr ⟨hUu_sub (hSt ha), hw⟩)
      constructor <;> (intro h hdj; apply h; refine disjoint_left.mpr fun x hxa hxt => ?_)
      · exact disjoint_left.mp hdj hxa (mem_erase.mpr ⟨fun he => haw (he ▸ hxa), hxt⟩)
      · exact disjoint_left.mp hdj hxa (mem_erase.mp hxt).2
    rw [hEq]; exact hhit
  -- Prove ∃ r ∈ B4 with a disjoint pair in D(r) ∩ T7!
  have hex_good_r : ∃ r ∈ B4, ∃ p ∈ T7, ∃ q ∈ T7, p ≠ q ∧ Disjoint p q ∧ Disjoint p (sOf r) ∧ Disjoint q (sOf r) := by
    by_cases hge3 : ∃ r ∈ B4, 3 ≤ (Uu.filter fun t => Disjoint t (sOf r)).card
    · obtain ⟨r, hr, h3⟩ := hge3
      have hUw1 := hDr_Uw_ge1 r hr
      obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (Uw.filter fun t => Disjoint t (sOf r)).card)
      have hqUw := (mem_filter.mp hq).1; have hq_r := (mem_filter.mp hq).2
      let St := Uu.filter fun t => Disjoint t (sOf r)
      have hSt3 : 3 ≤ St.card := h3
      have hhit := hUw_hit_Uu_le2 q hqUw St (filter_subset _ _)
      have hsp := card_filter_add_card_filter_not (s := St) (fun a => Disjoint a q)
      obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (St.filter fun a => Disjoint a q).card)
      have hpUu := (mem_filter.mp (mem_filter.mp hp).1).1
      have hp_r := (mem_filter.mp (mem_filter.mp hp).1).2
      have hpq := (mem_filter.mp hp).2
      have hpq_ne : p ≠ q := fun h => disjoint_left.mp hUu_disj_Uw hpUu (h ▸ hqUw)
      exact ⟨r, hr, p, hUu_sub hpUu, q, hUw_sub hqUw, hpq_ne, hpq, hp_r, hq_r⟩
    · push Not at hge3
      -- Every r ∈ B4 has |Uu ∩ D(r)| = 2!
      by_contra hnone; push Not at hnone
      -- Pick any t ∈ Uw; t is disjoint from ≥ 2 colors r1, r2 ∈ B4
      obtain ⟨t, htUw⟩ := card_pos.mp (by omega : 0 < Uw.card)
      have htT := (mem_erase.mp (hUw_sub htUw)).2
      have htL := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1
      have htv0 := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2
      have hav := avail5_card_ge2 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj t htL htv0
      have havB4 : (B4.filter fun c => Disjoint t (sOf c)) = univ.filter fun c => Disjoint t (sOf c) := by
        ext c; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]; intro hdj
        exact mem_erase.mpr ⟨fun h => hT7_hit t (hUw_sub htUw) (h ▸ hdj), mem_univ c⟩
      rw [← havB4] at hav
      obtain ⟨r1, hr1f, r2, hr2f, hr12⟩ := one_lt_card.mp (by omega : 1 < (B4.filter fun c => Disjoint t (sOf c)).card)
      have hr1 := (mem_filter.mp hr1f).1; have htr1 := (mem_filter.mp hr1f).2
      have hr2 := (mem_filter.mp hr2f).1; have htr2 := (mem_filter.mp hr2f).2
      -- Both D(r1) ∩ Uu and D(r2) ∩ Uu have size 2, and every triple in either MUST intersect t!
      let S1 := Uu.filter fun a => Disjoint a (sOf r1)
      let S2 := Uu.filter fun a => Disjoint a (sOf r2)
      have hS1_c : S1.card = 2 := by
        have h1 : 2 ≤ S1.card := hDr_Uu_ge2 r1 hr1
        have h2 : S1.card < 3 := hge3 r1 hr1; omega
      have hS2_c : S2.card = 2 := by
        have h1 : 2 ≤ S2.card := hDr_Uu_ge2 r2 hr2
        have h2 : S2.card < 3 := hge3 r2 hr2; omega
      have hS1_hit : ∀ a ∈ S1, ¬ Disjoint a t := fun a ha hdj =>
        hnone r1 hr1 a (hUu_sub (mem_filter.mp ha).1) t (hUw_sub htUw)
          (fun h => disjoint_left.mp hUu_disj_Uw (mem_filter.mp ha).1 (h ▸ htUw)) hdj (mem_filter.mp ha).2 htr1
      have hS2_hit : ∀ a ∈ S2, ¬ Disjoint a t := fun a ha hdj =>
        hnone r2 hr2 a (hUu_sub (mem_filter.mp ha).1) t (hUw_sub htUw)
          (fun h => disjoint_left.mp hUu_disj_Uw (mem_filter.mp ha).1 (h ▸ htUw)) hdj (mem_filter.mp ha).2 htr2
      -- Since t hits at most 2 triples of Uu, S1 ∪ S2 ⊆ Uu.filter (¬ Disjoint · t) of card ≤ 2 => S1 = S2!
      have hU_hit_le2 := hUw_hit_Uu_le2 t htUw Uu (Subset.refl _)
      have hS1_sub : S1 ⊆ Uu.filter fun a => ¬ Disjoint a t := fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, hS1_hit a ha⟩
      have hS2_sub : S2 ⊆ Uu.filter fun a => ¬ Disjoint a t := fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, hS2_hit a ha⟩
      have hS1_eq : S1 = Uu.filter fun a => ¬ Disjoint a t := eq_of_subset_of_card_le hS1_sub (by omega)
      have hS2_eq : S2 = Uu.filter fun a => ¬ Disjoint a t := eq_of_subset_of_card_le hS2_sub (by omega)
      have hS12 : S1 = S2 := hS1_eq.trans hS2_eq.symm
      -- Let {c1, c2} = B4 \ {r1, r2}: show S1 ∪ {t} (size 3) ⊆ Hit3({c0, c1, c2}) -> contradicts hnocl3!
      let C2 : Finset (Fin 5) := (B4.erase r1).erase r2
      have hC2_c : C2.card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hr12.symm, hr2⟩), card_erase_of_mem hr1, hB4_c]
      let C3 : Finset (Fin 5) := insert c0 C2
      have hc0C2 : c0 ∉ C2 := fun h => (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl
      have hC3_c : C3.card = 3 := by rw [card_insert_of_notMem hc0C2, hC2_c]
      -- Every a ∈ Uu has BOTH non-u vertices in ⋃_{c ∈ B4} (sOf c).erase v0!
      -- Why? Because ∑_{r ∈ B4} |Uu ∩ Hit1(r)| = 4 * 2 = 8, and every a ∈ Uu hits ≤ 2 of B4 (hits c0 at u)!
      -- Wait: even simpler! Every a ∈ S1 is disjoint from r1, r2 AND hits c0 at u;
      -- if a were disjoint from some c ∈ C2, then a would be disjoint from 3 of B4,
      -- so a hits ≤ 1 of B4 -> sum over r ∈ B4 of |Uu ∩ D(r)| ≥ 3 + 2 + 2 + 2 = 9 > 8!
      have hsum_Uu : ∑ r ∈ B4, (Uu.filter fun a => Disjoint a (sOf r)).card = 8 := by
        calc ∑ r ∈ B4, (Uu.filter fun a => Disjoint a (sOf r)).card
            = ∑ _r ∈ B4, 2 := sum_congr rfl fun r hr => by have := hDr_Uu_ge2 r hr; have := hge3 r hr; omega
          _ = 8 := by rw [sum_const, smul_eq_mul, hB4_c]
      have hsum_swap : ∑ a ∈ Uu, (B4.filter fun r => Disjoint a (sOf r)).card = 8 := by
        rw [← hsum_Uu]
        trans ∑ r ∈ B4, ∑ a ∈ Uu, if Disjoint a (sOf r) then 1 else 0
        · rw [sum_comm]; exact sum_congr rfl fun a _ => by rw [card_filter]
        · exact sum_congr rfl fun r _ => by rw [card_filter]
      have ha_av_ge2 : ∀ a ∈ Uu, 2 ≤ (B4.filter fun r => Disjoint a (sOf r)).card := fun a ha => by
        have haT := (mem_erase.mp (hUu_sub ha)).2
        have haL := (mem_filter.mp (show a ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ haT)).1
        have hav0 := (mem_filter.mp (show a ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ haT)).2
        have hav_a := avail5_card_ge2 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj a haL hav0
        have heq_a : (B4.filter fun r => Disjoint a (sOf r)) = univ.filter fun r => Disjoint a (sOf r) := by
          ext r; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]; intro hdj
          exact mem_erase.mpr ⟨fun h => hT7_hit a (hUu_sub ha) (h ▸ hdj), mem_univ r⟩
        rw [heq_a]; exact hav_a
      have ha_av_eq2 : ∀ a ∈ Uu, (B4.filter fun r => Disjoint a (sOf r)).card = 2 := fun a ha => by
        by_contra hne2
        have hgt2 : 3 ≤ (B4.filter fun r => Disjoint a (sOf r)).card := by have := ha_av_ge2 a ha; omega
        have hsum_ge9 : 9 ≤ ∑ x ∈ Uu, (B4.filter fun r => Disjoint x (sOf r)).card := by
          rw [← add_sum_erase _ _ ha]
          have hrest : ∑ x ∈ Uu.erase a, 2 ≤ ∑ x ∈ Uu.erase a, (B4.filter fun r => Disjoint x (sOf r)).card :=
            sum_le_sum fun x hx => ha_av_ge2 x (mem_of_mem_erase hx)
          rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hUu_c] at hrest; omega
        omega
      -- Every a ∈ S1 has avail_{B4}(a) = {r1, r2}, so a hits ALL of C2 (and c0)!
      have hS1_hit_C3 : ∀ a ∈ S1, ∀ c ∈ C3, ¬ Disjoint a (sOf c) := fun a ha c hc => by
        rcases mem_insert.mp hc with rfl | hcC2
        · exact hT7_hit a (hUu_sub (mem_filter.mp ha).1)
        · have ha_r2 : Disjoint a (sOf r2) :=
            (mem_filter.mp (show a ∈ Uu.filter fun x => Disjoint x (sOf r2) by change a ∈ S2; rw [← hS12]; exact ha)).2
          have hsub2 : ({r1, r2} : Finset (Fin 5)) ⊆ B4.filter fun r => Disjoint a (sOf r) :=
            insert_subset (mem_filter.mpr ⟨hr1, (mem_filter.mp ha).2⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨hr2, ha_r2⟩))
          have heq2 : B4.filter (fun r => Disjoint a (sOf r)) = {r1, r2} :=
            (eq_of_subset_of_card_le hsub2 (by rw [card_pair hr12, ha_av_eq2 a (mem_filter.mp ha).1])).symm
          intro hdj
          have hc_in : c ∈ ({r1, r2} : Finset (Fin 5)) := heq2 ▸ mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp hcC2).2).2, hdj⟩
          rcases mem_insert.mp hc_in with rfl | h
          · exact (mem_erase.mp (mem_erase.mp hcC2).2).1 rfl
          · exact (mem_erase.mp hcC2).1 (mem_singleton.mp h)
      -- Moreover, the 2 vertices of t \ {w} lie in ⋃_{a ∈ S1} (a \ {u}) ⊆ ⋃_{c ∈ C2} (sOf c).erase v0, so t hits ALL of C2 too!
      have ht_hit_C3 : ∀ c ∈ C3, ¬ Disjoint t (sOf c) := fun c hc => by
        rcases mem_insert.mp hc with rfl | hcC2
        · exact hT7_hit t (hUw_sub htUw)
        · obtain ⟨a1, a2, ha12, hS1_eq2⟩ := card_eq_two.mp hS1_c
          have ha1S1 : a1 ∈ S1 := hS1_eq2 ▸ mem_insert_self a1 {a2}
          have ha2S1 : a2 ∈ S1 := hS1_eq2 ▸ mem_insert_of_mem (mem_singleton_self a2)
          obtain ⟨x1, hx1a1, hx1t⟩ := not_disjoint_iff.mp (hS1_hit a1 ha1S1)
          obtain ⟨x2, hx2a2, hx2t⟩ := not_disjoint_iff.mp (hS1_hit a2 ha2S1)
          have hx1_ne_u : x1 ≠ u := fun h => disjoint_left.mp hUu_disj_Uw (mem_filter.mpr ⟨hUw_sub htUw, h ▸ hx1t⟩) htUw
          have hx2_ne_u : x2 ≠ u := fun h => disjoint_left.mp hUu_disj_Uw (mem_filter.mpr ⟨hUw_sub htUw, h ▸ hx2t⟩) htUw
          have hx1_ne_w : x1 ≠ w := fun h => disjoint_left.mp hUu_disj_Uw (mem_filter.mp ha1S1).1 (mem_filter.mpr ⟨hUu_sub (mem_filter.mp ha1S1).1, h ▸ hx1a1⟩)
          have hx2_ne_w : x2 ≠ w := fun h => disjoint_left.mp hUu_disj_Uw (mem_filter.mp ha2S1).1 (mem_filter.mpr ⟨hUu_sub (mem_filter.mp ha2S1).1, h ▸ hx2a2⟩)
          have hx12 : x1 ≠ x2 := fun h => by
            have ha1L := (mem_filter.mp (show a1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ (mem_erase.mp (hUu_sub (mem_filter.mp ha1S1).1)).2)).1
            have ha2L := (mem_filter.mp (show a2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ (mem_erase.mp (hUu_sub (mem_filter.mp ha2S1).1)).2)).1
            have hsub : ({u, x1} : Finset (Fin 13)) ⊆ a1 ∩ a2 :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp ha1S1).1).2, (mem_filter.mp (mem_filter.mp ha2S1).1).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx1a1, h ▸ hx2a2⟩))
            have := (card_le_card hsub).trans (hlin a1 ha1L a2 ha2L ha12)
            rw [card_pair hx1_ne_u.symm] at this; omega
          -- Each a ∈ S1 has a.erase u ⊆ C2.biUnion (fun d => (sOf d).erase v0)!
          have ha_sub_C2 : ∀ a ∈ S1, a.erase u ⊆ C2.biUnion fun d => (sOf d).erase v0 := fun a ha => by
            have haT := (mem_erase.mp (hUu_sub (mem_filter.mp ha).1)).2
            have haL := (mem_filter.mp (show a ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ haT)).1
            have hav0 := (mem_filter.mp (show a ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ haT)).2
            have hau : u ∈ a := (mem_filter.mp (mem_filter.mp ha).1).2
            have hmap : ∀ d ∈ C2, ∃ y ∈ (a.erase u) ∩ (C2.biUnion fun d' => (sOf d').erase v0), y ∈ (sOf d).erase v0 := fun d hd => by
              obtain ⟨y, hya, hysd⟩ := not_disjoint_iff.mp (hS1_hit_C3 a ha d (mem_insert_of_mem hd))
              have hyv0 : y ≠ v0 := fun h => hav0 (h ▸ hya)
              have hyu : y ≠ u := fun h => disjoint_left.mp (hpw_all d c0 (mem_erase.mp (mem_erase.mp (mem_erase.mp hd).2).2).1)
                (mem_erase.mpr ⟨hyv0, hysd⟩) (h ▸ (hsc0_eq.symm ▸ mem_insert_self u {w}))
              exact ⟨y, mem_inter.mpr ⟨mem_erase.mpr ⟨hyu, hya⟩, mem_biUnion.mpr ⟨d, hd, mem_erase.mpr ⟨hyv0, hysd⟩⟩⟩, mem_erase.mpr ⟨hyv0, hysd⟩⟩
            have h1 := card_le_card_of_injOn (fun d => if h : d ∈ C2 then (hmap d h).choose else v0)
              (fun d hd => by have hd' := mem_coe.mp hd; dsimp only; rw [dif_pos hd']; exact mem_coe.mpr (hmap d hd').choose_spec.1)
              (fun d1 h1 d2 h2 heq => by
                have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
                dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
                by_contra hne; exact disjoint_left.mp (hpw_all d1 d2 hne) (hmap d1 h1').choose_spec.2 (heq ▸ (hmap d2 h2').choose_spec.2))
            rw [hC2_c] at h1
            exact (eq_of_subset_of_card_le inter_subset_left (by rw [card_erase_of_mem hau, hcard3 a haL]; exact h1)) ▸ inter_subset_right
          obtain ⟨d1, hd1C2, hx1d1⟩ := mem_biUnion.mp (ha_sub_C2 a1 ha1S1 (mem_erase.mpr ⟨hx1_ne_u, hx1a1⟩))
          obtain ⟨d2, hd2C2, hx2d2⟩ := mem_biUnion.mp (ha_sub_C2 a2 ha2S1 (mem_erase.mpr ⟨hx2_ne_u, hx2a2⟩))
          have hd12 : d1 ≠ d2 := fun h => by
            have hsub : ({x1, x2} : Finset (Fin 13)) ⊆ t ∩ sOf d1 :=
              insert_subset (mem_inter.mpr ⟨hx1t, (mem_erase.mp hx1d1).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx2t, (mem_erase.mp (h ▸ hx2d2)).2⟩))
            have := (card_le_card hsub).trans (hlin t htL (sOf d1) (hsOf_mem d1) (fun he => htv0 (he ▸ hsOf_v0 d1)))
            rw [card_pair hx12] at this; omega
          have hC2_eq : C2 = {d1, d2} := (eq_of_subset_of_card_le (insert_subset hd1C2 (singleton_subset_iff.mpr hd2C2)) (by rw [card_pair hd12, hC2_c])).symm
          rw [hC2_eq] at hcC2
          rcases mem_insert.mp hcC2 with rfl | h
          · exact not_disjoint_iff.mpr ⟨x1, hx1t, (mem_erase.mp hx1d1).2⟩
          · rw [mem_singleton.mp h]; exact not_disjoint_iff.mpr ⟨x2, hx2t, (mem_erase.mp hx2d2).2⟩
      have hsub3 : insert t S1 ⊆ T.filter fun b => ∀ c ∈ C3, ¬ Disjoint b (sOf c) := fun b hb => by
        rcases mem_insert.mp hb with rfl | hbS1
        · exact mem_filter.mpr ⟨htT, ht_hit_C3⟩
        · exact mem_filter.mpr ⟨(mem_erase.mp (hUu_sub (mem_filter.mp hbS1).1)).2, hS1_hit_C3 b hbS1⟩
      have ht_nS1 : t ∉ S1 := fun h => disjoint_left.mp hUu_disj_Uw (mem_filter.mp h).1 htUw
      have hle2 := hnocl3 C3 hC3_c
      have hge3' := card_le_card hsub3
      rw [card_insert_of_notMem ht_nS1, hS1_c] at hge3'; omega
  -- Step 2: Pick r ∈ B4 minimizing |D(r) ∩ T7| among those with a disjoint pair in D(r) ∩ T7!
  let GoodR : Finset (Fin 5) := B4.filter fun r => ∃ p ∈ T7, ∃ q ∈ T7, p ≠ q ∧ Disjoint p q ∧ Disjoint p (sOf r) ∧ Disjoint q (sOf r)
  have hGoodR_ne : GoodR.Nonempty := by
    obtain ⟨r, hr, h⟩ := hex_good_r; exact ⟨r, mem_filter.mpr ⟨hr, h⟩⟩
  obtain ⟨r, hrGood, hr_min⟩ := exists_min_image GoodR (fun c => (T7.filter fun t => Disjoint t (sOf c)).card) hGoodR_ne
  have hrB4 : r ∈ B4 := (mem_filter.mp hrGood).1
  have hrc0 : r ≠ c0 := (mem_erase.mp hrB4).1
  obtain ⟨p, hpT7, q, hqT7, hpq_ne, hpq, hp_r, hq_r⟩ := (mem_filter.mp hrGood).2
  have hpT : p ∈ T := (mem_erase.mp hpT7).2
  have hqT : q ∈ T := (mem_erase.mp hqT7).2
  let R5 : Finset (Finset (Fin 13)) := (T7.erase p).erase q
  have hR5_c : R5.card = 5 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hpq_ne.symm, hqT7⟩), card_erase_of_mem hpT7, hT7_c]
  let B3 : Finset (Fin 5) := B4.erase r
  have hB3_c : B3.card = 3 := by rw [card_erase_of_mem hrB4, hB4_c]
  -- Key consequence of minimality of r: ∀ c ∈ B3, |N_{R5}(c)| ≥ 2!
  have hNR5_ge2 : ∀ c ∈ B3, 2 ≤ (R5.filter fun t => Disjoint t (sOf c)).card := fun c hc => by
    have hcB4 := (mem_erase.mp hc).2
    have hcr : c ≠ r := (mem_erase.mp hc).1
    have hge3 := hT7_ge1 c hcB4
    by_contra hlt2
    -- Since |D(c) ∩ T7| ≥ 3 and removing {p, q} leaves ≤ 1, BOTH p, q ∈ D(c) and |D(c) ∩ T7| = 3!
    have hsub : (T7.filter fun t => Disjoint t (sOf c)) ⊆ (R5.filter fun t => Disjoint t (sOf c)) ∪ {p, q} := fun t ht => by
      by_cases h12 : t = p ∨ t = q
      · rcases h12 with rfl | rfl <;> simp
      · push Not at h12; exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
    have hcard_le := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_pair hpq_ne] at hcard_le
    have hDc3 : (T7.filter fun t => Disjoint t (sOf c)).card = 3 := by omega
    have hp_c : Disjoint p (sOf c) := by
      by_contra hnp
      have hsub1 : (T7.filter fun t => Disjoint t (sOf c)) ⊆ (R5.filter fun t => Disjoint t (sOf c)) ∪ {q} := fun t ht => by
        by_cases htq : t = q
        · exact mem_union_right _ (htq ▸ mem_singleton_self q)
        · have htp : t ≠ p := fun h => hnp (h ▸ (mem_filter.mp ht).2)
          exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨htq, mem_erase.mpr ⟨htp, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
      have := (card_le_card hsub1).trans (card_union_le _ _); rw [card_singleton] at this; omega
    have hq_c : Disjoint q (sOf c) := by
      by_contra hnq
      have hsub1 : (T7.filter fun t => Disjoint t (sOf c)) ⊆ (R5.filter fun t => Disjoint t (sOf c)) ∪ {p} := fun t ht => by
        by_cases htp : t = p
        · exact mem_union_right _ (htp ▸ mem_singleton_self p)
        · have htq : t ≠ q := fun h => hnq (h ▸ (mem_filter.mp ht).2)
          exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨htq, mem_erase.mpr ⟨htp, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
      have := (card_le_card hsub1).trans (card_union_le _ _); rw [card_singleton] at this; omega
    have hcGood : c ∈ GoodR := mem_filter.mpr ⟨hcB4, p, hpT7, q, hqT7, hpq_ne, hpq, hp_c, hq_c⟩
    have hr_le3 : (T7.filter fun t => Disjoint t (sOf r)).card ≤ 3 := (hr_min c hcGood).trans (le_of_eq hDc3)
    -- Contradicts |N_{T7}({r, c})| ≥ 5 because p, q lie in BOTH D(r) and D(c)!
    have hge5 := hT7_ge2 {r, c} (insert_subset hrB4 (singleton_subset_iff.mpr hcB4)) (card_pair hcr.symm)
    have hunion : (T7.filter fun t => ∃ x ∈ ({r, c} : Finset (Fin 5)), Disjoint t (sOf x)) =
        (T7.filter fun t => Disjoint t (sOf r)) ∪ (T7.filter fun t => Disjoint t (sOf c)) := by
      ext t; simp only [mem_filter, mem_union, mem_insert, mem_singleton]; constructor
      · rintro ⟨ht, x, rfl | rfl, hdj⟩ <;> [exact Or.inl ⟨ht, hdj⟩; exact Or.inr ⟨ht, hdj⟩]
      · rintro (⟨ht, hdj⟩ | ⟨ht, hdj⟩) <;> [exact ⟨ht, r, Or.inl rfl, hdj⟩; exact ⟨ht, c, Or.inr rfl, hdj⟩]
    have hinter : ({p, q} : Finset (Finset (Fin 13))) ⊆ (T7.filter fun t => Disjoint t (sOf r)) ∩ (T7.filter fun t => Disjoint t (sOf c)) :=
      insert_subset (mem_inter.mpr ⟨mem_filter.mpr ⟨hpT7, hp_r⟩, mem_filter.mpr ⟨hpT7, hp_c⟩⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_filter.mpr ⟨hqT7, hq_r⟩, mem_filter.mpr ⟨hqT7, hq_c⟩⟩))
    have hci := card_le_card hinter; rw [card_pair hpq_ne] at hci
    have hcu := card_union_add_card_inter (T7.filter fun t => Disjoint t (sOf r)) (T7.filter fun t => Disjoint t (sOf c))
    rw [← hunion] at hcu; omega
  -- Neighborhood lower bounds in R5 for A ⊆ B3: |A|=2 => ≥ 3, |A|=3 => = 5!
  have hNR5_A2 : ∀ A ⊆ B3, A.card = 2 → 3 ≤ (R5.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := fun A hAB3 hA2 => by
    have hge5 := hT7_ge2 A (hAB3.trans (erase_subset _ _)) hA2
    have hsub : (T7.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆ (R5.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {p, q} := fun t ht => by
      by_cases h12 : t = p ∨ t = q
      · rcases h12 with rfl | rfl <;> simp
      · push Not at h12; exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hpq_ne] at this; omega
  have hNR5_B3 : R5.filter (fun t => ∃ c ∈ B3, Disjoint t (sOf c)) = R5 := by
    have h7 := hT7_ge3 B3 (erase_subset _ _) (by omega)
    ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro ht
    exact (mem_filter.mp (show t ∈ T7.filter fun x => ∃ c ∈ B3, Disjoint x (sOf c) by rw [h7]; exact mem_of_mem_erase (mem_of_mem_erase ht))).2
  -- Orient R5 = Uu' (size 3) ∪ Uw' (size 2)! (Since Disjoint p q, one is in Uu and one in Uw!)
  let Uu' : Finset (Finset (Fin 13)) := R5 ∩ Uu
  let Uw' : Finset (Finset (Fin 13)) := R5 ∩ Uw
  have hUu'_c : Uu'.card = 3 ∧ Uw'.card = 2 := by
    have hp_or : p ∈ Uu ∨ p ∈ Uw := mem_union.mp (hUu_union_Uw.symm ▸ hpT7)
    have hq_or : q ∈ Uu ∨ q ∈ Uw := mem_union.mp (hUu_union_Uw.symm ▸ hqT7)
    have hnot_uu : ¬ (p ∈ Uu ∧ q ∈ Uu) := fun ⟨hp1, hq1⟩ => disjoint_left.mp hpq (mem_filter.mp hp1).2 (mem_filter.mp hq1).2
    have hnot_ww : ¬ (p ∈ Uw ∧ q ∈ Uw) := fun ⟨hp1, hq1⟩ => disjoint_left.mp hpq (mem_filter.mp hp1).2 (mem_filter.mp hq1).2
    rcases hp_or with hpU | hpW <;> rcases hq_or with hqU | hqW
    · exact absurd ⟨hpU, hqU⟩ hnot_uu
    · have h1 : Uu' = Uu.erase p := by
        ext t; simp only [Uu', R5, mem_inter, mem_erase]; constructor
        · rintro ⟨⟨_, htp, _⟩, htU⟩; exact ⟨htp, htU⟩
        · rintro ⟨htp, htU⟩; exact ⟨⟨fun h => disjoint_left.mp hUu_disj_Uw htU (h ▸ hqW), htp, hUu_sub htU⟩, htU⟩
      have h2 : Uw' = Uw.erase q := by
        ext t; simp only [Uw', R5, mem_inter, mem_erase]; constructor
        · rintro ⟨⟨htq, _, _⟩, htW⟩; exact ⟨htq, htW⟩
        · rintro ⟨htq, htW⟩; exact ⟨⟨htq, fun h => disjoint_left.mp hUu_disj_Uw (h ▸ hpU) htW, hUw_sub htW⟩, htW⟩
      rw [h1, h2, card_erase_of_mem hpU, card_erase_of_mem hqW, hUu_c, hUw_c]; exact ⟨rfl, rfl⟩
    · have h1 : Uu' = Uu.erase q := by
        ext t; simp only [Uu', R5, mem_inter, mem_erase]; constructor
        · rintro ⟨⟨htq, _, _⟩, htU⟩; exact ⟨htq, htU⟩
        · rintro ⟨htq, htU⟩; exact ⟨⟨htq, fun h => disjoint_left.mp hUu_disj_Uw htU (h ▸ hpW), hUu_sub htU⟩, htU⟩
      have h2 : Uw' = Uw.erase p := by
        ext t; simp only [Uw', R5, mem_inter, mem_erase]; constructor
        · rintro ⟨⟨_, htp, _⟩, htW⟩; exact ⟨htp, htW⟩
        · rintro ⟨htp, htW⟩; exact ⟨⟨fun h => disjoint_left.mp hUu_disj_Uw (h ▸ hqU) htW, htp, hUw_sub htW⟩, htW⟩
      rw [h1, h2, card_erase_of_mem hqU, card_erase_of_mem hpW, hUu_c, hUw_c]; exact ⟨rfl, rfl⟩
    · exact absurd ⟨hpW, hqW⟩ hnot_ww
  -- Step 3: Pick a disjoint pair {a, b} ⊆ R5 avoiding any bad 2-subset A ⊆ B3 (|N_{R5}(A)| = 3)!
  -- First prove: AT MOST ONE 2-subset A ⊆ B3 has |N_{R5}(A)| = 3!
  have hatmost1_badA : ∀ A1 ⊆ B3, A1.card = 2 → (R5.filter fun t => ∃ c ∈ A1, Disjoint t (sOf c)).card = 3 →
      ∀ A2 ⊆ B3, A2.card = 2 → (R5.filter fun t => ∃ c ∈ A2, Disjoint t (sOf c)).card = 3 → A1 = A2 := by
    intro A1 hA1B3 hA1c hN1 A2 hA2B3 hA2c hN2
    by_contra hne
    have huni : A1 ∪ A2 = B3 := by
      have hlt : 2 < (A1 ∪ A2).card := by
        by_contra hle
        have h1eq : A1 = A1 ∪ A2 := eq_of_subset_of_card_le subset_union_left (by omega)
        have h2eq : A2 = A1 ∪ A2 := eq_of_subset_of_card_le subset_union_right (by omega)
        exact hne (h1eq.trans h2eq.symm)
      exact eq_of_subset_of_card_le (union_subset hA1B3 hA2B3) (by omega)
    have hci : (A1 ∩ A2).card = 1 := by
      have := card_union_add_card_inter A1 A2; rw [huni, hB3_c, hA1c, hA2c] at this; omega
    obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp hci
    have hc1A1 : c1 ∈ A1 := (mem_inter.mp (hc1_eq.symm ▸ mem_singleton_self c1)).1
    have hc1A2 : c1 ∈ A2 := (mem_inter.mp (hc1_eq.symm ▸ mem_singleton_self c1)).2
    let X1 := R5 \ (R5.filter fun t => ∃ c ∈ A1, Disjoint t (sOf c))
    let X2 := R5 \ (R5.filter fun t => ∃ c ∈ A2, Disjoint t (sOf c))
    have hX1c : X1.card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hR5_c, hN1]
    have hX2c : X2.card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hR5_c, hN2]
    have hX12_disj : Disjoint X1 X2 := disjoint_left.mpr fun t h1 h2 => by
      have htR5 := (mem_sdiff.mp h1).1
      obtain ⟨c, hcB3, hdj⟩ := (mem_filter.mp (show t ∈ R5.filter fun x => ∃ c ∈ B3, Disjoint x (sOf c) by rw [hNR5_B3]; exact htR5)).2
      rw [← huni] at hcB3
      rcases mem_union.mp hcB3 with hcA1 | hcA2
      · exact (mem_sdiff.mp h1).2 (mem_filter.mpr ⟨htR5, c, hcA1, hdj⟩)
      · exact (mem_sdiff.mp h2).2 (mem_filter.mpr ⟨htR5, c, hcA2, hdj⟩)
    have hsub_c1 : (R5.filter fun t => Disjoint t (sOf c1)) ⊆ R5 \ (X1 ∪ X2) := fun t ht =>
      mem_sdiff.mpr ⟨(mem_filter.mp ht).1, fun hu => by
        rcases mem_union.mp hu with h1 | h2
        · exact (mem_sdiff.mp h1).2 (mem_filter.mpr ⟨(mem_filter.mp ht).1, c1, hc1A1, (mem_filter.mp ht).2⟩)
        · exact (mem_sdiff.mp h2).2 (mem_filter.mpr ⟨(mem_filter.mp ht).1, c1, hc1A2, (mem_filter.mp ht).2⟩)⟩
    have hle1 := card_le_card hsub_c1
    rw [card_sdiff_of_subset (union_subset sdiff_subset sdiff_subset), card_union_of_disjoint hX12_disj, hR5_c, hX1c, hX2c] at hle1
    have := hNR5_ge2 c1 (hA1B3 hc1A1); omega
  have hex_ab : ∃ a ∈ R5, ∃ b ∈ R5, a ≠ b ∧ Disjoint a b ∧
      ∀ A ⊆ B3, A.card = 2 → 2 ≤ (((R5.erase a).erase b).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := by
    by_cases hbad : ∃ A0 ⊆ B3, A0.card = 2 ∧ (R5.filter fun t => ∃ c ∈ A0, Disjoint t (sOf c)).card = 3
    · obtain ⟨A0, hA0B3, hA0c, hNA0⟩ := hbad
      let X : Finset (Finset (Fin 13)) := R5 \ (R5.filter fun t => ∃ c ∈ A0, Disjoint t (sOf c))
      have hXc : X.card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hR5_c, hNA0]
      -- Find a ∈ X, b ∈ R5 with Disjoint a b!
      have hex_abX : ∃ a ∈ X, ∃ b ∈ R5, a ≠ b ∧ Disjoint a b := by
        by_cases hXw : (X ∩ Uw').Nonempty
        · obtain ⟨a, ha⟩ := hXw
          have haX := (mem_inter.mp ha).1; have haUw' := (mem_inter.mp ha).2
          have hhit := hUw_hit_Uu_le2 a (mem_inter.mp haUw').2 Uu' inter_subset_right
          have hsp := card_filter_add_card_filter_not (s := Uu') (fun b => Disjoint b a)
          obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (Uu'.filter fun b => Disjoint b a).card)
          have hbUu' := (mem_filter.mp hb).1; have hba := (mem_filter.mp hb).2
          have hab_ne : a ≠ b := fun h => disjoint_left.mp hUu_disj_Uw (mem_inter.mp hbUu').2 (h ▸ (mem_inter.mp haUw').2)
          exact ⟨a, haX, b, (mem_inter.mp hbUu').1, hab_ne, hba.symm⟩
        · -- X ⊆ Uu': pick any w1 ∈ Uw'; show w1 cannot hit both triples of X (else X ∪ {w1} ⊆ Hit3(insert c0 A0) contradicts hnocl3)!
          have hX_Uu' : X ⊆ Uu' := fun x hx => by
            have hxR5 := (mem_sdiff.mp hx).1
            rcases mem_union.mp (hUu_union_Uw.symm ▸ mem_of_mem_erase (mem_of_mem_erase hxR5)) with hU | hW
            · exact mem_inter.mpr ⟨hxR5, hU⟩
            · exact absurd ⟨x, mem_inter.mpr ⟨hx, mem_inter.mpr ⟨hxR5, hW⟩⟩⟩ hXw
          obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < Uw'.card)
          have hw1R5 := (mem_inter.mp hw1).1; have hw1Uw := (mem_inter.mp hw1).2
          by_cases hex : ∃ a ∈ X, Disjoint a w1
          · obtain ⟨a, haX, haw1⟩ := hex
            exact ⟨a, haX, w1, hw1R5, fun h => disjoint_left.mp hUu_disj_Uw (mem_inter.mp (hX_Uu' haX)).2 (h ▸ hw1Uw), haw1⟩
          · exfalso; push Not at hex
            obtain ⟨x1, x2, hx12, hX_eq⟩ := card_eq_two.mp hXc
            have hx1X : x1 ∈ X := hX_eq ▸ mem_insert_self x1 {x2}
            have hx2X : x2 ∈ X := hX_eq ▸ mem_insert_of_mem (mem_singleton_self x2)
            obtain ⟨y1, hy1x1, hy1w1⟩ := not_disjoint_iff.mp (hex x1 hx1X)
            obtain ⟨y2, hy2x2, hy2w1⟩ := not_disjoint_iff.mp (hex x2 hx2X)
            have hy1_ne_u : y1 ≠ u := fun h => disjoint_left.mp hUu_disj_Uw (mem_filter.mpr ⟨hUw_sub hw1Uw, h ▸ hy1w1⟩) hw1Uw
            have hy2_ne_u : y2 ≠ u := fun h => disjoint_left.mp hUu_disj_Uw (mem_filter.mpr ⟨hUw_sub hw1Uw, h ▸ hy2w1⟩) hw1Uw
            have hy12 : y1 ≠ y2 := fun h => by
              have hx1L := (mem_filter.mp (show x1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ (mem_erase.mp (hUu_sub (mem_inter.mp (hX_Uu' hx1X)).2)).2)).1
              have hx2L := (mem_filter.mp (show x2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ (mem_erase.mp (hUu_sub (mem_inter.mp (hX_Uu' hx2X)).2)).2)).1
              have hsub : ({u, y1} : Finset (Fin 13)) ⊆ x1 ∩ x2 :=
                insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp (hX_Uu' hx1X)).2).2, (mem_filter.mp (mem_inter.mp (hX_Uu' hx2X)).2).2⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1x1, h ▸ hy2x2⟩))
              have := (card_le_card hsub).trans (hlin x1 hx1L x2 hx2L hx12)
              rw [card_pair hy1_ne_u.symm] at this; omega
            have hX_hit_A0 : ∀ x ∈ X, ∀ d ∈ A0, ¬ Disjoint x (sOf d) := fun x hx d hd hdj =>
              (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, d, hd, hdj⟩)
            have hx_sub_A0 : ∀ x ∈ X, x.erase u ⊆ A0.biUnion fun d => (sOf d).erase v0 := fun x hx => by
              have hxUu := (mem_inter.mp (hX_Uu' hx)).2
              have hxT := (mem_erase.mp (hUu_sub hxUu)).2
              have hxL := (mem_filter.mp (show x ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hxT)).1
              have hxv0 := (mem_filter.mp (show x ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hxT)).2
              have hmap : ∀ d ∈ A0, ∃ z ∈ (x.erase u) ∩ (A0.biUnion fun d' => (sOf d').erase v0), z ∈ (sOf d).erase v0 := fun d hd => by
                obtain ⟨z, hzx, hzsd⟩ := not_disjoint_iff.mp (hX_hit_A0 x hx d hd)
                have hzv0 : z ≠ v0 := fun h => hxv0 (h ▸ hzx)
                have hzu : z ≠ u := fun h => disjoint_left.mp (hpw_all d c0 (mem_erase.mp (mem_erase.mp (hA0B3 hd)).2).1)
                  (mem_erase.mpr ⟨hzv0, hzsd⟩) (h ▸ (hsc0_eq.symm ▸ mem_insert_self u {w}))
                exact ⟨z, mem_inter.mpr ⟨mem_erase.mpr ⟨hzu, hzx⟩, mem_biUnion.mpr ⟨d, hd, mem_erase.mpr ⟨hzv0, hzsd⟩⟩⟩, mem_erase.mpr ⟨hzv0, hzsd⟩⟩
              have h1 := card_le_card_of_injOn (fun d => if h : d ∈ A0 then (hmap d h).choose else v0)
                (fun d hd => by have hd' := mem_coe.mp hd; dsimp only; rw [dif_pos hd']; exact mem_coe.mpr (hmap d hd').choose_spec.1)
                (fun d1 h1 d2 h2 heq => by
                  have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
                  dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
                  by_contra hne; exact disjoint_left.mp (hpw_all d1 d2 hne) (hmap d1 h1').choose_spec.2 (heq ▸ (hmap d2 h2').choose_spec.2))
              rw [hA0c] at h1
              exact (eq_of_subset_of_card_le inter_subset_left (by rw [card_erase_of_mem (mem_filter.mp hxUu).2, hcard3 x hxL]; exact h1)) ▸ inter_subset_right
            obtain ⟨d1, hd1A0, hy1d1⟩ := mem_biUnion.mp (hx_sub_A0 x1 hx1X (mem_erase.mpr ⟨hy1_ne_u, hy1x1⟩))
            obtain ⟨d2, hd2A0, hy2d2⟩ := mem_biUnion.mp (hx_sub_A0 x2 hx2X (mem_erase.mpr ⟨hy2_ne_u, hy2x2⟩))
            have hw1T := (mem_erase.mp (hUw_sub hw1Uw)).2
            have hw1L := (mem_filter.mp (show w1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hw1T)).1
            have hw1v0 := (mem_filter.mp (show w1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hw1T)).2
            have hd12 : d1 ≠ d2 := fun h => by
              have hsub : ({y1, y2} : Finset (Fin 13)) ⊆ w1 ∩ sOf d1 :=
                insert_subset (mem_inter.mpr ⟨hy1w1, (mem_erase.mp hy1d1).2⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy2w1, (mem_erase.mp (h ▸ hy2d2)).2⟩))
              have := (card_le_card hsub).trans (hlin w1 hw1L (sOf d1) (hsOf_mem d1) (fun he => hw1v0 (he ▸ hsOf_v0 d1)))
              rw [card_pair hy12] at this; omega
            have hA0_eq : A0 = {d1, d2} := (eq_of_subset_of_card_le (insert_subset hd1A0 (singleton_subset_iff.mpr hd2A0)) (by rw [card_pair hd12, hA0c])).symm
            have hc0A0 : c0 ∉ A0 := fun h => (mem_erase.mp (mem_erase.mp (hA0B3 h)).2).1 rfl
            have hC3c : (insert c0 A0).card = 3 := by rw [card_insert_of_notMem hc0A0, hA0c]
            have hsub3 : insert w1 X ⊆ T.filter fun t => ∀ c ∈ insert c0 A0, ¬ Disjoint t (sOf c) := fun t ht => by
              rcases mem_insert.mp ht with htw1 | htX
              · rw [htw1]; refine mem_filter.mpr ⟨hw1T, fun c hc => ?_⟩
                rcases mem_insert.mp hc with hcc0 | hcA0
                · rw [hcc0]; exact hT7_hit w1 (hUw_sub hw1Uw)
                · rw [hA0_eq] at hcA0; rcases mem_insert.mp hcA0 with hcd1 | h
                  · rw [hcd1]; exact not_disjoint_iff.mpr ⟨y1, hy1w1, (mem_erase.mp hy1d1).2⟩
                  · rw [mem_singleton.mp h]; exact not_disjoint_iff.mpr ⟨y2, hy2w1, (mem_erase.mp hy2d2).2⟩
              · refine mem_filter.mpr ⟨(mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp htX).1))).2, fun c hc => ?_⟩
                rcases mem_insert.mp hc with rfl | hcA0
                · exact hT7_hit t (mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp htX).1))
                · exact hX_hit_A0 t htX c hcA0
            have hw1_nX : w1 ∉ X := fun h => disjoint_left.mp hUu_disj_Uw (mem_inter.mp (hX_Uu' h)).2 hw1Uw
            have hle2 := hnocl3 (insert c0 A0) hC3c
            have hge3' := card_le_card hsub3; rw [card_insert_of_notMem hw1_nX, hXc] at hge3'; omega
      obtain ⟨a, haX, b, hbR5, hab_ne, hab⟩ := hex_abX
      refine ⟨a, (mem_sdiff.mp haX).1, b, hbR5, hab_ne, hab, fun A hAB3 hAc => ?_⟩
      by_cases hAA0 : A = A0
      · subst hAA0
        have hsub : (R5.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆
            (((R5.erase a).erase b).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {b} := fun t ht => by
          by_cases htb : t = b
          · exact mem_union_right _ (htb ▸ mem_singleton_self b)
          · have hta : t ≠ a := fun h => (mem_sdiff.mp haX).2 (h ▸ ht)
            exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨htb, mem_erase.mpr ⟨hta, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
        have := (card_le_card hsub).trans (card_union_le _ _); rw [card_singleton] at this; omega
      · have hge4 : 4 ≤ (R5.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := by
          have h3 := hNR5_A2 A hAB3 hAc
          by_contra hlt4; exact hAA0 (hatmost1_badA A hAB3 hAc (by omega) A0 hA0B3 hA0c hNA0)
        have hsub : (R5.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆
            (((R5.erase a).erase b).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {a, b} := fun t ht => by
          by_cases h12 : t = a ∨ t = b
          · rcases h12 with rfl | rfl <;> simp
          · push Not at h12
            exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
        have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hab_ne] at this; omega
    · -- No bad A0: every 2-subset A ⊆ B3 has |N_{R5}(A)| ≥ 4; pick ANY w1 ∈ Uw' and disjoint b ∈ Uu'!
      push Not at hbad
      obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < Uw'.card)
      have hw1R5 := (mem_inter.mp hw1).1; have hw1Uw := (mem_inter.mp hw1).2
      have hhit := hUw_hit_Uu_le2 w1 hw1Uw Uu' inter_subset_right
      have hsp := card_filter_add_card_filter_not (s := Uu') (fun b => Disjoint b w1)
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (Uu'.filter fun b => Disjoint b w1).card)
      have hbUu' := (mem_filter.mp hb).1; have hbw1 := (mem_filter.mp hb).2
      have hab_ne : w1 ≠ b := fun h => disjoint_left.mp hUu_disj_Uw (mem_inter.mp hbUu').2 (h ▸ hw1Uw)
      refine ⟨w1, hw1R5, b, (mem_inter.mp hbUu').1, hab_ne, hbw1.symm, fun A hAB3 hAc => ?_⟩
      have hge4 : 4 ≤ (R5.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := by
        have h3 := hNR5_A2 A hAB3 hAc; have hne3 := hbad A hAB3 hAc; omega
      have hsub : (R5.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆
          (((R5.erase w1).erase b).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {w1, b} := fun t ht => by
        by_cases h12 : t = w1 ∨ t = b
        · rcases h12 with rfl | rfl <;> simp
        · push Not at h12
          exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
      have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hab_ne] at this; omega
  obtain ⟨a, haR5, b, hbR5, hab_ne, hab, hR3_A2⟩ := hex_ab
  let R3 : Finset (Finset (Fin 13)) := (R5.erase a).erase b
  have hR3_c : R3.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hab_ne.symm, hbR5⟩), card_erase_of_mem haR5, hR5_c]
  have haT7 : a ∈ T7 := mem_of_mem_erase (mem_of_mem_erase haR5)
  have hbT7 : b ∈ T7 := mem_of_mem_erase (mem_of_mem_erase hbR5)
  have haT : a ∈ T := (mem_erase.mp haT7).2
  have hbT : b ∈ T := (mem_erase.mp hbT7).2
  have ha_npq : a ≠ p ∧ a ≠ q := ⟨(mem_erase.mp (mem_erase.mp haR5).2).1, (mem_erase.mp haR5).1⟩
  have hb_npq : b ≠ p ∧ b ≠ q := ⟨(mem_erase.mp (mem_erase.mp hbR5).2).1, (mem_erase.mp hbR5).1⟩
  have ht0_np : t0 ≠ p := (mem_erase.mp hpT7).1.symm
  have ht0_nq : t0 ≠ q := (mem_erase.mp hqT7).1.symm
  have ht0_na : t0 ≠ a := (mem_erase.mp haT7).1.symm
  have ht0_nb : t0 ≠ b := (mem_erase.mp hbT7).1.symm
  have hR3_B3 : R3.filter (fun t => ∃ c ∈ B3, Disjoint t (sOf c)) = R3 := by
    ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro ht
    exact (mem_filter.mp (show t ∈ R5.filter fun x => ∃ c ∈ B3, Disjoint x (sOf c) by rw [hNR5_B3]; exact mem_of_mem_erase (mem_of_mem_erase ht))).2
  let R4_full : Finset (Finset (Fin 13)) := (((T.erase p).erase q).erase a).erase b
  have hR3_sub_R4 : R3 ⊆ R4_full := fun t ht =>
    mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp ht).2).1,
      mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).1,
        mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).2).1,
          (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).2).2).2⟩⟩⟩⟩
  have ht0_R4 : t0 ∈ R4_full :=
    mem_erase.mpr ⟨ht0_nb, mem_erase.mpr ⟨ht0_na, mem_erase.mpr ⟨ht0_nq, mem_erase.mpr ⟨ht0_np, ht0T⟩⟩⟩⟩
  have ht0_nR3 : t0 ∉ R3 := fun h => (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h))))).1 rfl
  -- Step 4: Case split on whether all c ∈ B3 have N_{R3}(c).Nonempty!
  by_cases h1 : ∀ c ∈ B3, 1 ≤ (R3.filter fun t => Disjoint t (sOf c)).card
  · -- Type 2!
    obtain ⟨g0, hg0_mem, hg0_inj⟩ := exists_matching_of_hall sOf B3 R3 (fun A hAB3 => by
      by_cases h0 : A.card = 0
      · omega
      · by_cases ha1 : A.card = 1
        · obtain ⟨c, rfl⟩ := card_eq_one.mp ha1
          simpa using h1 c (hAB3 (mem_singleton_self c))
        · by_cases ha2 : A.card = 2
          · rw [ha2]; exact hR3_A2 A hAB3 ha2
          · have hA_eq : A = B3 := eq_of_subset_of_card_le hAB3 (by have := card_le_card hAB3; omega)
            rw [hA_eq, hR3_B3, hR3_c, hB3_c])
    let g : Fin 5 → (Finset (Fin 13)) := fun c => if c = c0 then t0 else g0 c
    have hg_mem : ∀ c ∈ univ.erase r, g c ∈ R4_full ∧ Disjoint (g c) (sOf c) := fun c hc => by
      dsimp only [g]; split_ifs with hcc0
      · subst hcc0; exact ⟨ht0_R4, ht0_c0⟩
      · have hcB3 : c ∈ B3 := mem_erase.mpr ⟨(mem_erase.mp hc).1, mem_erase.mpr ⟨hcc0, mem_univ c⟩⟩
        exact ⟨hR3_sub_R4 (hg0_mem c hcB3).1, (hg0_mem c hcB3).2⟩
    have hg_inj : Set.InjOn g ((univ.erase r : Finset (Fin 5)) : Set (Fin 5)) := fun c1 h1' c2 h2' heq => by
      have h1m := mem_coe.mp h1'; have h2m := mem_coe.mp h2'
      dsimp only [g] at heq; split_ifs at heq with hc1 hc2 hc2
      · exact hc1.trans hc2.symm
      · exfalso; exact ht0_nR3 (heq ▸ (hg0_mem c2 (mem_erase.mpr ⟨(mem_erase.mp h2m).1, mem_erase.mpr ⟨hc2, mem_univ c2⟩⟩)).1)
      · exfalso; exact ht0_nR3 (heq.symm ▸ (hg0_mem c1 (mem_erase.mpr ⟨(mem_erase.mp h1m).1, mem_erase.mpr ⟨hc1, mem_univ c1⟩⟩)).1)
      · exact hg0_inj (mem_coe.mpr (mem_erase.mpr ⟨(mem_erase.mp h1m).1, mem_erase.mpr ⟨hc1, mem_univ c1⟩⟩))
          (mem_coe.mpr (mem_erase.mpr ⟨(mem_erase.mp h2m).1, mem_erase.mpr ⟨hc2, mem_univ c2⟩⟩)) heq
    exact build_T2_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      r p q a b hpT hqT haT hbT hpq hab hpq_ne hab_ne ha_npq hb_npq hp_r hq_r g hg_mem hg_inj
  · -- Some c1 ∈ B3 has N_{R3}(c1) = ∅ => N_{R5}(c1) = {a, b} => Type 3!
    push Not at h1; obtain ⟨c1, hc1B3, hc1_zero⟩ := h1
    have hc1r : c1 ≠ r := (mem_erase.mp hc1B3).1
    have hc1c0 : c1 ≠ c0 := (mem_erase.mp (mem_erase.mp hc1B3).2).1
    have hsub_ab : (R5.filter fun t => Disjoint t (sOf c1)) ⊆ {a, b} := fun t ht => by
      by_contra hnab
      have hna : t ≠ a := fun h => hnab (by rw [h]; exact mem_insert_self a {b})
      have hnb : t ≠ b := fun h => hnab (by rw [h]; exact mem_insert_of_mem (mem_singleton_self b))
      have htR3 : t ∈ R3.filter fun x => Disjoint x (sOf c1) :=
        mem_filter.mpr ⟨mem_erase.mpr ⟨hnb, mem_erase.mpr ⟨hna, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩
      have := card_pos.mpr ⟨t, htR3⟩; omega
    have heq_ab : R5.filter (fun t => Disjoint t (sOf c1)) = {a, b} :=
      eq_of_subset_of_card_le hsub_ab (by rw [card_pair hab_ne]; exact hNR5_ge2 c1 hc1B3)
    have ha_c1 : Disjoint a (sOf c1) :=
      (mem_filter.mp (show a ∈ R5.filter fun t => Disjoint t (sOf c1) by rw [heq_ab]; exact mem_insert_self a {b})).2
    have hb_c1 : Disjoint b (sOf c1) :=
      (mem_filter.mp (show b ∈ R5.filter fun t => Disjoint t (sOf c1) by rw [heq_ab]; exact mem_insert_of_mem (mem_singleton_self b))).2
    let B2 : Finset (Fin 5) := B3.erase c1
    obtain ⟨g0, hg0_mem, hg0_inj⟩ := exists_matching_of_hall sOf B2 R3 (fun A hAB2 => by
      by_cases h0 : A.card = 0
      · omega
      · have hAB3 : A ⊆ B3 := hAB2.trans (erase_subset _ _)
        have hc1A : c1 ∉ A := fun h => (mem_erase.mp (hAB2 h)).1 rfl
        have heq_c1 : (R3.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) =
            R3.filter fun t => ∃ c ∈ insert c1 A, Disjoint t (sOf c) := by
          ext t; simp only [mem_filter, mem_insert]; constructor
          · rintro ⟨htR3, c, hcA, hdj⟩; exact ⟨htR3, c, Or.inr hcA, hdj⟩
          · rintro ⟨htR3, c, hc_eq | hcA, hdj⟩
            · have ht_f : t ∈ R3.filter fun x => Disjoint x (sOf c1) := mem_filter.mpr ⟨htR3, hc_eq ▸ hdj⟩
              have := card_pos.mpr ⟨t, ht_f⟩; omega
            · exact ⟨htR3, c, hcA, hdj⟩
        rw [heq_c1]
        by_cases ha1 : A.card = 1
        · have h2 : 2 ≤ (R3.filter fun t => ∃ c ∈ insert c1 A, Disjoint t (sOf c)).card :=
            hR3_A2 (insert c1 A) (insert_subset hc1B3 hAB3) (by rw [card_insert_of_notMem hc1A, ha1])
          omega
        · have hA_eq : insert c1 A = B3 := eq_of_subset_of_card_le (insert_subset hc1B3 hAB3) (by
            have hle := card_le_card hAB2; rw [card_erase_of_mem hc1B3, hB3_c] at hle
            rw [card_insert_of_notMem hc1A]; omega)
          rw [hA_eq, hR3_B3, hR3_c]; have := card_le_card hAB2; rw [card_erase_of_mem hc1B3, hB3_c] at this; omega)
    have hmemB2 : ∀ c ∈ (univ.erase r).erase c1, c ≠ c0 → c ∈ B2 := fun c hc hcc0 =>
      mem_erase.mpr ⟨(mem_erase.mp hc).1, mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hc).2).1, mem_erase.mpr ⟨hcc0, mem_univ c⟩⟩⟩
    let g : Fin 5 → (Finset (Fin 13)) := fun c => if c = c0 then t0 else g0 c
    have hg_mem : ∀ c ∈ (univ.erase r).erase c1, g c ∈ R4_full ∧ Disjoint (g c) (sOf c) := fun c hc => by
      dsimp only [g]; split_ifs with hcc0
      · rw [hcc0]; exact ⟨ht0_R4, ht0_c0⟩
      · exact ⟨hR3_sub_R4 (hg0_mem c (hmemB2 c hc hcc0)).1, (hg0_mem c (hmemB2 c hc hcc0)).2⟩
    have hg_inj : Set.InjOn g (((univ.erase r).erase c1 : Finset (Fin 5)) : Set (Fin 5)) := fun c_a h1' c_b h2' heq => by
      have h1m := mem_coe.mp h1'; have h2m := mem_coe.mp h2'
      dsimp only [g] at heq; split_ifs at heq with hca hcb hcb
      · exact hca.trans hcb.symm
      · exfalso; exact ht0_nR3 (heq ▸ (hg0_mem c_b (hmemB2 c_b h2m hcb)).1)
      · exfalso; exact ht0_nR3 (heq.symm ▸ (hg0_mem c_a (hmemB2 c_a h1m hca)).1)
      · exact hg0_inj (mem_coe.mpr (hmemB2 c_a h1m hca)) (mem_coe.mpr (hmemB2 c_b h2m hcb)) heq
    exact build_T3_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      r c1 hc1r.symm p q a b hpT hqT haT hbT hpq hab hpq_ne hab_ne ha_npq hb_npq hp_r hq_r ha_c1 hb_c1 g hg_mem hg_inj

theorem solution_aux : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro L3 hcard3 hlin hL13 hnoK7 hno3s hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hcases
  have hT_def : T = L3.filter fun b => v0 ∉ b := rfl
  have hT8 : T.card = 8 := by
    have hsp := card_filter_add_card_filter_not (s := L3) (fun b => v0 ∈ b)
    change (L3.filter fun b => v0 ∈ b).card + T.card = L3.card at hsp
    rw [hStar_eq, card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin, hL13] at hsp; omega
  by_cases hcl3 : ∃ C0 : Finset (Fin 5), C0.card = 3 ∧ (T.filter fun t => ∀ c ∈ C0, ¬ Disjoint t (sOf c)).card = 3
  · obtain ⟨C0, hC0, hK0⟩ := hcl3
    exact exists_T2_or_T3_of_3clone L3 hcard3 hlin hnoK7 hno3s hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8 C0 hC0 _ rfl hK0
  · push Not at hcl3
    have hnocl3 : ∀ C : Finset (Fin 5), C.card = 3 → (T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)).card ≤ 2 := fun C hC3 => by
      have hle3 := star5_hit3_le3 L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C hC3
      have hne3 := hcl3 C hC3; omega
    rcases hcases with ⟨C0, hC0, hK0⟩ | ⟨c0, hc0_1⟩ | ⟨c0, hc0_2, p, hp, q, hq, hpq_ne, hpq⟩
    · exact absurd hK0 (hcl3 C0 hC0)
    · obtain ⟨t0, hDc0⟩ := card_eq_one.mp hc0_1
      have ht0T : t0 ∈ T := (mem_filter.mp (show t0 ∈ T.filter fun t => Disjoint t (sOf c0) by rw [hDc0]; exact mem_singleton_self t0)).1
      exact exists_T2_or_T3_of_d1 L3 hcard3 hlin hL13 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8 hnocl3 c0 t0 ht0T hDc0
    · by_cases hd1 : ∃ c1 : Fin 5, (T.filter fun t => Disjoint t (sOf c1)).card = 1
      · obtain ⟨c1, hc1_1⟩ := hd1
        obtain ⟨t0, hDc1⟩ := card_eq_one.mp hc1_1
        have ht0T : t0 ∈ T := (mem_filter.mp (show t0 ∈ T.filter fun t => Disjoint t (sOf c1) by rw [hDc1]; exact mem_singleton_self t0)).1
        exact exists_T2_or_T3_of_d1 L3 hcard3 hlin hL13 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8 hnocl3 c1 t0 ht0T hDc1
      · have hDc0 : T.filter (fun t => Disjoint t (sOf c0)) = {p, q} :=
          (eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq)) (by rw [card_pair hpq_ne, hc0_2])).symm
        exact exists_T2_or_T3_of_d2_disj L3 hcard3 hlin hL13 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8 hnocl3
          c0 p q (mem_filter.mp hp).1 (mem_filter.mp hq).1 hpq_ne hpq hDc0

end E19Leaf2H1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := E19Leaf2H1.solution_aux
