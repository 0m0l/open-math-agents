import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace E19Leaf2H2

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

/-! ## Part A Case 4 (`no 3-clone`, `∀ c, |D(c)| ≥ 2`, no `|D(c)| = 2` disjoint)
    and top-level `exists_star5_T2_or_T3_of_alpha3`. -/

/-- Helper: pairwise disjointness of `(sOf c).erase v0`. -/
lemma star5_erase_v0_disj (L3 : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (c1 c2 : Fin 5) (hne : c1 ≠ c2) :
    Disjoint ((sOf c1).erase v0) ((sOf c2).erase v0) :=
  disjoint_left.mpr fun x h1 h2 => by
    have hsub : ({v0, x} : Finset (Fin 13)) ⊆ sOf c1 ∩ sOf c2 :=
      insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
    have := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => hne (hsOf_inj h)))
    rw [card_pair (mem_erase.mp h1).1.symm] at this; omega

/-- Helper: any 2-set `S2` avoiding `x` hits at most 2 triples of a star `St ⊆ T` at `x`. -/
lemma star5_hit_star_le2 (L3 : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (x : Fin 13) (St : Finset (Finset (Fin 13))) (hStT : St ⊆ T) (hxSt : ∀ t ∈ St, x ∈ t)
    (S2 : Finset (Fin 13)) (hS2c : S2.card ≤ 2) (hxS2 : x ∉ S2) :
    (St.filter fun t => ¬ Disjoint t S2).card ≤ 2 := by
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
    have ht1L := (mem_filter.mp (show t1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hStT (mem_filter.mp h1').1)).1
    have ht2L := (mem_filter.mp (show t2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hStT (mem_filter.mp h2').1)).1
    have := (card_le_card hsub).trans (hlin t1 ht1L t2 ht2L hne)
    rw [card_pair hyne.symm] at this; omega
  have hle : (St.filter fun t => ¬ Disjoint t S2).card ≤ S2.card :=
    card_le_card_of_injOn (fun t => if h : t ∈ St.filter (fun t => ¬ Disjoint t S2) then (hmap t h).choose else x)
      (fun t ht => by
        have ht' := mem_coe.mp ht; dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hmap t ht').choose_spec.1) hinj
  exact hle.trans hS2c

/-- Case 4 `|L| = 1`: `N_{Rem6}(c1) = {l1}` and `U = Rem6.erase l1` (size 5) satisfies
    `∀ c ∈ B3, 2 ≤ |N_U(c)|`, `∀ A ⊆ B3, |A|=2 → 3 ≤ |N_U(A)|`, `N_U(B3) = U`. -/
lemma case4_tight_L1 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (hnocl3 : ∀ C : Finset (Fin 5), C.card = 3 → (T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)).card ≤ 2)
    (r : Fin 5) (p q : (Finset (Fin 13))) (hpT : p ∈ T) (hqT : q ∈ T) (hpq_ne : p ≠ q) (hpq : Disjoint p q)
    (hp_r : Disjoint p (sOf r)) (hq_r : Disjoint q (sOf r))
    (c1 : Fin 5) (hc1B4 : c1 ∈ univ.erase r)
    (l1 : (Finset (Fin 13))) (hl1R : l1 ∈ (T.erase p).erase q)
    (hNc1 : ((T.erase p).erase q).filter (fun t => Disjoint t (sOf c1)) = {l1})
    (hNU_ge2 : ∀ c ∈ (univ.erase r).erase c1, 2 ≤ (((((T.erase p).erase q).erase l1)).filter fun t => Disjoint t (sOf c)).card)
    (hNU_A2 : ∀ A ⊆ (univ.erase r).erase c1, A.card = 2 →
      3 ≤ (((((T.erase p).erase q).erase l1)).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card)
    (hNU_B3 : (((((T.erase p).erase q).erase l1)).filter fun t => ∃ c ∈ (univ.erase r).erase c1, Disjoint t (sOf c)) =
      (((T.erase p).erase q).erase l1)) :
    HasStar5T2OrT3 L3 v0 sOf := by
  let Rem6 : Finset (Finset (Fin 13)) := (T.erase p).erase q
  let U : Finset (Finset (Fin 13)) := Rem6.erase l1
  let B4 : Finset (Fin 5) := univ.erase r
  let B3 : Finset (Fin 5) := B4.erase c1
  change ∀ c ∈ B3, 2 ≤ (U.filter fun t => Disjoint t (sOf c)).card at hNU_ge2
  change ∀ A ⊆ B3, A.card = 2 → 3 ≤ (U.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card at hNU_A2
  change (U.filter fun t => ∃ c ∈ B3, Disjoint t (sOf c)) = U at hNU_B3
  have hRem6_c : Rem6.card = 6 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hpq_ne.symm, hqT⟩), card_erase_of_mem hpT, hT8]
  have hU_c : U.card = 5 := by rw [card_erase_of_mem hl1R, hRem6_c]
  have hB3_c : B3.card = 3 := by rw [card_erase_of_mem hc1B4, card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]
  have hU_sub_T : U ⊆ T := fun t ht => mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase ht))
  have hl1_c1 : Disjoint l1 (sOf c1) :=
    (mem_filter.mp (show l1 ∈ Rem6.filter fun t => Disjoint t (sOf c1) by rw [hNc1]; exact mem_singleton_self l1)).2
  have hU_hit : ∀ t ∈ U, ¬ Disjoint t (sOf c1) := fun t ht hdj => by
    have hmem : t ∈ ({l1} : Finset (Finset (Fin 13))) := hNc1 ▸ mem_filter.mpr ⟨(mem_erase.mp ht).2, hdj⟩
    exact (mem_erase.mp ht).1 (mem_singleton.mp hmem)
  have hpw_all := star5_erase_v0_disj L3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj
  -- Partition U = Uu ∪ Uw along (sOf c1).erase v0 = {u, w}, oriented so |Uu| ≥ 3, |Uw| ≥ 1!
  have hsc1_c : ((sOf c1).erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 c1), hcard3 _ (hsOf_mem c1)]
  obtain ⟨u0, w0, huw0, hsc1_eq0⟩ := card_eq_two.mp hsc1_c
  have hstar_le4 : ∀ x ∈ (sOf c1).erase v0, (U.filter fun t => x ∈ t).card ≤ 4 := fun x hx => by
    have hdisj : Disjoint (U.filter fun t => x ∈ t) {sOf c1} := disjoint_left.mpr fun t ht h0 => by
      have htT := hU_sub_T (mem_filter.mp ht).1
      rw [mem_singleton.mp h0] at htT
      exact (mem_filter.mp (show sOf c1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2 (hsOf_v0 c1)
    have hsub : (U.filter fun t => x ∈ t) ∪ {sOf c1} ⊆ L3.filter fun b => x ∈ b := fun t ht => by
      rcases mem_union.mp ht with ht | ht
      · exact mem_filter.mpr ⟨(mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_sub_T (mem_filter.mp ht).1)).1, (mem_filter.mp ht).2⟩
      · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨hsOf_mem c1, (mem_erase.mp hx).2⟩
    have := (card_union_of_disjoint hdisj).symm ▸ (card_le_card hsub).trans (hd5 x)
    rw [card_singleton] at this; omega
  have hpart_0 : ∀ t ∈ U, (u0 ∈ t ∧ w0 ∉ t) ∨ (w0 ∈ t ∧ u0 ∉ t) := fun t ht => by
    have htT := hU_sub_T ht
    have htL := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1
    have htv0 := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2
    have hnotboth : ¬ (u0 ∈ t ∧ w0 ∈ t) := fun ⟨hu, hw⟩ => by
      have hsub : ({u0, w0} : Finset (Fin 13)) ⊆ t ∩ sOf c1 :=
        insert_subset (mem_inter.mpr ⟨hu, (mem_erase.mp (hsc1_eq0.symm ▸ mem_insert_self u0 {w0})).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw, (mem_erase.mp (hsc1_eq0.symm ▸ mem_insert_of_mem (mem_singleton_self w0))).2⟩))
      have := (card_le_card hsub).trans (hlin t htL (sOf c1) (hsOf_mem c1) (fun h => htv0 (h ▸ hsOf_v0 c1)))
      rw [card_pair huw0] at this; omega
    obtain ⟨x, hxt, hxsc⟩ := not_disjoint_iff.mp (hU_hit t ht)
    have hxv0 : x ≠ v0 := fun h => htv0 (h ▸ hxt)
    have hx2 : x ∈ ({u0, w0} : Finset (Fin 13)) := hsc1_eq0 ▸ mem_erase.mpr ⟨hxv0, hxsc⟩
    rcases mem_insert.mp hx2 with hxu | hxw
    · exact Or.inl ⟨hxu ▸ hxt, fun hw => hnotboth ⟨hxu ▸ hxt, hw⟩⟩
    · rw [mem_singleton.mp hxw] at hxt; exact Or.inr ⟨hxt, fun hu => hnotboth ⟨hu, hxt⟩⟩
  have hsum_0 : (U.filter fun t => u0 ∈ t).card + (U.filter fun t => w0 ∈ t).card = 5 := by
    have hdisj : Disjoint (U.filter fun t => u0 ∈ t) (U.filter fun t => w0 ∈ t) :=
      disjoint_left.mpr fun t h1 h2 => by
        rcases hpart_0 t (mem_filter.mp h1).1 with ⟨_, hnw⟩ | ⟨_, hnu⟩
        · exact hnw (mem_filter.mp h2).2
        · exact hnu (mem_filter.mp h1).2
    have hunion : (U.filter fun t => u0 ∈ t) ∪ (U.filter fun t => w0 ∈ t) = U := by
      ext t; simp only [mem_union, mem_filter]; constructor
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
      · intro ht; rcases hpart_0 t ht with ⟨hu, _⟩ | ⟨hw, _⟩
        · exact Or.inl ⟨ht, hu⟩
        · exact Or.inr ⟨ht, hw⟩
    rw [← card_union_of_disjoint hdisj, hunion, hU_c]
  have hu0_le4 := hstar_le4 u0 (hsc1_eq0.symm ▸ mem_insert_self u0 {w0})
  have hw0_le4 := hstar_le4 w0 (hsc1_eq0.symm ▸ mem_insert_of_mem (mem_singleton_self w0))
  have hex_uw : ∃ u w : Fin 13, u ≠ w ∧ (sOf c1).erase v0 = {u, w} ∧
      3 ≤ (U.filter fun t => u ∈ t).card ∧ 1 ≤ (U.filter fun t => w ∈ t).card := by
    by_cases h3 : 3 ≤ (U.filter fun t => u0 ∈ t).card
    · exact ⟨u0, w0, huw0, hsc1_eq0, h3, by omega⟩
    · exact ⟨w0, u0, huw0.symm, by rw [hsc1_eq0, pair_comm], by omega, by omega⟩
  obtain ⟨u, w, huw, hsc1_eq, hUu_ge3, hUw_ge1⟩ := hex_uw
  let Uu : Finset (Finset (Fin 13)) := U.filter fun t => u ∈ t
  let Uw : Finset (Finset (Fin 13)) := U.filter fun t => w ∈ t
  change 3 ≤ Uu.card at hUu_ge3; change 1 ≤ Uw.card at hUw_ge1
  have hUu_sub : Uu ⊆ U := filter_subset _ _
  have hUw_sub : Uw ⊆ U := filter_subset _ _
  have hUu_disj_Uw : Disjoint Uu Uw := disjoint_left.mpr fun t h1 h2 => by
    have htT := hU_sub_T (mem_filter.mp h1).1
    have htL := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1
    have htv0 := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2
    have hsub : ({u, w} : Finset (Fin 13)) ⊆ t ∩ sOf c1 :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_erase.mp (hsc1_eq.symm ▸ mem_insert_self u {w})).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, (mem_erase.mp (hsc1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self w))).2⟩))
    have := (card_le_card hsub).trans (hlin t htL (sOf c1) (hsOf_mem c1) (fun h => htv0 (h ▸ hsOf_v0 c1)))
    rw [card_pair huw] at this; omega
  have hUu_union_Uw : Uu ∪ Uw = U := by
    ext t; simp only [Uu, Uw, mem_union, mem_filter]; constructor
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    · intro ht
      have htT := hU_sub_T ht
      have htv0 := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2
      obtain ⟨x, hxt, hxsc⟩ := not_disjoint_iff.mp (hU_hit t ht)
      have hx2 : x ∈ ({u, w} : Finset (Fin 13)) := hsc1_eq ▸ mem_erase.mpr ⟨fun h => htv0 (h ▸ hxt), hxsc⟩
      rcases mem_insert.mp hx2 with hxu | hxw
      · exact Or.inl ⟨ht, hxu ▸ hxt⟩
      · exact Or.inr ⟨ht, (mem_singleton.mp hxw) ▸ hxt⟩
  have hUw_hit_Uu_le2 : ∀ t ∈ Uw, (Uu.filter fun a => ¬ Disjoint a t).card ≤ 2 := fun t ht => by
    have htT := hU_sub_T (hUw_sub ht)
    have htL := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1
    have hwt : w ∈ t := (mem_filter.mp ht).2
    have hut : u ∉ t := fun hu => disjoint_left.mp hUu_disj_Uw (mem_filter.mpr ⟨hUw_sub ht, hu⟩) ht
    have hhit := star5_hit_star_le2 L3 hlin v0 T hT_def u Uu (hUu_sub.trans hU_sub_T) (fun a ha => (mem_filter.mp ha).2)
      (t.erase w) (by rw [card_erase_of_mem hwt, hcard3 t htL]) (fun h => hut (mem_erase.mp h).2)
    have hEq : (Uu.filter fun a => ¬ Disjoint a t) = Uu.filter fun a => ¬ Disjoint a (t.erase w) := by
      ext a; simp only [mem_filter, and_congr_right_iff]; intro ha
      have haw : w ∉ a := fun hw => disjoint_left.mp hUu_disj_Uw ha (mem_filter.mpr ⟨hUu_sub ha, hw⟩)
      constructor <;> (intro h hdj; apply h; refine disjoint_left.mpr fun x hxa hxt => ?_)
      · exact disjoint_left.mp hdj hxa (mem_erase.mpr ⟨fun he => haw (he ▸ hxa), hxt⟩)
      · exact disjoint_left.mp hdj hxa (mem_erase.mp hxt).2
    rw [hEq]; exact hhit
  -- At most one bad 2-subset A ⊆ B3 with |N_U(A)| = 3!
  have hatmost1_badA : ∀ A1 ⊆ B3, A1.card = 2 → (U.filter fun t => ∃ c ∈ A1, Disjoint t (sOf c)).card = 3 →
      ∀ A2 ⊆ B3, A2.card = 2 → (U.filter fun t => ∃ c ∈ A2, Disjoint t (sOf c)).card = 3 → A1 = A2 := by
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
    obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hci
    have hc0A1 : c0 ∈ A1 := (mem_inter.mp (hc0_eq.symm ▸ mem_singleton_self c0)).1
    have hc0A2 : c0 ∈ A2 := (mem_inter.mp (hc0_eq.symm ▸ mem_singleton_self c0)).2
    let X1 := U \ (U.filter fun t => ∃ c ∈ A1, Disjoint t (sOf c))
    let X2 := U \ (U.filter fun t => ∃ c ∈ A2, Disjoint t (sOf c))
    have hX1c : X1.card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hU_c, hN1]
    have hX2c : X2.card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hU_c, hN2]
    have hX12_disj : Disjoint X1 X2 := disjoint_left.mpr fun t h1 h2 => by
      have htU := (mem_sdiff.mp h1).1
      obtain ⟨c, hcB3, hdj⟩ := (mem_filter.mp (show t ∈ U.filter fun x => ∃ c ∈ B3, Disjoint x (sOf c) by rw [hNU_B3]; exact htU)).2
      rw [← huni] at hcB3
      rcases mem_union.mp hcB3 with hcA1 | hcA2
      · exact (mem_sdiff.mp h1).2 (mem_filter.mpr ⟨htU, c, hcA1, hdj⟩)
      · exact (mem_sdiff.mp h2).2 (mem_filter.mpr ⟨htU, c, hcA2, hdj⟩)
    have hsub_c0 : (U.filter fun t => Disjoint t (sOf c0)) ⊆ U \ (X1 ∪ X2) := fun t ht =>
      mem_sdiff.mpr ⟨(mem_filter.mp ht).1, fun hu => by
        rcases mem_union.mp hu with h1 | h2
        · exact (mem_sdiff.mp h1).2 (mem_filter.mpr ⟨(mem_filter.mp ht).1, c0, hc0A1, (mem_filter.mp ht).2⟩)
        · exact (mem_sdiff.mp h2).2 (mem_filter.mpr ⟨(mem_filter.mp ht).1, c0, hc0A2, (mem_filter.mp ht).2⟩)⟩
    have hle1 := card_le_card hsub_c0
    rw [card_sdiff_of_subset (union_subset sdiff_subset sdiff_subset), card_union_of_disjoint hX12_disj, hU_c, hX1c, hX2c] at hle1
    have := hNU_ge2 c0 (hA1B3 hc0A1); omega
  -- Pick disjoint {a, b} ⊆ U avoiding any bad A0!
  have hex_ab : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ Disjoint a b ∧
      ∀ A ⊆ B3, A.card = 2 → 2 ≤ (((U.erase a).erase b).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := by
    by_cases hbad : ∃ A0 ⊆ B3, A0.card = 2 ∧ (U.filter fun t => ∃ c ∈ A0, Disjoint t (sOf c)).card = 3
    · obtain ⟨A0, hA0B3, hA0c, hNA0⟩ := hbad
      let X : Finset (Finset (Fin 13)) := U \ (U.filter fun t => ∃ c ∈ A0, Disjoint t (sOf c))
      have hXc : X.card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hU_c, hNA0]
      have hex_abX : ∃ a ∈ X, ∃ b ∈ U, a ≠ b ∧ Disjoint a b := by
        by_cases hXw : (X ∩ Uw).Nonempty
        · obtain ⟨a, ha⟩ := hXw
          have haX := (mem_inter.mp ha).1; have haUw := (mem_inter.mp ha).2
          have hhit := hUw_hit_Uu_le2 a haUw
          have hsp := card_filter_add_card_filter_not (s := Uu) (fun b => Disjoint b a)
          obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (Uu.filter fun b => Disjoint b a).card)
          have hbUu := (mem_filter.mp hb).1; have hba := (mem_filter.mp hb).2
          exact ⟨a, haX, b, hUu_sub hbUu, fun h => disjoint_left.mp hUu_disj_Uw hbUu (h ▸ haUw), hba.symm⟩
        · have hX_Uu : X ⊆ Uu := fun x hx => by
            rcases mem_union.mp (hUu_union_Uw.symm ▸ (mem_sdiff.mp hx).1) with hU' | hW'
            · exact hU'
            · exact absurd ⟨x, mem_inter.mpr ⟨hx, hW'⟩⟩ hXw
          obtain ⟨w1, hw1Uw⟩ := card_pos.mp (by omega : 0 < Uw.card)
          by_cases hex : ∃ a ∈ X, Disjoint a w1
          · obtain ⟨a, haX, haw1⟩ := hex
            exact ⟨a, haX, w1, hUw_sub hw1Uw, fun h => disjoint_left.mp hUu_disj_Uw (hX_Uu haX) (h ▸ hw1Uw), haw1⟩
          · exfalso; push Not at hex
            obtain ⟨x1, x2, hx12, hX_eq⟩ := card_eq_two.mp hXc
            have hx1X : x1 ∈ X := hX_eq ▸ mem_insert_self x1 {x2}
            have hx2X : x2 ∈ X := hX_eq ▸ mem_insert_of_mem (mem_singleton_self x2)
            obtain ⟨y1, hy1x1, hy1w1⟩ := not_disjoint_iff.mp (hex x1 hx1X)
            obtain ⟨y2, hy2x2, hy2w1⟩ := not_disjoint_iff.mp (hex x2 hx2X)
            have hy1_ne_u : y1 ≠ u := fun h => disjoint_left.mp hUu_disj_Uw (mem_filter.mpr ⟨hUw_sub hw1Uw, h ▸ hy1w1⟩) hw1Uw
            have hy2_ne_u : y2 ≠ u := fun h => disjoint_left.mp hUu_disj_Uw (mem_filter.mpr ⟨hUw_sub hw1Uw, h ▸ hy2w1⟩) hw1Uw
            have hy12 : y1 ≠ y2 := fun h => by
              have hx1L := (mem_filter.mp (show x1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_sub_T (hUu_sub (hX_Uu hx1X)))).1
              have hx2L := (mem_filter.mp (show x2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_sub_T (hUu_sub (hX_Uu hx2X)))).1
              have hsub : ({u, y1} : Finset (Fin 13)) ⊆ x1 ∩ x2 :=
                insert_subset (mem_inter.mpr ⟨(mem_filter.mp (hX_Uu hx1X)).2, (mem_filter.mp (hX_Uu hx2X)).2⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1x1, h ▸ hy2x2⟩))
              have := (card_le_card hsub).trans (hlin x1 hx1L x2 hx2L hx12)
              rw [card_pair hy1_ne_u.symm] at this; omega
            have hX_hit_A0 : ∀ x ∈ X, ∀ d ∈ A0, ¬ Disjoint x (sOf d) := fun x hx d hd hdj =>
              (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, d, hd, hdj⟩)
            have hx_sub_A0 : ∀ x ∈ X, x.erase u ⊆ A0.biUnion fun d => (sOf d).erase v0 := fun x hx => by
              have hxUu := hX_Uu hx
              have hxT := hU_sub_T (hUu_sub hxUu)
              have hxL := (mem_filter.mp (show x ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hxT)).1
              have hxv0 := (mem_filter.mp (show x ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hxT)).2
              have hmap : ∀ d ∈ A0, ∃ z ∈ (x.erase u) ∩ (A0.biUnion fun d' => (sOf d').erase v0), z ∈ (sOf d).erase v0 := fun d hd => by
                obtain ⟨z, hzx, hzsd⟩ := not_disjoint_iff.mp (hX_hit_A0 x hx d hd)
                have hzv0 : z ≠ v0 := fun h => hxv0 (h ▸ hzx)
                have hzu : z ≠ u := fun h => disjoint_left.mp (hpw_all d c1 (mem_erase.mp (hA0B3 hd)).1)
                  (mem_erase.mpr ⟨hzv0, hzsd⟩) (h ▸ (hsc1_eq.symm ▸ mem_insert_self u {w}))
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
            have hw1T := hU_sub_T (hUw_sub hw1Uw)
            have hw1L := (mem_filter.mp (show w1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hw1T)).1
            have hw1v0 := (mem_filter.mp (show w1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hw1T)).2
            have hd12 : d1 ≠ d2 := fun h => by
              have hsub : ({y1, y2} : Finset (Fin 13)) ⊆ w1 ∩ sOf d1 :=
                insert_subset (mem_inter.mpr ⟨hy1w1, (mem_erase.mp hy1d1).2⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy2w1, (mem_erase.mp (h ▸ hy2d2)).2⟩))
              have := (card_le_card hsub).trans (hlin w1 hw1L (sOf d1) (hsOf_mem d1) (fun he => hw1v0 (he ▸ hsOf_v0 d1)))
              rw [card_pair hy12] at this; omega
            have hA0_eq : A0 = {d1, d2} := (eq_of_subset_of_card_le (insert_subset hd1A0 (singleton_subset_iff.mpr hd2A0)) (by rw [card_pair hd12, hA0c])).symm
            have hc1A0 : c1 ∉ A0 := fun h => (mem_erase.mp (hA0B3 h)).1 rfl
            have hC3c : (insert c1 A0).card = 3 := by rw [card_insert_of_notMem hc1A0, hA0c]
            have hsub3 : insert w1 X ⊆ T.filter fun t => ∀ c ∈ insert c1 A0, ¬ Disjoint t (sOf c) := fun t ht => by
              rcases mem_insert.mp ht with htw1 | htX
              · rw [htw1]; refine mem_filter.mpr ⟨hw1T, fun c hc => ?_⟩
                rcases mem_insert.mp hc with hcc1 | hcA0
                · rw [hcc1]; exact hU_hit w1 (hUw_sub hw1Uw)
                · rw [hA0_eq] at hcA0; rcases mem_insert.mp hcA0 with hcd1 | h
                  · rw [hcd1]; exact not_disjoint_iff.mpr ⟨y1, hy1w1, (mem_erase.mp hy1d1).2⟩
                  · rw [mem_singleton.mp h]; exact not_disjoint_iff.mpr ⟨y2, hy2w1, (mem_erase.mp hy2d2).2⟩
              · refine mem_filter.mpr ⟨hU_sub_T (mem_sdiff.mp htX).1, fun c hc => ?_⟩
                rcases mem_insert.mp hc with hcc1 | hcA0
                · rw [hcc1]; exact hU_hit t (mem_sdiff.mp htX).1
                · exact hX_hit_A0 t htX c hcA0
            have hw1_nX : w1 ∉ X := fun h => disjoint_left.mp hUu_disj_Uw (hX_Uu h) hw1Uw
            have hle2 := hnocl3 (insert c1 A0) hC3c
            have hge3' := card_le_card hsub3; rw [card_insert_of_notMem hw1_nX, hXc] at hge3'; omega
      obtain ⟨a, haX, b, hbU, hab_ne, hab⟩ := hex_abX
      refine ⟨a, (mem_sdiff.mp haX).1, b, hbU, hab_ne, hab, fun A hAB3 hAc => ?_⟩
      by_cases hAA0 : A = A0
      · subst hAA0
        have hsub : (U.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆
            (((U.erase a).erase b).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {b} := fun t ht => by
          by_cases htb : t = b
          · rw [htb]; exact mem_union_right _ (mem_singleton_self b)
          · have hta : t ≠ a := fun h => (mem_sdiff.mp haX).2 (h ▸ ht)
            exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨htb, mem_erase.mpr ⟨hta, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
        have := (card_le_card hsub).trans (card_union_le _ _); rw [card_singleton] at this; omega
      · have hge4 : 4 ≤ (U.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := by
          have h3 := hNU_A2 A hAB3 hAc
          by_contra hlt4; exact hAA0 (hatmost1_badA A hAB3 hAc (by omega) A0 hA0B3 hA0c hNA0)
        have hsub : (U.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆
            (((U.erase a).erase b).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {a, b} := fun t ht => by
          by_cases h12 : t = a ∨ t = b
          · rcases h12 with hta | htb
            · rw [hta]; exact mem_union_right _ (mem_insert_self a {b})
            · rw [htb]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self b))
          · push Not at h12
            exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
        have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hab_ne] at this; omega
    · push Not at hbad
      obtain ⟨w1, hw1Uw⟩ := card_pos.mp (by omega : 0 < Uw.card)
      have hhit := hUw_hit_Uu_le2 w1 hw1Uw
      have hsp := card_filter_add_card_filter_not (s := Uu) (fun b => Disjoint b w1)
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (Uu.filter fun b => Disjoint b w1).card)
      have hbUu := (mem_filter.mp hb).1; have hbw1 := (mem_filter.mp hb).2
      have hab_ne : w1 ≠ b := fun h => disjoint_left.mp hUu_disj_Uw hbUu (h ▸ hw1Uw)
      refine ⟨w1, hUw_sub hw1Uw, b, hUu_sub hbUu, hab_ne, hbw1.symm, fun A hAB3 hAc => ?_⟩
      have hge4 : 4 ≤ (U.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := by
        have h3 := hNU_A2 A hAB3 hAc; have hne3 := hbad A hAB3 hAc; omega
      have hsub : (U.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆
          (((U.erase w1).erase b).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {w1, b} := fun t ht => by
        by_cases h12 : t = w1 ∨ t = b
        · rcases h12 with htw | htb
          · rw [htw]; exact mem_union_right _ (mem_insert_self w1 {b})
          · rw [htb]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self b))
        · push Not at h12
          exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
      have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hab_ne] at this; omega
  obtain ⟨a, haU, b, hbU, hab_ne, hab, hR3_A2⟩ := hex_ab
  let R3 : Finset (Finset (Fin 13)) := (U.erase a).erase b
  have hR3_c : R3.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hab_ne.symm, hbU⟩), card_erase_of_mem haU, hU_c]
  have haR : a ∈ Rem6 := (mem_erase.mp haU).2
  have hbR : b ∈ Rem6 := (mem_erase.mp hbU).2
  have haT : a ∈ T := mem_of_mem_erase (mem_of_mem_erase haR)
  have hbT : b ∈ T := mem_of_mem_erase (mem_of_mem_erase hbR)
  have ha_npq : a ≠ p ∧ a ≠ q := ⟨(mem_erase.mp (mem_erase.mp haR).2).1, (mem_erase.mp haR).1⟩
  have hb_npq : b ≠ p ∧ b ≠ q := ⟨(mem_erase.mp (mem_erase.mp hbR).2).1, (mem_erase.mp hbR).1⟩
  have hl1_np : l1 ≠ p := (mem_erase.mp (mem_erase.mp hl1R).2).1
  have hl1_nq : l1 ≠ q := (mem_erase.mp hl1R).1
  have hl1_na : l1 ≠ a := (mem_erase.mp haU).1.symm
  have hl1_nb : l1 ≠ b := (mem_erase.mp hbU).1.symm
  have hl1T : l1 ∈ T := mem_of_mem_erase (mem_of_mem_erase hl1R)
  have hR3_B3 : R3.filter (fun t => ∃ c ∈ B3, Disjoint t (sOf c)) = R3 := by
    ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro ht
    exact (mem_filter.mp (show t ∈ U.filter fun x => ∃ c ∈ B3, Disjoint x (sOf c) by rw [hNU_B3]; exact mem_of_mem_erase (mem_of_mem_erase ht))).2
  let R4_full : Finset (Finset (Fin 13)) := (((T.erase p).erase q).erase a).erase b
  have hR3_sub_R4 : R3 ⊆ R4_full := fun t ht =>
    mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp ht).2).1,
      (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).2⟩⟩
  have hl1_R4 : l1 ∈ R4_full := mem_erase.mpr ⟨hl1_nb, mem_erase.mpr ⟨hl1_na, hl1R⟩⟩
  have hl1_nR3 : l1 ∉ R3 := fun h => (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase h))).1 rfl
  by_cases h1 : ∀ c ∈ B3, 1 ≤ (R3.filter fun t => Disjoint t (sOf c)).card
  · obtain ⟨g0, hg0_mem, hg0_inj⟩ := exists_matching_of_hall sOf B3 R3 (fun A hAB3 => by
      by_cases h0 : A.card = 0
      · omega
      · by_cases ha1 : A.card = 1
        · obtain ⟨c, rfl⟩ := card_eq_one.mp ha1; simpa using h1 c (hAB3 (mem_singleton_self c))
        · by_cases ha2 : A.card = 2
          · rw [ha2]; exact hR3_A2 A hAB3 ha2
          · have hA_eq : A = B3 := eq_of_subset_of_card_le hAB3 (by have := card_le_card hAB3; omega)
            rw [hA_eq, hR3_B3, hR3_c, hB3_c])
    have hmemB3 : ∀ c ∈ B4, c ≠ c1 → c ∈ B3 := fun c hc hne => mem_erase.mpr ⟨hne, hc⟩
    let g : Fin 5 → (Finset (Fin 13)) := fun c => if c = c1 then l1 else g0 c
    have hg_mem : ∀ c ∈ B4, g c ∈ R4_full ∧ Disjoint (g c) (sOf c) := fun c hc => by
      dsimp only [g]; split_ifs with hcc1
      · rw [hcc1]; exact ⟨hl1_R4, hl1_c1⟩
      · exact ⟨hR3_sub_R4 (hg0_mem c (hmemB3 c hc hcc1)).1, (hg0_mem c (hmemB3 c hc hcc1)).2⟩
    have hg_inj : Set.InjOn g (B4 : Set (Fin 5)) := fun c_a h1' c_b h2' heq => by
      have h1m := mem_coe.mp h1'; have h2m := mem_coe.mp h2'
      dsimp only [g] at heq; split_ifs at heq with hca hcb hcb
      · exact hca.trans hcb.symm
      · exfalso; exact hl1_nR3 (heq ▸ (hg0_mem c_b (hmemB3 c_b h2m hcb)).1)
      · exfalso; exact hl1_nR3 (heq.symm ▸ (hg0_mem c_a (hmemB3 c_a h1m hca)).1)
      · exact hg0_inj (mem_coe.mpr (hmemB3 c_a h1m hca)) (mem_coe.mpr (hmemB3 c_b h2m hcb)) heq
    exact build_T2_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      r p q a b hpT hqT haT hbT hpq hab hpq_ne hab_ne ha_npq hb_npq hp_r hq_r g hg_mem hg_inj
  · push Not at h1; obtain ⟨c2, hc2B3, hc2_zero⟩ := h1
    have hc2r : c2 ≠ r := (mem_erase.mp (mem_erase.mp hc2B3).2).1
    have hsub_ab : (U.filter fun t => Disjoint t (sOf c2)) ⊆ {a, b} := fun t ht => by
      by_contra hnab
      have hna : t ≠ a := fun h => hnab (by rw [h]; exact mem_insert_self a {b})
      have hnb : t ≠ b := fun h => hnab (by rw [h]; exact mem_insert_of_mem (mem_singleton_self b))
      have htR3 : t ∈ R3.filter fun x => Disjoint x (sOf c2) :=
        mem_filter.mpr ⟨mem_erase.mpr ⟨hnb, mem_erase.mpr ⟨hna, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩
      have := card_pos.mpr ⟨t, htR3⟩; omega
    have heq_ab : U.filter (fun t => Disjoint t (sOf c2)) = {a, b} :=
      eq_of_subset_of_card_le hsub_ab (by rw [card_pair hab_ne]; exact hNU_ge2 c2 hc2B3)
    have ha_c2 : Disjoint a (sOf c2) :=
      (mem_filter.mp (show a ∈ U.filter fun t => Disjoint t (sOf c2) by rw [heq_ab]; exact mem_insert_self a {b})).2
    have hb_c2 : Disjoint b (sOf c2) :=
      (mem_filter.mp (show b ∈ U.filter fun t => Disjoint t (sOf c2) by rw [heq_ab]; exact mem_insert_of_mem (mem_singleton_self b))).2
    let B2 : Finset (Fin 5) := B3.erase c2
    obtain ⟨g0, hg0_mem, hg0_inj⟩ := exists_matching_of_hall sOf B2 R3 (fun A hAB2 => by
      by_cases h0 : A.card = 0
      · omega
      · have hAB3 : A ⊆ B3 := hAB2.trans (erase_subset _ _)
        have hc2A : c2 ∉ A := fun h => (mem_erase.mp (hAB2 h)).1 rfl
        have heq_c2 : (R3.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) =
            R3.filter fun t => ∃ c ∈ insert c2 A, Disjoint t (sOf c) := by
          ext t; simp only [mem_filter, mem_insert]; constructor
          · rintro ⟨htR3, c, hcA, hdj⟩; exact ⟨htR3, c, Or.inr hcA, hdj⟩
          · rintro ⟨htR3, c, hc_eq | hcA, hdj⟩
            · have ht_f : t ∈ R3.filter fun x => Disjoint x (sOf c2) := mem_filter.mpr ⟨htR3, hc_eq ▸ hdj⟩
              have := card_pos.mpr ⟨t, ht_f⟩; omega
            · exact ⟨htR3, c, hcA, hdj⟩
        rw [heq_c2]
        by_cases ha1 : A.card = 1
        · have h2 : 2 ≤ (R3.filter fun t => ∃ c ∈ insert c2 A, Disjoint t (sOf c)).card :=
            hR3_A2 (insert c2 A) (insert_subset hc2B3 hAB3) (by rw [card_insert_of_notMem hc2A, ha1])
          omega
        · have hA_eq : insert c2 A = B3 := eq_of_subset_of_card_le (insert_subset hc2B3 hAB3) (by
            have hle := card_le_card hAB2; rw [card_erase_of_mem hc2B3, hB3_c] at hle
            rw [card_insert_of_notMem hc2A]; omega)
          rw [hA_eq, hR3_B3, hR3_c]; have := card_le_card hAB2; rw [card_erase_of_mem hc2B3, hB3_c] at this; omega)
    have hmemB2 : ∀ c ∈ B4.erase c2, c ≠ c1 → c ∈ B2 := fun c hc hcc1 =>
      mem_erase.mpr ⟨(mem_erase.mp hc).1, mem_erase.mpr ⟨hcc1, (mem_erase.mp hc).2⟩⟩
    let g : Fin 5 → (Finset (Fin 13)) := fun c => if c = c1 then l1 else g0 c
    have hg_mem : ∀ c ∈ B4.erase c2, g c ∈ R4_full ∧ Disjoint (g c) (sOf c) := fun c hc => by
      dsimp only [g]; split_ifs with hcc1
      · rw [hcc1]; exact ⟨hl1_R4, hl1_c1⟩
      · exact ⟨hR3_sub_R4 (hg0_mem c (hmemB2 c hc hcc1)).1, (hg0_mem c (hmemB2 c hc hcc1)).2⟩
    have hg_inj : Set.InjOn g ((B4.erase c2 : Finset (Fin 5)) : Set (Fin 5)) := fun c_a h1' c_b h2' heq => by
      have h1m := mem_coe.mp h1'; have h2m := mem_coe.mp h2'
      dsimp only [g] at heq; split_ifs at heq with hca hcb hcb
      · exact hca.trans hcb.symm
      · exfalso; exact hl1_nR3 (heq ▸ (hg0_mem c_b (hmemB2 c_b h2m hcb)).1)
      · exfalso; exact hl1_nR3 (heq.symm ▸ (hg0_mem c_a (hmemB2 c_a h1m hca)).1)
      · exact hg0_inj (mem_coe.mpr (hmemB2 c_a h1m hca)) (mem_coe.mpr (hmemB2 c_b h2m hcb)) heq
    exact build_T3_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      r c2 hc2r.symm p q a b hpT hqT haT hbT hpq hab hpq_ne hab_ne ha_npq hb_npq hp_r hq_r ha_c2 hb_c2 g hg_mem hg_inj

/-- Case 4 `|L| = 2` with a disjoint pair `{a, b} ⊆ U = Rem6 \ L`. -/
lemma case4_tight_L2_disj (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (hnocl3 : ∀ C : Finset (Fin 5), C.card = 3 → (T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)).card ≤ 2)
    (r : Fin 5) (p q : (Finset (Fin 13))) (hpT : p ∈ T) (hqT : q ∈ T) (hpq_ne : p ≠ q) (hpq : Disjoint p q)
    (hp_r : Disjoint p (sOf r)) (hq_r : Disjoint q (sOf r))
    (hHall1 : ∀ c ∈ univ.erase r, 1 ≤ (((T.erase p).erase q).filter fun t => Disjoint t (sOf c)).card)
    (AL : Finset (Fin 5)) (hALB4 : AL ⊆ univ.erase r) (hAL2 : AL.card = 2)
    (hNL2 : (((T.erase p).erase q).filter fun t => ∃ c ∈ AL, Disjoint t (sOf c)).card = 2)
    (a b : (Finset (Fin 13))) (haU : a ∈ ((T.erase p).erase q) \ (((T.erase p).erase q).filter fun t => ∃ c ∈ AL, Disjoint t (sOf c)))
    (hbU : b ∈ ((T.erase p).erase q) \ (((T.erase p).erase q).filter fun t => ∃ c ∈ AL, Disjoint t (sOf c)))
    (hab_ne : a ≠ b) (hab : Disjoint a b) :
    HasStar5T2OrT3 L3 v0 sOf := by
  let Rem6 : Finset (Finset (Fin 13)) := (T.erase p).erase q
  let L : Finset (Finset (Fin 13)) := Rem6.filter fun t => ∃ c ∈ AL, Disjoint t (sOf c)
  let U : Finset (Finset (Fin 13)) := Rem6 \ L
  let B4 : Finset (Fin 5) := univ.erase r
  let B2 : Finset (Fin 5) := B4 \ AL
  have hB4_c : B4.card = 4 := by rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]
  have hB2_c : B2.card = 2 := by rw [card_sdiff_of_subset hALB4, hB4_c, hAL2]
  have hRem6_c : Rem6.card = 6 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hpq_ne.symm, hqT⟩), card_erase_of_mem hpT, hT8]
  have hU_c : U.card = 4 := by rw [card_sdiff_of_subset (filter_subset _ _), hRem6_c, hNL2]
  have hNT := star5_NT_nocl3 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def hT8 hnocl3
  -- AL matches into L!
  obtain ⟨gL, hgL_mem, hgL_inj⟩ := exists_matching_of_hall sOf AL L (fun A hAAL => by
    by_cases h0 : A.card = 0
    · omega
    · by_cases h1 : A.card = 1
      · obtain ⟨c, rfl⟩ := card_eq_one.mp h1
        have hfilt : L.filter (fun t => ∃ x ∈ ({c} : Finset (Fin 5)), Disjoint t (sOf x)) =
            Rem6.filter fun t => Disjoint t (sOf c) := by
          ext t; simp only [L, mem_filter, mem_singleton]; constructor
          · rintro ⟨⟨htR, _⟩, _, rfl, hdj⟩; exact ⟨htR, hdj⟩
          · rintro ⟨htR, hdj⟩; exact ⟨⟨htR, c, hAAL (mem_singleton_self c), hdj⟩, c, rfl, hdj⟩
        rw [hfilt]; exact hHall1 c (hALB4 (hAAL (mem_singleton_self c)))
      · have hA_eq : A = AL := eq_of_subset_of_card_le hAAL (by have := card_le_card hAAL; omega)
        have hfilt : L.filter (fun t => ∃ c ∈ AL, Disjoint t (sOf c)) = L := by
          ext t; simp only [L, mem_filter, and_iff_left_iff_imp]; exact fun h => h.2
        rw [hA_eq, hfilt, hNL2, hAL2])
  -- Every c ∈ B2 has |N_U(c)| ≥ 2 (since |N_T(insert c AL)| ≥ 6 => |N_{Rem6}(insert c AL)| ≥ 4)
  have hNU_ge2 : ∀ c ∈ B2, 2 ≤ (U.filter fun t => Disjoint t (sOf c)).card := fun c hc => by
    have hcAL : c ∉ AL := (mem_sdiff.mp hc).2
    have h6 := (hNT (insert c AL)).2.1 (by rw [card_insert_of_notMem hcAL, hAL2])
    have hsub : T.filter (fun t => ∃ x ∈ insert c AL, Disjoint t (sOf x)) ⊆
        ((U.filter fun t => Disjoint t (sOf c)) ∪ L) ∪ {p, q} := fun t ht => by
      by_cases h12 : t = p ∨ t = q
      · rcases h12 with htp | htq
        · rw [htp]; exact mem_union_right _ (mem_insert_self p {q})
        · rw [htq]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self q))
      · push Not at h12
        have htR : t ∈ Rem6 := mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩
        by_cases htL : t ∈ L
        · exact mem_union_left _ (mem_union_right _ htL)
        · obtain ⟨x, hx, hdj⟩ := (mem_filter.mp ht).2
          rcases mem_insert.mp hx with rfl | hxAL
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htR, htL⟩, hdj⟩))
          · exact absurd (mem_filter.mpr ⟨htR, x, hxAL, hdj⟩) htL
    have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [hNL2, card_pair hpq_ne] at hle; omega
  have hNU_B2 : U.filter (fun t => ∃ c ∈ B2, Disjoint t (sOf c)) = U := by
    have h8 := (hNT B4).2.2 (by omega)
    have hsub_all : T.filter (fun t => ∃ c ∈ B4, Disjoint t (sOf c)) = T :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [h8, hT8])
    ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro htU
    have htR := (mem_sdiff.mp htU).1
    have htT := mem_of_mem_erase (mem_of_mem_erase htR)
    obtain ⟨c, hcB4, hdj⟩ := (mem_filter.mp (show t ∈ T.filter fun x => ∃ c ∈ B4, Disjoint x (sOf c) by rw [hsub_all]; exact htT)).2
    have hcAL : c ∉ AL := fun h => (mem_sdiff.mp htU).2 (mem_filter.mpr ⟨htR, c, h, hdj⟩)
    exact ⟨c, mem_sdiff.mpr ⟨hcB4, hcAL⟩, hdj⟩
  let U2 : Finset (Finset (Fin 13)) := (U.erase a).erase b
  have hU2_c : U2.card = 2 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hab_ne.symm, hbU⟩), card_erase_of_mem haU, hU_c]
  have haR : a ∈ Rem6 := (mem_sdiff.mp haU).1
  have hbR : b ∈ Rem6 := (mem_sdiff.mp hbU).1
  have haT : a ∈ T := mem_of_mem_erase (mem_of_mem_erase haR)
  have hbT : b ∈ T := mem_of_mem_erase (mem_of_mem_erase hbR)
  have ha_npq : a ≠ p ∧ a ≠ q := ⟨(mem_erase.mp (mem_erase.mp haR).2).1, (mem_erase.mp haR).1⟩
  have hb_npq : b ≠ p ∧ b ≠ q := ⟨(mem_erase.mp (mem_erase.mp hbR).2).1, (mem_erase.mp hbR).1⟩
  let R4 : Finset (Finset (Fin 13)) := (((T.erase p).erase q).erase a).erase b
  have hL_sub_R4 : L ⊆ R4 := fun t ht =>
    mem_erase.mpr ⟨fun h => (mem_sdiff.mp hbU).2 (h ▸ ht),
      mem_erase.mpr ⟨fun h => (mem_sdiff.mp haU).2 (h ▸ ht), (mem_filter.mp ht).1⟩⟩
  have hU2_sub_R4 : U2 ⊆ R4 := fun t ht =>
    mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp ht).2).1,
      (mem_sdiff.mp (mem_erase.mp (mem_erase.mp ht).2).2).1⟩⟩
  have hL_disj_U2 : Disjoint L U2 := disjoint_left.mpr fun t h1 h2 =>
    (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase h2))).2 h1
  have hU2_B2 : U2.filter (fun t => ∃ c ∈ B2, Disjoint t (sOf c)) = U2 := by
    ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro ht
    exact (mem_filter.mp (show t ∈ U.filter fun x => ∃ c ∈ B2, Disjoint x (sOf c) by rw [hNU_B2]; exact mem_of_mem_erase (mem_of_mem_erase ht))).2
  by_cases h1 : ∀ c ∈ B2, 1 ≤ (U2.filter fun t => Disjoint t (sOf c)).card
  · obtain ⟨gU, hgU_mem, hgU_inj⟩ := exists_matching_of_hall sOf B2 U2 (fun A hAB2 => by
      by_cases h0 : A.card = 0
      · omega
      · by_cases ha1 : A.card = 1
        · obtain ⟨c, rfl⟩ := card_eq_one.mp ha1; simpa using h1 c (hAB2 (mem_singleton_self c))
        · have hA_eq : A = B2 := eq_of_subset_of_card_le hAB2 (by have := card_le_card hAB2; omega)
          rw [hA_eq, hU2_B2, hU2_c, hB2_c])
    let g : Fin 5 → (Finset (Fin 13)) := fun c => if c ∈ AL then gL c else gU c
    have hg_mem : ∀ c ∈ B4, g c ∈ R4 ∧ Disjoint (g c) (sOf c) := fun c hc => by
      dsimp only [g]; split_ifs with hcAL
      · exact ⟨hL_sub_R4 (hgL_mem c hcAL).1, (hgL_mem c hcAL).2⟩
      · exact ⟨hU2_sub_R4 (hgU_mem c (mem_sdiff.mpr ⟨hc, hcAL⟩)).1, (hgU_mem c (mem_sdiff.mpr ⟨hc, hcAL⟩)).2⟩
    have hg_inj : Set.InjOn g (B4 : Set (Fin 5)) := fun c1 h1' c2 h2' heq => by
      have h1m := mem_coe.mp h1'; have h2m := mem_coe.mp h2'
      dsimp only [g] at heq; split_ifs at heq with hc1 hc2 hc2
      · exact hgL_inj (mem_coe.mpr hc1) (mem_coe.mpr hc2) heq
      · exfalso; exact disjoint_left.mp hL_disj_U2 (hgL_mem c1 hc1).1 (heq ▸ (hgU_mem c2 (mem_sdiff.mpr ⟨h2m, hc2⟩)).1)
      · exfalso; exact disjoint_left.mp hL_disj_U2 (hgL_mem c2 hc2).1 (heq.symm ▸ (hgU_mem c1 (mem_sdiff.mpr ⟨h1m, hc1⟩)).1)
      · exact hgU_inj (mem_coe.mpr (mem_sdiff.mpr ⟨h1m, hc1⟩)) (mem_coe.mpr (mem_sdiff.mpr ⟨h2m, hc2⟩)) heq
    exact build_T2_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      r p q a b hpT hqT haT hbT hpq hab hpq_ne hab_ne ha_npq hb_npq hp_r hq_r g hg_mem hg_inj
  · push Not at h1; obtain ⟨c3, hc3B2, hc3_zero⟩ := h1
    have hc3r : c3 ≠ r := (mem_erase.mp (mem_sdiff.mp hc3B2).1).1
    have hsub_ab : (U.filter fun t => Disjoint t (sOf c3)) ⊆ {a, b} := fun t ht => by
      by_contra hnab
      have hna : t ≠ a := fun h => hnab (by rw [h]; exact mem_insert_self a {b})
      have hnb : t ≠ b := fun h => hnab (by rw [h]; exact mem_insert_of_mem (mem_singleton_self b))
      have htU2 : t ∈ U2.filter fun x => Disjoint x (sOf c3) :=
        mem_filter.mpr ⟨mem_erase.mpr ⟨hnb, mem_erase.mpr ⟨hna, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩
      have := card_pos.mpr ⟨t, htU2⟩; omega
    have heq_ab : U.filter (fun t => Disjoint t (sOf c3)) = {a, b} :=
      eq_of_subset_of_card_le hsub_ab (by rw [card_pair hab_ne]; exact hNU_ge2 c3 hc3B2)
    have ha_c3 : Disjoint a (sOf c3) :=
      (mem_filter.mp (show a ∈ U.filter fun t => Disjoint t (sOf c3) by rw [heq_ab]; exact mem_insert_self a {b})).2
    have hb_c3 : Disjoint b (sOf c3) :=
      (mem_filter.mp (show b ∈ U.filter fun t => Disjoint t (sOf c3) by rw [heq_ab]; exact mem_insert_of_mem (mem_singleton_self b))).2
    obtain ⟨c4, hc4_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hc3B2, hB2_c] : (B2.erase c3).card = 1)
    have hc4B2 : c4 ∈ B2 := mem_of_mem_erase (hc4_eq.symm ▸ mem_singleton_self c4)
    have hc4_ne3 : c4 ≠ c3 := (mem_erase.mp (hc4_eq.symm ▸ mem_singleton_self c4)).1
    obtain ⟨u0, hu0U2⟩ := card_pos.mp (by omega : 0 < U2.card)
    have hu0_c4 : Disjoint u0 (sOf c4) := by
      obtain ⟨c, hcB2, hdj⟩ := (mem_filter.mp (show u0 ∈ U2.filter fun x => ∃ c ∈ B2, Disjoint x (sOf c) by rw [hU2_B2]; exact hu0U2)).2
      by_cases hc3 : c = c3
      · exfalso
        have hu0f : u0 ∈ U2.filter fun x => Disjoint x (sOf c3) := mem_filter.mpr ⟨hu0U2, hc3 ▸ hdj⟩
        have := card_pos.mpr ⟨u0, hu0f⟩; omega
      · have : c ∈ ({c4} : Finset (Fin 5)) := hc4_eq ▸ mem_erase.mpr ⟨hc3, hcB2⟩
        exact (mem_singleton.mp this) ▸ hdj
    let g : Fin 5 → (Finset (Fin 13)) := fun c => if c ∈ AL then gL c else u0
    have hg_mem : ∀ c ∈ B4.erase c3, g c ∈ R4 ∧ Disjoint (g c) (sOf c) := fun c hc => by
      dsimp only [g]; split_ifs with hcAL
      · exact ⟨hL_sub_R4 (hgL_mem c hcAL).1, (hgL_mem c hcAL).2⟩
      · have hcc4 : c = c4 := mem_singleton.mp (hc4_eq ▸ mem_erase.mpr ⟨(mem_erase.mp hc).1, mem_sdiff.mpr ⟨(mem_erase.mp hc).2, hcAL⟩⟩)
        rw [hcc4]; exact ⟨hU2_sub_R4 hu0U2, hu0_c4⟩
    have hg_inj : Set.InjOn g ((B4.erase c3 : Finset (Fin 5)) : Set (Fin 5)) := fun c1 h1' c2 h2' heq => by
      have h1m := mem_coe.mp h1'; have h2m := mem_coe.mp h2'
      dsimp only [g] at heq; split_ifs at heq with hc1 hc2 hc2
      · exact hgL_inj (mem_coe.mpr hc1) (mem_coe.mpr hc2) heq
      · exfalso; exact disjoint_left.mp hL_disj_U2 (hgL_mem c1 hc1).1 (heq ▸ hu0U2)
      · exfalso; exact disjoint_left.mp hL_disj_U2 (hgL_mem c2 hc2).1 (heq.symm ▸ hu0U2)
      · have h1c4 : c1 = c4 := mem_singleton.mp (hc4_eq ▸ mem_erase.mpr ⟨(mem_erase.mp h1m).1, mem_sdiff.mpr ⟨(mem_erase.mp h1m).2, hc1⟩⟩)
        have h2c4 : c2 = c4 := mem_singleton.mp (hc4_eq ▸ mem_erase.mpr ⟨(mem_erase.mp h2m).1, mem_sdiff.mpr ⟨(mem_erase.mp h2m).2, hc2⟩⟩)
        exact h1c4.trans h2c4.symm
    exact build_T3_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      r c3 hc3r.symm p q a b hpT hqT haT hbT hpq hab hpq_ne hab_ne ha_npq hb_npq hp_r hq_r ha_c3 hb_c3 g hg_mem hg_inj

/-- Case 4 `|L| = 0, |P1| = 4`: `A1 ⊆ B4`, `|A1| = 3`, `|N_{Rem6}(A1)| = 4`. -/
lemma case4_L0_P4 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (r : Fin 5) (p q : (Finset (Fin 13))) (hpT : p ∈ T) (hqT : q ∈ T) (hpq_ne : p ≠ q) (hpq : Disjoint p q)
    (hp_r : Disjoint p (sOf r)) (hq_r : Disjoint q (sOf r))
    (hL0 : ∀ A ⊆ univ.erase r, A.Nonempty → A.card + 1 ≤ (((T.erase p).erase q).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card)
    (A1 : Finset (Fin 5)) (hA1B4 : A1 ⊆ univ.erase r) (hA1c : A1.card = 3)
    (hP1c : (((T.erase p).erase q).filter fun t => ∃ c ∈ A1, Disjoint t (sOf c)).card = 4) :
    HasStar5T2OrT3 L3 v0 sOf := by
  let Rem6 : Finset (Finset (Fin 13)) := (T.erase p).erase q
  let B4 : Finset (Fin 5) := univ.erase r
  let P1 : Finset (Finset (Fin 13)) := Rem6.filter fun t => ∃ c ∈ A1, Disjoint t (sOf c)
  let Q : Finset (Finset (Fin 13)) := Rem6 \ P1
  have hB4_c : B4.card = 4 := by rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]
  have hRem6_c : Rem6.card = 6 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hpq_ne.symm, hqT⟩), card_erase_of_mem hpT, hT8]
  have hQc : Q.card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hRem6_c, hP1c]
  obtain ⟨c4, hc4_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hA1B4, hB4_c, hA1c] : (B4 \ A1).card = 1)
  have hc4B4 : c4 ∈ B4 := (mem_sdiff.mp (hc4_eq.symm ▸ mem_singleton_self c4)).1
  have hc4r : c4 ≠ r := (mem_erase.mp hc4B4).1
  have hc4_nA1 : c4 ∉ A1 := (mem_sdiff.mp (hc4_eq.symm ▸ mem_singleton_self c4)).2
  obtain ⟨w1, w2, hw12, hQ_eq⟩ := card_eq_two.mp hQc
  have hw1Q : w1 ∈ Q := hQ_eq ▸ mem_insert_self w1 {w2}
  have hw2Q : w2 ∈ Q := hQ_eq ▸ mem_insert_of_mem (mem_singleton_self w2)
  have hw1R : w1 ∈ Rem6 := (mem_sdiff.mp hw1Q).1
  have hw2R : w2 ∈ Rem6 := (mem_sdiff.mp hw2Q).1
  have hw1T : w1 ∈ T := mem_of_mem_erase (mem_of_mem_erase hw1R)
  have hw2T : w2 ∈ T := mem_of_mem_erase (mem_of_mem_erase hw2R)
  have hpw_all := star5_erase_v0_disj L3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj
  -- Every w ∈ Q hits ALL 3 of A1, so w ⊆ U6 = A1.biUnion (fun c => (sOf c).erase v0), hence w ∈ D(r) ∩ D(c4)!
  let U6 : Finset (Fin 13) := A1.biUnion fun c => (sOf c).erase v0
  have hQ_hit_A1 : ∀ w ∈ Q, ∀ c ∈ A1, ¬ Disjoint w (sOf c) := fun w hw c hc hdj =>
    (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, c, hc, hdj⟩)
  have hQ_sub_U6 : ∀ w ∈ Q, w ⊆ U6 := fun w hw => by
    have hwT := mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp hw).1)
    have hwL := (mem_filter.mp (show w ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hwT)).1
    have hwv0 := (mem_filter.mp (show w ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hwT)).2
    have hmap : ∀ c ∈ A1, ∃ x ∈ w ∩ U6, x ∈ (sOf c).erase v0 := fun c hc => by
      obtain ⟨x, hxw, hxsc⟩ := not_disjoint_iff.mp (hQ_hit_A1 w hw c hc)
      have hxv0 : x ≠ v0 := fun h => hwv0 (h ▸ hxw)
      exact ⟨x, mem_inter.mpr ⟨hxw, mem_biUnion.mpr ⟨c, hc, mem_erase.mpr ⟨hxv0, hxsc⟩⟩⟩, mem_erase.mpr ⟨hxv0, hxsc⟩⟩
    have h1 := card_le_card_of_injOn (fun c => if h : c ∈ A1 then (hmap c h).choose else v0)
      (fun c hc => by have hc' := mem_coe.mp hc; dsimp only; rw [dif_pos hc']; exact mem_coe.mpr (hmap c hc').choose_spec.1)
      (fun c1 h1 c2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne; exact disjoint_left.mp (hpw_all c1 c2 hne) (hmap c1 h1').choose_spec.2 (heq ▸ (hmap c2 h2').choose_spec.2))
    rw [hA1c] at h1
    exact (eq_of_subset_of_card_le inter_subset_left (by rw [hcard3 w hwL]; exact h1)) ▸ inter_subset_right
  have hQ_disj_out : ∀ w ∈ Q, ∀ c : Fin 5, c ∉ A1 → Disjoint w (sOf c) := fun w hw c hc =>
    disjoint_left.mpr fun x hxw hxsc => by
      have hwT := mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp hw).1)
      have hxv0 : x ≠ v0 := fun h => (mem_filter.mp (show w ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hwT)).2 (h ▸ hxw)
      obtain ⟨c', hc'A1, hxc'⟩ := mem_biUnion.mp (hQ_sub_U6 w hw hxw)
      exact disjoint_left.mp (hpw_all c' c (fun h => hc (h ▸ hc'A1))) hxc' (mem_erase.mpr ⟨hxv0, hxsc⟩)
  have hr_nA1 : r ∉ A1 := fun h => (mem_erase.mp (hA1B4 h)).1 rfl
  -- Note: for EVERY A ⊆ A1 nonempty, N_{P1}(A) = N_{Rem6}(A) has card ≥ |A| + 1!
  have hNP1_ge : ∀ A ⊆ A1, A.Nonempty → A.card + 1 ≤ (P1.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := fun A hAA1 hAne => by
    have heq : P1.filter (fun t => ∃ c ∈ A, Disjoint t (sOf c)) = Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c) := by
      ext t; simp only [P1, mem_filter]; constructor
      · rintro ⟨⟨htR, _⟩, h⟩; exact ⟨htR, h⟩
      · rintro ⟨htR, c, hcA, hdj⟩; exact ⟨⟨htR, c, hAA1 hcA, hdj⟩, c, hcA, hdj⟩
    rw [heq]; exact hL0 A (hAA1.trans hA1B4) hAne
  -- Branch 1: Disjoint w1 w2 => IMMEDIATE TYPE 3 (r -> {p,q}, c4 -> {w1,w2}, A1 -> P1)!
  by_cases hw12_disj : Disjoint w1 w2
  · obtain ⟨g0, hg0_mem, hg0_inj⟩ := exists_matching_of_hall sOf A1 P1 (fun A hAA1 => by
      by_cases h0 : A.card = 0
      · omega
      · have := hNP1_ge A hAA1 (card_pos.mp (by omega)); omega)
    have hA1_eq_B3 : A1 = B4.erase c4 := by
      ext c; simp only [mem_erase]; constructor
      · intro hc; exact ⟨fun h => hc4_nA1 (h ▸ hc), hA1B4 hc⟩
      · rintro ⟨hne, hcB4⟩; by_contra hnot
        exact hne (mem_singleton.mp (hc4_eq ▸ mem_sdiff.mpr ⟨hcB4, hnot⟩))
    have hP1_sub : P1 ⊆ (((T.erase p).erase q).erase w1).erase w2 := fun t ht =>
      mem_erase.mpr ⟨fun h => (mem_sdiff.mp hw2Q).2 (h ▸ ht),
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp hw1Q).2 (h ▸ ht), (mem_filter.mp ht).1⟩⟩
    exact build_T3_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      r c4 hc4r.symm p q w1 w2 hpT hqT hw1T hw2T hpq hw12_disj hpq_ne hw12
      ⟨(mem_erase.mp (mem_erase.mp hw1R).2).1, (mem_erase.mp hw1R).1⟩
      ⟨(mem_erase.mp (mem_erase.mp hw2R).2).1, (mem_erase.mp hw2R).1⟩
      hp_r hq_r (hQ_disj_out w1 hw1Q c4 hc4_nA1) (hQ_disj_out w2 hw2Q c4 hc4_nA1)
      g0 (fun c hc => ⟨hP1_sub (hg0_mem c (hA1_eq_B3.symm ▸ hc)).1, (hg0_mem c (hA1_eq_B3.symm ▸ hc)).2⟩)
      (fun c1 h1 c2 h2 heq => hg0_inj (mem_coe.mpr (hA1_eq_B3.symm ▸ mem_coe.mp h1)) (mem_coe.mpr (hA1_eq_B3.symm ▸ mem_coe.mp h2)) heq)
  -- Branch 2: ∃ x ∈ P1, Disjoint x w1 ∨ Disjoint x w2 => IMMEDIATE TYPE 2 (c4 -> w_other, A1 -> P1.erase x)!
  · by_cases hcross : ∃ x ∈ P1, Disjoint x w1 ∨ Disjoint x w2
    · obtain ⟨x, hxP1, hxw⟩ := hcross
      have hex_ww : ∃ wi wo : (Finset (Fin 13)), wi ∈ Q ∧ wo ∈ Q ∧ wi ≠ wo ∧ Disjoint wi x := by
        rcases hxw with h1 | h2
        · exact ⟨w1, w2, hw1Q, hw2Q, hw12, h1.symm⟩
        · exact ⟨w2, w1, hw2Q, hw1Q, hw12.symm, h2.symm⟩
      obtain ⟨wi, wo, hwiQ, hwoQ, hwi_no, hwi_x⟩ := hex_ww
      have hwiR := (mem_sdiff.mp hwiQ).1; have hwoR := (mem_sdiff.mp hwoQ).1
      have hxR := (mem_filter.mp hxP1).1
      have hwi_nx : wi ≠ x := fun h => (mem_sdiff.mp hwiQ).2 (h ▸ hxP1)
      have hwo_nx : wo ≠ x := fun h => (mem_sdiff.mp hwoQ).2 (h ▸ hxP1)
      obtain ⟨g0, hg0_mem, hg0_inj⟩ := exists_matching_of_hall sOf A1 (P1.erase x) (fun A hAA1 => by
        by_cases h0 : A.card = 0
        · omega
        · have hge := hNP1_ge A hAA1 (card_pos.mp (by omega))
          have hsub : P1.filter (fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆
              ((P1.erase x).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {x} := fun t ht => by
            by_cases htx : t = x
            · rw [htx]; exact mem_union_right _ (mem_singleton_self x)
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨htx, (mem_filter.mp ht).1⟩, (mem_filter.mp ht).2⟩)
          have := (card_le_card hsub).trans (card_union_le _ _); rw [card_singleton] at this; omega)
      let R4 : Finset (Finset (Fin 13)) := (((T.erase p).erase q).erase wi).erase x
      have hP1er_sub : P1.erase x ⊆ R4 := fun t ht =>
        mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_erase.mpr ⟨fun h => (mem_sdiff.mp hwiQ).2 (h ▸ (mem_erase.mp ht).2), (mem_filter.mp (mem_erase.mp ht).2).1⟩⟩
      have hwo_R4 : wo ∈ R4 := mem_erase.mpr ⟨hwo_nx, mem_erase.mpr ⟨hwi_no.symm, hwoR⟩⟩
      have hwo_nP1 : wo ∉ P1.erase x := fun h => (mem_sdiff.mp hwoQ).2 (mem_of_mem_erase h)
      let g : Fin 5 → (Finset (Fin 13)) := fun c => if c = c4 then wo else g0 c
      have hmemA1 : ∀ c ∈ B4, c ≠ c4 → c ∈ A1 := fun c hc hne => by
        by_contra hnot; exact hne (mem_singleton.mp (hc4_eq ▸ mem_sdiff.mpr ⟨hc, hnot⟩))
      have hg_mem : ∀ c ∈ B4, g c ∈ R4 ∧ Disjoint (g c) (sOf c) := fun c hc => by
        dsimp only [g]; split_ifs with hcc4
        · rw [hcc4]; exact ⟨hwo_R4, hQ_disj_out wo hwoQ c4 hc4_nA1⟩
        · exact ⟨hP1er_sub (hg0_mem c (hmemA1 c hc hcc4)).1, (hg0_mem c (hmemA1 c hc hcc4)).2⟩
      have hg_inj : Set.InjOn g (B4 : Set (Fin 5)) := fun c1 h1' c2 h2' heq => by
        have h1m := mem_coe.mp h1'; have h2m := mem_coe.mp h2'
        dsimp only [g] at heq; split_ifs at heq with hc1 hc2 hc2
        · exact hc1.trans hc2.symm
        · exfalso; exact hwo_nP1 (heq ▸ (hg0_mem c2 (hmemA1 c2 h2m hc2)).1)
        · exfalso; exact hwo_nP1 (heq.symm ▸ (hg0_mem c1 (hmemA1 c1 h1m hc1)).1)
        · exact hg0_inj (mem_coe.mpr (hmemA1 c1 h1m hc1)) (mem_coe.mpr (hmemA1 c2 h2m hc2)) heq
      exact build_T2_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
        r p q wi x hpT hqT (mem_of_mem_erase (mem_of_mem_erase hwiR)) (mem_of_mem_erase (mem_of_mem_erase hxR))
        hpq hwi_x hpq_ne hwi_nx
        ⟨(mem_erase.mp (mem_erase.mp hwiR).2).1, (mem_erase.mp hwiR).1⟩
        ⟨(mem_erase.mp (mem_erase.mp hxR).2).1, (mem_erase.mp hxR).1⟩ hp_r hq_r g hg_mem hg_inj
    -- Branch 3: w1, w2 intersect at z0 AND every x ∈ P1 hits BOTH w1 and w2!
    · push Not at hcross
      obtain ⟨z0, hz0_w1, hz0_w2⟩ := not_disjoint_iff.mp hw12_disj
      obtain ⟨c1, hc1A1, hz0_c1⟩ := mem_biUnion.mp (hQ_sub_U6 w1 hw1Q hz0_w1)
      have hA1_er_c : (A1.erase c1).card = 2 := by rw [card_erase_of_mem hc1A1, hA1c]
      obtain ⟨c2, c3, hc23, hA1_er_eq⟩ := card_eq_two.mp hA1_er_c
      have hc2A1 : c2 ∈ A1 := mem_of_mem_erase (hA1_er_eq.symm ▸ mem_insert_self c2 {c3})
      have hc3A1 : c3 ∈ A1 := mem_of_mem_erase (hA1_er_eq.symm ▸ mem_insert_of_mem (mem_singleton_self c3))
      have hc21 : c2 ≠ c1 := (mem_erase.mp (hA1_er_eq.symm ▸ mem_insert_self c2 {c3})).1
      have hc31 : c3 ≠ c1 := (mem_erase.mp (hA1_er_eq.symm ▸ mem_insert_of_mem (mem_singleton_self c3))).1
      have hw1L := (mem_filter.mp (show w1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hw1T)).1
      have hw2L := (mem_filter.mp (show w2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hw2T)).1
      have hw1v0 := (mem_filter.mp (show w1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hw1T)).2
      have hw2v0 := (mem_filter.mp (show w2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hw2T)).2
      -- Extract w1 = {z0, a1, b1}, w2 = {z0, a2, b2}!
      obtain ⟨a1, ha1_w1, ha1_c2⟩ := not_disjoint_iff.mp (hQ_hit_A1 w1 hw1Q c2 hc2A1)
      obtain ⟨a2, ha2_w2, ha2_c2⟩ := not_disjoint_iff.mp (hQ_hit_A1 w2 hw2Q c2 hc2A1)
      obtain ⟨b1, hb1_w1, hb1_c3⟩ := not_disjoint_iff.mp (hQ_hit_A1 w1 hw1Q c3 hc3A1)
      obtain ⟨b2, hb2_w2, hb2_c3⟩ := not_disjoint_iff.mp (hQ_hit_A1 w2 hw2Q c3 hc3A1)
      have ha1_er : a1 ∈ (sOf c2).erase v0 := mem_erase.mpr ⟨fun h => hw1v0 (h ▸ ha1_w1), ha1_c2⟩
      have ha2_er : a2 ∈ (sOf c2).erase v0 := mem_erase.mpr ⟨fun h => hw2v0 (h ▸ ha2_w2), ha2_c2⟩
      have hb1_er : b1 ∈ (sOf c3).erase v0 := mem_erase.mpr ⟨fun h => hw1v0 (h ▸ hb1_w1), hb1_c3⟩
      have hb2_er : b2 ∈ (sOf c3).erase v0 := mem_erase.mpr ⟨fun h => hw2v0 (h ▸ hb2_w2), hb2_c3⟩
      have ha1_ne_z0 : a1 ≠ z0 := fun h => disjoint_left.mp (hpw_all c2 c1 hc21) ha1_er (h ▸ hz0_c1)
      have ha2_ne_z0 : a2 ≠ z0 := fun h => disjoint_left.mp (hpw_all c2 c1 hc21) ha2_er (h ▸ hz0_c1)
      have hb1_ne_z0 : b1 ≠ z0 := fun h => disjoint_left.mp (hpw_all c3 c1 hc31) hb1_er (h ▸ hz0_c1)
      have hb2_ne_z0 : b2 ≠ z0 := fun h => disjoint_left.mp (hpw_all c3 c1 hc31) hb2_er (h ▸ hz0_c1)
      have ha1_ne_b1 : a1 ≠ b1 := fun h => disjoint_left.mp (hpw_all c2 c3 hc23) ha1_er (h ▸ hb1_er)
      have ha1_ne_b2 : a1 ≠ b2 := fun h => disjoint_left.mp (hpw_all c2 c3 hc23) ha1_er (h ▸ hb2_er)
      have ha2_ne_b1 : a2 ≠ b1 := fun h => disjoint_left.mp (hpw_all c2 c3 hc23) ha2_er (h ▸ hb1_er)
      have ha2_ne_b2 : a2 ≠ b2 := fun h => disjoint_left.mp (hpw_all c2 c3 hc23) ha2_er (h ▸ hb2_er)
      have ha12 : a1 ≠ a2 := fun h => by
        have hsub : ({z0, a1} : Finset (Fin 13)) ⊆ w1 ∩ w2 :=
          insert_subset (mem_inter.mpr ⟨hz0_w1, hz0_w2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha1_w1, h ▸ ha2_w2⟩))
        have := (card_le_card hsub).trans (hlin w1 hw1L w2 hw2L hw12); rw [card_pair ha1_ne_z0.symm] at this; omega
      have hb12 : b1 ≠ b2 := fun h => by
        have hsub : ({z0, b1} : Finset (Fin 13)) ⊆ w1 ∩ w2 :=
          insert_subset (mem_inter.mpr ⟨hz0_w1, hz0_w2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb1_w1, h ▸ hb2_w2⟩))
        have := (card_le_card hsub).trans (hlin w1 hw1L w2 hw2L hw12); rw [card_pair hb1_ne_z0.symm] at this; omega
      have hw1_eq : w1 = {z0, a1, b1} := (eq_of_subset_of_card_le
        (insert_subset hz0_w1 (insert_subset ha1_w1 (singleton_subset_iff.mpr hb1_w1)))
        (by rw [card_insert_of_notMem (by simp [ha1_ne_z0.symm, hb1_ne_z0.symm]), card_pair ha1_ne_b1, hcard3 w1 hw1L])).symm
      have hw2_eq : w2 = {z0, a2, b2} := (eq_of_subset_of_card_le
        (insert_subset hz0_w2 (insert_subset ha2_w2 (singleton_subset_iff.mpr hb2_w2)))
        (by rw [card_insert_of_notMem (by simp [ha2_ne_z0.symm, hb2_ne_z0.symm]), card_pair ha2_ne_b2, hcard3 w2 hw2L])).symm
      have hsc2_er : (sOf c2).erase v0 = {a1, a2} := (eq_of_subset_of_card_le
        (insert_subset ha1_er (singleton_subset_iff.mpr ha2_er))
        (by rw [card_pair ha12, card_erase_of_mem (hsOf_v0 c2), hcard3 _ (hsOf_mem c2)])).symm
      have hsc3_er : (sOf c3).erase v0 = {b1, b2} := (eq_of_subset_of_card_le
        (insert_subset hb1_er (singleton_subset_iff.mpr hb2_er))
        (by rw [card_pair hb12, card_erase_of_mem (hsOf_v0 c3), hcard3 _ (hsOf_mem c3)])).symm
      -- Partition P1 into Pz (z0 ∈ t), Pab ({a1, b2} ⊆ t), Pba ({b1, a2} ⊆ t)!
      let Pz : Finset (Finset (Fin 13)) := P1.filter fun t => z0 ∈ t
      let Pnz : Finset (Finset (Fin 13)) := P1.filter fun t => z0 ∉ t
      let Pab : Finset (Finset (Fin 13)) := Pnz.filter fun t => a1 ∈ t ∧ b2 ∈ t
      let Pba : Finset (Finset (Fin 13)) := Pnz.filter fun t => b1 ∈ t ∧ a2 ∈ t
      have hPz_le2 : Pz.card ≤ 2 := by
        have hdisj : Disjoint Pz {sOf c1, w1, w2} := disjoint_left.mpr fun t ht h3 => by
          have htP1 := (mem_filter.mp ht).1; have htT := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp htP1).1)
          rcases mem_insert.mp h3 with h0 | h2
          · rw [h0] at htT; exact (mem_filter.mp (show sOf c1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2 (hsOf_v0 c1)
          · rcases mem_insert.mp h2 with h1' | h2'
            · exact (mem_sdiff.mp hw1Q).2 (h1' ▸ htP1)
            · exact (mem_sdiff.mp hw2Q).2 ((mem_singleton.mp h2') ▸ htP1)
        have hsub : Pz ∪ {sOf c1, w1, w2} ⊆ L3.filter fun b => z0 ∈ b := fun t ht => by
          rcases mem_union.mp ht with ht | ht
          · exact mem_filter.mpr ⟨(mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp (mem_filter.mp ht).1).1))).1, (mem_filter.mp ht).2⟩
          · rcases mem_insert.mp ht with rfl | h2
            · exact mem_filter.mpr ⟨hsOf_mem c1, (mem_erase.mp hz0_c1).2⟩
            · rcases mem_insert.mp h2 with rfl | h1'
              · exact mem_filter.mpr ⟨hw1L, hz0_w1⟩
              · rw [mem_singleton.mp h1']; exact mem_filter.mpr ⟨hw2L, hz0_w2⟩
        have hsc1_nw1 : sOf c1 ≠ w1 := fun h => hw1v0 (h ▸ hsOf_v0 c1)
        have hsc1_nw2 : sOf c1 ≠ w2 := fun h => hw2v0 (h ▸ hsOf_v0 c1)
        have h3c : ({sOf c1, w1, w2} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hsc1_nw1, hsc1_nw2]), card_pair hw12]
        have := (card_union_of_disjoint hdisj).symm ▸ (card_le_card hsub).trans (hd5 z0)
        rw [h3c] at this; omega
      have hPnz_sub : Pnz ⊆ Pab ∪ Pba := fun t ht => by
        have htP1 := (mem_filter.mp ht).1; have hnz0 := (mem_filter.mp ht).2
        have htT := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp htP1).1)
        have htL := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1
        have htv0 := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2
        obtain ⟨x1, hx1t, hx1w1⟩ := not_disjoint_iff.mp (hcross t htP1).1
        obtain ⟨x2, hx2t, hx2w2⟩ := not_disjoint_iff.mp (hcross t htP1).2
        have hx1c : x1 = a1 ∨ x1 = b1 := by
          rw [hw1_eq] at hx1w1; rcases mem_insert.mp hx1w1 with h0 | h2
          · exact absurd (h0 ▸ hx1t) hnz0
          · rcases mem_insert.mp h2 with h1' | h2'
            · exact Or.inl h1'
            · exact Or.inr (mem_singleton.mp h2')
        have hx2c : x2 = a2 ∨ x2 = b2 := by
          rw [hw2_eq] at hx2w2; rcases mem_insert.mp hx2w2 with h0 | h2
          · exact absurd (h0 ▸ hx2t) hnz0
          · rcases mem_insert.mp h2 with h1' | h2'
            · exact Or.inl h1'
            · exact Or.inr (mem_singleton.mp h2')
        rcases hx1c with h1e | h1e <;> rcases hx2c with h2e | h2e
        · exfalso
          have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ t ∩ sOf c2 :=
            insert_subset (mem_inter.mpr ⟨h1e ▸ hx1t, ha1_c2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2e ▸ hx2t, ha2_c2⟩))
          have := (card_le_card hsub).trans (hlin t htL (sOf c2) (hsOf_mem c2) (fun h => htv0 (h ▸ hsOf_v0 c2)))
          rw [card_pair ha12] at this; omega
        · exact mem_union_left _ (mem_filter.mpr ⟨ht, h1e ▸ hx1t, h2e ▸ hx2t⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨ht, h1e ▸ hx1t, h2e ▸ hx2t⟩)
        · exfalso
          have hsub : ({b1, b2} : Finset (Fin 13)) ⊆ t ∩ sOf c3 :=
            insert_subset (mem_inter.mpr ⟨h1e ▸ hx1t, hb1_c3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2e ▸ hx2t, hb2_c3⟩))
          have := (card_le_card hsub).trans (hlin t htL (sOf c3) (hsOf_mem c3) (fun h => htv0 (h ▸ hsOf_v0 c3)))
          rw [card_pair hb12] at this; omega
      have hPab_le1 : Pab.card ≤ 1 := by
        by_contra hgt1; obtain ⟨t1, ht1, t2, ht2, hne⟩ := one_lt_card.mp (by omega : 1 < Pab.card)
        have ht1L := (mem_filter.mp (show t1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp (mem_filter.mp (mem_filter.mp ht1).1).1).1))).1
        have ht2L := (mem_filter.mp (show t2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp (mem_filter.mp (mem_filter.mp ht2).1).1).1))).1
        have hsub : ({a1, b2} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ht1).2.1, (mem_filter.mp ht2).2.1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp ht1).2.2, (mem_filter.mp ht2).2.2⟩))
        have := (card_le_card hsub).trans (hlin t1 ht1L t2 ht2L hne); rw [card_pair ha1_ne_b2] at this; omega
      have hPba_le1 : Pba.card ≤ 1 := by
        by_contra hgt1; obtain ⟨t1, ht1, t2, ht2, hne⟩ := one_lt_card.mp (by omega : 1 < Pba.card)
        have ht1L := (mem_filter.mp (show t1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp (mem_filter.mp (mem_filter.mp ht1).1).1).1))).1
        have ht2L := (mem_filter.mp (show t2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp (mem_filter.mp (mem_filter.mp ht2).1).1).1))).1
        have hsub : ({b1, a2} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ht1).2.1, (mem_filter.mp ht2).2.1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp ht1).2.2, (mem_filter.mp ht2).2.2⟩))
        have := (card_le_card hsub).trans (hlin t1 ht1L t2 ht2L hne); rw [card_pair ha2_ne_b1.symm] at this; omega
      have hP1_sp : Pz.card + Pnz.card = 4 := by
        have h := card_filter_add_card_filter_not (s := P1) (fun t => z0 ∈ t)
        change Pz.card + Pnz.card = P1.card at h; rw [hP1c] at h; exact h
      have hPnz_le2 : Pnz.card ≤ 2 := (card_le_card hPnz_sub).trans ((card_union_le _ _).trans (by omega))
      have hPz2 : Pz.card = 2 := by omega
      have hPab1 : Pab.card = 1 := by
        have := (card_le_card hPnz_sub).trans (card_union_le Pab Pba); omega
      have hPba1 : Pba.card = 1 := by
        have := (card_le_card hPnz_sub).trans (card_union_le Pab Pba); omega
      obtain ⟨t1_0, t2_0, ht12_0, hPz_eq0⟩ := card_eq_two.mp hPz2
      obtain ⟨t3, hPab_eq⟩ := card_eq_one.mp hPab1
      obtain ⟨t4, hPba_eq⟩ := card_eq_one.mp hPba1
      have ht3_mem : t3 ∈ Pab := hPab_eq ▸ mem_singleton_self t3
      have ht4_mem : t4 ∈ Pba := hPba_eq ▸ mem_singleton_self t4
      have ht3P1 : t3 ∈ P1 := (mem_filter.mp (mem_filter.mp ht3_mem).1).1
      have ht4P1 : t4 ∈ P1 := (mem_filter.mp (mem_filter.mp ht4_mem).1).1
      have ht3_T : t3 ∈ T := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp ht3P1).1)
      have ht4_T : t4 ∈ T := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp ht4P1).1)
      have ht3L := (mem_filter.mp (show t3 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ ht3_T)).1
      have ht4L := (mem_filter.mp (show t4 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ ht4_T)).1
      -- Every t ∈ Pz is disjoint from sOf c2 and sOf c3 (linearity with w1, w2 at z0)!
      have hPz_disj : ∀ t ∈ Pz, Disjoint t (sOf c2) ∧ Disjoint t (sOf c3) := fun t ht => by
        have htP1 := (mem_filter.mp ht).1; have hz0t := (mem_filter.mp ht).2
        have htT := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp htP1).1)
        have htL := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1
        have htv0 := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2
        have htnw1 : t ≠ w1 := fun h => (mem_sdiff.mp hw1Q).2 (h ▸ htP1)
        have htnw2 : t ≠ w2 := fun h => (mem_sdiff.mp hw2Q).2 (h ▸ htP1)
        have hno_w1 : ∀ x ∈ w1, x ≠ z0 → x ∉ t := fun x hxw hxne hxt => by
          have hsub : ({z0, x} : Finset (Fin 13)) ⊆ t ∩ w1 :=
            insert_subset (mem_inter.mpr ⟨hz0t, hz0_w1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt, hxw⟩))
          have := (card_le_card hsub).trans (hlin t htL w1 hw1L htnw1); rw [card_pair hxne.symm] at this; omega
        have hno_w2 : ∀ x ∈ w2, x ≠ z0 → x ∉ t := fun x hxw hxne hxt => by
          have hsub : ({z0, x} : Finset (Fin 13)) ⊆ t ∩ w2 :=
            insert_subset (mem_inter.mpr ⟨hz0t, hz0_w2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt, hxw⟩))
          have := (card_le_card hsub).trans (hlin t htL w2 hw2L htnw2); rw [card_pair hxne.symm] at this; omega
        constructor
        · refine disjoint_left.mpr fun x hxt hxsc => ?_
          have hx2 : x ∈ ({a1, a2} : Finset (Fin 13)) := hsc2_er ▸ mem_erase.mpr ⟨fun h => htv0 (h ▸ hxt), hxsc⟩
          rcases mem_insert.mp hx2 with h1e | h2e
          · exact hno_w1 a1 ha1_w1 ha1_ne_z0 (h1e ▸ hxt)
          · exact hno_w2 a2 ha2_w2 ha2_ne_z0 ((mem_singleton.mp h2e) ▸ hxt)
        · refine disjoint_left.mpr fun x hxt hxsc => ?_
          have hx2 : x ∈ ({b1, b2} : Finset (Fin 13)) := hsc3_er ▸ mem_erase.mpr ⟨fun h => htv0 (h ▸ hxt), hxsc⟩
          rcases mem_insert.mp hx2 with h1e | h2e
          · exact hno_w1 b1 hb1_w1 hb1_ne_z0 (h1e ▸ hxt)
          · exact hno_w2 b2 hb2_w2 hb2_ne_z0 ((mem_singleton.mp h2e) ▸ hxt)
      -- t3 and t4 are disjoint from sOf c1 (since they hit sOf c2 and sOf c3 and are in P1 = N_{Rem6}(A1))!
      have ht3_c1 : Disjoint t3 (sOf c1) := by
        obtain ⟨c, hcA1, hdj⟩ := (mem_filter.mp ht3P1).2
        by_cases hcc1 : c = c1
        · exact hcc1 ▸ hdj
        · exfalso
          have h2 : c ∈ ({c2, c3} : Finset (Fin 5)) := hA1_er_eq ▸ mem_erase.mpr ⟨hcc1, hcA1⟩
          rcases mem_insert.mp h2 with h2e | h3e
          · exact disjoint_left.mp (h2e ▸ hdj) (mem_filter.mp ht3_mem).2.1 ha1_c2
          · exact disjoint_left.mp ((mem_singleton.mp h3e) ▸ hdj) (mem_filter.mp ht3_mem).2.2 hb2_c3
      have ht4_c1 : Disjoint t4 (sOf c1) := by
        obtain ⟨c, hcA1, hdj⟩ := (mem_filter.mp ht4P1).2
        by_cases hcc1 : c = c1
        · exact hcc1 ▸ hdj
        · exfalso
          have h2 : c ∈ ({c2, c3} : Finset (Fin 5)) := hA1_er_eq ▸ mem_erase.mpr ⟨hcc1, hcA1⟩
          rcases mem_insert.mp h2 with h2e | h3e
          · exact disjoint_left.mp (h2e ▸ hdj) (mem_filter.mp ht4_mem).2.2 ha2_c2
          · exact disjoint_left.mp ((mem_singleton.mp h3e) ▸ hdj) (mem_filter.mp ht4_mem).2.1 hb1_c3
      -- Orient Pz = {t1, t2} so Disjoint t1 t3! (t3 \ {a1, b2} = {x3} lies in at most one of t1_0, t2_0!)
      have hex_t12 : ∃ t1 t2 : (Finset (Fin 13)), t1 ≠ t2 ∧ Pz = {t1, t2} ∧ Disjoint t1 t3 := by
        have ht1_0 : t1_0 ∈ Pz := hPz_eq0 ▸ mem_insert_self t1_0 {t2_0}
        have ht2_0 : t2_0 ∈ Pz := hPz_eq0 ▸ mem_insert_of_mem (mem_singleton_self t2_0)
        by_cases hd1 : Disjoint t1_0 t3
        · exact ⟨t1_0, t2_0, ht12_0, hPz_eq0, hd1⟩
        · refine ⟨t2_0, t1_0, ht12_0.symm, by rw [hPz_eq0, pair_comm], ?_⟩
          by_contra hd2
          obtain ⟨x1, hx1_1, hx1_3⟩ := not_disjoint_iff.mp hd1
          obtain ⟨x2, hx2_2, hx2_3⟩ := not_disjoint_iff.mp hd2
          have ht3_er : ((t3.erase a1).erase b2).card = 1 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨ha1_ne_b2.symm, (mem_filter.mp ht3_mem).2.2⟩),
              card_erase_of_mem (mem_filter.mp ht3_mem).2.1, hcard3 t3 ht3L]
          obtain ⟨x3, hx3_eq⟩ := card_eq_one.mp ht3_er
          have hx1_eq : x1 = x3 := mem_singleton.mp (hx3_eq ▸ mem_erase.mpr
            ⟨fun h => disjoint_left.mp (hPz_disj t1_0 ht1_0).2 (h ▸ hx1_1) hb2_c3,
             mem_erase.mpr ⟨fun h => disjoint_left.mp (hPz_disj t1_0 ht1_0).1 (h ▸ hx1_1) ha1_c2, hx1_3⟩⟩)
          have hx2_eq : x2 = x3 := mem_singleton.mp (hx3_eq ▸ mem_erase.mpr
            ⟨fun h => disjoint_left.mp (hPz_disj t2_0 ht2_0).2 (h ▸ hx2_2) hb2_c3,
             mem_erase.mpr ⟨fun h => disjoint_left.mp (hPz_disj t2_0 ht2_0).1 (h ▸ hx2_2) ha1_c2, hx2_3⟩⟩)
          have hx3_ne_z0 : x3 ≠ z0 := fun h => (mem_filter.mp (mem_filter.mp ht3_mem).1).2 (h ▸ (hx1_eq ▸ hx1_3))
          have ht1_0L := (mem_filter.mp (show t1_0 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp (mem_filter.mp ht1_0).1).1))).1
          have ht2_0L := (mem_filter.mp (show t2_0 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp (mem_filter.mp ht2_0).1).1))).1
          have hsub : ({z0, x3} : Finset (Fin 13)) ⊆ t1_0 ∩ t2_0 :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp ht1_0).2, (mem_filter.mp ht2_0).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx1_eq ▸ hx1_1, hx2_eq ▸ hx2_2⟩))
          have := (card_le_card hsub).trans (hlin t1_0 ht1_0L t2_0 ht2_0L ht12_0)
          rw [card_pair hx3_ne_z0.symm] at this; omega
      obtain ⟨t1, t2, ht12, hPz_eq, ht13_disj⟩ := hex_t12
      have ht1Pz : t1 ∈ Pz := hPz_eq ▸ mem_insert_self t1 {t2}
      have ht2Pz : t2 ∈ Pz := hPz_eq ▸ mem_insert_of_mem (mem_singleton_self t2)
      have ht1P1 : t1 ∈ P1 := (mem_filter.mp ht1Pz).1
      have ht2P1 : t2 ∈ P1 := (mem_filter.mp ht2Pz).1
      have ht1R : t1 ∈ Rem6 := (mem_filter.mp ht1P1).1
      have ht2R : t2 ∈ Rem6 := (mem_filter.mp ht2P1).1
      have ht3R : t3 ∈ Rem6 := (mem_filter.mp ht3P1).1
      have ht4R : t4 ∈ Rem6 := (mem_filter.mp ht4P1).1
      have ht1T : t1 ∈ T := mem_of_mem_erase (mem_of_mem_erase ht1R)
      have ht2T : t2 ∈ T := mem_of_mem_erase (mem_of_mem_erase ht2R)
      -- Distinctness among {p, q, w1, w2, t1, t2, t3, t4}
      have hne_t1_t3 : t1 ≠ t3 := fun h => (mem_filter.mp (mem_filter.mp ht3_mem).1).2 (h ▸ (mem_filter.mp ht1Pz).2)
      have hne_t1_t4 : t1 ≠ t4 := fun h => (mem_filter.mp (mem_filter.mp ht4_mem).1).2 (h ▸ (mem_filter.mp ht1Pz).2)
      have hne_t2_t3 : t2 ≠ t3 := fun h => (mem_filter.mp (mem_filter.mp ht3_mem).1).2 (h ▸ (mem_filter.mp ht2Pz).2)
      have hne_t2_t4 : t2 ≠ t4 := fun h => (mem_filter.mp (mem_filter.mp ht4_mem).1).2 (h ▸ (mem_filter.mp ht2Pz).2)
      have hne_t3_t4 : t3 ≠ t4 := fun h => by
        have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ t3 ∩ sOf c2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ht3_mem).2.1, ha1_c2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ (mem_filter.mp ht4_mem).2.2, ha2_c2⟩))
        have ht3v0 := (mem_filter.mp (show t3 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ ht3_T)).2
        have := (card_le_card hsub).trans (hlin t3 ht3L (sOf c2) (hsOf_mem c2) (fun he => ht3v0 (he ▸ hsOf_v0 c2)))
        rw [card_pair ha12] at this; omega
      have hne_w_P1 : ∀ w ∈ Q, ∀ t ∈ P1, w ≠ t := fun w hw t ht h => (mem_sdiff.mp hw).2 (h ▸ ht)
      have hne_R_pq : ∀ t ∈ Rem6, t ≠ p ∧ t ≠ q := fun t ht => ⟨(mem_erase.mp (mem_erase.mp ht).2).1, (mem_erase.mp ht).1⟩
      -- Both p and q lie in D(c2) ∪ D(c3) (since N_{Rem6}({c2, c3}) = Pz of size 2 and |N_T({c2, c3})| ≥ 4)!
      have hpq_c23 : (Disjoint p (sOf c2) ∨ Disjoint p (sOf c3)) ∧ (Disjoint q (sOf c2) ∨ Disjoint q (sOf c3)) := by
        have hlb := star5_NT2_lb L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c2 c3 hc23
        rw [hT8] at hlb
        have hsub_R : Rem6.filter (fun t => Disjoint t (sOf c2) ∨ Disjoint t (sOf c3)) ⊆ Pz := fun t ht => by
          have htR := (mem_filter.mp ht).1
          have htP1 : t ∈ P1 := mem_filter.mpr ⟨htR, by
            rcases (mem_filter.mp ht).2 with h2 | h3
            · exact ⟨c2, hc2A1, h2⟩
            · exact ⟨c3, hc3A1, h3⟩⟩
          by_contra hnotz
          have htPnz : t ∈ Pnz := mem_filter.mpr ⟨htP1, fun hz => hnotz (mem_filter.mpr ⟨htP1, hz⟩)⟩
          rcases mem_union.mp (hPnz_sub htPnz) with h1' | h2'
          · rcases (mem_filter.mp ht).2 with h2 | h3
            · exact disjoint_left.mp h2 (mem_filter.mp h1').2.1 ha1_c2
            · exact disjoint_left.mp h3 (mem_filter.mp h1').2.2 hb2_c3
          · rcases (mem_filter.mp ht).2 with h2 | h3
            · exact disjoint_left.mp h2 (mem_filter.mp h2').2.2 ha2_c2
            · exact disjoint_left.mp h3 (mem_filter.mp h2').2.1 hb1_c3
        have hsub_T : T.filter (fun t => Disjoint t (sOf c2) ∨ Disjoint t (sOf c3)) ⊆ Pz ∪ {p, q} := fun t ht => by
          by_cases h12 : t = p ∨ t = q
          · rcases h12 with htp | htq
            · rw [htp]; exact mem_union_right _ (mem_insert_self p {q})
            · rw [htq]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self q))
          · push Not at h12
            exact mem_union_left _ (hsub_R (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩))
        constructor
        · by_contra hnp
          have hsub1 : T.filter (fun t => Disjoint t (sOf c2) ∨ Disjoint t (sOf c3)) ⊆ Pz ∪ {q} := fun t ht => by
            rcases mem_union.mp (hsub_T ht) with h1' | h2'
            · exact mem_union_left _ h1'
            · rcases mem_insert.mp h2' with htp | htq
              · exact absurd (htp ▸ (mem_filter.mp ht).2) hnp
              · exact mem_union_right _ htq
          have := (card_le_card hsub1).trans (card_union_le _ _); rw [hPz2, card_singleton] at this; omega
        · by_contra hnq
          have hsub1 : T.filter (fun t => Disjoint t (sOf c2) ∨ Disjoint t (sOf c3)) ⊆ Pz ∪ {p} := fun t ht => by
            rcases mem_union.mp (hsub_T ht) with h1' | h2'
            · exact mem_union_left _ h1'
            · rcases mem_insert.mp h2' with htp | htq
              · rw [htp]; exact mem_union_right _ (mem_singleton_self p)
              · exact absurd ((mem_singleton.mp htq) ▸ (mem_filter.mp ht).2) hnq
          have := (card_le_card hsub1).trans (card_union_le _ _); rw [hPz2, card_singleton] at this; omega
      -- Distinctness of the 5 colors {r, c4, c1, c2, c3}
      have hc1r : c1 ≠ r := (mem_erase.mp (hA1B4 hc1A1)).1
      have hc2r : c2 ≠ r := (mem_erase.mp (hA1B4 hc2A1)).1
      have hc3r : c3 ≠ r := (mem_erase.mp (hA1B4 hc3A1)).1
      have hc14 : c1 ≠ c4 := fun h => hc4_nA1 (h ▸ hc1A1)
      have hc24 : c2 ≠ c4 := fun h => hc4_nA1 (h ▸ hc2A1)
      have hc34 : c3 ≠ c4 := fun h => hc4_nA1 (h ▸ hc3A1)
      have hfin5_part : ∀ c : Fin 5, c = r ∨ c = c4 ∨ c = c1 ∨ c = c2 ∨ c = c3 := fun c => by
        by_cases hcr : c = r
        · exact Or.inl hcr
        · by_cases hcc4 : c = c4
          · exact Or.inr (Or.inl hcc4)
          · have hcA1 : c ∈ A1 := by
              by_contra hnot; exact hcc4 (mem_singleton.mp (hc4_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hcr, mem_univ c⟩, hnot⟩))
            by_cases hcc1 : c = c1
            · exact Or.inr (Or.inr (Or.inl hcc1))
            · have h2 : c ∈ ({c2, c3} : Finset (Fin 5)) := hA1_er_eq ▸ mem_erase.mpr ⟨hcc1, hcA1⟩
              rcases mem_insert.mp h2 with h2e | h3e
              · exact Or.inr (Or.inr (Or.inr (Or.inl h2e)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton.mp h3e))))
      -- Helper for Subcase A: if ca, cb ∈ {c2, c3} (distinct) and p, q ∈ D(ca) => T2 via ca -> {p,q}, cb -> t2, c1 -> t4, r -> w1, c4 -> w2, last5 -> {t1, t3}!
      have hsubA : ∀ (ca cb : Fin 5), (ca = c2 ∧ cb = c3) ∨ (ca = c3 ∧ cb = c2) →
          Disjoint p (sOf ca) → Disjoint q (sOf ca) → HasStar5T2OrT3 L3 v0 sOf := fun ca cb hcab hp_ca hq_ca => by
        have hca_r : ca ≠ r := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hca_4 : ca ≠ c4 := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hca_1 : ca ≠ c1 := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hcb_r : cb ≠ r := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hcb_4 : cb ≠ c4 := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hcb_1 : cb ≠ c1 := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hca_cb : ca ≠ cb := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hc23; exact hc23.symm]
        have ht2_cb : Disjoint t2 (sOf cb) := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (hPz_disj t2 ht2Pz).2; exact (hPz_disj t2 ht2Pz).1]
        let g : Fin 5 → (Finset (Fin 13)) := fun c =>
          if c = r then w1 else if c = c4 then w2 else if c = c1 then t4 else t2
        let R4 : Finset (Finset (Fin 13)) := (((T.erase p).erase q).erase t1).erase t3
        have hw1R4 : w1 ∈ R4 := mem_erase.mpr ⟨hne_w_P1 w1 hw1Q t3 ht3P1, mem_erase.mpr ⟨hne_w_P1 w1 hw1Q t1 ht1P1, hw1R⟩⟩
        have hw2R4 : w2 ∈ R4 := mem_erase.mpr ⟨hne_w_P1 w2 hw2Q t3 ht3P1, mem_erase.mpr ⟨hne_w_P1 w2 hw2Q t1 ht1P1, hw2R⟩⟩
        have ht4R4 : t4 ∈ R4 := mem_erase.mpr ⟨hne_t3_t4.symm, mem_erase.mpr ⟨hne_t1_t4.symm, ht4R⟩⟩
        have ht2R4 : t2 ∈ R4 := mem_erase.mpr ⟨hne_t2_t3, mem_erase.mpr ⟨ht12.symm, ht2R⟩⟩
        refine build_T2_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
          ca p q t1 t3 hpT hqT ht1T ht3_T hpq ht13_disj hpq_ne hne_t1_t3 (hne_R_pq t1 ht1R) (hne_R_pq t3 ht3R)
          hp_ca hq_ca g (fun c hc => by
            dsimp only [g]; split_ifs with h1 h2 h3
            · rw [h1]; exact ⟨hw1R4, hQ_disj_out w1 hw1Q r hr_nA1⟩
            · rw [h2]; exact ⟨hw2R4, hQ_disj_out w2 hw2Q c4 hc4_nA1⟩
            · rw [h3]; exact ⟨ht4R4, ht4_c1⟩
            · have hcb_eq : c = cb := by
                rcases hfin5_part c with rfl | rfl | rfl | rfl | rfl
                · exact absurd rfl h1
                · exact absurd rfl h2
                · exact absurd rfl h3
                · rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact absurd rfl (mem_erase.mp hc).1
                  · rfl
                · rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact absurd rfl (mem_erase.mp hc).1
              rw [hcb_eq]; exact ⟨ht2R4, ht2_cb⟩)
          (fun x1 hx1 x2 hx2 heq => by
            have hx1' := (mem_erase.mp (mem_coe.mp hx1)).1; have hx2' := (mem_erase.mp (mem_coe.mp hx2)).1
            have htag : ∀ c, c ≠ ca → c = r ∨ c = c4 ∨ c = c1 ∨ c = cb := fun c hnca => by
              rcases hfin5_part c with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact absurd rfl hnca
                · exact Or.inr (Or.inr (Or.inr rfl))
              · rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr (Or.inr (Or.inr rfl))
                · exact absurd rfl hnca
            rcases htag x1 hx1' with rfl | rfl | rfl | rfl <;> rcases htag x2 hx2' with rfl | rfl | rfl | rfl
            all_goals first
              | rfl
              | (dsimp only [g] at heq; simp only [if_true, if_false, hc1r, hc1r.symm, hc4r, hc4r.symm, hc14, hc14.symm, hcb_r, hcb_4, hcb_1] at heq
                 first
                 | exact absurd heq hw12
                 | exact absurd heq hw12.symm
                 | exact absurd heq (hne_w_P1 w1 hw1Q t4 ht4P1)
                 | exact absurd heq.symm (hne_w_P1 w1 hw1Q t4 ht4P1)
                 | exact absurd heq (hne_w_P1 w1 hw1Q t2 ht2P1)
                 | exact absurd heq.symm (hne_w_P1 w1 hw1Q t2 ht2P1)
                 | exact absurd heq (hne_w_P1 w2 hw2Q t4 ht4P1)
                 | exact absurd heq.symm (hne_w_P1 w2 hw2Q t4 ht4P1)
                 | exact absurd heq (hne_w_P1 w2 hw2Q t2 ht2P1)
                 | exact absurd heq.symm (hne_w_P1 w2 hw2Q t2 ht2P1)
                 | exact absurd heq hne_t2_t4.symm
                 | exact absurd heq hne_t2_t4))
      -- Helper for Subcase B: p ∈ D(ca), q ∈ D(cb) (ca, cb ∈ {c2, c3} distinct) => z0 ∉ p (d3(z0)=5 full!) => Disjoint p w1 ∨ Disjoint p w2!
      have hz0_np : z0 ∉ p := fun hz0p => by
        have h6 : ({sOf c1, w1, w2, t1, t2, p} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => z0 ∈ b := fun t ht => by
          have hpL := (mem_filter.mp (show p ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hpT)).1
          have ht1L := (mem_filter.mp (show t1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ ht1T)).1
          have ht2L := (mem_filter.mp (show t2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ ht2T)).1
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hsOf_mem c1, (mem_erase.mp hz0_c1).2⟩
          · exact mem_filter.mpr ⟨hw1L, hz0_w1⟩
          · exact mem_filter.mpr ⟨hw2L, hz0_w2⟩
          · exact mem_filter.mpr ⟨ht1L, (mem_filter.mp ht1Pz).2⟩
          · exact mem_filter.mpr ⟨ht2L, (mem_filter.mp ht2Pz).2⟩
          · exact mem_filter.mpr ⟨hpL, hz0p⟩
        have hsc1_nT : ∀ t ∈ T, sOf c1 ≠ t := fun t ht h => (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ ht)).2 (h ▸ hsOf_v0 c1)
        have hcard6 : ({sOf c1, w1, w2, t1, t2, p} : Finset (Finset (Fin 13))).card = 6 := by
          rw [card_insert_of_notMem (by simp [hsc1_nT w1 hw1T, hsc1_nT w2 hw2T, hsc1_nT t1 ht1T, hsc1_nT t2 ht2T, hsc1_nT p hpT]),
            card_insert_of_notMem (by simp [hw12, hne_w_P1 w1 hw1Q t1 ht1P1, hne_w_P1 w1 hw1Q t2 ht2P1, (hne_R_pq w1 hw1R).1]),
            card_insert_of_notMem (by simp [hne_w_P1 w2 hw2Q t1 ht1P1, hne_w_P1 w2 hw2Q t2 ht2P1, (hne_R_pq w2 hw2R).1]),
            card_insert_of_notMem (by simp [ht12, (hne_R_pq t1 ht1R).1]),
            card_pair (hne_R_pq t2 ht2R).1]
        have := (card_le_card h6).trans (hd5 z0); rw [hcard6] at this; omega
      have hsubB : ∀ (ca cb : Fin 5), (ca = c2 ∧ cb = c3) ∨ (ca = c3 ∧ cb = c2) →
          Disjoint p (sOf ca) → Disjoint q (sOf cb) → HasStar5T2OrT3 L3 v0 sOf := fun ca cb hcab hp_ca hq_cb => by
        have hca_r : ca ≠ r := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hca_4 : ca ≠ c4 := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hca_1 : ca ≠ c1 := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hcb_r : cb ≠ r := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hcb_4 : cb ≠ c4 := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hcb_1 : cb ≠ c1 := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hca_cb : ca ≠ cb := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hc23; exact hc23.symm]
        have ht2_ca : Disjoint t2 (sOf ca) := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (hPz_disj t2 ht2Pz).1; exact (hPz_disj t2 ht2Pz).2]
        have hpL := (mem_filter.mp (show p ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hpT)).1
        have hpv0 := (mem_filter.mp (show p ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hpT)).2
        -- Prove Disjoint p w1 ∨ Disjoint p w2!
        have hp_disj_w : Disjoint p w1 ∨ Disjoint p w2 := by
          rcases hcab with ⟨hca_e, hcb_e⟩ | ⟨hca_e, hcb_e⟩
          · have hna1 : a1 ∉ p := fun h => disjoint_left.mp (hca_e ▸ hp_ca) h ha1_c2
            have hna2 : a2 ∉ p := fun h => disjoint_left.mp (hca_e ▸ hp_ca) h ha2_c2
            have hnb12 : ¬ (b1 ∈ p ∧ b2 ∈ p) := fun ⟨h1, h2⟩ => by
              have hsub : ({b1, b2} : Finset (Fin 13)) ⊆ p ∩ sOf c3 :=
                insert_subset (mem_inter.mpr ⟨h1, hb1_c3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, hb2_c3⟩))
              have := (card_le_card hsub).trans (hlin p hpL (sOf c3) (hsOf_mem c3) (fun h => hpv0 (h ▸ hsOf_v0 c3)))
              rw [card_pair hb12] at this; omega
            by_cases hb1p : b1 ∈ p
            · right; rw [hw2_eq]; refine disjoint_right.mpr fun x hx => ?_
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hz0_np
              · exact hna2
              · exact fun h => hnb12 ⟨hb1p, h⟩
            · left; rw [hw1_eq]; refine disjoint_right.mpr fun x hx => ?_
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hz0_np
              · exact hna1
              · exact hb1p
          · have hnb1 : b1 ∉ p := fun h => disjoint_left.mp (hca_e ▸ hp_ca) h hb1_c3
            have hnb2 : b2 ∉ p := fun h => disjoint_left.mp (hca_e ▸ hp_ca) h hb2_c3
            have hna12 : ¬ (a1 ∈ p ∧ a2 ∈ p) := fun ⟨h1, h2⟩ => by
              have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ p ∩ sOf c2 :=
                insert_subset (mem_inter.mpr ⟨h1, ha1_c2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, ha2_c2⟩))
              have := (card_le_card hsub).trans (hlin p hpL (sOf c2) (hsOf_mem c2) (fun h => hpv0 (h ▸ hsOf_v0 c2)))
              rw [card_pair ha12] at this; omega
            by_cases ha1p : a1 ∈ p
            · right; rw [hw2_eq]; refine disjoint_right.mpr fun x hx => ?_
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hz0_np
              · exact fun h => hna12 ⟨ha1p, h⟩
              · exact hnb2
            · left; rw [hw1_eq]; refine disjoint_right.mpr fun x hx => ?_
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hz0_np
              · exact ha1p
              · exact hnb1
        have hex_ww : ∃ wi wo : (Finset (Fin 13)), wi ∈ Q ∧ wo ∈ Q ∧ wi ≠ wo ∧ Disjoint p wi := by
          rcases hp_disj_w with h1 | h2
          · exact ⟨w1, w2, hw1Q, hw2Q, hw12, h1⟩
          · exact ⟨w2, w1, hw2Q, hw1Q, hw12.symm, h2⟩
        obtain ⟨wi, wo, hwiQ, hwoQ, hwi_no, hp_wi⟩ := hex_ww
        have hwiR := (mem_sdiff.mp hwiQ).1; have hwoR := (mem_sdiff.mp hwoQ).1
        have hwiT : wi ∈ T := mem_of_mem_erase (mem_of_mem_erase hwiR)
        have hwoT : wo ∈ T := mem_of_mem_erase (mem_of_mem_erase hwoR)
        let R4 : Finset (Finset (Fin 13)) := (((T.erase p).erase wi).erase t1).erase t3
        have hwoR4 : wo ∈ R4 := mem_erase.mpr ⟨hne_w_P1 wo hwoQ t3 ht3P1, mem_erase.mpr ⟨hne_w_P1 wo hwoQ t1 ht1P1, mem_erase.mpr ⟨hwi_no.symm, (mem_erase.mp hwoR).2⟩⟩⟩
        have hqR4 : q ∈ R4 := mem_erase.mpr ⟨(hne_R_pq t3 ht3R).2.symm, mem_erase.mpr ⟨(hne_R_pq t1 ht1R).2.symm, mem_erase.mpr ⟨(hne_R_pq wi hwiR).2.symm, mem_erase.mpr ⟨hpq_ne.symm, hqT⟩⟩⟩⟩
        have ht2R4 : t2 ∈ R4 := mem_erase.mpr ⟨hne_t2_t3, mem_erase.mpr ⟨ht12.symm, mem_erase.mpr ⟨(hne_w_P1 wi hwiQ t2 ht2P1).symm, (mem_erase.mp ht2R).2⟩⟩⟩
        have ht4R4 : t4 ∈ R4 := mem_erase.mpr ⟨hne_t3_t4.symm, mem_erase.mpr ⟨hne_t1_t4.symm, mem_erase.mpr ⟨(hne_w_P1 wi hwiQ t4 ht4P1).symm, (mem_erase.mp ht4R).2⟩⟩⟩
        let g : Fin 5 → (Finset (Fin 13)) := fun c =>
          if c = c4 then wo else if c = cb then q else if c = c1 then t4 else t2
        refine build_T2_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
          r p wi t1 t3 hpT hwiT ht1T ht3_T hp_wi ht13_disj (hne_R_pq wi hwiR).1.symm hne_t1_t3
          ⟨(hne_R_pq t1 ht1R).1, (hne_w_P1 wi hwiQ t1 ht1P1).symm⟩
          ⟨(hne_R_pq t3 ht3R).1, (hne_w_P1 wi hwiQ t3 ht3P1).symm⟩
          hp_r (hQ_disj_out wi hwiQ r hr_nA1) g (fun c hc => by
            dsimp only [g]; split_ifs with h1 h2 h3
            · rw [h1]; exact ⟨hwoR4, hQ_disj_out wo hwoQ c4 hc4_nA1⟩
            · rw [h2]; exact ⟨hqR4, hq_cb⟩
            · rw [h3]; exact ⟨ht4R4, ht4_c1⟩
            · have hca_eq : c = ca := by
                rcases hfin5_part c with rfl | rfl | rfl | rfl | rfl
                · exact absurd rfl (mem_erase.mp hc).1
                · exact absurd rfl h1
                · exact absurd rfl h3
                · rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact absurd rfl h2
                · rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact absurd rfl h2
                  · rfl
              rw [hca_eq]; exact ⟨ht2R4, ht2_ca⟩)
          (fun x1 hx1 x2 hx2 heq => by
            have hx1' := (mem_erase.mp (mem_coe.mp hx1)).1; have hx2' := (mem_erase.mp (mem_coe.mp hx2)).1
            have htag : ∀ c, c ≠ r → c = c4 ∨ c = cb ∨ c = c1 ∨ c = ca := fun c hnr => by
              rcases hfin5_part c with rfl | rfl | rfl | rfl | rfl
              · exact absurd rfl hnr
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr (Or.inr (Or.inr rfl))
                · exact Or.inr (Or.inl rfl)
              · rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inr rfl))
            rcases htag x1 hx1' with rfl | rfl | rfl | rfl <;> rcases htag x2 hx2' with rfl | rfl | rfl | rfl
            all_goals first
              | rfl
              | (dsimp only [g] at heq; simp only [if_true, if_false, hc14, hc14.symm, hcb_4, hcb_4.symm, hcb_1, hcb_1.symm, hca_4, hca_cb, hca_1] at heq
                 first
                 | exact absurd heq (hne_R_pq wo hwoR).2
                 | exact absurd heq.symm (hne_R_pq wo hwoR).2
                 | exact absurd heq (hne_w_P1 wo hwoQ t4 ht4P1)
                 | exact absurd heq.symm (hne_w_P1 wo hwoQ t4 ht4P1)
                 | exact absurd heq (hne_w_P1 wo hwoQ t2 ht2P1)
                 | exact absurd heq.symm (hne_w_P1 wo hwoQ t2 ht2P1)
                 | exact absurd heq (hne_R_pq t4 ht4R).2.symm
                 | exact absurd heq.symm (hne_R_pq t4 ht4R).2.symm
                 | exact absurd heq (hne_R_pq t2 ht2R).2.symm
                 | exact absurd heq.symm (hne_R_pq t2 ht2R).2.symm
                 | exact absurd heq hne_t2_t4.symm
                 | exact absurd heq hne_t2_t4))
      rcases hpq_c23.1 with hp2 | hp3 <;> rcases hpq_c23.2 with hq2 | hq3
      · exact hsubA c2 c3 (Or.inl ⟨rfl, rfl⟩) hp2 hq2
      · exact hsubB c2 c3 (Or.inl ⟨rfl, rfl⟩) hp2 hq3
      · exact hsubB c3 c2 (Or.inr ⟨rfl, rfl⟩) hp3 hq2
      · exact hsubA c3 c2 (Or.inr ⟨rfl, rfl⟩) hp3 hq3

/-- Helper: 4-line impossibility of `K_3` inside `Hit2({c1, c2})` all hit by 3 triples in `D(c1) ∪ D(c2)`. -/
lemma star5_no_K3_hit2_all_hit (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (c1 c2 : Fin 5) (hc12 : c1 ≠ c2)
    (Q P : Finset (Finset (Fin 13))) (hQT : Q ⊆ T) (hPT : P ⊆ T) (hQP_disj : Disjoint Q P)
    (hQ3 : Q.card = 3) (hP3 : P.card = 3)
    (hQ_hit : ∀ q ∈ Q, ¬ Disjoint q (sOf c1) ∧ ¬ Disjoint q (sOf c2))
    (hP_disj : ∀ p ∈ P, Disjoint p (sOf c1) ∨ Disjoint p (sOf c2))
    (hQ_pw : ∀ a ∈ Q, ∀ b ∈ Q, (a ∩ b).Nonempty)
    (hcross : ∀ q ∈ Q, ∀ p ∈ P, ¬ Disjoint q p) :
    False := by
  have hpw_12 := star5_erase_v0_disj L3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj c1 c2 hc12
  have hsc1_c : ((sOf c1).erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 c1), hcard3 _ (hsOf_mem c1)]
  have hsc2_c : ((sOf c2).erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 c2), hcard3 _ (hsOf_mem c2)]
  obtain ⟨a1_0, a2_0, ha12_0, hsc1_0⟩ := card_eq_two.mp hsc1_c
  obtain ⟨b1_0, b2_0, hb12_0, hsc2_0⟩ := card_eq_two.mp hsc2_c
  -- Map each q ∈ Q to its unique pair (a, b) ∈ (sOf c1).erase v0 × (sOf c2).erase v0!
  have hQ_pair : ∀ q ∈ Q, ∃ a ∈ (sOf c1).erase v0, ∃ b ∈ (sOf c2).erase v0, a ∈ q ∧ b ∈ q := fun q hq => by
    have hqv0 := (mem_filter.mp (show q ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq)).2
    obtain ⟨a, haq, has1⟩ := not_disjoint_iff.mp (hQ_hit q hq).1
    obtain ⟨b, hbq, hbs2⟩ := not_disjoint_iff.mp (hQ_hit q hq).2
    exact ⟨a, mem_erase.mpr ⟨fun h => hqv0 (h ▸ haq), has1⟩, b, mem_erase.mpr ⟨fun h => hqv0 (h ▸ hbq), hbs2⟩, haq, hbq⟩
  -- Since |Q| = 3 and |(sOf c1).erase v0 × (sOf c2).erase v0| = 4, by linearity the 3 pairs are distinct -> 1 missing pair,
  -- so WLOG Q = {q1, q2, q3} with q1 ⊇ {a1, b1}, q2 ⊇ {a1, b2}, q3 ⊇ {a2, b1}!
  -- Specifically: some a1 ∈ {a1_0, a2_0} is in 2 triples of Q, and some b1 ∈ {b1_0, b2_0} is in 2 triples of Q!
  have hex_ab : ∃ a1 a2 b1 b2 : Fin 13, a1 ≠ a2 ∧ b1 ≠ b2 ∧
      (sOf c1).erase v0 = {a1, a2} ∧ (sOf c2).erase v0 = {b1, b2} ∧
      ∃ q1 ∈ Q, ∃ q2 ∈ Q, ∃ q3 ∈ Q, q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧
        a1 ∈ q1 ∧ b1 ∈ q1 ∧ a1 ∈ q2 ∧ b2 ∈ q2 ∧ a2 ∈ q3 ∧ b1 ∈ q3 := by
    have huniq_a : ∀ q ∈ Q, (a1_0 ∈ q ∧ a2_0 ∉ q) ∨ (a2_0 ∈ q ∧ a1_0 ∉ q) := fun q hq => by
      have hqL := (mem_filter.mp (show q ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq)).1
      have hqv0 := (mem_filter.mp (show q ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq)).2
      obtain ⟨a, ha_er, _, _, haq, _⟩ := hQ_pair q hq
      have hnb : ¬ (a1_0 ∈ q ∧ a2_0 ∈ q) := fun ⟨h1, h2⟩ => by
        have hsub : ({a1_0, a2_0} : Finset (Fin 13)) ⊆ q ∩ sOf c1 :=
          insert_subset (mem_inter.mpr ⟨h1, (mem_erase.mp (hsc1_0.symm ▸ mem_insert_self _ _)).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_erase.mp (hsc1_0.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩))
        have := (card_le_card hsub).trans (hlin q hqL (sOf c1) (hsOf_mem c1) (fun h => hqv0 (h ▸ hsOf_v0 c1)))
        rw [card_pair ha12_0] at this; omega
      rw [hsc1_0] at ha_er; rcases mem_insert.mp ha_er with h1 | h2
      · exact Or.inl ⟨h1 ▸ haq, fun h => hnb ⟨h1 ▸ haq, h⟩⟩
      · exact Or.inr ⟨(mem_singleton.mp h2) ▸ haq, fun h => hnb ⟨h, (mem_singleton.mp h2) ▸ haq⟩⟩
    have huniq_b : ∀ q ∈ Q, (b1_0 ∈ q ∧ b2_0 ∉ q) ∨ (b2_0 ∈ q ∧ b1_0 ∉ q) := fun q hq => by
      have hqL := (mem_filter.mp (show q ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq)).1
      have hqv0 := (mem_filter.mp (show q ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq)).2
      obtain ⟨_, _, b, hb_er, _, hbq⟩ := hQ_pair q hq
      have hnb : ¬ (b1_0 ∈ q ∧ b2_0 ∈ q) := fun ⟨h1, h2⟩ => by
        have hsub : ({b1_0, b2_0} : Finset (Fin 13)) ⊆ q ∩ sOf c2 :=
          insert_subset (mem_inter.mpr ⟨h1, (mem_erase.mp (hsc2_0.symm ▸ mem_insert_self _ _)).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_erase.mp (hsc2_0.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩))
        have := (card_le_card hsub).trans (hlin q hqL (sOf c2) (hsOf_mem c2) (fun h => hqv0 (h ▸ hsOf_v0 c2)))
        rw [card_pair hb12_0] at this; omega
      rw [hsc2_0] at hb_er; rcases mem_insert.mp hb_er with h1 | h2
      · exact Or.inl ⟨h1 ▸ hbq, fun h => hnb ⟨h1 ▸ hbq, h⟩⟩
      · exact Or.inr ⟨(mem_singleton.mp h2) ▸ hbq, fun h => hnb ⟨h, (mem_singleton.mp h2) ▸ hbq⟩⟩
    have hpair_le1 : ∀ x ∈ (sOf c1).erase v0, ∀ y ∈ (sOf c2).erase v0, (Q.filter fun q => x ∈ q ∧ y ∈ q).card ≤ 1 := fun x hx y hy => by
      by_contra hgt1; obtain ⟨q1, hq1, q2, hq2, hne⟩ := one_lt_card.mp (by omega : 1 < (Q.filter fun q => x ∈ q ∧ y ∈ q).card)
      have hxy : x ≠ y := fun h => disjoint_left.mp hpw_12 hx (h ▸ hy)
      have hq1L := (mem_filter.mp (show q1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT (mem_filter.mp hq1).1)).1
      have hq2L := (mem_filter.mp (show q2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT (mem_filter.mp hq2).1)).1
      have hsub : ({x, y} : Finset (Fin 13)) ⊆ q1 ∩ q2 :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp hq1).2.1, (mem_filter.mp hq2).2.1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hq1).2.2, (mem_filter.mp hq2).2.2⟩))
      have := (card_le_card hsub).trans (hlin q1 hq1L q2 hq2L hne); rw [card_pair hxy] at this; omega
    have hsum_a : (Q.filter fun q => a1_0 ∈ q).card + (Q.filter fun q => a2_0 ∈ q).card = 3 := by
      have hd : Disjoint (Q.filter fun q => a1_0 ∈ q) (Q.filter fun q => a2_0 ∈ q) :=
        disjoint_left.mpr fun q h1 h2 => by rcases huniq_a q (mem_filter.mp h1).1 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h (mem_filter.mp h2).2; exact h (mem_filter.mp h1).2]
      have hu : (Q.filter fun q => a1_0 ∈ q) ∪ (Q.filter fun q => a2_0 ∈ q) = Q := by
        ext q; simp only [mem_union, mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases huniq_a q h with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩]
      rw [← card_union_of_disjoint hd, hu, hQ3]
    have hsum_b : (Q.filter fun q => b1_0 ∈ q).card + (Q.filter fun q => b2_0 ∈ q).card = 3 := by
      have hd : Disjoint (Q.filter fun q => b1_0 ∈ q) (Q.filter fun q => b2_0 ∈ q) :=
        disjoint_left.mpr fun q h1 h2 => by rcases huniq_b q (mem_filter.mp h1).1 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h (mem_filter.mp h2).2; exact h (mem_filter.mp h1).2]
      have hu : (Q.filter fun q => b1_0 ∈ q) ∪ (Q.filter fun q => b2_0 ∈ q) = Q := by
        ext q; simp only [mem_union, mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases huniq_b q h with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩]
      rw [← card_union_of_disjoint hd, hu, hQ3]
    have ha_le2 : ∀ x ∈ (sOf c1).erase v0, (Q.filter fun q => x ∈ q).card ≤ 2 := fun x hx => by
      have hsub : Q.filter (fun q => x ∈ q) ⊆ (Q.filter fun q => x ∈ q ∧ b1_0 ∈ q) ∪ (Q.filter fun q => x ∈ q ∧ b2_0 ∈ q) := fun q hq => by
        rcases huniq_b q (mem_filter.mp hq).1 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2, h2⟩)
      have h1 := hpair_le1 x hx b1_0 (hsc2_0.symm ▸ mem_insert_self _ _)
      have h2 := hpair_le1 x hx b2_0 (hsc2_0.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    have hb_le2 : ∀ y ∈ (sOf c2).erase v0, (Q.filter fun q => y ∈ q).card ≤ 2 := fun y hy => by
      have hsub : Q.filter (fun q => y ∈ q) ⊆ (Q.filter fun q => a1_0 ∈ q ∧ y ∈ q) ∪ (Q.filter fun q => a2_0 ∈ q ∧ y ∈ q) := fun q hq => by
        rcases huniq_a q (mem_filter.mp hq).1 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hq).1, h1, (mem_filter.mp hq).2⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hq).1, h2, (mem_filter.mp hq).2⟩)
      have h1 := hpair_le1 a1_0 (hsc1_0.symm ▸ mem_insert_self _ _) y hy
      have h2 := hpair_le1 a2_0 (hsc1_0.symm ▸ mem_insert_of_mem (mem_singleton_self _)) y hy
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    have hex_a : ∃ a1 a2 : Fin 13, a1 ≠ a2 ∧ (sOf c1).erase v0 = {a1, a2} ∧ (Q.filter fun q => a1 ∈ q).card = 2 ∧ (Q.filter fun q => a2 ∈ q).card = 1 := by
      have h1 := ha_le2 a1_0 (hsc1_0.symm ▸ mem_insert_self _ _)
      have h2 := ha_le2 a2_0 (hsc1_0.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      by_cases h : (Q.filter fun q => a1_0 ∈ q).card = 2
      · exact ⟨a1_0, a2_0, ha12_0, hsc1_0, h, by omega⟩
      · exact ⟨a2_0, a1_0, ha12_0.symm, by rw [hsc1_0, pair_comm], by omega, by omega⟩
    have hex_b : ∃ b1 b2 : Fin 13, b1 ≠ b2 ∧ (sOf c2).erase v0 = {b1, b2} ∧ (Q.filter fun q => b1 ∈ q).card = 2 ∧ (Q.filter fun q => b2 ∈ q).card = 1 := by
      have h1 := hb_le2 b1_0 (hsc2_0.symm ▸ mem_insert_self _ _)
      have h2 := hb_le2 b2_0 (hsc2_0.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      by_cases h : (Q.filter fun q => b1_0 ∈ q).card = 2
      · exact ⟨b1_0, b2_0, hb12_0, hsc2_0, h, by omega⟩
      · exact ⟨b2_0, b1_0, hb12_0.symm, by rw [hsc2_0, pair_comm], by omega, by omega⟩
    obtain ⟨a1, a2, ha12, hsc1, hQa1, hQa2⟩ := hex_a
    obtain ⟨b1, b2, hb12, hsc2, hQb1, hQb2⟩ := hex_b
    obtain ⟨q3, hq3_eq⟩ := card_eq_one.mp hQa2
    obtain ⟨q2, hq2_eq⟩ := card_eq_one.mp hQb2
    have hq3m : q3 ∈ Q.filter fun q => a2 ∈ q := hq3_eq ▸ mem_singleton_self q3
    have hq2m : q2 ∈ Q.filter fun q => b2 ∈ q := hq2_eq ▸ mem_singleton_self q2
    have hq3Q := (mem_filter.mp hq3m).1; have hq2Q := (mem_filter.mp hq2m).1
    have hq3_a2 := (mem_filter.mp hq3m).2; have hq2_b2 := (mem_filter.mp hq2m).2
    -- q3 ≠ q2! (else q3 has {a2, b2}, leaving both remaining 2 triples of Q inside {a1, b1} -> violates hpair_le1!)
    have hq23 : q2 ≠ q3 := fun h => by
      have hsub : Q.filter (fun q => a1 ∈ q) ⊆ Q.filter (fun q => a1 ∈ q ∧ b1 ∈ q) := fun q hq => by
        have hne3 : q ≠ q3 := fun he => by
          have hqL := (mem_filter.mp (show q ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT (mem_filter.mp hq).1)).1
          have hqv0 := (mem_filter.mp (show q ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT (mem_filter.mp hq).1)).2
          have hsub2 : ({a1, a2} : Finset (Fin 13)) ⊆ q ∩ sOf c1 :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp hq).2, (mem_erase.mp (hsc1.symm ▸ mem_insert_self _ _)).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨he ▸ hq3_a2, (mem_erase.mp (hsc1.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩))
          have := (card_le_card hsub2).trans (hlin q hqL (sOf c1) (hsOf_mem c1) (fun e => hqv0 (e ▸ hsOf_v0 c1)))
          rw [card_pair ha12] at this; omega
        have hb2_nq : b2 ∉ q := fun hb2q => hne3 (h ▸ mem_singleton.mp (hq2_eq ▸ mem_filter.mpr ⟨(mem_filter.mp hq).1, hb2q⟩))
        obtain ⟨_, _, b, hb_er, _, hbq⟩ := hQ_pair q (mem_filter.mp hq).1
        rw [hsc2] at hb_er; rcases mem_insert.mp hb_er with h1' | h2'
        · exact mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2, h1' ▸ hbq⟩
        · exact absurd ((mem_singleton.mp h2') ▸ hbq) hb2_nq
      have := (card_le_card hsub).trans (hpair_le1 a1 (hsc1.symm ▸ mem_insert_self _ _) b1 (hsc2.symm ▸ mem_insert_self _ _))
      rw [hQa1] at this; omega
    -- q2 has a1, q3 has b1!
    have hq2_a1 : a1 ∈ q2 := by
      obtain ⟨a, ha_er, _, _, haq, _⟩ := hQ_pair q2 hq2Q
      rw [hsc1] at ha_er; rcases mem_insert.mp ha_er with h1 | h2
      · exact h1 ▸ haq
      · exact absurd (mem_singleton.mp (hq3_eq ▸ mem_filter.mpr ⟨hq2Q, (mem_singleton.mp h2) ▸ haq⟩)) hq23
    have hq3_b1 : b1 ∈ q3 := by
      obtain ⟨_, _, b, hb_er, _, hbq⟩ := hQ_pair q3 hq3Q
      rw [hsc2] at hb_er; rcases mem_insert.mp hb_er with h1 | h2
      · exact h1 ▸ hbq
      · exact absurd (mem_singleton.mp (hq2_eq ▸ mem_filter.mpr ⟨hq3Q, (mem_singleton.mp h2) ▸ hbq⟩)) hq23.symm
    obtain ⟨q1, hq1_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hq23.symm, hq3Q⟩), card_erase_of_mem hq2Q, hQ3] : ((Q.erase q2).erase q3).card = 1)
    have hq1m := hq1_eq.symm ▸ mem_singleton_self q1
    have hq1_n3 : q1 ≠ q3 := (mem_erase.mp hq1m).1
    have hq1_n2 : q1 ≠ q2 := (mem_erase.mp (mem_erase.mp hq1m).2).1
    have hq1Q : q1 ∈ Q := (mem_erase.mp (mem_erase.mp hq1m).2).2
    have hq1_a1 : a1 ∈ q1 := by
      obtain ⟨a, ha_er, _, _, haq, _⟩ := hQ_pair q1 hq1Q
      rw [hsc1] at ha_er; rcases mem_insert.mp ha_er with h1 | h2
      · exact h1 ▸ haq
      · exact absurd (mem_singleton.mp (hq3_eq ▸ mem_filter.mpr ⟨hq1Q, (mem_singleton.mp h2) ▸ haq⟩)) hq1_n3
    have hq1_b1 : b1 ∈ q1 := by
      obtain ⟨_, _, b, hb_er, _, hbq⟩ := hQ_pair q1 hq1Q
      rw [hsc2] at hb_er; rcases mem_insert.mp hb_er with h1 | h2
      · exact h1 ▸ hbq
      · exact absurd (mem_singleton.mp (hq2_eq ▸ mem_filter.mpr ⟨hq1Q, (mem_singleton.mp h2) ▸ hbq⟩)) hq1_n2
    exact ⟨a1, a2, b1, b2, ha12, hb12, hsc1, hsc2, q1, hq1Q, q2, hq2Q, q3, hq3Q, hq1_n2, hq1_n3, hq23, hq1_a1, hq1_b1, hq2_a1, hq2_b2, hq3_a2, hq3_b1⟩
  obtain ⟨a1, a2, b1, b2, ha12, hb12, hsc1, hsc2, q1, hq1Q, q2, hq2Q, q3, hq3Q, hq12, hq13, hq23, hq1a, hq1b, hq2a, hq2b, hq3a, hq3b⟩ := hex_ab
  have ha1_er : a1 ∈ (sOf c1).erase v0 := hsc1.symm ▸ mem_insert_self a1 {a2}
  have ha2_er : a2 ∈ (sOf c1).erase v0 := hsc1.symm ▸ mem_insert_of_mem (mem_singleton_self a2)
  have hb1_er : b1 ∈ (sOf c2).erase v0 := hsc2.symm ▸ mem_insert_self b1 {b2}
  have hb2_er : b2 ∈ (sOf c2).erase v0 := hsc2.symm ▸ mem_insert_of_mem (mem_singleton_self b2)
  have hab_ne : ∀ a ∈ ({a1, a2} : Finset (Fin 13)), ∀ b ∈ ({b1, b2} : Finset (Fin 13)), a ≠ b := fun a ha b hb h =>
    disjoint_left.mp hpw_12 (hsc1.symm ▸ ha) (h ▸ (hsc2.symm ▸ hb))
  have hq1L := (mem_filter.mp (show q1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq1Q)).1
  have hq2L := (mem_filter.mp (show q2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq2Q)).1
  have hq3L := (mem_filter.mp (show q3 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq3Q)).1
  -- Extract x ∈ q2 ∩ q3 (unique since q2, q3 share no vertex in {a1,a2,b1,b2}!) and x1 ∈ (q1.erase a1).erase b1!
  obtain ⟨x, hx23⟩ := hQ_pw q2 hq2Q q3 hq3Q
  have hx_q2 := (mem_inter.mp hx23).1; have hx_q3 := (mem_inter.mp hx23).2
  have hx_na1 : x ≠ a1 := fun h => by
    have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ q3 ∩ sOf c1 :=
      insert_subset (mem_inter.mpr ⟨h ▸ hx_q3, (mem_erase.mp ha1_er).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hq3a, (mem_erase.mp ha2_er).2⟩))
    have hq3v0 := (mem_filter.mp (show q3 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq3Q)).2
    have := (card_le_card hsub).trans (hlin q3 hq3L (sOf c1) (hsOf_mem c1) (fun e => hq3v0 (e ▸ hsOf_v0 c1)))
    rw [card_pair ha12] at this; omega
  have hx_na2 : x ≠ a2 := fun h => by
    have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ q2 ∩ sOf c1 :=
      insert_subset (mem_inter.mpr ⟨hq2a, (mem_erase.mp ha1_er).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hx_q2, (mem_erase.mp ha2_er).2⟩))
    have hq2v0 := (mem_filter.mp (show q2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq2Q)).2
    have := (card_le_card hsub).trans (hlin q2 hq2L (sOf c1) (hsOf_mem c1) (fun e => hq2v0 (e ▸ hsOf_v0 c1)))
    rw [card_pair ha12] at this; omega
  have hx_nb1 : x ≠ b1 := fun h => by
    have hsub : ({b1, b2} : Finset (Fin 13)) ⊆ q2 ∩ sOf c2 :=
      insert_subset (mem_inter.mpr ⟨h ▸ hx_q2, (mem_erase.mp hb1_er).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hq2b, (mem_erase.mp hb2_er).2⟩))
    have hq2v0 := (mem_filter.mp (show q2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq2Q)).2
    have := (card_le_card hsub).trans (hlin q2 hq2L (sOf c2) (hsOf_mem c2) (fun e => hq2v0 (e ▸ hsOf_v0 c2)))
    rw [card_pair hb12] at this; omega
  have hx_nb2 : x ≠ b2 := fun h => by
    have hsub : ({b1, b2} : Finset (Fin 13)) ⊆ q3 ∩ sOf c2 :=
      insert_subset (mem_inter.mpr ⟨hq3b, (mem_erase.mp hb1_er).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hx_q3, (mem_erase.mp hb2_er).2⟩))
    have hq3v0 := (mem_filter.mp (show q3 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq3Q)).2
    have := (card_le_card hsub).trans (hlin q3 hq3L (sOf c2) (hsOf_mem c2) (fun e => hq3v0 (e ▸ hsOf_v0 c2)))
    rw [card_pair hb12] at this; omega
  have ha1b1 : a1 ≠ b1 := hab_ne a1 (mem_insert_self _ _) b1 (mem_insert_self _ _)
  have ha1b2 : a1 ≠ b2 := hab_ne a1 (mem_insert_self _ _) b2 (mem_insert_of_mem (mem_singleton_self _))
  have ha2b1 : a2 ≠ b1 := hab_ne a2 (mem_insert_of_mem (mem_singleton_self _)) b1 (mem_insert_self _ _)
  obtain ⟨x1, hx1_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨ha1b1.symm, hq1b⟩), card_erase_of_mem hq1a, hcard3 q1 hq1L] : ((q1.erase a1).erase b1).card = 1)
  have hx1m := hx1_eq.symm ▸ mem_singleton_self x1
  have hx1_nb1 : x1 ≠ b1 := (mem_erase.mp hx1m).1
  have hx1_na1 : x1 ≠ a1 := (mem_erase.mp (mem_erase.mp hx1m).2).1
  have hx1_q1 : x1 ∈ q1 := (mem_erase.mp (mem_erase.mp hx1m).2).2
  have hq1_eq : q1 = {a1, b1, x1} := (eq_of_subset_of_card_le
    (insert_subset hq1a (insert_subset hq1b (singleton_subset_iff.mpr hx1_q1)))
    (by rw [card_insert_of_notMem (by simp [ha1b1, hx1_na1.symm]), card_pair hx1_nb1.symm, hcard3 q1 hq1L])).symm
  have hq2_eq : q2 = {a1, b2, x} := (eq_of_subset_of_card_le
    (insert_subset hq2a (insert_subset hq2b (singleton_subset_iff.mpr hx_q2)))
    (by rw [card_insert_of_notMem (by simp [ha1b2, hx_na1.symm]), card_pair hx_nb2.symm, hcard3 q2 hq2L])).symm
  have hq3_eq : q3 = {a2, b1, x} := (eq_of_subset_of_card_le
    (insert_subset hq3a (insert_subset hq3b (singleton_subset_iff.mpr hx_q3)))
    (by rw [card_insert_of_notMem (by simp [ha2b1, hx_na2.symm]), card_pair hx_nb1.symm, hcard3 q3 hq3L])).symm
  -- EVERY p ∈ P MUST contain BOTH x and x1!
  have hP_xx1 : ∀ p ∈ P, x ∈ p ∧ x1 ∈ p := fun p hp => by
    have hpL := (mem_filter.mp (show p ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hPT hp)).1
    have hpv0 := (mem_filter.mp (show p ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hPT hp)).2
    have hpnq2 : p ≠ q2 := fun h => disjoint_left.mp hQP_disj hq2Q (h ▸ hp)
    have hpnq3 : p ≠ q3 := fun h => disjoint_left.mp hQP_disj hq3Q (h ▸ hp)
    rcases hP_disj p hp with hpc1 | hpc2
    · have hna1 : a1 ∉ p := fun h => disjoint_left.mp hpc1 h (mem_erase.mp ha1_er).2
      have hna2 : a2 ∉ p := fun h => disjoint_left.mp hpc1 h (mem_erase.mp ha2_er).2
      have hnb12 : ¬ (b1 ∈ p ∧ b2 ∈ p) := fun ⟨h1, h2⟩ => by
        have hsub : ({b1, b2} : Finset (Fin 13)) ⊆ p ∩ sOf c2 :=
          insert_subset (mem_inter.mpr ⟨h1, (mem_erase.mp hb1_er).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_erase.mp hb2_er).2⟩))
        have := (card_le_card hsub).trans (hlin p hpL (sOf c2) (hsOf_mem c2) (fun h => hpv0 (h ▸ hsOf_v0 c2)))
        rw [card_pair hb12] at this; omega
      have hnb1 : b1 ∉ p := fun hb1p => by
        have hnb2 : b2 ∉ p := fun h => hnb12 ⟨hb1p, h⟩
        obtain ⟨y, hyq2, hyp⟩ := not_disjoint_iff.mp (hcross q2 hq2Q p hp)
        rw [hq2_eq] at hyq2; simp only [mem_insert, mem_singleton] at hyq2
        have hxp : x ∈ p := by rcases hyq2 with rfl | rfl | rfl <;> [exact absurd hyp hna1; exact absurd hyp hnb2; exact hyp]
        have hsub : ({b1, x} : Finset (Fin 13)) ⊆ p ∩ q3 :=
          insert_subset (mem_inter.mpr ⟨hb1p, hq3b⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxp, hx_q3⟩))
        have := (card_le_card hsub).trans (hlin p hpL q3 hq3L hpnq3); rw [card_pair hx_nb1.symm] at this; omega
      obtain ⟨y3, hy3q3, hy3p⟩ := not_disjoint_iff.mp (hcross q3 hq3Q p hp)
      rw [hq3_eq] at hy3q3; simp only [mem_insert, mem_singleton] at hy3q3
      have hxp : x ∈ p := by rcases hy3q3 with rfl | rfl | rfl <;> [exact absurd hy3p hna2; exact absurd hy3p hnb1; exact hy3p]
      obtain ⟨y1, hy1q1, hy1p⟩ := not_disjoint_iff.mp (hcross q1 hq1Q p hp)
      rw [hq1_eq] at hy1q1; simp only [mem_insert, mem_singleton] at hy1q1
      have hx1p : x1 ∈ p := by rcases hy1q1 with rfl | rfl | rfl <;> [exact absurd hy1p hna1; exact absurd hy1p hnb1; exact hy1p]
      exact ⟨hxp, hx1p⟩
    · have hnb1 : b1 ∉ p := fun h => disjoint_left.mp hpc2 h (mem_erase.mp hb1_er).2
      have hnb2 : b2 ∉ p := fun h => disjoint_left.mp hpc2 h (mem_erase.mp hb2_er).2
      have hna12 : ¬ (a1 ∈ p ∧ a2 ∈ p) := fun ⟨h1, h2⟩ => by
        have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ p ∩ sOf c1 :=
          insert_subset (mem_inter.mpr ⟨h1, (mem_erase.mp ha1_er).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_erase.mp ha2_er).2⟩))
        have := (card_le_card hsub).trans (hlin p hpL (sOf c1) (hsOf_mem c1) (fun h => hpv0 (h ▸ hsOf_v0 c1)))
        rw [card_pair ha12] at this; omega
      have hna1 : a1 ∉ p := fun ha1p => by
        have hna2 : a2 ∉ p := fun h => hna12 ⟨ha1p, h⟩
        obtain ⟨y, hyq3, hyp⟩ := not_disjoint_iff.mp (hcross q3 hq3Q p hp)
        rw [hq3_eq] at hyq3; simp only [mem_insert, mem_singleton] at hyq3
        have hxp : x ∈ p := by rcases hyq3 with rfl | rfl | rfl <;> [exact absurd hyp hna2; exact absurd hyp hnb1; exact hyp]
        have hsub : ({a1, x} : Finset (Fin 13)) ⊆ p ∩ q2 :=
          insert_subset (mem_inter.mpr ⟨ha1p, hq2a⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxp, hx_q2⟩))
        have := (card_le_card hsub).trans (hlin p hpL q2 hq2L hpnq2); rw [card_pair hx_na1.symm] at this; omega
      obtain ⟨y2, hy2q2, hy2p⟩ := not_disjoint_iff.mp (hcross q2 hq2Q p hp)
      rw [hq2_eq] at hy2q2; simp only [mem_insert, mem_singleton] at hy2q2
      have hxp : x ∈ p := by rcases hy2q2 with rfl | rfl | rfl <;> [exact absurd hy2p hna1; exact absurd hy2p hnb2; exact hy2p]
      obtain ⟨y1, hy1q1, hy1p⟩ := not_disjoint_iff.mp (hcross q1 hq1Q p hp)
      rw [hq1_eq] at hy1q1; simp only [mem_insert, mem_singleton] at hy1q1
      have hx1p : x1 ∈ p := by rcases hy1q1 with rfl | rfl | rfl <;> [exact absurd hy1p hna1; exact absurd hy1p hnb1; exact hy1p]
      exact ⟨hxp, hx1p⟩
  by_cases hxx1 : x = x1
  · -- All 3 of Q and all 3 of P contain x => d_3(x) ≥ 6 > 5!
    have hQ_x : ∀ q ∈ Q, x ∈ q := fun q hq => by
      have hQ_eq : Q = {q1, q2, q3} := (eq_of_subset_of_card_le
        (insert_subset hq1Q (insert_subset hq2Q (singleton_subset_iff.mpr hq3Q)))
        (by rw [card_insert_of_notMem (by simp [hq12, hq13]), card_pair hq23, hQ3])).symm
      rw [hQ_eq] at hq; simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> [exact hxx1 ▸ hx1_q1; exact hx_q2; exact hx_q3]
    have hsub6 : Q ∪ P ⊆ L3.filter fun b => x ∈ b := fun t ht => by
      rcases mem_union.mp ht with hq | hp
      · exact mem_filter.mpr ⟨(mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hQT hq)).1, hQ_x t hq⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hPT hp)).1, (hP_xx1 t hp).1⟩
    have := (card_union_of_disjoint hQP_disj).symm ▸ (card_le_card hsub6).trans (hd5 x)
    rw [hQ3, hP3] at this; omega
  · -- 3 distinct triples of P all contain {x, x1} -> linearity contradiction!
    obtain ⟨p1, hp1, p2, hp2, hne⟩ := one_lt_card.mp (by omega : 1 < P.card)
    have hp1L := (mem_filter.mp (show p1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hPT hp1)).1
    have hp2L := (mem_filter.mp (show p2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hPT hp2)).1
    have hsub : ({x, x1} : Finset (Fin 13)) ⊆ p1 ∩ p2 :=
      insert_subset (mem_inter.mpr ⟨(hP_xx1 p1 hp1).1, (hP_xx1 p2 hp2).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hP_xx1 p1 hp1).2, (hP_xx1 p2 hp2).2⟩))
    have := (card_le_card hsub).trans (hlin p1 hp1L p2 hp2L hne); rw [card_pair hxx1] at this; omega

/-- Helper: Case 4 `|L| = 0`, `Rem6` is a `K_6` (pairwise intersecting, i.e. Fano plane minus 1 line)! -/
lemma case4_L0_K6 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (r : Fin 5) (p q : (Finset (Fin 13))) (hpT : p ∈ T) (hqT : q ∈ T) (hpq_ne : p ≠ q) (hpq : Disjoint p q)
    (hp_r : Disjoint p (sOf r)) (hq_r : Disjoint q (sOf r))
    (hRem6_pw : ∀ a ∈ (T.erase p).erase q, ∀ b ∈ (T.erase p).erase q, (a ∩ b).Nonempty) :
    HasStar5T2OrT3 L3 v0 sOf := by
  let Rem6 : Finset (Finset (Fin 13)) := (T.erase p).erase q
  let B4 : Finset (Fin 5) := univ.erase r
  have hRem6_c : Rem6.card = 6 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hpq_ne.symm, hqT⟩), card_erase_of_mem hpT, hT8]
  have hRem6_T : Rem6 ⊆ T := fun t ht => mem_of_mem_erase (mem_of_mem_erase ht)
  have hRem6_L : Rem6 ⊆ L3 := fun t ht => (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hRem6_T ht)).1
  have hpw_all := star5_erase_v0_disj L3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj
  -- Step 1: Extract Fano_6 structure: ∃ u of degree 3 in Rem6!
  -- First, max degree in Rem6 is ≤ 3 (if deg_Rem6(v) ≥ 4, any triple avoiding v hits ≤ 3 of those 4 -> none avoids v -> deg_Rem6(v) = 6 > 5!).
  have hdeg_le3 : ∀ v : Fin 13, (Rem6.filter fun t => v ∈ t).card ≤ 3 := fun v => by
    by_contra hgt3
    by_cases hall : ∀ t ∈ Rem6, v ∈ t
    · have hsub : Rem6 ⊆ L3.filter fun b => v ∈ b := fun t ht => mem_filter.mpr ⟨hRem6_L ht, hall t ht⟩
      have := (card_le_card hsub).trans (hd5 v); rw [hRem6_c] at this; omega
    · push Not at hall; obtain ⟨t0, ht0, hvt0⟩ := hall
      -- Every t in Rem6.filter (v ∈ ·) hits t0 (size 3) at a distinct vertex (linearity at v)!
      have hmap : ∀ t ∈ Rem6.filter (fun t => v ∈ t), ∃ y ∈ t0, y ∈ t := fun t ht => by
        obtain ⟨y, hy⟩ := hRem6_pw t (mem_filter.mp ht).1 t0 ht0; exact ⟨y, (mem_inter.mp hy).2, (mem_inter.mp hy).1⟩
      have hinj : Set.InjOn (fun t => if h : t ∈ Rem6.filter (fun t => v ∈ t) then (hmap t h).choose else v)
          ((Rem6.filter fun t => v ∈ t) : Set (Finset (Fin 13))) := fun t1 h1 t2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        set y := (hmap t1 h1').choose
        have hyne : y ≠ v := fun h => hvt0 (h ▸ (hmap t1 h1').choose_spec.1)
        have hsub : ({v, y} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hmap t1 h1').choose_spec.2, heq ▸ (hmap t2 h2').choose_spec.2⟩))
        have := (card_le_card hsub).trans (hlin t1 (hRem6_L (mem_filter.mp h1').1) t2 (hRem6_L (mem_filter.mp h2').1) hne)
        rw [card_pair hyne.symm] at this; omega
      have hle : (Rem6.filter fun t => v ∈ t).card ≤ t0.card :=
        card_le_card_of_injOn (fun t => if h : t ∈ Rem6.filter (fun t => v ∈ t) then (hmap t h).choose else v)
          (fun t ht => by have ht' := mem_coe.mp ht; dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hmap t ht').choose_spec.1) hinj
      rw [hcard3 t0 (hRem6_L ht0)] at hle; omega
  -- And some vertex u HAS degree 3 in Rem6 (else ≤ 2 => any t0 hits ≤ 1 + 3*1 = 4 < 6 triples)!
  have hex_u3 : ∃ u : Fin 13, (Rem6.filter fun t => u ∈ t).card = 3 := by
    by_contra hnone; push Not at hnone
    obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < Rem6.card)
    have hcov : Rem6 ⊆ insert t0 (t0.biUnion fun v => (Rem6.filter fun t => v ∈ t).erase t0) := fun t ht => by
      by_cases h : t = t0
      · rw [h]; exact mem_insert_self _ _
      · obtain ⟨v, hv⟩ := hRem6_pw t ht t0 ht0
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨v, (mem_inter.mp hv).2, mem_erase.mpr ⟨h, mem_filter.mpr ⟨ht, (mem_inter.mp hv).1⟩⟩⟩)
    have hle := (card_le_card hcov).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le 1))
    have hsum : ∑ v ∈ t0, ((Rem6.filter fun t => v ∈ t).erase t0).card ≤ ∑ _v ∈ t0, 1 := sum_le_sum fun v hv => by
      have h1 := hdeg_le3 v; have h2 := hnone v
      rw [card_erase_of_mem (mem_filter.mpr ⟨ht0, hv⟩)]; omega
    rw [sum_const, smul_eq_mul, hcard3 t0 (hRem6_L ht0)] at hsum
    rw [hRem6_c] at hle; omega
  obtain ⟨u, hu3⟩ := hex_u3
  let Su : Finset (Finset (Fin 13)) := Rem6.filter fun t => u ∈ t
  let Sn : Finset (Finset (Fin 13)) := Rem6.filter fun t => u ∉ t
  have hSu_c : Su.card = 3 := hu3
  have hSn_c : Sn.card = 3 := by
    have h := card_filter_add_card_filter_not (s := Rem6) (fun t => u ∈ t)
    change Su.card + Sn.card = Rem6.card at h; rw [hRem6_c, hSu_c] at h; omega
  -- V7 = Su.biUnion id has card 7 (u + 6 disjoint non-u vertices), and EVERY t ∈ Rem6 satisfies t ⊆ V7!
  let V7 : Finset (Fin 13) := Su.biUnion id
  have hSu_pw : (Su : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase u) := fun t1 h1 t2 h2 hne =>
    disjoint_left.mpr fun x hx1 hx2 => by
      have hsub : ({u, x} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
      have := (card_le_card hsub).trans (hlin t1 (hRem6_L (mem_filter.mp h1).1) t2 (hRem6_L (mem_filter.mp h2).1) hne)
      rw [card_pair (mem_erase.mp hx1).1.symm] at this; omega
  have hV7_eq : V7 = insert u (Su.biUnion fun t => t.erase u) := by
    ext x; simp only [V7, mem_biUnion, id_eq, mem_insert, mem_erase]; constructor
    · rintro ⟨t, ht, hxt⟩; by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr ⟨t, ht, hxu, hxt⟩
    · rintro (rfl | ⟨t, ht, _, hxt⟩)
      · obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < Su.card); exact ⟨t, ht, (mem_filter.mp ht).2⟩
      · exact ⟨t, ht, hxt⟩
  have hV7_c : V7.card = 7 := by
    rw [hV7_eq, card_insert_of_notMem (by simp), card_biUnion hSu_pw]
    have h6 : ∑ t ∈ Su, (t.erase u).card = 6 := by
      calc ∑ t ∈ Su, (t.erase u).card = ∑ _t ∈ Su, 2 := sum_congr rfl fun t ht => by rw [card_erase_of_mem (mem_filter.mp ht).2, hcard3 t (hRem6_L (mem_filter.mp ht).1)]
        _ = 6 := by rw [sum_const, smul_eq_mul, hSu_c]
    omega
  have hRem6_sub_V7 : ∀ t ∈ Rem6, t ⊆ V7 := fun t ht => by
    by_cases hut : u ∈ t
    · exact fun x hxt => mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨ht, hut⟩, hxt⟩
    · have hmap : ∀ s ∈ Su, ∃ x ∈ t ∩ V7, x ∈ s.erase u := fun s hs => by
        obtain ⟨x, hx⟩ := hRem6_pw t ht s (mem_filter.mp hs).1
        have hxu : x ≠ u := fun h => hut (h ▸ (mem_inter.mp hx).1)
        exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_biUnion.mpr ⟨s, hs, (mem_inter.mp hx).2⟩⟩, mem_erase.mpr ⟨hxu, (mem_inter.mp hx).2⟩⟩
      have h1 := card_le_card_of_injOn (fun s => if h : s ∈ Su then (hmap s h).choose else u)
        (fun s hs => by have hs' := mem_coe.mp hs; dsimp only; rw [dif_pos hs']; exact mem_coe.mpr (hmap s hs').choose_spec.1)
        (fun s1 h1 s2 h2 heq => by
          have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
          dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
          by_contra hne; exact disjoint_left.mp (hSu_pw h1 h2 hne) (hmap s1 h1').choose_spec.2 (heq ▸ (hmap s2 h2').choose_spec.2))
      rw [hSu_c] at h1
      exact (eq_of_subset_of_card_le inter_subset_left (by rw [hcard3 t (hRem6_L ht)]; exact h1)) ▸ inter_subset_right
  -- Step 2: Count pairs in V7! Total pairs in V7 = 21; 6 triples of Rem6 cover 6 * 3 = 18 distinct pairs!
  -- Sum of deg_Rem6(v) over V7 is 6 * 3 = 18; each deg ≤ 3, so ∑_{v ∈ V7} (3 - deg(v)) = 21 - 18 = 3!
  -- Moreover, ANY v ∈ V7 has deg_Rem6(v) ≥ 2 (since v ∈ some t0 ∈ Rem6, the other 5 triples hit t0, and the other 2 verts of t0 have deg ≤ 3 so cover ≤ 4 of those 5 -> v hits ≥ 1 more!).
  have hdeg_ge2 : ∀ v ∈ V7, 2 ≤ (Rem6.filter fun t => v ∈ t).card := fun v hv => by
    obtain ⟨t0, ht0Su, hvt0⟩ := mem_biUnion.mp hv
    change v ∈ t0 at hvt0
    have ht0 := (mem_filter.mp ht0Su).1
    have hcov : Rem6.erase t0 ⊆ t0.biUnion fun w => (Rem6.filter fun t => w ∈ t).erase t0 := fun t ht => by
      obtain ⟨w, hw⟩ := hRem6_pw t (mem_erase.mp ht).2 t0 ht0
      exact mem_biUnion.mpr ⟨w, (mem_inter.mp hw).2, mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_filter.mpr ⟨(mem_erase.mp ht).2, (mem_inter.mp hw).1⟩⟩⟩
    have hle := (card_le_card hcov).trans card_biUnion_le
    rw [card_erase_of_mem ht0, hRem6_c, ← add_sum_erase _ _ hvt0] at hle
    have hrest : ∑ w ∈ t0.erase v, ((Rem6.filter fun t => w ∈ t).erase t0).card ≤ ∑ _w ∈ t0.erase v, 2 := sum_le_sum fun w hw => by
      have hle3 := hdeg_le3 w
      have hmem : t0 ∈ Rem6.filter fun t => w ∈ t := mem_filter.mpr ⟨ht0, mem_of_mem_erase hw⟩
      rw [card_erase_of_mem hmem]; omega
    rw [sum_const, smul_eq_mul, card_erase_of_mem hvt0, hcard3 t0 (hRem6_L ht0)] at hrest
    have hmemv : t0 ∈ Rem6.filter fun t => v ∈ t := mem_filter.mpr ⟨ht0, hvt0⟩
    rw [card_erase_of_mem hmemv] at hle; omega
  -- So L7 = V7.filter (fun v => deg_Rem6(v) = 2) has card 3, and V4 = V7 \ L7 has deg = 3!
  let L7 : Finset (Fin 13) := V7.filter fun v => (Rem6.filter fun t => v ∈ t).card = 2
  have hsum_deg : ∑ v ∈ V7, (Rem6.filter fun t => v ∈ t).card = 18 := by
    calc ∑ v ∈ V7, (Rem6.filter fun t => v ∈ t).card
        = ∑ v ∈ V7, ∑ t ∈ Rem6, if v ∈ t then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
      _ = ∑ t ∈ Rem6, ∑ v ∈ V7, if v ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ Rem6, (V7.filter fun v => v ∈ t).card := sum_congr rfl fun t _ => by rw [card_filter]
      _ = ∑ t ∈ Rem6, t.card := sum_congr rfl fun t ht => by
          congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hv => hRem6_sub_V7 t ht hv
      _ = ∑ _t ∈ Rem6, 3 := sum_congr rfl fun t ht => hcard3 t (hRem6_L ht)
      _ = 18 := by rw [sum_const, smul_eq_mul, hRem6_c]
  have hL7_c : L7.card = 3 := by
    have hsp := sum_filter_add_sum_filter_not V7 (fun v => (Rem6.filter fun t => v ∈ t).card = 2) (fun v => (Rem6.filter fun t => v ∈ t).card)
    have h1 : ∑ v ∈ L7, (Rem6.filter fun t => v ∈ t).card = 2 * L7.card := by
      calc _ = ∑ _v ∈ L7, 2 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = 2 * L7.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ v ∈ V7.filter (fun v => ¬ (Rem6.filter fun t => v ∈ t).card = 2), (Rem6.filter fun t => v ∈ t).card =
        3 * (V7.filter fun v => ¬ (Rem6.filter fun t => v ∈ t).card = 2).card := by
      calc _ = ∑ _v ∈ V7.filter (fun v => ¬ (Rem6.filter fun t => v ∈ t).card = 2), 3 := sum_congr rfl fun v hv => by
              have ha := hdeg_ge2 v (mem_filter.mp hv).1; have hb := hdeg_le3 v; have hc := (mem_filter.mp hv).2; omega
        _ = 3 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
    have h3 := card_filter_add_card_filter_not (s := V7) (fun v => (Rem6.filter fun t => v ∈ t).card = 2)
    change L7.card + (V7.filter fun v => ¬ (Rem6.filter fun t => v ∈ t).card = 2).card = V7.card at h3
    change ∑ v ∈ L7, (Rem6.filter fun t => v ∈ t).card + ∑ v ∈ V7.filter (fun v => ¬ (Rem6.filter fun t => v ∈ t).card = 2), (Rem6.filter fun t => v ∈ t).card = ∑ v ∈ V7, (Rem6.filter fun t => v ∈ t).card at hsp
    rw [hsum_deg, h1, h2] at hsp; rw [hV7_c] at h3; omega
  -- Key property of V7: for EVERY x ∈ V7, the union of triples of Rem6 containing x has size 1 + 2 * deg_Rem6(x)!
  -- So if deg_Rem6(x) = 3, x shares a triple of Rem6 with ALL 6 other vertices of V7!
  -- And if deg_Rem6(x) = 2 (x ∈ L7), x shares a triple with 4 vertices of V7 (all of V7 \ L7!), and NO two vertices of L7 share a triple!
  have hdeg3_collin : ∀ x ∈ V7, (Rem6.filter fun t => x ∈ t).card = 3 →
      ∀ y ∈ V7, y ≠ x → ∃ t ∈ Rem6, x ∈ t ∧ y ∈ t := fun x hx hdeg3 y hy hyx => by
    let Sx := Rem6.filter fun t => x ∈ t
    have hpw : (Sx : Set (Finset (Fin 13))).PairwiseDisjoint fun t => t.erase x := fun t1 h1 t2 h2 hne =>
      disjoint_left.mpr fun z hz1 hz2 => by
        have hsub : ({x, z} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hz1).2, (mem_erase.mp hz2).2⟩))
        have := (card_le_card hsub).trans (hlin t1 (hRem6_L (mem_filter.mp h1).1) t2 (hRem6_L (mem_filter.mp h2).1) hne)
        rw [card_pair (mem_erase.mp hz1).1.symm] at this; omega
    have hsub : Sx.biUnion (fun t => t.erase x) ⊆ V7.erase x := fun z hz => by
      obtain ⟨t, ht, hzt⟩ := mem_biUnion.mp hz
      exact mem_erase.mpr ⟨(mem_erase.mp hzt).1, hRem6_sub_V7 t (mem_filter.mp ht).1 (mem_erase.mp hzt).2⟩
    have hc : (Sx.biUnion fun t => t.erase x).card = 6 := by
      rw [card_biUnion hpw]
      calc _ = ∑ _t ∈ Sx, 2 := sum_congr rfl fun t ht => by rw [card_erase_of_mem (mem_filter.mp ht).2, hcard3 t (hRem6_L (mem_filter.mp ht).1)]
        _ = 6 := by rw [sum_const, smul_eq_mul, hdeg3]
    have heq : Sx.biUnion (fun t => t.erase x) = V7.erase x :=
      eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hx, hV7_c, hc])
    obtain ⟨t, ht, hyt⟩ := mem_biUnion.mp (heq.symm ▸ mem_erase.mpr ⟨hyx, hy⟩)
    exact ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2, (mem_erase.mp hyt).2⟩
  -- Hence EVERY triple t ∈ Rem6 hits L7 (since 6 triples, each x ∈ L7 in 2, and no two of L7 share a triple => 3*2=6 disjoint sets covering Rem6)!
  have hL7_no_share : ∀ x ∈ L7, ∀ y ∈ L7, x ≠ y → ∀ t ∈ Rem6, ¬ (x ∈ t ∧ y ∈ t) := fun x hx y hy hxy t ht ⟨hxt, hyt⟩ => by
    -- If x, y ∈ L7 share t, then x shares triples with ALL 4 of V7 \ L7 (by hdeg3_collin!) PLUS y => ≥ 5 non-x neighbors, contradicting 2*deg(x)=4!
    let Sx := Rem6.filter fun s => x ∈ s
    have hpw : (Sx : Set (Finset (Fin 13))).PairwiseDisjoint fun s => s.erase x := fun t1 h1 t2 h2 hne =>
      disjoint_left.mpr fun z hz1 hz2 => by
        have hsub : ({x, z} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hz1).2, (mem_erase.mp hz2).2⟩))
        have := (card_le_card hsub).trans (hlin t1 (hRem6_L (mem_filter.mp h1).1) t2 (hRem6_L (mem_filter.mp h2).1) hne)
        rw [card_pair (mem_erase.mp hz1).1.symm] at this; omega
    have hc4 : (Sx.biUnion fun s => s.erase x).card = 4 := by
      rw [card_biUnion hpw]
      calc _ = ∑ _s ∈ Sx, 2 := sum_congr rfl fun s hs => by rw [card_erase_of_mem (mem_filter.mp hs).2, hcard3 s (hRem6_L (mem_filter.mp hs).1)]
        _ = 4 := by rw [sum_const, smul_eq_mul, (mem_filter.mp hx).2]
    have hsub5 : insert y (V7 \ L7) ⊆ Sx.biUnion fun s => s.erase x := fun z hz => by
      rcases mem_insert.mp hz with rfl | hzV4
      · exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨ht, hxt⟩, mem_erase.mpr ⟨hxy.symm, hyt⟩⟩
      · have hzV7 := (mem_sdiff.mp hzV4).1
        have hzdeg3 : (Rem6.filter fun s => z ∈ s).card = 3 := by
          have ha := hdeg_ge2 z hzV7; have hb := hdeg_le3 z
          have hne2 : (Rem6.filter fun s => z ∈ s).card ≠ 2 := fun h => (mem_sdiff.mp hzV4).2 (mem_filter.mpr ⟨hzV7, h⟩)
          omega
        have hzx : z ≠ x := fun h => (mem_sdiff.mp hzV4).2 (h ▸ hx)
        obtain ⟨s, hs, hzs, hxs⟩ := hdeg3_collin z hzV7 hzdeg3 x (mem_filter.mp hx).1 hzx.symm
        exact mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨hs, hxs⟩, mem_erase.mpr ⟨hzx, hzs⟩⟩
    have hy_nV4 : y ∉ V7 \ L7 := fun h => (mem_sdiff.mp h).2 hy
    have hle := card_le_card hsub5
    rw [card_insert_of_notMem hy_nV4, card_sdiff_of_subset (filter_subset _ _), hV7_c, hL7_c, hc4] at hle; omega
  -- Key consequence: for ANY triple S ∈ L3 \ Rem6, EITHER |S ∩ V7| ≤ 1, OR (S ∩ V7 ⊆ L7 ∧ |S ∩ V7| = 2)!
  -- (Because S ∩ V7 cannot contain 2 collinear vertices of V7 by linearity, AND cannot equal L7 because then Rem6 ∪ {S} is a K_7!)
  have htriple_V7 : ∀ S ∈ L3, S ∉ Rem6 → (S ∩ V7).card ≤ 1 ∨ (S ∩ V7 ⊆ L7 ∧ (S ∩ V7).card = 2) := fun S hSL hSnR => by
    by_cases hle1 : (S ∩ V7).card ≤ 1
    · exact Or.inl hle1
    · right
      have hsubL7 : S ∩ V7 ⊆ L7 := fun x hx => by
        by_contra hnL7
        have hxV7 := (mem_inter.mp hx).2
        have hxdeg3 : (Rem6.filter fun t => x ∈ t).card = 3 := by
          have ha := hdeg_ge2 x hxV7; have hb := hdeg_le3 x
          have hne2 : (Rem6.filter fun t => x ∈ t).card ≠ 2 := fun h => hnL7 (mem_filter.mpr ⟨hxV7, h⟩)
          omega
        obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hx]; omega : 0 < ((S ∩ V7).erase x).card)
        have hyx := (mem_erase.mp hy).1; have hySV := (mem_erase.mp hy).2
        obtain ⟨t, htR, hxt, hyt⟩ := hdeg3_collin x hxV7 hxdeg3 y (mem_inter.mp hySV).2 hyx
        have hsub2 : ({x, y} : Finset (Fin 13)) ⊆ S ∩ t :=
          insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxt⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hySV).1, hyt⟩))
        have hneSt : S ≠ t := fun h => hSnR (h ▸ htR)
        have := (card_le_card hsub2).trans (hlin S hSL t (hRem6_L htR) hneSt)
        rw [card_pair hyx.symm] at this; omega
      have hne3 : (S ∩ V7).card ≠ 3 := fun h3 => by
        have hEqL7 : S ∩ V7 = L7 := eq_of_subset_of_card_le hsubL7 (by rw [hL7_c, h3])
        have hL7_sub_S : L7 ⊆ S := hEqL7 ▸ inter_subset_left
        -- Every t ∈ Rem6 hits L7 (since ∑_{x ∈ L7} deg(x) = 6 and disjoint) -> Rem6 ∪ {S} is a K_7!
        have hRem6_hit_L7 : ∀ t ∈ Rem6, (t ∩ L7).Nonempty := fun t ht => by
          have hpw : (L7 : Set (Fin 13)).PairwiseDisjoint fun x => Rem6.filter fun s => x ∈ s := fun x hx y hy hxy =>
            disjoint_left.mpr fun s h1 h2 => hL7_no_share x hx y hy hxy s (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
          have hc6 : (L7.biUnion fun x => Rem6.filter fun s => x ∈ s).card = 6 := by
            rw [card_biUnion hpw]
            calc _ = ∑ _x ∈ L7, 2 := sum_congr rfl fun x hx => (mem_filter.mp hx).2
              _ = 6 := by rw [sum_const, smul_eq_mul, hL7_c]
          have hsub : L7.biUnion (fun x => Rem6.filter fun s => x ∈ s) ⊆ Rem6 := by
            intro s hs; obtain ⟨_, _, hs'⟩ := mem_biUnion.mp hs; exact (mem_filter.mp hs').1
          have heq : L7.biUnion (fun x => Rem6.filter fun s => x ∈ s) = Rem6 := eq_of_subset_of_card_le hsub (by rw [hRem6_c, hc6])
          obtain ⟨x, hxL7, hxt⟩ := mem_biUnion.mp (heq.symm ▸ ht)
          exact ⟨x, mem_inter.mpr ⟨(mem_filter.mp hxt).2, hxL7⟩⟩
        refine hnoK7 (insert S Rem6) (insert_subset hSL hRem6_L) (by rw [card_insert_of_notMem hSnR, hRem6_c]) fun a ha b hb => ?_
        rcases mem_insert.mp ha with haS | haR <;> rcases mem_insert.mp hb with hbS | hbR
        · rw [haS, hbS]; exact card_pos.mp (by rw [inter_self, hcard3 S hSL]; omega)
        · rw [haS]; obtain ⟨x, hx⟩ := hRem6_hit_L7 b hbR; exact ⟨x, mem_inter.mpr ⟨hL7_sub_S (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩
        · rw [hbS]; obtain ⟨x, hx⟩ := hRem6_hit_L7 a haR; exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, hL7_sub_S (mem_inter.mp hx).2⟩⟩
        · exact hRem6_pw a haR b hbR
      have hle3 : (S ∩ V7).card ≤ 3 := (card_le_card hsubL7).trans (le_of_eq hL7_c)
      exact ⟨hsubL7, by omega⟩
  -- For ANY S ∈ L3 \ Rem6: compute |Rem6.filter (Disjoint · S)|!
  -- Specifically: |Rem6.filter (¬ Disjoint · S)| = 0, 2, 3 (if |S∩V7| ≤ 1) or 4 (if S∩V7 ⊆ L7 of size 2)!
  have hS_disj_card : ∀ S ∈ L3, S ∉ Rem6 →
      ((S ∩ V7).card ≤ 1 → 3 ≤ (Rem6.filter fun t => Disjoint t S).card) ∧
      (2 ≤ (Rem6.filter fun t => Disjoint t S).card) := fun S hSL hSnR => by
    have hhit_le : ∀ k : ℕ, (S ∩ V7).card ≤ 1 → (Rem6.filter fun t => ¬ Disjoint t S).card ≤ 3 := fun _ hle1 => by
      by_cases h0 : (S ∩ V7).card = 0
      · have hemp : Rem6.filter (fun t => ¬ Disjoint t S) = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
          obtain ⟨x, hxt, hxS⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
          have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxS, hRem6_sub_V7 t (mem_filter.mp ht).1 hxt⟩⟩; omega
        rw [hemp, card_empty]; omega
      · obtain ⟨x, hx_eq⟩ := card_eq_one.mp (by omega : (S ∩ V7).card = 1)
        have hsub : Rem6.filter (fun t => ¬ Disjoint t S) ⊆ Rem6.filter fun t => x ∈ t := fun t ht => by
          obtain ⟨y, hyt, hyS⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
          have hyx : y = x := mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨hyS, hRem6_sub_V7 t (mem_filter.mp ht).1 hyt⟩)
          exact mem_filter.mpr ⟨(mem_filter.mp ht).1, hyx ▸ hyt⟩
        exact (card_le_card hsub).trans (hdeg_le3 x)
    have hsp := card_filter_add_card_filter_not (s := Rem6) (fun t => Disjoint t S)
    rw [hRem6_c] at hsp
    refine ⟨fun hle1 => by have := hhit_le 0 hle1; omega, ?_⟩
    rcases htriple_V7 S hSL hSnR with hle1 | ⟨hsubL7, h2⟩
    · have := hhit_le 0 hle1; omega
    · obtain ⟨x1, x2, hx12, hEq⟩ := card_eq_two.mp h2
      have hsub : Rem6.filter (fun t => ¬ Disjoint t S) ⊆ (Rem6.filter fun t => x1 ∈ t) ∪ (Rem6.filter fun t => x2 ∈ t) := fun t ht => by
        obtain ⟨y, hyt, hyS⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
        have hy2 : y ∈ ({x1, x2} : Finset (Fin 13)) := hEq ▸ mem_inter.mpr ⟨hyS, hRem6_sub_V7 t (mem_filter.mp ht).1 hyt⟩
        rcases mem_insert.mp hy2 with rfl | h
        · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, hyt⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_singleton.mp h) ▸ hyt⟩)
      have hx1L7 : x1 ∈ L7 := hsubL7 (hEq.symm ▸ mem_insert_self x1 {x2})
      have hx2L7 : x2 ∈ L7 := hsubL7 (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self x2))
      have hle4 : (Rem6.filter fun t => ¬ Disjoint t S).card ≤ 4 :=
        (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [(mem_filter.mp hx1L7).2, (mem_filter.mp hx2L7).2]))
      omega
  -- Key lemma: v0 ∉ V7 (since every t ∈ Rem6 avoids v0)!
  have hv0_nV7 : v0 ∉ V7 := fun hv0 => by
    obtain ⟨t, htSu, hv0t⟩ := mem_biUnion.mp hv0
    exact (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hRem6_T (mem_filter.mp htSu).1)).2 hv0t
  have hsOf_nR : ∀ c : Fin 5, sOf c ∉ Rem6 := fun c h =>
    (mem_filter.mp (show sOf c ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hRem6_T h)).2 (hsOf_v0 c)
  have hp_nR : p ∉ Rem6 := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hq_nR : q ∉ Rem6 := fun h => (mem_erase.mp h).1 rfl
  have hpL := (mem_filter.mp (show p ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hpT)).1
  have hqL := (mem_filter.mp (show q ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hqT)).1
  -- At most ONE c ∈ Fin 5 has |(sOf c) ∩ V7| = 2 (since their intersections with L7 are pairwise disjoint subsets of L7 of card 3)!
  have hatmost1_star2 : ∀ c1 c2 : Fin 5, c1 ≠ c2 → ¬ (2 ≤ (sOf c1 ∩ V7).card ∧ 2 ≤ (sOf c2 ∩ V7).card) := fun c1 c2 hne ⟨h1, h2⟩ => by
    rcases htriple_V7 (sOf c1) (hsOf_mem c1) (hsOf_nR c1) with hl | ⟨hs1, hc1⟩
    · omega
    · rcases htriple_V7 (sOf c2) (hsOf_mem c2) (hsOf_nR c2) with hl | ⟨hs2, hc2⟩
      · omega
      · have hd : Disjoint (sOf c1 ∩ V7) (sOf c2 ∩ V7) := disjoint_left.mpr fun x hx1 hx2 => by
          have hxv0 : x ≠ v0 := fun h => hv0_nV7 (h ▸ (mem_inter.mp hx1).2)
          exact disjoint_left.mp (hpw_all c1 c2 hne) (mem_erase.mpr ⟨hxv0, (mem_inter.mp hx1).1⟩) (mem_erase.mpr ⟨hxv0, (mem_inter.mp hx2).1⟩)
        have hle := card_le_card (union_subset hs1 hs2)
        rw [card_union_of_disjoint hd, hc1, hc2, hL7_c] at hle; omega
  -- Helper: for ANY distinct A ⊆ B4: |A|=2 => |N_{Rem6}(A)| ≥ 4; |A|=3 => |N_{Rem6}(A)| ≥ 5; |A|=4 => = 6!
  have hHall_Fano : ∀ (t1 t2 : (Finset (Fin 13))), t1 ∈ Rem6 → t2 ∈ Rem6 → t1 ≠ t2 →
      (∀ c ∈ B4, 1 ≤ (((Rem6.erase t1).erase t2).filter fun t => Disjoint t (sOf c)).card) →
      ∃ g : Fin 5 → (Finset (Fin 13)), (∀ c ∈ B4, g c ∈ (Rem6.erase t1).erase t2 ∧ Disjoint (g c) (sOf c)) ∧ Set.InjOn g (B4 : Set (Fin 5)) := by
    intro t1 t2 ht1R ht2R ht12 h1
    let R4 := (Rem6.erase t1).erase t2
    have hR4_c : R4.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨ht12.symm, ht2R⟩), card_erase_of_mem ht1R, hRem6_c]
    refine exists_matching_of_hall sOf B4 R4 (fun A hAB4 => ?_)
    by_cases h0 : A.card = 0
    · omega
    · by_cases ha1 : A.card = 1
      · obtain ⟨c, rfl⟩ := card_eq_one.mp ha1; simpa using h1 c (hAB4 (mem_singleton_self c))
      · by_cases ha4 : A.card = 4
        · have hA_eq : A = B4 := eq_of_subset_of_card_le hAB4 (by rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin, ha4])
          have hR4_all : R4.filter (fun t => ∃ c ∈ B4, Disjoint t (sOf c)) = R4 := by
            ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro ht
            have hT_all := star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def B4 (by rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin])
            exact (mem_filter.mp (show t ∈ T.filter fun x => ∃ c ∈ B4, Disjoint x (sOf c) by rw [hT_all]; exact hRem6_T (mem_of_mem_erase (mem_of_mem_erase ht)))).2
          rw [hA_eq, hR4_all, hR4_c, card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]
        · -- |A| = 2 or 3: bound |Rem6.filter (∀ c ∈ A, ¬ Disjoint · (sOf c))| ≤ 4 - |A|!
          -- Wait: if t hits sOf c for all c ∈ A, since (sOf c) ∩ V7 are pairwise disjoint, t picks 1 vertex from each (sOf c) ∩ V7!
          -- If |A| = 2: at least one c ∈ A has |(sOf c) ∩ V7| ≤ 1; by linearity, at most 2 triples in Rem6 hit BOTH sOf c1 and sOf c2!
          -- If |A| = 3: at most 1 triple in Rem6 hits ALL 3 of A (by linearity, 3 vertices determine at most 1 triple in Rem6)!
          have hsub : Rem6.filter (fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆ (R4.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {t1, t2} := fun t ht => by
            by_cases h12 : t = t1 ∨ t = t2
            · rcases h12 with h1' | h2'
              · rw [h1']; exact mem_union_right _ (mem_insert_self t1 {t2})
              · rw [h2']; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self t2))
            · push Not at h12
              exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
          have hsp := card_filter_add_card_filter_not (s := Rem6) (fun t => ∃ c ∈ A, Disjoint t (sOf c))
          have hnot : (Rem6.filter fun t => ¬ ∃ c ∈ A, Disjoint t (sOf c)) = Rem6.filter fun t => ∀ c ∈ A, ¬ Disjoint t (sOf c) := by
            ext t; simp only [mem_filter, not_exists, not_and]
          rw [hnot, hRem6_c] at hsp
          have hhit_ub : (Rem6.filter fun t => ∀ c ∈ A, ¬ Disjoint t (sOf c)).card ≤ 4 - A.card := by
            by_cases ha2 : A.card = 2
            · obtain ⟨c1, c2, hne, rfl⟩ := card_eq_two.mp ha2
              -- At least one of c1, c2 has |(sOf c) ∩ V7| ≤ 1, the other has ≤ 2 => product ≤ 1 * 2 = 2!
              have hle2 : ((sOf c1 ∩ V7).card) * ((sOf c2 ∩ V7).card) ≤ 2 := by
                have hc1_le : (sOf c1 ∩ V7).card ≤ 2 := by rcases htriple_V7 (sOf c1) (hsOf_mem c1) (hsOf_nR c1) with h | ⟨_, h⟩ <;> omega
                have hc2_le : (sOf c2 ∩ V7).card ≤ 2 := by rcases htriple_V7 (sOf c2) (hsOf_mem c2) (hsOf_nR c2) with h | ⟨_, h⟩ <;> omega
                have hnb := hatmost1_star2 c1 c2 hne
                by_cases h1' : (sOf c1 ∩ V7).card ≤ 1
                · calc _ ≤ 1 * 2 := Nat.mul_le_mul h1' hc2_le
                    _ = 2 := by norm_num
                · have h2' : (sOf c2 ∩ V7).card ≤ 1 := by omega
                  calc _ ≤ 2 * 1 := Nat.mul_le_mul hc1_le h2'
                    _ = 2 := by norm_num
              let H := Rem6.filter fun t => ∀ c ∈ ({c1, c2} : Finset (Fin 5)), ¬ Disjoint t (sOf c)
              have hmap : ∀ t ∈ H, ∃ pr ∈ (sOf c1 ∩ V7) ×ˢ (sOf c2 ∩ V7), pr.1 ∈ t ∧ pr.2 ∈ t := fun t ht => by
                have htR := (mem_filter.mp ht).1
                obtain ⟨x, hxt, hxc1⟩ := not_disjoint_iff.mp ((mem_filter.mp ht).2 c1 (mem_insert_self _ _))
                obtain ⟨y, hyt, hyc2⟩ := not_disjoint_iff.mp ((mem_filter.mp ht).2 c2 (mem_insert_of_mem (mem_singleton_self _)))
                exact ⟨(x, y), mem_product.mpr ⟨mem_inter.mpr ⟨hxc1, hRem6_sub_V7 t htR hxt⟩, mem_inter.mpr ⟨hyc2, hRem6_sub_V7 t htR hyt⟩⟩, hxt, hyt⟩
              have hinj : Set.InjOn (fun t => if h : t ∈ H then (hmap t h).choose else (v0, v0)) (H : Set (Finset (Fin 13))) := fun t1 h1' t2 h2' heq => by
                have h1m := mem_coe.mp h1'; have h2m := mem_coe.mp h2'
                dsimp only at heq; rw [dif_pos h1m, dif_pos h2m] at heq
                by_contra hne'
                set pr := (hmap t1 h1m).choose
                have hpr_ne : pr.1 ≠ pr.2 := fun h => by
                  have h1v := (mem_inter.mp (mem_product.mp (hmap t1 h1m).choose_spec.1).1)
                  have h2v := (mem_inter.mp (mem_product.mp (hmap t1 h1m).choose_spec.1).2)
                  exact disjoint_left.mp (hpw_all c1 c2 hne) (mem_erase.mpr ⟨fun e => hv0_nV7 (e ▸ h1v.2), h1v.1⟩)
                    (h ▸ mem_erase.mpr ⟨fun e => hv0_nV7 (e ▸ h2v.2), h2v.1⟩)
                have hsub2 : ({pr.1, pr.2} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
                  insert_subset (mem_inter.mpr ⟨(hmap t1 h1m).choose_spec.2.1, (congrArg Prod.fst heq) ▸ (hmap t2 h2m).choose_spec.2.1⟩)
                    (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hmap t1 h1m).choose_spec.2.2, (congrArg Prod.snd heq) ▸ (hmap t2 h2m).choose_spec.2.2⟩))
                have := (card_le_card hsub2).trans (hlin t1 (hRem6_L (mem_filter.mp h1m).1) t2 (hRem6_L (mem_filter.mp h2m).1) hne')
                rw [card_pair hpr_ne] at this; omega
              have hle : H.card ≤ ((sOf c1 ∩ V7) ×ˢ (sOf c2 ∩ V7)).card :=
                card_le_card_of_injOn (fun t => if h : t ∈ H then (hmap t h).choose else (v0, v0))
                  (fun t ht => by have ht' := mem_coe.mp ht; dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hmap t ht').choose_spec.1) hinj
              rw [card_product] at hle; change H.card ≤ 4 - ({c1, c2} : Finset (Fin 5)).card; rw [card_pair hne]; omega
            · -- |A| = 3: at least 2 of A have |(sOf c) ∩ V7| ≤ 1 => product of those 2 is ≤ 1!
              have hA3 : A.card = 3 := by have := card_le_card hAB4; rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin] at this; omega
              obtain ⟨c1, c2, c3, h12, h13, h23, hA_eq⟩ := card_eq_three.mp hA3
              have hex_two1 : ∃ ca cb : Fin 5, ca ∈ A ∧ cb ∈ A ∧ ca ≠ cb ∧ (sOf ca ∩ V7).card ≤ 1 ∧ (sOf cb ∩ V7).card ≤ 1 := by
                have hc1A : c1 ∈ A := hA_eq ▸ mem_insert_self _ _
                have hc2A : c2 ∈ A := hA_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
                have hc3A : c3 ∈ A := hA_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
                by_cases h1' : 2 ≤ (sOf c1 ∩ V7).card
                · have h2' : (sOf c2 ∩ V7).card ≤ 1 := by by_contra h; exact hatmost1_star2 c1 c2 h12 ⟨h1', by omega⟩
                  have h3' : (sOf c3 ∩ V7).card ≤ 1 := by by_contra h; exact hatmost1_star2 c1 c3 h13 ⟨h1', by omega⟩
                  exact ⟨c2, c3, hc2A, hc3A, h23, h2', h3'⟩
                · by_cases h2' : 2 ≤ (sOf c2 ∩ V7).card
                  · have h3' : (sOf c3 ∩ V7).card ≤ 1 := by by_contra h; exact hatmost1_star2 c2 c3 h23 ⟨h2', by omega⟩
                    exact ⟨c1, c3, hc1A, hc3A, h13, by omega, h3'⟩
                  · exact ⟨c1, c2, hc1A, hc2A, h12, by omega, by omega⟩
              obtain ⟨ca, cb, hcaA, hcbA, hcab, hca1, hcb1⟩ := hex_two1
              let H := Rem6.filter fun t => ∀ c ∈ A, ¬ Disjoint t (sOf c)
              have hmap : ∀ t ∈ H, ∃ pr ∈ (sOf ca ∩ V7) ×ˢ (sOf cb ∩ V7), pr.1 ∈ t ∧ pr.2 ∈ t := fun t ht => by
                have htR := (mem_filter.mp ht).1
                obtain ⟨x, hxt, hxca⟩ := not_disjoint_iff.mp ((mem_filter.mp ht).2 ca hcaA)
                obtain ⟨y, hyt, hycb⟩ := not_disjoint_iff.mp ((mem_filter.mp ht).2 cb hcbA)
                exact ⟨(x, y), mem_product.mpr ⟨mem_inter.mpr ⟨hxca, hRem6_sub_V7 t htR hxt⟩, mem_inter.mpr ⟨hycb, hRem6_sub_V7 t htR hyt⟩⟩, hxt, hyt⟩
              have hinj : Set.InjOn (fun t => if h : t ∈ H then (hmap t h).choose else (v0, v0)) (H : Set (Finset (Fin 13))) := fun t1 h1' t2 h2' heq => by
                have h1m := mem_coe.mp h1'; have h2m := mem_coe.mp h2'
                dsimp only at heq; rw [dif_pos h1m, dif_pos h2m] at heq
                by_contra hne'
                set pr := (hmap t1 h1m).choose
                have hpr_ne : pr.1 ≠ pr.2 := fun h => by
                  have h1v := (mem_inter.mp (mem_product.mp (hmap t1 h1m).choose_spec.1).1)
                  have h2v := (mem_inter.mp (mem_product.mp (hmap t1 h1m).choose_spec.1).2)
                  exact disjoint_left.mp (hpw_all ca cb hcab) (mem_erase.mpr ⟨fun e => hv0_nV7 (e ▸ h1v.2), h1v.1⟩)
                    (h ▸ mem_erase.mpr ⟨fun e => hv0_nV7 (e ▸ h2v.2), h2v.1⟩)
                have hsub2 : ({pr.1, pr.2} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
                  insert_subset (mem_inter.mpr ⟨(hmap t1 h1m).choose_spec.2.1, (congrArg Prod.fst heq) ▸ (hmap t2 h2m).choose_spec.2.1⟩)
                    (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hmap t1 h1m).choose_spec.2.2, (congrArg Prod.snd heq) ▸ (hmap t2 h2m).choose_spec.2.2⟩))
                have := (card_le_card hsub2).trans (hlin t1 (hRem6_L (mem_filter.mp h1m).1) t2 (hRem6_L (mem_filter.mp h2m).1) hne')
                rw [card_pair hpr_ne] at this; omega
              have hle : H.card ≤ ((sOf ca ∩ V7) ×ˢ (sOf cb ∩ V7)).card :=
                card_le_card_of_injOn (fun t => if h : t ∈ H then (hmap t h).choose else (v0, v0))
                  (fun t ht => by have ht' := mem_coe.mp ht; dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hmap t ht').choose_spec.1) hinj
              rw [card_product] at hle
              have hmul : (sOf ca ∩ V7).card * (sOf cb ∩ V7).card ≤ 1 := by
                calc _ ≤ 1 * 1 := Nat.mul_le_mul hca1 hcb1
                  _ = 1 := by norm_num
              change H.card ≤ 4 - A.card; omega
          have hA_le3 : A.card ≤ 3 := by have := card_le_card hAB4; rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin] at this; omega
          have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair ht12] at this; omega
  -- Helper: for ANY two disjoint S1, S2 ∈ L3 \ Rem6, if NOT (S1∩V7 ⊆ L7 ∧ |S1∩V7|=2 ∧ S2∩V7 ⊆ L7 ∧ |S2∩V7|=1) and symmetric, then Disj(S1) ∩ Disj(S2) is nonempty!
  have hinter_nonempty : ∀ S1 ∈ L3, S1 ∉ Rem6 → ∀ S2 ∈ L3, S2 ∉ Rem6 → Disjoint S1 S2 →
      (S1 ∩ V7).card + (S2 ∩ V7).card ≤ 2 →
      ((Rem6.filter fun t => Disjoint t S1) ∩ (Rem6.filter fun t => Disjoint t S2)).Nonempty := by
    intro S1 hS1L hS1nR S2 hS2L hS2nR hS12 hsum_le2
    -- |Hit(S1) ∪ Hit(S2)| ≤ 5!
    -- Wait: if |S1∩V7| = 0 or |S2∩V7| = 0: the other hits ≤ 4 < 6 -> nonempty!
    -- If |S1∩V7| = 1 ({x}) and |S2∩V7| = 1 ({y}): x ≠ y (disjoint); if x ∈ L7 or y ∈ L7, sum ≤ 2 + 3 = 5 < 6!
    -- If BOTH x, y ∈ V7 \ L7 (deg 3 each): by hdeg3_collin, x and y share a triple t ∈ Rem6 -> |Hit(x) ∪ Hit(y)| = 3 + 3 - 1 = 5 < 6!
    have hhit_le5 : (Rem6.filter fun t => ¬ Disjoint t S1 ∨ ¬ Disjoint t S2).card ≤ 5 := by
      by_cases h10 : (S1 ∩ V7).card = 0
      · have hsub : Rem6.filter (fun t => ¬ Disjoint t S1 ∨ ¬ Disjoint t S2) ⊆ Rem6.filter fun t => ¬ Disjoint t S2 := fun t ht => by
          rcases (mem_filter.mp ht).2 with h1 | h2
          · exfalso; obtain ⟨x, hxt, hx1⟩ := not_disjoint_iff.mp h1
            have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx1, hRem6_sub_V7 t (mem_filter.mp ht).1 hxt⟩⟩; omega
          · exact mem_filter.mpr ⟨(mem_filter.mp ht).1, h2⟩
        have h2 := (hS_disj_card S2 hS2L hS2nR).2
        have hsp := card_filter_add_card_filter_not (s := Rem6) (fun t => Disjoint t S2)
        have := card_le_card hsub; rw [hRem6_c] at hsp; omega
      · by_cases h20 : (S2 ∩ V7).card = 0
        · have hsub : Rem6.filter (fun t => ¬ Disjoint t S1 ∨ ¬ Disjoint t S2) ⊆ Rem6.filter fun t => ¬ Disjoint t S1 := fun t ht => by
            rcases (mem_filter.mp ht).2 with h1 | h2
            · exact mem_filter.mpr ⟨(mem_filter.mp ht).1, h1⟩
            · exfalso; obtain ⟨x, hxt, hx2⟩ := not_disjoint_iff.mp h2
              have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx2, hRem6_sub_V7 t (mem_filter.mp ht).1 hxt⟩⟩; omega
          have h1 := (hS_disj_card S1 hS1L hS1nR).2
          have hsp := card_filter_add_card_filter_not (s := Rem6) (fun t => Disjoint t S1)
          have := card_le_card hsub; rw [hRem6_c] at hsp; omega
        · obtain ⟨x, hx_eq⟩ := card_eq_one.mp (by omega : (S1 ∩ V7).card = 1)
          obtain ⟨y, hy_eq⟩ := card_eq_one.mp (by omega : (S2 ∩ V7).card = 1)
          have hxV7 : x ∈ V7 := (mem_inter.mp (hx_eq.symm ▸ mem_singleton_self x)).2
          have hyV7 : y ∈ V7 := (mem_inter.mp (hy_eq.symm ▸ mem_singleton_self y)).2
          have hxy : x ≠ y := fun h => disjoint_left.mp hS12 (mem_inter.mp (hx_eq.symm ▸ mem_singleton_self x)).1 (h ▸ (mem_inter.mp (hy_eq.symm ▸ mem_singleton_self y)).1)
          have hsub : Rem6.filter (fun t => ¬ Disjoint t S1 ∨ ¬ Disjoint t S2) ⊆ (Rem6.filter fun t => x ∈ t) ∪ (Rem6.filter fun t => y ∈ t) := fun t ht => by
            rcases (mem_filter.mp ht).2 with h1 | h2
            · obtain ⟨z, hzt, hz1⟩ := not_disjoint_iff.mp h1
              have hzx : z = x := mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨hz1, hRem6_sub_V7 t (mem_filter.mp ht).1 hzt⟩)
              exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, hzx ▸ hzt⟩)
            · obtain ⟨z, hzt, hz2⟩ := not_disjoint_iff.mp h2
              have hzy : z = y := mem_singleton.mp (hy_eq ▸ mem_inter.mpr ⟨hz2, hRem6_sub_V7 t (mem_filter.mp ht).1 hzt⟩)
              exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, hzy ▸ hzt⟩)
          have hdx := hdeg_le3 x; have hdy := hdeg_le3 y
          by_cases hdx3 : (Rem6.filter fun t => x ∈ t).card = 3
          · obtain ⟨t0, ht0R, hxt0, hyt0⟩ := hdeg3_collin x hxV7 hdx3 y hyV7 hxy.symm
            have hi : 1 ≤ ((Rem6.filter fun t => x ∈ t) ∩ (Rem6.filter fun t => y ∈ t)).card :=
              card_pos.mpr ⟨t0, mem_inter.mpr ⟨mem_filter.mpr ⟨ht0R, hxt0⟩, mem_filter.mpr ⟨ht0R, hyt0⟩⟩⟩
            have hcu := card_union_add_card_inter (Rem6.filter fun t => x ∈ t) (Rem6.filter fun t => y ∈ t)
            have := card_le_card hsub; omega
          · have := (card_le_card hsub).trans (card_union_le _ _); omega
    have hsp := card_filter_add_card_filter_not (s := Rem6) (fun t => ¬ Disjoint t S1 ∨ ¬ Disjoint t S2)
    have hEq : (Rem6.filter fun t => ¬ (¬ Disjoint t S1 ∨ ¬ Disjoint t S2)) =
        (Rem6.filter fun t => Disjoint t S1) ∩ (Rem6.filter fun t => Disjoint t S2) := by
      ext t; simp only [mem_filter, mem_inter, not_or, not_not]; tauto
    rw [hEq, hRem6_c] at hsp; exact card_pos.mp (by omega)
  -- Helper: given (xp, xq) = (p, q) or (q, p), and distinct t1, t2 ∈ Rem6 with Disjoint t1 (sOf r), Disjoint t1 xp, Disjoint t2 xq,
  -- and ∀ c ∈ B4, 1 ≤ |((Rem6.erase t1).erase t2).filter (Disjoint · (sOf c))|, close via build_T2_coloring!
  have hclose_fano : ∀ (xp xq t1 t2 : (Finset (Fin 13))), ((xp = p ∧ xq = q) ∨ (xp = q ∧ xq = p)) →
      t1 ∈ Rem6 → t2 ∈ Rem6 → t1 ≠ t2 → Disjoint t1 (sOf r) → Disjoint xp t1 → Disjoint xq t2 →
      (∀ c ∈ B4, 1 ≤ (((Rem6.erase t1).erase t2).filter fun t => Disjoint t (sOf c)).card) →
      HasStar5T2OrT3 L3 v0 sOf := fun xp xq t1 t2 hxpq ht1R ht2R ht12 ht1_r hxp_t1 hxq_t2 h1 => by
    obtain ⟨g, hg_mem, hg_inj⟩ := hHall_Fano t1 t2 ht1R ht2R ht12 h1
    have hxpT : xp ∈ T := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxqT : xq ∈ T := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxp_r : Disjoint xp (sOf r) := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxp_nq : xp ≠ xq := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hpq_ne; exact hpq_ne.symm]
    have ht1_nxp : t1 ≠ xp := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (mem_erase.mp (mem_erase.mp ht1R).2).1; exact (mem_erase.mp ht1R).1]
    have ht1_nxq : t1 ≠ xq := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (mem_erase.mp ht1R).1; exact (mem_erase.mp (mem_erase.mp ht1R).2).1]
    have ht2_nxp : t2 ≠ xp := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (mem_erase.mp (mem_erase.mp ht2R).2).1; exact (mem_erase.mp ht2R).1]
    have ht2_nxq : t2 ≠ xq := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (mem_erase.mp ht2R).1; exact (mem_erase.mp (mem_erase.mp ht2R).2).1]
    have hR4_eq : (Rem6.erase t1).erase t2 = (((T.erase xp).erase t1).erase xq).erase t2 := by
      ext t; simp only [Rem6, mem_erase]
      rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    exact build_T2_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      r xp t1 xq t2 hxpT (hRem6_T ht1R) hxqT (hRem6_T ht2R) hxp_t1 hxq_t2 ht1_nxp.symm ht2_nxq.symm
      ⟨hxp_nq.symm, ht1_nxq.symm⟩ ⟨ht2_nxp, ht12.symm⟩ hxp_r ht1_r g
      (fun c hc => ⟨hR4_eq ▸ (hg_mem c hc).1, (hg_mem c hc).2⟩) hg_inj
  -- Finally, pick (xp, xq) and (t1, t2)!
  -- Note: at most ONE of {p, q} has |· ∩ V7| = 2 (since Disjoint p q and L7 has card 3).
  -- Orient (xp, xq) so |(xq ∩ V7)| ≤ 1! (So |Disj(xq) ∩ Rem6| ≥ 3!)
  have hex_pq_ord : ∃ xp xq : (Finset (Fin 13)), ((xp = p ∧ xq = q) ∨ (xp = q ∧ xq = p)) ∧ (xq ∩ V7).card ≤ 1 := by
    by_cases hq1 : (q ∩ V7).card ≤ 1
    · exact ⟨p, q, Or.inl ⟨rfl, rfl⟩, hq1⟩
    · refine ⟨q, p, Or.inr ⟨rfl, rfl⟩, ?_⟩
      by_contra hp2
      rcases htriple_V7 p hpL hp_nR with h | ⟨hpL7, hpc2⟩
      · omega
      · rcases htriple_V7 q hqL hq_nR with h | ⟨hqL7, hqc2⟩
        · omega
        · have hd : Disjoint (p ∩ V7) (q ∩ V7) := disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hpq (mem_inter.mp h1).1 (mem_inter.mp h2).1
          have hle := card_le_card (union_subset hpL7 hqL7); rw [card_union_of_disjoint hd, hpc2, hqc2, hL7_c] at hle; omega
  obtain ⟨xp, xq, hxpq, hxq_le1⟩ := hex_pq_ord
  have hxpL : xp ∈ L3 := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hxqL : xq ∈ L3 := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hxp_nR : xp ∉ Rem6 := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hxq_nR : xq ∉ Rem6 := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hxp_r : Disjoint xp (sOf r) := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hxq_r : Disjoint xq (sOf r) := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  -- Check whether |(sOf r) ∩ V7| = 2!
  by_cases hr2 : 2 ≤ (sOf r ∩ V7).card
  · -- Then EVERY c ∈ B4 has |(sOf c) ∩ V7| ≤ 1, so |D(c) ∩ Rem6| ≥ 3 -> ANY distinct t1, t2 works!
    -- And since sOf r uses 2 of L7, at most 1 vertex of L7 remains for xp and xq (disjoint!), so AT LEAST ONE of xp, xq misses L7!
    have hB4_ge3 : ∀ c ∈ B4, 3 ≤ (Rem6.filter fun t => Disjoint t (sOf c)).card := fun c hc =>
      (hS_disj_card (sOf c) (hsOf_mem c) (hsOf_nR c)).1 (by by_contra h; exact hatmost1_star2 r c (mem_erase.mp hc).1.symm ⟨hr2, by omega⟩)
    -- Show ∃ (x1, x2) ∈ {(xp, xq), (xq, xp)} such that D(r) ∩ Disj(x1) is nonempty!
    -- Since sOf r ∩ V7 ⊆ L7 (size 2), and xp, xq are disjoint from sOf r, BOTH xp and xq have |· ∩ V7| ≤ 1 (cannot have 2 of L7!),
    -- and at most one can contain the 3rd point of L7 -> the OTHER has x ∩ V7 ⊆ V7 \ L7 (size ≤ 1)!
    -- If x ∩ V7 = ∅, Disj(x) = Rem6 hits D(r)! If x ∩ V7 = {z} (z ∈ V7 \ L7, deg 3), z shares 1 triple with each of the 2 points of sOf r ∩ L7 => hits 2 of the 4 triples of Hit(sOf r) => |Hit(sOf r) ∪ Hit(z)| ≤ 4 + 3 - 2 = 5 < 6!
    rcases htriple_V7 (sOf r) (hsOf_mem r) (hsOf_nR r) with hle1 | ⟨hrL7, hrc2⟩
    · omega
    · obtain ⟨z3, hz3_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hrL7, hL7_c, hrc2] : (L7 \ (sOf r ∩ V7)).card = 1)
      have hex_no_z3 : ∃ x1 x2 : (Finset (Fin 13)), ((x1 = p ∧ x2 = q) ∨ (x1 = q ∧ x2 = p)) ∧ z3 ∉ x1 := by
        by_cases h : z3 ∈ p
        · exact ⟨q, p, Or.inr ⟨rfl, rfl⟩, fun hq => disjoint_left.mp hpq h hq⟩
        · exact ⟨p, q, Or.inl ⟨rfl, rfl⟩, h⟩
      obtain ⟨x1, x2, hx12, hnz3⟩ := hex_no_z3
      have hx1L : x1 ∈ L3 := by rcases hx12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hx2L : x2 ∈ L3 := by rcases hx12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hx1_nR : x1 ∉ Rem6 := by rcases hx12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hx2_nR : x2 ∉ Rem6 := by rcases hx12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hx1_r : Disjoint x1 (sOf r) := by rcases hx12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      -- x1 misses ALL of L7!
      have hx1_disj_L7 : Disjoint x1 L7 := disjoint_left.mpr fun v hv1 hvL7 => by
        by_cases hvr : v ∈ sOf r ∩ V7
        · exact disjoint_left.mp hx1_r hv1 (mem_inter.mp hvr).1
        · exact hnz3 ((mem_singleton.mp (hz3_eq ▸ mem_sdiff.mpr ⟨hvL7, hvr⟩)) ▸ hv1)
      have hx1_le1 : (x1 ∩ V7).card ≤ 1 := by
        rcases htriple_V7 x1 hx1L hx1_nR with h | ⟨hsubL7, hc2⟩
        · exact h
        · exfalso; obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (x1 ∩ V7).card)
          exact disjoint_left.mp hx1_disj_L7 (mem_inter.mp hv).1 (hsubL7 hv)
      -- Prove D(r) ∩ Disj(x1) is nonempty!
      have hex_t1 : ((Rem6.filter fun t => Disjoint t (sOf r)) ∩ (Rem6.filter fun t => Disjoint t x1)).Nonempty := by
        -- Every t ∈ Rem6 with z3 ∈ t is disjoint from sOf r (since z3 ∉ sOf r and no two of L7 share a triple!)!
        have hz3L7 : z3 ∈ L7 := (mem_sdiff.mp (hz3_eq.symm ▸ mem_singleton_self z3)).1
        have hz3_sub_Dr : Rem6.filter (fun t => z3 ∈ t) ⊆ Rem6.filter fun t => Disjoint t (sOf r) := fun t ht => by
          refine mem_filter.mpr ⟨(mem_filter.mp ht).1, disjoint_left.mpr fun y hyt hyr => ?_⟩
          have hyV7 := hRem6_sub_V7 t (mem_filter.mp ht).1 hyt
          have hyL7 : y ∈ L7 := hrL7 (mem_inter.mpr ⟨hyr, hyV7⟩)
          have hyz : y ≠ z3 := fun h => (mem_sdiff.mp (hz3_eq.symm ▸ mem_singleton_self z3)).2 (h ▸ mem_inter.mpr ⟨hyr, hyV7⟩)
          exact hL7_no_share y hyL7 z3 hz3L7 hyz t (mem_filter.mp ht).1 ⟨hyt, (mem_filter.mp ht).2⟩
        -- The 2 triples of Rem6 containing z3 share ONLY z3; x1 misses z3 and |x1 ∩ V7| ≤ 1, so x1 hits at most 1 of them!
        by_cases h0 : (x1 ∩ V7).card = 0
        · obtain ⟨t1, ht1⟩ := card_pos.mp (by rw [(mem_filter.mp hz3L7).2]; decide : 0 < (Rem6.filter fun t => z3 ∈ t).card)
          refine ⟨t1, mem_inter.mpr ⟨hz3_sub_Dr ht1, mem_filter.mpr ⟨(mem_filter.mp ht1).1, disjoint_left.mpr fun y hyt hy1 => ?_⟩⟩⟩
          have := card_pos.mpr ⟨y, mem_inter.mpr ⟨hy1, hRem6_sub_V7 t1 (mem_filter.mp ht1).1 hyt⟩⟩; omega
        · obtain ⟨y0, hy0_eq⟩ := card_eq_one.mp (by omega : (x1 ∩ V7).card = 1)
          have hy0_ne_z3 : y0 ≠ z3 := fun h => hnz3 (h ▸ (mem_inter.mp (hy0_eq.symm ▸ mem_singleton_self y0)).1)
          -- At most 1 triple of Rem6 contains both z3 and y0 (linearity)!
          have hle1 : ((Rem6.filter fun t => z3 ∈ t).filter fun t => y0 ∈ t).card ≤ 1 := by
            by_contra hgt1; obtain ⟨ta, hta, tb, htb, hne⟩ := one_lt_card.mp (by omega : 1 < ((Rem6.filter fun t => z3 ∈ t).filter fun t => y0 ∈ t).card)
            have hsub2 : ({z3, y0} : Finset (Fin 13)) ⊆ ta ∩ tb :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp hta).1).2, (mem_filter.mp (mem_filter.mp htb).1).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hta).2, (mem_filter.mp htb).2⟩))
            have := (card_le_card hsub2).trans (hlin ta (hRem6_L (mem_filter.mp (mem_filter.mp hta).1).1) tb (hRem6_L (mem_filter.mp (mem_filter.mp htb).1).1) hne)
            rw [card_pair hy0_ne_z3.symm] at this; omega
          have hsp := card_filter_add_card_filter_not (s := Rem6.filter fun t => z3 ∈ t) (fun t => y0 ∈ t)
          rw [(mem_filter.mp hz3L7).2] at hsp
          obtain ⟨t1, ht1⟩ := card_pos.mp (by omega : 0 < ((Rem6.filter fun t => z3 ∈ t).filter fun t => y0 ∉ t).card)
          have ht1z := (mem_filter.mp ht1).1; have hny0 := (mem_filter.mp ht1).2
          refine ⟨t1, mem_inter.mpr ⟨hz3_sub_Dr ht1z, mem_filter.mpr ⟨(mem_filter.mp ht1z).1, disjoint_left.mpr fun y hyt hy1 => ?_⟩⟩⟩
          have hy_eq : y = y0 := mem_singleton.mp (hy0_eq ▸ mem_inter.mpr ⟨hy1, hRem6_sub_V7 t1 (mem_filter.mp ht1z).1 hyt⟩)
          exact hny0 (hy_eq ▸ hyt)
      obtain ⟨t1, ht1⟩ := hex_t1
      have ht1R := (mem_filter.mp (mem_inter.mp ht1).1).1
      have ht1_r := (mem_filter.mp (mem_inter.mp ht1).1).2
      have ht1_x1 := (mem_filter.mp (mem_inter.mp ht1).2).2
      have h2_ge2 := (hS_disj_card x2 hx2L hx2_nR).2
      obtain ⟨t2, ht2⟩ := card_pos.mp (by
        have := card_erase_le (s := Rem6.filter fun t => Disjoint t x2) (a := t1)
        by_cases hmem : t1 ∈ Rem6.filter fun t => Disjoint t x2
        · rw [card_erase_of_mem hmem]; omega
        · rw [erase_eq_of_notMem hmem]; omega : 0 < ((Rem6.filter fun t => Disjoint t x2).erase t1).card)
      have ht2_ne1 := (mem_erase.mp ht2).1
      have ht2R := (mem_filter.mp (mem_erase.mp ht2).2).1
      have ht2_x2 := (mem_filter.mp (mem_erase.mp ht2).2).2
      refine hclose_fano x1 x2 t1 t2 hx12 ht1R ht2R ht2_ne1.symm ht1_r ht1_x1.symm ht2_x2.symm (fun c hc => ?_)
      have hge3 := hB4_ge3 c hc
      have hsub : Rem6.filter (fun t => Disjoint t (sOf c)) ⊆ (((Rem6.erase t1).erase t2).filter fun t => Disjoint t (sOf c)) ∪ {t1, t2} := fun t ht => by
        by_cases h12 : t = t1 ∨ t = t2
        · rcases h12 with h1' | h2'
          · rw [h1']; exact mem_union_right _ (mem_insert_self t1 {t2})
          · rw [h2']; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self t2))
        · push Not at h12; exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
      have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair ht2_ne1.symm] at this; omega
  · -- |(sOf r) ∩ V7| ≤ 1! AND |(xq ∩ V7)| ≤ 1!
    -- So by hinter_nonempty, D(r) ∩ Disj(xq) is NONEMPTY!
    -- Wait: we also want {t1, t2} ≠ D(c0) for the AT MOST ONE c0 ∈ B4 with |D(c0) ∩ Rem6| = 2!
    -- If we pick t1 ∈ D(r) ∩ Disj(xp) (when |xp ∩ V7| ≤ 1), then |Disj(xq) ∩ Rem6| ≥ 3 -> at least 2 choices for t2 ≠ t1, so we can avoid D(c0) (size 2)!
    -- What if |xp ∩ V7| = 2 (so xp ∩ V7 ⊆ L7, size 2)?
    --   Then xq has |xq ∩ V7| ≤ 1, AND ANY c0 ∈ B4 with |sOf c0 ∩ V7| = 2 MUST share a vertex of L7 with xp (since 2+2 > 3)!
    --   In fact, pick t1 ∈ D(r) ∩ Disj(xq) (nonempty by hinter_nonempty since |sOf r ∩ V7| ≤ 1 and |xq ∩ V7| ≤ 1!),
    --   and pick t2 ∈ (Disj(xp) ∩ Rem6).erase t1 (nonempty since |Disj(xp)| ≥ 2)!
    --   WAIT: what if {t1, t2} = D(c0) (so t1, t2 ∈ D(c0), which means t2 ∈ Disj(xp) ∩ D(c0))?!
    --   Look: D(xp) is the 2 lines through the unique point z_p ∈ L7 \ xp, and D(c0) is the 2 lines through z_c ∈ L7 \ sOf c0!
    --   If z_p ≠ z_c, then Disj(xp) and D(c0) are DISJOINT (by hL7_no_share!), so t2 ∈ Disj(xp) CANNOT lie in D(c0)!!
    --   If z_p = z_c, then Disj(xp) = D(c0) (so t1 ∈ D(c0) => t1 ∈ Disj(xp)!). Wait: then BOTH xp and sOf c0 use the SAME 2 points of L7!
    --   Then pick t1 ∈ Disj(xp) = D(c0) (and t1 ∈ D(r) since t1 was in D(r) ∩ D(c0)!) -> swap roles: x1 = xp gets t1, and x2 = xq (which has |Disj(xq)| ≥ 3!) picks t2 ∈ Disj(xq) \ D(c0) (exists since 3 > 2!)!!
    have hr1 : (sOf r ∩ V7).card ≤ 1 := by omega
    by_cases hex_c0 : ∃ c0 ∈ B4, 2 ≤ (sOf c0 ∩ V7).card
    · obtain ⟨c0, hc0B4, hc0_2⟩ := hex_c0
      have hB4_other_ge3 : ∀ c ∈ B4, c ≠ c0 → 3 ≤ (Rem6.filter fun t => Disjoint t (sOf c)).card := fun c hc hne =>
        (hS_disj_card (sOf c) (hsOf_mem c) (hsOf_nR c)).1 (by by_contra h; exact hatmost1_star2 c0 c hne.symm ⟨hc0_2, by omega⟩)
      have hclose_avoid_c0 : ∀ (x1 x2 t1 t2 : (Finset (Fin 13))), ((x1 = p ∧ x2 = q) ∨ (x1 = q ∧ x2 = p)) →
          t1 ∈ Rem6 → t2 ∈ Rem6 → t1 ≠ t2 → Disjoint t1 (sOf r) → Disjoint x1 t1 → Disjoint x2 t2 →
          (∃ t ∈ (Rem6.erase t1).erase t2, Disjoint t (sOf c0)) → HasStar5T2OrT3 L3 v0 sOf :=
        fun x1 x2 t1 t2 hx12 ht1R ht2R ht12 ht1_r hx1_t1 hx2_t2 hc0_ok =>
          hclose_fano x1 x2 t1 t2 hx12 ht1R ht2R ht12 ht1_r hx1_t1 hx2_t2 (fun c hc => by
            by_cases hcc0 : c = c0
            · rw [hcc0]; obtain ⟨t, ht, hdj⟩ := hc0_ok; exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hdj⟩⟩
            · have hge3 := hB4_other_ge3 c hc hcc0
              have hsub : Rem6.filter (fun t => Disjoint t (sOf c)) ⊆ (((Rem6.erase t1).erase t2).filter fun t => Disjoint t (sOf c)) ∪ {t1, t2} := fun t ht => by
                by_cases h12 : t = t1 ∨ t = t2
                · rcases h12 with h1' | h2'
                  · rw [h1']; exact mem_union_right _ (mem_insert_self t1 {t2})
                  · rw [h2']; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self t2))
                · push Not at h12; exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
              have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair ht12] at this; omega)
      -- Pick t1 ∈ D(r) ∩ Disj(xq) (nonempty by hinter_nonempty)!
      obtain ⟨t1, ht1⟩ := hinter_nonempty (sOf r) (hsOf_mem r) (hsOf_nR r) xq hxqL hxq_nR hxq_r.symm (by omega)
      have ht1R := (mem_filter.mp (mem_inter.mp ht1).1).1
      have ht1_r := (mem_filter.mp (mem_inter.mp ht1).1).2
      have ht1_xq := (mem_filter.mp (mem_inter.mp ht1).2).2
      have hDc0_ge2 := (hS_disj_card (sOf c0) (hsOf_mem c0) (hsOf_nR c0)).2
      have hxp_ge2 := (hS_disj_card xp hxpL hxp_nR).2
      have hxq_ge3 := (hS_disj_card xq hxqL hxq_nR).1 hxq_le1
      -- Case A: ∃ t2 ∈ (Rem6.filter (Disjoint · xp)).erase t1 that does NOT wipe out D(c0)!
      by_cases hgood : ∃ t2 ∈ (Rem6.filter fun t => Disjoint t xp).erase t1, ∃ t ∈ (Rem6.erase t1).erase t2, Disjoint t (sOf c0)
      · obtain ⟨t2, ht2, hc0_ok⟩ := hgood
        have ht2_ne1 := (mem_erase.mp ht2).1
        have ht2R := (mem_filter.mp (mem_erase.mp ht2).2).1
        have ht2_xp := (mem_filter.mp (mem_erase.mp ht2).2).2
        have hxqxp : (xq = p ∧ xp = q) ∨ (xq = q ∧ xp = p) := hxpq.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
        exact hclose_avoid_c0 xq xp t1 t2 hxqxp ht1R ht2R ht2_ne1.symm ht1_r ht1_xq.symm ht2_xp.symm hc0_ok
      · -- Every t2 ∈ Disj(xp).erase t1 wipes out D(c0)! That forces |D(c0)| = 2, t1 ∈ D(c0), and Disj(xp) = D(c0), so t1 ∈ Disj(xp)!
        push Not at hgood
        obtain ⟨t2_0, ht2_0⟩ := card_pos.mp (by
          by_cases hmem : t1 ∈ Rem6.filter fun t => Disjoint t xp
          · rw [card_erase_of_mem hmem]; omega
          · rw [erase_eq_of_notMem hmem]; omega : 0 < ((Rem6.filter fun t => Disjoint t xp).erase t1).card)
        have hbad0 := hgood t2_0 ht2_0
        have ht20_ne1 := (mem_erase.mp ht2_0).1
        have hDc0_sub : Rem6.filter (fun t => Disjoint t (sOf c0)) ⊆ {t1, t2_0} := fun t ht => by
          by_contra hnot
          have h1' : t ≠ t1 := fun h => hnot (by rw [h]; exact mem_insert_self _ _)
          have h2' : t ≠ t2_0 := fun h => hnot (by rw [h]; exact mem_insert_of_mem (mem_singleton_self _))
          exact hbad0 t (mem_erase.mpr ⟨h2', mem_erase.mpr ⟨h1', (mem_filter.mp ht).1⟩⟩) (mem_filter.mp ht).2
        have hDc0_eq : Rem6.filter (fun t => Disjoint t (sOf c0)) = {t1, t2_0} :=
          eq_of_subset_of_card_le hDc0_sub (by rw [card_pair ht20_ne1.symm]; exact hDc0_ge2)
        -- Also if Disj(xp) had ANY other element t2_1 ≠ t1, t2_0, then t2_0 ∈ (Rem6.erase t1).erase t2_1 ∩ D(c0) would contradict hgood t2_1!
        -- So Disj(xp) ⊆ {t1, t2_0}, hence Disj(xp) = {t1, t2_0} (since |Disj(xp)| ≥ 2), so t1 ∈ Disj(xp)!
        have hDxp_sub : Rem6.filter (fun t => Disjoint t xp) ⊆ {t1, t2_0} := fun t ht => by
          by_contra hnot
          have h1' : t ≠ t1 := fun h => hnot (by rw [h]; exact mem_insert_self _ _)
          have h2' : t ≠ t2_0 := fun h => hnot (by rw [h]; exact mem_insert_of_mem (mem_singleton_self _))
          have ht20_c0 : t2_0 ∈ Rem6.filter fun x => Disjoint x (sOf c0) := hDc0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self t2_0)
          exact hgood t (mem_erase.mpr ⟨h1', ht⟩) t2_0 (mem_erase.mpr ⟨h2'.symm, mem_erase.mpr ⟨ht20_ne1, (mem_filter.mp ht20_c0).1⟩⟩) (mem_filter.mp ht20_c0).2
        have hDxp_eq : Rem6.filter (fun t => Disjoint t xp) = {t1, t2_0} :=
          eq_of_subset_of_card_le hDxp_sub (by rw [card_pair ht20_ne1.symm]; exact hxp_ge2)
        have ht1_xp : Disjoint t1 xp := (mem_filter.mp (show t1 ∈ Rem6.filter fun t => Disjoint t xp by rw [hDxp_eq]; exact mem_insert_self _ _)).2
        -- Now pick t2 ∈ Disj(xq) \ {t1, t2_0} (exists since |Disj(xq)| ≥ 3 > 2)!
        have hdiff_pos : 0 < ((Rem6.filter fun t => Disjoint t xq) \ {t1, t2_0}).card := by
          have hsp := card_sdiff_add_card_inter (Rem6.filter fun t => Disjoint t xq) {t1, t2_0}
          have hi : ((Rem6.filter fun t => Disjoint t xq) ∩ {t1, t2_0}).card ≤ 2 := (card_le_card inter_subset_right).trans (by rw [card_pair ht20_ne1.symm])
          omega
        obtain ⟨t2, ht2⟩ := card_pos.mp hdiff_pos
        have ht2R := (mem_filter.mp (mem_sdiff.mp ht2).1).1
        have ht2_xq := (mem_filter.mp (mem_sdiff.mp ht2).1).2
        have ht2_n1 : t2 ≠ t1 := fun h => (mem_sdiff.mp ht2).2 (by rw [h]; exact mem_insert_self _ _)
        have ht2_n20 : t2 ≠ t2_0 := fun h => (mem_sdiff.mp ht2).2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self _))
        have ht20_c0 : t2_0 ∈ Rem6.filter fun x => Disjoint x (sOf c0) := hDc0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self t2_0)
        exact hclose_avoid_c0 xp xq t1 t2 hxpq ht1R ht2R ht2_n1.symm ht1_r ht1_xp.symm ht2_xq.symm
          ⟨t2_0, mem_erase.mpr ⟨ht2_n20.symm, mem_erase.mpr ⟨ht20_ne1, (mem_filter.mp ht20_c0).1⟩⟩, (mem_filter.mp ht20_c0).2⟩
    · -- NO c0 ∈ B4 has |sOf c0 ∩ V7| ≥ 2 => EVERY c ∈ B4 has |D(c) ∩ Rem6| ≥ 3!
      push Not at hex_c0
      have hB4_ge3 : ∀ c ∈ B4, 3 ≤ (Rem6.filter fun t => Disjoint t (sOf c)).card := fun c hc =>
        (hS_disj_card (sOf c) (hsOf_mem c) (hsOf_nR c)).1 (by have := hex_c0 c hc; omega)
      obtain ⟨t1, ht1⟩ := hinter_nonempty (sOf r) (hsOf_mem r) (hsOf_nR r) xq hxqL hxq_nR hxq_r.symm (by omega)
      have ht1R := (mem_filter.mp (mem_inter.mp ht1).1).1
      have ht1_r := (mem_filter.mp (mem_inter.mp ht1).1).2
      have ht1_xq := (mem_filter.mp (mem_inter.mp ht1).2).2
      have hxp_ge2 := (hS_disj_card xp hxpL hxp_nR).2
      obtain ⟨t2, ht2⟩ := card_pos.mp (by
        by_cases hmem : t1 ∈ Rem6.filter fun t => Disjoint t xp
        · rw [card_erase_of_mem hmem]; omega
        · rw [erase_eq_of_notMem hmem]; omega : 0 < ((Rem6.filter fun t => Disjoint t xp).erase t1).card)
      have ht2_ne1 := (mem_erase.mp ht2).1
      have ht2R := (mem_filter.mp (mem_erase.mp ht2).2).1
      have ht2_xp := (mem_filter.mp (mem_erase.mp ht2).2).2
      have hxqxp : (xq = p ∧ xp = q) ∨ (xq = q ∧ xp = p) := hxpq.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
      refine hclose_fano xq xp t1 t2 hxqxp ht1R ht2R ht2_ne1.symm ht1_r ht1_xq.symm ht2_xp.symm (fun c hc => ?_)
      have hge3 := hB4_ge3 c hc
      have hsub : Rem6.filter (fun t => Disjoint t (sOf c)) ⊆ (((Rem6.erase t1).erase t2).filter fun t => Disjoint t (sOf c)) ∪ {t1, t2} := fun t ht => by
        by_cases h12 : t = t1 ∨ t = t2
        · rcases h12 with h1' | h2'
          · rw [h1']; exact mem_union_right _ (mem_insert_self t1 {t2})
          · rw [h2']; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self t2))
        · push Not at h12; exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
      have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair ht2_ne1.symm] at this; omega

/-! ## Part A Final Assembly: `case4_L0`, `case4_of_rpq_not_L2K4`, `exists_T2_or_T3_of_case4`,
    and top-level `exists_star5_T2_or_T3_of_alpha3`. -/

/-- Case 4 `|L| = 0`: closes ALL subcases (`|P1| = 4`, `K_6`, no bad `A2`, 1 bad `A2`, 2 disjoint bad `A2, A2'`). -/
lemma case4_L0 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (r : Fin 5) (p q : (Finset (Fin 13))) (hpT : p ∈ T) (hqT : q ∈ T) (hpq_ne : p ≠ q) (hpq : Disjoint p q)
    (hp_r : Disjoint p (sOf r)) (hq_r : Disjoint q (sOf r))
    (hL0 : ∀ A ⊆ univ.erase r, A.Nonempty → A.card + 1 ≤ (((T.erase p).erase q).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card) :
    HasStar5T2OrT3 L3 v0 sOf := by
  let Rem6 : Finset (Finset (Fin 13)) := (T.erase p).erase q
  let B4 : Finset (Fin 5) := univ.erase r
  change ∀ A ⊆ B4, A.Nonempty → A.card + 1 ≤ (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card at hL0
  have hB4_c : B4.card = 4 := by rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]
  have hRem6_c : Rem6.card = 6 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hpq_ne.symm, hqT⟩), card_erase_of_mem hpT, hT8]
  have hRem6_T : Rem6 ⊆ T := fun t ht => mem_of_mem_erase (mem_of_mem_erase ht)
  have hRem6_B4 : Rem6.filter (fun t => ∃ c ∈ B4, Disjoint t (sOf c)) = Rem6 := by
    have hT_all := star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def B4 (by omega)
    ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro ht
    exact (mem_filter.mp (show t ∈ T.filter fun x => ∃ c ∈ B4, Disjoint x (sOf c) by rw [hT_all]; exact hRem6_T ht)).2
  -- Branch 1: ∃ A1 ⊆ B4 with |A1| = 3 ∧ |N_{Rem6}(A1)| = 4 => case4_L0_P4!
  by_cases hP4 : ∃ A1 ⊆ B4, A1.card = 3 ∧ (Rem6.filter fun t => ∃ c ∈ A1, Disjoint t (sOf c)).card = 4
  · obtain ⟨A1, hA1B4, hA1c, hP1c⟩ := hP4
    exact case4_L0_P4 L3 hcard3 hlin hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      r p q hpT hqT hpq_ne hpq hp_r hq_r hL0 A1 hA1B4 hA1c hP1c
  -- Branch 2: Rem6 is pairwise intersecting (K_6) => case4_L0_K6!
  · by_cases hK6 : ∀ a ∈ Rem6, ∀ b ∈ Rem6, (a ∩ b).Nonempty
    · exact case4_L0_K6 L3 hcard3 hlin hnoK7 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
        r p q hpT hqT hpq_ne hpq hp_r hq_r hK6
    · push Not at hP4
      have hN3_ge5 : ∀ A ⊆ B4, A.card = 3 → 5 ≤ (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := fun A hAB4 hAc => by
        have h4 := hL0 A hAB4 (card_pos.mp (by omega)); have hne := hP4 A hAB4 hAc; omega
      -- Helper: any disjoint pair {a, b} ⊆ Rem6 preserving |N_{R4}(A2)| ≥ 2 for all |A2| = 2 closes via T2 or T3!
      have hclose_ab : ∀ a ∈ Rem6, ∀ b ∈ Rem6, a ≠ b → Disjoint a b →
          (∀ A ⊆ B4, A.card = 2 → 2 ≤ (((Rem6.erase a).erase b).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card) →
          HasStar5T2OrT3 L3 v0 sOf := fun a haR b hbR hab_ne hab hA2_ok => by
        let R4 := (Rem6.erase a).erase b
        have hR4_c : R4.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hab_ne.symm, hbR⟩), card_erase_of_mem haR, hRem6_c]
        have haT := hRem6_T haR; have hbT := hRem6_T hbR
        have ha_npq : a ≠ p ∧ a ≠ q := ⟨(mem_erase.mp (mem_erase.mp haR).2).1, (mem_erase.mp haR).1⟩
        have hb_npq : b ≠ p ∧ b ≠ q := ⟨(mem_erase.mp (mem_erase.mp hbR).2).1, (mem_erase.mp hbR).1⟩
        have hR4_ge3 : ∀ A ⊆ B4, A.card = 3 → 3 ≤ (R4.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := fun A hAB4 hAc => by
          have h5 := hN3_ge5 A hAB4 hAc
          have hsub : Rem6.filter (fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆ (R4.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {a, b} := fun t ht => by
            by_cases h12 : t = a ∨ t = b
            · rcases h12 with h1' | h2'
              · rw [h1']; exact mem_union_right _ (mem_insert_self a {b})
              · rw [h2']; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self b))
            · push Not at h12; exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
          have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hab_ne] at this; omega
        have hR4_B4 : R4.filter (fun t => ∃ c ∈ B4, Disjoint t (sOf c)) = R4 := by
          ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro ht
          exact (mem_filter.mp (show t ∈ Rem6.filter fun x => ∃ c ∈ B4, Disjoint x (sOf c) by rw [hRem6_B4]; exact mem_of_mem_erase (mem_of_mem_erase ht))).2
        by_cases h1 : ∀ c ∈ B4, 1 ≤ (R4.filter fun t => Disjoint t (sOf c)).card
        · obtain ⟨g, hg_mem, hg_inj⟩ := exists_matching_of_hall sOf B4 R4 (fun A hAB4 => by
            by_cases h0 : A.card = 0
            · omega
            · by_cases ha1 : A.card = 1
              · obtain ⟨c, rfl⟩ := card_eq_one.mp ha1; simpa using h1 c (hAB4 (mem_singleton_self c))
              · by_cases ha2 : A.card = 2
                · rw [ha2]; exact hA2_ok A hAB4 ha2
                · by_cases ha3 : A.card = 3
                  · rw [ha3]; exact hR4_ge3 A hAB4 ha3
                  · have hA_eq : A = B4 := eq_of_subset_of_card_le hAB4 (by have := card_le_card hAB4; omega)
                    rw [hA_eq, hR4_B4, hR4_c, hB4_c])
          exact build_T2_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
            r p q a b hpT hqT haT hbT hpq hab hpq_ne hab_ne ha_npq hb_npq hp_r hq_r g hg_mem hg_inj
        · push Not at h1; obtain ⟨c1, hc1B4, hc1_zero⟩ := h1
          have hc1r : c1 ≠ r := (mem_erase.mp hc1B4).1
          have hNc1_ge2 : 2 ≤ (Rem6.filter fun t => Disjoint t (sOf c1)).card := by
            have := hL0 {c1} (singleton_subset_iff.mpr hc1B4) (singleton_nonempty c1)
            simpa using this
          have hsub_ab : Rem6.filter (fun t => Disjoint t (sOf c1)) ⊆ {a, b} := fun t ht => by
            by_contra hnab
            have hna : t ≠ a := fun h => hnab (by rw [h]; exact mem_insert_self a {b})
            have hnb : t ≠ b := fun h => hnab (by rw [h]; exact mem_insert_of_mem (mem_singleton_self b))
            have htR4 : t ∈ R4.filter fun x => Disjoint x (sOf c1) :=
              mem_filter.mpr ⟨mem_erase.mpr ⟨hnb, mem_erase.mpr ⟨hna, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩
            have := card_pos.mpr ⟨t, htR4⟩; omega
          have heq_ab : Rem6.filter (fun t => Disjoint t (sOf c1)) = {a, b} :=
            eq_of_subset_of_card_le hsub_ab (by rw [card_pair hab_ne]; exact hNc1_ge2)
          have ha_c1 : Disjoint a (sOf c1) := (mem_filter.mp (show a ∈ Rem6.filter fun t => Disjoint t (sOf c1) by rw [heq_ab]; exact mem_insert_self _ _)).2
          have hb_c1 : Disjoint b (sOf c1) := (mem_filter.mp (show b ∈ Rem6.filter fun t => Disjoint t (sOf c1) by rw [heq_ab]; exact mem_insert_of_mem (mem_singleton_self _))).2
          obtain ⟨g, hg_mem, hg_inj⟩ := exists_matching_of_hall sOf (B4.erase c1) R4 (fun A hAB3 => by
            by_cases h0 : A.card = 0
            · omega
            · have hAB4 := hAB3.trans (erase_subset _ _)
              have hc1A : c1 ∉ A := fun h => (mem_erase.mp (hAB3 h)).1 rfl
              have heq_c1 : (R4.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) = R4.filter fun t => ∃ c ∈ insert c1 A, Disjoint t (sOf c) := by
                ext t; simp only [mem_filter, mem_insert]; constructor
                · rintro ⟨htR4, c, hcA, hdj⟩; exact ⟨htR4, c, Or.inr hcA, hdj⟩
                · rintro ⟨htR4, c, hc_eq | hcA, hdj⟩
                  · have ht_f : t ∈ R4.filter fun x => Disjoint x (sOf c1) := mem_filter.mpr ⟨htR4, hc_eq ▸ hdj⟩
                    have := card_pos.mpr ⟨t, ht_f⟩; omega
                  · exact ⟨htR4, c, hcA, hdj⟩
              rw [heq_c1]
              by_cases ha1 : A.card = 1
              · have h2 : 2 ≤ (R4.filter fun t => ∃ c ∈ insert c1 A, Disjoint t (sOf c)).card :=
                  hA2_ok (insert c1 A) (insert_subset hc1B4 hAB4) (by rw [card_insert_of_notMem hc1A, ha1])
                omega
              · by_cases ha2 : A.card = 2
                · have := hR4_ge3 (insert c1 A) (insert_subset hc1B4 hAB4) (by rw [card_insert_of_notMem hc1A, ha2]); omega
                · have hA_eq : insert c1 A = B4 := eq_of_subset_of_card_le (insert_subset hc1B4 hAB4) (by
                    have := card_le_card hAB3; rw [card_erase_of_mem hc1B4, hB4_c] at this; rw [card_insert_of_notMem hc1A]; omega)
                  rw [hA_eq, hR4_B4, hR4_c]; have := card_le_card hAB3; rw [card_erase_of_mem hc1B4, hB4_c] at this; omega)
          exact build_T3_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
            r c1 hc1r.symm p q a b hpT hqT haT hbT hpq hab hpq_ne hab_ne ha_npq hb_npq hp_r hq_r ha_c1 hb_c1 g hg_mem hg_inj
      -- Check if ANY A2 ⊆ B4 (|A2| = 2) has |N_{Rem6}(A2)| = 3!
      by_cases hbad2 : ∃ A2 ⊆ B4, A2.card = 2 ∧ (Rem6.filter fun t => ∃ c ∈ A2, Disjoint t (sOf c)).card = 3
      · obtain ⟨A2, hA2B4, hA2c, hNA2⟩ := hbad2
        -- Any other bad A2' MUST equal B4 \ A2 (by submodularity + |N3| ≥ 5 + |L|=0)!
        have hbad_eq_or_comp : ∀ A' ⊆ B4, A'.card = 2 → (Rem6.filter fun t => ∃ c ∈ A', Disjoint t (sOf c)).card = 3 →
            A' = A2 ∨ A' = B4 \ A2 := fun A' hA'B4 hA'c hNA' => by
          by_cases hdisj : Disjoint A' A2
          · right
            refine eq_of_subset_of_card_le (fun c hc => mem_sdiff.mpr ⟨hA'B4 hc, fun h => disjoint_left.mp hdisj hc h⟩) ?_
            rw [card_sdiff_of_subset hA2B4, hB4_c, hA2c, hA'c]
          · left
            by_contra hne
            have hi_pos : 1 ≤ (A' ∩ A2).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hdisj)
            have hi_lt2 : (A' ∩ A2).card < 2 := by
              by_contra hge2
              have h1 : A' ∩ A2 = A' := eq_of_subset_of_card_le inter_subset_left (by omega)
              have h2 : A' ∩ A2 = A2 := eq_of_subset_of_card_le inter_subset_right (by omega)
              exact hne (h1.symm.trans h2)
            have hi1 : (A' ∩ A2).card = 1 := by omega
            have hu3 : (A' ∪ A2).card = 3 := by have := card_union_add_card_inter A' A2; omega
            have hN_uni := hN3_ge5 (A' ∪ A2) (union_subset hA'B4 hA2B4) hu3
            have hN_int := hL0 (A' ∩ A2) (inter_subset_left.trans hA'B4) (card_pos.mp (by omega))
            have hsub_u : Rem6.filter (fun t => ∃ c ∈ A' ∪ A2, Disjoint t (sOf c)) =
                (Rem6.filter fun t => ∃ c ∈ A', Disjoint t (sOf c)) ∪ (Rem6.filter fun t => ∃ c ∈ A2, Disjoint t (sOf c)) := by
              ext t; simp only [mem_filter, mem_union]; constructor
              · rintro ⟨ht, c, h1 | h2, hdj⟩ <;> [exact Or.inl ⟨ht, c, h1, hdj⟩; exact Or.inr ⟨ht, c, h2, hdj⟩]
              · rintro (⟨ht, c, h1, hdj⟩ | ⟨ht, c, h2, hdj⟩) <;> [exact ⟨ht, c, Or.inl h1, hdj⟩; exact ⟨ht, c, Or.inr h2, hdj⟩]
            have hsub_i : Rem6.filter (fun t => ∃ c ∈ A' ∩ A2, Disjoint t (sOf c)) ⊆
                (Rem6.filter fun t => ∃ c ∈ A', Disjoint t (sOf c)) ∩ (Rem6.filter fun t => ∃ c ∈ A2, Disjoint t (sOf c)) := fun t ht => by
              obtain ⟨c, hc, hdj⟩ := (mem_filter.mp ht).2
              exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ht).1, c, (mem_inter.mp hc).1, hdj⟩,
                mem_filter.mpr ⟨(mem_filter.mp ht).1, c, (mem_inter.mp hc).2, hdj⟩⟩
            have hcu := card_union_add_card_inter (Rem6.filter fun t => ∃ c ∈ A', Disjoint t (sOf c)) (Rem6.filter fun t => ∃ c ∈ A2, Disjoint t (sOf c))
            have hle_i := card_le_card hsub_i
            rw [← hsub_u] at hcu; omega
        let P1 : Finset (Finset (Fin 13)) := Rem6.filter fun t => ∃ c ∈ A2, Disjoint t (sOf c)
        let Q : Finset (Finset (Fin 13)) := Rem6 \ P1
        let A2' : Finset (Fin 5) := B4 \ A2
        have hP1c : P1.card = 3 := hNA2
        have hQc : Q.card = 3 := by rw [card_sdiff_of_subset (filter_subset _ _), hRem6_c, hP1c]
        have hA2'c : A2'.card = 2 := by rw [card_sdiff_of_subset hA2B4, hB4_c, hA2c]
        -- Note: if |N_{Rem6}(A2')| = 3 then N_{Rem6}(A2') = Q (since N(A2) ∪ N(A2') = Rem6)!
        have hNA2'_eq_Q : (Rem6.filter fun t => ∃ c ∈ A2', Disjoint t (sOf c)).card = 3 →
            (Rem6.filter fun t => ∃ c ∈ A2', Disjoint t (sOf c)) = Q := fun h3 => by
          have hsub : Q ⊆ Rem6.filter fun t => ∃ c ∈ A2', Disjoint t (sOf c) := fun t ht => by
            have htR := (mem_sdiff.mp ht).1
            obtain ⟨c, hcB4, hdj⟩ := (mem_filter.mp (show t ∈ Rem6.filter fun x => ∃ c ∈ B4, Disjoint x (sOf c) by rw [hRem6_B4]; exact htR)).2
            have hc_nA2 : c ∉ A2 := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨htR, c, h, hdj⟩)
            exact mem_filter.mpr ⟨htR, c, mem_sdiff.mpr ⟨hcB4, hc_nA2⟩, hdj⟩
          exact (eq_of_subset_of_card_le hsub (by rw [hQc, h3])).symm
        -- Subcase 1: ∃ cross disjoint pair (a ∈ Q, b ∈ P1) => avoids BOTH A2 and A2' -> hclose_ab!
        by_cases hcross : ∃ a ∈ Q, ∃ b ∈ P1, Disjoint a b
        · obtain ⟨a, haQ, b, hbP1, hab⟩ := hcross
          have hab_ne : a ≠ b := fun h => (mem_sdiff.mp haQ).2 (h ▸ hbP1)
          refine hclose_ab a (mem_sdiff.mp haQ).1 b (mem_filter.mp hbP1).1 hab_ne hab (fun A hAB4 hAc => ?_)
          by_cases h3 : (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card = 3
          · rcases hbad_eq_or_comp A hAB4 hAc h3 with hAA2 | hAA2'
            · rw [hAA2]
              have hsub : P1 ⊆ (((Rem6.erase a).erase b).filter fun t => ∃ c ∈ A2, Disjoint t (sOf c)) ∪ {b} := fun t ht => by
                by_cases htb : t = b
                · rw [htb]; exact mem_union_right _ (mem_singleton_self b)
                · have hta : t ≠ a := fun h => (mem_sdiff.mp haQ).2 (h ▸ ht)
                  exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨htb, mem_erase.mpr ⟨hta, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
              have := (card_le_card hsub).trans (card_union_le _ _); rw [hP1c, card_singleton] at this; omega
            · rw [hAA2'] at h3 ⊢
              have hEqQ := hNA2'_eq_Q h3
              have hsub : Rem6.filter (fun t => ∃ c ∈ A2', Disjoint t (sOf c)) ⊆
                  (((Rem6.erase a).erase b).filter fun t => ∃ c ∈ A2', Disjoint t (sOf c)) ∪ {a} := fun t ht => by
                by_cases hta : t = a
                · rw [hta]; exact mem_union_right _ (mem_singleton_self a)
                · have htb : t ≠ b := fun h => (mem_sdiff.mp (hEqQ ▸ ht)).2 (h ▸ hbP1)
                  exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨htb, mem_erase.mpr ⟨hta, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
              have h3' : (Rem6.filter fun t => ∃ c ∈ A2', Disjoint t (sOf c)).card = 3 := h3
              have := (card_le_card hsub).trans (card_union_le _ _); rw [h3', card_singleton] at this
              change 2 ≤ (((Rem6.erase a).erase b).filter fun t => ∃ c ∈ A2', Disjoint t (sOf c)).card; omega
          · have hge4 : 4 ≤ (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := by
              have := hL0 A hAB4 (card_pos.mp (by omega)); omega
            have hsub : Rem6.filter (fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆
                (((Rem6.erase a).erase b).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {a, b} := fun t ht => by
              by_cases h12 : t = a ∨ t = b
              · rcases h12 with h1' | h2'
                · rw [h1']; exact mem_union_right _ (mem_insert_self a {b})
                · rw [h2']; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self b))
              · push Not at h12
                exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
            have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hab_ne] at this; omega
        · -- NO cross disjoint pair: EVERY q ∈ Q hits EVERY p ∈ P1!
          push Not at hcross
          obtain ⟨c1, c2, hc12, hA2_eq⟩ := card_eq_two.mp hA2c
          have hc1A2 : c1 ∈ A2 := hA2_eq ▸ mem_insert_self c1 {c2}
          have hc2A2 : c2 ∈ A2 := hA2_eq ▸ mem_insert_of_mem (mem_singleton_self c2)
          have hQ_not_K3 : ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧ Disjoint q1 q2 := by
            by_contra hnone; push Not at hnone
            refine star5_no_K3_hit2_all_hit L3 hcard3 hlin hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c1 c2 hc12
              Q P1 (sdiff_subset.trans hRem6_T) ((filter_subset _ _).trans hRem6_T) disjoint_sdiff_self_left hQc hP1c
              (fun q hq => ⟨fun hdj => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1, c1, hc1A2, hdj⟩),
                fun hdj => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1, c2, hc2A2, hdj⟩)⟩)
              (fun t ht => by
                obtain ⟨c, hcA2, hdj⟩ := (mem_filter.mp ht).2
                rw [hA2_eq] at hcA2; rcases mem_insert.mp hcA2 with rfl | h
                · exact Or.inl hdj
                · exact Or.inr ((mem_singleton.mp h) ▸ hdj))
              (fun a ha b hb => by
                by_cases hab : a = b
                · subst hab; exact card_pos.mp (by rw [inter_self, hcard3 a (mem_filter.mp (show a ∈ L3.filter fun x => v0 ∉ x from hT_def ▸ hRem6_T (mem_sdiff.mp ha).1)).1]; omega)
                · exact not_disjoint_iff_nonempty_inter.mp (hnone a ha b hb hab))
              hcross
          -- Subcase 2: |N_{Rem6}(A2')| ≥ 4 (so A2 is the UNIQUE bad 2-subset) => pick disjoint {q1, q2} ⊆ Q -> hclose_ab!
          by_cases hA2'_bad : (Rem6.filter fun t => ∃ c ∈ A2', Disjoint t (sOf c)).card = 3
          · -- BOTH A2 and A2' are bad! So P1 ⊆ Hit2(A2') AND Q ⊆ Hit2(A2), and NEITHER Q NOR P1 is a K_3!
            have hEqQ := hNA2'_eq_Q hA2'_bad
            obtain ⟨c3, c4, hc34, hA2'_eq⟩ := card_eq_two.mp hA2'c
            have hc3A2' : c3 ∈ A2' := hA2'_eq ▸ mem_insert_self c3 {c4}
            have hc4A2' : c4 ∈ A2' := hA2'_eq ▸ mem_insert_of_mem (mem_singleton_self c4)
            have hP1_not_K3 : ∃ p1 ∈ P1, ∃ p2 ∈ P1, p1 ≠ p2 ∧ Disjoint p1 p2 := by
              by_contra hnone; push Not at hnone
              refine star5_no_K3_hit2_all_hit L3 hcard3 hlin hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c3 c4 hc34
                P1 Q ((filter_subset _ _).trans hRem6_T) (sdiff_subset.trans hRem6_T) disjoint_sdiff_self_right hP1c hQc
                (fun t ht => ⟨fun hdj => (mem_sdiff.mp (show t ∈ Q by rw [← hEqQ]; exact mem_filter.mpr ⟨(mem_filter.mp ht).1, c3, hc3A2', hdj⟩)).2 ht,
                  fun hdj => (mem_sdiff.mp (show t ∈ Q by rw [← hEqQ]; exact mem_filter.mpr ⟨(mem_filter.mp ht).1, c4, hc4A2', hdj⟩)).2 ht⟩)
                (fun q hq => by
                  obtain ⟨c, hcA2', hdj⟩ := (mem_filter.mp (show q ∈ Rem6.filter fun x => ∃ c ∈ A2', Disjoint x (sOf c) by rw [hEqQ]; exact hq)).2
                  rw [hA2'_eq] at hcA2'; rcases mem_insert.mp hcA2' with rfl | h
                  · exact Or.inl hdj
                  · exact Or.inr ((mem_singleton.mp h) ▸ hdj))
                (fun a ha b hb => by
                  by_cases hab : a = b
                  · subst hab; exact card_pos.mp (by rw [inter_self, hcard3 a (mem_filter.mp (show a ∈ L3.filter fun x => v0 ∉ x from hT_def ▸ hRem6_T (mem_filter.mp ha).1)).1]; omega)
                  · exact not_disjoint_iff_nonempty_inter.mp (hnone a ha b hb hab))
                (fun t ht q hq hdj => hcross q hq t ht hdj.symm)
            obtain ⟨q2, hq2Q, q3, hq3Q, hq23_ne, hq23⟩ := hQ_not_K3
            obtain ⟨p2, hp2P1, p3, hp3P1, hp23_ne, hp23⟩ := hP1_not_K3
            obtain ⟨q1, hq1_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hq23_ne.symm, hq3Q⟩), card_erase_of_mem hq2Q, hQc] : ((Q.erase q2).erase q3).card = 1)
            obtain ⟨p1, hp1_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hp23_ne.symm, hp3P1⟩), card_erase_of_mem hp2P1, hP1c] : ((P1.erase p2).erase p3).card = 1)
            have hq1m := hq1_eq.symm ▸ mem_singleton_self q1
            have hp1m := hp1_eq.symm ▸ mem_singleton_self p1
            have hq1Q : q1 ∈ Q := (mem_erase.mp (mem_erase.mp hq1m).2).2
            have hp1P1 : p1 ∈ P1 := (mem_erase.mp (mem_erase.mp hp1m).2).2
            have hq1_n2 : q1 ≠ q2 := (mem_erase.mp (mem_erase.mp hq1m).2).1
            have hq1_n3 : q1 ≠ q3 := (mem_erase.mp hq1m).1
            have hp1_n2 : p1 ≠ p2 := (mem_erase.mp (mem_erase.mp hp1m).2).1
            have hp1_n3 : p1 ≠ p3 := (mem_erase.mp hp1m).1
            -- Remember: |N_{P1}(c1)| ≥ 2, |N_{P1}(c2)| ≥ 2, |N_Q(c3)| ≥ 2, |N_Q(c4)| ≥ 2!
            have hNP1_c : ∀ c ∈ A2, 2 ≤ (P1.filter fun t => Disjoint t (sOf c)).card := fun c hc => by
              have hge := hL0 {c} (singleton_subset_iff.mpr (hA2B4 hc)) (singleton_nonempty c)
              have heq : P1.filter (fun t => Disjoint t (sOf c)) = Rem6.filter fun t => ∃ x ∈ ({c} : Finset (Fin 5)), Disjoint t (sOf x) := by
                ext t; simp only [P1, mem_filter, mem_singleton]; constructor
                · rintro ⟨⟨htR, _⟩, hdj⟩; exact ⟨htR, c, rfl, hdj⟩
                · rintro ⟨htR, x, hxc, hdj⟩; rw [hxc] at hdj; exact ⟨⟨htR, c, hc, hdj⟩, hdj⟩
              rw [heq]; simpa using hge
            have hNQ_c : ∀ c ∈ A2', 2 ≤ (Q.filter fun t => Disjoint t (sOf c)).card := fun c hc => by
              have hge := hL0 {c} (singleton_subset_iff.mpr (mem_sdiff.mp hc).1) (singleton_nonempty c)
              have heq : Q.filter (fun t => Disjoint t (sOf c)) = Rem6.filter fun t => ∃ x ∈ ({c} : Finset (Fin 5)), Disjoint t (sOf x) := by
                ext t; simp only [mem_filter, mem_singleton]; constructor
                · rintro ⟨htQ, hdj⟩; exact ⟨(mem_sdiff.mp htQ).1, c, rfl, hdj⟩
                · rintro ⟨htR, x, hxc, hdj⟩; rw [hxc] at hdj; exact ⟨hEqQ ▸ mem_filter.mpr ⟨htR, c, hc, hdj⟩, hdj⟩
              rw [heq]; simpa using hge
            -- Helper: if {p2, p3} ⊆ D(ca) for ca ∈ {c1, c2} => IMMEDIATE TYPE 3 (r -> {p,q}, ca -> {p2,p3}, cb -> p1, {c3,c4} -> Q)!
            have hT3_P1 : ∀ ca cb : Fin 5, (ca = c1 ∧ cb = c2) ∨ (ca = c2 ∧ cb = c1) →
                Disjoint p2 (sOf ca) → Disjoint p3 (sOf ca) → HasStar5T2OrT3 L3 v0 sOf := fun ca cb hcab hp2a hp3a => by
              -- Pick (ca', cb') = (ca, cb) if Disjoint p1 (sOf cb), else (cb, ca) (since |N_{P1}(cb)| ≥ 2 => p2,p3 ∈ D(cb) and p1 ∈ P1 => p1 ∈ D(ca)!)
              have hex_ord : ∃ cA cB : Fin 5, ((cA = c1 ∧ cB = c2) ∨ (cA = c2 ∧ cB = c1)) ∧
                  Disjoint p2 (sOf cA) ∧ Disjoint p3 (sOf cA) ∧ Disjoint p1 (sOf cB) := by
                by_cases h1b : Disjoint p1 (sOf cb)
                · exact ⟨ca, cb, hcab, hp2a, hp3a, h1b⟩
                · have hP1_eq : P1 = {p1, p2, p3} := (eq_of_subset_of_card_le
                    (insert_subset hp1P1 (insert_subset hp2P1 (singleton_subset_iff.mpr hp3P1)))
                    (by rw [card_insert_of_notMem (by simp [hp1_n2, hp1_n3]), card_pair hp23_ne, hP1c])).symm
                  have hcbA2 : cb ∈ A2 := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                  have hge2 := hNP1_c cb hcbA2
                  have hsub2 : P1.filter (fun t => Disjoint t (sOf cb)) ⊆ {p2, p3} := fun t ht => by
                    have ht3 := hP1_eq ▸ (mem_filter.mp ht).1
                    rcases mem_insert.mp ht3 with rfl | h23
                    · exact absurd (mem_filter.mp ht).2 h1b
                    · exact h23
                  have heq2 : P1.filter (fun t => Disjoint t (sOf cb)) = {p2, p3} :=
                    eq_of_subset_of_card_le hsub2 (by rw [card_pair hp23_ne]; exact hge2)
                  have hp1a : Disjoint p1 (sOf ca) := by
                    obtain ⟨c, hcA2, hdj⟩ := (mem_filter.mp hp1P1).2
                    rw [hA2_eq] at hcA2; rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · rcases mem_insert.mp hcA2 with rfl | h
                      · exact hdj
                      · exact absurd ((mem_singleton.mp h) ▸ hdj) h1b
                    · rcases mem_insert.mp hcA2 with rfl | h
                      · exact absurd hdj h1b
                      · exact (mem_singleton.mp h) ▸ hdj
                  exact ⟨cb, ca, hcab.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩),
                    (mem_filter.mp (show p2 ∈ P1.filter fun t => Disjoint t (sOf cb) by rw [heq2]; exact mem_insert_self _ _)).2,
                    (mem_filter.mp (show p3 ∈ P1.filter fun t => Disjoint t (sOf cb) by rw [heq2]; exact mem_insert_of_mem (mem_singleton_self _))).2,
                    hp1a⟩
              obtain ⟨cA, cB, hcAB, hp2A, hp3A, hp1B⟩ := hex_ord
              have hcAA2 : cA ∈ A2 := by rcases hcAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              have hcBA2 : cB ∈ A2 := by rcases hcAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              have hcAB_ne : cA ≠ cB := by rcases hcAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hc12; exact hc12.symm]
              have hcAr : cA ≠ r := (mem_erase.mp (hA2B4 hcAA2)).1
              -- Match A2' into Q (Hall holds since |N_Q(c3)| ≥ 2, |N_Q(c4)| ≥ 2, |N_Q(A2')| = 3)!
              obtain ⟨gQ, hgQ_mem, hgQ_inj⟩ := exists_matching_of_hall sOf A2' Q (fun A hAA2' => by
                by_cases h0 : A.card = 0
                · omega
                · by_cases h1 : A.card = 1
                  · obtain ⟨c, rfl⟩ := card_eq_one.mp h1
                    have := hNQ_c c (hAA2' (mem_singleton_self c)); simpa using (by omega : 1 ≤ (Q.filter fun t => Disjoint t (sOf c)).card)
                  · have hA_eq : A = A2' := eq_of_subset_of_card_le hAA2' (by have := card_le_card hAA2'; omega)
                    have hfilt : Q.filter (fun t => ∃ c ∈ A2', Disjoint t (sOf c)) = Q := by
                      ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro ht
                      exact (mem_filter.mp (show t ∈ Rem6.filter fun x => ∃ c ∈ A2', Disjoint x (sOf c) by rw [hEqQ]; exact ht)).2
                    rw [hA_eq, hfilt, hQc, hA2'c]; omega)
              let R4 := (((T.erase p).erase q).erase p2).erase p3
              have hp2R := (mem_filter.mp hp2P1).1; have hp3R := (mem_filter.mp hp3P1).1
              have hp1R4 : p1 ∈ R4 := mem_erase.mpr ⟨hp1_n3, mem_erase.mpr ⟨hp1_n2, (mem_filter.mp hp1P1).1⟩⟩
              have hQ_sub_R4 : Q ⊆ R4 := fun t ht =>
                mem_erase.mpr ⟨fun h => (mem_sdiff.mp ht).2 (h ▸ hp3P1),
                  mem_erase.mpr ⟨fun h => (mem_sdiff.mp ht).2 (h ▸ hp2P1), (mem_sdiff.mp ht).1⟩⟩
              let g : Fin 5 → (Finset (Fin 13)) := fun c => if c = cB then p1 else gQ c
              have hmemA2' : ∀ c ∈ B4.erase cA, c ≠ cB → c ∈ A2' := fun c hc hncB => by
                refine mem_sdiff.mpr ⟨(mem_erase.mp hc).2, fun hcA2 => ?_⟩
                rw [hA2_eq] at hcA2; rcases hcAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases mem_insert.mp hcA2 with rfl | h
                  · exact (mem_erase.mp hc).1 rfl
                  · exact hncB (mem_singleton.mp h)
                · rcases mem_insert.mp hcA2 with rfl | h
                  · exact hncB rfl
                  · exact (mem_erase.mp hc).1 (mem_singleton.mp h)
              exact build_T3_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
                r cA hcAr.symm p q p2 p3 hpT hqT (hRem6_T hp2R) (hRem6_T hp3R) hpq hp23 hpq_ne hp23_ne
                ⟨(mem_erase.mp (mem_erase.mp hp2R).2).1, (mem_erase.mp hp2R).1⟩
                ⟨(mem_erase.mp (mem_erase.mp hp3R).2).1, (mem_erase.mp hp3R).1⟩
                hp_r hq_r hp2A hp3A g
                (fun c hc => by
                  dsimp only [g]; split_ifs with hccB
                  · rw [hccB]; exact ⟨hp1R4, hp1B⟩
                  · exact ⟨hQ_sub_R4 (hgQ_mem c (hmemA2' c hc hccB)).1, (hgQ_mem c (hmemA2' c hc hccB)).2⟩)
                (fun x1 hx1 x2 hx2 heq => by
                  have h1m := mem_coe.mp hx1; have h2m := mem_coe.mp hx2
                  dsimp only [g] at heq; split_ifs at heq with h1 h2 h2
                  · exact h1.trans h2.symm
                  · exfalso; exact (mem_sdiff.mp (hgQ_mem x2 (hmemA2' x2 h2m h2)).1).2 (heq.symm ▸ hp1P1)
                  · exfalso; exact (mem_sdiff.mp (hgQ_mem x1 (hmemA2' x1 h1m h1)).1).2 (heq ▸ hp1P1)
                  · exact hgQ_inj (mem_coe.mpr (hmemA2' x1 h1m h1)) (mem_coe.mpr (hmemA2' x2 h2m h2)) heq)
            -- Symmetrically, if {q2, q3} ⊆ D(ca) for ca ∈ {c3, c4} => IMMEDIATE TYPE 3!
            have hT3_Q : ∀ ca cb : Fin 5, (ca = c3 ∧ cb = c4) ∨ (ca = c4 ∧ cb = c3) →
                Disjoint q2 (sOf ca) → Disjoint q3 (sOf ca) → HasStar5T2OrT3 L3 v0 sOf := fun ca cb hcab hq2a hq3a => by
              have hex_ord : ∃ cA cB : Fin 5, ((cA = c3 ∧ cB = c4) ∨ (cA = c4 ∧ cB = c3)) ∧
                  Disjoint q2 (sOf cA) ∧ Disjoint q3 (sOf cA) ∧ Disjoint q1 (sOf cB) := by
                by_cases h1b : Disjoint q1 (sOf cb)
                · exact ⟨ca, cb, hcab, hq2a, hq3a, h1b⟩
                · have hQ_eq : Q = {q1, q2, q3} := (eq_of_subset_of_card_le
                    (insert_subset hq1Q (insert_subset hq2Q (singleton_subset_iff.mpr hq3Q)))
                    (by rw [card_insert_of_notMem (by simp [hq1_n2, hq1_n3]), card_pair hq23_ne, hQc])).symm
                  have hcbA2' : cb ∈ A2' := by rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                  have hge2 := hNQ_c cb hcbA2'
                  have hsub2 : Q.filter (fun t => Disjoint t (sOf cb)) ⊆ {q2, q3} := fun t ht => by
                    have ht3 := hQ_eq ▸ (mem_filter.mp ht).1
                    rcases mem_insert.mp ht3 with rfl | h23
                    · exact absurd (mem_filter.mp ht).2 h1b
                    · exact h23
                  have heq2 : Q.filter (fun t => Disjoint t (sOf cb)) = {q2, q3} :=
                    eq_of_subset_of_card_le hsub2 (by rw [card_pair hq23_ne]; exact hge2)
                  have hq1a : Disjoint q1 (sOf ca) := by
                    obtain ⟨c, hcA2', hdj⟩ := (mem_filter.mp (show q1 ∈ Rem6.filter fun x => ∃ c ∈ A2', Disjoint x (sOf c) by rw [hEqQ]; exact hq1Q)).2
                    rw [hA2'_eq] at hcA2'; rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · rcases mem_insert.mp hcA2' with rfl | h
                      · exact hdj
                      · exact absurd ((mem_singleton.mp h) ▸ hdj) h1b
                    · rcases mem_insert.mp hcA2' with rfl | h
                      · exact absurd hdj h1b
                      · exact (mem_singleton.mp h) ▸ hdj
                  exact ⟨cb, ca, hcab.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩),
                    (mem_filter.mp (show q2 ∈ Q.filter fun t => Disjoint t (sOf cb) by rw [heq2]; exact mem_insert_self _ _)).2,
                    (mem_filter.mp (show q3 ∈ Q.filter fun t => Disjoint t (sOf cb) by rw [heq2]; exact mem_insert_of_mem (mem_singleton_self _))).2,
                    hq1a⟩
              obtain ⟨cA, cB, hcAB, hq2A, hq3A, hq1B⟩ := hex_ord
              have hcAA2' : cA ∈ A2' := by rcases hcAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              have hcAr : cA ≠ r := (mem_erase.mp (mem_sdiff.mp hcAA2').1).1
              obtain ⟨gP, hgP_mem, hgP_inj⟩ := exists_matching_of_hall sOf A2 P1 (fun A hAA2 => by
                by_cases h0 : A.card = 0
                · omega
                · by_cases h1 : A.card = 1
                  · obtain ⟨c, rfl⟩ := card_eq_one.mp h1
                    have := hNP1_c c (hAA2 (mem_singleton_self c)); simpa using (by omega : 1 ≤ (P1.filter fun t => Disjoint t (sOf c)).card)
                  · have hA_eq : A = A2 := eq_of_subset_of_card_le hAA2 (by have := card_le_card hAA2; omega)
                    have hfilt : P1.filter (fun t => ∃ c ∈ A2, Disjoint t (sOf c)) = P1 := by
                      ext t; simp only [P1, mem_filter, and_iff_left_iff_imp]; exact fun h => h.2
                    rw [hA_eq, hfilt, hP1c, hA2c]; omega)
              let R4 := (((T.erase p).erase q).erase q2).erase q3
              have hq2R := (mem_sdiff.mp hq2Q).1; have hq3R := (mem_sdiff.mp hq3Q).1
              have hq1R4 : q1 ∈ R4 := mem_erase.mpr ⟨hq1_n3, mem_erase.mpr ⟨hq1_n2, (mem_sdiff.mp hq1Q).1⟩⟩
              have hP1_sub_R4 : P1 ⊆ R4 := fun t ht =>
                mem_erase.mpr ⟨fun h => (mem_sdiff.mp hq3Q).2 (h ▸ ht),
                  mem_erase.mpr ⟨fun h => (mem_sdiff.mp hq2Q).2 (h ▸ ht), (mem_filter.mp ht).1⟩⟩
              let g : Fin 5 → (Finset (Fin 13)) := fun c => if c = cB then q1 else gP c
              have hmemA2 : ∀ c ∈ B4.erase cA, c ≠ cB → c ∈ A2 := fun c hc hncB => by
                by_contra hc_nA2
                have hcA2' : c ∈ A2' := mem_sdiff.mpr ⟨(mem_erase.mp hc).2, hc_nA2⟩
                rw [hA2'_eq] at hcA2'; rcases hcAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases mem_insert.mp hcA2' with rfl | h
                  · exact (mem_erase.mp hc).1 rfl
                  · exact hncB (mem_singleton.mp h)
                · rcases mem_insert.mp hcA2' with rfl | h
                  · exact hncB rfl
                  · exact (mem_erase.mp hc).1 (mem_singleton.mp h)
              exact build_T3_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
                r cA hcAr.symm p q q2 q3 hpT hqT (hRem6_T hq2R) (hRem6_T hq3R) hpq hq23 hpq_ne hq23_ne
                ⟨(mem_erase.mp (mem_erase.mp hq2R).2).1, (mem_erase.mp hq2R).1⟩
                ⟨(mem_erase.mp (mem_erase.mp hq3R).2).1, (mem_erase.mp hq3R).1⟩
                hp_r hq_r hq2A hq3A g
                (fun c hc => by
                  dsimp only [g]; split_ifs with hccB
                  · rw [hccB]; exact ⟨hq1R4, hq1B⟩
                  · exact ⟨hP1_sub_R4 (hgP_mem c (hmemA2 c hc hccB)).1, (hgP_mem c (hmemA2 c hc hccB)).2⟩)
                (fun x1 hx1 x2 hx2 heq => by
                  have h1m := mem_coe.mp hx1; have h2m := mem_coe.mp hx2
                  dsimp only [g] at heq; split_ifs at heq with h1 h2 h2
                  · exact h1.trans h2.symm
                  · exfalso; exact (mem_sdiff.mp hq1Q).2 (heq ▸ (hgP_mem x2 (hmemA2 x2 h2m h2)).1)
                  · exfalso; exact (mem_sdiff.mp hq1Q).2 (heq.symm ▸ (hgP_mem x1 (hmemA2 x1 h1m h1)).1)
                  · exact hgP_inj (mem_coe.mpr (hmemA2 x1 h1m h1)) (mem_coe.mpr (hmemA2 x2 h2m h2)) heq)
            -- Now check whether hT3_P1 or hT3_Q applies!
            by_cases h1 : Disjoint p2 (sOf c1) ∧ Disjoint p3 (sOf c1)
            · exact hT3_P1 c1 c2 (Or.inl ⟨rfl, rfl⟩) h1.1 h1.2
            · by_cases h2 : Disjoint p2 (sOf c2) ∧ Disjoint p3 (sOf c2)
              · exact hT3_P1 c2 c1 (Or.inr ⟨rfl, rfl⟩) h2.1 h2.2
              · by_cases h3 : Disjoint q2 (sOf c3) ∧ Disjoint q3 (sOf c3)
                · exact hT3_Q c3 c4 (Or.inl ⟨rfl, rfl⟩) h3.1 h3.2
                · by_cases h4 : Disjoint q2 (sOf c4) ∧ Disjoint q3 (sOf c4)
                  · exact hT3_Q c4 c3 (Or.inr ⟨rfl, rfl⟩) h4.1 h4.2
                  · -- Remaining rigid config: p1 ∈ D(c1) ∩ D(c2), q1 ∈ D(c3) ∩ D(c4), q2, q3 ∈ D(r) (each hits c1, c2 and one of c3, c4)!
                    -- Prove p1 ∈ D(c1) ∩ D(c2) and q1 ∈ D(c3) ∩ D(c4):
                    have hP1_eq : P1 = {p1, p2, p3} := (eq_of_subset_of_card_le
                      (insert_subset hp1P1 (insert_subset hp2P1 (singleton_subset_iff.mpr hp3P1)))
                      (by rw [card_insert_of_notMem (by simp [hp1_n2, hp1_n3]), card_pair hp23_ne, hP1c])).symm
                    have hQ_eq : Q = {q1, q2, q3} := (eq_of_subset_of_card_le
                      (insert_subset hq1Q (insert_subset hq2Q (singleton_subset_iff.mpr hq3Q)))
                      (by rw [card_insert_of_notMem (by simp [hq1_n2, hq1_n3]), card_pair hq23_ne, hQc])).symm
                    have hp1_12 : Disjoint p1 (sOf c1) ∧ Disjoint p1 (sOf c2) := by
                      constructor
                      · by_contra hnp1
                        have hsub : P1.filter (fun t => Disjoint t (sOf c1)) ⊆ {p2, p3} := fun t ht => by
                          rcases mem_insert.mp (hP1_eq ▸ (mem_filter.mp ht).1) with rfl | h23
                          · exact absurd (mem_filter.mp ht).2 hnp1
                          · exact h23
                        have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hp23_ne]; exact hNP1_c c1 hc1A2)
                        exact h1 ⟨(mem_filter.mp (show p2 ∈ P1.filter fun t => Disjoint t (sOf c1) by rw [heq]; exact mem_insert_self _ _)).2,
                          (mem_filter.mp (show p3 ∈ P1.filter fun t => Disjoint t (sOf c1) by rw [heq]; exact mem_insert_of_mem (mem_singleton_self _))).2⟩
                      · by_contra hnp1
                        have hsub : P1.filter (fun t => Disjoint t (sOf c2)) ⊆ {p2, p3} := fun t ht => by
                          rcases mem_insert.mp (hP1_eq ▸ (mem_filter.mp ht).1) with rfl | h23
                          · exact absurd (mem_filter.mp ht).2 hnp1
                          · exact h23
                        have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hp23_ne]; exact hNP1_c c2 hc2A2)
                        exact h2 ⟨(mem_filter.mp (show p2 ∈ P1.filter fun t => Disjoint t (sOf c2) by rw [heq]; exact mem_insert_self _ _)).2,
                          (mem_filter.mp (show p3 ∈ P1.filter fun t => Disjoint t (sOf c2) by rw [heq]; exact mem_insert_of_mem (mem_singleton_self _))).2⟩
                    have hq1_34 : Disjoint q1 (sOf c3) ∧ Disjoint q1 (sOf c4) := by
                      constructor
                      · by_contra hnq1
                        have hsub : Q.filter (fun t => Disjoint t (sOf c3)) ⊆ {q2, q3} := fun t ht => by
                          rcases mem_insert.mp (hQ_eq ▸ (mem_filter.mp ht).1) with rfl | h23
                          · exact absurd (mem_filter.mp ht).2 hnq1
                          · exact h23
                        have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hq23_ne]; exact hNQ_c c3 hc3A2')
                        exact h3 ⟨(mem_filter.mp (show q2 ∈ Q.filter fun t => Disjoint t (sOf c3) by rw [heq]; exact mem_insert_self _ _)).2,
                          (mem_filter.mp (show q3 ∈ Q.filter fun t => Disjoint t (sOf c3) by rw [heq]; exact mem_insert_of_mem (mem_singleton_self _))).2⟩
                      · by_contra hnq1
                        have hsub : Q.filter (fun t => Disjoint t (sOf c4)) ⊆ {q2, q3} := fun t ht => by
                          rcases mem_insert.mp (hQ_eq ▸ (mem_filter.mp ht).1) with rfl | h23
                          · exact absurd (mem_filter.mp ht).2 hnq1
                          · exact h23
                        have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hq23_ne]; exact hNQ_c c4 hc4A2')
                        exact h4 ⟨(mem_filter.mp (show q2 ∈ Q.filter fun t => Disjoint t (sOf c4) by rw [heq]; exact mem_insert_self _ _)).2,
                          (mem_filter.mp (show q3 ∈ Q.filter fun t => Disjoint t (sOf c4) by rw [heq]; exact mem_insert_of_mem (mem_singleton_self _))).2⟩
                    -- Prove q2, q3 ∈ D(r)! (Each hits c1, c2 and one of c3, c4; by avail5_card_ge2, a triple hits ≤ 3 stars, so it is disjoint from r!)
                    have hq_hit3_r : ∀ t ∈ Q, (¬ Disjoint t (sOf c3) ∨ ¬ Disjoint t (sOf c4)) → Disjoint t (sOf r) := fun t htQ h34 => by
                      have htT := hRem6_T (mem_sdiff.mp htQ).1
                      have htL := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).1
                      have htv0 := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ htT)).2
                      have hav := avail5_card_ge2 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj t htL htv0
                      have hhit1 : ¬ Disjoint t (sOf c1) := fun h => (mem_sdiff.mp htQ).2 (mem_filter.mpr ⟨(mem_sdiff.mp htQ).1, c1, hc1A2, h⟩)
                      have hhit2 : ¬ Disjoint t (sOf c2) := fun h => (mem_sdiff.mp htQ).2 (mem_filter.mpr ⟨(mem_sdiff.mp htQ).1, c2, hc2A2, h⟩)
                      by_contra hhit_r
                      have hsub : (univ.filter fun c : Fin 5 => Disjoint t (sOf c)) ⊆ (univ \ ({c1, c2, r} : Finset (Fin 5))) := fun c hc => by
                        refine mem_sdiff.mpr ⟨mem_univ c, fun h3' => ?_⟩
                        simp only [mem_insert, mem_singleton] at h3'
                        rcases h3' with rfl | rfl | rfl <;> [exact hhit1 (mem_filter.mp hc).2; exact hhit2 (mem_filter.mp hc).2; exact hhit_r (mem_filter.mp hc).2]
                      have hc1r : c1 ≠ r := (mem_erase.mp (hA2B4 hc1A2)).1
                      have hc2r : c2 ≠ r := (mem_erase.mp (hA2B4 hc2A2)).1
                      have hc3_n : c3 ∉ ({c1, c2, r} : Finset (Fin 5)) := by
                        simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl)
                        · exact (mem_sdiff.mp hc3A2').2 hc1A2
                        · exact (mem_sdiff.mp hc3A2').2 hc2A2
                        · exact (mem_erase.mp (mem_sdiff.mp hc3A2').1).1 rfl
                      have hc4_n : c4 ∉ ({c1, c2, r} : Finset (Fin 5)) := by
                        simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl)
                        · exact (mem_sdiff.mp hc4A2').2 hc1A2
                        · exact (mem_sdiff.mp hc4A2').2 hc2A2
                        · exact (mem_erase.mp (mem_sdiff.mp hc4A2').1).1 rfl
                      have hsub1 : (univ.filter fun c : Fin 5 => Disjoint t (sOf c)) ⊆
                          if ¬ Disjoint t (sOf c3) then {c4} else {c3} := fun c hc => by
                        have hc_not3 := (mem_sdiff.mp (hsub hc)).2
                        have hc_or : c = c3 ∨ c = c4 := by
                          have hcB4 : c ∈ B4 := mem_erase.mpr ⟨fun h => hc_not3 (by rw [h]; simp), mem_univ c⟩
                          have hc_nA2 : c ∉ A2 := fun h => by
                            rw [hA2_eq] at h; rcases mem_insert.mp h with h' | h'
                            · rw [h'] at hc_not3; exact hc_not3 (by simp)
                            · rw [mem_singleton.mp h'] at hc_not3; exact hc_not3 (by simp)
                          have hcA2' : c ∈ A2' := mem_sdiff.mpr ⟨hcB4, hc_nA2⟩
                          rw [hA2'_eq] at hcA2'; exact mem_insert.mp hcA2' |>.imp id mem_singleton.mp
                        by_cases hh3 : ¬ Disjoint t (sOf c3)
                        · rw [if_pos hh3]
                          rcases hc_or with h' | h'
                          · rw [h'] at hc; exact absurd (mem_filter.mp hc).2 hh3
                          · rw [h']; exact mem_singleton_self c4
                        · rw [if_neg hh3]
                          have hh4 : ¬ Disjoint t (sOf c4) := h34.resolve_left hh3
                          rcases hc_or with h' | h'
                          · rw [h']; exact mem_singleton_self c3
                          · rw [h'] at hc; exact absurd (mem_filter.mp hc).2 hh4
                      have hle1 : (univ.filter fun c : Fin 5 => Disjoint t (sOf c)).card ≤ 1 := by
                        have := card_le_card hsub1; split_ifs at this <;> simpa using this
                      omega
                    -- Check q2 hits c3 or c4, and q3 hits c3 or c4!
                    have hq2_hit34 : ¬ Disjoint q2 (sOf c3) ∨ ¬ Disjoint q2 (sOf c4) := by
                      by_contra hboth; push Not at hboth
                      -- q2 ∈ D(c3) ∩ D(c4). Since ¬(q2,q3 ∈ D(c3)) and ¬(q2,q3 ∈ D(c4)), q3 ∉ D(c3) AND q3 ∉ D(c4), contradicting q3 ∈ Q = N(A2')!
                      have hnq33 : ¬ Disjoint q3 (sOf c3) := fun h => h3 ⟨hboth.1, h⟩
                      have hnq34 : ¬ Disjoint q3 (sOf c4) := fun h => h4 ⟨hboth.2, h⟩
                      obtain ⟨c, hcA2', hdj⟩ := (mem_filter.mp (show q3 ∈ Rem6.filter fun x => ∃ c ∈ A2', Disjoint x (sOf c) by rw [hEqQ]; exact hq3Q)).2
                      rw [hA2'_eq] at hcA2'; rcases mem_insert.mp hcA2' with rfl | h
                      · exact hnq33 hdj
                      · exact hnq34 ((mem_singleton.mp h) ▸ hdj)
                    have hq3_hit34 : ¬ Disjoint q3 (sOf c3) ∨ ¬ Disjoint q3 (sOf c4) := by
                      by_contra hboth; push Not at hboth
                      have hnq23 : ¬ Disjoint q2 (sOf c3) := fun h => h3 ⟨h, hboth.1⟩
                      have hnq24 : ¬ Disjoint q2 (sOf c4) := fun h => h4 ⟨h, hboth.2⟩
                      obtain ⟨c, hcA2', hdj⟩ := (mem_filter.mp (show q2 ∈ Rem6.filter fun x => ∃ c ∈ A2', Disjoint x (sOf c) by rw [hEqQ]; exact hq2Q)).2
                      rw [hA2'_eq] at hcA2'; rcases mem_insert.mp hcA2' with rfl | h
                      · exact hnq23 hdj
                      · exact hnq24 ((mem_singleton.mp h) ▸ hdj)
                    have hq2_r : Disjoint q2 (sOf r) := hq_hit3_r q2 hq2Q hq2_hit34
                    have hq3_r : Disjoint q3 (sOf r) := hq_hit3_r q3 hq3Q hq3_hit34
                    -- Now assign: sOf r -> {q2, q3}, Fin.last 5 -> {p2, p3}, and match B4 = {c1,c2,c3,c4} into {p, q, p1, q1}!
                    -- Since |N_T(A2)| ≥ 4 > |P1| = 3, ∃ x ∈ {p, q} in N_T(A2); since |N_T(A2')| ≥ 4 > |Q| = 3, ∃ y ∈ {p, q} in N_T(A2');
                    -- and both p, q ∈ D(r) lie in N_T(B4) = N_T(A2) ∪ N_T(A2') (by avail5_card_ge2)!
                    have hp_in_B4 : (∃ c ∈ A2, Disjoint p (sOf c)) ∨ (∃ c ∈ A2', Disjoint p (sOf c)) := by
                      have hT4 := star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def B4 (by omega)
                      obtain ⟨c, hcB4, hdj⟩ := (mem_filter.mp (show p ∈ T.filter fun x => ∃ c ∈ B4, Disjoint x (sOf c) by rw [hT4]; exact hpT)).2
                      by_cases hcA2 : c ∈ A2
                      · exact Or.inl ⟨c, hcA2, hdj⟩
                      · exact Or.inr ⟨c, mem_sdiff.mpr ⟨hcB4, hcA2⟩, hdj⟩
                    have hq_in_B4 : (∃ c ∈ A2, Disjoint q (sOf c)) ∨ (∃ c ∈ A2', Disjoint q (sOf c)) := by
                      have hT4 := star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def B4 (by omega)
                      obtain ⟨c, hcB4, hdj⟩ := (mem_filter.mp (show q ∈ T.filter fun x => ∃ c ∈ B4, Disjoint x (sOf c) by rw [hT4]; exact hqT)).2
                      by_cases hcA2 : c ∈ A2
                      · exact Or.inl ⟨c, hcA2, hdj⟩
                      · exact Or.inr ⟨c, mem_sdiff.mpr ⟨hcB4, hcA2⟩, hdj⟩
                    have hex_A2 : (∃ c ∈ A2, Disjoint p (sOf c)) ∨ (∃ c ∈ A2, Disjoint q (sOf c)) := by
                      have hlb := star5_NT2_lb L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c1 c2 hc12
                      rw [hT8] at hlb
                      by_contra hnone; push Not at hnone
                      have hsub : T.filter (fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)) ⊆ P1 := fun t ht => by
                        have htp : t ≠ p := fun h => by rcases (mem_filter.mp ht).2 with h1' | h2' <;> [exact hnone.1 c1 hc1A2 (h ▸ h1'); exact hnone.1 c2 hc2A2 (h ▸ h2')]
                        have htq : t ≠ q := fun h => by rcases (mem_filter.mp ht).2 with h1' | h2' <;> [exact hnone.2 c1 hc1A2 (h ▸ h1'); exact hnone.2 c2 hc2A2 (h ▸ h2')]
                        refine mem_filter.mpr ⟨mem_erase.mpr ⟨htq, mem_erase.mpr ⟨htp, (mem_filter.mp ht).1⟩⟩, ?_⟩
                        rcases (mem_filter.mp ht).2 with h1' | h2' <;> [exact ⟨c1, hc1A2, h1'⟩; exact ⟨c2, hc2A2, h2'⟩]
                      have := card_le_card hsub; rw [hP1c] at this; omega
                    have hex_A2' : (∃ c ∈ A2', Disjoint p (sOf c)) ∨ (∃ c ∈ A2', Disjoint q (sOf c)) := by
                      have hlb := star5_NT2_lb L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c3 c4 hc34
                      rw [hT8] at hlb
                      by_contra hnone; push Not at hnone
                      have hsub : T.filter (fun t => Disjoint t (sOf c3) ∨ Disjoint t (sOf c4)) ⊆ Q := fun t ht => by
                        have htp : t ≠ p := fun h => by rcases (mem_filter.mp ht).2 with h1' | h2' <;> [exact hnone.1 c3 hc3A2' (h ▸ h1'); exact hnone.1 c4 hc4A2' (h ▸ h2')]
                        have htq : t ≠ q := fun h => by rcases (mem_filter.mp ht).2 with h1' | h2' <;> [exact hnone.2 c3 hc3A2' (h ▸ h1'); exact hnone.2 c4 hc4A2' (h ▸ h2')]
                        rw [← hEqQ]; refine mem_filter.mpr ⟨mem_erase.mpr ⟨htq, mem_erase.mpr ⟨htp, (mem_filter.mp ht).1⟩⟩, ?_⟩
                        rcases (mem_filter.mp ht).2 with h1' | h2' <;> [exact ⟨c3, hc3A2', h1'⟩; exact ⟨c4, hc4A2', h2'⟩]
                      have := card_le_card hsub; rw [hQc] at this; omega
                    -- Extract xp, xq (a permutation of p, q) and ca ∈ A2, cb ∈ A2' with xp ∈ D(ca), xq ∈ D(cb)!
                    have hex_match_pq : ∃ xp xq : (Finset (Fin 13)), ((xp = p ∧ xq = q) ∨ (xp = q ∧ xq = p)) ∧
                        (∃ ca ∈ A2, Disjoint xp (sOf ca)) ∧ (∃ cb ∈ A2', Disjoint xq (sOf cb)) := by
                      by_cases hpA : ∃ c ∈ A2, Disjoint p (sOf c)
                      · by_cases hqB : ∃ c ∈ A2', Disjoint q (sOf c)
                        · exact ⟨p, q, Or.inl ⟨rfl, rfl⟩, hpA, hqB⟩
                        · have hpB : ∃ c ∈ A2', Disjoint p (sOf c) := hex_A2'.resolve_right hqB
                          have hqA : ∃ c ∈ A2, Disjoint q (sOf c) := hq_in_B4.resolve_right hqB
                          exact ⟨q, p, Or.inr ⟨rfl, rfl⟩, hqA, hpB⟩
                      · have hqA : ∃ c ∈ A2, Disjoint q (sOf c) := hex_A2.resolve_left hpA
                        have hpB : ∃ c ∈ A2', Disjoint p (sOf c) := hp_in_B4.resolve_left hpA
                        exact ⟨q, p, Or.inr ⟨rfl, rfl⟩, hqA, hpB⟩
                    obtain ⟨xp, xq, hxpq, ⟨ca, hcaA2, hxp_ca⟩, ⟨cb, hcbA2', hxq_cb⟩⟩ := hex_match_pq
                    have hq2R := (mem_sdiff.mp hq2Q).1; have hq3R := (mem_sdiff.mp hq3Q).1
                    have hp2R := (mem_filter.mp hp2P1).1; have hp3R := (mem_filter.mp hp3P1).1
                    have hR4_eq : ∀ t : (Finset (Fin 13)), t ∈ (((T.erase q2).erase q3).erase p2).erase p3 ↔ t = xp ∨ t = xq ∨ t = p1 ∨ t = q1 := by
                      intro t; simp only [mem_erase]; constructor
                      · rintro ⟨hnp3, hnp2, hnq3, hnq2, htT⟩
                        by_cases ht12 : t = p ∨ t = q
                        · rcases hxpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                          · rcases ht12 with htp | htq
                            · exact Or.inl (htp.trans h1.symm)
                            · exact Or.inr (Or.inl (htq.trans h2.symm))
                          · rcases ht12 with htp | htq
                            · exact Or.inr (Or.inl (htp.trans h2.symm))
                            · exact Or.inl (htq.trans h1.symm)
                        · push Not at ht12
                          have htR : t ∈ Rem6 := mem_erase.mpr ⟨ht12.2, mem_erase.mpr ⟨ht12.1, htT⟩⟩
                          by_cases htP1 : t ∈ P1
                          · rcases mem_insert.mp (hP1_eq ▸ htP1) with rfl | h23
                            · exact Or.inr (Or.inr (Or.inl rfl))
                            · rcases mem_insert.mp h23 with rfl | h3'
                              · exact absurd rfl hnp2
                              · exact absurd (mem_singleton.mp h3') hnp3
                          · have htQ : t ∈ Q := mem_sdiff.mpr ⟨htR, htP1⟩
                            rcases mem_insert.mp (hQ_eq ▸ htQ) with rfl | h23
                            · exact Or.inr (Or.inr (Or.inr rfl))
                            · rcases mem_insert.mp h23 with rfl | h3'
                              · exact absurd rfl hnq2
                              · exact absurd (mem_singleton.mp h3') hnq3
                      · have hxp_nR : ∀ z ∈ Rem6, z ≠ xp := fun z hz => by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (mem_erase.mp (mem_erase.mp hz).2).1; exact (mem_erase.mp hz).1]
                        have hxq_nR : ∀ z ∈ Rem6, z ≠ xq := fun z hz => by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (mem_erase.mp hz).1; exact (mem_erase.mp (mem_erase.mp hz).2).1]
                        have hxpT : xp ∈ T := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                        have hxqT : xq ∈ T := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                        rintro (rfl | rfl | rfl | rfl)
                        · exact ⟨(hxp_nR p3 hp3R).symm, (hxp_nR p2 hp2R).symm, (hxp_nR q3 hq3R).symm, (hxp_nR q2 hq2R).symm, hxpT⟩
                        · exact ⟨(hxq_nR p3 hp3R).symm, (hxq_nR p2 hp2R).symm, (hxq_nR q3 hq3R).symm, (hxq_nR q2 hq2R).symm, hxqT⟩
                        · exact ⟨hp1_n3, hp1_n2, fun h => (mem_sdiff.mp hq3Q).2 (h ▸ hp1P1), fun h => (mem_sdiff.mp hq2Q).2 (h ▸ hp1P1), hRem6_T (mem_filter.mp hp1P1).1⟩
                        · exact ⟨fun h => (mem_sdiff.mp hq1Q).2 (h ▸ hp3P1), fun h => (mem_sdiff.mp hq1Q).2 (h ▸ hp2P1), hq1_n3, hq1_n2, hRem6_T (mem_sdiff.mp hq1Q).1⟩
                    have hxp_nq : xp ≠ xq := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hpq_ne; exact hpq_ne.symm]
                    have hxp_np1 : xp ≠ p1 := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (mem_erase.mp (mem_erase.mp (mem_filter.mp hp1P1).1).2).1.symm; exact (mem_erase.mp (mem_filter.mp hp1P1).1).1.symm]
                    have hxp_nq1 : xp ≠ q1 := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (mem_erase.mp (mem_erase.mp (mem_sdiff.mp hq1Q).1).2).1.symm; exact (mem_erase.mp (mem_sdiff.mp hq1Q).1).1.symm]
                    have hxq_np1 : xq ≠ p1 := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (mem_erase.mp (mem_filter.mp hp1P1).1).1.symm; exact (mem_erase.mp (mem_erase.mp (mem_filter.mp hp1P1).1).2).1.symm]
                    have hxq_nq1 : xq ≠ q1 := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (mem_erase.mp (mem_sdiff.mp hq1Q).1).1.symm; exact (mem_erase.mp (mem_erase.mp (mem_sdiff.mp hq1Q).1).2).1.symm]
                    have hp1_nq1 : p1 ≠ q1 := fun h => (mem_sdiff.mp hq1Q).2 (h ▸ hp1P1)
                    let g : Fin 5 → (Finset (Fin 13)) := fun c =>
                      if c = ca then xp else if c = cb then xq else if c ∈ A2 then p1 else q1
                    have hca_ncb : ca ≠ cb := fun h => (mem_sdiff.mp hcbA2').2 (h ▸ hcaA2)
                    refine build_T2_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
                      r q2 q3 p2 p3 (hRem6_T hq2R) (hRem6_T hq3R) (hRem6_T hp2R) (hRem6_T hp3R)
                      hq23 hp23 hq23_ne hp23_ne
                      ⟨fun h => (mem_sdiff.mp hq2Q).2 (h ▸ hp2P1), fun h => (mem_sdiff.mp hq3Q).2 (h ▸ hp2P1)⟩
                      ⟨fun h => (mem_sdiff.mp hq2Q).2 (h ▸ hp3P1), fun h => (mem_sdiff.mp hq3Q).2 (h ▸ hp3P1)⟩
                      hq2_r hq3_r g
                      (fun c hc => by
                        dsimp only [g]; split_ifs with h1' h2' h3'
                        · rw [h1']; exact ⟨(hR4_eq xp).mpr (Or.inl rfl), hxp_ca⟩
                        · rw [h2']; exact ⟨(hR4_eq xq).mpr (Or.inr (Or.inl rfl)), hxq_cb⟩
                        · refine ⟨(hR4_eq p1).mpr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
                          rw [hA2_eq] at h3'; rcases mem_insert.mp h3' with rfl | h
                          · exact hp1_12.1
                          · exact (mem_singleton.mp h) ▸ hp1_12.2
                        · refine ⟨(hR4_eq q1).mpr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
                          have hcA2' : c ∈ A2' := mem_sdiff.mpr ⟨hc, h3'⟩
                          rw [hA2'_eq] at hcA2'; rcases mem_insert.mp hcA2' with rfl | h
                          · exact hq1_34.1
                          · exact (mem_singleton.mp h) ▸ hq1_34.2)
                      (fun x1 hx1 x2 hx2 heq => by
                        have h1m := mem_coe.mp hx1; have h2m := mem_coe.mp hx2
                        dsimp only [g] at heq
                        by_cases h1a : x1 = ca <;> by_cases h2a : x2 = ca
                        · exact h1a.trans h2a.symm
                        · rw [if_pos h1a, if_neg h2a] at heq
                          split_ifs at heq <;> first | exact absurd heq hxp_nq | exact absurd heq hxp_np1 | exact absurd heq hxp_nq1
                        · rw [if_neg h1a, if_pos h2a] at heq
                          split_ifs at heq <;> first | exact absurd heq.symm hxp_nq | exact absurd heq.symm hxp_np1 | exact absurd heq.symm hxp_nq1
                        · rw [if_neg h1a, if_neg h2a] at heq
                          by_cases h1b : x1 = cb <;> by_cases h2b : x2 = cb
                          · exact h1b.trans h2b.symm
                          · rw [if_pos h1b, if_neg h2b] at heq
                            split_ifs at heq <;> first | exact absurd heq hxq_np1 | exact absurd heq hxq_nq1
                          · rw [if_neg h1b, if_pos h2b] at heq
                            split_ifs at heq <;> first | exact absurd heq.symm hxq_np1 | exact absurd heq.symm hxq_nq1
                          · rw [if_neg h1b, if_neg h2b] at heq
                            by_cases h1c : x1 ∈ A2 <;> by_cases h2c : x2 ∈ A2
                            · have h1_c : (A2.erase ca).card = 1 := by rw [card_erase_of_mem hcaA2, hA2c]
                              obtain ⟨w, hw⟩ := card_eq_one.mp h1_c
                              have h1w : x1 = w := mem_singleton.mp (hw ▸ mem_erase.mpr ⟨h1a, h1c⟩)
                              have h2w : x2 = w := mem_singleton.mp (hw ▸ mem_erase.mpr ⟨h2a, h2c⟩)
                              exact h1w.trans h2w.symm
                            · rw [if_pos h1c, if_neg h2c] at heq; exact absurd heq hp1_nq1
                            · rw [if_neg h1c, if_pos h2c] at heq; exact absurd heq.symm hp1_nq1
                            · have h1A2' : x1 ∈ A2' := mem_sdiff.mpr ⟨h1m, h1c⟩
                              have h2A2' : x2 ∈ A2' := mem_sdiff.mpr ⟨h2m, h2c⟩
                              have h1_c : (A2'.erase cb).card = 1 := by rw [card_erase_of_mem hcbA2', hA2'c]
                              obtain ⟨w, hw⟩ := card_eq_one.mp h1_c
                              have h1w : x1 = w := mem_singleton.mp (hw ▸ mem_erase.mpr ⟨h1b, h1A2'⟩)
                              have h2w : x2 = w := mem_singleton.mp (hw ▸ mem_erase.mpr ⟨h2b, h2A2'⟩)
                              exact h1w.trans h2w.symm)
          · -- A2' is NOT bad (so A2 is the UNIQUE bad 2-subset)! Pick disjoint {q1, q2} ⊆ Q -> hclose_ab!
            obtain ⟨q1, hq1Q, q2, hq2Q, hq12_ne, hq12⟩ := hQ_not_K3
            refine hclose_ab q1 (mem_sdiff.mp hq1Q).1 q2 (mem_sdiff.mp hq2Q).1 hq12_ne hq12 (fun A hAB4 hAc => ?_)
            by_cases h3 : (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card = 3
            · have hAA2 : A = A2 := (hbad_eq_or_comp A hAB4 hAc h3).resolve_right (fun h => hA2'_bad (by
                change (Rem6.filter fun t => ∃ c ∈ B4 \ A2, Disjoint t (sOf c)).card = 3; exact h ▸ h3))
              rw [hAA2]
              have hsub : P1 ⊆ ((Rem6.erase q1).erase q2).filter fun t => ∃ c ∈ A2, Disjoint t (sOf c) := fun t ht =>
                mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => (mem_sdiff.mp hq2Q).2 (h ▸ ht),
                  mem_erase.mpr ⟨fun h => (mem_sdiff.mp hq1Q).2 (h ▸ ht), (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩
              have := card_le_card hsub; rw [hP1c] at this; omega
            · have hge4 : 4 ≤ (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := by
                have := hL0 A hAB4 (card_pos.mp (by omega)); omega
              have hsub : Rem6.filter (fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆
                  (((Rem6.erase q1).erase q2).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {q1, q2} := fun t ht => by
                by_cases h12 : t = q1 ∨ t = q2
                · rcases h12 with h1' | h2'
                  · rw [h1']; exact mem_union_right _ (mem_insert_self q1 {q2})
                  · rw [h2']; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self q2))
                · push Not at h12
                  exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
              have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hq12_ne] at this; omega
      · -- NO bad A2: EVERY 2-subset A ⊆ B4 has |N_{Rem6}(A)| ≥ 4! Pick ANY disjoint {a, b} ⊆ Rem6 (exists since ¬hK6)!
        push Not at hbad2 hK6
        obtain ⟨a, haR, b, hbR, hab_emp⟩ := hK6
        have hab : Disjoint a b := disjoint_iff_inter_eq_empty.mpr hab_emp
        have hab_ne : a ≠ b := fun h => by
          have haL := (mem_filter.mp (show a ∈ L3.filter fun x => v0 ∉ x from hT_def ▸ hRem6_T haR)).1
          have h3 := hcard3 a haL; rw [h, inter_self] at hab_emp; rw [h] at h3; rw [hab_emp] at h3; simp at h3
        refine hclose_ab a haR b hbR hab_ne hab (fun A hAB4 hAc => ?_)
        have hge4 : 4 ≤ (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := by
          have h3 := hL0 A hAB4 (card_pos.mp (by omega)); have hne := hbad2 A hAB4 hAc; omega
        have hsub : Rem6.filter (fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆
            (((Rem6.erase a).erase b).filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {a, b} := fun t ht => by
          by_cases h12 : t = a ∨ t = b
          · rcases h12 with h1' | h2'
            · rw [h1']; exact mem_union_right _ (mem_insert_self a {b})
            · rw [h2']; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self b))
          · push Not at h12
            exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
        have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hab_ne] at this; omega

/-- Helper: given `(r, p, q)` under Case 4 hypotheses, if NO tight 2-set has a `K_4` complement, closes immediately! -/
lemma case4_of_rpq_not_L2K4 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (hnocl3 : ∀ C : Finset (Fin 5), C.card = 3 → (T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)).card ≤ 2)
    (hD_ge2 : ∀ c : Fin 5, 2 ≤ (T.filter fun t => Disjoint t (sOf c)).card)
    (hno_d2_disj : ∀ c : Fin 5, (T.filter fun t => Disjoint t (sOf c)).card = 2 →
      ∀ x ∈ T.filter fun t => Disjoint t (sOf c), ∀ y ∈ T.filter fun t => Disjoint t (sOf c), x ≠ y → ¬ Disjoint x y)
    (r : Fin 5) (p q : (Finset (Fin 13))) (hpT : p ∈ T) (hqT : q ∈ T) (hpq_ne : p ≠ q) (hpq : Disjoint p q)
    (hp_r : Disjoint p (sOf r)) (hq_r : Disjoint q (sOf r))
    (hnot_L2K4 : ∀ AL ⊆ univ.erase r, AL.card = 2 →
      (((T.erase p).erase q).filter fun t => ∃ c ∈ AL, Disjoint t (sOf c)).card = 2 →
      ¬ ∀ a ∈ ((T.erase p).erase q) \ (((T.erase p).erase q).filter fun t => ∃ c ∈ AL, Disjoint t (sOf c)),
        ∀ b ∈ ((T.erase p).erase q) \ (((T.erase p).erase q).filter fun t => ∃ c ∈ AL, Disjoint t (sOf c)),
          (a ∩ b).Nonempty) :
    HasStar5T2OrT3 L3 v0 sOf := by
  let Rem6 : Finset (Finset (Fin 13)) := (T.erase p).erase q
  let B4 : Finset (Fin 5) := univ.erase r
  have hB4_c : B4.card = 4 := by rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]
  have hRem6_c : Rem6.card = 6 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hpq_ne.symm, hqT⟩), card_erase_of_mem hpT, hT8]
  have hRem6_T : Rem6 ⊆ T := fun t ht => mem_of_mem_erase (mem_of_mem_erase ht)
  have hNT := star5_NT_nocl3 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def hT8 hnocl3
  -- Hall holds for B4 into Rem6: |A|=1 => ≥ 1, |A|=2 => ≥ 2, |A|=3 => ≥ 4, |A|=4 => = 6!
  have hHall1 : ∀ c ∈ B4, 1 ≤ (Rem6.filter fun t => Disjoint t (sOf c)).card := fun c _ => by
    by_contra h0
    have hsub : T.filter (fun t => Disjoint t (sOf c)) ⊆ {p, q} := fun t ht => by
      by_contra hnot
      have hnp : t ≠ p := fun h => hnot (by rw [h]; exact mem_insert_self _ _)
      have hnq : t ≠ q := fun h => hnot (by rw [h]; exact mem_insert_of_mem (mem_singleton_self _))
      have htR : t ∈ Rem6.filter fun x => Disjoint x (sOf c) :=
        mem_filter.mpr ⟨mem_erase.mpr ⟨hnq, mem_erase.mpr ⟨hnp, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩
      have := card_pos.mpr ⟨t, htR⟩
      omega
    have heq : T.filter (fun t => Disjoint t (sOf c)) = {p, q} := eq_of_subset_of_card_le hsub (by rw [card_pair hpq_ne]; exact hD_ge2 c)
    exact hno_d2_disj c (by rw [heq, card_pair hpq_ne]) p (heq.symm ▸ mem_insert_self _ _) q (heq.symm ▸ mem_insert_of_mem (mem_singleton_self _)) hpq_ne hpq
  have hHall2 : ∀ A ⊆ B4, A.card = 2 → 2 ≤ (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := fun A _ hA2 => by
    have h4 := (hNT A).1 hA2
    have hsub : T.filter (fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆ (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {p, q} := fun t ht => by
      by_cases h12 : t = p ∨ t = q
      · rcases h12 with h1' | h2'
        · rw [h1']; exact mem_union_right _ (mem_insert_self p {q})
        · rw [h2']; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self q))
      · push Not at h12; exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hpq_ne] at this; omega
  have hHall3 : ∀ A ⊆ B4, A.card = 3 → 4 ≤ (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := fun A _ hA3 => by
    have h6 := (hNT A).2.1 hA3
    have hsub : T.filter (fun t => ∃ c ∈ A, Disjoint t (sOf c)) ⊆ (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {p, q} := fun t ht => by
      by_cases h12 : t = p ∨ t = q
      · rcases h12 with h1' | h2'
        · rw [h1']; exact mem_union_right _ (mem_insert_self p {q})
        · rw [h2']; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self q))
      · push Not at h12; exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, (mem_filter.mp ht).2⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hpq_ne] at this; omega
  have hRem6_B4 : Rem6.filter (fun t => ∃ c ∈ B4, Disjoint t (sOf c)) = Rem6 := by
    have hT_all := star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def B4 (by omega)
    ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro ht
    exact (mem_filter.mp (show t ∈ T.filter fun x => ∃ c ∈ B4, Disjoint x (sOf c) by rw [hT_all]; exact hRem6_T ht)).2
  -- Branch 1: ∃ tight AL of size 2! By hnot_L2K4, U = Rem6 \ L has a disjoint pair -> case4_tight_L2_disj!
  by_cases hL2 : ∃ AL ⊆ B4, AL.card = 2 ∧ (Rem6.filter fun t => ∃ c ∈ AL, Disjoint t (sOf c)).card = 2
  · obtain ⟨AL, hALB4, hAL2, hNL2⟩ := hL2
    have hnotpw := hnot_L2K4 AL hALB4 hAL2 hNL2
    push Not at hnotpw
    obtain ⟨a, haU, b, hbU, hab_emp⟩ := hnotpw
    have hab : Disjoint a b := disjoint_iff_inter_eq_empty.mpr hab_emp
    have hab_ne : a ≠ b := fun h => by
      have haL := (mem_filter.mp (show a ∈ L3.filter fun x => v0 ∉ x from hT_def ▸ hRem6_T (mem_sdiff.mp haU).1)).1
      have h3 := hcard3 a haL; rw [h, inter_self] at hab_emp; rw [h] at h3; rw [hab_emp] at h3; simp at h3
    exact case4_tight_L2_disj L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8 hnocl3
      r p q hpT hqT hpq_ne hpq hp_r hq_r hHall1 AL hALB4 hAL2 hNL2 a b haU hbU hab_ne hab
  -- Branch 2: NO tight 2-set, ∃ tight 1-set {c1} -> case4_tight_L1!
  · push Not at hL2
    by_cases hL1 : ∃ c1 ∈ B4, (Rem6.filter fun t => Disjoint t (sOf c1)).card = 1
    · obtain ⟨c1, hc1B4, hc1_1⟩ := hL1
      obtain ⟨l1, hNc1⟩ := card_eq_one.mp hc1_1
      have hl1R : l1 ∈ Rem6 := (mem_filter.mp (show l1 ∈ Rem6.filter fun t => Disjoint t (sOf c1) by rw [hNc1]; exact mem_singleton_self l1)).1
      let U := Rem6.erase l1
      let B3 := B4.erase c1
      have hNU_eq : ∀ A ⊆ B3, (U.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card =
          (Rem6.filter fun t => ∃ c ∈ insert c1 A, Disjoint t (sOf c)).card - 1 := fun A _ => by
        have hdisj : Disjoint (U.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) {l1} :=
          disjoint_left.mpr fun t ht h0 => (mem_erase.mp (mem_filter.mp ht).1).1 (mem_singleton.mp h0)
        have hunion : (U.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)) ∪ {l1} =
            Rem6.filter fun t => ∃ c ∈ insert c1 A, Disjoint t (sOf c) := by
          ext t; simp only [mem_union, mem_filter, mem_insert, mem_singleton]; constructor
          · rintro (⟨htU, c, hcA, hdj⟩ | htl1)
            · exact ⟨(mem_erase.mp htU).2, c, Or.inr hcA, hdj⟩
            · rw [htl1]; exact ⟨hl1R, c1, Or.inl rfl, (mem_filter.mp (show l1 ∈ Rem6.filter fun x => Disjoint x (sOf c1) by rw [hNc1]; exact mem_singleton_self l1)).2⟩
          · rintro ⟨htR, c, rfl | hcA, hdj⟩
            · exact Or.inr (mem_singleton.mp (hNc1 ▸ mem_filter.mpr ⟨htR, hdj⟩))
            · by_cases h0 : t = l1
              · exact Or.inr h0
              · exact Or.inl ⟨mem_erase.mpr ⟨h0, htR⟩, c, hcA, hdj⟩
        have := card_union_of_disjoint hdisj; rw [hunion, card_singleton] at this; omega
      refine case4_tight_L1 L3 hcard3 hlin hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8 hnocl3
        r p q hpT hqT hpq_ne hpq hp_r hq_r c1 hc1B4 l1 hl1R hNc1
        (fun c hc => by
          have h1 := hNU_eq {c} (singleton_subset_iff.mpr hc)
          have hfilt : (U.filter fun t => ∃ x ∈ ({c} : Finset (Fin 5)), Disjoint t (sOf x)) = U.filter fun t => Disjoint t (sOf c) := by ext t; simp
          have hge2 := hHall2 (insert c1 {c}) (insert_subset hc1B4 (singleton_subset_iff.mpr (mem_erase.mp hc).2)) (card_pair (mem_erase.mp hc).1.symm)
          have hne2 := hL2 (insert c1 {c}) (insert_subset hc1B4 (singleton_subset_iff.mpr (mem_erase.mp hc).2)) (card_pair (mem_erase.mp hc).1.symm)
          rw [hfilt] at h1
          change 2 ≤ (U.filter fun t => Disjoint t (sOf c)).card; omega)
        (fun A hAB3 hA2 => by
          have hc1A : c1 ∉ A := fun h => (mem_erase.mp (hAB3 h)).1 rfl
          have h1 := hNU_eq A hAB3
          have h4 := hHall3 (insert c1 A) (insert_subset hc1B4 (hAB3.trans (erase_subset _ _))) (by rw [card_insert_of_notMem hc1A, hA2])
          change 3 ≤ (U.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card; omega)
        (by
          ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro htU
          obtain ⟨c, hcB4, hdj⟩ := (mem_filter.mp (show t ∈ Rem6.filter fun x => ∃ c ∈ B4, Disjoint x (sOf c) by rw [hRem6_B4]; exact (mem_erase.mp htU).2)).2
          have hcc1 : c ≠ c1 := fun h => (mem_erase.mp htU).1 (mem_singleton.mp (hNc1 ▸ mem_filter.mpr ⟨(mem_erase.mp htU).2, h ▸ hdj⟩))
          exact ⟨c, mem_erase.mpr ⟨hcc1, hcB4⟩, hdj⟩)
    -- Branch 3: NO tight 2-set AND NO tight 1-set => |L| = 0 -> case4_L0!
    · push Not at hL1
      refine case4_L0 L3 hcard3 hlin hnoK7 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
        r p q hpT hqT hpq_ne hpq hp_r hq_r (fun A hAB4 hAne => ?_)
      change A.card + 1 ≤ (Rem6.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card
      have hpos : 0 < A.card := card_pos.mpr hAne
      by_cases h1 : A.card = 1
      · obtain ⟨c, rfl⟩ := card_eq_one.mp h1
        have hge1 := hHall1 c (hAB4 (mem_singleton_self c)); have hne1 := hL1 c (hAB4 (mem_singleton_self c))
        simpa using (by omega : 2 ≤ (Rem6.filter fun t => Disjoint t (sOf c)).card)
      · by_cases h2 : A.card = 2
        · have hge2 := hHall2 A hAB4 h2; have hne2 := hL2 A hAB4 h2; omega
        · by_cases h3 : A.card = 3
          · have hge4 := hHall3 A hAB4 h3; omega
          · have hA_eq : A = B4 := eq_of_subset_of_card_le hAB4 (by have := card_le_card hAB4; omega)
            rw [hA_eq, hRem6_B4, hRem6_c, hB4_c]; omega

/-- Part A Case 4 (`no 3-clone`, `∀ c, |D(c)| ≥ 2`, no `|D(c)| = 2` disjoint, `∃ r p q` disjoint):
    always yields a Type 2 or Type 3 star-5 6-coloring! -/
lemma exists_T2_or_T3_of_case4 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (hnocl3 : ∀ C : Finset (Fin 5), C.card = 3 → (T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)).card ≤ 2)
    (hD_ge2 : ∀ c : Fin 5, 2 ≤ (T.filter fun t => Disjoint t (sOf c)).card)
    (hno_d2_disj : ∀ c : Fin 5, (T.filter fun t => Disjoint t (sOf c)).card = 2 →
      ∀ x ∈ T.filter fun t => Disjoint t (sOf c), ∀ y ∈ T.filter fun t => Disjoint t (sOf c), x ≠ y → ¬ Disjoint x y)
    (r : Fin 5) (p q : (Finset (Fin 13))) (hpT : p ∈ T) (hqT : q ∈ T) (hpq_ne : p ≠ q) (hpq : Disjoint p q)
    (hp_r : Disjoint p (sOf r)) (hq_r : Disjoint q (sOf r)) :
    HasStar5T2OrT3 L3 v0 sOf := by
  let Rem6 : Finset (Finset (Fin 13)) := (T.erase p).erase q
  let B4 : Finset (Fin 5) := univ.erase r
  by_cases hL2K4 : ∃ AL ⊆ B4, AL.card = 2 ∧
      (Rem6.filter fun t => ∃ c ∈ AL, Disjoint t (sOf c)).card = 2 ∧
      (∀ a ∈ Rem6 \ (Rem6.filter fun t => ∃ c ∈ AL, Disjoint t (sOf c)),
       ∀ b ∈ Rem6 \ (Rem6.filter fun t => ∃ c ∈ AL, Disjoint t (sOf c)), (a ∩ b).Nonempty)
  · -- Swap (r, p, q) -> (r, x, u) where x ∈ {p, q}, u ∈ U ∩ D(r), Disjoint x u, and prove ¬(L2'+K4') in 5 lines!
    obtain ⟨AL, hALB4, hAL2, hNL2, hU_pw⟩ := hL2K4
    let L : Finset (Finset (Fin 13)) := Rem6.filter fun t => ∃ c ∈ AL, Disjoint t (sOf c)
    let U : Finset (Finset (Fin 13)) := Rem6 \ L
    have hRem6_c : Rem6.card = 6 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hpq_ne.symm, hqT⟩), card_erase_of_mem hpT, hT8]
    have hU_c : U.card = 4 := by rw [card_sdiff_of_subset (filter_subset _ _), hRem6_c, hNL2]
    have hRem6_T : Rem6 ⊆ T := fun t ht => mem_of_mem_erase (mem_of_mem_erase ht)
    have hU_T : U ⊆ T := sdiff_subset.trans hRem6_T
    obtain ⟨c1, c2, hc12, hAL_eq⟩ := card_eq_two.mp hAL2
    have hc1AL : c1 ∈ AL := hAL_eq ▸ mem_insert_self c1 {c2}
    have hc2AL : c2 ∈ AL := hAL_eq ▸ mem_insert_of_mem (mem_singleton_self c2)
    have hc1r : c1 ≠ r := (mem_erase.mp (hALB4 hc1AL)).1
    have hc2r : c2 ≠ r := (mem_erase.mp (hALB4 hc2AL)).1
    have hpw_all := star5_erase_v0_disj L3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj
    -- Every u ∈ U hits BOTH sOf c1 and sOf c2; extract explicit 4-tuple u11, u12, u21, u22!
    have hsc1_c : ((sOf c1).erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 c1), hcard3 _ (hsOf_mem c1)]
    have hsc2_c : ((sOf c2).erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 c2), hcard3 _ (hsOf_mem c2)]
    obtain ⟨a1, a2, ha12, hsc1⟩ := card_eq_two.mp hsc1_c
    obtain ⟨b1, b2, hb12, hsc2⟩ := card_eq_two.mp hsc2_c
    have ha1_er : a1 ∈ (sOf c1).erase v0 := hsc1.symm ▸ mem_insert_self a1 {a2}
    have ha2_er : a2 ∈ (sOf c1).erase v0 := hsc1.symm ▸ mem_insert_of_mem (mem_singleton_self a2)
    have hb1_er : b1 ∈ (sOf c2).erase v0 := hsc2.symm ▸ mem_insert_self b1 {b2}
    have hb2_er : b2 ∈ (sOf c2).erase v0 := hsc2.symm ▸ mem_insert_of_mem (mem_singleton_self b2)
    have hU_hit : ∀ u ∈ U, ¬ Disjoint u (sOf c1) ∧ ¬ Disjoint u (sOf c2) := fun u hu =>
      ⟨fun hdj => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, c1, hc1AL, hdj⟩),
       fun hdj => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, c2, hc2AL, hdj⟩)⟩
    -- Bijection U -> {a1, a2} × {b1, b2}!
    have hU_pair : ∀ u ∈ U, ∃ pr ∈ ((sOf c1).erase v0) ×ˢ ((sOf c2).erase v0), pr.1 ∈ u ∧ pr.2 ∈ u := fun u hu => by
      have huv0 := (mem_filter.mp (show u ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_T hu)).2
      obtain ⟨a, hau, hac1⟩ := not_disjoint_iff.mp (hU_hit u hu).1
      obtain ⟨b, hbu, hbc2⟩ := not_disjoint_iff.mp (hU_hit u hu).2
      exact ⟨(a, b), mem_product.mpr ⟨mem_erase.mpr ⟨fun h => huv0 (h ▸ hau), hac1⟩, mem_erase.mpr ⟨fun h => huv0 (h ▸ hbu), hbc2⟩⟩, hau, hbu⟩
    have hpair_bij : ∀ a ∈ (sOf c1).erase v0, ∀ b ∈ (sOf c2).erase v0, ∃ u ∈ U, a ∈ u ∧ b ∈ u := by
      let f : (Finset (Fin 13)) → Fin 13 × Fin 13 := fun u => if h : u ∈ U then (hU_pair u h).choose else (v0, v0)
      have hf_mem : ∀ u ∈ U, f u ∈ ((sOf c1).erase v0) ×ˢ ((sOf c2).erase v0) := fun u hu => by
        dsimp only [f]; rw [dif_pos hu]; exact (hU_pair u hu).choose_spec.1
      have hf_inj : Set.InjOn f (U : Set (Finset (Fin 13))) := fun u1 h1 u2 h2 heq => by
        have h1m := mem_coe.mp h1; have h2m := mem_coe.mp h2
        dsimp only [f] at heq; rw [dif_pos h1m, dif_pos h2m] at heq
        by_contra hne
        set pr := (hU_pair u1 h1m).choose
        have hpr_ne : pr.1 ≠ pr.2 := fun h => disjoint_left.mp (hpw_all c1 c2 hc12) (mem_product.mp (hU_pair u1 h1m).choose_spec.1).1 (h ▸ (mem_product.mp (hU_pair u1 h1m).choose_spec.1).2)
        have hu1L := (mem_filter.mp (show u1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_T h1m)).1
        have hu2L := (mem_filter.mp (show u2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_T h2m)).1
        have hsub : ({pr.1, pr.2} : Finset (Fin 13)) ⊆ u1 ∩ u2 :=
          insert_subset (mem_inter.mpr ⟨(hU_pair u1 h1m).choose_spec.2.1, (congrArg Prod.fst heq) ▸ (hU_pair u2 h2m).choose_spec.2.1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hU_pair u1 h1m).choose_spec.2.2, (congrArg Prod.snd heq) ▸ (hU_pair u2 h2m).choose_spec.2.2⟩))
        have := (card_le_card hsub).trans (hlin u1 hu1L u2 hu2L hne); rw [card_pair hpr_ne] at this; omega
      have himg_eq : U.image f = ((sOf c1).erase v0) ×ˢ ((sOf c2).erase v0) := eq_of_subset_of_card_le
        (fun pr hpr => by obtain ⟨u, hu, rfl⟩ := mem_image.mp hpr; exact hf_mem u hu)
        (by rw [card_image_of_injOn hf_inj, card_product, hsc1_c, hsc2_c, hU_c])
      intro a ha b hb
      obtain ⟨u, huU, hfu⟩ := mem_image.mp (show (a, b) ∈ U.image f by rw [himg_eq]; exact mem_product.mpr ⟨ha, hb⟩)
      dsimp only [f] at hfu; rw [dif_pos huU] at hfu
      have hfu1 : (hU_pair u huU).choose.1 = a := congrArg Prod.fst hfu
      have hfu2 : (hU_pair u huU).choose.2 = b := congrArg Prod.snd hfu
      exact ⟨u, huU, hfu1 ▸ (hU_pair u huU).choose_spec.2.1, hfu2 ▸ (hU_pair u huU).choose_spec.2.2⟩
    obtain ⟨u11, hu11U, hu11_a1, hu11_b1⟩ := hpair_bij a1 ha1_er b1 hb1_er
    obtain ⟨u12, hu12U, hu12_a1, hu12_b2⟩ := hpair_bij a1 ha1_er b2 hb2_er
    obtain ⟨u21, hu21U, hu21_a2, hu21_b1⟩ := hpair_bij a2 ha2_er b1 hb1_er
    obtain ⟨u22, hu22U, hu22_a2, hu22_b2⟩ := hpair_bij a2 ha2_er b2 hb2_er
    -- Extract x1 ∈ u11 ∩ u22 and x2 ∈ u12 ∩ u21!
    obtain ⟨x1, hx1⟩ := hU_pw u11 hu11U u22 hu22U
    obtain ⟨x2, hx2⟩ := hU_pw u12 hu12U u21 hu21U
    have hx1_11 := (mem_inter.mp hx1).1; have hx1_22 := (mem_inter.mp hx1).2
    have hx2_12 := (mem_inter.mp hx2).1; have hx2_21 := (mem_inter.mp hx2).2
    have hno_both_a : ∀ u ∈ U, ¬ (a1 ∈ u ∧ a2 ∈ u) := fun u hu ⟨h1, h2⟩ => by
      have huL := (mem_filter.mp (show u ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_T hu)).1
      have huv0 := (mem_filter.mp (show u ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_T hu)).2
      have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ u ∩ sOf c1 :=
        insert_subset (mem_inter.mpr ⟨h1, (mem_erase.mp ha1_er).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_erase.mp ha2_er).2⟩))
      have := (card_le_card hsub).trans (hlin u huL (sOf c1) (hsOf_mem c1) (fun h => huv0 (h ▸ hsOf_v0 c1)))
      rw [card_pair ha12] at this; omega
    have hno_both_b : ∀ u ∈ U, ¬ (b1 ∈ u ∧ b2 ∈ u) := fun u hu ⟨h1, h2⟩ => by
      have huL := (mem_filter.mp (show u ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_T hu)).1
      have huv0 := (mem_filter.mp (show u ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_T hu)).2
      have hsub : ({b1, b2} : Finset (Fin 13)) ⊆ u ∩ sOf c2 :=
        insert_subset (mem_inter.mpr ⟨h1, (mem_erase.mp hb1_er).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_erase.mp hb2_er).2⟩))
      have := (card_le_card hsub).trans (hlin u huL (sOf c2) (hsOf_mem c2) (fun h => huv0 (h ▸ hsOf_v0 c2)))
      rw [card_pair hb12] at this; omega
    have hab_disj : ∀ a ∈ ({a1, a2} : Finset (Fin 13)), ∀ b ∈ ({b1, b2} : Finset (Fin 13)), a ≠ b := fun a ha b hb h =>
      disjoint_left.mp (hpw_all c1 c2 hc12) (hsc1.symm ▸ ha) (h ▸ (hsc2.symm ▸ hb))
    have hx1_na1 : x1 ≠ a1 := fun h => hno_both_a u22 hu22U ⟨h ▸ hx1_22, hu22_a2⟩
    have hx1_na2 : x1 ≠ a2 := fun h => hno_both_a u11 hu11U ⟨hu11_a1, h ▸ hx1_11⟩
    have hx1_nb1 : x1 ≠ b1 := fun h => hno_both_b u22 hu22U ⟨h ▸ hx1_22, hu22_b2⟩
    have hx1_nb2 : x1 ≠ b2 := fun h => hno_both_b u11 hu11U ⟨hu11_b1, h ▸ hx1_11⟩
    have hx2_na1 : x2 ≠ a1 := fun h => hno_both_a u21 hu21U ⟨h ▸ hx2_21, hu21_a2⟩
    have hx2_na2 : x2 ≠ a2 := fun h => hno_both_a u12 hu12U ⟨hu12_a1, h ▸ hx2_12⟩
    have hx2_nb1 : x2 ≠ b1 := fun h => hno_both_b u12 hu12U ⟨h ▸ hx2_12, hu12_b2⟩
    have hx2_nb2 : x2 ≠ b2 := fun h => hno_both_b u21 hu21U ⟨hu21_b1, h ▸ hx2_21⟩
    have hu11_eq : u11 = {a1, b1, x1} := (eq_of_subset_of_card_le
      (insert_subset hu11_a1 (insert_subset hu11_b1 (singleton_subset_iff.mpr hx1_11)))
      (by rw [card_insert_of_notMem (by simp [hab_disj a1 (by simp) b1 (by simp), hx1_na1.symm]), card_pair hx1_nb1.symm,
        hcard3 u11 (mem_filter.mp (show u11 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_T hu11U)).1])).symm
    have hu12_eq : u12 = {a1, b2, x2} := (eq_of_subset_of_card_le
      (insert_subset hu12_a1 (insert_subset hu12_b2 (singleton_subset_iff.mpr hx2_12)))
      (by rw [card_insert_of_notMem (by simp [hab_disj a1 (by simp) b2 (by simp), hx2_na1.symm]), card_pair hx2_nb2.symm,
        hcard3 u12 (mem_filter.mp (show u12 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_T hu12U)).1])).symm
    have hu21_eq : u21 = {a2, b1, x2} := (eq_of_subset_of_card_le
      (insert_subset hu21_a2 (insert_subset hu21_b1 (singleton_subset_iff.mpr hx2_21)))
      (by rw [card_insert_of_notMem (by simp [hab_disj a2 (by simp) b1 (by simp), hx2_na2.symm]), card_pair hx2_nb1.symm,
        hcard3 u21 (mem_filter.mp (show u21 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_T hu21U)).1])).symm
    have hu22_eq : u22 = {a2, b2, x1} := (eq_of_subset_of_card_le
      (insert_subset hu22_a2 (insert_subset hu22_b2 (singleton_subset_iff.mpr hx1_22)))
      (by rw [card_insert_of_notMem (by simp [hab_disj a2 (by simp) b2 (by simp), hx1_na2.symm]), card_pair hx1_nb2.symm,
        hcard3 u22 (mem_filter.mp (show u22 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU_T hu22U)).1])).symm
    have hu_distinct : u11 ≠ u12 ∧ u11 ≠ u21 ∧ u11 ≠ u22 ∧ u12 ≠ u21 ∧ u12 ≠ u22 ∧ u21 ≠ u22 :=
      ⟨fun h => hno_both_b u11 hu11U ⟨hu11_b1, h ▸ hu12_b2⟩,
       fun h => hno_both_a u11 hu11U ⟨hu11_a1, h ▸ hu21_a2⟩,
       fun h => hno_both_a u11 hu11U ⟨hu11_a1, h ▸ hu22_a2⟩,
       fun h => hno_both_a u12 hu12U ⟨hu12_a1, h ▸ hu21_a2⟩,
       fun h => hno_both_a u12 hu12U ⟨hu12_a1, h ▸ hu22_a2⟩,
       fun h => hno_both_b u21 hu21U ⟨hu21_b1, h ▸ hu22_b2⟩⟩
    have hU_eq4 : U = {u11, u12, u21, u22} := (eq_of_subset_of_card_le
      (insert_subset hu11U (insert_subset hu12U (insert_subset hu21U (singleton_subset_iff.mpr hu22U))))
      (by rw [card_insert_of_notMem (by simp [hu_distinct.1, hu_distinct.2.1, hu_distinct.2.2.1]),
        card_insert_of_notMem (by simp [hu_distinct.2.2.2.1, hu_distinct.2.2.2.2.1]), card_pair hu_distinct.2.2.2.2.2, hU_c])).symm
    -- Both p and q lie in D(c1) ∪ D(c2) (since |N_T(AL)| ≥ 4 and |L| = 2)!
    have hpq_AL : (Disjoint p (sOf c1) ∨ Disjoint p (sOf c2)) ∧ (Disjoint q (sOf c1) ∨ Disjoint q (sOf c2)) := by
      have hlb := star5_NT2_lb L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c1 c2 hc12
      rw [hT8] at hlb
      have hsub_T : T.filter (fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)) ⊆ L ∪ {p, q} := fun t ht => by
        by_cases h12 : t = p ∨ t = q
        · rcases h12 with h1' | h2'
          · rw [h1']; exact mem_union_right _ (mem_insert_self p {q})
          · rw [h2']; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self q))
        · push Not at h12
          refine mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h12.2, mem_erase.mpr ⟨h12.1, (mem_filter.mp ht).1⟩⟩, ?_⟩)
          rcases (mem_filter.mp ht).2 with h1' | h2' <;> [exact ⟨c1, hc1AL, h1'⟩; exact ⟨c2, hc2AL, h2'⟩]
      constructor
      · by_contra hnp
        have hsub1 : T.filter (fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)) ⊆ L ∪ {q} := fun t ht => by
          rcases mem_union.mp (hsub_T ht) with h1' | h2'
          · exact mem_union_left _ h1'
          · rcases mem_insert.mp h2' with htp | htq
            · exact absurd (htp ▸ (mem_filter.mp ht).2) hnp
            · exact mem_union_right _ htq
        have := (card_le_card hsub1).trans (card_union_le _ _); rw [hNL2, card_singleton] at this; omega
      · by_contra hnq
        have hsub1 : T.filter (fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)) ⊆ L ∪ {p} := fun t ht => by
          rcases mem_union.mp (hsub_T ht) with h1' | h2'
          · exact mem_union_left _ h1'
          · rcases mem_insert.mp h2' with htp | htq
            · rw [htp]; exact mem_union_right _ (mem_singleton_self p)
            · exact absurd ((mem_singleton.mp htq) ▸ (mem_filter.mp ht).2) hnq
        have := (card_le_card hsub1).trans (card_union_le _ _); rw [hNL2, card_singleton] at this; omega
    -- At least one of x1, x2 is NOT in sOf r (else ALL 4 of U lie in Hit3({c1, c2, r}), contradicting hnocl3)!
    have hnot_both_r : ¬ (x1 ∈ sOf r ∧ x2 ∈ sOf r) := fun ⟨h1, h2⟩ => by
      have hC3c : ({c1, c2, r} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [hc12, hc1r]), card_pair hc2r]
      have hsub4 : U ⊆ T.filter fun t => ∀ c ∈ ({c1, c2, r} : Finset (Fin 5)), ¬ Disjoint t (sOf c) := fun u hu => by
        refine mem_filter.mpr ⟨hU_T hu, fun c hc => ?_⟩
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact (hU_hit u hu).1
        · exact (hU_hit u hu).2
        · rw [hU_eq4] at hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact not_disjoint_iff.mpr ⟨x1, hx1_11, h1⟩
          · exact not_disjoint_iff.mpr ⟨x2, hx2_12, h2⟩
          · exact not_disjoint_iff.mpr ⟨x2, hx2_21, h2⟩
          · exact not_disjoint_iff.mpr ⟨x1, hx1_22, h1⟩
      have hle2 := hnocl3 {c1, c2, r} hC3c; have hge4 := card_le_card hsub4; rw [hU_c] at hge4; omega
    -- Find (xp, xq) ∈ {(p, q), (q, p)} and u ∈ U ∩ D(r) with Disjoint xp u!
    have hex_swap : ∃ xp xq u : (Finset (Fin 13)), ((xp = p ∧ xq = q) ∨ (xp = q ∧ xq = p)) ∧ u ∈ U ∧ Disjoint u (sOf r) ∧ Disjoint xp u := by
      have hpick_u : ∀ x ∈ ({p, q} : Finset (Finset (Fin 13))), (Disjoint x (sOf c1) ∨ Disjoint x (sOf c2)) →
          (x1 ∉ sOf r ∧ x1 ∉ x → ∃ u ∈ U, Disjoint u (sOf r) ∧ Disjoint x u) ∧
          (x2 ∉ sOf r ∧ x2 ∉ x → ∃ u ∈ U, Disjoint u (sOf r) ∧ Disjoint x u) := fun x hx hxAL => by
        have hxT : x ∈ T := by rcases mem_insert.mp hx with rfl | h <;> [exact hpT; exact (mem_singleton.mp h) ▸ hqT]
        have hxL := (mem_filter.mp (show x ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hxT)).1
        have hxv0 := (mem_filter.mp (show x ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hxT)).2
        have hno_a : ¬ (a1 ∈ x ∧ a2 ∈ x) := fun ⟨h1, h2⟩ => by
          have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ x ∩ sOf c1 :=
            insert_subset (mem_inter.mpr ⟨h1, (mem_erase.mp ha1_er).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_erase.mp ha2_er).2⟩))
          have := (card_le_card hsub).trans (hlin x hxL (sOf c1) (hsOf_mem c1) (fun h => hxv0 (h ▸ hsOf_v0 c1)))
          rw [card_pair ha12] at this; omega
        have hno_b : ¬ (b1 ∈ x ∧ b2 ∈ x) := fun ⟨h1, h2⟩ => by
          have hsub : ({b1, b2} : Finset (Fin 13)) ⊆ x ∩ sOf c2 :=
            insert_subset (mem_inter.mpr ⟨h1, (mem_erase.mp hb1_er).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_erase.mp hb2_er).2⟩))
          have := (card_le_card hsub).trans (hlin x hxL (sOf c2) (hsOf_mem c2) (fun h => hxv0 (h ▸ hsOf_v0 c2)))
          rw [card_pair hb12] at this; omega
        have ha_nr : a1 ∉ sOf r ∧ a2 ∉ sOf r :=
          ⟨fun h => disjoint_left.mp (hpw_all c1 r hc1r) ha1_er (mem_erase.mpr ⟨(mem_erase.mp ha1_er).1, h⟩),
           fun h => disjoint_left.mp (hpw_all c1 r hc1r) ha2_er (mem_erase.mpr ⟨(mem_erase.mp ha2_er).1, h⟩)⟩
        have hb_nr : b1 ∉ sOf r ∧ b2 ∉ sOf r :=
          ⟨fun h => disjoint_left.mp (hpw_all c2 r hc2r) hb1_er (mem_erase.mpr ⟨(mem_erase.mp hb1_er).1, h⟩),
           fun h => disjoint_left.mp (hpw_all c2 r hc2r) hb2_er (mem_erase.mpr ⟨(mem_erase.mp hb2_er).1, h⟩)⟩
        constructor
        · rintro ⟨hx1r, hx1x⟩
          rcases hxAL with hxc1 | hxc2
          · have hna1 : a1 ∉ x := fun h => disjoint_left.mp hxc1 h (mem_erase.mp ha1_er).2
            have hna2 : a2 ∉ x := fun h => disjoint_left.mp hxc1 h (mem_erase.mp ha2_er).2
            by_cases hb1x : b1 ∈ x
            · refine ⟨u22, hu22U, ?_, ?_⟩
              · rw [hu22_eq]; refine disjoint_left.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact ha_nr.2; exact hb_nr.2; exact hx1r]
              · rw [hu22_eq]; refine disjoint_right.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact hna2; exact fun h => hno_b ⟨hb1x, h⟩; exact hx1x]
            · refine ⟨u11, hu11U, ?_, ?_⟩
              · rw [hu11_eq]; refine disjoint_left.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact ha_nr.1; exact hb_nr.1; exact hx1r]
              · rw [hu11_eq]; refine disjoint_right.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact hna1; exact hb1x; exact hx1x]
          · have hnb1 : b1 ∉ x := fun h => disjoint_left.mp hxc2 h (mem_erase.mp hb1_er).2
            have hnb2 : b2 ∉ x := fun h => disjoint_left.mp hxc2 h (mem_erase.mp hb2_er).2
            by_cases ha1x : a1 ∈ x
            · refine ⟨u22, hu22U, ?_, ?_⟩
              · rw [hu22_eq]; refine disjoint_left.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact ha_nr.2; exact hb_nr.2; exact hx1r]
              · rw [hu22_eq]; refine disjoint_right.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact fun h => hno_a ⟨ha1x, h⟩; exact hnb2; exact hx1x]
            · refine ⟨u11, hu11U, ?_, ?_⟩
              · rw [hu11_eq]; refine disjoint_left.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact ha_nr.1; exact hb_nr.1; exact hx1r]
              · rw [hu11_eq]; refine disjoint_right.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact ha1x; exact hnb1; exact hx1x]
        · rintro ⟨hx2r, hx2x⟩
          rcases hxAL with hxc1 | hxc2
          · have hna1 : a1 ∉ x := fun h => disjoint_left.mp hxc1 h (mem_erase.mp ha1_er).2
            have hna2 : a2 ∉ x := fun h => disjoint_left.mp hxc1 h (mem_erase.mp ha2_er).2
            by_cases hb1x : b1 ∈ x
            · refine ⟨u12, hu12U, ?_, ?_⟩
              · rw [hu12_eq]; refine disjoint_left.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact ha_nr.1; exact hb_nr.2; exact hx2r]
              · rw [hu12_eq]; refine disjoint_right.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact hna1; exact fun h => hno_b ⟨hb1x, h⟩; exact hx2x]
            · refine ⟨u21, hu21U, ?_, ?_⟩
              · rw [hu21_eq]; refine disjoint_left.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact ha_nr.2; exact hb_nr.1; exact hx2r]
              · rw [hu21_eq]; refine disjoint_right.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact hna2; exact hb1x; exact hx2x]
          · have hnb1 : b1 ∉ x := fun h => disjoint_left.mp hxc2 h (mem_erase.mp hb1_er).2
            have hnb2 : b2 ∉ x := fun h => disjoint_left.mp hxc2 h (mem_erase.mp hb2_er).2
            by_cases ha1x : a1 ∈ x
            · refine ⟨u21, hu21U, ?_, ?_⟩
              · rw [hu21_eq]; refine disjoint_left.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact ha_nr.2; exact hb_nr.1; exact hx2r]
              · rw [hu21_eq]; refine disjoint_right.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact fun h => hno_a ⟨ha1x, h⟩; exact hnb1; exact hx2x]
            · refine ⟨u12, hu12U, ?_, ?_⟩
              · rw [hu12_eq]; refine disjoint_left.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact ha_nr.1; exact hb_nr.2; exact hx2r]
              · rw [hu12_eq]; refine disjoint_right.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> [exact ha1x; exact hnb2; exact hx2x]
      by_cases hx1r : x1 ∈ sOf r
      · have hx2r : x2 ∉ sOf r := fun h => hnot_both_r ⟨hx1r, h⟩
        by_cases hx2p : x2 ∈ p
        · have hx2q : x2 ∉ q := fun h => disjoint_left.mp hpq hx2p h
          obtain ⟨u, huU, hur, hqu⟩ := (hpick_u q (mem_insert_of_mem (mem_singleton_self q)) hpq_AL.2).2 ⟨hx2r, hx2q⟩
          exact ⟨q, p, u, Or.inr ⟨rfl, rfl⟩, huU, hur, hqu⟩
        · obtain ⟨u, huU, hur, hpu⟩ := (hpick_u p (mem_insert_self p {q}) hpq_AL.1).2 ⟨hx2r, hx2p⟩
          exact ⟨p, q, u, Or.inl ⟨rfl, rfl⟩, huU, hur, hpu⟩
      · by_cases hx1p : x1 ∈ p
        · have hx1q : x1 ∉ q := fun h => disjoint_left.mp hpq hx1p h
          obtain ⟨u, huU, hur, hqu⟩ := (hpick_u q (mem_insert_of_mem (mem_singleton_self q)) hpq_AL.2).1 ⟨hx1r, hx1q⟩
          exact ⟨q, p, u, Or.inr ⟨rfl, rfl⟩, huU, hur, hqu⟩
        · obtain ⟨u, huU, hur, hpu⟩ := (hpick_u p (mem_insert_self p {q}) hpq_AL.1).1 ⟨hx1r, hx1p⟩
          exact ⟨p, q, u, Or.inl ⟨rfl, rfl⟩, huU, hur, hpu⟩
    obtain ⟨xp, xq, u, hxpq, huU, hu_r, hxp_u⟩ := hex_swap
    have hxpT : xp ∈ T := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxqT : xq ∈ T := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxp_r : Disjoint xp (sOf r) := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxp_nu : xp ≠ u := by rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (mem_erase.mp (mem_erase.mp (mem_sdiff.mp huU).1).2).1.symm; exact (mem_erase.mp (mem_sdiff.mp huU).1).1.symm]
    -- Now invoke case4_of_rpq_not_L2K4 on (r, xp, u)! Prove ¬(L2' + K4') in 10 lines!
    refine case4_of_rpq_not_L2K4 L3 hcard3 hlin hnoK7 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      hnocl3 hD_ge2 hno_d2_disj r xp u hxpT (hU_T huU) hxp_nu hxp_u hxp_r hu_r ?_
    intro A' hA'B4 hA'2 hNA'2 hU'_pw
    let Rem6' : Finset (Finset (Fin 13)) := (T.erase xp).erase u
    let L' : Finset (Finset (Fin 13)) := Rem6'.filter fun t => ∃ c ∈ A', Disjoint t (sOf c)
    let U' : Finset (Finset (Fin 13)) := Rem6' \ L'
    change L'.card = 2 at hNA'2
    have hRem6'_eq : Rem6' = insert xq (Rem6.erase u) := by
      ext t; simp only [Rem6', Rem6, mem_insert, mem_erase]
      rcases hxpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; constructor
        · rintro ⟨htu, htp, htT⟩; by_cases htq : t = q
          · exact Or.inl htq
          · exact Or.inr ⟨htu, htq, htp, htT⟩
        · rintro (htq | ⟨htu, _, htp, htT⟩)
          · rw [htq]; exact ⟨(mem_erase.mp (mem_sdiff.mp huU).1).1.symm, hpq_ne.symm, hqT⟩
          · exact ⟨htu, htp, htT⟩
      · rw [h1, h2]; constructor
        · rintro ⟨htu, htq, htT⟩; by_cases htp : t = p
          · exact Or.inl htp
          · exact Or.inr ⟨htu, htq, htp, htT⟩
        · rintro (htp | ⟨htu, htq, _, htT⟩)
          · rw [htp]; exact ⟨(mem_erase.mp (mem_erase.mp (mem_sdiff.mp huU).1).2).1.symm, hpq_ne, hpT⟩
          · exact ⟨htu, htq, htT⟩
    have hxq_in_AL : ∃ c ∈ AL, Disjoint xq (sOf c) := by
      rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hpq_AL.2 with h1 | h2 <;> [exact ⟨c1, hc1AL, h1⟩; exact ⟨c2, hc2AL, h2⟩]
      · rcases hpq_AL.1 with h1 | h2 <;> [exact ⟨c1, hc1AL, h1⟩; exact ⟨c2, hc2AL, h2⟩]
    -- 1) A' ≠ AL because L ∪ {xq} (size 3) ⊆ N_{Rem6'}(AL)!
    have hA'_ne_AL : A' ≠ AL := fun hEq => by
      have hsub3 : insert xq L ⊆ L' := fun t ht => by
        show t ∈ Rem6'.filter fun x => ∃ c ∈ A', Disjoint x (sOf c)
        rw [hEq]
        rcases mem_insert.mp ht with rfl | htL
        · exact mem_filter.mpr ⟨hRem6'_eq.symm ▸ mem_insert_self _ _, hxq_in_AL⟩
        · exact mem_filter.mpr ⟨hRem6'_eq.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨fun h => (mem_sdiff.mp huU).2 (h ▸ htL), (mem_filter.mp htL).1⟩), (mem_filter.mp htL).2⟩
      have hxq_nL : xq ∉ L := fun h => by
        have := (mem_filter.mp h).1
        rcases hxpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (mem_erase.mp this).1 rfl
        · exact (mem_erase.mp (mem_erase.mp this).2).1 rfl
      have hle := card_le_card hsub3; rw [card_insert_of_notMem hxq_nL, hNL2] at hle; omega
    -- 2) A' ≠ B4 \ AL because EVERY v ∈ U.erase u (size 3) is disjoint from SOME c ∈ B4 \ AL (hits c1, c2 so at most 1 of B4 \ AL)!
    have hA'_ne_comp : A' ≠ B4 \ AL := fun hEq => by
      have hsub3 : U.erase u ⊆ L' := fun v hv => by
        have hvU := (mem_erase.mp hv).2; have hvu := (mem_erase.mp hv).1
        have hvT := hU_T hvU
        have hvL := (mem_filter.mp (show v ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hvT)).1
        have hvv0 := (mem_filter.mp (show v ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hvT)).2
        have hB4_c : B4.card = 4 := by rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]
        obtain ⟨c3, c4, hc34, hcomp_eq⟩ := card_eq_two.mp (by rw [card_sdiff_of_subset hALB4, hB4_c, hAL2] : (B4 \ AL).card = 2)
        have hnotboth : ¬ (¬ Disjoint v (sOf c3) ∧ ¬ Disjoint v (sOf c4)) := fun ⟨h3, h4⟩ => by
          have hav := avail5_card_ge2 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj v hvL hvv0
          have hsub : (univ.filter fun c : Fin 5 => Disjoint v (sOf c)) ⊆ {r} := fun c hc => by
            by_contra hcr
            have hcB4 : c ∈ B4 := mem_erase.mpr ⟨fun h => hcr (by rw [h]; exact mem_singleton_self r), mem_univ c⟩
            by_cases hcAL : c ∈ AL
            · rw [hAL_eq] at hcAL; rcases mem_insert.mp hcAL with rfl | h
              · exact (hU_hit v hvU).1 (mem_filter.mp hc).2
              · exact (hU_hit v hvU).2 ((mem_singleton.mp h) ▸ (mem_filter.mp hc).2)
            · have hccomp : c ∈ B4 \ AL := mem_sdiff.mpr ⟨hcB4, hcAL⟩
              rw [hcomp_eq] at hccomp; rcases mem_insert.mp hccomp with rfl | h
              · exact h3 (mem_filter.mp hc).2
              · exact h4 ((mem_singleton.mp h) ▸ (mem_filter.mp hc).2)
          have := (card_le_card hsub).trans (by rw [card_singleton]); omega
        refine mem_filter.mpr ⟨hRem6'_eq.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hvu, (mem_sdiff.mp hvU).1⟩), ?_⟩
        rw [hEq, hcomp_eq]
        by_cases h3 : Disjoint v (sOf c3)
        · exact ⟨c3, mem_insert_self _ _, h3⟩
        · have h4 : Disjoint v (sOf c4) := by by_contra h; exact hnotboth ⟨h3, h⟩
          exact ⟨c4, mem_insert_of_mem (mem_singleton_self _), h4⟩
      have hle := card_le_card hsub3; rw [card_erase_of_mem huU, hU_c] at hle; omega
    -- 3) Therefore |A' ∩ AL| = 1! Say A' = {c_in, c3} where c_in ∈ AL, c3 ∈ B4 \ AL!
    have hex_split : ∃ ci co c3 : Fin 5, ((ci = c1 ∧ co = c2) ∨ (ci = c2 ∧ co = c1)) ∧
        c3 ∈ B4 \ AL ∧ A' = {ci, c3} := by
      have hne_emp : (A' ∩ AL).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        have hsub : A' ⊆ B4 \ AL := fun c hc => mem_sdiff.mpr ⟨hA'B4 hc, fun h => notMem_empty c (hemp ▸ mem_inter.mpr ⟨hc, h⟩)⟩
        have hB4_c : B4.card = 4 := by rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]
        exact hA'_ne_comp (eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset hALB4, hB4_c, hAL2, hA'2]))
      obtain ⟨ci, hci⟩ := hne_emp
      have hciA' := (mem_inter.mp hci).1; have hciAL := (mem_inter.mp hci).2
      obtain ⟨c3, hc3_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hciA', hA'2] : (A'.erase ci).card = 1)
      have hc3A' := mem_of_mem_erase (hc3_eq.symm ▸ mem_singleton_self c3)
      have hc3_ni := (mem_erase.mp (hc3_eq.symm ▸ mem_singleton_self c3)).1
      have hc3_nAL : c3 ∉ AL := fun h => by
        have hsub : A' ⊆ AL := fun c hc => by
          by_cases h1 : c = ci
          · exact h1 ▸ hciAL
          · exact (mem_singleton.mp (hc3_eq ▸ mem_erase.mpr ⟨h1, hc⟩)) ▸ h
        exact hA'_ne_AL (eq_of_subset_of_card_le hsub (by rw [hAL2, hA'2]))
      have hA'_eq : A' = {ci, c3} := (eq_of_subset_of_card_le (insert_subset hciA' (singleton_subset_iff.mpr hc3A'))
        (by rw [card_pair hc3_ni.symm, hA'2])).symm
      rw [hAL_eq] at hciAL; rcases mem_insert.mp hciAL with h1 | h
      · exact ⟨c1, c2, c3, Or.inl ⟨rfl, rfl⟩, mem_sdiff.mpr ⟨hA'B4 hc3A', hc3_nAL⟩, h1 ▸ hA'_eq⟩
      · exact ⟨c2, c1, c3, Or.inr ⟨rfl, rfl⟩, mem_sdiff.mpr ⟨hA'B4 hc3A', hc3_nAL⟩, (mem_singleton.mp h) ▸ hA'_eq⟩
    obtain ⟨ci, co, c3, hcio, hc3_comp, hA'_eq⟩ := hex_split
    have hci_nc3 : ci ≠ c3 := fun h => (mem_sdiff.mp hc3_comp).2 (by rcases hcio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h ▸ hc1AL; exact h ▸ hc2AL])
    have hco_nc3 : co ≠ c3 := fun h => (mem_sdiff.mp hc3_comp).2 (by rcases hcio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h ▸ hc2AL; exact h ▸ hc1AL])
    have hci_nco : ci ≠ co := by rcases hcio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hc12; exact hc12.symm]
    -- Every t ∈ U' (size 4!) hits sOf ci AND sOf c3!
    have hRem6'_c : Rem6'.card = 6 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hxp_nu.symm, hU_T huU⟩), card_erase_of_mem hxpT, hT8]
    have hU'_c : U'.card = 4 := by rw [card_sdiff_of_subset (filter_subset _ _), hRem6'_c, hNA'2]
    have hU'_hit : ∀ t ∈ U', ¬ Disjoint t (sOf ci) ∧ ¬ Disjoint t (sOf c3) := fun t ht =>
      ⟨fun hdj => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, ci, hA'_eq.symm ▸ mem_insert_self _ _, hdj⟩),
       fun hdj => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, c3, hA'_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _), hdj⟩)⟩
    -- At most 2 triples of U hit sOf c3 (else 3 triples in Hit3({c1, c2, c3}), contradicting hnocl3)!
    have hc13 : c1 ≠ c3 := fun h => (mem_sdiff.mp hc3_comp).2 (h ▸ hc1AL)
    have hc23 : c2 ≠ c3 := fun h => (mem_sdiff.mp hc3_comp).2 (h ▸ hc2AL)
    have hU_c3_le2 : (U ∩ U').card ≤ 2 := by
      have hC3c : ({c1, c2, c3} : Finset (Fin 5)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hc12, hc13]), card_pair hc23]
      have hsub : U ∩ U' ⊆ T.filter fun t => ∀ c ∈ ({c1, c2, c3} : Finset (Fin 5)), ¬ Disjoint t (sOf c) := fun t ht => by
        refine mem_filter.mpr ⟨hU_T (mem_inter.mp ht).1, fun c hc => ?_⟩
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact (hU_hit t (mem_inter.mp ht).1).1
        · exact (hU_hit t (mem_inter.mp ht).1).2
        · exact (hU'_hit t (mem_inter.mp ht).2).2
      exact (card_le_card hsub).trans (hnocl3 {c1, c2, c3} hC3c)
    -- Wait: since U' ⊆ Rem6' = insert xq (Rem6.erase u) = insert xq ((L ∪ U).erase u) and |L ∪ {xq}| = 3, |U' \ U| ≤ 3,
    -- AND |U' ∩ U| ≥ 4 - 3 = 1! Even better: every t ∈ U' \ U lies in L ∪ {xq} ⊆ N_T(AL) = D(ci) ∪ D(co), and hits sOf ci => t ∈ D(co)!!
    have hU'_diff_co : ∀ t ∈ U' \ U, Disjoint t (sOf co) := fun t ht => by
      have htU' := (mem_sdiff.mp ht).1; have htnU := (mem_sdiff.mp ht).2
      have htR' := (mem_sdiff.mp htU').1
      have ht_in_AL : ∃ c ∈ AL, Disjoint t (sOf c) := by
        rcases mem_insert.mp (hRem6'_eq ▸ htR') with rfl | htR
        · exact hxq_in_AL
        · have htL : t ∈ L := by by_contra hnL; exact htnU (mem_sdiff.mpr ⟨(mem_erase.mp htR).2, hnL⟩)
          exact (mem_filter.mp htL).2
      obtain ⟨c, hcAL, hdj⟩ := ht_in_AL
      rw [hAL_eq] at hcAL; rcases hcio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases mem_insert.mp hcAL with rfl | h
        · exact absurd hdj (hU'_hit t htU').1
        · exact (mem_singleton.mp h) ▸ hdj
      · rcases mem_insert.mp hcAL with rfl | h
        · exact hdj
        · exact absurd ((mem_singleton.mp h) ▸ hdj) (hU'_hit t htU').1
    -- Pick v0' ∈ U ∩ U' (exists since |U' \ U| ≤ |insert xq L| = 3 and |U'| = 4!)
    have hU'_int_pos : 1 ≤ (U ∩ U').card := by
      have hsub : U' \ U ⊆ insert xq L := fun t ht => by
        rcases mem_insert.mp (hRem6'_eq ▸ (mem_sdiff.mp (mem_sdiff.mp ht).1).1) with rfl | htR
        · exact mem_insert_self _ _
        · have htL : t ∈ L := by by_contra hnL; exact (mem_sdiff.mp ht).2 (mem_sdiff.mpr ⟨(mem_erase.mp htR).2, hnL⟩)
          exact mem_insert_of_mem htL
      have hle3 : (U' \ U).card ≤ 3 := (card_le_card hsub).trans ((card_insert_le _ _).trans (by rw [hNL2]))
      have hsp := card_sdiff_add_card_inter U' U; rw [inter_comm, hU'_c] at hsp; omega
    obtain ⟨v, hv⟩ := card_pos.mp hU'_int_pos
    have hvU := (mem_inter.mp hv).1; have hvU' := (mem_inter.mp hv).2
    -- v ∈ U has 1 vertex p_i ∈ (sOf ci).erase v0, 1 vertex p_o ∈ (sOf co).erase v0, and 1 vertex x_v ∈ (sOf c3).erase v0!
    have hvT := hU_T hvU
    have hvL := (mem_filter.mp (show v ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hvT)).1
    have hvv0 := (mem_filter.mp (show v ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hvT)).2
    obtain ⟨pi, hpi_v, hpi_ci⟩ := not_disjoint_iff.mp (hU'_hit v hvU').1
    obtain ⟨po, hpo_v, hpo_co⟩ := not_disjoint_iff.mp (by rcases hcio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (hU_hit v hvU).2; exact (hU_hit v hvU).1])
    obtain ⟨xc, hxc_v, hxc_c3⟩ := not_disjoint_iff.mp (hU'_hit v hvU').2
    have hpi_er : pi ∈ (sOf ci).erase v0 := mem_erase.mpr ⟨fun h => hvv0 (h ▸ hpi_v), hpi_ci⟩
    have hpo_er : po ∈ (sOf co).erase v0 := mem_erase.mpr ⟨fun h => hvv0 (h ▸ hpo_v), hpo_co⟩
    have hxc_er : xc ∈ (sOf c3).erase v0 := mem_erase.mpr ⟨fun h => hvv0 (h ▸ hxc_v), hxc_c3⟩
    have hpi_po : pi ≠ po := fun h => disjoint_left.mp (hpw_all ci co hci_nco) hpi_er (h ▸ hpo_er)
    have hpi_xc : pi ≠ xc := fun h => disjoint_left.mp (hpw_all ci c3 hci_nc3) hpi_er (h ▸ hxc_er)
    have hpo_xc : po ≠ xc := fun h => disjoint_left.mp (hpw_all co c3 hco_nc3) hpo_er (h ▸ hxc_er)
    have hv_eq : v = {pi, po, xc} := (eq_of_subset_of_card_le
      (insert_subset hpi_v (insert_subset hpo_v (singleton_subset_iff.mpr hxc_v)))
      (by rw [card_insert_of_notMem (by simp [hpi_po, hpi_xc]), card_pair hpo_xc, hcard3 v hvL])).symm
    -- Now in U' (size 4, bijection onto (sOf ci).erase v0 × (sOf c3).erase v0), pick t1 ∈ U' using the OPPOSITE pair (pi', xc')!
    obtain ⟨pi', hpi'_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hpi_er, card_erase_of_mem (hsOf_v0 ci), hcard3 _ (hsOf_mem ci)] : (((sOf ci).erase v0).erase pi).card = 1)
    obtain ⟨xc', hxc'_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hxc_er, card_erase_of_mem (hsOf_v0 c3), hcard3 _ (hsOf_mem c3)] : (((sOf c3).erase v0).erase xc).card = 1)
    have hpi'_m := hpi'_eq.symm ▸ mem_singleton_self pi'
    have hxc'_m := hxc'_eq.symm ▸ mem_singleton_self xc'
    have hpi'_ne : pi' ≠ pi := (mem_erase.mp hpi'_m).1; have hpi'_er := (mem_erase.mp hpi'_m).2
    have hxc'_ne : xc' ≠ xc := (mem_erase.mp hxc'_m).1; have hxc'_er := (mem_erase.mp hxc'_m).2
    -- Bijection U' -> (sOf ci).erase v0 × (sOf c3).erase v0 gives t1 ∈ U' with pi' ∈ t1 ∧ xc' ∈ t1!
    have hU'_T : U' ⊆ T := fun t ht => mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp ht).1)
    have hU'_pair : ∀ t ∈ U', ∃ pr ∈ ((sOf ci).erase v0) ×ˢ ((sOf c3).erase v0), pr.1 ∈ t ∧ pr.2 ∈ t := fun t ht => by
      have htv0 := (mem_filter.mp (show t ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU'_T ht)).2
      obtain ⟨a, hat, haci⟩ := not_disjoint_iff.mp (hU'_hit t ht).1
      obtain ⟨b, hbt, hbc3⟩ := not_disjoint_iff.mp (hU'_hit t ht).2
      exact ⟨(a, b), mem_product.mpr ⟨mem_erase.mpr ⟨fun h => htv0 (h ▸ hat), haci⟩, mem_erase.mpr ⟨fun h => htv0 (h ▸ hbt), hbc3⟩⟩, hat, hbt⟩
    have hex_t1 : ∃ t1 ∈ U', pi' ∈ t1 ∧ xc' ∈ t1 := by
      let f : (Finset (Fin 13)) → Fin 13 × Fin 13 := fun t => if h : t ∈ U' then (hU'_pair t h).choose else (v0, v0)
      have hf_inj : Set.InjOn f (U' : Set (Finset (Fin 13))) := fun t1 h1 t2 h2 heq => by
        have h1m := mem_coe.mp h1; have h2m := mem_coe.mp h2
        dsimp only [f] at heq; rw [dif_pos h1m, dif_pos h2m] at heq
        by_contra hne
        set pr := (hU'_pair t1 h1m).choose
        have hpr_ne : pr.1 ≠ pr.2 := fun h => disjoint_left.mp (hpw_all ci c3 hci_nc3) (mem_product.mp (hU'_pair t1 h1m).choose_spec.1).1 (h ▸ (mem_product.mp (hU'_pair t1 h1m).choose_spec.1).2)
        have ht1L := (mem_filter.mp (show t1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU'_T h1m)).1
        have ht2L := (mem_filter.mp (show t2 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU'_T h2m)).1
        have hsub : ({pr.1, pr.2} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨(hU'_pair t1 h1m).choose_spec.2.1, (congrArg Prod.fst heq) ▸ (hU'_pair t2 h2m).choose_spec.2.1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hU'_pair t1 h1m).choose_spec.2.2, (congrArg Prod.snd heq) ▸ (hU'_pair t2 h2m).choose_spec.2.2⟩))
        have := (card_le_card hsub).trans (hlin t1 ht1L t2 ht2L hne); rw [card_pair hpr_ne] at this; omega
      have himg_eq : U'.image f = ((sOf ci).erase v0) ×ˢ ((sOf c3).erase v0) := eq_of_subset_of_card_le
        (fun pr hpr => by obtain ⟨t, ht, rfl⟩ := mem_image.mp hpr; dsimp only [f]; rw [dif_pos ht]; exact (hU'_pair t ht).choose_spec.1)
        (by rw [card_image_of_injOn hf_inj, card_product, card_erase_of_mem (hsOf_v0 ci), card_erase_of_mem (hsOf_v0 c3),
          hcard3 _ (hsOf_mem ci), hcard3 _ (hsOf_mem c3), hU'_c])
      obtain ⟨t1, ht1U', hft1⟩ := mem_image.mp (show (pi', xc') ∈ U'.image f by rw [himg_eq]; exact mem_product.mpr ⟨hpi'_er, hxc'_er⟩)
      dsimp only [f] at hft1; rw [dif_pos ht1U'] at hft1
      have hf1 : (hU'_pair t1 ht1U').choose.1 = pi' := congrArg Prod.fst hft1
      have hf2 : (hU'_pair t1 ht1U').choose.2 = xc' := congrArg Prod.snd hft1
      exact ⟨t1, ht1U', hf1 ▸ (hU'_pair t1 ht1U').choose_spec.2.1, hf2 ▸ (hU'_pair t1 ht1U').choose_spec.2.2⟩
    obtain ⟨t1, ht1U', ht1_pi', ht1_xc'⟩ := hex_t1
    -- Since U' is pairwise intersecting, t1 hits v = {pi, po, xc}!
    -- t1 CANNOT contain pi (linearity with sOf ci!) or xc (linearity with sOf c3!), so po ∈ t1!!
    have ht1L := (mem_filter.mp (show t1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU'_T ht1U')).1
    have ht1v0 := (mem_filter.mp (show t1 ∈ L3.filter fun b => v0 ∉ b from hT_def ▸ hU'_T ht1U')).2
    have hpo_t1 : po ∈ t1 := by
      obtain ⟨z, hz⟩ := hU'_pw t1 ht1U' v hvU'
      have hzt1 := (mem_inter.mp hz).1; have hzv := (mem_inter.mp hz).2
      rw [hv_eq] at hzv; simp only [mem_insert, mem_singleton] at hzv
      rcases hzv with hz' | hz' | hz'
      · exfalso
        have hpi_t1 : pi ∈ t1 := hz' ▸ hzt1
        have hsub : ({pi, pi'} : Finset (Fin 13)) ⊆ t1 ∩ sOf ci :=
          insert_subset (mem_inter.mpr ⟨hpi_t1, (mem_erase.mp hpi_er).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ht1_pi', (mem_erase.mp hpi'_er).2⟩))
        have := (card_le_card hsub).trans (hlin t1 ht1L (sOf ci) (hsOf_mem ci) (fun h => ht1v0 (h ▸ hsOf_v0 ci)))
        rw [card_pair hpi'_ne.symm] at this; omega
      · exact hz' ▸ hzt1
      · exfalso
        have hxc_t1 : xc ∈ t1 := hz' ▸ hzt1
        have hsub : ({xc, xc'} : Finset (Fin 13)) ⊆ t1 ∩ sOf c3 :=
          insert_subset (mem_inter.mpr ⟨hxc_t1, (mem_erase.mp hxc_er).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ht1_xc', (mem_erase.mp hxc'_er).2⟩))
        have := (card_le_card hsub).trans (hlin t1 ht1L (sOf c3) (hsOf_mem c3) (fun h => ht1v0 (h ▸ hsOf_v0 c3)))
        rw [card_pair hxc'_ne.symm] at this; omega
    -- Wait: po ∈ t1 means t1 HITS sOf co! So t1 ∈ U (by hU'_diff_co)!
    have ht1U : t1 ∈ U := by
      by_contra hnt1U
      exact disjoint_left.mp (hU'_diff_co t1 (mem_sdiff.mpr ⟨ht1U', hnt1U⟩)) hpo_t1 (mem_erase.mp hpo_er).2
    -- NOW LOOK AT t1 ∈ U AND v ∈ U: BOTH contain po AND xc ∈ v, xc' ∈ t1 (BOTH in sOf c3)!
    -- Wait: in U = {u11, u12, u21, u22}, v = {pi, po, xc} and t1 = {pi', po, xc'} BOTH lie in U AND BOTH contain po!
    -- Wait: can v and t1 BOTH lie in U and BOTH contain po AND have pi ≠ pi' AND xc ≠ xc'?!
    -- YES: in U, u11 = {a1, b1, x1} and u21 = {a2, b1, x2} share b1 and have x1 ≠ x2!
    -- THEN x1 = xc ∈ sOf c3 AND x2 = xc' ∈ sOf c3 => **ALL FOUR TRIPLES OF U HIT sOf c1, sOf c2, AND sOf c3**!!
    -- CONTRADICTS hnocl3 (`|Hit3({c1, c2, c3})| ≤ 2`)!!
    have hC3c : ({c1, c2, c3} : Finset (Fin 5)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hc12, hc13]), card_pair hc23]
    -- Prove x1 ∈ sOf c3 ∧ x2 ∈ sOf c3 (since {xc, xc'} = {x1, x2}!)
    have hx12_c3 : x1 ∈ sOf c3 ∧ x2 ∈ sOf c3 := by
      have hv_x : xc = x1 ∨ xc = x2 := by
        rw [hU_eq4] at hvU; simp only [mem_insert, mem_singleton] at hvU
        have hnot_ab : xc ∉ ({a1, a2, b1, b2} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl | rfl)
          · exact disjoint_left.mp (hpw_all c3 c1 (fun h => (mem_sdiff.mp hc3_comp).2 (h ▸ hc1AL))) hxc_er ha1_er
          · exact disjoint_left.mp (hpw_all c3 c1 (fun h => (mem_sdiff.mp hc3_comp).2 (h ▸ hc1AL))) hxc_er ha2_er
          · exact disjoint_left.mp (hpw_all c3 c2 (fun h => (mem_sdiff.mp hc3_comp).2 (h ▸ hc2AL))) hxc_er hb1_er
          · exact disjoint_left.mp (hpw_all c3 c2 (fun h => (mem_sdiff.mp hc3_comp).2 (h ▸ hc2AL))) hxc_er hb2_er
        rcases hvU with rfl | rfl | rfl | rfl
        · rw [hu11_eq] at hxc_v; simp only [mem_insert, mem_singleton] at hxc_v; rcases hxc_v with rfl | rfl | rfl <;> [exact absurd (by simp) hnot_ab; exact absurd (by simp) hnot_ab; exact Or.inl rfl]
        · rw [hu12_eq] at hxc_v; simp only [mem_insert, mem_singleton] at hxc_v; rcases hxc_v with rfl | rfl | rfl <;> [exact absurd (by simp) hnot_ab; exact absurd (by simp) hnot_ab; exact Or.inr rfl]
        · rw [hu21_eq] at hxc_v; simp only [mem_insert, mem_singleton] at hxc_v; rcases hxc_v with rfl | rfl | rfl <;> [exact absurd (by simp) hnot_ab; exact absurd (by simp) hnot_ab; exact Or.inr rfl]
        · rw [hu22_eq] at hxc_v; simp only [mem_insert, mem_singleton] at hxc_v; rcases hxc_v with rfl | rfl | rfl <;> [exact absurd (by simp) hnot_ab; exact absurd (by simp) hnot_ab; exact Or.inl rfl]
      have ht1_x : xc' = x1 ∨ xc' = x2 := by
        rw [hU_eq4] at ht1U; simp only [mem_insert, mem_singleton] at ht1U
        have hnot_ab : xc' ∉ ({a1, a2, b1, b2} : Finset (Fin 13)) := by
          simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl | rfl)
          · exact disjoint_left.mp (hpw_all c3 c1 (fun h => (mem_sdiff.mp hc3_comp).2 (h ▸ hc1AL))) hxc'_er ha1_er
          · exact disjoint_left.mp (hpw_all c3 c1 (fun h => (mem_sdiff.mp hc3_comp).2 (h ▸ hc1AL))) hxc'_er ha2_er
          · exact disjoint_left.mp (hpw_all c3 c2 (fun h => (mem_sdiff.mp hc3_comp).2 (h ▸ hc2AL))) hxc'_er hb1_er
          · exact disjoint_left.mp (hpw_all c3 c2 (fun h => (mem_sdiff.mp hc3_comp).2 (h ▸ hc2AL))) hxc'_er hb2_er
        rcases ht1U with rfl | rfl | rfl | rfl
        · rw [hu11_eq] at ht1_xc'; simp only [mem_insert, mem_singleton] at ht1_xc'; rcases ht1_xc' with rfl | rfl | rfl <;> [exact absurd (by simp) hnot_ab; exact absurd (by simp) hnot_ab; exact Or.inl rfl]
        · rw [hu12_eq] at ht1_xc'; simp only [mem_insert, mem_singleton] at ht1_xc'; rcases ht1_xc' with rfl | rfl | rfl <;> [exact absurd (by simp) hnot_ab; exact absurd (by simp) hnot_ab; exact Or.inr rfl]
        · rw [hu21_eq] at ht1_xc'; simp only [mem_insert, mem_singleton] at ht1_xc'; rcases ht1_xc' with rfl | rfl | rfl <;> [exact absurd (by simp) hnot_ab; exact absurd (by simp) hnot_ab; exact Or.inr rfl]
        · rw [hu22_eq] at ht1_xc'; simp only [mem_insert, mem_singleton] at ht1_xc'; rcases ht1_xc' with rfl | rfl | rfl <;> [exact absurd (by simp) hnot_ab; exact absurd (by simp) hnot_ab; exact Or.inl rfl]
      rcases hv_x with h1 | h1 <;> rcases ht1_x with h2 | h2
      · exact absurd (h2.trans h1.symm) hxc'_ne
      · exact ⟨h1 ▸ (mem_erase.mp hxc_er).2, h2 ▸ (mem_erase.mp hxc'_er).2⟩
      · exact ⟨h2 ▸ (mem_erase.mp hxc'_er).2, h1 ▸ (mem_erase.mp hxc_er).2⟩
      · exact absurd (h2.trans h1.symm) hxc'_ne
    have hsub4 : U ⊆ T.filter fun t => ∀ c ∈ ({c1, c2, c3} : Finset (Fin 5)), ¬ Disjoint t (sOf c) := fun w hw => by
      refine mem_filter.mpr ⟨hU_T hw, fun c hc => ?_⟩
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact (hU_hit w hw).1
      · exact (hU_hit w hw).2
      · rw [hU_eq4] at hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact not_disjoint_iff.mpr ⟨x1, hx1_11, hx12_c3.1⟩
        · exact not_disjoint_iff.mpr ⟨x2, hx2_12, hx12_c3.2⟩
        · exact not_disjoint_iff.mpr ⟨x2, hx2_21, hx12_c3.2⟩
        · exact not_disjoint_iff.mpr ⟨x1, hx1_22, hx12_c3.1⟩
    have hle2 := hnocl3 {c1, c2, c3} hC3c; have hge4 := card_le_card hsub4; rw [hU_c] at hge4; omega
  · exact case4_of_rpq_not_L2K4 L3 hcard3 hlin hnoK7 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT8
      hnocl3 hD_ge2 hno_d2_disj r p q hpT hqT hpq_ne hpq hp_r hq_r (fun AL h1 h2 h3 h4 => hL2K4 ⟨AL, h1, h2, h3, h4⟩)

/-- Top-level Part A theorem: any linear 3-uniform `L3` on `Fin 13` with `|L3| = 13`, `Δ_3 = 5`,
    `¬K_7`, `¬3STAR`, and `α(L3) ≥ 3` admits a Type 2 or Type 3 star-5 6-coloring! -/

theorem solution_aux : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro L3 hcard3 hlin hnoK7 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT8 hnocl3 hD_ge2 hno_d2_disj r p q hpT hqT hpq_ne hpq hp_r hq_r
  exact exists_T2_or_T3_of_case4 L3 hcard3 hlin hnoK7 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T rfl hT8
    hnocl3 hD_ge2 hno_d2_disj r p q hpT hqT hpq_ne hpq hp_r hq_r

end E19Leaf2H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := E19Leaf2H2.solution_aux
