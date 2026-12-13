import OMAReductions.R_Erdos107_erdos_107_R1_H1_R2
import Mathlib

-- Erdos-Szekeres cups and caps: induction on r + s. Right endpoints E of (r+1)-cups; the rest has no
-- (r+1)-cup, so E is large and holds an (s+1)-cap; its leftmost point closes either a longer cup or a
-- longer cap, using two orientation identities for four x-sorted points.

namespace OMA.P_E107R1H1R2H1

open Finset
open scoped Classical

def orient (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

def IsCup (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → 0 < orient a b c

def IsCap (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → orient a b c < 0

def GP (Q : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a.1 < b.1 → b.1 < c.1 → orient a b c ≠ 0

theorem gp_mono {Q Q' : Finset (ℝ × ℝ)} (h : Q' ⊆ Q) (hgp : GP Q) : GP Q' :=
  fun a ha b hb c hc => hgp a (h ha) b (h hb) c (h hc)

theorem id_abd (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * orient a b d = (d.1 - b.1) * orient a b c + (b.1 - a.1) * orient b c d := by
  unfold orient
  ring

theorem id_acd (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * orient a c d = (c.1 - a.1) * orient b c d + (d.1 - c.1) * orient a b c := by
  unfold orient
  ring

theorem pos_abd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : 0 < orient a b c) (hbcd : 0 < orient b c d) : 0 < orient a b d := by
  have hpos : 0 < (c.1 - b.1) * orient a b d := by
    rw [id_abd]
    have := mul_pos (show 0 < d.1 - b.1 by linarith) habc
    have := mul_pos (show 0 < b.1 - a.1 by linarith) hbcd
    linarith
  exact pos_of_mul_pos_right hpos (by linarith)

theorem pos_acd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : 0 < orient a b c) (hbcd : 0 < orient b c d) : 0 < orient a c d := by
  have hpos : 0 < (c.1 - b.1) * orient a c d := by
    rw [id_acd]
    have := mul_pos (show 0 < c.1 - a.1 by linarith) hbcd
    have := mul_pos (show 0 < d.1 - c.1 by linarith) habc
    linarith
  exact pos_of_mul_pos_right hpos (by linarith)

theorem neg_abd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : orient a b c < 0) (hbcd : orient b c d < 0) : orient a b d < 0 := by
  have hneg : (c.1 - b.1) * orient a b d < 0 := by
    rw [id_abd]
    have := mul_neg_of_pos_of_neg (show 0 < d.1 - b.1 by linarith) habc
    have := mul_neg_of_pos_of_neg (show 0 < b.1 - a.1 by linarith) hbcd
    linarith
  exact neg_of_mul_neg_right hneg (by linarith)

theorem neg_acd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : orient a b c < 0) (hbcd : orient b c d < 0) : orient a c d < 0 := by
  have hneg : (c.1 - b.1) * orient a c d < 0 := by
    rw [id_acd]
    have := mul_neg_of_pos_of_neg (show 0 < c.1 - a.1 by linarith) hbcd
    have := mul_neg_of_pos_of_neg (show 0 < d.1 - c.1 by linarith) habc
    linarith
  exact neg_of_mul_neg_right hneg (by linarith)

theorem small_cup (C : Finset (ℝ × ℝ)) (h : C.card ≤ 2) : IsCup C := by
  intro a ha b hb c hc hab hbc
  exfalso
  have : 2 < C.card := Finset.two_lt_card.mpr ⟨a, ha, b, hb, c, hc,
    fun e => by rw [e] at hab; exact lt_irrefl _ hab,
    fun e => by rw [e] at hab; linarith,
    fun e => by rw [e] at hbc; exact lt_irrefl _ hbc⟩
  omega

theorem small_cap (C : Finset (ℝ × ℝ)) (h : C.card ≤ 2) : IsCap C := by
  intro a ha b hb c hc hab hbc
  exfalso
  have : 2 < C.card := Finset.two_lt_card.mpr ⟨a, ha, b, hb, c, hc,
    fun e => by rw [e] at hab; exact lt_irrefl _ hab,
    fun e => by rw [e] at hab; linarith,
    fun e => by rw [e] at hbc; exact lt_irrefl _ hbc⟩
  omega

theorem es (m : ℕ) : ∀ r s : ℕ, r + s = m → ∀ Q : Finset (ℝ × ℝ), (r + s).choose r + 1 ≤ Q.card →
    Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) → GP Q →
    (∃ C ⊆ Q, C.card = r + 2 ∧ IsCup C) ∨ (∃ D ⊆ Q, D.card = s + 2 ∧ IsCap D) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro r s hrs Q hcard hinj hgp
  rcases r with _ | r
  · left
    have h2 : 2 ≤ Q.card := by simp at hcard; omega
    obtain ⟨C, hCQ, hC⟩ := Finset.exists_subset_card_eq h2
    exact ⟨C, hCQ, hC, small_cup C hC.le⟩
  rcases s with _ | s
  · right
    have h2 : 2 ≤ Q.card := by simp at hcard; omega
    obtain ⟨D, hDQ, hD⟩ := Finset.exists_subset_card_eq h2
    exact ⟨D, hDQ, hD, small_cap D hD.le⟩
  by_contra hno
  rw [not_or] at hno
  have hQne : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → u.1 ≠ v.1 := fun u hu v hv huv h => huv (hinj hu hv h)
  set E := Q.filter (fun p => ∃ C ⊆ Q, C.card = r + 2 ∧ IsCup C ∧ p ∈ C ∧ ∀ c ∈ C, c.1 ≤ p.1)
    with hE
  have hEQ : E ⊆ Q := filter_subset _ _
  have h1 : (Q \ E).card ≤ (r + (s + 1)).choose r := by
    by_contra hlt
    rcases ih (r + (s + 1)) (by omega) r (s + 1) rfl (Q \ E) (by omega)
      (hinj.mono (coe_subset.mpr sdiff_subset)) (gp_mono sdiff_subset hgp) with
      ⟨C, hCs, hCc, hCcup⟩ | ⟨D, hDs, hDc, hDcap⟩
    · have hCne : C.Nonempty := by rw [← card_pos]; omega
      obtain ⟨p, hpC, hpmax⟩ := exists_max_image C Prod.fst hCne
      have hpQ : p ∈ Q := (mem_sdiff.mp (hCs hpC)).1
      have hpE : p ∈ E := mem_filter.mpr ⟨hpQ, C, hCs.trans sdiff_subset, hCc, hCcup, hpC, hpmax⟩
      exact (mem_sdiff.mp (hCs hpC)).2 hpE
    · exact hno.2 ⟨D, hDs.trans sdiff_subset, hDc, hDcap⟩
  have hpascal : (r + 1 + (s + 1)).choose (r + 1) =
      (r + (s + 1)).choose r + (r + (s + 1)).choose (r + 1) := by
    rw [show r + 1 + (s + 1) = (r + (s + 1)) + 1 by ring, Nat.choose_succ_succ]
  have hsd : (Q \ E).card + E.card = Q.card := card_sdiff_add_card_eq_card hEQ
  have h2 : (r + 1 + s).choose (r + 1) + 1 ≤ E.card := by
    rw [show r + 1 + s = r + (s + 1) by ring]
    omega
  rcases ih (r + 1 + s) (by omega) (r + 1) s rfl E h2 (hinj.mono (coe_subset.mpr hEQ))
    (gp_mono hEQ hgp) with ⟨C, hCE, hCc, hCcup⟩ | ⟨D, hDE, hDc, hDcap⟩
  · exact hno.1 ⟨C, hCE.trans hEQ, hCc, hCcup⟩
  have hDQ : D ⊆ Q := hDE.trans hEQ
  have hDne : D.Nonempty := by rw [← card_pos]; omega
  obtain ⟨p, hpD, hpmin⟩ := exists_min_image D Prod.fst hDne
  have hD2 : (D.erase p).Nonempty := by rw [← card_pos, card_erase_of_mem hpD]; omega
  obtain ⟨d, hdD', hdmin⟩ := exists_min_image (D.erase p) Prod.fst hD2
  have hdD : d ∈ D := mem_of_mem_erase hdD'
  have hdp : d ≠ p := ne_of_mem_erase hdD'
  obtain ⟨-, C, hCQ, hCc, hCcup, hpC, hpmax⟩ := mem_filter.mp (hDE hpD)
  have hC2 : (C.erase p).Nonempty := by rw [← card_pos, card_erase_of_mem hpC]; omega
  obtain ⟨c', hc'C', hc'max⟩ := exists_max_image (C.erase p) Prod.fst hC2
  have hc'C : c' ∈ C := mem_of_mem_erase hc'C'
  have hc'p : c' ≠ p := ne_of_mem_erase hc'C'
  have hc'lt : c'.1 < p.1 := lt_of_le_of_ne (hpmax c' hc'C) (hQne c' (hCQ hc'C) p (hCQ hpC) hc'p)
  have hpd : p.1 < d.1 := lt_of_le_of_ne (hpmin d hdD) (hQne p (hDQ hpD) d (hDQ hdD) hdp.symm)
  have hne : orient c' p d ≠ 0 := hgp c' (hCQ hc'C) p (hCQ hpC) d (hDQ hdD) hc'lt hpd
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · apply hno.2
    have hc'D : c' ∉ D := fun h => by have := hpmin c' h; linarith
    refine ⟨insert c' D, insert_subset (hCQ hc'C) hDQ, by rw [card_insert_of_notMem hc'D, hDc], ?_⟩
    have sub : ∀ c ∈ D, p.1 < c.1 → orient c' p c < 0 := by
      intro c hc hpc
      by_cases hcd : c = d
      · rw [hcd]
        exact hneg
      · have hcD' : c ∈ D.erase p := mem_erase.mpr ⟨fun h => by rw [h] at hpc; linarith, hc⟩
        have hdc : d.1 < c.1 :=
          lt_of_le_of_ne (hdmin c hcD') (hQne d (hDQ hdD) c (hDQ hc) (Ne.symm hcd))
        exact neg_abd hc'lt hpd hdc hneg (hDcap p hpD d hdD c hc hpd hdc)
    intro a ha b hb c hc hab hbc
    rw [mem_insert] at ha hb hc
    rcases ha with ha | ha
    · rw [ha] at hab ⊢
      have hbD : b ∈ D := hb.resolve_left (fun h => by rw [h] at hab; linarith)
      have hcD : c ∈ D := hc.resolve_left (fun h => by rw [h] at hbc; linarith)
      by_cases hbp : b = p
      · rw [hbp] at hbc ⊢
        exact sub c hcD hbc
      · have hpb : p.1 < b.1 :=
          lt_of_le_of_ne (hpmin b hbD) (hQne p (hDQ hpD) b (hDQ hbD) (Ne.symm hbp))
        exact neg_acd hc'lt hpb hbc (sub b hbD hpb) (hDcap p hpD b hbD c hcD hpb hbc)
    · have hpa := hpmin a ha
      have hbD : b ∈ D := hb.resolve_left (fun h => by rw [h] at hab; linarith)
      have hcD : c ∈ D := hc.resolve_left (fun h => by rw [h] at hbc; linarith)
      exact hDcap a ha b hbD c hcD hab hbc
  · apply hno.1
    have hdC : d ∉ C := fun h => by have := hpmax d h; linarith
    refine ⟨insert d C, insert_subset (hDQ hdD) hCQ, by rw [card_insert_of_notMem hdC, hCc], ?_⟩
    have sub : ∀ b ∈ C, b.1 < p.1 → 0 < orient b p d := by
      intro b hb hbp
      by_cases hbc : b = c'
      · rw [hbc]
        exact hpos
      · have hbC' : b ∈ C.erase p := mem_erase.mpr ⟨fun h => by rw [h] at hbp; linarith, hb⟩
        have hbc' : b.1 < c'.1 :=
          lt_of_le_of_ne (hc'max b hbC') (hQne b (hCQ hb) c' (hCQ hc'C) hbc)
        exact pos_acd hbc' hc'lt hpd (hCcup b hb c' hc'C p hpC hbc' hc'lt) hpos
    intro a ha b hb c hc hab hbc
    rw [mem_insert] at ha hb hc
    rcases hc with hc | hc
    · rw [hc] at hbc ⊢
      have haC : a ∈ C := ha.resolve_left (fun h => by rw [h] at hab; linarith)
      have hbC : b ∈ C := hb.resolve_left (fun h => by rw [h] at hbc; exact lt_irrefl _ hbc)
      by_cases hbp : b = p
      · rw [hbp] at hab ⊢
        exact sub a haC hab
      · have hbp' : b.1 < p.1 :=
          lt_of_le_of_ne (hpmax b hbC) (hQne b (hCQ hbC) p (hCQ hpC) hbp)
        exact pos_abd hab hbp' hpd (hCcup a haC b hbC p hpC hab hbp') (sub b hbC hbp')
    · have hcp := hpmax c hc
      have hbC : b ∈ C := hb.resolve_left (fun h => by rw [h] at hbc; linarith)
      have haC : a ∈ C := ha.resolve_left (fun h => by rw [h] at hab; linarith)
      exact hCcup a haC b hbC c hc hab hbc

theorem h1 : OMA.R_Erdos107_erdos_107_R1_H1_R2.H1 := by
  intro r s Q hQ hinj hgp
  exact es (r + s) r s rfl Q hQ.ge hinj hgp

end OMA.P_E107R1H1R2H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R2.H1 := OMA.P_E107R1H1R2H1.h1
