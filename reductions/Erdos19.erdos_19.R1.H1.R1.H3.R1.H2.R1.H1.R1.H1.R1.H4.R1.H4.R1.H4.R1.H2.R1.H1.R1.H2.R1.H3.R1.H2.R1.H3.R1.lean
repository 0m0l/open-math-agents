import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1

open Finset Function
open scoped Classical

/-- Universal weighted matching cover lemma:
    If `M ⊆ E` is a matching of 2-element sets maximizing `∑ x ∈ M.biUnion id, w x`,
    and `v ∉ M.biUnion id` with `1 ≤ w v`, then
    `(E.filter (v ∈ ·)).card ≤ ((M.biUnion id).filter (w v ≤ w ·)).card`. -/
lemma matching_cover_ge_min_deg_weighted
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (w : Fin 13 → ℕ)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, w x ≤ ∑ x ∈ M.biUnion id, w x)
    (v : Fin 13) (hv : v ∉ M.biUnion id) (hwv : 1 ≤ w v) :
    (E.filter fun e => v ∈ e).card ≤ ((M.biUnion id).filter fun x => w v ≤ w x).card := by
  have hother : ∀ e ∈ E.filter (fun e => v ∈ e), ∃ u : Fin 13, u ≠ v ∧ e = {v, u} := by
    intro e he
    have heE := (mem_filter.mp he).1
    have hve := (mem_filter.mp he).2
    have h1 : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, hE2 e heE]
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have hum : u ∈ e.erase v := hu.symm ▸ mem_singleton_self u
    refine ⟨u, (mem_erase.mp hum).1, ?_⟩
    ext x; constructor
    · intro hx
      by_cases hxv : x = v
      · exact hxv ▸ mem_insert_self _ _
      · have : x ∈ e.erase v := mem_erase.mpr ⟨hxv, hx⟩
        rw [hu] at this; exact mem_insert_of_mem this
    · intro hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hve
      · rw [mem_singleton.mp hx']; exact (mem_erase.mp hum).2
  have hmate : ∀ e (he : e ∈ E.filter (fun e => v ∈ e)),
      ∃ x ∈ (M.biUnion id).filter (fun x => w v ≤ w x),
        ∃ e' ∈ M, x ∈ e' ∧ (hother e he).choose ∈ e' ∧ x ≠ (hother e he).choose := by
    intro e he
    let u := (hother e he).choose
    have huv : u ≠ v := (hother e he).choose_spec.1
    have he_eq : e = {v, u} := (hother e he).choose_spec.2
    have heE : e ∈ E := (mem_filter.mp he).1
    by_cases huM : u ∈ M.biUnion id
    · obtain ⟨e', he'M, hue'⟩ := mem_biUnion.mp huM
      change u ∈ e' at hue'
      have h1 : (e'.erase u).card = 1 := by rw [card_erase_of_mem hue', hE2 e' (hME he'M)]
      obtain ⟨x, hx⟩ := card_eq_one.mp h1
      have hxm : x ∈ e'.erase u := hx.symm ▸ mem_singleton_self x
      have hxu : x ≠ u := (mem_erase.mp hxm).1
      have hxe' : x ∈ e' := (mem_erase.mp hxm).2
      have he'_eq : e' = {u, x} := by
        ext z; constructor
        · intro hz
          by_cases hzu : z = u
          · exact hzu ▸ mem_insert_self _ _
          · have : z ∈ e'.erase u := mem_erase.mpr ⟨hzu, hz⟩
            rw [hx] at this; exact mem_insert_of_mem this
        · intro hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact hue'
          · rw [mem_singleton.mp hz']; exact hxe'
      have hwx : w v ≤ w x := by
        let M' := insert e (M.erase e')
        have hM'E : M' ⊆ E := insert_subset heE ((erase_subset _ _).trans hME)
        have hM'disj : ∀ a ∈ M', ∀ b ∈ M', a ≠ b → Disjoint a b := by
          intro a ha b hb hab
          rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · rw [he_eq]
            refine disjoint_left.mpr fun z hz1 hz2 => ?_
            rcases mem_insert.mp hz1 with rfl | hz1'
            · exact hv (mem_biUnion.mpr ⟨b, mem_of_mem_erase hb', hz2⟩)
            · rw [mem_singleton.mp hz1'] at hz2
              exact disjoint_left.mp (hMdisj e' he'M b (mem_of_mem_erase hb') (mem_erase.mp hb').1.symm) hue' hz2
          · rw [he_eq]
            refine disjoint_right.mpr fun z hz1 hz2 => ?_
            rcases mem_insert.mp hz1 with rfl | hz1'
            · exact hv (mem_biUnion.mpr ⟨a, mem_of_mem_erase ha', hz2⟩)
            · rw [mem_singleton.mp hz1'] at hz2
              exact disjoint_left.mp (hMdisj e' he'M a (mem_of_mem_erase ha') (mem_erase.mp ha').1.symm) hue' hz2
          · exact hMdisj a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
        have hle := hMmax M' hM'E hM'disj
        have hU_M : M.biUnion id = insert x (insert u ((M.erase e').biUnion id)) := by
          ext z; simp only [mem_biUnion, id_eq, mem_insert, mem_erase]
          constructor
          · rintro ⟨a, haM, hza⟩
            by_cases hae : a = e'
            · subst hae; rw [he'_eq] at hza
              rcases mem_insert.mp hza with rfl | hza'
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl (mem_singleton.mp hza')
            · exact Or.inr (Or.inr ⟨a, ⟨hae, haM⟩, hza⟩)
          · rintro (rfl | rfl | ⟨a, ⟨_, haM⟩, hza⟩)
            · exact ⟨e', he'M, hxe'⟩
            · exact ⟨e', he'M, hue'⟩
            · exact ⟨a, haM, hza⟩
        have hU_M' : M'.biUnion id = insert v (insert u ((M.erase e').biUnion id)) := by
          ext z; simp only [M', mem_biUnion, id_eq, mem_insert]
          constructor
          · rintro ⟨a, rfl | ha', hza⟩
            · rw [he_eq] at hza
              rcases mem_insert.mp hza with rfl | hza'
              · exact Or.inl rfl
              · exact Or.inr (Or.inl (mem_singleton.mp hza'))
            · exact Or.inr (Or.inr ⟨a, ha', hza⟩)
          · rintro (rfl | rfl | ⟨a, ha', hza⟩)
            · exact ⟨e, Or.inl rfl, he_eq ▸ mem_insert_self _ _⟩
            · exact ⟨e, Or.inl rfl, he_eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩
            · exact ⟨a, Or.inr ha', hza⟩
        have hu_ner : u ∉ (M.erase e').biUnion id := fun h => by
          obtain ⟨a, ha, hua⟩ := mem_biUnion.mp h
          exact disjoint_left.mp (hMdisj e' he'M a (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm) hue' hua
        have hx_ner : x ∉ (M.erase e').biUnion id := fun h => by
          obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp h
          exact disjoint_left.mp (hMdisj e' he'M a (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm) hxe' hxa
        have hv_ner : v ∉ (M.erase e').biUnion id := fun h => by
          obtain ⟨a, ha, hva⟩ := mem_biUnion.mp h
          exact hv (mem_biUnion.mpr ⟨a, mem_of_mem_erase ha, hva⟩)
        rw [hU_M, hU_M', sum_insert (not_or.mpr ⟨hxu, hx_ner⟩ |> mt mem_insert.mp), sum_insert hu_ner,
          sum_insert (not_or.mpr ⟨huv.symm, hv_ner⟩ |> mt mem_insert.mp), sum_insert hu_ner] at hle
        omega
      exact ⟨x, mem_filter.mpr ⟨mem_biUnion.mpr ⟨e', he'M, hxe'⟩, hwx⟩, e', he'M, hxe', hue', hxu⟩
    · exfalso
      let M' := insert e M
      have hM'E : M' ⊆ E := insert_subset heE hME
      have hM'disj : ∀ a ∈ M', ∀ b ∈ M', a ≠ b → Disjoint a b := by
        intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · rw [he_eq]
          refine disjoint_left.mpr fun z hz1 hz2 => ?_
          rcases mem_insert.mp hz1 with rfl | hz1'
          · exact hv (mem_biUnion.mpr ⟨b, hb', hz2⟩)
          · exact huM (mem_biUnion.mpr ⟨b, hb', mem_singleton.mp hz1' ▸ hz2⟩)
        · rw [he_eq]
          refine disjoint_right.mpr fun z hz1 hz2 => ?_
          rcases mem_insert.mp hz1 with rfl | hz1'
          · exact hv (mem_biUnion.mpr ⟨a, ha', hz2⟩)
          · exact huM (mem_biUnion.mpr ⟨a, ha', mem_singleton.mp hz1' ▸ hz2⟩)
        · exact hMdisj a ha' b hb' hab
      have hle := hMmax M' hM'E hM'disj
      have hU_M' : M'.biUnion id = insert v (insert u (M.biUnion id)) := by
        ext z; simp only [M', mem_biUnion, id_eq, mem_insert]
        constructor
        · rintro ⟨a, rfl | ha', hza⟩
          · rw [he_eq] at hza
            rcases mem_insert.mp hza with rfl | hza'
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (mem_singleton.mp hza'))
          · exact Or.inr (Or.inr ⟨a, ha', hza⟩)
        · rintro (rfl | rfl | ⟨a, ha', hza⟩)
          · exact ⟨e, Or.inl rfl, he_eq ▸ mem_insert_self _ _⟩
          · exact ⟨e, Or.inl rfl, he_eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩
          · exact ⟨a, Or.inr ha', hza⟩
      rw [hU_M', sum_insert (not_or.mpr ⟨huv.symm, hv⟩ |> mt mem_insert.mp), sum_insert huM] at hle
      omega
  refine card_le_card_of_injOn
    (fun e => if h : e ∈ E.filter (fun e => v ∈ e) then (hmate e h).choose else v)
    (fun e he => by
      have he' : e ∈ E.filter (fun e => v ∈ e) := mem_coe.mp he
      dsimp only; rw [dif_pos he']; exact mem_coe.mpr (hmate e he').choose_spec.1)
    (fun e1 h1 e2 h2 heq => by
      have h1' : e1 ∈ E.filter (fun e => v ∈ e) := mem_coe.mp h1
      have h2' : e2 ∈ E.filter (fun e => v ∈ e) := mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      obtain ⟨_, e1', he1'M, hx1e1', hu1e1', hxu1⟩ := (hmate e1 h1').choose_spec
      obtain ⟨_, e2', he2'M, hx2e2', hu2e2', hxu2⟩ := (hmate e2 h2').choose_spec
      have he1'_eq_e2' : e1' = e2' := by
        by_contra hne
        exact disjoint_left.mp (hMdisj e1' he1'M e2' he2'M hne) hx1e1' (heq ▸ hx2e2')
      have hu1_eq_u2 : (hother e1 h1').choose = (hother e2 h2').choose := by
        subst he1'_eq_e2'
        have h1c : (e1'.erase (hmate e1 h1').choose).card = 1 := by
          rw [card_erase_of_mem hx1e1', hE2 e1' (hME he1'M)]
        have hu1_er : (hother e1 h1').choose ∈ e1'.erase (hmate e1 h1').choose :=
          mem_erase.mpr ⟨hxu1.symm, hu1e1'⟩
        have hu2_er : (hother e2 h2').choose ∈ e1'.erase (hmate e1 h1').choose :=
          mem_erase.mpr ⟨by rw [heq]; exact hxu2.symm, hu2e2'⟩
        exact card_le_one.mp (le_of_eq h1c) _ hu1_er _ hu2_er
      rw [(hother e1 h1').choose_spec.2, (hother e2 h2').choose_spec.2, hu1_eq_u2])

private lemma convexity_arith
    (h act_c hs pstar n3 n2 n1 n0 sh sa raw d0 d1 d2 : ℕ)
    (hh : h ≤ 12)
    (hcard_sp : h + act_c = 12)
    (hsum_sp : sh + sa = 34)
    (hhs1 : h ≤ hs + 2) (hhs2 : hs ≤ 10) (hhs3 : hs ≤ h)
    (hsh_eq : sh = hs + (3 * n3 + 2 * n2 + n1))
    (hpairs : pstar + (3 * n3 + n2) ≤ h.choose 2)
    (hpstar : hs ≤ 5 + pstar)
    (hsum_n : n3 + n2 + n1 + n0 = 8)
    (hsh_ub : sh ≤ 5 * h) (hsh_lb : 3 * h ≤ sh)
    (hn3 : h < 3 → n3 = 0) (hn2 : h < 2 → n2 = 0) (hn1 : h = 0 → n1 = 0)
    (hraw : raw + 2 * sa = 6 * act_c)
    (hact_c : act_c = d0 + d1 + d2)
    (hact_d3 : sa = d1 + 2 * d2)
    (hd0 : d0 ≤ 2) :
    d0 + d1 ≤ 4 ∧
    (raw ≤ 18 ∨ (h = 8 ∧ d0 = 2 ∧ d1 = 2 ∧ d2 = 0 ∧ raw = 20)) := by
  interval_cases h
  · have := hn3 (by omega); have := hn2 (by omega); have := hn1 rfl; simp only [Nat.choose] at hpairs; omega
  · have := hn3 (by omega); have := hn2 (by omega); simp only [Nat.choose] at hpairs; omega
  · have := hn3 (by omega); simp only [Nat.choose] at hpairs; omega
  · simp only [Nat.choose] at hpairs; omega
  · simp only [Nat.choose] at hpairs; omega
  · simp only [Nat.choose] at hpairs; omega
  · simp only [Nat.choose] at hpairs; omega
  · simp only [Nat.choose] at hpairs; omega
  · simp only [Nat.choose] at hpairs; omega
  · simp only [Nat.choose] at hpairs; omega
  · simp only [Nat.choose] at hpairs; omega
  · simp only [Nat.choose] at hpairs; omega
  · simp only [Nat.choose] at hpairs; omega

set_option maxHeartbeats 400000 in
/-- Convexity double-counting bound for any `|L3| = 13, Δ_3 = 5` linear space:
    1. `|D0 ∪ D1| ≤ 4` unconditionally.
    2. `∑ v ∈ act, (6 - 2 * d3 v) ≤ 18`, OR (`|H| = 8` and `|D0| = 2`, `|D1| = 2`, `|D2| = 0`, `∑ = 20`). -/
lemma convexity_d01_and_need_bound (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hL13 : L3.card = 13)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) :
    let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
    let act : Finset (Fin 13) := univ.filter fun v => d3 v ≤ 2
    let H : Finset (Fin 13) := (univ.erase v0).filter fun v => 3 ≤ d3 v
    (univ.filter fun v => d3 v ≤ 1).card ≤ 4 ∧
    ((∑ v ∈ act, (6 - 2 * d3 v)) ≤ 18 ∨
      (H.card = 8 ∧ (univ.filter fun v => d3 v = 0).card = 2 ∧
        (univ.filter fun v => d3 v = 1).card = 2 ∧
        (univ.filter fun v => d3 v = 2).card = 0 ∧
        (∑ v ∈ act, (6 - 2 * d3 v)) = 20)) := by
  intro d3 act H
  let T : Finset (Finset (Fin 13)) := L3.filter fun b => v0 ∉ b
  have hdv0 : d3 v0 = 5 := by
    change (L3.filter fun b => v0 ∈ b).card = 5
    rw [hStar_eq, card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin]
  have hT8 : T.card = 8 := by
    have hsp := card_filter_add_card_filter_not (s := L3) (p := fun b => v0 ∈ b)
    change d3 v0 + T.card = L3.card at hsp; omega
  have hsum_all : ∑ v : Fin 13, d3 v = 39 := by
    have h1 : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
      simp only [d3, card_eq_sum_ones]
      trans ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0
      · refine sum_congr rfl fun v _ => ?_; rw [sum_filter]
      · rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [h1, sum_congr rfl fun b hb => hcard3 b hb, sum_const, smul_eq_mul, hL13]
  have hsum_no0 : ∑ v ∈ univ.erase v0, d3 v = 34 := by
    have hsp := add_sum_erase (univ : Finset (Fin 13)) d3 (mem_univ v0)
    rw [hsum_all, hdv0] at hsp; omega
  have hact_sub : act ⊆ univ.erase v0 := fun v hv =>
    mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hv).2; rw [h, hdv0] at this; omega, mem_univ v⟩
  have hact_eq : act = (univ.erase v0).filter fun v => ¬ (3 ≤ d3 v) := by
    ext v; simp only [act, mem_filter, mem_univ, true_and, mem_erase, not_le]
    exact ⟨fun h => ⟨⟨fun hv0 => by rw [hv0, hdv0] at h; omega, trivial⟩, by omega⟩, fun h => by omega⟩
  have hcard_sp : H.card + act.card = 12 := by
    have hsp := card_filter_add_card_filter_not (s := univ.erase v0) (p := fun v => 3 ≤ d3 v)
    rw [← hact_eq, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin] at hsp; exact hsp
  have hsum_sp : (∑ v ∈ H, d3 v) + (∑ v ∈ act, d3 v) = 34 := by
    have hsp := sum_filter_add_sum_filter_not (univ.erase v0) (fun v => 3 ≤ d3 v) d3
    rw [← hact_eq, hsum_no0] at hsp; exact hsp
  let Vstar : Finset (Fin 13) := univ.biUnion fun c : Fin 5 => (sOf c).erase v0
  have hpw_star : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint (fun c => (sOf c).erase v0) :=
    fun c1 _ c2 _ hne => disjoint_left.mpr fun x h1 h2 => by
      have hsub : ({v0, x} : Finset (Fin 13)) ⊆ sOf c1 ∩ sOf c2 :=
        insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
      have := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => hne (hsOf_inj h)))
      rw [card_pair (mem_erase.mp h1).1.symm] at this; omega
  have hVstar_card : Vstar.card = 10 := by
    rw [card_biUnion hpw_star]
    calc _ = ∑ _c : Fin 5, 2 := sum_congr rfl fun c _ => by rw [card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)]
      _ = 10 := by simp
  have hVstar_sub : Vstar ⊆ univ.erase v0 := fun v hv => by
    obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hv
    exact mem_erase.mpr ⟨(mem_erase.mp hvc).1, mem_univ v⟩
  have hVstar_d1 : ∀ v ∈ Vstar, 1 ≤ d3 v := fun v hv => by
    obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hv
    exact card_pos.mpr ⟨sOf c, mem_filter.mpr ⟨hsOf_mem c, (mem_erase.mp hvc).2⟩⟩
  let Hs : Finset (Fin 13) := H ∩ Vstar
  have hHs_bounds : H.card ≤ Hs.card + 2 ∧ Hs.card ≤ 10 ∧ Hs.card ≤ H.card := by
    have h1 : (H \ Vstar).card ≤ ((univ.erase v0) \ Vstar).card :=
      card_le_card (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl)
    have h2 : ((univ.erase v0) \ Vstar).card = 2 := by
      rw [card_sdiff_of_subset hVstar_sub, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin, hVstar_card]
    have h3 := card_sdiff_add_card_inter H Vstar
    change (H \ Vstar).card + Hs.card = H.card at h3
    exact ⟨by omega, (card_le_card inter_subset_right).trans (by rw [hVstar_card]), card_le_card inter_subset_left⟩
  have hsum_act_lb : 10 - Hs.card ≤ ∑ v ∈ act, d3 v := by
    have hsub : Vstar \ H ⊆ act := fun v hv => by
      have hvV := (mem_sdiff.mp hv).1; have hvnH := (mem_sdiff.mp hv).2
      rw [hact_eq]; exact mem_filter.mpr ⟨hVstar_sub hvV, fun h3 => hvnH (mem_filter.mpr ⟨hVstar_sub hvV, h3⟩)⟩
    have h1 : (Vstar \ H).card ≤ ∑ v ∈ Vstar \ H, d3 v := by
      calc (Vstar \ H).card = ∑ _v ∈ Vstar \ H, 1 := by simp
        _ ≤ ∑ v ∈ Vstar \ H, d3 v := sum_le_sum fun v hv => hVstar_d1 v (mem_sdiff.mp hv).1
    have h2 : ∑ v ∈ Vstar \ H, d3 v ≤ ∑ v ∈ act, d3 v := sum_le_sum_of_subset hsub
    have h3 := card_sdiff_add_card_inter Vstar H
    rw [hVstar_card, inter_comm] at h3; change (Vstar \ H).card + Hs.card = 10 at h3
    omega
  have hHs_bi : Hs = (univ : Finset (Fin 5)).biUnion fun c => (sOf c).erase v0 ∩ H := by
    ext v; simp only [Hs, Vstar, mem_inter, mem_biUnion, mem_univ, true_and, mem_erase]
    exact ⟨fun ⟨hvH, c, hvc⟩ => ⟨c, hvc, hvH⟩, fun ⟨c, hvc, hvH⟩ => ⟨hvH, c, hvc⟩⟩
  -- Express ∑ v ∈ H, d3 v = Hs.card + ∑ t ∈ T, (t ∩ H).card!
  have hSH_eq : ∑ v ∈ H, d3 v = Hs.card + ∑ t ∈ T, (t ∩ H).card := by
    have h1 : ∑ v ∈ H, d3 v = ∑ b ∈ L3, (b ∩ H).card := by
      simp only [d3, card_eq_sum_ones]
      trans ∑ v ∈ H, ∑ b ∈ L3, if v ∈ b then 1 else 0
      · refine sum_congr rfl fun v _ => ?_; rw [sum_filter]
      · rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_filter]; congr 1; ext v; simp [mem_inter, and_comm]
    rw [h1]
    have hL3_sp := sum_filter_add_sum_filter_not L3 (fun b => v0 ∈ b) (fun b => (b ∩ H).card)
    rw [hStar_eq, sum_image (fun a _ b _ h => hsOf_inj h)] at hL3_sp
    have hstar_sum : ∑ c : Fin 5, (sOf c ∩ H).card = Hs.card := by
      rw [hHs_bi, card_biUnion (fun c1 hc1 c2 hc2 hne =>
        (hpw_star hc1 hc2 hne).mono inter_subset_left inter_subset_left)]
      refine sum_congr rfl fun c _ => congrArg card ?_
      ext v; simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨hvs, hvH⟩ => ⟨⟨(mem_erase.mp (mem_filter.mp hvH).1).1, hvs⟩, hvH⟩,
             fun ⟨⟨_, hvs⟩, hvH⟩ => ⟨hvs, hvH⟩⟩
    rw [hstar_sum] at hL3_sp
    exact hL3_sp.symm
  -- Pair counting inside H: (∑ c : Fin 5, ((sOf c).erase v0 ∩ H).card.choose 2) + (∑ t ∈ T, (t ∩ H).card.choose 2) ≤ H.card.choose 2!
  have hpairs : (∑ c : Fin 5, ((sOf c).erase v0 ∩ H).card.choose 2) +
      (∑ t ∈ T, (t ∩ H).card.choose 2) ≤ H.card.choose 2 := by
    have hL3_p : ∑ b ∈ L3, (b ∩ H).card.choose 2 ≤ H.card.choose 2 := by
      have hpw : (↑L3 : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => (b ∩ H).powersetCard 2) := by
        intro a ha b hb hab
        exact disjoint_left.mpr fun p hp1 hp2 => by
          have hpa := (mem_powersetCard.mp hp1).1; have hp2c := (mem_powersetCard.mp hp1).2
          have hpb := (mem_powersetCard.mp hp2).1
          have hsub : p ⊆ a ∩ b := fun x hx => mem_inter.mpr ⟨(mem_inter.mp (hpa hx)).1, (mem_inter.mp (hpb hx)).1⟩
          have := (card_le_card hsub).trans (hlin a ha b hb hab)
          omega
      have hsub : L3.biUnion (fun b => (b ∩ H).powersetCard 2) ⊆ H.powersetCard 2 := by
        intro p hp
        obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
        exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hpb).1.trans inter_subset_right, (mem_powersetCard.mp hpb).2⟩
      have hle := card_le_card hsub
      rw [card_biUnion hpw, card_powersetCard] at hle
      simpa [card_powersetCard] using hle
    have hsp := sum_filter_add_sum_filter_not L3 (fun b => v0 ∈ b) (fun b => (b ∩ H).card.choose 2)
    rw [hStar_eq, sum_image (fun a _ b _ h => hsOf_inj h)] at hsp
    have hcongr : ∑ c : Fin 5, ((sOf c).erase v0 ∩ H).card.choose 2 = ∑ c : Fin 5, (sOf c ∩ H).card.choose 2 := by
      refine sum_congr rfl fun c _ => congrArg (·.choose 2) (congrArg card ?_)
      ext v; simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨(mem_erase.mp (mem_filter.mp h2).1).1, h1⟩, h2⟩⟩
    rw [← hcongr] at hsp
    exact hsp.le.trans hL3_p
  have hpstar_lb : Hs.card ≤ 5 + ∑ c : Fin 5, ((sOf c).erase v0 ∩ H).card.choose 2 := by
    have hhs : Hs.card = ∑ c : Fin 5, ((sOf c).erase v0 ∩ H).card := by
      rw [hHs_bi, card_biUnion (fun c1 hc1 c2 hc2 hne =>
        (hpw_star hc1 hc2 hne).mono inter_subset_left inter_subset_left)]
    rw [hhs]
    have h1 : ∑ c : Fin 5, ((sOf c).erase v0 ∩ H).card ≤
        ∑ c : Fin 5, (1 + ((sOf c).erase v0 ∩ H).card.choose 2) := by
      refine sum_le_sum fun c _ => ?_
      have hle2 : ((sOf c).erase v0 ∩ H).card ≤ 2 :=
        (card_le_card inter_subset_left).trans (by rw [card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)])
      interval_cases ((sOf c).erase v0 ∩ H).card <;> decide
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin] at h1
    simpa using h1
  -- Decompose T by k = (t ∩ H).card ∈ {0,1,2,3}
  let n3 := (T.filter fun t => (t ∩ H).card = 3).card
  let n2 := (T.filter fun t => (t ∩ H).card = 2).card
  let n1 := (T.filter fun t => (t ∩ H).card = 1).card
  let n0 := (T.filter fun t => (t ∩ H).card = 0).card
  have hT_k_le : ∀ t ∈ T, (t ∩ H).card ≤ 3 ∧ (t ∩ H).card ≤ H.card := fun t ht =>
    ⟨(card_le_card inter_subset_left).trans (le_of_eq (hcard3 t (mem_filter.mp ht).1)),
     card_le_card inter_subset_right⟩
  have hsum_n : n3 + n2 + n1 + n0 = 8 := by
    have h1 : ∑ t ∈ T, 1 = 8 := by simp [hT8]
    have h2 : ∑ t ∈ T, (1 : ℕ) = ∑ t ∈ T, ((if (t ∩ H).card = 3 then 1 else 0) +
        (if (t ∩ H).card = 2 then 1 else 0) + (if (t ∩ H).card = 1 then 1 else 0) +
        (if (t ∩ H).card = 0 then 1 else 0)) := by
      refine sum_congr rfl fun t ht => ?_
      have hk := (hT_k_le t ht).1
      interval_cases (t ∩ H).card <;> rfl
    simp only [sum_add_distrib, sum_boole, Nat.cast_id] at h2
    rw [h1] at h2
    change 8 = n3 + n2 + n1 + n0 at h2; omega
  have hsum_b : ∑ t ∈ T, (t ∩ H).card = 3 * n3 + 2 * n2 + n1 := by
    have h2 : ∑ t ∈ T, (t ∩ H).card = ∑ t ∈ T, ((if (t ∩ H).card = 3 then 3 else 0) +
        (if (t ∩ H).card = 2 then 2 else 0) + (if (t ∩ H).card = 1 then 1 else 0)) := by
      refine sum_congr rfl fun t ht => ?_
      have hk := (hT_k_le t ht).1
      interval_cases (t ∩ H).card <;> rfl
    rw [h2, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    change n3 * 3 + n2 * 2 + n1 * 1 = 3 * n3 + 2 * n2 + n1; ring
  have hsum_c2 : ∑ t ∈ T, (t ∩ H).card.choose 2 = 3 * n3 + n2 := by
    have h2 : ∑ t ∈ T, (t ∩ H).card.choose 2 = ∑ t ∈ T, ((if (t ∩ H).card = 3 then 3 else 0) +
        (if (t ∩ H).card = 2 then 1 else 0)) := by
      refine sum_congr rfl fun t ht => ?_
      have hk := (hT_k_le t ht).1
      interval_cases (t ∩ H).card <;> decide
    rw [h2, sum_add_distrib]
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    change n3 * 3 + n2 * 1 = 3 * n3 + n2; ring
  have hSH_ub5 : ∑ v ∈ H, d3 v ≤ 5 * H.card := by
    calc ∑ v ∈ H, d3 v ≤ ∑ _v ∈ H, 5 := sum_le_sum fun v _ => hd5 v
      _ = 5 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hSH_lb3 : 3 * H.card ≤ ∑ v ∈ H, d3 v := by
    calc 3 * H.card = ∑ _v ∈ H, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ H, d3 v := sum_le_sum fun v hv => (mem_filter.mp hv).2
  have hn3_0 : H.card < 3 → n3 = 0 := fun hlt => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro t ht; have := (hT_k_le t (mem_filter.mp ht).1).2; have := (mem_filter.mp ht).2; omega
  have hn2_0 : H.card < 2 → n2 = 0 := fun hlt => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro t ht; have := (hT_k_le t (mem_filter.mp ht).1).2; have := (mem_filter.mp ht).2; omega
  have hn1_0 : H.card = 0 → n1 = 0 := fun h0 => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro t ht; have := (hT_k_le t (mem_filter.mp ht).1).2; have := (mem_filter.mp ht).2; omega
  -- Compute ∑ v ∈ act, (6 - 2 * d3 v) = 6 * act.card - 2 * ∑ v ∈ act, d3 v
  have hraw_eq : (∑ v ∈ act, (6 - 2 * d3 v)) + 2 * (∑ v ∈ act, d3 v) = 6 * act.card := by
    have h1 : ∑ v ∈ act, ((6 - 2 * d3 v) + 2 * d3 v) = ∑ _v ∈ act, 6 :=
      sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2; omega
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h1
    omega
  -- Decompose act into D0, D1, D2
  let D0 := univ.filter fun v => d3 v = 0
  let D1 := univ.filter fun v => d3 v = 1
  let D2 := univ.filter fun v => d3 v = 2
  have hD01_eq : (univ.filter fun v => d3 v ≤ 1) = D0 ∪ D1 := by
    ext v; simp only [D0, D1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hD01_disj : Disjoint D0 D1 := disjoint_left.mpr fun v h0 h1 => by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hact_part : act = D0 ∪ D1 ∪ D2 := by
    ext v; simp only [act, D0, D1, D2, mem_filter, mem_union, mem_univ, true_and]; omega
  have hD01_D2_disj : Disjoint (D0 ∪ D1) D2 := disjoint_left.mpr fun v h01 h2 => by
    have := (mem_filter.mp h2).2
    rcases mem_union.mp h01 with h0 | h1
    · have := (mem_filter.mp h0).2; omega
    · have := (mem_filter.mp h1).2; omega
  have hact_c : act.card = D0.card + D1.card + D2.card := by
    rw [hact_part, card_union_of_disjoint hD01_D2_disj, card_union_of_disjoint hD01_disj]
  have hact_d3 : ∑ v ∈ act, d3 v = D1.card + 2 * D2.card := by
    rw [hact_part, sum_union hD01_D2_disj, sum_union hD01_disj]
    have s0 : ∑ v ∈ D0, d3 v = 0 := sum_eq_zero fun v hv => (mem_filter.mp hv).2
    have s1 : ∑ v ∈ D1, d3 v = D1.card := by
      calc ∑ v ∈ D1, d3 v = ∑ _v ∈ D1, 1 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = D1.card := by simp
    have s2 : ∑ v ∈ D2, d3 v = 2 * D2.card := by
      calc ∑ v ∈ D2, d3 v = ∑ _v ∈ D2, 2 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = 2 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hD0_le2 : D0.card ≤ 2 := by
    have hsub : D0 ⊆ (univ.erase v0) \ Vstar := fun v hv => by
      have hd0 := (mem_filter.mp hv).2
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => by rw [h, hdv0] at hd0; omega, mem_univ v⟩,
        fun hvV => by have := hVstar_d1 v hvV; omega⟩
    have h2 : ((univ.erase v0) \ Vstar).card = 2 := by
      rw [card_sdiff_of_subset hVstar_sub, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin, hVstar_card]
    exact (card_le_card hsub).trans (le_of_eq h2)
  have hH_le12 : H.card ≤ 12 := by omega
  have hkey := convexity_arith H.card act.card Hs.card
    (∑ c : Fin 5, ((sOf c).erase v0 ∩ H).card.choose 2) n3 n2 n1 n0
    (∑ v ∈ H, d3 v) (∑ v ∈ act, d3 v) (∑ v ∈ act, (6 - 2 * d3 v)) D0.card D1.card D2.card
    hH_le12 hcard_sp hsum_sp hHs_bounds.1 hHs_bounds.2.1 hHs_bounds.2.2
    (by rw [hSH_eq, hsum_b]) (by rw [← hsum_c2]; exact hpairs) hpstar_lb hsum_n
    hSH_ub5 hSH_lb3 hn3_0 hn2_0 hn1_0 hraw_eq hact_c hact_d3 hD0_le2
  refine ⟨?_, hkey.2⟩
  rw [hD01_eq, card_union_of_disjoint hD01_disj]; omega


set_option maxHeartbeats 400000 in
/-- Upgrade of `matching_cover_ge_min_deg_weighted` for a 3-vertex high-weight set `U`:
    if `M ⊆ E` maximizes `∑ x ∈ M.biUnion id, w x`, `U = {x | W0 ≤ w x}` has `|U| = 3`,
    every `x ∈ U` has `deg_E(x) ≥ 2`, and at least one `u ∈ U` has `deg_E(u) ≥ 3`,
    then `U ⊆ M.biUnion id`. -/
lemma matching_cover_3_with_deg3
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (wt : Fin 13 → ℕ) (W0 : ℕ) (hW0 : 1 ≤ W0)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, wt x ≤ ∑ x ∈ M.biUnion id, wt x)
    (U : Finset (Fin 13)) (hU_def : U = univ.filter fun x => W0 ≤ wt x)
    (hU3 : U.card = 3)
    (hdeg2 : ∀ x ∈ U, 2 ≤ (E.filter fun e => x ∈ e).card)
    (hdeg3 : ∃ u ∈ U, 3 ≤ (E.filter fun e => u ∈ e).card) :
    U ⊆ M.biUnion id := by
  intro v hvU
  by_contra hvM
  have hvU' : v ∈ univ.filter fun x => W0 ≤ wt x := hU_def ▸ hvU
  have hwv : W0 ≤ wt v := (mem_filter.mp hvU').2
  have h1wv : 1 ≤ wt v := hW0.trans hwv
  -- Helper: any vertex y ∈ M.biUnion id has a unique M-edge e ∈ M and partner p ≠ y with e = {y, p}
  have hpartner : ∀ y ∈ M.biUnion id, ∃ e ∈ M, ∃ p : Fin 13, p ≠ y ∧ e = {y, p} := by
    intro y hy
    obtain ⟨e, heM, hye⟩ := mem_biUnion.mp hy
    change y ∈ e at hye
    have he2 := hE2 e (hME heM)
    obtain ⟨p, hp⟩ := card_pos.mp (by rw [card_erase_of_mem hye, he2]; omega : 0 < (e.erase y).card)
    have hpy : p ≠ y := (mem_erase.mp hp).1
    have hpe : p ∈ e := (mem_erase.mp hp).2
    have he_eq : e = {y, p} := (eq_of_subset_of_card_le
      (insert_subset hye (singleton_subset_iff.mpr hpe)) (by rw [he2, card_pair hpy.symm])).symm
    exact ⟨e, heM, p, hpy, he_eq⟩
  -- Helper: every E-edge e at v has e = {v, y} with y ∈ V(M) and its M-partner p in U.erase v!
  have hv_edge_prop : ∀ e ∈ E, v ∈ e →
      ∃ y : Fin 13, ∃ eM ∈ M, ∃ p ∈ U.erase v,
        y ≠ v ∧ p ≠ y ∧ e = {v, y} ∧ eM = {y, p} := by
    intro e heE hve
    have he2 := hE2 e heE
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hve, he2]; omega : 0 < (e.erase v).card)
    have hyv : y ≠ v := (mem_erase.mp hy).1
    have hye : y ∈ e := (mem_erase.mp hy).2
    have he_eq : e = {v, y} := (eq_of_subset_of_card_le
      (insert_subset hve (singleton_subset_iff.mpr hye)) (by rw [he2, card_pair hyv.symm])).symm
    have hyM : y ∈ M.biUnion id := by
      by_contra hynM
      have hdisj : ∀ e' ∈ M, Disjoint e' e := fun e' he' => disjoint_left.mpr fun z hze' hze => by
        rw [he_eq] at hze; rcases mem_insert.mp hze with rfl | hzy
        · exact hvM (mem_biUnion.mpr ⟨e', he', hze'⟩)
        · exact hynM (mem_biUnion.mpr ⟨e', he', mem_singleton.mp hzy ▸ hze'⟩)
      have hM' := hMmax (insert e M) (insert_subset heE hME) (by
        intro e1 h1 e2 h2 hne
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact (hdisj e2 h2').symm
        · exact hdisj e1 h1'
        · exact hMm e1 h1' e2 h2' hne)
      have hbi : (insert e M).biUnion id = insert v (insert y (M.biUnion id)) := by
        rw [biUnion_insert, he_eq]; ext z; simp [or_assoc]
      rw [hbi, sum_insert (by simp [hyv.symm, hvM]), sum_insert hynM] at hM'
      omega
    obtain ⟨eM, heMM, p, hpy, heM_eq⟩ := hpartner y hyM
    have hpv : p ≠ v := fun h => hvM (mem_biUnion.mpr ⟨eM, heMM, heM_eq.symm ▸ (h ▸ mem_insert_of_mem (mem_singleton_self p))⟩)
    have hwp : wt v ≤ wt p := by
      let M' := insert e (M.erase eM)
      have hM'E : M' ⊆ E := insert_subset heE ((erase_subset _ _).trans hME)
      have hdisj : ∀ e' ∈ M.erase eM, Disjoint e' e := fun e' he' => disjoint_left.mpr fun z hze' hze => by
        rw [he_eq] at hze; rcases mem_insert.mp hze with rfl | hzy
        · exact hvM (mem_biUnion.mpr ⟨e', (mem_erase.mp he').2, hze'⟩)
        · rw [mem_singleton.mp hzy] at hze'
          exact disjoint_left.mp (hMm e' (mem_erase.mp he').2 eM heMM (mem_erase.mp he').1) hze'
            (heM_eq.symm ▸ mem_insert_self y {p})
      have hM'm : ∀ e1 ∈ M', ∀ e2 ∈ M', e1 ≠ e2 → Disjoint e1 e2 := by
        intro e1 h1 e2 h2 hne
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact (hdisj e2 h2').symm
        · exact hdisj e1 h1'
        · exact hMm e1 (mem_erase.mp h1').2 e2 (mem_erase.mp h2').2 hne
      have hle := hMmax M' hM'E hM'm
      have hp_in : p ∈ M.biUnion id := mem_biUnion.mpr ⟨eM, heMM, heM_eq.symm ▸ mem_insert_of_mem (mem_singleton_self p)⟩
      have hbi' : M'.biUnion id = insert v ((M.biUnion id).erase p) := by
        ext z; simp only [M', mem_biUnion, mem_insert, mem_erase, id_eq]
        constructor
        · rintro ⟨e', rfl | ⟨hne, he'M⟩, hze'⟩
          · rw [he_eq] at hze'; rcases mem_insert.mp hze' with rfl | hzy
            · exact Or.inl rfl
            · rw [mem_singleton.mp hzy]; exact Or.inr ⟨hpy.symm, mem_biUnion.mp hyM⟩
          · refine Or.inr ⟨fun hzp => ?_, ⟨e', he'M, hze'⟩⟩
            subst hzp
            exact disjoint_left.mp (hMm e' he'M eM heMM hne) hze' (heM_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z))
        · rintro (rfl | ⟨hzp, e', he'M, hze'⟩)
          · exact ⟨e, Or.inl rfl, hve⟩
          · by_cases he' : e' = eM
            · subst he'; rw [heM_eq] at hze'
              rcases mem_insert.mp hze' with rfl | hzp'
              · exact ⟨e, Or.inl rfl, hye⟩
              · exact absurd (mem_singleton.mp hzp') hzp
            · exact ⟨e', Or.inr ⟨he', he'M⟩, hze'⟩
      have hvn_er : v ∉ (M.biUnion id).erase p := fun h => hvM (mem_of_mem_erase h)
      rw [hbi', sum_insert hvn_er] at hle
      have hsp := add_sum_erase (M.biUnion id) wt hp_in
      omega
    have hpU : p ∈ U.erase v := mem_erase.mpr ⟨hpv, hU_def.symm ▸ mem_filter.mpr ⟨mem_univ _, hwv.trans hwp⟩⟩
    exact ⟨y, eM, heMM, p, hpU, hyv, hpy, he_eq, heM_eq⟩
  have hEv_ge2 := hdeg2 v hvU
  obtain ⟨e1, he1, e2, he2, he12⟩ := one_lt_card.mp (by omega : 1 < (E.filter fun e => v ∈ e).card)
  obtain ⟨y1, eM1, heM1M, p1, hp1U, hy1v, hp1y1, he1_eq, heM1_eq⟩ :=
    hv_edge_prop e1 (mem_filter.mp he1).1 (mem_filter.mp he1).2
  obtain ⟨y2, eM2, heM2M, p2, hp2U, hy2v, hp2y2, he2_eq, heM2_eq⟩ :=
    hv_edge_prop e2 (mem_filter.mp he2).1 (mem_filter.mp he2).2
  have hy12 : y1 ≠ y2 := fun h => he12 (by rw [he1_eq, he2_eq, h])
  have hp12 : p1 ≠ p2 := fun h => by
    have heM_eq : eM1 = eM2 := by
      by_contra hne
      have hp1_eM1 : p1 ∈ eM1 := heM1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self p1)
      have hp1_eM2 : p1 ∈ eM2 := by rw [h, heM2_eq]; exact mem_insert_of_mem (mem_singleton_self p2)
      exact disjoint_left.mp (hMm eM1 heM1M eM2 heM2M hne) hp1_eM1 hp1_eM2
    have hy1_in : y1 ∈ ({y2, p2} : Finset (Fin 13)) := heM2_eq ▸ heM_eq ▸ (heM1_eq.symm ▸ mem_insert_self y1 {p1})
    rcases mem_insert.mp hy1_in with h1 | h1
    · exact hy12 h1
    · exact hp1y1 (h.trans (mem_singleton.mp h1).symm)
  have hUe_eq : U.erase v = {p1, p2} := (eq_of_subset_of_card_le
    (insert_subset hp1U (singleton_subset_iff.mpr hp2U))
    (by rw [card_pair hp12, card_erase_of_mem hvU, hU3])).symm
  have hU_eq : U = {v, p1, p2} := by rw [← insert_erase hvU, hUe_eq]
  have hdegv2 : (E.filter fun e => v ∈ e).card ≤ 2 := by
    have hcov := matching_cover_ge_min_deg_weighted E hE2 wt M hME hMm hMmax v hvM h1wv
    have hsubU : (M.biUnion id).filter (fun x => wt v ≤ wt x) ⊆ U.erase v := fun x hx =>
      mem_erase.mpr ⟨fun h => hvM (h ▸ (mem_filter.mp hx).1),
        hU_def.symm ▸ mem_filter.mpr ⟨mem_univ _, hwv.trans (mem_filter.mp hx).2⟩⟩
    exact hcov.trans ((card_le_card hsubU).trans (by rw [card_erase_of_mem hvU, hU3]))
  obtain ⟨u, huU, hdegu3⟩ := hdeg3
  have huv : u ≠ v := fun h => by rw [h] at hdegu3; omega
  -- Helper: given (pa, ya, eMa, ea) and (pb, yb) with {pa, pb} = U.erase v, derive False from deg(pa) ≥ 3!
  have hkill : ∀ (pa ya pb yb : Fin 13) (eMa ea : Finset (Fin 13)),
      pa ≠ pb → pa ≠ v → pb ≠ v → ya ≠ v → pa ≠ ya → ya ≠ yb →
      eMa ∈ M → eMa = {ya, pa} →
      ea ∈ E → ea = {v, ya} →
      (∃ eMb ∈ M, eMb = {yb, pb}) →
      U = {v, pa, pb} →
      3 ≤ (E.filter fun e => pa ∈ e).card → False := by
    intro pa ya pb yb eMa ea hpab hpav hpbv hyav hpay hyab heMaM heMa_eq heaE hea_eq ⟨eMb, heMbM, heMb_eq⟩ hUeq hdegpa
    -- Core swap helper: given eW = {pa, w} ∈ E with w ∉ {v, pa, ya, yb}, derive False!
    have hswap : ∀ (eW : Finset (Fin 13)) (w : Fin 13),
        eW ∈ E → eW = {pa, w} → w ≠ v → w ≠ pa → w ≠ ya → w ≠ yb → False := by
      intro eW w heWE heW_eq hwv_ne hwpa hwya hwyb
      have heW_disj_ea : Disjoint eW ea := disjoint_left.mpr fun x h1 h2 => by
        rw [heW_eq] at h1; rw [hea_eq] at h2
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact hpav rfl
        · exact hpay (mem_singleton.mp h2')
        · exact hwv_ne (mem_singleton.mp h1').symm
        · exact hwya ((mem_singleton.mp h1').symm.trans (mem_singleton.mp h2'))
      by_cases hwM : w ∈ M.biUnion id
      · obtain ⟨eMw, heMwM, z, hzw, heMw_eq⟩ := hpartner w hwM
        have heMw_ne : eMw ≠ eMa := fun h => by
          have : w ∈ ({ya, pa} : Finset (Fin 13)) := by rw [← heMa_eq, ← h, heMw_eq]; exact mem_insert_self w {z}
          rcases mem_insert.mp this with h1 | h1
          · exact hwya h1
          · exact hwpa (mem_singleton.mp h1)
        have hzU : z ∉ U := fun h => by
          rw [hUeq] at h
          rcases mem_insert.mp h with rfl | h
          · exact hvM (mem_biUnion.mpr ⟨eMw, heMwM, heMw_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z)⟩)
          · rcases mem_insert.mp h with rfl | h
            · exact disjoint_left.mp (hMm eMw heMwM eMa heMaM heMw_ne)
                (heMw_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z)) (heMa_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z))
            · have hzpb : z = pb := mem_singleton.mp h
              have heMwb : eMw = eMb := by
                by_contra hne
                exact disjoint_left.mp (hMm eMw heMwM eMb heMbM hne)
                  (by rw [heMw_eq, hzpb]; exact mem_insert_of_mem (mem_singleton_self pb))
                  (by rw [heMb_eq]; exact mem_insert_of_mem (mem_singleton_self pb))
              have : w ∈ ({yb, pb} : Finset (Fin 13)) := by rw [← heMb_eq, ← heMwb, heMw_eq]; exact mem_insert_self w {z}
              rcases mem_insert.mp this with h1 | h1
              · exact hwyb h1
              · exact hzw (hzpb.trans (mem_singleton.mp h1).symm)
        have hwz_lt : wt z < W0 := by
          by_contra hge; push_neg at hge
          exact hzU (hU_def.symm ▸ mem_filter.mpr ⟨mem_univ _, hge⟩)
        let M' := insert eW (insert ea ((M.erase eMa).erase eMw))
        have hdisj_base : ∀ e' ∈ (M.erase eMa).erase eMw, Disjoint e' eW ∧ Disjoint e' ea := by
          intro e' he'
          have hne1 := (mem_erase.mp he').1
          have hne2 := (mem_erase.mp (mem_erase.mp he').2).1
          have he'M := (mem_erase.mp (mem_erase.mp he').2).2
          constructor
          · exact disjoint_left.mpr fun x hxe' hxeW => by
              rw [heW_eq] at hxeW; rcases mem_insert.mp hxeW with rfl | hxw
              · exact disjoint_left.mp (hMm e' he'M eMa heMaM hne2) hxe' (heMa_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x))
              · exact disjoint_left.mp (hMm e' he'M eMw heMwM hne1) hxe' (by rw [mem_singleton.mp hxw, heMw_eq]; exact mem_insert_self w {z})
          · exact disjoint_left.mpr fun x hxe' hxea => by
              rw [hea_eq] at hxea; rcases mem_insert.mp hxea with rfl | hxy
              · exact hvM (mem_biUnion.mpr ⟨e', he'M, hxe'⟩)
              · exact disjoint_left.mp (hMm e' he'M eMa heMaM hne2) hxe' (by rw [mem_singleton.mp hxy, heMa_eq]; exact mem_insert_self ya {pa})
        have hM'm : ∀ e1 ∈ M', ∀ e2 ∈ M', e1 ≠ e2 → Disjoint e1 e2 := by
          intro e1 h1 e2 h2 hne
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · rcases mem_insert.mp h2' with rfl | h2''
            · exact heW_disj_ea
            · exact (hdisj_base e2 h2'').1.symm
          · rcases mem_insert.mp h1' with rfl | h1''
            · exact heW_disj_ea.symm
            · exact (hdisj_base e1 h1'').1
          · rcases mem_insert.mp h1' with rfl | h1'' <;> rcases mem_insert.mp h2' with rfl | h2''
            · exact absurd rfl hne
            · exact (hdisj_base e2 h2'').2.symm
            · exact (hdisj_base e1 h1'').2
            · exact hMm e1 (mem_erase.mp (mem_erase.mp h1'').2).2 e2 (mem_erase.mp (mem_erase.mp h2'').2).2 hne
        have hle := hMmax M' (insert_subset heWE (insert_subset heaE (((erase_subset _ _).trans (erase_subset _ _)).trans hME))) hM'm
        have hz_in : z ∈ M.biUnion id := mem_biUnion.mpr ⟨eMw, heMwM, heMw_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z)⟩
        have hya_ne_z : ya ≠ z := fun h => by
          exact disjoint_left.mp (hMm eMa heMaM eMw heMwM heMw_ne.symm)
            (heMa_eq.symm ▸ mem_insert_self ya {pa}) (by rw [h, heMw_eq]; exact mem_insert_of_mem (mem_singleton_self z))
        have hbi' : M'.biUnion id = insert v ((M.biUnion id).erase z) := by
          ext x; simp only [M', mem_biUnion, mem_insert, mem_erase, id_eq]
          constructor
          · rintro ⟨e', rfl | rfl | ⟨hne1, hne2, he'M⟩, hxe'⟩
            · rw [heW_eq] at hxe'; rcases mem_insert.mp hxe' with rfl | hxw
              · exact Or.inr ⟨fun h => hzU (h ▸ hUeq.symm ▸ mem_insert_of_mem (mem_insert_self x _)),
                  ⟨eMa, heMaM, heMa_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x)⟩⟩
              · rw [mem_singleton.mp hxw]; exact Or.inr ⟨hzw.symm, mem_biUnion.mp hwM⟩
            · rw [hea_eq] at hxe'; rcases mem_insert.mp hxe' with rfl | hxy
              · exact Or.inl rfl
              · rw [mem_singleton.mp hxy]; exact Or.inr ⟨hya_ne_z, ⟨eMa, heMaM, heMa_eq.symm ▸ mem_insert_self ya {pa}⟩⟩
            · refine Or.inr ⟨fun hxz => ?_, ⟨e', he'M, hxe'⟩⟩
              subst hxz
              exact disjoint_left.mp (hMm e' he'M eMw heMwM hne1) hxe' (heMw_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x))
          · rintro (rfl | ⟨hxz, e', he'M, hxe'⟩)
            · exact ⟨ea, Or.inr (Or.inl rfl), hea_eq.symm ▸ mem_insert_self x {ya}⟩
            · by_cases h1 : e' = eMa
              · subst h1; rw [heMa_eq] at hxe'; rcases mem_insert.mp hxe' with rfl | hxpa
                · exact ⟨ea, Or.inr (Or.inl rfl), hea_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x)⟩
                · exact ⟨eW, Or.inl rfl, by rw [mem_singleton.mp hxpa, heW_eq]; exact mem_insert_self pa {w}⟩
              · by_cases h2 : e' = eMw
                · subst h2; rw [heMw_eq] at hxe'; rcases mem_insert.mp hxe' with rfl | hxz'
                  · exact ⟨eW, Or.inl rfl, heW_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x)⟩
                  · exact absurd (mem_singleton.mp hxz') hxz
                · exact ⟨e', Or.inr (Or.inr ⟨h2, h1, he'M⟩), hxe'⟩
        rw [hbi', sum_insert (fun h => hvM (mem_of_mem_erase h))] at hle
        have hsp := add_sum_erase (M.biUnion id) wt hz_in
        omega
      · let M' := insert eW (insert ea (M.erase eMa))
        have hdisj_base : ∀ e' ∈ M.erase eMa, Disjoint e' eW ∧ Disjoint e' ea := fun e' he' => by
          have hne := (mem_erase.mp he').1; have he'M := (mem_erase.mp he').2
          constructor
          · exact disjoint_left.mpr fun x hxe' hxeW => by
              rw [heW_eq] at hxeW; rcases mem_insert.mp hxeW with rfl | hxw
              · exact disjoint_left.mp (hMm e' he'M eMa heMaM hne) hxe' (heMa_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x))
              · exact hwM (mem_biUnion.mpr ⟨e', he'M, mem_singleton.mp hxw ▸ hxe'⟩)
          · exact disjoint_left.mpr fun x hxe' hxea => by
              rw [hea_eq] at hxea; rcases mem_insert.mp hxea with rfl | hxy
              · exact hvM (mem_biUnion.mpr ⟨e', he'M, hxe'⟩)
              · exact disjoint_left.mp (hMm e' he'M eMa heMaM hne) hxe' (by rw [mem_singleton.mp hxy, heMa_eq]; exact mem_insert_self ya {pa})
        have hM'm : ∀ e1 ∈ M', ∀ e2 ∈ M', e1 ≠ e2 → Disjoint e1 e2 := by
          intro e1 h1 e2 h2 hne
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · rcases mem_insert.mp h2' with rfl | h2''
            · exact heW_disj_ea
            · exact (hdisj_base e2 h2'').1.symm
          · rcases mem_insert.mp h1' with rfl | h1''
            · exact heW_disj_ea.symm
            · exact (hdisj_base e1 h1'').1
          · rcases mem_insert.mp h1' with rfl | h1'' <;> rcases mem_insert.mp h2' with rfl | h2''
            · exact absurd rfl hne
            · exact (hdisj_base e2 h2'').2.symm
            · exact (hdisj_base e1 h1'').2
            · exact hMm e1 (mem_erase.mp h1'').2 e2 (mem_erase.mp h2'').2 hne
        have hle := hMmax M' (insert_subset heWE (insert_subset heaE ((erase_subset _ _).trans hME))) hM'm
        have hbi' : M'.biUnion id = insert v (insert w (M.biUnion id)) := by
          ext x; simp only [M', mem_biUnion, mem_insert, mem_erase, id_eq]
          constructor
          · rintro ⟨e', rfl | rfl | ⟨_, he'M⟩, hxe'⟩
            · rw [heW_eq] at hxe'; rcases mem_insert.mp hxe' with rfl | hxw
              · exact Or.inr (Or.inr ⟨eMa, heMaM, heMa_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x)⟩)
              · exact Or.inr (Or.inl (mem_singleton.mp hxw))
            · rw [hea_eq] at hxe'; rcases mem_insert.mp hxe' with rfl | hxy
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨eMa, heMaM, by rw [mem_singleton.mp hxy, heMa_eq]; exact mem_insert_self ya {pa}⟩)
            · exact Or.inr (Or.inr ⟨e', he'M, hxe'⟩)
          · rintro (rfl | rfl | ⟨e', he'M, hxe'⟩)
            · exact ⟨ea, Or.inr (Or.inl rfl), hea_eq.symm ▸ mem_insert_self x {ya}⟩
            · exact ⟨eW, Or.inl rfl, heW_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x)⟩
            · by_cases h1 : e' = eMa
              · subst h1; rw [heMa_eq] at hxe'; rcases mem_insert.mp hxe' with rfl | hxpa
                · exact ⟨ea, Or.inr (Or.inl rfl), hea_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x)⟩
                · exact ⟨eW, Or.inl rfl, by rw [mem_singleton.mp hxpa, heW_eq]; exact mem_insert_self pa {w}⟩
              · exact ⟨e', Or.inr (Or.inr ⟨h1, he'M⟩), hxe'⟩
        rw [hbi', sum_insert (by simp [hwv_ne.symm, hvM]), sum_insert hwM] at hle
        omega
    -- Pick an edge eW = {pa, w} ∈ E with w ∉ {ya, yb}
    have hpick2 : ∀ (x1 x2 : Fin 13), ∃ eW ∈ E, ∃ w : Fin 13, w ≠ pa ∧ w ≠ x1 ∧ w ≠ x2 ∧ eW = {pa, w} := by
      intro x1 x2
      let S := ((E.filter fun e => pa ∈ e).erase {pa, x1}).erase {pa, x2}
      have hpos : 0 < S.card := by
        have ha := pred_card_le_card_erase (s := E.filter fun e => pa ∈ e) (a := {pa, x1})
        have hb := pred_card_le_card_erase (s := (E.filter fun e => pa ∈ e).erase {pa, x1}) (a := {pa, x2})
        change 0 < (((E.filter fun e => pa ∈ e).erase {pa, x1}).erase {pa, x2}).card
        omega
      obtain ⟨eW, heWS⟩ := card_pos.mp hpos
      have heW_n2 : eW ≠ {pa, x2} := (mem_erase.mp heWS).1
      have heW_n1 : eW ≠ {pa, x1} := (mem_erase.mp (mem_erase.mp heWS).2).1
      have heW_f := (mem_erase.mp (mem_erase.mp heWS).2).2
      have heWE := (mem_filter.mp heW_f).1; have hpaW := (mem_filter.mp heW_f).2
      have heW2 := hE2 eW heWE
      obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hpaW, heW2]; omega : 0 < (eW.erase pa).card)
      have hwpa : w ≠ pa := (mem_erase.mp hw).1
      have hweW : w ∈ eW := (mem_erase.mp hw).2
      have heW_eq : eW = {pa, w} := (eq_of_subset_of_card_le
        (insert_subset hpaW (singleton_subset_iff.mpr hweW)) (by rw [heW2, card_pair hwpa.symm])).symm
      exact ⟨eW, heWE, w, hwpa, fun h => heW_n1 (by rw [heW_eq, h]), fun h => heW_n2 (by rw [heW_eq, h]), heW_eq⟩
    obtain ⟨eW, heWE, w, hwpa, hwya, hwyb, heW_eq⟩ := hpick2 ya yb
    by_cases hwv_eq : w = v
    · rw [hwv_eq] at heW_eq
      by_cases hyaU : ya ∈ U
      · rw [hUeq] at hyaU
        have hyapb : ya = pb := by
          rcases mem_insert.mp hyaU with h | h
          · exact absurd h hyav
          · rcases mem_insert.mp h with h | h
            · exact absurd h hpay.symm
            · exact mem_singleton.mp h
        have heMab : eMa = eMb := by
          by_contra hne
          exact disjoint_left.mp (hMm eMa heMaM eMb heMbM hne)
            (by rw [heMa_eq, hyapb]; exact mem_insert_self pb {pa})
            (by rw [heMb_eq]; exact mem_insert_of_mem (mem_singleton_self pb))
        have hybpa : yb = pa := by
          have hyb_in : yb ∈ ({pb, pa} : Finset (Fin 13)) := by
            rw [← hyapb, ← heMa_eq, heMab, heMb_eq]; exact mem_insert_self yb {pb}
          rcases mem_insert.mp hyb_in with h | h
          · have := hE2 eMb (hME heMbM); rw [heMb_eq, h, pair_eq_singleton, card_singleton] at this; omega
          · exact mem_singleton.mp h
        obtain ⟨eW', heW'E, w', hw'pa, hw'pb, hw'v, heW'_eq⟩ := hpick2 pb v
        exact hswap eW' w' heW'E heW'_eq hw'v hw'pa (hyapb.symm ▸ hw'pb) (hybpa.symm ▸ hw'pa)
      · have hwya_lt : wt ya < W0 := by
          by_contra hge; push_neg at hge
          exact hyaU (hU_def.symm ▸ mem_filter.mpr ⟨mem_univ _, hge⟩)
        let M' := insert eW (M.erase eMa)
        have hdisj : ∀ e' ∈ M.erase eMa, Disjoint e' eW := fun e' he' => disjoint_left.mpr fun z hze' hze => by
          rw [heW_eq] at hze; rcases mem_insert.mp hze with rfl | hzv
          · exact disjoint_left.mp (hMm e' (mem_erase.mp he').2 eMa heMaM (mem_erase.mp he').1) hze'
              (heMa_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z))
          · exact hvM (mem_biUnion.mpr ⟨e', (mem_erase.mp he').2, mem_singleton.mp hzv ▸ hze'⟩)
        have hM'm : ∀ e1 ∈ M', ∀ e2 ∈ M', e1 ≠ e2 → Disjoint e1 e2 := by
          intro e1 h1 e2 h2 hne
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact (hdisj e2 h2').symm
          · exact hdisj e1 h1'
          · exact hMm e1 (mem_erase.mp h1').2 e2 (mem_erase.mp h2').2 hne
        have hle := hMmax M' (insert_subset heWE ((erase_subset _ _).trans hME)) hM'm
        have hya_in : ya ∈ M.biUnion id := mem_biUnion.mpr ⟨eMa, heMaM, heMa_eq.symm ▸ mem_insert_self ya {pa}⟩
        have hbi' : M'.biUnion id = insert v ((M.biUnion id).erase ya) := by
          ext z; simp only [M', mem_biUnion, mem_insert, mem_erase, id_eq]
          constructor
          · rintro ⟨e', rfl | ⟨hne, he'M⟩, hze'⟩
            · rw [heW_eq] at hze'; rcases mem_insert.mp hze' with rfl | hzv
              · exact Or.inr ⟨hpay, ⟨eMa, heMaM, heMa_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z)⟩⟩
              · exact Or.inl (mem_singleton.mp hzv)
            · refine Or.inr ⟨fun hzy => ?_, ⟨e', he'M, hze'⟩⟩
              subst hzy
              exact disjoint_left.mp (hMm e' he'M eMa heMaM hne) hze' (heMa_eq.symm ▸ mem_insert_self z {pa})
          · rintro (rfl | ⟨hzy, e', he'M, hze'⟩)
            · exact ⟨eW, Or.inl rfl, heW_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z)⟩
            · by_cases h1 : e' = eMa
              · subst h1; rw [heMa_eq] at hze'; rcases mem_insert.mp hze' with rfl | hzpa
                · exact absurd rfl hzy
                · exact ⟨eW, Or.inl rfl, by rw [mem_singleton.mp hzpa, heW_eq]; exact mem_insert_self pa {v}⟩
              · exact ⟨e', Or.inr ⟨h1, he'M⟩, hze'⟩
        rw [hbi', sum_insert (fun h => hvM (mem_of_mem_erase h))] at hle
        have hsp := add_sum_erase (M.biUnion id) wt hya_in
        omega
    · exact hswap eW w heWE heW_eq hwv_eq hwpa hwya hwyb
  rw [hU_eq] at huU
  rcases mem_insert.mp huU with h | h
  · exact absurd h huv
  · rcases mem_insert.mp h with hu1 | hu2
    · rw [hu1] at hdegu3
      exact hkill p1 y1 p2 y2 eM1 e1 hp12 (mem_erase.mp hp1U).1 (mem_erase.mp hp2U).1 hy1v hp1y1 hy12
        heM1M heM1_eq (mem_filter.mp he1).1 he1_eq ⟨eM2, heM2M, heM2_eq⟩ hU_eq hdegu3
    · rw [mem_singleton.mp hu2] at hdegu3
      exact hkill p2 y2 p1 y1 eM2 e2 hp12.symm (mem_erase.mp hp2U).1 (mem_erase.mp hp1U).1 hy2v hp2y2 hy12.symm
        heM2M heM2_eq (mem_filter.mp he2).1 he2_eq ⟨eM1, heM1M, heM1_eq⟩
        (by rw [hU_eq]; ext z; simp [or_comm]) hdegu3

/-- Four-vertex complement of the union of two matchings:
    Given a set `W` of size `≥ 4`, a target subset `X ⊆ W` of size `≤ 4`, and two symmetric
    matching-like forbidden relations `F1, F2` (each vertex of `W` has at most 1 `F1`-partner
    and at most 1 `F2`-partner), if every non-forbidden pair `{x, y}` touching `X` in `W`
    belongs to `E`, then there exists a matching `M ⊆ E` covering `X`. -/
lemma matching_cover_of_two_forb_matchings
    (W X : Finset (Fin 13)) (hXW : X ⊆ W) (hW4 : 4 ≤ W.card) (hX4 : X.card ≤ 4)
    (E : Finset (Finset (Fin 13)))
    (F1 F2 : Fin 13 → Finset (Fin 13))
    (hF1_le1 : ∀ x ∈ W, (F1 x).card ≤ 1)
    (hF2_le1 : ∀ x ∈ W, (F2 x).card ≤ 1)
    (hF1_symm : ∀ x ∈ W, ∀ y ∈ W, y ∈ F1 x → x ∈ F1 y)
    (hF2_symm : ∀ x ∈ W, ∀ y ∈ W, y ∈ F2 x → x ∈ F2 y)
    (hE_good : ∀ x ∈ X, ∀ y ∈ W, x ≠ y → y ∉ F1 x → y ∉ F2 x → ({x, y} : Finset (Fin 13)) ∈ E) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ X ⊆ M.biUnion id := by
  -- Extend X to a 4-element subset W4 ⊆ W
  have hex4 : ∃ W4 : Finset (Fin 13), X ⊆ W4 ∧ W4 ⊆ W ∧ W4.card = 4 := by
    have hdiff : 4 - X.card ≤ (W \ X).card := by
      have := card_sdiff_of_subset hXW; omega
    obtain ⟨Y, hYsub, hYcard⟩ := exists_subset_card_eq hdiff
    refine ⟨X ∪ Y, subset_union_left, union_subset hXW (hYsub.trans sdiff_subset), ?_⟩
    rw [card_union_of_disjoint (disjoint_sdiff.mono_right hYsub), hYcard]; omega
  obtain ⟨W4, hXW4, hW4W, hW4c⟩ := hex4
  -- Extract 4 distinct elements a, b, c, d of W4
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < W4.card)
  obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha, hW4c]; omega : 0 < (W4.erase a).card)
  obtain ⟨c, hc⟩ := card_pos.mp (by rw [card_erase_of_mem hb, card_erase_of_mem ha, hW4c]; omega : 0 < ((W4.erase a).erase b).card)
  obtain ⟨d, hd⟩ := card_pos.mp (by rw [card_erase_of_mem hc, card_erase_of_mem hb, card_erase_of_mem ha, hW4c]; omega : 0 < (((W4.erase a).erase b).erase c).card)
  have hba : b ≠ a := (mem_erase.mp hb).1
  have hbW4 : b ∈ W4 := (mem_erase.mp hb).2
  have hcb : c ≠ b := (mem_erase.mp hc).1
  have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
  have hcW4 : c ∈ W4 := (mem_erase.mp (mem_erase.mp hc).2).2
  have hdc : d ≠ c := (mem_erase.mp hd).1
  have hdb : d ≠ b := (mem_erase.mp (mem_erase.mp hd).2).1
  have hda : d ≠ a := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd).2).2).1
  have hdW4 : d ∈ W4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd).2).2).2
  have haW : a ∈ W := hW4W ha; have hbW : b ∈ W := hW4W hbW4
  have hcW : c ∈ W := hW4W hcW4; have hdW : d ∈ W := hW4W hdW4
  have hW4_eq : W4 = {a, b, c, d} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · exact insert_subset ha (insert_subset hbW4 (insert_subset hcW4 (singleton_subset_iff.mpr hdW4)))
    · rw [hW4c, card_insert_of_notMem (by simp [hba.symm, hca.symm, hda.symm]),
          card_insert_of_notMem (by simp [hcb.symm, hdb.symm]),
          card_insert_of_notMem (by simp [hdc.symm]), card_singleton]
  -- A symmetric degree-≤1 relation F hits at most one of the 3 perfect matchings on {a,b,c,d}
  have hF_one : ∀ (F : Fin 13 → Finset (Fin 13)),
      (∀ x ∈ W, (F x).card ≤ 1) → (∀ x ∈ W, ∀ y ∈ W, y ∈ F x → x ∈ F y) →
      ¬ ((b ∈ F a ∨ d ∈ F c) ∧ (c ∈ F a ∨ d ∈ F b)) ∧
      ¬ ((b ∈ F a ∨ d ∈ F c) ∧ (d ∈ F a ∨ c ∈ F b)) ∧
      ¬ ((c ∈ F a ∨ d ∈ F b) ∧ (d ∈ F a ∨ c ∈ F b)) := by
    intro F hF1 hFs
    have hneq : ∀ x ∈ W, ∀ y ∈ F x, ∀ z ∈ F x, y = z := fun x hx y hy z hz =>
      card_le_one.mp (hF1 x hx) y hy z hz
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact hcb (hneq a haW b h1 c h2).symm
      · exact hda (hneq b hbW a (hFs a haW b hbW h1) d h2).symm
      · exact hda (hneq c hcW d h1 a (hFs a haW c hcW h2))
      · exact hcb (hneq d hdW c (hFs c hcW d hdW h1) b (hFs b hbW d hdW h2))
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact hdb (hneq a haW b h1 d h2).symm
      · exact hca (hneq b hbW a (hFs a haW b hbW h1) c h2).symm
      · exact hca (hneq d hdW c (hFs c hcW d hdW h1) a (hFs a haW d hdW h2))
      · exact hdb (hneq c hcW d h1 b (hFs b hbW c hcW h2))
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact hdc (hneq a haW c h1 d h2).symm
      · exact hba (hneq c hcW a (hFs a haW c hcW h1) b (hFs b hbW c hcW h2)).symm
      · exact hba (hneq d hdW b (hFs b hbW d hdW h1) a (hFs a haW d hdW h2))
      · exact hdc (hneq b hbW d h1 c h2)
  have h1 := hF_one F1 hF1_le1 hF1_symm
  have h2 := hF_one F2 hF2_le1 hF2_symm
  -- Helper: from a good perfect matching {{u1, v1}, {u2, v2}} of {a,b,c,d}, keep edges touching X
  have hbuild : ∀ (u1 v1 u2 v2 : Fin 13),
      u1 ∈ W → v1 ∈ W → u2 ∈ W → v2 ∈ W →
      u1 ≠ v1 → u2 ≠ v2 → Disjoint ({u1, v1} : Finset (Fin 13)) {u2, v2} →
      X ⊆ {u1, v1, u2, v2} →
      v1 ∉ F1 u1 → v1 ∉ F2 u1 → v2 ∉ F1 u2 → v2 ∉ F2 u2 →
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ X ⊆ M.biUnion id := by
    intro u1 v1 u2 v2 hu1 hv1 hu2 hv2 huv1 huv2 hdj hXsub h11 h21 h12 h22
    have he1E : (u1 ∈ X ∨ v1 ∈ X) → ({u1, v1} : Finset (Fin 13)) ∈ E := by
      rintro (h | h)
      · exact hE_good u1 h v1 hv1 huv1 h11 h21
      · rw [pair_comm]
        exact hE_good v1 h u1 hu1 huv1.symm
          (fun hf => h11 (hF1_symm v1 hv1 u1 hu1 hf)) (fun hf => h21 (hF2_symm v1 hv1 u1 hu1 hf))
    have he2E : (u2 ∈ X ∨ v2 ∈ X) → ({u2, v2} : Finset (Fin 13)) ∈ E := by
      rintro (h | h)
      · exact hE_good u2 h v2 hv2 huv2 h12 h22
      · rw [pair_comm]
        exact hE_good v2 h u2 hu2 huv2.symm
          (fun hf => h12 (hF1_symm v2 hv2 u2 hu2 hf)) (fun hf => h22 (hF2_symm v2 hv2 u2 hu2 hf))
    let M : Finset (Finset (Fin 13)) :=
      (if u1 ∈ X ∨ v1 ∈ X then {{u1, v1}} else ∅) ∪ (if u2 ∈ X ∨ v2 ∈ X then {{u2, v2}} else ∅)
    refine ⟨M, ?_, ?_, ?_⟩
    · intro e he; rcases mem_union.mp he with h | h
      · split_ifs at h with hp
        · rw [mem_singleton.mp h]; exact he1E hp
        · exact absurd h (notMem_empty _)
      · split_ifs at h with hp
        · rw [mem_singleton.mp h]; exact he2E hp
        · exact absurd h (notMem_empty _)
    · intro e1 he1 e2 he2 hne
      have hmem : ∀ e ∈ M, e = {u1, v1} ∨ e = {u2, v2} := fun e he => by
        rcases mem_union.mp he with h | h <;> split_ifs at h
        · exact Or.inl (mem_singleton.mp h)
        · exact absurd h (notMem_empty _)
        · exact Or.inr (mem_singleton.mp h)
        · exact absurd h (notMem_empty _)
      rcases hmem e1 he1 with rfl | rfl <;> rcases hmem e2 he2 with rfl | rfl
      · exact absurd rfl hne
      · exact hdj
      · exact hdj.symm
      · exact absurd rfl hne
    · intro x hx
      have hx4 := hXsub hx
      simp only [mem_insert, mem_singleton] at hx4
      rcases hx4 with rfl | rfl | rfl | rfl
      · exact mem_biUnion.mpr ⟨{x, v1}, mem_union_left _ (by simp [hx]), mem_insert_self _ _⟩
      · exact mem_biUnion.mpr ⟨{u1, x}, mem_union_left _ (by simp [hx]), mem_insert_of_mem (mem_singleton_self _)⟩
      · exact mem_biUnion.mpr ⟨{x, v2}, mem_union_right _ (by simp [hx]), mem_insert_self _ _⟩
      · exact mem_biUnion.mpr ⟨{u2, x}, mem_union_right _ (by simp [hx]), mem_insert_of_mem (mem_singleton_self _)⟩
  -- At least one of the 3 matchings {{a,b},{c,d}}, {{a,c},{b,d}}, {{a,d},{b,c}} avoids both F1 and F2!
  let p1F1 := b ∈ F1 a ∨ d ∈ F1 c
  let p2F1 := c ∈ F1 a ∨ d ∈ F1 b
  let p3F1 := d ∈ F1 a ∨ c ∈ F1 b
  let p1F2 := b ∈ F2 a ∨ d ∈ F2 c
  let p2F2 := c ∈ F2 a ∨ d ∈ F2 b
  let p3F2 := d ∈ F2 a ∨ c ∈ F2 b
  by_cases hm1 : ¬ p1F1 ∧ ¬ p1F2
  · exact hbuild a b c d haW hbW hcW hdW hba.symm hdc.symm
      (disjoint_left.mpr fun x h1' h2' => by
        simp only [mem_insert, mem_singleton] at h1' h2'
        rcases h1' with rfl | rfl <;> rcases h2' with h | h
        · exact hca h.symm
        · exact hda h.symm
        · exact hcb h.symm
        · exact hdb h.symm)
      (hW4_eq ▸ hXW4) (fun h => hm1.1 (Or.inl h)) (fun h => hm1.2 (Or.inl h))
      (fun h => hm1.1 (Or.inr h)) (fun h => hm1.2 (Or.inr h))
  · by_cases hm2 : ¬ p2F1 ∧ ¬ p2F2
    · exact hbuild a c b d haW hcW hbW hdW hca.symm hdb.symm
        (disjoint_left.mpr fun x h1' h2' => by
          simp only [mem_insert, mem_singleton] at h1' h2'
          rcases h1' with rfl | rfl <;> rcases h2' with h | h
          · exact hba h.symm
          · exact hda h.symm
          · exact hcb h
          · exact hdc h.symm)
        (fun x hx => by
          have hx4 := hW4_eq ▸ hXW4 hx
          simp only [mem_insert, mem_singleton] at hx4 ⊢
          rcases hx4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl)))
        (fun h => hm2.1 (Or.inl h)) (fun h => hm2.2 (Or.inl h))
        (fun h => hm2.1 (Or.inr h)) (fun h => hm2.2 (Or.inr h))
    · have hm3 : ¬ p3F1 ∧ ¬ p3F2 := by
        have h11 : ¬ (p1F1 ∧ p2F1) := h1.1
        have h12 : ¬ (p1F1 ∧ p3F1) := h1.2.1
        have h13 : ¬ (p2F1 ∧ p3F1) := h1.2.2
        have h21 : ¬ (p1F2 ∧ p2F2) := h2.1
        have h22 : ¬ (p1F2 ∧ p3F2) := h2.2.1
        have h23 : ¬ (p2F2 ∧ p3F2) := h2.2.2
        tauto
      exact hbuild a d b c haW hdW hbW hcW hda.symm hcb.symm
        (disjoint_left.mpr fun x h1' h2' => by
          simp only [mem_insert, mem_singleton] at h1' h2'
          rcases h1' with rfl | rfl <;> rcases h2' with h | h
          · exact hba h.symm
          · exact hca h.symm
          · exact hdb h
          · exact hdc h)
        (fun x hx => by
          have hx4 := hW4_eq ▸ hXW4 hx
          simp only [mem_insert, mem_singleton] at hx4 ⊢
          rcases hx4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inl rfl))
        (fun h => hm3.1 (Or.inl h)) (fun h => hm3.2 (Or.inl h))
        (fun h => hm3.1 (Or.inr h)) (fun h => hm3.2 (Or.inr h))

/-- Existence of a weight-maximizing matching in any edge set `E`. -/
lemma exists_max_weight_matching (E : Finset (Finset (Fin 13))) (w : Fin 13 → ℕ) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
        ∑ x ∈ M'.biUnion id, w x ≤ ∑ x ∈ M.biUnion id, w x := by
  let Ms := E.powerset.filter fun M => ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂
  have hne : Ms.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun _ h => absurd h (notMem_empty _)⟩⟩
  obtain ⟨M, hMM, hMmax⟩ := exists_max_image Ms (fun M => ∑ x ∈ M.biUnion id, w x) hne
  exact ⟨M, mem_powerset.mp (mem_filter.mp hMM).1, (mem_filter.mp hMM).2,
    fun M' hM'E hM'm => hMmax M' (mem_filter.mpr ⟨mem_powerset.mpr hM'E, hM'm⟩)⟩


/-- Helper: extract the unique `M`-edge and partner of a vertex `y ∈ M.biUnion id`. -/
lemma matching_partner (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (y : Fin 13) (hy : y ∈ M.biUnion id) :
    ∃ e ∈ M, ∃ p : Fin 13, p ≠ y ∧ e = {y, p} := by
  obtain ⟨e, heM, hye⟩ := mem_biUnion.mp hy
  change y ∈ e at hye
  have he2 := hE2 e (hME heM)
  obtain ⟨p, hp⟩ := card_pos.mp (by rw [card_erase_of_mem hye, he2]; omega : 0 < (e.erase y).card)
  have hpy : p ≠ y := (mem_erase.mp hp).1
  have hpe : p ∈ e := (mem_erase.mp hp).2
  have he_eq : e = {y, p} := (eq_of_subset_of_card_le
    (insert_subset hye (singleton_subset_iff.mpr hpe)) (by rw [he2, card_pair hpy.symm])).symm
  exact ⟨e, heM, p, hpy, he_eq⟩

/-- Helper: if `e = {a, b} ∈ E` has both endpoints outside `V(M)`, adding `e` to `M` preserves matching
    and increases total weight by `w a + w b`. -/
lemma matching_not_edge_of_both_missed
    (E : Finset (Finset (Fin 13))) (_hE2 : ∀ e ∈ E, e.card = 2)
    (wt : Fin 13 → ℕ)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, wt x ≤ ∑ x ∈ M.biUnion id, wt x)
    (u v : Fin 13) (huv : u ≠ v) (huM : u ∉ M.biUnion id) (hvM : v ∉ M.biUnion id)
    (hw : 1 ≤ wt u ∨ 1 ≤ wt v) :
    ({u, v} : Finset (Fin 13)) ∉ E := by
  intro heE
  have hdisj : ∀ e' ∈ M, Disjoint e' {u, v} := fun e' he' => disjoint_left.mpr fun z hze' hz => by
    rcases mem_insert.mp hz with rfl | hzv
    · exact huM (mem_biUnion.mpr ⟨e', he', hze'⟩)
    · exact hvM (mem_biUnion.mpr ⟨e', he', mem_singleton.mp hzv ▸ hze'⟩)
  have hle := hMmax (insert {u, v} M) (insert_subset heE hME) (by
    intro e1 h1 e2 h2 hne
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact (hdisj e2 h2').symm
    · exact hdisj e1 h1'
    · exact hMm e1 h1' e2 h2' hne)
  have hbi : (insert ({u, v} : Finset (Fin 13)) M).biUnion id = insert u (insert v (M.biUnion id)) := by
    rw [biUnion_insert]; ext z; simp [or_assoc]
  rw [hbi, sum_insert (by simp [huv, huM]), sum_insert hvM] at hle
  omega

/-- Helper: if `u ≠ v` are both missed by max-weight `M`, `e = {a, b} ∈ M`, and `wt u + wt v ≥ 1`,
    then we cannot have both `{u, a} ∈ E` and `{v, b} ∈ E`. -/
lemma matching_not_opposite_ends
    (E : Finset (Finset (Fin 13)))
    (wt : Fin 13 → ℕ)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, wt x ≤ ∑ x ∈ M.biUnion id, wt x)
    (u v a b : Fin 13) (huv : u ≠ v) (hab : a ≠ b)
    (huM : u ∉ M.biUnion id) (hvM : v ∉ M.biUnion id)
    (heM : ({a, b} : Finset (Fin 13)) ∈ M)
    (hw : 1 ≤ wt u ∨ 1 ≤ wt v)
    (hua : ({u, a} : Finset (Fin 13)) ∈ E) (hvb : ({v, b} : Finset (Fin 13)) ∈ E) : False := by
  have hau : a ≠ u := fun h => huM (mem_biUnion.mpr ⟨{a, b}, heM, h ▸ mem_insert_self _ _⟩)
  have hbu : b ≠ u := fun h => huM (mem_biUnion.mpr ⟨{a, b}, heM, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
  have hav : a ≠ v := fun h => hvM (mem_biUnion.mpr ⟨{a, b}, heM, h ▸ mem_insert_self _ _⟩)
  have hbv : b ≠ v := fun h => hvM (mem_biUnion.mpr ⟨{a, b}, heM, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
  let M' := insert ({u, a} : Finset (Fin 13)) (insert ({v, b} : Finset (Fin 13)) (M.erase {a, b}))
  have hd_ab : Disjoint ({u, a} : Finset (Fin 13)) {v, b} := disjoint_left.mpr fun x h1 h2 => by
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact huv h
    · exact hbu h.symm
    · exact hav h
    · exact hab h
  have hd_base : ∀ e' ∈ M.erase {a, b}, Disjoint e' {u, a} ∧ Disjoint e' {v, b} := fun e' he' => by
    have hne := (mem_erase.mp he').1; have he'M := (mem_erase.mp he').2
    constructor
    · exact disjoint_left.mpr fun x hxe' hx => by
        rcases mem_insert.mp hx with rfl | hxa
        · exact huM (mem_biUnion.mpr ⟨e', he'M, hxe'⟩)
        · exact disjoint_left.mp (hMm e' he'M {a, b} heM hne) hxe' (mem_singleton.mp hxa ▸ mem_insert_self _ _)
    · exact disjoint_left.mp (by
        exact disjoint_left.mpr fun x hxe' hx => by
          rcases mem_insert.mp hx with rfl | hxb
          · exact hvM (mem_biUnion.mpr ⟨e', he'M, hxe'⟩)
          · exact disjoint_left.mp (hMm e' he'M {a, b} heM hne) hxe' (mem_singleton.mp hxb ▸ mem_insert_of_mem (mem_singleton_self _)))
      |> fun h => disjoint_left.mpr h
  have hM'm : ∀ e1 ∈ M', ∀ e2 ∈ M', e1 ≠ e2 → Disjoint e1 e2 := by
    intro e1 h1 e2 h2 hne
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · rcases mem_insert.mp h2' with rfl | h2''
      · exact hd_ab
      · exact (hd_base e2 h2'').1.symm
    · rcases mem_insert.mp h1' with rfl | h1''
      · exact hd_ab.symm
      · exact (hd_base e1 h1'').1
    · rcases mem_insert.mp h1' with rfl | h1'' <;> rcases mem_insert.mp h2' with rfl | h2''
      · exact absurd rfl hne
      · exact (hd_base e2 h2'').2.symm
      · exact (hd_base e1 h1'').2
      · exact hMm e1 (mem_erase.mp h1'').2 e2 (mem_erase.mp h2'').2 hne
  have hle := hMmax M' (insert_subset hua (insert_subset hvb ((erase_subset _ _).trans hME))) hM'm
  have hbi : M'.biUnion id = insert u (insert v (M.biUnion id)) := by
    ext x; simp only [M', mem_biUnion, mem_insert, mem_erase, id_eq]
    constructor
    · rintro ⟨e', rfl | rfl | ⟨_, he'M⟩, hxe'⟩
      · rcases mem_insert.mp hxe' with rfl | hxa
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨{a, b}, heM, mem_singleton.mp hxa ▸ mem_insert_self _ _⟩)
      · rcases mem_insert.mp hxe' with rfl | hxb
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨{a, b}, heM, mem_singleton.mp hxb ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
      · exact Or.inr (Or.inr ⟨e', he'M, hxe'⟩)
    · rintro (rfl | rfl | ⟨e', he'M, hxe'⟩)
      · exact ⟨{x, a}, Or.inl rfl, mem_insert_self _ _⟩
      · exact ⟨{x, b}, Or.inr (Or.inl rfl), mem_insert_self _ _⟩
      · by_cases h1 : e' = {a, b}
        · subst h1; rcases mem_insert.mp hxe' with rfl | hxb
          · exact ⟨{u, x}, Or.inl rfl, mem_insert_of_mem (mem_singleton_self _)⟩
          · exact ⟨{v, b}, Or.inr (Or.inl rfl), by rw [mem_singleton.mp hxb]; exact mem_insert_of_mem (mem_singleton_self _)⟩
        · exact ⟨e', Or.inr (Or.inr ⟨h1, he'M⟩), hxe'⟩
  rw [hbi, sum_insert (by simp [huv, huM]), sum_insert hvM] at hle
  omega

/-- Helper: if `e = {y, p} ∈ M`, `u ∉ V(M)`, `{u, y} ∈ E`, then `wt u ≤ wt p`. -/
lemma matching_weight_partner_ge
    (E : Finset (Finset (Fin 13)))
    (wt : Fin 13 → ℕ)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, wt x ≤ ∑ x ∈ M.biUnion id, wt x)
    (u y p : Fin 13) (hyp : y ≠ p) (huM : u ∉ M.biUnion id)
    (heM : ({y, p} : Finset (Fin 13)) ∈ M) (huy : ({u, y} : Finset (Fin 13)) ∈ E) :
    wt u ≤ wt p := by
  let M' := insert ({u, y} : Finset (Fin 13)) (M.erase {y, p})
  have hdisj : ∀ e' ∈ M.erase {y, p}, Disjoint e' {u, y} := fun e' he' => disjoint_left.mpr fun z hze' hz => by
    rcases mem_insert.mp hz with rfl | hzy
    · exact huM (mem_biUnion.mpr ⟨e', (mem_erase.mp he').2, hze'⟩)
    · exact disjoint_left.mp (hMm e' (mem_erase.mp he').2 {y, p} heM (mem_erase.mp he').1) hze'
        (mem_singleton.mp hzy ▸ mem_insert_self _ _)
  have hM'm : ∀ e1 ∈ M', ∀ e2 ∈ M', e1 ≠ e2 → Disjoint e1 e2 := by
    intro e1 h1 e2 h2 hne
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact (hdisj e2 h2').symm
    · exact hdisj e1 h1'
    · exact hMm e1 (mem_erase.mp h1').2 e2 (mem_erase.mp h2').2 hne
  have hle := hMmax M' (insert_subset huy ((erase_subset _ _).trans hME)) hM'm
  have hp_in : p ∈ M.biUnion id := mem_biUnion.mpr ⟨{y, p}, heM, mem_insert_of_mem (mem_singleton_self _)⟩
  have hbi : M'.biUnion id = insert u ((M.biUnion id).erase p) := by
    ext x; simp only [M', mem_biUnion, mem_insert, mem_erase, id_eq]
    constructor
    · rintro ⟨e', rfl | ⟨hne, he'M⟩, hxe'⟩
      · rcases mem_insert.mp hxe' with rfl | hxy
        · exact Or.inl rfl
        · rw [mem_singleton.mp hxy]; exact Or.inr ⟨hyp, ⟨{y, p}, heM, mem_insert_self _ _⟩⟩
      · refine Or.inr ⟨fun hxp => ?_, ⟨e', he'M, hxe'⟩⟩
        exact disjoint_left.mp (hMm e' he'M {y, p} heM hne) hxe' (hxp ▸ mem_insert_of_mem (mem_singleton_self _))
    · rintro (rfl | ⟨hxp, e', he'M, hxe'⟩)
      · exact ⟨{x, y}, Or.inl rfl, mem_insert_self _ _⟩
      · by_cases h1 : e' = {y, p}
        · subst h1; rcases mem_insert.mp hxe' with rfl | hxp'
          · exact ⟨{u, x}, Or.inl rfl, mem_insert_of_mem (mem_singleton_self _)⟩
          · exact absurd (mem_singleton.mp hxp') hxp
        · exact ⟨e', Or.inr ⟨h1, he'M⟩, hxe'⟩
  rw [hbi, sum_insert (fun h => huM (mem_of_mem_erase h))] at hle
  have hsp := add_sum_erase (M.biUnion id) wt hp_in
  omega

/-- Helper: 2-edge swap replacing `{y1, p1}, {y2, p2} ∈ M` with `{u, y1}, {p1, p2}` yields `wt u ≤ wt y2`. -/
lemma matching_swap2_weight_ge
    (E : Finset (Finset (Fin 13)))
    (wt : Fin 13 → ℕ)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, wt x ≤ ∑ x ∈ M.biUnion id, wt x)
    (u y1 p1 y2 p2 : Fin 13) (h1 : y1 ≠ p1) (h2 : y2 ≠ p2)
    (hneM : ({y1, p1} : Finset (Fin 13)) ≠ {y2, p2})
    (huM : u ∉ M.biUnion id)
    (he1 : ({y1, p1} : Finset (Fin 13)) ∈ M) (he2 : ({y2, p2} : Finset (Fin 13)) ∈ M)
    (huy1 : ({u, y1} : Finset (Fin 13)) ∈ E) (hp12 : ({p1, p2} : Finset (Fin 13)) ∈ E) :
    wt u ≤ wt y2 := by
  have hd12 := hMm {y1, p1} he1 {y2, p2} he2 hneM
  have hp1_ne_u : p1 ≠ u := fun h => huM (mem_biUnion.mpr ⟨{y1, p1}, he1, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
  have hp2_ne_u : p2 ≠ u := fun h => huM (mem_biUnion.mpr ⟨{y2, p2}, he2, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
  have hp2_ne_y1 : p2 ≠ y1 := fun h => disjoint_left.mp hd12 (h ▸ mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
  have hp1_ne_y2 : p1 ≠ y2 := fun h => disjoint_left.mp hd12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
  have hy1_ne_y2 : y1 ≠ y2 := fun h => disjoint_left.mp hd12 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
  have hp1_ne_p2 : p1 ≠ p2 := fun h => disjoint_left.mp hd12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
  let M' := insert ({u, y1} : Finset (Fin 13)) (insert ({p1, p2} : Finset (Fin 13)) ((M.erase {y1, p1}).erase {y2, p2}))
  have hd_new : Disjoint ({u, y1} : Finset (Fin 13)) {p1, p2} := disjoint_left.mpr fun x hx1 hx2 => by
    simp only [mem_insert, mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hp1_ne_u h.symm
    · exact hp2_ne_u h.symm
    · exact h1 h
    · exact hp2_ne_y1 h.symm
  have hd_base : ∀ e' ∈ (M.erase {y1, p1}).erase {y2, p2}, Disjoint e' {u, y1} ∧ Disjoint e' {p1, p2} := fun e' he' => by
    have hne2 := (mem_erase.mp he').1
    have hne1 := (mem_erase.mp (mem_erase.mp he').2).1
    have he'M := (mem_erase.mp (mem_erase.mp he').2).2
    constructor
    · exact disjoint_left.mpr fun x hxe' hx => by
        rcases mem_insert.mp hx with rfl | hxy1
        · exact huM (mem_biUnion.mpr ⟨e', he'M, hxe'⟩)
        · exact disjoint_left.mp (hMm e' he'M {y1, p1} he1 hne1) hxe' (mem_singleton.mp hxy1 ▸ mem_insert_self _ _)
    · exact disjoint_left.mpr fun x hxe' hx => by
        rcases mem_insert.mp hx with hxp1 | hxp2
        · exact disjoint_left.mp (hMm e' he'M {y1, p1} he1 hne1) hxe' (hxp1 ▸ mem_insert_of_mem (mem_singleton_self _))
        · exact disjoint_left.mp (hMm e' he'M {y2, p2} he2 hne2) hxe' (mem_singleton.mp hxp2 ▸ mem_insert_of_mem (mem_singleton_self _))
  have hM'm : ∀ e1' ∈ M', ∀ e2' ∈ M', e1' ≠ e2' → Disjoint e1' e2' := by
    intro e1' h1' e2' h2' hne
    rcases mem_insert.mp h1' with rfl | h1'' <;> rcases mem_insert.mp h2' with rfl | h2''
    · exact absurd rfl hne
    · rcases mem_insert.mp h2'' with rfl | h2'''
      · exact hd_new
      · exact (hd_base e2' h2''').1.symm
    · rcases mem_insert.mp h1'' with rfl | h1'''
      · exact hd_new.symm
      · exact (hd_base e1' h1''').1
    · rcases mem_insert.mp h1'' with rfl | h1''' <;> rcases mem_insert.mp h2'' with rfl | h2'''
      · exact absurd rfl hne
      · exact (hd_base e2' h2''').2.symm
      · exact (hd_base e1' h1''').2
      · exact hMm e1' (mem_erase.mp (mem_erase.mp h1''').2).2 e2' (mem_erase.mp (mem_erase.mp h2''').2).2 hne
  have hle := hMmax M' (insert_subset huy1 (insert_subset hp12 (((erase_subset _ _).trans (erase_subset _ _)).trans hME))) hM'm
  have hy2_in : y2 ∈ M.biUnion id := mem_biUnion.mpr ⟨{y2, p2}, he2, mem_insert_self _ _⟩
  have hbi : M'.biUnion id = insert u ((M.biUnion id).erase y2) := by
    ext x; simp only [M', mem_biUnion, mem_insert, mem_erase, id_eq]
    constructor
    · rintro ⟨e', rfl | rfl | ⟨hne2, hne1, he'M⟩, hxe'⟩
      · rcases mem_insert.mp hxe' with rfl | hxy1
        · exact Or.inl rfl
        · rw [mem_singleton.mp hxy1]; exact Or.inr ⟨hy1_ne_y2, ⟨{y1, p1}, he1, mem_insert_self _ _⟩⟩
      · rcases mem_insert.mp hxe' with hxp1 | hxp2
        · rw [hxp1]; exact Or.inr ⟨hp1_ne_y2, ⟨{y1, p1}, he1, mem_insert_of_mem (mem_singleton_self _)⟩⟩
        · rw [mem_singleton.mp hxp2]; exact Or.inr ⟨h2.symm, ⟨{y2, p2}, he2, mem_insert_of_mem (mem_singleton_self _)⟩⟩
      · refine Or.inr ⟨fun hxy2 => ?_, ⟨e', he'M, hxe'⟩⟩
        exact disjoint_left.mp (hMm e' he'M {y2, p2} he2 hne2) hxe' (hxy2 ▸ mem_insert_self _ _)
    · rintro (rfl | ⟨hxy2, e', he'M, hxe'⟩)
      · exact ⟨{x, y1}, Or.inl rfl, mem_insert_self _ _⟩
      · by_cases h1' : e' = {y1, p1}
        · subst h1'; rcases mem_insert.mp hxe' with rfl | hxp1
          · exact ⟨{u, x}, Or.inl rfl, mem_insert_of_mem (mem_singleton_self _)⟩
          · exact ⟨{p1, p2}, Or.inr (Or.inl rfl), by rw [mem_singleton.mp hxp1]; exact mem_insert_self _ _⟩
        · by_cases h2' : e' = {y2, p2}
          · subst h2'; rcases mem_insert.mp hxe' with rfl | hxp2
            · exact absurd rfl hxy2
            · exact ⟨{p1, p2}, Or.inr (Or.inl rfl), by rw [mem_singleton.mp hxp2]; exact mem_insert_of_mem (mem_singleton_self _)⟩
          · exact ⟨e', Or.inr (Or.inr ⟨h2', h1', he'M⟩), hxe'⟩
  rw [hbi, sum_insert (fun h => huM (mem_of_mem_erase h))] at hle
  have hsp := add_sum_erase (M.biUnion id) wt hy2_in
  omega

/-- Helper: 3-edge augmentation replacing `{y1, p1}, {y2, p2} ∈ M` with `{u1, y1}, {u2, y2}, {p1, p2}`
    contradicts maximality when `u1 ≠ u2 ∉ V(M)` and `wt u1 + wt u2 ≥ 1`. -/
lemma matching_augment_three_false
    (E : Finset (Finset (Fin 13)))
    (wt : Fin 13 → ℕ)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, wt x ≤ ∑ x ∈ M.biUnion id, wt x)
    (u1 u2 y1 p1 y2 p2 : Fin 13) (hu12 : u1 ≠ u2)
    (hneM : ({y1, p1} : Finset (Fin 13)) ≠ {y2, p2})
    (hu1M : u1 ∉ M.biUnion id) (hu2M : u2 ∉ M.biUnion id)
    (hw : 1 ≤ wt u1 ∨ 1 ≤ wt u2)
    (he1 : ({y1, p1} : Finset (Fin 13)) ∈ M) (he2 : ({y2, p2} : Finset (Fin 13)) ∈ M)
    (h1 : y1 ≠ p1) (h2 : y2 ≠ p2)
    (hu1y1 : ({u1, y1} : Finset (Fin 13)) ∈ E) (hu2y2 : ({u2, y2} : Finset (Fin 13)) ∈ E)
    (hp12 : ({p1, p2} : Finset (Fin 13)) ∈ E) : False := by
  have hd12 := hMm {y1, p1} he1 {y2, p2} he2 hneM
  have hn_u1 : ∀ x ∈ ({y1, p1} : Finset (Fin 13)) ∪ {y2, p2}, x ≠ u1 := fun x hx h => by
    rcases mem_union.mp hx with h' | h'
    · exact hu1M (mem_biUnion.mpr ⟨{y1, p1}, he1, h ▸ h'⟩)
    · exact hu1M (mem_biUnion.mpr ⟨{y2, p2}, he2, h ▸ h'⟩)
  have hn_u2 : ∀ x ∈ ({y1, p1} : Finset (Fin 13)) ∪ {y2, p2}, x ≠ u2 := fun x hx h => by
    rcases mem_union.mp hx with h' | h'
    · exact hu2M (mem_biUnion.mpr ⟨{y1, p1}, he1, h ▸ h'⟩)
    · exact hu2M (mem_biUnion.mpr ⟨{y2, p2}, he2, h ▸ h'⟩)
  let base := (M.erase {y1, p1}).erase {y2, p2}
  let M' := insert ({u1, y1} : Finset (Fin 13)) (insert ({u2, y2} : Finset (Fin 13)) (insert ({p1, p2} : Finset (Fin 13)) base))
  have hd_12 : Disjoint ({u1, y1} : Finset (Fin 13)) {u2, y2} := disjoint_left.mpr fun x hx1 hx2 => by
    simp only [mem_insert, mem_singleton] at hx1 hx2
    rcases hx1 with hxu1 | hxy1 <;> rcases hx2 with hxu2 | hxy2
    · exact hu12 (hxu1.symm.trans hxu2)
    · exact hn_u1 y2 (by simp) (hxy2.symm.trans hxu1)
    · exact hn_u2 y1 (by simp) (hxy1.symm.trans hxu2)
    · exact disjoint_left.mp hd12 (by rw [hxy1]; simp : x ∈ ({y1, p1} : Finset (Fin 13))) (by rw [hxy2]; simp)
  have hd_13 : Disjoint ({u1, y1} : Finset (Fin 13)) {p1, p2} := disjoint_left.mpr fun x hx1 hx2 => by
    simp only [mem_insert, mem_singleton] at hx1 hx2
    rcases hx1 with hxu1 | hxy1 <;> rcases hx2 with hxp1 | hxp2
    · exact hn_u1 p1 (by simp) (hxp1.symm.trans hxu1)
    · exact hn_u1 p2 (by simp) (hxp2.symm.trans hxu1)
    · exact h1 (hxy1.symm.trans hxp1)
    · exact disjoint_left.mp hd12 (by rw [hxy1]; simp : x ∈ ({y1, p1} : Finset (Fin 13))) (by rw [hxp2]; simp)
  have hd_23 : Disjoint ({u2, y2} : Finset (Fin 13)) {p1, p2} := disjoint_left.mpr fun x hx1 hx2 => by
    simp only [mem_insert, mem_singleton] at hx1 hx2
    rcases hx1 with hxu2 | hxy2 <;> rcases hx2 with hxp1 | hxp2
    · exact hn_u2 p1 (by simp) (hxp1.symm.trans hxu2)
    · exact hn_u2 p2 (by simp) (hxp2.symm.trans hxu2)
    · exact disjoint_left.mp hd12 (by rw [hxp1]; simp : x ∈ ({y1, p1} : Finset (Fin 13))) (by rw [hxy2]; simp)
    · exact h2 (hxy2.symm.trans hxp2)
  have hd_base : ∀ e' ∈ base, Disjoint e' {u1, y1} ∧ Disjoint e' {u2, y2} ∧ Disjoint e' {p1, p2} := fun e' he' => by
    have hne2 := (mem_erase.mp he').1
    have hne1 := (mem_erase.mp (mem_erase.mp he').2).1
    have he'M := (mem_erase.mp (mem_erase.mp he').2).2
    refine ⟨disjoint_left.mpr fun x hxe' hx => ?_, disjoint_left.mpr fun x hxe' hx => ?_, disjoint_left.mpr fun x hxe' hx => ?_⟩
    · rcases mem_insert.mp hx with hxu1 | hxy1
      · exact hu1M (hxu1 ▸ mem_biUnion.mpr ⟨e', he'M, hxe'⟩)
      · exact disjoint_left.mp (hMm e' he'M {y1, p1} he1 hne1) hxe' (by rw [mem_singleton.mp hxy1]; simp)
    · rcases mem_insert.mp hx with hxu2 | hxy2
      · exact hu2M (hxu2 ▸ mem_biUnion.mpr ⟨e', he'M, hxe'⟩)
      · exact disjoint_left.mp (hMm e' he'M {y2, p2} he2 hne2) hxe' (by rw [mem_singleton.mp hxy2]; simp)
    · rcases mem_insert.mp hx with hxp1 | hxp2
      · exact disjoint_left.mp (hMm e' he'M {y1, p1} he1 hne1) hxe' (by rw [hxp1]; simp)
      · exact disjoint_left.mp (hMm e' he'M {y2, p2} he2 hne2) hxe' (mem_singleton.mp hxp2 ▸ mem_insert_of_mem (mem_singleton_self _))
  have hM'm : ∀ e1' ∈ M', ∀ e2' ∈ M', e1' ≠ e2' → Disjoint e1' e2' := by
    intro e1' h1' e2' h2' hne
    rcases mem_insert.mp h1' with rfl | h1'' <;> rcases mem_insert.mp h2' with rfl | h2''
    · exact absurd rfl hne
    · rcases mem_insert.mp h2'' with rfl | h2'''
      · exact hd_12
      · rcases mem_insert.mp h2''' with rfl | h2''''
        · exact hd_13
        · exact (hd_base e2' h2'''').1.symm
    · rcases mem_insert.mp h1'' with rfl | h1'''
      · exact hd_12.symm
      · rcases mem_insert.mp h1''' with rfl | h1''''
        · exact hd_13.symm
        · exact (hd_base e1' h1'''').1
    · rcases mem_insert.mp h1'' with rfl | h1''' <;> rcases mem_insert.mp h2'' with rfl | h2'''
      · exact absurd rfl hne
      · rcases mem_insert.mp h2''' with rfl | h2''''
        · exact hd_23
        · exact (hd_base e2' h2'''').2.1.symm
      · rcases mem_insert.mp h1''' with rfl | h1''''
        · exact hd_23.symm
        · exact (hd_base e1' h1'''').2.1
      · rcases mem_insert.mp h1''' with rfl | h1'''' <;> rcases mem_insert.mp h2''' with rfl | h2''''
        · exact absurd rfl hne
        · exact (hd_base e2' h2'''').2.2.symm
        · exact (hd_base e1' h1'''').2.2
        · exact hMm e1' (mem_erase.mp (mem_erase.mp h1'''').2).2 e2' (mem_erase.mp (mem_erase.mp h2'''').2).2 hne
  have hle := hMmax M' (insert_subset hu1y1 (insert_subset hu2y2 (insert_subset hp12 (((erase_subset _ _).trans (erase_subset _ _)).trans hME)))) hM'm
  have hbi : M'.biUnion id = insert u1 (insert u2 (M.biUnion id)) := by
    ext x; simp only [M', base, mem_biUnion, mem_insert, mem_erase, id_eq]
    constructor
    · rintro ⟨e', rfl | rfl | rfl | ⟨_, _, he'M⟩, hxe'⟩
      · rcases mem_insert.mp hxe' with rfl | hxy1
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨{y1, p1}, he1, mem_singleton.mp hxy1 ▸ mem_insert_self _ _⟩)
      · rcases mem_insert.mp hxe' with rfl | hxy2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨{y2, p2}, he2, mem_singleton.mp hxy2 ▸ mem_insert_self _ _⟩)
      · rcases mem_insert.mp hxe' with hxp1 | hxp2
        · exact Or.inr (Or.inr ⟨{y1, p1}, he1, hxp1 ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
        · exact Or.inr (Or.inr ⟨{y2, p2}, he2, mem_singleton.mp hxp2 ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
      · exact Or.inr (Or.inr ⟨e', he'M, hxe'⟩)
    · rintro (rfl | rfl | ⟨e', he'M, hxe'⟩)
      · exact ⟨{x, y1}, Or.inl rfl, mem_insert_self _ _⟩
      · exact ⟨{x, y2}, Or.inr (Or.inl rfl), mem_insert_self _ _⟩
      · by_cases h1' : e' = {y1, p1}
        · subst h1'; rcases mem_insert.mp hxe' with rfl | hxp1
          · exact ⟨{u1, x}, Or.inl rfl, mem_insert_of_mem (mem_singleton_self _)⟩
          · exact ⟨{p1, p2}, Or.inr (Or.inr (Or.inl rfl)), by rw [mem_singleton.mp hxp1]; exact mem_insert_self _ _⟩
        · by_cases h2' : e' = {y2, p2}
          · subst h2'; rcases mem_insert.mp hxe' with rfl | hxp2
            · exact ⟨{u2, x}, Or.inr (Or.inl rfl), mem_insert_of_mem (mem_singleton_self _)⟩
            · exact ⟨{p1, p2}, Or.inr (Or.inr (Or.inl rfl)), by rw [mem_singleton.mp hxp2]; exact mem_insert_of_mem (mem_singleton_self _)⟩
          · exact ⟨e', Or.inr (Or.inr (Or.inr ⟨h2', h1', he'M⟩)), hxe'⟩
  rw [hbi, sum_insert (by simp [hu12, hu1M]), sum_insert hu2M] at hle
  omega

/-- Universal two-missed-vertex degree sum bound:
    if `M ⊆ E` maximizes `∑ x ∈ M.biUnion id, wt x`, `u ≠ v` are both missed by `M`,
    and `1 ≤ wt u`, `1 ≤ wt v`, then `deg_E u + deg_E v ≤ 2 * M.card`. -/
lemma matching_miss_two_deg_sum
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (wt : Fin 13 → ℕ)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, wt x ≤ ∑ x ∈ M.biUnion id, wt x)
    (u v : Fin 13) (huv : u ≠ v) (huM : u ∉ M.biUnion id) (hvM : v ∉ M.biUnion id)
    (hwu : 1 ≤ wt u) (hwv : 1 ≤ wt v) :
    (E.filter fun e => u ∈ e).card + (E.filter fun e => v ∈ e).card ≤ 2 * M.card := by
  let Nu : Finset (Fin 13) := (E.filter fun e => u ∈ e).biUnion fun e => e.erase u
  let Nv : Finset (Fin 13) := (E.filter fun e => v ∈ e).biUnion fun e => e.erase v
  have hNu_card : Nu.card = (E.filter fun e => u ∈ e).card := by
    have hsub : ∀ e ∈ E.filter fun e => u ∈ e, ∃ y : Fin 13, y ≠ u ∧ e = {u, y} := fun e he => by
      have he2 := hE2 e (mem_filter.mp he).1; have hue := (mem_filter.mp he).2
      obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hue, he2]; omega : 0 < (e.erase u).card)
      exact ⟨y, (mem_erase.mp hy).1, (eq_of_subset_of_card_le
        (insert_subset hue (singleton_subset_iff.mpr (mem_erase.mp hy).2)) (by rw [he2, card_pair (mem_erase.mp hy).1.symm])).symm⟩
    have hdisj : ((E.filter fun e => u ∈ e) : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e.erase u) := by
      intro e1 h1 e2 h2 hne
      obtain ⟨y1, hy1u, he1⟩ := hsub e1 (mem_coe.mp h1)
      obtain ⟨y2, hy2u, he2⟩ := hsub e2 (mem_coe.mp h2)
      refine disjoint_left.mpr fun x hx1 hx2 => ?_
      dsimp only at hx1 hx2
      rw [he1, erase_insert (by simp [hy1u.symm])] at hx1
      rw [he2, erase_insert (by simp [hy2u.symm])] at hx2
      have : y1 = y2 := (mem_singleton.mp hx1).symm.trans (mem_singleton.mp hx2)
      exact hne (by rw [he1, he2, this])
    rw [card_biUnion hdisj]
    calc ∑ e ∈ E.filter fun e => u ∈ e, (e.erase u).card
        = ∑ _e ∈ E.filter fun e => u ∈ e, 1 := sum_congr rfl fun e he => by
            rw [card_erase_of_mem (mem_filter.mp he).2, hE2 e (mem_filter.mp he).1]
      _ = (E.filter fun e => u ∈ e).card := by simp
  have hNv_card : Nv.card = (E.filter fun e => v ∈ e).card := by
    have hsub : ∀ e ∈ E.filter fun e => v ∈ e, ∃ y : Fin 13, y ≠ v ∧ e = {v, y} := fun e he => by
      have he2 := hE2 e (mem_filter.mp he).1; have hve := (mem_filter.mp he).2
      obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hve, he2]; omega : 0 < (e.erase v).card)
      exact ⟨y, (mem_erase.mp hy).1, (eq_of_subset_of_card_le
        (insert_subset hve (singleton_subset_iff.mpr (mem_erase.mp hy).2)) (by rw [he2, card_pair (mem_erase.mp hy).1.symm])).symm⟩
    have hdisj : ((E.filter fun e => v ∈ e) : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e.erase v) := by
      intro e1 h1 e2 h2 hne
      obtain ⟨y1, hy1v, he1⟩ := hsub e1 (mem_coe.mp h1)
      obtain ⟨y2, hy2v, he2⟩ := hsub e2 (mem_coe.mp h2)
      refine disjoint_left.mpr fun x hx1 hx2 => ?_
      dsimp only at hx1 hx2
      rw [he1, erase_insert (by simp [hy1v.symm])] at hx1
      rw [he2, erase_insert (by simp [hy2v.symm])] at hx2
      have : y1 = y2 := (mem_singleton.mp hx1).symm.trans (mem_singleton.mp hx2)
      exact hne (by rw [he1, he2, this])
    rw [card_biUnion hdisj]
    calc ∑ e ∈ E.filter fun e => v ∈ e, (e.erase v).card
        = ∑ _e ∈ E.filter fun e => v ∈ e, 1 := sum_congr rfl fun e he => by
            rw [card_erase_of_mem (mem_filter.mp he).2, hE2 e (mem_filter.mp he).1]
      _ = (E.filter fun e => v ∈ e).card := by simp
  have hNu_sub : Nu ⊆ M.biUnion id := fun y hy => by
    obtain ⟨e, he, hye⟩ := mem_biUnion.mp hy
    have heE := (mem_filter.mp he).1; have hue := (mem_filter.mp he).2
    have hyu := (mem_erase.mp hye).1; have hye' := (mem_erase.mp hye).2
    have he_eq : e = {u, y} := (eq_of_subset_of_card_le
      (insert_subset hue (singleton_subset_iff.mpr hye')) (by rw [hE2 e heE, card_pair hyu.symm])).symm
    by_contra hyM
    exact matching_not_edge_of_both_missed E hE2 wt M hME hMm hMmax u y hyu.symm huM hyM (Or.inl hwu) (he_eq ▸ heE)
  have hNv_sub : Nv ⊆ M.biUnion id := fun y hy => by
    obtain ⟨e, he, hye⟩ := mem_biUnion.mp hy
    have heE := (mem_filter.mp he).1; have hve := (mem_filter.mp he).2
    have hyv := (mem_erase.mp hye).1; have hye' := (mem_erase.mp hye).2
    have he_eq : e = {v, y} := (eq_of_subset_of_card_le
      (insert_subset hve (singleton_subset_iff.mpr hye')) (by rw [hE2 e heE, card_pair hyv.symm])).symm
    by_contra hyM
    exact matching_not_edge_of_both_missed E hE2 wt M hME hMm hMmax v y hyv.symm hvM hyM (Or.inl hwv) (he_eq ▸ heE)
  have hNu_eq : Nu = M.biUnion fun e => e ∩ Nu := by
    ext y; simp only [mem_biUnion, mem_inter]
    exact ⟨fun hy => let ⟨e, heM, hye⟩ := mem_biUnion.mp (hNu_sub hy); ⟨e, heM, hye, hy⟩, fun ⟨_, _, _, hy⟩ => hy⟩
  have hNv_eq : Nv = M.biUnion fun e => e ∩ Nv := by
    ext y; simp only [mem_biUnion, mem_inter]
    exact ⟨fun hy => let ⟨e, heM, hye⟩ := mem_biUnion.mp (hNv_sub hy); ⟨e, heM, hye, hy⟩, fun ⟨_, _, _, hy⟩ => hy⟩
  have hpwu : (M : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ Nu) := fun e1 h1 e2 h2 hne =>
    (hMm e1 (mem_coe.mp h1) e2 (mem_coe.mp h2) hne).mono inter_subset_left inter_subset_left
  have hpwv : (M : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ Nv) := fun e1 h1 e2 h2 hne =>
    (hMm e1 (mem_coe.mp h1) e2 (mem_coe.mp h2) hne).mono inter_subset_left inter_subset_left
  have hNu_edge : ∀ y ∈ Nu, ({u, y} : Finset (Fin 13)) ∈ E := fun y hy => by
    obtain ⟨e, he, hye⟩ := mem_biUnion.mp hy
    have heE := (mem_filter.mp he).1; have hue := (mem_filter.mp he).2
    have hyu := (mem_erase.mp hye).1; have hye' := (mem_erase.mp hye).2
    have he_eq : e = {u, y} := (eq_of_subset_of_card_le
      (insert_subset hue (singleton_subset_iff.mpr hye')) (by rw [hE2 e heE, card_pair hyu.symm])).symm
    exact he_eq ▸ heE
  have hNv_edge : ∀ y ∈ Nv, ({v, y} : Finset (Fin 13)) ∈ E := fun y hy => by
    obtain ⟨e, he, hye⟩ := mem_biUnion.mp hy
    have heE := (mem_filter.mp he).1; have hve := (mem_filter.mp he).2
    have hyv := (mem_erase.mp hye).1; have hye' := (mem_erase.mp hye).2
    have he_eq : e = {v, y} := (eq_of_subset_of_card_le
      (insert_subset hve (singleton_subset_iff.mpr hye')) (by rw [hE2 e heE, card_pair hyv.symm])).symm
    exact he_eq ▸ heE
  have hper_e : ∀ e ∈ M, (e ∩ Nu).card + (e ∩ Nv).card ≤ 2 := fun e heM => by
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hE2 e (hME heM))
    by_cases ha_u : a ∈ Nu <;> by_cases hb_u : b ∈ Nu <;> by_cases ha_v : a ∈ Nv <;> by_cases hb_v : b ∈ Nv
    · exfalso; exact matching_not_opposite_ends E wt M hME hMm hMmax u v a b huv hab huM hvM heM (Or.inl hwu) (hNu_edge a ha_u) (hNv_edge b hb_v)
    · exfalso; exact matching_not_opposite_ends E wt M hME hMm hMmax u v b a huv hab.symm huM hvM (by rwa [pair_comm]) (Or.inl hwu) (hNu_edge b hb_u) (hNv_edge a ha_v)
    · exfalso; exact matching_not_opposite_ends E wt M hME hMm hMmax u v a b huv hab huM hvM heM (Or.inl hwu) (hNu_edge a ha_u) (hNv_edge b hb_v)
    · have h1 : ({a, b} : Finset (Fin 13)) ∩ Nu ⊆ {a, b} := inter_subset_left
      have h2 : ({a, b} : Finset (Fin 13)) ∩ Nv = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxb
        · exact ha_v (mem_inter.mp hx).2
        · exact hb_v (mem_singleton.mp hxb ▸ (mem_inter.mp hx).2)
      rw [h2, card_empty]; exact (card_le_card h1).trans (by rw [card_pair hab])
    · exfalso; exact matching_not_opposite_ends E wt M hME hMm hMmax u v a b huv hab huM hvM heM (Or.inl hwu) (hNu_edge a ha_u) (hNv_edge b hb_v)
    · have h1 : ({a, b} : Finset (Fin 13)) ∩ Nu = {a} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hx⟩ => h.resolve_right (fun hb => hb_u (hb ▸ hx)), fun h => ⟨Or.inl h, h ▸ ha_u⟩⟩
      have h2 : ({a, b} : Finset (Fin 13)) ∩ Nv = {a} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hx⟩ => h.resolve_right (fun hb => hb_v (hb ▸ hx)), fun h => ⟨Or.inl h, h ▸ ha_v⟩⟩
      rw [h1, h2, card_singleton]
    · exfalso; exact matching_not_opposite_ends E wt M hME hMm hMmax u v a b huv hab huM hvM heM (Or.inl hwu) (hNu_edge a ha_u) (hNv_edge b hb_v)
    · have h1 : ({a, b} : Finset (Fin 13)) ∩ Nu = {a} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hx⟩ => h.resolve_right (fun hb => hb_u (hb ▸ hx)), fun h => ⟨Or.inl h, h ▸ ha_u⟩⟩
      have h2 : ({a, b} : Finset (Fin 13)) ∩ Nv = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxb
        · exact ha_v (mem_inter.mp hx).2
        · exact hb_v (mem_singleton.mp hxb ▸ (mem_inter.mp hx).2)
      rw [h1, h2, card_singleton, card_empty]; omega
    · exfalso; exact matching_not_opposite_ends E wt M hME hMm hMmax u v b a huv hab.symm huM hvM (by rwa [pair_comm]) (Or.inl hwu) (hNu_edge b hb_u) (hNv_edge a ha_v)
    · exfalso; exact matching_not_opposite_ends E wt M hME hMm hMmax u v b a huv hab.symm huM hvM (by rwa [pair_comm]) (Or.inl hwu) (hNu_edge b hb_u) (hNv_edge a ha_v)
    · have h1 : ({a, b} : Finset (Fin 13)) ∩ Nu = {b} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hx⟩ => h.resolve_left (fun ha => ha_u (ha ▸ hx)), fun h => ⟨Or.inr h, h ▸ hb_u⟩⟩
      have h2 : ({a, b} : Finset (Fin 13)) ∩ Nv = {b} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hx⟩ => h.resolve_left (fun ha => ha_v (ha ▸ hx)), fun h => ⟨Or.inr h, h ▸ hb_v⟩⟩
      rw [h1, h2, card_singleton]
    · have h1 : ({a, b} : Finset (Fin 13)) ∩ Nu = {b} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hx⟩ => h.resolve_left (fun ha => ha_u (ha ▸ hx)), fun h => ⟨Or.inr h, h ▸ hb_u⟩⟩
      have h2 : ({a, b} : Finset (Fin 13)) ∩ Nv = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxb
        · exact ha_v (mem_inter.mp hx).2
        · exact hb_v (mem_singleton.mp hxb ▸ (mem_inter.mp hx).2)
      rw [h1, h2, card_singleton, card_empty]; omega
    · have h1 : ({a, b} : Finset (Fin 13)) ∩ Nu = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxb
        · exact ha_u (mem_inter.mp hx).2
        · exact hb_u (mem_singleton.mp hxb ▸ (mem_inter.mp hx).2)
      rw [h1, card_empty, zero_add]; exact (card_le_card inter_subset_left).trans (by rw [card_pair hab])
    · have h1 : ({a, b} : Finset (Fin 13)) ∩ Nu = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxb
        · exact ha_u (mem_inter.mp hx).2
        · exact hb_u (mem_singleton.mp hxb ▸ (mem_inter.mp hx).2)
      rw [h1, card_empty, zero_add]; exact (card_le_card inter_subset_left).trans (by rw [card_pair hab])
    · have h1 : ({a, b} : Finset (Fin 13)) ∩ Nu = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxb
        · exact ha_u (mem_inter.mp hx).2
        · exact hb_u (mem_singleton.mp hxb ▸ (mem_inter.mp hx).2)
      rw [h1, card_empty, zero_add]; exact (card_le_card inter_subset_left).trans (by rw [card_pair hab])
    · have h1 : ({a, b} : Finset (Fin 13)) ∩ Nu = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxb
        · exact ha_u (mem_inter.mp hx).2
        · exact hb_u (mem_singleton.mp hxb ▸ (mem_inter.mp hx).2)
      have h2 : ({a, b} : Finset (Fin 13)) ∩ Nv = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxb
        · exact ha_v (mem_inter.mp hx).2
        · exact hb_v (mem_singleton.mp hxb ▸ (mem_inter.mp hx).2)
      rw [h1, h2, card_empty]; omega
  rw [← hNu_card, ← hNv_card, hNu_eq, hNv_eq, card_biUnion hpwu, card_biUnion hpwv, ← sum_add_distrib]
  calc ∑ e ∈ M, ((e ∩ Nu).card + (e ∩ Nv).card) ≤ ∑ _e ∈ M, 2 := sum_le_sum hper_e
    _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]

set_option maxHeartbeats 600000 in
/-- Exact 7-vertex characterization when a max-weight matching `M` misses `≥ 2` vertices of `U`:
    every missed vertex has `deg = 2`, `|M| = 2`, `|{x ∈ U | deg x = 2}| ≥ |U \ V(M)| + 2`,
    and EITHER `U` contains a 4-independent set in `E` OR `|U| = 6 ∧ |U \ V(M)| = 2 ∧ ∀ x ∈ U, deg x = 2`. -/
lemma matching_cover_7_miss_ge2
    (W : Finset (Fin 13)) (hW7 : W.card = 7)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (wt : Fin 13 → ℕ) (W0 : ℕ) (hW0 : 1 ≤ W0)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, wt x ≤ ∑ x ∈ M.biUnion id, wt x)
    (U : Finset (Fin 13)) (hUW : U ⊆ W) (hU_def : U = W.filter fun x => W0 ≤ wt x)
    (hdeg2 : ∀ x ∈ U, 2 ≤ (E.filter fun e => x ∈ e).card)
    (hmiss2 : 2 ≤ (U \ M.biUnion id).card) :
    M.card = 2 ∧
    (∀ u ∈ U \ M.biUnion id, (E.filter fun e => u ∈ e).card = 2) ∧
    (U \ M.biUnion id).card + 2 ≤ (U.filter fun x => (E.filter fun e => x ∈ e).card = 2).card ∧
    ((∃ A ⊆ U, A.card = 4 ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ({x, y} : Finset (Fin 13)) ∉ E) ∨
     (U.card = 6 ∧ (U \ M.biUnion id).card = 2 ∧ ∀ x ∈ U, (E.filter fun e => x ∈ e).card = 2)) := by
  have hVM_sub : M.biUnion id ⊆ W := fun x hx => by
    obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact hEW e (hME heM) hxe
  have hVM_card : (M.biUnion id).card = 2 * M.card := by
    have hpw : (M : Set (Finset (Fin 13))).PairwiseDisjoint id := fun e1 h1 e2 h2 hne =>
      hMm e1 (mem_coe.mp h1) e2 (mem_coe.mp h2) hne
    rw [card_biUnion hpw]
    calc ∑ e ∈ M, e.card = ∑ _e ∈ M, 2 := sum_congr rfl fun e he => hE2 e (hME he)
      _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hM_le2 : M.card ≤ 2 := by
    have hdisj : Disjoint (M.biUnion id) (U \ M.biUnion id) := disjoint_sdiff
    have hun : (M.biUnion id ∪ (U \ M.biUnion id)).card ≤ W.card :=
      card_le_card (union_subset hVM_sub (sdiff_subset.trans hUW))
    rw [card_union_of_disjoint hdisj, hVM_card, hW7] at hun; omega
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (U \ M.biUnion id).card)
  have hu1U := (mem_sdiff.mp hu1).1; have hu1M := (mem_sdiff.mp hu1).2
  have hu2U := (mem_sdiff.mp hu2).1; have hu2M := (mem_sdiff.mp hu2).2
  have hwt_of_U : ∀ x ∈ U, W0 ≤ wt x := fun x hx =>
    (mem_filter.mp (show x ∈ W.filter fun y => W0 ≤ wt y from hU_def ▸ hx)).2
  have hwu1 : W0 ≤ wt u1 := hwt_of_U u1 hu1U
  have hwu2 : W0 ≤ wt u2 := hwt_of_U u2 hu2U
  have hsum12 := matching_miss_two_deg_sum E hE2 wt M hME hMm hMmax u1 u2 hu12 hu1M hu2M (hW0.trans hwu1) (hW0.trans hwu2)
  have hd1 := hdeg2 u1 hu1U; have hd2 := hdeg2 u2 hu2U
  have hM2 : M.card = 2 := by omega
  have hall_miss_deg2 : ∀ u ∈ U \ M.biUnion id, (E.filter fun e => u ∈ e).card = 2 := by
    intro u hu
    have huU := (mem_sdiff.mp hu).1; have huM := (mem_sdiff.mp hu).2
    have hwu : W0 ≤ wt u := hwt_of_U u huU
    have hdu := hdeg2 u huU
    by_cases h1 : u = u1
    · subst h1; omega
    · have hs := matching_miss_two_deg_sum E hE2 wt M hME hMm hMmax u u1 h1 huM hu1M (hW0.trans hwu) (hW0.trans hwu1)
      omega
  obtain ⟨e1, e2, he12, hMeq⟩ := card_eq_two.mp hM2
  have he1M : e1 ∈ M := hMeq.symm ▸ mem_insert_self _ _
  have he2M : e2 ∈ M := hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨a1, b1, hab1, he1_eq⟩ := card_eq_two.mp (hE2 e1 (hME he1M))
  obtain ⟨a2, b2, hab2, he2_eq⟩ := card_eq_two.mp (hE2 e2 (hME he2M))
  have hd_e12 : Disjoint ({a1, b1} : Finset (Fin 13)) {a2, b2} := he1_eq ▸ he2_eq ▸ hMm e1 he1M e2 he2M he12
  have he1M' : ({a1, b1} : Finset (Fin 13)) ∈ M := he1_eq ▸ he1M
  have he2M' : ({a2, b2} : Finset (Fin 13)) ∈ M := he2_eq ▸ he2M
  have hVM_eq : M.biUnion id = {a1, b1, a2, b2} := by
    rw [hMeq, biUnion_insert, singleton_biUnion, id_eq, id_eq, he1_eq, he2_eq]
    ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
  -- Helper: any neighbor of any missed u ∈ U \ V(M) lies in V(M) and its M-partner is in U
  have hnb_prop : ∀ u ∈ U \ M.biUnion id, ∀ y : Fin 13, ({u, y} : Finset (Fin 13)) ∈ E →
      y ∈ ({a1, b1, a2, b2} : Finset (Fin 13)) := fun u hu y huy => by
    have huU := (mem_sdiff.mp hu).1; have huM := (mem_sdiff.mp hu).2
    have hwu : W0 ≤ wt u := hwt_of_U u huU
    have hyu : y ≠ u := fun h => by have := hE2 _ huy; rw [h, pair_eq_singleton, card_singleton] at this; omega
    by_contra hyM
    exact matching_not_edge_of_both_missed E hE2 wt M hME hMm hMmax u y hyu.symm huM (hVM_eq.symm ▸ hyM) (Or.inl (hW0.trans hwu)) huy
  have hdeg_eq_nb : ∀ x : Fin 13, (E.filter fun e => x ∈ e).card = (W.filter fun y => y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ E).card := by
    intro x
    have hbij : (E.filter fun e => x ∈ e) = (W.filter fun y => y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ E).image (fun y => ({x, y} : Finset (Fin 13))) := by
      ext e; simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨heE, hxe⟩
        have he2 := hE2 e heE
        obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hxe, he2]; omega : 0 < (e.erase x).card)
        have hyx := (mem_erase.mp hy).1; have hye := (mem_erase.mp hy).2
        have heq : e = {x, y} := (eq_of_subset_of_card_le
          (insert_subset hxe (singleton_subset_iff.mpr hye)) (by rw [he2, card_pair hyx.symm])).symm
        exact ⟨y, ⟨hEW e heE hye, hyx, heq ▸ heE⟩, heq.symm⟩
      · rintro ⟨y, ⟨_, _, hxyE⟩, rfl⟩; exact ⟨hxyE, mem_insert_self _ _⟩
    rw [hbij, card_image_of_injOn]
    intro y1 h1 y2 h2 heq
    have h1' := (mem_filter.mp (mem_coe.mp h1)).2.1
    dsimp only at heq
    have hy1_in : y1 ∈ ({x, y2} : Finset (Fin 13)) := by rw [← heq]; simp
    rcases mem_insert.mp hy1_in with h | h
    · exact absurd h h1'
    · exact mem_singleton.mp h
  -- Analyze where u1's 2 neighbors land in {a1, b1} and {a2, b2}!
  have hnb_u1 : (W.filter fun y => y ≠ u1 ∧ ({u1, y} : Finset (Fin 13)) ∈ E).card = 2 := by
    rw [← hdeg_eq_nb]; exact hall_miss_deg2 u1 hu1
  have hnb_u2 : (W.filter fun y => y ≠ u2 ∧ ({u2, y} : Finset (Fin 13)) ∈ E).card = 2 := by
    rw [← hdeg_eq_nb]; exact hall_miss_deg2 u2 hu2
  have hcase1 : ∀ (y1 p1 y2 p2 : Fin 13), y1 ≠ p1 → y2 ≠ p2 →
      ({y1, p1} : Finset (Fin 13)) ∈ M → ({y2, p2} : Finset (Fin 13)) ∈ M →
      ({y1, p1} : Finset (Fin 13)) ≠ {y2, p2} →
      ({u1, y1} : Finset (Fin 13)) ∈ E → ({u1, y2} : Finset (Fin 13)) ∈ E →
      ({u2, y1} : Finset (Fin 13)) ∈ E → ({u2, y2} : Finset (Fin 13)) ∈ E →
      (U \ M.biUnion id).card + 2 ≤ (U.filter fun x => (E.filter fun e => x ∈ e).card = 2).card ∧
      (∃ A ⊆ U, A.card = 4 ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ({x, y} : Finset (Fin 13)) ∉ E) := by
    intro y1 p1 y2 p2 hyp1 hyp2 he1' he2' hne12 hu1y1 hu1y2 hu2y1 hu2y2
    have hdj := hMm _ he1' _ he2' hne12
    have hp1U : p1 ∈ U := hU_def.symm ▸ mem_filter.mpr ⟨hEW _ (hME he1') (mem_insert_of_mem (mem_singleton_self _)),
      hwu1.trans (matching_weight_partner_ge E wt M hME hMm hMmax u1 y1 p1 hyp1 hu1M he1' hu1y1)⟩
    have hp2U : p2 ∈ U := hU_def.symm ▸ mem_filter.mpr ⟨hEW _ (hME he2') (mem_insert_of_mem (mem_singleton_self _)),
      hwu1.trans (matching_weight_partner_ge E wt M hME hMm hMmax u1 y2 p2 hyp2 hu1M he2' hu1y2)⟩
    have hp1_deg2 : (E.filter fun e => p1 ∈ e).card = 2 := by
      have hge := hdeg2 p1 hp1U
      rw [hdeg_eq_nb] at hge ⊢
      have hsub : W.filter (fun y => y ≠ p1 ∧ ({p1, y} : Finset (Fin 13)) ∈ E) ⊆ {y1, y2} := by
        intro y hy
        have hyW := (mem_filter.mp hy).1; have hyp := (mem_filter.mp hy).2.1; have hp1y := (mem_filter.mp hy).2.2
        by_contra hyn
        have hy_n1 : y ≠ y1 := fun h => hyn (h ▸ mem_insert_self _ _)
        have hy_n2 : y ≠ y2 := fun h => hyn (h ▸ mem_insert_of_mem (mem_singleton_self _))
        by_cases hyM : y ∈ M.biUnion id
        · have hy4 : y ∈ ({y1, p1} : Finset (Fin 13)) ∪ {y2, p2} := by
            have hMeq' : M = {{y1, p1}, {y2, p2}} := (eq_of_subset_of_card_le
              (insert_subset he1' (singleton_subset_iff.mpr he2')) (by rw [hM2, card_pair hne12])).symm
            rw [hMeq', biUnion_insert, singleton_biUnion, id_eq, id_eq] at hyM; exact hyM
          have hyp2' : y = p2 := by
            simp only [mem_union, mem_insert, mem_singleton] at hy4
            rcases hy4 with (h | h) | (h | h)
            · exact absurd h hy_n1
            · exact absurd h hyp
            · exact absurd h hy_n2
            · exact h
          subst hyp2'
          exact matching_augment_three_false E wt M hME hMm hMmax u1 u2 y1 p1 y2 y hu12 hne12 hu1M hu2M (Or.inl (hW0.trans hwu1))
            he1' he2' hyp1 hyp2 hu1y1 hu2y2 hp1y
        · by_cases hyu1 : y = u1
          · rw [hyu1] at hp1y
            exact matching_not_opposite_ends E wt M hME hMm hMmax u1 u2 p1 y1 hu12 hyp1.symm hu1M hu2M
              (by rw [pair_comm]; exact he1') (Or.inl (hW0.trans hwu1)) (by rw [pair_comm]; exact hp1y) hu2y1
          · exact matching_not_opposite_ends E wt M hME hMm hMmax u1 y y1 p1 (Ne.symm hyu1) hyp1 hu1M hyM
              he1' (Or.inl (hW0.trans hwu1)) hu1y1 (by rw [pair_comm]; exact hp1y)
      have hle := (card_le_card hsub).trans (card_le_two)
      omega
    have hp2_deg2 : (E.filter fun e => p2 ∈ e).card = 2 := by
      have hge := hdeg2 p2 hp2U
      rw [hdeg_eq_nb] at hge ⊢
      have hsub : W.filter (fun y => y ≠ p2 ∧ ({p2, y} : Finset (Fin 13)) ∈ E) ⊆ {y1, y2} := by
        intro y hy
        have hyp := (mem_filter.mp hy).2.1; have hp2y := (mem_filter.mp hy).2.2
        by_contra hyn
        have hy_n1 : y ≠ y1 := fun h => hyn (h ▸ mem_insert_self _ _)
        have hy_n2 : y ≠ y2 := fun h => hyn (h ▸ mem_insert_of_mem (mem_singleton_self _))
        by_cases hyM : y ∈ M.biUnion id
        · have hy4 : y ∈ ({y1, p1} : Finset (Fin 13)) ∪ {y2, p2} := by
            have hMeq' : M = {{y1, p1}, {y2, p2}} := (eq_of_subset_of_card_le
              (insert_subset he1' (singleton_subset_iff.mpr he2')) (by rw [hM2, card_pair hne12])).symm
            rw [hMeq', biUnion_insert, singleton_biUnion, id_eq, id_eq] at hyM; exact hyM
          have hyp1' : y = p1 := by
            simp only [mem_union, mem_insert, mem_singleton] at hy4
            rcases hy4 with (h | h) | (h | h)
            · exact absurd h hy_n1
            · exact h
            · exact absurd h hy_n2
            · exact absurd h hyp
          subst hyp1'
          exact matching_augment_three_false E wt M hME hMm hMmax u1 u2 y1 y y2 p2 hu12 hne12 hu1M hu2M (Or.inl (hW0.trans hwu1))
            he1' he2' hyp1 hyp2 hu1y1 hu2y2 (by rw [pair_comm]; exact hp2y)
        · by_cases hyu1 : y = u1
          · rw [hyu1] at hp2y
            exact matching_not_opposite_ends E wt M hME hMm hMmax u1 u2 p2 y2 hu12 hyp2.symm hu1M hu2M
              (by rw [pair_comm]; exact he2') (Or.inl (hW0.trans hwu1)) (by rw [pair_comm]; exact hp2y) hu2y2
          · exact matching_not_opposite_ends E wt M hME hMm hMmax u1 y y2 p2 (Ne.symm hyu1) hyp2 hu1M hyM
              he2' (Or.inl (hW0.trans hwu1)) hu1y2 (by rw [pair_comm]; exact hp2y)
      have hle := (card_le_card hsub).trans (card_le_two)
      omega
    have hp12 : p1 ≠ p2 := fun h => disjoint_left.mp hdj (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hp1M : p1 ∈ M.biUnion id := mem_biUnion.mpr ⟨{y1, p1}, he1', mem_insert_of_mem (mem_singleton_self _)⟩
    have hp2M : p2 ∈ M.biUnion id := mem_biUnion.mpr ⟨{y2, p2}, he2', mem_insert_of_mem (mem_singleton_self _)⟩
    refine ⟨?_, ?_⟩
    · have hsub : (U \ M.biUnion id) ∪ {p1, p2} ⊆ U.filter fun x => (E.filter fun e => x ∈ e).card = 2 := by
        intro x hx; rcases mem_union.mp hx with h | h
        · exact mem_filter.mpr ⟨(mem_sdiff.mp h).1, hall_miss_deg2 x h⟩
        · rcases mem_insert.mp h with rfl | h2'
          · exact mem_filter.mpr ⟨hp1U, hp1_deg2⟩
          · rw [mem_singleton.mp h2']; exact mem_filter.mpr ⟨hp2U, hp2_deg2⟩
      have hdj_p : Disjoint (U \ M.biUnion id) {p1, p2} := disjoint_left.mpr fun x hx1 hx2 => by
        rcases mem_insert.mp hx2 with rfl | h2'
        · exact (mem_sdiff.mp hx1).2 hp1M
        · exact (mem_sdiff.mp hx1).2 (mem_singleton.mp h2' ▸ hp2M)
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdj_p, card_pair hp12] at hc; exact hc
    · refine ⟨{u1, u2, p1, p2}, ?_, ?_, ?_⟩
      · exact insert_subset hu1U (insert_subset hu2U (insert_subset hp1U (singleton_subset_iff.mpr hp2U)))
      · have h1 : u1 ≠ p1 := fun h => hu1M (h ▸ hp1M)
        have h2 : u1 ≠ p2 := fun h => hu1M (h ▸ hp2M)
        have h3 : u2 ≠ p1 := fun h => hu2M (h ▸ hp1M)
        have h4 : u2 ≠ p2 := fun h => hu2M (h ▸ hp2M)
        rw [card_insert_of_notMem (by simp [hu12, h1, h2]), card_insert_of_notMem (by simp [h3, h4]), card_pair hp12]
      · intro x hx y hy hxy heE
        have hnp : ∀ u ∈ ({u1, u2} : Finset (Fin 13)), ∀ p ∈ ({p1, p2} : Finset (Fin 13)), ({u, p} : Finset (Fin 13)) ∉ E := by
          intro u hu p hp hup
          simp only [mem_insert, mem_singleton] at hu hp
          rcases hu with h1u | h2u <;> rcases hp with h1p | h2p
          · rw [h1u, h1p] at hup
            exact matching_not_opposite_ends E wt M hME hMm hMmax u1 u2 p1 y1 hu12 hyp1.symm hu1M hu2M (by rw [pair_comm]; exact he1') (Or.inl (hW0.trans hwu1)) hup hu2y1
          · rw [h1u, h2p] at hup
            exact matching_not_opposite_ends E wt M hME hMm hMmax u1 u2 p2 y2 hu12 hyp2.symm hu1M hu2M (by rw [pair_comm]; exact he2') (Or.inl (hW0.trans hwu1)) hup hu2y2
          · rw [h2u, h1p] at hup
            exact matching_not_opposite_ends E wt M hME hMm hMmax u2 u1 p1 y1 hu12.symm hyp1.symm hu2M hu1M (by rw [pair_comm]; exact he1') (Or.inl (hW0.trans hwu2)) hup hu1y1
          · rw [h2u, h2p] at hup
            exact matching_not_opposite_ends E wt M hME hMm hMmax u2 u1 p2 y2 hu12.symm hyp2.symm hu2M hu1M (by rw [pair_comm]; exact he2') (Or.inl (hW0.trans hwu2)) hup hu1y2
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] at hxy heE
        · exact hxy rfl
        · exact matching_not_edge_of_both_missed E hE2 wt M hME hMm hMmax u1 u2 hu12 hu1M hu2M (Or.inl (hW0.trans hwu1)) heE
        · exact hnp u1 (by simp) p1 (by simp) heE
        · exact hnp u1 (by simp) p2 (by simp) heE
        · exact matching_not_edge_of_both_missed E hE2 wt M hME hMm hMmax u2 u1 hu12.symm hu2M hu1M (Or.inl (hW0.trans hwu2)) heE
        · exact hxy rfl
        · exact hnp u2 (by simp) p1 (by simp) heE
        · exact hnp u2 (by simp) p2 (by simp) heE
        · exact hnp u1 (by simp) p1 (by simp) (by rw [pair_comm]; exact heE)
        · exact hnp u2 (by simp) p1 (by simp) (by rw [pair_comm]; exact heE)
        · exact hxy rfl
        · exact matching_augment_three_false E wt M hME hMm hMmax u1 u2 y1 p1 y2 p2 hu12 hne12 hu1M hu2M (Or.inl (hW0.trans hwu1))
            he1' he2' hyp1 hyp2 hu1y1 hu2y2 heE
        · exact hnp u1 (by simp) p2 (by simp) (by rw [pair_comm]; exact heE)
        · exact hnp u2 (by simp) p2 (by simp) (by rw [pair_comm]; exact heE)
        · exact matching_augment_three_false E wt M hME hMm hMmax u1 u2 y1 p1 y2 p2 hu12 hne12 hu1M hu2M (Or.inl (hW0.trans hwu1))
            he1' he2' hyp1 hyp2 hu1y1 hu2y2 (by rw [pair_comm]; exact heE)
        · exact hxy rfl
  -- Helper for Case 2: u1 hits both ends of e1 = {a1, b1}, u2 hits both ends of e2 = {a2, b2}!
  have hcase2 : ∀ (c1 d1 c2 d2 : Fin 13), c1 ≠ d1 → c2 ≠ d2 →
      ({c1, d1} : Finset (Fin 13)) ∈ M → ({c2, d2} : Finset (Fin 13)) ∈ M →
      ({c1, d1} : Finset (Fin 13)) ≠ {c2, d2} →
      ({u1, c1} : Finset (Fin 13)) ∈ E → ({u1, d1} : Finset (Fin 13)) ∈ E →
      ({u2, c2} : Finset (Fin 13)) ∈ E → ({u2, d2} : Finset (Fin 13)) ∈ E →
      (U \ M.biUnion id).card + 2 ≤ (U.filter fun x => (E.filter fun e => x ∈ e).card = 2).card ∧
      (U.card = 6 ∧ (U \ M.biUnion id).card = 2 ∧ ∀ x ∈ U, (E.filter fun e => x ∈ e).card = 2) := by
    intro c1 d1 c2 d2 hcd1 hcd2 he1' he2' hne12 hu1c1 hu1d1 hu2c2 hu2d2
    have hdj := hMm _ he1' _ he2' hne12
    have hc1U : c1 ∈ U := hU_def.symm ▸ mem_filter.mpr ⟨hEW _ (hME he1') (mem_insert_self _ _),
      hwu1.trans (matching_weight_partner_ge E wt M hME hMm hMmax u1 d1 c1 hcd1.symm hu1M (by rw [pair_comm]; exact he1') hu1d1)⟩
    have hd1U : d1 ∈ U := hU_def.symm ▸ mem_filter.mpr ⟨hEW _ (hME he1') (mem_insert_of_mem (mem_singleton_self _)),
      hwu1.trans (matching_weight_partner_ge E wt M hME hMm hMmax u1 c1 d1 hcd1 hu1M he1' hu1c1)⟩
    have hc2U : c2 ∈ U := hU_def.symm ▸ mem_filter.mpr ⟨hEW _ (hME he2') (mem_insert_self _ _),
      hwu2.trans (matching_weight_partner_ge E wt M hME hMm hMmax u2 d2 c2 hcd2.symm hu2M (by rw [pair_comm]; exact he2') hu2d2)⟩
    have hd2U : d2 ∈ U := hU_def.symm ▸ mem_filter.mpr ⟨hEW _ (hME he2') (mem_insert_of_mem (mem_singleton_self _)),
      hwu2.trans (matching_weight_partner_ge E wt M hME hMm hMmax u2 c2 d2 hcd2 hu2M he2' hu2c2)⟩
    have hMeq' : M = {{c1, d1}, {c2, d2}} := (eq_of_subset_of_card_le
      (insert_subset he1' (singleton_subset_iff.mpr he2')) (by rw [hM2, card_pair hne12])).symm
    have hVM_eq' : M.biUnion id = {c1, d1, c2, d2} := by
      rw [hMeq', biUnion_insert, singleton_biUnion, id_eq, id_eq]; ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
    -- No third vertex u3 ∈ U \ V(M) can exist!
    have hmiss_eq2 : (U \ M.biUnion id).card = 2 := by
      by_contra hne
      have hge3 : 3 ≤ (U \ M.biUnion id).card := by omega
      have hpos : 0 < (((U \ M.biUnion id).erase u1).erase u2).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2⟩), card_erase_of_mem hu1]; omega
      obtain ⟨u3, hu3'⟩ := card_pos.mp hpos
      have hu32 : u3 ≠ u2 := (mem_erase.mp hu3').1
      have hu31 : u3 ≠ u1 := (mem_erase.mp (mem_erase.mp hu3').2).1
      have hu3 := (mem_erase.mp (mem_erase.mp hu3').2).2
      have hu3U := (mem_sdiff.mp hu3).1; have hu3M := (mem_sdiff.mp hu3).2
      have hwu3 : W0 ≤ wt u3 := hwt_of_U u3 hu3U
      have hnb3 : 0 < (W.filter fun y => y ≠ u3 ∧ ({u3, y} : Finset (Fin 13)) ∈ E).card := by
        rw [← hdeg_eq_nb]; have := hdeg2 u3 hu3U; omega
      obtain ⟨y, hy⟩ := card_pos.mp hnb3
      have hu3y := (mem_filter.mp hy).2.2
      have hyM : y ∈ M.biUnion id := by
        by_contra hyn
        exact matching_not_edge_of_both_missed E hE2 wt M hME hMm hMmax u3 y (mem_filter.mp hy).2.1.symm hu3M hyn (Or.inl (hW0.trans hwu3)) hu3y
      rw [hVM_eq'] at hyM; simp only [mem_insert, mem_singleton] at hyM
      rcases hyM with hy | hy | hy | hy <;> rw [hy] at hu3y
      · exact matching_not_opposite_ends E wt M hME hMm hMmax u3 u1 c1 d1 hu31 hcd1 hu3M hu1M he1' (Or.inl (hW0.trans hwu3)) hu3y hu1d1
      · exact matching_not_opposite_ends E wt M hME hMm hMmax u3 u1 d1 c1 hu31 hcd1.symm hu3M hu1M (by rw [pair_comm]; exact he1') (Or.inl (hW0.trans hwu3)) hu3y hu1c1
      · exact matching_not_opposite_ends E wt M hME hMm hMmax u3 u2 c2 d2 hu32 hcd2 hu3M hu2M he2' (Or.inl (hW0.trans hwu3)) hu3y hu2d2
      · exact matching_not_opposite_ends E wt M hME hMm hMmax u3 u2 d2 c2 hu32 hcd2.symm hu3M hu2M (by rw [pair_comm]; exact he2') (Or.inl (hW0.trans hwu3)) hu3y hu2c2
    -- Every vertex of {c1, d1} has N(x) ⊆ {u1, partner}, so deg = 2; same for {c2, d2}!
    have hdeg_end : ∀ (ux cx dx uy cy dy : Fin 13), ux ≠ uy → cx ≠ dx → cy ≠ dy →
        ux ∉ M.biUnion id → uy ∉ M.biUnion id → 1 ≤ wt ux →
        ({cx, dx} : Finset (Fin 13)) ∈ M → ({cy, dy} : Finset (Fin 13)) ∈ M →
        ({cx, dx} : Finset (Fin 13)) ≠ {cy, dy} →
        M.biUnion id = {cx, dx, cy, dy} →
        ({ux, cx} : Finset (Fin 13)) ∈ E → ({ux, dx} : Finset (Fin 13)) ∈ E →
        ({uy, cy} : Finset (Fin 13)) ∈ E → ({uy, dy} : Finset (Fin 13)) ∈ E →
        cx ∈ U → (E.filter fun e => cx ∈ e).card = 2 := by
      intro ux cx dx uy cy dy huxy hcdx hcdy huxM huyM hwux hex hey hnexy hVMx huxcx huxdx huycy huydy hcxU
      have hge := hdeg2 cx hcxU
      rw [hdeg_eq_nb] at hge ⊢
      have hsub : W.filter (fun y => y ≠ cx ∧ ({cx, y} : Finset (Fin 13)) ∈ E) ⊆ {ux, dx} := by
        intro y hy
        have hyne := (mem_filter.mp hy).2.1; have hcxy := (mem_filter.mp hy).2.2
        by_contra hyn
        have hy_ux : y ≠ ux := fun h => hyn (h ▸ mem_insert_self _ _)
        have hy_dx : y ≠ dx := fun h => hyn (h ▸ mem_insert_of_mem (mem_singleton_self _))
        by_cases hyM : y ∈ M.biUnion id
        · rw [hVMx] at hyM; simp only [mem_insert, mem_singleton] at hyM
          rcases hyM with hy | hy | hy | hy
          · exact hyne hy
          · exact hy_dx hy
          · rw [hy] at hcxy
            exact matching_augment_three_false E wt M hME hMm hMmax ux uy dx cx dy cy huxy
              (by intro h; exact hnexy (by rw [pair_comm cx dx, h, pair_comm dy cy])) huxM huyM (Or.inl hwux)
              (by rw [pair_comm]; exact hex) (by rw [pair_comm]; exact hey) hcdx.symm hcdy.symm huxdx huydy hcxy
          · rw [hy] at hcxy
            exact matching_augment_three_false E wt M hME hMm hMmax ux uy dx cx cy dy huxy
              (by intro h; exact hnexy (by rw [pair_comm cx dx, h])) huxM huyM (Or.inl hwux)
              (by rw [pair_comm]; exact hex) hey hcdx.symm hcdy huxdx huycy hcxy
        · exact matching_not_opposite_ends E wt M hME hMm hMmax ux y dx cx hy_ux.symm hcdx.symm huxM hyM
            (by rw [pair_comm]; exact hex) (Or.inl hwux) huxdx (by rw [pair_comm]; exact hcxy)
      have hle := (card_le_card hsub).trans card_le_two
      omega
    have hVM_subU : M.biUnion id ⊆ U := by
      rw [hVM_eq']; exact insert_subset hc1U (insert_subset hd1U (insert_subset hc2U (singleton_subset_iff.mpr hd2U)))
    have hU6 : U.card = 6 := by
      have hsp := card_sdiff_add_card_inter U (M.biUnion id)
      rw [inter_eq_right.mpr hVM_subU, hVM_card, hM2, hmiss_eq2] at hsp; omega
    have hallU : ∀ x ∈ U, (E.filter fun e => x ∈ e).card = 2 := fun x hx => by
      by_cases hxM : x ∈ M.biUnion id
      · rw [hVM_eq'] at hxM; simp only [mem_insert, mem_singleton] at hxM
        rcases hxM with h | h | h | h <;> rw [h]
        · exact hdeg_end u1 c1 d1 u2 c2 d2 hu12 hcd1 hcd2 hu1M hu2M (hW0.trans hwu1) he1' he2' hne12 hVM_eq' hu1c1 hu1d1 hu2c2 hu2d2 hc1U
        · exact hdeg_end u1 d1 c1 u2 c2 d2 hu12 hcd1.symm hcd2 hu1M hu2M (hW0.trans hwu1) (by rw [pair_comm]; exact he1') he2'
            (by intro h'; exact hne12 (by rw [pair_comm c1 d1, h'])) (by rw [hVM_eq']; ext z; simp only [mem_insert, mem_singleton]; tauto) hu1d1 hu1c1 hu2c2 hu2d2 hd1U
        · exact hdeg_end u2 c2 d2 u1 c1 d1 hu12.symm hcd2 hcd1 hu2M hu1M (hW0.trans hwu2) he2' he1' hne12.symm
            (by rw [hVM_eq']; ext z; simp only [mem_insert, mem_singleton]; tauto) hu2c2 hu2d2 hu1c1 hu1d1 hc2U
        · exact hdeg_end u2 d2 c2 u1 c1 d1 hu12.symm hcd2.symm hcd1 hu2M hu1M (hW0.trans hwu2) (by rw [pair_comm]; exact he2') he1'
            (by intro h'; exact hne12 (by rw [← h', pair_comm d2 c2])) (by rw [hVM_eq']; ext z; simp only [mem_insert, mem_singleton]; tauto) hu2d2 hu2c2 hu1c1 hu1d1 hd2U
      · exact hall_miss_deg2 x (mem_sdiff.mpr ⟨hx, hxM⟩)
    refine ⟨?_, hU6, hmiss_eq2, hallU⟩
    rw [filter_true_of_mem hallU, hU6, hmiss_eq2]; omega
  -- Extract the 2 neighbors of u1 and 2 neighbors of u2 in {a1, b1, a2, b2}, and dispatch to hcase1 or hcase2!
  have hnb1_sub : W.filter (fun y => y ≠ u1 ∧ ({u1, y} : Finset (Fin 13)) ∈ E) ⊆ {a1, b1, a2, b2} :=
    fun y hy => hnb_prop u1 hu1 y (mem_filter.mp hy).2.2
  have hnb2_sub : W.filter (fun y => y ≠ u2 ∧ ({u2, y} : Finset (Fin 13)) ∈ E) ⊆ {a1, b1, a2, b2} :=
    fun y hy => hnb_prop u2 hu2 y (mem_filter.mp hy).2.2
  obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (by rw [hnb_u1]; omega : 1 < (W.filter fun y => y ≠ u1 ∧ ({u1, y} : Finset (Fin 13)) ∈ E).card)
  obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by rw [hnb_u2]; omega : 1 < (W.filter fun y => y ≠ u2 ∧ ({u2, y} : Finset (Fin 13)) ∈ E).card)
  have hu1x1 := (mem_filter.mp hx1).2.2; have hu1x2 := (mem_filter.mp hx2).2.2
  have hu2z1 := (mem_filter.mp hz1).2.2; have hu2z2 := (mem_filter.mp hz2).2.2
  have hx1_4 := hnb1_sub hx1; have hx2_4 := hnb1_sub hx2
  have hz1_4 := hnb2_sub hz1; have hz2_4 := hnb2_sub hz2
  have hno_opp : ∀ (y1 y2 : Fin 13), ({u1, y1} : Finset (Fin 13)) ∈ E → ({u2, y2} : Finset (Fin 13)) ∈ E →
      ¬ ((y1 = a1 ∧ y2 = b1) ∨ (y1 = b1 ∧ y2 = a1) ∨ (y1 = a2 ∧ y2 = b2) ∨ (y1 = b2 ∧ y2 = a2)) := by
    intro y1 y2 h1' h2' h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact matching_not_opposite_ends E wt M hME hMm hMmax u1 u2 y1 y2 hu12 hab1 hu1M hu2M he1M' (Or.inl (hW0.trans hwu1)) h1' h2'
    · exact matching_not_opposite_ends E wt M hME hMm hMmax u1 u2 y1 y2 hu12 hab1.symm hu1M hu2M (by rw [pair_comm]; exact he1M') (Or.inl (hW0.trans hwu1)) h1' h2'
    · exact matching_not_opposite_ends E wt M hME hMm hMmax u1 u2 y1 y2 hu12 hab2 hu1M hu2M he2M' (Or.inl (hW0.trans hwu1)) h1' h2'
    · exact matching_not_opposite_ends E wt M hME hMm hMmax u1 u2 y1 y2 hu12 hab2.symm hu1M hu2M (by rw [pair_comm]; exact he2M') (Or.inl (hW0.trans hwu1)) h1' h2'
  have hne12' : ({a1, b1} : Finset (Fin 13)) ≠ {a2, b2} := he1_eq ▸ he2_eq ▸ he12
  -- Case split on the 4-element memberships of x1, x2, z1, z2
  simp only [mem_insert, mem_singleton] at hx1_4 hx2_4 hz1_4 hz2_4
  refine ⟨hM2, hall_miss_deg2, ?_⟩
  have hdisj_ab : a1 ≠ a2 ∧ a1 ≠ b2 ∧ b1 ≠ a2 ∧ b1 ≠ b2 :=
    ⟨fun h => disjoint_left.mp hd_e12 (mem_insert_self _ _) (h ▸ mem_insert_self _ _),
     fun h => disjoint_left.mp hd_e12 (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _)),
     fun h => disjoint_left.mp hd_e12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _),
     fun h => disjoint_left.mp hd_e12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
  -- Helper: check whether {x1, x2} = {a1, b1} or {a2, b2} (Case 2) vs cross-edge (Case 1)
  by_cases h1ab : ({u1, a1} : Finset (Fin 13)) ∈ E ∧ ({u1, b1} : Finset (Fin 13)) ∈ E
  · have hz_in2 : ({u2, a2} : Finset (Fin 13)) ∈ E ∧ ({u2, b2} : Finset (Fin 13)) ∈ E := by
      have hz1_2 : z1 = a2 ∨ z1 = b2 := by
        rcases hz1_4 with rfl | rfl | h | h
        · exfalso; exact hno_opp b1 z1 h1ab.2 hu2z1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exfalso; exact hno_opp a1 z1 h1ab.1 hu2z1 (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr h
      have hz2_2 : z2 = a2 ∨ z2 = b2 := by
        rcases hz2_4 with rfl | rfl | h | h
        · exfalso; exact hno_opp b1 z2 h1ab.2 hu2z2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exfalso; exact hno_opp a1 z2 h1ab.1 hu2z2 (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr h
      rcases hz1_2 with rfl | rfl <;> rcases hz2_2 with rfl | rfl
      · exact absurd rfl hz12
      · exact ⟨hu2z1, hu2z2⟩
      · exact ⟨hu2z2, hu2z1⟩
      · exact absurd rfl hz12
    have hres := hcase2 a1 b1 a2 b2 hab1 hab2 he1M' he2M' hne12' h1ab.1 h1ab.2 hz_in2.1 hz_in2.2
    exact ⟨hres.1, Or.inr hres.2⟩
  · by_cases h2ab : ({u1, a2} : Finset (Fin 13)) ∈ E ∧ ({u1, b2} : Finset (Fin 13)) ∈ E
    · have hz_in1 : ({u2, a1} : Finset (Fin 13)) ∈ E ∧ ({u2, b1} : Finset (Fin 13)) ∈ E := by
        have hz1_1 : z1 = a1 ∨ z1 = b1 := by
          rcases hz1_4 with h | h | rfl | rfl
          · exact Or.inl h
          · exact Or.inr h
          · exfalso; exact hno_opp b2 z1 h2ab.2 hu2z1 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exfalso; exact hno_opp a2 z1 h2ab.1 hu2z1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have hz2_1 : z2 = a1 ∨ z2 = b1 := by
          rcases hz2_4 with h | h | rfl | rfl
          · exact Or.inl h
          · exact Or.inr h
          · exfalso; exact hno_opp b2 z2 h2ab.2 hu2z2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exfalso; exact hno_opp a2 z2 h2ab.1 hu2z2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        rcases hz1_1 with rfl | rfl <;> rcases hz2_1 with rfl | rfl
        · exact absurd rfl hz12
        · exact ⟨hu2z1, hu2z2⟩
        · exact ⟨hu2z2, hu2z1⟩
        · exact absurd rfl hz12
      have hres := hcase2 a2 b2 a1 b1 hab2 hab1 he2M' he1M' hne12'.symm h2ab.1 h2ab.2 hz_in1.1 hz_in1.2
      exact ⟨hres.1, Or.inr hres.2⟩
    · -- Case 1: u1 hits 1 end y1 of {a1, b1} and 1 end y2 of {a2, b2}; then u2 cannot hit p1 or p2, so u2 hits y1 and y2!
      have hcross : ∃ (y1 p1 y2 p2 : Fin 13), y1 ≠ p1 ∧ y2 ≠ p2 ∧
          ({y1, p1} : Finset (Fin 13)) ∈ M ∧ ({y2, p2} : Finset (Fin 13)) ∈ M ∧
          ({y1, p1} : Finset (Fin 13)) ≠ {y2, p2} ∧
          ({u1, y1} : Finset (Fin 13)) ∈ E ∧ ({u1, y2} : Finset (Fin 13)) ∈ E := by
        rcases hx1_4 with h1 | h1 | h1 | h1 <;> rcases hx2_4 with h2 | h2 | h2 | h2 <;> rw [h1] at hu1x1 <;> rw [h2] at hu1x2
        · exact absurd (h1.trans h2.symm) hx12
        · exact absurd ⟨hu1x1, hu1x2⟩ h1ab
        · exact ⟨a1, b1, a2, b2, hab1, hab2, he1M', he2M', hne12', hu1x1, hu1x2⟩
        · exact ⟨a1, b1, b2, a2, hab1, hab2.symm, he1M', by rw [pair_comm]; exact he2M', by intro h; exact hne12' (by rw [h, pair_comm]), hu1x1, hu1x2⟩
        · exact absurd ⟨hu1x2, hu1x1⟩ h1ab
        · exact absurd (h1.trans h2.symm) hx12
        · exact ⟨b1, a1, a2, b2, hab1.symm, hab2, by rw [pair_comm]; exact he1M', he2M', by intro h; exact hne12' (by rw [pair_comm a1 b1, h]), hu1x1, hu1x2⟩
        · exact ⟨b1, a1, b2, a2, hab1.symm, hab2.symm, by rw [pair_comm]; exact he1M', by rw [pair_comm]; exact he2M', by intro h; exact hne12' (by rw [pair_comm a1 b1, h, pair_comm]), hu1x1, hu1x2⟩
        · exact ⟨a1, b1, a2, b2, hab1, hab2, he1M', he2M', hne12', hu1x2, hu1x1⟩
        · exact ⟨b1, a1, a2, b2, hab1.symm, hab2, by rw [pair_comm]; exact he1M', he2M', by intro h; exact hne12' (by rw [pair_comm a1 b1, h]), hu1x2, hu1x1⟩
        · exact absurd (h1.trans h2.symm) hx12
        · exact absurd ⟨hu1x1, hu1x2⟩ h2ab
        · exact ⟨a1, b1, b2, a2, hab1, hab2.symm, he1M', by rw [pair_comm]; exact he2M', by intro h; exact hne12' (by rw [h, pair_comm]), hu1x2, hu1x1⟩
        · exact ⟨b1, a1, b2, a2, hab1.symm, hab2.symm, by rw [pair_comm]; exact he1M', by rw [pair_comm]; exact he2M', by intro h; exact hne12' (by rw [pair_comm a1 b1, h, pair_comm]), hu1x2, hu1x1⟩
        · exact absurd ⟨hu1x2, hu1x1⟩ h2ab
        · exact absurd (h1.trans h2.symm) hx12
      obtain ⟨y1, p1, y2, p2, hyp1, hyp2, he1', he2', hne', hu1y1, hu1y2⟩ := hcross
      have hMeq' : M = {{y1, p1}, {y2, p2}} := (eq_of_subset_of_card_le
        (insert_subset he1' (singleton_subset_iff.mpr he2')) (by rw [hM2, card_pair hne'])).symm
      have hz_in : ∀ z : Fin 13, ({u2, z} : Finset (Fin 13)) ∈ E → z = y1 ∨ z = y2 := fun z huz => by
        have hzM : z ∈ M.biUnion id := by
          have hzW : z ∈ W := hEW _ huz (mem_insert_of_mem (mem_singleton_self _))
          have hzu : z ≠ u2 := fun h => by have := hE2 _ huz; rw [h, pair_eq_singleton, card_singleton] at this; omega
          exact hVM_eq.symm ▸ hnb_prop u2 hu2 z huz
        rw [hMeq', biUnion_insert, singleton_biUnion, id_eq, id_eq] at hzM
        simp only [mem_union, mem_insert, mem_singleton] at hzM
        rcases hzM with (rfl | rfl) | (rfl | rfl)
        · exact Or.inl rfl
        · exfalso; exact matching_not_opposite_ends E wt M hME hMm hMmax u1 u2 y1 z hu12 hyp1 hu1M hu2M he1' (Or.inl (hW0.trans hwu1)) hu1y1 huz
        · exact Or.inr rfl
        · exfalso; exact matching_not_opposite_ends E wt M hME hMm hMmax u1 u2 y2 z hu12 hyp2 hu1M hu2M he2' (Or.inl (hW0.trans hwu1)) hu1y2 huz
      have hu2_both : ({u2, y1} : Finset (Fin 13)) ∈ E ∧ ({u2, y2} : Finset (Fin 13)) ∈ E := by
        rcases hz_in z1 hu2z1 with rfl | rfl <;> rcases hz_in z2 hu2z2 with rfl | rfl
        · exact absurd rfl hz12
        · exact ⟨hu2z1, hu2z2⟩
        · exact ⟨hu2z2, hu2z1⟩
        · exact absurd rfl hz12
      have hres := hcase1 y1 p1 y2 p2 hyp1 hyp2 he1' he2' hne' hu1y1 hu1y2 hu2_both.1 hu2_both.2
      exact ⟨hres.1, Or.inl hres.2⟩

lemma matching_partner' (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (y : Fin 13) (hy : y ∈ M.biUnion id) :
    ∃ p : Fin 13, y ≠ p ∧ ({y, p} : Finset (Fin 13)) ∈ M := by
  obtain ⟨e, heM, p, hpy, rfl⟩ := matching_partner E hE2 M hME y hy
  exact ⟨p, hpy.symm, heM⟩

/-- Any 2 vertices of degree ≥ 2 in a simple graph can be covered by a matching of size 1 or 2. -/
lemma matching_cover_2_deg2
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (X : Finset (Fin 13)) (hX2 : X.card ≤ 2)
    (hdeg2 : ∀ x ∈ X, 2 ≤ (E.filter fun e => x ∈ e).card) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ X ⊆ M.biUnion id := by
  by_cases hX0 : X.card = 0
  · refine ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
    rw [card_eq_zero.mp hX0]; exact empty_subset _
  · by_cases hX1 : X.card = 1
    · obtain ⟨u, rfl⟩ := card_eq_one.mp hX1
      obtain ⟨e, he⟩ := card_pos.mp (by have := hdeg2 u (mem_singleton_self _); omega : 0 < (E.filter fun e => u ∈ e).card)
      refine ⟨{e}, singleton_subset_iff.mpr (mem_filter.mp he).1,
        fun e1 h1 e2 h2 hne => absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne, ?_⟩
      rw [singleton_biUnion, id_eq]; exact singleton_subset_iff.mpr (mem_filter.mp he).2
    · have hXeq2 : X.card = 2 := by omega
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hXeq2
      by_cases huvE : ({u, v} : Finset (Fin 13)) ∈ E
      · refine ⟨{{u, v}}, singleton_subset_iff.mpr huvE,
          fun e1 h1 e2 h2 hne => absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne, ?_⟩
        rw [singleton_biUnion, id_eq]
      · have hdu := hdeg2 u (mem_insert_self _ _)
        have hdv := hdeg2 v (mem_insert_of_mem (mem_singleton_self _))
        obtain ⟨e1, he1⟩ := card_pos.mp (by omega : 0 < (E.filter fun e => u ∈ e).card)
        have he1E := (mem_filter.mp he1).1; have hue1 := (mem_filter.mp he1).2
        have he1_2 := hE2 e1 he1E
        obtain ⟨a, ha⟩ := card_pos.mp (by rw [card_erase_of_mem hue1, he1_2]; omega : 0 < (e1.erase u).card)
        have hau := (mem_erase.mp ha).1; have hae1 := (mem_erase.mp ha).2
        have he1_eq : e1 = {u, a} := (eq_of_subset_of_card_le
          (insert_subset hue1 (singleton_subset_iff.mpr hae1)) (by rw [he1_2, card_pair hau.symm])).symm
        have hav : a ≠ v := fun h => huvE (by rw [← h, ← he1_eq]; exact he1E)
        have hsub_v : ((E.filter fun e => v ∈ e).erase {v, a}).card ≥ 1 := by
          have := card_erase_le (s := E.filter fun e => v ∈ e) (a := ({v, a} : Finset (Fin 13)))
          by_cases hmem : ({v, a} : Finset (Fin 13)) ∈ E.filter fun e => v ∈ e
          · rw [card_erase_of_mem hmem]; omega
          · rw [erase_eq_of_notMem hmem]; omega
        obtain ⟨e2, he2⟩ := card_pos.mp (by omega : 0 < ((E.filter fun e => v ∈ e).erase {v, a}).card)
        have he2_ne_va := (mem_erase.mp he2).1
        have he2E := (mem_filter.mp (mem_erase.mp he2).2).1
        have hve2 := (mem_filter.mp (mem_erase.mp he2).2).2
        have he2_2 := hE2 e2 he2E
        obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem hve2, he2_2]; omega : 0 < (e2.erase v).card)
        have hbv := (mem_erase.mp hb).1; have hbe2 := (mem_erase.mp hb).2
        have he2_eq : e2 = {v, b} := (eq_of_subset_of_card_le
          (insert_subset hve2 (singleton_subset_iff.mpr hbe2)) (by rw [he2_2, card_pair hbv.symm])).symm
        have hbu : b ≠ u := fun h => huvE (by rw [pair_comm, ← h, ← he2_eq]; exact he2E)
        have hba : b ≠ a := fun h => he2_ne_va (by rw [he2_eq, h])
        have hdj : Disjoint e1 e2 := by
          rw [he1_eq, he2_eq]; refine disjoint_left.mpr fun x h1 h2 => ?_
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h
          · exact huv h
          · exact hbu h.symm
          · exact hav h
          · exact hba h.symm
        refine ⟨{e1, e2}, insert_subset he1E (singleton_subset_iff.mpr he2E), ?_, ?_⟩
        · intro x hx y hy hxy
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact hdj
          · exact hdj.symm
          · exact absurd rfl hxy
        · rw [biUnion_insert, singleton_biUnion, id_eq, id_eq]
          exact insert_subset (mem_union_left _ hue1) (singleton_subset_iff.mpr (mem_union_right _ hve2))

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
  L3.card = 13 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  ∀ (v0 : Fin 13) (sOf : Fin 5 → Finset (Fin 13)),
  (∀ c, sOf c ∈ L3) → (∀ c, v0 ∈ sOf c) → Function.Injective sOf →
  L3.filter (fun b => v0 ∈ b) = univ.image sOf →
  (∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
    (∀ c : Fin 5, sOf c ⊆ S c.castSucc) ∧
    v0 ∉ S (Fin.last 5) ∧
    (∃ r1 r2 : Fin 5, r1 ≠ r2 ∧ (S r1.castSucc).card = 9 ∧ (S r2.castSucc).card = 9 ∧
        (∀ c : Fin 5, c ≠ r1 → c ≠ r2 → (S c.castSucc).card = 6) ∧
        (S (Fin.last 5)).card = 3)) →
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
  L3.card = 13 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  ∀ (v0 : Fin 13) (sOf : Fin 5 → Finset (Fin 13)),
  (∀ c, sOf c ∈ L3) → (∀ c, v0 ∈ sOf c) → Function.Injective sOf →
  L3.filter (fun b => v0 ∈ b) = univ.image sOf →
  (∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
    (∀ c : Fin 5, sOf c ⊆ S c.castSucc) ∧
    v0 ∉ S (Fin.last 5) ∧
    (∃ r : Fin 5, (S r.castSucc).card = 9 ∧
        (∀ c : Fin 5, c ≠ r → (S c.castSucc).card = 6) ∧
        (S (Fin.last 5)).card = 6)) →
  False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 L L3 hsize hlin hcov hb3 hMcore hL13 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hHas
  obtain ⟨c3, S, hc3, hS_cov, hS_star, hv0S5, hT2 | hT3⟩ := hHas
  · exact h2 L hsize hlin hcov hb3 hMcore hL13 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq
      ⟨c3, S, hc3, hS_cov, hS_star, hv0S5, hT2⟩
  · exact h1 L hsize hlin hcov hb3 hMcore hL13 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq
      ⟨c3, S, hc3, hS_cov, hS_star, hv0S5, hT3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
