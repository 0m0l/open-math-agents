import OMAReductions.R_mo_440608_R1
import Mathlib

namespace MO440608H1

open SimpleGraph Finset
open scoped Classical

section EdgeConnectivity

variable (G : SimpleGraph ℕ) (hloc : ∀ v, (G.neighborSet v).Finite)
  (hconn : G.Connected) (htrans : ∀ v w, ∃ f : G ≃g G, f v = w)

private noncomputable def nbr (v : ℕ) : Finset ℕ := (hloc v).toFinset

private lemma mem_nbr {v w : ℕ} : w ∈ nbr G hloc v ↔ G.Adj v w := by
  simp [nbr, SimpleGraph.mem_neighborSet]

include htrans in
private lemma card_nbr_eq (v w : ℕ) : (nbr G hloc v).card = (nbr G hloc w).card := by
  obtain ⟨f, hf⟩ := htrans v w
  have himg : (nbr G hloc v).image f = nbr G hloc w := by
    ext x
    simp only [mem_image, mem_nbr]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hf]
      exact (f.map_rel_iff).mpr hy
    · intro hx
      refine ⟨f.symm x, ?_, f.apply_symm_apply x⟩
      have := (f.symm.map_rel_iff).mpr hx
      simpa [← hf] using this
  rw [← himg, card_image_of_injective _ f.injective]

private noncomputable def deg : ℕ := (nbr G hloc 0).card

include htrans in
private lemma card_nbr_eq_deg (v : ℕ) : (nbr G hloc v).card = deg G hloc :=
  card_nbr_eq G hloc htrans v 0

include hconn htrans in
private lemma two_le_deg : 2 ≤ deg G hloc := by
  by_contra! hlt
  have hd : deg G hloc = 0 ∨ deg G hloc = 1 := by omega
  rcases hd with h0 | h1
  · obtain ⟨p⟩ := hconn 0 1
    cases p with
    | @cons _ w _ hadj _ =>
      have hw : w ∈ nbr G hloc 0 := (mem_nbr G hloc).mpr hadj
      have hc : (nbr G hloc 0).card = 0 := by rw [card_nbr_eq_deg G hloc htrans, h0]
      simp [card_eq_zero.mp hc] at hw
  · have hc0 : (nbr G hloc 0).card = 1 := by rw [card_nbr_eq_deg G hloc htrans, h1]
    obtain ⟨w, hw⟩ := card_eq_one.mp hc0
    have h0w : G.Adj 0 w := (mem_nbr G hloc).mp (by simp [hw])
    have hcw : (nbr G hloc w).card = 1 := by rw [card_nbr_eq_deg G hloc htrans, h1]
    have h0_mem : 0 ∈ nbr G hloc w := (mem_nbr G hloc).mpr h0w.symm
    have hnw : nbr G hloc w = {0} := by
      obtain ⟨u, hu⟩ := card_eq_one.mp hcw
      rw [hu] at h0_mem
      have : 0 = u := mem_singleton.mp h0_mem
      rw [hu, ← this]
    have hstay : ∀ {x y : ℕ}, G.Reachable x y → (x = 0 ∨ x = w) → (y = 0 ∨ y = w) := by
      intro x y hr hx
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact hx
      | @cons a b c hab _ ih =>
        apply ih
        rcases hx with hx0 | hxw
        · right
          rw [hx0] at hab
          have hb : b ∈ nbr G hloc 0 := (mem_nbr G hloc).mpr hab
          rw [hw] at hb; exact mem_singleton.mp hb
        · left
          rw [hxw] at hab
          have hb : b ∈ nbr G hloc w := (mem_nbr G hloc).mpr hab
          rw [hnw] at hb; exact mem_singleton.mp hb
    have hz : w + 1 = 0 ∨ w + 1 = w := hstay (hconn 0 (w + 1)) (Or.inl rfl)
    omega

private noncomputable def cut (U : Finset ℕ) : ℕ :=
  ∑ v ∈ U, ((nbr G hloc v).filter (· ∉ U)).card

private lemma cut_eq_sum_sup (U W : Finset ℕ) (hUW : U ⊆ W) :
    cut G hloc U = ∑ v ∈ W, ∑ w ∈ nbr G hloc v, if v ∈ U ∧ w ∉ U then 1 else 0 := by
  unfold cut
  rw [← sum_subset hUW]
  · apply sum_congr rfl
    intro v hv
    rw [card_filter]
    apply sum_congr rfl
    intro w _
    simp [hv]
  · intro v _ hv
    simp [hv]

private lemma cut_submod (A B : Finset ℕ) :
    cut G hloc (A ∩ B) + cut G hloc (A ∪ B) ≤ cut G hloc A + cut G hloc B := by
  let W := A ∪ B
  rw [cut_eq_sum_sup G hloc (A ∩ B) W (inter_subset_left.trans subset_union_left),
      cut_eq_sum_sup G hloc (A ∪ B) W subset_rfl,
      cut_eq_sum_sup G hloc A W subset_union_left,
      cut_eq_sum_sup G hloc B W subset_union_right,
      ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> by_cases wa : w ∈ A <;> by_cases wb : w ∈ B <;>
    simp [ha, hb, wa, wb]

private lemma cut_image (f : G ≃g G) (U : Finset ℕ) :
    cut G hloc (U.image f) = cut G hloc U := by
  unfold cut
  rw [sum_image (fun _ _ _ _ h => f.injective h)]
  apply sum_congr rfl
  intro v _
  have himg : ((nbr G hloc v).filter (· ∉ U)).image f =
      (nbr G hloc (f v)).filter (· ∉ U.image f) := by
    ext x
    simp only [mem_image, mem_filter, mem_nbr]
    constructor
    · rintro ⟨y, ⟨hy, hyU⟩, rfl⟩
      exact ⟨(f.map_rel_iff).mpr hy, fun ⟨z, hzU, hzf⟩ => hyU (f.injective hzf ▸ hzU)⟩
    · rintro ⟨hx, hxU⟩
      refine ⟨f.symm x, ⟨?_, ?_⟩, f.apply_symm_apply x⟩
      · have := (f.symm.map_rel_iff).mpr hx
        simpa using this
      · intro hmem
        exact hxU ⟨f.symm x, hmem, f.apply_symm_apply x⟩
  rw [← himg, card_image_of_injective _ f.injective]

private lemma walk_exit {U : Finset ℕ} {a c : ℕ} (p : G.Walk a c) (ha : a ∈ U) (hc : c ∉ U) :
    ∃ x ∈ U, ∃ y ∉ U, G.Adj x y := by
  induction p with
  | nil => exact (hc ha).elim
  | @cons a b c hab _ ih =>
    by_cases hb : b ∈ U
    · exact ih hb hc
    · exact ⟨a, ha, b, hb, hab⟩

include hconn in
private lemma cut_pos_of_nonempty {U : Finset ℕ} (hU : U.Nonempty) : 0 < cut G hloc U := by
  obtain ⟨v₀, hv₀⟩ := hU
  let z := U.sup id + 1
  have hz : z ∉ U := by
    intro hmem
    have hle : z ≤ U.sup id := le_sup (f := id) hmem
    omega
  obtain ⟨p⟩ := hconn v₀ z
  obtain ⟨a, ha, b, hb, hab⟩ := walk_exit G p hv₀ hz
  have hmem : b ∈ (nbr G hloc a).filter (· ∉ U) := by
    simp [mem_nbr, hab, hb]
  have hpos : 0 < ((nbr G hloc a).filter (· ∉ U)).card := card_pos.mpr ⟨b, hmem⟩
  unfold cut
  exact lt_of_lt_of_le hpos (single_le_sum (f := fun v => ((nbr G hloc v).filter (· ∉ U)).card) (fun _ _ => Nat.zero_le _) ha)

include hconn htrans in
private lemma deg_le_cut {U : Finset ℕ} (hU : U.Nonempty) : deg G hloc ≤ cut G hloc U := by
  by_contra! hlt
  have hex_k : ∃ k, ∃ V : Finset ℕ, V.Nonempty ∧ cut G hloc V = k := ⟨cut G hloc U, U, hU, rfl⟩
  let k := Nat.find hex_k
  have hk_spec : ∃ V : Finset ℕ, V.Nonempty ∧ cut G hloc V = k := Nat.find_spec hex_k
  have hk_le : ∀ V : Finset ℕ, V.Nonempty → k ≤ cut G hloc V := fun V hV =>
    Nat.find_min' hex_k ⟨V, hV, rfl⟩
  have hk_lt : k < deg G hloc := lt_of_le_of_lt (hk_le U hU) hlt
  have hex_m : ∃ m, ∃ V : Finset ℕ, V.Nonempty ∧ cut G hloc V = k ∧ V.card = m := by
    obtain ⟨V, hV, hVk⟩ := hk_spec
    exact ⟨V.card, V, hV, hVk, rfl⟩
  let m := Nat.find hex_m
  obtain ⟨V, hV, hVk, hVm⟩ := Nat.find_spec hex_m
  have hm_le : ∀ W : Finset ℕ, W.Nonempty → cut G hloc W = k → m ≤ W.card := fun W hW hWk =>
    Nat.find_min' hex_m ⟨W, hW, hWk, rfl⟩
  have ⟨v₀, hv₀⟩ := hV
  let r := ((nbr G hloc v₀).filter (· ∉ V)).card
  have hsame : ∀ v ∈ V, ((nbr G hloc v).filter (· ∉ V)).card = r := by
    intro v hv
    obtain ⟨f, hf⟩ := htrans v₀ v
    have hV'k : cut G hloc (V.image f) = k := by rw [cut_image, hVk]
    have hinter_ne : (V ∩ V.image f).Nonempty := ⟨v, mem_inter.mpr ⟨hv, mem_image.mpr ⟨v₀, hv₀, hf⟩⟩⟩
    have hsub := cut_submod G hloc V (V.image f)
    have hunion : k ≤ cut G hloc (V ∪ V.image f) := hk_le _ (hV.mono subset_union_left)
    have hinter_le : cut G hloc (V ∩ V.image f) ≤ k := by omega
    have hinter_eq : cut G hloc (V ∩ V.image f) = k := le_antisymm hinter_le (hk_le _ hinter_ne)
    have hcard_ge : V.card ≤ (V ∩ V.image f).card := by rw [hVm]; exact hm_le _ hinter_ne hinter_eq
    have hsub_eq : V ∩ V.image f = V := eq_of_subset_of_card_le inter_subset_left hcard_ge
    have hV_sub : V ⊆ V.image f := inter_eq_left.mp hsub_eq
    have hV_eq : V.image f = V :=
      (eq_of_subset_of_card_le hV_sub (by rw [card_image_of_injective _ f.injective])).symm
    have himg : ((nbr G hloc v₀).filter (· ∉ V)).image f =
        (nbr G hloc v).filter (· ∉ V) := by
      ext x
      simp only [mem_image, mem_filter, mem_nbr]
      constructor
      · rintro ⟨y, ⟨hy, hyV⟩, rfl⟩
        refine ⟨hf ▸ (f.map_rel_iff).mpr hy, ?_⟩
        intro hxV
        rw [← hV_eq] at hxV
        obtain ⟨z, hzV, hzf⟩ := mem_image.mp hxV
        exact hyV (f.injective hzf ▸ hzV)
      · rintro ⟨hx, hxV⟩
        refine ⟨f.symm x, ⟨?_, ?_⟩, f.apply_symm_apply x⟩
        · have := (f.symm.map_rel_iff).mpr hx
          simpa [← hf] using this
        · intro hmem
          have : x ∈ V.image f := mem_image.mpr ⟨f.symm x, hmem, f.apply_symm_apply x⟩
          rw [hV_eq] at this
          exact hxV this
    rw [← himg, card_image_of_injective _ f.injective]
  have hk_mul : k = V.card * r := by
    rw [← hVk, cut, sum_congr rfl hsame, sum_const, smul_eq_mul]
  have hr_pos : 1 ≤ r := by
    have hk_pos : 0 < k := by rw [← hVk]; exact cut_pos_of_nonempty G hloc hconn hV
    rw [hk_mul] at hk_pos
    exact Nat.pos_of_mul_pos_left hk_pos
  have hV_pos : 1 ≤ V.card := card_pos.mpr hV
  have hd_le : deg G hloc + 1 ≤ V.card + r := by
    have hsplit : (nbr G hloc v₀).card =
        ((nbr G hloc v₀).filter (· ∈ V)).card + ((nbr G hloc v₀).filter (· ∉ V)).card :=
      (card_filter_add_card_filter_not (· ∈ V)).symm
    have hin : (nbr G hloc v₀).filter (· ∈ V) ⊆ V.erase v₀ := by
      intro x hx
      simp only [mem_filter, mem_nbr] at hx
      exact mem_erase.mpr ⟨hx.1.ne.symm, hx.2⟩
    have hin_card : ((nbr G hloc v₀).filter (· ∈ V)).card ≤ V.card - 1 := by
      calc ((nbr G hloc v₀).filter (· ∈ V)).card ≤ (V.erase v₀).card := card_le_card hin
        _ = V.card - 1 := card_erase_of_mem hv₀
    rw [← card_nbr_eq_deg G hloc htrans v₀, hsplit]
    omega
  have hmul_ge : deg G hloc ≤ V.card * r := by
    by_cases hle : V.card ≤ deg G hloc
    · nlinarith
    · nlinarith
  omega

end EdgeConnectivity

section OddToEven

private def auxGraph (G : SimpleGraph ℕ) (B W : Finset ℕ) (M : ℕ) :
    SimpleGraph ({ x : ℕ // x ∈ B } ⊕ Fin M) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x.1 y.1
    | Sum.inl x, Sum.inr _ => x.1 ∈ W
    | Sum.inr _, Sum.inl y => y.1 ∈ W
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | i) h
    · exact G.loopless.irrefl x.1 h
    · exact h rfl⟩

private lemma even_ncard_add_oddComponents {V : Type*} [Fintype V] (H : SimpleGraph V)
    (heven : Even (Fintype.card V)) (u : Set V) :
    Even (u.ncard + ((⊤ : H.Subgraph).deleteVerts u).coe.oddComponents.ncard) := by
  let Hu := ((⊤ : H.Subgraph).deleteVerts u).coe
  have hcardV : Fintype.card V = u.ncard + Fintype.card {x : V // x ∉ u} := by
    have h1 := Fintype.card_subtype_compl (fun x : V => x ∈ u)
    have hle := Fintype.card_subtype_le (fun x : V => x ∈ u)
    rw [Set.ncard_eq_toFinset_card' u, ← Fintype.card_coe]
    have h2 : Fintype.card u.toFinset = Fintype.card {x : V // x ∈ u} :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun x => Set.mem_toFinset))
    omega
  have hHu_verts : ((⊤ : H.Subgraph).deleteVerts u).verts = uᶜ := by
    ext x; simp [Subgraph.deleteVerts_verts]
  have hcard_Hu : Fintype.card ((⊤ : H.Subgraph).deleteVerts u).verts =
      Fintype.card {x : V // x ∉ u} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rw [hHu_verts]; rfl))
  have hsum : Fintype.card ((⊤ : H.Subgraph).deleteVerts u).verts =
      ∑ c : Hu.ConnectedComponent, c.supp.ncard := by
    have hpart : (∑ c : Hu.ConnectedComponent, (c.supp.toFinset).card) =
        Fintype.card ((⊤ : H.Subgraph).deleteVerts u).verts := by
      rw [← card_biUnion]
      · convert card_univ
        ext x
        simp only [mem_biUnion, mem_univ, true_and, Set.mem_toFinset, iff_true]
        exact ⟨Hu.connectedComponentMk x, rfl⟩
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Set.mem_toFinset] at hx₁ hx₂
        exact hne (hx₁.symm.trans hx₂)
    rw [← hpart]
    apply sum_congr rfl
    intro c _
    rw [Set.ncard_eq_toFinset_card']
  have hmod : (∑ c : Hu.ConnectedComponent, c.supp.ncard) % 2 =
      Hu.oddComponents.ncard % 2 := by
    rw [Set.ncard_eq_toFinset_card' Hu.oddComponents]
    have : ∀ c : Hu.ConnectedComponent, c.supp.ncard % 2 =
        if c ∈ Hu.oddComponents.toFinset then 1 else 0 := by
      intro c
      simp only [Set.mem_toFinset, SimpleGraph.oddComponents, Set.mem_setOf_eq]
      by_cases hodd : Odd c.supp.ncard
      · simp [hodd, Nat.odd_iff.mp hodd]
      · simp [hodd, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)]
    rw [Finset.sum_nat_mod]
    simp_rw [this]
    rw [sum_boole, Nat.cast_id]
    congr 2
    ext c; simp
  rw [Nat.even_iff] at heven ⊢
  change (u.ncard + Hu.oddComponents.ncard) % 2 = 0
  omega

variable (G : SimpleGraph ℕ) (hloc : ∀ v, (G.neighborSet v).Finite)
  (hconn : G.Connected) (htrans : ∀ v w, ∃ f : G ≃g G, f v = w)

include hconn htrans in
private lemma exists_matching_covering (S : Finset ℕ) :
    ∃ (G' : SimpleGraph ℕ) (hloc' : ∀ v, (G'.neighborSet v).Finite), G' ≤ G ∧
      ∀ v ∈ S, ((hloc' v).toFinset).card = deg G hloc - 1 := by
  let W : Finset ℕ := S.biUnion (nbr G hloc) \ S
  let B : Finset ℕ := S ∪ W
  let M : ℕ := B.card + 2
  have hM_gt : B.card < M := by omega
  have hBM_even : Even (B.card + M) := ⟨B.card + 1, by omega⟩
  let HV := { x : ℕ // x ∈ B } ⊕ Fin M
  let H : SimpleGraph HV := auxGraph G B W M
  have hcardHV : Even (Fintype.card HV) := by
    simpa [HV, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] using hBM_even
  have hno_viol : ∀ u : Set HV, ¬ H.IsTutteViolator u := by
    intro u hviol
    rw [SimpleGraph.IsTutteViolator] at hviol
    let Hu := ((⊤ : H.Subgraph).deleteVerts u).coe
    change u.ncard < Hu.oddComponents.ncard at hviol
    by_cases hall : ∀ i : Fin M, Sum.inr i ∈ u
    · have hM_le : M ≤ u.ncard := by
        have hsub : Set.range (Sum.inr : Fin M → HV) ⊆ u := by
          rintro _ ⟨i, rfl⟩; exact hall i
        calc M = (Set.range (Sum.inr : Fin M → HV)).ncard := by
              rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
                Fintype.card_fin]
          _ ≤ u.ncard := Set.ncard_le_ncard hsub
      have hcompl_le : uᶜ.ncard ≤ B.card := by
        have hsub : uᶜ ⊆ Set.range (Sum.inl : {x : ℕ // x ∈ B} → HV) := by
          rintro (x | i) hx
          · exact ⟨x, rfl⟩
          · exact (hx (hall i)).elim
        calc uᶜ.ncard ≤ (Set.range (Sum.inl : {x : ℕ // x ∈ B} → HV)).ncard :=
              Set.ncard_le_ncard hsub
          _ = B.card := by
              rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
                Fintype.card_coe]
      have hodd_le : Hu.oddComponents.ncard ≤ uᶜ.ncard := by
        have h1 : Hu.oddComponents.ncard ≤ Fintype.card ((⊤ : H.Subgraph).deleteVerts u).verts := by
          calc Hu.oddComponents.ncard
              ≤ (Set.univ : Set Hu.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
            _ = Fintype.card Hu.ConnectedComponent := by
                rw [Set.ncard_univ, Nat.card_eq_fintype_card]
            _ ≤ Fintype.card ((⊤ : H.Subgraph).deleteVerts u).verts :=
                Fintype.card_le_of_surjective Hu.connectedComponentMk (fun c => c.exists_rep)
        have h2 : Fintype.card ((⊤ : H.Subgraph).deleteVerts u).verts = uᶜ.ncard := by
          rw [Set.ncard_eq_toFinset_card' uᶜ, ← Fintype.card_coe]
          exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by
            simp [Subgraph.deleteVerts_verts]))
        omega
      omega
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hi₀_mem : Sum.inr i₀ ∈ ((⊤ : H.Subgraph).deleteVerts u).verts := by
        simp [Subgraph.deleteVerts_verts, hi₀]
      let v₀ : ((⊤ : H.Subgraph).deleteVerts u).verts := ⟨Sum.inr i₀, hi₀_mem⟩
      let c₀ : Hu.ConnectedComponent := Hu.connectedComponentMk v₀
      let O := Hu.oddComponents.toFinset.erase c₀
      have hc_sub_S : ∀ c ∈ O, ∀ z ∈ c.supp, ∃ x : {a : ℕ // a ∈ B}, z.1 = Sum.inl x ∧ x.1 ∈ S := by
        intro c hc z hz
        have hcne : c ≠ c₀ := (mem_erase.mp hc).1
        have hz_not_u : z.1 ∉ u := by simpa [Subgraph.deleteVerts_verts] using z.2
        rcases hzv : z.1 with x | j
        · refine ⟨x, rfl, ?_⟩
          by_contra hxS
          have hxW : x.1 ∈ W := by
            have hxB := x.2
            simp only [B, mem_union] at hxB
            exact hxB.resolve_left hxS
          have hadj : Hu.Adj v₀ z := by
            change ((⊤ : H.Subgraph).deleteVerts u).Adj (Sum.inr i₀) z.1
            rw [hzv, Subgraph.deleteVerts_adj]
            exact ⟨trivial, hi₀, trivial, hzv ▸ hz_not_u, Subgraph.top_adj.mpr (by simp [H, auxGraph, hxW])⟩
          have heq : Hu.connectedComponentMk v₀ = Hu.connectedComponentMk z :=
            ConnectedComponent.eq.mpr hadj.reachable
          exact hcne (hz.symm.trans heq.symm)
        · exfalso
          by_cases hji : j = i₀
          · have : z = v₀ := Subtype.ext (hzv.trans (congrArg Sum.inr hji))
            exact hcne (hz.symm.trans (congrArg Hu.connectedComponentMk this))
          · have hadj : Hu.Adj v₀ z := by
              change ((⊤ : H.Subgraph).deleteVerts u).Adj (Sum.inr i₀) z.1
              rw [hzv, Subgraph.deleteVerts_adj]
              exact ⟨trivial, hi₀, trivial, hzv ▸ hz_not_u, Subgraph.top_adj.mpr (by simp [H, auxGraph, Ne.symm hji])⟩
            have heq : Hu.connectedComponentMk v₀ = Hu.connectedComponentMk z :=
              ConnectedComponent.eq.mpr hadj.reachable
            exact hcne (hz.symm.trans heq.symm)
      let Uc (c : Hu.ConnectedComponent) : Finset ℕ :=
        S.filter fun a => ∃ (haB : a ∈ B) (hau : Sum.inl ⟨a, haB⟩ ∉ u),
          Hu.connectedComponentMk ⟨Sum.inl ⟨a, haB⟩, by simp [hau]⟩ = c
      have hUc_ne : ∀ c ∈ O, (Uc c).Nonempty := by
        intro c hc
        obtain ⟨z, hz⟩ := c.nonempty_supp
        obtain ⟨x, hzx, hxS⟩ := hc_sub_S c hc z hz
        have hxu : Sum.inl x ∉ u := by
          have := z.2; rw [← hzx]; simpa using this
        refine ⟨x.1, mem_filter.mpr ⟨hxS, x.2, hxu, ?_⟩⟩
        have hz_eq : (⟨Sum.inl x, by simp [hxu]⟩ : ((⊤ : H.Subgraph).deleteVerts u).verts) = z :=
          Subtype.ext hzx.symm
        rw [hz_eq]; exact hz
      have hUc_disj : ∀ c₁ ∈ O, ∀ c₂ ∈ O, c₁ ≠ c₂ → Disjoint (Uc c₁) (Uc c₂) := by
        intro c₁ _ c₂ _ hne
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        obtain ⟨_, haB₁, hau₁, hc₁⟩ := mem_filter.mp ha₁
        obtain ⟨_, haB₂, hau₂, hc₂⟩ := mem_filter.mp ha₂
        exact hne (hc₁.symm.trans hc₂)
      let uB : Finset ℕ := B.attach.filter (fun x => Sum.inl x ∈ u) |>.image Subtype.val
      have huB_le : uB.card ≤ u.ncard := by
        have h1 : uB.card = (B.attach.filter (fun x => Sum.inl x ∈ u)).card :=
          card_image_of_injective _ Subtype.val_injective
        rw [h1, Set.ncard_eq_toFinset_card' u]
        have hinj : ((B.attach.filter (fun x => Sum.inl x ∈ u)).image
            (fun x : {a : ℕ // a ∈ B} => (Sum.inl x : HV))) ⊆ u.toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
          exact Set.mem_toFinset.mpr (mem_filter.mp hx).2
        calc (B.attach.filter (fun x => Sum.inl x ∈ u)).card
            = ((B.attach.filter (fun x => Sum.inl x ∈ u)).image
                (fun x : {a : ℕ // a ∈ B} => (Sum.inl x : HV))).card :=
              (card_image_of_injective _ Sum.inl_injective).symm
          _ ≤ u.toFinset.card := card_le_card hinj
      have hcut_to_uB : ∀ c ∈ O, ∀ a ∈ Uc c, ∀ b ∈ (nbr G hloc a).filter (· ∉ Uc c), b ∈ uB := by
        intro c hc a ha b hb
        simp only [mem_filter, mem_nbr] at hb
        obtain ⟨haS, haB, hau, hac⟩ := mem_filter.mp ha
        have hbB : b ∈ B := by
          by_cases hbS : b ∈ S
          · exact mem_union_left W hbS
          · exact mem_union_right S (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a, haS, (mem_nbr G hloc).mpr hb.1⟩, hbS⟩)
        apply mem_image.mpr
        refine ⟨⟨b, hbB⟩, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, rfl⟩
        by_contra hbu
        let za : ((⊤ : H.Subgraph).deleteVerts u).verts := ⟨Sum.inl ⟨a, haB⟩, by simp [hau]⟩
        let zb : ((⊤ : H.Subgraph).deleteVerts u).verts := ⟨Sum.inl ⟨b, hbB⟩, by simp [hbu]⟩
        have hadj : Hu.Adj za zb := by
          change ((⊤ : H.Subgraph).deleteVerts u).Adj (Sum.inl ⟨a, haB⟩) (Sum.inl ⟨b, hbB⟩)
          rw [Subgraph.deleteVerts_adj]
          exact ⟨trivial, hau, trivial, hbu, Subgraph.top_adj.mpr hb.1⟩
        have hzb_c : Hu.connectedComponentMk zb = c :=
          (ConnectedComponent.eq.mpr hadj.reachable).symm.trans hac
        have hbS : b ∈ S := by
          obtain ⟨x, hzx, hxS⟩ := hc_sub_S c hc zb hzb_c
          have : x = ⟨b, hbB⟩ := Sum.inl.inj hzx.symm
          rw [this] at hxS; exact hxS
        exact hb.2 (mem_filter.mpr ⟨hbS, hbB, hbu, hzb_c⟩)
      have hO_mul : O.card * deg G hloc ≤ uB.card * deg G hloc := by
        calc O.card * deg G hloc
            = ∑ _c ∈ O, deg G hloc := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ c ∈ O, cut G hloc (Uc c) := sum_le_sum fun c hc => deg_le_cut G hloc hconn htrans (hUc_ne c hc)
          _ = ∑ c ∈ O, ∑ a ∈ Uc c, ((nbr G hloc a).filter (· ∉ Uc c)).card := rfl
          _ ≤ ∑ c ∈ O, ∑ a ∈ Uc c, ((nbr G hloc a).filter (· ∈ uB)).card := by
              apply sum_le_sum; intro c hc
              apply sum_le_sum; intro a ha
              exact card_le_card fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, hcut_to_uB c hc a ha b hb⟩
          _ = ∑ a ∈ O.biUnion Uc, ((nbr G hloc a).filter (· ∈ uB)).card := by
              rw [sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne => hUc_disj c₁ hc₁ c₂ hc₂ hne)]
          _ = ∑ a ∈ O.biUnion Uc, ∑ b ∈ uB, if G.Adj a b then 1 else 0 := by
              apply sum_congr rfl; intro a _
              calc ((nbr G hloc a).filter (· ∈ uB)).card
                  = (uB.filter (· ∈ nbr G hloc a)).card := by congr 1; ext b; simp [and_comm]
                _ = ∑ b ∈ uB, if G.Adj a b then 1 else 0 := by
                    rw [card_filter]; apply sum_congr rfl; intro b _; simp [mem_nbr]
          _ = ∑ b ∈ uB, ∑ a ∈ O.biUnion Uc, if G.Adj a b then 1 else 0 := sum_comm
          _ ≤ ∑ b ∈ uB, (nbr G hloc b).card := by
              apply sum_le_sum; intro b _
              rw [← card_filter]
              apply card_le_card
              intro a ha
              exact (mem_nbr G hloc).mpr (mem_filter.mp ha).2.symm
          _ = uB.card * deg G hloc := by
              simp_rw [card_nbr_eq_deg G hloc htrans]
              rw [sum_const, smul_eq_mul]
      have hd_pos : 0 < deg G hloc := by have := two_le_deg G hloc hconn htrans; omega
      have hO_le_u : O.card ≤ u.ncard := le_trans (Nat.le_of_mul_le_mul_right hO_mul hd_pos) huB_le
      have hev := even_ncard_add_oddComponents H hcardHV u
      by_cases hc₀ : c₀ ∈ Hu.oddComponents.toFinset
      · have hcard : Hu.oddComponents.ncard = O.card + 1 := by
          rw [Set.ncard_eq_toFinset_card' Hu.oddComponents]
          have hce : O.card + 1 = Hu.oddComponents.toFinset.card := card_erase_add_one hc₀
          omega
        change Even (u.ncard + Hu.oddComponents.ncard) at hev
        rw [hcard, Nat.even_iff] at hev
        omega
      · have hcard : Hu.oddComponents.ncard = O.card := by
          rw [Set.ncard_eq_toFinset_card' Hu.oddComponents]
          exact (erase_eq_of_notMem hc₀).symm ▸ rfl
        omega
  obtain ⟨PM, hPM⟩ := SimpleGraph.tutte.mpr hno_viol
  let badEdge (a b : ℕ) : Prop :=
    ∃ (ha : a ∈ B) (hb : b ∈ B), PM.Adj (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩)
  let G' : SimpleGraph ℕ :=
    { Adj := fun a b => G.Adj a b ∧ ¬ badEdge a b
      symm := ⟨fun a b ⟨hab, hnb⟩ => ⟨hab.symm, fun ⟨hb, ha, hp⟩ => hnb ⟨ha, hb, hp.symm⟩⟩⟩
      loopless := ⟨fun a ⟨ha, _⟩ => G.loopless.irrefl a ha⟩ }
  have hle : G' ≤ G := fun a b (h : G'.Adj a b) => h.1
  have hloc' : ∀ v, (G'.neighborSet v).Finite := fun v => (hloc v).subset (fun _ h => hle h)
  refine ⟨G', hloc', hle, ?_⟩
  intro v hv
  have hvB : v ∈ B := mem_union_left W hv
  obtain ⟨w, hw_adj, hw_uniq⟩ := hPM.1 (hPM.2 (Sum.inl ⟨v, hvB⟩))
  rcases w with y | j
  · have hvy : G.Adj v y.1 := PM.adj_sub hw_adj
    have hset : (hloc' v).toFinset = (nbr G hloc v).erase y.1 := by
      ext z
      simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, mem_erase, mem_nbr]
      constructor
      · rintro ⟨hvz, hnb⟩
        refine ⟨?_, hvz⟩
        rintro rfl
        exact hnb ⟨hvB, y.2, hw_adj⟩
      · rintro ⟨hzy, hvz⟩
        refine ⟨hvz, ?_⟩
        rintro ⟨ha, hb, hp⟩
        have heq := hw_uniq (Sum.inl ⟨z, hb⟩) hp
        exact hzy (congrArg Subtype.val (Sum.inl.inj heq))
    rw [hset, card_erase_of_mem ((mem_nbr G hloc).mpr hvy), card_nbr_eq_deg G hloc htrans]
  · exfalso
    have hHad := PM.adj_sub hw_adj
    change v ∈ W at hHad
    exact (mem_sdiff.mp hHad).2 hv

end OddToEven


section EvenRoutes

private lemma trail_count_eq {α : Type*} [DecidableEq α] (proj : ℕ → α) (x : α)
    (L : List (ℕ × ℕ)) (hL : L ≠ [])
    (hadj : ∀ i (hi : i + 1 < L.length), proj (L[i]).2 = proj (L[i + 1]).1) :
    (L.countP fun p => decide (proj p.2 = x)) +
      (if proj (L[0]'(List.length_pos_iff.mpr hL)).1 = x then 1 else 0) =
    (L.countP fun p => decide (proj p.1 = x)) +
      (if proj (L[L.length - 1]'(by have := List.length_pos_iff.mpr hL; omega)).2 = x then 1 else 0) := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [List.countP_cons, List.countP_nil, List.length_singleton, Nat.sub_self,
        List.getElem_cons_zero]
      by_cases h1 : proj p.1 = x <;> by_cases h2 : proj p.2 = x <;> simp [h1, h2]
    | cons q rest' =>
      have hne : q :: rest' ≠ [] := List.cons_ne_nil _ _
      have hadj' : ∀ i (hi : i + 1 < (q :: rest').length),
          proj ((q :: rest')[i]).2 = proj ((q :: rest')[i + 1]).1 := fun i hi =>
        hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
      have hih := ih hne hadj'
      have hpq : proj p.2 = proj q.1 := hadj 0 (by simp)
      have hlast : (p :: q :: rest')[(p :: q :: rest').length - 1]'(by simp) =
          (q :: rest')[(q :: rest').length - 1]'(by simp) := by
        simp [List.length_cons]
      simp only [List.countP_cons, List.getElem_cons_zero] at hih ⊢
      rw [hlast, hpq]
      by_cases h1 : proj p.1 = x <;> by_cases h2 : proj q.1 = x <;> simp [h1, h2] at hih ⊢ <;> omega

private lemma list_countP_or {α : Type*} (P Q : α → Bool) (L : List α)
    (hdisj : ∀ a ∈ L, ¬ (P a = true ∧ Q a = true)) :
    L.countP (fun a => P a || Q a) = L.countP P + L.countP Q := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.countP_cons]
    have hd := hdisj a (by simp)
    have ih' := ih (fun b hb => hdisj b (List.mem_cons_of_mem a hb))
    cases hP : P a <;> cases hQ : Q a <;> simp_all <;> omega

private lemma exists_euler_orientation (S : Finset ℕ) (F : Finset (Sym2 ℕ))
    (hnd : ∀ e ∈ F, ¬ e.IsDiag)
    (hinc : ∀ e ∈ F, ∃ v ∈ S, v ∈ e)
    (heven : ∀ v ∈ S, Even (F.filter (fun e => v ∈ e)).card) :
    ∃ ori : Sym2 ℕ → ℕ × ℕ,
      (∀ e ∈ F, s((ori e).1, (ori e).2) = e) ∧
      (∀ v ∈ S, (F.filter (fun e => (ori e).1 = v)).card =
                (F.filter (fun e => (ori e).2 = v)).card) := by
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases hF : F = ∅
    · subst hF
      exact ⟨fun _ => (0, 0), by simp, by simp⟩
    · let proj (x : ℕ) : Option ℕ := if x ∈ S then some x else none
      have hedge_two : ∀ e ∈ F, ∃ a b : ℕ, e = s(a, b) ∧ a ≠ b := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          refine ⟨a, b, rfl, ?_⟩
          intro h; subst h; exact hnd s(a, a) he (Sym2.mk_isDiag_iff.mpr rfl)
      have hbdry_even : Even (F.filter (fun e => ∃ w ∈ e, w ∉ S)).card := by
        have hsum_even : Even (∑ v ∈ S, (F.filter (fun e => v ∈ e)).card) :=
          Finset.even_sum _ fun v hv => heven v hv
        have hswap : (∑ v ∈ S, (F.filter (fun e => v ∈ e)).card) =
            ∑ e ∈ F, (S.filter (fun v => v ∈ e)).card := by
          simp_rw [card_filter]
          exact sum_comm
        have hper_e : ∀ e ∈ F, (S.filter (fun v => v ∈ e)).card =
            if (∃ w ∈ e, w ∉ S) then 1 else 2 := by
          intro e he
          obtain ⟨a, b, rfl, hab⟩ := hedge_two e he
          obtain ⟨v, hvS, hve⟩ := hinc s(a, b) he
          simp only [Sym2.mem_iff] at hve
          by_cases hbd : ∃ w ∈ s(a, b), w ∉ S
          · rw [if_pos hbd]
            obtain ⟨w, hwe, hwS⟩ := hbd
            simp only [Sym2.mem_iff] at hwe
            rcases hve with hva | hvb <;> rcases hwe with hwa | hwb
            · exact (hwS (hwa ▸ hva ▸ hvS)).elim
            · have : S.filter (fun x => x ∈ s(a, b)) = {a} := by
                ext x; simp only [mem_filter, Sym2.mem_iff, mem_singleton]
                constructor
                · rintro ⟨hxS, rfl | rfl⟩
                  · rfl
                  · exact (hwS (hwb ▸ hxS)).elim
                · rintro rfl; exact ⟨hva ▸ hvS, Or.inl rfl⟩
              rw [this, card_singleton]
            · have : S.filter (fun x => x ∈ s(a, b)) = {b} := by
                ext x; simp only [mem_filter, Sym2.mem_iff, mem_singleton]
                constructor
                · rintro ⟨hxS, rfl | rfl⟩
                  · exact (hwS (hwa ▸ hxS)).elim
                  · rfl
                · rintro rfl; exact ⟨hvb ▸ hvS, Or.inr rfl⟩
              rw [this, card_singleton]
            · exact (hwS (hwb ▸ hvb ▸ hvS)).elim
          · rw [if_neg hbd]
            push_neg at hbd
            have haS : a ∈ S := by by_contra h; exact h (hbd a (by simp))
            have hbS : b ∈ S := by by_contra h; exact h (hbd b (by simp))
            have : S.filter (fun x => x ∈ s(a, b)) = {a, b} := by
              ext x; simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
              constructor
              · rintro ⟨_, h⟩; exact h
              · rintro (rfl | rfl); exact ⟨haS, Or.inl rfl⟩; exact ⟨hbS, Or.inr rfl⟩
            rw [this, card_pair hab]
        rw [hswap, sum_congr rfl hper_e] at hsum_even
        have hsplit : (∑ e ∈ F, if (∃ w ∈ e, w ∉ S) then 1 else 2) =
            (F.filter (fun e => ∃ w ∈ e, w ∉ S)).card +
            2 * (F.filter (fun e => ¬ ∃ w ∈ e, w ∉ S)).card := by
          have := (sum_filter_add_sum_filter_not F (fun e => ∃ w ∈ e, w ∉ S)
            (fun e => if (∃ w ∈ e, w ∉ S) then 1 else 2)).symm
          rw [this]
          congr 1
          · rw [sum_congr rfl (fun e he => if_pos (mem_filter.mp he).2), sum_const, smul_eq_mul, mul_one]
          · rw [sum_congr rfl (fun e he => if_neg (mem_filter.mp he).2), sum_const, smul_eq_mul, mul_comm]
        rw [hsplit] at hsum_even
        exact (Nat.even_add.mp hsum_even).mpr (even_two_mul _)
      let isTrail (L : List (ℕ × ℕ)) : Prop :=
        (∀ p ∈ L, s(p.1, p.2) ∈ F) ∧
        (L.map fun p => s(p.1, p.2)).Nodup ∧
        ∀ i (hi : i + 1 < L.length), proj (L[i]).2 = proj (L[i + 1]).1
      have hneF : F.Nonempty := nonempty_iff_ne_empty.mpr hF
      obtain ⟨e₀, he₀⟩ := hneF
      obtain ⟨a₀, b₀, rfl, _⟩ := hedge_two e₀ he₀
      have hbound : ∀ L, isTrail L → L.length ≤ F.card := by
        intro L ⟨hmem, hndL, _⟩
        have hsub : (L.map fun p => s(p.1, p.2)).toFinset ⊆ F := by
          intro e he
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
          exact hmem p hp
        calc L.length = (L.map fun p => s(p.1, p.2)).length := (List.length_map _).symm
          _ = (L.map fun p => s(p.1, p.2)).toFinset.card := (List.toFinset_card_of_nodup hndL).symm
          _ ≤ F.card := card_le_card hsub
      let lens := (Finset.range (F.card + 1)).filter fun k => ∃ L, isTrail L ∧ L.length = k
      have h1_mem : 1 ∈ lens := by
        refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
        · have : 0 < F.card := card_pos.mpr ⟨s(a₀, b₀), he₀⟩; omega
        · exact ⟨[(a₀, b₀)], ⟨by simp [he₀], by simp, by intro i hi; simp at hi⟩, rfl⟩
      let kmax := lens.max' ⟨1, h1_mem⟩
      have hkmax_mem : kmax ∈ lens := max'_mem lens ⟨1, h1_mem⟩
      obtain ⟨L, hL, hLlen⟩ := (mem_filter.mp hkmax_mem).2
      have hLpos : 0 < L.length := by
        have : 1 ≤ kmax := le_max' lens 1 h1_mem
        omega
      have hLne : L ≠ [] := List.length_pos_iff.mp hLpos
      let lastP := L[L.length - 1]
      let x := proj lastP.2
      let usedEdges : Finset (Sym2 ℕ) := (L.map fun p => s(p.1, p.2)).toFinset
      have hno_ext : ∀ e ∈ F, e ∉ usedEdges → ∀ u w, e = s(u, w) → proj u ≠ x := by
        intro e he hnot u w heq hpu
        let L' := L ++ [(u, w)]
        have hL' : isTrail L' := by
          refine ⟨?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_append.mp hp with h | h
            · exact hL.1 p h
            · simp only [List.mem_singleton] at h; rw [h, ← heq]; exact he
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hL.2.1, List.nodup_singleton _, ?_⟩
            intro e₁ he₁ e₂ he₂
            simp only [List.mem_singleton] at he₂
            subst e₂
            intro heq'
            subst heq'
            exact hnot (heq ▸ List.mem_toFinset.mpr he₁)
          · intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i + 1 < L.length
            · simp only [L', List.getElem_append_left (by omega : i < L.length),
                List.getElem_append_left hlt]
              exact hL.2.2 i hlt
            · have hi_eq : i = L.length - 1 := by omega
              subst hi_eq
              have h1 : L'[L.length - 1] = lastP := by
                simp [L', lastP, List.getElem_append_left (by omega : L.length - 1 < L.length)]
              have h2 : L'[L.length - 1 + 1] = (u, w) := by
                have : L.length - 1 + 1 = L.length := by omega
                simp [L', this]
              rw [h1, h2]
              exact hpu.symm
        have hlen' : L'.length = kmax + 1 := by simp [L', hLlen]
        have hle' : kmax + 1 ≤ F.card := hlen' ▸ hbound L' hL'
        have hmem' : kmax + 1 ∈ lens := mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨L', hL', hlen'⟩⟩
        have := le_max' lens (kmax + 1) hmem'
        omega
      have hproj_ne : ∀ e ∈ F, ∀ u w, e = s(u, w) → proj u ≠ proj w := by
        intro e he u w heq hp
        have hne : u ≠ w := by intro h; subst h; exact hnd e he (heq ▸ Sym2.mk_isDiag_iff.mpr rfl)
        by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;> simp [proj, hu, hw] at hp
        · exact hne hp
        · obtain ⟨v, hvS, hve⟩ := hinc e he
          rw [heq, Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · exact hu hvS
          · exact hw hvS
      have hx_start : proj (L[0]).1 = x := by
        by_contra hne
        let incF := F.filter (fun e => ∃ u ∈ e, proj u = x)
        have hincF_even : Even incF.card := by
          cases hx : x with
          | some v =>
            have hvS : v ∈ S := by
              dsimp [x, proj] at hx
              by_cases h : lastP.2 ∈ S
              · rw [if_pos h] at hx; exact (Option.some.inj hx) ▸ h
              · rw [if_neg h] at hx; cases hx
            have heq : incF = F.filter (fun e => v ∈ e) := by
              ext e; simp only [incF, mem_filter]
              refine and_congr_right fun _ => ?_
              constructor
              · rintro ⟨u, hue, hpu⟩
                rw [hx] at hpu; dsimp [proj] at hpu
                by_cases hu : u ∈ S
                · rw [if_pos hu] at hpu; exact (Option.some.inj hpu) ▸ hue
                · rw [if_neg hu] at hpu; cases hpu
              · intro hve; exact ⟨v, hve, by simp [proj, hvS, hx]⟩
            rw [heq]; exact heven v hvS
          | none =>
            have heq : incF = F.filter (fun e => ∃ w ∈ e, w ∉ S) := by
              ext e; simp only [incF, mem_filter]
              refine and_congr_right fun _ => ?_
              constructor
              · rintro ⟨u, hue, hpu⟩
                rw [hx] at hpu; dsimp [proj] at hpu
                by_cases hu : u ∈ S
                · rw [if_pos hu] at hpu; cases hpu
                · exact ⟨u, hue, hu⟩
              · rintro ⟨w, hwe, hwS⟩
                exact ⟨w, hwe, by simp [proj, hwS, hx]⟩
            rw [heq]; exact hbdry_even
        have hsub_used : incF ⊆ usedEdges := by
          intro e he
          have heF := (mem_filter.mp he).1
          obtain ⟨u, hue, hpu⟩ := (mem_filter.mp he).2
          obtain ⟨a, b, hab, _⟩ := hedge_two e heF
          rw [hab, Sym2.mem_iff] at hue
          by_contra hnot
          rcases hue with rfl | rfl
          · exact hno_ext e heF hnot u b hab hpu
          · exact hno_ext e heF hnot u a (hab.trans (Sym2.eq_swap)) hpu
        have hcount_eq : incF.card =
            (L.countP fun p => decide (proj p.1 = x)) +
            (L.countP fun p => decide (proj p.2 = x)) := by
          have hmem_iff : ∀ p ∈ L, s(p.1, p.2) ∈ incF ↔ proj p.1 = x ∨ proj p.2 = x := by
            intro p hp
            have hpF := hL.1 p hp
            simp only [incF, mem_filter, hpF, true_and, Sym2.mem_iff]
            constructor
            · rintro ⟨u, rfl | rfl, hpu⟩; exact Or.inl hpu; exact Or.inr hpu
            · rintro (h | h); exact ⟨p.1, Or.inl rfl, h⟩; exact ⟨p.2, Or.inr rfl, h⟩
          have hcard1 : incF.card = L.countP (fun p : ℕ × ℕ => decide (proj p.1 = x) || decide (proj p.2 = x)) := by
            have hfilt : incF = ((L.filter (fun p : ℕ × ℕ => decide (proj p.1 = x) || decide (proj p.2 = x))).map
                (fun p : ℕ × ℕ => s(p.1, p.2))).toFinset := by
              ext e
              simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
              constructor
              · intro he
                have heu := hsub_used he
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heu)
                exact ⟨p, ⟨hp, (hmem_iff p hp).mp he⟩, rfl⟩
              · rintro ⟨p, ⟨hp, hpx⟩, rfl⟩
                exact (hmem_iff p hp).mpr hpx
            rw [hfilt, List.toFinset_card_of_nodup, List.length_map, List.countP_eq_length_filter]
            exact hL.2.1.sublist (List.Sublist.map _ List.filter_sublist)
          rw [hcard1]
          exact list_countP_or (fun p : ℕ × ℕ => decide (proj p.1 = x))
            (fun p : ℕ × ℕ => decide (proj p.2 = x)) L fun p hp ⟨h1, h2⟩ =>
              hproj_ne s(p.1, p.2) (hL.1 p hp) p.1 p.2 rfl
                ((decide_eq_true_eq.mp h1).trans (decide_eq_true_eq.mp h2).symm)
        have hshift := trail_count_eq proj x L hLne hL.2.2
        have hlast_eq : proj (L[L.length - 1]).2 = x := rfl
        rw [if_neg hne, if_pos hlast_eq] at hshift
        rw [hcount_eq] at hincF_even
        obtain ⟨t, ht⟩ := hincF_even
        omega
      have hused_sub : usedEdges ⊆ F := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        exact hL.1 p hp
      have hused_pos : 0 < usedEdges.card := by
        rw [List.toFinset_card_of_nodup hL.2.1, List.length_map]; exact hLpos
      have hbal_L : ∀ v ∈ S,
          (L.countP fun p => decide (p.1 = v)) = (L.countP fun p => decide (p.2 = v)) := by
        intro v hv
        have htr := trail_count_eq proj (some v) L hLne hL.2.2
        have hlast_eq : proj (L[0]).1 = proj (L[L.length - 1]).2 := hx_start
        rw [hlast_eq] at htr
        have h1 : ∀ u : ℕ, proj u = some v ↔ u = v := by
          intro u; dsimp [proj]
          split_ifs with hu
          · simp
          · simp only [reduceCtorEq, false_iff]; rintro rfl; exact hu hv
        have hc1 : (L.countP fun p => decide (proj p.1 = some v)) =
            (L.countP fun p => decide (p.1 = v)) := by
          congr 1; funext p; simp [h1]
        have hc2 : (L.countP fun p => decide (proj p.2 = some v)) =
            (L.countP fun p => decide (p.2 = v)) := by
          congr 1; funext p; simp [h1]
        rw [hc1, hc2] at htr
        omega
      -- Define oriL on usedEdges using List.find?
      let oriL (e : Sym2 ℕ) : ℕ × ℕ :=
        match L.find? (fun p => decide (s(p.1, p.2) = e)) with
        | some p => p
        | none => (0, 0)
      have horiL_mem : ∀ p ∈ L, oriL s(p.1, p.2) = p := by
        intro p hp
        dsimp [oriL]
        have hsome : (L.find? (fun q => decide (s(q.1, q.2) = s(p.1, p.2)))).isSome :=
          List.find?_isSome.mpr ⟨p, hp, by simp⟩
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
        rw [hq]
        have hq_mem : q ∈ L := List.mem_of_find?_eq_some hq
        have hq_eq : s(q.1, q.2) = s(p.1, p.2) := by simpa using List.find?_some hq
        -- By hL.2.1 (Nodup of L.map), q = p!
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq_mem
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hij : i = j := by
          have hnod := List.nodup_iff_injective_getElem.mp hL.2.1
          have := @hnod ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa using hq_eq)
          exact Fin.mk.inj this
        subst hij; rfl
      have hused_out : ∀ v ∈ S,
          (usedEdges.filter (fun e => (oriL e).1 = v)).card =
          (L.countP fun p => decide (p.1 = v)) := by
        intro v hv
        have hfilt : usedEdges.filter (fun e => (oriL e).1 = v) =
            ((L.filter (fun p => decide (p.1 = v))).map fun p => s(p.1, p.2)).toFinset := by
          ext e
          simp only [mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨he, hori⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
            rw [horiL_mem p hp] at hori
            exact ⟨p, ⟨hp, hori⟩, rfl⟩
          · rintro ⟨p, ⟨hp, hpv⟩, rfl⟩
            exact ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hp), by rw [horiL_mem p hp]; exact hpv⟩
        rw [hfilt, List.toFinset_card_of_nodup, List.length_map, List.countP_eq_length_filter]
        exact hL.2.1.sublist (List.Sublist.map _ List.filter_sublist)
      have hused_in : ∀ v ∈ S,
          (usedEdges.filter (fun e => (oriL e).2 = v)).card =
          (L.countP fun p => decide (p.2 = v)) := by
        intro v hv
        have hfilt : usedEdges.filter (fun e => (oriL e).2 = v) =
            ((L.filter (fun p => decide (p.2 = v))).map fun p => s(p.1, p.2)).toFinset := by
          ext e
          simp only [mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨he, hori⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
            rw [horiL_mem p hp] at hori
            exact ⟨p, ⟨hp, hori⟩, rfl⟩
          · rintro ⟨p, ⟨hp, hpv⟩, rfl⟩
            exact ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hp), by rw [horiL_mem p hp]; exact hpv⟩
        rw [hfilt, List.toFinset_card_of_nodup, List.length_map, List.countP_eq_length_filter]
        exact hL.2.1.sublist (List.Sublist.map _ List.filter_sublist)
      let F' := F \ usedEdges
      have hF'_lt : F'.card < n := by
        rw [← hcard, card_sdiff, inter_eq_left.mpr hused_sub]
        have := card_le_card hused_sub
        omega
      have hF'_even : ∀ v ∈ S, Even (F'.filter (fun e => v ∈ e)).card := by
        intro v hv
        have hsplit : (F.filter (fun e => v ∈ e)).card =
            (F'.filter (fun e => v ∈ e)).card + (usedEdges.filter (fun e => v ∈ e)).card := by
          have : F.filter (fun e => v ∈ e) =
              (F'.filter (fun e => v ∈ e)) ∪ (usedEdges.filter (fun e => v ∈ e)) := by
            ext e; simp only [F', mem_union, mem_filter, mem_sdiff]
            by_cases hu : e ∈ usedEdges
            · simp [hu, hused_sub hu]
            · simp [hu]
          rw [this, card_union_of_disjoint]
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
        have hused_ev : Even (usedEdges.filter (fun e => v ∈ e)).card := by
          have hdisj : Disjoint (usedEdges.filter (fun e => (oriL e).1 = v))
              (usedEdges.filter (fun e => (oriL e).2 = v)) := by
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro e h1 h2
            have he := (mem_filter.mp h1).1
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
            have hp1 := (mem_filter.mp h1).2
            have hp2 := (mem_filter.mp h2).2
            rw [horiL_mem p hp] at hp1 hp2
            exact hnd s(p.1, p.2) (hL.1 p hp) (Sym2.mk_isDiag_iff.mpr (hp1.trans hp2.symm))
          have hunion : usedEdges.filter (fun e => v ∈ e) =
              usedEdges.filter (fun e => (oriL e).1 = v) ∪
              usedEdges.filter (fun e => (oriL e).2 = v) := by
            ext e
            simp only [mem_union, mem_filter]
            constructor
            · rintro ⟨he, hve⟩
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
              rw [horiL_mem p hp]
              rw [Sym2.mem_iff] at hve
              rcases hve with rfl | rfl
              · exact Or.inl ⟨he, rfl⟩
              · exact Or.inr ⟨he, rfl⟩
            · rintro (⟨he, h1⟩ | ⟨he, h2⟩) <;>
              · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
                rw [horiL_mem p hp] at *
                refine ⟨he, ?_⟩
                simp [Sym2.mem_iff, *]
          rw [hunion, card_union_of_disjoint hdisj, hused_out v hv, hused_in v hv, hbal_L v hv]
          exact ⟨_, rfl⟩
        have hFv := heven v hv
        rw [hsplit] at hFv
        exact (Nat.even_add.mp hFv).mpr hused_ev
      obtain ⟨ori', hori'_eq, hori'_bal⟩ := ih F'.card hF'_lt F'
        (fun e he => hnd e (mem_sdiff.mp he).1)
        (fun e he => hinc e (mem_sdiff.mp he).1)
        hF'_even rfl
      let ori (e : Sym2 ℕ) : ℕ × ℕ := if e ∈ usedEdges then oriL e else ori' e
      refine ⟨ori, ?_, ?_⟩
      · intro e he
        by_cases hu : e ∈ usedEdges
        · dsimp [ori]; rw [if_pos hu]
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
          rw [horiL_mem p hp]
        · dsimp [ori]; rw [if_neg hu]
          exact hori'_eq e (mem_sdiff.mpr ⟨he, hu⟩)
      · intro v hv
        have hsplit_out : (F.filter (fun e => (ori e).1 = v)).card =
            (F'.filter (fun e => (ori' e).1 = v)).card +
            (usedEdges.filter (fun e => (oriL e).1 = v)).card := by
          have : F.filter (fun e => (ori e).1 = v) =
              F'.filter (fun e => (ori' e).1 = v) ∪
              usedEdges.filter (fun e => (oriL e).1 = v) := by
            ext e; simp only [F', ori, mem_union, mem_filter, mem_sdiff]
            by_cases hu : e ∈ usedEdges
            · simp [hu, hused_sub hu]
            · simp [hu]
          rw [this, card_union_of_disjoint]
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
        have hsplit_in : (F.filter (fun e => (ori e).2 = v)).card =
            (F'.filter (fun e => (ori' e).2 = v)).card +
            (usedEdges.filter (fun e => (oriL e).2 = v)).card := by
          have : F.filter (fun e => (ori e).2 = v) =
              F'.filter (fun e => (ori' e).2 = v) ∪
              usedEdges.filter (fun e => (oriL e).2 = v) := by
            ext e; simp only [F', ori, mem_union, mem_filter, mem_sdiff]
            by_cases hu : e ∈ usedEdges
            · simp [hu, hused_sub hu]
            · simp [hu]
          rw [this, card_union_of_disjoint]
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
        rw [hsplit_out, hsplit_in, hori'_bal v hv, hused_out v hv, hused_in v hv, hbal_L v hv]

private lemma even_deg_local_routes (G' : SimpleGraph ℕ) (S : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hloc' : ∀ v, (G'.neighborSet v).Finite)
    (hdeg : ∀ v ∈ S, ((hloc' v).toFinset).card = 2 * k) :
    ∃ p q : ℕ → ℕ,
      (∀ v ∈ S, G'.Adj v (p v) ∧ G'.Adj v (q v) ∧ p v ≠ q v) ∧
      ∀ v ∈ S, ∀ w ∈ S, q v = w ↔ p w = v := by
  let nbr' (v : ℕ) : Finset ℕ := (hloc' v).toFinset
  have hmem_nbr' : ∀ {v w : ℕ}, w ∈ nbr' v ↔ G'.Adj v w := by
    intro v w; simp [nbr', SimpleGraph.mem_neighborSet]
  let E : Finset (Sym2 ℕ) := S.biUnion fun v => (nbr' v).image (fun w => s(v, w))
  have hE_mem : ∀ e, e ∈ E ↔ ∃ u w, e = s(u, w) ∧ G'.Adj u w ∧ (u ∈ S ∨ w ∈ S) := by
    intro e
    simp only [E, mem_biUnion, mem_image, hmem_nbr']
    constructor
    · rintro ⟨v, hvS, w, hvw, rfl⟩; exact ⟨v, w, rfl, hvw, Or.inl hvS⟩
    · rintro ⟨u, w, rfl, huw, huS | hwS⟩
      · exact ⟨u, huS, w, huw, rfl⟩
      · exact ⟨w, hwS, u, huw.symm, Sym2.eq_swap⟩
  have hnd : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    obtain ⟨u, w, rfl, huw, _⟩ := (hE_mem e).mp he
    simp [huw.ne]
  have hinc : ∀ e ∈ E, ∃ v ∈ S, v ∈ e := by
    intro e he
    obtain ⟨u, w, rfl, _, huS | hwS⟩ := (hE_mem e).mp he
    · exact ⟨u, huS, by simp⟩
    · exact ⟨w, hwS, by simp⟩
  have hdeg_E : ∀ v ∈ S, (E.filter (fun e => v ∈ e)).card = 2 * k := by
    intro v hv
    have heq : E.filter (fun e => v ∈ e) = (nbr' v).image (fun w => s(v, w)) := by
      ext e
      simp only [mem_filter, mem_image, hmem_nbr']
      constructor
      · rintro ⟨he, hve⟩
        obtain ⟨u, w, rfl, huw, _⟩ := (hE_mem e).mp he
        rw [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact ⟨w, huw, rfl⟩
        · exact ⟨u, huw.symm, Sym2.eq_swap⟩
      · rintro ⟨w, hvw, rfl⟩
        exact ⟨(hE_mem _).mpr ⟨v, w, rfl, hvw, Or.inl hv⟩, by simp⟩
    rw [heq, card_image_of_injective]
    · exact hdeg v hv
    · intro w₁ w₂ h
      have := Sym2.eq_iff.mp h
      rcases this with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
  obtain ⟨ori, hori_eq, hori_bal⟩ := exists_euler_orientation S E hnd hinc
    (fun v hv => ⟨k, by rw [hdeg_E v hv]; omega⟩)
  have hori_adj : ∀ e ∈ E, G'.Adj (ori e).1 (ori e).2 := by
    intro e he
    obtain ⟨u, w, rfl, huw, _⟩ := (hE_mem e).mp he
    have heq := hori_eq s(u, w) he
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact huw
    · rw [h1, h2]; exact huw.symm
  have hout_eq : ∀ v ∈ S, (E.filter (fun e => (ori e).1 = v)).card = k := by
    intro v hv
    have hdisj : Disjoint (E.filter (fun e => (ori e).1 = v)) (E.filter (fun e => (ori e).2 = v)) := by
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro e h1 h2
      have hadj := hori_adj e (mem_filter.mp h1).1
      rw [(mem_filter.mp h1).2, (mem_filter.mp h2).2] at hadj
      exact G'.loopless.irrefl v hadj
    have hunion : E.filter (fun e => v ∈ e) =
        E.filter (fun e => (ori e).1 = v) ∪ E.filter (fun e => (ori e).2 = v) := by
      ext e; simp only [mem_union, mem_filter]
      constructor
      · rintro ⟨he, hve⟩
        rw [← hori_eq e he, Sym2.mem_iff] at hve
        rcases hve with h1 | h2
        · exact Or.inl ⟨he, h1.symm⟩
        · exact Or.inr ⟨he, h2.symm⟩
      · rintro (⟨he, h1⟩ | ⟨he, h2⟩)
        · exact ⟨he, by rw [← hori_eq e he, h1]; simp⟩
        · exact ⟨he, by rw [← hori_eq e he, h2]; simp⟩
    have htot := hdeg_E v hv
    have hbal := hori_bal v hv
    rw [hunion, card_union_of_disjoint hdisj] at htot
    omega
  have hin_eq : ∀ v ∈ S, (E.filter (fun e => (ori e).2 = v)).card = k := by
    intro v hv; rw [← hori_bal v hv]; exact hout_eq v hv
  -- Boundary sets E_out and E_in have the same cardinality m
  let E_out := E.filter fun e => (ori e).1 ∈ S ∧ (ori e).2 ∉ S
  let E_in := E.filter fun e => (ori e).1 ∉ S ∧ (ori e).2 ∈ S
  let E_int := E.filter fun e => (ori e).1 ∈ S ∧ (ori e).2 ∈ S
  have hm_eq : E_out.card = E_in.card := by
    have hsum_out : (∑ v ∈ S, (E.filter (fun e => (ori e).1 = v)).card) = E_int.card + E_out.card := by
      have h1 : (∑ v ∈ S, (E.filter (fun e => (ori e).1 = v)).card) =
          (E.filter fun e => (ori e).1 ∈ S).card := by
        rw [← card_biUnion]
        · congr 1; ext e; simp only [mem_biUnion, mem_filter]
          constructor
          · rintro ⟨v, hv, he, rfl⟩; exact ⟨he, hv⟩
          · rintro ⟨he, hv⟩; exact ⟨(ori e).1, hv, he, rfl⟩
        · intro v₁ _ v₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro e h1 h2
          exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [h1]
      have hdisj : Disjoint E_int E_out := by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
      rw [← card_union_of_disjoint hdisj]
      congr 1; ext e; simp only [E_int, E_out, mem_union, mem_filter]; tauto
    have hsum_in : (∑ v ∈ S, (E.filter (fun e => (ori e).2 = v)).card) = E_int.card + E_in.card := by
      have h1 : (∑ v ∈ S, (E.filter (fun e => (ori e).2 = v)).card) =
          (E.filter fun e => (ori e).2 ∈ S).card := by
        rw [← card_biUnion]
        · congr 1; ext e; simp only [mem_biUnion, mem_filter]
          constructor
          · rintro ⟨v, hv, he, rfl⟩; exact ⟨he, hv⟩
          · rintro ⟨he, hv⟩; exact ⟨(ori e).2, hv, he, rfl⟩
        · intro v₁ _ v₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro e h1 h2
          exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [h1]
      have hdisj : Disjoint E_int E_in := by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
      rw [← card_union_of_disjoint hdisj]
      congr 1; ext e; simp only [E_int, E_in, mem_union, mem_filter]; tauto
    have hbal_sum : (∑ v ∈ S, (E.filter (fun e => (ori e).1 = v)).card) =
        (∑ v ∈ S, (E.filter (fun e => (ori e).2 = v)).card) :=
      sum_congr rfl fun v hv => hori_bal v hv
    omega
  let m := E_out.card
  obtain ⟨eOut⟩ : Nonempty (Fin m ≃ {e : Sym2 ℕ // e ∈ E_out}) :=
    ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe E_out)).symm⟩
  obtain ⟨eIn⟩ : Nonempty (Fin m ≃ {e : Sym2 ℕ // e ∈ E_in}) :=
    ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ← hm_eq])).symm⟩
  let L := {v : ℕ // v ∈ S} ⊕ Fin m
  let N (x : L) : Finset L :=
    match x with
    | Sum.inl v =>
      (S.attach.filter fun w => ∃ e ∈ E, ori e = (v.1, w.1)).image Sum.inl ∪
      (Finset.univ.filter fun i : Fin m => (ori (eOut i).1).1 = v.1).image Sum.inr
    | Sum.inr i =>
      {Sum.inr i} ∪
      (S.attach.filter fun w => (ori (eIn i).1).2 = w.1).image Sum.inl
  -- Verify Hall's condition for N!
  have hHall : ∀ A : Finset L, A.card ≤ (A.biUnion N).card := by
    intro A
    let AS : Finset {v : ℕ // v ∈ S} := A.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    let Am : Finset (Fin m) := A.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
    let B := A.biUnion N
    let BS : Finset {v : ℕ // v ∈ S} := B.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    let Bm : Finset (Fin m) := B.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
    have hA_card : A.card = AS.card + Am.card := by
      have hdisj : Disjoint (AS.image Sum.inl) (Am.image Sum.inr) := by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1
        obtain ⟨_, _, h⟩ := mem_image.mp h2
        cases h
      have hunion : A = AS.image Sum.inl ∪ Am.image Sum.inr := by
        ext x; rcases x with v | i
        · constructor
          · intro h; exact mem_union_left _ (mem_image.mpr ⟨v, mem_preimage.mpr h, rfl⟩)
          · intro h; rcases mem_union.mp h with h1 | h2
            · obtain ⟨u, hu, heq⟩ := mem_image.mp h1; cases heq; exact mem_preimage.mp hu
            · obtain ⟨_, _, heq⟩ := mem_image.mp h2; cases heq
        · constructor
          · intro h; exact mem_union_right _ (mem_image.mpr ⟨i, mem_preimage.mpr h, rfl⟩)
          · intro h; rcases mem_union.mp h with h1 | h2
            · obtain ⟨_, _, heq⟩ := mem_image.mp h1; cases heq
            · obtain ⟨j, hj, heq⟩ := mem_image.mp h2; cases heq; exact mem_preimage.mp hj
      rw [hunion, card_union_of_disjoint hdisj, card_image_of_injective _ Sum.inl_injective,
        card_image_of_injective _ Sum.inr_injective]
    have hB_card : B.card = BS.card + Bm.card := by
      have hdisj : Disjoint (BS.image Sum.inl) (Bm.image Sum.inr) := by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1
        obtain ⟨_, _, h⟩ := mem_image.mp h2
        cases h
      have hunion : B = BS.image Sum.inl ∪ Bm.image Sum.inr := by
        ext x; rcases x with v | i
        · constructor
          · intro h; exact mem_union_left _ (mem_image.mpr ⟨v, mem_preimage.mpr h, rfl⟩)
          · intro h; rcases mem_union.mp h with h1 | h2
            · obtain ⟨u, hu, heq⟩ := mem_image.mp h1; cases heq; exact mem_preimage.mp hu
            · obtain ⟨_, _, heq⟩ := mem_image.mp h2; cases heq
        · constructor
          · intro h; exact mem_union_right _ (mem_image.mpr ⟨i, mem_preimage.mpr h, rfl⟩)
          · intro h; rcases mem_union.mp h with h1 | h2
            · obtain ⟨_, _, heq⟩ := mem_image.mp h1; cases heq
            · obtain ⟨j, hj, heq⟩ := mem_image.mp h2; cases heq; exact mem_preimage.mp hj
      rw [hunion, card_union_of_disjoint hdisj, card_image_of_injective _ Sum.inl_injective,
        card_image_of_injective _ Sum.inr_injective]
    have hAm_sub : Am ⊆ Bm := by
      intro i hi
      exact mem_preimage.mpr (mem_biUnion.mpr ⟨Sum.inr i, mem_preimage.mp hi, by simp [N]⟩)
    -- Count outgoing edges from AS:
    let E_AS_BS := E.filter fun e => (∃ v ∈ AS, (ori e).1 = v.1) ∧ (∃ w ∈ BS, (ori e).2 = w.1)
    let E_AS_Bm := E.filter fun e => (∃ v ∈ AS, (ori e).1 = v.1) ∧ (ori e).2 ∉ S
    have hAS_out : k * AS.card = E_AS_BS.card + E_AS_Bm.card := by
      have h1 : k * AS.card = (E.filter fun e => ∃ v ∈ AS, (ori e).1 = v.1).card := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        calc (∑ _v ∈ AS, k) = ∑ v ∈ AS, (E.filter (fun e => (ori e).1 = v.1)).card :=
              sum_congr rfl fun v _ => (hout_eq v.1 v.2).symm
          _ = (AS.biUnion fun v => E.filter (fun e => (ori e).1 = v.1)).card := by
              rw [card_biUnion (fun v₁ _ v₂ _ hne => by
                change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
                exact hne (Subtype.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)))]
          _ = _ := by
              congr 1; ext e; simp only [mem_biUnion, mem_filter]; constructor
              · rintro ⟨w, hw, he, h2⟩; exact ⟨he, w, hw, h2⟩
              · rintro ⟨he, w, hw, h2⟩; exact ⟨w, hw, he, h2⟩
      rw [h1]
      have hdisj : Disjoint E_AS_BS E_AS_Bm := by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨w, _, hw⟩ := (mem_filter.mp h1).2.2
        exact (mem_filter.mp h2).2.2 (hw ▸ w.2)
      rw [← card_union_of_disjoint hdisj]
      congr 1; ext e
      simp only [E_AS_BS, E_AS_Bm, mem_union, mem_filter]
      constructor
      · rintro ⟨he, v, hvAS, hv1⟩
        by_cases hwS : (ori e).2 ∈ S
        · left
          refine ⟨he, ⟨v, hvAS, hv1⟩, ⟨(ori e).2, hwS⟩, ?_, rfl⟩
          refine mem_preimage.mpr (mem_biUnion.mpr ⟨Sum.inl v, mem_preimage.mp hvAS, ?_⟩)
          simp only [N, mem_union, mem_image, mem_filter, mem_attach, true_and]
          left
          refine ⟨⟨(ori e).2, hwS⟩, ⟨e, he, Prod.ext hv1 rfl⟩, rfl⟩
        · exact Or.inr ⟨he, ⟨v, hvAS, hv1⟩, hwS⟩
      · rintro (⟨he, hv, _⟩ | ⟨he, hv, _⟩) <;> exact ⟨he, hv⟩
    -- E_AS_Bm.card ≤ Bm.card
    have hBm_ge : E_AS_Bm.card ≤ Bm.card := by
      have hinj : (E_AS_Bm.attach.image fun e =>
          eOut.symm ⟨e.1, mem_filter.mpr ⟨(mem_filter.mp e.2).1,
            let ⟨v, _, hv1⟩ := (mem_filter.mp e.2).2.1; hv1 ▸ v.2,
            (mem_filter.mp e.2).2.2⟩⟩) ⊆ Bm := by
        intro i hi
        obtain ⟨⟨e, he⟩, _, rfl⟩ := mem_image.mp hi
        obtain ⟨v, hvAS, hv1⟩ := (mem_filter.mp he).2.1
        refine mem_preimage.mpr (mem_biUnion.mpr ⟨Sum.inl v, mem_preimage.mp hvAS, ?_⟩)
        simp only [N, mem_union, mem_image, mem_filter, mem_univ, true_and]
        right
        refine ⟨eOut.symm ⟨e, mem_filter.mpr ⟨(mem_filter.mp he).1, hv1 ▸ v.2, (mem_filter.mp he).2.2⟩⟩, ?_, rfl⟩
        rw [eOut.apply_symm_apply]; exact hv1
      calc E_AS_Bm.card = E_AS_Bm.attach.card := (card_attach).symm
        _ = (E_AS_Bm.attach.image _).card := by
            rw [card_image_of_injective]
            intro ⟨e₁, _⟩ ⟨e₂, _⟩ h
            exact Subtype.ext (congrArg (fun x : {e : Sym2 ℕ // e ∈ E_out} => x.1) (eOut.symm.injective h))
        _ ≤ Bm.card := card_le_card hinj
    -- E_AS_BS.card + Am.card ≤ k * BS.card
    have hBS_in : E_AS_BS.card + Am.card ≤ k * BS.card := by
      let E_Am_BS := Am.image fun i => (eIn i).1
      have hAm_card' : E_Am_BS.card = Am.card :=
        card_image_of_injective _ (fun i j h => eIn.injective (Subtype.ext h))
      have hdisj : Disjoint E_AS_BS E_Am_BS := by
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨v, _, hv1⟩ := (mem_filter.mp h1).2.1
        obtain ⟨i, _, rfl⟩ := mem_image.mp h2
        exact (mem_filter.mp (eIn i).2).2.1 (hv1 ▸ v.2)
      have hsub : E_AS_BS ∪ E_Am_BS ⊆ E.filter fun e => ∃ w ∈ BS, (ori e).2 = w.1 := by
        intro e he
        rcases mem_union.mp he with h1 | h2
        · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, (mem_filter.mp h1).2.2⟩
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp h2
          have hiE := mem_filter.mp (eIn i).2
          refine mem_filter.mpr ⟨hiE.1, ⟨(ori (eIn i).1).2, hiE.2.2⟩, ?_, rfl⟩
          refine mem_preimage.mpr (mem_biUnion.mpr ⟨Sum.inr i, mem_preimage.mp hi, ?_⟩)
          simp only [N, mem_union, mem_image, mem_filter, mem_attach, true_and]
          right
          exact ⟨⟨(ori (eIn i).1).2, hiE.2.2⟩, rfl, rfl⟩
      have htot : (E.filter fun e => ∃ w ∈ BS, (ori e).2 = w.1).card = k * BS.card := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        calc (E.filter fun e => ∃ w ∈ BS, (ori e).2 = w.1).card
            = (BS.biUnion fun w => E.filter (fun e => (ori e).2 = w.1)).card := by
              congr 1; ext e; simp only [mem_biUnion, mem_filter]; constructor
              · rintro ⟨he, w, hw, h2⟩; exact ⟨w, hw, he, h2⟩
              · rintro ⟨w, hw, he, h2⟩; exact ⟨he, w, hw, h2⟩
          _ = ∑ w ∈ BS, (E.filter (fun e => (ori e).2 = w.1)).card := by
              rw [card_biUnion (fun w₁ _ w₂ _ hne => by
                change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
                exact hne (Subtype.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)))]
          _ = ∑ _w ∈ BS, k := sum_congr rfl fun w _ => hin_eq w.1 w.2
      calc E_AS_BS.card + Am.card
          = E_AS_BS.card + E_Am_BS.card := by rw [hAm_card']
        _ = (E_AS_BS ∪ E_Am_BS).card := (card_union_of_disjoint hdisj).symm
        _ ≤ (E.filter fun e => ∃ w ∈ BS, (ori e).2 = w.1).card := card_le_card hsub
        _ = k * BS.card := htot
    -- Combine the inequalities!
    have hAm_le_Bm : Am.card ≤ Bm.card := card_le_card hAm_sub
    have hmain : k * AS.card ≤ k * BS.card + (Bm.card - Am.card) := by
      omega
    have hdiv : AS.card ≤ BS.card + (Bm.card - Am.card) := by
      have hk_mul : Bm.card - Am.card ≤ k * (Bm.card - Am.card) := Nat.le_mul_of_pos_left _ (by omega)
      have : k * AS.card ≤ k * (BS.card + (Bm.card - Am.card)) := by
        rw [Nat.mul_add]; exact le_trans hmain (Nat.add_le_add_left hk_mul _)
      exact Nat.le_of_mul_le_mul_left this (by omega)
    change A.card ≤ B.card
    rw [hA_card, hB_card]
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hHall
  let fe : L ≃ L := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  -- Extract q and p from fe and fe.symm
  let q (v : ℕ) : ℕ :=
    if hv : v ∈ S then
      match fe (Sum.inl ⟨v, hv⟩) with
      | Sum.inl w => w.1
      | Sum.inr i => (ori (eOut i).1).2
    else 0
  let p (w : ℕ) : ℕ :=
    if hw : w ∈ S then
      match fe.symm (Sum.inl ⟨w, hw⟩) with
      | Sum.inl v => v.1
      | Sum.inr i => (ori (eIn i).1).1
    else 0
  have hq_ori : ∀ v (hv : v ∈ S), ∃ e ∈ E, ori e = (v, q v) := by
    intro v hv
    have hm := hf_mem (Sum.inl ⟨v, hv⟩)
    change fe (Sum.inl ⟨v, hv⟩) ∈ N (Sum.inl ⟨v, hv⟩) at hm
    dsimp [q]; rw [dif_pos hv]
    cases hfe : fe (Sum.inl ⟨v, hv⟩) with
    | inl w =>
      rw [hfe] at hm
      simp only [N, mem_union, mem_image, mem_filter, mem_attach, true_and] at hm
      rcases hm with ⟨w', ⟨e, he, hori⟩, hw'⟩ | ⟨_, _, h⟩
      · have hw_eq : w' = w := Sum.inl.inj hw'
        exact ⟨e, he, hw_eq ▸ hori⟩
      · cases h
    | inr i =>
      rw [hfe] at hm
      simp only [N, mem_union, mem_image, mem_filter, mem_univ, true_and] at hm
      rcases hm with ⟨_, _, h⟩ | ⟨i', hi', hii⟩
      · cases h
      · have hi_eq : i' = i := Sum.inr.inj hii
        subst hi_eq
        exact ⟨(eOut i').1, (mem_filter.mp (eOut i').2).1, Prod.ext hi' rfl⟩
  have hp_ori : ∀ w (hw : w ∈ S), ∃ e ∈ E, ori e = (p w, w) := by
    intro w hw
    have hm := hf_mem (fe.symm (Sum.inl ⟨w, hw⟩))
    change fe (fe.symm (Sum.inl ⟨w, hw⟩)) ∈ N (fe.symm (Sum.inl ⟨w, hw⟩)) at hm
    rw [fe.apply_symm_apply] at hm
    dsimp [p]; rw [dif_pos hw]
    cases hx : fe.symm (Sum.inl ⟨w, hw⟩) with
    | inl v =>
      rw [hx] at hm
      simp only [N, mem_union, mem_image, mem_filter, mem_attach, true_and] at hm
      rcases hm with ⟨w', ⟨e, he, hori⟩, hw'⟩ | ⟨_, _, h⟩
      · have hw_eq : w' = ⟨w, hw⟩ := Sum.inl.inj hw'
        exact ⟨e, he, by dsimp only; rw [hw_eq] at hori; exact hori⟩
      · cases h
    | inr i =>
      rw [hx] at hm
      simp only [N, mem_union, mem_image, mem_filter, mem_attach, true_and, mem_singleton] at hm
      rcases hm with h | ⟨w', hw', hww⟩
      · cases h
      · have hw_eq : w' = ⟨w, hw⟩ := Sum.inl.inj hww
        exact ⟨(eIn i).1, (mem_filter.mp (eIn i).2).1, by dsimp only; exact Prod.ext rfl (hw'.trans (congrArg Subtype.val hw_eq))⟩
  refine ⟨p, q, ?_, ?_⟩
  · intro v hv
    obtain ⟨ep, hep, hop⟩ := hp_ori v hv
    obtain ⟨eq_, heq_, hoq⟩ := hq_ori v hv
    have hadjp : G'.Adj v (p v) := by
      have := hori_adj ep hep; rw [hop] at this; exact this.symm
    have hadjq : G'.Adj v (q v) := by
      have := hori_adj eq_ heq_; rw [hoq] at this; exact this
    refine ⟨hadjp, hadjq, ?_⟩
    intro heq_pq
    have hse : ep = eq_ := by
      rw [← hori_eq ep hep, ← hori_eq eq_ heq_, hop, hoq, heq_pq, Sym2.eq_swap]
    rw [hse, hoq] at hop
    have hvv : v = p v := (Prod.mk.inj hop).1
    exact G'.loopless.irrefl (p v) (hvv ▸ hadjp)
  · intro v hv w hw
    constructor
    · intro hqv
      dsimp [q] at hqv; rw [dif_pos hv] at hqv
      cases hfe : fe (Sum.inl ⟨v, hv⟩) with
      | inl w' =>
        rw [hfe] at hqv
        have hw_eq : w' = ⟨w, hw⟩ := Subtype.ext hqv
        subst hw_eq
        have hsym : fe.symm (Sum.inl ⟨w, hw⟩) = Sum.inl ⟨v, hv⟩ := by
          rw [← hfe, fe.symm_apply_apply]
        dsimp [p]; rw [dif_pos hw, hsym]
      | inr i =>
        rw [hfe] at hqv; dsimp only at hqv
        exact ((mem_filter.mp (eOut i).2).2.2 (hqv ▸ hw)).elim
    · intro hpw
      dsimp [p] at hpw; rw [dif_pos hw] at hpw
      cases hfe : fe.symm (Sum.inl ⟨w, hw⟩) with
      | inl v' =>
        rw [hfe] at hpw
        have hv_eq : v' = ⟨v, hv⟩ := Subtype.ext hpw
        subst hv_eq
        have hfwd : fe (Sum.inl ⟨v, hv⟩) = Sum.inl ⟨w, hw⟩ := by
          rw [← hfe, fe.apply_symm_apply]
        dsimp [q]; rw [dif_pos hv, hfwd]
      | inr i =>
        rw [hfe] at hpw; dsimp only at hpw
        exact ((mem_filter.mp (eIn i).2).2.1 (hpw ▸ hv)).elim

end EvenRoutes

end MO440608H1

open MO440608H1


theorem OMA.solution : OMA.R_mo_440608_R1.H1 := by
  intro G hconn hloc htrans S
  have hd2 : 2 ≤ deg G hloc := two_le_deg G hloc hconn htrans
  by_cases hev : Even (deg G hloc)
  · obtain ⟨k, hk⟩ := hev
    have hk1 : 1 ≤ k := by omega
    exact even_deg_local_routes G S k hk1 hloc (fun v _ => by
      rw [show (hloc v).toFinset = nbr G hloc v from rfl,
        card_nbr_eq_deg G hloc htrans, hk]; omega)
  · obtain ⟨G', hloc', hle, hdeg'⟩ := exists_matching_covering G hloc hconn htrans S
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev
    have hk1 : 1 ≤ k := by omega
    obtain ⟨p, q, h1, h2⟩ := even_deg_local_routes G' S k hk1 hloc' (fun v hv => by
      rw [hdeg' v hv, hk]; omega)
    exact ⟨p, q, fun v hv => ⟨hle (h1 v hv).1, hle (h1 v hv).2.1, (h1 v hv).2.2⟩, h2⟩
