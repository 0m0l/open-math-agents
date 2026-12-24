import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace E19Leaf2T2SmallA

open Finset Function OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1 OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
open scoped Classical

private structure Star5K6Ctx where
  S : Fin 6 → Finset (Fin 13)
  E0 : Fin 6 → Finset (Finset (Fin 13))
  Act : Finset (Fin 13)
  Out : Finset (Fin 13)
  need0 : Fin 13 → ℕ
  hdeg : ∀ (c : Fin 5) (v : Fin 13), v ∈ Act → v ∉ S c.castSucc → 1 ≤ need0 v →
    need0 v + 1 ≤ ((((E0 c.castSucc).filter fun e => e.card = 2).filter fun e => Disjoint e (S c.castSucc)).filter fun e => v ∈ e).card

namespace Star5K6Ctx

private def W (ctx : Star5K6Ctx) (c : Fin 6) : Finset (Fin 13) := univ \ ctx.S c
private def K (ctx : Star5K6Ctx) (c : Fin 6) : Finset (Finset (Fin 13)) :=
  ((ctx.E0 c).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.S c)

private lemma deg_K_small_ge_need0_add_one (ctx : Star5K6Ctx)
    {tight2 : Finset (Fin 13)} (_hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (c : Fin 5) (_hSc : (ctx.S c.castSucc).card ≤ 6) (v : Fin 13)
    (hvA : v ∈ ctx.Act) (hv_notS : v ∉ ctx.S c.castSucc) (h1 : 1 ≤ ctx.need0 v) :
    ctx.need0 v + 1 ≤ ((ctx.K c.castSucc).filter fun e => v ∈ e).card :=
  ctx.hdeg c v hvA hv_notS h1

end Star5K6Ctx

/-- On a 7-vertex set `W`, if `U ⊆ W` has `|U| = 4`, every vertex of `U` has `deg_E ≥ 2`,
    at least 2 distinct vertices of `U` have `deg_E ≥ 3`, and `E` has an edge inside `U`,
    then `U` is coverable by a matching `M ⊆ E`. -/
private lemma matching_cover_4_deg3322_edge
    (W : Finset (Fin 13)) (hW7 : W.card = 7)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (U : Finset (Fin 13)) (hUW : U ⊆ W) (hU4 : U.card = 4)
    (hdeg2 : ∀ x ∈ U, 2 ≤ (E.filter fun e => x ∈ e).card)
    (hdeg3_2 : 2 ≤ (U.filter fun x => 3 ≤ (E.filter fun e => x ∈ e).card).card)
    (hedge : ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ ({u, v} : Finset (Fin 13)) ∈ E) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id := by
  obtain ⟨u, huU, v, hvU, huv, huvE⟩ := hedge
  have hZ3 : (W \ U).card = 3 := by rw [card_sdiff_of_subset hUW, hW7, hU4]
  have hpq2 : (U \ {u, v}).card = 2 := by
    rw [card_sdiff_of_subset (insert_subset huU (singleton_subset_iff.mpr hvU)), hU4, card_pair huv]
  obtain ⟨p, q, hpq, hUpq⟩ := card_eq_two.mp hpq2
  have hpU : p ∈ U := (mem_sdiff.mp (hUpq ▸ mem_insert_self p {q})).1
  have hqU : q ∈ U := (mem_sdiff.mp (hUpq ▸ mem_insert_of_mem (mem_singleton_self q))).1
  have hpu : p ≠ u := fun h => (mem_sdiff.mp (hUpq ▸ mem_insert_self p {q})).2 (by rw [h]; simp)
  have hpv : p ≠ v := fun h => (mem_sdiff.mp (hUpq ▸ mem_insert_self p {q})).2 (by rw [h]; simp)
  have hqu : q ≠ u := fun h => (mem_sdiff.mp (hUpq ▸ mem_insert_of_mem (mem_singleton_self q))).2 (by rw [h]; simp)
  have hqv : q ≠ v := fun h => (mem_sdiff.mp (hUpq ▸ mem_insert_of_mem (mem_singleton_self q))).2 (by rw [h]; simp)
  have hUeq : U = {u, v, p, q} := by
    ext x; simp only [mem_insert, mem_singleton]
    constructor
    · intro hxU
      by_cases h1 : x = u; · exact Or.inl h1
      by_cases h2 : x = v; · exact Or.inr (Or.inl h2)
      have hx' : x ∈ U \ {u, v} := mem_sdiff.mpr ⟨hxU, by simp [h1, h2]⟩
      rw [hUpq] at hx'; simp only [mem_insert, mem_singleton] at hx'
      exact Or.inr (Or.inr hx')
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hM2 : ∀ (a b c d : Fin 13), ({a, b} : Finset (Fin 13)) ∈ E → ({c, d} : Finset (Fin 13)) ∈ E →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d → U ⊆ ({a, b, c, d} : Finset (Fin 13)) →
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id :=
    fun a b c d hab hcd hac had hbc hbd hsub => by
      refine ⟨({({a, b} : Finset (Fin 13)), {c, d}} : Finset (Finset (Fin 13))),
        insert_subset hab (singleton_subset_iff.mpr hcd), ?_, ?_⟩
      · intro e₁ h1 e₂ h2 hne
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne
        · exact disjoint_left.mpr fun x hx1 hx2 => by
            simp only [mem_insert, mem_singleton] at hx1 hx2; rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
        · exact disjoint_left.mpr fun x hx1 hx2 => by
            simp only [mem_insert, mem_singleton] at hx1 hx2; rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
        · exact absurd rfl hne
      · intro x hx
        have h' := hsub hx; simp only [mem_insert, mem_singleton] at h'
        rcases h' with hxa | hxb | hxc | hxd
        · exact Finset.mem_biUnion.mpr ⟨({a, b} : Finset (Fin 13)), mem_insert_self _ _, hxa ▸ mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨({a, b} : Finset (Fin 13)), mem_insert_self _ _, hxb ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        · exact Finset.mem_biUnion.mpr ⟨({c, d} : Finset (Fin 13)), mem_insert_of_mem (mem_singleton_self _), hxc ▸ mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨({c, d} : Finset (Fin 13)), mem_insert_of_mem (mem_singleton_self _), hxd ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  have hM3 : ∀ (a b c d f g : Fin 13), ({a, b} : Finset (Fin 13)) ∈ E → ({c, d} : Finset (Fin 13)) ∈ E →
      ({f, g} : Finset (Fin 13)) ∈ E →
      Disjoint ({a, b} : Finset (Fin 13)) {c, d} → Disjoint ({a, b} : Finset (Fin 13)) {f, g} →
      Disjoint ({c, d} : Finset (Fin 13)) {f, g} → U ⊆ ({a, b, c, d, f, g} : Finset (Fin 13)) →
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id :=
    fun a b c d f g hab hcd hfg h12 h13 h23 hsub => by
      refine ⟨({({a, b} : Finset (Fin 13)), {c, d}, {f, g}} : Finset (Finset (Fin 13))),
        insert_subset hab (insert_subset hcd (singleton_subset_iff.mpr hfg)), ?_, ?_⟩
      · intro e₁ h1 e₂ h2 hne
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact h12
        · exact h13
        · exact h12.symm
        · exact absurd rfl hne
        · exact h23
        · exact h13.symm
        · exact h23.symm
        · exact absurd rfl hne
      · intro x hx
        have h' := hsub hx; simp only [mem_insert, mem_singleton] at h'
        rcases h' with hxa | hxb | hxc | hxd | hxf | hxg
        · exact Finset.mem_biUnion.mpr ⟨({a, b} : Finset (Fin 13)), mem_insert_self _ _, hxa ▸ mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨({a, b} : Finset (Fin 13)), mem_insert_self _ _, hxb ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        · exact Finset.mem_biUnion.mpr ⟨({c, d} : Finset (Fin 13)), mem_insert_of_mem (mem_insert_self _ _), hxc ▸ mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨({c, d} : Finset (Fin 13)), mem_insert_of_mem (mem_insert_self _ _), hxd ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        · exact Finset.mem_biUnion.mpr ⟨({f, g} : Finset (Fin 13)), mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hxf ▸ mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨({f, g} : Finset (Fin 13)), mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hxg ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  -- Helper: nbr set of x in E has card = deg_E(x), and every nbr is in W \ {x}
  have hnbr_card : ∀ x : Fin 13, (W.filter fun y => y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ E).card =
      (E.filter fun e => x ∈ e).card := fun x => by
    refine card_bij (fun y _ => ({x, y} : Finset (Fin 13))) ?_ ?_ ?_
    · intro y hy; exact mem_filter.mpr ⟨(mem_filter.mp hy).2.2, mem_insert_self _ _⟩
    · intro y1 hy1 y2 hy2 heq
      have h1 := (mem_filter.mp hy1).2.1
      have hmem : y1 ∈ ({x, y2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
      simp only [mem_insert, mem_singleton] at hmem
      exact hmem.resolve_left h1
    · intro e he
      have heE := (mem_filter.mp he).1; have hxe := (mem_filter.mp he).2
      have h1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hxe, hE2 e heE]
      obtain ⟨y, hy⟩ := card_eq_one.mp h1
      have hye : y ∈ e := mem_of_mem_erase (hy ▸ mem_singleton_self y)
      have hyx : y ≠ x := ne_of_mem_erase (hy ▸ mem_singleton_self y)
      have heq : ({x, y} : Finset (Fin 13)) = e := by
        refine eq_of_subset_of_card_le (insert_subset hxe (singleton_subset_iff.mpr hye)) ?_
        rw [card_pair hyx.symm, hE2 e heE]
      exact ⟨y, mem_filter.mpr ⟨hEW e heE hye, hyx, heq.symm ▸ heE⟩, heq⟩
  by_cases hpqE : ({p, q} : Finset (Fin 13)) ∈ E
  · exact hM2 u v p q huvE hpqE hpu.symm hqu.symm hpv.symm hqv.symm (by rw [hUeq])
  let Z := W \ U
  let Np := Z.filter fun z => ({p, z} : Finset (Fin 13)) ∈ E
  let Nq := Z.filter fun z => ({q, z} : Finset (Fin 13)) ∈ E
  by_cases hdisjZ : ∃ z1 ∈ Np, ∃ z2 ∈ Nq, z1 ≠ z2
  · obtain ⟨z1, hz1, z2, hz2, hz12⟩ := hdisjZ
    have hz1U : z1 ∉ U := (mem_sdiff.mp (mem_filter.mp hz1).1).2
    have hz2U : z2 ∉ U := (mem_sdiff.mp (mem_filter.mp hz2).1).2
    refine hM3 u v p z1 q z2 huvE (mem_filter.mp hz1).2 (mem_filter.mp hz2).2 ?_ ?_ ?_ ?_
    · exact disjoint_left.mpr fun x hx1 hx2 => by
        simp only [mem_insert, mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
        · exact hpu.symm rfl
        · exact hz1U huU
        · exact hpv.symm rfl
        · exact hz1U hvU
    · exact disjoint_left.mpr fun x hx1 hx2 => by
        simp only [mem_insert, mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
        · exact hqu.symm rfl
        · exact hz2U huU
        · exact hqv.symm rfl
        · exact hz2U hvU
    · exact disjoint_left.mpr fun x hx1 hx2 => by
        simp only [mem_insert, mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
        · exact hpq rfl
        · exact hz2U hpU
        · exact hz1U hqU
        · exact hz12 rfl
    · intro x hx; rw [hUeq] at hx; simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp
  push Not at hdisjZ
  -- Helper: if {p, a} ∈ E and {q, b} ∈ E for {a, b} = {u, v}, DONE!
  by_cases hcross1 : ({p, u} : Finset (Fin 13)) ∈ E ∧ ({q, v} : Finset (Fin 13)) ∈ E
  · exact hM2 p u q v hcross1.1 hcross1.2 hpq hpv hqu.symm huv (by rw [hUeq]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp)
  by_cases hcross2 : ({p, v} : Finset (Fin 13)) ∈ E ∧ ({q, u} : Finset (Fin 13)) ∈ E
  · exact hM2 p v q u hcross2.1 hcross2.2 hpq hpu hqv.symm huv.symm (by rw [hUeq]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp)
  -- Helper: bound deg_E(p) via Np and {u, v}
  have hNp_sub : W.filter (fun y => y ≠ p ∧ ({p, y} : Finset (Fin 13)) ∈ E) ⊆
      Np ∪ ({u, v} : Finset (Fin 13)).filter (fun y => ({p, y} : Finset (Fin 13)) ∈ E) := by
    intro y hy
    have hyW := (mem_filter.mp hy).1; have hyp := (mem_filter.mp hy).2.1; have hpyE := (mem_filter.mp hy).2.2
    by_cases hyU : y ∈ U
    · rw [hUeq] at hyU; simp only [mem_insert, mem_singleton] at hyU
      rcases hyU with rfl | rfl | rfl | rfl
      · exact mem_union_right _ (mem_filter.mpr ⟨by simp, hpyE⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨by simp, hpyE⟩)
      · exact absurd rfl hyp
      · exact absurd hpyE hpqE
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyW, hyU⟩, hpyE⟩)
  have hNq_sub : W.filter (fun y => y ≠ q ∧ ({q, y} : Finset (Fin 13)) ∈ E) ⊆
      Nq ∪ ({u, v} : Finset (Fin 13)).filter (fun y => ({q, y} : Finset (Fin 13)) ∈ E) := by
    intro y hy
    have hyW := (mem_filter.mp hy).1; have hyq := (mem_filter.mp hy).2.1; have hqyE := (mem_filter.mp hy).2.2
    by_cases hyU : y ∈ U
    · rw [hUeq] at hyU; simp only [mem_insert, mem_singleton] at hyU
      rcases hyU with rfl | rfl | rfl | rfl
      · exact mem_union_right _ (mem_filter.mpr ⟨by simp, hqyE⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨by simp, hqyE⟩)
      · exact absurd (by simpa [pair_comm] using hqyE) hpqE
      · exact absurd rfl hyq
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyW, hyU⟩, hqyE⟩)
  have hp_deg_le : (E.filter fun e => p ∈ e).card ≤ Np.card +
      (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E).card := by
    rw [← hnbr_card p]; exact (card_le_card hNp_sub).trans (card_union_le _ _)
  have hq_deg_le : (E.filter fun e => q ∈ e).card ≤ Nq.card +
      (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E).card := by
    rw [← hnbr_card q]; exact (card_le_card hNq_sub).trans (card_union_le _ _)
  -- Helper: if {p, u}, {p, v}, {q, z} ∈ E (z ∈ Z), and deg_E(p) = 2, then close!
  have hclose_one_empty : ∀ (p0 q0 : Fin 13) (hp0U : p0 ∈ U) (hq0U : q0 ∈ U) (hpq0 : p0 ≠ q0)
      (hp0u : p0 ≠ u) (hp0v : p0 ≠ v) (hq0u : q0 ≠ u) (hq0v : q0 ≠ v)
      (hU0 : U = {u, v, p0, q0})
      (hpu0 : ({p0, u} : Finset (Fin 13)) ∈ E) (hpv0 : ({p0, v} : Finset (Fin 13)) ∈ E)
      (hqu0 : ({q0, u} : Finset (Fin 13)) ∉ E) (hqv0 : ({q0, v} : Finset (Fin 13)) ∉ E)
      (hp0_deg2 : (E.filter fun e => p0 ∈ e).card = 2)
      (hpq0E : ({p0, q0} : Finset (Fin 13)) ∉ E),
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id := by
    intro p0 q0 hp0U hq0U hpq0 hp0u hp0v hq0u hq0v hU0 hpu0 hpv0 hqu0 hqv0 hp0_deg2 hpq0E
    -- q0 has ALL ≥ 2 neighbors in Z (since q0 not adj to u, v, p0)!
    have hNq0_ge2 : 2 ≤ (Z.filter fun z => ({q0, z} : Finset (Fin 13)) ∈ E).card := by
      have hsub : W.filter (fun y => y ≠ q0 ∧ ({q0, y} : Finset (Fin 13)) ∈ E) ⊆
          Z.filter (fun z => ({q0, z} : Finset (Fin 13)) ∈ E) := by
        intro y hy
        have hyW := (mem_filter.mp hy).1; have hyq := (mem_filter.mp hy).2.1; have hqyE := (mem_filter.mp hy).2.2
        by_cases hyU : y ∈ U
        · exfalso; rw [hU0] at hyU; simp only [mem_insert, mem_singleton] at hyU
          rcases hyU with rfl | rfl | rfl | rfl
          · exact hqu0 hqyE
          · exact hqv0 hqyE
          · exact hpq0E (by simpa [pair_comm] using hqyE)
          · exact hyq rfl
        · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyW, hyU⟩, hqyE⟩
      have hd := hdeg2 q0 hq0U; rw [← hnbr_card q0] at hd
      exact hd.trans (card_le_card hsub)
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by omega : 1 < (Z.filter fun z => ({q0, z} : Finset (Fin 13)) ∈ E).card)
    have hz1U : z1 ∉ U := (mem_sdiff.mp (mem_filter.mp hz1).1).2
    have hz2U : z2 ∉ U := (mem_sdiff.mp (mem_filter.mp hz2).1).2
    -- Since p0 has deg = 2, at least ONE of {u, v} has deg ≥ 3!
    have huv_deg3 : 3 ≤ (E.filter fun e => u ∈ e).card ∨ 3 ≤ (E.filter fun e => v ∈ e).card := by
      by_contra hno; push Not at hno
      have hsub : U.filter (fun x => 3 ≤ (E.filter fun e => x ∈ e).card) ⊆ {q0} := by
        intro x hx; have hxU := (mem_filter.mp hx).1; have hx3 := (mem_filter.mp hx).2
        rw [hU0] at hxU; simp only [mem_insert, mem_singleton] at hxU ⊢
        rcases hxU with rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · rfl
      have := (card_le_card hsub).trans (by simp : ({q0} : Finset (Fin 13)).card ≤ 1); omega
    -- Any vertex w ∈ {u, v} with deg_E(w) ≥ 3 has a neighbor z ∈ Z (since w not adj to q0, only {u,v,p0}\{w} has 2 verts!)
    have hZ_of_deg3 : ∀ (w w' : Fin 13), w ∈ ({u, v} : Finset (Fin 13)) → w' ∈ ({u, v} : Finset (Fin 13)) →
        w ≠ w' → ({q0, w} : Finset (Fin 13)) ∉ E → 3 ≤ (E.filter fun e => w ∈ e).card →
        ∃ z ∈ Z, ({w, z} : Finset (Fin 13)) ∈ E := fun w w' hw hw' hww' hqwE hw3 => by
      by_contra hno; push Not at hno
      have hsub : W.filter (fun y => y ≠ w ∧ ({w, y} : Finset (Fin 13)) ∈ E) ⊆ {w', p0} := by
        intro y hy
        have hyW := (mem_filter.mp hy).1; have hyw := (mem_filter.mp hy).2.1; have hwyE := (mem_filter.mp hy).2.2
        by_cases hyU : y ∈ U
        · rw [hU0] at hyU; simp only [mem_insert, mem_singleton] at hyU hw hw' ⊢
          rcases hyU with rfl | rfl | rfl | rfl
          · rcases hw with rfl | rfl
            · exact absurd rfl hyw
            · rcases hw' with rfl | rfl; exact Or.inl rfl; exact absurd rfl hww'
          · rcases hw with rfl | rfl
            · rcases hw' with rfl | rfl; exact absurd rfl hww'; exact Or.inl rfl
            · exact absurd rfl hyw
          · exact Or.inr rfl
          · exact absurd (by simpa [pair_comm] using hwyE) hqwE
        · exact absurd hwyE (hno y (mem_sdiff.mpr ⟨hyW, hyU⟩))
      rw [← hnbr_card w] at hw3
      have hle := (card_le_card hsub).trans (card_le_two)
      omega
    rcases huv_deg3 with hu3 | hv3
    · obtain ⟨z, hzZ, huzE⟩ := hZ_of_deg3 u v (by simp) (by simp) huv hqu0 hu3
      have hzU : z ∉ U := (mem_sdiff.mp hzZ).2
      have ⟨zq, hzqE, hzqU, hzzq⟩ : ∃ zq : Fin 13, ({q0, zq} : Finset (Fin 13)) ∈ E ∧ zq ∉ U ∧ z ≠ zq := by
        by_cases h1 : z = z1
        · exact ⟨z2, (mem_filter.mp hz2).2, hz2U, h1 ▸ hz12⟩
        · exact ⟨z1, (mem_filter.mp hz1).2, hz1U, h1⟩
      refine hM3 p0 v u z q0 zq hpv0 huzE hzqE ?_ ?_ ?_ ?_
      · exact disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hp0u rfl
          · exact hzU hp0U
          · exact huv.symm rfl
          · exact hzU hvU
      · exact disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hpq0 rfl
          · exact hzqU hp0U
          · exact hq0v.symm rfl
          · exact hzqU hvU
      · exact disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hq0u.symm rfl
          · exact hzqU huU
          · exact hzU hq0U
          · exact hzzq rfl
      · intro x hx; rw [hU0] at hx; simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨z, hzZ, hvzE⟩ := hZ_of_deg3 v u (by simp) (by simp) huv.symm hqv0 hv3
      have hzU : z ∉ U := (mem_sdiff.mp hzZ).2
      have ⟨zq, hzqE, hzqU, hzzq⟩ : ∃ zq : Fin 13, ({q0, zq} : Finset (Fin 13)) ∈ E ∧ zq ∉ U ∧ z ≠ zq := by
        by_cases h1 : z = z1
        · exact ⟨z2, (mem_filter.mp hz2).2, hz2U, h1 ▸ hz12⟩
        · exact ⟨z1, (mem_filter.mp hz1).2, hz1U, h1⟩
      refine hM3 p0 u v z q0 zq hpu0 hvzE hzqE ?_ ?_ ?_ ?_
      · exact disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hp0v rfl
          · exact hzU hp0U
          · exact huv rfl
          · exact hzU huU
      · exact disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hpq0 rfl
          · exact hzqU hp0U
          · exact hq0u.symm rfl
          · exact hzqU huU
      · exact disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hq0v.symm rfl
          · exact hzqU hvU
          · exact hzU hq0U
          · exact hzzq rfl
      · intro x hx; rw [hU0] at hx; simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp
  -- Now split on Np = ∅, Nq = ∅, or both nonempty (hence Np = Nq = {z0})!
  by_cases hNp_em : Np = ∅
  · have hp_deg := hdeg2 p hpU
    have hle_uv : (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E).card ≤ 2 :=
      (card_le_card (filter_subset _ _)).trans card_le_two
    have heq_uv : (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E) = {u, v} :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_pair huv]; rw [hNp_em, card_empty] at hp_deg_le; omega)
    have hu_in : u ∈ (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E) :=
      heq_uv.symm ▸ mem_insert_self u {v}
    have hv_in : v ∈ (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E) :=
      heq_uv.symm ▸ mem_insert_of_mem (mem_singleton_self v)
    have hpuE : ({p, u} : Finset (Fin 13)) ∈ E := (mem_filter.mp hu_in).2
    have hpvE : ({p, v} : Finset (Fin 13)) ∈ E := (mem_filter.mp hv_in).2
    have hquE : ({q, u} : Finset (Fin 13)) ∉ E := fun h => hcross2 ⟨hpvE, h⟩
    have hqvE : ({q, v} : Finset (Fin 13)) ∉ E := fun h => hcross1 ⟨hpuE, h⟩
    have hp_d2 : (E.filter fun e => p ∈ e).card = 2 := by rw [hNp_em, card_empty] at hp_deg_le; omega
    exact hclose_one_empty p q hpU hqU hpq hpu hpv hqu hqv hUeq hpuE hpvE hquE hqvE hp_d2 hpqE
  · by_cases hNq_em : Nq = ∅
    · have hq_deg := hdeg2 q hqU
      have hle_uv : (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E).card ≤ 2 :=
        (card_le_card (filter_subset _ _)).trans card_le_two
      have heq_uv : (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E) = {u, v} :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_pair huv]; rw [hNq_em, card_empty] at hq_deg_le; omega)
      have hu_in : u ∈ (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E) :=
        heq_uv.symm ▸ mem_insert_self u {v}
      have hv_in : v ∈ (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E) :=
        heq_uv.symm ▸ mem_insert_of_mem (mem_singleton_self v)
      have hquE : ({q, u} : Finset (Fin 13)) ∈ E := (mem_filter.mp hu_in).2
      have hqvE : ({q, v} : Finset (Fin 13)) ∈ E := (mem_filter.mp hv_in).2
      have hpuE : ({p, u} : Finset (Fin 13)) ∉ E := fun h => hcross1 ⟨h, hqvE⟩
      have hpvE : ({p, v} : Finset (Fin 13)) ∉ E := fun h => hcross2 ⟨h, hquE⟩
      have hq_d2 : (E.filter fun e => q ∈ e).card = 2 := by rw [hNq_em, card_empty] at hq_deg_le; omega
      have hUeq' : U = {u, v, q, p} := by rw [hUeq]; ext x; simp only [mem_insert, mem_singleton]; tauto
      exact hclose_one_empty q p hqU hpU hpq.symm hqu hqv hpu hpv hUeq' hquE hqvE hpuE hpvE hq_d2 (by simpa [pair_comm] using hpqE)
    · -- Both Np and Nq are nonempty, so Np = Nq = {z0}!
      obtain ⟨z0, hz0p⟩ := nonempty_iff_ne_empty.mpr hNp_em
      obtain ⟨z0', hz0q⟩ := nonempty_iff_ne_empty.mpr hNq_em
      have hz0_eq : z0 = z0' := hdisjZ z0 hz0p z0' hz0q
      subst hz0_eq
      have hNp_eq : Np = {z0} := eq_singleton_iff_unique_mem.mpr ⟨hz0p, fun z hz => hdisjZ z hz z0 hz0q⟩
      have hNq_eq : Nq = {z0} := eq_singleton_iff_unique_mem.mpr ⟨hz0q, fun z hz => (hdisjZ z0 hz0p z hz).symm⟩
      have hz0U : z0 ∉ U := (mem_sdiff.mp (mem_filter.mp hz0p).1).2
      have hp_uv : 1 ≤ (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E).card := by
        have := hdeg2 p hpU; rw [hNp_eq, card_singleton] at hp_deg_le; omega
      have hq_uv : 1 ≤ (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E).card := by
        have := hdeg2 q hqU; rw [hNq_eq, card_singleton] at hq_deg_le; omega
      obtain ⟨yp, hyp⟩ := card_pos.mp hp_uv
      obtain ⟨yq, hyq⟩ := card_pos.mp hq_uv
      have hyp_mem := (mem_filter.mp hyp).1; have hypE := (mem_filter.mp hyp).2
      have hyq_mem := (mem_filter.mp hyq).1; have hyqE := (mem_filter.mp hyq).2
      simp only [mem_insert, mem_singleton] at hyp_mem hyq_mem
      -- Must have yp = yq (else hcross1 or hcross2!), and deg(p) = deg(q) = 2, so deg(u) ≥ 3 AND deg(v) ≥ 3!
      have hclose_same : ∀ (w w' : Fin 13), w ∈ ({u, v} : Finset (Fin 13)) → w' ∈ ({u, v} : Finset (Fin 13)) →
          w ≠ w' → ({p, w} : Finset (Fin 13)) ∈ E → ({q, w} : Finset (Fin 13)) ∈ E →
          ({p, w'} : Finset (Fin 13)) ∉ E → ({q, w'} : Finset (Fin 13)) ∉ E →
          ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id := by
        intro w w' hw hw' hww' hpwE hqwE hpw' hqw'
        have hp_d2 : (E.filter fun e => p ∈ e).card = 2 := by
          have hle : (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E).card ≤ 1 := by
            have hsub : (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E) ⊆ {w} := by
              intro y hy; have h1 := (mem_filter.mp hy).1; have h2 := (mem_filter.mp hy).2
              simp only [mem_insert, mem_singleton] at h1 hw hw' ⊢
              rcases hw with rfl | rfl
              · rcases hw' with rfl | rfl; exact absurd rfl hww'
                rcases h1 with rfl | rfl; rfl; exact absurd h2 hpw'
              · rcases hw' with rfl | rfl
                · rcases h1 with rfl | rfl; exact absurd h2 hpw'; rfl
                · exact absurd rfl hww'
            exact (card_le_card hsub).trans (by simp)
          have := hdeg2 p hpU; rw [hNp_eq, card_singleton] at hp_deg_le; omega
        have hq_d2 : (E.filter fun e => q ∈ e).card = 2 := by
          have hle : (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E).card ≤ 1 := by
            have hsub : (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E) ⊆ {w} := by
              intro y hy; have h1 := (mem_filter.mp hy).1; have h2 := (mem_filter.mp hy).2
              simp only [mem_insert, mem_singleton] at h1 hw hw' ⊢
              rcases hw with rfl | rfl
              · rcases hw' with rfl | rfl; exact absurd rfl hww'
                rcases h1 with rfl | rfl; rfl; exact absurd h2 hqw'
              · rcases hw' with rfl | rfl
                · rcases h1 with rfl | rfl; exact absurd h2 hqw'; rfl
                · exact absurd rfl hww'
            exact (card_le_card hsub).trans (by simp)
          have := hdeg2 q hqU; rw [hNq_eq, card_singleton] at hq_deg_le; omega
        -- Therefore deg(w') ≥ 3!
        have hw'_deg3 : 3 ≤ (E.filter fun e => w' ∈ e).card := by
          by_contra hlt; push Not at hlt
          have hsub : U.filter (fun x => 3 ≤ (E.filter fun e => x ∈ e).card) ⊆ {w} := by
            intro x hx; have hxU := (mem_filter.mp hx).1; have hx3 := (mem_filter.mp hx).2
            rw [hUeq] at hxU; simp only [mem_insert, mem_singleton] at hxU hw hw' ⊢
            rcases hxU with rfl | rfl | rfl | rfl
            · rcases hw with rfl | rfl; rfl; rcases hw' with rfl | rfl; omega; exact absurd rfl hww'
            · rcases hw with rfl | rfl; rcases hw' with rfl | rfl; exact absurd rfl hww'; omega; rfl
            · omega
            · omega
          have := (card_le_card hsub).trans (by simp : ({w} : Finset (Fin 13)).card ≤ 1); omega
        -- w' has a neighbor z1 ∈ Z \ {z0} (since w' not adj to p, q, so only {w, z0} has 2 verts < 3!)
        have hex_z1 : ∃ z1 ∈ Z.erase z0, ({w', z1} : Finset (Fin 13)) ∈ E := by
          by_contra hno; push Not at hno
          have hsub : W.filter (fun y => y ≠ w' ∧ ({w', y} : Finset (Fin 13)) ∈ E) ⊆ {w, z0} := by
            intro y hy
            have hyW := (mem_filter.mp hy).1; have hyw' := (mem_filter.mp hy).2.1; have hwyE := (mem_filter.mp hy).2.2
            by_cases hyU : y ∈ U
            · rw [hUeq] at hyU; simp only [mem_insert, mem_singleton] at hyU hw hw' ⊢
              rcases hyU with rfl | rfl | rfl | rfl
              · rcases hw with rfl | rfl; exact Or.inl rfl; rcases hw' with rfl | rfl; exact absurd rfl hyw'; exact absurd rfl hww'
              · rcases hw with rfl | rfl; rcases hw' with rfl | rfl; exact absurd rfl hww'; exact absurd rfl hyw'; exact Or.inl rfl
              · exact absurd (by simpa [pair_comm] using hwyE) hpw'
              · exact absurd (by simpa [pair_comm] using hwyE) hqw'
            · by_cases hyz0 : y = z0
              · exact mem_insert_of_mem (mem_singleton.mpr hyz0)
              · exact absurd hwyE (hno y (mem_erase.mpr ⟨hyz0, mem_sdiff.mpr ⟨hyW, hyU⟩⟩))
          rw [← hnbr_card w'] at hw'_deg3
          have := (card_le_card hsub).trans card_le_two; omega
        obtain ⟨z1, hz1, hw'z1E⟩ := hex_z1
        have hz10 : z1 ≠ z0 := ne_of_mem_erase hz1
        have hz1U : z1 ∉ U := (mem_sdiff.mp (mem_of_mem_erase hz1)).2
        have hwU : w ∈ U := by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
        have hw'U : w' ∈ U := by simp only [mem_insert, mem_singleton] at hw'; rcases hw' with rfl | rfl <;> assumption
        have hpw_ne : p ≠ w := by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
        have hqw_ne : q ≠ w := by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
        have hpw'_ne : p ≠ w' := by simp only [mem_insert, mem_singleton] at hw'; rcases hw' with rfl | rfl <;> assumption
        have hqw'_ne : q ≠ w' := by simp only [mem_insert, mem_singleton] at hw'; rcases hw' with rfl | rfl <;> assumption
        refine hM3 p w q z0 w' z1 hpwE (mem_filter.mp hz0q).2 hw'z1E ?_ ?_ ?_ ?_
        · exact disjoint_left.mpr fun x h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hpq rfl
            · exact hz0U hpU
            · exact hqw_ne.symm rfl
            · exact hz0U hwU
        · exact disjoint_left.mpr fun x h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hpw'_ne rfl
            · exact hz1U hpU
            · exact hww' rfl
            · exact hz1U hwU
        · exact disjoint_left.mpr fun x h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hqw'_ne rfl
            · exact hz1U hqU
            · exact hz0U hw'U
            · exact hz10.symm rfl
        · intro x hx; rw [hUeq] at hx; simp only [mem_insert, mem_singleton] at hx hw hw' ⊢
          rcases hx with rfl | rfl | rfl | rfl
          · rcases hw with rfl | rfl; simp; rcases hw' with rfl | rfl; simp; exact absurd rfl hww'
          · rcases hw with rfl | rfl; rcases hw' with rfl | rfl; exact absurd rfl hww'; simp; simp
          · simp
          · simp
      rcases hyp_mem with h1 | h1 <;> rcases hyq_mem with h2 | h2
      · rw [h1] at hypE; rw [h2] at hyqE
        exact hclose_same u v (by simp) (by simp) huv hypE hyqE (fun h => hcross2 ⟨h, hyqE⟩) (fun h => hcross1 ⟨hypE, h⟩)
      · rw [h1] at hypE; rw [h2] at hyqE; exact absurd ⟨hypE, hyqE⟩ hcross1
      · rw [h1] at hypE; rw [h2] at hyqE; exact absurd ⟨hypE, hyqE⟩ hcross2
      · rw [h1] at hypE; rw [h2] at hyqE
        exact hclose_same v u (by simp) (by simp) huv.symm hypE hyqE (fun h => hcross1 ⟨h, hyqE⟩) (fun h => hcross2 ⟨hypE, h⟩)

/-- Corollary: on a 7-vertex set `W`, if `|U| = 4` with degrees `≥ (4, 3, 2, 2)`,
    then `U` is 100% coverable by a matching in `E`. -/
private lemma matching_cover_4_deg4322
    (W : Finset (Fin 13)) (hW7 : W.card = 7)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (U : Finset (Fin 13)) (hUW : U ⊆ W) (hU4 : U.card = 4)
    (hdeg2 : ∀ x ∈ U, 2 ≤ (E.filter fun e => x ∈ e).card)
    (hdeg3_2 : 2 ≤ (U.filter fun x => 3 ≤ (E.filter fun e => x ∈ e).card).card)
    (hdeg4_1 : ∃ u ∈ U, 4 ≤ (E.filter fun e => u ∈ e).card) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id := by
  obtain ⟨u, huU, hu4⟩ := hdeg4_1
  have hedge : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ ({a, b} : Finset (Fin 13)) ∈ E := by
    by_contra hno; push Not at hno
    have hsub : (E.filter fun e => u ∈ e) ⊆ (W \ U).image fun z => ({u, z} : Finset (Fin 13)) := by
      intro e he
      have heE := (mem_filter.mp he).1; have hue := (mem_filter.mp he).2
      have h1 : (e.erase u).card = 1 := by rw [card_erase_of_mem hue, hE2 e heE]
      obtain ⟨z, hz⟩ := card_eq_one.mp h1
      have hze : z ∈ e := mem_of_mem_erase (hz ▸ mem_singleton_self z)
      have hzu : z ≠ u := ne_of_mem_erase (hz ▸ mem_singleton_self z)
      have heq : ({u, z} : Finset (Fin 13)) = e :=
        eq_of_subset_of_card_le (insert_subset hue (singleton_subset_iff.mpr hze)) (by rw [card_pair hzu.symm, hE2 e heE])
      have hznotU : z ∉ U := fun hzU => hno u huU z hzU hzu.symm (heq.symm ▸ heE)
      exact mem_image.mpr ⟨z, mem_sdiff.mpr ⟨hEW e heE hze, hznotU⟩, heq⟩
    have hle := (card_le_card hsub).trans card_image_le
    rw [card_sdiff_of_subset hUW, hW7, hU4] at hle; omega
  exact matching_cover_4_deg3322_edge W hW7 E hE2 hEW U hUW hU4 hdeg2 hdeg3_2 hedge

/-- Generalized coverability predicate for a set `S ⊆ W` (`|W| = 7`) under `deg_E(v) ≥ rem v + 1`:
    `S` is provably coverable if `|S| ≤ 2`, or (`|S| = 3 ∧ ∃ v ∈ S, 2 ≤ rem v`),
    or (`|S| = 4 ∧ (∃ v ∈ S, 3 ≤ rem v) ∧ 2 ≤ |{v ∈ S | 2 ≤ rem v}|`). -/
private lemma matching_cover_of_rem_tiers
    (W : Finset (Fin 13)) (hW7 : W.card = 7)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (rem : Fin 13 → ℕ) (S : Finset (Fin 13)) (hSW : S ⊆ W)
    (hrem1 : ∀ x ∈ S, 1 ≤ rem x)
    (hdeg : ∀ x ∈ S, rem x + 1 ≤ (E.filter fun e => x ∈ e).card)
    (hcov_cond : S.card ≤ 2 ∨
      (S.card = 3 ∧ ∃ x ∈ S, 2 ≤ rem x) ∨
      (S.card = 4 ∧ (∃ x ∈ S, 3 ≤ rem x) ∧ 2 ≤ (S.filter fun x => 2 ≤ rem x).card)) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ S ⊆ M.biUnion id := by
  have hdeg2 : ∀ x ∈ S, 2 ≤ (E.filter fun e => x ∈ e).card := fun x hx => by
    have := hrem1 x hx; have := hdeg x hx; omega
  rcases hcov_cond with hle2 | ⟨h3, b, hbS, hb2⟩ | ⟨h4, ⟨u, huS, hu3⟩, hge2⟩
  · exact matching_cover_2_deg2 E hE2 S hle2 hdeg2
  · let wt : Fin 13 → ℕ := fun x => if x ∈ S then 1 else 0
    obtain ⟨M, hME, hMm, hMmax⟩ := exists_max_weight_matching E wt
    have hSdef : S = univ.filter fun x => 1 ≤ wt x := by
      ext x; simp only [wt, mem_filter, mem_univ, true_and]; split_ifs with h <;> simp [h]
    have hdb3 : 3 ≤ (E.filter fun e => b ∈ e).card := by have := hdeg b hbS; omega
    exact ⟨M, hME, hMm, matching_cover_3_with_deg3 E hE2 wt 1 le_rfl M hME hMm hMmax S hSdef h3 hdeg2 ⟨b, hbS, hdb3⟩⟩
  · have hdeg3_2 : 2 ≤ (S.filter fun x => 3 ≤ (E.filter fun e => x ∈ e).card).card :=
      hge2.trans (card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, by
        have := (mem_filter.mp hx).2; have := hdeg x (mem_filter.mp hx).1; omega⟩)
    have hdu4 : 4 ≤ (E.filter fun e => u ∈ e).card := by have := hdeg u huS; omega
    exact matching_cover_4_deg4322 W hW7 E hE2 hEW S hSW h4 hdeg2 hdeg3_2 ⟨u, huS, hdu4⟩

/-- Prefix-tier property for ANY max-weight matching `M` on `|W| = 7` with separated tier weights:
    if `S = {x ∈ W | W0 ≤ wt x}` satisfies `∑_{x ∈ W \ S} wt x < W0` (or `S` is a prefix tier with
    `∀ x ∈ W \ S, 7 * wt x < W0`), then:
    1) If `S` is coverable by some matching `M0 ⊆ E`, then `S ⊆ V(M)`.
    2) If `|S \ V(M)| ≥ 2`, then `M.card = 2`, every `x ∈ S \ V(M)` has `rem x = 1`,
       `|S \ V(M)| + 2 ≤ |{x ∈ S | rem x = 1}|`, `|{x ∈ U | 2 ≤ rem x}| ≤ 2`, and `|S \ V(M)| ≤ 3`. -/
private lemma prefix_tier_step_bounds
    (W : Finset (Fin 13)) (hW7 : W.card = 7)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (wt : Fin 13 → ℕ) (W0 : ℕ) (hW0 : 1 ≤ W0)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, wt x ≤ ∑ x ∈ M.biUnion id, wt x)
    (rem : Fin 13 → ℕ) (U : Finset (Fin 13)) (hUW : U ⊆ W)
    (hwt_U : ∀ x ∈ U, 1 ≤ wt x)
    (hrem1 : ∀ x ∈ U, 1 ≤ rem x)
    (hdeg : ∀ x ∈ U, rem x + 1 ≤ (E.filter fun e => x ∈ e).card)
    (S : Finset (Fin 13)) (hSU : S ⊆ U) (hSdef : S = W.filter fun x => W0 ≤ wt x)
    (hW_sep : ∑ x ∈ W \ S, wt x < W0) :
    ((∃ M0 ⊆ E, (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ S ⊆ M0.biUnion id) →
      S ⊆ M.biUnion id) ∧
    (∀ x ∈ S \ M.biUnion id, rem x + 1 ≤ (S ∩ M.biUnion id).card) ∧
    (2 ≤ (S \ M.biUnion id).card →
      M.card = 2 ∧
      (∀ x ∈ S \ M.biUnion id, rem x = 1) ∧
      (S \ M.biUnion id).card + 2 ≤ (S.filter fun x => rem x = 1).card ∧
      (S \ M.biUnion id).card ≤ 3 ∧
      (U.filter fun x => 2 ≤ rem x).card ≤ 2) := by
  have hSW : S ⊆ W := hSU.trans hUW
  have hVM_W : M.biUnion id ⊆ W := fun x hx => by
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx; exact hEW e (hME he) hxe
  have hdeg2S : ∀ x ∈ S, 2 ≤ (E.filter fun e => x ∈ e).card := fun x hx => by
    have := hrem1 x (hSU hx); have := hdeg x (hSU hx); omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨M0, hM0E, hM0m, hM0S⟩
    by_contra hnot
    obtain ⟨z, hzS, hzM⟩ := not_subset.mp hnot
    have hM0_ge : ∑ x ∈ S, wt x ≤ ∑ x ∈ M0.biUnion id, wt x := sum_le_sum_of_subset hM0S
    have hM_le : ∑ x ∈ M.biUnion id, wt x ≤ (∑ x ∈ S.erase z, wt x) + ∑ x ∈ W \ S, wt x := by
      have hsub : M.biUnion id ⊆ S.erase z ∪ (W \ S) := fun x hx => by
        by_cases hxS : x ∈ S
        · exact mem_union_left _ (mem_erase.mpr ⟨fun hxz => hzM (hxz ▸ hx), hxS⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hVM_W hx, hxS⟩)
      have hdj : Disjoint (S.erase z) (W \ S) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_of_mem_erase h1)
      calc ∑ x ∈ M.biUnion id, wt x ≤ ∑ x ∈ S.erase z ∪ (W \ S), wt x := sum_le_sum_of_subset hsub
        _ = (∑ x ∈ S.erase z, wt x) + ∑ x ∈ W \ S, wt x := sum_union hdj
    have hS_split := add_sum_erase S wt hzS
    have hzS' : z ∈ W.filter fun x => W0 ≤ wt x := hSdef ▸ hzS
    have hwtz : W0 ≤ wt z := (mem_filter.mp hzS').2
    have hmax := hMmax M0 hM0E hM0m
    omega
  · intro x hx
    have hxS := (mem_sdiff.mp hx).1; have hxM := (mem_sdiff.mp hx).2
    have hxS' : x ∈ W.filter fun x => W0 ≤ wt x := hSdef ▸ hxS
    have hwx : W0 ≤ wt x := (mem_filter.mp hxS').2
    have h1 := matching_cover_ge_min_deg_weighted E hE2 wt M hME hMm hMmax x hxM (by omega)
    have hsub : (M.biUnion id).filter (fun y => wt x ≤ wt y) ⊆ S ∩ M.biUnion id := fun y hy => by
      have hyM := (mem_filter.mp hy).1; have hwy := (mem_filter.mp hy).2
      exact mem_inter.mpr ⟨hSdef ▸ mem_filter.mpr ⟨hVM_W hyM, hwx.trans hwy⟩, hyM⟩
    have hdx := hdeg x (hSU hxS)
    exact hdx.trans (h1.trans (card_le_card hsub))
  · intro hmiss2
    have ⟨hM2, hmiss_d2, hcard_d2, _⟩ :=
      matching_cover_7_miss_ge2 W hW7 E hE2 hEW wt W0 hW0 M hME hMm hMmax S hSW hSdef hdeg2S hmiss2
    have hVM_card : (M.biUnion id).card = 4 := by
      rw [card_biUnion (t := id) (fun e₁ h1 e₂ h2 hne => hMm e₁ h1 e₂ h2 hne)]
      have hsum : ∑ e ∈ M, (id e).card = ∑ _e ∈ M, 2 := sum_congr rfl fun e he => hE2 e (hME he)
      rw [hsum, sum_const, smul_eq_mul, hM2]
    have hmiss_le3 : (S \ M.biUnion id).card ≤ 3 := by
      have hsub : S \ M.biUnion id ⊆ W \ M.biUnion id := sdiff_subset_sdiff hSW Subset.rfl
      have hc := card_le_card hsub
      rw [card_sdiff_of_subset hVM_W, hW7, hVM_card] at hc; exact hc
    have hmiss_r1 : ∀ x ∈ S \ M.biUnion id, rem x = 1 := fun x hx => by
      have hd := hmiss_d2 x hx; have hr := hrem1 x (hSU (mem_sdiff.mp hx).1); have hdg := hdeg x (hSU (mem_sdiff.mp hx).1); omega
    have hS_r1 : (S \ M.biUnion id).card + 2 ≤ (S.filter fun x => rem x = 1).card :=
      hcard_d2.trans (card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, by
        have hd := (mem_filter.mp hx).2; have hr := hrem1 x (hSU (mem_filter.mp hx).1)
        have hdg := hdeg x (hSU (mem_filter.mp hx).1); omega⟩)
    -- Every v ∈ U with 2 ≤ rem v lies in V(M) (by matching_miss_two_deg_sum),
    -- and (S ∩ V(M)) has ≥ 2 vertices of deg_E = 2 (from hcard_d2), disjoint from U_ge2, so |U_ge2| ≤ 4 - 2 = 2!
    have hUge2_le2 : (U.filter fun x => 2 ≤ rem x).card ≤ 2 := by
      obtain ⟨x1, hx1⟩ := card_pos.mp (by omega : 0 < (S \ M.biUnion id).card)
      have hx1S := (mem_sdiff.mp hx1).1; have hx1M := (mem_sdiff.mp hx1).2
      have hx1S' : x1 ∈ W.filter fun x => W0 ≤ wt x := hSdef ▸ hx1S
      have hx1w : 1 ≤ wt x1 := by have := (mem_filter.mp hx1S').2; omega
      have hge2_in_VM : U.filter (fun x => 2 ≤ rem x) ⊆ M.biUnion id := fun v hv => by
        have hvU := (mem_filter.mp hv).1; have hv2 := (mem_filter.mp hv).2
        by_contra hvM
        have hvnx1 : v ≠ x1 := fun h => by have := hmiss_r1 x1 hx1; rw [← h] at this; omega
        have hsum := matching_miss_two_deg_sum E hE2 wt M hME hMm hMmax v x1 hvnx1 hvM hx1M (hwt_U v hvU) hx1w
        have hdv := hdeg v hvU; have hdx := hdeg x1 (hSU hx1S); have hr1 := hrem1 x1 (hSU hx1S)
        rw [hM2] at hsum; omega
      let D2M := (S ∩ M.biUnion id).filter fun x => (E.filter fun e => x ∈ e).card = 2
      have hD2M_ge2 : 2 ≤ D2M.card := by
        have hsub : S.filter (fun x => (E.filter fun e => x ∈ e).card = 2) ⊆ (S \ M.biUnion id) ∪ D2M := by
          intro x hx
          by_cases hxM : x ∈ M.biUnion id
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hx).1, hxM⟩, (mem_filter.mp hx).2⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxM⟩)
        have hc := (card_le_card hsub).trans (card_union_le _ _); omega
      have hdj : Disjoint (U.filter fun x => 2 ≤ rem x) D2M := disjoint_left.mpr fun v h1 h2 => by
        have hvU := (mem_filter.mp h1).1; have hv2 := (mem_filter.mp h1).2
        have hdv2 := (mem_filter.mp h2).2; have hdg := hdeg v hvU; omega
      have hun_sub : (U.filter fun x => 2 ≤ rem x) ∪ D2M ⊆ M.biUnion id :=
        union_subset hge2_in_VM (fun x hx => (mem_inter.mp (mem_filter.mp hx).1).2)
      have hc := card_le_card hun_sub
      rw [card_union_of_disjoint hdj, hVM_card] at hc; omega
    exact ⟨hM2, hmiss_r1, hS_r1, hmiss_le3, hUge2_le2⟩

/-- 5-tier weighted matching step on a 7-vertex color `W` (`|W| = 7`) for Type 2 small stars.
    Tiers (exponentially separated):
      T0   (rem = av):          10^8
      U3   (rem ≥ 3):           10^7
      T1_1 (rem = 1 ∧ av = 2):  10^6
      U1   (rem = 1):           10^5
      T1_2 (rem = 2 ∧ av = 3):  10^3
      U    (rest):              10
    Given that `T0` is provably coverable, returns `M ⊆ E` covering `T0` and satisfying
    all prefix-tier bounds on `tier0b = T0 ∪ U3`, `tier1 = tier0b ∪ T1_1`,
    `tier2 = tier1 ∪ U1`, `tier3 = tier2 ∪ T1_2`, and `U`. -/
private lemma T2_small_step
    (W : Finset (Fin 13)) (hW7 : W.card = 7)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (rem av : Fin 13 → ℕ) (U : Finset (Fin 13)) (hUW : U ⊆ W)
    (hrem1 : ∀ x ∈ U, 1 ≤ rem x)
    (hrem_le_av : ∀ x ∈ U, rem x ≤ av x)
    (hdeg : ∀ x ∈ U, rem x + 1 ≤ (E.filter fun e => x ∈ e).card)
    (hT0_cov : let T0 := U.filter fun x => rem x = av x
      T0.card ≤ 2 ∨ (T0.card = 3 ∧ ∃ x ∈ T0, 2 ≤ rem x) ∨
      (T0.card = 4 ∧ (∃ x ∈ T0, 3 ≤ rem x) ∧ 2 ≤ (T0.filter fun x => 2 ≤ rem x).card)) :
    let T0 := U.filter fun x => rem x = av x
    let U3 := U.filter fun x => 3 ≤ rem x
    let T1_1 := U.filter fun x => rem x = 1 ∧ av x = 2
    let U1 := U.filter fun x => rem x = 1
    let T1_2 := U.filter fun x => rem x = 2 ∧ av x = 3
    let tier0b := T0 ∪ U3
    let tier1 := tier0b ∪ T1_1
    let tier2 := tier1 ∪ U1
    let tier3 := tier2 ∪ T1_2
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      T0 ⊆ M.biUnion id ∧
      (∀ S ∈ ({tier0b, tier1, tier2, tier3, U} : Finset (Finset (Fin 13))),
        ((S.card ≤ 2 ∨ (S.card = 3 ∧ ∃ x ∈ S, 2 ≤ rem x) ∨
          (S.card = 4 ∧ (∃ x ∈ S, 3 ≤ rem x) ∧ 2 ≤ (S.filter fun x => 2 ≤ rem x).card)) →
          S ⊆ M.biUnion id) ∧
        (∀ x ∈ S \ M.biUnion id, rem x + 1 ≤ (S ∩ M.biUnion id).card) ∧
        (2 ≤ (S \ M.biUnion id).card →
          M.card = 2 ∧
          (∀ x ∈ S \ M.biUnion id, rem x = 1) ∧
          (S \ M.biUnion id).card + 2 ≤ (S.filter fun x => rem x = 1).card ∧
          (S \ M.biUnion id).card ≤ 3 ∧
          (U.filter fun x => 2 ≤ rem x).card ≤ 2)) := by
  intro T0 U3 T1_1 U1 T1_2 tier0b tier1 tier2 tier3
  let wt : Fin 13 → ℕ := fun x =>
    if x ∈ T0 then 100000000
    else if x ∈ U3 then 10000000
    else if x ∈ T1_1 then 1000000
    else if x ∈ U1 then 100000
    else if x ∈ T1_2 then 1000
    else if x ∈ U then 10
    else 0
  obtain ⟨M, hME, hMm, hMmax⟩ := exists_max_weight_matching E wt
  have hsep : ∀ (S : Finset (Fin 13)) (W0 B : ℕ), 1 ≤ W0 → 7 * B < W0 →
      S ⊆ U → S = W.filter (fun x => W0 ≤ wt x) → (∀ x ∈ W \ S, wt x ≤ B) →
      ((S.card ≤ 2 ∨ (S.card = 3 ∧ ∃ x ∈ S, 2 ≤ rem x) ∨
        (S.card = 4 ∧ (∃ x ∈ S, 3 ≤ rem x) ∧ 2 ≤ (S.filter fun x => 2 ≤ rem x).card)) →
        S ⊆ M.biUnion id) ∧
      (∀ x ∈ S \ M.biUnion id, rem x + 1 ≤ (S ∩ M.biUnion id).card) ∧
      (2 ≤ (S \ M.biUnion id).card →
        M.card = 2 ∧ (∀ x ∈ S \ M.biUnion id, rem x = 1) ∧
        (S \ M.biUnion id).card + 2 ≤ (S.filter fun x => rem x = 1).card ∧
        (S \ M.biUnion id).card ≤ 3 ∧ (U.filter fun x => 2 ≤ rem x).card ≤ 2) := by
    intro S W0 B hW0 h7B hSU hSdef hB
    have hsum_lt : ∑ x ∈ W \ S, wt x < W0 := by
      have h1 : ∑ x ∈ W \ S, wt x ≤ ∑ _x ∈ W \ S, B := sum_le_sum hB
      rw [sum_const, smul_eq_mul] at h1
      have h2 : (W \ S).card ≤ 7 := (card_le_card sdiff_subset).trans (le_of_eq hW7)
      have h3 : (W \ S).card * B ≤ 7 * B := Nat.mul_le_mul_right B h2
      omega
    have hpt := prefix_tier_step_bounds W hW7 E hE2 hEW wt W0 hW0 M hME hMm hMmax rem U hUW
      (fun x hx => by dsimp only [wt]; split_ifs <;> omega) hrem1 hdeg S hSU hSdef hsum_lt
    exact ⟨fun hc => hpt.1 (matching_cover_of_rem_tiers W hW7 E hE2 hEW rem S (hSU.trans hUW)
      (fun x hx => hrem1 x (hSU hx)) (fun x hx => hdeg x (hSU hx)) hc), hpt.2.1, hpt.2.2⟩
  have hT0_sub : T0 ⊆ U := filter_subset _ _
  have ht0b_sub : tier0b ⊆ U := union_subset hT0_sub (filter_subset _ _)
  have ht1_sub : tier1 ⊆ U := union_subset ht0b_sub (filter_subset _ _)
  have ht2_sub : tier2 ⊆ U := union_subset ht1_sub (filter_subset _ _)
  have ht3_sub : tier3 ⊆ U := union_subset ht2_sub (filter_subset _ _)
  have hT0_def : T0 = W.filter fun x => 100000000 ≤ wt x := by
    ext x; simp only [wt, mem_filter]
    constructor
    · intro hx; exact ⟨hUW (hT0_sub hx), by rw [if_pos hx]⟩
    · rintro ⟨_, hw⟩; by_contra h; rw [if_neg h] at hw; split_ifs at hw <;> omega
  have ht0b_def : tier0b = W.filter fun x => 10000000 ≤ wt x := by
    ext x; simp only [wt, tier0b, mem_union, mem_filter]
    constructor
    · rintro (h | h)
      · exact ⟨hUW (hT0_sub h), by rw [if_pos h]; omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩; by_cases h1 : x ∈ T0; exact Or.inl h1
      rw [if_neg h1] at hw; by_cases h2 : x ∈ U3; exact Or.inr h2
      rw [if_neg h2] at hw; split_ifs at hw <;> omega
  have ht1_def : tier1 = W.filter fun x => 1000000 ≤ wt x := by
    ext x; simp only [wt, tier1, tier0b, mem_union, mem_filter]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨hUW (hT0_sub h), by rw [if_pos h]; omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact Or.inl (Or.inl h1)
      rw [if_neg h1] at hw; by_cases h2 : x ∈ U3; exact Or.inl (Or.inr h2)
      rw [if_neg h2] at hw; by_cases h3 : x ∈ T1_1; exact Or.inr h3
      rw [if_neg h3] at hw; split_ifs at hw <;> omega
  have ht2_def : tier2 = W.filter fun x => 100000 ≤ wt x := by
    ext x; simp only [wt, tier2, tier1, tier0b, mem_union, mem_filter]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨hUW (hT0_sub h), by rw [if_pos h]; omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact Or.inl (Or.inl (Or.inl h1))
      rw [if_neg h1] at hw; by_cases h2 : x ∈ U3; exact Or.inl (Or.inl (Or.inr h2))
      rw [if_neg h2] at hw; by_cases h3 : x ∈ T1_1; exact Or.inl (Or.inr h3)
      rw [if_neg h3] at hw; by_cases h4 : x ∈ U1; exact Or.inr h4
      rw [if_neg h4] at hw; split_ifs at hw <;> omega
  have ht3_def : tier3 = W.filter fun x => 1000 ≤ wt x := by
    ext x; simp only [wt, tier3, tier2, tier1, tier0b, mem_union, mem_filter]
    constructor
    · rintro ((((h | h) | h) | h) | h)
      · exact ⟨hUW (hT0_sub h), by rw [if_pos h]; omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      rw [if_neg h1] at hw; by_cases h2 : x ∈ U3; exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      rw [if_neg h2] at hw; by_cases h3 : x ∈ T1_1; exact Or.inl (Or.inl (Or.inr h3))
      rw [if_neg h3] at hw; by_cases h4 : x ∈ U1; exact Or.inl (Or.inr h4)
      rw [if_neg h4] at hw; by_cases h5 : x ∈ T1_2; exact Or.inr h5
      rw [if_neg h5] at hw; split_ifs at hw <;> omega
  have hU_def : U = W.filter fun x => 10 ≤ wt x := by
    ext x; simp only [wt, mem_filter]
    constructor
    · intro hx; exact ⟨hUW hx, by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact hT0_sub h1
      by_cases h2 : x ∈ U3; exact filter_subset _ _ h2
      by_cases h3 : x ∈ T1_1; exact filter_subset _ _ h3
      by_cases h4 : x ∈ U1; exact filter_subset _ _ h4
      by_cases h5 : x ∈ T1_2; exact filter_subset _ _ h5
      by_cases h6 : x ∈ U; exact h6
      simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte] at hw; omega
  have hT0_res := (hsep T0 100000000 10000000 (by omega) (by omega) hT0_sub hT0_def fun x hx => by
    dsimp only [wt]; rw [if_neg (mem_sdiff.mp hx).2]; split_ifs <;> omega).1 hT0_cov
  refine ⟨M, hME, hMm, hT0_res, fun S hS => ?_⟩
  simp only [mem_insert, mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl
  · exact hsep tier0b 10000000 1000000 (by omega) (by omega) ht0b_sub ht0b_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (mem_union_left _ h)
      have h2 : x ∉ U3 := fun h => hn (mem_union_right _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2]; split_ifs <;> omega
  · exact hsep tier1 1000000 100000 (by omega) (by omega) ht1_sub ht1_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (mem_union_left _ (mem_union_left _ h))
      have h2 : x ∉ U3 := fun h => hn (mem_union_left _ (mem_union_right _ h))
      have h3 : x ∉ T1_1 := fun h => hn (mem_union_right _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2, if_neg h3]; split_ifs <;> omega
  · exact hsep tier2 100000 1000 (by omega) (by omega) ht2_sub ht2_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
      have h2 : x ∉ U3 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
      have h3 : x ∉ T1_1 := fun h => hn (mem_union_left _ (mem_union_right _ h))
      have h4 : x ∉ U1 := fun h => hn (mem_union_right _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; split_ifs <;> omega
  · exact hsep tier3 1000 10 (by omega) (by omega) ht3_sub ht3_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
      have h2 : x ∉ U3 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h))))
      have h3 : x ∉ T1_1 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
      have h4 : x ∉ U1 := fun h => hn (mem_union_left _ (mem_union_right _ h))
      have h5 : x ∉ T1_2 := fun h => hn (mem_union_right _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]; split_ifs <;> omega
  · exact hsep S 10 0 (by omega) (by omega) Subset.rfl hU_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (hT0_sub h)
      have h2 : x ∉ U3 := fun h => hn (filter_subset _ _ h)
      have h3 : x ∉ T1_1 := fun h => hn (filter_subset _ _ h)
      have h4 : x ∉ U1 := fun h => hn (filter_subset _ _ h)
      have h5 : x ∉ T1_2 := fun h => hn (filter_subset _ _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg hn]

namespace Star5K6Ctx

/-- Close the last 2 small stars `c1, c2` whenever `Inv_2` holds:
    `sum_rem ≤ 5 ∧ |Act_pos| ≤ 4 ∧ |Act_pos ∩ S c1| ≤ 2 ∧ |Act_pos ∩ S c2| ≤ 2`
    and `∀ v ∈ Act_pos, rem v ≤ av2 v`. -/
private lemma T2_close_m2 (ctx : Star5K6Ctx)
    {tight2 : Finset (Fin 13)} (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (c1 c2 : Fin 5) (hc12 : c1 ≠ c2)
    (hSc1 : (ctx.S c1.castSucc).card = 6) (hSc2 : (ctx.S c2.castSucc).card = 6)
    (Used : Finset (Finset (Fin 13)))
    (rem : Fin 13 → ℕ)
    (hrem_eq : ∀ v ∈ ctx.Act, 1 ≤ rem v →
      rem v + (Used.filter fun e => v ∈ e).card = ctx.need0 v)
    (hrem_le_av : ∀ v ∈ ctx.Act,
      rem v ≤ (if v ∈ ctx.W c1.castSucc then 1 else 0) + (if v ∈ ctx.W c2.castSucc then 1 else 0))
    (hsum5 : ∑ v ∈ ctx.Act.filter (fun v => 1 ≤ rem v), rem v ≤ 5)
    (hpos4 : (ctx.Act.filter fun v => 1 ≤ rem v).card ≤ 4)
    (hS1_le2 : ((ctx.Act.filter fun v => 1 ≤ rem v) ∩ ctx.S c1.castSucc).card ≤ 2)
    (hS2_le2 : ((ctx.Act.filter fun v => 1 ≤ rem v) ∩ ctx.S c2.castSucc).card ≤ 2) :
    ∃ M1 ⊆ ctx.K c1.castSucc \ Used, ∃ M2 ⊆ ctx.K c2.castSucc \ (Used ∪ M1),
      (∀ e₁ ∈ M1, ∀ e₂ ∈ M1, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ e₁ ∈ M2, ∀ e₂ ∈ M2, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ v ∈ ctx.Act, rem v ≤ (if v ∈ M1.biUnion id then 1 else 0) + (if v ∈ M2.biUnion id then 1 else 0) := by
  let ActP := ctx.Act.filter fun v => 1 ≤ rem v
  have hsum5' : ∑ v ∈ ActP, rem v ≤ 5 := hsum5
  have hpos4' : ActP.card ≤ 4 := hpos4
  -- Helper: assuming |ActP ∩ S a| ≤ |ActP ∩ S b|, run `a` first and `b` second!
  have hrun_ord : ∀ (a b : Fin 5), a ≠ b → (ctx.S a.castSucc).card = 6 → (ctx.S b.castSucc).card = 6 →
      (ActP ∩ ctx.S a.castSucc).card ≤ 2 → (ActP ∩ ctx.S b.castSucc).card ≤ 2 →
      (ActP ∩ ctx.S a.castSucc).card ≤ (ActP ∩ ctx.S b.castSucc).card →
      (∀ v ∈ ctx.Act, rem v ≤ (if v ∈ ctx.W a.castSucc then 1 else 0) + (if v ∈ ctx.W b.castSucc then 1 else 0)) →
      ∃ Ma ⊆ ctx.K a.castSucc \ Used, ∃ Mb ⊆ ctx.K b.castSucc \ (Used ∪ Ma),
        (∀ e₁ ∈ Ma, ∀ e₂ ∈ Ma, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ e₁ ∈ Mb, ∀ e₂ ∈ Mb, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ v ∈ ctx.Act, rem v ≤ (if v ∈ Ma.biUnion id then 1 else 0) + (if v ∈ Mb.biUnion id then 1 else 0) := by
    intro a b _hab hSa hSb hSa2 hSb2 hle_ab hrav
    have hWa7 : (ctx.W a.castSucc).card = 7 := by
      rw [Star5K6Ctx.W, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSa]
    have hWb7 : (ctx.W b.castSucc).card = 7 := by
      rw [Star5K6Ctx.W, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSb]
    let av : Fin 13 → ℕ := fun v => (if v ∈ ctx.W a.castSucc then 1 else 0) + (if v ∈ ctx.W b.castSucc then 1 else 0)
    let Ua := ActP ∩ ctx.W a.castSucc
    let R2 := ActP.filter fun v => 2 ≤ rem v
    let Oa := ActP ∩ ctx.S b.castSucc
    let Ob := ActP ∩ ctx.S a.castSucc
    have hrem_le2 : ∀ v ∈ ActP, rem v ≤ 2 := fun v hv => by
      have := hrav v (mem_filter.mp hv).1; split_ifs at this <;> omega
    have hR2_eq_sum : ActP.card + R2.card = ∑ v ∈ ActP, rem v := by
      have hsp := sum_filter_add_sum_filter_not ActP (fun v => 2 ≤ rem v) rem
      have h1 : ∑ v ∈ R2, rem v = 2 * R2.card := by
        calc ∑ v ∈ R2, rem v = ∑ _v ∈ R2, 2 := sum_congr rfl fun v hv => by
              have hle := hrem_le2 v (mem_filter.mp hv).1; have hge := (mem_filter.mp hv).2; omega
          _ = 2 * R2.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ v ∈ ActP.filter (fun v => ¬ 2 ≤ rem v), rem v = (ActP.filter fun v => ¬ 2 ≤ rem v).card := by
        calc ∑ v ∈ ActP.filter (fun v => ¬ 2 ≤ rem v), rem v = ∑ _v ∈ ActP.filter (fun v => ¬ 2 ≤ rem v), 1 :=
              sum_congr rfl fun v hv => by have h1 := (mem_filter.mp (mem_filter.mp hv).1).2; have h2 := (mem_filter.mp hv).2; omega
          _ = (ActP.filter fun v => ¬ 2 ≤ rem v).card := by simp
      have hc := card_filter_add_card_filter_not (s := ActP) (fun v => 2 ≤ rem v)
      change R2.card + (ActP.filter fun v => ¬ 2 ≤ rem v).card = ActP.card at hc
      change (∑ v ∈ R2, rem v) + (∑ v ∈ ActP.filter (fun v => ¬ 2 ≤ rem v), rem v) = ∑ v ∈ ActP, rem v at hsp
      omega
    have hR2_le2 : R2.card ≤ 2 := by
      have : R2.card ≤ ActP.card := card_le_card (filter_subset _ _); omega
    have hR2_sub_Wa : R2 ⊆ ctx.W a.castSucc := fun v hv => by
      have h1 := hrav v (mem_filter.mp (mem_filter.mp hv).1).1; have h2 := (mem_filter.mp hv).2
      by_contra hn; rw [if_neg hn] at h1; split_ifs at h1 <;> omega
    have hR2_sub_Wb : R2 ⊆ ctx.W b.castSucc := fun v hv => by
      have h1 := hrav v (mem_filter.mp (mem_filter.mp hv).1).1; have h2 := (mem_filter.mp hv).2
      by_contra hn; rw [if_neg hn] at h1; split_ifs at h1 <;> omega
    have hOa_sub_Wa : Oa ⊆ ctx.W a.castSucc := fun v hv => by
      have hvA := (mem_inter.mp hv).1; have hvSb := (mem_inter.mp hv).2
      have h1 := hrav v (mem_filter.mp hvA).1; have h2 := (mem_filter.mp hvA).2
      have hnb : v ∉ ctx.W b.castSucc := fun hw => (mem_sdiff.mp hw).2 hvSb
      rw [if_neg hnb] at h1; by_contra hna; rw [if_neg hna] at h1; omega
    have hOb_sub_Wb : Ob ⊆ ctx.W b.castSucc := fun v hv => by
      have hvA := (mem_inter.mp hv).1; have hvSa := (mem_inter.mp hv).2
      have h1 := hrav v (mem_filter.mp hvA).1; have h2 := (mem_filter.mp hvA).2
      have hna : v ∉ ctx.W a.castSucc := fun hw => (mem_sdiff.mp hw).2 hvSa
      rw [if_neg hna] at h1; by_contra hnb; rw [if_neg hnb] at h1; omega
    have hOa_disj_Ob : Disjoint Oa Ob := disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (hOa_sub_Wa h1)).2 (mem_inter.mp h2).2
    have hR2_disj_Oa : Disjoint R2 Oa := disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (hR2_sub_Wb h1)).2 (mem_inter.mp h2).2
    have hR2_disj_Ob : Disjoint R2 Ob := disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (hR2_sub_Wa h1)).2 (mem_inter.mp h2).2
    have hT0a_eq : Ua.filter (fun v => rem v = av v) = R2 ∪ Oa := by
      ext v; simp only [Ua, R2, Oa, av, mem_filter, mem_inter, mem_union]
      constructor
      · rintro ⟨⟨hvP, hvWa⟩, hreq⟩
        by_cases hvWb : v ∈ ctx.W b.castSucc
        · rw [if_pos hvWa, if_pos hvWb] at hreq; exact Or.inl ⟨hvP, by omega⟩
        · have hvSb : v ∈ ctx.S b.castSucc := by
            by_contra h; exact hvWb (mem_sdiff.mpr ⟨mem_univ _, h⟩)
          exact Or.inr ⟨hvP, hvSb⟩
      · rintro (⟨hvP, hr2⟩ | ⟨hvP, hvSb⟩)
        · have hvWa := hR2_sub_Wa (mem_filter.mpr ⟨hvP, hr2⟩)
          have hvWb := hR2_sub_Wb (mem_filter.mpr ⟨hvP, hr2⟩)
          have hle := hrem_le2 v hvP
          rw [if_pos hvWa, if_pos hvWb]; exact ⟨⟨hvP, hvWa⟩, by omega⟩
        · have hvWa := hOa_sub_Wa (mem_inter.mpr ⟨hvP, hvSb⟩)
          have hnb : v ∉ ctx.W b.castSucc := fun hw => (mem_sdiff.mp hw).2 hvSb
          have h1 := (mem_filter.mp hvP).2; have hle := hrav v (mem_filter.mp hvP).1
          rw [if_pos hvWa, if_neg hnb] at hle ⊢; exact ⟨⟨hvP, hvWa⟩, by omega⟩
    have hR2_Oa_Ob : R2.card + Oa.card + Ob.card ≤ ActP.card := by
      have hsub : R2 ∪ Oa ∪ Ob ⊆ ActP := union_subset (union_subset (filter_subset _ _) inter_subset_left) inter_subset_left
      have hc := card_le_card hsub
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hR2_disj_Ob, hOa_disj_Ob⟩),
          card_union_of_disjoint hR2_disj_Oa] at hc; exact hc
    have hUa_card : Ua.card + Ob.card = ActP.card := by
      have hdj : Disjoint Ua Ob := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hun : Ua ∪ Ob = ActP := by
        ext v; simp only [Ua, Ob, mem_union, mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hs : v ∈ ctx.S a.castSucc
          · exact Or.inr ⟨h, hs⟩
          · exact Or.inl ⟨h, mem_sdiff.mpr ⟨mem_univ _, hs⟩⟩
      rw [← card_union_of_disjoint hdj, hun]
    have hT0a_card : (Ua.filter fun v => rem v = av v).card = R2.card + Oa.card := by
      rw [hT0a_eq, card_union_of_disjoint hR2_disj_Oa]
    -- Verify T0a is provably coverable!
    -- Since R2.card + Oa.card + Ob.card ≤ ActP.card ≤ 4, and ActP.card + R2.card ≤ 5, and Oa.card ≤ 2:
    -- If R2.card = 0: R2 + Oa ≤ 2. If R2.card ≥ 1: R2 + Oa ≤ ActP.card - Ob.card ≤ 5 - R2.card - Ob.card,
    -- wait: if R2.card = 2, ActP.card ≤ 3 => R2 + Oa ≤ 3! If R2.card = 1, Oa ≤ 2 => R2 + Oa ≤ 3!
    have hT0a_cov : let T0 := Ua.filter fun v => rem v = av v
        T0.card ≤ 2 ∨ (T0.card = 3 ∧ ∃ x ∈ T0, 2 ≤ rem x) ∨
        (T0.card = 4 ∧ (∃ x ∈ T0, 3 ≤ rem x) ∧ 2 ≤ (T0.filter fun x => 2 ≤ rem x).card) := by
      dsimp only
      have hSb2' : Oa.card ≤ 2 := hSb2
      by_cases hle2 : (Ua.filter fun v => rem v = av v).card ≤ 2
      · exact Or.inl hle2
      · right; left
        have hR2_pos : 1 ≤ R2.card := by omega
        have h3 : (Ua.filter fun v => rem v = av v).card = 3 := by omega
        obtain ⟨x, hxR2⟩ := card_pos.mp hR2_pos
        exact ⟨h3, x, hT0a_eq ▸ mem_union_left _ hxR2, (mem_filter.mp hxR2).2⟩
    have hdeg_a : ∀ x ∈ Ua, rem x + 1 ≤ ((ctx.K a.castSucc \ Used).filter fun e => x ∈ e).card := fun x hx => by
      have hvA := (mem_filter.mp (mem_inter.mp hx).1).1
      have hv1 := (mem_filter.mp (mem_inter.mp hx).1).2
      have hvW := (mem_inter.mp hx).2
      have hK := ctx.deg_K_small_ge_need0_add_one hOA a (le_of_eq hSa) x hvA (mem_sdiff.mp hvW).2 (by have := hrem_eq x hvA hv1; omega)
      have hsp : ((ctx.K a.castSucc).filter fun e => x ∈ e) ⊆
          ((ctx.K a.castSucc \ Used).filter fun e => x ∈ e) ∪ (Used.filter fun e => x ∈ e) := fun e he => by
        by_cases hu : e ∈ Used
        · exact mem_union_right _ (mem_filter.mpr ⟨hu, (mem_filter.mp he).2⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1, hu⟩, (mem_filter.mp he).2⟩)
      have hc := (card_le_card hsp).trans (card_union_le _ _)
      have heq := hrem_eq x hvA hv1; omega
    obtain ⟨Ma, hMaE, hMam, hMa_T0, hMa_tiers⟩ :=
      T2_small_step (ctx.W a.castSucc) hWa7 (ctx.K a.castSucc \ Used)
        (fun e he => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2)
        (fun e he x hxe => mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp he).1).2 hxe hS⟩)
        rem av Ua inter_subset_right
        (fun x hx => (mem_filter.mp (mem_inter.mp hx).1).2)
        (fun x hx => hrav x (mem_filter.mp (mem_inter.mp hx).1).1)
        hdeg_a hT0a_cov
    -- Bound Ub = remaining active vertices for b: Ub ⊆ R2 ∪ Ob ∪ (Ua \ V(Ma))!
    let Ub := ActP.filter fun v => 1 ≤ rem v - (if v ∈ Ma.biUnion id then 1 else 0)
    have hUb_sub : Ub ⊆ R2 ∪ Ob ∪ (Ua \ Ma.biUnion id) := by
      intro v hv
      have hvP := (mem_filter.mp hv).1; have hrem' := (mem_filter.mp hv).2
      by_cases hvR2 : 2 ≤ rem v
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvP, hvR2⟩))
      · by_cases hvWa : v ∈ ctx.W a.castSucc
        · by_cases hvM : v ∈ Ma.biUnion id
          · rw [if_pos hvM] at hrem'; omega
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvP, hvWa⟩, hvM⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hvP, by by_contra h; exact hvWa (mem_sdiff.mpr ⟨mem_univ _, h⟩)⟩))
    have hUb_Wb : Ub ⊆ ctx.W b.castSucc := fun v hv => by
      have hvP := (mem_filter.mp hv).1; have hrem' := (mem_filter.mp hv).2
      by_contra hnWb
      have hvSb : v ∈ ctx.S b.castSucc := by by_contra h; exact hnWb (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      have hvOa : v ∈ Oa := mem_inter.mpr ⟨hvP, hvSb⟩
      have hvMa : v ∈ Ma.biUnion id := hMa_T0 (hT0a_eq ▸ mem_union_right _ hvOa)
      have h1 := hrav v (mem_filter.mp hvP).1; rw [if_neg hnWb] at h1
      rw [if_pos hvMa] at hrem'; split_ifs at h1 <;> omega
    -- Prove Ub.card ≤ 2!
    have hMa_U := hMa_tiers Ua (by simp)
    have hmiss_eq : R2.card + Ob.card + (Ua \ Ma.biUnion id).card ≤ 2 := by
      have hSa2' : Ob.card ≤ 2 := hSa2
      have hSb2' : Oa.card ≤ 2 := hSb2
      have hle_ab' : Ob.card ≤ Oa.card := hle_ab
      by_cases hm0 : (Ua \ Ma.biUnion id).card = 0
      · omega
      · by_cases hm1 : (Ua \ Ma.biUnion id).card = 1
        · -- Cannot have Ua covered! So Ua.card ≥ 3, and if Ua.card = 3 then R2.card = 0!
          have hUa_not_cov : ¬ (Ua.card ≤ 2 ∨ (Ua.card = 3 ∧ ∃ x ∈ Ua, 2 ≤ rem x)) := fun hc => by
            have hsub := hMa_U.1 (by rcases hc with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2))
            have : Ua \ Ma.biUnion id = ∅ := sdiff_eq_empty_iff_subset.mpr hsub
            rw [this, card_empty] at hm1; omega
          by_cases hR2_0 : R2.card = 0
          · -- Ob.card + Ua.card = ActP.card ≤ 4, Ua.card ≥ 3 ⇒ Ob.card ≤ 1 ⇒ 0 + Ob + 1 ≤ 2!
            have : 3 ≤ Ua.card := by by_contra h; exact hUa_not_cov (Or.inl (by omega))
            omega
          · -- R2.card ≥ 1: so if Ua.card = 3, ∃ x ∈ R2 ⊆ Ua with rem x ≥ 2, contradiction! Thus Ua.card ≥ 4!
            -- Since ActP.card ≤ 4 and Ua.card + Ob.card = ActP.card, Ob.card = 0 and ActP.card = 4 ⇒ R2.card = 1!
            have hUa4 : 4 ≤ Ua.card := by
              by_contra hlt
              have hle3 : Ua.card ≤ 3 := by omega
              by_cases hle2 : Ua.card ≤ 2
              · exact hUa_not_cov (Or.inl hle2)
              · obtain ⟨x, hxR2⟩ := card_pos.mp (by omega : 0 < R2.card)
                exact hUa_not_cov (Or.inr ⟨by omega, x, mem_inter.mpr ⟨(mem_filter.mp hxR2).1, hR2_sub_Wa hxR2⟩, (mem_filter.mp hxR2).2⟩)
            omega
        · -- (Ua \ V(Ma)).card ≥ 2! By hMa_U.2.2, (Ua \ V(Ma)).card + 2 ≤ (Ua.filter (rem = 1)).card ≤ Ua.card - R2.card!
          have hm2 : 2 ≤ (Ua \ Ma.biUnion id).card := by omega
          have hres := hMa_U.2.2 hm2
          have hR2_sub_Ua : R2 ⊆ Ua := fun v hv => mem_inter.mpr ⟨(mem_filter.mp hv).1, hR2_sub_Wa hv⟩
          have hdj_R2_U1 : Disjoint R2 (Ua.filter fun x => rem x = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hun_Ua : R2 ∪ (Ua.filter fun x => rem x = 1) ⊆ Ua := union_subset hR2_sub_Ua (filter_subset _ _)
          have hc_Ua := card_le_card hun_Ua
          rw [card_union_of_disjoint hdj_R2_U1] at hc_Ua
          have hcard_miss := hres.2.2.1
          omega
    have hUb_le2 : Ub.card ≤ 2 :=
      (card_le_card hUb_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _ |>.trans hmiss_eq))
    have hUsed_disj_Ma : Disjoint Used Ma := disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (hMaE h2)).2 h1
    have hdeg_b : ∀ x ∈ Ub, 2 ≤ ((ctx.K b.castSucc \ (Used ∪ Ma)).filter fun e => x ∈ e).card := fun x hx => by
      have hvP := (mem_filter.mp hx).1; have hvA := (mem_filter.mp hvP).1; have hv1 := (mem_filter.mp hvP).2
      have hrem' := (mem_filter.mp hx).2; have hvWb := hUb_Wb hx
      have hK := ctx.deg_K_small_ge_need0_add_one hOA b (le_of_eq hSb) x hvA (mem_sdiff.mp hvWb).2 (by have := hrem_eq x hvA hv1; omega)
      have hsp : ((ctx.K b.castSucc).filter fun e => x ∈ e) ⊆
          ((ctx.K b.castSucc \ (Used ∪ Ma)).filter fun e => x ∈ e) ∪ ((Used ∪ Ma).filter fun e => x ∈ e) := fun e he => by
        by_cases hu : e ∈ Used ∪ Ma
        · exact mem_union_right _ (mem_filter.mpr ⟨hu, (mem_filter.mp he).2⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1, hu⟩, (mem_filter.mp he).2⟩)
      have hc := (card_le_card hsp).trans (card_union_le _ _)
      have hUa_cnt : ((Used ∪ Ma).filter fun e => x ∈ e).card =
          (Used.filter fun e => x ∈ e).card + (if x ∈ Ma.biUnion id then 1 else 0) := by
        rw [filter_union, card_union_of_disjoint (hUsed_disj_Ma.mono (filter_subset _ _) (filter_subset _ _))]
        congr 1
        by_cases hxM : x ∈ Ma.biUnion id
        · rw [if_pos hxM]; obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hxM
          have hsing : Ma.filter (fun e' => x ∈ e') = {e} := by
            ext e'; simp only [mem_filter, mem_singleton]
            exact ⟨fun ⟨he'M, hxe'⟩ => by by_contra hne; exact disjoint_left.mp (hMam e' he'M e heM hne) hxe' hxe,
                   fun h => h ▸ ⟨heM, hxe⟩⟩
          rw [hsing, card_singleton]
        · rw [if_neg hxM, card_eq_zero, eq_empty_iff_forall_notMem]
          intro e he; exact hxM (mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
      have heq := hrem_eq x hvA hv1; omega
    obtain ⟨Mb, hMbE, hMbm, hMb_Ub⟩ := matching_cover_2_deg2 (ctx.K b.castSucc \ (Used ∪ Ma))
      (fun e he => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2) Ub hUb_le2 hdeg_b
    refine ⟨Ma, hMaE, Mb, hMbE, hMam, hMbm, fun v hvA => ?_⟩
    by_cases hv1 : 1 ≤ rem v
    · have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, hv1⟩
      have hr2 := hrem_le2 v hvP
      by_cases hvrem' : 1 ≤ rem v - (if v ∈ Ma.biUnion id then 1 else 0)
      · have hvMb : v ∈ Mb.biUnion id := hMb_Ub (mem_filter.mpr ⟨hvP, hvrem'⟩)
        rw [if_pos hvMb]
        by_cases hvR2 : 2 ≤ rem v
        · have hvMa : v ∈ Ma.biUnion id := hMa_T0 (hT0a_eq ▸ mem_union_left _ (mem_filter.mpr ⟨hvP, hvR2⟩))
          rw [if_pos hvMa]; omega
        · omega
      · omega
    · omega
  by_cases hle : (ActP ∩ ctx.S c1.castSucc).card ≤ (ActP ∩ ctx.S c2.castSucc).card
  · exact hrun_ord c1 c2 hc12 hSc1 hSc2 hS1_le2 hS2_le2 hle hrem_le_av
  · obtain ⟨M2, hM2E, M1, hM1E, hM2m, hM1m, hcov⟩ :=
      hrun_ord c2 c1 hc12.symm hSc2 hSc1 hS2_le2 hS1_le2 (by omega) (fun v hv => by have := hrem_le_av v hv; omega)
    have hM1_sub : M1 ⊆ ctx.K c1.castSucc \ Used := fun e he =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hM1E he)).1, fun hu => (mem_sdiff.mp (hM1E he)).2 (mem_union_left _ hu)⟩
    have hM2_sub : M2 ⊆ ctx.K c2.castSucc \ (Used ∪ M1) := fun e he =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hM2E he)).1, fun h => by
        rcases mem_union.mp h with hu | hm1
        · exact (mem_sdiff.mp (hM2E he)).2 hu
        · exact (mem_sdiff.mp (hM1E hm1)).2 (mem_union_right _ he)⟩
    exact ⟨M1, hM1_sub, M2, hM2_sub, hM1m, hM2m, fun v hv => by have := hcov v hv; omega⟩

end Star5K6Ctx

/-- Arithmetic upper bound on `|S \ V(M)|` for a prefix tier `S ⊆ U` in a 7-vertex graph,
    matching `prefix_tier_step_bounds` from `Leaf2PartB_T2a`. -/
private def max_miss_m4 (sz r3 r2 r1 r2U : ℕ) : ℕ :=
  if sz ≤ 2 ∨ (sz = 3 ∧ 1 ≤ r2) ∨ (sz = 4 ∧ 1 ≤ r3 ∧ 2 ≤ r2) then 0
  else if 3 ≤ r2U ∨ r1 ≤ 3 then 1
  else min 3 (r1 - 2)

/-- Arithmetic upper bound on `|S \ V(M)|` at `m = 3` (`r3 = 0`). -/
private def max_miss_m3 (sz r2 r1 r2U : ℕ) : ℕ :=
  if sz ≤ 2 ∨ (sz = 3 ∧ 1 ≤ r2) then 0
  else if 3 ≤ r2U ∨ r1 ≤ 3 then 1
  else min 3 (r1 - 2)

/-- Bridge from `prefix_tier_step_bounds` to `max_miss_m4`. -/
private lemma card_sdiff_le_max_miss_m4
    (rem : Fin 13 → ℕ) (U S VM : Finset (Fin 13))
    (_hrem1 : ∀ x ∈ S, 1 ≤ rem x)
    (hcov : (S.card ≤ 2 ∨ (S.card = 3 ∧ ∃ x ∈ S, 2 ≤ rem x) ∨
      (S.card = 4 ∧ (∃ x ∈ S, 3 ≤ rem x) ∧ 2 ≤ (S.filter fun x => 2 ≤ rem x).card)) → S ⊆ VM)
    (hge2 : 2 ≤ (S \ VM).card →
      (S \ VM).card + 2 ≤ (S.filter fun x => rem x = 1).card ∧
      (S \ VM).card ≤ 3 ∧
      (U.filter fun x => 2 ≤ rem x).card ≤ 2) :
    (S \ VM).card ≤ max_miss_m4 S.card (S.filter fun x => 3 ≤ rem x).card
      (S.filter fun x => 2 ≤ rem x).card (S.filter fun x => rem x = 1).card
      (U.filter fun x => 2 ≤ rem x).card := by
  dsimp only [max_miss_m4]
  have h1 : S.card ≤ 2 ∨ (S.card = 3 ∧ 1 ≤ (S.filter fun x => 2 ≤ rem x).card) ∨
      (S.card = 4 ∧ 1 ≤ (S.filter fun x => 3 ≤ rem x).card ∧ 2 ≤ (S.filter fun x => 2 ≤ rem x).card) →
      S ⊆ VM := fun h => by
    apply hcov
    rcases h with h2 | ⟨h3, hr2⟩ | ⟨h4, hr3, hr2⟩
    · exact Or.inl h2
    · obtain ⟨x, hx⟩ := card_pos.mp hr2
      exact Or.inr (Or.inl ⟨h3, x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
    · obtain ⟨x, hx⟩ := card_pos.mp hr3
      exact Or.inr (Or.inr ⟨h4, ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩, hr2⟩)
  split_ifs with hc1 hc2
  · rw [sdiff_eq_empty_iff_subset.mpr (h1 hc1), card_empty]
  · by_contra hgt
    have ⟨hA, _, hC⟩ := hge2 (by omega)
    rcases hc2 with hU3 | hr1_3 <;> omega
  · by_cases h2 : 2 ≤ (S \ VM).card
    · have ⟨hA, hB, _⟩ := hge2 h2; omega
    · omega

/-- Same bridge specialized to `max_miss_m3`. -/
private lemma card_sdiff_le_max_miss_m3
    (rem : Fin 13 → ℕ) (U S VM : Finset (Fin 13))
    (_hrem1 : ∀ x ∈ S, 1 ≤ rem x)
    (hcov : (S.card ≤ 2 ∨ (S.card = 3 ∧ ∃ x ∈ S, 2 ≤ rem x) ∨
      (S.card = 4 ∧ (∃ x ∈ S, 3 ≤ rem x) ∧ 2 ≤ (S.filter fun x => 2 ≤ rem x).card)) → S ⊆ VM)
    (hge2 : 2 ≤ (S \ VM).card →
      (S \ VM).card + 2 ≤ (S.filter fun x => rem x = 1).card ∧
      (S \ VM).card ≤ 3 ∧
      (U.filter fun x => 2 ≤ rem x).card ≤ 2) :
    (S \ VM).card ≤ max_miss_m3 S.card
      (S.filter fun x => 2 ≤ rem x).card (S.filter fun x => rem x = 1).card
      (U.filter fun x => 2 ≤ rem x).card := by
  dsimp only [max_miss_m3]
  have h1 : S.card ≤ 2 ∨ (S.card = 3 ∧ 1 ≤ (S.filter fun x => 2 ≤ rem x).card) → S ⊆ VM := fun h => by
    apply hcov
    rcases h with h2 | ⟨h3, hr2⟩
    · exact Or.inl h2
    · obtain ⟨x, hx⟩ := card_pos.mp hr2
      exact Or.inr (Or.inl ⟨h3, x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
  split_ifs with hc1 hc2
  · rw [sdiff_eq_empty_iff_subset.mpr (h1 hc1), card_empty]
  · by_contra hgt
    have ⟨hA, _, hC⟩ := hge2 (by omega)
    rcases hc2 with hU3 | hr1_3 <;> omega
  · by_cases h2 : 2 ≤ (S \ VM).card
    · have ⟨hA, hB, _⟩ := hge2 h2; omega
    · omega

/-- Variant of `T2_small_step` with `T1_2` (`rem = 2 ∧ av = 3`) prioritized ABOVE `U1` (`rem = 1`).
    Tiers: `T0` (10^8) > `U3` (10^7) > `T1_1` (10^6) > `T1_2` (10^5) > `U1` (10^3) > `U` (10). -/
private lemma T2_small_step_r2first
    (W : Finset (Fin 13)) (hW7 : W.card = 7)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (rem av : Fin 13 → ℕ) (U : Finset (Fin 13)) (hUW : U ⊆ W)
    (hrem1 : ∀ x ∈ U, 1 ≤ rem x)
    (hrem_le_av : ∀ x ∈ U, rem x ≤ av x)
    (hdeg : ∀ x ∈ U, rem x + 1 ≤ (E.filter fun e => x ∈ e).card)
    (hT0_cov : let T0 := U.filter fun x => rem x = av x
      T0.card ≤ 2 ∨ (T0.card = 3 ∧ ∃ x ∈ T0, 2 ≤ rem x) ∨
      (T0.card = 4 ∧ (∃ x ∈ T0, 3 ≤ rem x) ∧ 2 ≤ (T0.filter fun x => 2 ≤ rem x).card)) :
    let T0 := U.filter fun x => rem x = av x
    let U3 := U.filter fun x => 3 ≤ rem x
    let T1_1 := U.filter fun x => rem x = 1 ∧ av x = 2
    let T1_2 := U.filter fun x => rem x = 2 ∧ av x = 3
    let U1 := U.filter fun x => rem x = 1
    let tier0b := T0 ∪ U3
    let tier1 := tier0b ∪ T1_1
    let tier2 := tier1 ∪ T1_2
    let tier3 := tier2 ∪ U1
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      T0 ⊆ M.biUnion id ∧
      (∀ S ∈ ({tier0b, tier1, tier2, tier3, U} : Finset (Finset (Fin 13))),
        ((S.card ≤ 2 ∨ (S.card = 3 ∧ ∃ x ∈ S, 2 ≤ rem x) ∨
          (S.card = 4 ∧ (∃ x ∈ S, 3 ≤ rem x) ∧ 2 ≤ (S.filter fun x => 2 ≤ rem x).card)) →
          S ⊆ M.biUnion id) ∧
        (∀ x ∈ S \ M.biUnion id, rem x + 1 ≤ (S ∩ M.biUnion id).card) ∧
        (2 ≤ (S \ M.biUnion id).card →
          M.card = 2 ∧
          (∀ x ∈ S \ M.biUnion id, rem x = 1) ∧
          (S \ M.biUnion id).card + 2 ≤ (S.filter fun x => rem x = 1).card ∧
          (S \ M.biUnion id).card ≤ 3 ∧
          (U.filter fun x => 2 ≤ rem x).card ≤ 2)) := by
  intro T0 U3 T1_1 T1_2 U1 tier0b tier1 tier2 tier3
  let wt : Fin 13 → ℕ := fun x =>
    if x ∈ T0 then 100000000
    else if x ∈ U3 then 10000000
    else if x ∈ T1_1 then 1000000
    else if x ∈ T1_2 then 100000
    else if x ∈ U1 then 1000
    else if x ∈ U then 10
    else 0
  obtain ⟨M, hME, hMm, hMmax⟩ := exists_max_weight_matching E wt
  have hsep : ∀ (S : Finset (Fin 13)) (W0 B : ℕ), 1 ≤ W0 → 7 * B < W0 →
      S ⊆ U → S = W.filter (fun x => W0 ≤ wt x) → (∀ x ∈ W \ S, wt x ≤ B) →
      ((S.card ≤ 2 ∨ (S.card = 3 ∧ ∃ x ∈ S, 2 ≤ rem x) ∨
        (S.card = 4 ∧ (∃ x ∈ S, 3 ≤ rem x) ∧ 2 ≤ (S.filter fun x => 2 ≤ rem x).card)) →
        S ⊆ M.biUnion id) ∧
      (∀ x ∈ S \ M.biUnion id, rem x + 1 ≤ (S ∩ M.biUnion id).card) ∧
      (2 ≤ (S \ M.biUnion id).card →
        M.card = 2 ∧ (∀ x ∈ S \ M.biUnion id, rem x = 1) ∧
        (S \ M.biUnion id).card + 2 ≤ (S.filter fun x => rem x = 1).card ∧
        (S \ M.biUnion id).card ≤ 3 ∧ (U.filter fun x => 2 ≤ rem x).card ≤ 2) := by
    intro S W0 B hW0 h7B hSU hSdef hB
    have hsum_lt : ∑ x ∈ W \ S, wt x < W0 := by
      have h1 : ∑ x ∈ W \ S, wt x ≤ ∑ _x ∈ W \ S, B := sum_le_sum hB
      rw [sum_const, smul_eq_mul] at h1
      have h2 : (W \ S).card ≤ 7 := (card_le_card sdiff_subset).trans (le_of_eq hW7)
      have h3 : (W \ S).card * B ≤ 7 * B := Nat.mul_le_mul_right B h2
      omega
    have hpt := prefix_tier_step_bounds W hW7 E hE2 hEW wt W0 hW0 M hME hMm hMmax rem U hUW
      (fun x hx => by dsimp only [wt]; split_ifs <;> omega) hrem1 hdeg S hSU hSdef hsum_lt
    exact ⟨fun hc => hpt.1 (matching_cover_of_rem_tiers W hW7 E hE2 hEW rem S (hSU.trans hUW)
      (fun x hx => hrem1 x (hSU hx)) (fun x hx => hdeg x (hSU hx)) hc), hpt.2.1, hpt.2.2⟩
  have hT0_sub : T0 ⊆ U := filter_subset _ _
  have ht0b_sub : tier0b ⊆ U := union_subset hT0_sub (filter_subset _ _)
  have ht1_sub : tier1 ⊆ U := union_subset ht0b_sub (filter_subset _ _)
  have ht2_sub : tier2 ⊆ U := union_subset ht1_sub (filter_subset _ _)
  have ht3_sub : tier3 ⊆ U := union_subset ht2_sub (filter_subset _ _)
  have hT0_def : T0 = W.filter fun x => 100000000 ≤ wt x := by
    ext x; simp only [wt, mem_filter]
    constructor
    · intro hx; exact ⟨hUW (hT0_sub hx), by rw [if_pos hx]⟩
    · rintro ⟨_, hw⟩; by_cases h1 : x ∈ T0; exact h1; rw [if_neg h1] at hw; split_ifs at hw <;> omega
  have ht0b_def : tier0b = W.filter fun x => 10000000 ≤ wt x := by
    ext x; simp only [wt, tier0b, mem_union, mem_filter]
    constructor
    · rintro (h | h)
      · exact ⟨hUW (hT0_sub h), by rw [if_pos h]; omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact Or.inl h1
      rw [if_neg h1] at hw; by_cases h2 : x ∈ U3; exact Or.inr h2
      rw [if_neg h2] at hw; split_ifs at hw <;> omega
  have ht1_def : tier1 = W.filter fun x => 1000000 ≤ wt x := by
    ext x; simp only [wt, tier1, tier0b, mem_union, mem_filter]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨hUW (hT0_sub h), by rw [if_pos h]; omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact Or.inl (Or.inl h1)
      rw [if_neg h1] at hw; by_cases h2 : x ∈ U3; exact Or.inl (Or.inr h2)
      rw [if_neg h2] at hw; by_cases h3 : x ∈ T1_1; exact Or.inr h3
      rw [if_neg h3] at hw; split_ifs at hw <;> omega
  have ht2_def : tier2 = W.filter fun x => 100000 ≤ wt x := by
    ext x; simp only [wt, tier2, tier1, tier0b, mem_union, mem_filter]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨hUW (hT0_sub h), by rw [if_pos h]; omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact Or.inl (Or.inl (Or.inl h1))
      rw [if_neg h1] at hw; by_cases h2 : x ∈ U3; exact Or.inl (Or.inl (Or.inr h2))
      rw [if_neg h2] at hw; by_cases h3 : x ∈ T1_1; exact Or.inl (Or.inr h3)
      rw [if_neg h3] at hw; by_cases h4 : x ∈ T1_2; exact Or.inr h4
      rw [if_neg h4] at hw; split_ifs at hw <;> omega
  have ht3_def : tier3 = W.filter fun x => 1000 ≤ wt x := by
    ext x; simp only [wt, tier3, tier2, tier1, tier0b, mem_union, mem_filter]
    constructor
    · rintro ((((h | h) | h) | h) | h)
      · exact ⟨hUW (hT0_sub h), by rw [if_pos h]; omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      rw [if_neg h1] at hw; by_cases h2 : x ∈ U3; exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      rw [if_neg h2] at hw; by_cases h3 : x ∈ T1_1; exact Or.inl (Or.inl (Or.inr h3))
      rw [if_neg h3] at hw; by_cases h4 : x ∈ T1_2; exact Or.inl (Or.inr h4)
      rw [if_neg h4] at hw; by_cases h5 : x ∈ U1; exact Or.inr h5
      rw [if_neg h5] at hw; split_ifs at hw <;> omega
  have hU_def : U = W.filter fun x => 10 ≤ wt x := by
    ext x; simp only [wt, mem_filter]
    constructor
    · intro hx; exact ⟨hUW hx, by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact hT0_sub h1
      by_cases h2 : x ∈ U3; exact filter_subset _ _ h2
      by_cases h3 : x ∈ T1_1; exact filter_subset _ _ h3
      by_cases h4 : x ∈ T1_2; exact filter_subset _ _ h4
      by_cases h5 : x ∈ U1; exact filter_subset _ _ h5
      by_cases h6 : x ∈ U; exact h6
      simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte] at hw; omega
  have hT0_res := (hsep T0 100000000 10000000 (by omega) (by omega) hT0_sub hT0_def fun x hx => by
    dsimp only [wt]; rw [if_neg (mem_sdiff.mp hx).2]; split_ifs <;> omega).1 hT0_cov
  refine ⟨M, hME, hMm, hT0_res, fun S hS => ?_⟩
  simp only [mem_insert, mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl
  · exact hsep tier0b 10000000 1000000 (by omega) (by omega) ht0b_sub ht0b_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (mem_union_left _ h)
      have h2 : x ∉ U3 := fun h => hn (mem_union_right _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2]; split_ifs <;> omega
  · exact hsep tier1 1000000 100000 (by omega) (by omega) ht1_sub ht1_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (mem_union_left _ (mem_union_left _ h))
      have h2 : x ∉ U3 := fun h => hn (mem_union_left _ (mem_union_right _ h))
      have h3 : x ∉ T1_1 := fun h => hn (mem_union_right _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2, if_neg h3]; split_ifs <;> omega
  · exact hsep tier2 100000 1000 (by omega) (by omega) ht2_sub ht2_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
      have h2 : x ∉ U3 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
      have h3 : x ∉ T1_1 := fun h => hn (mem_union_left _ (mem_union_right _ h))
      have h4 : x ∉ T1_2 := fun h => hn (mem_union_right _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; split_ifs <;> omega
  · exact hsep tier3 1000 10 (by omega) (by omega) ht3_sub ht3_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
      have h2 : x ∉ U3 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h))))
      have h3 : x ∉ T1_1 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
      have h4 : x ∉ T1_2 := fun h => hn (mem_union_left _ (mem_union_right _ h))
      have h5 : x ∉ U1 := fun h => hn (mem_union_right _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]; split_ifs <;> omega
  · exact hsep S 10 0 (by omega) (by omega) Subset.rfl hU_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (hT0_sub h)
      have h2 : x ∉ U3 := fun h => hn (filter_subset _ _ h)
      have h3 : x ∉ T1_1 := fun h => hn (filter_subset _ _ h)
      have h4 : x ∉ T1_2 := fun h => hn (filter_subset _ _ h)
      have h5 : x ∉ U1 := fun h => hn (filter_subset _ _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg hn]

/-- Pure arithmetic sufficiency check for closing an `m = 3` state by picking color 1 first. -/
private def m3_good_first (a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 : ℕ) : Bool :=
  let sr := 2 * (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23)
  let n  := (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23)
  let t0_r2 := a2 + a3
  let t0_r1 := b23
  let t0 := t0_r2 + t0_r1
  let r2U := t0_r2 + a0
  let m1 := max_miss_m3 (t0 + b2 + b3) t0_r2 (t0_r1 + b2 + b3) r2U
  let m2 := max_miss_m3 (t0 + b2 + b3 + b0) t0_r2 (t0_r1 + b2 + b3 + b0) r2U
  let mU := max_miss_m3 (t0 + b2 + b3 + b0 + a0) r2U (t0_r1 + b2 + b3 + b0) r2U
  let u  := t0 + b2 + b3 + b0 + a0
  (t0 ≤ 2 || (t0 == 3 && 1 ≤ t0_r2)) &&
  (sr - (u - mU) ≤ 5) &&
  (n - ((t0_r1 + b2 + b3 + b0) - m2) ≤ 4) &&
  (a2 + b12 + min b2 m1 ≤ 2) &&
  (a3 + b13 + min b3 m1 ≤ 2)

/-- True if at least one of the 3 color orderings closes the `m = 3` state. -/
private def m3_good_any (a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 : ℕ) : Bool :=
  m3_good_first a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 ||
  m3_good_first a0 a2 a1 a3 b0 b2 b1 b3 b12 b23 b13 ||
  m3_good_first a0 a3 a1 a2 b0 b3 b1 b2 b13 b23 b12

/-- Sound `m = 3` invariant `inv3_v6b` covering `br1..br5` (`n ≤ 6, sr ≤ 9, max(s) ≤ 4`). -/
private def inv3_v6b (a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 : ℕ) : Bool :=
  let sr := 2 * (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23)
  let n  := (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23)
  let s1 := a1 + b1 + b12 + b13
  let s2 := a2 + b2 + b12 + b23
  let s3 := a3 + b3 + b13 + b23
  let r2s := a1 + a2 + a3
  let r12 := b12 + b13 + b23
  let b1_ok := (r2s ≤ 1) && (r12 ≤ 2) &&
    !(sr == 9 && r12 == 2 && 1 ≤ r2s) &&
    !(sr == 9 && n == 5 && 1 ≤ min s1 (min s2 s3))
  let b2_ok := (r2s == 2) && (sr ≤ 7) && (max s1 (max s2 s3) ≤ 3) && (r12 ≤ 2) &&
    (a2 + a3 + b23 ≤ 3) && (a1 + a3 + b13 ≤ 3) && (a1 + a2 + b12 ≤ 3)
  let b3_ok := (r2s == 2) && (sr == 8) && (r12 ≤ 1) && (max s1 (max s2 s3) ≤ 3) && (1 ≤ a0 + b0 + r12) &&
    ((a1 == 2 && b23 == 0 && (s1 == 2 || (2 ≤ b0 && r12 == 0 && max s2 s3 ≤ 1))) ||
     (a2 == 2 && b13 == 0 && (s2 == 2 || (2 ≤ b0 && r12 == 0 && max s1 s3 ≤ 1))) ||
     (a3 == 2 && b12 == 0 && (s3 == 2 || (2 ≤ b0 && r12 == 0 && max s1 s2 ≤ 1))))
  let b4_ok := (r2s == 2) && (sr == 8) && (r12 == 0) && (max s1 (max s2 s3) ≤ 2) && (2 ≤ b0)
  let b5_ok := (r2s == 0) && (sr ≤ 6) && (max b12 (max b13 b23) ≤ 2) && (min b12 (min b13 b23) == 0)
  (sr ≤ 9) && (n ≤ 6) && (max s1 (max s2 s3) ≤ 4) && (b1_ok || b2_ok || b3_ok || b4_ok || b5_ok)

private lemma m3_good_first_of (a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 : ℕ)
    (h1 : (a2 + a3 + b23 ≤ 2) ∨ (a2 + a3 + b23 = 3 ∧ 1 ≤ a2 + a3))
    (h2 : 2 * (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23) +
      max_miss_m3 (a2 + a3 + b23 + b2 + b3 + b0 + a0) (a2 + a3 + a0) (b23 + b2 + b3 + b0) (a2 + a3 + a0) ≤
      (a2 + a3 + b23 + b2 + b3 + b0 + a0) + 5)
    (h3 : (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23) +
      max_miss_m3 (a2 + a3 + b23 + b2 + b3 + b0) (a2 + a3) (b23 + b2 + b3 + b0) (a2 + a3 + a0) ≤
      (b23 + b2 + b3 + b0) + 4)
    (h4 : a2 + b12 + min b2 (max_miss_m3 (a2 + a3 + b23 + b2 + b3) (a2 + a3) (b23 + b2 + b3) (a2 + a3 + a0)) ≤ 2)
    (h5 : a3 + b13 + min b3 (max_miss_m3 (a2 + a3 + b23 + b2 + b3) (a2 + a3) (b23 + b2 + b3) (a2 + a3 + a0)) ≤ 2) :
    m3_good_first a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 = true := by
  dsimp only [m3_good_first]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨h1, by omega⟩, by omega⟩, h4⟩, h5⟩

private lemma m3_good_first_sym23 (A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 : ℕ)
    (hf : m3_good_first A0 A1 A3 A2 B0 B1 B3 B2 B13 B12 B23 = true) :
    m3_good_first A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 = true := by
  dsimp only [m3_good_first] at hf ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hf ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hf
  have hmeq : ∀ x1 x2 y1 y2 z1 z2 w1 w2, x1 = x2 → y1 = y2 → z1 = z2 → w1 = w2 →
      max_miss_m3 x1 y1 z1 w1 = max_miss_m3 x2 y2 z2 w2 := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  refine ⟨⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have hm := hmeq (A3 + A2 + B23 + B3 + B2 + B0 + A0) (A2 + A3 + B23 + B2 + B3 + B0 + A0)
      (A3 + A2 + A0) (A2 + A3 + A0) (B23 + B3 + B2 + B0) (B23 + B2 + B3 + B0) (A3 + A2 + A0) (A2 + A3 + A0)
      (by omega) (by omega) (by omega) (by omega)
    omega
  · have hm := hmeq (A3 + A2 + B23 + B3 + B2 + B0) (A2 + A3 + B23 + B2 + B3 + B0)
      (A3 + A2) (A2 + A3) (B23 + B3 + B2 + B0) (B23 + B2 + B3 + B0) (A3 + A2 + A0) (A2 + A3 + A0)
      (by omega) (by omega) (by omega) (by omega)
    omega
  · have hm := hmeq (A3 + A2 + B23 + B3 + B2) (A2 + A3 + B23 + B2 + B3)
      (A3 + A2) (A2 + A3) (B23 + B3 + B2) (B23 + B2 + B3) (A3 + A2 + A0) (A2 + A3 + A0)
      (by omega) (by omega) (by omega) (by omega)
    omega
  · have hm := hmeq (A3 + A2 + B23 + B3 + B2) (A2 + A3 + B23 + B2 + B3)
      (A3 + A2) (A2 + A3) (B23 + B3 + B2) (B23 + B2 + B3) (A3 + A2 + A0) (A2 + A3 + A0)
      (by omega) (by omega) (by omega) (by omega)
    omega

private lemma m3_good_any_perm12 (a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 : ℕ)
    (h : m3_good_any a0 a2 a1 a3 b0 b2 b1 b3 b12 b23 b13 = true) :
    m3_good_any a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 = true := by
  simp only [m3_good_any, Bool.or_eq_true] at h ⊢
  rcases h with (h1 | h2) | h3
  · exact Or.inl (Or.inr h1)
  · exact Or.inl (Or.inl h2)
  · exact Or.inr (m3_good_first_sym23 a0 a3 a1 a2 b0 b3 b1 b2 b13 b23 b12 h3)

private lemma m3_good_any_perm23 (a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 : ℕ)
    (h : m3_good_any a0 a1 a3 a2 b0 b1 b3 b2 b13 b12 b23 = true) :
    m3_good_any a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 = true := by
  simp only [m3_good_any, Bool.or_eq_true] at h ⊢
  rcases h with (h1 | h2) | h3
  · exact Or.inl (Or.inl (m3_good_first_sym23 a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 h1))
  · exact Or.inr h2
  · exact Or.inl (Or.inr h3)

private lemma max_miss_m3_cases (sz r2 r1 r2U : ℕ) (hr1_sz : r1 ≤ sz) (P : ℕ → Prop)
    (h0a : sz ≤ 2 → P 0)
    (h0b : sz = 3 → 1 ≤ r2 → P 0)
    (h1s : sz = 3 → r2 = 0 → P 1)
    (h1a : 4 ≤ sz → 3 ≤ r2U → P 1)
    (h1b : 4 ≤ sz → r1 ≤ 3 → P 1)
    (h2 : 4 ≤ sz → r2U ≤ 2 → r1 = 4 → P 2)
    (h3 : 4 ≤ sz → r2U ≤ 2 → 5 ≤ r1 → P 3) :
    P (max_miss_m3 sz r2 r1 r2U) := by
  dsimp only [max_miss_m3]
  split_ifs with c1 c2
  · rcases c1 with h | ⟨h, h'⟩; exact h0a h; exact h0b h h'
  · by_cases hsz3 : sz = 3
    · exact h1s hsz3 (by omega)
    · rcases c2 with h | h; exact h1a (by omega) h; exact h1b (by omega) h
  · have h4 : 4 ≤ sz := by omega
    have hr2u : r2U ≤ 2 := by omega
    by_cases hr4 : r1 = 4
    · have : min 3 (r1 - 2) = 2 := by omega
      rw [this]; exact h2 h4 hr2u hr4
    · have : min 3 (r1 - 2) = 3 := by omega
      rw [this]; exact h3 h4 hr2u (by omega)

set_option maxHeartbeats 600000 in
private lemma inv3_hb1_ord (A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 : ℕ)
    (hsr : 2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 9)
    (hn : (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 6)
    (hs12 : A1 + B1 + B12 + B13 ≤ A2 + B2 + B12 + B23)
    (hs23 : A2 + B2 + B12 + B23 ≤ A3 + B3 + B13 + B23)
    (hs34 : A3 + B3 + B13 + B23 ≤ 4)
    (hr2s : A1 + A2 + A3 ≤ 1) (hr12 : B12 + B13 + B23 ≤ 2)
    (hnot1 : ¬(2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 9 ∧ B12 + B13 + B23 = 2 ∧ 1 ≤ A1 + A2 + A3))
    (hnot2 : ¬(2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 9 ∧
      (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 5 ∧ 1 ≤ A1 + B1 + B12 + B13)) :
    m3_good_any A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 = true := by
  have hsr_sp : (2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 8) ∨
      (2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 9 ∧
        (B12 + B13 + B23 ≤ 1 ∨ A1 + A2 + A3 = 0) ∧
        ((A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 4 ∨
         (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 6 ∨
         A1 + B1 + B12 + B13 = 0)) := by
    by_cases h9 : 2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 9
    · right; refine ⟨h9, ?_, ?_⟩
      · by_cases hb : B12 + B13 + B23 ≤ 1; exact Or.inl hb; exact Or.inr (by by_contra h; exact hnot1 ⟨h9, by omega, by omega⟩)
      · by_cases hn5 : (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 5
        · exact Or.inr (Or.inr (by by_contra h; exact hnot2 ⟨h9, hn5, by omega⟩))
        · by_cases hn4 : (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 4
          · exact Or.inl hn4
          · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
  clear hnot1 hnot2
  simp only [m3_good_any, Bool.or_eq_true]
  by_cases h3 : 3 ≤ A3 + B13 + B3
  · by_cases hb1 : 1 ≤ B1
    · by_cases hb2 : 1 ≤ B2
      · right; apply m3_good_first_of
        · by_cases ht : A1 + A2 + B12 ≤ 2; exact Or.inl ht; exact Or.inr ⟨by omega, by omega⟩
        · apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + m ≤ _) <;> intros <;>
            rcases hsr_sp with h8 | ⟨h9, h1 | h1, h2 | h2 | h2⟩ <;> omega
        · apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + m ≤ _) <;> intros <;>
            rcases hsr_sp with h8 | ⟨h9, h1 | h1, h2 | h2 | h2⟩ <;> omega
        · clear hsr_sp; apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + min _ m ≤ _) <;> intros <;> omega
        · clear hsr_sp; apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + min _ m ≤ _) <;> intros <;> omega
      · left; left; apply m3_good_first_of
        · by_cases ht : A2 + A3 + B23 ≤ 2; exact Or.inl ht; exact Or.inr ⟨by omega, by omega⟩
        · apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + m ≤ _) <;> intros <;>
            rcases hsr_sp with h8 | ⟨h9, h1 | h1, h2 | h2 | h2⟩ <;> omega
        · apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + m ≤ _) <;> intros <;>
            rcases hsr_sp with h8 | ⟨h9, h1 | h1, h2 | h2 | h2⟩ <;> omega
        · clear hsr_sp; apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + min _ m ≤ _) <;> intros <;> omega
        · clear hsr_sp; apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + min _ m ≤ _) <;> intros <;> omega
    · left; right; apply m3_good_first_of
      · by_cases ht : A1 + A3 + B13 ≤ 2; exact Or.inl ht; exact Or.inr ⟨by omega, by omega⟩
      · apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + m ≤ _) <;> intros <;>
          rcases hsr_sp with h8 | ⟨h9, h1 | h1, h2 | h2 | h2⟩ <;> omega
      · apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + m ≤ _) <;> intros <;>
          rcases hsr_sp with h8 | ⟨h9, h1 | h1, h2 | h2 | h2⟩ <;> omega
      · clear hsr_sp; apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + min _ m ≤ _) <;> intros <;> omega
      · clear hsr_sp; apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + min _ m ≤ _) <;> intros <;> omega
  · left; left; apply m3_good_first_of
    · by_cases ht : A2 + A3 + B23 ≤ 2; exact Or.inl ht; exact Or.inr ⟨by omega, by omega⟩
    · apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + m ≤ _) <;> intros <;>
        rcases hsr_sp with h8 | ⟨h9, h1 | h1, h2 | h2 | h2⟩ <;> omega
    · apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + m ≤ _) <;> intros <;>
        rcases hsr_sp with h8 | ⟨h9, h1 | h1, h2 | h2 | h2⟩ <;> omega
    · clear hsr_sp; apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + min _ m ≤ _) <;> intros <;> omega
    · clear hsr_sp; apply max_miss_m3_cases _ _ _ _ (by omega) (fun m => _ + min _ m ≤ _) <;> intros <;> omega

private lemma inv3_hb2_ord (A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 : ℕ)
    (hsr : 2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 7)
    (hn : (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 6)
    (hs12 : A1 + B1 + B12 + B13 ≤ A2 + B2 + B12 + B23)
    (hs23 : A2 + B2 + B12 + B23 ≤ A3 + B3 + B13 + B23)
    (hs33 : A3 + B3 + B13 + B23 ≤ 3)
    (hr2s : A1 + A2 + A3 = 2) (hr12 : B12 + B13 + B23 ≤ 2)
    (hp1 : A2 + A3 + B23 ≤ 3) (hp2 : A1 + A3 + B13 ≤ 3) (hp3 : A1 + A2 + B12 ≤ 3) :
    m3_good_any A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 = true := by
  simp only [m3_good_any, Bool.or_eq_true]
  by_cases h1 : 3 ≤ A3 + B13 + B3
  · by_cases h2 : 3 ≤ B3
    · left; left; apply m3_good_first_of
      · by_cases ht : A2 + A3 + B23 ≤ 2; exact Or.inl ht; exact Or.inr ⟨by omega, by omega⟩
      · dsimp only [max_miss_m3]; split_ifs <;> omega
      · dsimp only [max_miss_m3]; split_ifs <;> omega
      · dsimp only [max_miss_m3]; split_ifs <;> omega
      · dsimp only [max_miss_m3]; split_ifs <;> omega
    · by_cases h3 : 3 ≤ A3 + B23 + B3
      · by_cases h4 : 1 ≤ A0
        · left; left; apply m3_good_first_of
          · by_cases ht : A2 + A3 + B23 ≤ 2; exact Or.inl ht; exact Or.inr ⟨by omega, by omega⟩
          · dsimp only [max_miss_m3]; split_ifs <;> omega
          · dsimp only [max_miss_m3]; split_ifs <;> omega
          · dsimp only [max_miss_m3]; split_ifs <;> omega
          · dsimp only [max_miss_m3]; split_ifs <;> omega
        · right; apply m3_good_first_of
          · by_cases ht : A1 + A2 + B12 ≤ 2; exact Or.inl ht; exact Or.inr ⟨by omega, by omega⟩
          · dsimp only [max_miss_m3]; split_ifs <;> omega
          · dsimp only [max_miss_m3]; split_ifs <;> omega
          · dsimp only [max_miss_m3]; split_ifs <;> omega
          · dsimp only [max_miss_m3]; split_ifs <;> omega
      · left; right; apply m3_good_first_of
        · by_cases ht : A1 + A3 + B13 ≤ 2; exact Or.inl ht; exact Or.inr ⟨by omega, by omega⟩
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
  · left; left; apply m3_good_first_of
    · by_cases ht : A2 + A3 + B23 ≤ 2; exact Or.inl ht; exact Or.inr ⟨by omega, by omega⟩
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega

private lemma inv3_hb3_ord (A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 : ℕ)
    (hsr : 2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 8)
    (hn : (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 6)
    (hs1 : A1 + B1 + B12 + B13 ≤ 3) (hs23 : A2 + B2 + B12 + B23 ≤ A3 + B3 + B13 + B23) (hs3 : A3 + B3 + B13 + B23 ≤ 3)
    (hr2s : A1 + A2 + A3 = 2) (hr12 : B12 + B13 + B23 ≤ 1) (hab : 1 ≤ A0 + B0 + (B12 + B13 + B23))
    (ha1 : A1 = 2) (hb23 : B23 = 0)
    (hcond : A1 + B1 + B12 + B13 = 2 ∨ (2 ≤ B0 ∧ B12 + B13 + B23 = 0 ∧ A2 + B2 + B12 + B23 ≤ 1 ∧ A3 + B3 + B13 + B23 ≤ 1)) :
    m3_good_any A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 = true := by
  simp only [m3_good_any, Bool.or_eq_true]
  rcases hcond with hs1_2 | ⟨hb0, hr12_0, hs2_1, hs3_1⟩
  · left; right; apply m3_good_first_of
    · by_cases ht : A1 + A3 + B13 ≤ 2; exact Or.inl ht; exact Or.inr ⟨by omega, by omega⟩
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
  · right; apply m3_good_first_of
    · left; omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega

private lemma inv3_hb4_ord (A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 : ℕ)
    (hsr : 2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 8)
    (hn : (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 6)
    (hs12 : A1 + B1 + B12 + B13 ≤ A2 + B2 + B12 + B23)
    (hs23 : A2 + B2 + B12 + B23 ≤ A3 + B3 + B13 + B23)
    (hs3 : A3 + B3 + B13 + B23 ≤ 2)
    (hr2s : A1 + A2 + A3 = 2) (hr12 : B12 + B13 + B23 = 0) (hb0 : 2 ≤ B0) :
    m3_good_any A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 = true := by
  simp only [m3_good_any, Bool.or_eq_true]
  left; left; apply m3_good_first_of
  · left; omega
  · dsimp only [max_miss_m3]; split_ifs <;> omega
  · dsimp only [max_miss_m3]; split_ifs <;> omega
  · dsimp only [max_miss_m3]; split_ifs <;> omega
  · dsimp only [max_miss_m3]; split_ifs <;> omega

private lemma inv3_hb5_ord (A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 : ℕ)
    (hsr : 2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 6)
    (hn : (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 6)
    (hs1 : A1 + B1 + B12 + B13 ≤ 4) (hs23 : A2 + B2 + B12 + B23 ≤ A3 + B3 + B13 + B23) (hs3 : A3 + B3 + B13 + B23 ≤ 4)
    (hr2s : A1 + A2 + A3 = 0) (hb12 : B12 ≤ 2) (hb13 : B13 ≤ 2) (hb23 : B23 = 0) :
    m3_good_any A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 = true := by
  simp only [m3_good_any, Bool.or_eq_true]
  by_cases h1 : 2 ≤ A3 + B13
  · left; right; apply m3_good_first_of
    · left; omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
  · by_cases h2 : 4 ≤ B1 + B2 + B12
    · by_cases h3 : 1 ≤ A0
      · left; right; apply m3_good_first_of
        · left; omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
      · left; left; apply m3_good_first_of
        · left; omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
    · by_cases h3 : 1 ≤ A0
      · left; right; apply m3_good_first_of
        · left; omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
      · right; apply m3_good_first_of
        · left; omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega
        · dsimp only [max_miss_m3]; split_ifs <;> omega

/-- Pure-`omega` theorem (zero `decide`): every `m = 3` 11-tuple satisfying `inv3_v6b`
    satisfies `m3_good_any`. -/
private lemma inv3_v6b_implies_good_any (a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 : ℕ)
    (h : inv3_v6b a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 = true) :
    m3_good_any a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 = true := by
  have hsort : ∀ (P : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop),
      (∀ A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23,
        A1 + B1 + B12 + B13 ≤ A2 + B2 + B12 + B23 →
        A2 + B2 + B12 + B23 ≤ A3 + B3 + B13 + B23 →
        P A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 →
        m3_good_any A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 = true) →
      (∀ A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23,
        P A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 → P A0 A2 A1 A3 B0 B2 B1 B3 B12 B23 B13) →
      (∀ A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23,
        P A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 → P A0 A1 A3 A2 B0 B1 B3 B2 B13 B12 B23) →
      P a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 →
      m3_good_any a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 = true := by
    intro P hord hp12 hp23 hP
    let s1 := a1 + b1 + b12 + b13
    let s2 := a2 + b2 + b12 + b23
    let s3 := a3 + b3 + b13 + b23
    by_cases h12 : s1 ≤ s2
    · by_cases h23 : s2 ≤ s3
      · exact hord _ _ _ _ _ _ _ _ _ _ _ h12 h23 hP
      · by_cases h13 : s1 ≤ s3
        · exact m3_good_any_perm23 _ _ _ _ _ _ _ _ _ _ _ (hord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (hp23 _ _ _ _ _ _ _ _ _ _ _ hP))
        · exact m3_good_any_perm23 _ _ _ _ _ _ _ _ _ _ _ (m3_good_any_perm12 _ _ _ _ _ _ _ _ _ _ _
            (hord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (hp12 _ _ _ _ _ _ _ _ _ _ _ (hp23 _ _ _ _ _ _ _ _ _ _ _ hP))))
    · by_cases h13 : s1 ≤ s3
      · exact m3_good_any_perm12 _ _ _ _ _ _ _ _ _ _ _ (hord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (hp12 _ _ _ _ _ _ _ _ _ _ _ hP))
      · by_cases h23 : s2 ≤ s3
        · exact m3_good_any_perm12 _ _ _ _ _ _ _ _ _ _ _ (m3_good_any_perm23 _ _ _ _ _ _ _ _ _ _ _
            (hord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (hp23 _ _ _ _ _ _ _ _ _ _ _ (hp12 _ _ _ _ _ _ _ _ _ _ _ hP))))
        · exact m3_good_any_perm23 _ _ _ _ _ _ _ _ _ _ _ (m3_good_any_perm12 _ _ _ _ _ _ _ _ _ _ _ (m3_good_any_perm23 _ _ _ _ _ _ _ _ _ _ _
            (hord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
              (hp23 _ _ _ _ _ _ _ _ _ _ _ (hp12 _ _ _ _ _ _ _ _ _ _ _ (hp23 _ _ _ _ _ _ _ _ _ _ _ hP))))))
  dsimp only [inv3_v6b] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨hsr, hn⟩, hs4⟩, hbr⟩ := h
  rcases hbr with (((hb1 | hb2) | hb3) | hb4) | hb5
  · refine hsort (fun A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 =>
        2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 9 ∧
        (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 6 ∧
        max (A1 + B1 + B12 + B13) (max (A2 + B2 + B12 + B23) (A3 + B3 + B13 + B23)) ≤ 4 ∧
        A1 + A2 + A3 ≤ 1 ∧ B12 + B13 + B23 ≤ 2 ∧
        ¬(2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 9 ∧ B12 + B13 + B23 = 2 ∧ 1 ≤ A1 + A2 + A3) ∧
        ¬(2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 9 ∧
          (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 5 ∧
          1 ≤ min (A1 + B1 + B12 + B13) (min (A2 + B2 + B12 + B23) (A3 + B3 + B13 + B23))))
      (fun _ _ _ _ _ _ _ _ _ _ _ h12 h23 hP => inv3_hb1_ord _ _ _ _ _ _ _ _ _ _ _ hP.1 hP.2.1 h12 h23 (by omega) hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2.1 (fun hc => hP.2.2.2.2.2.2 ⟨hc.1, hc.2.1, by omega⟩))
      (fun _ _ _ _ _ _ _ _ _ _ _ hP => ⟨by omega, by omega, by omega, by omega, by omega, fun hc => hP.2.2.2.2.2.1 ⟨by omega, by omega, by omega⟩, fun hc => hP.2.2.2.2.2.2 ⟨by omega, by omega, by omega⟩⟩)
      (fun _ _ _ _ _ _ _ _ _ _ _ hP => ⟨by omega, by omega, by omega, by omega, by omega, fun hc => hP.2.2.2.2.2.1 ⟨by omega, by omega, by omega⟩, fun hc => hP.2.2.2.2.2.2 ⟨by omega, by omega, by omega⟩⟩)
      ⟨hsr, hn, hs4, hb1.1.1.1, hb1.1.1.2,
        fun hc => by rcases hb1.1.2 with (h | h) | h <;> omega,
        fun hc => by rcases hb1.2 with (h | h) | h <;> omega⟩
  · refine hsort (fun A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 =>
        2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 7 ∧
        (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 6 ∧
        max (A1 + B1 + B12 + B13) (max (A2 + B2 + B12 + B23) (A3 + B3 + B13 + B23)) ≤ 3 ∧
        A1 + A2 + A3 = 2 ∧ B12 + B13 + B23 ≤ 2 ∧
        A2 + A3 + B23 ≤ 3 ∧ A1 + A3 + B13 ≤ 3 ∧ A1 + A2 + B12 ≤ 3)
      (fun _ _ _ _ _ _ _ _ _ _ _ h12 h23 hP => inv3_hb2_ord _ _ _ _ _ _ _ _ _ _ _ hP.1 hP.2.1 h12 h23 (by omega) hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2)
      (fun _ _ _ _ _ _ _ _ _ _ _ hP => ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
      (fun _ _ _ _ _ _ _ _ _ _ _ hP => ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
      ⟨hb2.1.1.1.1.1.2, hn, hb2.1.1.1.1.2, hb2.1.1.1.1.1.1, hb2.1.1.1.2, hb2.1.1.2, hb2.1.2, hb2.2⟩
  · rcases hb3 with ⟨⟨⟨⟨⟨hr2s, hsr8⟩, hr12⟩, hs3⟩, hab⟩, (hc1 | hc2) | hc3⟩
    · by_cases h23 : a2 + b2 + b12 + b23 ≤ a3 + b3 + b13 + b23
      · exact inv3_hb3_ord _ _ _ _ _ _ _ _ _ _ _ hsr8 hn (by omega) h23 (by omega) hr2s hr12 hab hc1.1.1 hc1.1.2 (by rcases hc1.2 with h | ⟨⟨hA, hB⟩, hC⟩; exact Or.inl h; exact Or.inr ⟨hA, hB, by omega, by omega⟩)
      · exact m3_good_any_perm23 _ _ _ _ _ _ _ _ _ _ _
          (inv3_hb3_ord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc1.1.1 hc1.1.2 (by rcases hc1.2 with h | ⟨⟨hA, hB⟩, hC⟩; exact Or.inl (by omega); exact Or.inr ⟨hA, by omega, by omega, by omega⟩))
    · apply m3_good_any_perm12
      by_cases h23 : a1 + b1 + b12 + b13 ≤ a3 + b3 + b23 + b13
      · exact inv3_hb3_ord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) h23 (by omega) (by omega) (by omega) (by omega) hc2.1.1 hc2.1.2 (by rcases hc2.2 with h | ⟨⟨hA, hB⟩, hC⟩; exact Or.inl (by omega); exact Or.inr ⟨hA, by omega, by omega, by omega⟩)
      · exact m3_good_any_perm23 _ _ _ _ _ _ _ _ _ _ _
          (inv3_hb3_ord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc2.1.1 hc2.1.2 (by rcases hc2.2 with h | ⟨⟨hA, hB⟩, hC⟩; exact Or.inl (by omega); exact Or.inr ⟨hA, by omega, by omega, by omega⟩))
    · apply m3_good_any_perm23; apply m3_good_any_perm12
      by_cases h23 : a1 + b1 + b13 + b12 ≤ a2 + b2 + b23 + b12
      · exact inv3_hb3_ord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) h23 (by omega) (by omega) (by omega) (by omega) hc3.1.1 hc3.1.2 (by rcases hc3.2 with h | ⟨⟨hA, hB⟩, hC⟩; exact Or.inl (by omega); exact Or.inr ⟨hA, by omega, by omega, by omega⟩)
      · exact m3_good_any_perm23 _ _ _ _ _ _ _ _ _ _ _
          (inv3_hb3_ord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc3.1.1 hc3.1.2 (by rcases hc3.2 with h | ⟨⟨hA, hB⟩, hC⟩; exact Or.inl (by omega); exact Or.inr ⟨hA, by omega, by omega, by omega⟩))
  · refine hsort (fun A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 =>
        2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 8 ∧
        (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) ≤ 6 ∧
        max (A1 + B1 + B12 + B13) (max (A2 + B2 + B12 + B23) (A3 + B3 + B13 + B23)) ≤ 2 ∧
        A1 + A2 + A3 = 2 ∧ B12 + B13 + B23 = 0 ∧ 2 ≤ B0)
      (fun _ _ _ _ _ _ _ _ _ _ _ h12 h23 hP => inv3_hb4_ord _ _ _ _ _ _ _ _ _ _ _ hP.1 hP.2.1 h12 h23 (by omega) hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2)
      (fun _ _ _ _ _ _ _ _ _ _ _ hP => ⟨by omega, by omega, by omega, by omega, by omega, hP.2.2.2.2.2⟩)
      (fun _ _ _ _ _ _ _ _ _ _ _ hP => ⟨by omega, by omega, by omega, by omega, by omega, hP.2.2.2.2.2⟩)
      ⟨hb4.1.1.1.2, hn, hb4.1.2, hb4.1.1.1.1, hb4.1.1.2, hb4.2⟩
  · rcases hb5 with ⟨⟨⟨hr2s, hsr6⟩, hmax2⟩, hmin0⟩
    have hzero : b23 = 0 ∨ b13 = 0 ∨ b12 = 0 := by omega
    rcases hzero with hz | hz | hz
    · by_cases h23 : a2 + b2 + b12 + b23 ≤ a3 + b3 + b13 + b23
      · exact inv3_hb5_ord _ _ _ _ _ _ _ _ _ _ _ hsr6 hn (by omega) h23 (by omega) hr2s (by omega) (by omega) hz
      · exact m3_good_any_perm23 _ _ _ _ _ _ _ _ _ _ _
          (inv3_hb5_ord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hz)
    · apply m3_good_any_perm12
      by_cases h23 : a1 + b1 + b12 + b13 ≤ a3 + b3 + b23 + b13
      · exact inv3_hb5_ord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) h23 (by omega) (by omega) (by omega) (by omega) hz
      · exact m3_good_any_perm23 _ _ _ _ _ _ _ _ _ _ _
          (inv3_hb5_ord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hz)
    · apply m3_good_any_perm23; apply m3_good_any_perm12
      by_cases h23 : a1 + b1 + b13 + b12 ≤ a2 + b2 + b23 + b12
      · exact inv3_hb5_ord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) h23 (by omega) (by omega) (by omega) (by omega) hz
      · exact m3_good_any_perm23 _ _ _ _ _ _ _ _ _ _ _
          (inv3_hb5_ord _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hz)

/-- Direct proof that sound `br0` (`sr ≤ 10, n ≤ 6, sr ≤ n + 4, max_s ≤ 4, r2s ≤ 1, r12 + r2s ≤ 2, min(s1,s2,s3) = 0`)
    satisfies `m3_good_any`. -/
private lemma br0_implies_good_any (a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 : ℕ)
    (hsr : 2 * (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23) ≤ 10)
    (hn : (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23) ≤ 6)
    (hsr_n : 2 * (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23) ≤
      (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23) + 4)
    (hmax4 : max (a1 + b1 + b12 + b13) (max (a2 + b2 + b12 + b23) (a3 + b3 + b13 + b23)) ≤ 4)
    (hr2s : a1 + a2 + a3 ≤ 1)
    (hsum2 : (b12 + b13 + b23) + (a1 + a2 + a3) ≤ 2)
    (hzero : a1 + b1 + b12 + b13 = 0 ∨ a2 + b2 + b12 + b23 = 0 ∨ a3 + b3 + b13 + b23 = 0) :
    m3_good_any a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 = true := by
  by_cases h9 : 2 * (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23) ≤ 9
  · apply inv3_v6b_implies_good_any
    dsimp only [inv3_v6b]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne]
    refine ⟨⟨⟨h9, hn⟩, hmax4⟩, Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨hr2s, by omega⟩, ?_⟩, ?_⟩)))⟩
    · by_cases hr12_2 : b12 + b13 + b23 = 2
      · exact Or.inr (by omega)
      · exact Or.inl (Or.inr hr12_2)
    · exact Or.inr (by rcases hzero with h | h | h <;> omega)
  · have hpick10 : ∀ (A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 : ℕ),
        2 * (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 10 →
        (A0 + A1 + A2 + A3) + (B0 + B1 + B2 + B3 + B12 + B13 + B23) = 6 →
        A1 + A2 + A3 ≤ 1 → (B12 + B13 + B23) + (A1 + A2 + A3) ≤ 2 →
        A1 + B1 + B12 + B13 = 0 →
        m3_good_first A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 = true := by
      intro A0 A1 A2 A3 B0 B1 B2 B3 B12 B13 B23 h10 h6 hr2' h2' hs1
      apply m3_good_first_of
      · left; omega
      · dsimp only [max_miss_m3]; split_ifs <;> omega
      · dsimp only [max_miss_m3]; split_ifs <;> omega
      · dsimp only [max_miss_m3]; split_ifs <;> omega
      · dsimp only [max_miss_m3]; split_ifs <;> omega
    simp only [m3_good_any, Bool.or_eq_true]
    rcases hzero with hz1 | hz2 | hz3
    · exact Or.inl (Or.inl (hpick10 a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 (by omega) (by omega) hr2s hsum2 hz1))
    · exact Or.inl (Or.inr (hpick10 a0 a2 a1 a3 b0 b2 b1 b3 b12 b23 b13 (by omega) (by omega) (by omega) (by omega) (by omega)))
    · exact Or.inr (hpick10 a0 a3 a1 a2 b0 b3 b1 b2 b13 b23 b12 (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Direct proof that `br6` (`sr ≤ 7, n ≤ 7`, all `rem = 1`, and some color `k` has
    `s_k ≤ 1, b_ij ≤ 2, b_i + b_ik ≤ 2, b_j + b_jk ≤ 2`) satisfies `m3_good_any`. -/
private lemma br6_implies_good_any (b0 b1 b2 b3 b12 b13 b23 : ℕ)
    (hn : b0 + b1 + b2 + b3 + b12 + b13 + b23 ≤ 7)
    (hcase : (b1 + b12 + b13 ≤ 1 ∧ b23 ≤ 2 ∧ b2 + b12 ≤ 2 ∧ b3 + b13 ≤ 2) ∨
      (b2 + b12 + b23 ≤ 1 ∧ b13 ≤ 2 ∧ b1 + b12 ≤ 2 ∧ b3 + b23 ≤ 2) ∨
      (b3 + b13 + b23 ≤ 1 ∧ b12 ≤ 2 ∧ b1 + b13 ≤ 2 ∧ b2 + b23 ≤ 2)) :
    m3_good_any 0 0 0 0 b0 b1 b2 b3 b12 b13 b23 = true := by
  have hpick : ∀ (B0 B1 B2 B3 B12 B13 B23 : ℕ),
      B0 + B1 + B2 + B3 + B12 + B13 + B23 ≤ 7 →
      B1 + B12 + B13 ≤ 1 → B23 ≤ 2 → B2 + B12 ≤ 2 → B3 + B13 ≤ 2 →
      m3_good_first 0 0 0 0 B0 B1 B2 B3 B12 B13 B23 = true := by
    intro B0 B1 B2 B3 B12 B13 B23 hn' h1 h23 h2 h3
    apply m3_good_first_of
    · left; omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
    · dsimp only [max_miss_m3]; split_ifs <;> omega
  simp only [m3_good_any, Bool.or_eq_true]
  rcases hcase with ⟨h1, h23, h2, h3⟩ | ⟨h2, h13, h1, h3⟩ | ⟨h3, h12, h1, h2⟩
  · exact Or.inl (Or.inl (hpick b0 b1 b2 b3 b12 b13 b23 hn h1 h23 h2 h3))
  · exact Or.inl (Or.inr (hpick b0 b2 b1 b3 b12 b23 b13 (by omega) (by omega) h13 (by omega) (by omega)))
  · exact Or.inr (hpick b0 b3 b1 b2 b13 b23 b12 (by omega) (by omega) h12 (by omega) (by omega))

namespace Star5K6Ctx

set_option maxHeartbeats 800000 in
/-- Close an `m = 3` state on distinct small colors `(c1, c2, c3)` whenever
    `m3_good_first` holds for ordering `(c1, c2, c3)`. -/
private lemma T2_step_m3_of_first (ctx : Star5K6Ctx)
    {tight2 : Finset (Fin 13)} (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (c1 c2 c3 : Fin 5) (_h12 : c1 ≠ c2) (_h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (hSc1 : (ctx.S c1.castSucc).card = 6) (hSc2 : (ctx.S c2.castSucc).card = 6)
    (hSc3 : (ctx.S c3.castSucc).card = 6)
    (Used : Finset (Finset (Fin 13)))
    (rem : Fin 13 → ℕ)
    (hrem_eq : ∀ v ∈ ctx.Act, 1 ≤ rem v →
      rem v + (Used.filter fun e => v ∈ e).card = ctx.need0 v)
    (hrem_le2 : ∀ v ∈ ctx.Act, rem v ≤ 2)
    (hrem_le_av : ∀ v ∈ ctx.Act,
      rem v ≤ (if v ∈ ctx.W c1.castSucc then 1 else 0) +
        (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0))
    (hno_all3 : ∀ v ∈ ctx.Act, 1 ≤ rem v → ¬ (v ∈ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc))
    (hgood :
      let ActP := ctx.Act.filter fun v => 1 ≤ rem v
      let a0 := (ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let a1 := (ActP.filter fun v => rem v = 2 ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let a2 := (ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let a3 := (ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc).card
      let b0 := (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let b1 := (ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let b2 := (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let b3 := (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc).card
      let b12 := (ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let b13 := (ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc).card
      let b23 := (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc).card
      m3_good_first a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 = true) :
    ∃ M1 ⊆ ctx.K c1.castSucc \ Used,
      ∃ M2 ⊆ ctx.K c2.castSucc \ (Used ∪ M1),
      ∃ M3 ⊆ ctx.K c3.castSucc \ (Used ∪ M1 ∪ M2),
      (∀ e₁ ∈ M1, ∀ e₂ ∈ M1, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ e₁ ∈ M2, ∀ e₂ ∈ M2, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ e₁ ∈ M3, ∀ e₂ ∈ M3, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ v ∈ ctx.Act, rem v ≤
        (if v ∈ M1.biUnion id then 1 else 0) +
        (if v ∈ M2.biUnion id then 1 else 0) +
        (if v ∈ M3.biUnion id then 1 else 0) := by
  let ActP := ctx.Act.filter fun v => 1 ≤ rem v
  let A0 := ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc
  let A1 := ActP.filter fun v => rem v = 2 ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc
  let A2 := ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc
  let A3 := ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc
  let B0 := ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc
  let B1 := ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc
  let B2 := ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc
  let B3 := ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc
  let B12 := ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc
  let B13 := ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc
  let B23 := ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc
  have hgood' : m3_good_first A0.card A1.card A2.card A3.card B0.card B1.card B2.card B3.card B12.card B13.card B23.card = true := hgood
  clear hgood
  have hW_iff : ∀ (c : Fin 5) (v : Fin 13), v ∈ ctx.W c.castSucc ↔ v ∉ ctx.S c.castSucc := fun c v => by
    simp [Star5K6Ctx.W]
  have hno_r2_2S : ∀ v ∈ ActP, rem v = 2 →
      ¬ ((v ∈ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc) ∨
         (v ∈ ctx.S c1.castSucc ∧ v ∈ ctx.S c3.castSucc) ∨
         (v ∈ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc)) := fun v hv hr2 h => by
    have hav := hrem_le_av v (mem_filter.mp hv).1
    simp only [hW_iff] at hav
    rcases h with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · simp [h1, h2] at hav; split_ifs at hav <;> omega
    · simp [h1, h3] at hav; split_ifs at hav <;> omega
    · simp [h2, h3] at hav; split_ifs at hav <;> omega
  -- Helper for partitioning cardinalities & sums over ActP
  have hpart_1 : ∀ v ∈ ActP, (1 : ℕ) =
      (if v ∈ A0 then 1 else 0) + (if v ∈ A1 then 1 else 0) + (if v ∈ A2 then 1 else 0) + (if v ∈ A3 then 1 else 0) +
      (if v ∈ B0 then 1 else 0) + (if v ∈ B1 then 1 else 0) + (if v ∈ B2 then 1 else 0) + (if v ∈ B3 then 1 else 0) +
      (if v ∈ B12 then 1 else 0) + (if v ∈ B13 then 1 else 0) + (if v ∈ B23 then 1 else 0) := fun v hv => by
    have hvA := (mem_filter.mp hv).1; have hr1 := (mem_filter.mp hv).2; have hr2 := hrem_le2 v hvA
    have hna3 := hno_all3 v hvA hr1
    simp only [A0, A1, A2, A3, B0, B1, B2, B3, B12, B13, B23, mem_filter]
    by_cases h1 : v ∈ ctx.S c1.castSucc <;> by_cases h2 : v ∈ ctx.S c2.castSucc <;>
      by_cases h3 : v ∈ ctx.S c3.castSucc <;> interval_cases hrv : rem v
    all_goals try (exfalso; exact hna3 ⟨h1, h2, h3⟩)
    all_goals try (exfalso; exact hno_r2_2S v hv hrv (Or.inl ⟨h1, h2⟩))
    all_goals try (exfalso; exact hno_r2_2S v hv hrv (Or.inr (Or.inl ⟨h1, h3⟩)))
    all_goals try (exfalso; exact hno_r2_2S v hv hrv (Or.inr (Or.inr ⟨h2, h3⟩)))
    all_goals simp [hv, h1, h2, h3]
  have hActP_card : ActP.card = (A0.card + A1.card + A2.card + A3.card) +
      (B0.card + B1.card + B2.card + B3.card + B12.card + B13.card + B23.card) := by
    calc ActP.card = ∑ _v ∈ ActP, 1 := by simp
      _ = ∑ v ∈ ActP, _ := sum_congr rfl hpart_1
      _ = _ := by
        simp only [sum_add_distrib, ← card_filter, filter_mem_eq_inter]
        repeat rw [inter_eq_right.mpr (filter_subset _ _)]
        ring
  have hActP_sum : ∑ v ∈ ActP, rem v = 2 * (A0.card + A1.card + A2.card + A3.card) +
      (B0.card + B1.card + B2.card + B3.card + B12.card + B13.card + B23.card) := by
    have hpart_r : ∀ v ∈ ActP, rem v =
        2 * (if v ∈ A0 then 1 else 0) + 2 * (if v ∈ A1 then 1 else 0) + 2 * (if v ∈ A2 then 1 else 0) + 2 * (if v ∈ A3 then 1 else 0) +
        (if v ∈ B0 then 1 else 0) + (if v ∈ B1 then 1 else 0) + (if v ∈ B2 then 1 else 0) + (if v ∈ B3 then 1 else 0) +
        (if v ∈ B12 then 1 else 0) + (if v ∈ B13 then 1 else 0) + (if v ∈ B23 then 1 else 0) := fun v hv => by
      have hvA := (mem_filter.mp hv).1; have hr1 := (mem_filter.mp hv).2; have hr2 := hrem_le2 v hvA
      have hna3 := hno_all3 v hvA hr1
      simp only [A0, A1, A2, A3, B0, B1, B2, B3, B12, B13, B23, mem_filter]
      by_cases h1 : v ∈ ctx.S c1.castSucc <;> by_cases h2 : v ∈ ctx.S c2.castSucc <;>
        by_cases h3 : v ∈ ctx.S c3.castSucc <;> interval_cases hrv : rem v
      all_goals try (exfalso; exact hna3 ⟨h1, h2, h3⟩)
      all_goals try (exfalso; exact hno_r2_2S v hv hrv (Or.inl ⟨h1, h2⟩))
      all_goals try (exfalso; exact hno_r2_2S v hv hrv (Or.inr (Or.inl ⟨h1, h3⟩)))
      all_goals try (exfalso; exact hno_r2_2S v hv hrv (Or.inr (Or.inr ⟨h2, h3⟩)))
      all_goals simp [hv, h1, h2, h3]
    calc ∑ v ∈ ActP, rem v = ∑ v ∈ ActP, _ := sum_congr rfl hpart_r
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, ← card_filter, filter_mem_eq_inter]
        repeat rw [inter_eq_right.mpr (filter_subset _ _)]
        ring
  -- Setup `T2_small_step` on `c1`
  have hW1_7 : (ctx.W c1.castSucc).card = 7 := by
    rw [Star5K6Ctx.W, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSc1]
  let av3 : Fin 13 → ℕ := fun v =>
    (if v ∈ ctx.W c1.castSucc then 1 else 0) + (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0)
  let U := ActP ∩ ctx.W c1.castSucc
  have hdeg1 : ∀ x ∈ U, rem x + 1 ≤ ((ctx.K c1.castSucc \ Used).filter fun e => x ∈ e).card := fun x hx => by
    have hvA := (mem_filter.mp (mem_inter.mp hx).1).1
    have hv1 := (mem_filter.mp (mem_inter.mp hx).1).2
    have hvW := (mem_inter.mp hx).2
    have hK := ctx.deg_K_small_ge_need0_add_one hOA c1 (le_of_eq hSc1) x hvA (mem_sdiff.mp hvW).2 (by have := hrem_eq x hvA hv1; omega)
    have hsp : ((ctx.K c1.castSucc).filter fun e => x ∈ e) ⊆
        ((ctx.K c1.castSucc \ Used).filter fun e => x ∈ e) ∪ (Used.filter fun e => x ∈ e) := fun e he => by
      by_cases hu : e ∈ Used
      · exact mem_union_right _ (mem_filter.mpr ⟨hu, (mem_filter.mp he).2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1, hu⟩, (mem_filter.mp he).2⟩)
    have hc := (card_le_card hsp).trans (card_union_le _ _)
    have heq := hrem_eq x hvA hv1; omega
  -- Identify the tiers of `T2_small_step` on `U`!
  let T0 := U.filter fun x => rem x = av3 x
  let U3 := U.filter fun x => 3 ≤ rem x
  let T1_1 := U.filter fun x => rem x = 1 ∧ av3 x = 2
  let U1 := U.filter fun x => rem x = 1
  let tier0b := T0 ∪ U3
  let tier1 := tier0b ∪ T1_1
  let tier2 := tier1 ∪ U1
  have hU3_em : U3 = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
    have := hrem_le2 x (mem_filter.mp (mem_inter.mp (mem_filter.mp hx).1).1).1
    have := (mem_filter.mp hx).2; omega
  have hT0_eq : T0 = A2 ∪ A3 ∪ B23 := by
    ext v; simp only [T0, U, A2, A3, B23, av3, mem_filter, mem_inter, mem_union, hW_iff]
    constructor
    · rintro ⟨⟨hvP, h1⟩, heq⟩
      have hvA := (mem_filter.mp hvP).1; have hr1 := (mem_filter.mp hvP).2; have hr2 := hrem_le2 v hvA
      by_cases h2 : v ∈ ctx.S c2.castSucc <;> by_cases h3 : v ∈ ctx.S c3.castSucc <;>
        interval_cases hrv : rem v <;> simp [h1, h2, h3] at heq <;> simp [hvP, h1, h2, h3]
    · rintro ((⟨hvP, hr, h1, h2, h3⟩ | ⟨hvP, hr, h1, h2, h3⟩) | ⟨hvP, hr, h1, h2, h3⟩) <;>
        simp [hvP, hr, h1, h2, h3]
  have hT1_1_eq : T1_1 = B2 ∪ B3 := by
    ext v; simp only [T1_1, U, B2, B3, av3, mem_filter, mem_inter, mem_union, hW_iff]
    constructor
    · rintro ⟨⟨hvP, h1⟩, hr, hav⟩
      by_cases h2 : v ∈ ctx.S c2.castSucc <;> by_cases h3 : v ∈ ctx.S c3.castSucc <;>
        simp [h1, h2, h3] at hav <;> simp [hvP, hr, h1, h2, h3]
    · rintro (⟨hvP, hr, h1, h2, h3⟩ | ⟨hvP, hr, h1, h2, h3⟩) <;> simp [hvP, hr, h1, h2, h3]
  have hU1_eq : U1 = B23 ∪ B2 ∪ B3 ∪ B0 := by
    ext v; simp only [U1, U, B23, B2, B3, B0, mem_filter, mem_inter, mem_union, hW_iff]
    constructor
    · rintro ⟨⟨hvP, h1⟩, hr⟩
      by_cases h2 : v ∈ ctx.S c2.castSucc <;> by_cases h3 : v ∈ ctx.S c3.castSucc
      · exact Or.inl (Or.inl (Or.inl ⟨hvP, hr, h1, h2, h3⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hvP, hr, h1, h2, h3⟩))
      · exact Or.inl (Or.inr ⟨hvP, hr, h1, h2, h3⟩)
      · exact Or.inr ⟨hvP, hr, h1, h2, h3⟩
    · rintro (((⟨hvP, hr, h1, _, _⟩ | ⟨hvP, hr, h1, _, _⟩) | ⟨hvP, hr, h1, _, _⟩) | ⟨hvP, hr, h1, _, _⟩) <;>
        exact ⟨⟨hvP, h1⟩, hr⟩
  have hU_eq : U = A2 ∪ A3 ∪ B23 ∪ B2 ∪ B3 ∪ B0 ∪ A0 := by
    ext v; simp only [U, A2, A3, B23, B2, B3, B0, A0, mem_filter, mem_inter, mem_union, hW_iff]
    constructor
    · rintro ⟨hvP, h1⟩
      have hvA := (mem_filter.mp hvP).1; have hr1 := (mem_filter.mp hvP).2; have hr2 := hrem_le2 v hvA
      by_cases h2 : v ∈ ctx.S c2.castSucc <;> by_cases h3 : v ∈ ctx.S c3.castSucc <;>
        interval_cases hrv : rem v
      all_goals try (exfalso; exact hno_r2_2S v hvP hrv (Or.inr (Or.inr ⟨h2, h3⟩)))
      all_goals simp [hvP, h1, h2, h3]
    · rintro ((((((⟨hvP, _, h1, _, _⟩ | ⟨hvP, _, h1, _, _⟩) | ⟨hvP, _, h1, _, _⟩) | ⟨hvP, _, h1, _, _⟩) |
        ⟨hvP, _, h1, _, _⟩) | ⟨hvP, _, h1, _, _⟩) | ⟨hvP, _, h1, _, _⟩) <;> exact ⟨hvP, h1⟩
  -- Pairwise disjointness among A0, A2, A3, B0, B2, B3, B23
  have hdj_T0 : Disjoint A2 A3 ∧ Disjoint (A2 ∪ A3) B23 := by
    refine ⟨disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h1).2.2.2.1,
      disjoint_left.mpr fun x h1 h2 => ?_⟩
    have hr1 := (mem_filter.mp h2).2.1
    rcases mem_union.mp h1 with h | h <;> have := (mem_filter.mp h).2.1 <;> omega
  have hT0_card : T0.card = A2.card + A3.card + B23.card := by
    rw [hT0_eq, card_union_of_disjoint hdj_T0.2, card_union_of_disjoint hdj_T0.1]
  have hT0_cov : T0.card ≤ 2 ∨ (T0.card = 3 ∧ ∃ x ∈ T0, 2 ≤ rem x) ∨
      (T0.card = 4 ∧ (∃ x ∈ T0, 3 ≤ rem x) ∧ 2 ≤ (T0.filter fun x => 2 ≤ rem x).card) := by
    have hT0_ok : A2.card + A3.card + B23.card ≤ 2 ∨ (A2.card + A3.card + B23.card = 3 ∧ 1 ≤ A2.card + A3.card) := by
      dsimp only [m3_good_first] at hgood'
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hgood'
      exact hgood'.1.1.1.1
    rcases hT0_ok with h2 | ⟨h3, hr2⟩
    · exact Or.inl (by omega)
    · right; left; refine ⟨by omega, ?_⟩
      have hpos : 0 < (A2 ∪ A3).card := by rw [card_union_of_disjoint hdj_T0.1]; omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      refine ⟨x, hT0_eq ▸ mem_union_left _ hx, ?_⟩
      rcases mem_union.mp hx with h | h <;> have := (mem_filter.mp h).2.1 <;> omega
  obtain ⟨M1, hM1E, hM1m, hM1_T0, hM1_tiers⟩ :=
    T2_small_step (ctx.W c1.castSucc) hW1_7 (ctx.K c1.castSucc \ Used)
      (fun e he => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2)
      (fun e he x hxe => mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp he).1).2 hxe hS⟩)
      rem av3 U inter_subset_right
      (fun x hx => (mem_filter.mp (mem_inter.mp hx).1).2)
      (fun x hx => hrem_le_av x (mem_filter.mp (mem_inter.mp hx).1).1)
      hdeg1 hT0_cov
  -- Compute exact cardinalities of `tier1`, `tier2`, `U` and their `r2` / `r1` filters
  have ht1_eq : tier1 = A2 ∪ A3 ∪ B23 ∪ B2 ∪ B3 := by
    change T0 ∪ U3 ∪ T1_1 = _; rw [hU3_em, union_empty, hT0_eq, hT1_1_eq, ← union_assoc]
  have ht2_eq : tier2 = A2 ∪ A3 ∪ B23 ∪ B2 ∪ B3 ∪ B0 := by
    change tier1 ∪ U1 = _; rw [ht1_eq, hU1_eq]; ext x; simp only [mem_union]
    exact ⟨fun h => by rcases h with ((((h | h) | h) | h) | h) | (((h | h) | h) | h) <;> simp [h],
           fun h => by rcases h with (((((h | h) | h) | h) | h) | h) <;> simp [h]⟩
  have hcard_union_disj : ∀ (X Y : Finset (Fin 13)), Disjoint X Y → (X ∪ Y).card = X.card + Y.card :=
    fun X Y h => card_union_of_disjoint h
  have hdj_B2 : Disjoint (A2 ∪ A3 ∪ B23) B2 := disjoint_left.mpr fun x h1 h2 => by
    have h2' := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h
    · rcases mem_union.mp h with ha | ha <;> have := (mem_filter.mp ha).2.1 <;> omega
    · exact h2'.2.2.2 (mem_filter.mp h).2.2.2.2
  have hdj_B3 : Disjoint (A2 ∪ A3 ∪ B23 ∪ B2) B3 := disjoint_left.mpr fun x h1 h2 => by
    have h2' := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h
    · rcases mem_union.mp h with ha | hb
      · rcases mem_union.mp ha with ha' | ha' <;> have := (mem_filter.mp ha').2.1 <;> omega
      · exact h2'.2.2.1 (mem_filter.mp hb).2.2.2.1
    · exact h2'.2.2.1 (mem_filter.mp h).2.2.2.1
  have hdj_B0 : Disjoint (A2 ∪ A3 ∪ B23 ∪ B2 ∪ B3) B0 := disjoint_left.mpr fun x h1 h2 => by
    have h2' := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h
    · rcases mem_union.mp h with h' | h'
      · rcases mem_union.mp h' with h'' | h''
        · rcases mem_union.mp h'' with ha | ha <;> have := (mem_filter.mp ha).2.1 <;> omega
        · exact h2'.2.2.1 (mem_filter.mp h'').2.2.2.1
      · exact h2'.2.2.1 (mem_filter.mp h').2.2.2.1
    · exact h2'.2.2.2 (mem_filter.mp h).2.2.2.2
  have hdj_A0 : Disjoint (A2 ∪ A3 ∪ B23 ∪ B2 ∪ B3 ∪ B0) A0 := disjoint_left.mpr fun x h1 h2 => by
    have h2' := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h
    · rcases mem_union.mp h with h' | h'
      · rcases mem_union.mp h' with h'' | h''
        · rcases mem_union.mp h'' with h''' | h'''
          · rcases mem_union.mp h''' with ha | ha
            · exact h2'.2.2.1 (mem_filter.mp ha).2.2.2.1
            · exact h2'.2.2.2 (mem_filter.mp ha).2.2.2.2
          · have := (mem_filter.mp h''').2.1; omega
        · have := (mem_filter.mp h'').2.1; omega
      · have := (mem_filter.mp h').2.1; omega
    · have := (mem_filter.mp h).2.1; omega
  have ht1_card : tier1.card = A2.card + A3.card + B23.card + B2.card + B3.card := by
    rw [ht1_eq, card_union_of_disjoint hdj_B3, card_union_of_disjoint hdj_B2,
        card_union_of_disjoint hdj_T0.2, card_union_of_disjoint hdj_T0.1]
  have ht2_card : tier2.card = A2.card + A3.card + B23.card + B2.card + B3.card + B0.card := by
    rw [ht2_eq, card_union_of_disjoint hdj_B0, card_union_of_disjoint hdj_B3, card_union_of_disjoint hdj_B2,
        card_union_of_disjoint hdj_T0.2, card_union_of_disjoint hdj_T0.1]
  have hU_card : U.card = A2.card + A3.card + B23.card + B2.card + B3.card + B0.card + A0.card := by
    rw [hU_eq, card_union_of_disjoint hdj_A0, card_union_of_disjoint hdj_B0, card_union_of_disjoint hdj_B3,
        card_union_of_disjoint hdj_B2, card_union_of_disjoint hdj_T0.2, card_union_of_disjoint hdj_T0.1]
  -- Exact r2/r1 filter cardinalities for tier1, tier2, U
  have hU_r2_eq : U.filter (fun x => 2 ≤ rem x) = A2 ∪ A3 ∪ A0 := by
    ext x; rw [hU_eq]; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h, hr2⟩
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · have := (mem_filter.mp h).2.1; omega
      · have := (mem_filter.mp h).2.1; omega
      · have := (mem_filter.mp h).2.1; omega
      · have := (mem_filter.mp h).2.1; omega
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))), by have := (mem_filter.mp h).2.1; omega⟩
      · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))), by have := (mem_filter.mp h).2.1; omega⟩
      · exact ⟨Or.inr h, by have := (mem_filter.mp h).2.1; omega⟩
  have hU_r2_card : (U.filter fun x => 2 ≤ rem x).card = A2.card + A3.card + A0.card := by
    rw [hU_r2_eq, card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hdj_A0
          (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h1)))) h2),
        card_union_of_disjoint hdj_T0.1]
  have ht1_r2_card : (tier1.filter fun x => 2 ≤ rem x).card = A2.card + A3.card := by
    have hEq : tier1.filter (fun x => 2 ≤ rem x) = A2 ∪ A3 := by
      ext x; rw [ht1_eq]; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨((((h | h) | h) | h) | h), hr2⟩
        · exact Or.inl h
        · exact Or.inr h
        · have := (mem_filter.mp h).2.1; omega
        · have := (mem_filter.mp h).2.1; omega
        · have := (mem_filter.mp h).2.1; omega
      · rintro (h | h)
        · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl h))), by have := (mem_filter.mp h).2.1; omega⟩
        · exact ⟨Or.inl (Or.inl (Or.inl (Or.inr h))), by have := (mem_filter.mp h).2.1; omega⟩
    rw [hEq, card_union_of_disjoint hdj_T0.1]
  have ht1_r1_card : (tier1.filter fun x => rem x = 1).card = B23.card + B2.card + B3.card := by
    have hEq : tier1.filter (fun x => rem x = 1) = B23 ∪ B2 ∪ B3 := by
      ext x; rw [ht1_eq]; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨((((h | h) | h) | h) | h), hr1⟩
        · have := (mem_filter.mp h).2.1; omega
        · have := (mem_filter.mp h).2.1; omega
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((h | h) | h)
        · exact ⟨Or.inl (Or.inl (Or.inr h)), (mem_filter.mp h).2.1⟩
        · exact ⟨Or.inl (Or.inr h), (mem_filter.mp h).2.1⟩
        · exact ⟨Or.inr h, (mem_filter.mp h).2.1⟩
    have hdj1 : Disjoint B23 B2 := disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hdj_B2 (mem_union_right _ h1) h2
    have hdj2 : Disjoint (B23 ∪ B2) B3 := disjoint_left.mpr fun x h1 h2 =>
      disjoint_left.mp hdj_B3 (by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h) h2
    rw [hEq, card_union_of_disjoint hdj2, card_union_of_disjoint hdj1]
  have ht2_r2_card : (tier2.filter fun x => 2 ≤ rem x).card = A2.card + A3.card := by
    have hEq : tier2.filter (fun x => 2 ≤ rem x) = A2 ∪ A3 := by
      ext x; rw [ht2_eq]; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(((((h | h) | h) | h) | h) | h), hr2⟩
        · exact Or.inl h
        · exact Or.inr h
        · have := (mem_filter.mp h).2.1; omega
        · have := (mem_filter.mp h).2.1; omega
        · have := (mem_filter.mp h).2.1; omega
        · have := (mem_filter.mp h).2.1; omega
      · rintro (h | h)
        · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))), by have := (mem_filter.mp h).2.1; omega⟩
        · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))), by have := (mem_filter.mp h).2.1; omega⟩
    rw [hEq, card_union_of_disjoint hdj_T0.1]
  have ht2_r1_card : (tier2.filter fun x => rem x = 1).card = B23.card + B2.card + B3.card + B0.card := by
    have hEq : tier2.filter (fun x => rem x = 1) = U1 := by
      ext x; rw [ht2_eq, hU1_eq]; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(((((h | h) | h) | h) | h) | h), hr1⟩
        · have := (mem_filter.mp h).2.1; omega
        · have := (mem_filter.mp h).2.1; omega
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro (((h | h) | h) | h)
        · exact ⟨Or.inl (Or.inl (Or.inl (Or.inr h))), (mem_filter.mp h).2.1⟩
        · exact ⟨Or.inl (Or.inl (Or.inr h)), (mem_filter.mp h).2.1⟩
        · exact ⟨Or.inl (Or.inr h), (mem_filter.mp h).2.1⟩
        · exact ⟨Or.inr h, (mem_filter.mp h).2.1⟩
    rw [hEq, hU1_eq]
    have hdj1 : Disjoint B23 B2 := disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hdj_B2 (mem_union_right _ h1) h2
    have hdj2 : Disjoint (B23 ∪ B2) B3 := disjoint_left.mpr fun x h1 h2 =>
      disjoint_left.mp hdj_B3 (by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h) h2
    have hdj3 : Disjoint (B23 ∪ B2 ∪ B3) B0 := disjoint_left.mpr fun x h1 h2 =>
      disjoint_left.mp hdj_B0 (by
        rcases mem_union.mp h1 with h | h
        · rcases mem_union.mp h with h' | h'
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h'))
          · exact mem_union_left _ (mem_union_right _ h')
        · exact mem_union_right _ h) h2
    rw [card_union_of_disjoint hdj3, card_union_of_disjoint hdj2, card_union_of_disjoint hdj1]
  have hU_r1_card : (U.filter fun x => rem x = 1).card = B23.card + B2.card + B3.card + B0.card := by
    have hEq : U.filter (fun x => rem x = 1) = tier2.filter (fun x => rem x = 1) := by
      ext x; rw [hU_eq, ht2_eq]; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(h | h), hr1⟩; exact ⟨h, hr1⟩; have := (mem_filter.mp h).2.1; omega
      · rintro ⟨h, hr1⟩; exact ⟨Or.inl h, hr1⟩
    rw [hEq, ht2_r1_card]
  -- Extract the 3 miss bounds from `T2_small_step`!
  have hb_t1 := hM1_tiers tier1 (mem_insert_of_mem (mem_insert_self _ _))
  have hb_t2 := hM1_tiers tier2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
  have hb_U  := hM1_tiers U (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
  have hm1_le : (tier1 \ M1.biUnion id).card ≤ max_miss_m3 (A2.card + A3.card + B23.card + B2.card + B3.card)
      (A2.card + A3.card) (B23.card + B2.card + B3.card) (A2.card + A3.card + A0.card) := by
    have h := card_sdiff_le_max_miss_m3 rem U tier1 (M1.biUnion id)
      (fun x hx => by
        rw [ht1_eq] at hx
        rcases mem_union.mp hx with h | h
        · rcases mem_union.mp h with h' | h'
          · rcases mem_union.mp h' with h'' | h''
            · rcases mem_union.mp h'' with ha | ha <;> exact (mem_filter.mp (mem_filter.mp ha).1).2
            · exact (mem_filter.mp (mem_filter.mp h'').1).2
          · exact (mem_filter.mp (mem_filter.mp h').1).2
        · exact (mem_filter.mp (mem_filter.mp h).1).2)
      hb_t1.1 (fun h2 => let r := hb_t1.2.2 h2; ⟨r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩)
    rw [ht1_card, ht1_r2_card, ht1_r1_card, hU_r2_card] at h; exact h
  have hm2_le : (tier2 \ M1.biUnion id).card ≤ max_miss_m3 (A2.card + A3.card + B23.card + B2.card + B3.card + B0.card)
      (A2.card + A3.card) (B23.card + B2.card + B3.card + B0.card) (A2.card + A3.card + A0.card) := by
    have h := card_sdiff_le_max_miss_m3 rem U tier2 (M1.biUnion id)
      (fun x hx => by
        have hxU : x ∈ U := by rw [hU_eq]; exact mem_union_left _ (ht2_eq ▸ hx)
        exact (mem_filter.mp (mem_inter.mp hxU).1).2)
      hb_t2.1 (fun h2 => let r := hb_t2.2.2 h2; ⟨r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩)
    rw [ht2_card, ht2_r2_card, ht2_r1_card, hU_r2_card] at h; exact h
  have hmU_le : (U \ M1.biUnion id).card ≤ max_miss_m3 (A2.card + A3.card + B23.card + B2.card + B3.card + B0.card + A0.card)
      (A2.card + A3.card + A0.card) (B23.card + B2.card + B3.card + B0.card) (A2.card + A3.card + A0.card) := by
    have h := card_sdiff_le_max_miss_m3 rem U U (M1.biUnion id)
      (fun x hx => (mem_filter.mp (mem_inter.mp hx).1).2)
      hb_U.1 (fun h2 => let r := hb_U.2.2 h2; ⟨r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩)
    rw [hU_card, hU_r2_card, hU_r1_card] at h; exact h
  -- Define `rem'` after `M1` and verify `Inv_2` for `ctx.T2_close_m2`!
  let rem' : Fin 13 → ℕ := fun v => rem v - (if v ∈ M1.biUnion id then 1 else 0)
  have hM1_disj_Used : Disjoint Used M1 := disjoint_left.mpr fun e hU hM => (mem_sdiff.mp (hM1E hM)).2 hU
  have hM1_deg_v : ∀ v, ((Used ∪ M1).filter fun e => v ∈ e).card =
      (Used.filter fun e => v ∈ e).card + (if v ∈ M1.biUnion id then 1 else 0) := fun v => by
    rw [filter_union, card_union_of_disjoint (disjoint_left.mpr fun e h1 h2 =>
      disjoint_left.mp hM1_disj_Used (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
    congr 1
    by_cases hvM : v ∈ M1.biUnion id
    · rw [if_pos hvM]
      obtain ⟨e0, he0M, hve0⟩ := mem_biUnion.mp hvM
      have hsing : M1.filter (fun e => v ∈ e) = {e0} := by
        ext e; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨heM, hve⟩ => by by_contra hne; exact disjoint_left.mp (hM1m e heM e0 he0M hne) hve hve0,
               fun h => h ▸ ⟨he0M, hve0⟩⟩
      rw [hsing, card_singleton]
    · rw [if_neg hvM, card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr fun e he => hvM (mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
  have hrem'_eq : ∀ v ∈ ctx.Act, 1 ≤ rem' v →
      rem' v + ((Used ∪ M1).filter fun e => v ∈ e).card = ctx.need0 v := fun v hvA hr1' => by
    have hr1 : 1 ≤ rem v := by
      dsimp only [rem'] at hr1'
      by_cases hvM : v ∈ M1.biUnion id
      · rw [if_pos hvM] at hr1'; exact Nat.le_trans hr1' (Nat.sub_le _ _)
      · rw [if_neg hvM, Nat.sub_zero] at hr1'; exact hr1'
    have h0 := hrem_eq v hvA hr1; rw [hM1_deg_v v]; dsimp only [rem'] at hr1' ⊢
    by_cases hvM : v ∈ M1.biUnion id
    · rw [if_pos hvM] at hr1' ⊢
      have hsub : rem v - 1 + 1 = rem v := Nat.sub_add_cancel hr1
      linarith
    · rw [if_neg hvM, Nat.sub_zero, add_zero]; exact h0
  have hrem'_le_av : ∀ v ∈ ctx.Act,
      rem' v ≤ (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0) := fun v hvA => by
    have h0 := hrem_le_av v hvA; dsimp only [rem']
    by_cases hvM : v ∈ M1.biUnion id
    · rw [if_pos hvM]
      by_cases hw1 : v ∈ ctx.W c1.castSucc
      · rw [if_pos hw1] at h0; exact Nat.sub_le_of_le_add (by linarith)
      · rw [if_neg hw1] at h0; exact (Nat.sub_le _ _).trans (by linarith)
    · rw [if_neg hvM, Nat.sub_zero]
      by_cases hvW1 : v ∈ ctx.W c1.castSucc
      · by_cases hr0 : rem v = 0
        · rw [hr0]; exact Nat.zero_le _
        · have hvU : v ∈ U := mem_inter.mpr ⟨mem_filter.mpr ⟨hvA, Nat.pos_of_ne_zero hr0⟩, hvW1⟩
          have hne_av : rem v ≠ av3 v := fun heq => hvM (hM1_T0 (mem_filter.mpr ⟨hvU, heq⟩))
          dsimp only [av3] at hne_av; rw [if_pos hvW1] at h0 hne_av
          have hlt : rem v < 1 + (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0) :=
            lt_of_le_of_ne h0 hne_av
          linarith
      · rw [if_neg hvW1] at h0; linarith
  let ActP' := ctx.Act.filter fun v => 1 ≤ rem' v
  have hActP'_sub : ActP' ⊆ ActP := fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by
    have := (mem_filter.mp hv).2; dsimp only [rem'] at this; split_ifs at this <;> omega⟩
  have hsum5 : ∑ v ∈ ActP', rem' v ≤ 5 := by
    have hle_all : ∑ v ∈ ActP', rem' v ≤ ∑ v ∈ ActP, rem' v := sum_le_sum_of_subset hActP'_sub
    have hcov_eq : ∑ v ∈ ActP, rem' v + (ActP ∩ M1.biUnion id).card = ∑ v ∈ ActP, rem v := by
      have h1 : (ActP ∩ M1.biUnion id).card = ∑ v ∈ ActP, (if v ∈ M1.biUnion id then 1 else 0) := by
        rw [← card_filter, filter_mem_eq_inter]
      rw [h1, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have hr1 := (mem_filter.mp hv).2; dsimp only [rem']; split_ifs <;> omega
    have hU_M1 : U ∩ M1.biUnion id ⊆ ActP ∩ M1.biUnion id := fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
    have hsp := card_sdiff_add_card_inter U (M1.biUnion id)
    have hU_ge := card_le_card hU_M1
    set mU := max_miss_m3 (A2.card + A3.card + B23.card + B2.card + B3.card + B0.card + A0.card)
      (A2.card + A3.card + A0.card) (B23.card + B2.card + B3.card + B0.card) (A2.card + A3.card + A0.card)
    have hsr_ok : 2 * (A0.card + A1.card + A2.card + A3.card) +
        (B0.card + B1.card + B2.card + B3.card + B12.card + B13.card + B23.card) -
        (A2.card + A3.card + B23.card + B2.card + B3.card + B0.card + A0.card - mU) ≤ 5 := by
      dsimp only [m3_good_first] at hgood'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood'
      exact hgood'.1.1.1.2
    clear hm1_le hm2_le
    omega
  have hpos4 : ActP'.card ≤ 4 := by
    have helim_sub : U1 ∩ M1.biUnion id ⊆ ActP \ ActP' := fun v hv => by
      have hvU1 := (mem_inter.mp hv).1; have hvM := (mem_inter.mp hv).2
      have hvP := (mem_inter.mp (mem_filter.mp hvU1).1).1; have hr1 := (mem_filter.mp hvU1).2
      refine mem_sdiff.mpr ⟨hvP, fun hvP' => ?_⟩
      have := (mem_filter.mp hvP').2; dsimp only [rem'] at this; rw [hr1, if_pos hvM] at this; omega
    have hU1_sub_t2 : U1 ⊆ tier2 := subset_union_right
    have hU1_miss_le : (U1 \ M1.biUnion id).card ≤ (tier2 \ M1.biUnion id).card :=
      card_le_card (sdiff_subset_sdiff hU1_sub_t2 Subset.rfl)
    have hU1_card : U1.card = B23.card + B2.card + B3.card + B0.card := by
      have hEq : U1 = tier2.filter (fun x => rem x = 1) := by
        ext x; rw [ht2_eq, hU1_eq]; simp only [mem_filter, mem_union]
        constructor
        · rintro (((h | h) | h) | h)
          · exact ⟨Or.inl (Or.inl (Or.inl (Or.inr h))), (mem_filter.mp h).2.1⟩
          · exact ⟨Or.inl (Or.inl (Or.inr h)), (mem_filter.mp h).2.1⟩
          · exact ⟨Or.inl (Or.inr h), (mem_filter.mp h).2.1⟩
          · exact ⟨Or.inr h, (mem_filter.mp h).2.1⟩
        · rintro ⟨(((((h | h) | h) | h) | h) | h), hr1⟩
          · have := (mem_filter.mp h).2.1; omega
          · have := (mem_filter.mp h).2.1; omega
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      rw [hEq, ht2_r1_card]
    have hsp1 := card_sdiff_add_card_inter U1 (M1.biUnion id)
    have hsp2 : ActP'.card + (ActP \ ActP').card = ActP.card := by
      rw [card_sdiff_of_subset hActP'_sub]; have := card_le_card hActP'_sub; omega
    have hle := card_le_card helim_sub
    set m2 := max_miss_m3 (A2.card + A3.card + B23.card + B2.card + B3.card + B0.card)
      (A2.card + A3.card) (B23.card + B2.card + B3.card + B0.card) (A2.card + A3.card + A0.card)
    have hn_ok : (A0.card + A1.card + A2.card + A3.card) +
        (B0.card + B1.card + B2.card + B3.card + B12.card + B13.card + B23.card) -
        ((B23.card + B2.card + B3.card + B0.card) - m2) ≤ 4 := by
      dsimp only [m3_good_first] at hgood'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood'
      exact hgood'.1.1.2
    clear hm1_le hmU_le
    omega
  have hS2_le2 : (ActP' ∩ ctx.S c2.castSucc).card ≤ 2 := by
    have hsub : ActP' ∩ ctx.S c2.castSucc ⊆ A2 ∪ B12 ∪ (B2 \ M1.biUnion id) := fun v hv => by
      have hvP' := (mem_inter.mp hv).1; have hvS2 := (mem_inter.mp hv).2
      have hvP := hActP'_sub hvP'; have hvA := (mem_filter.mp hvP).1; have hr1' := (mem_filter.mp hvP').2
      have hr1 := (mem_filter.mp hvP).2; have hr2 := hrem_le2 v hvA
      by_cases h1 : v ∈ ctx.S c1.castSucc
      · by_cases h3 : v ∈ ctx.S c3.castSucc
        · exact absurd ⟨h1, hvS2, h3⟩ (hno_all3 v hvA hr1)
        · interval_cases hrv : rem v
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvP, hrv, h1, hvS2, h3⟩))
          · exact absurd (Or.inl ⟨h1, hvS2⟩) (hno_r2_2S v hvP hrv)
      · by_cases h3 : v ∈ ctx.S c3.castSucc
        · interval_cases hrv : rem v
          · exfalso
            have hvT0 : v ∈ T0 := hT0_eq ▸ mem_union_right _ (mem_filter.mpr ⟨hvP, hrv, h1, hvS2, h3⟩)
            have hvM := hM1_T0 hvT0; dsimp only [rem'] at hr1'; rw [hrv, if_pos hvM] at hr1'; omega
          · exact absurd (Or.inr (Or.inr ⟨hvS2, h3⟩)) (hno_r2_2S v hvP hrv)
        · interval_cases hrv : rem v
          · have hvnM : v ∉ M1.biUnion id := fun hm => by dsimp only [rem'] at hr1'; rw [hrv, if_pos hm] at hr1'; omega
            exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvP, hrv, h1, hvS2, h3⟩, hvnM⟩)
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvP, hrv, h1, hvS2, h3⟩))
    have hB2_sub_t1 : B2 ⊆ tier1 := fun x hx => ht1_eq ▸ mem_union_left _ (mem_union_right _ hx)
    have hB2_miss_le1 : (B2 \ M1.biUnion id).card ≤ B2.card := card_le_card sdiff_subset
    have hB2_miss_le2 : (B2 \ M1.biUnion id).card ≤ (tier1 \ M1.biUnion id).card :=
      card_le_card (sdiff_subset_sdiff hB2_sub_t1 Subset.rfl)
    have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    set m1 := max_miss_m3 (A2.card + A3.card + B23.card + B2.card + B3.card)
      (A2.card + A3.card) (B23.card + B2.card + B3.card) (A2.card + A3.card + A0.card)
    have hs2_ok : A2.card + B12.card + min B2.card m1 ≤ 2 := by
      dsimp only [m3_good_first] at hgood'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood'
      exact hgood'.1.2
    clear hm2_le hmU_le
    omega
  have hS3_le2 : (ActP' ∩ ctx.S c3.castSucc).card ≤ 2 := by
    have hsub : ActP' ∩ ctx.S c3.castSucc ⊆ A3 ∪ B13 ∪ (B3 \ M1.biUnion id) := fun v hv => by
      have hvP' := (mem_inter.mp hv).1; have hvS3 := (mem_inter.mp hv).2
      have hvP := hActP'_sub hvP'; have hvA := (mem_filter.mp hvP).1; have hr1' := (mem_filter.mp hvP').2
      have hr1 := (mem_filter.mp hvP).2; have hr2 := hrem_le2 v hvA
      by_cases h1 : v ∈ ctx.S c1.castSucc
      · by_cases h2 : v ∈ ctx.S c2.castSucc
        · exact absurd ⟨h1, h2, hvS3⟩ (hno_all3 v hvA hr1)
        · interval_cases hrv : rem v
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvP, hrv, h1, h2, hvS3⟩))
          · exact absurd (Or.inr (Or.inl ⟨h1, hvS3⟩)) (hno_r2_2S v hvP hrv)
      · by_cases h2 : v ∈ ctx.S c2.castSucc
        · interval_cases hrv : rem v
          · exfalso
            have hvT0 : v ∈ T0 := hT0_eq ▸ mem_union_right _ (mem_filter.mpr ⟨hvP, hrv, h1, h2, hvS3⟩)
            have hvM := hM1_T0 hvT0; dsimp only [rem'] at hr1'; rw [hrv, if_pos hvM] at hr1'; omega
          · exact absurd (Or.inr (Or.inr ⟨h2, hvS3⟩)) (hno_r2_2S v hvP hrv)
        · interval_cases hrv : rem v
          · have hvnM : v ∉ M1.biUnion id := fun hm => by dsimp only [rem'] at hr1'; rw [hrv, if_pos hm] at hr1'; omega
            exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvP, hrv, h1, h2, hvS3⟩, hvnM⟩)
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvP, hrv, h1, h2, hvS3⟩))
    have hB3_sub_t1 : B3 ⊆ tier1 := fun x hx => ht1_eq ▸ mem_union_right _ hx
    have hB3_miss_le1 : (B3 \ M1.biUnion id).card ≤ B3.card := card_le_card sdiff_subset
    have hB3_miss_le2 : (B3 \ M1.biUnion id).card ≤ (tier1 \ M1.biUnion id).card :=
      card_le_card (sdiff_subset_sdiff hB3_sub_t1 Subset.rfl)
    have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    set m1 := max_miss_m3 (A2.card + A3.card + B23.card + B2.card + B3.card)
      (A2.card + A3.card) (B23.card + B2.card + B3.card) (A2.card + A3.card + A0.card)
    have hs3_ok : A3.card + B13.card + min B3.card m1 ≤ 2 := by
      dsimp only [m3_good_first] at hgood'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood'
      exact hgood'.2
    clear hm2_le hmU_le
    omega
  obtain ⟨M2, hM2E, M3, hM3E, hM2m, hM3m, hcov23⟩ :=
    ctx.T2_close_m2 hOA c2 c3 h23 hSc2 hSc3 (Used ∪ M1) rem' hrem'_eq hrem'_le_av hsum5 hpos4 hS2_le2 hS3_le2
  refine ⟨M1, hM1E, M2, hM2E, M3, hM3E, hM1m, hM2m, hM3m, fun v hvA => ?_⟩
  have h23v := hcov23 v hvA; dsimp only [rem'] at h23v; omega

/-- Close an `m = 3` state on distinct small colors `(c1, c2, c3)` whenever `m3_good_any` holds! -/
private lemma T2_close_m3_of_good_any (ctx : Star5K6Ctx)
    {tight2 : Finset (Fin 13)} (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (c1 c2 c3 : Fin 5) (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (hSc1 : (ctx.S c1.castSucc).card = 6) (hSc2 : (ctx.S c2.castSucc).card = 6)
    (hSc3 : (ctx.S c3.castSucc).card = 6)
    (Used : Finset (Finset (Fin 13)))
    (rem : Fin 13 → ℕ)
    (hrem_eq : ∀ v ∈ ctx.Act, 1 ≤ rem v →
      rem v + (Used.filter fun e => v ∈ e).card = ctx.need0 v)
    (hrem_le2 : ∀ v ∈ ctx.Act, rem v ≤ 2)
    (hrem_le_av : ∀ v ∈ ctx.Act,
      rem v ≤ (if v ∈ ctx.W c1.castSucc then 1 else 0) +
        (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0))
    (hno_all3 : ∀ v ∈ ctx.Act, 1 ≤ rem v → ¬ (v ∈ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc))
    (hgood :
      let ActP := ctx.Act.filter fun v => 1 ≤ rem v
      let a0 := (ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let a1 := (ActP.filter fun v => rem v = 2 ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let a2 := (ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let a3 := (ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc).card
      let b0 := (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let b1 := (ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let b2 := (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let b3 := (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc).card
      let b12 := (ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∉ ctx.S c3.castSucc).card
      let b13 := (ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc).card
      let b23 := (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc ∧ v ∈ ctx.S c3.castSucc).card
      m3_good_any a0 a1 a2 a3 b0 b1 b2 b3 b12 b13 b23 = true) :
    ∃ M1 ⊆ ctx.K c1.castSucc \ Used,
      ∃ M2 ⊆ ctx.K c2.castSucc \ Used,
      ∃ M3 ⊆ ctx.K c3.castSucc \ Used,
      Disjoint M1 M2 ∧ Disjoint M1 M3 ∧ Disjoint M2 M3 ∧
      (∀ e₁ ∈ M1, ∀ e₂ ∈ M1, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ e₁ ∈ M2, ∀ e₂ ∈ M2, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ e₁ ∈ M3, ∀ e₂ ∈ M3, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ v ∈ ctx.Act, rem v ≤
        (if v ∈ M1.biUnion id then 1 else 0) +
        (if v ∈ M2.biUnion id then 1 else 0) +
        (if v ∈ M3.biUnion id then 1 else 0) := by
  dsimp only [m3_good_any] at hgood
  simp only [Bool.or_eq_true] at hgood
  rcases hgood with (hg1 | hg2) | hg3
  · obtain ⟨M1, hM1E, M2, hM2E, M3, hM3E, h1m, h2m, h3m, hcov⟩ :=
      ctx.T2_step_m3_of_first hOA c1 c2 c3 h12 h13 h23 hSc1 hSc2 hSc3 Used rem hrem_eq hrem_le2 hrem_le_av hno_all3 hg1
    refine ⟨M1, hM1E, M2, fun e he => mem_sdiff.mpr ⟨(mem_sdiff.mp (hM2E he)).1, fun hu => (mem_sdiff.mp (hM2E he)).2 (mem_union_left _ hu)⟩,
      M3, fun e he => mem_sdiff.mpr ⟨(mem_sdiff.mp (hM3E he)).1, fun hu => (mem_sdiff.mp (hM3E he)).2 (mem_union_left _ (mem_union_left _ hu))⟩,
      disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (hM2E h2)).2 (mem_union_right _ h1),
      disjoint_left.mpr fun e h1 h3 => (mem_sdiff.mp (hM3E h3)).2 (mem_union_left _ (mem_union_right _ h1)),
      disjoint_left.mpr fun e h2 h3 => (mem_sdiff.mp (hM3E h3)).2 (mem_union_right _ h2),
      h1m, h2m, h3m, hcov⟩
  · have hg2' :
      let ActP := ctx.Act.filter fun v => 1 ≤ rem v
      m3_good_first
        (ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c3.castSucc).card
        (ActP.filter fun v => rem v = 2 ∧ v ∈ ctx.S c2.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c3.castSucc).card
        (ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c2.castSucc ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c3.castSucc).card
        (ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c3.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c3.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c2.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c3.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c2.castSucc ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c3.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c2.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c3.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c2.castSucc ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c3.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c2.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c3.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c2.castSucc ∧ v ∈ ctx.S c1.castSucc ∧ v ∈ ctx.S c3.castSucc).card = true := by
      refine Eq.trans ?_ hg2
      congr 1 <;> congr 1 <;> ext v <;> simp only [mem_filter] <;>
        exact ⟨fun ⟨hp, hr, ha, hb, hc⟩ => ⟨hp, hr, hb, ha, hc⟩, fun ⟨hp, hr, ha, hb, hc⟩ => ⟨hp, hr, hb, ha, hc⟩⟩
    obtain ⟨M2, hM2E, M1, hM1E, M3, hM3E, h2m, h1m, h3m, hcov⟩ :=
      ctx.T2_step_m3_of_first hOA c2 c1 c3 h12.symm h23 h13 hSc2 hSc1 hSc3 Used rem hrem_eq hrem_le2
        (fun v hv => by have := hrem_le_av v hv; omega)
        (fun v hv hr1 ⟨h2, h1, h3⟩ => hno_all3 v hv hr1 ⟨h1, h2, h3⟩) hg2'
    refine ⟨M1, fun e he => mem_sdiff.mpr ⟨(mem_sdiff.mp (hM1E he)).1, fun hu => (mem_sdiff.mp (hM1E he)).2 (mem_union_left _ hu)⟩,
      M2, hM2E,
      M3, fun e he => mem_sdiff.mpr ⟨(mem_sdiff.mp (hM3E he)).1, fun hu => (mem_sdiff.mp (hM3E he)).2 (mem_union_left _ (mem_union_left _ hu))⟩,
      disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (hM1E h1)).2 (mem_union_right _ h2),
      disjoint_left.mpr fun e h1 h3 => (mem_sdiff.mp (hM3E h3)).2 (mem_union_right _ h1),
      disjoint_left.mpr fun e h2 h3 => (mem_sdiff.mp (hM3E h3)).2 (mem_union_left _ (mem_union_right _ h2)),
      h1m, h2m, h3m, fun v hv => by have := hcov v hv; omega⟩
  · have hg3' :
      let ActP := ctx.Act.filter fun v => 1 ≤ rem v
      m3_good_first
        (ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c3.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc).card
        (ActP.filter fun v => rem v = 2 ∧ v ∈ ctx.S c3.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc).card
        (ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c3.castSucc ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc).card
        (ActP.filter fun v => rem v = 2 ∧ v ∉ ctx.S c3.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c3.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c3.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c3.castSucc ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c3.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c3.castSucc ∧ v ∈ ctx.S c1.castSucc ∧ v ∉ ctx.S c2.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∈ ctx.S c3.castSucc ∧ v ∉ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ ctx.S c3.castSucc ∧ v ∈ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc).card = true := by
      refine Eq.trans ?_ hg3
      congr 1 <;> congr 1 <;> ext v <;> simp only [mem_filter] <;>
        exact ⟨fun ⟨hp, hr, ha, hb, hc⟩ => ⟨hp, hr, hb, hc, ha⟩, fun ⟨hp, hr, ha, hb, hc⟩ => ⟨hp, hr, hc, ha, hb⟩⟩
    obtain ⟨M3, hM3E, M1, hM1E, M2, hM2E, h3m, h1m, h2m, hcov⟩ :=
      ctx.T2_step_m3_of_first hOA c3 c1 c2 h13.symm h23.symm h12 hSc3 hSc1 hSc2 Used rem hrem_eq hrem_le2
        (fun v hv => by have := hrem_le_av v hv; omega)
        (fun v hv hr1 ⟨h3, h1, h2⟩ => hno_all3 v hv hr1 ⟨h1, h2, h3⟩) hg3'
    refine ⟨M1, fun e he => mem_sdiff.mpr ⟨(mem_sdiff.mp (hM1E he)).1, fun hu => (mem_sdiff.mp (hM1E he)).2 (mem_union_left _ hu)⟩,
      M2, fun e he => mem_sdiff.mpr ⟨(mem_sdiff.mp (hM2E he)).1, fun hu => (mem_sdiff.mp (hM2E he)).2 (mem_union_left _ (mem_union_left _ hu))⟩,
      M3, hM3E,
      disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (hM2E h2)).2 (mem_union_right _ h1),
      disjoint_left.mpr fun e h1 h3 => (mem_sdiff.mp (hM1E h1)).2 (mem_union_right _ h3),
      disjoint_left.mpr fun e h2 h3 => (mem_sdiff.mp (hM2E h2)).2 (mem_union_left _ (mem_union_right _ h3)),
      h1m, h2m, h3m, fun v hv => by have := hcov v hv; omega⟩

end Star5K6Ctx

private def m4_step_ok_c0 (ur2 : Bool)
    (u3 u2 u1 a0 a1 a2 a3 b0 b1 b2 b3
     p2_01 p2_02 p2_03 p2_12 p2_13 p2_23
     p1_01 p1_02 p1_03 p1_12 p1_13 p1_23 : ℕ) : Prop :=
  let t0_in := p2_12 + p2_13 + p2_23
  let t11 := p1_12 + p1_13 + p1_23
  let t12 := a1 + a2 + a3
  let b_sing_in := b1 + b2 + b3
  let r1_in := t11 + b_sing_in + u1
  let r2_in := u3 + t0_in + t12 + u2
  let u_sz := r2_in + r1_in
  let p2_c := p2_01 + p2_02 + p2_03
  let p1_c := p1_01 + p1_02 + p1_03
  let tier0b_sz := t0_in + u3
  let m_t0b := max_miss_m4 tier0b_sz u3 tier0b_sz 0 r2_in
  let tier1_sz := tier0b_sz + t11
  let m_t11 := max_miss_m4 tier1_sz u3 tier0b_sz t11 r2_in
  let mU := max_miss_m4 u_sz u3 r2_in r1_in r2_in
  let m_t12 := if ur2 then max_miss_m4 (tier1_sz + t12) u3 (tier0b_sz + t12) t11 r2_in else mU
  let m_r1 := if ur2 then max_miss_m4 (tier1_sz + t12 + b_sing_in + u1) u3 (tier0b_sz + t12) r1_in r2_in
              else max_miss_m4 (tier0b_sz + r1_in) u3 tier0b_sz r1_in r2_in
  let sr_max := 2 * u3 + u2 + 2 * a0 + t12 + 2 * p2_c + t0_in + b0 + p1_c + mU
  let n_max := u3 + u2 + a0 + t12 + b0 + p2_c + t0_in + p1_c + m_r1
  let sr_minus_n_max := if ur2 then u3 + a0 + p2_c + min t12 m_t12 + min u2 mU
                        else u3 + a0 + p2_c + min (t12 + u2) mU
  let r2s_max := p2_c + min t12 m_t12
  let r12_max := t0_in + min t11 m_t11
  let b12_max := p2_12 + min p1_12 m_t11
  let b13_max := p2_13 + min p1_13 m_t11
  let b23_max := p2_23 + min p1_23 m_t11
  let base1 := p2_01 + p1_01 + a1 + p2_12 + p2_13
  let base2 := p2_02 + p1_02 + a2 + p2_12 + p2_23
  let base3 := p2_03 + p1_03 + a3 + p2_13 + p2_23
  let s1_max := base1 + min (min (b1 + (p1_12 + p1_13)) m_r1) (min b1 m_r1 + min (p1_12 + p1_13) m_t11)
  let s2_max := base2 + min (min (b2 + (p1_12 + p1_23)) m_r1) (min b2 m_r1 + min (p1_12 + p1_23) m_t11)
  let s3_max := base3 + min (min (b3 + (p1_13 + p1_23)) m_r1) (min b3 m_r1 + min (p1_13 + p1_23) m_t11)
  let min_s_zero : Prop :=
    s1_max ≤ 0 ∨ s2_max ≤ 0 ∨ s3_max ≤ 0 ∨
    base1 + base2 + m_r1 + min p1_12 m_t11 ≤ 1 ∨
    base1 + base3 + m_r1 + min p1_13 m_t11 ≤ 1 ∨
    base2 + base3 + m_r1 + min p1_23 m_t11 ≤ 1
  let a0_max := u3 + a0 + min u2 mU
  let br0 : Prop := sr_max ≤ 10 ∧ n_max ≤ 6 ∧ sr_minus_n_max ≤ 4 ∧
    s1_max ≤ 4 ∧ s2_max ≤ 4 ∧ s3_max ≤ 4 ∧ r2s_max ≤ 1 ∧
    t0_in + p2_c + min t11 m_t11 + min t12 m_t12 ≤ 2 ∧ min_s_zero
  let br1 : Prop := sr_max ≤ 9 ∧ n_max ≤ 6 ∧ s1_max ≤ 4 ∧ s2_max ≤ 4 ∧ s3_max ≤ 4 ∧
    r2s_max ≤ 1 ∧ r12_max ≤ 2 ∧
    (sr_max ≤ 8 ∨ r12_max ≤ 1 ∨ r2s_max ≤ 0) ∧
    (sr_max ≤ 8 ∨ min_s_zero ∨ sr_minus_n_max ≤ 3)
  let br2 : Prop := sr_max ≤ 7 ∧ n_max ≤ 6 ∧ s1_max ≤ 3 ∧ s2_max ≤ 3 ∧ s3_max ≤ 3 ∧
    r2s_max ≤ 2 ∧ r12_max ≤ 2 ∧
    p2_01 + p2_02 + p2_12 + min (a1 + a2) m_t12 + min p1_12 m_t11 ≤ 3 ∧
    p2_01 + p2_03 + p2_13 + min (a1 + a3) m_t12 + min p1_13 m_t11 ≤ 3 ∧
    p2_02 + p2_03 + p2_23 + min (a2 + a3) m_t12 + min p1_23 m_t11 ≤ 3
  let br3 : Prop := sr_max ≤ 8 ∧ n_max ≤ 6 ∧ s1_max ≤ 3 ∧ s2_max ≤ 3 ∧ s3_max ≤ 3 ∧
    r2s_max ≤ 2 ∧ r12_max ≤ 1 ∧ 1 ≤ u3 + a0 + b0 + u2 + t0_in ∧
    ((p2_02 + min a2 m_t12 ≤ 0 ∧ p2_03 + min a3 m_t12 ≤ 0 ∧ b23_max ≤ 0 ∧
      (s1_max ≤ 2 ∨ (2 + min u2 mU ≤ b0 + u2 ∧ r12_max ≤ 0 ∧ s2_max ≤ 1 ∧ s3_max ≤ 1))) ∨
     (p2_01 + min a1 m_t12 ≤ 0 ∧ p2_03 + min a3 m_t12 ≤ 0 ∧ b13_max ≤ 0 ∧
      (s2_max ≤ 2 ∨ (2 + min u2 mU ≤ b0 + u2 ∧ r12_max ≤ 0 ∧ s1_max ≤ 1 ∧ s3_max ≤ 1))) ∨
     (p2_01 + min a1 m_t12 ≤ 0 ∧ p2_02 + min a2 m_t12 ≤ 0 ∧ b12_max ≤ 0 ∧
      (s3_max ≤ 2 ∨ (2 + min u2 mU ≤ b0 + u2 ∧ r12_max ≤ 0 ∧ s1_max ≤ 1 ∧ s2_max ≤ 1))))
  let br4 : Prop := sr_max ≤ 8 ∧ n_max ≤ 6 ∧ s1_max ≤ 2 ∧ s2_max ≤ 2 ∧ s3_max ≤ 2 ∧
    r2s_max ≤ 2 ∧ r12_max ≤ 0 ∧ 2 + min u2 mU ≤ b0 + u2
  let br5 : Prop := sr_max ≤ 6 ∧ n_max ≤ 6 ∧ s1_max ≤ 4 ∧ s2_max ≤ 4 ∧ s3_max ≤ 4 ∧
    r2s_max ≤ 0 ∧ b12_max ≤ 2 ∧ b13_max ≤ 2 ∧ b23_max ≤ 2 ∧
    (b12_max ≤ 0 ∨ b13_max ≤ 0 ∨ b23_max ≤ 0)
  let br6 : Prop := n_max ≤ 7 ∧ sr_max ≤ 7 ∧ a0_max ≤ 0 ∧ r2s_max ≤ 0 ∧
    ((s1_max ≤ 1 ∧ b23_max ≤ 2 ∧
      p1_02 + a2 + p2_12 + min (min (b2 + p1_12) m_r1) (min b2 m_r1 + min p1_12 m_t11) ≤ 2 ∧
      p1_03 + a3 + p2_13 + min (min (b3 + p1_13) m_r1) (min b3 m_r1 + min p1_13 m_t11) ≤ 2) ∨
     (s2_max ≤ 1 ∧ b13_max ≤ 2 ∧
      p1_01 + a1 + p2_12 + min (min (b1 + p1_12) m_r1) (min b1 m_r1 + min p1_12 m_t11) ≤ 2 ∧
      p1_03 + a3 + p2_23 + min (min (b3 + p1_23) m_r1) (min b3 m_r1 + min p1_23 m_t11) ≤ 2) ∨
     (s3_max ≤ 1 ∧ b12_max ≤ 2 ∧
      p1_01 + a1 + p2_13 + min (min (b1 + p1_13) m_r1) (min b1 m_r1 + min p1_13 m_t11) ≤ 2 ∧
      p1_02 + a2 + p2_23 + min (min (b2 + p1_23) m_r1) (min b2 m_r1 + min p1_23 m_t11) ≤ 2))
  (u3 ≤ 0 ∨ m_t0b ≤ 0) ∧ (br0 ∨ br1 ∨ br2 ∨ br3 ∨ br4 ∨ br5 ∨ br6)

namespace Star5K6Ctx

private lemma m4_pt_identities (r av : ℕ) (p0 p1 p2 p3 : Prop)
    [Decidable p0] [Decidable p1] [Decidable p2] [Decidable p3]
    (h1 : 1 ≤ r) (h3 : r ≤ 3)
    (hav : av = (if p0 then 0 else 1) + (if p1 then 0 else 1) + (if p2 then 0 else 1) + (if p3 then 0 else 1))
    (h2a : 2 ≤ av) (hr3a : r = 3 → av = 4) :
    let i_u3 := if r = 3 then 1 else 0
    let i_u2 := if r = 2 ∧ ¬p0 ∧ ¬p1 ∧ ¬p2 ∧ ¬p3 then 1 else 0
    let i_u1 := if r = 1 ∧ ¬p0 ∧ ¬p1 ∧ ¬p2 ∧ ¬p3 then 1 else 0
    let i_a0 := if r = 2 ∧ p0 ∧ ¬p1 ∧ ¬p2 ∧ ¬p3 then 1 else 0
    let i_a1 := if r = 2 ∧ ¬p0 ∧ p1 ∧ ¬p2 ∧ ¬p3 then 1 else 0
    let i_a2 := if r = 2 ∧ ¬p0 ∧ ¬p1 ∧ p2 ∧ ¬p3 then 1 else 0
    let i_a3 := if r = 2 ∧ ¬p0 ∧ ¬p1 ∧ ¬p2 ∧ p3 then 1 else 0
    let i_b0 := if r = 1 ∧ p0 ∧ ¬p1 ∧ ¬p2 ∧ ¬p3 then 1 else 0
    let i_b1 := if r = 1 ∧ ¬p0 ∧ p1 ∧ ¬p2 ∧ ¬p3 then 1 else 0
    let i_b2 := if r = 1 ∧ ¬p0 ∧ ¬p1 ∧ p2 ∧ ¬p3 then 1 else 0
    let i_b3 := if r = 1 ∧ ¬p0 ∧ ¬p1 ∧ ¬p2 ∧ p3 then 1 else 0
    let i_p201 := if r = 2 ∧ p0 ∧ p1 ∧ ¬p2 ∧ ¬p3 then 1 else 0
    let i_p202 := if r = 2 ∧ p0 ∧ ¬p1 ∧ p2 ∧ ¬p3 then 1 else 0
    let i_p203 := if r = 2 ∧ p0 ∧ ¬p1 ∧ ¬p2 ∧ p3 then 1 else 0
    let i_p212 := if r = 2 ∧ ¬p0 ∧ p1 ∧ p2 ∧ ¬p3 then 1 else 0
    let i_p213 := if r = 2 ∧ ¬p0 ∧ p1 ∧ ¬p2 ∧ p3 then 1 else 0
    let i_p223 := if r = 2 ∧ ¬p0 ∧ ¬p1 ∧ p2 ∧ p3 then 1 else 0
    let i_p101 := if r = 1 ∧ p0 ∧ p1 ∧ ¬p2 ∧ ¬p3 then 1 else 0
    let i_p102 := if r = 1 ∧ p0 ∧ ¬p1 ∧ p2 ∧ ¬p3 then 1 else 0
    let i_p103 := if r = 1 ∧ p0 ∧ ¬p1 ∧ ¬p2 ∧ p3 then 1 else 0
    let i_p112 := if r = 1 ∧ ¬p0 ∧ p1 ∧ p2 ∧ ¬p3 then 1 else 0
    let i_p113 := if r = 1 ∧ ¬p0 ∧ p1 ∧ ¬p2 ∧ p3 then 1 else 0
    let i_p123 := if r = 1 ∧ ¬p0 ∧ ¬p1 ∧ p2 ∧ p3 then 1 else 0
    (1 = i_u3 + i_u2 + i_u1 + i_a0 + i_a1 + i_a2 + i_a3 + i_b0 + i_b1 + i_b2 + i_b3 +
      i_p201 + i_p202 + i_p203 + i_p212 + i_p213 + i_p223 +
      i_p101 + i_p102 + i_p103 + i_p112 + i_p113 + i_p123) ∧
    (r = 3 * i_u3 + 2 * (i_u2 + i_a0 + i_a1 + i_a2 + i_a3 + i_p201 + i_p202 + i_p203 + i_p212 + i_p213 + i_p223) +
      (i_u1 + i_b0 + i_b1 + i_b2 + i_b3 + i_p101 + i_p102 + i_p103 + i_p112 + i_p113 + i_p123)) ∧
    ((if r = av then 1 else 0) = i_p201 + i_p202 + i_p203 + i_p212 + i_p213 + i_p223) ∧
    ((if r = 2 ∧ av = 3 then 1 else 0) = i_a0 + i_a1 + i_a2 + i_a3) ∧
    ((if r = 2 ∧ av ≤ 3 then 1 else 0) = (i_a0 + i_a1 + i_a2 + i_a3) + (i_p201 + i_p202 + i_p203 + i_p212 + i_p213 + i_p223)) ∧
    ((if av = 2 then 1 else 0) = (i_p201 + i_p202 + i_p203 + i_p212 + i_p213 + i_p223) + (i_p101 + i_p102 + i_p103 + i_p112 + i_p113 + i_p123)) ∧
    ((if p0 then 1 else 0) = i_a0 + i_b0 + i_p201 + i_p202 + i_p203 + i_p101 + i_p102 + i_p103) ∧
    ((if p1 then 1 else 0) = i_a1 + i_b1 + i_p201 + i_p212 + i_p213 + i_p101 + i_p112 + i_p113) ∧
    ((if p2 then 1 else 0) = i_a2 + i_b2 + i_p202 + i_p212 + i_p223 + i_p102 + i_p112 + i_p123) ∧
    ((if p3 then 1 else 0) = i_a3 + i_b3 + i_p203 + i_p213 + i_p223 + i_p103 + i_p113 + i_p123) ∧
    ((if p0 ∧ p1 then 1 else 0) = i_p201 + i_p101) ∧
    ((if p0 ∧ p2 then 1 else 0) = i_p202 + i_p102) ∧
    ((if p0 ∧ p3 then 1 else 0) = i_p203 + i_p103) ∧
    ((if p1 ∧ p2 then 1 else 0) = i_p212 + i_p112) ∧
    ((if p1 ∧ p3 then 1 else 0) = i_p213 + i_p113) ∧
    ((if p2 ∧ p3 then 1 else 0) = i_p223 + i_p123) := by
  subst hav
  by_cases h0 : p0 <;> by_cases h1p : p1 <;> by_cases h2p : p2 <;> by_cases h3p : p3 <;>
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl <;>
    simp only [h0, h1p, h2p, h3p, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      and_true, and_false, true_and, true_implies] at h2a hr3a ⊢ <;>
    (try omega) <;> decide

private lemma actP_bucket_identities (ActP S0 S1 S2 S3 : Finset (Fin 13)) (rem av : Fin 13 → ℕ)
    (h1 : ∀ v ∈ ActP, 1 ≤ rem v) (h3 : ∀ v ∈ ActP, rem v ≤ 3)
    (hav : ∀ v ∈ ActP, av v = (if v ∈ S0 then 0 else 1) + (if v ∈ S1 then 0 else 1) + (if v ∈ S2 then 0 else 1) + (if v ∈ S3 then 0 else 1))
    (h2a : ∀ v ∈ ActP, 2 ≤ av v) (hr3a : ∀ v ∈ ActP, rem v = 3 → av v = 4) :
    let u3 := (ActP.filter fun v => rem v = 3).card
    let u2 := (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
    let u1 := (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
    let a0 := (ActP.filter fun v => rem v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
    let a1 := (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
    let a2 := (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
    let a3 := (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
    let b0 := (ActP.filter fun v => rem v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
    let b1 := (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
    let b2 := (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
    let b3 := (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
    let p2_01 := (ActP.filter fun v => rem v = 2 ∧ v ∈ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
    let p2_02 := (ActP.filter fun v => rem v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
    let p2_03 := (ActP.filter fun v => rem v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
    let p2_12 := (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
    let p2_13 := (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
    let p2_23 := (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3).card
    let p1_01 := (ActP.filter fun v => rem v = 1 ∧ v ∈ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
    let p1_02 := (ActP.filter fun v => rem v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
    let p1_03 := (ActP.filter fun v => rem v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
    let p1_12 := (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
    let p1_13 := (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
    let p1_23 := (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3).card
    (ActP.card = u3 + u2 + u1 + a0 + a1 + a2 + a3 + b0 + b1 + b2 + b3 +
      p2_01 + p2_02 + p2_03 + p2_12 + p2_13 + p2_23 +
      p1_01 + p1_02 + p1_03 + p1_12 + p1_13 + p1_23) ∧
    (∑ v ∈ ActP, rem v = 3 * u3 + 2 * (u2 + (a0 + a1 + a2 + a3) + (p2_01 + p2_02 + p2_03 + p2_12 + p2_13 + p2_23)) +
      (u1 + b0 + b1 + b2 + b3 + p1_01 + p1_02 + p1_03 + p1_12 + p1_13 + p1_23)) ∧
    ((ActP.filter fun v => rem v = av v).card = p2_01 + p2_02 + p2_03 + p2_12 + p2_13 + p2_23) ∧
    ((ActP.filter fun v => rem v = 2 ∧ av v = 3).card = a0 + a1 + a2 + a3) ∧
    ((ActP.filter fun v => rem v = 2 ∧ av v ≤ 3).card = (a0 + a1 + a2 + a3) + (p2_01 + p2_02 + p2_03 + p2_12 + p2_13 + p2_23)) ∧
    ((ActP.filter fun v => av v = 2).card = (p2_01 + p2_02 + p2_03 + p2_12 + p2_13 + p2_23) + (p1_01 + p1_02 + p1_03 + p1_12 + p1_13 + p1_23)) ∧
    ((ActP ∩ S0).card = a0 + b0 + p2_01 + p2_02 + p2_03 + p1_01 + p1_02 + p1_03) ∧
    ((ActP ∩ S1).card = a1 + b1 + p2_01 + p2_12 + p2_13 + p1_01 + p1_12 + p1_13) ∧
    ((ActP ∩ S2).card = a2 + b2 + p2_02 + p2_12 + p2_23 + p1_02 + p1_12 + p1_23) ∧
    ((ActP ∩ S3).card = a3 + b3 + p2_03 + p2_13 + p2_23 + p1_03 + p1_13 + p1_23) ∧
    ((ActP ∩ S0 ∩ S1).card = p2_01 + p1_01) ∧
    ((ActP ∩ S0 ∩ S2).card = p2_02 + p1_02) ∧
    ((ActP ∩ S0 ∩ S3).card = p2_03 + p1_03) ∧
    ((ActP ∩ S1 ∩ S2).card = p2_12 + p1_12) ∧
    ((ActP ∩ S1 ∩ S3).card = p2_13 + p1_13) ∧
    ((ActP ∩ S2 ∩ S3).card = p2_23 + p1_23) := by
  have hpt := fun v hv => m4_pt_identities (rem v) (av v) (v ∈ S0) (v ∈ S1) (v ∈ S2) (v ∈ S3)
    (h1 v hv) (h3 v hv) (hav v hv) (h2a v hv) (hr3a v hv)
  have hf1 : ∀ S : Finset (Fin 13), ActP ∩ S = ActP.filter (fun v => v ∈ S) := fun S => by ext v; simp [mem_inter, mem_filter]
  have hf2 : ∀ S T : Finset (Fin 13), ActP ∩ S ∩ T = ActP.filter (fun v => v ∈ S ∧ v ∈ T) := fun S T => by ext v; simp [mem_inter, mem_filter]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc ActP.card = ∑ _v ∈ ActP, (1 : ℕ) := by simp
      _ = _ := by rw [sum_congr rfl fun v hv => (hpt v hv).1]; simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [sum_congr rfl fun v hv => (hpt v hv).2.1]
    simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id]; ring
  · rw [← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [hf1, ← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.2.2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [hf1, ← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.2.2.2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [hf1, ← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.2.2.2.2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [hf1, ← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.2.2.2.2.2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [hf2, ← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.2.2.2.2.2.2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [hf2, ← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [hf2, ← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [hf2, ← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [hf2, ← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [hf2, ← Nat.cast_id (ActP.filter _).card, ← sum_boole, sum_congr rfl fun v hv => (hpt v hv).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]

private lemma m3_pt_identities (r av : ℕ) (p1 p2 p3 : Prop)
    [Decidable p1] [Decidable p2] [Decidable p3]
    (h1 : 1 ≤ r) (h2 : r ≤ 2)
    (hav : av = (if p1 then 0 else 1) + (if p2 then 0 else 1) + (if p3 then 0 else 1))
    (hra : r ≤ av) (hno3 : ¬(p1 ∧ p2 ∧ p3)) :
    let i_a0 := if r = 2 ∧ ¬p1 ∧ ¬p2 ∧ ¬p3 then 1 else 0
    let i_a1 := if r = 2 ∧ p1 ∧ ¬p2 ∧ ¬p3 then 1 else 0
    let i_a2 := if r = 2 ∧ ¬p1 ∧ p2 ∧ ¬p3 then 1 else 0
    let i_a3 := if r = 2 ∧ ¬p1 ∧ ¬p2 ∧ p3 then 1 else 0
    let i_b0 := if r = 1 ∧ ¬p1 ∧ ¬p2 ∧ ¬p3 then 1 else 0
    let i_b1 := if r = 1 ∧ p1 ∧ ¬p2 ∧ ¬p3 then 1 else 0
    let i_b2 := if r = 1 ∧ ¬p1 ∧ p2 ∧ ¬p3 then 1 else 0
    let i_b3 := if r = 1 ∧ ¬p1 ∧ ¬p2 ∧ p3 then 1 else 0
    let i_b12 := if r = 1 ∧ p1 ∧ p2 ∧ ¬p3 then 1 else 0
    let i_b13 := if r = 1 ∧ p1 ∧ ¬p2 ∧ p3 then 1 else 0
    let i_b23 := if r = 1 ∧ ¬p1 ∧ p2 ∧ p3 then 1 else 0
    (1 = (i_a0 + i_a1 + i_a2 + i_a3) + (i_b0 + i_b1 + i_b2 + i_b3 + i_b12 + i_b13 + i_b23)) ∧
    (r = 2 * (i_a0 + i_a1 + i_a2 + i_a3) + (i_b0 + i_b1 + i_b2 + i_b3 + i_b12 + i_b13 + i_b23)) := by
  subst hav
  by_cases h1p : p1 <;> by_cases h2p : p2 <;> by_cases h3p : p3 <;>
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl <;>
    simp only [h1p, h2p, h3p, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      and_true, and_false] at hra hno3 ⊢ <;>
    (try omega) <;> decide

private lemma actP'_bucket_identities (ActP' S1 S2 S3 : Finset (Fin 13)) (rem' av' : Fin 13 → ℕ)
    (h1 : ∀ v ∈ ActP', 1 ≤ rem' v) (h2 : ∀ v ∈ ActP', rem' v ≤ 2)
    (hav : ∀ v ∈ ActP', av' v = (if v ∈ S1 then 0 else 1) + (if v ∈ S2 then 0 else 1) + (if v ∈ S3 then 0 else 1))
    (hra : ∀ v ∈ ActP', rem' v ≤ av' v) (hno3 : ∀ v ∈ ActP', ¬(v ∈ S1 ∧ v ∈ S2 ∧ v ∈ S3)) :
    let a0 := (ActP'.filter fun v => rem' v = 2 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
    let a1 := (ActP'.filter fun v => rem' v = 2 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
    let a2 := (ActP'.filter fun v => rem' v = 2 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
    let a3 := (ActP'.filter fun v => rem' v = 2 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
    let b0 := (ActP'.filter fun v => rem' v = 1 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
    let b1 := (ActP'.filter fun v => rem' v = 1 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
    let b2 := (ActP'.filter fun v => rem' v = 1 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
    let b3 := (ActP'.filter fun v => rem' v = 1 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
    let b12 := (ActP'.filter fun v => rem' v = 1 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
    let b13 := (ActP'.filter fun v => rem' v = 1 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
    let b23 := (ActP'.filter fun v => rem' v = 1 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3).card
    (ActP'.card = (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23)) ∧
    (∑ v ∈ ActP', rem' v = 2 * (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3 + b12 + b13 + b23)) := by
  have hpt := fun v hv => m3_pt_identities (rem' v) (av' v) (v ∈ S1) (v ∈ S2) (v ∈ S3)
    (h1 v hv) (h2 v hv) (hav v hv) (hra v hv) (hno3 v hv)
  refine ⟨?_, ?_⟩
  · calc ActP'.card = ∑ _v ∈ ActP', (1 : ℕ) := by simp
      _ = _ := by rw [sum_congr rfl fun v hv => (hpt v hv).1]; simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  · rw [sum_congr rfl fun v hv => (hpt v hv).2]
    simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id]



set_option maxHeartbeats 1200000 in
private lemma m4_step_ok_c0_implies_m3_good_any
    (ur2 : Bool)
    (u3 u2 u1 a0 a1 a2 a3 b0 b1 b2 b3
     p2_01 p2_02 p2_03 p2_12 p2_13 p2_23
     p1_01 p1_02 p1_03 p1_12 p1_13 p1_23 : ℕ)
    (a0' a1' a2' a3' b0' b1' b2' b3' b12' b13' b23' : ℕ)
    (hstep : m4_step_ok_c0 ur2 u3 u2 u1 a0 a1 a2 a3 b0 b1 b2 b3
      p2_01 p2_02 p2_03 p2_12 p2_13 p2_23 p1_01 p1_02 p1_03 p1_12 p1_13 p1_23) :
    let t0_in := p2_12 + p2_13 + p2_23
    let t11 := p1_12 + p1_13 + p1_23
    let t12 := a1 + a2 + a3
    let b_sing_in := b1 + b2 + b3
    let r1_in := t11 + b_sing_in + u1
    let r2_in := u3 + t0_in + t12 + u2
    let u_sz := r2_in + r1_in
    let tier0b_sz := t0_in + u3
    let tier1_sz := tier0b_sz + t11
    let m_t11 := max_miss_m4 tier1_sz u3 tier0b_sz t11 r2_in
    let mU := max_miss_m4 u_sz u3 r2_in r1_in r2_in
    let m_t12 := if ur2 then max_miss_m4 (tier1_sz + t12) u3 (tier0b_sz + t12) t11 r2_in else mU
    let m_r1 := if ur2 then max_miss_m4 (tier1_sz + t12 + b_sing_in + u1) u3 (tier0b_sz + t12) r1_in r2_in
                else max_miss_m4 (tier0b_sz + r1_in) u3 tier0b_sz r1_in r2_in
    let base1 := p2_01 + p1_01 + a1 + p2_12 + p2_13
    let base2 := p2_02 + p1_02 + a2 + p2_12 + p2_23
    let base3 := p2_03 + p1_03 + a3 + p2_13 + p2_23
    (2 * (a0' + a1' + a2' + a3') + (b0' + b1' + b2' + b3' + b12' + b13' + b23') ≤
      2 * u3 + u2 + 2 * a0 + t12 + 2 * (p2_01 + p2_02 + p2_03) + t0_in + b0 + (p1_01 + p1_02 + p1_03) + mU) →
    ((a0' + a1' + a2' + a3') + (b0' + b1' + b2' + b3' + b12' + b13' + b23') ≤
      u3 + u2 + a0 + t12 + b0 + (p2_01 + p2_02 + p2_03) + t0_in + (p1_01 + p1_02 + p1_03) + m_r1) →
    (a0' + a1' + a2' + a3' ≤
      if ur2 then u3 + a0 + (p2_01 + p2_02 + p2_03) + min t12 m_t12 + min u2 mU
      else u3 + a0 + (p2_01 + p2_02 + p2_03) + min (t12 + u2) mU) →
    (a0' ≤ u3 + a0 + min u2 mU) →
    (a1' ≤ p2_01 + min a1 m_t12) →
    (a2' ≤ p2_02 + min a2 m_t12) →
    (a3' ≤ p2_03 + min a3 m_t12) →
    (a1' + a2' + a3' ≤ (p2_01 + p2_02 + p2_03) + min t12 m_t12) →
    (a1' + a2' ≤ p2_01 + p2_02 + min (a1 + a2) m_t12) →
    (a1' + a3' ≤ p2_01 + p2_03 + min (a1 + a3) m_t12) →
    (a2' + a3' ≤ p2_02 + p2_03 + min (a2 + a3) m_t12) →
    (b12' ≤ p2_12 + min p1_12 m_t11) →
    (b13' ≤ p2_13 + min p1_13 m_t11) →
    (b23' ≤ p2_23 + min p1_23 m_t11) →
    (b12' + b13' + b23' ≤ t0_in + min t11 m_t11) →
    (b0 + u2 ≤ b0' + min u2 mU) →
    (u3 + a0 + b0 + u2 + t0_in ≤ a0' + b0' + (b12' + b13' + b23')) →
    (a1' + b1' + b12' + b13' ≤ base1 + min (min (b1 + (p1_12 + p1_13)) m_r1) (min b1 m_r1 + min (p1_12 + p1_13) m_t11)) →
    (a2' + b2' + b12' + b23' ≤ base2 + min (min (b2 + (p1_12 + p1_23)) m_r1) (min b2 m_r1 + min (p1_12 + p1_23) m_t11)) →
    (a3' + b3' + b13' + b23' ≤ base3 + min (min (b3 + (p1_13 + p1_23)) m_r1) (min b3 m_r1 + min (p1_13 + p1_23) m_t11)) →
    ((a1' + b1' + b12' + b13') + (a2' + b2' + b12' + b23') ≤ base1 + base2 + m_r1 + min p1_12 m_t11) →
    ((a1' + b1' + b12' + b13') + (a3' + b3' + b13' + b23') ≤ base1 + base3 + m_r1 + min p1_13 m_t11) →
    ((a2' + b2' + b12' + b23') + (a3' + b3' + b13' + b23') ≤ base2 + base3 + m_r1 + min p1_23 m_t11) →
    (b2' + b12' ≤ p1_02 + a2 + p2_12 + min (min (b2 + p1_12) m_r1) (min b2 m_r1 + min p1_12 m_t11)) →
    (b3' + b13' ≤ p1_03 + a3 + p2_13 + min (min (b3 + p1_13) m_r1) (min b3 m_r1 + min p1_13 m_t11)) →
    (b1' + b12' ≤ p1_01 + a1 + p2_12 + min (min (b1 + p1_12) m_r1) (min b1 m_r1 + min p1_12 m_t11)) →
    (b3' + b23' ≤ p1_03 + a3 + p2_23 + min (min (b3 + p1_23) m_r1) (min b3 m_r1 + min p1_23 m_t11)) →
    (b1' + b13' ≤ p1_01 + a1 + p2_13 + min (min (b1 + p1_13) m_r1) (min b1 m_r1 + min p1_13 m_t11)) →
    (b2' + b23' ≤ p1_02 + a2 + p2_23 + min (min (b2 + p1_23) m_r1) (min b2 m_r1 + min p1_23 m_t11)) →
    m3_good_any a0' a1' a2' a3' b0' b1' b2' b3' b12' b13' b23' = true := by
  intro t0_in t11 t12 b_sing_in r1_in r2_in u_sz tier0b_sz tier1_sz m_t11 mU m_t12 m_r1 base1 base2 base3
    hsr'_le hn'_le hsrn'_le hA0'_le hA1'_le hA2'_le hA3'_le hr2s'_le hA12'_le hA13'_le hA23'_le
    hB12'_le hB13'_le hB23'_le hr12'_le hB0'_ge ha0b0_ge
    hs1'_le hs2'_le hs3'_le hs12_sum hs13_sum hs23_sum
    h2_12 h3_13 h1_12 h3_23 h1_13 h2_23
  dsimp only [m4_step_ok_c0] at hstep
  have hstep2 := hstep.2
  clear hstep
  dsimp only [m_t11, mU, m_t12, m_r1, u_sz, tier1_sz, tier0b_sz, r2_in, r1_in, b_sing_in, t12, t11, t0_in, base1, base2, base3] at *
  generalize hmU  : max_miss_m4 (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2 + (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)) u3 (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1) (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) = gmU at *
  generalize hm11 : max_miss_m4 (p2_12 + p2_13 + p2_23 + u3 + (p1_12 + p1_13 + p1_23)) u3 (p2_12 + p2_13 + p2_23 + u3) (p1_12 + p1_13 + p1_23) (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) = gm11 at *
  generalize hm12 : (if ur2 = true then max_miss_m4 (p2_12 + p2_13 + p2_23 + u3 + (p1_12 + p1_13 + p1_23) + (a1 + a2 + a3)) u3 (p2_12 + p2_13 + p2_23 + u3 + (a1 + a2 + a3)) (p1_12 + p1_13 + p1_23) (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) else gmU) = gm12 at *
  generalize hmr1 : (if ur2 = true then max_miss_m4 (p2_12 + p2_13 + p2_23 + u3 + (p1_12 + p1_13 + p1_23) + (a1 + a2 + a3) + (b1 + b2 + b3) + u1) u3 (p2_12 + p2_13 + p2_23 + u3 + (a1 + a2 + a3)) (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1) (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) else max_miss_m4 (p2_12 + p2_13 + p2_23 + u3 + (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)) u3 (p2_12 + p2_13 + p2_23 + u3) (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1) (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2)) = gmr1 at *
  clear hmU hm11 hm12 hmr1
  have hmin0 :
      ((p2_01 + p1_01 + a1 + p2_12 + p2_13) + min (min (b1 + (p1_12 + p1_13)) gmr1) (min b1 gmr1 + min (p1_12 + p1_13) gm11) ≤ 0 ∨
       (p2_02 + p1_02 + a2 + p2_12 + p2_23) + min (min (b2 + (p1_12 + p1_23)) gmr1) (min b2 gmr1 + min (p1_12 + p1_23) gm11) ≤ 0 ∨
       (p2_03 + p1_03 + a3 + p2_13 + p2_23) + min (min (b3 + (p1_13 + p1_23)) gmr1) (min b3 gmr1 + min (p1_13 + p1_23) gm11) ≤ 0 ∨
       (p2_01 + p1_01 + a1 + p2_12 + p2_13) + (p2_02 + p1_02 + a2 + p2_12 + p2_23) + gmr1 + min p1_12 gm11 ≤ 1 ∨
       (p2_01 + p1_01 + a1 + p2_12 + p2_13) + (p2_03 + p1_03 + a3 + p2_13 + p2_23) + gmr1 + min p1_13 gm11 ≤ 1 ∨
       (p2_02 + p1_02 + a2 + p2_12 + p2_23) + (p2_03 + p1_03 + a3 + p2_13 + p2_23) + gmr1 + min p1_23 gm11 ≤ 1) →
      (a1' + b1' + b12' + b13' = 0 ∨
       a2' + b2' + b12' + b23' = 0 ∨
       a3' + b3' + b13' + b23' = 0) := by
    intro h; rcases h with h | h | h | h | h | h
    · left; linarith only [hs1'_le, h]
    · right; left; linarith only [hs2'_le, h]
    · right; right; linarith only [hs3'_le, h]
    · by_cases h0 : a1' + b1' + b12' + b13' = 0; exact Or.inl h0; exact Or.inr (Or.inl (by clear * - hs12_sum h h0; omega))
    · by_cases h0 : a1' + b1' + b12' + b13' = 0; exact Or.inl h0; exact Or.inr (Or.inr (by clear * - hs13_sum h h0; omega))
    · by_cases h0 : a2' + b2' + b12' + b23' = 0; exact Or.inr (Or.inl h0); exact Or.inr (Or.inr (by clear * - hs23_sum h h0; omega))
  rcases hstep2 with hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6
  · rcases hbr0 with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
    refine br0_implies_good_any _ _ _ _ _ _ _ _ _ _ _
      (by linarith only [hsr'_le, c1]) (by linarith only [hn'_le, c2])
      (by linarith only [hsrn'_le, c3])
      (max_le (by linarith only [hs1'_le, c4]) (max_le (by linarith only [hs2'_le, c5]) (by linarith only [hs3'_le, c6])))
      (by linarith only [hr2s'_le, c7]) (by linarith only [hr12'_le, hr2s'_le, c8]) (hmin0 c9)
  · rcases hbr1 with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
    apply inv3_v6b_implies_good_any
    dsimp only [inv3_v6b]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne]
    refine ⟨⟨⟨by linarith only [hsr'_le, c1], by linarith only [hn'_le, c2]⟩,
      max_le (by linarith only [hs1'_le, c3]) (max_le (by linarith only [hs2'_le, c4]) (by linarith only [hs3'_le, c5]))⟩,
      Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨by linarith only [hr2s'_le, c6], by linarith only [hr12'_le, c7]⟩, ?_⟩, ?_⟩)))⟩
    · rcases c8 with h8 | hr1 | hr0
      · exact Or.inl (Or.inl (by linarith only [hsr'_le, h8]))
      · exact Or.inl (Or.inr (by linarith only [hr12'_le, hr1]))
      · exact Or.inr (by linarith only [hr2s'_le, hr0])
    · rcases c9 with h8 | hmz | h3
      · exact Or.inl (Or.inl (by linarith only [hsr'_le, h8]))
      · have hz := hmin0 hmz; exact Or.inr (by rcases hz with h | h | h <;> (clear * - h; omega))
      · by_cases h9 : 2 * (a0' + a1' + a2' + a3') + (b0' + b1' + b2' + b3' + b12' + b13' + b23') = 9
        · exact Or.inl (Or.inr (by linarith only [hsrn'_le, h3, h9]))
        · exact Or.inl (Or.inl h9)
  · rcases hbr2 with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
    apply inv3_v6b_implies_good_any
    dsimp only [inv3_v6b]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne]
    have hmax3 : max (a1' + b1' + b12' + b13') (max (a2' + b2' + b12' + b23') (a3' + b3' + b13' + b23')) ≤ 3 :=
      max_le (by linarith only [hs1'_le, c3]) (max_le (by linarith only [hs2'_le, c4]) (by linarith only [hs3'_le, c5]))
    by_cases hr2s2 : a1' + a2' + a3' = 2
    · exact ⟨⟨⟨by linarith only [hsr'_le, c1], by linarith only [hn'_le, c2]⟩, hmax3.trans (by decide)⟩,
        Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨⟨⟨⟨⟨hr2s2, by linarith only [hsr'_le, c1]⟩, hmax3⟩,
          by linarith only [hr12'_le, c7]⟩, by linarith only [hA23'_le, hB23'_le, c10]⟩,
          by linarith only [hA13'_le, hB13'_le, c9]⟩, by linarith only [hA12'_le, hB12'_le, c8]⟩)))⟩
    · exact ⟨⟨⟨by linarith only [hsr'_le, c1], by linarith only [hn'_le, c2]⟩, hmax3.trans (by decide)⟩,
        Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨by clear * - hr2s'_le c6 hr2s2; omega, by linarith only [hr12'_le, c7]⟩,
          Or.inl (Or.inl (by linarith only [hsr'_le, c1]))⟩, Or.inl (Or.inl (by linarith only [hsr'_le, c1]))⟩)))⟩
  · rcases hbr3 with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
    apply inv3_v6b_implies_good_any
    dsimp only [inv3_v6b]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne]
    have hmax3 : max (a1' + b1' + b12' + b13') (max (a2' + b2' + b12' + b23') (a3' + b3' + b13' + b23')) ≤ 3 :=
      max_le (by linarith only [hs1'_le, c3]) (max_le (by linarith only [hs2'_le, c4]) (by linarith only [hs3'_le, c5]))
    by_cases hr2s2 : a1' + a2' + a3' = 2
    · by_cases hsr8 : 2 * (a0' + a1' + a2' + a3') + (b0' + b1' + b2' + b3' + b12' + b13' + b23') = 8
      · refine ⟨⟨⟨by linarith only [hsr'_le, c1], by linarith only [hn'_le, c2]⟩, hmax3.trans (by decide)⟩,
          Or.inl (Or.inl (Or.inr ⟨⟨⟨⟨⟨hr2s2, hsr8⟩, by linarith only [hr12'_le, c7]⟩, hmax3⟩,
            by linarith only [ha0b0_ge, c8]⟩, ?_⟩))⟩
        rcases c9 with ⟨ha2, ha3, hb23, hc⟩ | ⟨ha1, ha3, hb13, hc⟩ | ⟨ha1, ha2, hb12, hc⟩
        · refine Or.inl (Or.inl ⟨⟨by linarith only [hA2'_le, hA3'_le, ha2, ha3, hr2s2], by linarith only [hB23'_le, hb23]⟩, ?_⟩)
          rcases hc with h | ⟨hb, hr, hs2, hs3⟩
          · exact Or.inl (by linarith only [hs1'_le, h, hA2'_le, hA3'_le, ha2, ha3, hr2s2])
          · exact Or.inr ⟨⟨by linarith only [hB0'_ge, hb], by linarith only [hr12'_le, hr]⟩,
              max_le (by linarith only [hs2'_le, hs2]) (by linarith only [hs3'_le, hs3])⟩
        · refine Or.inl (Or.inr ⟨⟨by linarith only [hA1'_le, hA3'_le, ha1, ha3, hr2s2], by linarith only [hB13'_le, hb13]⟩, ?_⟩)
          rcases hc with h | ⟨hb, hr, hs1, hs3⟩
          · exact Or.inl (by linarith only [hs2'_le, h, hA1'_le, hA3'_le, ha1, ha3, hr2s2])
          · exact Or.inr ⟨⟨by linarith only [hB0'_ge, hb], by linarith only [hr12'_le, hr]⟩,
              max_le (by linarith only [hs1'_le, hs1]) (by linarith only [hs3'_le, hs3])⟩
        · refine Or.inr ⟨⟨by linarith only [hA1'_le, hA2'_le, ha1, ha2, hr2s2], by linarith only [hB12'_le, hb12]⟩, ?_⟩
          rcases hc with h | ⟨hb, hr, hs1, hs2⟩
          · exact Or.inl (by linarith only [hs3'_le, h, hA1'_le, hA2'_le, ha1, ha2, hr2s2])
          · exact Or.inr ⟨⟨by linarith only [hB0'_ge, hb], by linarith only [hr12'_le, hr]⟩,
              max_le (by linarith only [hs1'_le, hs1]) (by linarith only [hs2'_le, hs2])⟩
      · exact ⟨⟨⟨by linarith only [hsr'_le, c1], by linarith only [hn'_le, c2]⟩, hmax3.trans (by decide)⟩,
          Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨⟨⟨⟨⟨hr2s2, by clear * - hsr'_le c1 hsr8; omega⟩, hmax3⟩,
            by linarith only [hr12'_le, c7]⟩, by linarith only [hr2s'_le, hr12'_le, c6, c7]⟩,
            by linarith only [hr2s'_le, hr12'_le, c6, c7]⟩, by linarith only [hr2s'_le, hr12'_le, c6, c7]⟩)))⟩
    · exact ⟨⟨⟨by linarith only [hsr'_le, c1], by linarith only [hn'_le, c2]⟩, hmax3.trans (by decide)⟩,
        Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨by clear * - hr2s'_le c6 hr2s2; omega, by linarith only [hr12'_le, c7]⟩,
          Or.inl (Or.inl (by linarith only [hsr'_le, c1]))⟩, Or.inl (Or.inl (by linarith only [hsr'_le, c1]))⟩)))⟩
  · rcases hbr4 with ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
    apply inv3_v6b_implies_good_any
    dsimp only [inv3_v6b]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne]
    have hmax2 : max (a1' + b1' + b12' + b13') (max (a2' + b2' + b12' + b23') (a3' + b3' + b13' + b23')) ≤ 2 :=
      max_le (by linarith only [hs1'_le, c3]) (max_le (by linarith only [hs2'_le, c4]) (by linarith only [hs3'_le, c5]))
    by_cases hr2s2 : a1' + a2' + a3' = 2
    · by_cases hsr8 : 2 * (a0' + a1' + a2' + a3') + (b0' + b1' + b2' + b3' + b12' + b13' + b23') = 8
      · exact ⟨⟨⟨by linarith only [hsr'_le, c1], by linarith only [hn'_le, c2]⟩, hmax2.trans (by decide)⟩,
          Or.inl (Or.inr ⟨⟨⟨⟨hr2s2, hsr8⟩, by linarith only [hr12'_le, c7]⟩, hmax2⟩, by linarith only [hB0'_ge, c8]⟩)⟩
      · exact ⟨⟨⟨by linarith only [hsr'_le, c1], by linarith only [hn'_le, c2]⟩, hmax2.trans (by decide)⟩,
          Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨⟨⟨⟨⟨hr2s2, by clear * - hsr'_le c1 hsr8; omega⟩, hmax2.trans (by decide)⟩,
            by linarith only [hr12'_le, c7]⟩, by linarith only [hr2s'_le, hr12'_le, c6, c7]⟩,
            by linarith only [hr2s'_le, hr12'_le, c6, c7]⟩, by linarith only [hr2s'_le, hr12'_le, c6, c7]⟩)))⟩
    · exact ⟨⟨⟨by linarith only [hsr'_le, c1], by linarith only [hn'_le, c2]⟩, hmax2.trans (by decide)⟩,
        Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨by clear * - hr2s'_le c6 hr2s2; omega, by linarith only [hr12'_le, c7]⟩,
          Or.inl (Or.inl (by linarith only [hsr'_le, c1]))⟩, Or.inl (Or.inl (by linarith only [hsr'_le, c1]))⟩)))⟩
  · rcases hbr5 with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
    apply inv3_v6b_implies_good_any
    dsimp only [inv3_v6b]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne]
    refine ⟨⟨⟨by linarith only [hsr'_le, c1], by linarith only [hn'_le, c2]⟩,
      max_le (by linarith only [hs1'_le, c3]) (max_le (by linarith only [hs2'_le, c4]) (by linarith only [hs3'_le, c5]))⟩,
      Or.inr ⟨⟨⟨by linarith only [hr2s'_le, c6], by linarith only [hsr'_le, c1]⟩,
        max_le (by linarith only [hB12'_le, c7]) (max_le (by linarith only [hB13'_le, c8]) (by linarith only [hB23'_le, c9]))⟩, ?_⟩⟩
    rcases c10 with h | h | h
    · have h0 : b12' = 0 := by linarith only [hB12'_le, h]
      rw [h0]; simp
    · have h0 : b13' = 0 := by linarith only [hB13'_le, h]
      rw [h0]; simp
    · have h0 : b23' = 0 := by linarith only [hB23'_le, h]
      rw [h0]; simp
  · rcases hbr6 with ⟨c1, c2, c3, c4, c5⟩
    have hA0_0 : a0' = 0 := by linarith only [hA0'_le, c3]
    have hA1_0 : a1' = 0 := by linarith only [hr2s'_le, c4]
    have hA2_0 : a2' = 0 := by linarith only [hr2s'_le, c4]
    have hA3_0 : a3' = 0 := by linarith only [hr2s'_le, c4]
    rw [hA0_0, hA1_0, hA2_0, hA3_0]
    refine br6_implies_good_any _ _ _ _ _ _ _ (by linarith only [hn'_le, c1, hA0_0, hA1_0, hA2_0, hA3_0]) ?_
    rcases c5 with ⟨hs1, hb23, h2a, h3a⟩ | ⟨hs2, hb13, h1a, h3a⟩ | ⟨hs3, hb12, h1a, h2a⟩
    · exact Or.inl ⟨by linarith only [hs1'_le, hs1, hA1_0], by linarith only [hB23'_le, hb23], by linarith only [h2_12, h2a], by linarith only [h3_13, h3a]⟩
    · exact Or.inr (Or.inl ⟨by linarith only [hs2'_le, hs2, hA2_0], by linarith only [hB13'_le, hb13], by linarith only [h1_12, h1a], by linarith only [h3_23, h3a]⟩)
    · exact Or.inr (Or.inr ⟨by linarith only [hs3'_le, hs3, hA3_0], by linarith only [hB12'_le, hb12], by linarith only [h1_13, h1a], by linarith only [h2_23, h2a]⟩)

set_option maxHeartbeats 1600000 in
/-- Execute one `m = 4` step on color `c0` (with remaining colors `c1, c2, c3` and mode `ur2`)
    whenever `m4_step_ok_c0` holds, then close the resulting `m = 3` state via `T2_close_m3_of_good_any`. -/
private lemma T2_step_m4_of_c0 (ctx : Star5K6Ctx)
    {tight2 : Finset (Fin 13)} (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (c0 c1 c2 c3 : Fin 5)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h03 : c0 ≠ c3)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (hSc0 : (ctx.S c0.castSucc).card = 6) (hSc1 : (ctx.S c1.castSucc).card = 6)
    (hSc2 : (ctx.S c2.castSucc).card = 6) (hSc3 : (ctx.S c3.castSucc).card = 6)
    (Used : Finset (Finset (Fin 13)))
    (rem : Fin 13 → ℕ)
    (hrem_eq : ∀ v ∈ ctx.Act, 1 ≤ rem v →
      rem v + (Used.filter fun e => v ∈ e).card = ctx.need0 v)
    (hrem_le3 : ∀ v ∈ ctx.Act, rem v ≤ 3)
    (h2_le_av : ∀ v ∈ ctx.Act,
      2 ≤ (if v ∈ ctx.W c0.castSucc then 1 else 0) + (if v ∈ ctx.W c1.castSucc then 1 else 0) +
          (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0))
    (hrem_le_av : ∀ v ∈ ctx.Act,
      rem v ≤ (if v ∈ ctx.W c0.castSucc then 1 else 0) + (if v ∈ ctx.W c1.castSucc then 1 else 0) +
              (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0))
    (hrem3_av4 : ∀ v ∈ ctx.Act, rem v = 3 →
      (if v ∈ ctx.W c0.castSucc then 1 else 0) + (if v ∈ ctx.W c1.castSucc then 1 else 0) +
      (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0) = 4)
    (hT0_le2 : (ctx.Act.filter fun v => 1 ≤ rem v ∧
      rem v = (if v ∈ ctx.W c0.castSucc then 1 else 0) + (if v ∈ ctx.W c1.castSucc then 1 else 0) +
              (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0)).card ≤ 2)
    (ur2 : Bool)
    (hstep :
      let ActP := ctx.Act.filter fun v => 1 ≤ rem v
      let S0 := ctx.S c0.castSucc; let S1 := ctx.S c1.castSucc
      let S2 := ctx.S c2.castSucc; let S3 := ctx.S c3.castSucc
      m4_step_ok_c0 ur2
        (ActP.filter fun v => rem v = 3).card
        (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => rem v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => rem v = 2 ∧ v ∈ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => rem v = 1 ∧ v ∈ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3).card) :
    ∃ M0 ⊆ ctx.K c0.castSucc \ Used,
      ∃ M1 ⊆ ctx.K c1.castSucc \ Used,
      ∃ M2 ⊆ ctx.K c2.castSucc \ Used,
      ∃ M3 ⊆ ctx.K c3.castSucc \ Used,
      Disjoint M0 M1 ∧ Disjoint M0 M2 ∧ Disjoint M0 M3 ∧
      Disjoint M1 M2 ∧ Disjoint M1 M3 ∧ Disjoint M2 M3 ∧
      (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ e₁ ∈ M1, ∀ e₂ ∈ M1, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ e₁ ∈ M2, ∀ e₂ ∈ M2, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ e₁ ∈ M3, ∀ e₂ ∈ M3, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ v ∈ ctx.Act, rem v ≤
        (if v ∈ M0.biUnion id then 1 else 0) + (if v ∈ M1.biUnion id then 1 else 0) +
        (if v ∈ M2.biUnion id then 1 else 0) + (if v ∈ M3.biUnion id then 1 else 0) := by
  let ActP := ctx.Act.filter fun v => 1 ≤ rem v
  let S0 := ctx.S c0.castSucc; let S1 := ctx.S c1.castSucc
  let S2 := ctx.S c2.castSucc; let S3 := ctx.S c3.castSucc
  let av4 : Fin 13 → ℕ := fun v =>
    (if v ∈ ctx.W c0.castSucc then 1 else 0) + (if v ∈ ctx.W c1.castSucc then 1 else 0) +
    (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0)
  let U3 := ActP.filter fun v => rem v = 3
  let U2 := ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3
  let U1 := ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3
  let A0 := ActP.filter fun v => rem v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3
  let A1 := ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3
  let A2 := ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3
  let A3 := ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3
  let B0 := ActP.filter fun v => rem v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3
  let B1 := ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3
  let B2 := ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3
  let B3 := ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3
  let P2_01 := ActP.filter fun v => rem v = 2 ∧ v ∈ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3
  let P2_02 := ActP.filter fun v => rem v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3
  let P2_03 := ActP.filter fun v => rem v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3
  let P2_12 := ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3
  let P2_13 := ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3
  let P2_23 := ActP.filter fun v => rem v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3
  let P1_01 := ActP.filter fun v => rem v = 1 ∧ v ∈ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3
  let P1_02 := ActP.filter fun v => rem v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3
  let P1_03 := ActP.filter fun v => rem v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3
  let P1_12 := ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3
  let P1_13 := ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3
  let P1_23 := ActP.filter fun v => rem v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3
  have hW_iff : ∀ c : Fin 6, ∀ v : Fin 13, v ∈ ctx.W c ↔ v ∉ ctx.S c := fun c v => by
    simp only [Star5K6Ctx.W, mem_sdiff, mem_univ, true_and]
  have hav_eq : ∀ v : Fin 13, av4 v =
      (if v ∉ S0 then 1 else 0) + (if v ∉ S1 then 1 else 0) +
      (if v ∉ S2 then 1 else 0) + (if v ∉ S3 then 1 else 0) := fun v => by
    dsimp only [av4, S0, S1, S2, S3]
    simp only [hW_iff]
  have hno3S : ∀ v ∈ ctx.Act,
      (if v ∈ S0 then 1 else 0) + (if v ∈ S1 then 1 else 0) +
      (if v ∈ S2 then 1 else 0) + (if v ∈ S3 then 1 else 0) ≤ 2 := fun v hvA => by
    have h2 : 2 ≤ av4 v := h2_le_av v hvA
    rw [hav_eq v] at h2
    by_cases h0 : v ∈ S0 <;> by_cases h1 : v ∈ S1 <;> by_cases h2' : v ∈ S2 <;> by_cases h3 : v ∈ S3 <;>
      simp only [h0, h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at h2 ⊢ <;> omega
  have hU3_notS : ∀ v ∈ U3, v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3 := fun v hv => by
    have hvP := (mem_filter.mp hv).1; have hvA := (mem_filter.mp hvP).1; have hr3 := (mem_filter.mp hv).2
    have h4 := hrem3_av4 v hvA hr3; change av4 v = 4 at h4; rw [hav_eq] at h4
    by_cases h0 : v ∈ S0 <;> by_cases h1 : v ∈ S1 <;> by_cases h2' : v ∈ S2 <;> by_cases h3 : v ∈ S3 <;>
      simp only [h0, h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at h4 <;>
      first | exact ⟨h0, h1, h2', h3⟩ | omega
  -- Graph setup on W c0
  let W0 := ctx.W c0.castSucc
  have hW0_7 : W0.card = 7 := by
    change (univ \ ctx.S c0.castSucc).card = 7
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSc0]
  let E0 := ctx.K c0.castSucc \ Used
  have hE0_2 : ∀ e ∈ E0, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2
  have hE0_W : ∀ e ∈ E0, e ⊆ W0 := fun e he x hxe =>
    mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp he).1).2 hxe hS⟩
  let U := ActP ∩ W0
  have hUW : U ⊆ W0 := inter_subset_right
  have hU_rem1 : ∀ x ∈ U, 1 ≤ rem x := fun x hx => (mem_filter.mp (mem_inter.mp hx).1).2
  have hU_rem_av : ∀ x ∈ U, rem x ≤ av4 x := fun x hx => hrem_le_av x (mem_filter.mp (mem_inter.mp hx).1).1
  have hU_deg : ∀ x ∈ U, rem x + 1 ≤ (E0.filter fun e => x ∈ e).card := fun x hx => by
    have hxP := (mem_inter.mp hx).1; have hxA := (mem_filter.mp hxP).1; have hxW := (mem_inter.mp hx).2
    have hK := ctx.deg_K_small_ge_need0_add_one hOA c0 (le_of_eq hSc0) x hxA (mem_sdiff.mp hxW).2 (by have h1x := (mem_filter.mp hxP).2; have := hrem_eq x hxA h1x; omega)
    have hE_sp : (E0.filter fun e => x ∈ e).card + ((ctx.K c0.castSucc ∩ Used).filter fun e => x ∈ e).card =
        ((ctx.K c0.castSucc).filter fun e => x ∈ e).card := by
      have hdj : Disjoint (E0.filter fun e => x ∈ e) ((ctx.K c0.castSucc ∩ Used).filter fun e => x ∈ e) :=
        disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_inter.mp (mem_filter.mp h2).1).2
      rw [← card_union_of_disjoint hdj]; congr 1; ext e; simp only [E0, mem_union, mem_filter, mem_sdiff, mem_inter]
      tauto
    have hKU_le : ((ctx.K c0.castSucc ∩ Used).filter fun e => x ∈ e).card ≤ (Used.filter fun e => x ∈ e).card :=
      card_le_card fun e he => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp he).1).2, (mem_filter.mp he).2⟩
    have hreq := hrem_eq x hxA (mem_filter.mp hxP).2
    omega
  -- Exact tier identifications inside U
  let T0 := U.filter fun x => rem x = av4 x
  let U3f := U.filter fun x => 3 ≤ rem x
  let T1_1 := U.filter fun x => rem x = 1 ∧ av4 x = 2
  let T1_2 := U.filter fun x => rem x = 2 ∧ av4 x = 3
  let U1f := U.filter fun x => rem x = 1
  have hT0_eq : T0 = P2_12 ∪ P2_13 ∪ P2_23 := by
    ext v; simp only [T0, U, P2_12, P2_13, P2_23, mem_filter, mem_inter, mem_union, W0, hW_iff]
    constructor
    · rintro ⟨⟨hvP, hv0⟩, hEq⟩
      have hv0' : v ∉ S0 := hv0
      have hvA := (mem_filter.mp hvP).1; have hr1 := (mem_filter.mp hvP).2; have hr3 := hrem_le3 v hvA
      have h2a : 2 ≤ av4 v := h2_le_av v hvA; have hav := hav_eq v
      have hEq' : rem v = av4 v := hEq
      by_cases h1 : v ∈ S1 <;> by_cases h2' : v ∈ S2 <;> by_cases h3 : v ∈ S3
      · have := hno3S v hvA; simp only [hv0', h1, h2', h3, ↓reduceIte] at this; omega
      · refine Or.inl (Or.inl ⟨hvP, ?_, hv0', h1, h2', h3⟩)
        simp only [hv0', h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hav; omega
      · refine Or.inl (Or.inr ⟨hvP, ?_, hv0', h1, h2', h3⟩)
        simp only [hv0', h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hav; omega
      · exfalso; simp only [hv0', h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hav
        have hr3_v : rem v = 3 := by omega
        have h4 := hrem3_av4 v hvA hr3_v; change av4 v = 4 at h4; omega
      · refine Or.inr ⟨hvP, ?_, hv0', h1, h2', h3⟩
        simp only [hv0', h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hav; omega
      · exfalso; simp only [hv0', h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hav
        have hr3_v : rem v = 3 := by omega
        have h4 := hrem3_av4 v hvA hr3_v; change av4 v = 4 at h4; omega
      · exfalso; simp only [hv0', h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hav
        have hr3_v : rem v = 3 := by omega
        have h4 := hrem3_av4 v hvA hr3_v; change av4 v = 4 at h4; omega
      · exfalso; simp only [hv0', h1, h2', h3, not_false_eq_true, ↓reduceIte] at hav; omega
    · rintro ((⟨hvP, hr2, hv0, h1, h2', h3⟩ | ⟨hvP, hr2, hv0, h1, h2', h3⟩) | ⟨hvP, hr2, hv0, h1, h2', h3⟩) <;>
        (have hav := hav_eq v; simp only [hv0, h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hav;
         exact ⟨⟨hvP, hv0⟩, by change rem v = av4 v; omega⟩)
  have hT0_cov : T0.card ≤ 2 ∨ (T0.card = 3 ∧ ∃ x ∈ T0, 2 ≤ rem x) ∨
      (T0.card = 4 ∧ (∃ x ∈ T0, 3 ≤ rem x) ∧ 2 ≤ (T0.filter fun x => 2 ≤ rem x).card) := by
    left; refine (card_le_card ?_).trans hT0_le2
    intro v hv; obtain ⟨hvU, heq⟩ := mem_filter.mp hv; obtain ⟨hvP, _⟩ := mem_inter.mp hvU
    exact mem_filter.mpr ⟨(mem_filter.mp hvP).1, (mem_filter.mp hvP).2, heq⟩
  have hU3f_eq : U3f = U3 := by
    ext v; simp only [U3f, U3, U, mem_filter, mem_inter, W0, hW_iff]
    constructor
    · rintro ⟨⟨hvP, _⟩, h3⟩; exact ⟨hvP, by have := hrem_le3 v (mem_filter.mp hvP).1; omega⟩
    · rintro ⟨hvP, h3⟩; exact ⟨⟨hvP, (hU3_notS v (mem_filter.mpr ⟨hvP, h3⟩)).1⟩, by omega⟩
  have hT11_eq : T1_1 = P1_12 ∪ P1_13 ∪ P1_23 := by
    ext v; simp only [T1_1, U, P1_12, P1_13, P1_23, mem_filter, mem_inter, mem_union, W0, hW_iff]
    constructor
    · rintro ⟨⟨hvP, hv0⟩, hr1, hav2⟩
      have hv0' : v ∉ S0 := hv0
      have hav2' : av4 v = 2 := hav2
      have hav := hav_eq v
      by_cases h1 : v ∈ S1 <;> by_cases h2' : v ∈ S2 <;> by_cases h3 : v ∈ S3 <;>
        simp only [hv0', h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hav
      all_goals try omega
      · exact Or.inl (Or.inl ⟨hvP, hr1, hv0', h1, h2', h3⟩)
      · exact Or.inl (Or.inr ⟨hvP, hr1, hv0', h1, h2', h3⟩)
      · exact Or.inr ⟨hvP, hr1, hv0', h1, h2', h3⟩
    · rintro ((⟨hvP, hr1, hv0, h1, h2', h3⟩ | ⟨hvP, hr1, hv0, h1, h2', h3⟩) | ⟨hvP, hr1, hv0, h1, h2', h3⟩) <;>
        (have hav := hav_eq v; simp only [hv0, h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hav;
         exact ⟨⟨hvP, hv0⟩, hr1, by change av4 v = 2; omega⟩)
  have hT12_eq : T1_2 = A1 ∪ A2 ∪ A3 := by
    ext v; simp only [T1_2, U, A1, A2, A3, mem_filter, mem_inter, mem_union, W0, hW_iff]
    constructor
    · rintro ⟨⟨hvP, hv0⟩, hr2, hav3⟩
      have hv0' : v ∉ S0 := hv0
      have hav3' : av4 v = 3 := hav3
      have hav := hav_eq v
      by_cases h1 : v ∈ S1 <;> by_cases h2' : v ∈ S2 <;> by_cases h3 : v ∈ S3 <;>
        simp only [hv0', h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hav
      all_goals try omega
      · exact Or.inl (Or.inl ⟨hvP, hr2, hv0', h1, h2', h3⟩)
      · exact Or.inl (Or.inr ⟨hvP, hr2, hv0', h1, h2', h3⟩)
      · exact Or.inr ⟨hvP, hr2, hv0', h1, h2', h3⟩
    · rintro ((⟨hvP, hr2, hv0, h1, h2', h3⟩ | ⟨hvP, hr2, hv0, h1, h2', h3⟩) | ⟨hvP, hr2, hv0, h1, h2', h3⟩) <;>
        (have hav := hav_eq v; simp only [hv0, h1, h2', h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hav;
         exact ⟨⟨hvP, hv0⟩, hr2, by change av4 v = 3; omega⟩)
  have hU1f_eq : U1f = T1_1 ∪ B1 ∪ B2 ∪ B3 ∪ U1 := by
    ext v; rw [hT11_eq]
    simp only [U1f, U, P1_12, P1_13, P1_23, B1, B2, B3, U1, mem_filter, mem_inter, mem_union, W0, hW_iff]
    constructor
    · rintro ⟨⟨hvP, hv0⟩, hr1⟩
      have hv0' : v ∉ S0 := hv0
      have hvA := (mem_filter.mp hvP).1; have hle2 := hno3S v hvA
      by_cases h1 : v ∈ S1 <;> by_cases h2' : v ∈ S2 <;> by_cases h3 : v ∈ S3
      · simp only [hv0', h1, h2', h3, ↓reduceIte] at hle2; omega
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hvP, hr1, hv0', h1, h2', h3⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hvP, hr1, hv0', h1, h2', h3⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hvP, hr1, hv0', h1, h2', h3⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hvP, hr1, hv0', h1, h2', h3⟩))))
      · exact Or.inl (Or.inl (Or.inr ⟨hvP, hr1, hv0', h1, h2', h3⟩))
      · exact Or.inl (Or.inr ⟨hvP, hr1, hv0', h1, h2', h3⟩)
      · exact Or.inr ⟨hvP, hr1, hv0', h1, h2', h3⟩
    · rintro ((((((h | h) | h) | h) | h) | h) | h) <;> exact ⟨⟨h.1, h.2.2.1⟩, h.2.1⟩
  have hU_eq : U = T0 ∪ U3 ∪ T1_2 ∪ U2 ∪ U1f := by
    ext v; rw [hT0_eq, hT12_eq]
    simp only [U, P2_12, P2_13, P2_23, U3, A1, A2, A3, U2, U1f, mem_filter, mem_inter, mem_union, W0, hW_iff]
    constructor
    · rintro ⟨hvP, hv0⟩
      have hv0' : v ∉ S0 := hv0
      have hvA := (mem_filter.mp hvP).1; have hr1 := (mem_filter.mp hvP).2; have hr3 := hrem_le3 v hvA
      have hle2 := hno3S v hvA
      rcases (by omega : rem v = 1 ∨ rem v = 2 ∨ rem v = 3) with hrv | hrv | hrv
      · exact Or.inr ⟨⟨hvP, hv0'⟩, hrv⟩
      · by_cases h1 : v ∈ S1 <;> by_cases h2' : v ∈ S2 <;> by_cases h3 : v ∈ S3
        · simp only [hv0', h1, h2', h3, ↓reduceIte] at hle2; omega
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hvP, hrv, hv0', h1, h2', h3⟩)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hvP, hrv, hv0', h1, h2', h3⟩)))))
        · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl ⟨hvP, hrv, hv0', h1, h2', h3⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hvP, hrv, hv0', h1, h2', h3⟩))))
        · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨hvP, hrv, hv0', h1, h2', h3⟩))))
        · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨hvP, hrv, hv0', h1, h2', h3⟩)))
        · exact Or.inl (Or.inr ⟨hvP, hrv, hv0', h1, h2', h3⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hvP, hrv⟩)))
    · rintro ((((((h | h) | h) | h) | ((h | h) | h)) | h) | h)
      · exact ⟨h.1, h.2.2.1⟩
      · exact ⟨h.1, h.2.2.1⟩
      · exact ⟨h.1, h.2.2.1⟩
      · exact ⟨h.1, (hU3_notS v (mem_filter.mpr h)).1⟩
      · exact ⟨h.1, h.2.2.1⟩
      · exact ⟨h.1, h.2.2.1⟩
      · exact ⟨h.1, h.2.2.1⟩
      · exact ⟨h.1, h.2.2.1⟩
      · exact h.1
  -- Cardinality formulas for tiers
  have hT0_card : T0.card = P2_12.card + P2_13.card + P2_23.card := by
    rw [hT0_eq, card_union_of_disjoint, card_union_of_disjoint]
    · exact disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h1).2.2.2.2.2 (mem_filter.mp h2).2.2.2.2.2
    · exact disjoint_left.mpr fun v h1 h2 => by
        rcases mem_union.mp h1 with h | h
        · exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h).2.2.2.1
        · exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h).2.2.2.1
  have hT11_card : T1_1.card = P1_12.card + P1_13.card + P1_23.card := by
    rw [hT11_eq, card_union_of_disjoint, card_union_of_disjoint]
    · exact disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h1).2.2.2.2.2 (mem_filter.mp h2).2.2.2.2.2
    · exact disjoint_left.mpr fun v h1 h2 => by
        rcases mem_union.mp h1 with h | h <;> exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h).2.2.2.1
  have hT12_card : T1_2.card = A1.card + A2.card + A3.card := by
    rw [hT12_eq, card_union_of_disjoint, card_union_of_disjoint]
    · exact disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h1).2.2.2.1
    · exact disjoint_left.mpr fun v h1 h2 => by
        rcases mem_union.mp h1 with h | h
        · exact (mem_filter.mp h).2.2.2.2.2 (mem_filter.mp h2).2.2.2.2.2
        · exact (mem_filter.mp h).2.2.2.2.2 (mem_filter.mp h2).2.2.2.2.2
  have hU1f_card : U1f.card = P1_12.card + P1_13.card + P1_23.card + (B1.card + B2.card + B3.card) + U1.card := by
    rw [hU1f_eq, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, hT11_card]
    · omega
    · exact disjoint_left.mpr fun v h1 h2 => by
        rw [hT11_eq] at h1; rcases mem_union.mp h1 with h1 | h1
        · rcases mem_union.mp h1 with h1 | h1
          · exact (mem_filter.mp h2).2.2.2.2.1 (mem_filter.mp h1).2.2.2.2.1
          · exact (mem_filter.mp h2).2.2.2.2.2 (mem_filter.mp h1).2.2.2.2.2
        · exact (mem_filter.mp h1).2.2.2.1 (mem_filter.mp h2).2.2.2.1
    · exact disjoint_left.mpr fun v h1 h2 => by
        rcases mem_union.mp h1 with h1 | h1
        · rw [hT11_eq] at h1; rcases mem_union.mp h1 with h1 | h1
          · rcases mem_union.mp h1 with h1 | h1
            · exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h1).2.2.2.1
            · exact (mem_filter.mp h1).2.2.2.2.1 (mem_filter.mp h2).2.2.2.2.1
          · exact (mem_filter.mp h2).2.2.2.2.2 (mem_filter.mp h1).2.2.2.2.2
        · exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h1).2.2.2.1
    · exact disjoint_left.mpr fun v h1 h2 => by
        rcases mem_union.mp h1 with h1 | h1
        · rcases mem_union.mp h1 with h1 | h1
          · rw [hT11_eq] at h1; rcases mem_union.mp h1 with h1 | h1
            · rcases mem_union.mp h1 with h1 | h1
              · exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h1).2.2.2.1
              · exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h1).2.2.2.1
            · exact (mem_filter.mp h2).2.2.2.2.1 (mem_filter.mp h1).2.2.2.2.1
          · exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h1).2.2.2.1
        · exact (mem_filter.mp h2).2.2.2.2.1 (mem_filter.mp h1).2.2.2.2.1
    · exact disjoint_left.mpr fun v h1 h2 => by
        rcases mem_union.mp h1 with h1 | h1
        · rcases mem_union.mp h1 with h1 | h1
          · rcases mem_union.mp h1 with h1 | h1
            · rw [hT11_eq] at h1; rcases mem_union.mp h1 with h1 | h1
              · rcases mem_union.mp h1 with h1 | h1
                · exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h1).2.2.2.1
                · exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h1).2.2.2.1
              · exact (mem_filter.mp h2).2.2.2.2.1 (mem_filter.mp h1).2.2.2.2.1
            · exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h1).2.2.2.1
          · exact (mem_filter.mp h2).2.2.2.2.1 (mem_filter.mp h1).2.2.2.2.1
        · exact (mem_filter.mp h2).2.2.2.2.2 (mem_filter.mp h1).2.2.2.2.2
  have hUr2_eq : U.filter (fun x => 2 ≤ rem x) = T0 ∪ U3 ∪ T1_2 ∪ U2 := by
    ext v; rw [hU_eq]; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨((((h | h) | h) | h) | h), h2⟩
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · have := (mem_filter.mp h).2; omega
    · rintro (((h | h) | h) | h)
      · rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h
        · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (hT0_eq ▸ mem_union_left _ (mem_union_left _ h))))), by have := (mem_filter.mp h).2.1; omega⟩
        · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (hT0_eq ▸ mem_union_left _ (mem_union_right _ h))))), by have := (mem_filter.mp h).2.1; omega⟩
        · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (hT0_eq ▸ mem_union_right _ h)))), by have := (mem_filter.mp h).2.1; omega⟩
      · exact ⟨Or.inl (Or.inl (Or.inl (Or.inr h))), by have := (mem_filter.mp h).2; omega⟩
      · exact ⟨Or.inl (Or.inl (Or.inr h)), by have := (mem_filter.mp h).2.1; omega⟩
      · exact ⟨Or.inl (Or.inr h), by have := (mem_filter.mp h).2.1; omega⟩
  have hUr2_card : (U.filter fun x => 2 ≤ rem x).card = U3.card + (P2_12.card + P2_13.card + P2_23.card) + (A1.card + A2.card + A3.card) + U2.card := by
    rw [hUr2_eq, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, hT0_card, hT12_card]
    · omega
    · exact disjoint_left.mpr fun v h1 h2 => by
        rw [hT0_eq] at h1; have h3 := (mem_filter.mp h2).2
        have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1<;> (have := (mem_filter.mp h1).2.1; omega)
    · exact disjoint_left.mpr fun v h1 h2 => by
        have h2a := (mem_filter.mp h2).2.2
        rcases mem_union.mp h1 with h1 | h1
        · have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
        · have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
    · exact disjoint_left.mpr fun v h1 h2 => by
        have h2n := (mem_filter.mp h2).2.2.2
        have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1
        · rw [hT0_eq] at h1; have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1
          · exact h2n.1 (mem_filter.mp h1).2.2.2.1
          · exact h2n.1 (mem_filter.mp h1).2.2.2.1
          · exact h2n.2.1 (mem_filter.mp h1).2.2.2.2.1
        · have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
        · rw [hT12_eq] at h1; have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1
          · exact h2n.1 (mem_filter.mp h1).2.2.2.1
          · exact h2n.2.1 (mem_filter.mp h1).2.2.2.2.1
          · exact h2n.2.2 (mem_filter.mp h1).2.2.2.2.2
  have hU_card : U.card = (U3.card + (P2_12.card + P2_13.card + P2_23.card) + (A1.card + A2.card + A3.card) + U2.card) +
      (P1_12.card + P1_13.card + P1_23.card + (B1.card + B2.card + B3.card) + U1.card) := by
    have hdj : Disjoint (U.filter fun x => 2 ≤ rem x) U1f :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hu : (U.filter fun x => 2 ≤ rem x) ∪ U1f = U := by rw [hUr2_eq, hU_eq]
    rw [← hu, card_union_of_disjoint hdj, hUr2_card, hU1f_card]
  -- Run T2_small_step (ur2 = false) or T2_small_step_r2first (ur2 = true) to get M0 and the 5 miss bounds!
  set t0_in := P2_12.card + P2_13.card + P2_23.card
  set t11 := P1_12.card + P1_13.card + P1_23.card
  set t12 := A1.card + A2.card + A3.card
  set b_sing_in := B1.card + B2.card + B3.card
  set r1_in := t11 + b_sing_in + U1.card
  set r2_in := U3.card + t0_in + t12 + U2.card
  set u_sz := r2_in + r1_in
  set tier0b_sz := t0_in + U3.card
  set tier1_sz := tier0b_sz + t11
  set m_t0b := max_miss_m4 tier0b_sz U3.card tier0b_sz 0 r2_in
  set m_t11 := max_miss_m4 tier1_sz U3.card tier0b_sz t11 r2_in
  set mU := max_miss_m4 u_sz U3.card r2_in r1_in r2_in
  set m_t12 := if ur2 then max_miss_m4 (tier1_sz + t12) U3.card (tier0b_sz + t12) t11 r2_in else mU
  set m_r1 := if ur2 then max_miss_m4 (tier1_sz + t12 + b_sing_in + U1.card) U3.card (tier0b_sz + t12) r1_in r2_in
              else max_miss_m4 (tier0b_sz + r1_in) U3.card tier0b_sz r1_in r2_in
  have hexM0 : ∃ M0 ⊆ E0, (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      T0 ⊆ M0.biUnion id ∧
      ((T0 ∪ U3) \ M0.biUnion id).card ≤ m_t0b ∧
      ((T0 ∪ U3 ∪ T1_1) \ M0.biUnion id).card ≤ m_t11 ∧
      (T1_2 \ M0.biUnion id).card ≤ m_t12 ∧
      (U1f \ M0.biUnion id).card ≤ m_r1 ∧
      (U \ M0.biUnion id).card ≤ mU := by
    have ht0b_dj : Disjoint T0 U3 := disjoint_left.mpr fun v h1 h2 => by
      rw [hT0_eq] at h1; have := (mem_filter.mp h2).2
      have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1<;> (have := (mem_filter.mp h1).2.1; omega)
    have ht0b_card : (T0 ∪ U3).card = tier0b_sz := by rw [card_union_of_disjoint ht0b_dj, hT0_card]
    have ht0b_r3 : ((T0 ∪ U3).filter fun x => 3 ≤ rem x).card = U3.card := by
      congr 1; ext v; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, h3⟩
        · rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
        · exact h
      · intro h; exact ⟨Or.inr h, by have := (mem_filter.mp h).2; omega⟩
    have ht0b_r2 : ((T0 ∪ U3).filter fun x => 2 ≤ rem x).card = tier0b_sz := by
      rw [← ht0b_card]; congr 1; ext v; simp only [mem_filter, mem_union]
      constructor
      · exact fun h => h.1
      · rintro (h | h)
        · refine ⟨Or.inl h, ?_⟩; rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
        · exact ⟨Or.inr h, by have := (mem_filter.mp h).2; omega⟩
    have ht0b_r1 : ((T0 ∪ U3).filter fun x => rem x = 1).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro v hv
      rcases mem_union.mp hv with h | h
      · rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
      · have := (mem_filter.mp h).2; omega
    have ht1_dj : Disjoint (T0 ∪ U3) T1_1 := disjoint_left.mpr fun v h1 h2 => by
      have hr1 := (mem_filter.mp h2).2.1
      rcases mem_union.mp h1 with h1 | h1
      · rw [hT0_eq] at h1; have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1<;> (have := (mem_filter.mp h1).2.1; omega)
      · have := (mem_filter.mp h1).2; omega
    have ht1_card : (T0 ∪ U3 ∪ T1_1).card = tier1_sz := by rw [card_union_of_disjoint ht1_dj, ht0b_card, hT11_card]
    have ht1_r3 : ((T0 ∪ U3 ∪ T1_1).filter fun x => 3 ≤ rem x).card = U3.card := by
      congr 1; ext v; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(h | h) | h, h3⟩
        · rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
        · exact h
        · have := (mem_filter.mp h).2.1; omega
      · intro h; exact ⟨Or.inl (Or.inr h), by have := (mem_filter.mp h).2; omega⟩
    have ht1_r2 : ((T0 ∪ U3 ∪ T1_1).filter fun x => 2 ≤ rem x).card = tier0b_sz := by
      rw [← ht0b_card]; congr 1; ext v; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(h | h) | h, h2⟩; exact Or.inl h; exact Or.inr h; have := (mem_filter.mp h).2.1; omega
      · rintro (h | h)
        · refine ⟨Or.inl (Or.inl h), ?_⟩; rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
        · exact ⟨Or.inl (Or.inr h), by have := (mem_filter.mp h).2; omega⟩
    have ht1_r1 : ((T0 ∪ U3 ∪ T1_1).filter fun x => rem x = 1).card = t11 := by
      rw [← hT11_card]; congr 1; ext v; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(h | h) | h, hr1⟩
        · rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
        · have := (mem_filter.mp h).2; omega
        · exact h
      · intro h; exact ⟨Or.inr h, (mem_filter.mp h).2.1⟩
    have hU_r3 : (U.filter fun x => 3 ≤ rem x).card = U3.card := by rw [← hU3f_eq]
    have hU_r1 : (U.filter fun x => rem x = 1).card = r1_in := hU1f_card
    cases hur2 : ur2
    · obtain ⟨M0, hM0E, hM0m, hM0_T0, hM0_tiers⟩ :=
        T2_small_step W0 hW0_7 E0 hE0_2 hE0_W rem av4 U hUW hU_rem1 hU_rem_av hU_deg hT0_cov
      have htb := hM0_tiers (T0 ∪ U3f) (mem_insert_self _ _)
      have ht1 := hM0_tiers (T0 ∪ U3f ∪ T1_1) (mem_insert_of_mem (mem_insert_self _ _))
      have ht2 := hM0_tiers (T0 ∪ U3f ∪ T1_1 ∪ U1f) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
      have htu := hM0_tiers U (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
      rw [hU3f_eq] at htb ht1 ht2
      have hm0 : ((T0 ∪ U3) \ M0.biUnion id).card ≤ m_t0b := by
        have h := card_sdiff_le_max_miss_m4 rem U (T0 ∪ U3) (M0.biUnion id) (fun x hx => hU_rem1 x (by rcases mem_union.mp hx with h | h; exact filter_subset _ _ h; exact (mem_filter.mp (hU3f_eq ▸ h)).1)) htb.1 (fun h2 => ⟨(htb.2.2 h2).2.2.1, (htb.2.2 h2).2.2.2.1, (htb.2.2 h2).2.2.2.2⟩)
        rwa [ht0b_card, ht0b_r3, ht0b_r2, ht0b_r1, hUr2_card] at h
      have hm1 : ((T0 ∪ U3 ∪ T1_1) \ M0.biUnion id).card ≤ m_t11 := by
        have h := card_sdiff_le_max_miss_m4 rem U (T0 ∪ U3 ∪ T1_1) (M0.biUnion id) (fun x hx => hU_rem1 x (by have _mu := hx; simp only [mem_union] at _mu; rcases _mu with (h | h) | h; exact filter_subset _ _ h; exact (mem_filter.mp (hU3f_eq ▸ h)).1; exact filter_subset _ _ h)) ht1.1 (fun h2 => ⟨(ht1.2.2 h2).2.2.1, (ht1.2.2 h2).2.2.2.1, (ht1.2.2 h2).2.2.2.2⟩)
        rwa [ht1_card, ht1_r3, ht1_r2, ht1_r1, hUr2_card] at h
      have hmU : (U \ M0.biUnion id).card ≤ mU := by
        have h := card_sdiff_le_max_miss_m4 rem U U (M0.biUnion id) hU_rem1 htu.1 (fun h2 => ⟨(htu.2.2 h2).2.2.1, (htu.2.2 h2).2.2.2.1, (htu.2.2 h2).2.2.2.2⟩)
        rwa [hU_card, hU_r3, hUr2_card, hU_r1] at h
      have ht2_eq : T0 ∪ U3 ∪ T1_1 ∪ U1f = (T0 ∪ U3) ∪ U1f := by
        ext v; simp only [mem_union]; constructor
        · rintro (((h | h) | h) | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h)
          exact Or.inr (mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩); exact Or.inr h
        · rintro ((h | h) | h); exact Or.inl (Or.inl (Or.inl h)); exact Or.inl (Or.inl (Or.inr h)); exact Or.inr h
      have ht2_dj : Disjoint (T0 ∪ U3) U1f := disjoint_left.mpr fun v h1 h2 => by
        have hr1 := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h1 | h1
        · rw [hT0_eq] at h1; have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1<;> (have := (mem_filter.mp h1).2.1; omega)
        · have := (mem_filter.mp h1).2; omega
      have hmr1 : (U1f \ M0.biUnion id).card ≤ m_r1 := by
        have hsub : U1f \ M0.biUnion id ⊆ (T0 ∪ U3 ∪ T1_1 ∪ U1f) \ M0.biUnion id :=
          sdiff_subset_sdiff subset_union_right Subset.rfl
        refine (card_le_card hsub).trans ?_
        have h := card_sdiff_le_max_miss_m4 rem U (T0 ∪ U3 ∪ T1_1 ∪ U1f) (M0.biUnion id)
          (fun x hx => hU_rem1 x (by rw [ht2_eq] at hx; have _mu := hx; simp only [mem_union] at _mu; rcases _mu with (h | h) | h; exact filter_subset _ _ h; exact (mem_filter.mp (hU3f_eq ▸ h)).1; exact filter_subset _ _ h))
          ht2.1 (fun h2 => ⟨(ht2.2.2 h2).2.2.1, (ht2.2.2 h2).2.2.2.1, (ht2.2.2 h2).2.2.2.2⟩)
        have hc : (T0 ∪ U3 ∪ T1_1 ∪ U1f).card = tier0b_sz + r1_in := by rw [ht2_eq, card_union_of_disjoint ht2_dj, ht0b_card, hU1f_card]
        have hr3 : ((T0 ∪ U3 ∪ T1_1 ∪ U1f).filter fun x => 3 ≤ rem x).card = U3.card := by
          rw [ht2_eq]; congr 1; ext v; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨(h | h) | h, h3⟩
            · rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
            · exact h
            · have := (mem_filter.mp h).2; omega
          · intro h; exact ⟨Or.inl (Or.inr h), by have := (mem_filter.mp h).2; omega⟩
        have hr2 : ((T0 ∪ U3 ∪ T1_1 ∪ U1f).filter fun x => 2 ≤ rem x).card = tier0b_sz := by
          rw [ht2_eq, ← ht0b_card]; congr 1; ext v; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨(h | h) | h, h2⟩; exact Or.inl h; exact Or.inr h; have := (mem_filter.mp h).2; omega
          · rintro (h | h)
            · refine ⟨Or.inl (Or.inl h), ?_⟩; rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
            · exact ⟨Or.inl (Or.inr h), by have := (mem_filter.mp h).2; omega⟩
        have hr1 : ((T0 ∪ U3 ∪ T1_1 ∪ U1f).filter fun x => rem x = 1).card = r1_in := by
          rw [ht2_eq, ← hU1f_card]; congr 1; ext v; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨(h | h) | h, hr1⟩
            · rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
            · have := (mem_filter.mp h).2; omega
            · exact h
          · intro h; exact ⟨Or.inr h, (mem_filter.mp h).2⟩
        rw [hc, hr3, hr2, hr1, hUr2_card] at h
        simpa only [m_r1, hur2, Bool.false_eq_true, ↓reduceIte] using h
      have hmt12 : (T1_2 \ M0.biUnion id).card ≤ m_t12 := by
        have h1 : (T1_2 \ M0.biUnion id).card ≤ (U \ M0.biUnion id).card :=
          card_le_card (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl)
        simpa only [m_t12, hur2, Bool.false_eq_true, ↓reduceIte] using h1.trans hmU
      exact ⟨M0, hM0E, hM0m, hM0_T0, hm0, hm1, hmt12, hmr1, hmU⟩
    · obtain ⟨M0, hM0E, hM0m, hM0_T0, hM0_tiers⟩ :=
        T2_small_step_r2first W0 hW0_7 E0 hE0_2 hE0_W rem av4 U hUW hU_rem1 hU_rem_av hU_deg hT0_cov
      have htb := hM0_tiers (T0 ∪ U3f) (mem_insert_self _ _)
      have ht1 := hM0_tiers (T0 ∪ U3f ∪ T1_1) (mem_insert_of_mem (mem_insert_self _ _))
      have ht2 := hM0_tiers (T0 ∪ U3f ∪ T1_1 ∪ T1_2) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
      have ht3 := hM0_tiers (T0 ∪ U3f ∪ T1_1 ∪ T1_2 ∪ U1f) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
      have htu := hM0_tiers U (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
      rw [hU3f_eq] at htb ht1 ht2 ht3
      have hm0 : ((T0 ∪ U3) \ M0.biUnion id).card ≤ m_t0b := by
        have h := card_sdiff_le_max_miss_m4 rem U (T0 ∪ U3) (M0.biUnion id) (fun x hx => hU_rem1 x (by rcases mem_union.mp hx with h | h; exact filter_subset _ _ h; exact (mem_filter.mp (hU3f_eq ▸ h)).1)) htb.1 (fun h2 => ⟨(htb.2.2 h2).2.2.1, (htb.2.2 h2).2.2.2.1, (htb.2.2 h2).2.2.2.2⟩)
        rwa [ht0b_card, ht0b_r3, ht0b_r2, ht0b_r1, hUr2_card] at h
      have hm1 : ((T0 ∪ U3 ∪ T1_1) \ M0.biUnion id).card ≤ m_t11 := by
        have h := card_sdiff_le_max_miss_m4 rem U (T0 ∪ U3 ∪ T1_1) (M0.biUnion id) (fun x hx => hU_rem1 x (by have _mu := hx; simp only [mem_union] at _mu; rcases _mu with (h | h) | h; exact filter_subset _ _ h; exact (mem_filter.mp (hU3f_eq ▸ h)).1; exact filter_subset _ _ h)) ht1.1 (fun h2 => ⟨(ht1.2.2 h2).2.2.1, (ht1.2.2 h2).2.2.2.1, (ht1.2.2 h2).2.2.2.2⟩)
        rwa [ht1_card, ht1_r3, ht1_r2, ht1_r1, hUr2_card] at h
      have hmU : (U \ M0.biUnion id).card ≤ mU := by
        have h := card_sdiff_le_max_miss_m4 rem U U (M0.biUnion id) hU_rem1 htu.1 (fun h2 => ⟨(htu.2.2 h2).2.2.1, (htu.2.2 h2).2.2.2.1, (htu.2.2 h2).2.2.2.2⟩)
        rwa [hU_card, hU_r3, hUr2_card, hU_r1] at h
      have ht2_dj : Disjoint (T0 ∪ U3 ∪ T1_1) T1_2 := disjoint_left.mpr fun v h1 h2 => by
        have h2v := (mem_filter.mp h2).2
        have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1
        · have := (mem_filter.mp h1).2; omega
        · have := (mem_filter.mp h1).2; omega
        · have := (mem_filter.mp h1).2.1; omega
      have ht2_card : (T0 ∪ U3 ∪ T1_1 ∪ T1_2).card = tier1_sz + t12 := by
        rw [card_union_of_disjoint ht2_dj, ht1_card, hT12_card]
      have hmt12 : (T1_2 \ M0.biUnion id).card ≤ m_t12 := by
        refine (card_le_card (sdiff_subset_sdiff (subset_union_right (s₁ := T0 ∪ U3 ∪ T1_1)) Subset.rfl)).trans ?_
        have h := card_sdiff_le_max_miss_m4 rem U (T0 ∪ U3 ∪ T1_1 ∪ T1_2) (M0.biUnion id)
          (fun x hx => hU_rem1 x (by have _mu := hx; simp only [mem_union] at _mu; rcases _mu with ((h | h) | h) | h; exact filter_subset _ _ h; exact (mem_filter.mp (hU3f_eq ▸ h)).1; exact filter_subset _ _ h; exact filter_subset _ _ h))
          ht2.1 (fun h2 => ⟨(ht2.2.2 h2).2.2.1, (ht2.2.2 h2).2.2.2.1, (ht2.2.2 h2).2.2.2.2⟩)
        have hr3 : ((T0 ∪ U3 ∪ T1_1 ∪ T1_2).filter fun x => 3 ≤ rem x).card = U3.card := by
          congr 1; ext v; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨((h | h) | h) | h, h3⟩
            · rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
            · exact h
            · have := (mem_filter.mp h).2.1; omega
            · have := (mem_filter.mp h).2.1; omega
          · intro h; exact ⟨Or.inl (Or.inl (Or.inr h)), by have := (mem_filter.mp h).2; omega⟩
        have hr2 : ((T0 ∪ U3 ∪ T1_1 ∪ T1_2).filter fun x => 2 ≤ rem x).card = tier0b_sz + t12 := by
          have hdj : Disjoint (T0 ∪ U3) T1_2 := disjoint_left.mpr fun v h1 h2 => disjoint_left.mp ht2_dj (mem_union_left _ h1) h2
          rw [← hT12_card, ← ht0b_card, ← card_union_of_disjoint hdj]; congr 1; ext v; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨((h | h) | h) | h, h2⟩; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h)
            have := (mem_filter.mp h).2.1; omega; exact Or.inr h
          · rintro ((h | h) | h)
            · refine ⟨Or.inl (Or.inl (Or.inl h)), ?_⟩; rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
            · exact ⟨Or.inl (Or.inl (Or.inr h)), by have := (mem_filter.mp h).2; omega⟩
            · exact ⟨Or.inr h, by have := (mem_filter.mp h).2.1; omega⟩
        have hr1 : ((T0 ∪ U3 ∪ T1_1 ∪ T1_2).filter fun x => rem x = 1).card = t11 := by
          rw [← hT11_card]; congr 1; ext v; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨((h | h) | h) | h, hr1⟩
            · rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
            · have := (mem_filter.mp h).2; omega
            · exact h
            · have := (mem_filter.mp h).2.1; omega
          · intro h; exact ⟨Or.inl (Or.inr h), (mem_filter.mp h).2.1⟩
        rw [ht2_card, hr3, hr2, hr1, hUr2_card] at h
        simpa only [m_t12, hur2, ↓reduceIte] using h
      have ht3_eq : T0 ∪ U3 ∪ T1_1 ∪ T1_2 ∪ U1f = (T0 ∪ U3 ∪ T1_2) ∪ U1f := by
        ext v; simp only [mem_union]; constructor
        · rintro ((((h | h) | h) | h) | h); exact Or.inl (Or.inl (Or.inl h)); exact Or.inl (Or.inl (Or.inr h))
          exact Or.inr (mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩); exact Or.inl (Or.inr h); exact Or.inr h
        · rintro (((h | h) | h) | h); exact Or.inl (Or.inl (Or.inl (Or.inl h))); exact Or.inl (Or.inl (Or.inl (Or.inr h)))
          exact Or.inl (Or.inr h); exact Or.inr h
      have ht3_dj : Disjoint (T0 ∪ U3 ∪ T1_2) U1f := disjoint_left.mpr fun v h1 h2 => by
        have hr1 := (mem_filter.mp h2).2
        have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1
        · rw [hT0_eq] at h1; have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1<;> (have := (mem_filter.mp h1).2.1; omega)
        · have := (mem_filter.mp h1).2; omega
        · have := (mem_filter.mp h1).2.1; omega
      have hmr1 : (U1f \ M0.biUnion id).card ≤ m_r1 := by
        refine (card_le_card (sdiff_subset_sdiff (subset_union_right (s₁ := T0 ∪ U3 ∪ T1_1 ∪ T1_2)) Subset.rfl)).trans ?_
        have h := card_sdiff_le_max_miss_m4 rem U (T0 ∪ U3 ∪ T1_1 ∪ T1_2 ∪ U1f) (M0.biUnion id)
          (fun x hx => hU_rem1 x (by rw [ht3_eq] at hx; have _mu := hx; simp only [mem_union] at _mu; rcases _mu with ((h | h) | h) | h; exact filter_subset _ _ h; exact (mem_filter.mp (hU3f_eq ▸ h)).1; exact filter_subset _ _ h; exact filter_subset _ _ h))
          ht3.1 (fun h2 => ⟨(ht3.2.2 h2).2.2.1, (ht3.2.2 h2).2.2.2.1, (ht3.2.2 h2).2.2.2.2⟩)
        have hdj12 : Disjoint (T0 ∪ U3) T1_2 := disjoint_left.mpr fun v h1 h2 => disjoint_left.mp ht2_dj (mem_union_left _ h1) h2
        have hc : (T0 ∪ U3 ∪ T1_1 ∪ T1_2 ∪ U1f).card = tier1_sz + t12 + b_sing_in + U1.card := by
          rw [ht3_eq, card_union_of_disjoint ht3_dj, card_union_of_disjoint hdj12, ht0b_card, hT12_card, hU1f_card]
          dsimp only [tier1_sz, t11, b_sing_in]; omega
        have hr3 : ((T0 ∪ U3 ∪ T1_1 ∪ T1_2 ∪ U1f).filter fun x => 3 ≤ rem x).card = U3.card := by
          rw [ht3_eq]; congr 1; ext v; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨((h | h) | h) | h, h3⟩
            · rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
            · exact h
            · have := (mem_filter.mp h).2.1; omega
            · have := (mem_filter.mp h).2; omega
          · intro h; exact ⟨Or.inl (Or.inl (Or.inr h)), by have := (mem_filter.mp h).2; omega⟩
        have hr2 : ((T0 ∪ U3 ∪ T1_1 ∪ T1_2 ∪ U1f).filter fun x => 2 ≤ rem x).card = tier0b_sz + t12 := by
          rw [ht3_eq, ← hT12_card, ← ht0b_card, ← card_union_of_disjoint hdj12]; congr 1; ext v; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨((h | h) | h) | h, h2⟩; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h
            have := (mem_filter.mp h).2; omega
          · rintro ((h | h) | h)
            · refine ⟨Or.inl (Or.inl (Or.inl h)), ?_⟩; rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
            · exact ⟨Or.inl (Or.inl (Or.inr h)), by have := (mem_filter.mp h).2; omega⟩
            · exact ⟨Or.inl (Or.inr h), by have := (mem_filter.mp h).2.1; omega⟩
        have hr1 : ((T0 ∪ U3 ∪ T1_1 ∪ T1_2 ∪ U1f).filter fun x => rem x = 1).card = r1_in := by
          rw [ht3_eq, ← hU1f_card]; congr 1; ext v; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨((h | h) | h) | h, hr1⟩
            · rw [hT0_eq] at h; have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h<;> (have := (mem_filter.mp h).2.1; omega)
            · have := (mem_filter.mp h).2; omega
            · have := (mem_filter.mp h).2.1; omega
            · exact h
          · intro h; exact ⟨Or.inr h, (mem_filter.mp h).2⟩
        rw [hc, hr3, hr2, hr1, hUr2_card] at h
        simpa only [m_r1, hur2, ↓reduceIte] using h
      exact ⟨M0, hM0E, hM0m, hM0_T0, hm0, hm1, hmt12, hmr1, hmU⟩
  obtain ⟨M0, hM0E, hM0m, hM0_T0, hm0_le, hm1_le, hmt12_le, hmr1_le, hmU_le⟩ := hexM0
  have hM0_sub_W0 : M0.biUnion id ⊆ W0 := fun x hx => by
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx; exact hE0_W e (hM0E he) hxe
  have hM0_disj_S0 : ∀ v ∈ S0, v ∉ M0.biUnion id := fun v hvS hm =>
    (mem_sdiff.mp (hM0_sub_W0 hm)).2 hvS
  -- Unpack hstep top-level u3_ok only inside hU3_cov so hstep stays compact
  have hU3_cov : U3 ⊆ M0.biUnion id := by
    dsimp only [m4_step_ok_c0] at hstep
    rcases hstep.1 with hu0 | hm00
    · change U3.card ≤ 0 at hu0
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hu0)]; exact empty_subset _
    · change m_t0b ≤ 0 at hm00
      have : ((T0 ∪ U3) \ M0.biUnion id).card = 0 := by linarith only [hm0_le, hm00]
      exact subset_union_right.trans (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp this))
  let rem' : Fin 13 → ℕ := fun v => rem v - (if v ∈ M0.biUnion id then 1 else 0)
  have hrem'_eq : ∀ v ∈ ctx.Act, 1 ≤ rem' v →
      rem' v + ((Used ∪ M0).filter fun e => v ∈ e).card = ctx.need0 v := by
    intro v hvA hr1'
    have hr1 : 1 ≤ rem v := by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega
    have hdj : Disjoint (Used.filter fun e => v ∈ e) (M0.filter fun e => v ∈ e) :=
      disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (hM0E (mem_filter.mp h2).1)).2 (mem_filter.mp h1).1
    have hu : (Used ∪ M0).filter (fun e => v ∈ e) = (Used.filter fun e => v ∈ e) ∪ (M0.filter fun e => v ∈ e) :=
      filter_union _ _ _
    have hM0v : (M0.filter fun e => v ∈ e).card = if v ∈ M0.biUnion id then 1 else 0 := by
      by_cases hm : v ∈ M0.biUnion id
      · rw [if_pos hm]; obtain ⟨e, he, hve⟩ := mem_biUnion.mp hm
        have hEq : M0.filter (fun e => v ∈ e) = {e} := by
          ext e'; simp only [mem_filter, mem_singleton]
          refine ⟨fun ⟨he', hve'⟩ => ?_, fun h => h ▸ ⟨he, hve⟩⟩
          by_contra hne; exact disjoint_left.mp (hM0m e' he' e he hne) hve' hve
        rw [hEq, card_singleton]
      · rw [if_neg hm, card_eq_zero, filter_eq_empty_iff]
        intro e he hve; exact hm (mem_biUnion.mpr ⟨e, he, hve⟩)
    rw [hu, card_union_of_disjoint hdj, hM0v]
    have hprev := hrem_eq v hvA hr1; dsimp only [rem']; split_ifs at hprev hr1' ⊢ <;> omega
  have hrem'_le2 : ∀ v ∈ ctx.Act, rem' v ≤ 2 := fun v hvA => by
    have h3 := hrem_le3 v hvA; dsimp only [rem']
    by_cases hv3 : rem v = 3
    · have hvM := hU3_cov (mem_filter.mpr ⟨mem_filter.mpr ⟨hvA, by omega⟩, hv3⟩)
      rw [if_pos hvM]; omega
    · split_ifs <;> omega
  have hrem'_le_av : ∀ v ∈ ctx.Act,
      rem' v ≤ (if v ∈ ctx.W c1.castSucc then 1 else 0) +
               (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0) := fun v hvA => by
    have hle := hrem_le_av v hvA; dsimp only [rem']
    by_cases hv0 : v ∈ ctx.W c0.castSucc
    · rw [if_pos hv0] at hle
      by_cases hm : v ∈ M0.biUnion id
      · rw [if_pos hm]; clear * - hle; omega
      · rw [if_neg hm]
        by_cases h1 : 1 ≤ rem v
        · by_cases heq : rem v = av4 v
          · exfalso; exact hm (hM0_T0 (mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨hvA, h1⟩, hv0⟩, heq⟩))
          · dsimp only [av4] at heq; rw [if_pos hv0] at heq; clear * - hle heq; omega
        · clear * - h1; omega
    · rw [if_neg hv0] at hle; clear * - hle; omega
  have hno_all3' : ∀ v ∈ ctx.Act, 1 ≤ rem' v → ¬ (v ∈ S1 ∧ v ∈ S2 ∧ v ∈ S3) := fun v hvA _ ⟨h1, h2, h3⟩ => by
    have := hno3S v hvA; simp only [h1, h2, h3, ↓reduceIte] at this; split_ifs at this <;> omega
  -- Define the 11 m=3 buckets for rem' on (c1, c2, c3)
  let ActP' := ctx.Act.filter fun v => 1 ≤ rem' v
  let A0' := ActP'.filter fun v => rem' v = 2 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3
  let A1' := ActP'.filter fun v => rem' v = 2 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3
  let A2' := ActP'.filter fun v => rem' v = 2 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3
  let A3' := ActP'.filter fun v => rem' v = 2 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3
  let B0' := ActP'.filter fun v => rem' v = 1 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3
  let B1' := ActP'.filter fun v => rem' v = 1 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3
  let B2' := ActP'.filter fun v => rem' v = 1 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3
  let B3' := ActP'.filter fun v => rem' v = 1 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3
  let B12' := ActP'.filter fun v => rem' v = 1 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3
  let B13' := ActP'.filter fun v => rem' v = 1 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3
  let B23' := ActP'.filter fun v => rem' v = 1 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3
  -- Exact bucket-to-bucket identities & upper bounds
  have hA0'_sub : A0' ⊆ U3 ∪ A0 ∪ (U2 \ M0.biUnion id) := fun v hv => by
    have ⟨hvP', hr2', h1, h2, h3⟩ := mem_filter.mp hv
    have hvA := (mem_filter.mp hvP').1
    have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr2'; split_ifs at hr2' <;> omega⟩
    have hr3 := hrem_le3 v hvA
    by_cases hrv3 : rem v = 3
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvP, hrv3⟩))
    · have hrv2 : rem v = 2 := by dsimp only [rem'] at hr2'; split_ifs at hr2' <;> omega
      have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr2'; rw [hrv2, if_pos hm] at hr2'; omega
      by_cases h0 : v ∈ S0
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvP, hrv2, h0, h1, h2, h3⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvP, hrv2, h0, h1, h2, h3⟩, hvnM⟩)
  have hU2_miss_le : (U2 \ M0.biUnion id).card ≤ min U2.card mU :=
    le_min (card_le_card sdiff_subset) ((card_le_card (sdiff_subset_sdiff (fun v hv => hU_eq ▸ mem_union_left _ (mem_union_right _ hv)) Subset.rfl)).trans hmU_le)
  have hA0'_le : A0'.card ≤ U3.card + A0.card + min U2.card mU :=
    (card_le_card hA0'_sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) hU2_miss_le))
  have hA1'_sub : A1' ⊆ P2_01 ∪ (A1 \ M0.biUnion id) := fun v hv => by
    have ⟨hvP', hr2', h1, h2, h3⟩ := mem_filter.mp hv; have hvA := (mem_filter.mp hvP').1
    have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr2'; split_ifs at hr2' <;> omega⟩
    have hrv2 : rem v = 2 := by
      have h3' := hrem_le3 v hvA
      by_cases hr3 : rem v = 3
      · exfalso; exact (hU3_notS v (mem_filter.mpr ⟨hvP, hr3⟩)).2.1 h1
      · dsimp only [rem'] at hr2'; split_ifs at hr2' <;> omega
    have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr2'; rw [hrv2, if_pos hm] at hr2'; omega
    by_cases h0 : v ∈ S0
    · exact mem_union_left _ (mem_filter.mpr ⟨hvP, hrv2, h0, h1, h2, h3⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvP, hrv2, h0, h1, h2, h3⟩, hvnM⟩)
  have hA2'_sub : A2' ⊆ P2_02 ∪ (A2 \ M0.biUnion id) := fun v hv => by
    have ⟨hvP', hr2', h1, h2, h3⟩ := mem_filter.mp hv; have hvA := (mem_filter.mp hvP').1
    have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr2'; split_ifs at hr2' <;> omega⟩
    have hrv2 : rem v = 2 := by
      have h3' := hrem_le3 v hvA
      by_cases hr3 : rem v = 3
      · exfalso; exact (hU3_notS v (mem_filter.mpr ⟨hvP, hr3⟩)).2.2.1 h2
      · dsimp only [rem'] at hr2'; split_ifs at hr2' <;> omega
    have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr2'; rw [hrv2, if_pos hm] at hr2'; omega
    by_cases h0 : v ∈ S0
    · exact mem_union_left _ (mem_filter.mpr ⟨hvP, hrv2, h0, h1, h2, h3⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvP, hrv2, h0, h1, h2, h3⟩, hvnM⟩)
  have hA3'_sub : A3' ⊆ P2_03 ∪ (A3 \ M0.biUnion id) := fun v hv => by
    have ⟨hvP', hr2', h1, h2, h3⟩ := mem_filter.mp hv; have hvA := (mem_filter.mp hvP').1
    have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr2'; split_ifs at hr2' <;> omega⟩
    have hrv2 : rem v = 2 := by
      have h3' := hrem_le3 v hvA
      by_cases hr3 : rem v = 3
      · exfalso; exact (hU3_notS v (mem_filter.mpr ⟨hvP, hr3⟩)).2.2.2 h3
      · dsimp only [rem'] at hr2'; split_ifs at hr2' <;> omega
    have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr2'; rw [hrv2, if_pos hm] at hr2'; omega
    by_cases h0 : v ∈ S0
    · exact mem_union_left _ (mem_filter.mpr ⟨hvP, hrv2, h0, h1, h2, h3⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvP, hrv2, h0, h1, h2, h3⟩, hvnM⟩)
  have hA1_miss : (A1 \ M0.biUnion id).card ≤ min A1.card m_t12 :=
    le_min (card_le_card sdiff_subset) ((card_le_card (sdiff_subset_sdiff (fun v hv => hT12_eq ▸ mem_union_left _ (mem_union_left _ hv)) Subset.rfl)).trans hmt12_le)
  have hA2_miss : (A2 \ M0.biUnion id).card ≤ min A2.card m_t12 :=
    le_min (card_le_card sdiff_subset) ((card_le_card (sdiff_subset_sdiff (fun v hv => hT12_eq ▸ mem_union_left _ (mem_union_right _ hv)) Subset.rfl)).trans hmt12_le)
  have hA3_miss : (A3 \ M0.biUnion id).card ≤ min A3.card m_t12 :=
    le_min (card_le_card sdiff_subset) ((card_le_card (sdiff_subset_sdiff (fun v hv => hT12_eq ▸ mem_union_right _ hv) Subset.rfl)).trans hmt12_le)
  have hA1'_le : A1'.card ≤ P2_01.card + min A1.card m_t12 := (card_le_card hA1'_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hA1_miss _))
  have hA2'_le : A2'.card ≤ P2_02.card + min A2.card m_t12 := (card_le_card hA2'_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hA2_miss _))
  have hA3'_le : A3'.card ≤ P2_03.card + min A3.card m_t12 := (card_le_card hA3'_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hA3_miss _))
  have hr2s'_le : A1'.card + A2'.card + A3'.card ≤ P2_01.card + P2_02.card + P2_03.card + min t12 m_t12 := by
    have hdj12 : Disjoint (A1 \ M0.biUnion id) (A2 \ M0.biUnion id) :=
      disjoint_left.mpr fun v h1 h2 => (mem_filter.mp (mem_sdiff.mp h2).1).2.2.2.1 (mem_filter.mp (mem_sdiff.mp h1).1).2.2.2.1
    have hdj12_3 : Disjoint ((A1 \ M0.biUnion id) ∪ (A2 \ M0.biUnion id)) (A3 \ M0.biUnion id) :=
      disjoint_left.mpr fun v h1 h2 => by
        rcases mem_union.mp h1 with h1 | h1
        · exact (mem_filter.mp (mem_sdiff.mp h1).1).2.2.2.2.2 (mem_filter.mp (mem_sdiff.mp h2).1).2.2.2.2.2
        · exact (mem_filter.mp (mem_sdiff.mp h1).1).2.2.2.2.2 (mem_filter.mp (mem_sdiff.mp h2).1).2.2.2.2.2
    have hsum : (A1 \ M0.biUnion id).card + (A2 \ M0.biUnion id).card + (A3 \ M0.biUnion id).card = (T1_2 \ M0.biUnion id).card := by
      rw [← card_union_of_disjoint hdj12, ← card_union_of_disjoint hdj12_3, hT12_eq, union_sdiff_distrib, union_sdiff_distrib]
    have h1 := (card_le_card hA1'_sub).trans (card_union_le _ _)
    have h2 := (card_le_card hA2'_sub).trans (card_union_le _ _)
    have h3 := (card_le_card hA3'_sub).trans (card_union_le _ _)
    have hm : (T1_2 \ M0.biUnion id).card ≤ min t12 m_t12 := le_min (hT12_card ▸ card_le_card sdiff_subset) hmt12_le
    linarith only [hsum, h1, h2, h3, hm]
  have hA12'_le : A1'.card + A2'.card ≤ P2_01.card + P2_02.card + min (A1.card + A2.card) m_t12 := by
    have hdj : Disjoint (A1 \ M0.biUnion id) (A2 \ M0.biUnion id) :=
      disjoint_left.mpr fun v h1 h2 => (mem_filter.mp (mem_sdiff.mp h2).1).2.2.2.1 (mem_filter.mp (mem_sdiff.mp h1).1).2.2.2.1
    have hsub : (A1 \ M0.biUnion id) ∪ (A2 \ M0.biUnion id) ⊆ T1_2 \ M0.biUnion id := by
      intro v hv; rw [hT12_eq]; rcases mem_union.mp hv with h | h
      · exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ (mem_sdiff.mp h).1), (mem_sdiff.mp h).2⟩
      · exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1), (mem_sdiff.mp h).2⟩
    have hm := le_min ((card_union_of_disjoint hdj).le.trans (Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset)))
      ((card_le_card hsub).trans hmt12_le)
    rw [card_union_of_disjoint hdj] at hm
    have h1 := (card_le_card hA1'_sub).trans (card_union_le _ _)
    have h2 := (card_le_card hA2'_sub).trans (card_union_le _ _)
    linarith only [hm, h1, h2]
  have hA13'_le : A1'.card + A3'.card ≤ P2_01.card + P2_03.card + min (A1.card + A3.card) m_t12 := by
    have hdj : Disjoint (A1 \ M0.biUnion id) (A3 \ M0.biUnion id) :=
      disjoint_left.mpr fun v h1 h2 => (mem_filter.mp (mem_sdiff.mp h2).1).2.2.2.1 (mem_filter.mp (mem_sdiff.mp h1).1).2.2.2.1
    have hsub : (A1 \ M0.biUnion id) ∪ (A3 \ M0.biUnion id) ⊆ T1_2 \ M0.biUnion id := by
      intro v hv; rw [hT12_eq]; rcases mem_union.mp hv with h | h
      · exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ (mem_sdiff.mp h).1), (mem_sdiff.mp h).2⟩
      · exact mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    have hm := le_min ((card_union_of_disjoint hdj).le.trans (Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset)))
      ((card_le_card hsub).trans hmt12_le)
    rw [card_union_of_disjoint hdj] at hm
    have h1 := (card_le_card hA1'_sub).trans (card_union_le _ _)
    have h3 := (card_le_card hA3'_sub).trans (card_union_le _ _)
    linarith only [hm, h1, h3]
  have hA23'_le : A2'.card + A3'.card ≤ P2_02.card + P2_03.card + min (A2.card + A3.card) m_t12 := by
    have hdj : Disjoint (A2 \ M0.biUnion id) (A3 \ M0.biUnion id) :=
      disjoint_left.mpr fun v h1 h2 => (mem_filter.mp (mem_sdiff.mp h2).1).2.2.2.2.1 (mem_filter.mp (mem_sdiff.mp h1).1).2.2.2.2.1
    have hsub : (A2 \ M0.biUnion id) ∪ (A3 \ M0.biUnion id) ⊆ T1_2 \ M0.biUnion id := by
      intro v hv; rw [hT12_eq]; rcases mem_union.mp hv with h | h
      · exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1), (mem_sdiff.mp h).2⟩
      · exact mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    have hm := le_min ((card_union_of_disjoint hdj).le.trans (Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset)))
      ((card_le_card hsub).trans hmt12_le)
    rw [card_union_of_disjoint hdj] at hm
    have h2 := (card_le_card hA2'_sub).trans (card_union_le _ _)
    have h3 := (card_le_card hA3'_sub).trans (card_union_le _ _)
    linarith only [hm, h2, h3]
  -- B12', B13', B23' bounds
  have hB12'_sub : B12' ⊆ P2_12 ∪ (P1_12 \ M0.biUnion id) := fun v hv => by
    have ⟨hvP', hr1', h1, h2, h3⟩ := mem_filter.mp hv; have hvA := (mem_filter.mp hvP').1
    have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega⟩
    have h0 : v ∉ S0 := fun h0 => by have := hno3S v hvA; simp only [h0, h1, h2, h3, ↓reduceIte] at this; omega
    have h3' := hrem_le3 v hvA
    by_cases hr3 : rem v = 3
    · exfalso; exact (hU3_notS v (mem_filter.mpr ⟨hvP, hr3⟩)).2.1 h1
    · by_cases hr2 : rem v = 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hvP, hr2, h0, h1, h2, h3⟩)
      · have hr1 : rem v = 1 := by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega
        have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr1'; rw [hr1, if_pos hm] at hr1'; omega
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩, hvnM⟩)
  have hB13'_sub : B13' ⊆ P2_13 ∪ (P1_13 \ M0.biUnion id) := fun v hv => by
    have ⟨hvP', hr1', h1, h2, h3⟩ := mem_filter.mp hv; have hvA := (mem_filter.mp hvP').1
    have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega⟩
    have h0 : v ∉ S0 := fun h0 => by have := hno3S v hvA; simp only [h0, h1, h2, h3, ↓reduceIte] at this; omega
    have h3' := hrem_le3 v hvA
    by_cases hr3 : rem v = 3
    · exfalso; exact (hU3_notS v (mem_filter.mpr ⟨hvP, hr3⟩)).2.1 h1
    · by_cases hr2 : rem v = 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hvP, hr2, h0, h1, h2, h3⟩)
      · have hr1 : rem v = 1 := by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega
        have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr1'; rw [hr1, if_pos hm] at hr1'; omega
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩, hvnM⟩)
  have hB23'_sub : B23' ⊆ P2_23 ∪ (P1_23 \ M0.biUnion id) := fun v hv => by
    have ⟨hvP', hr1', h1, h2, h3⟩ := mem_filter.mp hv; have hvA := (mem_filter.mp hvP').1
    have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega⟩
    have h0 : v ∉ S0 := fun h0 => by have := hno3S v hvA; simp only [h0, h1, h2, h3, ↓reduceIte] at this; omega
    have h3' := hrem_le3 v hvA
    by_cases hr3 : rem v = 3
    · exfalso; exact (hU3_notS v (mem_filter.mpr ⟨hvP, hr3⟩)).2.2.1 h2
    · by_cases hr2 : rem v = 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hvP, hr2, h0, h1, h2, h3⟩)
      · have hr1 : rem v = 1 := by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega
        have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr1'; rw [hr1, if_pos hm] at hr1'; omega
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩, hvnM⟩)
  have hT11_miss_le : (T1_1 \ M0.biUnion id).card ≤ m_t11 :=
    (card_le_card (sdiff_subset_sdiff subset_union_right Subset.rfl)).trans hm1_le
  have hP112_miss : (P1_12 \ M0.biUnion id).card ≤ min P1_12.card m_t11 :=
    le_min (card_le_card sdiff_subset) ((card_le_card (sdiff_subset_sdiff (fun v hv => hT11_eq ▸ mem_union_left _ (mem_union_left _ hv)) Subset.rfl)).trans hT11_miss_le)
  have hP113_miss : (P1_13 \ M0.biUnion id).card ≤ min P1_13.card m_t11 :=
    le_min (card_le_card sdiff_subset) ((card_le_card (sdiff_subset_sdiff (fun v hv => hT11_eq ▸ mem_union_left _ (mem_union_right _ hv)) Subset.rfl)).trans hT11_miss_le)
  have hP123_miss : (P1_23 \ M0.biUnion id).card ≤ min P1_23.card m_t11 :=
    le_min (card_le_card sdiff_subset) ((card_le_card (sdiff_subset_sdiff (fun v hv => hT11_eq ▸ mem_union_right _ hv) Subset.rfl)).trans hT11_miss_le)
  have hB12'_le : B12'.card ≤ P2_12.card + min P1_12.card m_t11 := (card_le_card hB12'_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hP112_miss _))
  have hB13'_le : B13'.card ≤ P2_13.card + min P1_13.card m_t11 := (card_le_card hB13'_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hP113_miss _))
  have hB23'_le : B23'.card ≤ P2_23.card + min P1_23.card m_t11 := (card_le_card hB23'_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hP123_miss _))
  have hr12'_le : B12'.card + B13'.card + B23'.card ≤ t0_in + min t11 m_t11 := by
    have hdj12 : Disjoint (P1_12 \ M0.biUnion id) (P1_13 \ M0.biUnion id) :=
      disjoint_left.mpr fun v h1 h2 => (mem_filter.mp (mem_sdiff.mp h1).1).2.2.2.2.2 (mem_filter.mp (mem_sdiff.mp h2).1).2.2.2.2.2
    have hdj12_3 : Disjoint ((P1_12 \ M0.biUnion id) ∪ (P1_13 \ M0.biUnion id)) (P1_23 \ M0.biUnion id) :=
      disjoint_left.mpr fun v h1 h2 => by
        rcases mem_union.mp h1 with h1 | h1 <;> exact (mem_filter.mp (mem_sdiff.mp h2).1).2.2.2.1 (mem_filter.mp (mem_sdiff.mp h1).1).2.2.2.1
    have hsum : (P1_12 \ M0.biUnion id).card + (P1_13 \ M0.biUnion id).card + (P1_23 \ M0.biUnion id).card = (T1_1 \ M0.biUnion id).card := by
      rw [← card_union_of_disjoint hdj12, ← card_union_of_disjoint hdj12_3, hT11_eq, union_sdiff_distrib, union_sdiff_distrib]
    have h1 := (card_le_card hB12'_sub).trans (card_union_le _ _)
    have h2 := (card_le_card hB13'_sub).trans (card_union_le _ _)
    have h3 := (card_le_card hB23'_sub).trans (card_union_le _ _)
    have hm : (T1_1 \ M0.biUnion id).card ≤ min t11 m_t11 := le_min (hT11_card ▸ card_le_card sdiff_subset) hT11_miss_le
    dsimp only [t0_in]; linarith only [hsum, h1, h2, h3, hm]
  -- B0' lower bound and a0'+b0'+r12' lower bound
  have hB0'_ge : B0.card + U2.card ≤ B0'.card + min U2.card mU := by
    have hsub : B0 ∪ (U2 ∩ M0.biUnion id) ⊆ B0' := fun v hv => by
      rcases mem_union.mp hv with h | h
      · have ⟨hvP, hr1, h0, h1, h2, h3⟩ := mem_filter.mp h
        have hvnM := hM0_disj_S0 v h0
        have hr1' : rem' v = 1 := by dsimp only [rem']; rw [hr1, if_neg hvnM]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hvP).1, by omega⟩, hr1', h1, h2, h3⟩
      · have ⟨hvU2, hvM⟩ := mem_inter.mp h
        have ⟨hvP, hr2, _, h1, h2, h3⟩ := mem_filter.mp hvU2
        have hr1' : rem' v = 1 := by dsimp only [rem']; rw [hr2, if_pos hvM]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hvP).1, by omega⟩, hr1', h1, h2, h3⟩
    have hdj : Disjoint B0 (U2 ∩ M0.biUnion id) :=
      disjoint_left.mpr fun v h1 h2 => (mem_filter.mp (mem_inter.mp h2).1).2.2.1 (mem_filter.mp h1).2.2.1
    have hle := card_le_card hsub; rw [card_union_of_disjoint hdj] at hle
    have hsp := card_sdiff_add_card_inter U2 (M0.biUnion id)
    linarith only [hle, hsp, hU2_miss_le]
  have ha0b0_ge : U3.card + A0.card + B0.card + U2.card + t0_in ≤ A0'.card + B0'.card + (B12'.card + B13'.card + B23'.card) := by
    have hsub : U3 ∪ A0 ∪ B0 ∪ U2 ∪ T0 ⊆ A0' ∪ B0' ∪ B12' ∪ B13' ∪ B23' := fun v hv => by
      have _mu := hv; simp only [mem_union] at _mu; rcases _mu with (((h | h) | h) | h) | h
      · have hvM := hU3_cov h; have ⟨h0, h1, h2, h3⟩ := hU3_notS v h
        have hr2' : rem' v = 2 := by dsimp only [rem']; rw [(mem_filter.mp h).2, if_pos hvM]
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, by omega⟩, hr2', h1, h2, h3⟩))))
      · have ⟨hvP, hr2, h0, h1, h2, h3⟩ := mem_filter.mp h; have hvnM := hM0_disj_S0 v h0
        have hr2' : rem' v = 2 := by dsimp only [rem']; rw [hr2, if_neg hvnM]
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hvP).1, by omega⟩, hr2', h1, h2, h3⟩))))
      · have ⟨hvP, hr1, h0, h1, h2, h3⟩ := mem_filter.mp h; have hvnM := hM0_disj_S0 v h0
        have hr1' : rem' v = 1 := by dsimp only [rem']; rw [hr1, if_neg hvnM]
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hvP).1, by omega⟩, hr1', h1, h2, h3⟩))))
      · have ⟨hvP, hr2, _, h1, h2, h3⟩ := mem_filter.mp h
        by_cases hm : v ∈ M0.biUnion id
        · have hr1' : rem' v = 1 := by dsimp only [rem']; rw [hr2, if_pos hm]
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hvP).1, by omega⟩, hr1', h1, h2, h3⟩))))
        · have hr2' : rem' v = 2 := by dsimp only [rem']; rw [hr2, if_neg hm]
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hvP).1, by omega⟩, hr2', h1, h2, h3⟩))))
      · have hvM := hM0_T0 h; rw [hT0_eq] at h
        have _mu := h; simp only [mem_union] at _mu; rcases _mu with (h | h) | h
        · have ⟨hvP, hr2, _, h1, h2, h3⟩ := mem_filter.mp h
          have hr1' : rem' v = 1 := by dsimp only [rem']; rw [hr2, if_pos hvM]
          exact mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hvP).1, by omega⟩, hr1', h1, h2, h3⟩)))
        · have ⟨hvP, hr2, _, h1, h2, h3⟩ := mem_filter.mp h
          have hr1' : rem' v = 1 := by dsimp only [rem']; rw [hr2, if_pos hvM]
          exact mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hvP).1, by omega⟩, hr1', h1, h2, h3⟩))
        · have ⟨hvP, hr2, _, h1, h2, h3⟩ := mem_filter.mp h
          have hr1' : rem' v = 1 := by dsimp only [rem']; rw [hr2, if_pos hvM]
          exact mem_union_right _
            (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hvP).1, by omega⟩, hr1', h1, h2, h3⟩)
    have hL : (U3 ∪ A0 ∪ B0 ∪ U2 ∪ T0).card = U3.card + A0.card + B0.card + U2.card + t0_in := by
      rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, hT0_card]
      · exact disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
      · exact disjoint_left.mpr fun v h1 h2 => by rcases mem_union.mp h1 with h1 | h1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega; have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
      · exact disjoint_left.mpr fun v h1 h2 => by
          have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1
          · have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
          · exact (mem_filter.mp h2).2.2.1 (mem_filter.mp h1).2.2.1
          · have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
      · exact disjoint_left.mpr fun v h1 h2 => by
          rw [hT0_eq] at h2
          have _mu := h1; simp only [mem_union] at _mu; rcases _mu with ((h1 | h1) | h1) | h1
          · have := (mem_filter.mp h1).2; have _mu := h2; simp only [mem_union] at _mu; rcases _mu with (h2 | h2) | h2<;> (have := (mem_filter.mp h2).2.1; omega)
          · have _mu := h2; simp only [mem_union] at _mu; rcases _mu with (h2 | h2) | h2<;> exact (mem_filter.mp h2).2.2.1 (mem_filter.mp h1).2.2.1
          · have := (mem_filter.mp h1).2.1; have _mu := h2; simp only [mem_union] at _mu; rcases _mu with (h2 | h2) | h2<;> (have := (mem_filter.mp h2).2.1; omega)
          · have hn := (mem_filter.mp h1).2.2.2; have _mu := h2; simp only [mem_union] at _mu; rcases _mu with (h2 | h2) | h2
            · exact hn.1 (mem_filter.mp h2).2.2.2.1
            · exact hn.1 (mem_filter.mp h2).2.2.2.1
            · exact hn.2.1 (mem_filter.mp h2).2.2.2.2.1
    have hR := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _))
    linarith only [hL, hR]
  -- sr', n', sr'-n' bounds!
  -- First prove exact ActP' partition cardinality = n' and sum rem' = sr'
  have hActP'_part : ActP'.card = (A0'.card + A1'.card + A2'.card + A3'.card) +
      (B0'.card + B1'.card + B2'.card + B3'.card + B12'.card + B13'.card + B23'.card) ∧
      ∑ v ∈ ActP', rem' v = 2 * (A0'.card + A1'.card + A2'.card + A3'.card) +
      (B0'.card + B1'.card + B2'.card + B3'.card + B12'.card + B13'.card + B23'.card) :=
    actP'_bucket_identities ActP' S1 S2 S3 rem'
      (fun v => (if v ∈ ctx.W c1.castSucc then 1 else 0) + (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0))
      (fun v hv => (mem_filter.mp hv).2)
      (fun v hv => hrem'_le2 v (mem_filter.mp hv).1)
      (fun v _ => by simp only [S1, S2, S3, hW_iff, ite_not])
      (fun v hv => hrem'_le_av v (mem_filter.mp hv).1)
      (fun v hv => hno_all3' v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
  -- Exact ActP 23-bucket partition for n and sr
  have hActP_part : ActP.card = U3.card + U2.card + U1.card + A0.card + A1.card + A2.card + A3.card +
      B0.card + B1.card + B2.card + B3.card +
      P2_01.card + P2_02.card + P2_03.card + P2_12.card + P2_13.card + P2_23.card +
      P1_01.card + P1_02.card + P1_03.card + P1_12.card + P1_13.card + P1_23.card ∧
      ∑ v ∈ ActP, rem v = 3 * U3.card +
        2 * (U2.card + A0.card + A1.card + A2.card + A3.card + P2_01.card + P2_02.card + P2_03.card + P2_12.card + P2_13.card + P2_23.card) +
        (U1.card + B0.card + B1.card + B2.card + B3.card + P1_01.card + P1_02.card + P1_03.card + P1_12.card + P1_13.card + P1_23.card) := by
    have hbi := actP_bucket_identities ActP S0 S1 S2 S3 rem av4
      (fun v hv => (mem_filter.mp hv).2)
      (fun v hv => hrem_le3 v (mem_filter.mp hv).1)
      (fun v _ => by simp only [av4, S0, S1, S2, S3, hW_iff, ite_not])
      (fun v hv => h2_le_av v (mem_filter.mp hv).1)
      (fun v hv h3 => hrem3_av4 v (mem_filter.mp hv).1 h3)
    exact ⟨hbi.1, by rw [hbi.2.1]; ring⟩
  have hActP'_sub : ActP' ⊆ ActP := fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by
    have := (mem_filter.mp hv).2; dsimp only [rem'] at this; split_ifs at this <;> omega⟩
  have hsr'_le : 2 * (A0'.card + A1'.card + A2'.card + A3'.card) +
      (B0'.card + B1'.card + B2'.card + B3'.card + B12'.card + B13'.card + B23'.card) ≤
      2 * U3.card + U2.card + 2 * A0.card + t12 + 2 * (P2_01.card + P2_02.card + P2_03.card) +
      t0_in + B0.card + (P1_01.card + P1_02.card + P1_03.card) + mU := by
    have hle1 : ∑ v ∈ ActP', rem' v ≤ ∑ v ∈ ActP, rem' v := sum_le_sum_of_subset hActP'_sub
    have hcov : ∑ v ∈ ActP, rem' v + (ActP ∩ M0.biUnion id).card = ∑ v ∈ ActP, rem v := by
      have h1 : (ActP ∩ M0.biUnion id).card = ∑ v ∈ ActP, (if v ∈ M0.biUnion id then 1 else 0) := by
        rw [← card_filter, filter_mem_eq_inter]
      rw [h1, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have := (mem_filter.mp hv).2; dsimp only [rem']; split_ifs <;> omega
    have hU_M0 : U ∩ M0.biUnion id ⊆ ActP ∩ M0.biUnion id := fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
    have hsp := card_sdiff_add_card_inter U (M0.biUnion id)
    have hge := card_le_card hU_M0
    have hU_c := hU_card; dsimp only [u_sz, r2_in, r1_in, b_sing_in, t12, t11, t0_in] at hU_c ⊢; linarith only [hActP'_part.2, hActP_part.2, hle1, hcov, hsp, hge, hU_c, hmU_le]
  have hn'_le : (A0'.card + A1'.card + A2'.card + A3'.card) +
      (B0'.card + B1'.card + B2'.card + B3'.card + B12'.card + B13'.card + B23'.card) ≤
      U3.card + U2.card + A0.card + t12 + B0.card + (P2_01.card + P2_02.card + P2_03.card) +
      t0_in + (P1_01.card + P1_02.card + P1_03.card) + m_r1 := by
    have helim : U1f ∩ M0.biUnion id ⊆ ActP \ ActP' := fun v hv => by
      have hvU1 := (mem_inter.mp hv).1; have hvM := (mem_inter.mp hv).2
      have hvP := (mem_inter.mp (mem_filter.mp hvU1).1).1; have hr1 := (mem_filter.mp hvU1).2
      refine mem_sdiff.mpr ⟨hvP, fun hvP' => ?_⟩
      have := (mem_filter.mp hvP').2; dsimp only [rem'] at this; rw [hr1, if_pos hvM] at this; omega
    have hsp1 := card_sdiff_add_card_inter U1f (M0.biUnion id)
    have hsp2 : ActP'.card + (ActP \ ActP').card = ActP.card := by
      rw [card_sdiff_of_subset hActP'_sub]; have := card_le_card hActP'_sub; omega
    have hge := card_le_card helim
    have hU1_c := hU1f_card; dsimp only [r1_in, b_sing_in, t12, t11, t0_in] at hU1_c ⊢; linarith only [hActP'_part.1, hActP_part.1, hsp1, hsp2, hge, hU1_c, hmr1_le]
  have hsrn'_le : A0'.card + A1'.card + A2'.card + A3'.card ≤
      if ur2 then U3.card + A0.card + (P2_01.card + P2_02.card + P2_03.card) + min t12 m_t12 + min U2.card mU
      else U3.card + A0.card + (P2_01.card + P2_02.card + P2_03.card) + min (t12 + U2.card) mU := by
    cases hur2 : ur2
    · rw [if_neg (by decide)]
      have hsub : A0' ∪ A1' ∪ A2' ∪ A3' ⊆ U3 ∪ A0 ∪ P2_01 ∪ P2_02 ∪ P2_03 ∪ ((T1_2 ∪ U2) \ M0.biUnion id) := by
        intro v hv
        have _mu := hv; simp only [mem_union] at _mu; rcases _mu with ((h | h) | h) | h
        · have _mu := (hA0'_sub h); simp only [mem_union] at _mu; rcases _mu with (h | h) | h
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h))))
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩)
        · rcases mem_union.mp (hA1'_sub h) with h | h
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (hT12_eq ▸ mem_union_left _ (mem_union_left _ (mem_sdiff.mp h).1)), (mem_sdiff.mp h).2⟩)
        · rcases mem_union.mp (hA2'_sub h) with h | h
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (hT12_eq ▸ mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1)), (mem_sdiff.mp h).2⟩)
        · rcases mem_union.mp (hA3'_sub h) with h | h
          · exact mem_union_left _ (mem_union_right _ h)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (hT12_eq ▸ mem_union_right _ (mem_sdiff.mp h).1), (mem_sdiff.mp h).2⟩)
      have hL : (A0' ∪ A1' ∪ A2' ∪ A3').card = A0'.card + A1'.card + A2'.card + A3'.card := by
        rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
        · exact disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
        · exact disjoint_left.mpr fun v h1 h2 => by rcases mem_union.mp h1 with h1 | h1 <;> exact (mem_filter.mp h1).2.2.2.1 (mem_filter.mp h2).2.2.2.1
        · exact disjoint_left.mpr fun v h1 h2 => by have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1<;> exact (mem_filter.mp h1).2.2.2.2 (mem_filter.mp h2).2.2.2.2
      have hm : ((T1_2 ∪ U2) \ M0.biUnion id).card ≤ min (t12 + U2.card) mU := by
        refine le_min ?_ ((card_le_card (sdiff_subset_sdiff (fun v hv => hU_eq ▸ by rcases mem_union.mp hv with h | h; exact mem_union_left _ (mem_union_left _ (mem_union_right _ h)); exact mem_union_left _ (mem_union_right _ h)) Subset.rfl)).trans hmU_le)
        exact (card_le_card sdiff_subset).trans ((card_union_le _ _).trans (by rw [hT12_card]))
      have hR := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) hm))
      linarith only [hL, hR]
    · rw [if_pos rfl]; linarith only [hA0'_le, hr2s'_le]
  -- s1', s2', s3' bounds and pigeonhole pair-sum bounds!
  set base1 := P2_01.card + P1_01.card + A1.card + P2_12.card + P2_13.card
  set base2 := P2_02.card + P1_02.card + A2.card + P2_12.card + P2_23.card
  set base3 := P2_03.card + P1_03.card + A3.card + P2_13.card + P2_23.card
  have hS1_sub : A1' ∪ B1' ∪ B12' ∪ B13' ⊆ P2_01 ∪ P1_01 ∪ A1 ∪ P2_12 ∪ P2_13 ∪ ((B1 ∪ P1_12 ∪ P1_13) \ M0.biUnion id) := by
    intro v hv; have _mu := hv; simp only [mem_union] at _mu; rcases _mu with ((h | h) | h) | h
    · rcases mem_union.mp (hA1'_sub h) with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1)))
    · have ⟨hvP', hr1', h1, h2, h3⟩ := mem_filter.mp h; have hvA := (mem_filter.mp hvP').1
      have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega⟩
      have h3' := hrem_le3 v hvA
      by_cases hr3 : rem v = 3
      · exfalso; exact (hU3_notS v (mem_filter.mpr ⟨hvP, hr3⟩)).2.1 h1
      · by_cases hr2 : rem v = 2
        · have hvM : v ∈ M0.biUnion id := by by_contra hnm; dsimp only [rem'] at hr1'; rw [hr2, if_neg hnm] at hr1'; omega
          have h0 : v ∉ S0 := fun h0 => hM0_disj_S0 v h0 hvM
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvP, hr2, h0, h1, h2, h3⟩))))
        · have hr1 : rem v = 1 := by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega
          have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr1'; rw [hr1, if_pos hm] at hr1'; omega
          by_cases h0 : v ∈ S0
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩)))))
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩)), hvnM⟩)
    · rcases mem_union.mp (hB12'_sub h) with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1), (mem_sdiff.mp h).2⟩)
    · rcases mem_union.mp (hB13'_sub h) with h | h
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩)
  have hS2_sub : A2' ∪ B2' ∪ B12' ∪ B23' ⊆ P2_02 ∪ P1_02 ∪ A2 ∪ P2_12 ∪ P2_23 ∪ ((B2 ∪ P1_12 ∪ P1_23) \ M0.biUnion id) := by
    intro v hv; have _mu := hv; simp only [mem_union] at _mu; rcases _mu with ((h | h) | h) | h
    · rcases mem_union.mp (hA2'_sub h) with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1)))
    · have ⟨hvP', hr1', h1, h2, h3⟩ := mem_filter.mp h; have hvA := (mem_filter.mp hvP').1
      have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega⟩
      have h3' := hrem_le3 v hvA
      by_cases hr3 : rem v = 3
      · exfalso; exact (hU3_notS v (mem_filter.mpr ⟨hvP, hr3⟩)).2.2.1 h2
      · by_cases hr2 : rem v = 2
        · have hvM : v ∈ M0.biUnion id := by by_contra hnm; dsimp only [rem'] at hr1'; rw [hr2, if_neg hnm] at hr1'; omega
          have h0 : v ∉ S0 := fun h0 => hM0_disj_S0 v h0 hvM
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvP, hr2, h0, h1, h2, h3⟩))))
        · have hr1 : rem v = 1 := by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega
          have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr1'; rw [hr1, if_pos hm] at hr1'; omega
          by_cases h0 : v ∈ S0
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩)))))
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩)), hvnM⟩)
    · rcases mem_union.mp (hB12'_sub h) with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1), (mem_sdiff.mp h).2⟩)
    · rcases mem_union.mp (hB23'_sub h) with h | h
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩)
  have hS3_sub : A3' ∪ B3' ∪ B13' ∪ B23' ⊆ P2_03 ∪ P1_03 ∪ A3 ∪ P2_13 ∪ P2_23 ∪ ((B3 ∪ P1_13 ∪ P1_23) \ M0.biUnion id) := by
    intro v hv; have _mu := hv; simp only [mem_union] at _mu; rcases _mu with ((h | h) | h) | h
    · rcases mem_union.mp (hA3'_sub h) with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1)))
    · have ⟨hvP', hr1', h1, h2, h3⟩ := mem_filter.mp h; have hvA := (mem_filter.mp hvP').1
      have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega⟩
      have h3' := hrem_le3 v hvA
      by_cases hr3 : rem v = 3
      · exfalso; exact (hU3_notS v (mem_filter.mpr ⟨hvP, hr3⟩)).2.2.2 h3
      · by_cases hr2 : rem v = 2
        · have hvM : v ∈ M0.biUnion id := by by_contra hnm; dsimp only [rem'] at hr1'; rw [hr2, if_neg hnm] at hr1'; omega
          have h0 : v ∉ S0 := fun h0 => hM0_disj_S0 v h0 hvM
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvP, hr2, h0, h1, h2, h3⟩))))
        · have hr1 : rem v = 1 := by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega
          have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr1'; rw [hr1, if_pos hm] at hr1'; omega
          by_cases h0 : v ∈ S0
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩)))))
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩)), hvnM⟩)
    · rcases mem_union.mp (hB13'_sub h) with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1), (mem_sdiff.mp h).2⟩)
    · rcases mem_union.mp (hB23'_sub h) with h | h
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩)
  have hS1_card : (A1' ∪ B1' ∪ B12' ∪ B13').card = A1'.card + B1'.card + B12'.card + B13'.card := by
    rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
    · exact disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    · exact disjoint_left.mpr fun v h1 h2 => by rcases mem_union.mp h1 with h1 | h1 <;> exact (mem_filter.mp h1).2.2.2.1 (mem_filter.mp h2).2.2.2.1
    · exact disjoint_left.mpr fun v h1 h2 => by have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1<;> exact (mem_filter.mp h1).2.2.2.2 (mem_filter.mp h2).2.2.2.2
  have hS2_card : (A2' ∪ B2' ∪ B12' ∪ B23').card = A2'.card + B2'.card + B12'.card + B23'.card := by
    rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
    · exact disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    · exact disjoint_left.mpr fun v h1 h2 => by rcases mem_union.mp h1 with h1 | h1 <;> exact (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
    · exact disjoint_left.mpr fun v h1 h2 => by have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1<;> exact (mem_filter.mp h1).2.2.2.2 (mem_filter.mp h2).2.2.2.2
  have hS3_card : (A3' ∪ B3' ∪ B13' ∪ B23').card = A3'.card + B3'.card + B13'.card + B23'.card := by
    rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
    · exact disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    · exact disjoint_left.mpr fun v h1 h2 => by rcases mem_union.mp h1 with h1 | h1 <;> exact (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
    · exact disjoint_left.mpr fun v h1 h2 => by have _mu := h1; simp only [mem_union] at _mu; rcases _mu with (h1 | h1) | h1<;> exact (mem_filter.mp h1).2.2.2.1 (mem_filter.mp h2).2.2.2.1
  have hmiss_s : ∀ (X Y : Finset (Fin 13)), X ⊆ U1f → Y ⊆ T1_1 →
      ((X ∪ Y) \ M0.biUnion id).card ≤ min (min (X.card + Y.card) m_r1) (min X.card m_r1 + min Y.card m_t11) := by
    intro X Y hXU hYT
    have hYU : Y ⊆ U1f := fun v hv => hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hYT hv))))
    refine le_min (le_min ((card_le_card sdiff_subset).trans (card_union_le X Y))
        ((card_le_card (sdiff_subset_sdiff (union_subset hXU hYU) Subset.rfl)).trans hmr1_le)) ?_
    have hsp : (X ∪ Y) \ M0.biUnion id ⊆ (X \ M0.biUnion id) ∪ (Y \ M0.biUnion id) := fun v hv => by
      rcases mem_union.mp (mem_sdiff.mp hv).1 with h | h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h, (mem_sdiff.mp hv).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h, (mem_sdiff.mp hv).2⟩)
    exact (card_le_card hsp).trans ((card_union_le _ _).trans (Nat.add_le_add
      (le_min (card_le_card sdiff_subset) ((card_le_card (sdiff_subset_sdiff hXU Subset.rfl)).trans hmr1_le))
      (le_min (card_le_card sdiff_subset) ((card_le_card (sdiff_subset_sdiff hYT Subset.rfl)).trans hT11_miss_le))))
  have hB1_U1 : B1 ⊆ U1f := fun v hv => hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hv)))
  have hB2_U1 : B2 ⊆ U1f := fun v hv => hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_right _ hv))
  have hB3_U1 : B3 ⊆ U1f := fun v hv => hU1f_eq ▸ mem_union_left _ (mem_union_right _ hv)
  have hP12_T1 : P1_12 ⊆ T1_1 := fun v hv => hT11_eq ▸ mem_union_left _ (mem_union_left _ hv)
  have hP13_T1 : P1_13 ⊆ T1_1 := fun v hv => hT11_eq ▸ mem_union_left _ (mem_union_right _ hv)
  have hP23_T1 : P1_23 ⊆ T1_1 := fun v hv => hT11_eq ▸ mem_union_right _ hv
  have hs1'_le : A1'.card + B1'.card + B12'.card + B13'.card ≤
      base1 + min (min (B1.card + (P1_12.card + P1_13.card)) m_r1) (min B1.card m_r1 + min (P1_12.card + P1_13.card) m_t11) := by
    have h1 := (card_le_card hS1_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
    rw [hS1_card] at h1
    have hEq : B1 ∪ P1_12 ∪ P1_13 = B1 ∪ (P1_12 ∪ P1_13) := union_assoc _ _ _
    have hm := hmiss_s B1 (P1_12 ∪ P1_13) hB1_U1 (union_subset hP12_T1 hP13_T1)
    have hdj : Disjoint P1_12 P1_13 := disjoint_left.mpr fun v ha hb => (mem_filter.mp ha).2.2.2.2.2 (mem_filter.mp hb).2.2.2.2.2
    rw [card_union_of_disjoint hdj] at hm; rw [hEq] at h1; dsimp only [base1, base2, base3]; linarith only [h1, hm]
  have hs2'_le : A2'.card + B2'.card + B12'.card + B23'.card ≤
      base2 + min (min (B2.card + (P1_12.card + P1_23.card)) m_r1) (min B2.card m_r1 + min (P1_12.card + P1_23.card) m_t11) := by
    have h1 := (card_le_card hS2_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
    rw [hS2_card] at h1
    have hEq : B2 ∪ P1_12 ∪ P1_23 = B2 ∪ (P1_12 ∪ P1_23) := union_assoc _ _ _
    have hm := hmiss_s B2 (P1_12 ∪ P1_23) hB2_U1 (union_subset hP12_T1 hP23_T1)
    have hdj : Disjoint P1_12 P1_23 := disjoint_left.mpr fun v ha hb => (mem_filter.mp hb).2.2.2.1 (mem_filter.mp ha).2.2.2.1
    rw [card_union_of_disjoint hdj] at hm; rw [hEq] at h1; dsimp only [base1, base2, base3]; linarith only [h1, hm]
  have hs3'_le : A3'.card + B3'.card + B13'.card + B23'.card ≤
      base3 + min (min (B3.card + (P1_13.card + P1_23.card)) m_r1) (min B3.card m_r1 + min (P1_13.card + P1_23.card) m_t11) := by
    have h1 := (card_le_card hS3_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
    rw [hS3_card] at h1
    have hEq : B3 ∪ P1_13 ∪ P1_23 = B3 ∪ (P1_13 ∪ P1_23) := union_assoc _ _ _
    have hm := hmiss_s B3 (P1_13 ∪ P1_23) hB3_U1 (union_subset hP13_T1 hP23_T1)
    have hdj : Disjoint P1_13 P1_23 := disjoint_left.mpr fun v ha hb => (mem_filter.mp hb).2.2.2.1 (mem_filter.mp ha).2.2.2.1
    rw [card_union_of_disjoint hdj] at hm; rw [hEq] at h1; dsimp only [base1, base2, base3]; linarith only [h1, hm]
  -- Pair-sum bounds for min_s_zero pigeonhole
  have hs12_sum : (A1'.card + B1'.card + B12'.card + B13'.card) + (A2'.card + B2'.card + B12'.card + B23'.card) ≤
      base1 + base2 + m_r1 + min P1_12.card m_t11 := by
    have h1 := (card_le_card hS1_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
    have h2 := (card_le_card hS2_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
    rw [hS1_card] at h1; rw [hS2_card] at h2
    have hui := card_union_add_card_inter ((B1 ∪ P1_12 ∪ P1_13) \ M0.biUnion id) ((B2 ∪ P1_12 ∪ P1_23) \ M0.biUnion id)
    have hun_le : (((B1 ∪ P1_12 ∪ P1_13) \ M0.biUnion id) ∪ ((B2 ∪ P1_12 ∪ P1_23) \ M0.biUnion id)).card ≤ m_r1 := by
      refine (card_le_card ?_).trans hmr1_le
      intro v hv; rcases mem_union.mp hv with h | h <;> refine mem_sdiff.mpr ⟨?_, (mem_sdiff.mp h).2⟩
      · have _mu := (mem_sdiff.mp h).1; simp only [mem_union] at _mu; rcases _mu with (h' | h') | h'
        · exact hB1_U1 h'
        · exact hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hP12_T1 h'))))
        · exact hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hP13_T1 h'))))
      · have _mu := (mem_sdiff.mp h).1; simp only [mem_union] at _mu; rcases _mu with (h' | h') | h'
        · exact hB2_U1 h'
        · exact hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hP12_T1 h'))))
        · exact hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hP23_T1 h'))))
    have hin_le : (((B1 ∪ P1_12 ∪ P1_13) \ M0.biUnion id) ∩ ((B2 ∪ P1_12 ∪ P1_23) \ M0.biUnion id)).card ≤ min P1_12.card m_t11 := by
      refine (card_le_card ?_).trans hP112_miss
      intro v hv
      have ⟨hL, hR⟩ := mem_inter.mp hv
      refine mem_sdiff.mpr ⟨?_, (mem_sdiff.mp hL).2⟩
      have _mu := (mem_sdiff.mp hL).1; simp only [mem_union] at _mu; rcases _mu with (ha | ha) | ha <;> (have _mu2 := (mem_sdiff.mp hR).1; simp only [mem_union] at _mu2; rcases _mu2 with (hb | hb) | hb)
      · exact absurd (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1
      · exact hb
      · exact absurd (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1
      · exact ha
      · exact ha
      · exact ha
      · exact absurd (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1
      · exact hb
      · exact absurd (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1
    dsimp only [base1, base2]; linarith only [h1, h2, hui, hun_le, hin_le]
  have hs13_sum : (A1'.card + B1'.card + B12'.card + B13'.card) + (A3'.card + B3'.card + B13'.card + B23'.card) ≤
      base1 + base3 + m_r1 + min P1_13.card m_t11 := by
    have h1 := (card_le_card hS1_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
    have h3 := (card_le_card hS3_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
    rw [hS1_card] at h1; rw [hS3_card] at h3
    have hui := card_union_add_card_inter ((B1 ∪ P1_12 ∪ P1_13) \ M0.biUnion id) ((B3 ∪ P1_13 ∪ P1_23) \ M0.biUnion id)
    have hun_le : (((B1 ∪ P1_12 ∪ P1_13) \ M0.biUnion id) ∪ ((B3 ∪ P1_13 ∪ P1_23) \ M0.biUnion id)).card ≤ m_r1 := by
      refine (card_le_card ?_).trans hmr1_le
      intro v hv; rcases mem_union.mp hv with h | h <;> refine mem_sdiff.mpr ⟨?_, (mem_sdiff.mp h).2⟩
      · have _mu := (mem_sdiff.mp h).1; simp only [mem_union] at _mu; rcases _mu with (h' | h') | h'
        · exact hB1_U1 h'
        · exact hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hP12_T1 h'))))
        · exact hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hP13_T1 h'))))
      · have _mu := (mem_sdiff.mp h).1; simp only [mem_union] at _mu; rcases _mu with (h' | h') | h'
        · exact hB3_U1 h'
        · exact hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hP13_T1 h'))))
        · exact hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hP23_T1 h'))))
    have hin_le : (((B1 ∪ P1_12 ∪ P1_13) \ M0.biUnion id) ∩ ((B3 ∪ P1_13 ∪ P1_23) \ M0.biUnion id)).card ≤ min P1_13.card m_t11 := by
      refine (card_le_card ?_).trans hP113_miss
      intro v hv; have ⟨hL, hR⟩ := mem_inter.mp hv
      refine mem_sdiff.mpr ⟨?_, (mem_sdiff.mp hL).2⟩
      have _mu := (mem_sdiff.mp hL).1; simp only [mem_union] at _mu; rcases _mu with (ha | ha) | ha <;> (have _mu2 := (mem_sdiff.mp hR).1; simp only [mem_union] at _mu2; rcases _mu2 with (hb | hb) | hb)
      · exact absurd (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1
      · exact hb
      · exact absurd (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1
      · exact absurd (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1
      · exact hb
      · exact absurd (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1
      · exact ha
      · exact ha
      · exact ha
    dsimp only [base1, base3]; linarith only [h1, h3, hui, hun_le, hin_le]
  have hs23_sum : (A2'.card + B2'.card + B12'.card + B23'.card) + (A3'.card + B3'.card + B13'.card + B23'.card) ≤
      base2 + base3 + m_r1 + min P1_23.card m_t11 := by
    have h2 := (card_le_card hS2_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
    have h3 := (card_le_card hS3_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
    rw [hS2_card] at h2; rw [hS3_card] at h3
    have hui := card_union_add_card_inter ((B2 ∪ P1_12 ∪ P1_23) \ M0.biUnion id) ((B3 ∪ P1_13 ∪ P1_23) \ M0.biUnion id)
    have hun_le : (((B2 ∪ P1_12 ∪ P1_23) \ M0.biUnion id) ∪ ((B3 ∪ P1_13 ∪ P1_23) \ M0.biUnion id)).card ≤ m_r1 := by
      refine (card_le_card ?_).trans hmr1_le
      intro v hv; rcases mem_union.mp hv with h | h <;> refine mem_sdiff.mpr ⟨?_, (mem_sdiff.mp h).2⟩
      · have _mu := (mem_sdiff.mp h).1; simp only [mem_union] at _mu; rcases _mu with (h' | h') | h'
        · exact hB2_U1 h'
        · exact hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hP12_T1 h'))))
        · exact hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hP23_T1 h'))))
      · have _mu := (mem_sdiff.mp h).1; simp only [mem_union] at _mu; rcases _mu with (h' | h') | h'
        · exact hB3_U1 h'
        · exact hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hP13_T1 h'))))
        · exact hU1f_eq ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hP23_T1 h'))))
    have hin_le : (((B2 ∪ P1_12 ∪ P1_23) \ M0.biUnion id) ∩ ((B3 ∪ P1_13 ∪ P1_23) \ M0.biUnion id)).card ≤ min P1_23.card m_t11 := by
      refine (card_le_card ?_).trans hP123_miss
      intro v hv; have ⟨hL, hR⟩ := mem_inter.mp hv
      refine mem_sdiff.mpr ⟨?_, (mem_sdiff.mp hL).2⟩
      have _mu := (mem_sdiff.mp hL).1; simp only [mem_union] at _mu; rcases _mu with (ha | ha) | ha <;> (have _mu2 := (mem_sdiff.mp hR).1; simp only [mem_union] at _mu2; rcases _mu2 with (hb | hb) | hb)
      · exact absurd (mem_filter.mp ha).2.2.2.2.1 (mem_filter.mp hb).2.2.2.2.1
      · exact absurd (mem_filter.mp ha).2.2.2.2.1 (mem_filter.mp hb).2.2.2.2.1
      · exact hb
      · exact absurd (mem_filter.mp ha).2.2.2.2.1 (mem_filter.mp hb).2.2.2.2.1
      · exact absurd (mem_filter.mp ha).2.2.2.2.1 (mem_filter.mp hb).2.2.2.2.1
      · exact hb
      · exact ha
      · exact ha
      · exact ha
    dsimp only [base2, base3]; linarith only [h2, h3, hui, hun_le, hin_le]
  -- Precompute br6 pair bounds before clearing Finset context
  have hB1_sub : B1' ⊆ P1_01 ∪ A1 ∪ (B1 \ M0.biUnion id) := fun v hv => by
    have ⟨hvP', hr1', h1, h2, h3⟩ := mem_filter.mp hv; have hvA := (mem_filter.mp hvP').1
    have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega⟩
    have h3' := hrem_le3 v hvA
    by_cases hr3 : rem v = 3
    · exfalso; exact (hU3_notS v (mem_filter.mpr ⟨hvP, hr3⟩)).2.1 h1
    · by_cases hr2 : rem v = 2
      · have hvM : v ∈ M0.biUnion id := by by_contra hnm; dsimp only [rem'] at hr1'; rw [hr2, if_neg hnm] at hr1'; omega
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvP, hr2, fun h0 => hM0_disj_S0 v h0 hvM, h1, h2, h3⟩))
      · have hr1 : rem v = 1 := by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega
        have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr1'; rw [hr1, if_pos hm] at hr1'; omega
        by_cases h0 : v ∈ S0
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩, hvnM⟩)
  have hB2_sub : B2' ⊆ P1_02 ∪ A2 ∪ (B2 \ M0.biUnion id) := fun v hv => by
    have ⟨hvP', hr1', h1, h2, h3⟩ := mem_filter.mp hv; have hvA := (mem_filter.mp hvP').1
    have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega⟩
    have h3' := hrem_le3 v hvA
    by_cases hr3 : rem v = 3
    · exfalso; exact (hU3_notS v (mem_filter.mpr ⟨hvP, hr3⟩)).2.2.1 h2
    · by_cases hr2 : rem v = 2
      · have hvM : v ∈ M0.biUnion id := by by_contra hnm; dsimp only [rem'] at hr1'; rw [hr2, if_neg hnm] at hr1'; omega
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvP, hr2, fun h0 => hM0_disj_S0 v h0 hvM, h1, h2, h3⟩))
      · have hr1 : rem v = 1 := by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega
        have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr1'; rw [hr1, if_pos hm] at hr1'; omega
        by_cases h0 : v ∈ S0
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩, hvnM⟩)
  have hB3_sub : B3' ⊆ P1_03 ∪ A3 ∪ (B3 \ M0.biUnion id) := fun v hv => by
    have ⟨hvP', hr1', h1, h2, h3⟩ := mem_filter.mp hv; have hvA := (mem_filter.mp hvP').1
    have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega⟩
    have h3' := hrem_le3 v hvA
    by_cases hr3 : rem v = 3
    · exfalso; exact (hU3_notS v (mem_filter.mpr ⟨hvP, hr3⟩)).2.2.2 h3
    · by_cases hr2 : rem v = 2
      · have hvM : v ∈ M0.biUnion id := by by_contra hnm; dsimp only [rem'] at hr1'; rw [hr2, if_neg hnm] at hr1'; omega
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvP, hr2, fun h0 => hM0_disj_S0 v h0 hvM, h1, h2, h3⟩))
      · have hr1 : rem v = 1 := by dsimp only [rem'] at hr1'; split_ifs at hr1' <;> omega
        have hvnM : v ∉ M0.biUnion id := fun hm => by dsimp only [rem'] at hr1'; rw [hr1, if_pos hm] at hr1'; omega
        by_cases h0 : v ∈ S0
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvP, hr1, h0, h1, h2, h3⟩, hvnM⟩)
  have hpair_bi : ∀ (Bx' By' P1x Ax P2y Bx P1y : Finset (Fin 13)),
      Bx' ⊆ P1x ∪ Ax ∪ (Bx \ M0.biUnion id) → By' ⊆ P2y ∪ (P1y \ M0.biUnion id) →
      Disjoint Bx P1y → Bx ⊆ U1f → P1y ⊆ T1_1 →
      Bx'.card + By'.card ≤ P1x.card + Ax.card + P2y.card +
        min (min (Bx.card + P1y.card) m_r1) (min Bx.card m_r1 + min P1y.card m_t11) := by
    intro Bx' By' P1x Ax P2y Bx P1y h1 h2 hdj hBU hPT
    have c1 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have c2 := (card_le_card h2).trans (card_union_le _ _)
    have hdj' : Disjoint (Bx \ M0.biUnion id) (P1y \ M0.biUnion id) :=
      disjoint_left.mpr fun v ha hb => disjoint_left.mp hdj (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1
    have hu : (Bx \ M0.biUnion id) ∪ (P1y \ M0.biUnion id) = (Bx ∪ P1y) \ M0.biUnion id :=
      (union_sdiff_distrib Bx P1y _).symm
    have hm := hmiss_s Bx P1y hBU hPT
    rw [← hu, card_union_of_disjoint hdj'] at hm; linarith only [c1, c2, hm]
  have h2_12 := hpair_bi B2' B12' P1_02 A2 P2_12 B2 P1_12 hB2_sub hB12'_sub (disjoint_left.mpr fun v ha hb => (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1) hB2_U1 hP12_T1
  have h3_13 := hpair_bi B3' B13' P1_03 A3 P2_13 B3 P1_13 hB3_sub hB13'_sub (disjoint_left.mpr fun v ha hb => (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1) hB3_U1 hP13_T1
  have h1_12 := hpair_bi B1' B12' P1_01 A1 P2_12 B1 P1_12 hB1_sub hB12'_sub (disjoint_left.mpr fun v ha hb => (mem_filter.mp ha).2.2.2.2.1 (mem_filter.mp hb).2.2.2.2.1) hB1_U1 hP12_T1
  have h3_23 := hpair_bi B3' B23' P1_03 A3 P2_23 B3 P1_23 hB3_sub hB23'_sub (disjoint_left.mpr fun v ha hb => (mem_filter.mp ha).2.2.2.2.1 (mem_filter.mp hb).2.2.2.2.1) hB3_U1 hP23_T1
  have h1_13 := hpair_bi B1' B13' P1_01 A1 P2_13 B1 P1_13 hB1_sub hB13'_sub (disjoint_left.mpr fun v ha hb => (mem_filter.mp ha).2.2.2.2.2 (mem_filter.mp hb).2.2.2.2.2) hB1_U1 hP13_T1
  have h2_23 := hpair_bi B2' B23' P1_02 A2 P2_23 B2 P1_23 hB2_sub hB23'_sub (disjoint_left.mpr fun v ha hb => (mem_filter.mp ha).2.2.2.2.2 (mem_filter.mp hb).2.2.2.2.2) hB2_U1 hP23_T1
  -- Prove m3_good_any for the post-step 11-tuple!
  have hgood3 : m3_good_any A0'.card A1'.card A2'.card A3'.card B0'.card B1'.card B2'.card B3'.card B12'.card B13'.card B23'.card = true :=
    m4_step_ok_c0_implies_m3_good_any ur2
      U3.card U2.card U1.card A0.card A1.card A2.card A3.card B0.card B1.card B2.card B3.card
      P2_01.card P2_02.card P2_03.card P2_12.card P2_13.card P2_23.card
      P1_01.card P1_02.card P1_03.card P1_12.card P1_13.card P1_23.card
      A0'.card A1'.card A2'.card A3'.card B0'.card B1'.card B2'.card B3'.card B12'.card B13'.card B23'.card
      hstep hsr'_le hn'_le hsrn'_le hA0'_le hA1'_le hA2'_le hA3'_le hr2s'_le hA12'_le hA13'_le hA23'_le
      hB12'_le hB13'_le hB23'_le hr12'_le hB0'_ge ha0b0_ge
      hs1'_le hs2'_le hs3'_le hs12_sum hs13_sum hs23_sum
      h2_12 h3_13 h1_12 h3_23 h1_13 h2_23
  -- Close m=3 state via T2_close_m3_of_good_any!
  obtain ⟨M1, hM1E, M2, hM2E, M3, hM3E, hd12, hd13, hd23, h1m, h2m, h3m, hcov3⟩ :=
    ctx.T2_close_m3_of_good_any hOA c1 c2 c3 h12 h13 h23 hSc1 hSc2 hSc3 (Used ∪ M0) rem' hrem'_eq hrem'_le2 hrem'_le_av hno_all3' hgood3
  refine ⟨M0, hM0E,
    M1, fun e he => mem_sdiff.mpr ⟨(mem_sdiff.mp (hM1E he)).1, fun hu => (mem_sdiff.mp (hM1E he)).2 (mem_union_left _ hu)⟩,
    M2, fun e he => mem_sdiff.mpr ⟨(mem_sdiff.mp (hM2E he)).1, fun hu => (mem_sdiff.mp (hM2E he)).2 (mem_union_left _ hu)⟩,
    M3, fun e he => mem_sdiff.mpr ⟨(mem_sdiff.mp (hM3E he)).1, fun hu => (mem_sdiff.mp (hM3E he)).2 (mem_union_left _ hu)⟩,
    disjoint_left.mpr fun e h0 h1 => (mem_sdiff.mp (hM1E h1)).2 (mem_union_right _ h0),
    disjoint_left.mpr fun e h0 h2 => (mem_sdiff.mp (hM2E h2)).2 (mem_union_right _ h0),
    disjoint_left.mpr fun e h0 h3 => (mem_sdiff.mp (hM3E h3)).2 (mem_union_right _ h0),
    hd12, hd13, hd23, hM0m, h1m, h2m, h3m, fun v hvA => ?_⟩
  have h3 := hcov3 v hvA; dsimp only [rem'] at h3; omega


end Star5K6Ctx

set_option maxHeartbeats 800000 in
lemma close_m4_of_step_c0
    (S : Fin 4 → Finset (Fin 13)) (E : Fin 4 → Finset (Finset (Fin 13)))
    (A : Finset (Fin 13)) (r : Fin 13 → ℕ)
    (i0 i1 i2 i3 : Fin 4)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (hSE : ∀ i, (S i).card = 6 ∧ ∀ e ∈ E i, e.card = 2 ∧ Disjoint e (S i))
    (hdeg : ∀ i, ∀ v ∈ A \ S i, 1 ≤ r v → r v + 1 ≤ ((E i).filter fun e => v ∈ e).card)
    (hinv : ∀ v ∈ A, r v ≤ 3 ∧
      2 ≤ ((if v ∉ S 0 then 1 else 0) + (if v ∉ S 1 then 1 else 0) + (if v ∉ S 2 then 1 else 0) + (if v ∉ S 3 then 1 else 0)) ∧
      r v ≤ ((if v ∉ S 0 then 1 else 0) + (if v ∉ S 1 then 1 else 0) + (if v ∉ S 2 then 1 else 0) + (if v ∉ S 3 then 1 else 0)) ∧
      (r v = 3 → ((if v ∉ S 0 then 1 else 0) + (if v ∉ S 1 then 1 else 0) + (if v ∉ S 2 then 1 else 0) + (if v ∉ S 3 then 1 else 0)) = 4))
    (hT0_le2 : (A.filter fun v => 1 ≤ r v ∧ r v = ((if v ∉ S 0 then 1 else 0) + (if v ∉ S 1 then 1 else 0) + (if v ∉ S 2 then 1 else 0) + (if v ∉ S 3 then 1 else 0))).card ≤ 2)
    (ur2 : Bool)
    (hstep :
      let ActP := A.filter fun v => 1 ≤ r v
      let S0 := S i0; let S1 := S i1; let S2 := S i2; let S3 := S i3
      let u3 := (ActP.filter fun v => r v = 3).card
      let u2 := (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
      let u1 := (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
      let a0 := (ActP.filter fun v => r v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
      let a1 := (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
      let a2 := (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
      let a3 := (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
      let b0 := (ActP.filter fun v => r v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
      let b1 := (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
      let b2 := (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
      let b3 := (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
      let p2_01 := (ActP.filter fun v => r v = 2 ∧ v ∈ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
      let p2_02 := (ActP.filter fun v => r v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
      let p2_03 := (ActP.filter fun v => r v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
      let p2_12 := (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
      let p2_13 := (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
      let p2_23 := (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3).card
      let p1_01 := (ActP.filter fun v => r v = 1 ∧ v ∈ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
      let p1_02 := (ActP.filter fun v => r v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
      let p1_03 := (ActP.filter fun v => r v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
      let p1_12 := (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
      let p1_13 := (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
      let p1_23 := (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3).card
  let mm : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun sz r3 r2 r1 r2U =>
    if sz ≤ 2 ∨ (sz = 3 ∧ 1 ≤ r2) ∨ (sz = 4 ∧ 1 ≤ r3 ∧ 2 ≤ r2) then 0
    else if 3 ≤ r2U ∨ r1 ≤ 3 then 1
    else min 3 (r1 - 2)
  let t0_in := p2_12 + p2_13 + p2_23
  let t11 := p1_12 + p1_13 + p1_23
  let t12 := a1 + a2 + a3
  let b_sing_in := b1 + b2 + b3
  let r1_in := t11 + b_sing_in + u1
  let r2_in := u3 + t0_in + t12 + u2
  let u_sz := r2_in + r1_in
  let p2_c := p2_01 + p2_02 + p2_03
  let p1_c := p1_01 + p1_02 + p1_03
  let tier0b_sz := t0_in + u3
  let m_t0b := mm tier0b_sz u3 tier0b_sz 0 r2_in
  let tier1_sz := tier0b_sz + t11
  let m_t11 := mm tier1_sz u3 tier0b_sz t11 r2_in
  let mU := mm u_sz u3 r2_in r1_in r2_in
  let m_t12 := if ur2 then mm (tier1_sz + t12) u3 (tier0b_sz + t12) t11 r2_in else mU
  let m_r1 := if ur2 then mm (tier1_sz + t12 + b_sing_in + u1) u3 (tier0b_sz + t12) r1_in r2_in
              else mm (tier0b_sz + r1_in) u3 tier0b_sz r1_in r2_in
  let sr_max := 2 * u3 + u2 + 2 * a0 + t12 + 2 * p2_c + t0_in + b0 + p1_c + mU
  let n_max := u3 + u2 + a0 + t12 + b0 + p2_c + t0_in + p1_c + m_r1
  let sr_minus_n_max := if ur2 then u3 + a0 + p2_c + min t12 m_t12 + min u2 mU
                        else u3 + a0 + p2_c + min (t12 + u2) mU
  let r2s_max := p2_c + min t12 m_t12
  let r12_max := t0_in + min t11 m_t11
  let b12_max := p2_12 + min p1_12 m_t11
  let b13_max := p2_13 + min p1_13 m_t11
  let b23_max := p2_23 + min p1_23 m_t11
  let base1 := p2_01 + p1_01 + a1 + p2_12 + p2_13
  let base2 := p2_02 + p1_02 + a2 + p2_12 + p2_23
  let base3 := p2_03 + p1_03 + a3 + p2_13 + p2_23
  let s1_max := base1 + min (min (b1 + (p1_12 + p1_13)) m_r1) (min b1 m_r1 + min (p1_12 + p1_13) m_t11)
  let s2_max := base2 + min (min (b2 + (p1_12 + p1_23)) m_r1) (min b2 m_r1 + min (p1_12 + p1_23) m_t11)
  let s3_max := base3 + min (min (b3 + (p1_13 + p1_23)) m_r1) (min b3 m_r1 + min (p1_13 + p1_23) m_t11)
  let min_s_zero : Prop :=
    s1_max ≤ 0 ∨ s2_max ≤ 0 ∨ s3_max ≤ 0 ∨
    base1 + base2 + m_r1 + min p1_12 m_t11 ≤ 1 ∨
    base1 + base3 + m_r1 + min p1_13 m_t11 ≤ 1 ∨
    base2 + base3 + m_r1 + min p1_23 m_t11 ≤ 1
  let a0_max := u3 + a0 + min u2 mU
  let br0 : Prop := sr_max ≤ 10 ∧ n_max ≤ 6 ∧ sr_minus_n_max ≤ 4 ∧
    s1_max ≤ 4 ∧ s2_max ≤ 4 ∧ s3_max ≤ 4 ∧ r2s_max ≤ 1 ∧
    t0_in + p2_c + min t11 m_t11 + min t12 m_t12 ≤ 2 ∧ min_s_zero
  let br1 : Prop := sr_max ≤ 9 ∧ n_max ≤ 6 ∧ s1_max ≤ 4 ∧ s2_max ≤ 4 ∧ s3_max ≤ 4 ∧
    r2s_max ≤ 1 ∧ r12_max ≤ 2 ∧
    (sr_max ≤ 8 ∨ r12_max ≤ 1 ∨ r2s_max ≤ 0) ∧
    (sr_max ≤ 8 ∨ min_s_zero ∨ sr_minus_n_max ≤ 3)
  let br2 : Prop := sr_max ≤ 7 ∧ n_max ≤ 6 ∧ s1_max ≤ 3 ∧ s2_max ≤ 3 ∧ s3_max ≤ 3 ∧
    r2s_max ≤ 2 ∧ r12_max ≤ 2 ∧
    p2_01 + p2_02 + p2_12 + min (a1 + a2) m_t12 + min p1_12 m_t11 ≤ 3 ∧
    p2_01 + p2_03 + p2_13 + min (a1 + a3) m_t12 + min p1_13 m_t11 ≤ 3 ∧
    p2_02 + p2_03 + p2_23 + min (a2 + a3) m_t12 + min p1_23 m_t11 ≤ 3
  let br3 : Prop := sr_max ≤ 8 ∧ n_max ≤ 6 ∧ s1_max ≤ 3 ∧ s2_max ≤ 3 ∧ s3_max ≤ 3 ∧
    r2s_max ≤ 2 ∧ r12_max ≤ 1 ∧ 1 ≤ u3 + a0 + b0 + u2 + t0_in ∧
    ((p2_02 + min a2 m_t12 ≤ 0 ∧ p2_03 + min a3 m_t12 ≤ 0 ∧ b23_max ≤ 0 ∧
      (s1_max ≤ 2 ∨ (2 + min u2 mU ≤ b0 + u2 ∧ r12_max ≤ 0 ∧ s2_max ≤ 1 ∧ s3_max ≤ 1))) ∨
     (p2_01 + min a1 m_t12 ≤ 0 ∧ p2_03 + min a3 m_t12 ≤ 0 ∧ b13_max ≤ 0 ∧
      (s2_max ≤ 2 ∨ (2 + min u2 mU ≤ b0 + u2 ∧ r12_max ≤ 0 ∧ s1_max ≤ 1 ∧ s3_max ≤ 1))) ∨
     (p2_01 + min a1 m_t12 ≤ 0 ∧ p2_02 + min a2 m_t12 ≤ 0 ∧ b12_max ≤ 0 ∧
      (s3_max ≤ 2 ∨ (2 + min u2 mU ≤ b0 + u2 ∧ r12_max ≤ 0 ∧ s1_max ≤ 1 ∧ s2_max ≤ 1))))
  let br4 : Prop := sr_max ≤ 8 ∧ n_max ≤ 6 ∧ s1_max ≤ 2 ∧ s2_max ≤ 2 ∧ s3_max ≤ 2 ∧
    r2s_max ≤ 2 ∧ r12_max ≤ 0 ∧ 2 + min u2 mU ≤ b0 + u2
  let br5 : Prop := sr_max ≤ 6 ∧ n_max ≤ 6 ∧ s1_max ≤ 4 ∧ s2_max ≤ 4 ∧ s3_max ≤ 4 ∧
    r2s_max ≤ 0 ∧ b12_max ≤ 2 ∧ b13_max ≤ 2 ∧ b23_max ≤ 2 ∧
    (b12_max ≤ 0 ∨ b13_max ≤ 0 ∨ b23_max ≤ 0)
  let br6 : Prop := n_max ≤ 7 ∧ sr_max ≤ 7 ∧ a0_max ≤ 0 ∧ r2s_max ≤ 0 ∧
    ((s1_max ≤ 1 ∧ b23_max ≤ 2 ∧
      p1_02 + a2 + p2_12 + min (min (b2 + p1_12) m_r1) (min b2 m_r1 + min p1_12 m_t11) ≤ 2 ∧
      p1_03 + a3 + p2_13 + min (min (b3 + p1_13) m_r1) (min b3 m_r1 + min p1_13 m_t11) ≤ 2) ∨
     (s2_max ≤ 1 ∧ b13_max ≤ 2 ∧
      p1_01 + a1 + p2_12 + min (min (b1 + p1_12) m_r1) (min b1 m_r1 + min p1_12 m_t11) ≤ 2 ∧
      p1_03 + a3 + p2_23 + min (min (b3 + p1_23) m_r1) (min b3 m_r1 + min p1_23 m_t11) ≤ 2) ∨
     (s3_max ≤ 1 ∧ b12_max ≤ 2 ∧
      p1_01 + a1 + p2_13 + min (min (b1 + p1_13) m_r1) (min b1 m_r1 + min p1_13 m_t11) ≤ 2 ∧
      p1_02 + a2 + p2_23 + min (min (b2 + p1_23) m_r1) (min b2 m_r1 + min p1_23 m_t11) ≤ 2))
  (u3 ≤ 0 ∨ m_t0b ≤ 0) ∧ (br0 ∨ br1 ∨ br2 ∨ br3 ∨ br4 ∨ br5 ∨ br6)) :
    ∃ M : Fin 4 → Finset (Finset (Fin 13)),
      (∀ i, M i ⊆ E i ∧ ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      ∀ v ∈ A, r v ≤ ∑ i : Fin 4, if v ∈ (M i).biUnion id then 1 else 0 := by
  let to4 : Fin 6 → Fin 4 := fun c => if h : c.val < 4 then ⟨c.val, h⟩ else 0
  have hE_filt : ∀ i : Fin 4, ((E i).filter fun e => e.card = 2).filter (fun e => Disjoint e (S i)) = E i := fun i => by
    ext e; simp only [mem_filter]
    exact ⟨fun ⟨⟨he, _⟩, _⟩ => he, fun he => ⟨⟨he, ((hSE i).2 e he).1⟩, ((hSE i).2 e he).2⟩⟩
  let ctx : Star5K6Ctx :=
    { S := fun c => S (to4 c),
       E0 := fun c => E (to4 c),
       Act := A,
       Out := ∅,
       need0 := r,
       hdeg := fun c v hvA hv_nS h1 => by
         rw [hE_filt (to4 c.castSucc)]
         exact hdeg (to4 c.castSucc) v (mem_sdiff.mpr ⟨hvA, hv_nS⟩) h1 }
  let f : Fin 4 → Fin 5 := fun i => ⟨i.val, by omega⟩
  have hto4_f : ∀ i : Fin 4, to4 (f i).castSucc = i := fun i => by
    simp [to4, f, i.isLt]
  have hS_f : ∀ i : Fin 4, ctx.S (f i).castSucc = S i := fun i => by
    change S (to4 (f i).castSucc) = S i; rw [hto4_f i]
  have hK_f : ∀ i : Fin 4, ctx.K (f i).castSucc = E i := fun i => by
    change ((E (to4 (f i).castSucc)).filter fun e => e.card = 2).filter (fun e => Disjoint e (S (to4 (f i).castSucc))) = E i
    rw [hto4_f i, hE_filt i]
  have hW_f : ∀ (i : Fin 4) (v : Fin 13), v ∈ ctx.W (f i).castSucc ↔ v ∉ S i := fun i v => by
    change v ∈ univ \ ctx.S (f i).castSucc ↔ v ∉ S i
    rw [hS_f i, mem_sdiff]; simp
  have hf_inj : Function.Injective f := fun a b h => Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h)
  have hperm : ∀ v : Fin 13,
      ((if v ∈ ctx.W (f i0).castSucc then 1 else 0) + (if v ∈ ctx.W (f i1).castSucc then 1 else 0) +
       (if v ∈ ctx.W (f i2).castSucc then 1 else 0) + (if v ∈ ctx.W (f i3).castSucc then 1 else 0)) =
      ((if v ∉ S 0 then 1 else 0) + (if v ∉ S 1 then 1 else 0) +
       (if v ∉ S 2 then 1 else 0) + (if v ∉ S 3 then 1 else 0)) := fun v => by
    simp only [hW_f]
    have h4 : ({i0, i1, i2, i3} : Finset (Fin 4)) = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_insert_of_notMem (by simp [h01, h02, h03]),
          card_insert_of_notMem (by simp [h12, h13]),
          card_pair h23, Fintype.card_fin]
    have hs1 : ∑ i ∈ ({i0, i1, i2, i3} : Finset (Fin 4)), (if v ∉ S i then 1 else 0) =
        (if v ∉ S i0 then 1 else 0) + (if v ∉ S i1 then 1 else 0) + (if v ∉ S i2 then 1 else 0) + (if v ∉ S i3 then 1 else 0) := by
      rw [sum_insert (by simp [h01, h02, h03]), sum_insert (by simp [h12, h13]), sum_pair h23]; omega
    have hs2 : ∑ i : Fin 4, (if v ∉ S i then 1 else 0) =
        (if v ∉ S 0 then 1 else 0) + (if v ∉ S 1 then 1 else 0) + (if v ∉ S 2 then 1 else 0) + (if v ∉ S 3 then 1 else 0) := by
      simp [Fin.sum_univ_four]
    rw [← hs1, h4, hs2]
  have hstep' :
      let ActP := ctx.Act.filter fun v => 1 ≤ r v
      let S0 := ctx.S (f i0).castSucc; let S1 := ctx.S (f i1).castSucc
      let S2 := ctx.S (f i2).castSucc; let S3 := ctx.S (f i3).castSucc
      m4_step_ok_c0 ur2
        (ActP.filter fun v => r v = 3).card
        (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => r v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => r v = 2 ∧ v ∈ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => r v = 1 ∧ v ∈ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
        (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
        (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3).card := by
    have hstep0 :
        let ActP := ctx.Act.filter fun v => 1 ≤ r v
        let S0 := S i0; let S1 := S i1; let S2 := S i2; let S3 := S i3
        m4_step_ok_c0 ur2
          (ActP.filter fun v => r v = 3).card
          (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
          (ActP.filter fun v => r v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
          (ActP.filter fun v => r v = 2 ∧ v ∈ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 2 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
          (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
          (ActP.filter fun v => r v = 2 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3).card
          (ActP.filter fun v => r v = 1 ∧ v ∈ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 1 ∧ v ∈ S0 ∧ v ∉ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
          (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∈ S2 ∧ v ∉ S3).card
          (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∈ S1 ∧ v ∉ S2 ∧ v ∈ S3).card
          (ActP.filter fun v => r v = 1 ∧ v ∉ S0 ∧ v ∉ S1 ∧ v ∈ S2 ∧ v ∈ S3).card := hstep
    dsimp only at hstep0 ⊢
    rw [hS_f i0, hS_f i1, hS_f i2, hS_f i3]
    exact hstep0
  obtain ⟨M0, hM0, M1, hM1, M2, hM2, M3, hM3, d01, d02, d03, d12, d13, d23, m0, m1, m2, m3, hcov⟩ :=
    ctx.T2_step_m4_of_c0 (tight2 := ∅) (by simp [ctx])
      (f i0) (f i1) (f i2) (f i3)
      (hf_inj.ne h01) (hf_inj.ne h02) (hf_inj.ne h03)
      (hf_inj.ne h12) (hf_inj.ne h13) (hf_inj.ne h23)
      (by rw [hS_f]; exact (hSE i0).1) (by rw [hS_f]; exact (hSE i1).1)
      (by rw [hS_f]; exact (hSE i2).1) (by rw [hS_f]; exact (hSE i3).1)
      ∅ r (fun _ _ _ => by simp [ctx])
      (fun v hv => (hinv v hv).1)
      (fun v hv => by rw [hperm v]; exact (hinv v hv).2.1)
      (fun v hv => by rw [hperm v]; exact (hinv v hv).2.2.1)
      (fun v hv hr3 => by rw [hperm v]; exact (hinv v hv).2.2.2 hr3)
      (by simpa only [hperm] using hT0_le2)
      ur2 hstep'
  let M : Fin 4 → Finset (Finset (Fin 13)) := fun i =>
    if i = i0 then M0 else if i = i1 then M1 else if i = i2 then M2 else M3
  have hM_i0 : M i0 = M0 := by simp [M]
  have hM_i1 : M i1 = M1 := by simp [M, h01.symm]
  have hM_i2 : M i2 = M2 := by simp [M, h02.symm, h12.symm]
  have hM_i3 : M i3 = M3 := by simp [M, h03.symm, h13.symm, h23.symm]
  have h4_cases : ∀ i : Fin 4, i = i0 ∨ i = i1 ∨ i = i2 ∨ i = i3 := fun i => by
    have h4 : ({i0, i1, i2, i3} : Finset (Fin 4)) = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_insert_of_notMem (by simp [h01, h02, h03]),
          card_insert_of_notMem (by simp [h12, h13]),
          card_pair h23, Fintype.card_fin]
    have hi : i ∈ ({i0, i1, i2, i3} : Finset (Fin 4)) := h4 ▸ mem_univ i
    simpa only [mem_insert, mem_singleton] using hi
  refine ⟨M, fun i => ?_, fun a b hab => ?_, fun v hv => ?_⟩
  · rcases h4_cases i with rfl | rfl | rfl | rfl
    · rw [hM_i0]; exact ⟨by simpa [hK_f] using hM0, m0⟩
    · rw [hM_i1]; exact ⟨by simpa [hK_f] using hM1, m1⟩
    · rw [hM_i2]; exact ⟨by simpa [hK_f] using hM2, m2⟩
    · rw [hM_i3]; exact ⟨by simpa [hK_f] using hM3, m3⟩
  · rcases h4_cases a with rfl | rfl | rfl | rfl <;> rcases h4_cases b with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | simp only [hM_i0, hM_i1, hM_i2, hM_i3]
    all_goals first | exact d01 | exact d01.symm | exact d02 | exact d02.symm | exact d03 | exact d03.symm | exact d12 | exact d12.symm | exact d13 | exact d13.symm | exact d23 | exact d23.symm
  · have h4 : ({i0, i1, i2, i3} : Finset (Fin 4)) = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_insert_of_notMem (by simp [h01, h02, h03]),
          card_insert_of_notMem (by simp [h12, h13]),
          card_pair h23, Fintype.card_fin]
    rw [← h4, sum_insert (by simp [h01, h02, h03]), sum_insert (by simp [h12, h13]), sum_pair h23,
        hM_i0, hM_i1, hM_i2, hM_i3]
    have hc := hcov v hv; omega


private lemma m4_small_n4_step_ok
    (u3 u2 u1 a0 a1 a2 a3 b0 b1 b2 b3 p2_12 p2_13 p2_23 p1_01 p1_02 p1_03 p1_12 p1_13 p1_23 : ℕ)
    (hn : u3 + u2 + u1 + a0 + a1 + a2 + a3 + b0 + b1 + b2 + b3 + p2_12 + p2_13 + p2_23 + p1_01 + p1_02 + p1_03 + p1_12 + p1_13 + p1_23 ≤ 4)
    (ht0 : p2_12 + p2_13 + p2_23 ≤ 1) :
    m4_step_ok_c0 false u3 u2 u1 a0 a1 a2 a3 b0 b1 b2 b3 0 0 0 p2_12 p2_13 p2_23 p1_01 p1_02 p1_03 p1_12 p1_13 p1_23 := by
  dsimp only [m4_step_ok_c0]
  have hm0 : u3 ≤ 0 ∨ max_miss_m4 (p2_12 + p2_13 + p2_23 + u3) u3 (p2_12 + p2_13 + p2_23 + u3) 0 (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) ≤ 0 := by
    by_cases hu : u3 = 0
    · exact Or.inl (by omega)
    · right; dsimp only [max_miss_m4]; split_ifs <;> omega
  refine ⟨hm0, Or.inr (Or.inl ?_)⟩
  have hmU : max_miss_m4 (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2 + (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)) u3
      (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)
      (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) ≤ 2 ∧
      (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1 ≤ 3 →
        max_miss_m4 (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2 + (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)) u3
          (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)
          (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) ≤ 1) ∧
      (u3 ≥ 3 ∨ (u3 = 2 ∧ a0 ≥ 1) ∨ a0 ≥ 2 →
        max_miss_m4 (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2 + (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)) u3
          (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)
          (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) = 0) := by
    dsimp only [max_miss_m4]; refine ⟨by split_ifs <;> omega, fun _ => by split_ifs <;> omega, fun _ => by split_ifs <;> omega⟩
  have hm11 : p2_12 + p2_13 + p2_23 +
      max_miss_m4 (p2_12 + p2_13 + p2_23 + u3 + (p1_12 + p1_13 + p1_23)) u3 (p2_12 + p2_13 + p2_23 + u3) (p1_12 + p1_13 + p1_23)
        (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) ≤ 2 := by
    dsimp only [max_miss_m4]; split_ifs <;> omega
  have hmr1 : max_miss_m4 (p2_12 + p2_13 + p2_23 + u3 + (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)) u3 (p2_12 + p2_13 + p2_23 + u3)
      (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1) (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) ≤ 2 := by
    dsimp only [max_miss_m4]; split_ifs <;> omega
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsr8 : 2 * u3 + u2 + 2 * a0 + (a1 + a2 + a3) + 2 * (0 + 0 + 0) + (p2_12 + p2_13 + p2_23) + b0 + (p1_01 + p1_02 + p1_03) +
      max_miss_m4 (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2 + (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)) u3
        (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)
        (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) ≤ 8 := by
    have := hmU.1; have := hmU.2.1; have := hmU.2.2; omega
  have hr2s1 : 0 + 0 + 0 + min (a1 + a2 + a3)
      (max_miss_m4 (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2 + (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)) u3
        (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2) (p1_12 + p1_13 + p1_23 + (b1 + b2 + b3) + u1)
        (u3 + (p2_12 + p2_13 + p2_23) + (a1 + a2 + a3) + u2)) ≤ 1 := by
    have := hmU.2.1; omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, hr2s1, by omega, Or.inl hsr8, Or.inl hsr8⟩

set_option maxHeartbeats 1200000 in
private lemma solution_aux : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro S E A r av hA4 hSE hdeg hinv hT0_le1
  let ActP := A.filter fun v => 1 ≤ r v
  have hbi0 := Star5K6Ctx.actP_bucket_identities ActP (S 0) (S 1) (S 2) (S 3) r av
    (fun v hv => (mem_filter.mp hv).2) (fun v hv => (hinv v (mem_filter.mp hv).1).1)
    (fun v _ => by dsimp only [av]; by_cases h0 : v ∈ S 0 <;> by_cases h1 : v ∈ S 1 <;> by_cases h2 : v ∈ S 2 <;> by_cases h3 : v ∈ S 3 <;> simp [h0, h1, h2, h3])
    (fun v hv => (hinv v (mem_filter.mp hv).1).2.1)
    (fun v hv hr3 => (hinv v (mem_filter.mp hv).1).2.2.2 hr3)
  have ht0_eq : (ActP.filter fun v => r v = av v).card = (A.filter fun v => 1 ≤ r v ∧ r v = av v).card := by
    congr 1; ext v; simp only [ActP, mem_filter]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have ht0_sum : (ActP.filter fun v => r v = 2 ∧ v ∈ S 0 ∧ v ∈ S 1 ∧ v ∉ S 2 ∧ v ∉ S 3).card +
      (ActP.filter fun v => r v = 2 ∧ v ∈ S 0 ∧ v ∉ S 1 ∧ v ∈ S 2 ∧ v ∉ S 3).card +
      (ActP.filter fun v => r v = 2 ∧ v ∈ S 0 ∧ v ∉ S 1 ∧ v ∉ S 2 ∧ v ∈ S 3).card +
      (ActP.filter fun v => r v = 2 ∧ v ∉ S 0 ∧ v ∈ S 1 ∧ v ∈ S 2 ∧ v ∉ S 3).card +
      (ActP.filter fun v => r v = 2 ∧ v ∉ S 0 ∧ v ∈ S 1 ∧ v ∉ S 2 ∧ v ∈ S 3).card +
      (ActP.filter fun v => r v = 2 ∧ v ∉ S 0 ∧ v ∉ S 1 ∧ v ∈ S 2 ∧ v ∈ S 3).card ≤ 1 := by
    have ht00 := hbi0.2.2.1; rw [ht0_eq] at ht00; clear * - ht00 hT0_le1; omega
  clear hbi0
  -- Pick a color i0 whose p2_c = 0 (exists since at most 1 pair has p2 > 0, covering at most 2 of 4 colors!)
  have hex_perm : ∃ (i0 i1 i2 i3 : Fin 4),
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i0 ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧
      (ActP.filter fun v => r v = 2 ∧ v ∈ S i0 ∧ v ∈ S i1 ∧ v ∉ S i2 ∧ v ∉ S i3).card = 0 ∧
      (ActP.filter fun v => r v = 2 ∧ v ∈ S i0 ∧ v ∉ S i1 ∧ v ∈ S i2 ∧ v ∉ S i3).card = 0 ∧
      (ActP.filter fun v => r v = 2 ∧ v ∈ S i0 ∧ v ∉ S i1 ∧ v ∉ S i2 ∧ v ∈ S i3).card = 0 := by
    by_cases h0 : (ActP.filter fun v => r v = 2 ∧ v ∈ S 0 ∧ v ∈ S 1 ∧ v ∉ S 2 ∧ v ∉ S 3).card +
        (ActP.filter fun v => r v = 2 ∧ v ∈ S 0 ∧ v ∉ S 1 ∧ v ∈ S 2 ∧ v ∉ S 3).card +
        (ActP.filter fun v => r v = 2 ∧ v ∈ S 0 ∧ v ∉ S 1 ∧ v ∉ S 2 ∧ v ∈ S 3).card = 0
    · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, by clear * - h0; omega, by clear * - h0; omega, by clear * - h0; omega⟩
    · by_cases h1 : (ActP.filter fun v => r v = 2 ∧ v ∈ S 0 ∧ v ∈ S 1 ∧ v ∉ S 2 ∧ v ∉ S 3).card = 1
      · refine ⟨2, 0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
        · have : (ActP.filter fun v => r v = 2 ∧ v ∈ S 0 ∧ v ∉ S 1 ∧ v ∈ S 2 ∧ v ∉ S 3).card = 0 := by clear * - ht0_sum h1; omega
          convert this using 2; ext v; simp only [mem_filter]; tauto
        · have : (ActP.filter fun v => r v = 2 ∧ v ∉ S 0 ∧ v ∈ S 1 ∧ v ∈ S 2 ∧ v ∉ S 3).card = 0 := by clear * - ht0_sum h1; omega
          convert this using 2; ext v; simp only [mem_filter]; tauto
        · have : (ActP.filter fun v => r v = 2 ∧ v ∉ S 0 ∧ v ∉ S 1 ∧ v ∈ S 2 ∧ v ∈ S 3).card = 0 := by clear * - ht0_sum h1; omega
          convert this using 2; ext v; simp only [mem_filter]; tauto
      · by_cases h2 : (ActP.filter fun v => r v = 2 ∧ v ∈ S 0 ∧ v ∉ S 1 ∧ v ∈ S 2 ∧ v ∉ S 3).card = 1
        · refine ⟨1, 0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
          · have : (ActP.filter fun v => r v = 2 ∧ v ∈ S 0 ∧ v ∈ S 1 ∧ v ∉ S 2 ∧ v ∉ S 3).card = 0 := by clear * - ht0_sum h2; omega
            convert this using 2; ext v; simp only [mem_filter]; tauto
          · have : (ActP.filter fun v => r v = 2 ∧ v ∉ S 0 ∧ v ∈ S 1 ∧ v ∈ S 2 ∧ v ∉ S 3).card = 0 := by clear * - ht0_sum h2; omega
            convert this using 2; ext v; simp only [mem_filter]; tauto
          · have : (ActP.filter fun v => r v = 2 ∧ v ∉ S 0 ∧ v ∈ S 1 ∧ v ∉ S 2 ∧ v ∈ S 3).card = 0 := by clear * - ht0_sum h2; omega
            convert this using 2; ext v; simp only [mem_filter]; tauto
        · refine ⟨1, 0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
          · have : (ActP.filter fun v => r v = 2 ∧ v ∈ S 0 ∧ v ∈ S 1 ∧ v ∉ S 2 ∧ v ∉ S 3).card = 0 := by clear * - ht0_sum h0 h1 h2; omega
            convert this using 2; ext v; simp only [mem_filter]; tauto
          · have : (ActP.filter fun v => r v = 2 ∧ v ∉ S 0 ∧ v ∈ S 1 ∧ v ∈ S 2 ∧ v ∉ S 3).card = 0 := by clear * - ht0_sum h0 h1 h2; omega
            convert this using 2; ext v; simp only [mem_filter]; tauto
          · have : (ActP.filter fun v => r v = 2 ∧ v ∉ S 0 ∧ v ∈ S 1 ∧ v ∉ S 2 ∧ v ∈ S 3).card = 0 := by clear * - ht0_sum h0 h1 h2; omega
            convert this using 2; ext v; simp only [mem_filter]; tauto
  obtain ⟨i0, i1, i2, i3, h01, h02, h03, h12, h13, h23, hp01, hp02, hp03⟩ := hex_perm
  have hav_p : ∀ v : Fin 13, av v = (if v ∈ S i0 then 0 else 1) + (if v ∈ S i1 then 0 else 1) + (if v ∈ S i2 then 0 else 1) + (if v ∈ S i3 then 0 else 1) := fun v => by
    have h4 : ({i0, i1, i2, i3} : Finset (Fin 4)) = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_insert_of_notMem (by simp [h01, h02, h03]), card_insert_of_notMem (by simp [h12, h13]), card_pair h23, Fintype.card_fin]
    have hs1 : ∑ i ∈ ({i0, i1, i2, i3} : Finset (Fin 4)), (if v ∉ S i then 1 else 0) =
        (if v ∈ S i0 then 0 else 1) + (if v ∈ S i1 then 0 else 1) + (if v ∈ S i2 then 0 else 1) + (if v ∈ S i3 then 0 else 1) := by
      rw [sum_insert (by simp [h01, h02, h03]), sum_insert (by simp [h12, h13]), sum_pair h23]; by_cases h0 : v ∈ S i0 <;> by_cases h1 : v ∈ S i1 <;> by_cases h2 : v ∈ S i2 <;> by_cases h3 : v ∈ S i3 <;> simp [h0, h1, h2, h3]
    have hs2 : ∑ i : Fin 4, (if v ∉ S i then 1 else 0) = av v := by simp [av, Fin.sum_univ_four]
    rw [← hs2, ← h4, hs1]
  have hbi := Star5K6Ctx.actP_bucket_identities ActP (S i0) (S i1) (S i2) (S i3) r av
    (fun v hv => (mem_filter.mp hv).2) (fun v hv => (hinv v (mem_filter.mp hv).1).1)
    (fun v _ => hav_p v) (fun v hv => (hinv v (mem_filter.mp hv).1).2.1)
    (fun v hv hr3 => (hinv v (mem_filter.mp hv).1).2.2.2 hr3)
  have hActP4 : ActP.card ≤ 4 := (card_le_card (filter_subset _ _)).trans hA4
  have hn4 := hbi.1; have ht0_1 := hbi.2.2.1; rw [ht0_eq] at ht0_1
  refine close_m4_of_step_c0 S E A r i0 i1 i2 i3 h01 h02 h03 h12 h13 h23 hSE hdeg hinv (hT0_le1.trans (by decide)) false ?_
  change m4_step_ok_c0 false
    (ActP.filter fun v => r v = 3).card
    (ActP.filter fun v => r v = 2 ∧ v ∉ S i0 ∧ v ∉ S i1 ∧ v ∉ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 1 ∧ v ∉ S i0 ∧ v ∉ S i1 ∧ v ∉ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 2 ∧ v ∈ S i0 ∧ v ∉ S i1 ∧ v ∉ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 2 ∧ v ∉ S i0 ∧ v ∈ S i1 ∧ v ∉ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 2 ∧ v ∉ S i0 ∧ v ∉ S i1 ∧ v ∈ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 2 ∧ v ∉ S i0 ∧ v ∉ S i1 ∧ v ∉ S i2 ∧ v ∈ S i3).card
    (ActP.filter fun v => r v = 1 ∧ v ∈ S i0 ∧ v ∉ S i1 ∧ v ∉ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 1 ∧ v ∉ S i0 ∧ v ∈ S i1 ∧ v ∉ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 1 ∧ v ∉ S i0 ∧ v ∉ S i1 ∧ v ∈ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 1 ∧ v ∉ S i0 ∧ v ∉ S i1 ∧ v ∉ S i2 ∧ v ∈ S i3).card
    (ActP.filter fun v => r v = 2 ∧ v ∈ S i0 ∧ v ∈ S i1 ∧ v ∉ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 2 ∧ v ∈ S i0 ∧ v ∉ S i1 ∧ v ∈ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 2 ∧ v ∈ S i0 ∧ v ∉ S i1 ∧ v ∉ S i2 ∧ v ∈ S i3).card
    (ActP.filter fun v => r v = 2 ∧ v ∉ S i0 ∧ v ∈ S i1 ∧ v ∈ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 2 ∧ v ∉ S i0 ∧ v ∈ S i1 ∧ v ∉ S i2 ∧ v ∈ S i3).card
    (ActP.filter fun v => r v = 2 ∧ v ∉ S i0 ∧ v ∉ S i1 ∧ v ∈ S i2 ∧ v ∈ S i3).card
    (ActP.filter fun v => r v = 1 ∧ v ∈ S i0 ∧ v ∈ S i1 ∧ v ∉ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 1 ∧ v ∈ S i0 ∧ v ∉ S i1 ∧ v ∈ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 1 ∧ v ∈ S i0 ∧ v ∉ S i1 ∧ v ∉ S i2 ∧ v ∈ S i3).card
    (ActP.filter fun v => r v = 1 ∧ v ∉ S i0 ∧ v ∈ S i1 ∧ v ∈ S i2 ∧ v ∉ S i3).card
    (ActP.filter fun v => r v = 1 ∧ v ∉ S i0 ∧ v ∈ S i1 ∧ v ∉ S i2 ∧ v ∈ S i3).card
    (ActP.filter fun v => r v = 1 ∧ v ∉ S i0 ∧ v ∉ S i1 ∧ v ∈ S i2 ∧ v ∈ S i3).card
  rw [hp01, hp02, hp03]
  exact m4_small_n4_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by linarith only [hn4, hActP4, hp01, hp02, hp03]) (by linarith only [ht0_1, hT0_le1, hp01, hp02, hp03])

end E19Leaf2T2SmallA

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := E19Leaf2T2SmallA.solution_aux
