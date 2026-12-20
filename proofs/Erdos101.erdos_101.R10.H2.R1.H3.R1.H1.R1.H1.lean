-- Adapted from merged Apache-2.0 proofs/Erdos101.erdos_101.R10.H2.R1.H3.R1.H1.lean
import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1
import Mathlib

namespace OMAProofR10H1R1H1

open Finset
open scoped Classical BigOperators

theorem main : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1.H1 := by
  intro ε hε
  let τ : ℝ := SimpleGraph.triangleRemovalBound ε
  have hτ : 0 < τ := SimpleGraph.triangleRemovalBound_pos hε
  refine ⟨τ / 24, by positivity, 1, ?_⟩
  intro α β _ _ U C B hn hC hB hlin
  set n : ℕ := U.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let adj : α → α → Prop := fun x y => x ≠ y ∧ ∃ c ∈ C, x ∈ B c ∧ y ∈ B c
  have hadj_symm : ∀ {x y : α}, adj x y → adj y x := fun ⟨hne, c, hc, hx, hy⟩ =>
    ⟨hne.symm, c, hc, hy, hx⟩
  let G : SimpleGraph {x : α // x ∈ U} :=
    { Adj := fun x y => adj x.1 y.1
      symm := ⟨fun _ _ h => hadj_symm h⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hcardV : Fintype.card {x : α // x ∈ U} = n := Fintype.card_coe U
  have htri_ex : ∀ c ∈ C, ∃ S : Finset α, S ⊆ B c ∧ S.card = 3 := fun c hc =>
    Finset.exists_subset_card_eq (by rw [(hB c hc).2]; omega)
  let triOf : β → Finset {x : α // x ∈ U} := fun c =>
    if h : c ∈ C then
      Finset.univ.filter (fun x : {x : α // x ∈ U} => x.1 ∈ (htri_ex c h).choose)
    else ∅
  have htri_sub : ∀ c ∈ C, ∀ x ∈ triOf c, x.1 ∈ B c := by
    intro c hc x hx
    simp only [triOf, dif_pos hc, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact (htri_ex c hc).choose_spec.1 hx
  have htri_card : ∀ c ∈ C, (triOf c).card = 3 := by
    intro c hc
    have hsub : (htri_ex c hc).choose ⊆ U :=
      (htri_ex c hc).choose_spec.1.trans (hB c hc).1
    have hbij : (triOf c).card = (htri_ex c hc).choose.card := by
      simp only [triOf, dif_pos hc]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ heq
        exact Subtype.ext heq
      · intro y hy
        exact ⟨⟨y, hsub hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    rw [hbij, (htri_ex c hc).choose_spec.2]
  have htri_clique : ∀ c ∈ C, triOf c ∈ G.cliqueFinset 3 := by
    intro c hc
    rw [SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨?_, htri_card c hc⟩
    intro x hx y hy hne
    exact ⟨fun h => hne (Subtype.ext h), c, hc, htri_sub c hc x hx, htri_sub c hc y hy⟩
  have htri_inj : Set.InjOn triOf (C : Set β) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hc₁' : c₁ ∈ C := Finset.mem_coe.mp hc₁
    have hc₂' : c₂ ∈ C := Finset.mem_coe.mp hc₂
    have h2 : 1 < (triOf c₁).card := by rw [htri_card c₁ hc₁']; omega
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp h2
    have hxy : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hx₂ : x ∈ triOf c₂ := heq ▸ hx
    have hy₂ : y ∈ triOf c₂ := heq ▸ hy
    exact hlin c₁ hc₁' c₂ hc₂' x.1 (htri_sub c₁ hc₁' x hx) y.1 (htri_sub c₁ hc₁' y hy) hxy
      (htri_sub c₂ hc₂' x hx₂) (htri_sub c₂ hc₂' y hy₂)
  let tris : Finset (Finset {x : α // x ∈ U}) := C.image triOf
  have htris_sub : tris ⊆ G.cliqueFinset 3 := by
    intro t ht
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
    exact htri_clique c hc
  have htris_pd :
      (tris : Set (Finset {x : α // x ∈ U})).Pairwise
        fun s t => (s ∩ t : Set {x : α // x ∈ U}).Subsingleton := by
    intro s hs t ht hst
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    have hcne : c₁ ≠ c₂ := fun h => hst (congrArg triOf h)
    intro x hx y hy
    by_contra hne
    have hxy : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    exact hcne (hlin c₁ hc₁ c₂ hc₂ x.1 (htri_sub c₁ hc₁ x (Finset.mem_coe.mp hx.1))
      y.1 (htri_sub c₁ hc₁ y (Finset.mem_coe.mp hy.1)) hxy
      (htri_sub c₂ hc₂ x (Finset.mem_coe.mp hx.2))
      (htri_sub c₂ hc₂ y (Finset.mem_coe.mp hy.2)))
  have htris_big : ε * ((Fintype.card {x : α // x ∈ U} ^ 2 : ℕ) : ℝ) ≤ (tris.card : ℝ) := by
    rw [Finset.card_image_of_injOn htri_inj, hcardV]
    simpa [Nat.cast_pow] using hC
  have hfar : G.FarFromTriangleFree ε :=
    SimpleGraph.farFromTriangleFree_of_disjoint_triangles tris htris_sub htris_pd htris_big
  have hcliques : τ * (n : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
    have h := hfar.le_card_cliqueFinset
    rwa [hcardV] at h
  let E_ord : Finset (α × α) := (U ×ˢ U).filter (fun e => adj e.1 e.2)
  let N_comm : α × α → Finset α := fun e => U.filter (fun z => adj z e.1 ∧ adj z e.2)
  let d : α × α → ℕ := fun e => (N_comm e).card
  let Tri : Finset ((α × α) × α) :=
    E_ord.biUnion (fun e => (N_comm e).image (fun z => (e, z)))
  have hTri_card : Tri.card = ∑ e ∈ E_ord, d e := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun e _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro e₁ _ e₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨z₂, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
  have htri_le_sum : (G.cliqueFinset 3).card ≤ ∑ e ∈ E_ord, d e := by
    rw [← hTri_card]
    have hpick : ∀ t ∈ G.cliqueFinset 3,
        ∃ x y z : {u : α // u ∈ U}, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {x, y, z} := by
      intro t ht
      exact SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp ht)
    obtain ⟨x₀, _⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    let toTri : Finset {u : α // u ∈ U} → (α × α) × α := fun t =>
      if h : t ∈ G.cliqueFinset 3 then
        let x := (hpick t h).choose
        let y := (hpick t h).choose_spec.choose
        let z := (hpick t h).choose_spec.choose_spec.choose
        ((x.1, y.1), z.1)
      else ((x₀, x₀), x₀)
    refine Finset.card_le_card_of_injOn toTri ?_ ?_
    · intro t ht
      have ht' : t ∈ G.cliqueFinset 3 := Finset.mem_coe.mp ht
      simp only [toTri, dif_pos ht']
      set x := (hpick t ht').choose
      set y := (hpick t ht').choose_spec.choose
      set z := (hpick t ht').choose_spec.choose_spec.choose
      have hspec := (hpick t ht').choose_spec.choose_spec.choose_spec
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(x.1, y.1), ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.2, y.2⟩, hspec.1⟩
      · exact Finset.mem_image.mpr ⟨z.1, Finset.mem_filter.mpr ⟨z.2, hadj_symm hspec.2.1, hadj_symm hspec.2.2.1⟩, rfl⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : t₁ ∈ G.cliqueFinset 3 := Finset.mem_coe.mp ht₁
      have ht₂' : t₂ ∈ G.cliqueFinset 3 := Finset.mem_coe.mp ht₂
      simp only [toTri, dif_pos ht₁', dif_pos ht₂'] at heq
      have h1 := (hpick t₁ ht₁').choose_spec.choose_spec.choose_spec.2.2.2
      have h2 := (hpick t₂ ht₂').choose_spec.choose_spec.choose_spec.2.2.2
      have hx := Subtype.ext (Prod.mk.inj (Prod.mk.inj heq).1).1
      have hy := Subtype.ext (Prod.mk.inj (Prod.mk.inj heq).1).2
      have hz := Subtype.ext (Prod.mk.inj heq).2
      rw [h1, h2]
      have htriple : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : {u : α // u ∈ U},
          a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → ({a₁, b₁, c₁} : Finset _) = {a₂, b₂, c₂} := by
        rintro _ _ _ _ _ _ rfl rfl rfl; rfl
      exact htriple _ _ _ _ _ _ hx hy hz
  have hsum_d : τ * (n : ℝ) ^ 3 ≤ ∑ e ∈ E_ord, (d e : ℝ) := by
    have hcast : ((G.cliqueFinset 3).card : ℝ) ≤ ∑ e ∈ E_ord, (d e : ℝ) := by
      exact_mod_cast htri_le_sum
    exact hcliques.trans hcast
  -- Discard edges with small codegree < (τ / 2) * n
  let E_rich : Finset (α × α) := E_ord.filter (fun e => τ / 2 * (n : ℝ) ≤ (d e : ℝ))
  let E_poor : Finset (α × α) := E_ord.filter (fun e => ¬ (τ / 2 * (n : ℝ) ≤ (d e : ℝ)))
  have hE_card : (E_ord.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : E_ord.card ≤ (U ×ˢ U).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product] at h1
    have h2 : (E_ord.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h1
    nlinarith
  have hsum_split : ∑ e ∈ E_ord, (d e : ℝ) = ∑ e ∈ E_rich, (d e : ℝ) + ∑ e ∈ E_poor, (d e : ℝ) := by
    exact (Finset.sum_filter_add_sum_filter_not E_ord (fun e => τ / 2 * (n : ℝ) ≤ (d e : ℝ)) (fun e => (d e : ℝ))).symm
  have hpoor_ub : ∑ e ∈ E_poor, (d e : ℝ) ≤ τ / 2 * (n : ℝ) ^ 3 := by
    calc
      ∑ e ∈ E_poor, (d e : ℝ) ≤ ∑ _e ∈ E_poor, (τ / 2 * (n : ℝ)) := by
        refine Finset.sum_le_sum fun e he => ?_
        have hlt := (Finset.mem_filter.mp he).2
        linarith
      _ = (E_poor.card : ℝ) * (τ / 2 * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (E_ord.card : ℝ) * (τ / 2 * (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (n : ℝ) ^ 2 * (τ / 2 * (n : ℝ)) := mul_le_mul_of_nonneg_right hE_card (by positivity)
      _ = τ / 2 * (n : ℝ) ^ 3 := by ring
  have hrich_sum : τ / 2 * (n : ℝ) ^ 3 ≤ ∑ e ∈ E_rich, (d e : ℝ) := by linarith
  have hrich_ub : ∑ e ∈ E_rich, (d e : ℝ) ≤ (E_rich.card : ℝ) * (n : ℝ) := by
    calc
      ∑ e ∈ E_rich, (d e : ℝ) ≤ ∑ _e ∈ E_rich, (n : ℝ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ U)
      _ = (E_rich.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hrich_card : τ / 2 * (n : ℝ) ^ 2 ≤ (E_rich.card : ℝ) := by
    have hmul : (τ / 2 * (n : ℝ) ^ 2) * (n : ℝ) ≤ (E_rich.card : ℝ) * (n : ℝ) := by nlinarith
    exact le_of_mul_le_mul_right hmul hn_pos
  -- Each block covers at most 12 ordered edges of E_rich
  let D : Finset β := C.filter (fun c => ∃ x ∈ B c, ∃ y ∈ B c, x ≠ y ∧ τ / 2 * (n : ℝ) ≤ (d (x, y) : ℝ))
  have hrich_le_D : E_rich.card ≤ 12 * D.card := by
    have hsub : E_rich ⊆ D.biUnion (fun c => (B c).offDiag) := by
      intro ⟨x, y⟩ hxy
      obtain ⟨hE, hdeg⟩ := Finset.mem_filter.mp hxy
      obtain ⟨_, hne, c, hc, hx, hy⟩ := Finset.mem_filter.mp hE
      refine Finset.mem_biUnion.mpr ⟨c, ?_, Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩⟩
      exact Finset.mem_filter.mpr ⟨hc, x, hx, y, hy, hne, hdeg⟩
    calc
      E_rich.card ≤ (D.biUnion (fun c => (B c).offDiag)).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ D, (B c).offDiag.card := Finset.card_biUnion_le
      _ = ∑ _c ∈ D, 12 := by
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.offDiag_card, (hB c (Finset.mem_filter.mp hc).1).2]
      _ = 12 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hD_card : τ / 24 * (n : ℝ) ^ 2 ≤ (D.card : ℝ) := by
    have hcast : (E_rich.card : ℝ) ≤ 12 * (D.card : ℝ) := by exact_mod_cast hrich_le_D
    linarith
  let W : β → Finset α := fun c =>
    if h : c ∈ D then
      let hex := (Finset.mem_filter.mp h).2
      let x := hex.choose
      let y := hex.choose_spec.2.choose
      N_comm (x, y)
    else ∅
  refine ⟨D, Finset.filter_subset _ C, W, hD_card, ?_⟩
  intro c hc
  simp only [W, dif_pos hc]
  set hex := (Finset.mem_filter.mp hc).2
  set x := hex.choose
  set hx := hex.choose_spec.1
  set y := hex.choose_spec.2.choose
  set hy := hex.choose_spec.2.choose_spec.1
  set hne := hex.choose_spec.2.choose_spec.2.1
  set hdeg := hex.choose_spec.2.choose_spec.2.2
  refine ⟨Finset.filter_subset _ U, ?_, x, hx, y, hy, hne, ?_⟩
  · change τ / 24 * (n : ℝ) ≤ (d (x, y) : ℝ)
    linarith
  · intro p hp
    exact (Finset.mem_filter.mp hp).2

end OMAProofR10H1R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1.H1 := OMAProofR10H1R1H1.main
