import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1_H3_R2
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# Proof of Erdos101.erdos_101.R19.H2.R1.H3.R2.H1

Apply Mathlib's `SimpleGraph.triangle_removal` to the shadow graph of a linear
4-uniform family `{B f | f ∈ L}` on `P`, then subtract the at most `4 * L.card`
triangles lying inside a single `B f`.
-/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2.H1 := by
  intro ε hε
  let b := SimpleGraph.triangleRemovalBound ε
  have hb : 0 < b := SimpleGraph.triangleRemovalBound_pos hε
  let δ : ℝ := b / 2
  have hδ : 0 < δ := by positivity
  let N : ℕ := max 4 ⌈8 / b⌉₊
  have hN_ge : 8 / b ≤ (N : ℝ) :=
    (Nat.le_ceil (8 / b)).trans (by exact_mod_cast le_max_right 4 ⌈8 / b⌉₊)
  refine ⟨δ, hδ, N, ?_⟩
  intro P L B hNP hLcard hB4 hlin
  let G : SimpleGraph {p // p ∈ P} :=
    { Adj := fun u v => u ≠ v ∧ ∃ f ∈ L, u.1 ∈ B f ∧ v.1 ∈ B f
      symm := ⟨fun _ _ ⟨hne, f, hfL, hu, hv⟩ => ⟨hne.symm, f, hfL, hv, hu⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  -- Step 1: Lower bound #(G.cliqueFinset 3) ≥ b * P.card ^ 3 via triangle_removal.
  have hcliques_ge : b * (P.card : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hcard_eq : Fintype.card {p // p ∈ P} = P.card := Fintype.card_coe P
    have hlt' : ((G.cliqueFinset 3).card : ℝ) <
        SimpleGraph.triangleRemovalBound ε * (Fintype.card {p // p ∈ P} : ℝ) ^ 3 := by
      rw [hcard_eq]; exact hlt
    obtain ⟨G', hG'le, _, hdel, hfree⟩ := SimpleGraph.triangle_removal hlt'
    let delEdges : Finset (Sym2 {p // p ∈ P}) := G.edgeFinset \ G'.edgeFinset
    have hdel_card : (delEdges.card : ℝ) < ε * (P.card : ℝ) ^ 2 := by
      have hsub : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hG'le
      have hcard_sdiff : delEdges.card = G.edgeFinset.card - G'.edgeFinset.card :=
        Finset.card_sdiff_of_subset hsub
      have hle : G'.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
      have hcast : (delEdges.card : ℝ) = (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := by
        rw [hcard_sdiff, Nat.cast_sub hle]
      rw [hcast]
      rw [hcard_eq] at hdel
      exact_mod_cast hdel
    have hf_has_del : ∀ f ∈ L, ∃ e ∈ delEdges, ∀ u ∈ e, u.1 ∈ B f := by
      intro f hfL
      by_contra hnone
      push Not at hnone
      obtain ⟨hBP, hBcard⟩ := hB4 f hfL
      obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (B f).card)
      let S3' : Finset {p // p ∈ P} := S3.attach.image (fun x => ⟨x.1, hBP (hS3sub x.2)⟩)
      have hS3'_card : S3'.card = 3 := by
        rw [Finset.card_image_of_injective, Finset.card_attach, hS3card]
        intro a b hEq; exact Subtype.ext (congrArg (fun z : {p // p ∈ P} => z.1) hEq)
      have hclique : G'.IsNClique 3 S3' := by
        refine ⟨?_, hS3'_card⟩
        intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨⟨a, ha⟩, _, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨⟨b, hb⟩, _, rfl⟩
        have hadjG : G.Adj ⟨a, hBP (hS3sub ha)⟩ ⟨b, hBP (hS3sub hb)⟩ :=
          ⟨huv, f, hfL, hS3sub ha, hS3sub hb⟩
        have heG : s(⟨a, hBP (hS3sub ha)⟩, ⟨b, hBP (hS3sub hb)⟩) ∈ G.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr hadjG
        by_contra hnotG'
        have he_del : s(⟨a, hBP (hS3sub ha)⟩, ⟨b, hBP (hS3sub hb)⟩) ∈ delEdges :=
          Finset.mem_sdiff.mpr ⟨heG, fun hm => hnotG' (SimpleGraph.mem_edgeFinset.mp hm)⟩
        obtain ⟨w, hwe, hwB⟩ := hnone _ he_del
        simp only [Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact hwB (hS3sub ha)
        · exact hwB (hS3sub hb)
      exact hfree S3' hclique
    have hL_le_del : L.card ≤ delEdges.card := by
      have hdel_ne : delEdges.Nonempty := by
        have hLpos : 0 < L.card := by
          have : (0 : ℝ) < (L.card : ℝ) := by
            have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast (by omega : 0 < P.card)
            nlinarith
          exact_mod_cast this
        obtain ⟨f, hfL⟩ := Finset.card_pos.mp hLpos
        obtain ⟨e, he, _⟩ := hf_has_del f hfL
        exact ⟨e, he⟩
      obtain ⟨e₀, _⟩ := hdel_ne
      let pick : (ℝ × ℝ) → Sym2 {p // p ∈ P} := fun f =>
        if hfL : f ∈ L then Classical.choose (hf_has_del f hfL) else e₀
      apply Finset.card_le_card_of_injOn pick
      · intro f hf
        have hfL : f ∈ L := Finset.mem_coe.mp hf
        dsimp only [pick]; rw [dif_pos hfL]
        exact Finset.mem_coe.mpr (Classical.choose_spec (hf_has_del f hfL)).1
      · intro f₁ hf₁ f₂ hf₂ hEq
        have h1 : f₁ ∈ L := Finset.mem_coe.mp hf₁
        have h2 : f₂ ∈ L := Finset.mem_coe.mp hf₂
        dsimp only [pick] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
        have he1 := Classical.choose_spec (hf_has_del f₁ h1)
        have he2 := Classical.choose_spec (hf_has_del f₂ h2)
        obtain ⟨u, v, heuv'⟩ : ∃ u v, s(u, v) = Classical.choose (hf_has_del f₁ h1) := by
          generalize Classical.choose (hf_has_del f₁ h1) = e; induction e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
        rw [← heuv'] at he1 hEq
        have heG : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he1.1).1
        have huv : u ≠ v := heG.1
        have huv_val : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
        have hu1 : u.1 ∈ B f₁ := he1.2 u (Sym2.mem_mk_left u v)
        have hv1 : v.1 ∈ B f₁ := he1.2 v (Sym2.mem_mk_right u v)
        have hu2 : u.1 ∈ B f₂ := by rw [← hEq] at he2; exact he2.2 u (Sym2.mem_mk_left u v)
        have hv2 : v.1 ∈ B f₂ := by rw [← hEq] at he2; exact he2.2 v (Sym2.mem_mk_right u v)
        have hsub : ({u.1, v.1} : Finset (ℝ × ℝ)) ⊆ B f₁ ∩ B f₂ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hu1, hu2⟩
          · exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
        have h2le : 2 ≤ (B f₁ ∩ B f₂).card := by
          calc 2 = ({u.1, v.1} : Finset (ℝ × ℝ)).card := (Finset.card_pair huv_val).symm
            _ ≤ (B f₁ ∩ B f₂).card := Finset.card_le_card hsub
        by_contra hne
        have hle1 := hlin f₁ h1 f₂ h2 hne
        omega
    have hL_le_delR : (L.card : ℝ) ≤ (delEdges.card : ℝ) := Nat.cast_le.mpr hL_le_del
    linarith
  -- Step 2: Separate G.cliqueFinset 3 into internal vs external triangles.
  let Tri := G.cliqueFinset 3
  let TriInt := Tri.filter (fun t => ∃ f ∈ L, ∀ u ∈ t, u.1 ∈ B f)
  let TriExt := Tri.filter (fun t => ¬ ∃ f ∈ L, ∀ u ∈ t, u.1 ∈ B f)
  have hTri_split : TriInt.card + TriExt.card = Tri.card :=
    Finset.card_filter_add_card_filter_not _
  -- Step 3: Bound L.card ≤ P.card^2 and TriInt.card ≤ 4 * P.card^2.
  have hL_le_P2 : L.card ≤ P.card ^ 2 := by
    have hpair : ∀ f ∈ L, ∃ p : (ℝ × ℝ) × (ℝ × ℝ), p ∈ P ×ˢ P ∧ p.1 ≠ p.2 ∧ p.1 ∈ B f ∧ p.2 ∈ B f := by
      intro f hfL
      obtain ⟨hBP, hBcard⟩ := hB4 f hfL
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (B f).card)
      exact ⟨(a, b), Finset.mem_product.mpr ⟨hBP ha, hBP hb⟩, hab, ha, hb⟩
    let pickP : (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun f =>
      if hfL : f ∈ L then Classical.choose (hpair f hfL) else ((0, 0), (0, 0))
    have hcard_prod : (P ×ˢ P).card = P.card ^ 2 := by rw [Finset.card_product, sq]
    rw [← hcard_prod]
    apply Finset.card_le_card_of_injOn pickP
    · intro f hf
      have hfL := Finset.mem_coe.mp hf
      dsimp only [pickP]; rw [dif_pos hfL]
      exact Finset.mem_coe.mpr (Classical.choose_spec (hpair f hfL)).1
    · intro f₁ hf₁ f₂ hf₂ hEq
      have h1 := Finset.mem_coe.mp hf₁
      have h2 := Finset.mem_coe.mp hf₂
      dsimp only [pickP] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
      let p := Classical.choose (hpair f₁ h1)
      have hs1 := Classical.choose_spec (hpair f₁ h1)
      have hs2 := Classical.choose_spec (hpair f₂ h2)
      have hp12 : p.1 ∈ B f₂ := by dsimp only [p]; rw [hEq]; exact hs2.2.2.1
      have hp22 : p.2 ∈ B f₂ := by dsimp only [p]; rw [hEq]; exact hs2.2.2.2
      have hsub : ({p.1, p.2} : Finset (ℝ × ℝ)) ⊆ B f₁ ∩ B f₂ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hs1.2.2.1, hp12⟩
        · exact Finset.mem_inter.mpr ⟨hs1.2.2.2, hp22⟩
      have h2le : 2 ≤ (B f₁ ∩ B f₂).card := (Finset.card_pair hs1.2.1).symm.trans_le (Finset.card_le_card hsub)
      by_contra hne
      have hle1 := hlin f₁ h1 f₂ h2 hne
      omega
  have hTriInt_le : TriInt.card ≤ 4 * P.card ^ 2 := by
    have hsub : TriInt ⊆ L.biUnion (fun f => Tri.filter (fun t => ∀ u ∈ t, u.1 ∈ B f)) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htTri, ⟨f, hfL, htu⟩⟩
      exact Finset.mem_biUnion.mpr ⟨f, hfL, Finset.mem_filter.mpr ⟨htTri, htu⟩⟩
    have hf4 : ∀ f ∈ L, (Tri.filter (fun t => ∀ u ∈ t, u.1 ∈ B f)).card ≤ 4 := by
      intro f hfL
      let imgF : Finset (Finset (ℝ × ℝ)) :=
        (Tri.filter (fun t => ∀ u ∈ t, u.1 ∈ B f)).image (fun t => t.image Subtype.val)
      have hinj : Set.InjOn (fun t : Finset {p // p ∈ P} => t.image Subtype.val)
          ((Tri.filter (fun t => ∀ u ∈ t, u.1 ∈ B f)) : Set (Finset {p // p ∈ P})) := by
        intro t₁ _ t₂ _ hEq
        dsimp only at hEq
        ext u
        constructor
        · intro hu
          have hmem : u.1 ∈ t₂.image Subtype.val := by rw [← hEq]; exact Finset.mem_image_of_mem _ hu
          rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
          have : v = u := Subtype.ext hvu; rwa [← this]
        · intro hu
          have hmem : u.1 ∈ t₁.image Subtype.val := by rw [hEq]; exact Finset.mem_image_of_mem _ hu
          rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
          have : v = u := Subtype.ext hvu; rwa [← this]
      rw [← Finset.card_image_of_injOn hinj]
      have hsub3 : imgF ⊆ (B f).powersetCard 3 := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
        rcases Finset.mem_filter.mp ht with ⟨htTri, htu⟩
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact htu u hu
        · rw [Finset.card_image_of_injective _ Subtype.val_injective]
          exact (SimpleGraph.mem_cliqueFinset_iff.mp htTri).2
      calc imgF.card ≤ ((B f).powersetCard 3).card := Finset.card_le_card hsub3
        _ = Nat.choose (B f).card 3 := Finset.card_powersetCard 3 (B f)
        _ = 4 := by rw [(hB4 f hfL).2]; decide
    calc TriInt.card ≤ ∑ f ∈ L, (Tri.filter (fun t => ∀ u ∈ t, u.1 ∈ B f)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ L, 4 := Finset.sum_le_sum hf4
      _ = L.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * P.card ^ 2 := by linarith
  -- Step 4: Inject TriExt into Target.
  let edge (a b : ℝ × ℝ) := ∃ f ∈ L, a ∈ B f ∧ b ∈ B f
  let Target := (P ×ˢ (P ×ˢ P)).filter fun t =>
      edge t.1 t.2.1 ∧ edge t.2.1 t.2.2 ∧ edge t.2.2 t.1 ∧
      ¬ ∃ f ∈ L, t.1 ∈ B f ∧ t.2.1 ∈ B f ∧ t.2.2 ∈ B f
  have hExt_le : TriExt.card ≤ Target.card := by
    have htriple : ∀ t ∈ TriExt, ∃ p : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)),
        p ∈ Target ∧ t.image Subtype.val = {p.1, p.2.1, p.2.2} := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htTri, hnotInt⟩
      have hcl := SimpleGraph.mem_cliqueFinset_iff.mp htTri
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcl.2
      have hadj_uv : G.Adj u v := hcl.1 (by simp) (by simp) huv
      have hadj_vw : G.Adj v w := hcl.1 (by simp) (by simp) hvw
      have hadj_wu : G.Adj w u := hcl.1 (by simp) (by simp) huw.symm
      refine ⟨(u.1, v.1, w.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨u.2, Finset.mem_product.mpr ⟨v.2, w.2⟩⟩,
        hadj_uv.2, hadj_vw.2, hadj_wu.2, ?_⟩, by simp⟩
      rintro ⟨f, hfL, huB, hvB, hwB⟩
      apply hnotInt
      refine ⟨f, hfL, fun x hx => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    let pickT : Finset {p // p ∈ P} → (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) := fun t =>
      if ht : t ∈ TriExt then Classical.choose (htriple t ht) else ((0, 0), (0, 0), (0, 0))
    apply Finset.card_le_card_of_injOn pickT
    · intro t ht
      have ht' := Finset.mem_coe.mp ht
      dsimp only [pickT]; rw [dif_pos ht']
      exact Finset.mem_coe.mpr (Classical.choose_spec (htriple t ht')).1
    · intro t₁ ht₁ t₂ ht₂ hEq
      have h1 := Finset.mem_coe.mp ht₁
      have h2 := Finset.mem_coe.mp ht₂
      dsimp only [pickT] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
      have hs1 := (Classical.choose_spec (htriple t₁ h1)).2
      have hs2 := (Classical.choose_spec (htriple t₂ h2)).2
      rw [← hEq] at hs2
      have himg_eq : t₁.image Subtype.val = t₂.image Subtype.val := hs1.trans hs2.symm
      ext u
      constructor
      · intro hu
        have hmem : u.1 ∈ t₂.image Subtype.val := by rw [← himg_eq]; exact Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
        have : v = u := Subtype.ext hvu; rwa [← this]
      · intro hu
        have hmem : u.1 ∈ t₁.image Subtype.val := by rw [himg_eq]; exact Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
        have : v = u := Subtype.ext hvu; rwa [← this]
  -- Step 5: Combine bounds.
  have hTriIntR : (TriInt.card : ℝ) ≤ 4 * (P.card : ℝ) ^ 2 := by exact_mod_cast hTriInt_le
  have h4le : 4 * (P.card : ℝ) ^ 2 ≤ (b / 2) * (P.card : ℝ) ^ 3 := by
    have hNPR : (N : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hNP
    have hbN : 8 ≤ b * (N : ℝ) := by have := (div_le_iff₀ hb).mp hN_ge; linarith
    have hP2 : (0 : ℝ) ≤ (P.card : ℝ) ^ 2 := sq_nonneg _
    have h1 : 4 ≤ b / 2 * (P.card : ℝ) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hP2
    linarith
  have hsplitR : (TriInt.card : ℝ) + (TriExt.card : ℝ) = (Tri.card : ℝ) := by exact_mod_cast hTri_split
  have hExtR : (TriExt.card : ℝ) ≤ (Target.card : ℝ) := Nat.cast_le.mpr hExt_le
  change δ * (P.card : ℝ) ^ 3 ≤ (Target.card : ℝ)
  dsimp only [δ]
  linarith
