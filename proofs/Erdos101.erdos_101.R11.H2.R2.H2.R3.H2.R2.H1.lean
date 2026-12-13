import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2_H2_R3_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# Proof of Erdos101.erdos_101.R11.H2.R2.H2.R3.H2.R2.H1

Apply Mathlib's `SimpleGraph.triangle_removal` to the graph of pairs covered by
the linear 4-uniform family `Q` on `Z`, then subtract the at most `4 * Q.card`
triangles lying inside a single 4-set of `Q`.
-/

open scoped Classical Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3_H2_R2.H1 := by
  intro η hη
  let b := SimpleGraph.triangleRemovalBound η
  have hb : 0 < b := SimpleGraph.triangleRemovalBound_pos hη
  let δ : ℝ := b / 2
  have hδ : 0 < δ := by positivity
  let N : ℕ := max 4 ⌈8 / b⌉₊
  have hN_ge : 8 / b ≤ (N : ℝ) :=
    (Nat.le_ceil (8 / b)).trans (by exact_mod_cast le_max_right 4 ⌈8 / b⌉₊)
  refine ⟨δ, hδ, N, ?_⟩
  intro Z Q hNZ hQ4 hlin hQcard
  -- Define the SimpleGraph G on subtype α = {z // z ∈ Z}.
  let G : SimpleGraph {z // z ∈ Z} :=
    { Adj := fun u v => u ≠ v ∧ ∃ F ∈ Q, u.1 ∈ F ∧ v.1 ∈ F
      symm := ⟨fun _ _ ⟨hne, F, hFQ, hu, hv⟩ => ⟨hne.symm, F, hFQ, hv, hu⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  -- Step 1: Lower bound #(G.cliqueFinset 3) ≥ b * Z.card ^ 3 via triangle_removal.
  have hcliques_ge : b * (Z.card : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hcard_eq : Fintype.card {z // z ∈ Z} = Z.card := Fintype.card_coe Z
    have hlt' : ((G.cliqueFinset 3).card : ℝ) < SimpleGraph.triangleRemovalBound η * (Fintype.card {z // z ∈ Z} : ℝ) ^ 3 := by
      rw [hcard_eq]; exact hlt
    obtain ⟨G', hG'le, _, hdel, hfree⟩ := SimpleGraph.triangle_removal hlt'
    -- Every F ∈ Q has at least one edge deleted in G \ G' (otherwise F contains a triangle in G').
    let delEdges : Finset (Sym2 {z // z ∈ Z}) := G.edgeFinset \ G'.edgeFinset
    have hdel_card : (delEdges.card : ℝ) < η * (Z.card : ℝ) ^ 2 := by
      have hsub : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hG'le
      have hcard_sdiff : delEdges.card = G.edgeFinset.card - G'.edgeFinset.card :=
        Finset.card_sdiff_of_subset hsub
      have hle : G'.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
      have hcast : (delEdges.card : ℝ) = (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := by
        rw [hcard_sdiff, Nat.cast_sub hle]
      rw [hcast]
      rw [hcard_eq] at hdel
      exact_mod_cast hdel
    have hF_has_del : ∀ F ∈ Q, ∃ e ∈ delEdges, ∀ u ∈ e, u.1 ∈ F := by
      intro F hFQ
      by_contra hnone
      push Not at hnone
      obtain ⟨hFZ, hFcard⟩ := hQ4 F hFQ
      obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ F.card)
      let S3' : Finset {z // z ∈ Z} := S3.attach.image (fun x => ⟨x.1, hFZ (hS3sub x.2)⟩)
      have hS3'_card : S3'.card = 3 := by
        rw [Finset.card_image_of_injective, Finset.card_attach, hS3card]
        intro a b hEq
        exact Subtype.ext (congrArg (fun z : {z // z ∈ Z} => z.1) hEq)
      have hclique : G'.IsNClique 3 S3' := by
        refine ⟨?_, hS3'_card⟩
        intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨⟨a, ha⟩, _, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨⟨b, hb⟩, _, rfl⟩
        have hadjG : G.Adj ⟨a, hFZ (hS3sub ha)⟩ ⟨b, hFZ (hS3sub hb)⟩ :=
          ⟨huv, F, hFQ, hS3sub ha, hS3sub hb⟩
        have heG : s(⟨a, hFZ (hS3sub ha)⟩, ⟨b, hFZ (hS3sub hb)⟩) ∈ G.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr hadjG
        by_contra hnotG'
        have he_del : s(⟨a, hFZ (hS3sub ha)⟩, ⟨b, hFZ (hS3sub hb)⟩) ∈ delEdges :=
          Finset.mem_sdiff.mpr ⟨heG, fun hm => hnotG' (SimpleGraph.mem_edgeFinset.mp hm)⟩
        obtain ⟨w, hwe, hwF⟩ := hnone _ he_del
        simp only [Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact hwF (hS3sub ha)
        · exact hwF (hS3sub hb)
      exact hfree S3' hclique
    -- Distinct F₁ ≠ F₂ ∈ Q cannot share a deleted edge (since |F₁ ∩ F₂| ≤ 1).
    have hQ_le_del : Q.card ≤ delEdges.card := by
      have hdel_ne : delEdges.Nonempty := by
        have hQpos : 0 < Q.card := by
          have : (0 : ℝ) < (Q.card : ℝ) := by
            have hZpos : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast (by omega : 0 < Z.card)
            nlinarith
          exact_mod_cast this
        obtain ⟨F, hFQ⟩ := Finset.card_pos.mp hQpos
        obtain ⟨e, he, _⟩ := hF_has_del F hFQ
        exact ⟨e, he⟩
      obtain ⟨e₀, _⟩ := hdel_ne
      let pick : Finset ℂ → Sym2 {z // z ∈ Z} := fun F =>
        if hFQ : F ∈ Q then Classical.choose (hF_has_del F hFQ) else e₀
      apply Finset.card_le_card_of_injOn pick
      · intro F hF
        have hFQ : F ∈ Q := Finset.mem_coe.mp hF
        dsimp only [pick]; rw [dif_pos hFQ]
        exact Finset.mem_coe.mpr (Classical.choose_spec (hF_has_del F hFQ)).1
      · intro F₁ hF₁ F₂ hF₂ hEq
        have h1 : F₁ ∈ Q := Finset.mem_coe.mp hF₁
        have h2 : F₂ ∈ Q := Finset.mem_coe.mp hF₂
        dsimp only [pick] at hEq
        rw [dif_pos h1, dif_pos h2] at hEq
        have he1 := Classical.choose_spec (hF_has_del F₁ h1)
        have he2 := Classical.choose_spec (hF_has_del F₂ h2)
        obtain ⟨u, v, heuv'⟩ : ∃ u v, s(u, v) = Classical.choose (hF_has_del F₁ h1) := by
          generalize Classical.choose (hF_has_del F₁ h1) = e; induction e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
        rw [← heuv'] at he1 hEq
        have heG : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he1.1).1
        have huv : u ≠ v := heG.1
        have huv_val : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
        have hu1 : u.1 ∈ F₁ := he1.2 u (Sym2.mem_mk_left u v)
        have hv1 : v.1 ∈ F₁ := he1.2 v (Sym2.mem_mk_right u v)
        have hu2 : u.1 ∈ F₂ := by rw [← hEq] at he2; exact he2.2 u (Sym2.mem_mk_left u v)
        have hv2 : v.1 ∈ F₂ := by rw [← hEq] at he2; exact he2.2 v (Sym2.mem_mk_right u v)
        have hsub : ({u.1, v.1} : Finset ℂ) ⊆ F₁ ∩ F₂ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hu1, hu2⟩
          · exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
        have h2le : 2 ≤ (F₁ ∩ F₂).card := by
          calc 2 = ({u.1, v.1} : Finset ℂ).card := (Finset.card_pair huv_val).symm
            _ ≤ (F₁ ∩ F₂).card := Finset.card_le_card hsub
        exact hlin F₁ h1 F₂ h2 h2le
    have hQ_le_delR : (Q.card : ℝ) ≤ (delEdges.card : ℝ) := Nat.cast_le.mpr hQ_le_del
    linarith
  -- Step 2: Separate G.cliqueFinset 3 into internal (all 3 in one F ∈ Q) vs external triangles.
  let Tri := G.cliqueFinset 3
  let TriInt := Tri.filter (fun t => ∃ F ∈ Q, ∀ u ∈ t, u.1 ∈ F)
  let TriExt := Tri.filter (fun t => ¬ ∃ F ∈ Q, ∀ u ∈ t, u.1 ∈ F)
  have hTri_split : TriInt.card + TriExt.card = Tri.card :=
    Finset.card_filter_add_card_filter_not _
  -- Step 3: Bound TriInt.card ≤ 4 * Q.card ≤ 4 * Z.card^2.
  have hQ_le_Z2 : Q.card ≤ Z.card ^ 2 := by
    -- Each F ∈ Q contains a pair in Z ×ˢ Z, and distinct F ∈ Q share at most 1 point.
    have hpair : ∀ F ∈ Q, ∃ p : ℂ × ℂ, p ∈ Z ×ˢ Z ∧ p.1 ≠ p.2 ∧ p.1 ∈ F ∧ p.2 ∈ F := by
      intro F hFQ
      obtain ⟨hFZ, hFcard⟩ := hQ4 F hFQ
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
      exact ⟨(a, b), Finset.mem_product.mpr ⟨hFZ ha, hFZ hb⟩, hab, ha, hb⟩
    let pickP : Finset ℂ → ℂ × ℂ := fun F =>
      if hFQ : F ∈ Q then Classical.choose (hpair F hFQ) else (0, 0)
    have hcard_prod : (Z ×ˢ Z).card = Z.card ^ 2 := by rw [Finset.card_product, sq]
    rw [← hcard_prod]
    apply Finset.card_le_card_of_injOn pickP
    · intro F hF
      have hFQ := Finset.mem_coe.mp hF
      dsimp only [pickP]; rw [dif_pos hFQ]
      exact Finset.mem_coe.mpr (Classical.choose_spec (hpair F hFQ)).1
    · intro F₁ hF₁ F₂ hF₂ hEq
      have h1 := Finset.mem_coe.mp hF₁
      have h2 := Finset.mem_coe.mp hF₂
      dsimp only [pickP] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
      let p := Classical.choose (hpair F₁ h1)
      have hs1 := Classical.choose_spec (hpair F₁ h1)
      have hs2 := Classical.choose_spec (hpair F₂ h2)
      have hp12 : p.1 ∈ F₂ := by dsimp only [p]; rw [hEq]; exact hs2.2.2.1
      have hp22 : p.2 ∈ F₂ := by dsimp only [p]; rw [hEq]; exact hs2.2.2.2
      have hsub : ({p.1, p.2} : Finset ℂ) ⊆ F₁ ∩ F₂ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hs1.2.2.1, hp12⟩
        · exact Finset.mem_inter.mpr ⟨hs1.2.2.2, hp22⟩
      exact hlin F₁ h1 F₂ h2 ((Finset.card_pair hs1.2.1).symm.trans_le (Finset.card_le_card hsub))
  have hTriInt_le : TriInt.card ≤ 4 * Z.card ^ 2 := by
    have hsub : TriInt ⊆ Q.biUnion (fun F => Tri.filter (fun t => ∀ u ∈ t, u.1 ∈ F)) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htTri, ⟨F, hFQ, htu⟩⟩
      exact Finset.mem_biUnion.mpr ⟨F, hFQ, Finset.mem_filter.mpr ⟨htTri, htu⟩⟩
    have hF4 : ∀ F ∈ Q, (Tri.filter (fun t => ∀ u ∈ t, u.1 ∈ F)).card ≤ 4 := by
      intro F hFQ
      let imgF : Finset (Finset ℂ) := (Tri.filter (fun t => ∀ u ∈ t, u.1 ∈ F)).image (fun t => t.image Subtype.val)
      have hinj : Set.InjOn (fun t : Finset {z // z ∈ Z} => t.image Subtype.val)
          ((Tri.filter (fun t => ∀ u ∈ t, u.1 ∈ F)) : Set (Finset {z // z ∈ Z})) := by
        intro t₁ _ t₂ _ hEq
        dsimp only at hEq
        ext u
        constructor
        · intro hu
          have hmem : u.1 ∈ t₂.image Subtype.val := by rw [← hEq]; exact Finset.mem_image_of_mem _ hu
          rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
          have : v = u := Subtype.ext hvu
          rwa [← this]
        · intro hu
          have hmem : u.1 ∈ t₁.image Subtype.val := by rw [hEq]; exact Finset.mem_image_of_mem _ hu
          rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
          have : v = u := Subtype.ext hvu
          rwa [← this]
      rw [← Finset.card_image_of_injOn hinj]
      have hsub3 : imgF ⊆ F.powersetCard 3 := by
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
      calc imgF.card ≤ (F.powersetCard 3).card := Finset.card_le_card hsub3
        _ = Nat.choose F.card 3 := Finset.card_powersetCard 3 F
        _ = 4 := by rw [(hQ4 F hFQ).2]; decide
    calc TriInt.card ≤ ∑ F ∈ Q, (Tri.filter (fun t => ∀ u ∈ t, u.1 ∈ F)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _F ∈ Q, 4 := Finset.sum_le_sum hF4
      _ = Q.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * Z.card ^ 2 := by linarith
  -- Step 4: Inject TriExt into the target ordered-triple set.
  let Target := (Z ×ˢ (Z ×ˢ Z)).filter (fun t =>
      ∃ L ∈ Q, ∃ M ∈ Q, ∃ K ∈ Q,
        L ≠ M ∧ M ≠ K ∧ K ≠ L ∧
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
        t.1 ∈ L ∧ t.2.1 ∈ L ∧ t.2.1 ∈ M ∧ t.2.2 ∈ M ∧
        t.2.2 ∈ K ∧ t.1 ∈ K)
  have hExt_le : TriExt.card ≤ Target.card := by
    have htriple : ∀ t ∈ TriExt, ∃ p : ℂ × (ℂ × ℂ),
        p ∈ Target ∧ t.image Subtype.val = {p.1, p.2.1, p.2.2} := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htTri, hnotInt⟩
      have hcl := SimpleGraph.mem_cliqueFinset_iff.mp htTri
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcl.2
      have hadj_uv : G.Adj u v := hcl.1 (by simp) (by simp) huv
      have hadj_vw : G.Adj v w := hcl.1 (by simp) (by simp) hvw
      have hadj_wu : G.Adj w u := hcl.1 (by simp) (by simp) huw.symm
      obtain ⟨_, L, hLQ, huL, hvL⟩ := hadj_uv
      obtain ⟨_, M, hMQ, hvM, hwM⟩ := hadj_vw
      obtain ⟨_, K, hKQ, hwK, huK⟩ := hadj_wu
      have hLM : L ≠ M := by
        intro hEq; subst hEq
        apply hnotInt
        refine ⟨L, hLQ, fun x hx => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hMK : M ≠ K := by
        intro hEq; subst hEq
        apply hnotInt
        refine ⟨M, hMQ, fun x hx => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hKL : K ≠ L := by
        intro hEq; subst hEq
        apply hnotInt
        refine ⟨K, hKQ, fun x hx => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      refine ⟨(u.1, v.1, w.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨u.2, Finset.mem_product.mpr ⟨v.2, w.2⟩⟩,
        L, hLQ, M, hMQ, K, hKQ, hLM, hMK, hKL,
        fun h => huv (Subtype.ext h), fun h => hvw (Subtype.ext h), fun h => huw (Subtype.ext h.symm),
        huL, hvL, hvM, hwM, hwK, huK⟩, ?_⟩
      simp
    let pickT : Finset {z // z ∈ Z} → ℂ × (ℂ × ℂ) := fun t =>
      if ht : t ∈ TriExt then Classical.choose (htriple t ht) else (0, 0, 0)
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
        have : v = u := Subtype.ext hvu
        rwa [← this]
      · intro hu
        have hmem : u.1 ∈ t₁.image Subtype.val := by rw [himg_eq]; exact Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
        have : v = u := Subtype.ext hvu
        rwa [← this]
  -- Step 5: Combine bounds.
  have hTriIntR : (TriInt.card : ℝ) ≤ 4 * (Z.card : ℝ) ^ 2 := by exact_mod_cast hTriInt_le
  have h4le : 4 * (Z.card : ℝ) ^ 2 ≤ (b / 2) * (Z.card : ℝ) ^ 3 := by
    have hNZR : (N : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hNZ
    have hbN : 8 ≤ b * (N : ℝ) := by have := (div_le_iff₀ hb).mp hN_ge; linarith
    have hZ2 : (0 : ℝ) ≤ (Z.card : ℝ) ^ 2 := sq_nonneg _
    have h1 : 4 ≤ b / 2 * (Z.card : ℝ) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hZ2
    linarith
  have hsplitR : (TriInt.card : ℝ) + (TriExt.card : ℝ) = (Tri.card : ℝ) := by exact_mod_cast hTri_split
  have hExtR : (TriExt.card : ℝ) ≤ (Target.card : ℝ) := Nat.cast_le.mpr hExt_le
  change δ * (Z.card : ℝ) ^ 3 ≤ (Target.card : ℝ)
  dsimp only [δ]
  linarith
