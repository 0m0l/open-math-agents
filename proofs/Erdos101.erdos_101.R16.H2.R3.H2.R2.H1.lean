import OMAReductions.R_Erdos101_erdos_101_R16_H2_R3_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# Proof of Erdos101.erdos_101.R16.H2.R3.H2.R2.H1

Apply Mathlib's `SimpleGraph.triangle_removal` to the rich-edge graph on `S`
formed by the 4-point lines `linesWithPointsFor 4 (S : Set ℝ²)`.
-/

open EuclideanGeometry
open scoped Classical Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R2.H1 := by
  intro t ht
  let η : ℝ := t ^ 2 / 12
  have hη : 0 < η := by positivity
  let b := SimpleGraph.triangleRemovalBound η
  have hb : 0 < b := SimpleGraph.triangleRemovalBound_pos hη
  let d : ℝ := b / 2
  have hd : 0 < d := by positivity
  let N : ℕ := max 4 ⌈8 / b⌉₊
  have hN_ge : 8 / b ≤ (N : ℝ) :=
    (Nat.le_ceil (8 / b)).trans (by exact_mod_cast le_max_right 4 ⌈8 / b⌉₊)
  refine ⟨d, hd, N, ?_⟩
  intro S hNS _hnc hdense
  -- Build the finite set Q of 4-point lines as Finsets of 4 points in S.
  let richLines : Finset (AffineSubspace ℝ ℝ²) :=
    (S.offDiag.image (fun ab => line[ℝ, ab.1, ab.2])).filter
      (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hL_card4 : ∀ L ∈ richLines, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hmem := (Finset.mem_filter.mp hL).2
    have hnc4 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hmem.2
    have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext p; simp [and_comm]
    rw [← Set.ncard_coe_finset, hset, hnc4]
  have hline_pair_eq : ∀ p1 q1 a b : ℝ², a ≠ b → a ∈ line[ℝ, p1, q1] → b ∈ line[ℝ, p1, q1] →
      line[ℝ, a, b] = line[ℝ, p1, q1] := fun _ _ _ _ hab ha hb =>
    affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab
  have hL_lin : ∀ L ∈ richLines, ∀ M ∈ richLines, L ≠ M →
      (S.filter (fun p => p ∈ L) ∩ S.filter (fun p => p ∈ M)).card ≤ 1 := by
    intro L hL M hM hLM
    apply Finset.card_le_one.mpr
    intro a ha b hb
    rcases Finset.mem_inter.mp ha with ⟨haL, haM⟩
    rcases Finset.mem_inter.mp hb with ⟨hbL, hbM⟩
    by_contra hab
    rcases (Finset.mem_filter.mp hL).2.1 with ⟨p1, _, q1, _, _, rfl⟩
    rcases (Finset.mem_filter.mp hM).2.1 with ⟨p2, _, q2, _, _, rfl⟩
    have hEqL := hline_pair_eq p1 q1 a b hab (Finset.mem_filter.mp haL).2 (Finset.mem_filter.mp hbL).2
    have hEqM := hline_pair_eq p2 q2 a b hab (Finset.mem_filter.mp haM).2 (Finset.mem_filter.mp hbM).2
    exact hLM (hEqL.symm.trans hEqM)
  -- Lower bound richLines.card ≥ η * S.card ^ 2.
  have hrich_card : η * (S.card : ℝ) ^ 2 ≤ (richLines.card : ℝ) := by
    let richPairs := S.offDiag.filter (fun ab => line[ℝ, ab.1, ab.2] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    have hpairs_gt : t ^ 2 * (S.card : ℝ) ^ 2 < (richPairs.card : ℝ) := by
      let B := S.filter (fun b =>
        t * (S.card : ℝ) < ((S.filter (fun a => a ≠ b ∧
          line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))
      have hB_pos : 0 < B.card := by
        have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
        have : (0 : ℝ) < (B.card : ℝ) := by nlinarith
        exact_mod_cast this
      have hsum_gt : (B.card : ℝ) * (t * (S.card : ℝ)) <
          ∑ b ∈ B, ((S.filter (fun a => a ≠ b ∧
            line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) := by
        calc (B.card : ℝ) * (t * (S.card : ℝ)) = ∑ _b ∈ B, (t * (S.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ b ∈ B, ((S.filter (fun a => a ≠ b ∧
              line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hB_pos) (fun b hb => (Finset.mem_filter.mp hb).2)
      have hsum_le : ∑ b ∈ B, (S.filter (fun a => a ≠ b ∧
            line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card ≤ richPairs.card := by
        have hbi : B.biUnion (fun b => (S.filter (fun a => a ≠ b ∧
            line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).image (fun a => (a, b))) ⊆ richPairs := by
          intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨b, hbB, hpimg⟩
          rcases Finset.mem_image.mp hpimg with ⟨a, ha, rfl⟩
          rcases Finset.mem_filter.mp ha with ⟨haS, hab, hlin4⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨haS, (Finset.mem_filter.mp hbB).1, hab⟩, hlin4⟩
        have hdisj : Set.PairwiseDisjoint (B : Set ℝ²)
            (fun b => (S.filter (fun a => a ≠ b ∧
              line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).image (fun a => (a, b))) := by
          intro b1 _ b2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨a1, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨a2, _, hEq⟩
          exact hne (congrArg Prod.snd hEq).symm
        calc ∑ b ∈ B, (S.filter (fun a => a ≠ b ∧
              line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card
            = ∑ b ∈ B, ((S.filter (fun a => a ≠ b ∧
                line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).image (fun a => (a, b))).card := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.card_image_of_injective _ (fun a1 a2 h => congrArg Prod.fst h)]
          _ = (B.biUnion _).card := (Finset.card_biUnion hdisj).symm
          _ ≤ richPairs.card := Finset.card_le_card hbi
      have hsum_leR : ∑ b ∈ B, ((S.filter (fun a => a ≠ b ∧
            line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) ≤ (richPairs.card : ℝ) := by
        rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hsum_le
      have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
      have hB_gt : t * (S.card : ℝ) < (B.card : ℝ) := hdense
      have h1 : t ^ 2 * (S.card : ℝ) ^ 2 < (B.card : ℝ) * (t * (S.card : ℝ)) := by
        have hmul := mul_lt_mul_of_pos_right hB_gt (by positivity : 0 < t * (S.card : ℝ))
        linarith
      linarith
    have hpairs_le : richPairs.card ≤ 12 * richLines.card := by
      have hsub : richPairs ⊆ richLines.biUnion (fun L => (S.filter (fun p => p ∈ L)).offDiag) := by
        intro ab hab
        rcases Finset.mem_filter.mp hab with ⟨hab_off, hlin4⟩
        rcases Finset.mem_offDiag.mp hab_off with ⟨haS, hbS, hne⟩
        refine Finset.mem_biUnion.mpr ⟨line[ℝ, ab.1, ab.2],
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hab_off, hlin4⟩,
          Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨haS, left_mem_affineSpan_pair ℝ ab.1 ab.2⟩,
            Finset.mem_filter.mpr ⟨hbS, right_mem_affineSpan_pair ℝ ab.1 ab.2⟩, hne⟩⟩
      calc richPairs.card ≤ ∑ L ∈ richLines, ((S.filter (fun p => p ∈ L)).offDiag).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ = ∑ _L ∈ richLines, 12 := by
            refine Finset.sum_congr rfl fun L hL => ?_
            rw [Finset.offDiag_card, hL_card4 L hL]
        _ = 12 * richLines.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hpairs_leR : (richPairs.card : ℝ) ≤ 12 * (richLines.card : ℝ) := by exact_mod_cast hpairs_le
    dsimp only [η]
    linarith
  -- Now apply SimpleGraph.triangle_removal to the rich-edge graph on S.
  let G : SimpleGraph {p // p ∈ S} :=
    { Adj := fun u v => u ≠ v ∧ ∃ L ∈ richLines, u.1 ∈ L ∧ v.1 ∈ L
      symm := ⟨fun _ _ ⟨hne, L, hL, hu, hv⟩ => ⟨hne.symm, L, hL, hv, hu⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  have hcliques_ge : b * (S.card : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hcard_eq : Fintype.card {p // p ∈ S} = S.card := Fintype.card_coe S
    have hlt' : ((G.cliqueFinset 3).card : ℝ) <
        SimpleGraph.triangleRemovalBound η * (Fintype.card {p // p ∈ S} : ℝ) ^ 3 := by
      rw [hcard_eq]; exact hlt
    obtain ⟨G', hG'le, _, hdel, hfree⟩ := SimpleGraph.triangle_removal hlt'
    let delEdges : Finset (Sym2 {p // p ∈ S}) := G.edgeFinset \ G'.edgeFinset
    have hdel_card : (delEdges.card : ℝ) < η * (S.card : ℝ) ^ 2 := by
      have hsub : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hG'le
      have hcast : (delEdges.card : ℝ) = (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      rw [hcast]
      rw [hcard_eq] at hdel
      exact_mod_cast hdel
    have hL_has_del : ∀ L ∈ richLines, ∃ e ∈ delEdges, ∀ u ∈ e, u.1 ∈ L := by
      intro L hL
      by_contra hnone
      push Not at hnone
      obtain ⟨S3, hS3sub, hS3card⟩ :=
        Finset.exists_subset_card_eq (by rw [hL_card4 L hL]; decide : 3 ≤ (S.filter (fun p => p ∈ L)).card)
      let S3' : Finset {p // p ∈ S} :=
        S3.attach.image (fun x => ⟨x.1, (Finset.mem_filter.mp (hS3sub x.2)).1⟩)
      have hS3'_card : S3'.card = 3 := by
        rw [Finset.card_image_of_injective, Finset.card_attach, hS3card]
        intro a b hEq; exact Subtype.ext (congrArg (fun z : {p // p ∈ S} => z.1) hEq)
      have hclique : G'.IsNClique 3 S3' := by
        refine ⟨?_, hS3'_card⟩
        intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨⟨a, ha⟩, _, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨⟨b, hb⟩, _, rfl⟩
        have haL : a ∈ L := (Finset.mem_filter.mp (hS3sub ha)).2
        have hbL : b ∈ L := (Finset.mem_filter.mp (hS3sub hb)).2
        have hadjG : G.Adj ⟨a, (Finset.mem_filter.mp (hS3sub ha)).1⟩ ⟨b, (Finset.mem_filter.mp (hS3sub hb)).1⟩ :=
          ⟨huv, L, hL, haL, hbL⟩
        by_contra hnotG'
        have he_del : s(⟨a, (Finset.mem_filter.mp (hS3sub ha)).1⟩, ⟨b, (Finset.mem_filter.mp (hS3sub hb)).1⟩) ∈ delEdges :=
          Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadjG, fun hm => hnotG' (SimpleGraph.mem_edgeFinset.mp hm)⟩
        obtain ⟨w, hwe, hwL⟩ := hnone _ he_del
        simp only [Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact hwL haL
        · exact hwL hbL
      exact hfree S3' hclique
    have hrich_le_del : richLines.card ≤ delEdges.card := by
      have hrich_pos : 0 < richLines.card := by
        have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
        have : (0 : ℝ) < (richLines.card : ℝ) := by nlinarith
        exact_mod_cast this
      obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp hrich_pos
      obtain ⟨e₀, _, _⟩ := hL_has_del L₀ hL₀
      let pick : AffineSubspace ℝ ℝ² → Sym2 {p // p ∈ S} := fun L =>
        if hL : L ∈ richLines then Classical.choose (hL_has_del L hL) else e₀
      apply Finset.card_le_card_of_injOn pick
      · intro L hL
        have hL' := Finset.mem_coe.mp hL
        dsimp only [pick]; rw [dif_pos hL']
        exact Finset.mem_coe.mpr (Classical.choose_spec (hL_has_del L hL')).1
      · intro L1 h1 L2 h2 hEq
        have h1' := Finset.mem_coe.mp h1
        have h2' := Finset.mem_coe.mp h2
        dsimp only [pick] at hEq; rw [dif_pos h1', dif_pos h2'] at hEq
        have he1 := Classical.choose_spec (hL_has_del L1 h1')
        have he2 := Classical.choose_spec (hL_has_del L2 h2')
        obtain ⟨u, v, heuv'⟩ : ∃ u v, s(u, v) = Classical.choose (hL_has_del L1 h1') := by
          generalize Classical.choose (hL_has_del L1 h1') = e; induction e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
        rw [← heuv'] at he1 hEq
        have heG : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he1.1).1
        have huv : u.1 ≠ v.1 := fun h => heG.1 (Subtype.ext h)
        have hu1 : u.1 ∈ L1 := he1.2 u (Sym2.mem_mk_left u v)
        have hv1 : v.1 ∈ L1 := he1.2 v (Sym2.mem_mk_right u v)
        have hu2 : u.1 ∈ L2 := by rw [← hEq] at he2; exact he2.2 u (Sym2.mem_mk_left u v)
        have hv2 : v.1 ∈ L2 := by rw [← hEq] at he2; exact he2.2 v (Sym2.mem_mk_right u v)
        have hsub : ({u.1, v.1} : Finset ℝ²) ⊆ S.filter (fun p => p ∈ L1) ∩ S.filter (fun p => p ∈ L2) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨u.2, hu1⟩, Finset.mem_filter.mpr ⟨u.2, hu2⟩⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨v.2, hv1⟩, Finset.mem_filter.mpr ⟨v.2, hv2⟩⟩
        have h2le := (Finset.card_pair huv).symm.trans_le (Finset.card_le_card hsub)
        by_contra hne
        have hle1 := hL_lin L1 h1' L2 h2' hne
        omega
    have hrich_le_delR : (richLines.card : ℝ) ≤ (delEdges.card : ℝ) := Nat.cast_le.mpr hrich_le_del
    linarith
  -- Separate internal vs external triangles.
  let Tri := G.cliqueFinset 3
  let TriInt := Tri.filter (fun tri => ∃ L ∈ richLines, ∀ u ∈ tri, u.1 ∈ L)
  let TriExt := Tri.filter (fun tri => ¬ ∃ L ∈ richLines, ∀ u ∈ tri, u.1 ∈ L)
  have hTri_split : TriInt.card + TriExt.card = Tri.card :=
    Finset.card_filter_add_card_filter_not _
  have hrich_le_S2 : richLines.card ≤ S.card ^ 2 := by
    have hsub : richLines ⊆ S.offDiag.image (fun ab => line[ℝ, ab.1, ab.2]) := Finset.filter_subset _ _
    calc richLines.card ≤ (S.offDiag.image (fun ab => line[ℝ, ab.1, ab.2])).card := Finset.card_le_card hsub
      _ ≤ S.offDiag.card := Finset.card_image_le
      _ ≤ S.card ^ 2 := by rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
  have hTriInt_le : TriInt.card ≤ 4 * S.card ^ 2 := by
    have hsub : TriInt ⊆ richLines.biUnion (fun L => Tri.filter (fun tri => ∀ u ∈ tri, u.1 ∈ L)) := by
      intro tri htri
      rcases Finset.mem_filter.mp htri with ⟨ht, ⟨L, hL, htu⟩⟩
      exact Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_filter.mpr ⟨ht, htu⟩⟩
    have hL4 : ∀ L ∈ richLines, (Tri.filter (fun tri => ∀ u ∈ tri, u.1 ∈ L)).card ≤ 4 := by
      intro L hL
      let imgF : Finset (Finset ℝ²) :=
        (Tri.filter (fun tri => ∀ u ∈ tri, u.1 ∈ L)).image (fun tri => tri.image Subtype.val)
      have hinj : Set.InjOn (fun tri : Finset {p // p ∈ S} => tri.image Subtype.val)
          ((Tri.filter (fun tri => ∀ u ∈ tri, u.1 ∈ L)) : Set (Finset {p // p ∈ S})) := by
        intro t1 _ t2 _ hEq
        dsimp only at hEq
        ext u
        constructor
        · intro hu
          have hmem : u.1 ∈ t2.image Subtype.val := by rw [← hEq]; exact Finset.mem_image_of_mem _ hu
          rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
          have : v = u := Subtype.ext hvu; rwa [← this]
        · intro hu
          have hmem : u.1 ∈ t1.image Subtype.val := by rw [hEq]; exact Finset.mem_image_of_mem _ hu
          rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
          have : v = u := Subtype.ext hvu; rwa [← this]
      rw [← Finset.card_image_of_injOn hinj]
      have hsub3 : imgF ⊆ (S.filter (fun p => p ∈ L)).powersetCard 3 := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨tri, htri, rfl⟩
        rcases Finset.mem_filter.mp htri with ⟨ht, htu⟩
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact Finset.mem_filter.mpr ⟨u.2, htu u hu⟩
        · rw [Finset.card_image_of_injective _ Subtype.val_injective]
          exact (SimpleGraph.mem_cliqueFinset_iff.mp ht).2
      calc imgF.card ≤ ((S.filter (fun p => p ∈ L)).powersetCard 3).card := Finset.card_le_card hsub3
        _ = Nat.choose (S.filter (fun p => p ∈ L)).card 3 := Finset.card_powersetCard 3 _
        _ = 4 := by rw [hL_card4 L hL]; decide
    calc TriInt.card ≤ ∑ L ∈ richLines, (Tri.filter (fun tri => ∀ u ∈ tri, u.1 ∈ L)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _L ∈ richLines, 4 := Finset.sum_le_sum hL4
      _ = richLines.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * S.card ^ 2 := by linarith
  -- Inject TriExt into Target.
  let Target := (S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² =>
      let (a, b, c) := q
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c] ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c, a] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hline_eq : ∀ L ∈ richLines, ∀ a b : ℝ², a ≠ b → a ∈ L → b ∈ L → line[ℝ, a, b] = L := by
    intro L hL a b hab haL hbL
    rcases (Finset.mem_filter.mp hL).2.1 with ⟨p1, _, q1, _, _, rfl⟩
    exact hline_pair_eq p1 q1 a b hab haL hbL
  have hExt_le : TriExt.card ≤ Target.card := by
    have htriple : ∀ tri ∈ TriExt, ∃ p : ℝ² × ℝ² × ℝ²,
        p ∈ Target ∧ tri.image Subtype.val = {p.1, p.2.1, p.2.2} := by
      intro tri htri
      rcases Finset.mem_filter.mp htri with ⟨ht, hnotInt⟩
      have hcl := SimpleGraph.mem_cliqueFinset_iff.mp ht
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcl.2
      obtain ⟨_, L, hL, huL, hvL⟩ := hcl.1 (by simp) (by simp) huv
      obtain ⟨_, M, hM, hvM, hwM⟩ := hcl.1 (by simp) (by simp) hvw
      obtain ⟨_, K, hK, hwK, huK⟩ := hcl.1 (by simp) (by simp) huw.symm
      have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      have hvw' : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
      have hwu' : w.1 ≠ u.1 := fun h => huw (Subtype.ext h.symm)
      have hEqL : line[ℝ, u.1, v.1] = L := hline_eq L hL u.1 v.1 huv' huL hvL
      have hEqM : line[ℝ, v.1, w.1] = M := hline_eq M hM v.1 w.1 hvw' hvM hwM
      have hEqK : line[ℝ, w.1, u.1] = K := hline_eq K hK w.1 u.1 hwu' hwK huK
      have hLM : L ≠ M := by
        intro hEq; subst hEq
        apply hnotInt
        refine ⟨L, hL, fun x hx => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      refine ⟨(u.1, v.1, w.1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨u.2, Finset.mem_product.mpr ⟨v.2, w.2⟩⟩,
          huv', hvw', hwu', by rw [hEqL, hEqM]; exact hLM,
          hEqL.symm ▸ (Finset.mem_filter.mp hL).2,
          hEqM.symm ▸ (Finset.mem_filter.mp hM).2,
          hEqK.symm ▸ (Finset.mem_filter.mp hK).2⟩, by simp⟩
    let pickT : Finset {p // p ∈ S} → ℝ² × ℝ² × ℝ² := fun tri =>
      if htri : tri ∈ TriExt then Classical.choose (htriple tri htri) else (0, 0, 0)
    apply Finset.card_le_card_of_injOn pickT
    · intro tri htri
      have ht' := Finset.mem_coe.mp htri
      dsimp only [pickT]; rw [dif_pos ht']
      exact Finset.mem_coe.mpr (Classical.choose_spec (htriple tri ht')).1
    · intro t1 h1 t2 h2 hEq
      have h1' := Finset.mem_coe.mp h1
      have h2' := Finset.mem_coe.mp h2
      dsimp only [pickT] at hEq; rw [dif_pos h1', dif_pos h2'] at hEq
      have hs1 := (Classical.choose_spec (htriple t1 h1')).2
      have hs2 := (Classical.choose_spec (htriple t2 h2')).2
      rw [← hEq] at hs2
      have himg_eq : t1.image Subtype.val = t2.image Subtype.val := hs1.trans hs2.symm
      ext u
      constructor
      · intro hu
        have hmem : u.1 ∈ t2.image Subtype.val := by rw [← himg_eq]; exact Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
        have : v = u := Subtype.ext hvu; rwa [← this]
      · intro hu
        have hmem : u.1 ∈ t1.image Subtype.val := by rw [himg_eq]; exact Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
        have : v = u := Subtype.ext hvu; rwa [← this]
  -- Combine bounds.
  have hTriIntR : (TriInt.card : ℝ) ≤ 4 * (S.card : ℝ) ^ 2 := by exact_mod_cast hTriInt_le
  have h4le : 4 * (S.card : ℝ) ^ 2 ≤ (b / 2) * (S.card : ℝ) ^ 3 := by
    have hNSR : (N : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hNS
    have hbN : 8 ≤ b * (N : ℝ) := by have := (div_le_iff₀ hb).mp hN_ge; linarith
    have hS2 : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
    have h1 : 4 ≤ b / 2 * (S.card : ℝ) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hS2
    linarith
  have hsplitR : (TriInt.card : ℝ) + (TriExt.card : ℝ) = (Tri.card : ℝ) := by exact_mod_cast hTri_split
  have hExtR : (TriExt.card : ℝ) ≤ (Target.card : ℝ) := Nat.cast_le.mpr hExt_le
  change d * (S.card : ℝ) ^ 3 ≤ (Target.card : ℝ)
  dsimp only [d]
  linarith
