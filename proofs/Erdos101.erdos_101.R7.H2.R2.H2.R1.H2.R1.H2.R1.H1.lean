-- Credit: @longvvy
import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Tactic

/-!
Triangle removal from dense ordered four-point secants:
each counted secant pair `(a', b')` yields a 4-point line `L ∈ linesWithPointsFor 4 W`,
at most 16 pairs share any line `L`, and picking one triangle per line produces a dense
edge-disjoint triangle family in the 4-point-line graph. Triangle removal yields cubically
many triangles, while at most `4 * |G| ≤ 4 * |W|^2` triangles can be collinear.
-/

namespace Erdos101OrderedSecantRemoval

open EuclideanGeometry Finset SimpleGraph
open scoped Classical

noncomputable section

abbrev PlaneLine := AffineSubspace ℝ ℝ²

private def graph (W : Finset ℝ²) (G : Finset PlaneLine) : SimpleGraph W where
  Adj a b := a.val ≠ b.val ∧ line[ℝ, a.val, b.val] ∈ G
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def ptsOn (W : Finset ℝ²) (L : PlaneLine) : Finset W :=
  W.attach.filter fun x => x.val ∈ L

private lemma ptsOn_card {W : Finset ℝ²} {L : PlaneLine}
    (h : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) : (ptsOn W L).card = 4 := by
  have e : (↑(W.filter fun x => x ∈ L) : Set ℝ²) = (L : Set ℝ²) ∩ W := by
    ext x
    simp [and_comm]
  unfold ptsOn
  rw [filter_attach (fun x => x ∈ L), card_map, card_attach, ← Set.ncard_coe_finset, e]
  exact h.2

private lemma determines {W : Finset ℝ²} {L : PlaneLine}
    (h : L ∈ linesWithPointsFor 4 (W : Set ℝ²))
    {a b : W} (ha : a ∈ ptsOn W L) (hb : b ∈ ptsOn W L) (hne : a ≠ b) :
    line[ℝ, a.val, b.val] = L := by
  obtain ⟨p, _, q, _, _, rfl⟩ := h.1
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_filter.mp ha).2 (mem_filter.mp hb).2
    (fun e => hne (Subtype.ext e))

private lemma lineBound {W : Finset ℝ²} {G : Finset PlaneLine}
    (valid : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    G.card ≤ W.card ^ 2 := by
  rw [sq, ← card_product]
  apply card_le_card_of_surjOn (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])
  intro L hL
  obtain ⟨p, hp, q, hq, _, rfl⟩ := (valid L hL).1
  exact ⟨(p, q), mem_product.mpr ⟨hp, hq⟩, rfl⟩

private def pickTri (W : Finset ℝ²) (L : PlaneLine) : Finset W :=
  if h : 3 ≤ (ptsOn W L).card then (Finset.exists_subset_card_eq h).choose else ∅

private lemma pickTri_subset {W : Finset ℝ²} {L : PlaneLine}
    (h : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    pickTri W L ⊆ ptsOn W L := by
  have h3 : 3 ≤ (ptsOn W L).card := by rw [ptsOn_card h]; decide
  simp only [pickTri, dif_pos h3]
  exact (Finset.exists_subset_card_eq h3).choose_spec.1

private lemma pickTri_card {W : Finset ℝ²} {L : PlaneLine}
    (h : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    (pickTri W L).card = 3 := by
  have h3 : 3 ≤ (ptsOn W L).card := by rw [ptsOn_card h]; decide
  simp only [pickTri, dif_pos h3]
  exact (Finset.exists_subset_card_eq h3).choose_spec.2

private lemma far {W : Finset ℝ²} {G : Finset PlaneLine} {δ : ℝ}
    (valid : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (W : Set ℝ²))
    (big : δ * (W.card : ℝ) ^ 2 ≤ G.card) :
    (graph W G).FarFromTriangleFree δ := by
  have unique : ∀ L ∈ G, ∀ M ∈ G, ∀ x ∈ ptsOn W L, x ∈ ptsOn W M →
      ∀ y ∈ ptsOn W L, y ∈ ptsOn W M → x ≠ y → L = M := by
    intro L hL M hM x hx hx' y hy hy' hxy
    exact (determines (valid L hL) hx hy hxy).symm.trans
      (determines (valid M hM) hx' hy' hxy)
  refine farFromTriangleFree_of_disjoint_triangles (G.image (pickTri W)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨L, hL, rfl⟩ := mem_image.mp ht
    refine mem_cliqueFinset_iff.mpr ⟨?_, pickTri_card (valid L hL)⟩
    intro x hx y hy hxy
    refine ⟨fun e => hxy (Subtype.ext e), ?_⟩
    rw [determines (valid L hL) (pickTri_subset (valid L hL) hx)
      (pickTri_subset (valid L hL) hy) hxy]
    exact hL
  · intro t ht s hs hts x hx y hy
    obtain ⟨L, hL, rfl⟩ := mem_image.mp ht
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hs
    by_contra hxy
    exact hts (congrArg (pickTri W)
      (unique L hL M hM x (pickTri_subset (valid L hL) hx.1) (pickTri_subset (valid M hM) hx.2)
        y (pickTri_subset (valid L hL) hy.1) (pickTri_subset (valid M hM) hy.2) hxy))
  · have inj : Set.InjOn (pickTri W) G := by
      intro L hL M hM he
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
        (show 1 < (pickTri W L).card by rw [pickTri_card (valid L hL)]; decide)
      exact unique L hL M hM x (pickTri_subset (valid L hL) hx)
        (pickTri_subset (valid M hM) (he ▸ hx))
        y (pickTri_subset (valid L hL) hy)
        (pickTri_subset (valid M hM) (he ▸ hy)) hxy
    rw [card_image_of_injOn inj, Fintype.card_coe, Nat.cast_pow]
    exact big

private def good (W : Finset ℝ²) (G : Finset PlaneLine) : Finset (Fin 3 → ℝ²) :=
  ((univ : Finset (Fin 3 → W)).image fun t i => (t i).val).filter fun t =>
    ¬ Collinear ℝ (Set.range t) ∧ ∀ i j, i ≠ j → line[ℝ, t i, t j] ∈ G

private lemma countCliques {W : Finset ℝ²} {G : Finset PlaneLine}
    (valid : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    ((graph W G).cliqueFinset 3).card ≤ (good W G).card + 4 * G.card := by
  let forget : (Fin 3 → ℝ²) → Finset W := fun t =>
    W.attach.filter fun x => x.val = t 0 ∨ x.val = t 1 ∨ x.val = t 2
  let colCliques : Finset (Finset W) := G.biUnion fun L => (ptsOn W L).powersetCard 3
  have cover : (graph W G).cliqueFinset 3 ⊆ (good W G).image forget ∪ colCliques := by
    intro s hs
    have hsize := (mem_cliqueFinset_iff.mp hs).2
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    let t : Fin 3 → ℝ² := ![a.val, b.val, c.val]
    apply mem_union.mpr
    by_cases h : Collinear ℝ (Set.range t)
    · right
      have hc : c.val ∈ line[ℝ, a.val, b.val] :=
        h.mem_affineSpan_of_mem_of_ne ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ hab.1
      refine mem_biUnion.mpr ⟨line[ℝ, a.val, b.val], hab.2, mem_powersetCard.mpr ⟨?_, hsize⟩⟩
      intro x hx
      refine mem_filter.mpr ⟨mem_attach _ _, ?_⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact left_mem_affineSpan_pair ..
      · exact right_mem_affineSpan_pair ..
      · exact hc
    · left
      refine mem_image.mpr ⟨t, mem_filter.mpr ⟨?_, h, ?_⟩, ?_⟩
      · refine mem_image.mpr ⟨![a, b, c], mem_univ _, ?_⟩
        funext i
        fin_cases i <;> rfl
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · exact hab.2
        · exact hac.2
        · exact hab.symm.2
        · exact False.elim (hij rfl)
        · exact hbc.2
        · exact hac.symm.2
        · exact hbc.symm.2
        · exact False.elim (hij rfl)
      · ext x
        simp [forget, t]
  have hcol_card : colCliques.card ≤ 4 * G.card := by
    calc colCliques.card
        ≤ ∑ L ∈ G, ((ptsOn W L).powersetCard 3).card := card_biUnion_le
      _ = ∑ _L ∈ G, 4 := by
          refine sum_congr rfl fun L hL => ?_
          rw [card_powersetCard, ptsOn_card (valid L hL)]
          decide
      _ = 4 * G.card := by simp [mul_comm]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le hcol_card))

private lemma mem_line_of_collinear_eq {f : ℝ → ℝ} {x₁ x₂ t : ℝ} (hne : x₁ < x₂)
    (heq : (x₂ - x₁) * (f t - f x₁) = (f x₂ - f x₁) * (t - x₁)) :
    !₂[t, f t] ∈ line[ℝ, !₂[x₁, f x₁], !₂[x₂, f x₂]] := by
  let lam : ℝ := (t - x₁) / (x₂ - x₁)
  have hsub : x₂ - x₁ ≠ 0 := by linarith
  have hpt : !₂[t, f t] = AffineMap.lineMap (!₂[x₁, f x₁]) (!₂[x₂, f x₂]) lam := by
    ext i
    rw [AffineMap.lineMap_apply_module]
    fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam]
      change t = (1 - (t - x₁) / (x₂ - x₁)) * x₁ + (t - x₁) / (x₂ - x₁) * x₂
      field_simp [hsub]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam]
      change f t = (1 - (t - x₁) / (x₂ - x₁)) * f x₁ + (t - x₁) / (x₂ - x₁) * f x₂
      field_simp [hsub]
      linarith
  rw [hpt]
  exact AffineMap.lineMap_mem_affineSpan_pair lam _ _

private theorem solve_H1 :
    OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro ε hε
  let d := triangleRemovalBound (ε / 16)
  have hd : 0 < d := triangleRemovalBound_pos (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / d)
  refine ⟨d / 2, by positivity, M, ?_⟩
  intro W X f hWM hnc hX a b c hab hbc hdense
  let P := (X ×ˢ X).filter (fun ab => ab.1 < a ∧ c ≤ ab.2 ∧
    ∃ y ∈ X, a ≤ y ∧ y < b ∧ ∃ z ∈ X, b ≤ z ∧ z < c ∧
      ∀ t ∈ ({y, z} : Finset ℝ), (ab.2 - ab.1) * (f t - f ab.1) =
        (f ab.2 - f ab.1) * (t - ab.1))
  let lineOf : ℝ × ℝ → PlaneLine := fun ab => line[ℝ, !₂[ab.1, f ab.1], !₂[ab.2, f ab.2]]
  let G : Finset PlaneLine := P.image lineOf
  have hvalid : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (W : Set ℝ²) := by
    intro L hL
    obtain ⟨⟨x₁, x₂⟩, hmem, rfl⟩ := mem_image.mp hL
    simp only [P, mem_filter, mem_product] at hmem
    obtain ⟨⟨hx₁X, hx₂X⟩, hx₁a, hcx₂, y, hyX, hay, hyb, z, hzX, hbz, hzc, hcol⟩ := hmem
    have hx₁₂ : x₁ < x₂ := by linarith
    let p₁ : ℝ² := !₂[x₁, f x₁]
    let p₂ : ℝ² := !₂[y, f y]
    let p₃ : ℝ² := !₂[z, f z]
    let p₄ : ℝ² := !₂[x₂, f x₂]
    have hp₁W : p₁ ∈ W := hX x₁ hx₁X
    have hp₂W : p₂ ∈ W := hX y hyX
    have hp₃W : p₃ ∈ W := hX z hzX
    have hp₄W : p₄ ∈ W := hX x₂ hx₂X
    have hne14 : p₁ ≠ p₄ := fun h => by
      have h0 := congrArg (fun v : ℝ² => v 0) h
      simp [p₁, p₄] at h0; linarith
    have hdet : lineOf (x₁, x₂) ∈ { affineSpan ℝ {p, q} | (p ∈ (W : Set ℝ²)) (q ∈ (W : Set ℝ²)) (_ : p ≠ q) } :=
      ⟨p₁, hp₁W, p₄, hp₄W, hne14, rfl⟩
    have hp₁L : p₁ ∈ lineOf (x₁, x₂) := left_mem_affineSpan_pair ..
    have hp₄L : p₄ ∈ lineOf (x₁, x₂) := right_mem_affineSpan_pair ..
    have hp₂L : p₂ ∈ lineOf (x₁, x₂) :=
      mem_line_of_collinear_eq hx₁₂ (hcol y (by simp))
    have hp₃L : p₃ ∈ lineOf (x₁, x₂) :=
      mem_line_of_collinear_eq hx₁₂ (hcol z (by simp))
    have hne12 : p₁ ≠ p₂ := fun h => by have h0 := congrArg (fun v : ℝ² => v 0) h; simp [p₁, p₂] at h0; linarith
    have hne13 : p₁ ≠ p₃ := fun h => by have h0 := congrArg (fun v : ℝ² => v 0) h; simp [p₁, p₃] at h0; linarith
    have hne23 : p₂ ≠ p₃ := fun h => by have h0 := congrArg (fun v : ℝ² => v 0) h; simp [p₂, p₃] at h0; linarith
    have hne24 : p₂ ≠ p₄ := fun h => by have h0 := congrArg (fun v : ℝ² => v 0) h; simp [p₂, p₄] at h0; linarith
    have hne34 : p₃ ≠ p₄ := fun h => by have h0 := congrArg (fun v : ℝ² => v 0) h; simp [p₃, p₄] at h0; linarith
    let S4 : Finset ℝ² := {p₁, p₂, p₃, p₄}
    have hS4_card : S4.card = 4 := by
      simp [S4, hne12, hne13, hne14, hne23, hne24, hne34]
    have hS4_sub : S4 ⊆ W.filter (fun x => x ∈ lineOf (x₁, x₂)) := by
      intro x hx
      simp only [S4, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hp₁W, hp₁L⟩
      · exact mem_filter.mpr ⟨hp₂W, hp₂L⟩
      · exact mem_filter.mpr ⟨hp₃W, hp₃L⟩
      · exact mem_filter.mpr ⟨hp₄W, hp₄L⟩
    have hge4 : 4 ≤ (W.filter (fun x => x ∈ lineOf (x₁, x₂))).card :=
      hS4_card ▸ card_le_card hS4_sub
    have hle4 : (W.filter (fun x => x ∈ lineOf (x₁, x₂))).card ≤ 4 := by
      by_contra hgt
      have h5 : 5 ≤ (W.filter (fun x => x ∈ lineOf (x₁, x₂))).card := by omega
      obtain ⟨S5, hS5sub, hS5card⟩ := Finset.exists_subset_card_eq h5
      have hS5W : (S5 : Set ℝ²) ⊆ (W : Set ℝ²) := fun x hx =>
        (mem_filter.mp (hS5sub hx)).1
      have hS5L : (S5 : Set ℝ²) ⊆ (lineOf (x₁, x₂) : Set ℝ²) := fun x hx =>
        (mem_filter.mp (hS5sub hx)).2
      have hcol5 : Collinear ℝ (S5 : Set ℝ²) := by
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨p₁, p₁ -ᵥ p₄, fun x hx => ?_⟩
        have hxL : x ∈ line[ℝ, p₁, p₄] := hS5L hx
        have hv : x -ᵥ p₁ ∈ (line[ℝ, p₁, p₄]).direction :=
          AffineSubspace.vsub_mem_direction hxL (left_mem_affineSpan_pair ..)
        rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hv
        obtain ⟨r, hr⟩ := hv
        exact ⟨r, by rw [hr, vsub_vadd]⟩
      exact hnc (S5 : Set ℝ²) hS5W S5.finite_toSet (by rw [Set.ncard_coe_finset, hS5card]) hcol5
    have hcard_eq : (W.filter (fun x => x ∈ lineOf (x₁, x₂))).card = 4 := by omega
    refine ⟨hdet, ?_⟩
    have he : (↑(W.filter fun x => x ∈ lineOf (x₁, x₂)) : Set ℝ²) =
        (lineOf (x₁, x₂) : Set ℝ²) ∩ W := by
      ext x; simp [and_comm]
    rw [← he, Set.ncard_coe_finset, hcard_eq]
  -- At most 16 pairs in P map to any line L ∈ G
  have hfiber_le : ∀ L ∈ G, (P.filter (fun ab => lineOf ab = L)).card ≤ 16 := by
    intro L hL
    let F := W.filter (fun x => x ∈ L)
    have hF4 : F.card = 4 := by
      have he : (F : Set ℝ²) = (L : Set ℝ²) ∩ W := by ext x; simp [F, and_comm]
      have hnc4 : ((L : Set ℝ²) ∩ W).ncard = 4 := (hvalid L hL).2
      rwa [← he, Set.ncard_coe_finset] at hnc4
    let g : ℝ × ℝ → ℝ² × ℝ² := fun ab => (!₂[ab.1, f ab.1], !₂[ab.2, f ab.2])
    have hinj : Set.InjOn g (P.filter (fun ab => lineOf ab = L) : Set (ℝ × ℝ)) := by
      intro p _ q _ hpq
      have h1 := congrArg (fun z : ℝ² × ℝ² => z.1 0) hpq
      have h2 := congrArg (fun z : ℝ² × ℝ² => z.2 0) hpq
      simp only [g, Matrix.cons_val_zero] at h1 h2
      exact Prod.ext h1 h2
    have hsub : (P.filter (fun ab => lineOf ab = L)).image g ⊆ F ×ˢ F := by
      intro z hz
      obtain ⟨⟨x₁, x₂⟩, hmem, rfl⟩ := mem_image.mp hz
      obtain ⟨hPmem, hLeq⟩ := mem_filter.mp hmem
      have hx₁W : !₂[x₁, f x₁] ∈ W := hX x₁ (mem_product.mp (mem_filter.mp hPmem).1).1
      have hx₂W : !₂[x₂, f x₂] ∈ W := hX x₂ (mem_product.mp (mem_filter.mp hPmem).1).2
      refine mem_product.mpr ⟨mem_filter.mpr ⟨hx₁W, ?_⟩, mem_filter.mpr ⟨hx₂W, ?_⟩⟩
      · rw [← hLeq]; exact left_mem_affineSpan_pair ..
      · rw [← hLeq]; exact right_mem_affineSpan_pair ..
    calc (P.filter (fun ab => lineOf ab = L)).card
        = ((P.filter (fun ab => lineOf ab = L)).image g).card := (card_image_of_injOn hinj).symm
      _ ≤ (F ×ˢ F).card := card_le_card hsub
      _ = 16 := by rw [card_product, hF4]
  have hPG : P.card ≤ 16 * G.card := by
    calc P.card = ∑ L ∈ G, (P.filter (fun ab => lineOf ab = L)).card := by
          rw [← card_eq_sum_card_image lineOf P]
      _ ≤ ∑ _L ∈ G, 16 := sum_le_sum hfiber_le
      _ = 16 * G.card := by simp [mul_comm]
  have hG_dense : (ε / 16) * (W.card : ℝ) ^ 2 ≤ (G.card : ℝ) := by
    have h1 : (P.card : ℝ) ≤ 16 * (G.card : ℝ) := by exact_mod_cast hPG
    linarith
  -- Apply triangle removal on graph W G
  have hlow : d * (W.card : ℝ) ^ 3 ≤ (((graph W G).cliqueFinset 3).card : ℝ) := by
    have h := (far hvalid hG_dense).le_card_cliqueFinset
    simpa [Fintype.card_coe] using h
  have hhigh : (((graph W G).cliqueFinset 3).card : ℝ) ≤
      (good W G).card + 4 * (G.card : ℝ) := by exact_mod_cast countCliques hvalid
  have hGW : (G.card : ℝ) ≤ (W.card : ℝ) ^ 2 := by exact_mod_cast lineBound hvalid
  have hW_gt : (8 / d) < (W.card : ℝ) := hM.trans_le (Nat.cast_le.mpr hWM)
  have h4W : 4 * (W.card : ℝ) ^ 2 ≤ (d / 2) * (W.card : ℝ) ^ 3 := by
    have h8 : 8 ≤ d * (W.card : ℝ) := by
      have := (div_lt_iff₀ hd).mp hW_gt
      linarith
    have hsq : 0 ≤ (W.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨good W G, by linarith, ?_⟩
  intro v hv
  obtain ⟨hv_img, hncol, hlines⟩ := mem_filter.mp hv
  obtain ⟨u, _, rfl⟩ := mem_image.mp hv_img
  refine ⟨fun i => (u i).property, hncol, fun i j hij => ?_⟩
  refine ⟨line[ℝ, (u i).val, (u j).val], hvalid _ (hlines i j hij),
    left_mem_affineSpan_pair .., right_mem_affineSpan_pair ..⟩

end

end Erdos101OrderedSecantRemoval

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H2_R1.H1 :=
  Erdos101OrderedSecantRemoval.solve_H1
