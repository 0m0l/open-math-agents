import OMAStatements.S_mo_352044
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #188165 by xor2k.

namespace OMA.P352044

open OMA.S_mo_352044

section Part1

lemma part1 {n : ℕ} (T : Tiles ℝ n) (g : Diagram n) (x y : Gap n → ℝ)
    (h : Fits T g x y) :
    rim T g = 2 * ((∑ j, x j) + (∑ j, y j)) := by
  rcases h with ⟨hcov, _, hsums⟩
  have hW : (∑ i : Fin n, if (0 : Gap n) ∈ rows g i then tileW T g i else 0) = ∑ j : Gap n, x j := by
    have hstep : ∀ i : Fin n,
        (if (0 : Gap n) ∈ rows g i then tileW T g i else 0) =
        ∑ j : Gap n, if j ∈ cols g i ∧ (0 : Gap n) ∈ rows g i then x j else 0 := by
      intro i
      rw [← (hsums i).1]
      by_cases hr : (0 : Gap n) ∈ rows g i
      · simp [hr, Finset.sum_filter]
      · simp [hr]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases hcov.2 j 0 with ⟨i0, hi0, hi0_uniq⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : ∑ i ∈ Finset.univ.erase i0,
        (if j ∈ cols g i ∧ (0 : Gap n) ∈ rows g i then x j else 0) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      rw [if_neg]
      intro hmem
      exact (Finset.mem_erase.mp hi).1 (hi0_uniq i hmem)
    rw [hrest, add_zero, if_pos hi0]
  have hH : (∑ i : Fin n, if (0 : Gap n) ∈ cols g i then tileH T g i else 0) = ∑ j : Gap n, y j := by
    have hstep : ∀ i : Fin n,
        (if (0 : Gap n) ∈ cols g i then tileH T g i else 0) =
        ∑ j : Gap n, if (0 : Gap n) ∈ cols g i ∧ j ∈ rows g i then y j else 0 := by
      intro i
      rw [← (hsums i).2]
      by_cases hc : (0 : Gap n) ∈ cols g i
      · simp [hc, Finset.sum_filter]
      · simp [hc]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases hcov.2 0 j with ⟨i0, hi0, hi0_uniq⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : ∑ i ∈ Finset.univ.erase i0,
        (if (0 : Gap n) ∈ cols g i ∧ j ∈ rows g i then y j else 0) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      rw [if_neg]
      intro hmem
      exact (Finset.mem_erase.mp hi).1 (hi0_uniq i hmem)
    rw [hrest, add_zero, if_pos hi0]
  unfold rim
  rw [hW, hH, two_smul, ← two_mul]

end Part1

section Part3

def code {n : ℕ} (g : Diagram n) (i : Fin n) : Bool × Bool :=
  (decide (((0 : Gap n) ∈ rows g i ∧ ¬(g i).1) ∨ ((0 : Gap n) ∈ cols g i ∧ (g i).1)),
   decide (((0 : Gap n) ∈ rows g i ∧ (g i).1) ∨ ((0 : Gap n) ∈ cols g i ∧ ¬(g i).1)))

lemma rim_eq_code_sum {n : ℕ} {K : Type*} [AddCommMonoid K] [Module ℕ K]
    (T : Tiles K n) (g : Diagram n) :
    rim T g = 2 • ∑ i : Fin n,
      ((if (code g i).1 then (T i).1 else 0) + (if (code g i).2 then (T i).2 else 0)) := by
  unfold rim
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp [code, tileW, tileH]
  by_cases hb : (g i).1 = true <;> by_cases hr : (0 : Gap n) ∈ rows g i <;> by_cases hc : (0 : Gap n) ∈ cols g i <;>
    simp [hb, hr, hc, add_comm]

lemma rim_eq_of_code_eq {n : ℕ} (T : Tiles ℚ n) {g1 g2 : Diagram n}
    (h : code g1 = code g2) : rim T g1 = rim T g2 := by
  rw [rim_eq_code_sum T g1, rim_eq_code_sum T g2, h]

lemma card_le_four_pow {n : ℕ} {C : Finset (Diagram n)} (hC : joint C) :
    C.card ≤ 4 ^ n := by
  rcases hC with ⟨T, _, _, hInj⟩
  have hcode_inj : Set.InjOn code (C : Set (Diagram n)) := by
    intro g1 hg1 g2 hg2 heq
    exact hInj hg1 hg2 (rim_eq_of_code_eq T heq)
  calc C.card = (C.image code).card := (Finset.card_image_of_injOn hcode_inj).symm
    _ ≤ Fintype.card (Fin n → Bool × Bool) := Finset.card_le_univ _
    _ = 4 ^ n := by simp

lemma part3 (n : ℕ) : program n ≤ 4 ^ n := by
  classical
  unfold program
  refine Finset.sup_le (fun C hC => ?_)
  exact card_le_four_pow (Finset.mem_filter.mp hC).2

end Part3

section Part2

lemma exists_rat_linearMap_pos (W : Submodule ℚ ℝ) [Module.Finite ℚ W]
    (P : Finset W) (hP : ∀ w ∈ P, (0 : ℝ) < (w : ℝ)) :
    ∃ φ : W →ₗ[ℚ] ℚ, ∀ w ∈ P, (0 : ℚ) < φ w := by
  by_cases hPe : P.Nonempty
  · let ι := Module.Free.ChooseBasisIndex ℚ W
    have : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℚ W
    let b : Module.Basis ι ℚ W := Module.Free.chooseBasis ℚ W
    let B : W → ℝ := fun w => ∑ r : ι, |(b.repr w r : ℝ)|
    have hB_nonneg : ∀ w, 0 ≤ B w := fun w =>
      Finset.sum_nonneg (fun r _ => abs_nonneg _)
    let fδ : W → ℝ := fun w => (w : ℝ) / (B w + 1)
    let imgs : Finset ℝ := P.image fδ
    have himgs : imgs.Nonempty := hPe.image fδ
    let δ : ℝ := imgs.min' himgs
    have hδ_pos : 0 < δ := by
      have hmem := Finset.min'_mem imgs himgs
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨w0, hw0, hw0_eq⟩
      dsimp [δ]
      rw [← hw0_eq]
      exact div_pos (hP w0 hw0) (by linarith [hB_nonneg w0])
    have hrat : ∀ r : ι, ∃ q : ℚ, ((b r : W) : ℝ) - δ < (q : ℝ) ∧ (q : ℝ) < ((b r : W) : ℝ) + δ := by
      intro r
      exact exists_rat_btwn (by linarith)
    let α : ι → ℚ := fun r => Classical.choose (hrat r)
    have hα_err : ∀ r : ι, |(α r : ℝ) - ((b r : W) : ℝ)| ≤ δ := by
      intro r
      have hspec := Classical.choose_spec (hrat r)
      exact (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩).le
    let φ : W →ₗ[ℚ] ℚ := ∑ r : ι, α r • b.coord r
    refine ⟨φ, fun w hw => ?_⟩
    have hφ_cast : (φ w : ℝ) = ∑ r : ι, (b.repr w r : ℝ) * (α r : ℝ) := by
      dsimp [φ]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Rat.cast_mul, mul_comm]
    have hw_cast : (w : ℝ) = ∑ r : ι, (b.repr w r : ℝ) * ((b r : W) : ℝ) := by
      have hsum := congrArg (fun u : W => (u : ℝ)) (b.sum_repr w).symm
      rw [hsum, Submodule.coe_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Submodule.coe_smul_of_tower, Rat.smul_def]
    have herr : |(φ w : ℝ) - (w : ℝ)| ≤ B w * δ := by
      calc |(φ w : ℝ) - (w : ℝ)|
          = |∑ r : ι, (b.repr w r : ℝ) * ((α r : ℝ) - ((b r : W) : ℝ))| := by
            rw [hφ_cast, hw_cast, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl (fun r _ => by ring)
        _ ≤ ∑ r : ι, |(b.repr w r : ℝ) * ((α r : ℝ) - ((b r : W) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : ι, |(b.repr w r : ℝ)| * |(α r : ℝ) - ((b r : W) : ℝ)| := by
            refine Finset.sum_congr rfl (fun r _ => abs_mul _ _)
        _ ≤ ∑ r : ι, |(b.repr w r : ℝ)| * δ :=
            Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hα_err r) (abs_nonneg _))
        _ = B w * δ := by
            dsimp [B]; rw [← Finset.sum_mul]
    have hδ_le : δ ≤ (w : ℝ) / (B w + 1) := Finset.min'_le imgs _ (Finset.mem_image_of_mem fδ hw)
    have hmul_le : δ * (B w + 1) ≤ (w : ℝ) := (le_div_iff₀ (by linarith [hB_nonneg w])).mp hδ_le
    have hstrict : B w * δ < (w : ℝ) := by linarith
    have hpos_real : (0 : ℝ) < (φ w : ℝ) := by
      have habs := (abs_sub_le_iff.mp herr).2
      linarith
    exact Rat.cast_pos.mp hpos_real
  · refine ⟨0, fun w hw => False.elim (hPe ⟨w, hw⟩)⟩

lemma perimeters_card_le_program {n : ℕ} (T : Tiles ℝ n) (hT : Positive T) :
    (perimeters T).card ≤ program n := by
  classical
  have hmem_ex : ∀ p : {p // p ∈ perimeters T}, ∃ g : Diagram n, (∃ x y : Gap n → ℝ, Fits T g x y) ∧ rim T g = p.1 := by
    rintro ⟨p, hp⟩
    rw [perimeters, Finset.mem_image] at hp
    rcases hp with ⟨g, hg, rfl⟩
    exact ⟨g, (Finset.mem_filter.mp hg).2, rfl⟩
  let g_of : {p // p ∈ perimeters T} → Diagram n := fun p => Classical.choose (hmem_ex p)
  have hg_spec : ∀ p, (∃ x y, Fits T (g_of p) x y) ∧ rim T (g_of p) = p.1 :=
    fun p => Classical.choose_spec (hmem_ex p)
  let C : Finset (Diagram n) := (perimeters T).attach.image g_of
  have hC_fits : ∀ g ∈ C, ∃ x y : Gap n → ℝ, Fits T g x y := by
    intro g hg
    rw [Finset.mem_image] at hg
    rcases hg with ⟨p, _, rfl⟩
    exact (hg_spec p).1
  have hC_inj : Set.InjOn (rim T) (C : Set (Diagram n)) := by
    intro g1 hg1 g2 hg2 heq
    rw [Finset.mem_coe, Finset.mem_image] at hg1 hg2
    rcases hg1 with ⟨p1, _, rfl⟩
    rcases hg2 with ⟨p2, _, rfl⟩
    have hp : p1 = p2 := Subtype.ext (by rw [← (hg_spec p1).2, ← (hg_spec p2).2, heq])
    rw [hp]
  have hC_img : C.image (rim T) = perimeters T := by
    ext p
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [Finset.mem_image] at hg
      rcases hg with ⟨q, _, rfl⟩
      rw [(hg_spec q).2]
      exact q.2
    · intro hp
      refine ⟨g_of ⟨p, hp⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), (hg_spec ⟨p, hp⟩).2⟩
  have hC_card : C.card = (perimeters T).card := by
    rw [← hC_img, Finset.card_image_of_injOn hC_inj]
  have hxy_ex : ∀ g : Diagram n, ∃ x y : Gap n → ℝ, g ∈ C → Fits T g x y := by
    intro g
    by_cases hg : g ∈ C
    · rcases hC_fits g hg with ⟨x, y, hxy⟩
      exact ⟨x, y, fun _ => hxy⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h => False.elim (hg h)⟩
  let x_of : Diagram n → (Gap n → ℝ) := fun g => Classical.choose (hxy_ex g)
  let y_of : Diagram n → (Gap n → ℝ) := fun g => Classical.choose (Classical.choose_spec (hxy_ex g))
  have hxy_spec : ∀ g ∈ C, Fits T g (x_of g) (y_of g) :=
    fun g hg => Classical.choose_spec (Classical.choose_spec (hxy_ex g)) hg
  let S : Finset ℝ :=
    ((Finset.univ : Finset (Fin n)).image (fun i => (T i).1)) ∪
    ((Finset.univ : Finset (Fin n)).image (fun i => (T i).2)) ∪
    (C.biUnion (fun g => (Finset.univ : Finset (Gap n)).image (x_of g))) ∪
    (C.biUnion (fun g => (Finset.univ : Finset (Gap n)).image (y_of g)))
  let W : Submodule ℚ ℝ := Submodule.span ℚ (S : Set ℝ)
  haveI : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ S.finite_toSet
  have hT1_W : ∀ i : Fin n, (T i).1 ∈ W := fun i =>
    Submodule.subset_span (Finset.mem_coe.mpr (by
      apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hT2_W : ∀ i : Fin n, (T i).2 ∈ W := fun i =>
    Submodule.subset_span (Finset.mem_coe.mpr (by
      apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hx_W : ∀ g ∈ C, ∀ j : Gap n, x_of g j ∈ W := fun g hg j =>
    Submodule.subset_span (Finset.mem_coe.mpr (by
      apply Finset.mem_union_left; apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))
  have hy_W : ∀ g ∈ C, ∀ j : Gap n, y_of g j ∈ W := fun g hg j =>
    Submodule.subset_span (Finset.mem_coe.mpr (by
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))
  have htileW_W : ∀ (g : Diagram n) (i : Fin n), tileW T g i ∈ W := by
    intro g i
    dsimp [tileW]
    split_ifs
    · exact hT2_W i
    · exact hT1_W i
  have htileH_W : ∀ (g : Diagram n) (i : Fin n), tileH T g i ∈ W := by
    intro g i
    dsimp [tileH]
    split_ifs
    · exact hT1_W i
    · exact hT2_W i
  have hrim_W : ∀ g : Diagram n, rim T g ∈ W := by
    intro g
    unfold rim
    refine Submodule.smul_of_tower_mem W 2 (Submodule.add_mem W ?_ ?_)
    · refine Submodule.sum_mem W (fun i _ => ?_)
      split_ifs
      · exact htileW_W g i
      · exact Submodule.zero_mem W
    · refine Submodule.sum_mem W (fun i _ => ?_)
      split_ifs
      · exact htileH_W g i
      · exact Submodule.zero_mem W
  let wT1 : Fin n → W := fun i => ⟨(T i).1, hT1_W i⟩
  let wT2 : Fin n → W := fun i => ⟨(T i).2, hT2_W i⟩
  let wx : ∀ g ∈ C, Gap n → W := fun g hg j => ⟨x_of g j, hx_W g hg j⟩
  let wy : ∀ g ∈ C, Gap n → W := fun g hg j => ⟨y_of g j, hy_W g hg j⟩
  let wdiff : Diagram n → Diagram n → W := fun g1 g2 =>
    if rim T g2 < rim T g1 then ⟨rim T g1 - rim T g2, Submodule.sub_mem W (hrim_W g1) (hrim_W g2)⟩
    else ⟨rim T g2 - rim T g1, Submodule.sub_mem W (hrim_W g2) (hrim_W g1)⟩
  let P : Finset W :=
    ((Finset.univ : Finset (Fin n)).image wT1 ∪ (Finset.univ : Finset (Fin n)).image wT2) ∪
    ((C.attach.biUnion (fun g => (Finset.univ : Finset (Gap n)).image (wx g.1 g.2)) ∪
      C.attach.biUnion (fun g => (Finset.univ : Finset (Gap n)).image (wy g.1 g.2))) ∪
     ((C ×ˢ C).filter (fun p => p.1 ≠ p.2)).image (fun p => wdiff p.1 p.2))
  have hP_pos : ∀ w ∈ P, (0 : ℝ) < (w : ℝ) := by
    intro w hw
    simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_attach, Finset.mem_filter, Finset.mem_product] at hw
    rcases hw with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ((⟨⟨g, hg⟩, j, rfl⟩ | ⟨⟨g, hg⟩, j, rfl⟩) | ⟨⟨g1, g2⟩, ⟨⟨hg1, hg2⟩, hne⟩, rfl⟩)
    · exact (hT i).1
    · exact (hT i).2
    · exact ((hxy_spec g hg).2.1 j).1
    · exact ((hxy_spec g hg).2.1 j).2
    · have hnerim : rim T g1 ≠ rim T g2 := fun heq => hne (hC_inj hg1 hg2 heq)
      dsimp [wdiff]
      split_ifs with hlt
      · exact sub_pos.mpr hlt
      · exact sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hlt) hnerim)
  rcases exists_rat_linearMap_pos W P hP_pos with ⟨φ, hφ⟩
  let Tq : Tiles ℚ n := fun i => (φ (wT1 i), φ (wT2 i))
  have hTq_pos : Positive Tq := by
    intro i
    refine ⟨hφ _ ?_, hφ _ ?_⟩
    · apply Finset.mem_union_left; apply Finset.mem_union_left; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · apply Finset.mem_union_left; apply Finset.mem_union_right; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hφ_tileW : ∀ (g : Diagram n) (i : Fin n),
      φ ⟨tileW T g i, htileW_W g i⟩ = tileW Tq g i := by
    intro g i
    dsimp [tileW, Tq]
    split_ifs <;> rfl
  have hφ_tileH : ∀ (g : Diagram n) (i : Fin n),
      φ ⟨tileH T g i, htileH_W g i⟩ = tileH Tq g i := by
    intro g i
    dsimp [tileH, Tq]
    split_ifs <;> rfl
  have hφ_rim : ∀ g : Diagram n, φ ⟨rim T g, hrim_W g⟩ = rim Tq g := by
    intro g
    have hsum1 : ∑ i : Fin n, (if (0 : Gap n) ∈ rows g i then ⟨tileW T g i, htileW_W g i⟩ else (0 : W)) =
        ⟨∑ i : Fin n, (if (0 : Gap n) ∈ rows g i then tileW T g i else 0),
          Submodule.sum_mem W (fun i _ => by split_ifs; exact htileW_W g i; exact Submodule.zero_mem W)⟩ := by
      ext; simp only [Submodule.coe_sum]; refine Finset.sum_congr rfl (fun i _ => ?_); split_ifs <;> rfl
    have hsum2 : ∑ i : Fin n, (if (0 : Gap n) ∈ cols g i then ⟨tileH T g i, htileH_W g i⟩ else (0 : W)) =
        ⟨∑ i : Fin n, (if (0 : Gap n) ∈ cols g i then tileH T g i else 0),
          Submodule.sum_mem W (fun i _ => by split_ifs; exact htileH_W g i; exact Submodule.zero_mem W)⟩ := by
      ext; simp only [Submodule.coe_sum]; refine Finset.sum_congr rfl (fun i _ => ?_); split_ifs <;> rfl
    have hwr : (⟨rim T g, hrim_W g⟩ : W) =
        2 • ((∑ i : Fin n, if (0 : Gap n) ∈ rows g i then ⟨tileW T g i, htileW_W g i⟩ else (0 : W)) +
             (∑ i : Fin n, if (0 : Gap n) ∈ cols g i then ⟨tileH T g i, htileH_W g i⟩ else (0 : W))) := by
      ext
      rw [Submodule.coe_smul_of_tower, Submodule.coe_add, hsum1, hsum2]
      rfl
    rw [hwr]
    simp only [map_nsmul, map_add, map_sum]
    unfold rim
    congr 1
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs
      · exact hφ_tileW g i
      · exact map_zero φ
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs
      · exact hφ_tileH g i
      · exact map_zero φ
  have hC_fits_q : ∀ g ∈ C, ∃ x y : Gap n → ℚ, Fits Tq g x y := by
    intro g hg
    let xq : Gap n → ℚ := fun j => φ (wx g hg j)
    let yq : Gap n → ℚ := fun j => φ (wy g hg j)
    refine ⟨xq, yq, (hxy_spec g hg).1, ?_, ?_⟩
    · intro j
      refine ⟨hφ _ ?_, hφ _ ?_⟩
      · apply Finset.mem_union_right; apply Finset.mem_union_left; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
      · apply Finset.mem_union_right; apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    · intro i
      constructor
      · have hsum_eq : ∑ j ∈ cols g i, wx g hg j = ⟨tileW T g i, htileW_W g i⟩ := by
          ext
          rw [Submodule.coe_sum]
          exact ((hxy_spec g hg).2.2 i).1
        calc ∑ j ∈ cols g i, xq j = φ (∑ j ∈ cols g i, wx g hg j) := (map_sum φ _ _).symm
          _ = φ ⟨tileW T g i, htileW_W g i⟩ := by rw [hsum_eq]
          _ = tileW Tq g i := hφ_tileW g i
      · have hsum_eq : ∑ j ∈ rows g i, wy g hg j = ⟨tileH T g i, htileH_W g i⟩ := by
          ext
          rw [Submodule.coe_sum]
          exact ((hxy_spec g hg).2.2 i).2
        calc ∑ j ∈ rows g i, yq j = φ (∑ j ∈ rows g i, wy g hg j) := (map_sum φ _ _).symm
          _ = φ ⟨tileH T g i, htileH_W g i⟩ := by rw [hsum_eq]
          _ = tileH Tq g i := hφ_tileH g i
  have hC_inj_q : Set.InjOn (rim Tq) (C : Set (Diagram n)) := by
    intro g1 hg1 g2 hg2 heq
    by_contra hne
    have hmem : wdiff g1 g2 ∈ P := by
      apply Finset.mem_union_right; apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(g1, g2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg1, hg2⟩, hne⟩, rfl⟩
    have hpos := hφ _ hmem
    by_cases hlt : rim T g2 < rim T g1
    · have hw : wdiff g1 g2 = ⟨rim T g1, hrim_W g1⟩ - ⟨rim T g2, hrim_W g2⟩ := by
        apply Subtype.ext
        dsimp [wdiff]
        rw [if_pos hlt]
      rw [hw, map_sub, hφ_rim g1, hφ_rim g2, heq, sub_self] at hpos
      exact lt_irrefl 0 hpos
    · have hw : wdiff g1 g2 = ⟨rim T g2, hrim_W g2⟩ - ⟨rim T g1, hrim_W g1⟩ := by
        apply Subtype.ext
        dsimp [wdiff]
        rw [if_neg hlt]
      rw [hw, map_sub, hφ_rim g2, hφ_rim g1, heq, sub_self] at hpos
      exact lt_irrefl 0 hpos
  have hjoint : joint C := ⟨Tq, hTq_pos, hC_fits_q, hC_inj_q⟩
  rw [← hC_card]
  unfold program
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ C), hjoint⟩)

lemma exists_int_maximizer (n : ℕ) :
    ∃ I : Tiles ℕ n, Positive (integerTiles I) ∧
      (perimeters (integerTiles I)).card = program n ∧
      ∀ T : Tiles ℝ n, Positive T → (perimeters T).card ≤ (perimeters (integerTiles I)).card := by
  classical
  let S_joint := (Finset.univ : Finset (Diagram n)).powerset.filter joint
  have hne : S_joint.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    refine ⟨fun _ => (1, 1), fun _ => ⟨one_pos, one_pos⟩, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
    intro g1 hg1; exact False.elim (Finset.notMem_empty g1 (Finset.mem_coe.mp hg1))
  obtain ⟨C, hC_mem, hC_sup⟩ := Finset.exists_mem_eq_sup S_joint hne Finset.card
  have hC_card : C.card = program n := by
    unfold program
    exact hC_sup.symm
  have hC_joint : joint C := (Finset.mem_filter.mp hC_mem).2
  rcases hC_joint with ⟨Tq, hTq_pos, hC_fits, hC_inj⟩
  let D : ℕ := ∏ i : Fin n, (Tq i).1.den * (Tq i).2.den
  have hD_pos : 0 < D := Finset.prod_pos (fun i _ => Nat.mul_pos (Tq i).1.pos (Tq i).2.pos)
  have hdvd1 : ∀ i : Fin n, (Tq i).1.den ∣ D := fun i =>
    dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hdvd2 : ∀ i : Fin n, (Tq i).2.den ∣ D := fun i =>
    dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let I : Tiles ℕ n := fun i =>
    ((Tq i).1.num.toNat * (D / (Tq i).1.den), (Tq i).2.num.toNat * (D / (Tq i).2.den))
  have hI_scale : ∀ i : Fin n,
      (integerTiles I i).1 = (D : ℝ) * ((Tq i).1 : ℝ) ∧
      (integerTiles I i).2 = (D : ℝ) * ((Tq i).2 : ℝ) := by
    intro i
    constructor
    · simp only [integerTiles, I, Nat.cast_mul]
      have hnum : ((Tq i).1.num.toNat : ℤ) = (Tq i).1.num :=
        Int.toNat_of_nonneg (Rat.num_pos.mpr (hTq_pos i).1).le
      have hnumR : ((Tq i).1.num.toNat : ℝ) = ((Tq i).1.num : ℝ) := by exact_mod_cast hnum
      have hdiv : ((D / (Tq i).1.den : ℕ) : ℝ) * ((Tq i).1.den : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel (hdvd1 i)
      have hden_ne : ((Tq i).1.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Tq i).1.den_nz
      rw [hnumR, Rat.cast_def]
      field_simp [hden_ne]
      rw [mul_assoc, hdiv, mul_comm]
    · simp only [integerTiles, I, Nat.cast_mul]
      have hnum : ((Tq i).2.num.toNat : ℤ) = (Tq i).2.num :=
        Int.toNat_of_nonneg (Rat.num_pos.mpr (hTq_pos i).2).le
      have hnumR : ((Tq i).2.num.toNat : ℝ) = ((Tq i).2.num : ℝ) := by exact_mod_cast hnum
      have hdiv : ((D / (Tq i).2.den : ℕ) : ℝ) * ((Tq i).2.den : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel (hdvd2 i)
      have hden_ne : ((Tq i).2.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Tq i).2.den_nz
      rw [hnumR, Rat.cast_def]
      field_simp [hden_ne]
      rw [mul_assoc, hdiv, mul_comm]
  have hI_pos : Positive (integerTiles I) := by
    intro i
    rw [(hI_scale i).1, (hI_scale i).2]
    exact ⟨mul_pos (Nat.cast_pos.mpr hD_pos) (Rat.cast_pos.mpr (hTq_pos i).1),
           mul_pos (Nat.cast_pos.mpr hD_pos) (Rat.cast_pos.mpr (hTq_pos i).2)⟩
  have hI_tileW : ∀ g i, tileW (integerTiles I) g i = (D : ℝ) * ((tileW Tq g i : ℚ) : ℝ) := by
    intro g i
    dsimp [tileW]
    split_ifs
    · exact (hI_scale i).2
    · exact (hI_scale i).1
  have hI_tileH : ∀ g i, tileH (integerTiles I) g i = (D : ℝ) * ((tileH Tq g i : ℚ) : ℝ) := by
    intro g i
    dsimp [tileH]
    split_ifs
    · exact (hI_scale i).1
    · exact (hI_scale i).2
  have hI_rim : ∀ g, rim (integerTiles I) g = (D : ℝ) * ((rim Tq g : ℚ) : ℝ) := by
    intro g
    unfold rim
    rw [nsmul_eq_mul, nsmul_eq_mul]
    simp only [Nat.cast_ofNat, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sum]
    have hs1 : (∑ i : Fin n, if (0 : Gap n) ∈ rows g i then tileW (integerTiles I) g i else 0) =
        (D : ℝ) * ∑ i : Fin n, ((if (0 : Gap n) ∈ rows g i then tileW Tq g i else 0 : ℚ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs
      · exact hI_tileW g i
      · simp
    have hs2 : (∑ i : Fin n, if (0 : Gap n) ∈ cols g i then tileH (integerTiles I) g i else 0) =
        (D : ℝ) * ∑ i : Fin n, ((if (0 : Gap n) ∈ cols g i then tileH Tq g i else 0 : ℚ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs
      · exact hI_tileH g i
      · simp
    rw [hs1, hs2]
    ring
  have hC_fits_I : ∀ g ∈ C, ∃ x y : Gap n → ℝ, Fits (integerTiles I) g x y := by
    intro g hg
    rcases hC_fits g hg with ⟨xq, yq, hcov, hpos, hsums⟩
    refine ⟨fun j => (D : ℝ) * (xq j : ℝ), fun j => (D : ℝ) * (yq j : ℝ), hcov, ?_, ?_⟩
    · intro j
      exact ⟨mul_pos (Nat.cast_pos.mpr hD_pos) (Rat.cast_pos.mpr (hpos j).1),
             mul_pos (Nat.cast_pos.mpr hD_pos) (Rat.cast_pos.mpr (hpos j).2)⟩
    · intro i
      constructor
      · rw [← Finset.mul_sum, hI_tileW g i]
        congr 1
        exact_mod_cast (hsums i).1
      · rw [← Finset.mul_sum, hI_tileH g i]
        congr 1
        exact_mod_cast (hsums i).2
  have hC_inj_I : Set.InjOn (rim (integerTiles I)) (C : Set (Diagram n)) := by
    intro g1 hg1 g2 hg2 heq
    rw [hI_rim g1, hI_rim g2] at heq
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hrat : ((rim Tq g1 : ℚ) : ℝ) = ((rim Tq g2 : ℚ) : ℝ) := mul_left_cancel₀ hD_ne heq
    exact hC_inj hg1 hg2 (Rat.cast_injective hrat)
  have hcard_ge : program n ≤ (perimeters (integerTiles I)).card := by
    rw [← hC_card, ← Finset.card_image_of_injOn hC_inj_I]
    refine Finset.card_le_card (fun p hp => ?_)
    rw [Finset.mem_image] at hp
    rcases hp with ⟨g, hg, rfl⟩
    rw [perimeters, Finset.mem_image]
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hC_fits_I g hg⟩, rfl⟩
  have hcard_le : (perimeters (integerTiles I)).card ≤ program n :=
    perimeters_card_le_program (integerTiles I) hI_pos
  have hcard_eq : (perimeters (integerTiles I)).card = program n := le_antisymm hcard_le hcard_ge
  refine ⟨I, hI_pos, hcard_eq, fun T hT => ?_⟩
  rw [hcard_eq]
  exact perimeters_card_le_program T hT

end Part2

end OMA.P352044

open OMA.S_mo_352044 OMA.P352044 in
theorem OMA.solution : type_of% @OMA.S_mo_352044.main := by
  intro n _
  exact ⟨fun T g x y h => part1 T g x y h, exists_int_maximizer n, part3 n⟩
