import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The relative disk approximation is adapted from the OMA proof of mo-267669.
-- A reflection column gives the characteristic cube for the source sphere.

section

open Set Topology
open Topology.RelCWComplex

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

universe u

variable {K : Type u} [TopologicalSpace K]
variable [RelCWComplex (Set.univ : Set K) ∅]

abbrev AllCells (K : Type u) [TopologicalSpace K] [RelCWComplex (Set.univ : Set K) ∅] :=
  Σ n, cell (Set.univ : Set K) n

theorem eq_cell_of_mem {i j : AllCells K} {x : K}
    (hi : x ∈ openCell i.1 i.2) (hj : x ∈ openCell j.1 j.2) : i = j := by
  by_contra h
  exact (Set.disjoint_left.mp (disjoint_openCell_of_ne h)) hi hj

theorem closedCell_finite_openCells (n : ℕ) (i : cell (Set.univ : Set K) n) :
    ∃ F : Finset (AllCells K), closedCell n i ⊆ ⋃ j ∈ F, openCell j.1 j.2 := by
  classical
  obtain ⟨I, hI⟩ := cellFrontier_subset_finite_openCell n i
  let F : Finset (AllCells K) := insert ⟨n, i⟩ ((Finset.range n).sigma I)
  refine ⟨F, ?_⟩
  rw [← cellFrontier_union_openCell_eq_closedCell]
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨m, hm, j, hj, hxj⟩ := by
      simpa only [empty_union, mem_iUnion, exists_prop] using hI hx
    exact mem_iUnion.2 ⟨⟨m, j⟩, mem_iUnion.2 ⟨by
      simp [F, hm, hj], hxj⟩⟩
  · exact mem_iUnion.2 ⟨⟨n, i⟩, mem_iUnion.2 ⟨by simp [F], hx⟩⟩

theorem compact_meets_finite_cells [T2Space K] {S : Set K} (hS : IsCompact S) :
    {j : AllCells K | (S ∩ openCell j.1 j.2).Nonempty}.Finite := by
  classical
  let U : Set (AllCells K) := {j | (S ∩ openCell j.1 j.2).Nonempty}
  let pick (j : U) : K := j.property.choose
  have hp (j : U) : pick j ∈ S ∩ openCell j.val.1 j.val.2 := j.property.choose_spec
  have hinj : Function.Injective pick := by
    intro i j hij
    apply Subtype.ext
    exact eq_cell_of_mem (hp i).2 (hij.symm ▸ (hp j).2)
  have hclosed (A : Set U) : IsClosed (pick '' A) := by
    apply RelCWComplex.closed' _ (subset_univ _)
    refine ⟨?_, by simp⟩
    intro n i
    obtain ⟨F, hF⟩ := closedCell_finite_openCells n i
    have hsubset : pick '' A ∩ closedCell n i ⊆ pick '' (Subtype.val ⁻¹' (↑F : Set (AllCells K))) := by
      rintro x ⟨⟨j, hj, rfl⟩, hx⟩
      obtain ⟨k, hk, hxk⟩ := by
        simpa only [mem_iUnion, exists_prop] using hF hx
      have he := eq_cell_of_mem (hp j).2 hxk
      refine ⟨j, ?_, rfl⟩
      change j.val ∈ F
      rwa [he]
    exact (((F.finite_toSet.preimage (Set.injOn_of_injective Subtype.val_injective)).image pick).subset
      hsubset).isClosed
  have hrange : IsClosed (range pick) := by simpa only [image_univ] using hclosed univ
  have hcomp : IsCompact (range pick) := hS.of_isClosed_subset hrange (by
    rintro _ ⟨j, rfl⟩
    exact (hp j).1)
  have hdisc : IsDiscrete (range pick) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    rintro x ⟨j, rfl⟩
    let A : Set U := {j}ᶜ
    refine ⟨(pick '' A)ᶜ, (hclosed A).isOpen_compl, ?_⟩
    ext a
    simp only [mem_inter_iff, mem_range, mem_compl_iff, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨hk, ⟨k, rfl⟩⟩
      by_contra hne
      exact hk ⟨k, by
        simp only [A, mem_compl_iff, mem_singleton_iff]
        exact fun he => hne (congrArg pick he), rfl⟩
    · rintro rfl
      exact ⟨fun ⟨k, hk, hkj⟩ => hk (hinj hkj), ⟨j, rfl⟩⟩
  have hfin : (range pick).Finite := hcomp.finite hdisc
  have : Finite (range pick) := Set.finite_coe_iff.mpr hfin
  let embed (j : U) : range pick := ⟨pick j, ⟨j, rfl⟩⟩
  have : Finite U := Finite.of_injective embed (fun _ _ h => hinj (congrArg Subtype.val h))
  exact Set.finite_coe_iff.mp ‹Finite U›

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

end

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx
open Set Metric Topology unitInterval
open Topology.RelCWComplex
noncomputable def clamp (a : ℝ) : I := Set.projIcc 0 1 zero_le_one a
theorem continuous_clamp : Continuous clamp :=
  continuous_projIcc (h := zero_le_one)
theorem clamp_ge_one {t : ℝ} (h : 1 ≤ t) : clamp t = 1 :=
  Set.projIcc_of_right_le _ h
abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1

abbrev Cube (d : ℕ) := Fin d → ℝ

def OpenCube (d : ℕ) : Set (Cube d) := ball 0 1
noncomputable def embeddedPartialEquiv {A : Type u} {B : Type v} [Inhabited A]
    [TopologicalSpace A] [TopologicalSpace B] (D : Set A) (g : A → B)
    (hg : IsEmbedding (D.domRestrict g)) : PartialEquiv A B := by
  classical
  let e := hg.toHomeomorph
  exact {
    toFun := g
    invFun := fun y => if h : y ∈ range (D.domRestrict g) then (e.symm ⟨y, h⟩).val else default
    source := D
    target := range (D.domRestrict g)
    map_source' := fun x hx => ⟨⟨x, hx⟩, rfl⟩
    map_target' := by
      intro y hy
      rw [dif_pos hy]
      exact (e.symm ⟨y, hy⟩).property
    left_inv' := by
      intro x hx
      have h : g x ∈ range (D.domRestrict g) := ⟨⟨x, hx⟩, rfl⟩
      rw [dif_pos h]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    right_inv' := by
      intro y hy
      rw [dif_pos hy]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  }

theorem embeddedPartialEquiv_continuousOn_symm {A : Type u} {B : Type v} [Inhabited A]
    [TopologicalSpace A] [TopologicalSpace B] (D : Set A) (g : A → B)
    (hg : IsEmbedding (D.domRestrict g)) :
    ContinuousOn (embeddedPartialEquiv D g hg).symm (embeddedPartialEquiv D g hg).target := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  have he : ((embeddedPartialEquiv D g hg).target.domRestrict
      ((embeddedPartialEquiv D g hg).symm : B → A)) =
        fun y => (hg.toHomeomorph.symm y).val := by
    funext y
    exact dif_pos y.property
  rw [he]
  exact continuous_subtype_val.comp hg.toHomeomorph.symm.continuous
abbrev DiskWall (d : ℕ) := {v : Disk d | ‖v.val‖ = 1}

section
universe u
variable {K : Type u} [TopologicalSpace K]
variable [RelCWComplex (Set.univ : Set K) ∅]
theorem cell_open_embedding (j : AllCells K) :
    IsEmbedding (fun p : OpenCube j.1 => map j.1 j.2 p.val) := by
  let e : PartialHomeomorph (Cube j.1) K :=
    ⟨map j.1 j.2,
      by
        rw [source_eq]
        exact (RelCWComplex.continuousOn _ _).mono ball_subset_closedBall,
      RelCWComplex.continuousOn_symm _ _⟩
  have he : e.source = OpenCube j.1 := source_eq _ _
  exact e.isEmbedding_restrict.comp (Homeomorph.setCongr he.symm).isEmbedding
end
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx
section

open Set Metric Topology unitInterval
open scoped ContinuousMap

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

theorem approximate_avoiding_point {n m : ℕ} (hnm : n < m)
    {S : Set (Cube n)} (hS : IsClosed S) (f : C(S, Cube m))
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ (g : Cube n → Cube m), ContDiff ℝ 1 g ∧
      (∀ x : S, dist (g x.val) (f x) < ε) ∧
      ∃ p ∈ ball (0 : Cube m) r, p ∉ range g := by
  obtain ⟨F, hF⟩ := f.exists_restrict_eq hS
  obtain ⟨g, hg, hclose, _⟩ := F.continuous.exists_contDiff_approx 1
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  have hdim : Module.finrank ℝ (Cube n) < Module.finrank ℝ (Cube m) := by
    simpa [Cube, Module.finrank_fintype_fun_eq_card] using hnm
  obtain ⟨p, hp, hmiss⟩ :=
    (hg.dense_compl_range_of_finrank_lt_finrank hdim).inter_open_nonempty
      (ball (0 : Cube m) r) isOpen_ball ⟨0, mem_ball_self hr⟩
  refine ⟨g, hg, ?_, p, hp, hmiss⟩
  intro x
  have he : F x.val = f x := DFunLike.congr_fun hF x
  rw [← he]
  exact hclose x.val

theorem approximate_embedding_avoiding {n m : ℕ} (hnm : n < m)
    {W : Type*} [TopologicalSpace W] {e : W → Cube n} (he : IsClosedEmbedding e)
    (f : C(W, Cube m)) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ (g : Cube n → Cube m), ContDiff ℝ 1 g ∧
      (∀ x : W, dist (g (e x)) (f x) < ε) ∧
      ∃ p ∈ ball (0 : Cube m) r, p ∉ range g := by
  obtain ⟨F, hF⟩ := f.exists_extension he
  obtain ⟨g, hg, hclose, _⟩ := F.continuous.exists_contDiff_approx 1
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  have hdim : Module.finrank ℝ (Cube n) < Module.finrank ℝ (Cube m) := by
    simpa [Cube, Module.finrank_fintype_fun_eq_card] using hnm
  obtain ⟨p, hp, hmiss⟩ :=
    (hg.dense_compl_range_of_finrank_lt_finrank hdim).inter_open_nonempty
      (ball (0 : Cube m) r) isOpen_ball ⟨0, mem_ball_self hr⟩
  refine ⟨g, hg, ?_, p, hp, hmiss⟩
  intro x
  have heq : F (e x) = f x := DFunLike.congr_fun hF x
  rw [← heq]
  exact hclose (e x)

set_option maxHeartbeats 1200000 in
theorem perturb_in_open_cell {n m : ℕ} (hnm : n < m)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (e : OpenPartialHomeomorph (Cube m) Y) (he : e.source = ball 0 1)
    (f : C(Disk n, Y)) :
    ∃ (g : C(Disk n, Y)) (H : f.Homotopy g) (p : Cube m),
      p ∈ ball 0 (1 / 8) ∧ e p ∉ range g ∧
      (∀ t x, f x ∉ e.target → H (t, x) = f x) ∧
      (∀ t x, H (t, x) = f x ∨ H (t, x) ∈ e.target) := by
  classical
  let A : Set (Disk n) := f ⁻¹' (e '' closedBall (0 : Cube m) (3 / 4))
  let B : Set (Disk n) := (f ⁻¹' (e '' ball (0 : Cube m) (3 / 4)))ᶜ
  have hd : closedBall (0 : Cube m) (3 / 4) ⊆ e.source := by
    rw [he]
    exact closedBall_subset_ball (by norm_num)
  have hA : IsClosed A := by
    refine ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono hd)).isClosed.preimage
      f.continuous
  have hB : IsClosed B :=
    ((e.isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall).trans hd)).preimage
      f.continuous).isClosed_compl
  have hab : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : f x ∈ e '' ball (0 : Cube m) (3 / 4)
    · exact Or.inl (image_mono ball_subset_closedBall hx)
    · exact Or.inr hx
  have htar (x : A) : f x.val ∈ e.target := by
    obtain ⟨v, hv, h⟩ := x.property
    rw [← h]
    exact e.map_source (hd hv)
  let coord : C(A, Cube m) :=
    ⟨fun x => e.symm (f x.val), e.continuousOn_symm.comp_continuous
      (f.continuous.comp continuous_subtype_val) htar⟩
  have hcoord (x : A) : coord x ∈ closedBall (0 : Cube m) (3 / 4) := by
    obtain ⟨v, hv, h⟩ := x.property
    change e.symm (f x.val) ∈ _
    rw [← h, e.left_inv (hd hv)]
    exact hv
  have hback (x : A) : e (coord x) = f x.val := e.right_inv (htar x)
  let emb (x : A) : Cube n := x.val.val
  have hemb : IsClosedEmbedding emb :=
    (isClosed_closedBall.isClosedEmbedding_subtypeVal).comp hA.isClosedEmbedding_subtypeVal
  obtain ⟨g, hg, hclose, p, hp, hmiss⟩ :=
    approximate_embedding_avoiding hnm hemb coord
      (ε := 1 / 16) (r := 1 / 8) (by norm_num) (by norm_num)
  let weight (x : A) : I := clamp (4 * (1 / 2 - ‖coord x‖))
  let mix (t : I) (x : A) : Cube m :=
    coord x + ((t : ℝ) * (weight x : ℝ)) • (g (emb x) - coord x)
  have hmove (t : I) (x : A) : ‖mix t x - coord x‖ < 1 / 16 := by
    change ‖coord x + ((t : ℝ) * (weight x : ℝ)) • (g (emb x) - coord x) - coord x‖ < _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg t.property.1 (weight x).property.1)]
    have hwt : (t : ℝ) * (weight x : ℝ) ≤ 1 :=
      mul_le_one₀ t.property.2 (weight x).property.1 (weight x).property.2
    have hdist := hclose x
    rw [dist_eq_norm] at hdist
    exact (mul_le_of_le_one_left (norm_nonneg _) hwt).trans_lt hdist
  have him (t : I) (x : A) : mix t x ∈ e.source := by
    rw [he, mem_ball, dist_zero_right]
    have hv := mem_closedBall.mp (hcoord x)
    rw [dist_zero_right] at hv
    have hd' := hmove t x
    have hh : ‖mix t x‖ ≤ ‖mix t x - coord x‖ + ‖coord x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (mix t x - coord x) (coord x)
    linarith
  let H (q : I × Disk n) : Y :=
    if h : q.2 ∈ A then e (mix q.1 ⟨q.2, h⟩) else f q.2
  have honB (q : I × Disk n) (hq : q.2 ∈ B) : H q = f q.2 := by
    dsimp only [H]
    split_ifs with h
    · have hnorm : 3 / 4 ≤ ‖coord ⟨q.2, h⟩‖ := by
        by_contra hn
        apply hq
        exact ⟨coord ⟨q.2, h⟩, mem_ball.mpr (by rw [dist_zero_right]; exact lt_of_not_ge hn),
          hback ⟨q.2, h⟩⟩
      have hwt : weight ⟨q.2, h⟩ = 0 := by
        exact Set.projIcc_of_le_left _ (by linarith)
      change e (coord ⟨q.2, h⟩ +
        ((q.1 : ℝ) * (weight ⟨q.2, h⟩ : ℝ)) • (g (emb ⟨q.2, h⟩) - coord ⟨q.2, h⟩)) = f q.2
      rw [hwt]
      simpa using hback ⟨q.2, h⟩
    · rfl
  have hcont : Continuous H := by
    let S₀ : Set (I × Disk n) := Prod.snd ⁻¹' A
    let S₁ : Set (I × Disk n) := Prod.snd ⁻¹' B
    have hS : S₀ ∪ S₁ = univ := by
      change Prod.snd ⁻¹' A ∪ Prod.snd ⁻¹' B = univ
      rw [← preimage_union, hab, preimage_univ]
    have hS₀ : IsClosed S₀ := hA.preimage continuous_snd
    have hS₁ : IsClosed S₁ := hB.preimage continuous_snd
    have h0 : ContinuousOn H S₀ := by
      rw [continuousOn_iff_continuous_domRestrict]
      let lift (q : S₀) : I × A := (q.val.1, ⟨q.val.2, q.property⟩)
      have hL : Continuous lift :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      have hh : Continuous (fun q : I × A => mix q.1 q.2) := by
        have hx := coord.continuous.comp (continuous_snd : Continuous (Prod.snd : I × A → A))
        have ht : Continuous (fun q : I × A => (q.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hw : Continuous (fun q : I × A => (weight q.2 : ℝ)) :=
          continuous_subtype_val.comp (continuous_clamp.comp
            (continuous_const.mul (continuous_const.sub hx.norm)))
        exact hx.add ((ht.mul hw).smul
          ((hg.continuous.comp (hemb.continuous.comp continuous_snd)).sub hx))
      have hec : Continuous (fun q : S₀ => e (mix (lift q).1 (lift q).2)) :=
        e.continuousOn.comp_continuous (hh.comp hL) (fun q => him _ _)
      convert hec using 1
      funext q
      exact dif_pos q.property
    have h1 : ContinuousOn H S₁ :=
      (f.continuous.comp continuous_snd).continuousOn.congr honB
    exact continuousOn_univ.mp (hS ▸ h0.union_of_isClosed h1 hS₀ hS₁)
  let g' : C(Disk n, Y) := ⟨fun x => H (1, x), hcont.comp (continuous_const.prodMk continuous_id)⟩
  let hom : f.Homotopy g' :=
    { toFun := H
      continuous_toFun := hcont
      map_zero_left := by
        intro x
        change H (0, x) = f x
        dsimp only [H]
        split_ifs with h
        · change e (coord ⟨x, h⟩ +
            ((0 : ℝ) * (weight ⟨x, h⟩ : ℝ)) • (g (emb ⟨x, h⟩) - coord ⟨x, h⟩)) = f x
          simpa using hback ⟨x, h⟩
        · rfl
      map_one_left := fun _ => rfl }
  refine ⟨g', hom, p, hp, ?_, ?_, ?_⟩
  · intro heq
    obtain ⟨x, hx⟩ := heq
    change H (1, x) = e p at hx
    by_cases h : x ∈ A
    · have heq' : mix 1 ⟨x, h⟩ = p := by
        apply e.injOn (him _ _)
        · rw [he]
          exact ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1) hp
        · exact (dif_pos h : H (1, x) = e (mix 1 ⟨x, h⟩)).symm.trans hx
      have hd' := hmove 1 ⟨x, h⟩
      rw [heq'] at hd'
      have hn := mem_ball.mp hp
      rw [dist_zero_right] at hn
      have hnorm : ‖coord ⟨x, h⟩‖ ≤ 1 / 4 := by
        have hs : ‖coord ⟨x, h⟩‖ ≤ ‖p - coord ⟨x, h⟩‖ + ‖p‖ := by
          have ha := norm_add_le (coord ⟨x, h⟩ - p) p
          rw [sub_add_cancel, norm_sub_rev] at ha
          exact ha
        linarith
      have hwt : weight ⟨x, h⟩ = 1 := clamp_ge_one (by linarith)
      have heq'' : mix 1 ⟨x, h⟩ = g (emb ⟨x, h⟩) := by
        change coord ⟨x, h⟩ + ((1 : ℝ) * (weight ⟨x, h⟩ : ℝ)) •
          (g (emb ⟨x, h⟩) - coord ⟨x, h⟩) = _
        rw [hwt, show ((1 : I) : ℝ) = 1 from rfl, mul_one, one_smul]
        abel
      exact hmiss ⟨emb ⟨x, h⟩, heq''.symm.trans heq'⟩
    · apply h
      have hx' : f x = e p := (dif_neg h : H (1, x) = f x).symm.trans hx
      exact ⟨p, ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hp, hx'.symm⟩
  · intro t x hx
    change H (t, x) = f x
    exact dif_neg (fun h : x ∈ A => hx (htar ⟨x, h⟩))
  · intro t x
    change H (t, x) = f x ∨ H (t, x) ∈ e.target
    by_cases h : x ∈ A
    · right
      rw [show H (t, x) = e (mix t ⟨x, h⟩) from dif_pos h]
      exact e.map_source (him _ _)
    · left
      exact dif_neg h

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

end

section

open Set Metric Topology Filter unitInterval
open scoped ContinuousMap

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

abbrev PuncturedDisk {n : ℕ} (p : Cube n) := {x : Disk n | x.val ≠ p}

noncomputable def radialGauge {n : ℕ} (p x : Cube n) : ℝ :=
  gauge (closedBall (-p) 1) (x - p)

theorem translatedBall_nhds {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n) :
    closedBall (-p) 1 ∈ 𝓝 0 := by
  apply mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
  change p ∈ ball 0 1 at hp
  simpa only [mem_ball, dist_eq_norm, zero_sub, neg_neg, sub_zero] using hp

theorem radialGauge_pos {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n) (x : PuncturedDisk p) :
    0 < radialGauge p x.val.val := by
  apply (gauge_pos (absorbent_nhds_zero (translatedBall_nhds hp))
    (NormedSpace.isVonNBounded_of_isBounded ℝ Metric.isBounded_closedBall)).2
  exact sub_ne_zero.mpr x.property

theorem radialGauge_le_one {n : ℕ} {p : Cube n} (x : Disk n) :
    radialGauge p x.val ≤ 1 := by
  apply gauge_le_one_of_mem
  simpa only [mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_add_cancel, sub_zero] using x.property

theorem radialGauge_one {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n)
    {x : Disk n} (hx : ‖x.val‖ = 1) : radialGauge p x.val = 1 := by
  apply (gauge_eq_one_iff_mem_frontier (convex_closedBall (-p) 1)
    (translatedBall_nhds hp)).2
  rw [frontier_closedBall _ one_ne_zero]
  simpa only [mem_sphere, dist_eq_norm, sub_neg_eq_add, sub_add_cancel] using hx

noncomputable def radialScale {n : ℕ} (p : Cube n) (t : I) (x : Cube n) : ℝ :=
  (1 - (t : ℝ)) + (t : ℝ) / radialGauge p x

theorem radialScale_nonneg {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n) (t : I)
    (x : PuncturedDisk p) : 0 ≤ radialScale p t x.val.val :=
  add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 (radialGauge_pos hp x).le)

theorem radialEquation {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n)
    (t : I) (x : PuncturedDisk p) :
    gauge (closedBall (-p) 1) (radialScale p t x.val.val • (x.val.val - p)) =
      (1 - (t : ℝ)) * radialGauge p x.val.val + (t : ℝ) := by
  rw [gauge_smul_of_nonneg (radialScale_nonneg hp t x), smul_eq_mul]
  change ((1 - (t : ℝ)) + (t : ℝ) / radialGauge p x.val.val) * radialGauge p x.val.val = _
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt (radialGauge_pos hp x))]

noncomputable def radialHomotopy {n : ℕ} (p : Cube n) (hp : p ∈ OpenCube n) :
    C(I × PuncturedDisk p, Disk n) where
  toFun := fun (t, x) =>
    ⟨p + radialScale p t x.val.val • (x.val.val - p), by
      have hc : gauge (closedBall (-p) 1) (radialScale p t x.val.val • (x.val.val - p)) ≤ 1 := by
        rw [radialEquation hp]
        calc
          (1 - (t : ℝ)) * radialGauge p x.val.val + (t : ℝ) ≤
                (1 - (t : ℝ)) * 1 + (t : ℝ) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (radialGauge_le_one x.val) (sub_nonneg.mpr t.property.2))
              le_rfl
          _ = 1 := by ring
      have hmem := (gauge_le_one_iff_mem_closure (convex_closedBall (-p) 1)
        (translatedBall_nhds hp)).1 hc
      rw [isClosed_closedBall.closure_eq, mem_closedBall, dist_eq_norm, sub_neg_eq_add,
        add_comm _ p] at hmem
      exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hmem)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hx : Continuous (fun q : I × PuncturedDisk p => q.2.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous (fun q : I × PuncturedDisk p => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hG : Continuous (fun q : I × PuncturedDisk p => radialGauge p q.2.val.val) :=
      (continuous_gauge (convex_closedBall (-p) 1) (translatedBall_nhds hp)).comp
        (hx.sub continuous_const)
    have hS : Continuous (fun q : I × PuncturedDisk p => radialScale p q.1 q.2.val.val) :=
      (continuous_const.sub ht).add (ht.div hG fun q => ne_of_gt (radialGauge_pos hp q.2))
    exact continuous_const.add (hS.smul (hx.sub continuous_const))

theorem radialHomotopy_zero {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n)
    (x : PuncturedDisk p) : radialHomotopy p hp (0, x) = x.val := by
  apply Subtype.ext
  change p + ((1 - (0 : ℝ)) + 0 / radialGauge p x.val.val) • (x.val.val - p) = _
  simp

theorem radialHomotopy_one {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n)
    (x : PuncturedDisk p) : ‖(radialHomotopy p hp (1, x)).val‖ = 1 := by
  have h : gauge (closedBall (-p) 1)
      (radialScale p (1 : I) x.val.val • (x.val.val - p)) = 1 := by
    rw [radialEquation hp]
    change (1 - (1 : ℝ)) * radialGauge p x.val.val + 1 = 1
    ring
  have hm := (gauge_eq_one_iff_mem_frontier (convex_closedBall (-p) 1)
    (translatedBall_nhds hp)).1 h
  rw [frontier_closedBall _ one_ne_zero, mem_sphere, dist_eq_norm, sub_neg_eq_add,
    add_comm _ p] at hm
  exact hm

theorem radialHomotopy_fixes {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n)
    (t : I) (x : PuncturedDisk p) (hx : ‖x.val.val‖ = 1) :
    radialHomotopy p hp (t, x) = x.val := by
  apply Subtype.ext
  change p + ((1 - (t : ℝ)) + (t : ℝ) / radialGauge p x.val.val) •
    (x.val.val - p) = _
  rw [radialGauge_one hp hx, div_one, sub_add_cancel, one_smul]
  abel

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

end

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

universe u v w

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

abbrev SubCells (E : Subcomplex (Set.univ : Set K)) :=
  Σ d, cell (E : Set K) d

def subcomplexChart (E : Subcomplex (Set.univ : Set K)) (j : SubCells E) :
    C(Disk j.1, E) :=
  ⟨fun v => ⟨map j.1 j.2 v.val,
      closedCell_subset_complex j.1 j.2 ⟨v.val, v.property, rfl⟩⟩,
    (continuousOn_iff_continuous_domRestrict.mp
      (RelCWComplex.continuousOn j.1 j.2)).subtype_mk _⟩

def subcomplexCover (E : Subcomplex (Set.univ : Set K)) :
    (Σ j : SubCells E, Disk j.1) → E :=
  fun p => subcomplexChart E p.1 p.2

theorem subcomplexCover_quotient (E : Subcomplex (Set.univ : Set K)) :
    IsQuotientMap (subcomplexCover E) := by
  have hsurj : Function.Surjective (subcomplexCover E) := by
    intro x
    have hu := RelCWComplex.union (C := (E : Set K)) (D := ∅)
    rw [empty_union] at hu
    have hx : x.val ∈ ⋃ d, ⋃ j : cell (E : Set K) d, closedCell d j :=
      hu.symm ▸ x.property
    obtain ⟨d, j, v, hv, hvx⟩ := by simpa only [mem_iUnion] using hx
    exact ⟨⟨⟨d, j⟩, ⟨v, hv⟩⟩, Subtype.ext hvx⟩
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen ?_, hsurj⟩
  intro U
  constructor
  · intro hU
    rw [← isClosed_compl_iff]
    apply E.closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mpr
    apply RelCWComplex.closed' (C := (E : Set K)) _ (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    refine ⟨?_, by simp⟩
    intro d j
    let inc : Disk d → Σ j : SubCells E, Disk j.1 := fun v => ⟨⟨d, j⟩, v⟩
    have hinc : Continuous inc :=
      @continuous_sigmaMk (SubCells E) (fun j => (Disk j.1 : Type)) _ ⟨d, j⟩
    let V : Set (Disk d) := inc ⁻¹' (subcomplexCover E ⁻¹' Uᶜ)
    have hV : IsClosed V := hU.isClosed_compl.preimage hinc
    let g : Disk d → K := fun v => (subcomplexChart E ⟨d, j⟩ v).val
    have hg : Continuous g := continuous_subtype_val.comp (subcomplexChart E ⟨d, j⟩).continuous
    have he : g '' V = Subtype.val '' Uᶜ ∩ closedCell d j := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨subcomplexChart E ⟨d, j⟩ v, hv, rfl⟩, ⟨v.val, v.property, rfl⟩⟩
      · rintro ⟨⟨x, hx, rfl⟩, v, hv, h⟩
        let z : Disk d := ⟨v, hv⟩
        have heq : subcomplexChart E ⟨d, j⟩ z = x := Subtype.ext h
        refine ⟨z, ?_, h⟩
        change subcomplexChart E ⟨d, j⟩ z ∈ Uᶜ
        rwa [heq]
    change IsClosed (Subtype.val '' Uᶜ ∩ closedCell d j)
    rw [← he]
    exact (hV.isCompact.image hg).isClosed
  · intro hU
    exact hU.preimage (continuous_sigma fun j => (subcomplexChart E j).continuous)

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

end

section

open Set Metric Topology
open Topology.RelCWComplex

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

universe u

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

abbrev Skel (K : Type u) [TopologicalSpace K] [T2Space K]
    [RelCWComplex (Set.univ : Set K) ∅] (d : ℕ) :=
  skeletonLT (Set.univ : Set K) d

theorem closedCell_disjoint_top_openCell {d m : ℕ} (hd : d ≤ m)
    (i : cell (Set.univ : Set K) d) (j : cell (Set.univ : Set K) m)
    (hij : (⟨d, i⟩ : AllCells K) ≠ ⟨m, j⟩) :
    Disjoint (closedCell d i) (openCell m j) := by
  rw [← cellFrontier_union_openCell_eq_closedCell, disjoint_union_left]
  exact ⟨(disjoint_skeletonLT_openCell (by exact_mod_cast hd)).mono_left
    (cellFrontier_subset_skeletonLT d i), disjoint_openCell_of_ne hij⟩

theorem topCell_open {m : ℕ} (j : cell (Set.univ : Set K) m) :
    IsOpen (Subtype.val ⁻¹' openCell m j : Set (Skel K (m + 1))) := by
  let S : Set K := Skel K (m + 1)
  have hs : IsClosed S := (Skel K (m + 1)).closed
  have hclosed : IsClosed (S \ openCell m j) := by
    apply RelCWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
      (C := Set.univ) (D := ∅) (subset_univ _) (by simp)
    intro d _ i
    by_cases high : m < d
    · exact Or.inl ((disjoint_skeletonLT_openCell (by exact_mod_cast (Nat.succ_le_of_lt high))).mono_left
        sdiff_subset)
    · right
      have hd : d ≤ m := Nat.le_of_not_gt high
      have hiS : closedCell d i ⊆ S := by
        change closedCell d i ⊆ Skel K (m + 1)
        apply (closedCell_subset_skeletonLT d i).trans
        exact skeletonLT_mono (by exact_mod_cast (Nat.succ_le_succ hd))
      by_cases hij : (⟨d, i⟩ : AllCells K) = ⟨m, j⟩
      · have ed : d = m := congrArg Sigma.fst hij
        subst d
        have ei : i = j := by simpa using hij
        subst i
        have hx : (S \ openCell m j) ∩ closedCell m j = cellFrontier m j := by
          ext x
          have hdis : Disjoint (cellFrontier m j) (openCell m j) :=
            (disjoint_skeletonLT_openCell le_rfl).mono_left (cellFrontier_subset_skeletonLT _ _)
          constructor
          · rintro ⟨⟨_, hxo⟩, hxc⟩
            rw [← cellFrontier_union_openCell_eq_closedCell] at hxc
            exact hxc.resolve_right hxo
          · intro hx
            have hc := cellFrontier_subset_closedCell m j hx
            exact ⟨⟨hiS hc, fun h => Set.disjoint_left.mp hdis hx h⟩, hc⟩
        rw [hx]
        exact isClosed_cellFrontier
      · have hdis := closedCell_disjoint_top_openCell hd i j hij
        have he : (S \ openCell m j) ∩ closedCell d i = closedCell d i :=
          inter_eq_right.2 (fun x hx => ⟨hiS hx, fun h => Set.disjoint_left.mp hdis hx h⟩)
        rw [he]
        exact isClosed_closedCell
  rw [← isClosed_compl_iff]
  have hc : IsClosed (Subtype.val ⁻¹' (S \ openCell m j) : Set (Skel K (m + 1))) :=
    hclosed.preimage continuous_subtype_val
  convert hc using 1
  ext x
  exact ⟨fun hn => ⟨x.property, hn⟩, fun h => h.2⟩

noncomputable def topCellMap {m : ℕ}
    (j : cell (Set.univ : Set K) m) (x : Cube m) : Skel K (m + 1) := by
  classical
  let y : Disk m := if h : x ∈ closedBall 0 1 then ⟨x, h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩
  exact ⟨map m j y.val, (closedCell_subset_skeletonLT m j) ⟨y.val, y.property, rfl⟩⟩

theorem topCellMap_on_disk {m : ℕ} (j : cell (Set.univ : Set K) m) (x : Cube m)
    (hx : x ∈ closedBall 0 1) : (topCellMap j x).val = map m j x := by
  classical
  simp [topCellMap, hx]

theorem topCellMap_continuousOn_disk {m : ℕ} (j : cell (Set.univ : Set K) m) :
    ContinuousOn (topCellMap j) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact ((continuousOn_iff_continuous_domRestrict.mp
    (RelCWComplex.continuousOn m j)).congr (fun x => (topCellMap_on_disk j _ x.property).symm))

theorem topCellMap_open_embedding {m : ℕ} (j : cell (Set.univ : Set K) m) :
    IsEmbedding ((OpenCube m).domRestrict (topCellMap j)) := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  have he : Subtype.val ∘ (OpenCube m).domRestrict (topCellMap j) =
      (OpenCube m).domRestrict (map m j) := by
    funext x
    exact topCellMap_on_disk j _ (ball_subset_closedBall x.property)
  rw [he]
  exact cell_open_embedding ⟨m, j⟩

noncomputable def topCellHomeomorph {m : ℕ} (j : cell (Set.univ : Set K) m) :
    OpenPartialHomeomorph (Cube m) (Skel K (m + 1)) where
  toPartialHomeomorph := {
    toPartialEquiv := embeddedPartialEquiv (OpenCube m) (topCellMap j) (topCellMap_open_embedding j)
    continuousOn_toFun := (topCellMap_continuousOn_disk j).mono ball_subset_closedBall
    continuousOn_invFun := embeddedPartialEquiv_continuousOn_symm
      (OpenCube m) (topCellMap j) (topCellMap_open_embedding j) }
  open_source := isOpen_ball
  open_target := by
    convert topCell_open j using 1
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, (topCellMap_on_disk j _ (ball_subset_closedBall x.property)).symm⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨⟨x, hx⟩, Subtype.ext ((topCellMap_on_disk j _ (ball_subset_closedBall hx)).trans he)⟩

theorem topCellHomeomorph_target {m : ℕ} (j : cell (Set.univ : Set K) m)
    (y : Skel K (m + 1)) : y ∈ (topCellHomeomorph j).target ↔ y.val ∈ openCell m j := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, (topCellMap_on_disk j _ (ball_subset_closedBall x.property)).symm⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨⟨x, hx⟩, Subtype.ext ((topCellMap_on_disk j _ (ball_subset_closedBall hx)).trans he)⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

end

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

universe u

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

variable {m : ℕ} (j : cell (Set.univ : Set K) m)

theorem topCellMap_boundary {v : Disk m} (hv : ‖v.val‖ = 1) :
    (topCellMap j v.val).val ∈ Skel K m := by
  rw [topCellMap_on_disk j _ v.property]
  exact cellFrontier_subset_skeletonLT m j ⟨v.val, mem_sphere.mpr (by
    rw [dist_zero_right]; exact hv), rfl⟩

theorem topCellMap_boundary_not_open {v : Disk m} (hv : ‖v.val‖ = 1) :
    topCellMap j v.val ∉ (topCellHomeomorph j).target := by
  intro ht
  exact (Set.disjoint_left.mp (disjoint_skeletonLT_openCell (C := (univ : Set K)) le_rfl))
    (topCellMap_boundary j hv) ((topCellHomeomorph_target j _).mp ht)

theorem disk_outside_open_norm {v : Disk m} (h : v.val ∉ OpenCube m) :
    ‖v.val‖ = 1 := by
  apply le_antisymm
  · simpa only [mem_closedBall, dist_zero_right] using v.property
  · exact le_of_not_gt (fun h' => h (mem_ball.mpr (by rw [dist_zero_right]; exact h')))

noncomputable def cellDiskChart : C(Disk m, Skel K (m + 1)) :=
  ⟨fun v => topCellMap j v.val,
    continuousOn_iff_continuous_domRestrict.mp (topCellMap_continuousOn_disk j)⟩

abbrev CellPuncture (p : Cube m) :=
  {x : Skel K (m + 1) | x ≠ topCellMap j p}

theorem cellDiskChart_puncture {p : Cube m} (hp : p ∈ OpenCube m) (v : Disk m)
    (hv : v.val ≠ p) : cellDiskChart j v ≠ topCellMap j p := by
  intro he
  by_cases hvo : v.val ∈ OpenCube m
  · apply hv
    exact congrArg Subtype.val <| (topCellMap_open_embedding j).injective
      (show (OpenCube m).domRestrict (topCellMap j) ⟨v.val, hvo⟩ =
        (OpenCube m).domRestrict (topCellMap j) ⟨p, hp⟩ from he)
  · have ht : topCellMap j p ∈ (topCellHomeomorph j).target :=
      (topCellHomeomorph j).map_source hp
    change topCellMap j v.val = topCellMap j p at he
    exact topCellMap_boundary_not_open j (disk_outside_open_norm hvo) (he.symm ▸ ht)

noncomputable def openCellCoord {p : Cube m} (y : CellPuncture j p)
    (hy : y.val ∈ (topCellHomeomorph j).target) : PuncturedDisk p :=
  ⟨⟨(topCellHomeomorph j).symm y.val,
      ball_subset_closedBall ((topCellHomeomorph j).map_target hy)⟩, by
    intro h
    apply y.property
    change (topCellHomeomorph j).symm y.val = p at h
    have he := (topCellHomeomorph j).right_inv hy
    rw [h] at he
    exact he.symm⟩

noncomputable def removeCellFun (p : Cube m) (hp : p ∈ OpenCube m)
    (q : I × CellPuncture j p) : Skel K (m + 1) := by
  classical
  exact if h : q.2.val ∈ (topCellHomeomorph j).target
    then cellDiskChart j (radialHomotopy p hp (q.1, openCellCoord j q.2 h))
    else q.2.val

theorem removeCellFun_chart {p : Cube m} (hp : p ∈ OpenCube m) (t : I)
    (v : PuncturedDisk p) :
    removeCellFun j p hp
        (t, ⟨cellDiskChart j v.val, cellDiskChart_puncture j hp v.val v.property⟩) =
      cellDiskChart j (radialHomotopy p hp (t, v)) := by
  classical
  by_cases hv : v.val.val ∈ OpenCube m
  · have ht : cellDiskChart j v.val ∈ (topCellHomeomorph j).target :=
      (topCellHomeomorph j).map_source hv
    unfold removeCellFun
    rw [dif_pos ht]
    congr 1
    have he : openCellCoord j
        ⟨cellDiskChart j v.val, cellDiskChart_puncture j hp v.val v.property⟩ ht = v := by
      apply Subtype.ext
      apply Subtype.ext
      exact (topCellHomeomorph j).left_inv hv
    rw [he]
  · have hnorm := disk_outside_open_norm hv
    have hn : cellDiskChart j v.val ∉ (topCellHomeomorph j).target :=
      topCellMap_boundary_not_open j hnorm
    unfold removeCellFun
    rw [dif_neg hn, radialHomotopy_fixes hp t v hnorm]

set_option maxHeartbeats 1200000 in
theorem removeCellFun_continuous (p : Cube m) (hp : p ∈ OpenCube m) :
    Continuous (removeCellFun j p hp) := by
  classical
  let S : Set (Skel K (m + 1)) := range (cellDiskChart j)
  let A : Set (I × CellPuncture j p) := {q | q.2.val ∈ S}
  let B : Set (I × CellPuncture j p) := {q | q.2.val ∉ (topCellHomeomorph j).target}
  have hA : IsClosed A :=
    (isCompact_range (cellDiskChart j).continuous).isClosed.preimage
      (continuous_subtype_val.comp continuous_snd)
  have hB : IsClosed B :=
    (topCellHomeomorph j).open_target.isClosed_compl.preimage
      (continuous_subtype_val.comp continuous_snd)
  have hcov : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro q
    by_cases he : q.2.val ∈ (topCellHomeomorph j).target
    · left
      exact ⟨(openCellCoord j q.2 he).val, (topCellHomeomorph j).right_inv he⟩
    · exact Or.inr he
  have hcB : ContinuousOn (removeCellFun j p hp) B :=
    (continuous_subtype_val.comp continuous_snd).continuousOn.congr
      (fun q hq => dif_neg hq)
  have hcA : ContinuousOn (removeCellFun j p hp) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let q (v : Disk m) : S := ⟨cellDiskChart j v, ⟨v, rfl⟩⟩
    have hq : Continuous q := (cellDiskChart j).continuous.subtype_mk _
    have hq' : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq (by
      rintro ⟨_, v, rfl⟩
      exact ⟨v, rfl⟩)
    let U : Set S := {y | y.val ≠ topCellMap j p}
    have hU : IsOpen U := isOpen_compl_singleton.preimage continuous_subtype_val
    let Q : I × U → Skel K (m + 1) := fun z =>
      removeCellFun j p hp (z.1, ⟨z.2.val.val, z.2.property⟩)
    have hQ : Continuous Q := by
      apply (hq'.restrictPreimage_isOpen hU).continuous_lift_prod_right
      let v (w : q ⁻¹' U) : PuncturedDisk p :=
        ⟨w.val, by
          intro he
          apply w.property
          change cellDiskChart j w.val = topCellMap j p
          change topCellMap j w.val.val = topCellMap j p
          rw [he]⟩
      have hv : Continuous v := continuous_subtype_val.subtype_mk _
      have hcomp : Continuous (fun z : I × (q ⁻¹' U) =>
        cellDiskChart j (radialHomotopy p hp (z.1, v z.2))) :=
        (cellDiskChart j).continuous.comp <|
          (radialHomotopy p hp).continuous.comp (continuous_fst.prodMk (hv.comp continuous_snd))
      convert hcomp using 1
      funext z
      exact removeCellFun_chart j hp z.1 (v z.2)
    let L (a : A) : I × U :=
      (a.val.1, ⟨⟨a.val.2.val, a.property⟩, a.val.2.property⟩)
    have hL : Continuous L :=
      (continuous_fst.comp continuous_subtype_val).prodMk <|
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
    exact hQ.comp hL
  exact continuousOn_univ.mp (hcov ▸ hcA.union_of_isClosed hcB hA hB)

theorem removeCellFun_zero {p : Cube m} (hp : p ∈ OpenCube m) (y : CellPuncture j p) :
    removeCellFun j p hp (0, y) = y.val := by
  classical
  unfold removeCellFun
  split_ifs with h
  · rw [radialHomotopy_zero]
    exact (topCellHomeomorph j).right_inv h
  · rfl

theorem removeCellFun_one {p : Cube m} (hp : p ∈ OpenCube m) (y : CellPuncture j p) :
    removeCellFun j p hp (1, y) ∉ (topCellHomeomorph j).target := by
  classical
  unfold removeCellFun
  split_ifs with h
  · exact topCellMap_boundary_not_open j (radialHomotopy_one hp _)
  · exact h

theorem removeCellFun_fixed {p : Cube m} (hp : p ∈ OpenCube m) (t : I) (y : CellPuncture j p)
    (hy : y.val ∉ (topCellHomeomorph j).target) :
    removeCellFun j p hp (t, y) = y.val :=
  dif_neg hy

theorem removeCellFun_support {p : Cube m} (hp : p ∈ OpenCube m) (t : I) (y : CellPuncture j p) :
    removeCellFun j p hp (t, y) = y.val ∨
      (removeCellFun j p hp (t, y)).val ∈ closedCell m j := by
  classical
  unfold removeCellFun
  split_ifs with h
  · let r := radialHomotopy p hp (t, openCellCoord j y h)
    right
    change (topCellMap j r.val).val ∈ closedCell m j
    rw [topCellMap_on_disk j _ r.property]
    exact ⟨r.val, r.property, rfl⟩
  · exact Or.inl rfl

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

end

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

universe u

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

theorem removeCellFun_one_lower {m : ℕ} (j : cell (Set.univ : Set K) m)
    {p : Cube m} (hp : p ∈ OpenCube m) (y : CellPuncture j p)
    (hy : y.val ∈ (topCellHomeomorph j).target) :
    (removeCellFun j p hp (1, y)).val ∈ Skel K m := by
  classical
  unfold removeCellFun
  rw [dif_pos hy]
  exact topCellMap_boundary j (radialHomotopy_one hp _)

theorem eliminate_one_cell {m n : ℕ} (hnm : n < m)
    (j : cell (Set.univ : Set K) m) (f : C(Disk n, Skel K (m + 1))) :
    ∃ g : C(Disk n, Skel K (m + 1)),
      (f.HomotopicRel g {x | (f x).val ∉ openCell m j}) ∧
      (∀ x, (g x).val ∉ openCell m j) ∧
      (∀ x, (f x).val ∈ openCell m j → (g x).val ∈ Skel K m) := by
  let e := topCellHomeomorph j
  obtain ⟨g₀, H, p, hp₀, hav, hfix, hsupp⟩ := perturb_in_open_cell hnm e rfl f
  have hp : p ∈ OpenCube m := ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1) hp₀
  let A : Set (Disk n) := {x | (f x).val ∉ openCell m j}
  have H₁ : f.HomotopyRel g₀ A :=
    ⟨H, fun t x hx => hfix t x (fun he => hx ((topCellHomeomorph_target j _).mp he))⟩
  let inP : C(Disk n, CellPuncture j p) :=
    ⟨fun x => ⟨g₀ x, fun he => hav ⟨x, he⟩⟩, g₀.continuous.subtype_mk _⟩
  let T : C(I × Disk n, Skel K (m + 1)) :=
    ⟨fun q => removeCellFun j p hp (q.1, inP q.2),
      (removeCellFun_continuous j p hp).comp
        (continuous_fst.prodMk (inP.continuous.comp continuous_snd))⟩
  let G : C(Disk n, Skel K (m + 1)) :=
    ⟨fun x => T (1, x), T.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have H₂ : g₀.HomotopyRel G A := by
    refine ⟨⟨T, fun x => removeCellFun_zero j hp (inP x), fun _ => rfl⟩, ?_⟩
    intro t x hx
    apply removeCellFun_fixed
    change g₀ x ∉ e.target
    rw [← H₁.fst_eq_snd hx]
    exact fun he => hx ((topCellHomeomorph_target j _).mp he)
  refine ⟨G, ⟨H₁.trans H₂⟩, ?_, ?_⟩
  · intro x hx
    apply removeCellFun_one j hp (inP x)
    exact (topCellHomeomorph_target j _).mpr hx
  · intro x hx
    apply removeCellFun_one_lower
    change g₀ x ∈ e.target
    rcases hsupp 1 x with he | he
    · rw [H.apply_one] at he
      rw [he]
      exact (topCellHomeomorph_target j _).mpr hx
    · rwa [H.apply_one] at he

set_option maxHeartbeats 1000000 in
theorem eliminate_top_cells {m n : ℕ} (hnm : n < m)
    (f : C(Disk n, Skel K (m + 1)))
    (hwall : ∀ x : DiskWall n, (f x.val).val ∈ Skel K m) :
    ∃ g : C(Disk n, Skel K (m + 1)),
      f.HomotopicRel g {x | ‖x.val‖ = 1} ∧
      ∀ x, (g x).val ∈ Skel K m := by
  classical
  let S : Set K := range (fun x : Disk n => (f x).val)
  have hS : IsCompact S := isCompact_range (continuous_subtype_val.comp f.continuous)
  let i (j : cell (Set.univ : Set K) m) : AllCells K := ⟨m, j⟩
  have hi : Function.Injective i := by
    intro a b h
    exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq
  let cells : Finset (cell (Set.univ : Set K) m) :=
    ((compact_meets_finite_cells hS).preimage (Set.injOn_of_injective hi)).toFinset
  have hmem : ∀ j x, (f x).val ∈ openCell m j → j ∈ cells := by
    intro j x hx
    apply (Set.Finite.mem_toFinset _).2
    exact ⟨(f x).val, ⟨x, rfl⟩, hx⟩
  clear_value cells
  clear hS S
  induction cells using Finset.induction_on generalizing f with
  | empty =>
      refine ⟨f, ⟨ContinuousMap.HomotopyRel.refl _ _⟩, ?_⟩
      intro x
      have hx := (f x).property
      rcases RelCWComplex.mem_skeletonLT_iff.mp hx with he | ⟨d, hd, j, h⟩
      · exact he.elim
      have hd' : d < m + 1 := by exact_mod_cast hd
      have hlt : d < m := by
        by_contra! hn
        have : d = m := by omega
        subst d
        exact Finset.notMem_empty j (hmem j x h)
      exact RelCWComplex.mem_skeletonLT_iff.mpr (.inr ⟨d, by exact_mod_cast hlt, j, h⟩)
  | @insert j F hj ih =>
      obtain ⟨g, ⟨H⟩, havoid, hlow⟩ := eliminate_one_cell hnm j f
      have hout (x : DiskWall n) : (f x.val).val ∉ openCell m j :=
        fun hx => (Set.disjoint_left.mp
          (disjoint_skeletonLT_openCell (C := (univ : Set K)) le_rfl)) (hwall x) hx
      have hwall' (x : DiskWall n) : (g x.val).val ∈ Skel K m := by
        rw [← H.fst_eq_snd (hout x)]
        exact hwall x
      have hmem' : ∀ k x, (g x).val ∈ openCell m k → k ∈ F := by
        intro k x hx
        have hkj : k ≠ j := by
          intro he
          subst k
          exact havoid x hx
        by_cases hfx : (f x).val ∈ openCell m j
        · exact ((Set.disjoint_left.mp
            (disjoint_skeletonLT_openCell (C := (univ : Set K)) le_rfl)) (hlow x hfx) hx).elim
        · have hfxk : (f x).val ∈ openCell m k := by
            rwa [H.fst_eq_snd hfx]
          exact (Finset.mem_insert.mp (hmem k x hfxk)).resolve_left hkj
      obtain ⟨g', ⟨H'⟩, hG⟩ := ih g hwall' hmem'
      let H₀ : f.HomotopyRel g {x | ‖x.val‖ = 1} :=
        ⟨H.toHomotopy, fun t x hx => H.eq_fst t (hout ⟨x, hx⟩)⟩
      exact ⟨g', ⟨H₀.trans H'⟩, hG⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

end

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

universe u

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

theorem skel_mono {a b : ℕ} (h : a ≤ b) :
    (Skel K a : Set K) ⊆ Skel K b :=
  skeletonLT_mono (by exact_mod_cast h)

theorem exists_full_skel (h : RelCWComplex.FiniteDimensional (Set.univ : Set K) (D := ∅)) :
    ∃ N, ∀ x : K, x ∈ Skel K N := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h.eventually_isEmpty_cell
  refine ⟨N, fun x => ?_⟩
  have hx : x ∈ ⋃ n : ℕ, (Skel K n : Set K) := by
    rw [iUnion_skeletonLT_eq_complex]
    exact mem_univ x
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  rcases RelCWComplex.mem_skeletonLT_iff.mp hn with he | ⟨k, _, j, hj⟩
  · exact he.elim
  have hk : k < N := lt_of_not_ge fun hge => (hN k hge).false j
  exact RelCWComplex.mem_skeletonLT_iff.mpr (.inr ⟨k, by exact_mod_cast hk, j, hj⟩)

theorem disk_approximation_bounded {n : ℕ} (N : ℕ) (f : C(Disk n, K))
    (hf : ∀ x, f x ∈ Skel K N)
    (hwall : ∀ x : DiskWall n, f x.val ∈ Skel K (n + 1)) :
    ∃ g : C(Disk n, K), f.HomotopicRel g {x | ‖x.val‖ = 1} ∧
      ∀ x, g x ∈ Skel K (n + 1) := by
  induction N generalizing f with
  | zero =>
    exact ⟨f, ⟨ContinuousMap.HomotopyRel.refl _ _⟩, fun x => skel_mono (Nat.zero_le _) (hf x)⟩
  | succ m ih =>
    by_cases h : m ≤ n
    · exact ⟨f, ⟨ContinuousMap.HomotopyRel.refl _ _⟩,
        fun x => skel_mono (Nat.succ_le_succ h) (hf x)⟩
    · have hnm : n < m := Nat.lt_of_not_ge h
      let F : C(Disk n, Skel K (m + 1)) :=
        ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩
      obtain ⟨G, ⟨HG⟩, hG⟩ := eliminate_top_cells hnm F
        (fun x => skel_mono hnm (hwall x))
      let val : C(Skel K (m + 1), K) := ⟨Subtype.val, continuous_subtype_val⟩
      let g : C(Disk n, K) := val.comp G
      let H : f.HomotopyRel g {x | ‖x.val‖ = 1} :=
        ⟨⟨val.comp HG.toHomotopy.toContinuousMap,
          fun x => congrArg Subtype.val (HG.toHomotopy.apply_zero x),
          fun x => congrArg Subtype.val (HG.toHomotopy.apply_one x)⟩,
          fun t x hx => congrArg Subtype.val (HG.eq_fst t hx)⟩
      have hgw (x : DiskWall n) : g x.val ∈ Skel K (n + 1) := by
        rw [← H.fst_eq_snd x.property]
        exact hwall x
      obtain ⟨g', ⟨H'⟩, hg'⟩ := ih g hG hgw
      exact ⟨g', ⟨H.trans H'⟩, hg'⟩

theorem disk_approximation
    (h : RelCWComplex.FiniteDimensional (Set.univ : Set K) (D := ∅))
    {n : ℕ} (f : C(Disk n, K))
    (hwall : ∀ x : DiskWall n, f x.val ∈ Skel K (n + 1)) :
    ∃ g : C(Disk n, K), f.HomotopicRel g {x | ‖x.val‖ = 1} ∧
      ∀ x, g x ∈ Skel K (n + 1) := by
  obtain ⟨N, hN⟩ := exists_full_skel h
  exact disk_approximation_bounded N f (fun x => hN (f x)) hwall

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

end
section

open Set Metric Topology unitInterval
open scoped ContinuousMap

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

def bottomWall (d : ℕ) : Set (I × Disk d) :=
  {p | p.1 = 0 ∨ ‖p.2.val‖ = 1}

noncomputable def boxDenom {d : ℕ} (p : I × Disk d) : ℝ :=
  max ‖p.2.val‖ (1 - (p.1 : ℝ) / 2)

theorem boxDenom_pos {d : ℕ} (p : I × Disk d) : 0 < boxDenom p :=
  lt_of_lt_of_le (by linarith [p.1.property.2]) (le_max_right _ _)

theorem disk_norm {d : ℕ} (v : Disk d) : ‖v.val‖ ≤ 1 := by
  have h := mem_closedBall.mp v.property
  simpa only [dist_zero_right] using h

theorem boxDenom_le_one {d : ℕ} (p : I × Disk d) : boxDenom p ≤ 1 :=
  max_le (disk_norm p.2) (by linarith [p.1.property.1])

theorem continuous_boxDenom (d : ℕ) : Continuous (boxDenom (d := d)) := by
  unfold boxDenom
  have h := continuous_subtype_val.comp (continuous_fst :
    Continuous (Prod.fst : I × Disk d → I))
  exact ((continuous_subtype_val.comp continuous_snd).norm).max
    (continuous_const.sub (h.div_const 2))

noncomputable def boxRetractTime {d : ℕ} (p : I × Disk d) : I :=
  ⟨2 + ((p.1 : ℝ) - 2) / boxDenom p, by
    have hp := boxDenom_pos p
    have h₀ : -2 ≤ ((p.1 : ℝ) - 2) / boxDenom p := by
      apply (le_div_iff₀ hp).2
      have h := le_max_right ‖p.2.val‖ (1 - (p.1 : ℝ) / 2)
      change 1 - (p.1 : ℝ) / 2 ≤ boxDenom p at h
      linarith
    have h₁ : ((p.1 : ℝ) - 2) / boxDenom p ≤ -1 := by
      apply (div_le_iff₀ hp).2
      linarith [boxDenom_le_one p, p.1.property.2]
    exact ⟨by linarith, by linarith⟩⟩

noncomputable def boxRetractPosition {d : ℕ} (p : I × Disk d) : Disk d :=
  ⟨(boxDenom p)⁻¹ • p.2.val, by
    apply mem_closedBall.mpr
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (boxDenom_pos p)),
      ← div_eq_inv_mul]
    exact (div_le_one (boxDenom_pos p)).2 (le_max_left _ _)⟩

theorem continuous_boxRetractTime (d : ℕ) : Continuous (boxRetractTime (d := d)) := by
  apply Continuous.subtype_mk
  have h : Continuous (fun p : I × Disk d => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact continuous_const.add ((h.sub continuous_const).div (continuous_boxDenom _)
    (fun p => ne_of_gt (boxDenom_pos p)))

theorem continuous_boxRetractPosition (d : ℕ) : Continuous (boxRetractPosition (d := d)) := by
  apply Continuous.subtype_mk
  exact ((continuous_boxDenom _).inv₀ (fun p => ne_of_gt (boxDenom_pos p))).smul
    (continuous_subtype_val.comp continuous_snd)

theorem box_retraction_mem {d : ℕ} (p : I × Disk d) :
    (boxRetractTime p, boxRetractPosition p) ∈ bottomWall d := by
  by_cases h : ‖p.2.val‖ ≤ 1 - (p.1 : ℝ) / 2
  · left
    apply Subtype.ext
    change 2 + ((p.1 : ℝ) - 2) / boxDenom p = 0
    rw [boxDenom, max_eq_right h]
    have hpos : (0 : ℝ) < 1 - (p.1 : ℝ) / 2 := by linarith [p.1.property.2]
    rw [show (p.1 : ℝ) - 2 = -2 * (1 - (p.1 : ℝ) / 2) by ring,
      mul_div_cancel_right₀ _ (ne_of_gt hpos)]
    norm_num
  · right
    change ‖(boxDenom p)⁻¹ • p.2.val‖ = 1
    have hp : 0 < ‖p.2.val‖ := by linarith [p.1.property.2]
    rw [boxDenom, max_eq_left (le_of_not_ge h), norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ (ne_of_gt hp)]

noncomputable def boxRetraction (d : ℕ) : C(I × Disk d, bottomWall d) :=
  ⟨fun p => ⟨(boxRetractTime p, boxRetractPosition p), box_retraction_mem p⟩,
    ((continuous_boxRetractTime d).prodMk (continuous_boxRetractPosition d)).subtype_mk _⟩

theorem boxRetraction_fixes {d : ℕ} (p : bottomWall d) : boxRetraction d p.val = p := by
  have h : boxDenom p.val = 1 := by
    have hp : p.val.1 = 0 ∨ ‖p.val.2.val‖ = 1 := p.property
    obtain hp | hp := hp
    · change max ‖p.val.2.val‖ (1 - (p.val.1 : ℝ) / 2) = 1
      rw [hp]
      simpa using max_eq_right (disk_norm p.val.2)
    · unfold boxDenom
      rw [hp]
      exact max_eq_left (by linarith [p.val.1.property.1])
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change 2 + ((p.val.1 : ℝ) - 2) / boxDenom p.val = (p.val.1 : ℝ)
    rw [h]
    ring
  · apply Subtype.ext
    change (boxDenom p.val)⁻¹ • p.val.2.val = p.val.2.val
    rw [h, inv_one, one_smul]

variable {Y : Type*} [TopologicalSpace Y] {d : ℕ}

noncomputable def glueBottomWall (f : C(Disk d, Y)) (H : C(I × DiskWall d, Y))
    (h₀ : ∀ x, H (0, x) = f x.val) : C(bottomWall d, Y) := by
  classical
  let G (p : bottomWall d) : Y :=
    if h : p.val.1 = 0 then f p.val.2
    else H (p.val.1, ⟨p.val.2, p.property.resolve_left h⟩)
  refine ⟨G, ?_⟩
  let S₀ : Set (bottomWall d) := {p | p.val.1 = 0}
  let S₁ : Set (bottomWall d) := {p | ‖p.val.2.val‖ = 1}
  have hS₀ : IsClosed S₀ := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hS₁ : IsClosed S₁ := isClosed_eq (show Continuous (fun p : bottomWall d =>
    ‖p.val.2.val‖) from
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm)
    continuous_const
  have hs : S₀ ∪ S₁ = univ := eq_univ_of_forall fun p => p.property
  have hG₀ : ContinuousOn G S₀ :=
    (f.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
      (fun p hp => dif_pos hp)
  have hG₁ : ContinuousOn G S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    let lift (p : S₁) : I × DiskWall d := (p.val.val.1, ⟨p.val.val.2, p.property⟩)
    have hl : Continuous lift := by
      apply Continuous.prodMk
      · exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
      · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    convert (H.continuous.comp hl) using 1
    funext p
    change G p.val = H (lift p)
    by_cases he : p.val.val.1 = 0
    · change (if h : p.val.val.1 = 0 then f p.val.val.2
        else H (p.val.val.1, ⟨p.val.val.2, p.val.property.resolve_left h⟩)) = H (lift p)
      rw [dif_pos he]
      change f p.val.val.2 = H (p.val.val.1, ⟨p.val.val.2, p.property⟩)
      rw [he, h₀]
    · exact dif_neg he
  exact continuousOn_univ.mp (hs ▸ hG₀.union_of_isClosed hG₁ hS₀ hS₁)

noncomputable def extendDiskHomotopy (f : C(Disk d, Y)) (H : C(I × DiskWall d, Y))
    (h₀ : ∀ x, H (0, x) = f x.val) : C(I × Disk d, Y) :=
  (glueBottomWall f H h₀).comp (boxRetraction d)

theorem extendDiskHomotopy_zero (f : C(Disk d, Y)) (H : C(I × DiskWall d, Y))
    (h₀ : ∀ x, H (0, x) = f x.val) (x : Disk d) :
    extendDiskHomotopy f H h₀ (0, x) = f x := by
  have he := boxRetraction_fixes (⟨(0, x), Or.inl rfl⟩ : bottomWall d)
  change glueBottomWall f H h₀ (boxRetraction d (0, x)) = _
  rw [he]
  exact dif_pos rfl

theorem extendDiskHomotopy_wall (f : C(Disk d, Y)) (H : C(I × DiskWall d, Y))
    (h₀ : ∀ x, H (0, x) = f x.val) (t : I) (x : DiskWall d) :
    extendDiskHomotopy f H h₀ (t, x.val) = H (t, x) := by
  have he := boxRetraction_fixes (⟨(t, x.val), Or.inr x.property⟩ : bottomWall d)
  change glueBottomWall f H h₀ (boxRetraction d (t, x.val)) = _
  rw [he]
  by_cases ht : t = 0
  · subst t
    exact (dif_pos rfl).trans (h₀ x).symm
  · exact dif_neg ht

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx

end

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2
open scoped BigOperators ContinuousMap
open Topology

variable {n : ℕ}

lemma canonical_normal (a : Fin n) (v : Fin n → ℝ)
    (hv : dotProduct v v = 1) (hne : v ≠ Pi.single a 1) :
    let d : Fin n → ℝ := Pi.single a 1 - v
    let x : Fin n → ℝ := fun j => d j / Real.sqrt (dotProduct d d)
    dotProduct x x = 1 ∧ 0 < x a ∧
      (∀ j, v j = (Pi.single a (1 : ℝ) : Fin n → ℝ) j - 2 * x j * x a) ∧
      ∀ j, j ≠ a → v j = 0 → x j = 0 := by
  dsimp only
  let e : Fin n → ℝ := Pi.single a 1
  let d := e - v
  have hdd : dotProduct d d = 2 * (1 - v a) := by
    simp [d, e, sub_dotProduct, dotProduct_sub, hv]
    ring
  have hp : 0 < dotProduct d d := by
    apply lt_of_le_of_ne
    · exact Finset.sum_nonneg fun j _ => mul_self_nonneg (d j)
    · intro h0
      have hdz := dotProduct_self_eq_zero.1 h0.symm
      exact hne (sub_eq_zero.1 hdz).symm
  let s := Real.sqrt (dotProduct d d)
  have hsp : 0 < s := Real.sqrt_pos.2 hp
  have hss : s * s = 2 * (1 - v a) := by
    rw [Real.mul_self_sqrt hp.le, hdd]
  let x : Fin n → ℝ := fun j => d j / s
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (∑ j, d j / s * (d j / s)) = 1
    simp_rw [div_mul_div_comm, ← Finset.sum_div]
    change dotProduct d d / (s * s) = 1
    rw [hss, ← hdd]
    exact div_self hp.ne'
  · change 0 < (e a - v a) / s
    apply div_pos _ hsp
    simp [e]
    linarith
  · intro j
    change v j = e j - 2 * ((e j - v j) / s) * ((e a - v a) / s)
    simp only [e, Pi.single_eq_same]
    field_simp [hsp.ne']
    rw [pow_two, hss]
    ring
  · intro j hj hvj
    change (e j - v j) / s = 0
    simp [e, Pi.single_eq_of_ne hj, hvj]

lemma normal_unique (a : Fin n) (x y v : Fin n → ℝ)
    (hx : 0 < x a) (hy : 0 < y a)
    (hxv : ∀ j, v j = (Pi.single a (1 : ℝ) : Fin n → ℝ) j - 2 * x j * x a)
    (hyv : ∀ j, v j = (Pi.single a (1 : ℝ) : Fin n → ℝ) j - 2 * y j * y a) :
    x = y := by
  have hprod (j : Fin n) : x j * x a = y j * y a := by
    linarith only [hxv j, hyv j]
  have hdiag : x a = y a := by
    rcases mul_self_eq_mul_self_iff.1 (hprod a) with h | h
    · exact h
    · linarith
  funext j
  exact mul_right_cancel₀ hx.ne' (by simpa only [← hdiag] using hprod j)

lemma householder_orth {x : Fin n → ℝ} (hx : ∑ i, x i * x i = 1) :
    (1 - (2 : ℝ) • Matrix.vecMulVec x x).transpose = 1 - (2 : ℝ) • Matrix.vecMulVec x x ∧
    (1 - (2 : ℝ) • Matrix.vecMulVec x x) * (1 - (2 : ℝ) • Matrix.vecMulVec x x) = 1 := by
  have hx' : dotProduct x x = 1 := hx
  have hsq : Matrix.vecMulVec x x * Matrix.vecMulVec x x = Matrix.vecMulVec x x := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hx', one_smul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
    congr 2
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hsq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    ring

lemma factor_entry (x : Fin n → ℝ) (a j : Fin n) :
    ((1 - (2 : ℝ) • Matrix.vecMulVec x x).mulVec (Pi.single a 1)) j =
      (Pi.single a (1 : ℝ) : Fin n → ℝ) j - 2 * x j * x a := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, dotProduct_single_one]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

abbrev U (n : ℕ) := {x : Fin n → ℝ // dotProduct x x = 1}

lemma reflection_unit (a : Fin n) (x : U n) :
    let T := 1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val
    let y := T.mulVec (Pi.single a 1)
    dotProduct y y = 1 := by
  obtain ⟨ht, hs⟩ := householder_orth x.property
  dsimp only
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, Matrix.mulVec_mulVec,
    hs, Matrix.one_mulVec, dotProduct_single_one, Pi.single_eq_same]

noncomputable def reflectionColumn (a : Fin n) : U n → U n := fun x =>
  ⟨(1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec (Pi.single a 1),
    reflection_unit a x⟩

lemma reflectionColumn_continuous (a : Fin n) : Continuous (reflectionColumn a) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  simp_rw [factor_entry]
  exact continuous_const.sub
    ((continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)).mul
      ((continuous_apply a).comp continuous_subtype_val))

noncomputable def columnHemisphereHomeomorph (a : Fin n) :
    {x : U n // 0 < x.val a} ≃ₜ {y : U n // y.val ≠ Pi.single a 1} := by
  let B := {y : U n // y.val ≠ Pi.single a 1}
  let e : Fin n → ℝ := Pi.single a 1
  let d : B → Fin n → ℝ := fun y => e - y.val.val
  let c : B → ℝ := fun y => Real.sqrt (dotProduct (d y) (d y))
  let N : B → Fin n → ℝ := fun y j => d y j / c y
  have hN (y : B) : dotProduct (N y) (N y) = 1 ∧ 0 < N y a ∧
      ∀ j, y.val.val j = e j - 2 * N y j * N y a := by
    have h := canonical_normal a y.val.val y.val.property y.property
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hc (y : B) : c y ≠ 0 := by
    intro h
    have hn := (hN y).2.1
    change 0 < d y a / c y at hn
    simp [h] at hn
  have hne (x : {x : U n // 0 < x.val a}) : (reflectionColumn a x.val).val ≠ e := by
    intro he
    have h := congrFun he a
    change ((1 - (2 : ℝ) • Matrix.vecMulVec x.val.val x.val.val).mulVec (Pi.single a 1)) a =
      e a at h
    rw [factor_entry] at h
    change e a - 2 * x.val.val a * x.val.val a = e a at h
    nlinarith [sq_pos_of_pos x.property]
  let f : {x : U n // 0 < x.val a} → B := fun x => ⟨reflectionColumn a x.val, hne x⟩
  let g : B → {x : U n // 0 < x.val a} := fun y => ⟨⟨N y, (hN y).1⟩, (hN y).2.1⟩
  have hd : Continuous d := continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val)
  have hcc : Continuous c :=
    Real.continuous_sqrt.comp <| continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp hd).mul ((continuous_apply j).comp hd)
  refine
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ((reflectionColumn_continuous a).comp
        continuous_subtype_val).subtype_mk hne
      continuous_invFun := ?_ }
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    exact normal_unique a (N (f x)) x.val.val (f x).val.val (hN (f x)).2.1
      x.property (hN (f x)).2.2 (factor_entry x.val.val a)
  · intro y
    apply Subtype.ext
    apply Subtype.ext
    funext j
    exact (factor_entry (N y) a j).trans ((hN y).2.2 j).symm
  · have hNc : Continuous N := continuous_pi fun j =>
      ((continuous_apply j).comp hd).div hcc hc
    exact (hNc.subtype_mk fun y => (hN y).1).subtype_mk fun y => (hN y).2.1

lemma isCompact_unitSphere : IsCompact {u : Fin n → ℝ | ∑ i, u i * u i = 1} := by
  have hclosed : IsClosed {u : Fin n → ℝ | ∑ i, u i * u i = 1} :=
    isClosed_eq
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
      continuous_const
  refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hclosed fun u hu => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : u i * u i ≤ ∑ j : Fin n, u j * u j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  rw [hu] at hi
  rw [Real.norm_eq_abs]
  have hsq : |u i| ^ 2 ≤ 1 := by
    rw [sq_abs, sq]
    exact hi
  nlinarith [abs_nonneg (u i)]

lemma reflectionColumn_eq_basis {a : Fin n} (x : U n) :
    (reflectionColumn a x).val = Pi.single a 1 ↔ x.val a = 0 := by
  constructor
  · intro h
    have he := congrFun h a
    dsimp only [reflectionColumn] at he
    rw [factor_entry, Pi.single_eq_same] at he
    nlinarith
  · intro h
    funext j
    dsimp only [reflectionColumn]
    rw [factor_entry, h, mul_zero, sub_zero]

lemma closedHemisphereQuotient (hn : 2 ≤ n) (a : Fin n) :
    let B := {x : U n // 0 ≤ x.val a}
    let f : B → U n := fun x => reflectionColumn a x.val
    IsQuotientMap f ∧ ∀ x y : B,
      f x = f y ↔ x = y ∨ x.val.val a = 0 ∧ y.val.val a = 0 := by
  let B := {x : U n // 0 ≤ x.val a}
  let f : B → U n := fun x => reflectionColumn a x.val
  have hc : Continuous f := (reflectionColumn_continuous a).comp continuous_subtype_val
  let : CompactSpace (U n) := isCompact_iff_compactSpace.1 isCompact_unitSphere
  have hs : IsClosed {x : U n | 0 ≤ x.val a} :=
    isClosed_le continuous_const ((continuous_apply a).comp continuous_subtype_val)
  let : CompactSpace B := isCompact_iff_compactSpace.1 hs.isCompact
  refine ⟨IsQuotientMap.of_surjective_continuous ?_ hc, ?_⟩
  · intro y
    by_cases he : y.val = Pi.single a 1
    · let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
      obtain ⟨b, hb⟩ := exists_ne a
      let x : U n := ⟨Pi.single b 1, by rw [dotProduct_single_one, Pi.single_eq_same]⟩
      have hx : x.val a = 0 := Pi.single_eq_of_ne (Ne.symm hb) _
      refine ⟨⟨x, hx.ge⟩, Subtype.ext ?_⟩
      exact ((reflectionColumn_eq_basis x).2 hx).trans he.symm
    · let y' : {y : U n // y.val ≠ Pi.single a 1} := ⟨y, he⟩
      let E := columnHemisphereHomeomorph a
      let x := E.symm y'
      refine ⟨⟨x.val, x.property.le⟩, ?_⟩
      exact congrArg Subtype.val (E.apply_symm_apply y')
  · intro x y
    constructor
    · intro h
      by_cases hx : x.val.val a = 0
      · right
        have hxb := (reflectionColumn_eq_basis x.val).2 hx
        rw [show (reflectionColumn a x.val).val = (reflectionColumn a y.val).val
          from congrArg Subtype.val h] at hxb
        exact ⟨hx, (reflectionColumn_eq_basis y.val).1 hxb⟩
      · left
        have hy : y.val.val a ≠ 0 := by
          intro he
          have hyb := (reflectionColumn_eq_basis y.val).2 he
          rw [← show (reflectionColumn a x.val).val = (reflectionColumn a y.val).val
            from congrArg Subtype.val h] at hyb
          exact hx ((reflectionColumn_eq_basis x.val).1 hyb)
        have hxp : 0 < x.val.val a := lt_of_le_of_ne x.property (Ne.symm hx)
        have hyp : 0 < y.val.val a := lt_of_le_of_ne y.property (Ne.symm hy)
        apply Subtype.ext
        apply Subtype.ext
        exact normal_unique a x.val.val y.val.val (reflectionColumn a x.val).val
          hxp hyp (factor_entry x.val.val a)
          (fun j => (congrFun (congrArg Subtype.val h) j).trans (factor_entry y.val.val a j))
    · rintro (rfl | ⟨hx, hy⟩)
      · rfl
      · apply Subtype.ext
        exact ((reflectionColumn_eq_basis x.val).2 hx).trans
          ((reflectionColumn_eq_basis y.val).2 hy).symm

abbrev Ball2 (n : ℕ) := {x : Fin n → ℝ // dotProduct x x ≤ 1}

noncomputable def hemisphereBallHomeomorph (m : ℕ) :
    Ball2 m ≃ₜ {x : U (m + 1) // 0 ≤ x.val 0} := by
  let B := Ball2 m
  let H := {x : U (m + 1) // 0 ≤ x.val 0}
  let p : B → ℝ := fun x => Real.sqrt (1 - dotProduct x.val x.val)
  let f : B → Fin (m + 1) → ℝ := fun x => Fin.cons (p x) x.val
  have hFn (x : B) : dotProduct (f x) (f x) = 1 := by
    unfold dotProduct
    rw [Fin.sum_univ_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ, p]
    rw [Real.mul_self_sqrt (sub_nonneg.mpr x.property)]
    change 1 - dotProduct x.val x.val + dotProduct x.val x.val = 1
    ring
  have hFpos (x : B) : 0 ≤ f x 0 := Real.sqrt_nonneg _
  let tail : H → Fin m → ℝ := fun x i => x.val.val i.succ
  have hn (x : H) : x.val.val 0 * x.val.val 0 + dotProduct (tail x) (tail x) = 1 := by
    simpa only [dotProduct, Fin.sum_univ_succ, tail] using x.val.property
  have hg (x : H) : dotProduct (tail x) (tail x) ≤ 1 := by
    linarith [hn x, mul_self_nonneg (x.val.val 0)]
  have hPc : Continuous p := by
    apply Real.continuous_sqrt.comp
    exact continuous_const.sub (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul
        ((continuous_apply i).comp continuous_subtype_val))
  have hFc : Continuous f := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [f, Fin.cons_zero] using hPc
    · simp only [f, Fin.cons_succ]
      exact (continuous_apply j).comp continuous_subtype_val
  have ht : Continuous tail := continuous_pi fun i =>
    (continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_subtype_val)
  refine
    { toFun := fun x => ⟨⟨f x, hFn x⟩, hFpos x⟩
      invFun := fun x => ⟨tail x, hg x⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := (hFc.subtype_mk hFn).subtype_mk hFpos
      continuous_invFun := ht.subtype_mk hg }
  · intro x
    apply Subtype.ext
    funext i
    change f x i.succ = x.val i
    simp [f]
  · intro x
    have h0 : p ⟨tail x, hg x⟩ = x.val.val 0 := by
      dsimp only [p]
      rw [show 1 - dotProduct (tail x) (tail x) = x.val.val 0 * x.val.val 0 by linarith [hn x]]
      exact Real.sqrt_mul_self x.property
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [f, Fin.cons_zero] using h0
    · change f ⟨tail x, hg x⟩ j.succ = x.val.val j.succ
      simp [f, tail]

lemma ballSphereQuotient (m : ℕ) (hm : 1 ≤ m) :
    ∃ q : C(Ball2 m, U (m + 1)), IsQuotientMap q ∧
      ∀ x y, q x = q y ↔ x = y ∨ dotProduct x.val x.val = 1 ∧ dotProduct y.val y.val = 1 := by
  let E := hemisphereBallHomeomorph m
  let a : Fin (m + 1) := 0
  let f : {x : U (m + 1) // 0 ≤ x.val a} → U (m + 1) := fun x => reflectionColumn a x.val
  have ht := closedHemisphereQuotient (by omega : 2 ≤ m + 1) a
  let q : C(Ball2 m, U (m + 1)) := ⟨f ∘ E, ht.1.continuous.comp E.continuous⟩
  refine ⟨q, ht.1.comp E.isQuotientMap, ?_⟩
  intro x y
  change f (E x) = f (E y) ↔ _
  rw [ht.2, E.injective.eq_iff]
  have he (z : Ball2 m) : (E z).val.val a = 0 ↔ dotProduct z.val z.val = 1 := by
    change Real.sqrt (1 - dotProduct z.val z.val) = 0 ↔ _
    rw [Real.sqrt_eq_zero']
    constructor
    · intro h
      exact le_antisymm z.property (sub_nonpos.mp h)
    · intro h
      rw [h, sub_self]
  rw [he, he]

lemma ball2_cube (m : ℕ) :
    ∃ e : Ball2 m ≃ₜ Metric.closedBall (0 : Fin m → ℝ) 1,
      ∀ x, dotProduct x.val x.val = 1 ↔ ‖(e x).val‖ = 1 := by
  let E : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm
  let B : Set (Fin m → ℝ) := {x | dotProduct x x ≤ 1}
  have hnorm (x : Fin m → ℝ) : ‖E x‖ ^ 2 = dotProduct x x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by change x i ^ 2 = x i * x i; ring
  have hB : B = E ⁻¹' Metric.closedBall 0 1 := by
    ext x
    change dotProduct x x ≤ 1 ↔ E x ∈ Metric.closedBall 0 1
    rw [← hnorm, Metric.mem_closedBall, dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg (E x)]
  have hfr : frontier B = {x | dotProduct x x = 1} := by
    rw [hB]
    change frontier (E.toHomeomorph ⁻¹' Metric.closedBall 0 1) = _
    rw [← E.toHomeomorph.preimage_frontier, frontier_closedBall _ one_ne_zero]
    ext x
    change E x ∈ Metric.sphere 0 1 ↔ dotProduct x x = 1
    rw [← hnorm, Metric.mem_sphere, dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg (E x)]
  have hBc : IsClosed B := by rw [hB]; exact Metric.isClosed_closedBall.preimage E.continuous
  have hconv : Convex ℝ B := by
    rw [hB]
    exact (convex_closedBall 0 1).linear_preimage E.toLinearEquiv.toLinearMap
  have hin : (interior B).Nonempty := by
    refine ⟨0, ?_⟩
    rw [hB]
    change 0 ∈ interior (E.toHomeomorph ⁻¹' Metric.closedBall 0 1)
    rw [← E.toHomeomorph.preimage_interior, interior_closedBall _ one_ne_zero]
    change E 0 ∈ Metric.ball 0 1
    simp
  have hb : Bornology.IsBounded B := by
    apply Metric.isBounded_closedBall.subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : x i * x i ≤ dotProduct x x :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    have : |x i| ^ 2 ≤ 1 := by rw [sq_abs, sq]; exact hi.trans hx
    nlinarith [abs_nonneg (x i)]
  obtain ⟨e, _, he, hfront⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hin hb
  rw [hBc.closure_eq] at he
  have hh (x : Fin m → ℝ) : x ∈ B ↔ e x ∈ Metric.closedBall 0 1 := by
    rw [← he]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, h, hy⟩ => e.injective hy ▸ h⟩
  let hE := e.subtype hh
  refine ⟨hE, ?_⟩
  intro x
  change dotProduct x.val x.val = 1 ↔ ‖e x.val‖ = 1
  rw [← show x.val ∈ frontier B ↔ dotProduct x.val x.val = 1 from by rw [hfr]; rfl,
    ← dist_zero_right, ← Metric.mem_sphere, ← hfront]
  exact ⟨fun h => ⟨x.val, h, rfl⟩, fun ⟨y, hy, heq⟩ => e.injective heq ▸ hy⟩

lemma cubeSphereQuotient (m : ℕ) (hm : 1 ≤ m) :
    let D := Metric.closedBall (0 : Fin m → ℝ) 1
    ∃ q : C(D, U (m + 1)), IsQuotientMap q ∧
      ∀ x y, q x = q y ↔ x = y ∨ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 := by
  obtain ⟨e, he⟩ := ball2_cube m
  obtain ⟨q, hq, hqeq⟩ := ballSphereQuotient m hm
  refine ⟨q.comp (e.symm : C(Metric.closedBall (0 : Fin m → ℝ) 1, Ball2 m)),
    hq.comp e.symm.isQuotientMap, ?_⟩
  intro x y
  change q (e.symm x) = q (e.symm y) ↔ _
  rw [hqeq, e.symm.injective.eq_iff, he, he, e.apply_symm_apply, e.apply_symm_apply]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

variable {K : Type} [TopologicalSpace K] [T2Space K]
  [RelCWComplex (Set.univ : Set K) ∅]

lemma compression_from_disk {m : ℕ}
    (dim : RelCWComplex.FiniteDimensional (Set.univ : Set K) (D := ∅))
    (q : C(OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx.Disk m, U (m + 1)))
    (hq : IsQuotientMap q)
    (hqfib : ∀ x y, q x = q y ↔ x = y ∨ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1)
    (f : C(U (m + 1), K))
    (hbase : ∀ x : OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx.DiskWall m, f (q x.val) ∈ OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx.Skel K (m + 1)) :
    ∃ g : C(U (m + 1), K), f.Homotopic g ∧ ∀ u, g u ∈ OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx.Skel K (m + 1) := by
  obtain ⟨g, ⟨H⟩, hg⟩ := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx.disk_approximation dim (f.comp q) hbase
  let s : U (m + 1) → OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx.Disk m := fun u => (hq.surjective u).choose
  have hs (u : U (m + 1)) : q (s u) = u := (hq.surjective u).choose_spec
  have he (t : I) (x y : OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx.Disk m) (h : q x = q y) :
      H.toHomotopy (t, x) = H.toHomotopy (t, y) := by
    rcases (hqfib x y).1 h with rfl | ⟨hx, hy⟩
    · rfl
    · change H (t, x) = H (t, y)
      rw [H.eq_fst t hx, H.eq_fst t hy]
      exact congrArg f h
  let G : I × U (m + 1) → K := fun p => H.toHomotopy (p.1, s p.2)
  have hGc : Continuous G := by
    apply hq.continuous_lift_prod_right
    apply H.toHomotopy.continuous.congr
    intro x
    exact he x.1 x.2 (s (q x.2)) (hs (q x.2)).symm
  let b : C(U (m + 1), K) :=
    ⟨fun u => G (1, u), hGc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨b, ⟨⟨⟨G, hGc⟩, ?_, fun _ => rfl⟩⟩, ?_⟩
  · intro u
    change H.toHomotopy (0, s u) = f u
    rw [H.toHomotopy.apply_zero]
    exact congrArg f (hs u)
  · intro u
    change H.toHomotopy (1, s u) ∈ OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx.Skel K (m + 1)
    rw [H.toHomotopy.apply_one]
    exact hg (s u)

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx in
lemma joined_zero_skeleton (dim : RelCWComplex.FiniteDimensional (Set.univ : Set K) (D := ∅))
    (x : K) : ∃ y ∈ Skel K 1, Joined x y := by
  have step (N : ℕ) : ∀ x ∈ Skel K N, ∃ y ∈ Skel K 1, Joined x y := by
    induction N with
    | zero =>
      intro x hx
      rcases RelCWComplex.mem_skeletonLT_iff.mp hx with he | ⟨d, hd, _⟩
      · exact he.elim
      · exact (Nat.not_lt_zero d (by exact_mod_cast hd)).elim
    | succ N ih =>
      intro x hx
      by_cases hold : x ∈ Skel K N
      · exact ih x hold
      · rcases RelCWComplex.mem_skeletonLT_iff.mp hx with he | ⟨d, hd, j, hj⟩
        · exact he.elim
        have hd' : d < N + 1 := by exact_mod_cast hd
        have he : d = N := by
          by_contra hn
          exact hold (RelCWComplex.mem_skeletonLT_iff.mpr
            (.inr ⟨d, by exact_mod_cast (show d < N by omega), j, hj⟩))
        subst d
        by_cases hn : N = 0
        · subst N
          exact ⟨x, hx, Joined.refl x⟩
        · obtain ⟨v, hv, rfl⟩ := hj
          let w : Fin N → ℝ := Pi.single ⟨0, by omega⟩ 1
          have hw : w ∈ sphere 0 1 := by simp [w, Pi.norm_single]
          have hjw : map N j w ∈ Skel K N :=
            cellFrontier_subset_skeletonLT N j ⟨w, hw, rfl⟩
          obtain ⟨y, hy, hjoin⟩ := ih (map N j w) hjw
          have hvw : JoinedIn (closedBall (0 : Fin N → ℝ) 1) v w :=
            ((convex_closedBall 0 1).isPathConnected ⟨0, by simp⟩).joinedIn
              v (ball_subset_closedBall hv) w (sphere_subset_closedBall hw)
          exact ⟨y, hy, (hvw.map_continuousOn (RelCWComplex.continuousOn _ _)).joined.trans hjoin⟩
  obtain ⟨N, hN⟩ := exists_full_skel dim
  exact step N x (hN x)

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.Approx in
lemma sphere_compression {m : ℕ} (hm : 1 ≤ m)
    (dim : RelCWComplex.FiniteDimensional (Set.univ : Set K) (D := ∅))
    (f : C(U (m + 1), K)) :
    ∃ g : C(U (m + 1), K), f.Homotopic g ∧ ∀ u, g u ∈ Skel K (m + 1) := by
  obtain ⟨q, hq, hqfib⟩ := cubeSphereQuotient m hm
  let b : Fin m → ℝ := Pi.single ⟨0, by omega⟩ 1
  have hb : ‖b‖ = 1 := by simp [b, Pi.norm_single]
  let b₀ : Disk m := ⟨b, by simp [Metric.mem_closedBall, hb]⟩
  obtain ⟨y, hy, ⟨J⟩⟩ := joined_zero_skeleton dim (f (q b₀))
  let F := f.comp q
  let H : C(I × DiskWall m, K) := ⟨fun p => J p.1, J.continuous.comp continuous_fst⟩
  have h₀ (x : DiskWall m) : H (0, x) = F x.val := by
    change J 0 = f (q x.val)
    rw [J.source]
    exact congrArg f ((hqfib b₀ x.val).2 (.inr ⟨hb, x.property⟩))
  let extH := extendDiskHomotopy F H h₀
  have hfib (t : I) (x z : Disk m) (h : q x = q z) : extH (t, x) = extH (t, z) := by
    rcases (hqfib x z).1 h with rfl | ⟨hx, hz⟩
    · rfl
    · rw [extendDiskHomotopy_wall F H h₀ t ⟨x,hx⟩,
        extendDiskHomotopy_wall F H h₀ t ⟨z,hz⟩]
      rfl
  let s : U (m + 1) → Disk m := fun u => (hq.surjective u).choose
  have hs (u : U (m + 1)) : q (s u) = u := (hq.surjective u).choose_spec
  let T : I × U (m + 1) → K := fun p => extH (p.1, s p.2)
  have hTc : Continuous T := hq.continuous_lift_prod_right
    (extH.continuous.congr fun x => hfib x.1 x.2 (s (q x.2)) (hs _).symm)
  let f' : C(U (m + 1), K) :=
    ⟨fun u => T (1, u), hTc.comp (continuous_const.prodMk continuous_id)⟩
  have hff' : f.Homotopic f' := by
    refine ⟨⟨⟨T, hTc⟩, ?_, fun _ => rfl⟩⟩
    intro u
    change extH (0, s u) = f u
    rw [extendDiskHomotopy_zero]
    exact congrArg f (hs u)
  have hbase (x : DiskWall m) : f' (q x.val) ∈ Skel K (m + 1) := by
    change extH (1, s (q x.val)) ∈ Skel K (m + 1)
    rw [hfib 1 _ _ (hs (q x.val)), extendDiskHomotopy_wall F H h₀ 1 x]
    change J 1 ∈ Skel K (m + 1)
    rw [J.target]
    exact skel_mono (by omega : 1 ≤ m + 1) hy
  obtain ⟨g, hg, hskel⟩ := compression_from_disk dim q hq hqfib f' hbase
  exact ⟨g, hff'.trans hg, hskel⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro n hn K _ _ _ hd
  dsimp only
  intro f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.sphere_compression (m := m) (by omega) hd f
