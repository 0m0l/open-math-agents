import OMAStatements.S_mo_334378
import Mathlib

namespace OMA.H334378
open OMA.S_mo_334378 Set Topology
open scoped InnerProductSpace

variable {n : ℕ}

lemma orth_smul (c : ℝ) {x : Cols n} (h : orth x) : orth (c • x) := by
  intro i j hij
  simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, h hij, mul_zero]

lemma radius_smul (c : ℝ) (x : Cols n) : radius (c • x) = |c| * radius x := by
  unfold radius
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]

lemma radius_nonneg (x : Cols n) : 0 ≤ radius x :=
  Finset.sum_nonneg fun i _ => norm_nonneg _

lemma radius_pos {x : Cols n} (h : x ≠ 0) : 0 < radius x := by
  rcases (radius_nonneg x).eq_or_lt with h0 | h0
  · exfalso
    apply h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg (x i))).1 h0.symm
    funext i
    exact norm_eq_zero.1 (this i (Finset.mem_univ i))
  · exact h0

lemma radius_cont : Continuous (radius : Cols n → ℝ) := by
  unfold radius; fun_prop

noncomputable def homeo : X n ≃ₜ (Link n × Ioi (0 : ℝ)) where
  toFun x := (⟨(radius x.val)⁻¹ • x.val, orth_smul _ x.2.1, by
      rw [radius_smul, abs_inv, abs_of_pos (radius_pos x.2.2), inv_mul_cancel₀ (radius_pos x.2.2).ne']⟩,
    ⟨radius x.val, radius_pos x.2.2⟩)
  invFun y := ⟨(y.2.val : ℝ) • y.1.val, orth_smul _ y.1.2.1, by
      intro h0
      have := congrArg radius h0
      rw [radius_smul, y.1.2.2, mul_one, abs_of_pos y.2.2] at this
      have h' : radius (0 : Cols n) = 0 := by simp [radius]
      rw [h'] at this
      exact (ne_of_gt y.2.2) this⟩
  left_inv x := by
    apply Subtype.ext
    simp only
    rw [smul_smul, mul_inv_cancel₀ (radius_pos x.2.2).ne', one_smul]
  right_inv y := by
    have hr : radius ((y.2.val : ℝ) • y.1.val) = y.2.val := by
      rw [radius_smul, y.1.2.2, mul_one, abs_of_pos y.2.2]
    ext
    · simp only
      rw [hr, smul_smul, inv_mul_cancel₀ (ne_of_gt y.2.2), one_smul]
    · simp only
      rw [hr]
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((radius_cont.comp continuous_subtype_val).inv₀
        fun x : X n => (radius_pos x.2.2).ne').smul continuous_subtype_val
    · exact (radius_cont.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)

lemma part1 : ∃ h : X n ≃ₜ (Link n × Ioi (0 : ℝ)), ∀ x, (h x).2.val = radius x.val :=
  ⟨homeo, fun x => rfl⟩

lemma weighted_orth (z : Frame n × Delta n) : orth (weighted z) := by
  intro i j hij
  simp only [weighted, real_inner_smul_left, real_inner_smul_right, z.1.2 hij, mul_zero]

lemma weighted_radius (z : Frame n × Delta n) : radius (weighted z) = 1 := by
  unfold radius weighted
  have h1 : ∀ i, 0 ≤ z.2.val i := z.2.2.1
  have h2 : ∑ i, z.2.val i = 1 := z.2.2.2
  calc ∑ i, ‖z.2.val i • (z.1.val i : E n)‖ = ∑ i, z.2.val i :=
        Finset.sum_congr rfl fun i _ => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h1 i), norm_eq_of_mem_sphere (z.1.val i),
            mul_one]
    _ = 1 := h2

noncomputable def qmap (z : Frame n × Delta n) : Link n :=
  ⟨weighted z, weighted_orth z, weighted_radius z⟩

lemma qmap_cont : Continuous (qmap : Frame n × Delta n → Link n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))

instance frame_compact : CompactSpace (Frame n) := by
  have hc : IsClosed {u : Fin n → Metric.sphere (0 : E n) 1 | orth (fun i => (u i : E n))} := by
    have : {u : Fin n → Metric.sphere (0 : E n) 1 | orth (fun i => (u i : E n))} =
        ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {u : Fin n → Metric.sphere (0 : E n) 1 |
          inner ℝ (u i : E n) (u j : E n) = 0} := by
      ext u; simp [orth, Pairwise]
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_subtype_val.comp (continuous_apply i)).inner
        (continuous_subtype_val.comp (continuous_apply j))) continuous_const
  exact isCompact_iff_compactSpace.1 hc.isCompact

lemma qmap_surj : Function.Surjective (qmap : Frame n × Delta n → Link n) := by
  intro y
  set x := y.val with hx
  have hxo : orth x := y.2.1
  have hxr : radius x = 1 := y.2.2
  set v : Fin n → E n := fun i => ‖x i‖⁻¹ • x i with hv
  have hon : Orthonormal ℝ ({i | x i ≠ 0}.domRestrict v) := by
    constructor
    · rintro ⟨i, hi⟩
      simp only [Set.domRestrict, hv]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hi)]
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hij' : i ≠ j := fun e => hij (Subtype.ext e)
      simp only [Set.domRestrict, hv, real_inner_smul_left, real_inner_smul_right, hxo hij', mul_zero]
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace, Fintype.card_fin])
  have hbn : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  refine ⟨(⟨fun i => ⟨b i, by rw [mem_sphere_zero_iff_norm]; exact hbn i⟩, fun i j hij =>
      b.orthonormal.2 hij⟩, ⟨fun i => ‖x i‖, fun i => norm_nonneg _, hxr⟩), ?_⟩
  apply Subtype.ext
  funext i
  show ‖x i‖ • b i = x i
  by_cases hi : x i = 0
  · rw [hi, norm_zero, zero_smul]
  · rw [hb i hi, hv]
    simp only
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hi), one_smul]

lemma qmap_fiber (a b : Frame n × Delta n) :
    qmap a = qmap b ↔ a.2 = b.2 ∧ ∀ i, a.2.val i ≠ 0 → a.1.val i = b.1.val i := by
  have ha1 : ∀ i, 0 ≤ a.2.val i := a.2.2.1
  have hb1 : ∀ i, 0 ≤ b.2.val i := b.2.2.1
  constructor
  · intro h
    have hw : ∀ i, a.2.val i • (a.1.val i : E n) = b.2.val i • (b.1.val i : E n) := fun i =>
      congrFun (congrArg Subtype.val h) i
    have hl : ∀ i, a.2.val i = b.2.val i := by
      intro i
      have := congrArg norm (hw i)
      rwa [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ha1 i), abs_of_nonneg (hb1 i)] at this
    refine ⟨Subtype.ext (funext hl), fun i hi => ?_⟩
    apply Subtype.ext
    have := hw i
    rw [← hl i] at this
    exact smul_right_injective (E n) hi this
  · rintro ⟨h2, h1⟩
    apply Subtype.ext
    funext i
    show a.2.val i • (a.1.val i : E n) = b.2.val i • (b.1.val i : E n)
    by_cases hi : a.2.val i = 0
    · have : b.2.val i = 0 := by rw [← h2]; exact hi
      rw [hi, this, zero_smul, zero_smul]
    · rw [h1 i hi, h2]

end OMA.H334378

open OMA.H334378 OMA.S_mo_334378 in
theorem OMA.solution : type_of% @OMA.S_mo_334378.main := by
  intro n
  refine ⟨part1, qmap, ?_, fun z => rfl, qmap_fiber⟩
  exact IsClosedMap.isQuotientMap (qmap_cont.isClosedMap) qmap_cont qmap_surj
