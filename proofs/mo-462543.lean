import OMAStatements.S_mo_462543

open OMA.S_mo_462543
open unitInterval Metric ContinuousMap

namespace OMA.P_mo_462543

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev U (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

lemma unit_norm (x : U E) : ‖(x : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

noncomputable def coeff (e : U E) (p : I × U E) : ℝ :=
  (p.1 : ℝ) * min 1 ‖(p.2 : E) + (e : E)‖

noncomputable def raw (e : U E) (p : I × U E) : E :=
  (1 - coeff e p) • (p.2 : E) + coeff e p • (e : E)

lemma raw_ne (e : U E) (p : I × U E) : raw e p ≠ 0 := by
  intro h
  let a := coeff e p
  have ha : 0 ≤ a := mul_nonneg p.1.property.1 (le_min zero_le_one (norm_nonneg _))
  have hb : a ≤ 1 := by
    calc
      a ≤ (p.1 : ℝ) * 1 := mul_le_mul_of_nonneg_left (min_le_left ..) p.1.property.1
      _ ≤ 1 := by simpa using p.1.property.2
  change (1 - a) • (p.2 : E) + a • (e : E) = 0 at h
  have heq : (1 - a) • (p.2 : E) = -(a • (e : E)) := by
    exact eq_neg_of_add_eq_zero_left h
  have hn := congrArg norm heq
  simp only [norm_neg, norm_smul, unit_norm, mul_one, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr hb)] at hn
  have hc : a ≠ 0 := by linarith
  rw [hn, ← smul_add, smul_eq_zero] at h
  have hz := h.resolve_left hc
  have : a = 0 := by simp [a, coeff, hz]
  exact hc this

lemma raw_cont (e : U E) : Continuous (raw e) := by
  unfold raw coeff
  fun_prop

noncomputable def move (e : U E) : C(I × U E, U E) where
  toFun p := ⟨NormedSpace.normalize (raw e p),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (raw_ne e p))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold NormedSpace.normalize
    exact ((raw_cont e).norm.inv₀ (fun p => norm_ne_zero_iff.mpr (raw_ne e p))).smul (raw_cont e)

lemma move_zero (e x : U E) : move e (0, x) = x := by
  apply Subtype.ext
  change NormedSpace.normalize (raw e (0, x)) = (x : E)
  simp [raw, coeff, NormedSpace.normalize_eq_self_of_norm_eq_one (unit_norm x)]

lemma move_one (e x : U E) (h : 1 ≤ ‖(x : E) + (e : E)‖) :
    move e (1, x) = e := by
  apply Subtype.ext
  change NormedSpace.normalize (raw e (1, x)) = (e : E)
  simp [raw, coeff, min_eq_left h, NormedSpace.normalize_eq_self_of_norm_eq_one (unit_norm e)]

lemma spread (e : U E) (f : C(U E, S3)) :
    ∃ g : C(U E, S3), f.Homotopic g ∧
      ∀ x : U E, 1 ≤ ‖(x : E) + (e : E)‖ → g x = 1 := by
  letI : PathConnectedSpace S3 := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by rw [Quaternion.rank_eq_four]; norm_num) 0 zero_le_one)
  let p : Path (1 : S3) ((f e)⁻¹) := PathConnectedSpace.somePath _ _
  let F : C(I × U E, S3) := {
    toFun := fun q => f (move e q) * p q.1
    continuous_toFun := f.continuous.comp (move e).continuous |>.mul
      (p.continuous.comp continuous_fst) }
  let g : C(U E, S3) := {
    toFun := fun x => F (1, x)
    continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id) }
  refine ⟨g, ⟨⟨F, ?_, fun _ => rfl⟩⟩, ?_⟩
  · intro x
    change f (move e (0, x)) * p 0 = f x
    rw [move_zero, p.source, mul_one]
  · intro x hx
    change f (move e (1, x)) * p 1 = 1
    rw [move_one e x hx, p.target, mul_inv_cancel]

lemma hom_mul {X : Type*} [TopologicalSpace X] {f g f' g' : C(X, S3)}
    (hf : f.Homotopic f') (hg : g.Homotopic g') : (f * g).Homotopic (f' * g') := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  refine ⟨⟨F.toContinuousMap * G.toContinuousMap, ?_, ?_⟩⟩
  · intro x
    change F (0, x) * G (0, x) = f x * g x
    simp
  · intro x
    change F (1, x) * G (1, x) = f' x * g' x
    simp

lemma commute (e : U E) (f g : C(U E, S3)) : (f * g).Homotopic (g * f) := by
  let e' : U E := ⟨-(e : E), mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, unit_norm])⟩
  obtain ⟨f', hf, hf'⟩ := spread e f
  obtain ⟨g', hg, hg'⟩ := spread e' g
  have h : f' * g' = g' * f' := by
    apply ContinuousMap.ext
    intro x
    change f' x * g' x = g' x * f' x
    by_cases hx : 1 ≤ ‖(x : E) + (e : E)‖
    · simp [hf' x hx]
    · have hy : 1 ≤ ‖(x : E) + (e' : E)‖ := by
        change 1 ≤ ‖(x : E) + -(e : E)‖
        have ht := norm_sub_le ((x : E) + (e : E)) ((x : E) + -(e : E))
        have he : (x : E) + (e : E) - ((x : E) + -(e : E)) =
            (2 : ℝ) • (e : E) := by rw [two_smul]; abel
        rw [he, norm_smul, unit_norm] at ht
        norm_num at ht
        linarith
      simp [hg' x hy]
  exact (hom_mul hf hg).trans (h ▸ (hom_mul hg hf).symm)

end OMA.P_mo_462543

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462543.main) := by
  rintro ⟨n, f, g, h⟩
  let e : Sph n := ⟨EuclideanSpace.single 0 1, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [EuclideanSpace.norm_single]
    norm_num⟩
  exact h (OMA.P_mo_462543.commute e f g)
