import OMAStatements.S_mo_357041
import Mathlib

open MeasureTheory
open scoped Pointwise

namespace Mo357041Proof

private def unitSquare : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private def stdTriangle : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

private def linMap2 (u v : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun q := q.1 • u + q.2 • v
  map_add' q₁ q₂ := by ext <;> dsimp <;> ring
  map_smul' c q := by ext <;> dsimp <;> ring

private lemma linMap2_det (u v : ℝ × ℝ) :
    (linMap2 u v).det = u.1 * v.2 - u.2 * v.1 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, LinearMap.toMatrix_apply, linMap2]
  ring

private lemma volume_unitSquare : volume unitSquare = 1 := by
  rw [unitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, one_mul]

private lemma volume_stdTriangle : volume stdTriangle = ENNReal.ofReal (1 / 2) := by
  have hm : MeasurableSet stdTriangle := by
    have : stdTriangle =
        ({q : ℝ × ℝ | 0 ≤ q.1} ∩ {q : ℝ × ℝ | 0 ≤ q.2}) ∩ {q : ℝ × ℝ | q.1 + q.2 ≤ 1} := by
      ext q; simp [stdTriangle, and_assoc]
    rw [this]
    refine ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' stdTriangle) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => ENNReal.ofReal (1 - x)) x := fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' stdTriangle = Set.Icc (0 : ℝ) (1 - x) := by
        ext y; simp only [Set.mem_preimage, stdTriangle, Set.mem_ofPred_eq, Set.mem_Icc]
        constructor
        · rintro ⟨_, h2, h3⟩; exact ⟨h2, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨hx.1, h1, by linarith⟩
      rw [hset, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' stdTriangle = ∅ := by
        ext y; simp only [Set.mem_preimage, stdTriangle, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨h1, h2, h3⟩
        exact hx ⟨h1, by linarith⟩
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - x) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - 2 * x ^ (2 - 1) / 2) x :=
        (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)
      exact h1.congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  · exact (continuous_const.sub continuous_id).integrableOn_Icc
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by
      change 0 ≤ 1 - x; linarith [hx.2]

private lemma volume_image_add_left (p : ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    volume ((p + ·) '' s) = volume s := by
  have h : (p + ·) '' s = (-p + ·) ⁻¹' s := by
    ext q
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hq; exact ⟨-p + q, hq, by simp⟩
  rw [h, measure_preimage_add]

private lemma parallelogram_eq_image (p u v : ℝ × ℝ) :
    OMA.S_mo_357041.parallelogram p u v = (fun q => p + linMap2 u v q) '' unitSquare := by
  ext q
  simp only [OMA.S_mo_357041.parallelogram, Set.mem_ofPred_eq, Set.mem_image, unitSquare,
    Set.mem_prod, Set.mem_Icc, linMap2, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
    refine ⟨(s, t), ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, ?_⟩
    rw [add_assoc]
  · rintro ⟨⟨s, t⟩, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩
    refine ⟨s, t, hs0, hs1, ht0, ht1, ?_⟩
    rw [add_assoc]

private lemma volume_parallelogram (p u v : ℝ × ℝ) :
    volume (OMA.S_mo_357041.parallelogram p u v) = ENNReal.ofReal |u.1 * v.2 - u.2 * v.1| := by
  rw [parallelogram_eq_image]
  change volume (((p + ·) ∘ linMap2 u v) '' unitSquare) = _
  rw [Set.image_comp (p + ·) (linMap2 u v) unitSquare,
    volume_image_add_left, Measure.addHaar_image_linearMap, linMap2_det, volume_unitSquare, mul_one]

private lemma triangle_eq_image (a b c : ℝ × ℝ) :
    OMA.S_mo_357041.triangle a b c =
      (fun q => a + linMap2 (b - a) (c - a) q) '' stdTriangle := by
  ext q
  simp only [OMA.S_mo_357041.triangle, Set.mem_image, stdTriangle, Set.mem_ofPred_eq,
    linMap2, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro hq
    have hsub : convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) ⊆
        (fun r : ℝ × ℝ => a + (r.1 • (b - a) + r.2 • (c - a))) '' stdTriangle := by
      refine convexHull_min ?_ ?_
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨(0, 0), ⟨le_rfl, le_rfl, by norm_num⟩, by simp⟩
        · exact ⟨(1, 0), ⟨by norm_num, le_rfl, by norm_num⟩, by simp⟩
        · exact ⟨(0, 1), ⟨le_rfl, by norm_num, by norm_num⟩, by simp⟩
      · have hstd : Convex ℝ stdTriangle := by
          intro x hx y hy α β hα hβ hαβ
          have h1 : (α • x + β • y).1 = α * x.1 + β * y.1 := rfl
          have h2 : (α • x + β • y).2 = α * x.2 + β * y.2 := rfl
          refine ⟨?_, ?_, ?_⟩
          · rw [h1]; nlinarith [hx.1, hy.1]
          · rw [h2]; nlinarith [hx.2.1, hy.2.1]
          · rw [h1, h2]; nlinarith [hx.2.2, hy.2.2]
        let f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
          (linMap2 (b - a) (c - a)).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) a
        have hf : (fun r : ℝ × ℝ => a + (r.1 • (b - a) + r.2 • (c - a))) = f := by
          ext r <;> simp [f, linMap2, add_comm]
        rw [hf]
        exact hstd.affine_image f
    exact hsub hq
  · rintro ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hconv : Convex ℝ (convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) := convex_convexHull ℝ _
    have hcomb : (1 - s - t) • a + s • b + t • c = a + (s • (b - a) + t • (c - a)) := by
      refine Prod.ext (by dsimp; ring) (by dsimp; ring)
    rw [← hcomb]
    by_cases hst0 : s + t = 0
    · have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      subst hs0; subst ht0; simpa using ha
    · have hpos : 0 < s + t := lt_of_le_of_ne (by linarith) (Ne.symm hst0)
      have hbc : (s / (s + t)) • b + (t / (s + t)) • c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
        hconv hb hc (div_nonneg hs hpos.le) (div_nonneg ht hpos.le) (by field_simp)
      have hall := hconv ha hbc (by linarith : 0 ≤ 1 - (s + t)) hpos.le (by ring)
      convert hall using 1
      ext <;> dsimp <;> field_simp <;> ring

private lemma volume_triangle (a b c : ℝ × ℝ) :
    volume (OMA.S_mo_357041.triangle a b c) =
      ENNReal.ofReal (|(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| / 2) := by
  rw [triangle_eq_image]
  change volume (((a + ·) ∘ linMap2 (b - a) (c - a)) '' stdTriangle) = _
  rw [Set.image_comp (a + ·) (linMap2 (b - a) (c - a)) stdTriangle,
    volume_image_add_left, Measure.addHaar_image_linearMap, linMap2_det, volume_stdTriangle,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  dsimp only [Prod.fst_sub, Prod.snd_sub]
  ring

private lemma det_bound_in_box {x₀ x₁ y₀ y₁ : ℝ} {a b c : ℝ × ℝ}
    (hax : a.1 ∈ Set.Icc x₀ x₁) (hbx : b.1 ∈ Set.Icc x₀ x₁) (hcx : c.1 ∈ Set.Icc x₀ x₁)
    (hay : a.2 ∈ Set.Icc y₀ y₁) (hby : b.2 ∈ Set.Icc y₀ y₁) (hcy : c.2 ∈ Set.Icc y₀ y₁) :
    |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| ≤ (x₁ - x₀) * (y₁ - y₀) := by
  have hord : ∀ (p q r : ℝ × ℝ),
      p.1 ≤ q.1 → q.1 ≤ r.1 →
      p.1 ∈ Set.Icc x₀ x₁ → q.1 ∈ Set.Icc x₀ x₁ → r.1 ∈ Set.Icc x₀ x₁ →
      p.2 ∈ Set.Icc y₀ y₁ → q.2 ∈ Set.Icc y₀ y₁ → r.2 ∈ Set.Icc y₀ y₁ →
      |(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)| ≤ (x₁ - x₀) * (y₁ - y₀) := by
    intro p q r hpq hqr hpx _ hrx hpy hqy hry
    have hid : (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) =
        (q.1 - p.1) * (r.2 - q.2) + (r.1 - q.1) * (p.2 - q.2) := by ring
    rw [hid]
    have h1 : |r.2 - q.2| ≤ y₁ - y₀ := abs_le.mpr ⟨by linarith [hry.1, hqy.2], by linarith [hry.2, hqy.1]⟩
    have h2 : |p.2 - q.2| ≤ y₁ - y₀ := abs_le.mpr ⟨by linarith [hpy.1, hqy.2], by linarith [hpy.2, hqy.1]⟩
    calc |(q.1 - p.1) * (r.2 - q.2) + (r.1 - q.1) * (p.2 - q.2)|
        ≤ |(q.1 - p.1) * (r.2 - q.2)| + |(r.1 - q.1) * (p.2 - q.2)| := abs_add_le _ _
      _ = (q.1 - p.1) * |r.2 - q.2| + (r.1 - q.1) * |p.2 - q.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hpq), abs_of_nonneg (sub_nonneg.mpr hqr)]
      _ ≤ (q.1 - p.1) * (y₁ - y₀) + (r.1 - q.1) * (y₁ - y₀) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
              (mul_le_mul_of_nonneg_left h2 (by linarith))
      _ = (r.1 - p.1) * (y₁ - y₀) := by ring
      _ ≤ (x₁ - x₀) * (y₁ - y₀) := by
            have hy : 0 ≤ y₁ - y₀ := by linarith [hpy.1, hpy.2]
            nlinarith [hpx.1, hrx.2]
  rcases le_total a.1 b.1 with hab | hba
  · rcases le_total b.1 c.1 with hbc | hcb
    · exact hord a b c hab hbc hax hbx hcx hay hby hcy
    · rcases le_total a.1 c.1 with hac | hca
      · have heq : |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| =
            |(c.1 - a.1) * (b.2 - a.2) - (c.2 - a.2) * (b.1 - a.1)| := by
          rw [← abs_neg]; congr 1; ring
        rw [heq]; exact hord a c b hac hcb hax hcx hbx hay hcy hby
      · have heq : |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| =
            |(a.1 - c.1) * (b.2 - c.2) - (a.2 - c.2) * (b.1 - c.1)| := by
          congr 1; ring
        rw [heq]; exact hord c a b hca hab hcx hax hbx hcy hay hby
  · rcases le_total a.1 c.1 with hac | hca
    · have heq : |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| =
          |(a.1 - b.1) * (c.2 - b.2) - (a.2 - b.2) * (c.1 - b.1)| := by
        rw [← abs_neg]; congr 1; ring
      rw [heq]; exact hord b a c hba hac hbx hax hcx hby hay hcy
    · rcases le_total b.1 c.1 with hbc | hcb
      · have heq : |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| =
            |(c.1 - b.1) * (a.2 - b.2) - (c.2 - b.2) * (a.1 - b.1)| := by
          congr 1; ring
        rw [heq]; exact hord b c a hbc hca hbx hcx hax hby hcy hay
      · have heq : |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| =
            |(b.1 - c.1) * (a.2 - c.2) - (b.2 - c.2) * (a.1 - c.1)| := by
          rw [← abs_neg]; congr 1; ring
        rw [heq]; exact hord c b a hcb hba hcx hbx hax hcy hby hay

private lemma volume_add_Icc_1d {S : Set ℝ} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hne : S.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    volume {x : ℝ | ∃ a ∈ S, ∃ s ∈ Set.Icc (0 : ℝ) t, x = a + s} =
      volume S + ENNReal.ofReal t := by
  obtain ⟨m, hmS, hm⟩ := hcomp.exists_isMinOn hne continuousOn_id
  obtain ⟨M, hMS, hM⟩ := hcomp.exists_isMaxOn hne continuousOn_id
  have hS : S = Set.Icc m M := by
    ext x
    constructor
    · intro hx; exact ⟨hm hx, hM hx⟩
    · intro hx
      exact hconv.ordConnected.out hmS hMS hx
  have hSt : {x : ℝ | ∃ a ∈ S, ∃ s ∈ Set.Icc (0 : ℝ) t, x = a + s} = Set.Icc m (M + t) := by
    ext x
    rw [hS]
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨a, ⟨ha1, ha2⟩, s, ⟨hs1, hs2⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      by_cases hxM : x ≤ M
      · exact ⟨x, ⟨hx1, hxM⟩, 0, ⟨le_rfl, ht⟩, by ring⟩
      · exact ⟨M, ⟨hm hMS, le_rfl⟩, x - M, ⟨by linarith, by linarith⟩, by ring⟩
  have hmM : m ≤ M := hm hMS
  rw [hSt, hS, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) ht]
  congr 1
  ring

private lemma volume_thick_horiz {A : Set (ℝ × ℝ)} (hcomp : IsCompact A) (hconv : Convex ℝ A)
    {y₀ y₁ t : ℝ} (_hy : y₀ ≤ y₁) (ht : 0 ≤ t)
    (hproj : ∀ y ∈ Set.Icc y₀ y₁, ∃ x : ℝ, (x, y) ∈ A) :
    let Ah : Set (ℝ × ℝ) := {q | ∃ p ∈ A, ∃ s ∈ Set.Icc (0 : ℝ) t, q = (p.1 + s, p.2)}
    volume A + ENNReal.ofReal (t * (y₁ - y₀)) ≤ volume Ah := by
  intro Ah
  have hAh_comp : IsCompact Ah := by
    have hmap : Ah = (fun r : (ℝ × ℝ) × ℝ => (r.1.1 + r.2, r.1.2)) '' (A ×ˢ Set.Icc (0 : ℝ) t) := by
      ext q
      simp only [Ah, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
      constructor
      · rintro ⟨p, hp, s, hs, rfl⟩; exact ⟨(p, s), ⟨hp, hs⟩, rfl⟩
      · rintro ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩; exact ⟨p, hp, s, hs, rfl⟩
    rw [hmap]
    exact (hcomp.prod isCompact_Icc).image (by fun_prop)
  have hmA : MeasurableSet A := hcomp.isClosed.measurableSet
  have hmAh : MeasurableSet Ah := hAh_comp.isClosed.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmA, Measure.prod_apply_symm hmAh]
  have hslice_le : ∀ y : ℝ,
      volume ((fun x => (x, y)) ⁻¹' A) + Set.indicator (Set.Icc y₀ y₁) (fun _ => ENNReal.ofReal t) y ≤
        volume ((fun x => (x, y)) ⁻¹' Ah) := fun y => by
    by_cases hy_mem : y ∈ Set.Icc y₀ y₁
    · rw [Set.indicator_of_mem hy_mem]
      have hSy_comp : IsCompact ((fun x => (x, y)) ⁻¹' A) := by
        have h1 : IsClosed ((fun x => (x, y)) ⁻¹' A) := hcomp.isClosed.preimage (continuous_id.prodMk continuous_const)
        have h2 : Bornology.IsBounded ((fun x => (x, y)) ⁻¹' A) := by
          obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ × ℝ)
          refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun x hx => ?_
          have hxy := hR hx
          simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hxy ⊢
          exact le_trans (le_max_left _ _) hxy
        exact Metric.isCompact_of_isClosed_isBounded h1 h2
      have hSy_conv : Convex ℝ ((fun x => (x, y)) ⁻¹' A) := by
        intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ
        have := hconv hx₁ hx₂ hα hβ hαβ
        simpa [Prod.smul_mk, Prod.mk_add_mk, ← add_mul, hαβ] using this
      have hSy_ne : ((fun x => (x, y)) ⁻¹' A).Nonempty := hproj y hy_mem
      have hpre : ((fun x => (x, y)) ⁻¹' Ah) =
          {x : ℝ | ∃ a ∈ ((fun x => (x, y)) ⁻¹' A), ∃ s ∈ Set.Icc (0 : ℝ) t, x = a + s} := by
        ext x
        simp only [Set.mem_preimage, Ah, Set.mem_ofPred_eq, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨a, b⟩, hab, s, hs, hx, rfl⟩
          exact ⟨a, hab, s, hs, hx⟩
        · rintro ⟨a, ha, s, hs, hx⟩
          exact ⟨(a, y), ha, s, hs, hx, rfl⟩
      rw [hpre, volume_add_Icc_1d hSy_comp hSy_conv hSy_ne ht]
    · rw [Set.indicator_of_notMem hy_mem, add_zero]
      refine measure_mono fun x hx => ?_
      exact ⟨(x, y), hx, 0, ⟨le_rfl, ht⟩, by simp⟩
  have hind : (∫⁻ y : ℝ, Set.indicator (Set.Icc y₀ y₁) (fun _ => ENNReal.ofReal t) y) =
      ENNReal.ofReal (t * (y₁ - y₀)) := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul ht]
  rw [← hind, ← lintegral_add_right _ (measurable_const.indicator measurableSet_Icc)]
  exact lintegral_mono hslice_le

private lemma volume_thick_vert {A : Set (ℝ × ℝ)} (hcomp : IsCompact A) (hconv : Convex ℝ A)
    {x₀ x₁ t : ℝ} (hx : x₀ ≤ x₁) (ht : 0 ≤ t)
    (hproj : ∀ x ∈ Set.Icc x₀ x₁, ∃ y : ℝ, (x, y) ∈ A) :
    let Av : Set (ℝ × ℝ) := {q | ∃ p ∈ A, ∃ s ∈ Set.Icc (0 : ℝ) t, q = (p.1, p.2 + s)}
    volume A + ENNReal.ofReal (t * (x₁ - x₀)) ≤ volume Av := by
  intro Av
  let swap : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.prodComm ℝ ℝ ℝ
  have hswap_det : |(swap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det| = 1 := by
    have : (swap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = linMap2 (0, 1) (1, 0) := by
      ext <;> simp [swap, linMap2]
    rw [this, linMap2_det]
    norm_num
  have hvol_swap : ∀ S : Set (ℝ × ℝ), volume (swap '' S) = volume S := fun S => by
    change volume ((swap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' S) = volume S
    rw [Measure.addHaar_image_linearMap, hswap_det, ENNReal.ofReal_one, one_mul]
  have hA'comp : IsCompact (swap '' A) := hcomp.image continuous_swap
  have hA'conv : Convex ℝ (swap '' A) := hconv.linear_image swap.toLinearMap
  have hA'proj : ∀ y ∈ Set.Icc x₀ x₁, ∃ x : ℝ, (x, y) ∈ swap '' A := fun y hy => by
    obtain ⟨x, hxA⟩ := hproj y hy
    exact ⟨x, (y, x), hxA, rfl⟩
  have hres := volume_thick_horiz hA'comp hA'conv hx ht hA'proj
  have hAv_swap : swap '' Av =
      {q : ℝ × ℝ | ∃ p ∈ swap '' A, ∃ s ∈ Set.Icc (0 : ℝ) t, q = (p.1 + s, p.2)} := by
    ext ⟨u, v⟩
    simp only [Set.mem_image, Av, Set.mem_ofPred_eq, swap, LinearEquiv.prodComm_apply]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨a, b⟩, hab, s, hs, hxy⟩, huv⟩
      have h1 : x = a := congr_arg Prod.fst hxy
      have h2 : y = b + s := congr_arg Prod.snd hxy
      have h3 : y = u := congr_arg Prod.fst huv
      have h4 : x = v := congr_arg Prod.snd huv
      refine ⟨(b, a), ⟨(a, b), hab, rfl⟩, s, hs, ?_⟩
      ext <;> dsimp <;> linarith
    · rintro ⟨⟨b, a⟩, ⟨⟨a', b'⟩, hab', hba⟩, s, hs, huv⟩
      have h1 : b' = b := congr_arg Prod.fst hba
      have h2 : a' = a := congr_arg Prod.snd hba
      have h3 : u = b + s := congr_arg Prod.fst huv
      have h4 : v = a := congr_arg Prod.snd huv
      refine ⟨(a', b' + s), ⟨(a', b'), hab', s, hs, rfl⟩, ?_⟩
      ext <;> dsimp <;> linarith
  rw [← hvol_swap A, ← hvol_swap Av, hAv_swap]
  exact hres

private lemma lower_bound_unit_square (a b c : ℝ × ℝ)
    (hT : volume (OMA.S_mo_357041.triangle a b c) = 1) :
    Real.sqrt 2 ≤ (volume (convexHull ℝ (unitSquare ∪ OMA.S_mo_357041.triangle a b c))).toReal := by
  let K : Set (ℝ × ℝ) := convexHull ℝ (unitSquare ∪ OMA.S_mo_357041.triangle a b c)
  have hK_eq_fin : K = convexHull ℝ ({(0, 0), (1, 0), (0, 1), (1, 1), a, b, c} : Set (ℝ × ℝ)) := by
    apply le_antisymm
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro q (hq | hq)
      · rcases hq with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        have h00 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ ({(0, 0), (1, 0), (0, 1), (1, 1), a, b, c} : Set (ℝ × ℝ)) :=
          subset_convexHull ℝ _ (by simp)
        have h10 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ ({(0, 0), (1, 0), (0, 1), (1, 1), a, b, c} : Set (ℝ × ℝ)) :=
          subset_convexHull ℝ _ (by simp)
        have h01 : ((0 : ℝ), (1 : ℝ)) ∈ convexHull ℝ ({(0, 0), (1, 0), (0, 1), (1, 1), a, b, c} : Set (ℝ × ℝ)) :=
          subset_convexHull ℝ _ (by simp)
        have h11 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ ({(0, 0), (1, 0), (0, 1), (1, 1), a, b, c} : Set (ℝ × ℝ)) :=
          subset_convexHull ℝ _ (by simp)
        have hconv := convex_convexHull ℝ ({(0, 0), (1, 0), (0, 1), (1, 1), a, b, c} : Set (ℝ × ℝ))
        have hbot : (q.1, (0 : ℝ)) ∈ convexHull ℝ ({(0, 0), (1, 0), (0, 1), (1, 1), a, b, c} : Set (ℝ × ℝ)) := by
          convert hconv h00 h10 (by linarith : 0 ≤ 1 - q.1) hx0 (by ring) using 1
          ext <;> simp
        have htop : (q.1, (1 : ℝ)) ∈ convexHull ℝ ({(0, 0), (1, 0), (0, 1), (1, 1), a, b, c} : Set (ℝ × ℝ)) := by
          convert hconv h01 h11 (by linarith : 0 ≤ 1 - q.1) hx0 (by ring) using 1
          ext <;> simp
        convert hconv hbot htop (by linarith : 0 ≤ 1 - q.2) hy0 (by ring) using 1
        ext <;> simp; ring
      · exact convexHull_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto) hq
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro q hq
      apply subset_convexHull ℝ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
      · exact Or.inl ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
      · exact Or.inl ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩
      · exact Or.inl ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
      · exact Or.inr (subset_convexHull ℝ _ (by simp))
      · exact Or.inr (subset_convexHull ℝ _ (by simp))
      · exact Or.inr (subset_convexHull ℝ _ (by simp))
  have hK_comp : IsCompact K := by
    rw [hK_eq_fin]
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite _)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hsq_sub : unitSquare ⊆ K := Set.subset_union_left.trans (subset_convexHull ℝ _)
  have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
  -- Bounding box of K
  let x₀ : ℝ := min 0 (min a.1 (min b.1 c.1))
  let x₁ : ℝ := max 1 (max a.1 (max b.1 c.1))
  let y₀ : ℝ := min 0 (min a.2 (min b.2 c.2))
  let y₁ : ℝ := max 1 (max a.2 (max b.2 c.2))
  let W : ℝ := x₁ - x₀
  let H : ℝ := y₁ - y₀
  have hW_ge1 : 1 ≤ W := by
    have : x₀ ≤ 0 := min_le_left _ _
    have : 1 ≤ x₁ := le_max_left _ _
    linarith
  have hH_ge1 : 1 ≤ H := by
    have : y₀ ≤ 0 := min_le_left _ _
    have : 1 ≤ y₁ := le_max_left _ _
    linarith
  have hWH : 2 ≤ W * H := by
    rw [volume_triangle] at hT
    have hdet : |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| / 2 = 1 := by
      have := congr_arg ENNReal.toReal hT
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at this
      exact this
    have hbox : |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| ≤ W * H :=
      det_bound_in_box
        ⟨le_trans (min_le_right _ _) (min_le_left _ _), le_trans (le_max_left _ _) (le_max_right _ _)⟩
        ⟨le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)⟩
        ⟨le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)⟩
        ⟨le_trans (min_le_right _ _) (min_le_left _ _), le_trans (le_max_left _ _) (le_max_right _ _)⟩
        ⟨le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)⟩
        ⟨le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)⟩
    linarith
  -- Extreme points in K attaining x₀, x₁, y₀, y₁
  have hmem_pts : ∀ q ∈ ({(0, 0), (1, 0), (0, 1), (1, 1), a, b, c} : Set (ℝ × ℝ)), q ∈ K := fun q hq => by
    rw [hK_eq_fin]; exact subset_convexHull ℝ _ hq
  have hx0_att : ∃ p ∈ K, p.1 = x₀ := by
    dsimp only [x₀]
    rcases min_choice 0 (min a.1 (min b.1 c.1)) with h | h
    · exact ⟨(0, 0), hmem_pts _ (by simp), h.symm⟩
    · rcases min_choice a.1 (min b.1 c.1) with h2 | h2
      · exact ⟨a, hmem_pts _ (by simp), (h.trans h2).symm⟩
      · rcases min_choice b.1 c.1 with h3 | h3
        · exact ⟨b, hmem_pts _ (by simp), (h.trans (h2.trans h3)).symm⟩
        · exact ⟨c, hmem_pts _ (by simp), (h.trans (h2.trans h3)).symm⟩
  have hx1_att : ∃ p ∈ K, p.1 = x₁ := by
    dsimp only [x₁]
    rcases max_choice 1 (max a.1 (max b.1 c.1)) with h | h
    · exact ⟨(1, 0), hmem_pts _ (by simp), h.symm⟩
    · rcases max_choice a.1 (max b.1 c.1) with h2 | h2
      · exact ⟨a, hmem_pts _ (by simp), (h.trans h2).symm⟩
      · rcases max_choice b.1 c.1 with h3 | h3
        · exact ⟨b, hmem_pts _ (by simp), (h.trans (h2.trans h3)).symm⟩
        · exact ⟨c, hmem_pts _ (by simp), (h.trans (h2.trans h3)).symm⟩
  have hy0_att : ∃ p ∈ K, p.2 = y₀ := by
    dsimp only [y₀]
    rcases min_choice 0 (min a.2 (min b.2 c.2)) with h | h
    · exact ⟨(0, 0), hmem_pts _ (by simp), h.symm⟩
    · rcases min_choice a.2 (min b.2 c.2) with h2 | h2
      · exact ⟨a, hmem_pts _ (by simp), (h.trans h2).symm⟩
      · rcases min_choice b.2 c.2 with h3 | h3
        · exact ⟨b, hmem_pts _ (by simp), (h.trans (h2.trans h3)).symm⟩
        · exact ⟨c, hmem_pts _ (by simp), (h.trans (h2.trans h3)).symm⟩
  have hy1_att : ∃ p ∈ K, p.2 = y₁ := by
    dsimp only [y₁]
    rcases max_choice 1 (max a.2 (max b.2 c.2)) with h | h
    · exact ⟨(0, 1), hmem_pts _ (by simp), h.symm⟩
    · rcases max_choice a.2 (max b.2 c.2) with h2 | h2
      · exact ⟨a, hmem_pts _ (by simp), (h.trans h2).symm⟩
      · rcases max_choice b.2 c.2 with h3 | h3
        · exact ⟨b, hmem_pts _ (by simp), (h.trans (h2.trans h3)).symm⟩
        · exact ⟨c, hmem_pts _ (by simp), (h.trans (h2.trans h3)).symm⟩
  obtain ⟨px0, hpx0K, hpx0⟩ := hx0_att
  obtain ⟨px1, hpx1K, hpx1⟩ := hx1_att
  obtain ⟨py0, hpy0K, hpy0⟩ := hy0_att
  obtain ⟨py1, hpy1K, hpy1⟩ := hy1_att
  -- For every t ∈ (0, 1), (2 - t) * area(K) ≥ (1 - t) * (W + H) + t
  have hstep : ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) * (W + H) + t ≤ (2 - t) * (volume K).toReal := fun t ht0 ht1 => by
    let A : Set (ℝ × ℝ) := (1 - t) • K
    have hA_comp : IsCompact A := hK_comp.image (continuous_const_smul (1 - t))
    have hA_conv : Convex ℝ A := hK_conv.smul (1 - t)
    have hA_vol : volume A = ENNReal.ofReal ((1 - t) ^ 2) * volume K := by
      have hlin : A = (linMap2 (1 - t, 0) (0, 1 - t)) '' K := by
        ext q
        simp only [A, Set.mem_smul_set, Set.mem_image, linMap2, LinearMap.coe_mk, AddHom.coe_mk]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by ext <;> simp [mul_comm]⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by ext <;> simp [mul_comm]⟩
      rw [hlin, Measure.addHaar_image_linearMap, linMap2_det]
      congr 1
      have : (1 - t) * (1 - t) - 0 * 0 = (1 - t) ^ 2 := by ring
      rw [this, abs_of_nonneg (sq_nonneg _)]
    have hA_yproj : ∀ y ∈ Set.Icc ((1 - t) * y₀) ((1 - t) * y₁), ∃ x : ℝ, (x, y) ∈ A := fun y hy => by
      have hpos : 0 < (1 - t) * H := mul_pos (by linarith) (by linarith)
      let α : ℝ := (y - (1 - t) * y₀) / ((1 - t) * H)
      have hα0 : 0 ≤ α := div_nonneg (by linarith [hy.1]) hpos.le
      have hα1 : α ≤ 1 := (div_le_one hpos).mpr (by dsimp only [H]; linarith [hy.2])
      have hmem : (1 - α) • py0 + α • py1 ∈ K := hK_conv hpy0K hpy1K (by linarith) hα0 (by ring)
      refine ⟨(1 - t) * ((1 - α) * py0.1 + α * py1.1), (1 - α) • py0 + α • py1, hmem, ?_⟩
      ext
      · simp; ring
      · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        rw [hpy0, hpy1]
        dsimp only [α, H]
        field_simp [hpos.ne', (show (1 - t) ≠ 0 by linarith), (show y₁ - y₀ ≠ 0 by linarith)]
        ring
    let K₁ : Set (ℝ × ℝ) := {q | ∃ p ∈ A, ∃ s ∈ Set.Icc (0 : ℝ) t, q = (p.1 + s, p.2)}
    have hK₁_vol : volume A + ENNReal.ofReal (t * ((1 - t) * H)) ≤ volume K₁ := by
      have h := volume_thick_horiz hA_comp hA_conv
        (mul_le_mul_of_nonneg_left (by linarith : y₀ ≤ y₁) (by linarith : 0 ≤ 1 - t))
        ht0.le hA_yproj
      have hsub : (1 - t) * y₁ - (1 - t) * y₀ = (1 - t) * H := by dsimp only [H]; ring
      rwa [hsub] at h
    have hK₁_comp : IsCompact K₁ := by
      have hmap : K₁ = (fun r : (ℝ × ℝ) × ℝ => (r.1.1 + r.2, r.1.2)) '' (A ×ˢ Set.Icc (0 : ℝ) t) := by
        ext q
        simp only [K₁, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
        constructor
        · rintro ⟨p, hp, s, hs, rfl⟩; exact ⟨(p, s), ⟨hp, hs⟩, rfl⟩
        · rintro ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩; exact ⟨p, hp, s, hs, rfl⟩
      rw [hmap]
      exact (hA_comp.prod isCompact_Icc).image (by fun_prop)
    have hK₁_conv : Convex ℝ K₁ := by
      rintro q₁ ⟨p₁, hp₁, s₁, hs₁, rfl⟩ q₂ ⟨p₂, hp₂, s₂, hs₂, rfl⟩ α β hα hβ hαβ
      refine ⟨α • p₁ + β • p₂, hA_conv hp₁ hp₂ hα hβ hαβ, α * s₁ + β * s₂,
        ⟨by nlinarith [hs₁.1, hs₂.1], by nlinarith [hs₁.2, hs₂.2]⟩, ?_⟩
      refine Prod.ext (by dsimp; ring) (by dsimp)
    have hK₁_xproj : ∀ x ∈ Set.Icc ((1 - t) * x₀) ((1 - t) * x₁ + t), ∃ y : ℝ, (x, y) ∈ K₁ := fun x hx => by
      by_cases hxm : x ≤ (1 - t) * x₁
      · have hpos : 0 < (1 - t) * W := mul_pos (by linarith) (by linarith)
        let α : ℝ := (x - (1 - t) * x₀) / ((1 - t) * W)
        have hα0 : 0 ≤ α := div_nonneg (by linarith [hx.1]) hpos.le
        have hα1 : α ≤ 1 := (div_le_one hpos).mpr (by dsimp only [W]; linarith)
        have hmem : (1 - α) • px0 + α • px1 ∈ K := hK_conv hpx0K hpx1K (by linarith) hα0 (by ring)
        refine ⟨(1 - t) * ((1 - α) * px0.2 + α * px1.2),
          (1 - t) • ((1 - α) • px0 + α • px1), ⟨_, hmem, rfl⟩, 0, ⟨le_rfl, ht0.le⟩, ?_⟩
        ext
        · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          rw [hpx0, hpx1]
          dsimp only [α, W]
          field_simp [hpos.ne', (show (1 - t) ≠ 0 by linarith), (show x₁ - x₀ ≠ 0 by linarith)]
          ring
        · simp; ring
      · refine ⟨(1 - t) * px1.2, (1 - t) • px1, ⟨px1, hpx1K, rfl⟩,
          x - (1 - t) * x₁, ⟨by linarith, by linarith [hx.2]⟩, ?_⟩
        ext
        · dsimp only [Prod.smul_fst, smul_eq_mul]; rw [hpx1]; ring
        · simp
    let K₂ : Set (ℝ × ℝ) := {q | ∃ p ∈ K₁, ∃ s ∈ Set.Icc (0 : ℝ) t, q = (p.1, p.2 + s)}
    have hK₂_vol : volume K₁ + ENNReal.ofReal (t * ((1 - t) * W + t)) ≤ volume K₂ := by
      have h := volume_thick_vert hK₁_comp hK₁_conv
        (by have : (1 - t) * x₀ ≤ (1 - t) * x₁ :=
              mul_le_mul_of_nonneg_left (by linarith : x₀ ≤ x₁) (by linarith : 0 ≤ 1 - t)
            linarith)
        ht0.le hK₁_xproj
      have hsub : (1 - t) * x₁ + t - (1 - t) * x₀ = (1 - t) * W + t := by dsimp only [W]; ring
      rwa [hsub] at h
    have hK₂_sub : K₂ ⊆ K := by
      rintro q ⟨p₁, ⟨pA, ⟨p, hpK, rfl⟩, s₁, hs₁, rfl⟩, s₂, hs₂, rfl⟩
      have hsq_mem : (s₁ / t, s₂ / t) ∈ K :=
        hsq_sub ⟨⟨div_nonneg hs₁.1 ht0.le, (div_le_one ht0).mpr hs₁.2⟩,
                 ⟨div_nonneg hs₂.1 ht0.le, (div_le_one ht0).mpr hs₂.2⟩⟩
      have hcomb := hK_conv hpK hsq_mem (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
      convert hcomb using 1
      ext
      · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; field_simp [ht0.ne']
      · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; field_simp [ht0.ne']
    have hvol_ineq :
        ENNReal.ofReal ((1 - t) ^ 2) * volume K +
          ENNReal.ofReal (t * ((1 - t) * H)) +
          ENNReal.ofReal (t * ((1 - t) * W + t)) ≤ volume K := by
      calc ENNReal.ofReal ((1 - t) ^ 2) * volume K +
              ENNReal.ofReal (t * ((1 - t) * H)) +
              ENNReal.ofReal (t * ((1 - t) * W + t))
          = (volume A + ENNReal.ofReal (t * ((1 - t) * H))) +
              ENNReal.ofReal (t * ((1 - t) * W + t)) := by rw [hA_vol]
        _ ≤ volume K₁ + ENNReal.ofReal (t * ((1 - t) * W + t)) := by gcongr
        _ ≤ volume K₂ := hK₂_vol
        _ ≤ volume K := measure_mono hK₂_sub
    have hreal := ENNReal.toReal_mono hK_fin hvol_ineq
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_fin,
          ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_fin) ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sq_nonneg _),
        ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at hreal
    have ht_ineq : t * ((1 - t) * (W + H) + t) ≤ t * ((2 - t) * (volume K).toReal) := by nlinarith
    exact le_of_mul_le_mul_left ht_ineq ht0
  have h2area : W + H ≤ 2 * (volume K).toReal := by
    by_contra hlt
    push Not at hlt
    let δ : ℝ := W + H - 2 * (volume K).toReal
    have hδ : 0 < δ := by linarith
    let t : ℝ := min (1 / 2) (δ / (2 * (W + H)))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have htle : t ≤ δ / (2 * (W + H)) := min_le_right _ _
    have htWH : t * (W + H) ≤ δ / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (W + H))).mp htle
      linarith
    have hst := hstep t ht0 ht1
    have harea0 : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
    nlinarith
  have hsq : (Real.sqrt 2) ^ 2 ≤ ((volume K).toReal) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (W - H)]
  nlinarith [Real.sqrt_nonneg 2, ENNReal.toReal_nonneg (a := volume K)]

private lemma attainment_sqrt2 :
    let p : ℝ × ℝ := (0, 0)
    let u : ℝ × ℝ := (1, 0)
    let v : ℝ × ℝ := (0, 1)
    let a : ℝ × ℝ := (0, 0)
    let b : ℝ × ℝ := (Real.sqrt 2, 0)
    let c : ℝ × ℝ := (0, Real.sqrt 2)
    volume (OMA.S_mo_357041.parallelogram p u v) = 1 ∧
    volume (OMA.S_mo_357041.triangle a b c) = 1 ∧
    (volume (convexHull ℝ (OMA.S_mo_357041.parallelogram p u v ∪ OMA.S_mo_357041.triangle a b c))).toReal =
      Real.sqrt 2 := by
  intro p u v a b c
  have hP : volume (OMA.S_mo_357041.parallelogram p u v) = 1 := by
    rw [volume_parallelogram]; norm_num [u, v]
  have hT : volume (OMA.S_mo_357041.triangle a b c) = 1 := by
    rw [volume_triangle]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp [a, b, c, hsq]
  refine ⟨hP, hT, ?_⟩
  let s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt1 : 1 < s2 := by nlinarith
  let K : Set (ℝ × ℝ) :=
    convexHull ℝ (OMA.S_mo_357041.parallelogram p u v ∪ OMA.S_mo_357041.triangle a b c)
  let T₁ : Set (ℝ × ℝ) := OMA.S_mo_357041.triangle (0, 0) (1, 1) (0, s2)
  let T₂ : Set (ℝ × ℝ) := OMA.S_mo_357041.triangle (0, 0) (s2, 0) (1, 1)
  have hK_eq : K = T₁ ∪ T₂ := by
    let S₀ : Set (ℝ × ℝ) :=
      {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (s2 - 1) * q.1 + q.2 ≤ s2 ∧ q.1 + (s2 - 1) * q.2 ≤ s2}
    have hK_sub_S₀ : K ⊆ S₀ := by
      refine convexHull_min ?_ ?_
      · rintro q (hq | hq)
        · rw [parallelogram_eq_image] at hq
          rcases hq with ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
          simp only [p, u, v, linMap2, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_mk, smul_eq_mul,
            mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add, S₀, Set.mem_ofPred_eq]
          exact ⟨hx0, hy0, by nlinarith, by nlinarith⟩
        · rw [triangle_eq_image] at hq
          rcases hq with ⟨⟨x, y⟩, ⟨hx0, hy0, hxy⟩, rfl⟩
          dsimp only at hx0 hy0 hxy
          have h1 : (a + linMap2 (b - a) (c - a) (x, y)).1 = x * s2 := by
            simp [a, b, c, linMap2, s2]
          have h2 : (a + linMap2 (b - a) (c - a) (x, y)).2 = y * s2 := by
            simp [a, b, c, linMap2, s2]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [h1]; exact mul_nonneg hx0 hs2_pos.le
          · rw [h2]; exact mul_nonneg hy0 hs2_pos.le
          · rw [h1, h2]; nlinarith
          · rw [h1, h2]; nlinarith
      · intro q₁ hq₁ q₂ hq₂ α β hα hβ hαβ
        have h1 : (α • q₁ + β • q₂).1 = α * q₁.1 + β * q₂.1 := rfl
        have h2 : (α • q₁ + β • q₂).2 = α * q₁.2 + β * q₂.2 := rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [h1]; nlinarith [hq₁.1, hq₂.1]
        · rw [h2]; nlinarith [hq₁.2.1, hq₂.2.1]
        · rw [h1, h2]; nlinarith [hq₁.2.2.1, hq₂.2.2.1]
        · rw [h1, h2]; nlinarith [hq₁.2.2.2, hq₂.2.2.2]
    have hS₀_sub_U : S₀ ⊆ T₁ ∪ T₂ := by
      rintro ⟨x, y⟩ ⟨hx0, hy0, h1, h2⟩
      rcases le_total x y with hxy | hyx
      · left
        dsimp only [T₁]
        rw [triangle_eq_image]
        refine ⟨(x, (y - x) / s2), ⟨hx0, div_nonneg (by linarith) hs2_pos.le, ?_⟩, ?_⟩
        · have heq : x + (y - x) / s2 = (x * s2 + (y - x)) / s2 := by field_simp [hs2_pos.ne']
          rw [heq, div_le_one hs2_pos]
          nlinarith
        · ext
          · simp [linMap2]
          · dsimp only [linMap2, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sub, sub_zero,
              Prod.smul_snd, Prod.snd_add, smul_eq_mul]
            field_simp [hs2_pos.ne']
            ring
      · right
        dsimp only [T₂]
        rw [triangle_eq_image]
        refine ⟨((x - y) / s2, y), ⟨div_nonneg (by linarith) hs2_pos.le, hy0, ?_⟩, ?_⟩
        · have heq : (x - y) / s2 + y = (x - y + y * s2) / s2 := by field_simp [hs2_pos.ne']
          rw [heq, div_le_one hs2_pos]
          nlinarith
        · ext
          · dsimp only [linMap2, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, sub_zero,
              Prod.smul_fst, Prod.fst_add, smul_eq_mul]
            field_simp [hs2_pos.ne']
            ring
          · simp [linMap2]
    have hU_sub_K : T₁ ∪ T₂ ⊆ K := by
      have h00 : ((0 : ℝ), (0 : ℝ)) ∈ K :=
        subset_convexHull ℝ _ (Or.inl ⟨0, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp [p, u, v]⟩)
      have h11 : ((1 : ℝ), (1 : ℝ)) ∈ K :=
        subset_convexHull ℝ _ (Or.inl ⟨1, 1, by norm_num, le_rfl, by norm_num, le_rfl, by simp [p, u, v]⟩)
      have hbK : (s2, (0 : ℝ)) ∈ K :=
        subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _ (by simp [b, s2])))
      have hcK : ((0 : ℝ), s2) ∈ K :=
        subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _ (by simp [c, s2])))
      rintro q (hq | hq)
      · exact convexHull_min (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                                 rcases hx with rfl | rfl | rfl <;> assumption) (convex_convexHull ℝ _) hq
      · exact convexHull_min (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                                 rcases hx with rfl | rfl | rfl <;> assumption) (convex_convexHull ℝ _) hq
    exact le_antisymm (hK_sub_S₀.trans hS₀_sub_U) hU_sub_K
  have hT₁_vol : volume T₁ = ENNReal.ofReal (s2 / 2) := by
    rw [volume_triangle]; simp [abs_of_pos hs2_pos]
  have hT₂_vol : volume T₂ = ENNReal.ofReal (s2 / 2) := by
    rw [volume_triangle]; simp [abs_of_pos hs2_pos]
  have hinter_zero : volume (T₁ ∩ T₂) = 0 := by
    have hsub : T₁ ∩ T₂ ⊆ {q : ℝ × ℝ | q.1 = q.2} := by
      rintro ⟨x, y⟩ ⟨h1, h2⟩
      dsimp only [T₁, T₂] at h1 h2
      rw [triangle_eq_image] at h1 h2
      rcases h1 with ⟨⟨α₁, β₁⟩, ⟨hα₁, hβ₁, _⟩, heq₁⟩
      rcases h2 with ⟨⟨α₂, β₂⟩, ⟨hα₂, hβ₂, _⟩, heq₂⟩
      dsimp only at hα₁ hβ₁ hα₂ hβ₂
      have hx1 : x = α₁ := by simpa [linMap2] using (congr_arg Prod.fst heq₁).symm
      have hy1 : y = α₁ + β₁ * s2 := by simpa [linMap2] using (congr_arg Prod.snd heq₁).symm
      have hx2 : x = α₂ * s2 + β₂ := by simpa [linMap2] using (congr_arg Prod.fst heq₂).symm
      have hy2 : y = β₂ := by simpa [linMap2] using (congr_arg Prod.snd heq₂).symm
      show x = y
      nlinarith
    have hdiag : volume {q : ℝ × ℝ | q.1 = q.2} = 0 := by
      have hm : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [Measure.volume_eq_prod, Measure.prod_apply hm]
      have hpt : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := fun x => by
        have hset : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by
          ext y; simp [eq_comm]
        rw [hset, Real.volume_singleton]
      simp_rw [hpt]
      simp
    exact measure_mono_null hsub hdiag
  have hmT₂ : MeasurableSet T₂ :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ)
      (Set.toFinite ({(0, 0), (s2, 0), (1, 1)} : Set (ℝ × ℝ)))).isClosed.measurableSet
  have hU : volume (T₁ ∪ T₂) = volume T₁ + volume T₂ := by
    have h := measure_union_add_inter (μ := volume) T₁ hmT₂
    rw [hinter_zero, add_zero] at h
    exact h
  have hK_vol : volume K = ENNReal.ofReal s2 := by
    rw [hK_eq, hU, hT₁_vol, hT₂_vol, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [hK_vol, ENNReal.toReal_ofReal hs2_pos.le]

end Mo357041Proof

open Mo357041Proof in
theorem OMA.solution : type_of% @OMA.S_mo_357041.main := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hP, hT, hK⟩ := attainment_sqrt2
    exact ⟨(0, 0), (1, 0), (0, 1), (0, 0), (Real.sqrt 2, 0), (0, Real.sqrt 2), hP, hT, hK.symm⟩
  · rintro r ⟨p, u, v, a, b, c, hP, hT, rfl⟩
    rw [volume_parallelogram] at hP
    have hdet_abs : |u.1 * v.2 - u.2 * v.1| = 1 := by
      have := congr_arg ENNReal.toReal hP
      rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_one] at this
      exact this
    let d : ℝ := u.1 * v.2 - u.2 * v.1
    have hd_ne : d ≠ 0 := by
      intro h0
      change |d| = 1 at hdet_abs
      rw [h0, abs_zero] at hdet_abs
      norm_num at hdet_abs
    let eL : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toLinearMap := linMap2 u v
        invFun := fun q => ((v.2 * q.1 - v.1 * q.2) / d, (-u.2 * q.1 + u.1 * q.2) / d)
        left_inv := fun q => by
          ext
          · dsimp only [linMap2, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
              Prod.fst_add, Prod.snd_add, smul_eq_mul]
            rw [show v.2 * (q.1 * u.1 + q.2 * v.1) - v.1 * (q.1 * u.2 + q.2 * v.2) = q.1 * d by
              dsimp only [d]; ring, mul_div_cancel_right₀ _ hd_ne]
          · dsimp only [linMap2, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
              Prod.fst_add, Prod.snd_add, smul_eq_mul]
            rw [show -u.2 * (q.1 * u.1 + q.2 * v.1) + u.1 * (q.1 * u.2 + q.2 * v.2) = q.2 * d by
              dsimp only [d]; ring, mul_div_cancel_right₀ _ hd_ne]
        right_inv := fun q => by
          ext
          · dsimp only [linMap2, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
              Prod.fst_add, Prod.snd_add, smul_eq_mul]
            rw [show (v.2 * q.1 - v.1 * q.2) / d * u.1 + (-u.2 * q.1 + u.1 * q.2) / d * v.1 =
                (q.1 * d) / d by
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]; congr 1; dsimp only [d]; ring,
              mul_div_cancel_right₀ _ hd_ne]
          · dsimp only [linMap2, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
              Prod.fst_add, Prod.snd_add, smul_eq_mul]
            rw [show (v.2 * q.1 - v.1 * q.2) / d * u.2 + (-u.2 * q.1 + u.1 * q.2) / d * v.2 =
                (q.2 * d) / d by
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]; congr 1; dsimp only [d]; ring,
              mul_div_cancel_right₀ _ hd_ne] }
    let eA : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
      (AffineEquiv.constVAdd ℝ (ℝ × ℝ) (-p)).trans eL.symm.toAffineEquiv
    have heA_apply : ∀ q : ℝ × ℝ, eA q = eL.symm (-p + q) := fun _ => rfl
    have heA_vol : ∀ S : Set (ℝ × ℝ), volume (eA '' S) = volume S := fun S => by
      have hcomp : eA '' S = (eL.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' ((-p + ·) '' S) := by
        ext q
        simp only [Set.mem_image, heA_apply]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨-p + x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      rw [hcomp, Measure.addHaar_image_linearMap]
      have hdet_inv : |(eL.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det| = 1 := by
        have hmul : (eL.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det * (eL : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det = 1 := by
          rw [← LinearMap.det_comp]
          have : (eL.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).comp (eL : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = LinearMap.id := by
            ext <;> simp
          rw [this, LinearMap.det_id]
        have h1 := congr_arg abs hmul
        rw [abs_mul, abs_one] at h1
        have h2 : |(eL : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det| = 1 := by
          change |(linMap2 u v).det| = 1
          rw [linMap2_det]
          exact hdet_abs
        rw [h2, mul_one] at h1
        exact h1
      rw [hdet_inv, ENNReal.ofReal_one, one_mul, volume_image_add_left]
    have hP_img : eA '' OMA.S_mo_357041.parallelogram p u v = unitSquare := by
      rw [parallelogram_eq_image]
      ext q
      simp only [Set.mem_image, heA_apply]
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        have : -p + (p + linMap2 u v r) = eL r := by
          rw [← add_assoc, neg_add_cancel, zero_add]; rfl
        rw [this, eL.symm_apply_apply]
        exact hr
      · intro hq
        refine ⟨p + linMap2 u v q, ⟨q, hq, rfl⟩, ?_⟩
        have : -p + (p + linMap2 u v q) = eL q := by
          rw [← add_assoc, neg_add_cancel, zero_add]; rfl
        rw [this, eL.symm_apply_apply]
    have hT_img : eA '' OMA.S_mo_357041.triangle a b c = OMA.S_mo_357041.triangle (eA a) (eA b) (eA c) := by
      dsimp only [OMA.S_mo_357041.triangle]
      change eA.toAffineMap '' convexHull ℝ {a, b, c} = _
      rw [AffineMap.image_convexHull]
      simp [Set.image_insert_eq, Set.image_singleton]
    have hT'_vol : volume (OMA.S_mo_357041.triangle (eA a) (eA b) (eA c)) = 1 := by
      rw [← hT_img, heA_vol, hT]
    have hK_img : eA '' convexHull ℝ (OMA.S_mo_357041.parallelogram p u v ∪ OMA.S_mo_357041.triangle a b c) =
        convexHull ℝ (unitSquare ∪ OMA.S_mo_357041.triangle (eA a) (eA b) (eA c)) := by
      change eA.toAffineMap '' convexHull ℝ _ = _
      rw [AffineMap.image_convexHull]
      change convexHull ℝ (eA '' (OMA.S_mo_357041.parallelogram p u v ∪ OMA.S_mo_357041.triangle a b c)) = _
      rw [Set.image_union, hP_img, hT_img]
    rw [← heA_vol (convexHull ℝ (OMA.S_mo_357041.parallelogram p u v ∪ OMA.S_mo_357041.triangle a b c)), hK_img]
    exact lower_bound_unit_square (eA a) (eA b) (eA c) hT'_vol
