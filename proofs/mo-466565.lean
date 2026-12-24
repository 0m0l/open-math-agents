import OMAStatements.S_mo_466565

open OMA.S_mo_466565
open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_466565

theorem law_ext {x y : Law} (h : x.μ = y.μ) : x = y := by
  cases x
  cases y
  cases h
  rfl

theorem hom_ext {A B : OverReal} {f g : Hom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

@[simp] theorem mean_dir (r : ℝ) : mean (dirac r) = r := by
  simp [mean, dirac]

@[simp] theorem sum_dir (r s : ℝ) : sum (dirac r) (dirac s) = dirac (r + s) := by
  apply law_ext
  exact Measure.dirac_conv_dirac r s

@[simp] theorem dil_dir (r s : ℝ) : dilate r (dirac s) = dirac (r * s) := by
  apply law_ext
  exact Measure.map_dirac' (by fun_prop) s

@[simp] theorem sum_zero (x : Law) : sum x (dirac 0) = x := by
  apply law_ext
  exact Measure.conv_dirac_zero x.μ

@[simp] theorem zero_sum (x : Law) : sum (dirac 0) x = x := by
  apply law_ext
  exact Measure.dirac_zero_conv x.μ

@[simp] theorem dil_one (x : Law) : dilate 1 x = x := by
  apply law_ext
  change x.μ.map (fun t : ℝ => 1 * t) = x.μ
  simp

theorem sum_assoc (x y z : Law) : sum (sum x y) z = sum x (sum y z) := by
  apply law_ext
  exact Measure.conv_assoc x.μ y.μ z.μ

theorem mean_sum (x y : Law) : mean (sum x y) = mean x + mean y :=
  laws.grade_add x y

noncomputable def u : Hom unit laws where
  toFun := dirac
  map_grade := mean_dir
  map_add := fun x y => (sum_dir x y).symm
  map_scale := fun r x => (dil_dir r x).symm

noncomputable def coin : Law where
  μ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)
  probability := ⟨by
    simp [Measure.smul_apply]
    exact ENNReal.inv_two_add_inv_two⟩
  integrable := by
    apply Integrable.smul_measure
    · exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
    · simp

theorem coin_fail : dilate 2 coin ≠ sum coin coin := by
  intro h
  have hm := congrArg (fun x : Law => x.μ {1}) h
  simp only [dilate, sum, coin] at hm
  rw [Measure.map_smul, Measure.map_add _ _ (by fun_prop),
    Measure.map_dirac' (by fun_prop), Measure.map_dirac' (by fun_prop),
    Measure.conv_smul_left, Measure.conv_smul_right,
    Measure.add_conv, Measure.conv_add, Measure.conv_add] at hm
  norm_num [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, Set.indicator] at hm
  rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one] at hm
  exact (by simp : (2 : ℝ≥0∞)⁻¹ ≠ 0) hm.symm

end OMA.P_mo_466565

open OMA.P_mo_466565

theorem OMA.solution : type_of% @OMA.S_mo_466565.main := by
  refine ⟨?_, ?_, ?_, u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    refine ⟨toUnit A, trivial, ?_⟩
    intro f _
    apply hom_ext
    exact f.map_grade
  · intro A B C f g
    refine ⟨pair f g, ⟨rfl, rfl⟩, ?_⟩
    intro h hh
    apply hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun k => k.toFun x) hh.1
    · exact congrArg (fun k => k.toFun x) hh.2
  · intro A B C D f g x y
    apply Subtype.ext
    apply Prod.ext
    · change f.toFun (A.scale (B.grade y) x) = C.scale (D.grade (g.toFun y)) (f.toFun x)
      rw [f.map_scale, g.map_grade]
    · change g.toFun (B.scale (A.grade x) y) = D.scale (C.grade (f.toFun x)) (g.toFun y)
      rw [g.map_scale, f.map_grade]
  · intro r
    rfl
  · refine ⟨?_, rfl, rfl, rfl, rfl⟩
    apply hom_ext
    exact mean_dir
  · intro x
    refine ⟨(sum x (dirac (-mean x)), mean x), ⟨?_, ?_⟩, ?_⟩
    · simp [mean_sum]
    · simp [sum_assoc]
    · rintro ⟨z,r⟩ ⟨hz, hx⟩
      have hr : mean x = r := by rw [hx, mean_sum, hz, mean_dir, zero_add]
      apply Prod.ext
      · change z = sum x (dirac (-mean x))
        rw [hr, hx, sum_assoc]
        simp
      · exact hr.symm
  · intro x
    constructor <;> apply Subtype.ext <;> apply Prod.ext
    · change dirac (mean x) = dilate (mean x) (dirac 1)
      simp
    · change x = dilate (mean (dirac 1)) x
      simp
    · change x = dilate (mean (dirac 1)) x
      simp
    · change dirac (mean x) = dilate (mean x) (dirac 1)
      simp
  · intro x hx
    apply Subtype.ext
    apply Prod.ext <;> change x = _ <;>
      simp [tensor, laws, diagonal, pair, identity, purePair, hx]
  · apply Subtype.ext
    apply Prod.ext <;> change dirac 1 = dilate (mean (dirac 1)) (dirac 1) <;> simp
  · intro z r hz
    apply Subtype.ext
    apply Prod.ext <;>
      change sum z (dirac r) = _ <;>
      simp [tensor, laws, diagonal, pair, identity, purePair, hz]
  · intro x r
    rfl
  · rintro ⟨t, ht, hadd⟩
    have h := hadd coin 1 1
    simp only [ht, dil_one] at h
    norm_num at h
    exact coin_fail h
