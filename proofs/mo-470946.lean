import OMAStatements.S_mo_470946
import Mathlib

-- Problem: Does every unit-area convex set in the plane contain a centrally symmetric hexagon of area 2/3? (MathOverflow 470946)
-- Statement: statements/mo-470946.lean (declaration OMA.S_mo_470946.main)
-- Yes: every planar convex body of area 1 contains an affinely regular hexagon of area exactly 2/3 (Besicovitch).
-- The body of the proof works in ℝ × ℝ; the last section carries it over to EuclideanSpace ℝ (Fin 2).

open Set Filter MeasureTheory Module

namespace Mo470946Ours

/-- The hexagon with center `c` and vertices `c ± u`, `c ± (u + v)`, `c ± v`. -/
def hexagon (c u v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {c + u, c + u + v, c + v, c - u, c - u - v, c - v}

/- Area formulas in affine coordinates, starting from the unit triangle. -/
private abbrev AreaPlane := ℝ × ℝ

private def closedRegion (s : Set ℝ) (f g : ℝ → ℝ) : Set AreaPlane :=
  {p | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)}

private theorem closedRegion_volume (s : Set ℝ) (f g : ℝ → ℝ)
    (hms : MeasurableSet s) (hf : Measurable f) (hg : Measurable g)
    (hfi : IntegrableOn f s) (hgi : IntegrableOn g s) (hle : ∀ x ∈ s, f x ≤ g x) :
    volume (closedRegion s f g) = ENNReal.ofReal (∫ x in s, (g-f) x) := by
  classical
  change (volume.prod volume) (closedRegion s f g) = _
  rw [← volume_regionBetween_eq_integral hfi hgi hms hle]
  unfold closedRegion
  rw [Measure.prod_apply (measurableSet_region_between_cc hf hg hms),
    Measure.prod_apply (measurableSet_regionBetween hf hg hms)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · change volume {y : ℝ | x ∈ s ∧ f x ≤ y ∧ y ≤ g x} =
      volume {y : ℝ | x ∈ s ∧ y ∈ Ioo (f x) (g x)}
    have he₁ : {y : ℝ | x∈s ∧ f x≤y ∧ y≤g x} = Icc (f x) (g x) := by ext y; simp [hx]
    have he₂ : {y : ℝ | x∈s ∧ y∈Ioo (f x) (g x)} = Ioo (f x) (g x) := by ext y; simp [hx]
    rw [he₁,he₂,Real.volume_Icc,Real.volume_Ioo]
  · change volume {y : ℝ | x ∈ s ∧ f x ≤ y ∧ y ≤ g x} =
      volume {y : ℝ | x ∈ s ∧ y ∈ Ioo (f x) (g x)}
    simp [hx]

private theorem simplex_combo_mem {K : Set AreaPlane} (hK : Convex ℝ K) {p q r : AreaPlane}
    (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a+b+c = 1) :
    a • p + b • q + c • r ∈ K := by
  by_cases hzero : a+b=0
  · have ea : a=0 := by linarith
    have eb : b=0 := by linarith
    have ec : c=1 := by linarith
    simpa [ea,eb,ec] using hr
  · have hpos : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hzero)
    have hrep : a/(a+b) + b/(a+b) = 1 := by rw [← add_div,div_self hzero]
    have hx := hK hp hq (div_nonneg ha hpos.le) (div_nonneg hb hpos.le) hrep
    have hy := hK hx hr hpos.le hc hsum
    have h₁ : (a+b)*(a/(a+b))=a := by field_simp
    have h₂ : (a+b)*(b/(a+b))=b := by field_simp
    simpa [smul_add,smul_smul,h₁,h₂] using hy

private def triangle (p q r : AreaPlane) : Set AreaPlane := convexHull ℝ {p,q,r}

private theorem triangle_of_barycentric {p q r : AreaPlane} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1) :
    a • p + b • q + c • r ∈ triangle p q r :=
  simplex_combo_mem (convex_convexHull _ _)
    (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp))
    (subset_convexHull _ _ (by simp)) ha hb hc hs

private theorem triangle_std_set : triangle 0 (1,0) (0,1) = closedRegion (Icc 0 1) 0 (fun x ↦ 1-x) := by
  apply subset_antisymm
  · unfold triangle
    let S : Set AreaPlane := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1-p.1}
    have hconv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx₁,hx₂,hx₃,hx₄⟩
      rcases hy with ⟨hy₁,hy₂,hy₃,hy₄⟩
      refine ⟨?_,?_,?_,?_⟩ <;>
        simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      · positivity
      · nlinarith only [mul_le_mul_of_nonneg_left hx₂ ha,mul_le_mul_of_nonneg_left hy₂ hb,hab]
      · positivity
      · nlinarith only [mul_le_mul_of_nonneg_left hx₄ ha,mul_le_mul_of_nonneg_left hy₄ hb,hab]
    have he : closedRegion (Icc 0 1) 0 (fun x ↦ 1-x) = S := by
      ext p
      simp [closedRegion,S,and_assoc]
    rw [he]
    exact convexHull_min (by rintro z (rfl | rfl | rfl) <;> norm_num [S]) hconv
  · rintro ⟨x,y⟩ ⟨⟨hx,hx₁⟩, hy, hxy⟩
    change 0 ≤ y at hy
    change y ≤ 1-x at hxy
    convert triangle_of_barycentric (p := (0 : AreaPlane)) (q := (1,0)) (r := (0,1))
      (a := 1-x-y) (b := x) (c := y) (by linarith) hx hy (by ring) using 1
    apply Prod.ext <;> simp

private theorem triangle_std_volume : volume (triangle (0 : AreaPlane) (1,0) (0,1)) = ENNReal.ofReal (1/2) := by
  rw [triangle_std_set, closedRegion_volume (Icc 0 1) 0 (fun x ↦ 1-x) measurableSet_Icc (by fun_prop) (by fun_prop)
    ((show Continuous (fun _ : ℝ ↦ (0:ℝ)) by fun_prop).integrableOn_Icc)
    ((show Continuous (fun x : ℝ ↦ 1-x) by fun_prop).integrableOn_Icc)
    (by intro x hx; change 0 ≤ 1-x; linarith [hx.2])]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
  have hf : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 := continuous_id.intervalIntegrable _ _
  have hg : IntervalIntegrable (fun _ : ℝ ↦ (1:ℝ)) volume 0 1 := continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hg hf, intervalIntegral.integral_const, integral_id]
  norm_num

private noncomputable def fromColumns (u v : AreaPlane) : AreaPlane →ₗ[ℝ] AreaPlane :=
  Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) !![u.1,v.1;u.2,v.2]

private theorem fromColumns_apply (u v p : AreaPlane) :
    fromColumns u v p = (u.1*p.1+v.1*p.2,u.2*p.1+v.2*p.2) := by
  exact Matrix.toLin_finTwoProd_apply _ _ _ _ _

private theorem fromColumns_det (u v : AreaPlane) :
    (fromColumns u v).det = u.1*v.2-u.2*v.1 := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ)]
  simp [fromColumns, Matrix.det_fin_two_of, mul_comm]

private noncomputable def chartMap (c u v : AreaPlane) : AreaPlane →ᵃ[ℝ] AreaPlane :=
  (AffineMap.const ℝ AreaPlane c) + (fromColumns u v).toAffineMap

private theorem chartMap_apply (c u v p : AreaPlane) :
    chartMap c u v p = c + fromColumns u v p := rfl

private theorem chartMap_volume (c u v : AreaPlane) (s : Set AreaPlane) :
    volume (chartMap c u v '' s) = ENNReal.ofReal |u.1*v.2-u.2*v.1| * volume s := by
  have he : chartMap c u v '' s = (fun z : AreaPlane ↦ c+z) '' (fromColumns u v '' s) := by
    rw [Set.image_image]
    rfl
  have htrans (A : Set AreaPlane) : (fun z ↦ c+z) '' A = (fun z ↦ -c+z) ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      simpa using hw
    · intro hz
      exact ⟨-c+z,hz,by simp⟩
  rw [he, htrans, measure_preimage_add, Measure.addHaar_image_linearMap, fromColumns_det]

private theorem chartMap_triangle (c u v : AreaPlane) :
    chartMap c u v '' triangle 0 (1,0) (0,1) = triangle c (c+u) (c+v) := by
  unfold triangle
  rw [AffineMap.image_convexHull]
  simp only [image_insert_eq,image_singleton,chartMap_apply,fromColumns_apply]
  congr 1
  apply Set.ext
  intro x
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one, zero_add, add_zero]
  change (x∈{c+0,c+u,c+v}) ↔ _
  simp

private theorem triangle_volume (p q r : AreaPlane) :
    volume (triangle p q r) = ENNReal.ofReal |(q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)| *
      ENNReal.ofReal (1/2) := by
  have he := chartMap_triangle p (q-p) (r-p)
  rw [add_sub_cancel,add_sub_cancel] at he
  rw [← he, chartMap_volume, triangle_std_volume]
  rfl


private noncomputable def turn : AreaPlane ≃ₗ[ℝ] AreaPlane where
  toFun p := (p.1-p.2,p.1)
  invFun p := (p.2,p.2-p.1)
  left_inv p := by apply Prod.ext <;> simp
  right_inv p := by apply Prod.ext <;> simp
  map_add' p q := by apply Prod.ext <;> simp <;> ring
  map_smul' a p := by apply Prod.ext <;> simp [smul_eq_mul] <;> ring

private theorem turn_apply (p : AreaPlane) : turn p = (p.1-p.2,p.1) := rfl

private theorem turn_volume (s : Set AreaPlane) : volume (turn '' s) = volume s := by
  have he : (turn : AreaPlane →ₗ[ℝ] AreaPlane) = fromColumns (1,1) (-1,0) := by
    apply LinearMap.ext
    intro p
    change turn p = _
    rw [turn_apply,fromColumns_apply]
    norm_num
    rfl
  change volume ((turn : AreaPlane →ₗ[ℝ] AreaPlane) '' s) = volume s
  rw [he, Measure.addHaar_image_linearMap, fromColumns_det]
  norm_num

private def normHex : Set AreaPlane := hexagon 0 (1,0) (0,1)

private def normSlabs : Set AreaPlane :=
  {p | -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ -1 ≤ p.1-p.2 ∧ p.1-p.2 ≤ 1}

private def unitSquare : Set AreaPlane := Icc 0 1 ×ˢ Icc 0 1

private def square2 : Set AreaPlane := turn '' (turn '' unitSquare)

private def square4 : Set AreaPlane := turn '' (turn '' square2)

private theorem square2_coord : square2 = {p : AreaPlane | p.1 ∈ Icc (-1) 0 ∧ p.2-p.1 ∈ Icc 0 1} := by
  rw [square2,image_image]
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    change x.1 ∈ Icc 0 1 ∧ x.2 ∈ Icc 0 1 at hx
    simp only [turn_apply,mem_setOf_eq,Prod.fst,Prod.snd,mem_Icc] at *
    rcases hx with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨hx,hy⟩
    refine ⟨(p.2-p.1,-p.1),⟨hy,⟨by linarith [hx.2],by linarith [hx.1]⟩⟩,?_⟩
    apply Prod.ext <;> simp [turn_apply] <;> ring

private theorem square4_coord : square4 = {p : AreaPlane | p.2 ∈ Icc (-1) 0 ∧ p.1-p.2 ∈ Icc 0 1} := by
  rw [square4,square2_coord,image_image]
  ext p
  constructor
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    simp only [turn_apply,mem_setOf_eq,Prod.fst,Prod.snd,mem_Icc]
    exact ⟨⟨by linarith [hy.2],by linarith [hy.1]⟩,⟨by linarith [hx.2],by linarith [hx.1]⟩⟩
  · rintro ⟨hx,hy⟩
    refine ⟨(p.2-p.1,-p.1),⟨⟨by linarith [hy.2],by linarith [hy.1]⟩,
      ⟨by linarith [hx.2],by linarith [hx.1]⟩⟩,?_⟩
    apply Prod.ext <;> simp [turn_apply] <;> ring

private theorem normSlabs_split : normSlabs = unitSquare ∪ square2 ∪ square4 := by
  rw [square2_coord,square4_coord]
  ext p
  simp only [normSlabs, unitSquare, mem_setOf_eq, mem_union, mem_prod, mem_Icc]
  constructor
  · rintro ⟨hx₀,hx₁,hy₀,hy₁,hd₀,hd₁⟩
    by_cases hx : 0 ≤ p.1 <;> by_cases hy : 0 ≤ p.2 <;> by_cases hd : p.1 ≤ p.2
    all_goals first
      | exact Or.inl (Or.inl ⟨⟨hx,hx₁⟩,⟨hy,hy₁⟩⟩)
      | exact Or.inl (Or.inr ⟨⟨hx₀,by linarith⟩,⟨by linarith,by linarith⟩⟩)
      | exact Or.inr ⟨⟨hy₀,by linarith⟩,⟨by linarith,by linarith⟩⟩
      | exfalso; linarith
  · rintro ((⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩ | ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩) | ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩) <;>
      exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

private theorem normHex_vertices :
    hexagon (0 : AreaPlane) (1,0) (0,1) = convexHull ℝ {(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)} := by
  unfold hexagon
  congr 1
  ext x
  simp only [zero_add,zero_sub,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.neg_mk,add_zero,zero_add,sub_zero,
    zero_sub,neg_zero]

private theorem normHex_turn : turn '' normHex = normHex := by
  unfold normHex
  rw [normHex_vertices]
  change (turn : AreaPlane →ₗ[ℝ] AreaPlane) '' _ = _
  rw [LinearMap.image_convexHull]
  congr 1
  ext z
  simp only [image_insert_eq,image_singleton,LinearEquiv.coe_coe,turn_apply]
  norm_num only [sub_zero,zero_sub,sub_self,neg_zero,sub_neg_eq_add,neg_add_cancel]
  simp [or_assoc,or_left_comm,or_comm]

private theorem normSlabs_hex : normSlabs = normHex := by
  apply subset_antisymm
  · have h₁ : unitSquare ⊆ normHex := by
      rintro ⟨x,y⟩ ⟨⟨hx,hx₁⟩,⟨hy,hy₁⟩⟩
      have use (a b c : AreaPlane) (ha : a ∈ normHex) (hb : b ∈ normHex) (hc : c ∈ normHex)
          (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u+v+w=1) :
          u • a + v • b + w • c ∈ normHex :=
        simplex_combo_mem (convex_convexHull _ _) ha hb hc hu hv hw hs
      have hv (p : AreaPlane) (hp : p ∈ ({(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)} : Set AreaPlane)) :
          p ∈ normHex := by
        unfold normHex
        rw [normHex_vertices]
        exact subset_convexHull _ _ hp
      have hzero : (0 : AreaPlane) ∈ normHex := by
        have h := (show Convex ℝ normHex from convex_convexHull _ _)
          (hv (1,0) (by simp)) (hv (-1,0) (by simp))
          (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
        convert h using 1
        apply Prod.ext <;> norm_num
      rcases le_total y x with h | h
      · convert use (1,0) (1,1) 0 (hv _ (by simp)) (hv _ (by simp)) hzero (x-y) y (1-x)
          (by linarith) hy (by linarith) (by ring) using 1
        apply Prod.ext <;> simp [Prod.smul_mk,smul_eq_mul] <;> ring
      · convert use (0,1) (1,1) 0 (hv _ (by simp)) (hv _ (by simp)) hzero (y-x) x (1-y)
          (by linarith) hx (by linarith) (by ring) using 1
        apply Prod.ext <;> simp [Prod.smul_mk,smul_eq_mul] <;> ring
    have h₂ : square2 ⊆ normHex := by
      unfold square2
      simpa only [normHex_turn] using image_mono (f := turn) (image_mono (f := turn) h₁)
    have h₄ : square4 ⊆ normHex := by
      unfold square4
      simpa only [normHex_turn] using image_mono (f := turn) (image_mono (f := turn) h₂)
    rw [normSlabs_split]
    exact union_subset (union_subset h₁ h₂) h₄
  · unfold normHex
    rw [normHex_vertices]
    apply convexHull_min
    · rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num [normSlabs]
    · intro p hp q hq a b ha hb hab
      rcases hp with ⟨hp₁,hp₂,hp₃,hp₄,hp₅,hp₆⟩
      rcases hq with ⟨hq₁,hq₂,hq₃,hq₄,hq₅,hq₆⟩
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · nlinarith only [mul_le_mul_of_nonneg_left hp₁ ha,mul_le_mul_of_nonneg_left hq₁ hb,hab]
      · nlinarith only [mul_le_mul_of_nonneg_left hp₂ ha,mul_le_mul_of_nonneg_left hq₂ hb,hab]
      · nlinarith only [mul_le_mul_of_nonneg_left hp₃ ha,mul_le_mul_of_nonneg_left hq₃ hb,hab]
      · nlinarith only [mul_le_mul_of_nonneg_left hp₄ ha,mul_le_mul_of_nonneg_left hq₄ hb,hab]
      · nlinarith only [mul_le_mul_of_nonneg_left hp₅ ha,mul_le_mul_of_nonneg_left hq₅ hb,hab]
      · nlinarith only [mul_le_mul_of_nonneg_left hp₆ ha,mul_le_mul_of_nonneg_left hq₆ hb,hab]


private theorem null_vertical : volume {p : AreaPlane | p.1 = 0} = 0 := by
  have h : {p : AreaPlane | p.1=0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by ext p; simp
  rw [h]
  change (volume.prod volume) (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = _
  rw [Measure.prod_prod]
  simp

private theorem null_horizontal : volume {p : AreaPlane | p.2 = 0} = 0 := by
  have h : {p : AreaPlane | p.2=0} = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by ext p; simp
  rw [h]
  change (volume.prod volume) ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = _
  rw [Measure.prod_prod]
  simp

private theorem null_diag : volume {p : AreaPlane | p.1=p.2} = 0 := by
  rw [← turn_volume {p : AreaPlane | p.1=p.2}]
  refine measure_mono_null ?_ null_vertical
  rintro _ ⟨p,hp,rfl⟩
  change p.1-p.2 = 0
  exact sub_eq_zero.mpr hp

/- The three parallelograms partition the normalized hexagon up to null sets. -/
private theorem normHex_volume : volume normHex = 3 := by
  rw [← normSlabs_hex,normSlabs_split]
  have hs : volume unitSquare = 1 := by
    change (volume.prod volume) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) = _
    rw [Measure.prod_prod]
    simp
  have hm₂ : MeasurableSet square2 := by
    rw [square2_coord]
    exact (measurable_fst measurableSet_Icc).inter ((measurable_snd.sub measurable_fst) measurableSet_Icc)
  have hm₄ : MeasurableSet square4 := by
    rw [square4_coord]
    exact (measurable_snd measurableSet_Icc).inter ((measurable_fst.sub measurable_snd) measurableSet_Icc)
  have h₂ : volume (unitSquare ∩ square2) = 0 := by
    refine measure_mono_null ?_ null_vertical
    rw [square2_coord]
    rintro p ⟨hp,hq⟩
    exact le_antisymm hq.1.2 hp.1.1
  have h₁₄ : volume (unitSquare ∩ square4) = 0 := by
    refine measure_mono_null ?_ null_horizontal
    rw [square4_coord]
    rintro p ⟨hp,hq⟩
    exact le_antisymm hq.1.2 hp.2.1
  have h₂₄ : volume (square2 ∩ square4) = 0 := by
    refine measure_mono_null ?_ null_diag
    rw [square2_coord,square4_coord]
    rintro p ⟨hp,hq⟩
    have hxy := hp.2.1
    have hyx := hq.2.1
    change p.1=p.2
    linarith
  have h₄ : volume ((unitSquare ∪ square2) ∩ square4) = 0 := by
    rw [union_inter_distrib_right]
    exact measure_union_null h₁₄ h₂₄
  have hsum₁ := measure_union_add_inter (μ := (volume : Measure AreaPlane)) unitSquare hm₂
  have hsum₂ := measure_union_add_inter (μ := (volume : Measure AreaPlane)) (unitSquare ∪ square2) hm₄
  rw [h₂, add_zero] at hsum₁
  rw [h₄, add_zero, hsum₁] at hsum₂
  rw [hsum₂]
  unfold square4 square2
  rw [turn_volume,turn_volume,turn_volume,turn_volume,turn_volume,turn_volume,hs]
  norm_num

private def cornerSet : Set AreaPlane := {(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)}

private theorem cornerSet_turn : turn '' cornerSet = cornerSet := by
  unfold cornerSet
  ext z
  simp only [image_insert_eq,image_singleton,turn_apply]
  norm_num only [sub_zero,zero_sub,sub_self,neg_zero,sub_neg_eq_add,neg_add_cancel]
  simp [or_assoc,or_left_comm,or_comm]

private theorem cornerSet_rotate {K : Set AreaPlane} (h : cornerSet ⊆ frontier K) :
    cornerSet ⊆ frontier (turn '' K) := by
  have he := turn.toContinuousLinearEquiv.toHomeomorph.image_frontier K
  change turn '' frontier K = frontier (turn '' K) at he
  rw [← he, ← cornerSet_turn]
  exact image_mono h

private theorem dual_coordinates (f : StrongDual ℝ AreaPlane) (p : AreaPlane) :
    f p = p.1*f (1,0) + p.2 * f (0,1) := by
  have he : p.1 • ((1,0) : AreaPlane) + p.2 • ((0,1) : AreaPlane) = p := by
    apply Prod.ext <;> simp [smul_eq_mul]
  calc
    f p = f (p.1 • ((1,0) : AreaPlane) + p.2 • ((0,1) : AreaPlane)) := congrArg f he.symm
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

/- At each vertex, a supporting line controls the sum of the two adjacent caps. -/
private theorem canonical_support {K : Set AreaPlane} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) (hc : cornerSet ⊆ frontier K) (hclosed : IsClosed K) :
    ∃ κ ∈ Icc (0:ℝ) 1, ∀ p ∈ K, p.1-1 ≤ κ*p.2 := by
  have hv (p : AreaPlane) (hp : p ∈ cornerSet) : p ∈ K :=
    hclosed.closure_eq ▸ frontier_subset_closure (hc hp)
  obtain ⟨f,hf,hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point hK
    (show ((1,0) : AreaPlane) ∉ interior K from (hc (by simp [cornerSet] : ((1,0) : AreaPlane) ∈ cornerSet)).2) hint
  let a := f (1,0)
  let b := -f (0,1)
  have hfb : f (0,1) = -b := by simp [b]
  have hb : 0 ≤ b := by
    have h := hmax (1,1) (hv _ (by simp [cornerSet]))
    rw [dual_coordinates,hfb] at h
    change 1*a+1*(-b) ≤ a at h
    linarith
  have hba : b ≤ a := by
    have h := hmax (0,-1) (hv _ (by simp [cornerSet]))
    rw [dual_coordinates,hfb] at h
    change 0*a+(-1)*(-b) ≤ a at h
    linarith
  have ha : 0 < a := lt_of_le_of_ne (hb.trans hba) (fun he ↦ by
    apply hf
    apply ContinuousLinearMap.ext
    intro p
    rw [dual_coordinates]
    have hz : b=0 := by linarith
    change p.1*a+p.2*f (0,1)=0
    rw [hfb]
    simp [he.symm,hz])
  refine ⟨b/a,⟨div_nonneg hb ha.le,(div_le_one ha).mpr hba⟩,fun p hp ↦ ?_⟩
  have h := hmax p hp
  rw [dual_coordinates,hfb] at h
  change p.1*a+p.2*(-b) ≤ a at h
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith

private theorem canonical_cap_y_upper {K : Set AreaPlane} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) (hc : cornerSet ⊆ frontier K) (hclosed : IsClosed K)
    {z : AreaPlane} (hz : z ∈ K) (hx : 1 < z.1) : z.2 ≤ 1 := by
  have hv (p : AreaPlane) (hp : p ∈ cornerSet) : p ∈ K :=
    hclosed.closure_eq ▸ frontier_subset_closure (hc hp)
  obtain ⟨f,hf,hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point hK
    (show ((1,1) : AreaPlane) ∉ interior K from (hc (by simp [cornerSet] : ((1,1) : AreaPlane) ∈ cornerSet)).2) hint
  let a := f (1,0)
  let b := f (0,1)
  have h11 : f (1,1) = a+b := by rw [dual_coordinates]; change 1*a+1*b=a+b; ring
  have ha : 0 ≤ a := by have hh := hmax (0,1) (hv _ (by simp [cornerSet])); rw [h11] at hh; change b≤a+b at hh; linarith
  have hb : 0 ≤ b := by have hh := hmax (1,0) (hv _ (by simp [cornerSet])); rw [h11] at hh; change a≤a+b at hh; linarith
  have hne : 0 < a ∨ 0 < b := by
    by_contra! h
    apply hf
    apply ContinuousLinearMap.ext
    intro p
    rw [dual_coordinates]
    have ha' : a=0 := by linarith [h.1]
    have hb' : b=0 := by linarith [h.2]
    change p.1*a+p.2*b=0
    simp [ha',hb']
  by_contra! hy
  have h := hmax _ hz
  rw [dual_coordinates,h11] at h
  change z.1*a+z.2*b ≤ a+b at h
  rcases hne with hap | hbp
  · nlinarith only [h,mul_pos (sub_pos.mpr hx) hap,mul_nonneg (sub_nonneg.mpr hy.le) hb]
  · nlinarith only [h,mul_nonneg (sub_nonneg.mpr hx.le) ha,mul_pos (sub_pos.mpr hy) hbp]

private def rightCap (K : Set AreaPlane) : Set AreaPlane := {p ∈ K | 1 < p.1}

private theorem canonical_cap_pair {K : Set AreaPlane} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) (hc : cornerSet ⊆ frontier K) (hclosed : IsClosed K) :
    volume (rightCap K) + volume (rightCap (turn '' K)) ≤ ENNReal.ofReal (1/2) := by
  obtain ⟨κ,hκ,hsupp⟩ := canonical_support hK hint hc hclosed
  let K' := turn '' K
  have hcv' : Convex ℝ K' := hK.linear_image (turn : AreaPlane →ₗ[ℝ] AreaPlane)
  have hi' : (interior K').Nonempty := by
    change (interior (turn.toContinuousLinearEquiv.toHomeomorph '' K)).Nonempty
    rw [← Homeomorph.image_interior]
    exact hint.image _
  have hf' : cornerSet ⊆ frontier K' := cornerSet_rotate hc
  have hclose' : IsClosed K' := turn.toContinuousLinearEquiv.toHomeomorph.isClosedMap _ hclosed
  obtain ⟨τ,hτ,hsupp'⟩ := canonical_support hcv' hi' hf' hclose'
  have cap_lower (p : AreaPlane) (hp : p ∈ rightCap K') : p.1-1 ≤ p.2 := by
    have h := hsupp' p hp.1
    have hy : 0 ≤ p.2 := by
      by_contra! hn
      have hh := mul_nonpos_of_nonneg_of_nonpos hτ.1 hn.le
      linarith [hp.2]
    exact h.trans (mul_le_of_le_one_left hy hτ.2)
  have boundA : volume (rightCap K) ≤ ENNReal.ofReal (κ/2) := by
    by_cases hzero : κ = 0
    · have he : rightCap K = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hh := hsupp _ hp.1
        rw [hzero,zero_mul] at hh
        have hh' := hp.2
        linarith
      simp [he]
    · have hκp : 0 < κ := lt_of_le_of_ne hκ.1 (Ne.symm hzero)
      refine (measure_mono (t := triangle (1,0) (1,1) (1+κ,1)) ?_).trans_eq ?_
      · intro p hp
        have h := hsupp p hp.1
        have hy := canonical_cap_y_upper hK hint hc hclosed hp.1 hp.2
        let t := (p.1-1)/κ
        have ht : 0 < t := div_pos (sub_pos.mpr hp.2) hκp
        have htκ : t*κ = p.1-1 := div_mul_cancel₀ _ hzero
        have hty : t ≤ p.2 := (div_le_iff₀ hκp).mpr (by rwa [mul_comm] at h)
        have hmem := triangle_of_barycentric (p := (1,0)) (q := (1,1)) (r := (1+κ,1))
          (a := 1-p.2) (b := p.2-t) (c := t) (by linarith) (by linarith) ht.le (by ring)
        convert hmem using 1
        apply Prod.ext <;> simp [Prod.smul_mk,smul_eq_mul] <;> linarith [htκ]
      · rw [triangle_volume]
        have hd : |((1:ℝ)-1)*(1-0)-(1-0)*(1+κ-1)| = κ := by
          have he : ((1:ℝ)-1)*(1-0)-(1-0)*(1+κ-1) = -κ := by ring
          rw [he,abs_neg,abs_of_nonneg hκ.1]
        change ENNReal.ofReal |((1:ℝ)-1)*(1-0)-(1-0)*(1+κ-1)| * ENNReal.ofReal (1/2) = _
        rw [hd, ← ENNReal.ofReal_mul hκ.1]
        congr 1
        ring
  have boundB : volume (rightCap K') ≤ ENNReal.ofReal ((1-κ)/2) := by
    have supportB (p : AreaPlane) (hp : p ∈ K') : κ*(p.1-1) ≤ (1-κ)*(1-p.2) := by
      obtain ⟨z,hz,rfl⟩ := hp
      have h := hsupp z hz
      simp only [turn_apply]
      linarith
    by_cases hone : κ = 1
    · have he : rightCap K' = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hh := supportB p hp.1
        rw [hone] at hh
        have hh' := hp.2
        linarith
      simp [he]
    · have hpos : 0 < 1-κ := sub_pos.mpr (lt_of_le_of_ne hκ.2 hone)
      refine (measure_mono (t := triangle (1,0) (1,1) (2-κ,1-κ)) ?_).trans_eq ?_
      · intro p hp
        have hy := cap_lower _ hp
        have h := supportB p hp.1
        let t := (p.1-1)/(1-κ)
        have ht : 0 < t := div_pos (sub_pos.mpr hp.2) hpos
        have hty : t*(1-κ) = p.1-1 := div_mul_cancel₀ _ hpos.ne'
        have htκ : t*κ ≤ 1-p.2 := by
          change (p.1-1)/(1-κ)*κ ≤ 1-p.2
          rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
          simpa only [mul_comm κ, mul_comm (1-p.2)] using h
        have hmem := triangle_of_barycentric (p := (1,0)) (q := (1,1)) (r := (2-κ,1-κ))
          (a := 1-p.2-t*κ) (b := p.2-(p.1-1)) (c := t)
          (by linarith) (by linarith) ht.le (by linarith [hty])
        convert hmem using 1
        apply Prod.ext <;> simp [Prod.smul_mk,smul_eq_mul] <;> linarith [hty]
      · rw [triangle_volume]
        have hd : |((1:ℝ)-1)*(1-κ-0)-(1-0)*(2-κ-1)| = 1-κ := by
          have he : ((1:ℝ)-1)*(1-κ-0)-(1-0)*(2-κ-1) = -(1-κ) := by ring
          rw [he,abs_neg,abs_of_pos hpos]
        change ENNReal.ofReal |((1:ℝ)-1)*(1-κ-0)-(1-0)*(2-κ-1)| * ENNReal.ofReal (1/2) = _
        rw [hd, ← ENNReal.ofReal_mul hpos.le]
        congr 1
        ring
  refine (add_le_add boundA boundB).trans_eq ?_
  rw [← ENNReal.ofReal_add (div_nonneg hκ.1 (by norm_num : (0:ℝ) ≤ 2)) (by linarith [hκ.2] : 0 ≤ (1-κ)/2)]
  congr 1
  ring


private theorem canonical_area_bound {K : Set AreaPlane} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) (hc : cornerSet ⊆ frontier K) (hclosed : IsClosed K) :
    volume K ≤ ENNReal.ofReal (9/2) := by
  let S : ℕ → Set AreaPlane := Nat.rec K (fun _ L ↦ turn '' L)
  have step (n : ℕ) : S (n+1) = turn '' S n := rfl
  have hconv : ∀ n, Convex ℝ (S n) := by
    intro n
    induction n with
    | zero => exact hK
    | succ n ih => exact ih.linear_image (turn : AreaPlane →ₗ[ℝ] AreaPlane)
  have hinter : ∀ n, (interior (S n)).Nonempty := by
    intro n
    induction n with
    | zero => exact hint
    | succ n ih =>
      change (interior (turn.toContinuousLinearEquiv.toHomeomorph '' S n)).Nonempty
      rw [← Homeomorph.image_interior]
      exact ih.image _
  have hfront : ∀ n, cornerSet ⊆ frontier (S n) := by
    intro n
    induction n with
    | zero => exact hc
    | succ n ih => exact cornerSet_rotate ih
  have hcl : ∀ n, IsClosed (S n) := by
    intro n
    induction n with
    | zero => exact hclosed
    | succ n ih => exact turn.toContinuousLinearEquiv.toHomeomorph.isClosedMap _ ih
  let tw : ℕ → AreaPlane → AreaPlane := Nat.rec id (fun _ f ↦ turn ∘ f)
  let T (n : ℕ) : Set AreaPlane := {p ∈ K | 1 < (tw n p).1}
  have htw_inj : ∀ n, Function.Injective (tw n) := by
    intro n
    induction n with
    | zero => exact Function.injective_id
    | succ n ih => exact turn.injective.comp ih
  have htw_imp (n : ℕ) : S n = tw n '' K := by
    induction n with
    | zero => simp [S,tw]
    | succ n ih =>
      rw [step, ih, Set.image_image]
      rfl
  have hvol (A : Set AreaPlane) (n : ℕ) : volume (tw n '' A) = volume A := by
    induction n with
    | zero => simp [tw]
    | succ n ih =>
      change volume ((turn ∘ tw n) '' A) = _
      rw [show (turn ∘ tw n) '' A = turn '' (tw n '' A) by rw [Set.image_image]; rfl, turn_volume, ih]
  have hcap (n : ℕ) : rightCap (S n) = tw n '' T n := by
    rw [htw_imp]
    ext p
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hp⟩
      exact ⟨z,⟨hz,hp⟩,rfl⟩
    · rintro ⟨z,⟨hz,hp⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,hp⟩
  have hp (n : ℕ) : volume (T n) + volume (T (n+1)) ≤ ENNReal.ofReal (1/2) := by
    have h := canonical_cap_pair (hconv n) (hinter n) (hfront n) (hcl n)
    rw [← step n,hcap n,hcap (n+1),hvol (T n) n,hvol (T (n+1)) (n+1)] at h
    exact h
  have hcover : K ⊆ normHex ∪ (T 0 ∪ T 1) ∪ (T 2 ∪ T 3) ∪ (T 4 ∪ T 5) := by
    intro p hp
    rcases lt_or_ge 1 p.1 with hx | hx
    · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨hp,hx⟩)))
    rcases lt_or_ge 1 (p.1-p.2) with hd | hd
    · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨hp,hd⟩)))
    rcases lt_or_ge p.2 (-1) with hy | hy
    · refine Or.inl (Or.inr (Or.inl ⟨hp,?_⟩))
      change 1 < (turn (turn p)).1
      simp only [turn_apply]
      linarith
    rcases lt_or_ge p.1 (-1) with hx₀ | hx₀
    · refine Or.inl (Or.inr (Or.inr ⟨hp,?_⟩))
      change 1 < (turn (turn (turn p))).1
      simp only [turn_apply]
      linarith
    rcases lt_or_ge (p.1-p.2) (-1) with hd₀ | hd₀
    · refine Or.inr (Or.inl ⟨hp,?_⟩)
      change 1 < (turn (turn (turn (turn p)))).1
      simp only [turn_apply]
      linarith
    rcases lt_or_ge 1 p.2 with hy₁ | hy₁
    · refine Or.inr (Or.inr ⟨hp,?_⟩)
      change 1 < (turn (turn (turn (turn (turn p))))).1
      simp only [turn_apply]
      linarith
    refine Or.inl (Or.inl (Or.inl ?_))
    rw [← normSlabs_hex]
    exact ⟨hx₀,hx,hy,hy₁,hd₀,hd⟩
  have hpair (n : ℕ) : volume (T n ∪ T (n+1)) ≤ ENNReal.ofReal (1/2) :=
    (measure_union_le _ _).trans (hp n)
  calc
    _ ≤ volume (normHex ∪ (T 0 ∪ T 1) ∪ (T 2 ∪ T 3) ∪ (T 4 ∪ T 5)) := measure_mono hcover
    _ ≤ volume normHex + ENNReal.ofReal (1/2) + ENNReal.ofReal (1/2) + ENNReal.ofReal (1/2) := by
      refine (measure_union_le _ _).trans (add_le_add ?_ (hpair 4))
      refine (measure_union_le _ _).trans (add_le_add ?_ (hpair 2))
      exact (measure_union_le _ _).trans (add_le_add_right (hpair 0) _)
    _ = ENNReal.ofReal (9/2) := by
      rw [normHex_volume, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num


private noncomputable def colEquiv (u v : AreaPlane) (h : u.1*v.2-u.2*v.1 ≠ 0) :
    AreaPlane ≃ₗ[ℝ] AreaPlane :=
  LinearEquiv.ofIsUnitDet (f := fromColumns u v) (v := Basis.finTwoProd ℝ) (v' := Basis.finTwoProd ℝ)
    (by rw [LinearMap.det_toMatrix,fromColumns_det]; exact isUnit_iff_ne_zero.mpr h)

private theorem colEquiv_apply (u v : AreaPlane) (h : u.1*v.2-u.2*v.1 ≠ 0) (p : AreaPlane) :
    colEquiv u v h p = fromColumns u v p := by
  unfold colEquiv
  change ((LinearEquiv.ofIsUnitDet _ : AreaPlane ≃ₗ[ℝ] AreaPlane) : AreaPlane →ₗ[ℝ] AreaPlane) p = _
  rw [LinearEquiv.coe_ofIsUnitDet]

private noncomputable def chartHomeo (c u v : AreaPlane) (h : u.1*v.2-u.2*v.1 ≠ 0) :
    AreaPlane ≃ₜ AreaPlane :=
  (colEquiv u v h).toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft c)

private theorem chartHomeo_apply (c u v : AreaPlane) (h : u.1*v.2-u.2*v.1 ≠ 0) (p : AreaPlane) :
    chartHomeo c u v h p = chartMap c u v p := by
  change c + colEquiv u v h p = c + fromColumns u v p
  rw [colEquiv_apply]

private theorem chart_corners (c u v : AreaPlane) : chartMap c u v '' cornerSet =
    {c+u,c+u+v,c+v,c-u,c-u-v,c-v} := by
  have hu : fromColumns u v (1,0) = u := by
    rw [fromColumns_apply]
    apply Prod.ext <;> simp
  have hv : fromColumns u v (0,1) = v := by
    rw [fromColumns_apply]
    apply Prod.ext <;> simp
  have hsum : ((1,1) : AreaPlane) = (1,0)+(0,1) := by apply Prod.ext <;> norm_num
  have hnegU : ((-1,0) : AreaPlane) = -(1,0) := by apply Prod.ext <;> norm_num
  have hnegV : ((0,-1) : AreaPlane) = -(0,1) := by apply Prod.ext <;> norm_num
  have hnegS : ((-1,-1) : AreaPlane) = -(1,1) := by apply Prod.ext <;> norm_num
  simp only [cornerSet, image_insert_eq, image_singleton, chartMap_apply,
    hnegU,hnegV,hnegS,hsum,map_add,map_neg,hu,hv, ← sub_eq_add_neg]
  rw [← add_assoc, sub_add_eq_sub_sub]

private theorem chart_hex (c u v : AreaPlane) :
    chartMap c u v '' normHex = hexagon c u v := by
  unfold normHex
  rw [normHex_vertices, AffineMap.image_convexHull]
  exact congrArg (convexHull ℝ) (chart_corners c u v)

private theorem hexagon_volume (c u v : AreaPlane) :
    volume (hexagon c u v) = ENNReal.ofReal |u.1*v.2-u.2*v.1| * 3 := by
  rw [← chart_hex,chartMap_volume,normHex_volume]

/- Pull the body back to the normalized hexagon to compare their areas. -/
private theorem body_volume_bound {K : Set AreaPlane} (hK : Convex ℝ K) (hcl : IsClosed K)
    (hint : (interior K).Nonempty) {c u v : AreaPlane} (hdet : u.1*v.2-u.2*v.1 ≠ 0)
    (hcorners : {c+u,c+u+v,c+v,c-u,c-u-v,c-v} ⊆ frontier K) :
    volume K ≤ ENNReal.ofReal (9/2 * |u.1*v.2-u.2*v.1|) := by
  let E := chartHomeo c u v hdet
  let J := E ⁻¹' K
  have he : (E : AreaPlane → AreaPlane) = chartMap c u v := funext (chartHomeo_apply _ _ _ _)
  have hJ : Convex ℝ J := by
    unfold J
    rw [he]
    exact hK.affine_preimage _
  have hJcl : IsClosed J := hcl.preimage E.continuous
  have hJi : (interior J).Nonempty := by
    obtain ⟨p,hp⟩ := hint
    change (interior (E ⁻¹' K)).Nonempty
    rw [← E.preimage_interior]
    exact ⟨E.symm p, by simpa using hp⟩
  have hJcorn : cornerSet ⊆ frontier J := by
    change cornerSet ⊆ frontier (E ⁻¹' K)
    rw [← E.preimage_frontier, ← Set.image_subset_iff, he, chart_corners]
    exact hcorners
  have hvol := canonical_area_bound hJ hJi hJcorn hJcl
  have himage : chartMap c u v '' J = K := by
    rw [← he]
    exact E.surjective.image_preimage K
  rw [← himage, chartMap_volume]
  refine (mul_le_mul' le_rfl hvol).trans_eq ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _),mul_comm]

end Mo470946Ours

open Set Filter MeasureTheory

namespace Mo470946Ours

/- Strict concavity of the chord widths gives a unique balanced length pair. -/
private theorem secant_anti_compare {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {a b c d : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a < b) (hcd : c < d) (hac : a ≤ c) (hbd : b ≤ d) :
    (f d - f c) / (d - c) ≤ (f b - f a) / (b - a) := by
  have h₁ := hf.neg.secant_mono hd ha hc (hac.trans_lt hcd).ne hcd.ne hac
  have h₂ := hf.neg.secant_mono ha hb hd hab.ne' (hab.trans_le hbd).ne' hbd
  have h₁' : (f d - f c) / (d - c) ≤ (f d - f a) / (d - a) := by
    have hc' : (-(f c) - -f d) / (c - d) = -((f d - f c) / (d - c)) := by
      rw [← neg_div, ← neg_div_neg_eq]
      ring_nf
    have ha' : (-(f a) - -f d) / (a - d) = -((f d - f a) / (d - a)) := by
      rw [← neg_div, ← neg_div_neg_eq]
      ring_nf
    simp only [Pi.neg_apply, ha', hc', neg_le_neg_iff] at h₁
    exact h₁
  have h₂' : (f d - f a) / (d - a) ≤ (f b - f a) / (b - a) := by
    simp only [Pi.neg_apply] at h₂
    rw [show -f b - -f a = -(f b - f a) by ring,
        show -f d - -f a = -(f d - f a) by ring, neg_div, neg_div,
        neg_le_neg_iff] at h₂
    exact h₂
  exact h₁'.trans h₂'

private theorem strictMonoOn_to_max {f : ℝ → ℝ} {a m b : ℝ}
    (hf : StrictConcaveOn ℝ (Icc a b) f) (hm : m ∈ Icc a b)
    (hmax : IsMaxOn f (Icc a b) m) : StrictMonoOn f (Icc a m) := by
  intro x hx y hy hxy
  have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.trans hm.2⟩
  have hy' : y ∈ Icc a b := ⟨hy.1, hy.2.trans hm.2⟩
  rcases eq_or_lt_of_le hy.2 with he | hlt
  · subst y
    exact lt_of_le_of_ne (hmax hx') fun he ↦ hxy.ne (hf.eq_of_isMaxOn (fun z hz ↦ he ▸ hmax hz) hmax hx' hm)
  · have hsec := hf.slope_anti_adjacent hx' hm hxy hlt
    have hnonneg : 0 ≤ (f m - f y) / (m - y) :=
      div_nonneg (sub_nonneg.mpr (hmax hy')) (sub_nonneg.mpr hlt.le)
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp (hnonneg.trans_lt hsec))

private theorem strictAntiOn_from_max {f : ℝ → ℝ} {a m b : ℝ}
    (hf : StrictConcaveOn ℝ (Icc a b) f) (hm : m ∈ Icc a b)
    (hmax : IsMaxOn f (Icc a b) m) : StrictAntiOn f (Icc m b) := by
  intro x hx y hy hxy
  have hx' : x ∈ Icc a b := ⟨hm.1.trans hx.1, hx.2⟩
  have hy' : y ∈ Icc a b := ⟨hm.1.trans hy.1, hy.2⟩
  rcases eq_or_lt_of_le hx.1 with he | hlt
  · subst x
    exact lt_of_le_of_ne (hmax hy') fun he ↦ hxy.ne (hf.eq_of_isMaxOn hmax (fun z hz ↦ he ▸ hmax hz) hm hy')
  · have hsec := hf.slope_anti_adjacent hm hy' hlt hxy
    have hnonpos : (f x - f m) / (x - m) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax hx')) (sub_nonneg.mpr hlt.le)
    exact sub_neg.mp (by simpa using (div_lt_iff₀ (sub_pos.mpr hxy)).mp (hsec.trans_le hnonpos))

private theorem positive_width {f : ℝ → ℝ} {a b x : ℝ}
    (hf : StrictConcaveOn ℝ (Icc a b) f) (ha : f a = 0) (hb : f b = 0)
    (hx : x ∈ Ioo a b) : 0 < f x := by
  obtain ⟨hx₁, hx₂⟩ := hx
  have hba : 0 < b - a := sub_pos.mpr (hx₁.trans hx₂)
  let p := (b - x) / (b - a)
  let q := (x - a) / (b - a)
  have hp : 0 < p := div_pos (sub_pos.mpr hx₂) hba
  have hq : 0 < q := div_pos (sub_pos.mpr hx₁) hba
  have hpq : p + q = 1 := by dsimp [p, q]; field_simp; ring
  have hrep : p * a + q * b = x := by dsimp [p, q]; field_simp; ring
  have hc := hf.2 (left_mem_Icc.mpr (hx₁.trans hx₂).le)
    (right_mem_Icc.mpr (hx₁.trans hx₂).le) (hx₁.trans hx₂).ne hp hq hpq
  simpa only [smul_eq_mul, hrep, ha, hb, mul_zero, add_zero] using hc

private def chordPair (f : ℝ → ℝ) (a b : ℝ) (q : ℝ × ℝ) : Prop :=
  a < q.1 ∧ q.1 < q.2 ∧ q.2 < b ∧ f q.1 = f q.2 ∧ f ((q.1 + q.2) / 2) = 2 * f q.1

private theorem chord_pair_exists_unique {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : StrictConcaveOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b))
    (ha : f a = 0) (hb : f b = 0) : ∃! q, chordPair f a b q := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hmp : 0 < f m :=
    (positive_width hf ha hb (x := (a+b)/2) ⟨by linarith, by linarith⟩).trans_le
      (hmax ⟨by linarith, by linarith⟩)
  have ham : a < m := lt_of_le_of_ne hm.1 (fun e ↦ by subst m; linarith)
  have hmb : m < b := lt_of_le_of_ne hm.2 (fun e ↦ by subst m; linarith)
  have hmono := strictMonoOn_to_max hf hm hmax
  have hanti := strictAntiOn_from_max hf hm hmax
  let g : Icc m b → Icc 0 (f m) := fun x ↦
    ⟨f x, ⟨by simpa [hb] using hanti.antitoneOn x.2 (right_mem_Icc.mpr hm.2) x.2.2,
      hmax ⟨hm.1.trans x.2.1, x.2.2⟩⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact hanti.injOn x.2 y.2 (congrArg Subtype.val h)
    · intro r
      have hr : (r : ℝ) ∈ Icc (f b) (f m) := by simpa [hb] using r.2
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hm.2
        (hc.mono (fun y hy ↦ ⟨hm.1.trans hy.1, hy.2⟩)) hr
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  letI : CompactSpace (Icc m b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc m b ≃ₜ Icc 0 (f m) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg) <| by
      apply Continuous.subtype_mk
      exact continuousOn_iff_continuous_domRestrict.mp (hc.mono (fun y hy ↦ ⟨hm.1.trans hy.1, hy.2⟩))
  let r : Icc a m → Icc 0 (f m) := fun x ↦
    ⟨f x, ⟨by simpa [ha] using hmono.monotoneOn (left_mem_Icc.mpr hm.1) x.2 x.2.1,
      hmax ⟨x.2.1, x.2.2.trans hm.2⟩⟩⟩
  have hr : Continuous r := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp (hc.mono (fun y hy ↦ ⟨hy.1, hy.2.trans hm.2⟩))
  let t (x : Icc a m) : ℝ := e.symm (r x)
  have ht : Continuous t := continuous_subtype_val.comp (e.symm.continuous.comp hr)
  have htv (x : Icc a m) : t x ∈ Icc m b := (e.symm (r x)).2
  have htf (x : Icc a m) : f (t x) = f x := congrArg Subtype.val (e.apply_symm_apply (r x))
  have htm (x : Icc a m) : ((x : ℝ) + t x) / 2 ∈ Icc a b := by
    have hx := x.2
    have hy := htv x
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hm.1, hm.2]
  let d (x : Icc a m) : ℝ := f (((x : ℝ) + t x) / 2) - 2 * f (x : ℝ)
  have hd : Continuous d := by
    apply Continuous.sub
    · refine hc.comp_continuous (by fun_prop) ?_
      exact htm
    · exact continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp
        (hc.mono (fun y hy ↦ ⟨hy.1, hy.2.trans hm.2⟩)))
  let xa : Icc a m := ⟨a, left_mem_Icc.mpr hm.1⟩
  let xm : Icc a m := ⟨m, right_mem_Icc.mpr hm.1⟩
  have hta : t xa = b :=
    hanti.injOn (htv xa) (right_mem_Icc.mpr hm.2) (by simpa [xa, ha, hb] using htf xa)
  have htmax : t xm = m := hanti.injOn (htv xm) (left_mem_Icc.mpr hm.2) (htf xm)
  have hda : 0 < d xa := by
    simpa [d, xa, hta, ha] using positive_width hf ha hb (x := (a+b)/2) ⟨by linarith, by linarith⟩
  have hdm : d xm < 0 := by
    have he : ((xm : ℝ) + t xm) / 2 = m := by rw [htmax]; change (m+m)/2 = m; ring
    dsimp only [d]
    rw [he]
    change f m - 2 * f m < 0
    linarith
  letI : PreconnectedSpace (Icc a m) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨x, _, hdx⟩ := isPreconnected_univ.intermediate_value (mem_univ xm) (mem_univ xa) hd.continuousOn
    (show 0 ∈ Icc (d xm) (d xa) from ⟨hdm.le, hda.le⟩)
  have hxa : a < (x : ℝ) := lt_of_le_of_ne x.2.1 (fun he ↦ by
    have : x = xa := Subtype.ext he.symm
    rw [this] at hdx
    linarith)
  have hxm : (x : ℝ) < m := lt_of_le_of_ne x.2.2 (fun he ↦ by
    have : x = xm := Subtype.ext he
    rw [this] at hdx
    linarith)
  have htlt : t x < b := lt_of_le_of_ne (htv x).2 (fun he ↦ by
    have he' := htf x
    rw [he, hb] at he'
    have hh := hmono (left_mem_Icc.mpr hm.1) x.2 hxa
    linarith)
  refine ⟨(x, t x), ⟨hxa, hxm.trans_le (htv x).1, htlt, (htf x).symm, sub_eq_zero.mp hdx⟩, ?_⟩
  rintro ⟨x', y'⟩ h'
  change chordPair f a b (x', y') at h'
  have hxy' := h'.2.1
  have hx'm : x' ≤ m := by
    by_contra! h
    exact (hanti ⟨h.le, hxy'.le.trans h'.2.2.1.le⟩ ⟨h.le.trans hxy'.le, h'.2.2.1.le⟩ hxy').ne'
      h'.2.2.2.1
  have hmy' : m ≤ y' := by
    by_contra! h
    exact (hmono ⟨h'.1.le, hxy'.le.trans h.le⟩ ⟨h'.1.le.trans hxy'.le, h.le⟩ hxy').ne
      h'.2.2.2.1
  have hy' := h'.2.2.1
  have hfx'y' := h'.2.2.2.1
  have hmid' := h'.2.2.2.2
  change f ((x'+y')/2) = 2 * f x' at hmid'
  -- For distinct levels, the inward shift of each endpoint dominates the shift of the midpoint.
  have hlevel {u v u' v' : ℝ} (hu : u ∈ Icc a m) (hv : v ∈ Icc m b)
      (hu' : u' ∈ Icc a m) (hv' : v' ∈ Icc m b)
      (hfu : f u = f v) (hfu' : f u' = f v')
      (hmid : f ((u+v)/2) = 2*f u) (hmid' : f ((u'+v')/2) = 2*f u')
      (hinc : u < u') : False := by
    have hincf := hmono hu hu' hinc
    have hdec : v' < v := by
      by_contra! h
      have hh := hanti.antitoneOn hv hv' h
      linarith
    have hl : ((u+v)/2) ∈ Icc a b := ⟨by linarith [hu.1, hv.1, hm.1], by linarith [hv.2, hu.2, hm.2]⟩
    have hl' : ((u'+v')/2) ∈ Icc a b := ⟨by linarith [hu'.1, hv'.1, hm.1], by linarith [hv'.2, hu'.2, hm.2]⟩
    rcases lt_trichotomy ((u+v)/2) ((u'+v')/2) with hlt | he | hlt
    · have hs := secant_anti_compare hf.concaveOn ⟨hu.1, hu.2.trans hm.2⟩
        ⟨hu'.1, hu'.2.trans hm.2⟩ hl hl' hinc hlt
        (by linarith [hv.1, hu.2]) (by linarith [hv'.1, hu'.2])
      rw [hmid, hmid', div_le_div_iff₀ (sub_pos.mpr hlt) (sub_pos.mpr hinc)] at hs
      have hh : 0 < (f u' - f u) * ((u' - u) - ((u'+v')/2 - (u+v)/2)) :=
        mul_pos (sub_pos.mpr hincf) (by linarith)
      nlinarith only [hs, hh, mul_nonneg (sub_nonneg.mpr hinc.le) (sub_nonneg.mpr hincf.le)]
    · rw [he, hmid'] at hmid
      linarith
    · have hs := secant_anti_compare hf.concaveOn hl' hl
        ⟨hm.1.trans hv'.1, hv'.2⟩ ⟨hm.1.trans hv.1, hv.2⟩ hlt hdec
        (by linarith [hu'.2, hv'.1]) (by linarith [hu.2, hv.1])
      rw [hmid, hmid', ← hfu, ← hfu', div_le_div_iff₀ (sub_pos.mpr hdec) (sub_pos.mpr hlt)] at hs
      have hh : 0 < (f u' - f u) * ((v - v') - ((u+v)/2 - (u'+v')/2)) :=
        mul_pos (sub_pos.mpr hincf) (by linarith)
      nlinarith only [hs, hh, mul_nonneg (sub_nonneg.mpr hdec.le) (sub_nonneg.mpr hincf.le)]
  have hux : (x : ℝ) = x' := by
    apply le_antisymm
    · exact le_of_not_gt (fun h ↦ hlevel ⟨h'.1.le, hx'm⟩ ⟨hmy', hy'.le⟩ x.2 (htv x) hfx'y'
        (htf x).symm hmid' (sub_eq_zero.mp hdx) h)
    · exact le_of_not_gt (fun h ↦ hlevel x.2 (htv x) ⟨h'.1.le, hx'm⟩ ⟨hmy', hy'.le⟩
        (htf x).symm hfx'y' (sub_eq_zero.mp hdx) hmid' h)
  have hyx : t x = y' := hanti.injOn (htv x) ⟨hmy', hy'.le⟩ ((htf x).trans (hux ▸ hfx'y'))
  exact Prod.ext hux.symm hyx.symm


private abbrev Plane := ℝ × ℝ

private theorem continuous_of_compact_graph {α β : Type*} [TopologicalSpace α] [T2Space α]
    [TopologicalSpace β] {S : Set α} {G : Set (α × β)} (hG : IsCompact G) (f : S → β)
    (hfst : ∀ p ∈ G, p.1 ∈ S)
    (hgraph : ∀ (x : S) y, ((x : α), y) ∈ G ↔ y = f x) : Continuous f := by
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
  let e : G ≃ S :=
    { toFun := fun p ↦ ⟨p.val.1, hfst _ p.2⟩
      invFun := fun x ↦ ⟨(x.val, f x), (hgraph x (f x)).2 rfl⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl ((hgraph _ _).1 p.2).symm)
      right_inv := fun _ ↦ rfl }
  let e' : G ≃ₜ S := Continuous.homeoOfEquivCompactToT2 (f := e) <| by
    exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
  exact continuous_snd.comp (continuous_subtype_val.comp e'.symm.continuous)

private def horizontal (K : Set Plane) (y : ℝ) : Set ℝ := {x | (x,y) ∈ K}

/- Describe horizontal sections by their endpoints and record their widths. -/
private theorem horizontal_compact {K : Set Plane} (hK : IsCompact K) (y : ℝ) :
    IsCompact (horizontal K y) := by
  have h : horizontal K y = Prod.fst '' (K ∩ {p : Plane | p.2 = y}) := by
    ext x
    constructor
    · exact fun hx ↦ ⟨(x,y), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩
      change b = y at hb
      simpa [horizontal, hb] using ha
  rw [h]
  exact (hK.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

private theorem horizontal_convex {K : Set Plane} (hK : Convex ℝ K) (y : ℝ) :
    Convex ℝ (horizontal K y) := by
  intro x hx z hz a b ha hb hab
  have h := hK hx hz ha hb hab
  have he : a * y + b * y = y := by rw [← add_mul, hab, one_mul]
  simpa [horizontal, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, he] using h

private theorem interior_horizontal_extend {K : Set Plane} {x y : ℝ}
    (h : (x,y) ∈ interior K) : ∃ ε > 0, (x-ε,y) ∈ K ∧ (x+ε,y) ∈ K := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ h
  have hne : δ / 2 > 0 := by linarith
  refine ⟨δ/2, hne, interior_subset (hball ?_), interior_subset (hball ?_)⟩
  · change max |x - δ/2 - x| |y-y| < δ
    rw [show x - δ/2 - x = -(δ/2) by ring, abs_neg, sub_self, abs_zero, abs_of_pos hne]
    exact max_lt (by linarith) hδ
  · change max |x + δ/2 - x| |y-y| < δ
    rw [show x + δ/2 - x = δ/2 by ring, sub_self, abs_zero, abs_of_pos hne]
    exact max_lt (by linarith) hδ

private theorem between_horizontal_interior {K : Set Plane} (hK : StrictConvex ℝ K)
    {l r y x : ℝ} (hl : (l,y) ∈ K) (hr : (r,y) ∈ K) (hlx : l < x) (hxr : x < r) :
    (x,y) ∈ interior K := by
  have hlr := hlx.trans hxr
  let a := (r - x) / (r - l)
  let b := (x - l) / (r - l)
  have hba : r - l ≠ 0 := (sub_ne_zero.mpr hlr.ne')
  have hsum : a + b = 1 := by dsimp [a,b]; field_simp <;> ring
  have hx : a * l + b * r = x := by dsimp [a,b]; field_simp; ring
  have hy : a * y + b * y = y := by rw [← add_mul, hsum, one_mul]
  have h := hK hl hr (fun e ↦ hlr.ne (congrArg Prod.fst e))
    (show a > 0 from div_pos (sub_pos.mpr hxr) (sub_pos.mpr hlr))
    (show b > 0 from div_pos (sub_pos.mpr hlx) (sub_pos.mpr hlr)) hsum
  simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hx, hy] using h

private structure Sections (K : Set Plane) where
  low : Plane
  high : Plane
  low_mem : low ∈ K
  high_mem : high ∈ K
  oriented : low.2 < high.2
  ordinate : ∀ p ∈ K, p.2 ∈ Icc low.2 high.2
  left : ℝ → ℝ
  right : ℝ → ℝ
  left_mem : ∀ y ∈ Icc low.2 high.2, (left y,y) ∈ K
  right_mem : ∀ y ∈ Icc low.2 high.2, (right y,y) ∈ K
  min_left : ∀ x y : ℝ, (x,y) ∈ K → left y ≤ x
  max_right : ∀ x y : ℝ, (x,y) ∈ K → x ≤ right y

private theorem sections_of_compact {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) : Nonempty (Sections K) := by
  classical
  have hne : K.Nonempty := hint.mono interior_subset
  obtain ⟨lo, hlo, hmin⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨hi, hhi, hmax⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
  have ho : lo.2 < hi.2 := by
    obtain ⟨p,hp⟩ := hint
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hp
    let q : Plane := (p.1, p.2 + δ/2)
    have hq : q ∈ Metric.ball p δ := by
      change max |p.1-p.1| |p.2+δ/2-p.2| < δ
      rw [show p.2+δ/2-p.2 = δ/2 by ring, sub_self, abs_zero, abs_of_pos (by linarith : δ/2 > 0)]
      exact max_lt hδ (by linarith)
    have h₁ : lo.2 ≤ p.2 := hmin (interior_subset hp)
    have h₂ : q.2 ≤ hi.2 := hmax (interior_subset (hball hq))
    change p.2 + δ/2 ≤ hi.2 at h₂
    linarith
  have hsection (y : ℝ) (hy : y ∈ Icc lo.2 hi.2) : (horizontal K y).Nonempty := by
    let a := (hi.2-y) / (hi.2-lo.2)
    let b := (y-lo.2) / (hi.2-lo.2)
    have hne : hi.2 - lo.2 ≠ 0 := sub_ne_zero.mpr ho.ne'
    have hsum : a + b = 1 := by dsimp [a,b]; field_simp [hne]; ring
    have hrep : a * lo.2 + b * hi.2 = y := by dsimp [a,b]; field_simp [hne]; ring
    have hp := hconv hlo hhi (show 0 ≤ a from div_nonneg (sub_nonneg.mpr hy.2) (by linarith))
      (show 0 ≤ b from div_nonneg (sub_nonneg.mpr hy.1) (by linarith)) hsum
    exact ⟨a * lo.1 + b * hi.1, by
      change (a * lo.1 + b * hi.1, y) ∈ K
      rw [← hrep]
      exact hp⟩
  refine ⟨⟨lo, hi, hlo, hhi, ho, fun p hp ↦ ⟨hmin hp, hmax hp⟩,
    fun y ↦ sInf (horizontal K y), fun y ↦ sSup (horizontal K y), ?_, ?_, ?_, ?_⟩⟩
  · intro y hy
    exact (horizontal_compact hK y).sInf_mem (hsection y hy)
  · intro y hy
    exact (horizontal_compact hK y).sSup_mem (hsection y hy)
  · intro x y hxy
    exact csInf_le (horizontal_compact hK y).bddBelow hxy
  · intro x y hxy
    exact le_csSup (horizontal_compact hK y).bddAbove hxy

private def Sections.width {K : Set Plane} (F : Sections K) (y : ℝ) : ℝ := F.right y - F.left y

private theorem Sections.not_interior_bound {K : Set Plane} (F : Sections K)
    {p : Plane} (hp : p ∈ interior K) : F.low.2 < p.2 ∧ p.2 < F.high.2 := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hp
  have hp₁ : (p.1, p.2 - δ/2) ∈ Metric.ball p δ := by
    change max |p.1-p.1| |p.2-δ/2-p.2| < δ
    rw [show p.2-δ/2-p.2 = -(δ/2) by ring, abs_neg, sub_self, abs_zero, abs_of_pos (by linarith : δ/2 > 0)]
    exact max_lt hδ (by linarith)
  have hp₂ : (p.1, p.2 + δ/2) ∈ Metric.ball p δ := by
    change max |p.1-p.1| |p.2+δ/2-p.2| < δ
    rw [show p.2+δ/2-p.2 = δ/2 by ring, sub_self, abs_zero, abs_of_pos (by linarith : δ/2 > 0)]
    exact max_lt hδ (by linarith)
  have h₁ := (F.ordinate _ (interior_subset (hball hp₁))).1
  have h₂ := (F.ordinate _ (interior_subset (hball hp₂))).2
  exact ⟨by dsimp at h₁; linarith, by dsimp at h₂; linarith⟩

private theorem Sections.end_width {K : Set Plane} (F : Sections K) (hs : StrictConvex ℝ K)
    {y : ℝ} (hy : y = F.low.2 ∨ y = F.high.2) : F.width y = 0 := by
  have hy' : y ∈ Icc F.low.2 F.high.2 := by
    rcases hy with rfl | rfl
    · exact left_mem_Icc.mpr F.oriented.le
    · exact right_mem_Icc.mpr F.oriented.le
  have hle := F.min_left _ _ (F.right_mem _ hy')
  by_contra hne
  have hlt : F.left y < F.right y := lt_of_le_of_ne hle (fun e ↦ hne (sub_eq_zero.mpr e.symm))
  have hint := between_horizontal_interior hs (F.left_mem y hy') (F.right_mem y hy')
    (x := (F.left y+F.right y)/2) (by linarith) (by linarith)
  have hyx := F.not_interior_bound hint
  rcases hy with hy | hy <;> dsimp at hyx <;> rw [hy] at hyx <;> linarith [hyx.1, hyx.2]

private theorem Sections.left_frontier {K : Set Plane} (F : Sections K) (hK : IsClosed K)
    (y : ℝ) (hy : y ∈ Icc F.low.2 F.high.2) : (F.left y,y) ∈ frontier K := by
  rw [frontier, hK.closure_eq]
  refine ⟨F.left_mem y hy, fun h ↦ ?_⟩
  obtain ⟨e, he, hpt, _⟩ := interior_horizontal_extend h
  have hh := F.min_left _ _ hpt
  linarith

private theorem Sections.right_frontier {K : Set Plane} (F : Sections K) (hK : IsClosed K)
    (y : ℝ) (hy : y ∈ Icc F.low.2 F.high.2) : (F.right y,y) ∈ frontier K := by
  rw [frontier, hK.closure_eq]
  refine ⟨F.right_mem y hy, fun h ↦ ?_⟩
  obtain ⟨e, he, _, hpt⟩ := interior_horizontal_extend h
  have hh := F.max_right _ _ hpt
  linarith

private theorem Sections.width_strictConcave {K : Set Plane} (F : Sections K)
    (hs : StrictConvex ℝ K) : StrictConcaveOn ℝ (Icc F.low.2 F.high.2) F.width := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro y hy z hz hyz a b ha hb hab
  have hl := hs (F.left_mem y hy) (F.left_mem z hz) (fun hh ↦ hyz (congrArg Prod.snd hh)) ha hb hab
  have hr := hs (F.right_mem y hy) (F.right_mem z hz) (fun hh ↦ hyz (congrArg Prod.snd hh)) ha hb hab
  have hl' : (a * F.left y + b * F.left z, a*y+b*z) ∈ interior K := by
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hl
  have hr' : (a * F.right y + b * F.right z, a*y+b*z) ∈ interior K := by
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hr
  obtain ⟨el, hel, hpl, _⟩ := interior_horizontal_extend hl'
  obtain ⟨er, her, _, hpr⟩ := interior_horizontal_extend hr'
  have h₁ := F.min_left _ _ hpl
  have h₂ := F.max_right _ _ hpr
  simp only [Sections.width, smul_eq_mul]
  linarith only [h₁, h₂, hel, her]


private noncomputable def Sections.middleLine {K : Set Plane} (F : Sections K) (y : ℝ) : ℝ :=
  ((F.high.2-y)/(F.high.2-F.low.2)) * F.low.1 + ((y-F.low.2)/(F.high.2-F.low.2)) * F.high.1

private theorem Sections.middleLine_mem {K : Set Plane} (F : Sections K) (hK : Convex ℝ K)
    {y : ℝ} (hy : y ∈ Icc F.low.2 F.high.2) : (F.middleLine y,y) ∈ K := by
  have hpos : 0 < F.high.2-F.low.2 := sub_pos.mpr F.oriented
  let a := (F.high.2-y)/(F.high.2-F.low.2)
  let b := (y-F.low.2)/(F.high.2-F.low.2)
  have hsum : a+b=1 := by dsimp [a,b]; field_simp [hpos.ne']; ring
  have he : a * F.low.2 + b * F.high.2 = y := by dsimp [a,b]; field_simp [hpos.ne']; ring
  have h := hK F.low_mem F.high_mem (div_nonneg (sub_nonneg.mpr hy.2) hpos.le)
    (div_nonneg (sub_nonneg.mpr hy.1) hpos.le) hsum
  change (F.middleLine y,a * F.low.2 + b * F.high.2) ∈ K at h
  rwa [he] at h

private theorem Sections.middleLine_interior {K : Set Plane} (F : Sections K) (hK : StrictConvex ℝ K)
    {y : ℝ} (hy : y ∈ Ioo F.low.2 F.high.2) : (F.middleLine y,y) ∈ interior K := by
  have hpos : 0 < F.high.2-F.low.2 := sub_pos.mpr F.oriented
  let a := (F.high.2-y)/(F.high.2-F.low.2)
  let b := (y-F.low.2)/(F.high.2-F.low.2)
  have hsum : a+b=1 := by dsimp [a,b]; field_simp [hpos.ne']; ring
  have he : a * F.low.2 + b * F.high.2 = y := by dsimp [a,b]; field_simp [hpos.ne']; ring
  have h := hK F.low_mem F.high_mem (fun e ↦ F.oriented.ne (congrArg Prod.snd e))
    (div_pos (sub_pos.mpr hy.2) hpos)
    (div_pos (sub_pos.mpr hy.1) hpos) hsum
  change (F.middleLine y,a * F.low.2 + b * F.high.2) ∈ interior K at h
  rwa [he] at h

private theorem Sections.frontier_endpoint {K : Set Plane} (F : Sections K) (hK : IsClosed K)
    (hs : StrictConvex ℝ K) {x y : ℝ} (h : (x,y) ∈ frontier K) :
    x = F.left y ∨ x = F.right y := by
  have hp : (x,y) ∈ K := by simpa [hK.closure_eq] using (frontier_subset_closure h)
  have hy : y ∈ Icc F.low.2 F.high.2 := F.ordinate _ hp
  have hl := F.min_left _ _ hp
  have hr := F.max_right _ _ hp
  by_contra! hn
  exact h.2 (between_horizontal_interior hs (F.left_mem _ hy) (F.right_mem _ hy)
    (lt_of_le_of_ne hl hn.1.symm) (lt_of_le_of_ne hr hn.2))

private theorem Sections.width_continuousOn {K : Set Plane} (F : Sections K)
    (hK : IsCompact K) (hs : StrictConvex ℝ K) : ContinuousOn F.width (Icc F.low.2 F.high.2) := by
  let S := Icc F.low.2 F.high.2
  let G : Set (ℝ × (ℝ × ℝ)) :=
    {p | p.1 ∈ S ∧ (p.2.1,p.1) ∈ frontier K ∧ (p.2.2,p.1) ∈ frontier K ∧
      p.2.1 ≤ F.middleLine p.1 ∧ F.middleLine p.1 ≤ p.2.2}
  have hmid : Continuous F.middleLine := by unfold Sections.middleLine; fun_prop
  have hclosed : IsClosed G := by
    exact isClosed_Icc.preimage continuous_fst |>.inter
      ((isClosed_frontier.preimage (continuous_fst.comp continuous_snd |>.prodMk continuous_fst)).inter
      ((isClosed_frontier.preimage (continuous_snd.comp continuous_snd |>.prodMk continuous_fst)).inter
      ((isClosed_le (continuous_fst.comp continuous_snd) (hmid.comp continuous_fst)).inter
      (isClosed_le (hmid.comp continuous_fst) (continuous_snd.comp continuous_snd)))))
  have hGc : IsCompact G := by
    refine ((show IsCompact S from isCompact_Icc).prod ((hK.image continuous_fst).prod (hK.image continuous_fst))).of_isClosed_subset
      hclosed ?_
    rintro ⟨y,l,r⟩ ⟨hy, hl, hr, _, _⟩
    exact ⟨hy, ⟨(l,y), by simpa [hK.isClosed.closure_eq] using frontier_subset_closure hl, rfl⟩,
      ⟨(r,y), by simpa [hK.isClosed.closure_eq] using frontier_subset_closure hr, rfl⟩⟩
  have hgraph (y : S) (p : ℝ × ℝ) : ((y : ℝ),p) ∈ G ↔ p = (F.left y, F.right y) := by
    rcases p with ⟨l,r⟩
    constructor
    · rintro ⟨_,hl,hr,hleft,hright⟩
      have hl' := F.frontier_endpoint hK.isClosed hs hl
      have hr' := F.frontier_endpoint hK.isClosed hs hr
      rcases lt_or_eq_of_le y.property.1 with ha | ha
      · rcases lt_or_eq_of_le y.property.2 with hb | hb
        · have hi := F.middleLine_interior hs ⟨ha,hb⟩
          obtain ⟨ε,hε,hmin,hmax⟩ := interior_horizontal_extend hi
          have hL := F.min_left _ _ hmin
          have hR := F.max_right _ _ hmax
          exact Prod.ext (hl'.resolve_right (by intro he; change l = F.right y at he; change l ≤ F.middleLine y at hleft; linarith))
            (hr'.resolve_left (by intro he; change r = F.left y at he; change F.middleLine y ≤ r at hright; linarith))
        · have hw : F.right y = F.left y := sub_eq_zero.mp (F.end_width hs (Or.inr hb))
          exact Prod.ext (hl'.elim id (·.trans hw)) (hr'.elim (·.trans hw.symm) id)
      · have hw : F.right y = F.left y := sub_eq_zero.mp (F.end_width hs (Or.inl ha.symm))
        exact Prod.ext (hl'.elim id (·.trans hw)) (hr'.elim (·.trans hw.symm) id)
    · intro he
      cases he
      have hc := F.middleLine_mem hs.convex y.2
      exact ⟨y.2, F.left_frontier hK.isClosed _ y.2, F.right_frontier hK.isClosed _ y.2,
        F.min_left _ _ hc, F.max_right _ _ hc⟩
  have hcont := continuous_of_compact_graph hGc (fun y : S ↦ (F.left y,F.right y))
    (fun _ h ↦ h.1) hgraph
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuous_snd.comp hcont).sub (continuous_fst.comp hcont)

private theorem width_bound_by_pair {f : ℝ → ℝ} {a b : ℝ}
    (hf : StrictConcaveOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b))
    {q : ℝ × ℝ} (hq : chordPair f a b q) {z : ℝ} (hz : z ∈ Icc a b) :
    f z ≤ 3 * f q.1 := by
  obtain ⟨ha,hq12,hb,he,hm⟩ := hq
  have ha₀ : q.1 ∈ Icc a b := ⟨ha.le, (hq12.trans hb).le⟩
  have hb₀ : q.2 ∈ Icc a b := ⟨(ha.trans hq12).le,hb.le⟩
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨z,hz⟩ hc
  have h1 : q.1 ≤ x := by
    by_contra! h
    exact (strictAntiOn_from_max hf hx hmax ⟨h.le,ha₀.2⟩ ⟨h.le.trans hq12.le,hb.le⟩ hq12).ne' he
  have h2 : x ≤ q.2 := by
    by_contra! h
    exact (strictMonoOn_to_max hf hx hmax ⟨ha.le,hq12.le.trans h.le⟩ ⟨hb₀.1,h.le⟩ hq12).ne he
  let x' := q.1+q.2-x
  have hx' : x' ∈ Icc q.1 q.2 := by dsimp [x']; exact ⟨by linarith, by linarith⟩
  have hf' : f q.1 ≤ f x' := by
    have hcv := hf.concaveOn.convex_ge (f q.1)
    have hm' : x' ∈ segment ℝ q.1 q.2 := by rwa [segment_eq_Icc hq12.le]
    exact (hcv.segment_subset ⟨ha₀, le_rfl⟩ ⟨hb₀, he.le⟩ hm').2
  have hmid := hf.concaveOn.2 hx (show x' ∈ Icc a b from ⟨ha.le.trans hx'.1,hx'.2.trans hb.le⟩)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  have hh : (1/2 : ℝ) • x + (1/2 : ℝ) • x' = (q.1+q.2)/2 := by simp [smul_eq_mul,x']; ring
  rw [hh, hm] at hmid
  simp only [smul_eq_mul] at hmid
  have hzx : f z ≤ f x := hmax hz
  linarith only [hzx,hf',hmid]


private noncomputable def rotate (θ : ℝ) : Plane ≃ₗ[ℝ] Plane where
  toFun p := (Real.cos θ*p.1-Real.sin θ*p.2, Real.sin θ*p.1+Real.cos θ*p.2)
  invFun p := (Real.cos θ*p.1+Real.sin θ*p.2, -Real.sin θ*p.1+Real.cos θ*p.2)
  left_inv p := by
    apply Prod.ext <;> dsimp
    · have h := congrArg (· * p.1) (Real.sin_sq_add_cos_sq θ)
      linear_combination h
    · have h := congrArg (· * p.2) (Real.sin_sq_add_cos_sq θ)
      linear_combination h
  right_inv p := by
    apply Prod.ext <;> dsimp
    · have h := congrArg (· * p.1) (Real.sin_sq_add_cos_sq θ)
      linear_combination h
    · have h := congrArg (· * p.2) (Real.sin_sq_add_cos_sq θ)
      linear_combination h
  map_add' p q := by apply Prod.ext <;> simp [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' a p := by apply Prod.ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private theorem continuous_rotating : Continuous (fun p : ℝ × Plane ↦ rotate p.1 p.2) := by
  change Continuous (fun p : ℝ × Plane ↦
    (Real.cos p.1*p.2.1-Real.sin p.1*p.2.2, Real.sin p.1*p.2.1+Real.cos p.1*p.2.2))
  fun_prop

private theorem rotate_zero (p : Plane) : rotate 0 p = p := by
  apply Prod.ext <;> simp [rotate]

private theorem rotate_pi (p : Plane) : rotate Real.pi p = -p := by
  apply Prod.ext <;> simp [rotate]

private abbrev Chords := Fin 3 → Plane × Plane

private noncomputable def chordLength (θ : ℝ) (p : Plane × Plane) : ℝ :=
  (rotate θ p.2).1-(rotate θ p.1).1

private noncomputable def chordHeight (θ : ℝ) (p : Plane × Plane) : ℝ := (rotate θ p.1).2

private theorem continuous_chordLength : Continuous (fun x : ℝ × (Plane × Plane) ↦ chordLength x.1 x.2) := by
  change Continuous (fun x : ℝ × (Plane × Plane) ↦
    (Real.cos x.1*x.2.2.1-Real.sin x.1*x.2.2.2)-(Real.cos x.1*x.2.1.1-Real.sin x.1*x.2.1.2))
  fun_prop

private theorem continuous_chordHeight : Continuous (fun x : ℝ × (Plane × Plane) ↦ chordHeight x.1 x.2) := by
  change Continuous (fun x : ℝ × (Plane × Plane) ↦
    Real.sin x.1*x.2.1.1+Real.cos x.1*x.2.1.2)
  fun_prop

private def validChords (K : Set Plane) (ε θ : ℝ) (C : Chords) : Prop :=
  (∀ i, (C i).1 ∈ frontier K ∧ (C i).2 ∈ frontier K ∧
    chordHeight θ (C i) = (rotate θ (C i).2).2) ∧
  ε ≤ chordLength θ (C 0) ∧
  chordLength θ (C 2) = chordLength θ (C 0) ∧
  chordLength θ (C 1) = 2 * chordLength θ (C 0) ∧
  chordHeight θ (C 0) ≤ chordHeight θ (C 2) ∧
  chordHeight θ (C 1) = (chordHeight θ (C 0)+chordHeight θ (C 2))/2

set_option maxHeartbeats 3000000 in
private theorem valid_chords_graph_closed (K : Set Plane) (ε : ℝ) :
    IsClosed {p : ℝ × Chords | p.1 ∈ Icc 0 Real.pi ∧ validChords K ε p.1 p.2} := by
  have ha (i : Fin 3) : Continuous (fun p : ℝ × Chords ↦ (p.1,p.2 i)) :=
    continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  have hl (i : Fin 3) : Continuous (fun p : ℝ × Chords ↦ (p.2 i).1) :=
    continuous_fst.comp ((continuous_apply i).comp continuous_snd)
  have hr (i : Fin 3) : Continuous (fun p : ℝ × Chords ↦ (p.2 i).2) :=
    continuous_snd.comp ((continuous_apply i).comp continuous_snd)
  have hlen (i : Fin 3) : Continuous (fun p : ℝ × Chords ↦ chordLength p.1 (p.2 i)) := by
    change Continuous (fun p : ℝ × Chords ↦
      (Real.cos p.1*(p.2 i).2.1-Real.sin p.1*(p.2 i).2.2)-
        (Real.cos p.1*(p.2 i).1.1-Real.sin p.1*(p.2 i).1.2))
    fun_prop
  have hhgt (i : Fin 3) : Continuous (fun p : ℝ × Chords ↦ chordHeight p.1 (p.2 i)) := by
    change Continuous (fun p : ℝ × Chords ↦ Real.sin p.1*(p.2 i).1.1+Real.cos p.1*(p.2 i).1.2)
    fun_prop
  have hhgt' (i : Fin 3) : Continuous (fun p : ℝ × Chords ↦ (rotate p.1 (p.2 i).2).2) := by
    change Continuous (fun p : ℝ × Chords ↦ Real.sin p.1*(p.2 i).2.1+Real.cos p.1*(p.2 i).2.2)
    fun_prop
  have hall : IsClosed {p : ℝ × Chords | ∀ i,
        (p.2 i).1 ∈ frontier K ∧ (p.2 i).2 ∈ frontier K ∧
        chordHeight p.1 (p.2 i) = (rotate p.1 (p.2 i).2).2} := by
    rw [show {p : ℝ × Chords | ∀ i,
        (p.2 i).1 ∈ frontier K ∧ (p.2 i).2 ∈ frontier K ∧
        chordHeight p.1 (p.2 i) = (rotate p.1 (p.2 i).2).2} =
        ⋂ i : Fin 3, {p | (p.2 i).1 ∈ frontier K ∧ (p.2 i).2 ∈ frontier K ∧
        chordHeight p.1 (p.2 i) = (rotate p.1 (p.2 i).2).2} by ext p; simp]
    apply isClosed_iInter
    intro i
    exact (isClosed_frontier.preimage (hl i)).inter
      ((isClosed_frontier.preimage (hr i)).inter
        (isClosed_eq (hhgt i) (hhgt' i)))
  refine (isClosed_Icc.preimage continuous_fst).inter (hall.inter ?_)
  exact (isClosed_le continuous_const (hlen 0)).inter
      ((isClosed_eq (hlen 2) (hlen 0)).inter
      ((isClosed_eq (hlen 1) (continuous_const.mul (hlen 0))).inter
      ((isClosed_le (hhgt 0) (hhgt 2)).inter
      (isClosed_eq (hhgt 1) (((hhgt 0).add (hhgt 2)).div_const 2)))))


private theorem Sections.ordered_frontier_chord {K : Set Plane} (F : Sections K)
    (hK : IsClosed K) (hs : StrictConvex ℝ K) {x x' y : ℝ}
    (hl : (x,y) ∈ frontier K) (hr : (x',y) ∈ frontier K) (hlt : x < x') :
    x = F.left y ∧ x' = F.right y := by
  have hKx : (x,y) ∈ K := by simpa [hK.closure_eq] using frontier_subset_closure hl
  have hKx' : (x',y) ∈ K := by simpa [hK.closure_eq] using frontier_subset_closure hr
  have ha := F.frontier_endpoint hK hs hl
  have hb := F.frontier_endpoint hK hs hr
  exact ⟨ha.resolve_right (fun e ↦ (not_lt_of_ge (F.max_right _ _ hKx')) (e ▸ hlt)),
    hb.resolve_left (fun e ↦ (not_lt_of_ge (F.min_left _ _ hKx)) (e ▸ hlt))⟩

private theorem chart_contains_chord {K : Set Plane} {p : Plane} {ρ : ℝ}
    (hρ : 0 < ρ) (hball : Metric.ball p ρ ⊆ K) (θ : ℝ) :
    ((rotate θ p).1 - ρ/2, (rotate θ p).2) ∈ rotate θ '' K ∧
    ((rotate θ p).1 + ρ/2, (rotate θ p).2) ∈ rotate θ '' K := by
  have hstep (d : ℝ) (hd : |d| < ρ) : ((rotate θ p).1 + d, (rotate θ p).2) ∈ rotate θ '' K := by
    let w : Plane := (Real.cos θ*d,-Real.sin θ*d)
    have hw₁ : |w.1| < ρ := by
      change |Real.cos θ*d| < ρ
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg d) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)).trans_lt hd
    have hw₂ : |w.2| < ρ := by
      change |-Real.sin θ*d| < ρ
      rw [abs_mul, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg d) (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)).trans_lt hd
    have hw : p+w ∈ Metric.ball p ρ := by
      change max |p.1+w.1-p.1| |p.2+w.2-p.2| < ρ
      rw [show p.1+w.1-p.1 = w.1 by ring, show p.2+w.2-p.2 = w.2 by ring]
      exact max_lt hw₁ hw₂
    have hrot : rotate θ w = (d,0) := by
      apply Prod.ext
      · change Real.cos θ*(Real.cos θ*d)-Real.sin θ*(-Real.sin θ*d) = d
        linear_combination congrArg (· * d) (Real.sin_sq_add_cos_sq θ)
      · change Real.sin θ*(Real.cos θ*d)+Real.cos θ*(-Real.sin θ*d) = 0
        ring
    exact ⟨p+w,hball hw, by rw [map_add,hrot]; apply Prod.ext <;> simp⟩
  have hhalf : |ρ/2| < ρ := by rw [abs_of_pos (by linarith : ρ/2>0)]; linarith
  exact ⟨by simpa [sub_eq_add_neg] using hstep (-(ρ/2)) (by rwa [abs_neg]), hstep (ρ/2) hhalf⟩

/- In any direction, choose two equal chords and a central chord of twice their length. -/
private theorem valid_chords_exists_unique {K : Set Plane} (hK : IsCompact K) (hs : StrictConvex ℝ K)
    {p : Plane} {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball p ρ ⊆ K) (θ : ℝ) :
    ∃! C, validChords K (ρ/3) θ C := by
  let e := (rotate θ).toContinuousLinearEquiv
  let J : Set Plane := e '' K
  have hJ : IsCompact J := hK.image e.continuous
  have hsJ : StrictConvex ℝ J := e.strictConvex_image.mpr hs
  have hI : (interior J).Nonempty := by
    change (interior (e.toHomeomorph '' K)).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact (show (interior K).Nonempty from ⟨p, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (Metric.ball_mem_nhds p hρ) hball)⟩).image _
  obtain ⟨F⟩ := sections_of_compact hJ hsJ.convex hI
  have hf := F.width_strictConcave hsJ
  have hc := F.width_continuousOn hJ hsJ
  obtain ⟨q,hq,hunique⟩ := chord_pair_exists_unique F.oriented hf hc
    (F.end_width hsJ (Or.inl rfl)) (F.end_width hsJ (Or.inr rfl))
  have h01 : q.1 ∈ Icc F.low.2 F.high.2 := ⟨hq.1.le,(hq.2.1.trans hq.2.2.1).le⟩
  have h02 : q.2 ∈ Icc F.low.2 F.high.2 := ⟨(hq.1.trans hq.2.1).le,hq.2.2.1.le⟩
  let heights : Fin 3 → ℝ := ![q.1, (q.1+q.2)/2, q.2]
  have hhgt (i : Fin 3) : heights i ∈ Icc F.low.2 F.high.2 := by
    fin_cases i
    · exact h01
    · exact ⟨by change F.low.2 ≤ (q.1+q.2)/2; linarith [h01.1,h02.1],
        by change (q.1+q.2)/2 ≤ F.high.2; linarith [h01.2,h02.2]⟩
    · exact h02
  let C : Chords := fun i ↦ (e.symm (F.left (heights i),heights i),
    e.symm (F.right (heights i),heights i))
  have hrotL (i : Fin 3) : rotate θ (C i).1 = (F.left (heights i),heights i) :=
    e.apply_symm_apply _
  have hrotR (i : Fin 3) : rotate θ (C i).2 = (F.right (heights i),heights i) :=
    e.apply_symm_apply _
  have hlen (i : Fin 3) : chordLength θ (C i) = F.width (heights i) := by
    simp only [chordLength, hrotL, hrotR, Sections.width]
  have hh (i : Fin 3) : chordHeight θ (C i) = heights i := congrArg Prod.snd (hrotL i)
  have hfront {z : Plane} (hz : rotate θ z ∈ frontier J) : z ∈ frontier K := by
    change e.toHomeomorph z ∈ frontier (e.toHomeomorph '' K) at hz
    rw [← e.toHomeomorph.image_frontier] at hz
    exact (e.injective.mem_set_image.mp hz)
  have hρwidth : ρ ≤ 3 * F.width q.1 := by
    obtain ⟨hl,hr⟩ := chart_contains_chord hρ hball θ
    have hle : ρ ≤ F.width (rotate θ p).2 := by
      have h₁ := F.min_left _ _ hl
      have h₂ := F.max_right _ _ hr
      dsimp [Sections.width]
      linarith
    exact hle.trans (width_bound_by_pair hf hc hq (F.ordinate (((rotate θ) p).1-ρ/2,((rotate θ) p).2) hl))
  have hC : validChords K (ρ/3) θ C := by
    refine ⟨fun i ↦ ⟨hfront (by rw [hrotL]; exact F.left_frontier hJ.isClosed _ (hhgt i)),
      hfront (by rw [hrotR]; exact F.right_frontier hJ.isClosed _ (hhgt i)), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hh,hrotR]
    · rw [hlen]; change ρ/3 ≤ F.width q.1; linarith
    · rw [hlen,hlen]; exact hq.2.2.2.1.symm
    · rw [hlen,hlen]; exact hq.2.2.2.2
    · rw [hh,hh]; exact hq.2.1.le
    · rw [hh,hh,hh]; rfl
  refine ⟨C,hC,?_⟩
  intro D hD
  have hDwidth (i : Fin 3) : 0 < chordLength θ (D i) := by
    have hh : 0 < chordLength θ (D 0) := (by linarith : 0 < ρ/3).trans_le hD.2.1
    fin_cases i
    · exact hh
    · change 0 < chordLength θ (D 1); rw [hD.2.2.2.1]; positivity
    · change 0 < chordLength θ (D 2); rwa [hD.2.2.1]
  have hmatch (i : Fin 3) :
      rotate θ (D i).1 = (F.left (chordHeight θ (D i)),chordHeight θ (D i)) ∧
      rotate θ (D i).2 = (F.right (chordHeight θ (D i)),chordHeight θ (D i)) := by
    have hl := hD.1 i |>.1
    have hr := hD.1 i |>.2.1
    have hfr (z : Plane) (hz : z ∈ frontier K) : rotate θ z ∈ frontier J := by
      change e.toHomeomorph z ∈ frontier (e.toHomeomorph '' K)
      rw [← e.toHomeomorph.image_frontier]
      exact mem_image_of_mem _ hz
    have h₁ := hfr _ hl
    have h₂ := hfr _ hr
    have hy : (rotate θ (D i).2).2 = chordHeight θ (D i) := (hD.1 i).2.2.symm
    have hxy := F.ordered_frontier_chord hJ.isClosed hsJ
      (x := (rotate θ (D i).1).1) (x' := (rotate θ (D i).2).1) (y := chordHeight θ (D i))
      h₁
      (by rw [← hy, Prod.eta]; exact h₂)
      (sub_pos.mp (hDwidth i))
    exact ⟨Prod.ext hxy.1 rfl, Prod.ext hxy.2 hy⟩
  have hdlen (i : Fin 3) : chordLength θ (D i) = F.width (chordHeight θ (D i)) := by
    simp only [chordLength, (hmatch i).1, (hmatch i).2, Sections.width]
  have hdb (i : Fin 3) : chordHeight θ (D i) ∈ Ioo F.low.2 F.high.2 := by
    have hpt : rotate θ (D i).1 ∈ J := mem_image_of_mem _ <|
      hK.isClosed.closure_eq ▸ frontier_subset_closure ((hD.1 i).1)
    have hb := F.ordinate _ hpt
    have hn : chordHeight θ (D i) ≠ F.low.2 ∧ chordHeight θ (D i) ≠ F.high.2 := by
      have hwidth : F.width (chordHeight θ (D i)) ≠ 0 := by
        rw [← hdlen]
        exact (hDwidth i).ne'
      exact ⟨fun h ↦ hwidth (F.end_width hsJ (Or.inl h)),
        fun h ↦ hwidth (F.end_width hsJ (Or.inr h))⟩
    exact ⟨lt_of_le_of_ne hb.1 hn.1.symm, lt_of_le_of_ne hb.2 hn.2⟩
  have hhstrict : chordHeight θ (D 0) < chordHeight θ (D 2) := by
    refine lt_of_le_of_ne hD.2.2.2.2.1 (fun he ↦ ?_)
    have hmid : chordHeight θ (D 1) = chordHeight θ (D 0) := by
      rw [hD.2.2.2.2.2, ← he]; ring
    have hh' := hD.2.2.2.1
    rw [hdlen, hdlen, hmid] at hh'
    have hpos := hDwidth 0
    rw [hdlen] at hpos
    linarith
  have hdq : chordPair F.width F.low.2 F.high.2 (chordHeight θ (D 0),chordHeight θ (D 2)) := by
    refine ⟨(hdb 0).1,hhstrict,(hdb 2).2,?_ ,?_⟩
    · simpa only [hdlen] using hD.2.2.1.symm
    · have h := hD.2.2.2.1
      rw [hdlen,hdlen,hD.2.2.2.2.2] at h
      exact h
  have hq' := hunique _ hdq
  have hheight (i : Fin 3) : chordHeight θ (D i) = heights i := by
    fin_cases i
    · change chordHeight θ (D 0) = q.1
      exact congrArg Prod.fst hq'
    · change chordHeight θ (D 1) = (q.1+q.2)/2
      rw [hD.2.2.2.2.2]
      exact congrArg (fun p : ℝ × ℝ ↦ (p.1+p.2)/2) hq'
    · change chordHeight θ (D 2) = q.2
      have hh' := congrArg (fun p : ℝ × ℝ ↦ p.2) hq'
      exact hh'
  funext i
  apply Prod.ext <;> apply (rotate θ).injective
  · rw [(hmatch i).1,hrotL,hheight]
  · rw [(hmatch i).2,hrotR,hheight]


private noncomputable def midpointOffset (θ : ℝ) (C : Chords) : ℝ :=
  (rotate θ (C 0).1).1 + (rotate θ (C 2).2).1 -
    ((rotate θ (C 1).1).1 + (rotate θ (C 1).2).1)

private theorem continuous_midpointOffset : Continuous (fun x : ℝ × Chords ↦ midpointOffset x.1 x.2) := by
  have hL (i : Fin 3) : Continuous (fun x : ℝ × Chords ↦ (rotate x.1 (x.2 i).1).1) := by
    change Continuous (fun x : ℝ × Chords ↦ Real.cos x.1*(x.2 i).1.1-Real.sin x.1*(x.2 i).1.2)
    fun_prop
  have hR (i : Fin 3) : Continuous (fun x : ℝ × Chords ↦ (rotate x.1 (x.2 i).2).1) := by
    change Continuous (fun x : ℝ × Chords ↦ Real.cos x.1*(x.2 i).2.1-Real.sin x.1*(x.2 i).2.2)
    fun_prop
  exact ((hL 0).add (hR 2)).sub ((hL 1).add (hR 1))

private theorem reverse_chords {K : Set Plane} {ε : ℝ} {C : Chords} (h : validChords K ε 0 C) :
    validChords K ε Real.pi ![((C 2).2,(C 2).1),((C 1).2,(C 1).1),((C 0).2,(C 0).1)] := by
  have getY (i : Fin 3) : (C i).1.2 = (C i).2.2 := by
    simpa [chordHeight,rotate_zero] using (h.1 i).2.2
  have hlens := h.2
  simp only [chordLength,chordHeight,rotate_zero] at hlens
  refine ⟨?_, ?_⟩
  · intro i
    have hf (j : Fin 3) : (C j).2 ∈ frontier K ∧ (C j).1 ∈ frontier K ∧
        - (C j).2.2 = - (C j).1.2 := ⟨(h.1 j).2.1,(h.1 j).1,by rw [getY j]⟩
    fin_cases i
    · simpa [chordHeight,rotate_pi] using hf 2
    · simpa [chordHeight,rotate_pi] using hf 1
    · simpa [chordHeight,rotate_pi] using hf 0
  · simp only [chordLength,chordHeight,rotate_pi,Prod.fst_neg,Prod.snd_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    obtain ⟨hmin, houter, hmiddle, hheight, hmean⟩ := hlens
    have y₀ := getY 0
    have y₁ := getY 1
    have y₂ := getY 2
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in
/- A half-turn negates the midpoint offset. A zero gives an affine-regular hexagon. -/
private theorem balanced_chords {K : Set Plane} (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (hint : (interior K).Nonempty) :
    ∃ (ε θ : ℝ) (C : Chords), 0 < ε ∧ validChords K ε θ C ∧ midpointOffset θ C = 0 := by
  classical
  obtain ⟨p,hp⟩ := hint
  obtain ⟨ρ,hρ,hρball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hball : Metric.ball p ρ ⊆ K := hρball.trans interior_subset
  let S := Icc 0 Real.pi
  let G : Set (ℝ × Chords) := {p | p.1 ∈ S ∧ validChords K (ρ / 3) p.1 p.2}
  let pick (θ : S) : Chords := (valid_chords_exists_unique hK hs hρ hball θ).choose
  have hvalid (θ : S) : validChords K (ρ/3) θ (pick θ) :=
    (valid_chords_exists_unique hK hs hρ hball θ).choose_spec.1
  have huniq (θ : S) (C : Chords) (h : validChords K (ρ/3) θ C) : C = pick θ :=
    (valid_chords_exists_unique hK hs hρ hball θ).choose_spec.2 C h
  let B : Set Chords := Set.univ.pi (fun _ : Fin 3 ↦ frontier K ×ˢ frontier K)
  have hfsub : frontier K ⊆ K := by
    intro p hp
    simpa only [hK.isClosed.closure_eq] using frontier_subset_closure hp
  have hfront : IsCompact (frontier K) := hK.of_isClosed_subset (isClosed_frontier : IsClosed (frontier K)) hfsub
  have hb : IsCompact B := isCompact_univ_pi (fun _ ↦ hfront.prod hfront)
  have hgc : IsCompact G := by
    refine ((show IsCompact S from isCompact_Icc).prod hb).of_isClosed_subset
      (valid_chords_graph_closed K _) ?_
    rintro ⟨θ,C⟩ ⟨hθ,hC⟩
    refine ⟨hθ, ?_⟩
    intro i _
    exact ⟨(hC.1 i).1,(hC.1 i).2.1⟩
  have hpick : Continuous pick :=
    continuous_of_compact_graph hgc pick (fun _ h ↦ h.1) (fun θ C ↦
      ⟨fun h ↦ huniq θ C h.2, fun h ↦ h ▸ ⟨θ.2,hvalid θ⟩⟩)
  let d (θ : S) : ℝ := midpointOffset θ (pick θ)
  have hpair : Continuous (fun θ : S ↦ ((θ : ℝ),pick θ)) := continuous_subtype_val.prodMk hpick
  have hd : Continuous d := by
    change Continuous ((fun p : ℝ × Chords ↦ midpointOffset p.1 p.2) ∘ (fun θ : S ↦ ((θ : ℝ),pick θ)))
    exact continuous_midpointOffset.comp hpair
  let zero : S := ⟨0,left_mem_Icc.mpr Real.pi_pos.le⟩
  let half : S := ⟨Real.pi,right_mem_Icc.mpr Real.pi_pos.le⟩
  let C := pick zero
  have hrev : ![((C 2).2,(C 2).1),((C 1).2,(C 1).1),((C 0).2,(C 0).1)] = pick half :=
    huniq half _ (reverse_chords (hvalid zero))
  have hsign : d half = -d zero := by
    have hC : pick zero = C := rfl
    change midpointOffset Real.pi (pick half) = -midpointOffset 0 (pick zero)
    rw [← hrev,hC]
    simp [midpointOffset,rotate_pi,rotate_zero, Matrix.vecHead, Matrix.vecTail]
    ring
  letI : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Icc
  have he : ∃ θ : S, d θ = 0 := by
    rcases le_total 0 (d zero) with hnonneg | hnonpos
    · obtain ⟨x,_,hx⟩ := isPreconnected_univ.intermediate_value (mem_univ half) (mem_univ zero) hd.continuousOn
        (show 0 ∈ Icc (d half) (d zero) from ⟨by linarith,hnonneg⟩)
      exact ⟨x,hx⟩
    · obtain ⟨x,_,hx⟩ := isPreconnected_univ.intermediate_value (mem_univ zero) (mem_univ half) hd.continuousOn
        (show 0 ∈ Icc (d zero) (d half) from ⟨hnonpos,by linarith⟩)
      exact ⟨x,hx⟩
  obtain ⟨θ,hθ⟩ := he
  exact ⟨ρ/3,θ,pick θ,by linarith,hvalid θ,hθ⟩

private def cross (u v : Plane) : ℝ := u.1*v.2-u.2*v.1

private theorem cross_rotate (θ : ℝ) (u v : Plane) : cross (rotate θ u) (rotate θ v) = cross u v := by
  unfold cross
  change (Real.cos θ*u.1-Real.sin θ*u.2)*(Real.sin θ*v.1+Real.cos θ*v.2) -
    (Real.sin θ*u.1+Real.cos θ*u.2)*(Real.cos θ*v.1-Real.sin θ*v.2) = u.1*v.2-u.2*v.1
  linear_combination (u.1*v.2-u.2*v.1) * Real.sin_sq_add_cos_sq θ

private def hexVertices (c u v : Plane) : Set Plane :=
  {c+u,c+u+v,c+v,c-u,c-u-v,c-v}

private theorem affine_hex_on_frontier {K : Set Plane} (hK : IsCompact K)
    (hs : StrictConvex ℝ K) (hint : (interior K).Nonempty) :
    ∃ c u v : Plane, cross u v ≠ 0 ∧ hexVertices c u v ⊆ frontier K := by
  obtain ⟨ε,θ,C,hε,hC,hbal⟩ := balanced_chords hK hs hint
  let l (i : Fin 3) := rotate θ (C i).1
  let r (i : Fin 3) := rotate θ (C i).2
  let c₀ : Plane := (1/2 : ℝ) • (l 0 + r 2)
  let u₀ : Plane := r 0 - c₀
  let v₀ : Plane := r 2 - c₀
  have hy (i : Fin 3) : (l i).2 = (r i).2 := (hC.1 i).2.2
  have hs₀ : ε ≤ (r 0).1-(l 0).1 := hC.2.1
  have hx₂ : (r 2).1-(l 2).1 = (r 0).1-(l 0).1 := hC.2.2.1
  have hx₁ : (r 1).1-(l 1).1 = 2*((r 0).1-(l 0).1) := hC.2.2.2.1
  have ho : (l 0).2 ≤ (l 2).2 := hC.2.2.2.2.1
  have hm : (l 1).2 = ((l 0).2+(l 2).2)/2 := hC.2.2.2.2.2
  have hb : (l 0).1+(r 2).1 = (l 1).1+(r 1).1 := sub_eq_zero.mp hbal
  have hlt : (l 0).2 < (l 2).2 := by
    refine lt_of_le_of_ne ho (fun he ↦ ?_)
    have hmid : (l 1).2 = (l 0).2 := by linarith
    have hcpt : (l 0).2 = (r 0).2 := hy 0
    let J := (rotate θ).toContinuousLinearEquiv '' K
    have hc : IsCompact J := hK.image (rotate θ).toContinuousLinearEquiv.continuous
    have hJ : StrictConvex ℝ J := (rotate θ).toContinuousLinearEquiv.strictConvex_image.mpr hs
    have hi : (interior J).Nonempty := by
      change (interior ((rotate θ).toContinuousLinearEquiv.toHomeomorph '' K)).Nonempty
      rw [← Homeomorph.image_interior]
      exact hint.image _
    obtain ⟨F⟩ := sections_of_compact hc hJ.convex hi
    have hF (z : Plane) (hz : z ∈ frontier K) : rotate θ z ∈ frontier J := by
      change (rotate θ).toContinuousLinearEquiv.toHomeomorph z ∈
        frontier ((rotate θ).toContinuousLinearEquiv.toHomeomorph '' K)
      rw [← Homeomorph.image_frontier]
      exact mem_image_of_mem _ hz
    have hpair (i : Fin 3) (hpos : (l i).1 < (r i).1) :
        (r i).1 - (l i).1 = F.width (l i).2 := by
      have hl : ((l i).1,(l i).2) ∈ frontier J := hF (C i).1 (hC.1 i).1
      have hr : ((r i).1,(l i).2) ∈ frontier J := by rw [hy i]; exact hF (C i).2 (hC.1 i).2.1
      obtain ⟨hL,hR⟩ := F.ordered_frontier_chord hc.isClosed hJ hl hr hpos
      rw [hL,hR]; rfl
    have h₀ := hpair 0 (by linarith)
    have h₁ := hpair 1 (by linarith)
    rw [hmid] at h₁
    linarith
  have hdet : cross u₀ v₀ ≠ 0 := by
    have hc : cross u₀ v₀=((r 0).1-(l 0).1)*(((l 2).2-(l 0).2)/2) := by
      dsimp [cross,u₀,v₀,c₀]
      simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← hy 0,← hy 2]
      ring
    rw [hc]
    exact (mul_pos (by linarith) (by linarith)).ne'
  have hA : c₀ + u₀ = r 0 := by simp [u₀]
  have hB : c₀ + u₀ + v₀ = r 1 := by
    apply Prod.ext <;> simp only [u₀,v₀,c₀,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
      Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith [hy 0,hy 1,hy 2]
  have hD : c₀ - u₀ = l 2 := by
    apply Prod.ext <;> simp only [u₀,c₀,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
      Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith [hy 0,hy 2]
  have hE : c₀ - u₀ - v₀ = l 1 := by
    apply Prod.ext <;> simp only [u₀,v₀,c₀,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
      Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith [hy 0,hy 1,hy 2]
  have hF : c₀ - v₀ = l 0 := by
    apply Prod.ext <;> simp only [v₀,c₀,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
      Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith
  let e := rotate θ
  refine ⟨e.symm c₀,e.symm u₀,e.symm v₀,?_,?_⟩
  · rw [← cross_rotate θ]
    change cross (e (e.symm u₀)) (e (e.symm v₀)) ≠ 0
    simpa only [e.apply_symm_apply] using hdet
  · have hA' := congrArg e.symm hA
    have hB' := congrArg e.symm hB
    have hD' := congrArg e.symm hD
    have hE' := congrArg e.symm hE
    have hF' := congrArg e.symm hF
    have hC' : c₀+v₀=r 2 := by simp [v₀]
    have hC'' := congrArg e.symm hC'
    change e.symm (c₀+u₀) = e.symm (e (C 0).2) at hA'
    change e.symm (c₀+u₀+v₀) = e.symm (e (C 1).2) at hB'
    change e.symm (c₀+v₀) = e.symm (e (C 2).2) at hC''
    change e.symm (c₀-u₀) = e.symm (e (C 2).1) at hD'
    change e.symm (c₀-u₀-v₀) = e.symm (e (C 1).1) at hE'
    change e.symm (c₀-v₀) = e.symm (e (C 0).1) at hF'
    simp only [map_add,map_sub,e.symm_apply_apply] at hA' hB' hC'' hD' hE' hF'
    rw [hexVertices,hB',hE',hA',hC'',hD',hF']
    rintro z (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [(hC.1 0).2.1,(hC.1 1).2.1,(hC.1 2).2.1,(hC.1 2).1,(hC.1 1).1,(hC.1 0).1]

end Mo470946Ours

open Set Filter MeasureTheory
open scoped Topology

namespace Mo470946Ours

private noncomputable def squareRadius (p : Plane) : ℝ := p.1^2+p.2^2

/- Approximate the body from outside by strictly convex distance sublevel sets. -/
private theorem infDist_convexOn {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K) :
    ConvexOn ℝ univ (fun p ↦ Metric.infDist p K) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨u,hu,hxu⟩ := hK.exists_infDist_eq_dist hne x
  obtain ⟨v,hv,hyv⟩ := hK.exists_infDist_eq_dist hne y
  calc
    _ ≤ dist (a • x+b • y) (a • u+b • v) := Metric.infDist_le_dist_of_mem (hc hu hv ha hb hab)
    _ = ‖a • (x-u)+b • (y-v)‖ := by
      rw [dist_eq_norm,smul_sub,smul_sub]
      congr 1
      abel
    _ ≤ ‖a • (x-u)‖+‖b • (y-v)‖ := norm_add_le _ _
    _ = _ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
      ← dist_eq_norm, hxu, hyv, smul_eq_mul]

private theorem squareRadius_strict : StrictConvexOn ℝ (univ : Set Plane) squareRadius := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hpos : 0 < squareRadius (x-y) := by
    rw [squareRadius,Prod.fst_sub,Prod.snd_sub]
    rcases eq_or_ne x.1 y.1 with e₁ | e₁
    · have e₂ : x.2 ≠ y.2 := fun e ↦ hxy (Prod.ext e₁ e)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr e₂)) 
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr e₁)) (sq_nonneg _)
  have he : squareRadius (a • x+b • y) =
      a*squareRadius x + b*squareRadius y - (a*b)*squareRadius (x-y) := by
    simp only [squareRadius,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    rw [show b=1-a by linarith]
    ring
  rw [he]
  simp only [smul_eq_mul]
  linarith only [mul_pos (mul_pos ha hb) hpos]

private def outerApprox (K : Set Plane) (R ε : ℝ) : Set Plane :=
  {p | Metric.infDist p K + ε*squareRadius p ≤ ε*R^2}

private theorem outerApprox_contains {K : Set Plane} {R ε : ℝ} (hε : 0 < ε)
    (hR : ∀ p ∈ K, squareRadius p ≤ R^2) : K ⊆ outerApprox K R ε := by
  intro p hp
  change Metric.infDist p K + ε*squareRadius p ≤ ε*R^2
  rw [Metric.infDist_zero_of_mem hp,zero_add]
  exact mul_le_mul_of_nonneg_left (hR p hp) hε.le

private theorem outerApprox_bound {K : Set Plane} {R ε : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    outerApprox K R ε ⊆ Metric.closedBall 0 R := by
  intro p hp
  change Metric.infDist p K + ε*squareRadius p ≤ ε*R^2 at hp
  have hp' : ε*squareRadius p ≤ ε*R^2 := by linarith [Metric.infDist_nonneg (x := p) (s := K)]
  have hsq : squareRadius p ≤ R^2 := by
    by_contra! h
    exact (not_lt_of_ge hp') (mul_lt_mul_of_pos_left h hε)
  change max |p.1-0| |p.2-0| ≤ R
  simp only [sub_zero]
  apply max_le
  · apply (sq_le_sq₀ (abs_nonneg _) hR.le).mp
    rw [sq_abs]
    unfold squareRadius at hsq
    linarith only [hsq,sq_nonneg p.2]
  · apply (sq_le_sq₀ (abs_nonneg _) hR.le).mp
    rw [sq_abs]
    unfold squareRadius at hsq
    linarith only [hsq,sq_nonneg p.1]

private theorem outerApprox_compact {K : Set Plane} {R ε : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    IsCompact (outerApprox K R ε) := by
  refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset ?_ (outerApprox_bound hε hR)
  have hf : Continuous (fun p : Plane ↦ Metric.infDist p K + ε*squareRadius p) := by
    have hq : Continuous squareRadius := by unfold squareRadius; fun_prop
    exact (Metric.continuous_infDist_pt K).add (continuous_const.mul hq)
  exact isClosed_le hf continuous_const

private theorem outerApprox_strict {K : Set Plane} {R ε : ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) (hc : Convex ℝ K) (hε : 0 < ε) : StrictConvex ℝ (outerApprox K R ε) := by
  let f (p : Plane) := Metric.infDist p K + ε*squareRadius p
  have hf : Continuous f := by
    have hq : Continuous squareRadius := by unfold squareRadius; fun_prop
    exact (Metric.continuous_infDist_pt K).add (continuous_const.mul hq)
  have hq : StrictConvexOn ℝ (univ : Set Plane) (fun p ↦ ε*squareRadius p) := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hs := squareRadius_strict.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at hs ⊢
    nlinarith only [mul_lt_mul_of_pos_left hs hε]
  have hstrict : StrictConvexOn ℝ (univ : Set Plane) f := (infDist_convexOn hK hne hc).add_strictConvexOn hq
  intro x hx y hy hxy a b ha hb hab
  have lt := hstrict.2 (mem_univ x) (mem_univ y) hxy ha hb hab
  have hx' : f x ≤ ε*R^2 := hx
  have hy' : f y ≤ ε*R^2 := hy
  have hlt : f (a • x + b • y) < ε*R^2 := by
    simp only [smul_eq_mul] at lt
    have hform : a*(ε*R^2)+b*(ε*R^2)=ε*R^2 := by rw [← add_mul,hab,one_mul]
    linarith only [lt, mul_le_mul_of_nonneg_left hx' ha.le,mul_le_mul_of_nonneg_left hy' hb.le,hform]
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset ((isOpen_lt hf continuous_const).mem_nhds hlt)
    (fun p h ↦ show f p ≤ ε*R^2 from le_of_lt h))

private theorem outerApprox_distance {K : Set Plane} {R ε : ℝ} (hε : 0 < ε)
    {p : Plane} (hp : p ∈ outerApprox K R ε) : Metric.infDist p K ≤ ε*R^2 := by
  change Metric.infDist p K + ε*squareRadius p ≤ ε*R^2 at hp
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hε.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))) hp

/- Use compactness and the determinant bound to pass a nondegenerate hexagon to the limit. -/
private theorem has_large_hex {K : Set Plane} (hK : IsCompact K) (hcv : Convex ℝ K)
    (hint : (interior K).Nonempty) {mass : ℝ} (hvol : ENNReal.ofReal mass ≤ volume K) :
    ∃ c u v : Plane, (2:ℝ)/9 * mass ≤ |cross u v| ∧ hexVertices c u v ⊆ K := by
  obtain ⟨p,hp,hmax⟩ := hK.exists_isMaxOn (hint.mono interior_subset)
    (show Continuous squareRadius by unfold squareRadius; fun_prop).continuousOn
  let R := squareRadius p + 1
  have hR : 0 < R := by dsimp [R,squareRadius]; positivity
  have hr (x : Plane) (hx : x ∈ K) : squareRadius x ≤ R^2 := by
    have hh : squareRadius x ≤ squareRadius p := hmax hx
    have hn : 0 ≤ squareRadius p := by unfold squareRadius; positivity
    dsimp [R]
    nlinarith only [hh,hn,sq_nonneg (squareRadius p)]
  let ε (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let A n := outerApprox K R (ε n)
  have hA (n : ℕ) : K ⊆ A n := outerApprox_contains (hε n) hr
  have hcA (n : ℕ) : IsCompact (A n) := outerApprox_compact (hε n) hR
  have hsA (n : ℕ) : StrictConvex ℝ (A n) := outerApprox_strict hK (hint.mono interior_subset) hcv (hε n)
  have hiA (n : ℕ) : (interior (A n)).Nonempty := hint.mono (interior_mono (hA n))
  have hchoice (n : ℕ) : ∃ c u v : Plane, (2:ℝ)/9 * mass ≤ |cross u v| ∧ hexVertices c u v ⊆ A n := by
    obtain ⟨c,u,v,hdet,hvert⟩ := affine_hex_on_frontier (hcA n) (hsA n) (hiA n)
    have hb := body_volume_bound (hsA n).convex (hcA n).isClosed (hiA n) hdet hvert
    have hvol' : ENNReal.ofReal mass ≤ ENNReal.ofReal ((9/2)*|cross u v|) :=
      (hvol.trans (measure_mono (hA n))).trans hb
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol'
    refine ⟨c,u,v,by linarith, ?_⟩
    intro x hx
    rw [← (hcA n).isClosed.closure_eq]
    exact frontier_subset_closure (hvert hx)
  choose c u v hD hV using hchoice
  have hb (n : ℕ) : A n ⊆ Metric.closedBall (0 : Plane) R := outerApprox_bound (hε n) hR
  have hcenter (n : ℕ) : c n ∈ A n := by
    have hp : c n + u n ∈ A n := hV n (by simp [hexVertices])
    have hq : c n - u n ∈ A n := hV n (by simp [hexVertices])
    have hf := (hsA n).convex hp hq (show 0 ≤ (1/2:ℝ) by norm_num)
      (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
    convert hf using 1
    apply Prod.ext <;> simp [smul_eq_mul] <;> ring
  have hbound (n : ℕ) (w : Plane) (hw : c n+w ∈ A n) : w ∈ Metric.closedBall (0 : Plane) (2*R) := by
    have hcw := hb n hw
    have hcc := hb n (hcenter n)
    rw [Metric.mem_closedBall, dist_zero_right] at hcw hcc ⊢
    rw [show w = (c n+w)-c n by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  let data (n : ℕ) := (c n,u n,v n)
  let B := (Metric.closedBall (0 : Plane) R) ×ˢ
    (Metric.closedBall (0 : Plane) (2*R)) ×ˢ (Metric.closedBall (0 : Plane) (2*R))
  have hB : IsCompact B := by
    have ha := isCompact_closedBall (0 : Plane) R
    have hb := isCompact_closedBall (0 : Plane) (2*R)
    exact ha.prod (hb.prod hb)
  have hdata (n : ℕ) : data n ∈ B :=
    ⟨hb n (hcenter n),hbound n (u n) (hV n (by simp [hexVertices])),
      hbound n (v n) (hV n (by simp [hexVertices]))⟩
  obtain ⟨⟨l,m,k⟩,_,ψ,hψ,ht⟩ := hB.tendsto_subseq hdata
  have hcont : Continuous (fun a : Plane × Plane × Plane ↦ |cross a.2.1 a.2.2|) := by unfold cross; fun_prop
  have hdet : (2:ℝ)/9 * mass ≤ |cross m k| :=
    isClosed_Ici.mem_of_tendsto (hcont.continuousAt.tendsto.comp ht) (.of_forall (fun n ↦ hD (ψ n)))
  have hlim (f : Plane × Plane × Plane → Plane) (hf : Continuous f)
      (hmem : ∀ z : Plane × Plane × Plane, f z ∈ hexVertices z.1 z.2.1 z.2.2) :
      f (l,m,k) ∈ K := by
    have hi : Tendsto (fun n ↦ Metric.infDist (f (data (ψ n))) K) atTop (𝓝 (Metric.infDist (f (l,m,k)) K)) :=
      (Metric.continuous_infDist_pt K).continuousAt.tendsto.comp (hf.continuousAt.tendsto.comp ht)
    have hm : Tendsto (fun n ↦ ε (ψ n) * R^2) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using (hεlim.comp hψ.tendsto_atTop).mul_const (R^2)
    have hle : Metric.infDist (f (l,m,k)) K ≤ 0 := le_of_tendsto_of_tendsto' hi hm
      (fun n ↦ outerApprox_distance (hε _) (hV _ (hmem (data (ψ n)))))
    exact (hK.isClosed.mem_iff_infDist_zero (hint.mono interior_subset)).mpr
      (le_antisymm hle Metric.infDist_nonneg)
  refine ⟨l,m,k,hdet,?_⟩
  rintro z (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact hlim (fun z ↦ z.1+z.2.1) (by fun_prop) (by intro z; simp [hexVertices])
  · exact hlim (fun z ↦ z.1+z.2.1+z.2.2) (by fun_prop) (by intro z; simp [hexVertices])
  · exact hlim (fun z ↦ z.1+z.2.2) (by fun_prop) (by intro z; simp [hexVertices])
  · exact hlim (fun z ↦ z.1-z.2.1) (by fun_prop) (by intro z; simp [hexVertices])
  · exact hlim (fun z ↦ z.1-z.2.1-z.2.2) (by fun_prop) (by intro z; simp [hexVertices])
  · exact hlim (fun z ↦ z.1-z.2.2) (by fun_prop) (by intro z; simp [hexVertices])

private theorem compact_attainment (K : ConvexBody Plane) (hunit : volume (K : Set Plane) = 1) :
    ∃ c u v : Plane, cross u v ≠ 0 ∧ hexagon c u v ⊆ (K : Set Plane) ∧
      volume (hexagon c u v) = (2 : ENNReal) / 3 := by
  have hclosed : IsClosed (K : Set Plane) := K.isCompact.isClosed
  have hint : (interior (K : Set Plane)).Nonempty := by
    have hf := K.convex.addHaar_frontier (volume : Measure Plane)
    have hi := measure_interior_of_null_frontier hf
    rw [hunit] at hi
    simpa [← Set.nonempty_iff_ne_empty] using (show interior (K : Set Plane) ≠ ∅ from
      fun h ↦ by rw [h, measure_empty] at hi; exact zero_ne_one hi)
  obtain ⟨c,u,v,hdet0,hV⟩ := has_large_hex K.isCompact K.convex hint (mass := 1)
    (by simpa [hunit])
  have hdet : (2:ℝ)/9 ≤ |cross u v| := by simpa using hdet0
  let d := |cross u v|
  have hd : 0 < d := (by norm_num : 0 < (2:ℝ)/9).trans_le hdet
  let s := Real.sqrt (((2:ℝ)/9)/d)
  have hs : 0 < s := Real.sqrt_pos_of_pos (div_pos (by norm_num) hd)
  have hss : s^2 = ((2:ℝ)/9)/d := Real.sq_sqrt (div_nonneg (by norm_num) hd.le)
  have hsle : s ≤ 1 := by
    apply (sq_le_sq₀ hs.le zero_le_one).mp
    rw [hss,one_pow]
    exact (div_le_one hd).mpr hdet
  have hc : c ∈ (K : Set Plane) := by
    have hab := K.convex (hV (show c+u ∈ hexVertices c u v by simp [hexVertices]))
      (hV (show c-u ∈ hexVertices c u v by simp [hexVertices]))
      (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
    convert hab using 1
    apply Prod.ext <;> simp [smul_eq_mul] <;> ring
  have hcontract (p : Plane) (hp : p ∈ (K : Set Plane)) : c + s • (p-c) ∈ (K : Set Plane) := by
    have h := K.convex hc hp (sub_nonneg.mpr hsle) hs.le (by ring : 1-s+s=1)
    convert h using 1
    apply Prod.ext <;> simp [smul_eq_mul] <;> ring
  have hdet' : |cross (s • u) (s • v)| = (2:ℝ)/9 := by
    have h := show cross (s • u) (s • v) = s^2 * cross u v by simp [cross,smul_eq_mul]; ring
    rw [h,abs_mul,abs_of_nonneg (sq_nonneg _), hss]
    change ((2:ℝ)/9)/d*d = 2/9
    exact div_mul_cancel₀ _ hd.ne'
  refine ⟨c,s • u,s • v,?_,?_,?_⟩
  · have hp : 0 < |cross (s • u) (s • v)| := by rw [hdet']; norm_num
    exact abs_pos.mp hp
  · apply convexHull_min _ K.convex
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · convert hcontract (c+u) (hV (by simp [hexVertices])) using 1
      apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    · convert hcontract (c+u+v) (hV (by simp [hexVertices])) using 1
      apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    · convert hcontract (c+v) (hV (by simp [hexVertices])) using 1
      apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    · convert hcontract (c-u) (hV (by simp [hexVertices])) using 1
      apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    · convert hcontract (c-u-v) (hV (by simp [hexVertices])) using 1
      apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    · convert hcontract (c-v) (hV (by simp [hexVertices])) using 1
      apply Prod.ext <;> simp [smul_eq_mul] <;> ring
  · rw [hexagon_volume]
    change ENNReal.ofReal |cross (s • u) (s • v)| * 3 = _
    rw [hdet', ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    rw [show (2:ℝ)/9*3 = 2/3 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

private theorem convex_interior_of_pos {S : Set Plane} (hS : Convex ℝ S)
    (hpos : 0 < volume S) : (interior S).Nonempty := by
  have hvol := measure_interior_of_null_frontier (hS.addHaar_frontier (volume : Measure Plane))
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hvol
  exact hpos.ne hvol

open Set MeasureTheory

/- Transport from `ℝ × ℝ` to `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toPlane : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem toPlane_mp : MeasurePreserving (toPlane : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) volume volume := by
  have h1 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have h2 := volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

theorem toPlane_image_volume (s : Set (EuclideanSpace ℝ (Fin 2))) : volume (toPlane '' s) = volume s := by
  have h := toPlane_mp.measure_preimage_emb toPlane.toHomeomorph.measurableEmbedding (toPlane '' s)
  rw [Set.preimage_image_eq _ toPlane.injective] at h
  exact h.symm


theorem transported :
    ∀ K : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ K → IsCompact K → volume K = 1 →
    ∃ c u v w : EuclideanSpace ℝ (Fin 2), OMA.S_mo_470946.symHexagon c u v w ⊆ K ∧
      (2 / 3 : ENNReal) ≤ volume (OMA.S_mo_470946.symHexagon c u v w) := by
  intro K hK hKc hvol
  have hne : K.Nonempty := by
    rcases K.eq_empty_or_nonempty with h | h
    · simp [h] at hvol
    · exact h
  let K' : ConvexBody (ℝ × ℝ) :=
    ⟨toPlane '' K, hK.linear_image toPlane.toLinearEquiv.toLinearMap, hKc.image toPlane.continuous, hne.image _⟩
  have hvol' : volume (K' : Set (ℝ × ℝ)) = 1 := by
    rw [show (K' : Set (ℝ × ℝ)) = toPlane '' K from rfl, toPlane_image_volume, hvol]
  obtain ⟨c, u, v, -, hsub, hv⟩ := compact_attainment K' hvol'
  have key : OMA.S_mo_470946.symHexagon (toPlane.symm c) (toPlane.symm u) (toPlane.symm (u + v))
      (toPlane.symm v) = toPlane.symm '' hexagon c u v := by
    unfold OMA.S_mo_470946.symHexagon hexagon
    have := (toPlane.symm.toLinearEquiv.toLinearMap).image_convexHull
      ({c + u, c + u + v, c + v, c - u, c - u - v, c - v} : Set (ℝ × ℝ))
    erw [this]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton]
    simp [map_add, map_sub, add_assoc, sub_sub]
  refine ⟨toPlane.symm c, toPlane.symm u, toPlane.symm (u + v), toPlane.symm v, ?_, ?_⟩
  · rw [key]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨k, hk, rfl⟩ := hsub hp
    simpa using hk
  · rw [key]
    have h := toPlane_image_volume (toPlane.symm '' hexagon c u v)
    rw [Set.image_image] at h
    simp only [ContinuousLinearEquiv.apply_symm_apply, Set.image_id'] at h
    rw [← h, hv]

end Mo470946Ours

theorem OMA.solution : type_of% @OMA.S_mo_470946.main := by
  exact Mo470946Ours.transported
