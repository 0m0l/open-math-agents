import OMAStatements.S_mo_284119
import Mathlib

/-!
# Two random cuts of a disk and the four face areas of a tetrahedron

For an interior point at distance r from the center, take the inward ray
as the reference direction. Along a ray at angle t the distance to the
boundary is r cos t + √(1 − r² sin² t). Its squared length divided by two
is the derivative in t of the function F in the statement. Integrating
in polar coordinates gives the area F(r,a) of the upper sector between
angles 0 and a, and reflecting gives the corresponding lower sector.

Four positive numbers are face areas exactly when each is less than the
sum of the other three. For sufficiency join two triangles on a common
diagonal in perpendicular planes. Their sides give area vectors A,B,C
with prescribed lengths and prescribed length of A+B+C. The three cross
products B×C, C×A, A×B, with one common scale, give tetrahedron vertices.
Necessity follows from strict triangle inequalities for independent normals.

Three of the disk pieces always have area less than π/2. The deciding
test is F(r,a)+F(r,b)<π/2 for the piece containing the inward ray.
Its radial derivative is positive for interior angles. A nonempty open
set of samples passes the test at the smaller radius and fails at the
larger one. This gives a strict comparison of the two probability laws.

The probability integrals in the statement evaluate numerically to about
0.26406252 for a uniform area point and 0.41424770 for a uniform radius.
The formal result proves the integral formulas and their strict ordering.

Source: https://mathoverflow.net/questions/284119
-/
open OMA.S_mo_284119 OMA.S_mo_284119.TetraAreas Matrix Real
namespace DiskTetrahedron

private theorem dot_nonneg (x : Point) : 0≤x ⬝ᵥ x := by
  rw [vec3_dotProduct]; nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
private theorem dot_pos (x : Point) (hx : x ≠ 0) : 0<x ⬝ᵥ x := by
  by_contra! hn
  have zero := le_antisymm hn (dot_nonneg x)
  rw [vec3_dotProduct] at zero
  have e0 : x 0*x 0=0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have e1 : x 1*x 1=0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have e2 : x 2*x 2=0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  apply hx; funext i; fin_cases i
  · exact mul_self_eq_zero.mp e0
  · exact mul_self_eq_zero.mp e1
  · exact mul_self_eq_zero.mp e2

private theorem len_sq (x : Point) : length x ^2 = x ⬝ᵥ x := Real.sq_sqrt (dot_nonneg x)
private theorem len_pos (x : Point) (hx : x ≠ 0) : 0 < length x := Real.sqrt_pos.mpr (dot_pos x hx)
private theorem len_nonneg (x : Point) : 0≤length x := Real.sqrt_nonneg _
private theorem dot_le_length (x y : Point) : x ⬝ᵥ y ≤ length x*length y := by
  have h := dot_nonneg (x ⨯₃ y)
  rw [cross_dot_cross,dotProduct_comm y x] at h
  rw [← len_sq,← len_sq] at h
  nlinarith [mul_nonneg (len_nonneg x) (len_nonneg y),sq_nonneg (length x*length y-x ⬝ᵥ y),
    sq_nonneg (length x*length y+x ⬝ᵥ y)]
private theorem dot_lt_length (x y : Point) (hxy : x ⨯₃ y ≠ 0) : x ⬝ᵥ y < length x*length y := by
  have h := dot_pos _ hxy
  rw [cross_dot_cross,dotProduct_comm y x,← len_sq,← len_sq] at h
  apply lt_of_le_of_ne (dot_le_length x y)
  intro he; rw [he] at h; nlinarith
private theorem len_sum_sq (x y : Point) :
    length (x+y)^2 = length x^2 + 2*(x ⬝ᵥ y) + length y^2 := by
  rw [len_sq,len_sq,len_sq,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm y x]; ring
private theorem len_add (x y : Point) : length (x+y) ≤ length x + length y := by
  have h := dot_le_length x y
  have h' := len_sum_sq x y
  nlinarith [len_nonneg x,len_nonneg y,len_nonneg (x+y),sq_nonneg (length (x+y)-(length x+length y))]
private theorem len_add_lt (x y : Point) (h : x ⨯₃ y ≠ 0) : length (x+y) < length x+length y := by
  apply lt_of_le_of_ne (len_add x y)
  intro e
  have eq := len_sum_sq x y
  rw [e] at eq; nlinarith [dot_lt_length x y h]
theorem strict_polygon (x y z : Point) (h : z ⬝ᵥ (x ⨯₃ y) ≠ 0) :
    length (x+y+z) < length x + length y + length z := by
  have pe : x ⨯₃ y ≠ 0 := by intro eq; exact h (by simp [eq])
  linarith [len_add (x+y) z,len_add_lt x y pe]

/-- A triangle with side lengths a and b whose endpoints are separated by L.
The altitude is strictly positive. -/
private theorem triangle_coordinates {a b L : ℝ} (ha : 0<a) (hb : 0<b) (hL : 0<L)
    (h1 : a-b<L) (h2 : b-a<L) (h3 : L<a+b) :
    ∃ t h : ℝ, 0<h ∧ t^2+h^2=a^2 ∧ (L-t)^2+h^2=b^2 := by
  let t := (a^2-b^2+L^2)/(2*L)
  have id : 2*L*t = a^2-b^2+L^2 := by dsimp [t]; field_simp
  have big : 0 < (a+b+L)*(a+b-L)*(L+a-b)*(L+b-a) := by
    apply mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have det : (2*L)^2*(a^2-t^2) = (a+b+L)*(a+b-L)*(L+a-b)*(L+b-a) := by
    calc _ = (2*L)^2*a^2-(2*L*t)^2 := by ring
         _ = _ := by rw [id]; ring
  have hpos : 0<a^2-t^2 := pos_of_mul_pos_right (det ▸ big) (sq_nonneg _)
  refine ⟨t,sqrt (a^2-t^2),sqrt_pos.mpr hpos,?_,?_⟩ <;> rw [sq_sqrt hpos.le] <;> nlinarith

theorem area_vectors {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (ha' : a<b+c+d) (hb' : b<a+c+d) (hc' : c<a+b+d) (hd' : d<a+b+c) :
    ∃ A B C : Point, 0 < A ⬝ᵥ (B ⨯₃ C) ∧ length A=a ∧ length B=b ∧ length C=c ∧ length (A+B+C)=d := by
  let lo := max (max (a-b) (b-a)) (max (c-d) (d-c))
  let hi := min (a+b) (c+d)
  have gap : lo < hi := by
    dsimp [lo,hi]
    simp only [max_lt_iff,lt_min_iff]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨L,lL,Lh⟩ := exists_between gap
  dsimp [lo,hi] at lL Lh
  simp only [max_lt_iff] at lL
  simp only [lt_min_iff] at Lh
  have Lpos : 0<L := by linarith [lL.1.1,lL.1.2]
  obtain ⟨t,h,hh,ht,ht'⟩ := triangle_coordinates ha hb Lpos lL.1.1 lL.1.2 Lh.1
  obtain ⟨s,k,hk,hs,hs'⟩ := triangle_coordinates hc hd Lpos lL.2.1 lL.2.2 Lh.2
  refine ⟨![t,h,0],![L-t,-h,0],![-s,0,-k],?_,?_,?_,?_,?_⟩
  · simp [cross_apply]; nlinarith [mul_pos (mul_pos Lpos hh) hk]
  all_goals
    unfold length
    apply (Real.sqrt_eq_iff_mul_self_eq (dot_nonneg _) (by positivity)).mpr
    simp
    nlinarith

private theorem dual_cross (x y z : Point) :
    (z ⨯₃ x) ⨯₃ (x ⨯₃ y) = (x ⬝ᵥ (y ⨯₃ z)) • x := by
  funext i; fin_cases i <;> simp [cross_apply,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail] <;> ring

private theorem fourth_cross (x y z : Point) :
    (y-x) ⨯₃ (z-x) = (y ⨯₃ z) + (z ⨯₃ x) + (x ⨯₃ y) := by
  funext i; fin_cases i <;> simp [cross_apply,Pi.sub_apply,Pi.add_apply] <;> ring

private theorem len_scale (t : ℝ) (x : Point) : length (t • x) = |t| * length x := by
  unfold length
  rw [smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self_eq_abs]

private theorem normals_to_tetra (A B C : Point) (ht : 0 < A ⬝ᵥ (B ⨯₃ C)) :
    Realizes (length A) (length B) (length C) (length (A+B+C)) := by
  let t := A ⬝ᵥ (B ⨯₃ C)
  let k := sqrt (2/t)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos (by norm_num) ht)
  have hkt : k*k*t=2 := by
    rw [← sq,show k^2=2/t from Real.sq_sqrt (div_pos (by norm_num) ht).le]
    exact div_mul_cancel₀ _ ht.ne'
  let u := k • (B ⨯₃ C)
  let v := k • (C ⨯₃ A)
  let w := k • (A ⨯₃ B)
  have rel (X Y Z : Point) (h : X ⬝ᵥ (Y ⨯₃ Z) = t) :
      (k • (Z ⨯₃ X)) ⨯₃ (k • (X ⨯₃ Y)) = (2:ℝ) • X := by
    simp only [map_smul,LinearMap.smul_apply,dual_cross,h,smul_smul]
    rw [← mul_assoc,hkt]
  have vwc : v ⨯₃ w = (2:ℝ) • A := rel A B C rfl
  have wuc : w ⨯₃ u = (2:ℝ) • B := rel B C A (triple_product_permutation A B C).symm
  have uvc : u ⨯₃ v = (2:ℝ) • C := rel C A B (triple_product_permutation C A B)
  refine ⟨u,v,w,?_,?_,?_,?_,?_⟩
  · rw [vwc]; dsimp [u]; rw [smul_dotProduct,dotProduct_smul,dotProduct_comm (B ⨯₃ C) A]
    change k*(2*t) ≠ 0
    exact (mul_pos hk (mul_pos (by norm_num) ht)).ne'
  · simp [faceArea,vwc,len_scale]
  · simp [faceArea,wuc,len_scale]
  · simp [faceArea,uvc,len_scale]
  · rw [faceArea,fourth_cross,vwc,wuc,uvc,← smul_add,← smul_add,len_scale]; simp

private theorem inequalities (X Y Z : Point) (vol : X ⬝ᵥ (Y ⨯₃ Z) ≠ 0) :
    let W := X+Y+Z
    0<length X ∧ 0<length Y ∧ 0<length Z ∧ 0<length W ∧
    length X < length Y+length Z+length W ∧ length Y < length X+length Z+length W ∧
    length Z < length X+length Y+length W ∧ length W < length X+length Y+length Z := by
  let W := X+Y+Z
  have rot : ∀ x y z : Point, x ⬝ᵥ (y ⨯₃ z) ≠ 0 → y ⬝ᵥ (z ⨯₃ x) ≠ 0 :=
    fun x y z h => (triple_product_permutation x y z) ▸ h
  have r := rot _ _ _ vol
  have s := rot _ _ _ r
  have off (x y z : Point) (h : x ⬝ᵥ (y ⨯₃ z) ≠ 0) :
      0 < length (x+y+z) ∧ length x < length y + length z + length (x+y+z) := by
    have nz : (x+y+z) ⬝ᵥ (y ⨯₃ z) ≠ 0 := by simp [add_dotProduct,h]
    have ne : x+y+z ≠ 0 := by intro eq; exact nz (by simp [eq])
    have ng : -(x+y+z) ⬝ᵥ (y ⨯₃ z) ≠ 0 := by rw [neg_dotProduct]; exact neg_ne_zero.mpr nz
    have hlt := strict_polygon y z (-(x+y+z)) ng
    have e : y+z+ -(x+y+z) = -x := by abel
    have neg_len (p : Point) : length (-p)=length p := by simp [length]
    rw [e,neg_len,neg_len] at hlt
    exact ⟨len_pos _ ne,hlt⟩
  have x := off _ _ _ vol
  have y := off _ _ _ r
  have z := off _ _ _ s
  have ey : Y+Z+X=W := by dsimp [W]; abel
  have ez : Z+X+Y=W := by dsimp [W]; abel
  rw [ey] at y; rw [ez] at z
  have pos (p q r : Point) (h : p ⬝ᵥ (q ⨯₃ r) ≠ 0) := len_pos p (by intro eq; exact h (by simp [eq]))
  exact ⟨pos _ _ _ vol,pos _ _ _ r,pos _ _ _ s,x.1,x.2,by linarith [y.2],z.2,strict_polygon X Y Z s⟩

theorem characterization (a b c d : ℝ) : Realizes a b c d ↔
  0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a<b+c+d ∧ b<a+c+d ∧ c<a+b+d ∧ d<a+b+c := by
  constructor
  · rintro ⟨u,v,w,vol,rfl,rfl,rfl,rfl⟩
    have hn : (v ⨯₃ w) ⬝ᵥ ((w ⨯₃ u) ⨯₃ (u ⨯₃ v)) ≠ 0 := by
      rw [dual_cross,dotProduct_smul,dotProduct_comm (v ⨯₃ w) u]
      exact mul_ne_zero vol vol
    obtain ⟨ha,hb,hc,hd,ea,eb,ec,ed⟩ := inequalities _ _ _ hn
    simp only [faceArea,sub_zero,fourth_cross]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨ha,hb,hc,hd,ea,eb,ec,ed⟩
    obtain ⟨A,B,C,t,rfl,rfl,rfl,rfl⟩ := area_vectors ha hb hc hd ea eb ec ed
    exact normals_to_tetra A B C t
end DiskTetrahedron

open OMA.S_mo_284119 Real Set MeasureTheory
open scoped ENNReal
namespace DiskCutLaw
open DiskRadialLaw

theorem radius_meas : Measurable radius := by unfold radius; fun_prop

theorem disk_volume (r : ℝ) : volume (disk r) = ENNReal.ofReal r ^ 2 * NNReal.pi := by
  have eq : Complex.measurableEquivRealProd ⁻¹' disk r = Metric.closedBall (0:ℂ) r := by
    ext z
    change Real.sqrt (z.re^2+z.im^2) ≤ r ↔ dist z 0 ≤ r
    rw [dist_zero_right,Complex.norm_def]
    simp [Complex.normSq_apply,sq]
  rw [← Complex.volume_preserving_equiv_real_prod.map_eq,Measure.map_apply
    Complex.measurableEquivRealProd.measurable (show MeasurableSet (disk r) from radius_meas measurableSet_Iic),eq,Complex.volume_closedBall]

theorem radial : Measure.map radius areaLaw =
    Measure.map Real.sqrt (volume.restrict (Ioo (0:ℝ) 1)) := by
  have fin : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := by
    constructor; simp
  symm
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply Real.continuous_sqrt.measurable measurableSet_Iic, Measure.map_apply radius_meas measurableSet_Iic]
  rw [areaLaw,Measure.smul_apply,Measure.restrict_apply (radius_meas measurableSet_Iic),
    Measure.restrict_apply (Real.continuous_sqrt.measurable measurableSet_Iic)]
  have disks : (radius ⁻¹' Iic t) ∩ disk 1 = disk (min t 1) := by ext; simp [disk]
  rw [disks,disk_volume]
  by_cases ht : 0 ≤ t
  · have eq : (Real.sqrt ⁻¹' Iic t) ∩ Ioo 0 1 = Ioc 0 (t^2) ∩ Ioo 0 1 := by
      ext z; simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_Ioo,mem_Ioc]
      constructor
      · rintro ⟨hs,hz⟩
        exact ⟨⟨hz.1,(Real.sqrt_le_iff.mp hs).2⟩,hz⟩
      · rintro ⟨hs,hz⟩; exact ⟨Real.sqrt_le_iff.mpr ⟨ht,hs.2⟩,hz⟩
    rw [eq]
    have ae : (Ioc (0:ℝ) (t^2) ∩ Ioo 0 1 : Set ℝ) =ᵐ[(volume : Measure ℝ)] (Ioc 0 (min (t^2) 1) : Set ℝ) := by
      filter_upwards [Ioo_ae_eq_Ioc (μ:=volume) (a:=(0:ℝ)) (b:=1)] with z hz
      change (z ∈ Ioc 0 (t^2) ∩ Ioo 0 1) = (z ∈ Ioc 0 (min (t^2) 1))
      apply propext
      rw [mem_inter_iff,show z∈Ioo (0:ℝ) 1 ↔ z∈Ioc 0 1 from Iff.of_eq hz]
      simp only [mem_Ioc,le_min_iff]; tauto
    rw [measure_congr ae,Real.volume_Ioc,sub_zero]
    have sqmin : min (t^2) 1 = (min t 1)^2 := by
      by_cases h : t≤1
      · rw [min_eq_left h,min_eq_left]; nlinarith
      · rw [min_eq_right (by linarith : 1≤t),min_eq_right (by nlinarith : 1≤t^2)]; norm_num
    rw [sqmin,ENNReal.ofReal_pow (le_min ht zero_le_one)]
    change _ = (ENNReal.ofReal π)⁻¹ * (_ * _)
    have hp : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π := by simp [← NNReal.coe_real_pi]
    rw [hp,mul_left_comm,ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top,mul_one]
  · have em : (Real.sqrt ⁻¹' Iic t) ∩ Ioo 0 1 = ∅ := by
      ext z; simp; intro h; linarith [Real.sqrt_nonneg z]
    simp [em,min_eq_left (by linarith : t≤1), ENNReal.ofReal_of_nonpos (by linarith : t≤0)]

theorem angles (shift : ℝ×ℝ → UnitAddCircle) (hs : Measurable shift) :
    let U := (volume : Measure ℝ).restrict (Ioo 0 1)
    MeasurePreserving (fun z : (ℝ×ℝ) × ℝ × ℝ =>
      (radius z.1,shift z.1+(z.2.1 : UnitAddCircle),shift z.1+(z.2.2 : UnitAddCircle)))
      (areaLaw.prod (U.prod U)) ((Measure.map Real.sqrt U).prod (volume.prod volume)) := by
  let U := (volume : Measure ℝ).restrict (Ioo 0 1)
  have rad : MeasurePreserving radius areaLaw (Measure.map Real.sqrt U) := ⟨radius_meas,radial⟩
  have uniform : MeasurePreserving (fun t : ℝ => (t : UnitAddCircle)) U volume := by
    simpa [U,restrict_Ioo_eq_restrict_Ioc] using AddCircle.measurePreserving_mk (1:ℝ) 0
  have shiftLaw (z : ℝ×ℝ) : MeasurePreserving (fun t : ℝ => shift z + (t : UnitAddCircle)) U volume :=
    (measurePreserving_add_left volume (shift z)).comp uniform
  have finiteLaw : IsFiniteMeasure areaLaw := by
    constructor
    rw [areaLaw,Measure.smul_apply,Measure.restrict_apply_univ,disk_volume]
    simp [smul_eq_mul,← NNReal.coe_real_pi,ENNReal.inv_mul_cancel, NNReal.pi_pos.ne']
  apply rad.skew_product (g:=fun z (t : ℝ×ℝ) => (shift z+(t.1 : UnitAddCircle),shift z+(t.2 : UnitAddCircle)))
  · exact ((hs.comp measurable_fst).add (AddCircle.measurable_mk'.comp (measurable_fst.comp measurable_snd))).prodMk
      ((hs.comp measurable_fst).add (AddCircle.measurable_mk'.comp (measurable_snd.comp measurable_snd)))
  · exact Filter.Eventually.of_forall fun z => ((shiftLaw z).prod (shiftLaw z)).map_eq
end DiskCutLaw
open Real Set MeasureTheory OMA.S_mo_284119 OMA.S_mo_284119.DiskCDF
open scoped ENNReal
namespace DiskCutAnalysis

theorem cap_deriv {v : ℝ} (hv : v∈Ioo (-1) 1) : HasDerivAt cap (sqrt (1-v^2)) v := by
  have hp : 0 < 1-v^2 := by nlinarith [mul_pos (sub_pos.mpr hv.2) (show 0 < 1+v by linarith [hv.1])]
  have hs := (Real.hasDerivAt_sqrt hp.ne').comp v ((hasDerivAt_id v).pow 2 |>.const_sub 1)
  have ha := Real.hasDerivAt_arcsin hv.1.ne' hv.2.ne
  convert (((hasDerivAt_id v).mul hs).add ha).div_const 2 using 1 <;> try rfl
  all_goals dsimp
  all_goals
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hp)]
    nlinarith [Real.sq_sqrt hp.le]

theorem F_cont : Continuous (fun z : ℝ×ℝ => F z.1 z.2) := by unfold F cap; fun_prop

theorem F_radial_strict {x : ℝ} (hx : x∈Ioo 0 π) : StrictMonoOn (fun r => F r x) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · exact (F_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
  intro r hr
  rw [interior_Icc] at hr
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hv : r*sin x ∈ Ioo (-1) 1 :=
    ⟨by linarith [mul_pos hr.1 hs], lt_of_le_of_lt (mul_le_of_le_one_right hr.1.le (sin_le_one x)) hr.2⟩
  have hh := (cap_deriv hv).comp r ((hasDerivAt_id r).mul_const (sin x))
  have derivF : HasDerivAt (fun t => F t x)
      (sin x*(r*cos x+sqrt (1-(r*sin x)^2))) r := by
    convert ((hasDerivAt_const r (x/2)).add ((((hasDerivAt_id r).pow 2).mul_const (sin x*cos x)).div_const 2)).add hh using 1 <;> try rfl
    all_goals dsimp; ring
  rw [derivF.deriv]
  apply mul_pos hs
  have h2 : 0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr.2) (by linarith [hr.1] : 0<1+r)]
  have eid : 1-(r*sin x)^2 = 1-r^2+(r*cos x)^2 := by
    nlinarith [congrArg (fun t : ℝ => r^2*t) (Real.sin_sq_add_cos_sq x)]
  rw [eid]
  have hl : |r*cos x| < sqrt (1-r^2+(r*cos x)^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [neg_abs_le (r*cos x)]

theorem middle_angle : ∃ x∈Ioo (0:ℝ) (π/2), F (1/4) x < π/4 ∧ π/4 < F (1/2) x := by
  let f := F (3/8)
  have c : Continuous f := F_cont.comp (continuous_const.prodMk continuous_id)
  have h0 : f 0=0 := by simp [f,F,cap]
  have hend : π/4 < f (π/2) := by
    have h := F_radial_strict (x:=π/2) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
      (a:=0) (by constructor <;> norm_num) (b:=3/8) (by constructor <;> norm_num) (by norm_num)
    simp [f,F,cap] at h ⊢; linarith
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by linarith [pi_pos] : 0 ≤ π/2) c.continuousOn
    (show π/4 ∈ Icc (f 0) (f (π/2)) from ⟨by linarith [pi_pos,h0],hend.le⟩)
  have hxp : x∈Ioo 0 (π/2) := ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith [pi_pos]),
    lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩
  have mono := F_radial_strict (x:=x) ⟨hxp.1,by linarith [hxp.2,pi_pos]⟩
  refine ⟨x,hxp,?_,?_⟩
  · rw [← he]; apply mono <;> norm_num [mem_Icc]
  · rw [← he]; apply mono <;> norm_num [mem_Icc]

open DiskModel DiskAnswer

theorem strict_chances
    (criterion : ∀ r a b : ℝ, 0≤r → r<1 → 0<a → 0<b → a+b<π →
      (realizesCut r a b ↔ F r a + F r b < π/2)) :
    chance sqrt < chance id := by
  let A (z : Sample) := π*(1-max z.2.1 z.2.2)
  let B (z : Sample) := π*min z.2.1 z.2.2
  let score (f : ℝ → ℝ) (z : Sample) := F (f z.1) (A z) + F (f z.1) (B z)
  let D := {z : Sample | z∈cube ∧ z.2.1≠z.2.2}
  have bounds {z : Sample} (hz : z∈D) : 0<A z ∧ 0<B z ∧ A z + B z < π := by
    obtain ⟨⟨hu,hv,hw⟩,hne⟩ := hz
    change _ ∈ Ioo 0 1 at hv hw
    dsimp [A,B]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [max_eq_right h.le,min_eq_left h.le]
      exact ⟨mul_pos pi_pos (sub_pos.mpr hw.2),mul_pos pi_pos hv.1,
        by nlinarith [mul_pos pi_pos (sub_pos.mpr h)]⟩
    · rw [max_eq_left h.le,min_eq_right h.le]
      exact ⟨mul_pos pi_pos (sub_pos.mpr hv.2),mul_pos pi_pos hw.1,
        by nlinarith [mul_pos pi_pos (sub_pos.mpr h)]⟩
  have domain : IsOpen D := (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).inter
    (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
  have cont (f : ℝ→ℝ) (hf : Continuous f) : Continuous (score f) := by
    have ca : Continuous A := by dsimp [A]; fun_prop
    have cb : Continuous B := by dsimp [B]; fun_prop
    exact (F_cont.comp ((hf.comp continuous_fst).prodMk ca)).add (F_cont.comp ((hf.comp continuous_fst).prodMk cb))
  have event (f : ℝ→ℝ) (hf : MapsTo f (Ioo 0 1) (Ioo 0 1)) :
      physicalEvent f = D ∩ {z | score f z < π/2} := by
    ext z
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    by_cases hd : z ∈ D
    · obtain ⟨ha,hb,hab⟩ := bounds hd
      have hr := hf hd.1.1
      exact ⟨fun h => ⟨hd,(criterion _ _ _ hr.1.le hr.2 ha hb hab).mp h.2.2⟩,
        fun h => ⟨hd.1,hd.2,(criterion _ _ _ hr.1.le hr.2 ha hb hab).mpr h.2⟩⟩
    · exact ⟨fun h => (hd ⟨h.1,h.2.1⟩).elim, fun h => (hd h.1).elim⟩
  have hm : MapsTo sqrt (Ioo 0 1) (Ioo 0 1) := fun r hr =>
    ⟨Real.sqrt_pos.mpr hr.1,by simpa using Real.sqrt_lt_sqrt hr.1.le hr.2⟩
  let E := D ∩ {z | score sqrt z < π/2}
  let V := D ∩ {z | score id z < π/2}
  let W := V ∩ {z | π/2 < score sqrt z}
  have sub : E ⊆ V := by
    rintro z ⟨hz,hl⟩
    have hu : z.1∈Ioo 0 1 := hz.1.1
    have hs := hm hu
    have hle : z.1 ≤ sqrt z.1 := by nlinarith [Real.sq_sqrt hu.1.le, mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)]
    obtain ⟨ha,hb,hab⟩ := bounds hz
    have mono {x : ℝ} (hx : x∈Ioo 0 π) := (F_radial_strict hx).monotoneOn
      (a:=z.1) ⟨hu.1.le,hu.2.le⟩ (b:=sqrt z.1) ⟨hs.1.le,hs.2.le⟩ hle
    exact ⟨hz,lt_of_le_of_lt (add_le_add (mono ⟨ha,by linarith⟩) (mono ⟨hb,by linarith⟩)) hl⟩
  have opV : IsOpen V := domain.inter (isOpen_lt (cont id continuous_id) continuous_const)
  have opW : IsOpen W := opV.inter (isOpen_lt continuous_const (cont sqrt continuous_sqrt))
  have neW : W.Nonempty := by
    obtain ⟨x,hx,hlo,hhi⟩ := middle_angle
    let z : Sample := (1/4,1-x/π,x/π)
    have ht : 0 < x/π := div_pos hx.1 pi_pos
    have ht' : x/π < 1/2 := (div_lt_iff₀ pi_pos).2 (by linarith [hx.2])
    have h : x/π < 1-x/π := by linarith
    have aa : A z = x := by dsimp [A,z]; rw [max_eq_left h.le]; field_simp; ring
    have bb : B z = x := by dsimp [B,z]; rw [min_eq_right h.le]; field_simp
    have inD : z∈D := by
      exact ⟨⟨⟨by norm_num [z],by norm_num [z]⟩,⟨by dsimp [z]; linarith,by dsimp [z]; linarith⟩,
        ⟨ht,by dsimp [z]; linarith⟩⟩,h.ne'⟩
    have sr : sqrt (1/4:ℝ)=1/2 := by norm_num
    refine ⟨z,⟨inD,?_⟩,?_⟩
    · change F (1/4) (A z) + F (1/4) (B z) < π/2
      rw [aa,bb]; linarith
    · change π/2 < F (sqrt (1/4)) (A z) + F (sqrt (1/4)) (B z)
      rw [sr,aa,bb]; linarith
  have fCube : (volume : Measure Sample) cube < ⊤ := by
    simp [cube,Measure.volume_eq_prod,Measure.prod_prod]
  have fV : volume V ≠ ⊤ := (lt_of_le_of_lt (measure_mono (fun _ h => h.1.1 : V ⊆ cube)) fCube).ne
  have fE : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono sub) fV.lt_top).ne
  have fW : volume W ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_left) fV.lt_top).ne
  have pos := ENNReal.toReal_pos (opW.measure_pos volume neW).ne' fW
  have disj : Disjoint E W := Set.disjoint_left.mpr fun z he hw => (not_lt_of_gt (show score sqrt z < π/2 from he.2)) hw.2
  have bound := measureReal_mono (μ:=volume) (union_subset sub (inter_subset_left (t:={z | π/2 < score sqrt z}))) fV
  rw [measureReal_union disj opW.measurableSet fE fW] at bound
  change volume.real E + volume.real W ≤ volume.real V at bound
  change 0 < volume.real W at pos
  unfold chance
  rw [event sqrt hm,event id (fun _ h => h)]
  change volume.real E < volume.real V
  linarith

theorem chance_integral
    (criterion : ∀ r a b : ℝ, 0≤r → r<1 → 0<a → 0<b → a+b<π →
      (realizesCut r a b ↔ F r a + F r b < π/2))
    (f : ℝ → ℝ) (hf : Continuous f) (hr : MapsTo f (Ioo 0 1) (Ioo 0 1)) :
    chance f = integralValue f := by
  classical
  let J := Ioo (0:ℝ) 1
  let C := {z : Sample | F (f z.1) (π*z.2.1) + F (f z.1) (π*z.2.2) < π/2}
  let S := C ∩ cube
  let T : Sample → Sample := fun z => (z.1,1-z.2.1,z.2.2)
  let swap : Sample → Sample := fun z => (z.1,z.2.2,z.2.1)
  have cOpen : IsOpen C := by
    apply isOpen_lt _ continuous_const
    exact (F_cont.comp ((hf.comp continuous_fst).prodMk (continuous_const.mul (continuous_fst.comp continuous_snd)))).add
      (F_cont.comp ((hf.comp continuous_fst).prodMk (continuous_const.mul (continuous_snd.comp continuous_snd))))
  have mc : MeasurableSet cube := measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have ms := cOpen.measurableSet.inter mc
  have fc : volume cube < ⊤ := by simp [cube,Measure.volume_eq_prod,Measure.prod_prod]
  have fs : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_right) fc).ne
  have preserve : MeasurePreserving T := by
    have neg : MeasurePreserving (fun t : ℝ => -t) := Measure.measurePreserving_neg _
    have flip : MeasurePreserving (fun t : ℝ => 1-t) := by
      simpa [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left volume (1:ℝ)).comp neg
    exact (MeasurePreserving.id volume).prod (flip.prod (MeasurePreserving.id volume))
  have pswap : MeasurePreserving swap := (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  have inside {u x y : ℝ} (h : (u,x,y) ∈ S) : x+y<1 := by
    obtain ⟨hF,hu,hx,hy⟩ := h
    change F (f u) (π*x) + F (f u) (π*y) < π/2 at hF
    have lo {t : ℝ} (ht : t∈Ioo 0 1) : π*t/2 ≤ F (f u) (π*t) := by
      have mono := F_radial_strict (x:=π*t) ⟨mul_pos pi_pos ht.1,by nlinarith [mul_pos pi_pos (sub_pos.mpr ht.2)]⟩
      simpa [F,cap] using mono.monotoneOn (a:=0) ⟨le_rfl,zero_le_one⟩ (b:=f u) ⟨(hr hu).1.le,(hr hu).2.le⟩ (hr hu).1.le
    have ex := lo hx; have ey := lo hy
    by_contra! hn; nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hn)]
  have half {u x y : ℝ} :
      (u,1-x,y)∈S ↔ (u,x,y)∈physicalEvent f ∧ y<x := by
    have geom (hu : u∈J) (hx : x∈J) (hy : y∈J) (h : y<x) :=
      criterion (f u) (π*(1-x)) (π*y) (hr hu).1.le (hr hu).2
        (mul_pos pi_pos (sub_pos.mpr hx.2)) (mul_pos pi_pos hy.1)
        (by nlinarith [mul_pos pi_pos (sub_pos.mpr h)])
    constructor
    · intro he
      have hxy : y<x := by linarith [inside he]
      obtain ⟨hv,hu,hx,hy⟩ := he
      have xx : x∈J := ⟨by linarith [hx.2],by linarith [hx.1]⟩
      refine ⟨⟨⟨hu,xx,hy⟩,hxy.ne',?_⟩,hxy⟩
      change realizesCut (f u) (π*(1-max x y)) (π*min x y)
      rw [max_eq_left hxy.le,min_eq_right hxy.le]
      exact (geom hu xx hy hxy).mpr hv
    · rintro ⟨⟨⟨hu,hx,hy⟩,_,hg⟩,hxy⟩
      change realizesCut (f u) (π*(1-max x y)) (π*min x y) at hg
      rw [max_eq_left hxy.le,min_eq_right hxy.le] at hg
      exact ⟨(geom hu hx hy hxy).mp hg,hu,⟨by linarith [hx.2],by linarith [hx.1]⟩,hy⟩
  have exchange {u x y : ℝ} : (u,y,x)∈physicalEvent f ↔ (u,x,y)∈physicalEvent f := by
    simp only [physicalEvent,cube,Set.mem_ofPred_eq,Set.mem_prod]
    rw [max_comm y x,min_comm y x,(ne_comm : y≠x ↔ x≠y)]; tauto
  have halves : physicalEvent f = (T ⁻¹' S) ∪ ((T ∘ swap) ⁻¹' S) := by
    ext ⟨u,x,y⟩
    change _ ↔ (u,1-x,y)∈S ∨ (u,1-y,x)∈S
    rw [half,half,exchange (u:=u) (x:=x) (y:=y)]
    constructor
    · intro he
      rcases lt_or_gt_of_ne he.2.1 with h|h
      · exact Or.inr ⟨he,h⟩
      · exact Or.inl ⟨he,h⟩
    · tauto
  have disj : Disjoint (T ⁻¹' S) ((T ∘ swap) ⁻¹' S) := by
    apply Set.disjoint_left.mpr
    rintro ⟨u,x,y⟩ hx hy
    exact ((half.mp hx).2).asymm (half.mp hy).2
  have mp2 := preserve.comp pswap
  have doubled : chance f = 2*volume.real S := by
    rw [chance,halves,measureReal_union disj (mp2.measurable ms)
      (by rw [preserve.measure_preimage ms.nullMeasurableSet]; exact fs)
      (by rw [mp2.measure_preimage ms.nullMeasurableSet]; exact fs),
      preserve.measureReal_preimage ms.nullMeasurableSet,mp2.measureReal_preimage ms.nullMeasurableSet,two_mul]
  rw [doubled,integralValue]
  congr 1
  let U := (volume : Measure ℝ).restrict J
  have fu : IsFiniteMeasure U := by constructor; simp [U,J]
  let M := U.prod (U.prod U)
  have mEq : M = volume.restrict cube := by
    dsimp [M,U,J,cube]; rw [Measure.prod_restrict,Measure.prod_restrict]; rfl
  have mC : M.real C = volume.real S := by
    simp only [measureReal_def,mEq,Measure.restrict_apply cOpen.measurableSet]; rfl
  rw [← mC,← integral_indicator_one cOpen.measurableSet]
  let g := C.indicator (fun _ => (1:ℝ))
  have ig : Integrable g M := (integrable_const _).indicator cOpen.measurableSet
  change (∫ z, g z ∂U.prod (U.prod U)) = _
  rw [integral_prod g ig]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  have iu : Integrable (fun t : ℝ×ℝ => g (u,t)) (U.prod U) := by
    have e : (fun t : ℝ×ℝ => g (u,t)) = ((fun t => (u,t)) ⁻¹' C).indicator (fun _ => (1:ℝ)) := rfl
    rw [e]; exact (integrable_const _).indicator ((measurable_const.prodMk measurable_id) cOpen.measurableSet)
  change (∫ t, g (u,t) ∂U.prod U) = _
  rw [integral_prod _ iu]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp [g,C,Set.indicator]
end DiskCutAnalysis
open OMA.S_mo_284119 DiskWedge DiskCDF Real Set MeasureTheory
open scoped ENNReal
namespace DiskPlanar

noncomputable def reach (r t : ℝ) := r*cos t + sqrt (1-(r*sin t)^2)

private theorem radicand {r : ℝ} (hr : r∈Ico 0 1) (t : ℝ) :
    (r*cos t)^2 < 1-(r*sin t)^2 := by
  have h := Real.sin_sq_add_cos_sq t
  nlinarith [congrArg (fun a : ℝ => r^2*a) h, mul_pos (sub_pos.mpr hr.2) (show 0<1+r by linarith [hr.1])]

theorem reach_pos {r : ℝ} (hr : r∈Ico 0 1) (t : ℝ) : 0<reach r t := by
  have ha : |r*cos t| < sqrt (1-(r*sin t)^2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (radicand hr t)
  unfold reach; linarith [neg_abs_le (r*cos t)]

theorem radial_iff {r ρ t : ℝ} (hr : r∈Ico 0 1) (hρ : 0<ρ) :
    (ρ*cos t-r)^2 + (ρ*sin t)^2 ≤ 1 ↔ ρ ≤ reach r t := by
  let s := sqrt (1-(r*sin t)^2)
  have ss : s^2=1-(r*sin t)^2 := Real.sq_sqrt (le_trans (sq_nonneg _) (radicand hr t).le)
  have lo : r*cos t-s<0 := by
    have ab : |r*cos t| < s := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (radicand hr t)
    linarith [le_abs_self (r*cos t)]
  have id : (ρ*cos t-r)^2+(ρ*sin t)^2-1=(ρ-r*cos t+s)*(ρ-r*cos t-s) := by
    nlinarith [congrArg (fun a : ℝ => ρ^2*a) (sin_sq_add_cos_sq t),
      congrArg (fun a : ℝ => r^2*a) (sin_sq_add_cos_sq t)]
  have hp : 0<ρ-r*cos t+s := by linarith
  change _ ↔ ρ ≤ r*cos t+s
  constructor
  · intro h; by_contra! hn; nlinarith [mul_pos hp (by linarith : 0<ρ-r*cos t-s)]
  · intro h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith : ρ-r*cos t-s≤0)]

theorem angular_deriv {r : ℝ} (hr : r∈Ico 0 1) (t : ℝ) :
    HasDerivAt (F r) ((reach r t)^2/2) t := by
  have hv : r*sin t ∈ Ioo (-1) 1 := by
    constructor
    · linarith [mul_le_mul_of_nonneg_left (neg_one_le_sin t) hr.1,hr.2]
    · linarith [mul_le_mul_of_nonneg_left (sin_le_one t) hr.1,hr.2]
  have hh := (DiskCutAnalysis.cap_deriv hv).comp t ((hasDerivAt_sin t).const_mul r)
  have hh' := ((((hasDerivAt_sin t).mul (hasDerivAt_cos t)).const_mul (r^2)).div_const 2)
  convert (((hasDerivAt_id t).div_const 2).add hh').add hh using 1 <;> try rfl
  all_goals dsimp [reach]
  all_goals nlinarith [Real.sq_sqrt (le_trans (sq_nonneg _) (radicand hr t).le),
    congrArg (fun a : ℝ => r^2*a) (Real.sin_sq_add_cos_sq t)]

theorem wedge_mono {r a b : ℝ} (hab : a≤b) : wedge r a ⊆ wedge r b := by
  rintro z ⟨hd,ρ,hρ,u,hu,eq⟩
  exact ⟨hd,ρ,hρ,u,⟨hu.1,hu.2.trans_le hab⟩,eq⟩

def shift (r : ℝ) (p : ℝ×ℝ) := p + (-r,0)

def sector (r x : ℝ) := {p : ℝ×ℝ | p.2∈Ioo 0 x ∧ p.1∈Ioc 0 (reach r p.2)}

theorem sector_sub {r x : ℝ} (hx : x≤π) : sector r x ⊆ polarCoord.target := by
  intro p h; exact ⟨h.2.1,lt_trans (neg_lt_zero.mpr pi_pos) h.1.1,h.1.2.trans_le hx⟩

theorem wedge_as_preimage {r x : ℝ} (hr : r∈Ico 0 1) :
    shift r ⁻¹' wedge r x = polarCoord.symm '' sector r x := by
  ext p
  constructor
  · rintro ⟨hd,ρ,hρ,u,hu,eq⟩
    have ep : p = (ρ*cos u,ρ*sin u) := by
      change p + (-r,0) = _ at eq
      apply Prod.ext
      · have := congrArg Prod.fst eq; dsimp at this; linarith
      · have := congrArg Prod.snd eq; simpa using this
    have bound : ρ ≤ reach r u := (radial_iff hr hρ).mp (by simpa [shift,ep,sub_eq_add_neg] using hd)
    exact ⟨(ρ,u),⟨hu,hρ,bound⟩,ep.symm⟩
  · rintro ⟨⟨ρ,u⟩,hp,rfl⟩
    have hρ := hp.2.1
    refine ⟨?_,ρ,hρ,u,hp.1,?_⟩
    · simpa [shift,polarCoord_symm_apply,sub_eq_add_neg] using (radial_iff hr hρ).mpr hp.2.2
    · simp [shift,polarCoord_symm_apply,sub_eq_add_neg]


theorem sector_meas (r x : ℝ) : MeasurableSet (sector r x) := by
  have h : Continuous (reach r) := by unfold reach; fun_prop
  exact (measurable_snd measurableSet_Ioo).inter
    ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_fst (h.measurable.comp measurable_snd)))

theorem wedge_meas {r x : ℝ} (hr : r∈Ico 0 1) (hx : x≤π) : MeasurableSet (wedge r x) := by
  have hp := (sector_meas r x).image_of_continuousOn_injOn continuous_polarCoord_symm.continuousOn
    (polarCoord.symm.injOn.mono (sector_sub hx))
  rw [← wedge_as_preimage hr] at hp
  have hm : Measurable (fun p : ℝ×ℝ => p - (-r,0)) := by fun_prop
  have eq : wedge r x = (fun p : ℝ×ℝ => p - (-r,0)) ⁻¹' (shift r ⁻¹' wedge r x) := by
    ext p; simp [shift]
  exact eq ▸ hm hp

private theorem radial_moment {R : ℝ} (hr : 0 ≤ R) :
    (∫⁻ p in Ioc (0:ℝ) R, ENNReal.ofReal p) = ENNReal.ofReal (R^2/2) := by
  have hi : IntegrableOn (fun p : ℝ => p) (Ioc 0 R) := continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_mem measurableSet_Ioc |>.mono (fun _ h => h.1.le)),
    ← intervalIntegral.integral_of_le hr,integral_id]; simp

theorem wedge_volume {r x : ℝ} (hr : r∈Ico 0 1) (hx : x∈Icc 0 π) :
    volume (wedge r x) = ENNReal.ofReal (F r x) := by
  classical
  have mp : volume (shift r ⁻¹' wedge r x) = volume (wedge r x) :=
    measure_preimage_add_right volume _ _
  rw [← mp,wedge_as_preimage hr]
  have jac := lintegral_abs_det_fderiv_eq_addHaar_image volume (sector_meas r x)
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono (sector_sub hx.2))
  rw [← jac]
  have weight : (∫⁻ p in sector r x, ENNReal.ofReal |(fderivPolarCoordSymm p).det|) =
      ∫⁻ p in sector r x, ENNReal.ofReal p.1 := by
    apply setLIntegral_congr_fun (sector_meas r x)
    exact fun p hp => by rw [det_fderivPolarCoordSymm,abs_of_pos hp.2.1]
  rw [weight,← lintegral_indicator (sector_meas r x)]
  let g := (sector r x).indicator (fun p : ℝ×ℝ => ENNReal.ofReal p.1)
  have mg : Measurable g := (ENNReal.measurable_ofReal.comp measurable_fst).indicator (sector_meas r x)
  change (∫⁻ p, g p ∂(volume.prod volume)) = _
  rw [lintegral_prod_symm' g mg]
  have inner (t : ℝ) : (∫⁻ ρ, g (ρ,t)) =
      (Ioo 0 x).indicator (fun t => ENNReal.ofReal ((reach r t)^2/2)) t := by
    by_cases h : t ∈ Ioo 0 x
    · rw [indicator_of_mem h, ← radial_moment (reach_pos hr t).le,← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr; intro ρ; change 0<t ∧ t<x at h; simp [g,sector,Set.indicator,h.1,h.2]
    · change ¬(0<t ∧ t<x) at h; simp [g,sector,Set.indicator,h]
  simp_rw [inner]
  rw [lintegral_indicator measurableSet_Ioo]
  have cont : Continuous (fun t => (reach r t)^2/2) := by unfold reach; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall (fun _ => by positivity)),restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => angular_deriv hr t) (cont.intervalIntegrable 0 x)]
  simp [F,cap]


open DiskOtherPieces

private theorem reflection : MeasurePreserving (fun p : ℝ×ℝ => (p.1,-p.2)) :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

private theorem ray_null (r : ℝ) : volume (centerRay r)=0 := by
  have sub : centerRay r ⊆ (univ : Set ℝ) ×ˢ ({0} : Set ℝ) :=
    fun _ h => ⟨mem_univ _,h.1⟩
  apply measure_mono_null sub
  simp [Measure.volume_eq_prod,Measure.prod_prod]

private theorem ray_meas (r : ℝ) : MeasurableSet (centerRay r) := by
  apply (measurableSet_eq_fun measurable_snd measurable_const).inter
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le (measurable_fst.pow_const 2) measurable_const)

private theorem positive_y {r x : ℝ} (hx : x≤π) {z : ℝ×ℝ} (hz : z∈wedge r x) : 0<z.2 := by
  obtain ⟨_,ρ,hρ,u,hu,rfl⟩ := hz
  exact mul_pos hρ (sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans_le hx))

private theorem in_disk {r a b : ℝ} : inwardWedge r a b ⊆ disk := by
  rintro p ((hp|hp)|hp)
  · exact hp.1
  · change p.1^2 + p.2^2 ≤ 1
    have hd := hp.1
    simpa [sq] using hd
  · change p.1^2 + p.2^2 ≤ 1
    rw [hp.1]; simpa using hp.2.2

private theorem disk_area : volume disk = ENNReal.ofReal π := by
  have eq : disk = DiskRadialLaw.disk 1 := by
    ext p
    change p.1^2+p.2^2 ≤ 1 ↔ sqrt (p.1^2+p.2^2) ≤ 1
    rw [Real.sqrt_le_iff]; norm_num
  rw [eq,DiskCutLaw.disk_volume]; simp [← NNReal.coe_real_pi]

theorem F_strict {r : ℝ} (hr : r∈Ico 0 1) : StrictMono (F r) := by
  apply strictMono_of_deriv_pos
  intro x; rw [(angular_deriv hr x).deriv]
  exact div_pos (sq_pos_of_pos (reach_pos hr x)) (by norm_num)

private theorem values {r x : ℝ} (hr : r∈Ico 0 1) (hx : x∈Ioo 0 π) : 0<F r x ∧ F r x<π/2 := by
  have lo := F_strict hr hx.1
  have hi := F_strict hr hx.2
  have h0 : F r 0=0 := by simp [F,cap]
  have hp : F r π=π/2 := by simp [F,cap]
  exact ⟨h0 ▸ lo,hp ▸ hi⟩

private theorem wedge_real {r x : ℝ} (hr : r∈Ico 0 1) (hx : x∈Ioo 0 π) :
    volume.real (wedge r x) = F r x := by
  rw [measureReal_def,wedge_volume hr ⟨hx.1.le,hx.2.le⟩,ENNReal.toReal_ofReal (values hr hx).1.le]

private theorem ref_real {r x : ℝ} (hr : r∈Ico 0 1) (hx : x∈Ioo 0 π) :
    volume.real (reflectedWedge r x) = F r x :=
  (reflection.measureReal_preimage (wedge_meas hr hx.2.le).nullMeasurableSet).trans (wedge_real hr hx)

private theorem inward_meas {r a b : ℝ} (hr : r∈Ico 0 1) (ha : a≤π) (hb : b≤π) :
    MeasurableSet (inwardWedge r a b) :=
  ((wedge_meas hr ha).union (reflection.measurable (wedge_meas hr hb))).union (ray_meas r)

private theorem inward_real {r a b : ℝ} (hr : r∈Ico 0 1) (ha : a∈Ioo 0 π) (hb : b∈Ioo 0 π) :
    volume.real (inwardWedge r a b) = F r a+F r b := by
  have dis : Disjoint (wedge r a) (reflectedWedge r b) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have e := positive_y hb.2.le hz'
    change 0 < -z.2 at e; linarith [positive_y ha.2.le hz]
  have fa : volume (wedge r a) ≠ ⊤ := by rw [wedge_volume hr ⟨ha.1.le,ha.2.le⟩]; exact ENNReal.ofReal_ne_top
  have fb : volume (reflectedWedge r b) ≠ ⊤ := by
    rw [reflectedWedge,reflection.measure_preimage (wedge_meas hr hb.2.le).nullMeasurableSet,
      wedge_volume hr ⟨hb.1.le,hb.2.le⟩]; exact ENNReal.ofReal_ne_top
  have drop (s : Set (ℝ×ℝ)) : volume (s ∪ centerRay r) = volume s := by
    apply le_antisymm _ (measure_mono subset_union_left)
    simpa [ray_null] using measure_union_le s (centerRay r) (μ:=volume)
  rw [inwardWedge,measureReal_def,drop]
  change volume.real (_ ∪ _) = _
  rw [measureReal_union dis (reflection.measurable (wedge_meas hr hb.2.le)) fa fb,wedge_real hr ha,ref_real hr hb]

theorem planar_areas (r a b : ℝ) (h0 : 0≤r) (h1 : r<1) (ha : 0<a) (hb : 0<b) (hab : a+b<π) :
  let A := volume.real (inwardWedge r a b)
  let B := volume.real (upperPiece r a b)
  let C := volume.real (lowerPiece r a b)
  let D := volume.real (oppositePiece r a b)
  A = F r a + F r b ∧ A+B+C+D=π ∧ 0<A ∧ 0<B ∧ 0<C ∧ 0<D ∧ B<π/2 ∧ C<π/2 ∧ D<π/2 := by
  have hr : r∈Ico 0 1 := ⟨h0,h1⟩
  have ia : a∈Ioo 0 π := ⟨ha,by linarith⟩
  have ib : b∈Ioo 0 π := ⟨hb,by linarith⟩
  have ja : π-a∈Ioo 0 π := ⟨by linarith,by linarith⟩
  have jb : π-b∈Ioo 0 π := ⟨by linarith,by linarith⟩
  have fD : volume disk ≠ ⊤ := by simp [disk_area]
  have finiteW {x : ℝ} (hx : x∈Ioo 0 π) : volume (wedge r x) ≠ ⊤ := by simp [wedge_volume hr ⟨hx.1.le,hx.2.le⟩]
  have finiteR {x : ℝ} (hx : x∈Ioo 0 π) : volume (reflectedWedge r x) ≠ ⊤ := by
    rw [reflectedWedge,reflection.measure_preimage (wedge_meas hr hx.2.le).nullMeasurableSet]; exact finiteW hx
  have up : volume.real (upperPiece r a b)=F r (π-b)-F r a := by
    rw [upperPiece,measureReal_sdiff (wedge_mono (by linarith)) (wedge_meas hr ia.2.le) (finiteW jb),
      wedge_real hr jb,wedge_real hr ia]
  have low : volume.real (lowerPiece r a b)=F r (π-a)-F r b := by
    have sub : reflectedWedge r b ⊆ reflectedWedge r (π-a) := preimage_mono (wedge_mono (by linarith))
    rw [lowerPiece,measureReal_sdiff sub (reflection.measurable (wedge_meas hr ib.2.le)) (finiteR ja),
      ref_real hr ja,ref_real hr ib]
  have opp : volume.real (oppositePiece r a b)=π-(F r (π-b)+F r (π-a)) := by
    rw [oppositePiece,measureReal_sdiff in_disk (inward_meas hr jb.2.le ja.2.le) fD,inward_real hr jb ja]
    rw [measureReal_def,disk_area,ENNReal.toReal_ofReal pi_pos.le]
  have smallOpp : π/2 < F r (π-b)+F r (π-a) := by
    have v := F_strict hr (by linarith : b < π-a)
    have ss := sin_pos_of_pos_of_lt_pi hb ib.2
    have pc : 0≤cap (r*sin b) := by
      unfold cap
      exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg h0 ss.le) (sqrt_nonneg _))
        (arcsin_nonneg.mpr (mul_nonneg h0 ss.le))) (by norm_num)
    have sym : F r (π-b)+F r b = π/2+2*cap (r*sin b) := by simp [F,sin_pi_sub,cos_pi_sub]; ring
    linarith
  simp only [inward_real hr ia ib,up,low,opp]
  have va := values hr ia; have vb := values hr ib; have ua := values hr ja; have ub := values hr jb
  have ea := F_strict hr (by linarith : a<π-b); have eb := F_strict hr (by linarith : b<π-a)
  exact ⟨trivial,by ring,by linarith [va.1,vb.1],by linarith,by linarith,by linarith [ub.2,ua.2],by linarith [ub.2,va.1],
    by linarith [ua.2,vb.1],by linarith⟩
end DiskPlanar

open OMA.S_mo_284119 OMA.S_mo_284119.DiskCDF OMA.S_mo_284119.DiskAnswer
open Set Real MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_284119.main := by
  have faces := DiskTetrahedron.characterization
  have planar := DiskPlanar.planar_areas
  have criterion (r a b : ℝ) (h0 : 0≤r) (h1 : r<1) (ha : 0<a) (hb : 0<b) (hab : a+b<π) :
      realizesCut r a b ↔ F r a + F r b < π/2 := by
    obtain ⟨area,total,hA,hB,hC,hD,smallB,smallC,smallD⟩ := planar r a b h0 h1 ha hb hab
    unfold realizesCut
    rw [faces]
    constructor
    · intro h; linarith [h.2.2.2.2.1]
    · intro h
      exact ⟨hA,hB,hC,hD,by linarith,by linarith,by linarith,by linarith⟩
  have hs : MapsTo sqrt (Ioo 0 1) (Ioo 0 1) := fun _ h =>
    ⟨Real.sqrt_pos.mpr h.1,by simpa using Real.sqrt_lt_sqrt h.1.le h.2⟩
  exact ⟨faces,criterion,DiskCutLaw.radial,DiskCutLaw.angles,
    DiskCutAnalysis.chance_integral criterion sqrt Real.continuous_sqrt hs,
    DiskCutAnalysis.chance_integral criterion id continuous_id (fun _ h => h),
    DiskCutAnalysis.strict_chances criterion⟩
