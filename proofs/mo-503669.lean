import OMAStatements.S_mo_503669

/-!
Source: https://mathoverflow.net/questions/503669
Credit: @Cameron-Lyons (Codex)

The incidence map forgets the column line. Subtracting q(t) times
the orthogonal projection gives a common model for its domain. The
homotopy descends through a proper quotient. We build a finite CW
structure on the retract, with n three-cells and no two- or four-cells.
For the compact example three changes of frame descend to a product
trivialization. Both resolutions have the same two-chart computation
of vanishing higher direct images near the exceptional locus.
-/

namespace OMA.S_mo_503669
noncomputable section
open scoped Classical ComplexConjugate unitInterval
open Topology

lemma line_id (p : Lines) :
    conj p.val.2 * p.val.2 = (p.val.1 : ℂ) * (1-p.val.1) := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,p.property]
  push_cast
  rfl

lemma trace_proj (p : Lines) : trM (proj p) = 1 := by
  simp [trM,proj]

lemma proj_supported (p : Lines) : Supported p (proj p) := by
  simp only [Supported,OnLine,proj]
  have h := line_id p
  constructor <;> constructor <;>
    first | ring1 | linear_combination h | linear_combination -h

lemma slope (r : ℂ) :
    ‖r / ((1+‖r‖^2 : ℝ) : ℂ)‖ ^ 2 =
    (1/(1+‖r‖^2)) * (1-1/(1+‖r‖^2)) := by
  have hp : 0 < 1+‖r‖^2 := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
  field_simp
  ring

def affine (r : ℂ) : Lines := ⟨(1/(1+‖r‖^2), r / ((1+‖r‖^2 : ℝ) : ℂ)),slope r⟩

def pole : Lines := ⟨(0,0), by simp⟩

lemma affine_on (r : ℂ) : OnLine (affine r) (1,r) := by
  have hd : ((1+‖r‖^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [OnLine,affine,map_div₀,Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_one]
  constructor
  · ring
  field_simp
  rw [mul_comm (conj r) r,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  ring

lemma on_affine (r x : ℂ) : OnLine (affine r) (x,r*x) := by
  obtain ⟨h₁,h₂⟩ := affine_on r
  unfold OnLine at *
  simp only [mul_one] at h₁ h₂
  constructor <;> simp only [← mul_assoc,h₁,h₂]

lemma on_slope (p : Lines) (v : Col) (h : OnLine p v) (ha : (p.val.1 : ℂ) ≠ 0) :
    v.2 = (p.val.2 / (p.val.1 : ℂ)) * v.1 := by
  apply mul_left_cancel₀ ha
  rw [h.1,← mul_assoc,mul_div_cancel₀ _ ha]

lemma det_supported (p : Lines) (A : Mat) (h : Supported p A) : detM A = 0 := by
  unfold detM
  by_cases ha : (p.val.1 : ℂ) = 0
  · have hz : p.val.2 = 0 := by
      have hh := line_id p
      simp [ha] at hh
      exact hh
    have h₁ := h.1.2
    have h₂ := h.2.2
    simp [ha,hz] at h₁ h₂
    simp [← h₁,← h₂]
  · rw [on_slope _ _ h.1 ha,on_slope _ _ h.2 ha]
    ring

lemma find_line (A : Mat) (h : detM A = 0) : ∃ p, Supported p A := by
  rcases A with ⟨⟨a,b⟩,⟨c,d⟩⟩
  change a*d - b*c = 0 at h
  by_cases ha : a = 0
  · subst a
    by_cases hc : c = 0
    · subst c
      exact ⟨pole, by simp [Supported,OnLine,pole]⟩
    have hb : b = 0 := (mul_eq_zero.mp (by simpa using h : b*c = 0)).resolve_right hc
    subst b
    exact ⟨affine (d/c),by simp [OnLine],
      by simpa [hc] using on_affine (d/c) c⟩
  · have hd : b/a*c = d := by field_simp; linear_combination -h
    exact ⟨affine (b/a), by simpa [ha] using on_affine (b/a) a,
      by simpa [hd] using on_affine (b/a) c⟩

lemma line_scalar (p : Lines) (v : Col) (hv : OnLine p v) (hx : v.1 ≠ 0) :
    (p.val.1 : ℂ) * (1 + conj (v.2/v.1) * (v.2/v.1)) = 1 := by
  have hz : p.val.2 = (p.val.1 : ℂ) * (v.2/v.1) := by
    rw [← mul_div_assoc,hv.1,mul_div_cancel_right₀ _ hx]
  have h := hv.2
  rw [hz,map_mul,Complex.conj_ofReal] at h
  apply mul_right_cancel₀ hx
  rw [mul_add, mul_one, add_mul, mul_assoc (p.val.1 : ℂ) (_ * _) v.1, mul_assoc (conj _) _ _, div_mul_cancel₀ _ hx]
  linear_combination h

lemma line_unique (v : Col) (hn : v ≠ 0) (p q : Lines) (hp : OnLine p v) (hq : OnLine q v) :
    p = q := by
  have h : (p.val.1 : ℂ) = q.val.1 := by
    by_cases hx : v.1 = 0
    · have hy : v.2 ≠ 0 := fun hy => hn (Prod.ext hx hy)
      apply mul_right_cancel₀ hy
      rw [hp.1,hq.1,hx,mul_zero,mul_zero]
    · have hh := line_scalar _ _ hp hx
      have hk := line_scalar _ _ hq hx
      exact mul_right_cancel₀ (right_ne_zero_of_mul (hh.trans_ne one_ne_zero)) (hh.trans hk.symm)
  refine Subtype.ext (Prod.ext (Complex.ofReal_injective h) ?_)
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := fun hy => hn (Prod.ext hx hy)
    apply (starRingEnd ℂ).injective
    apply mul_right_cancel₀ hy
    rw [hp.2,hq.2,h]
  apply mul_right_cancel₀ hx
  rw [← hp.1,← hq.1,h]

lemma supported_unique (A : Mat) (ha : A ≠ 0) (p q : Lines)
    (hp : Supported p A) (hq : Supported q A) : p = q := by
  by_cases hv : A.1 = 0
  · exact line_unique _ (fun hw => ha (Prod.ext hv hw)) p q hp.2 hq.2
  exact line_unique _ hv p q hp.1 hq.1

lemma compact_lines : CompactSpace Lines := by
  apply isCompact_iff_compactSpace.mp
  let U := {p : ℝ × ℂ | ‖p.2‖ ^ 2 = p.1 * (1-p.1)}
  have hc : IsClosed U := isClosed_eq (by fun_prop) (by fun_prop)
  apply (isCompact_closedBall (0 : ℝ × ℂ) 1).of_isClosed_subset hc
  intro p hp
  change ‖p.2‖ ^ 2 = p.1 * (1-p.1) at hp
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff, Real.norm_eq_abs, abs_le]
  have ha : 0 ≤ p.1 := by nlinarith [sq_nonneg p.1,sq_nonneg ‖p.2‖]
  have hb : p.1 ≤ 1 := by nlinarith [sq_nonneg (1-p.1),sq_nonneg ‖p.2‖]
  exact ⟨⟨by linarith,hb⟩,by nlinarith [sq_nonneg p.1]⟩

lemma closed_support (n : ℕ) :
    IsClosed {y : X n × Lines | Supported y.2 y.1.val.2} := by
  unfold Supported OnLine
  simp only [Set.ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_eq <;> fun_prop

lemma proper_projection (n : ℕ) : IsProperMap (πMap n) := by
  have := compact_lines
  exact isProperMap_fst_of_compactSpace.comp (closed_support n).isProperMap_subtypeVal

lemma onto_projection (n : ℕ) : Function.Surjective (πMap n) := by
  intro x
  obtain ⟨p,hp⟩ := find_line _ x.property.2
  exact ⟨⟨(x,p),hp⟩,rfl⟩

lemma projection_unique (n : ℕ) (u v : Y n) (h : πMap n u = πMap n v)
    (hne : (πMap n u).val.2 ≠ 0) : u = v := by
  have hs : Supported v.val.2 (πMap n u).val.2 := h.symm ▸
    (show Supported v.val.2 (πMap n v).val.2 from v.property)
  exact Subtype.ext (Prod.ext h (supported_unique _ hne _ _ u.property hs))

lemma trace_add (A B : Mat) : trM (A+B) = trM A + trM B := by
  simp [trM]
  ring

lemma trace_sub (A B : Mat) : trM (A-B) = trM A - trM B := by
  simp [trM]
  ring

lemma trace_scale (a : ℂ) (A : Mat) : trM (a • A) = a * trM A := by
  simp [trM,mul_add]

lemma support_scale {p : Lines} {A : Mat} (a : ℂ) (h : Supported p A) :
    Supported p (a • A) := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h
  simp only [Supported,OnLine,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact ⟨⟨by linear_combination a*h₁, by linear_combination a*h₂⟩,
    ⟨by linear_combination a*h₃, by linear_combination a*h₄⟩⟩

lemma support_add {p : Lines} {A B : Mat} (hA : Supported p A) (hB : Supported p B) :
    Supported p (A+B) := by
  simp only [Supported,OnLine,Prod.fst_add,Prod.snd_add,mul_add,
    hA.1.1,hA.1.2,hA.2.1,hA.2.2,hB.1.1,hB.1.2,hB.2.1,hB.2.2,and_self]

lemma support_sub {p : Lines} {A B : Mat} (hA : Supported p A) (hB : Supported p B) :
    Supported p (A-B) := by
  simpa [sub_eq_add_neg] using support_add hA (support_scale (-1) hB)

lemma cont_proj : Continuous proj := by unfold proj; fun_prop

lemma cont_poly (n : ℕ) : Continuous (poly n) := by unfold poly; fun_prop

def makeY (n : ℕ) (t : ℂ) (A : Mat) (p : Lines) (ht : trM A = poly n t)
    (ha : Supported p A) : Y n :=
  ⟨(⟨(t,A),ht,det_supported p A ha⟩,p),ha⟩

def fromCommon (n : ℕ) (v : Common) : Y n :=
  makeY n v.val.1.1 (v.val.1.2 + poly n v.val.1.1 • proj v.val.2) v.val.2
    (by rw [trace_add,trace_scale,trace_proj,v.property.1,zero_add,mul_one])
    (support_add v.property.2 (support_scale _ (proj_supported _)))

def toCommon (n : ℕ) (y : Y n) : Common :=
  ⟨((y.val.1.val.1, y.val.1.val.2 - poly n y.val.1.val.1 • proj y.val.2), y.val.2),
    by
      change trM (_ - _) = 0
      rw [trace_sub,trace_scale,trace_proj,y.val.1.property.1,mul_one,sub_self],
    support_sub y.property (support_scale _ (proj_supported _))⟩

def sameResolution (n : ℕ) : Y n ≃ₜ Common where
  toFun := toCommon n
  invFun := fromCommon n
  left_inv := by
    intro y
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl)
    exact sub_add_cancel _ _
  right_inv := by
    intro v
    exact Subtype.ext (Prod.ext (Prod.ext rfl (add_sub_cancel_right _ _)) rfl)
  continuous_toFun := by
    unfold toCommon poly proj
    fun_prop
  continuous_invFun := by
    unfold fromCommon makeY poly proj
    fun_prop

def origin (n : ℕ) (t : ℂ) (p : Lines) : X n :=
  ⟨(t,poly n t • proj p),
    by change trM (_ • _) = _; rw [trace_scale,trace_proj,mul_one],
    det_supported _ _ (support_scale _ (proj_supported p))⟩

def stratum (n : ℕ) (s : Segment n × Lines) := origin n s.1.val s.2

lemma roots (n : ℕ) (t : ℂ) : poly n t = 0 ↔ ∃ i : Fin (n+1), t = (i.val : ℂ) := by
  simp [poly,Finset.prod_eq_zero_iff,sub_eq_zero]

lemma origin_fiber (n : ℕ) (t : ℂ) (p q : Lines) :
    origin n t p = origin n t q ↔ p = q ∨ poly n t = 0 := by
  constructor
  · intro he
    by_cases h : poly n t = 0
    · exact Or.inr h
    have hn : (origin n t p).val.2 ≠ 0 := by
      intro hz
      apply h
      change poly n (origin n t p).val.1 = 0
      rw [← (origin n t p).property.1]
      rw [hz]
      simp [trM]
    have hp : Supported p (origin n t p).val.2 := support_scale _ (proj_supported p)
    have hq : Supported q (origin n t p).val.2 := by
      rw [he]
      exact support_scale _ (proj_supported q)
    exact Or.inl (supported_unique _ hn _ _ hp hq)
  · rintro (rfl|h)
    · rfl
    simp [origin,h]

/-- Clamp the real part to the segment containing the critical values. -/
def clamp (n : ℕ) (t : ℂ) : Segment n :=
  Set.projIcc (0 : ℝ) n (Nat.cast_nonneg n) t.re

def baseMove (n : ℕ) (s : I) (t : ℂ) : ℂ :=
  (1-(s.val : ℂ))*t + (s.val : ℂ) * ((clamp n t).val : ℂ)

lemma base_fixed (n : ℕ) (s : I) (t : Segment n) :
    baseMove n s t.val = t.val := by
  simp only [baseMove,clamp,Complex.ofReal_re,Set.projIcc_of_mem _ t.property]
  ring

lemma base_root (n : ℕ) (s : I) (t : ℂ) (h : poly n t = 0) :
    baseMove n s t = t := by
  obtain ⟨i,rfl⟩ := (roots n t).mp h
  have hi : (i.val : ℝ) ∈ Set.Icc (0 : ℝ) n :=
    ⟨by positivity,by exact_mod_cast Nat.le_of_lt_succ i.isLt⟩
  simpa using base_fixed n s ⟨i.val,hi⟩

lemma base_start (n : ℕ) (t : ℂ) : baseMove n 0 t = t := by simp [baseMove]
lemma base_end (n : ℕ) (t : ℂ) : baseMove n 1 t = (clamp n t).val := by simp [baseMove]

lemma cont_base (n : ℕ) : Continuous (fun y : I × ℂ => baseMove n y.1 y.2) := by
  unfold baseMove clamp
  have hh : Continuous (Set.projIcc (0 : ℝ) (↑n) (Nat.cast_nonneg n)) := continuous_projIcc
  fun_prop

/-- A simultaneous linear homotopy in the common resolution. -/
def flow (n : ℕ) (s : I) (v : Common) : Common :=
  ⟨((baseMove n s v.val.1.1,(1-(s.val : ℂ)) • v.val.1.2),v.val.2),
    by change trM (_ • _) = 0; rw [trace_scale,v.property.1,mul_zero],
    support_scale _ v.property.2⟩

lemma cont_flow (n : ℕ) : Continuous (Function.uncurry (flow n)) := by
  have h := (cont_base n).comp (show Continuous (fun x : I × Common =>
    (x.1,x.2.val.1.1)) from by fun_prop)
  exact Continuous.subtype_mk ((h.prodMk (by fun_prop)).prodMk (by fun_prop)) _

def upstairs (n : ℕ) (s : I) (y : Y n) :=
  πMap n (fromCommon n (flow n s (toCommon n y)))

lemma cont_upstairs (n : ℕ) : Continuous (Function.uncurry (upstairs n)) :=
  (proper_projection n).continuous.comp ((sameResolution n).symm.continuous.comp
    ((cont_flow n).comp (continuous_fst.prodMk ((sameResolution n).continuous.comp continuous_snd))))

lemma upstairs_start (n : ℕ) (y : Y n) : upstairs n 0 y = πMap n y := by
  have he : flow n 0 (toCommon n y) = toCommon n y := by
    apply Subtype.ext
    simp [flow,base_start]
  rw [upstairs,he]
  exact congrArg _ ((sameResolution n).symm_apply_apply y)

lemma upstairs_end (n : ℕ) (y : Y n) :
    upstairs n 1 y = stratum n (clamp n y.val.1.val.1, y.val.2) := by
  apply Subtype.ext
  simp [upstairs,πMap,fromCommon,flow,toCommon,makeY,stratum,origin,base_end]

lemma upstairs_fixed (n : ℕ) (s : I) (t : Segment n) (p : Lines) :
    upstairs n s ⟨(origin n t.val p,p),support_scale _ (proj_supported p)⟩ = origin n t.val p := by
  apply Subtype.ext
  simp [upstairs,πMap,fromCommon,flow,toCommon,makeY,origin,base_fixed]

lemma zero_fixed (n : ℕ) (s : I) (y : Y n) (h : y.val.1.val.2 = 0) :
    upstairs n s y = πMap n y := by
  have hq : poly n y.val.1.val.1 = 0 := by
    rw [← y.val.1.property.1,h]
    simp [trM]
  apply Subtype.ext
  simp [upstairs,πMap,fromCommon,flow,toCommon,makeY,base_root n s _ hq,h,hq]
  exact Prod.ext rfl h.symm

lemma upstairs_const (n : ℕ) (s : I) (y z : Y n) (h : πMap n y = πMap n z) :
    upstairs n s y = upstairs n s z := by
  by_cases hn : (πMap n y).val.2 = 0
  · have hz : (πMap n z).val.2 = 0 := h ▸ hn
    rw [zero_fixed n s y hn,zero_fixed n s z hz,h]
  rw [projection_unique n y z h hn]

def descend (n : ℕ) (v : I × X n) : X n :=
  upstairs n v.1 (Function.surjInv (onto_projection n) v.2)

lemma descend_upstairs (n : ℕ) (s : I) (y : Y n) :
    descend n (s,πMap n y) = upstairs n s y :=
  upstairs_const n s _ _ (Function.surjInv_eq (onto_projection n) _)

lemma cont_descend (n : ℕ) : Continuous (descend n) := by
  let q := Prod.map (id : I → I) (πMap n)
  have hp : IsProperMap q := isProperMap_id.prodMap (proper_projection n)
  have hs : Function.Surjective q := by
    rintro ⟨s,x⟩
    obtain ⟨y,rfl⟩ := onto_projection n x
    exact ⟨(s,y),rfl⟩
  have he : descend n ∘ q = Function.uncurry (upstairs n) :=
    funext fun u => descend_upstairs n u.1 u.2
  rw [(hp.isClosedMap.isQuotientMap hp.continuous hs).continuous_iff,he]
  exact cont_upstairs n

lemma core_iff (n : ℕ) (x : X n) :
    x ∈ core n ↔ ∃ (t : Segment n) (p : Lines), x = origin n t.val p := by
  simp [core,Subtype.ext_iff,origin]

lemma retract (n : ℕ) : Retracts (core n) := by
  refine ⟨descend n, cont_descend n, ?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := onto_projection n x
    rw [descend_upstairs,upstairs_start]
  · intro x
    obtain ⟨y,rfl⟩ := onto_projection n x
    rw [descend_upstairs,upstairs_end,core_iff]
    exact ⟨_,_,rfl⟩
  · intro s x hx
    obtain ⟨t,p,rfl⟩ := (core_iff n x).mp hx
    let y : Y n := ⟨(origin n t.val p,p),support_scale _ (proj_supported p)⟩
    exact (descend_upstairs n s y).trans (upstairs_fixed n s t p)

/-- A square is a two-cell on the sphere of lines, with boundary the pole. -/
def boxN (z : ℂ) := max |z.re| |z.im|

lemma box_nonneg (z : ℂ) : 0 ≤ boxN z := le_trans (abs_nonneg _) (le_max_left _ _)

lemma box_div (z : ℂ) {a : ℝ} (ha : 0 < a) :
    boxN (z / a) = boxN z / a := by
  simp only [boxN,Complex.div_ofReal_re,Complex.div_ofReal_im,abs_div,abs_of_pos ha,
    max_div_div_right ha.le]

def sizeSq (z : ℂ) : ℝ := (1 - boxN z)^2 + ‖z‖^2

lemma size_pos (z : ℂ) : 0 < sizeSq z := by
  by_cases h : z = 0
  · simp [h,sizeSq,boxN]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h))

def diskMap (z : ℂ) : Lines :=
  ⟨((1-boxN z)^2 / sizeSq z,z * ((1-boxN z : ℝ) : ℂ) / (sizeSq z : ℂ)),by
    dsimp
    have h := size_pos z
    rw [norm_div,norm_mul, Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg h.le,div_pow,mul_pow,Real.norm_eq_abs,sq_abs]
    field_simp
    unfold sizeSq
    ring⟩

lemma cont_diskMap : Continuous diskMap := by
  refine Continuous.subtype_mk ?_ _
  apply Continuous.prodMk
  · exact Continuous.div (by unfold boxN; fun_prop)
      (by unfold sizeSq boxN; fun_prop) (fun z => (size_pos z).ne')
  · exact Continuous.div (by unfold boxN; fun_prop)
      (by unfold sizeSq boxN; fun_prop) (fun z => Complex.ofReal_ne_zero.mpr (size_pos z).ne')

lemma disk_rim (z : ℂ) (h : boxN z = 1) : diskMap z = pole := by
  apply Subtype.ext
  simp [diskMap,h,pole]

lemma disk_not_pole (z : ℂ) (h : boxN z < 1) : diskMap z ≠ pole := by
  intro he
  have ha := congrArg (fun p : Lines => p.val.1) he
  exact (div_pos (sq_pos_of_pos (sub_pos.mpr h)) (size_pos z)).ne' ha

def ratio (p : Lines) := p.val.2 / (p.val.1 : ℂ)

lemma finite_line (p : Lines) (h : p ≠ pole) : (p.val.1 : ℂ) ≠ 0 := by
  intro ha
  have hz : p.val.2 = 0 := by
    have hh := line_id p
    simpa [ha] using hh
  exact h (Subtype.ext (Prod.ext (Complex.ofReal_eq_zero.mp ha) hz))

lemma ratio_unique (p q : Lines) (hp : p ≠ pole) (hq : q ≠ pole)
    (h : ratio p = ratio q) : p = q := by
  have ht (s : Lines) (hs : s ≠ pole) : s = affine (ratio s) := by
    have he : s.val.2 = ratio s * s.val.1 :=
      (div_mul_cancel₀ _ (finite_line s hs)).symm
    have hv : OnLine (affine (ratio s)) (proj s).1 := by
      change OnLine _ ((s.val.1 : ℂ),s.val.2)
      exact (show ((s.val.1 : ℂ),ratio s * s.val.1) =
        ((s.val.1 : ℂ),s.val.2) by rw [← he]) ▸ on_affine _ _
    exact line_unique _ (fun hn => finite_line s hs (congrArg Prod.fst hn))
      _ _ (proj_supported s).1 hv
  exact (ht p hp).trans ((congrArg affine h).trans (ht q hq).symm)

def compress (w : ℂ) : ℂ := w / ((1+boxN w : ℝ) : ℂ)
def expandSq (w : ℂ) : ℂ := w / ((1-boxN w : ℝ) : ℂ)

lemma disk_ratio (z : ℂ) (h : boxN z < 1) : ratio (diskMap z) = expandSq z := by
  have hn : ((1-boxN z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr h).ne'
  have hd : (sizeSq z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (size_pos z).ne'
  simp only [ratio,diskMap,Complex.ofReal_div,Complex.ofReal_pow,expandSq]
  field_simp

lemma compress_lt (w : ℂ) : boxN (compress w) < 1 := by
  have hp : 0 < 1 + boxN w := by linarith [box_nonneg w]
  rw [compress,box_div _ hp,div_lt_one hp]
  linarith

lemma compress_expand (z : ℂ) (h : boxN z < 1) : compress (expandSq z) = z := by
  have ha : 0 < 1-boxN z := sub_pos.mpr h
  have h₁ : 1+boxN z/(1-boxN z) = 1/(1-boxN z) := by field_simp; ring
  have hn : ((1-boxN z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [compress,expandSq,box_div _ ha,h₁,Complex.ofReal_div,Complex.ofReal_one]
  field_simp

lemma expand_compress (w : ℂ) : expandSq (compress w) = w := by
  have ha : 0 < 1+boxN w := by linarith [box_nonneg w]
  have h₁ : 1-boxN w/(1+boxN w) = 1/(1+boxN w) := by field_simp; ring
  have hn : ((1+boxN w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [expandSq,compress,box_div _ ha,h₁,Complex.ofReal_div,Complex.ofReal_one]
  field_simp

lemma disk_inj {z w : ℂ} (hz : boxN z < 1) (hw : boxN w < 1)
    (h : diskMap z = diskMap w) : z = w := by
  rw [← compress_expand z hz,← compress_expand w hw,← disk_ratio z hz,← disk_ratio w hw,h]

lemma disk_surj (p : Lines) (hp : p ≠ pole) :
    ∃ z : ℂ, boxN z < 1 ∧ diskMap z = p := by
  refine ⟨compress (ratio p),compress_lt _,ratio_unique _ _ (disk_not_pole _ (compress_lt _)) hp ?_⟩
  rw [disk_ratio _ (compress_lt _),expand_compress]

/-- Collapse each integer slice separately. The data below will give actual
cells in the ambient hypersurface, using Mathlib's sup-norm balls. -/
inductive Cell (n : ℕ) : ℕ → Type
  | node (i : Fin (n+1)) : Cell n 0
  | edge (i : Fin n) : Cell n 1
  | chamber (i : Fin n) : Cell n 3

section
open Metric
variable {n m : ℕ}

def heightAt (i : Fin n) (a : ℝ) : ℝ := i.val + (1+a)/2
def face (x : Fin 3 → ℝ) : ℂ := ⟨x 1,x 2⟩

def cellFun (n : ℕ) : (m : ℕ) → Cell n m → (Fin m → ℝ) → X n
  | _, .node i, _ => origin n i.val pole
  | _, .edge i, x => origin n (heightAt i (x 0)) pole
  | _, .chamber i, x => origin n (heightAt i (x 0)) (diskMap (face x))

lemma ht_closed (i : Fin n) {a : ℝ} (h : |a| ≤ 1) :
    i.val ≤ heightAt i a ∧ heightAt i a ≤ (i.val : ℝ)+1 := by
  unfold heightAt
  constructor <;> linarith [abs_le.mp h]

lemma ht_open (i : Fin n) {a : ℝ} (h : |a| < 1) :
    i.val < heightAt i a ∧ heightAt i a < (i.val : ℝ)+1 := by
  unfold heightAt
  constructor <;> linarith [abs_lt.mp h]

lemma ht_segment (i : Fin n) {a : ℝ} (h : |a| ≤ 1) :
    heightAt i a ∈ Set.Icc (0:ℝ) n :=
  ⟨le_trans (Nat.cast_nonneg _) (ht_closed i h).1,
    (ht_closed i h).2.trans (by exact_mod_cast i.isLt)⟩

lemma ht_ne_nat (i : Fin n) {a : ℝ} (h : |a| < 1) (k : ℕ) : heightAt i a ≠ k := by
  obtain ⟨h₁,h₂⟩ := ht_open i h
  rcases le_or_gt k i.val with hki|hki
  · exact ne_of_gt (lt_of_le_of_lt (by exact_mod_cast hki) h₁)
  exact ne_of_lt (lt_of_lt_of_le h₂ (by exact_mod_cast hki))

lemma ht_nonroot (i : Fin n) {a : ℝ} (h : |a| < 1) :
    poly n (heightAt i a) ≠ 0 := by
  rw [Ne,roots]
  rintro ⟨j,hj⟩
  apply ht_ne_nat i h j.val
  exact_mod_cast hj

lemma ht_inj {i j : Fin n} {a b : ℝ} (ha : |a| < 1) (hb : |b| ≤ 1)
    (h : heightAt i a = heightAt j b) : i = j ∧ a = b := by
  obtain ⟨ha₁,ha₂⟩ := ht_open i ha
  obtain ⟨hb₁,hb₂⟩ := ht_closed j hb
  have he : i.val = j.val := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · have hl' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hl
      linarith
    have hl' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast hl
    linarith
  have := Fin.ext he
  subst j
  exact ⟨rfl,by unfold heightAt at h; linarith⟩
end

section
open Metric
variable {n m : ℕ}

lemma inside {x : Fin m → ℝ} :
    x ∈ ball 0 1 ↔ ∀ k, |x k| < 1 := by
  rw [mem_ball,dist_zero_right,pi_norm_lt_iff one_pos]
  simp [Real.norm_eq_abs]

lemma in_cube {x : Fin m → ℝ} :
    x ∈ closedBall 0 1 ↔ ∀ k, |x k| ≤ 1 := by
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  simp [Real.norm_eq_abs]

lemma face_lt {x : Fin 3 → ℝ} (h : x ∈ ball 0 1) : boxN (face x) < 1 :=
  max_lt ((inside.mp h) 1) ((inside.mp h) 2)

lemma face_le {x : Fin 3 → ℝ} (h : x ∈ closedBall 0 1) : boxN (face x) ≤ 1 :=
  max_le ((in_cube.mp h) 1) ((in_cube.mp h) 2)

lemma cell_time {a b : ℝ} {p q : Lines} (h : origin n a p = origin n b q) : a = b :=
  Complex.ofReal_injective (congrArg (fun x : X n => x.val.1) h)

lemma cell_edge_eq {i j : Fin n} {a b : ℝ} {p q : Lines} (ha : |a| < 1) (hb : |b| ≤ 1)
    (h : origin n (heightAt i a) p = origin n (heightAt j b) q) :
    i = j ∧ a = b ∧ p = q := by
  obtain ⟨rfl,rfl⟩ := ht_inj ha hb (cell_time h)
  exact ⟨rfl,rfl, ((origin_fiber _ _ _ _).mp h).resolve_right (ht_nonroot _ ha)⟩

lemma cell_ne_node {i : Fin n} {j : Fin (n+1)} {a : ℝ} {p : Lines} (ha : |a| < 1) :
    origin n (heightAt i a) p ≠ origin n j.val pole := by
  intro he
  have hh : (heightAt i a : ℂ) = j.val :=
    congrArg (fun x : X n => x.val.1) he
  exact ht_ne_nat i ha j.val (by exact_mod_cast hh)

lemma face_cont : Continuous face := by
  have he : face = fun x : Fin 3 → ℝ => (x 1 : ℂ) + (x 2 : ℂ) * Complex.I :=
    funext fun x => (Complex.re_add_im (face x)).symm
  rw [he]
  fun_prop

lemma cell_cont (i : Cell n m) : Continuous (cellFun n m i) := by
  cases i with
  | node i => exact continuous_const
  | edge i =>
    change Continuous (fun x : Fin 1 → ℝ => origin n (heightAt i (x 0)) pole)
    unfold origin heightAt poly proj
    fun_prop
  | chamber i =>
    change Continuous (fun x : Fin 3 → ℝ => origin n (heightAt i (x 0)) (diskMap (face x)))
    have hd := cont_diskMap.comp face_cont
    unfold origin heightAt poly
    have hp : Continuous (fun x => proj (diskMap (face x))) := cont_proj.comp hd
    fun_prop

lemma cube_unique (i : Cell n m) {x y : Fin m → ℝ} (hx : x ∈ ball 0 1)
    (hy : y ∈ closedBall 0 1) (he : cellFun n m i x = cellFun n m i y) : x = y := by
  cases i with
  | node i => exact Subsingleton.elim _ _
  | edge i =>
    simp only [cellFun] at he
    have hh := (cell_edge_eq ((inside.mp hx) 0) ((in_cube.mp hy) 0) he).2.1
    funext j
    fin_cases j
    exact hh
  | chamber i =>
    simp only [cellFun] at he
    obtain ⟨_,h0,hD⟩ := cell_edge_eq ((inside.mp hx) 0) ((in_cube.mp hy) 0) he
    have hy' : boxN (face y) < 1 := (face_le hy).lt_of_ne fun hh =>
      disk_not_pole _ (face_lt hx) (hD.trans (disk_rim _ hh))
    have hz := disk_inj (face_lt hx) hy' hD
    funext j
    fin_cases j
    · exact h0
    · exact congrArg Complex.re hz
    · exact congrArg Complex.im hz
end

section
open Metric
variable {n m k : ℕ}

lemma chamber_not_edge {i j : Fin n} {x : Fin 3 → ℝ} {y : Fin 1 → ℝ}
    (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) :
    cellFun n 3 (.chamber i) x ≠ cellFun n 1 (.edge j) y :=
  fun he => disk_not_pole _ (face_lt hx)
    (cell_edge_eq ((inside.mp hx) 0) ((inside.mp hy) 0).le he).2.2

lemma distinct_cells (i : Cell n m) (j : Cell n k)
    {x : Fin m → ℝ} {y : Fin k → ℝ} (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1)
    (he : cellFun n m i x = cellFun n k j y) :
    (⟨m,i⟩ : Σ d, Cell n d) = ⟨k,j⟩ := by
  cases i with
  | node a =>
    cases j with
    | node b =>
      have h : (a.val : ℂ) = (b.val : ℂ) := congrArg (fun v : X n => v.val.1) he
      have hab : a = b := Fin.ext (by exact_mod_cast h)
      rw [hab]
    | edge b => exact (cell_ne_node ((inside.mp hy) 0) he.symm).elim
    | chamber b => exact (cell_ne_node ((inside.mp hy) 0) he.symm).elim
  | edge a =>
    cases j with
    | node b => exact (cell_ne_node ((inside.mp hx) 0) he).elim
    | edge b =>
      have h := (cell_edge_eq ((inside.mp hx) 0) ((inside.mp hy) 0).le he).1
      rw [h]
    | chamber b => exact (chamber_not_edge hy hx he.symm).elim
  | chamber a =>
    cases j with
    | node b => exact (cell_ne_node ((inside.mp hx) 0) he).elim
    | edge b => exact (chamber_not_edge hx hy he).elim
    | chamber b =>
      have h := (cell_edge_eq ((inside.mp hx) 0) ((inside.mp hy) 0).le he).1
      rw [h]

def cellEquiv (n m : ℕ) (i : Cell n m) : PartialEquiv (Fin m → ℝ) (X n) :=
  Set.InjOn.toPartialEquiv (cellFun n m i) (ball 0 1)
    (fun _ hx _ hy hxy => cube_unique i hx (ball_subset_closedBall hy) hxy)

lemma cell_inverse_cont (i : Cell n m) :
    ContinuousOn (cellEquiv n m i).symm (cellEquiv n m i).target := by
  let f := cellFun n m i
  let e := cellEquiv n m i
  have hc : Continuous f := cell_cont i
  rw [continuousOn_iff_isClosed]
  intro s hs
  refine ⟨f '' (closedBall 0 1 ∩ s), ((isCompact_closedBall _ _).inter_right hs).image hc |>.isClosed, ?_⟩
  ext z
  change e.symm z ∈ s ∧ z ∈ e.target ↔ z ∈ f '' (closedBall 0 1 ∩ s) ∧ z ∈ e.target
  constructor
  · rintro ⟨h,hz⟩
    exact ⟨⟨_,⟨ball_subset_closedBall (e.map_target hz),h⟩,e.right_inv hz⟩,hz⟩
  · rintro ⟨⟨w,⟨hw,hw'⟩,rfl⟩,hz⟩
    have he : e.symm (f w) = w := cube_unique i (e.map_target hz) hw (e.right_inv hz)
    exact ⟨he.symm ▸ hw',hz⟩
end

section
open Metric
variable {n m : ℕ}

lemma int_origin (j : Fin (n+1)) (p : Lines) : origin n j.val p = origin n j.val pole :=
  (origin_fiber _ _ _ _).mpr (Or.inr ((roots n _).mpr ⟨j,rfl⟩))

lemma endpoint (i : Fin n) {a : ℝ} (ha : |a| = 1) (p : Lines) :
    ∃ j : Fin (n+1), origin n (heightAt i a) p = origin n j.val pole := by
  have hh : a = -1 ∨ a = 1 := by
    rcases le_total 0 a with h|h
    · exact Or.inr ((abs_of_nonneg h).symm.trans ha)
    · rw [abs_of_nonpos h] at ha
      exact Or.inl (by linarith)
  rcases hh with rfl|rfl
  · refine ⟨i.castSucc,?_⟩
    have he : (heightAt i (-1) : ℂ) = i.castSucc.val := by simp [heightAt]
    rw [he,int_origin]
  · refine ⟨i.succ,?_⟩
    have he : (heightAt i 1 : ℂ) = i.succ.val := by
      simp [heightAt]
    rw [he,int_origin]

lemma edge_in {a : ℝ} (ha : |a| ≤ 1) :
    (fun _ : Fin 1 => a) ∈ closedBall (0 : Fin 1 → ℝ) 1 :=
  in_cube.mpr fun _ => ha

lemma rim_covered (c : Cell n m) {x : Fin m → ℝ} (h : x ∈ sphere 0 1) :
    ∃ k < m, ∃ b : Cell n k, cellFun n m c x ∈ cellFun n k b '' closedBall 0 1 := by
  have hx : x ∈ closedBall 0 1 := sphere_subset_closedBall h
  have hn : x ∉ ball 0 1 := by rw [mem_ball,mem_sphere.mp h]; exact lt_irrefl _
  have h0 : (0 : Fin 0 → ℝ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  cases c with
  | node i => exact (hn (inside.mpr fun j => Fin.elim0 j)).elim
  | edge i =>
    have he : |x 0| = 1 := ((in_cube.mp hx) 0).eq_of_not_lt (fun h' => hn
      (inside.mpr (by intro j; fin_cases j; exact h')))
    obtain ⟨j,hj⟩ := endpoint i he pole
    exact ⟨0,by decide,.node j,0,h0,hj.symm⟩
  | chamber i =>
    rcases ((in_cube.mp hx) 0).lt_or_eq with ht|ht
    · have he : boxN (face x) = 1 := (face_le hx).eq_of_not_lt (by
        intro hb
        obtain ⟨h1,h2⟩ := max_lt_iff.mp hb
        exact hn (inside.mpr (by intro j; fin_cases j; exact ht; exact h1; exact h2)))
      refine ⟨1,by decide,.edge i,_,edge_in ht.le,?_⟩
      simp only [cellFun,disk_rim _ he]
    obtain ⟨j,hj⟩ := endpoint i ht (diskMap (face x))
    exact ⟨0,by decide,.node j,0,h0,hj.symm⟩
end

section
open Metric Set
variable {m n : ℕ}

lemma cell_in_core (c : Cell n m) {x : Fin m → ℝ} (h : x ∈ closedBall 0 1) :
    cellFun n m c x ∈ core n := by
  rw [core_iff]
  cases c with
  | node i =>
    have hi : (i.val : ℝ) ∈ Icc 0 (n : ℝ) :=
      ⟨by positivity,by exact_mod_cast Nat.le_of_lt_succ i.isLt⟩
    refine ⟨⟨i.val,hi⟩,pole,?_⟩
    simp [cellFun]
  | edge i =>
    exact ⟨⟨_,ht_segment i ((in_cube.mp h) 0)⟩,pole,rfl⟩
  | chamber i =>
    exact ⟨⟨_,ht_segment i ((in_cube.mp h) 0)⟩,diskMap (face x),rfl⟩

lemma ht_exists (t : Segment n) :
    t.val = n ∨ ∃ (i : Fin n) (a : ℝ), |a| ≤ 1 ∧ heightAt i a = t.val := by
  obtain ⟨h,h'⟩ := t.property
  rcases h'.lt_or_eq with hlt|he
  · have hi : ⌊t.val⌋₊ < n := (Nat.floor_lt h).mpr hlt
    refine Or.inr ⟨⟨_,hi⟩,2*(t.val-⌊t.val⌋₊)-1,?_,?_⟩
    · rw [abs_le]
      constructor <;> linarith [Nat.floor_le h, Nat.lt_floor_add_one t.val]
    · simp only [heightAt]
      ring
  exact Or.inl he

def cubeCoords (a : ℝ) (z : ℂ) (i : Fin 3) : ℝ :=
  if i = 0 then a else if i = 1 then z.re else z.im

lemma cube_coords (a : ℝ) (ha : |a| ≤ 1) (z : ℂ) (hz : boxN z < 1) :
    cubeCoords a z ∈ closedBall 0 1 := by
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hz
  apply in_cube.mpr
  intro j
  fin_cases j
  · exact ha
  · exact h1.le
  · exact h2.le

lemma closed_union (n : ℕ) :
    ⋃ m, ⋃ i : Cell n m, cellFun n m i '' closedBall 0 1 = core n := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨m,i,v,hv,rfl⟩
    exact cell_in_core _ hv
  intro hx
  obtain ⟨t,p,rfl⟩ := (core_iff n x).mp hx
  rcases ht_exists t with he|⟨i,a,ha,ht⟩
  · refine ⟨0,.node (Fin.last n),0,mem_closedBall_self zero_le_one,?_⟩
    have he' : (t.val : ℂ) = (Fin.last n).val := by simp [he]
    rw [he',int_origin]
    rfl
  · rw [← ht]
    by_cases hp : p = pole
    · exact ⟨1,.edge i,_,edge_in ha,by rw [hp];rfl⟩
    obtain ⟨z,hz,rfl⟩ := disk_surj p hp
    exact ⟨3,.chamber i,_,cube_coords a ha z hz,rfl⟩
end

section
open Metric Set Filter

def cellCode (n : ℕ) : {m : ℕ} → Cell n m → Fin (n+1)
  | _, .node i => i
  | _, .edge i => i.castSucc
  | _, .chamber i => i.castSucc

lemma finite_cells (n m : ℕ) : Finite (Cell n m) := by
  refine Finite.of_injective (cellCode n) ?_
  intro a b h
  cases a <;> cases b <;> simp_all [cellCode]

lemma beyond (n : ℕ) : ∀ᶠ m in atTop, IsEmpty (Cell n m) := by
  filter_upwards [eventually_ge_atTop 4] with m hm
  exact ⟨fun c => by cases c <;> omega⟩

lemma disjoint_cells (n : ℕ) :
    (univ : Set (Σ m, Cell n m)).PairwiseDisjoint
      (fun j => cellEquiv n j.1 j.2 '' ball 0 1) := by
  rintro ⟨m,i⟩ _ ⟨k,j⟩ _ h
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact h (distinct_cells i j hx hy he.symm)

lemma rim_maps (n m : ℕ) (c : Cell n m) :
    MapsTo (cellEquiv n m c) (sphere 0 1)
      (⋃ k < m, ⋃ j : Cell n k, cellEquiv n k j '' closedBall 0 1) := by
  intro x hx
  simp only [Set.mem_iUnion]
  obtain ⟨k,hk,b,hb⟩ := rim_covered c hx
  exact ⟨k,hk,b,hb⟩

abbrev decomposition (n : ℕ) : CWComplex (core n) :=
  CWComplex.mkFinite (core n) (Cell n) (cellEquiv n) (beyond n) (finite_cells n)
    (fun _ _ => rfl) (fun _ i => (cell_cont i).continuousOn)
    (fun _ i => cell_inverse_cont i) (disjoint_cells n) (rim_maps n) (closed_union n)

lemma finite_decomp (n : ℕ) :
    letI := decomposition n
    CWComplex.Finite (core n) :=
  CWComplex.finite_mkFinite (core n) (Cell n) (cellEquiv n) (beyond n) (finite_cells n)
    (fun _ _ => rfl) (fun _ i => (cell_cont i).continuousOn)
    (fun _ i => cell_inverse_cont i) (disjoint_cells n) (rim_maps n) (closed_union n)
end

def topIndices (n : ℕ) : Cell n 3 ≃ Fin n where
  toFun i := match i with | .chamber j => j
  invFun := Cell.chamber
  left_inv := by rintro ⟨j⟩; rfl
  right_inv := fun _ => rfl

lemma rank_middle {A B C : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    [Subsingleton A] [Subsingleton C]
    (d : A →ₗ[ℂ] B) (e : B →ₗ[ℂ] C) :
    d = 0 ∧ e = 0 ∧
    Module.finrank ℂ ((LinearMap.ker e) ⧸
      (LinearMap.range d).comap (LinearMap.ker e).subtype) = Module.finrank ℂ B := by
  have h : d = 0 := by
    apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0,map_zero,map_zero]
  have h' : e = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
  refine ⟨h,h',?_⟩
  have he : (LinearMap.range d).comap (LinearMap.ker e).subtype = ⊥ := by
    ext x
    simp [h]
  rw [(Submodule.quotEquivOfEqBot _ he).finrank_eq,h',LinearMap.ker_zero,finrank_top]

lemma compute_third (n : ℕ) : Third (core n) n := by
  let := decomposition n
  have h₂ : IsEmpty (Cell n 2) := ⟨fun c => by cases c⟩
  have h₄ : IsEmpty (Cell n 4) := ⟨fun c => by cases c⟩
  refine ⟨decomposition n,finite_decomp n,h₂,h₄,?_⟩
  intro d e
  have s₂ : Subsingleton (Cochains (core n) 2) := by
    change Subsingleton (Cell n 2 → ℂ)
    infer_instance
  have s₄ : Subsingleton (Cochains (core n) 4) := by
    change Subsingleton (Cell n 4 → ℂ)
    infer_instance
  obtain ⟨hd,he,h⟩ := rank_middle d e
  refine ⟨hd,he,h.trans ?_⟩
  change Module.finrank ℂ (Cell n 3 → ℂ) = n
  let := Fintype.ofEquiv (Fin n) (topIndices n).symm
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr (topIndices n),Fintype.card_fin]

lemma chart_matrix (q w : ℂ) (A : Mat) :
    trM A = q ∧ A.1.2 = w*A.1.1 ∧ A.2.2 = w*A.2.1 ↔
    ∃! b, A = columnChart q w b := by
  constructor
  · rintro ⟨h,h₁,h₂⟩
    refine ⟨A.2.1, ?_, fun b hb => (congrArg (fun M : Mat => M.2.1) hb).symm⟩
    have ha : A.1.1 = q - w*A.2.1 := by unfold trM at h; rw [← h₂]; exact eq_sub_of_add_eq h
    exact Prod.ext (Prod.ext ha (h₁.trans (congrArg (w * ·) ha))) (Prod.ext rfl h₂)
  · rintro ⟨b,rfl,_⟩
    simp [trM,columnChart]

lemma affine_test (r : ℂ) (v : Col) : OnLine (affine r) v ↔ v.2 = r * v.1 := by
  constructor
  · intro h
    have hp : 0 < 1+‖r‖^2 := by positivity
    have ha : ((affine r).val.1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hp).ne'
    have hh := (on_slope _ _ (affine_on r) ha).symm
    rw [on_slope _ _ h ha]
    simpa only [mul_one] using congrArg (· * v.1) hh
  · intro h
    have he : (v.1,r*v.1) = v := Prod.ext rfl h.symm
    exact he ▸ on_affine _ _

def opposite (p : Lines) : Lines :=
  ⟨(1-p.val.1,conj p.val.2),by simp [p.property,mul_comm]⟩

lemma test_opposite (p : Lines) (v : Col) : OnLine (opposite p) v ↔ OnLine p v.swap := by
  simp only [OnLine, opposite, Prod.fst_swap, Prod.snd_swap, Complex.ofReal_sub,
    Complex.ofReal_one, starRingEnd_apply,star_star,sub_sub_cancel]
  exact ⟨fun h => ⟨h.2.symm,h.1.symm⟩,fun h => ⟨h.2.symm,h.1.symm⟩⟩

lemma chart_law : ChartLaw := by
  refine ⟨chart_matrix,?_,?_,fun w => ⟨affine w,affine_test w⟩,?_⟩
  · intro q w A
    have he (b : ℂ) : reverseMat A = columnChart q w b ↔
        A = reverseMat (columnChart q w b) := by
      exact ⟨fun h => congrArg reverseMat h, fun h => congrArg reverseMat h⟩
    have h := chart_matrix q w (reverseMat A)
    simp only [he] at h
    exact (show _ ↔ _ from by unfold trM reverseMat; simp [add_comm,and_comm]).trans h
  · intro p
    by_cases hp : p = pole
    · exact Or.inr ⟨0,fun v => by simp [hp,pole,OnLine,eq_comm]⟩
    have ha : p = affine (ratio p) := by
      refine line_unique _ (fun hv => finite_line p hp (congrArg Prod.fst hv))
        _ _ (proj_supported p).1 ((affine_test _ _).mpr ?_)
      exact (div_mul_cancel₀ _ (finite_line p hp)).symm
    exact Or.inl ⟨ratio p,fun v => (iff_of_eq (congrArg (fun u => OnLine u v) ha)).trans (affine_test _ _)⟩
  · intro w
    exact ⟨opposite (affine w),fun v => (test_opposite _ _).trans (affine_test _ _)⟩

def mix (a b : ℂ) (v : Col) : Col :=
  (conj a * v.1 + conj b * v.2, a*v.2 - b*v.1)

def sizeM (a b : ℂ) := conj a*a + conj b*b

def unmix (a b : ℂ) (w : Col) : Col :=
  ((a*w.1-conj b*w.2)/sizeM a b, (b*w.1+conj a*w.2)/sizeM a b)

lemma size_ne {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : sizeM a b ≠ 0 := by
  have hp : 0 < ‖a‖^2 + ‖b‖^2 := by
    rcases h with ha|hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr ha)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hb))
  rw [sizeM,mul_comm (conj a),mul_comm (conj b),Complex.mul_conj,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

lemma unmix_mix (a b : ℂ) (h : sizeM a b ≠ 0) (v : Col) : unmix a b (mix a b v) = v := by
  apply Prod.ext <;> simp only [mix,unmix] <;> field_simp <;> unfold sizeM <;> ring

lemma mix_unmix (a b : ℂ) (h : sizeM a b ≠ 0) (v : Col) : mix a b (unmix a b v) = v := by
  apply Prod.ext <;> simp only [mix,unmix] <;> field_simp <;> unfold sizeM <;> ring

lemma mix_scale (a b c : ℂ) (x y : ℂ) :
    mix a b (c*x,c*y) = c • mix a b (x,y) := by
  apply Prod.ext <;> simp [mix] <;> ring

lemma phase_pow {a : ℂ} (ha : Phase a) (m : ℕ) : Phase (a^m) := by
  unfold Phase at *
  rw [map_pow,← mul_pow,ha,one_pow]

lemma phase_conj {a : ℂ} (ha : Phase a) : Phase (conj a) := by
  unfold Phase at *
  simpa [mul_comm] using ha

lemma mix_phase (a b r s : ℂ) (hr : Phase r) (hs : Phase s) (v : Col) :
    mix (r*a) (s*b) (r*v.1,s*v.2) =
      ((mix a b v).1,(r*s)*(mix a b v).2) := by
  unfold Phase at *
  apply Prod.ext
  · simp only [mix,map_mul]
    linear_combination (conj a * v.1)*hr + (conj b * v.2)*hs
  · simp only [mix]
    ring

lemma pair_ne (x : UnitPair) : x.val.1 ≠ 0 ∨ x.val.2 ≠ 0 := by
  by_contra! h
  have he := x.property
  simp [h.1,h.2] at he

def mix3 (A B C : Col) (v : Triple) : Triple :=
  let p := mix A.1 A.2 (v.1,v.2.2)
  let q := mix B.1 B.2 p
  (q.1,mix C.1 C.2 (q.2,v.2.1))

def unmix3 (A B C : Col) (v : Triple) : Triple :=
  let p := unmix C.1 C.2 v.2
  let q := unmix B.1 B.2 (v.1,p.1)
  let r := unmix A.1 A.2 q
  (r.1,p.2,r.2)

lemma mix3_zero (A B C : Col) : mix3 A B C 0 = 0 := by
  apply Prod.ext <;> simp [mix3,mix]

lemma mix3_unmix3 (A B C : Col) (ha : sizeM A.1 A.2 ≠ 0)
    (hb : sizeM B.1 B.2 ≠ 0) (hc : sizeM C.1 C.2 ≠ 0) (v : Triple) :
    mix3 A B C (unmix3 A B C v) = v := by
  simp only [mix3,unmix3, mix_unmix _ _ ha,mix_unmix _ _ hb,mix_unmix _ _ hc]

lemma unmix3_mix3 (A B C : Col) (ha : sizeM A.1 A.2 ≠ 0)
    (hb : sizeM B.1 B.2 ≠ 0) (hc : sizeM C.1 C.2 ≠ 0) (v : Triple) :
    unmix3 A B C (mix3 A B C v) = v := by
  simp only [mix3,unmix3, unmix_mix _ _ ha,unmix_mix _ _ hb,unmix_mix _ _ hc]

lemma mix_smul (a b c : ℂ) (v : Col) : mix a b (c • v) = c • mix a b v :=
  mix_scale a b c v.1 v.2

lemma mix3_smul (A B C : Col) (c : ℂ) (v : Triple) :
    mix3 A B C (c • v) = c • mix3 A B C v := by
  have he (a b x y : ℂ) : mix a b (c • x,c • y) = c • mix a b (x,y) :=
    mix_scale a b c x y
  simp only [mix3,Prod.smul_fst,Prod.smul_snd,he,mix_smul]
  rfl

abbrev FrameBase := UnitPair × UnitPair

def fstPair (x : FrameBase) : Col := (x.2.val.1^2,conj x.2.val.2^2)
def midPair (m : ℕ) (x : FrameBase) : Col := (conj x.1.val.1^m,conj x.1.val.2^m)
def lastPair (m : ℕ) (x : FrameBase) : Col := (conj x.1.val.1^(2*m),x.1.val.2^(2*m))

lemma fstPair_ok (x : FrameBase) : sizeM (fstPair x).1 (fstPair x).2 ≠ 0 := by
  apply size_ne
  rcases pair_ne x.2 with h|h
  · exact Or.inl (pow_ne_zero _ h)
  · exact Or.inr (pow_ne_zero _ (by simpa using h : conj x.2.val.2 ≠ 0))

lemma midPair_ok (m : ℕ) (x : FrameBase) : sizeM (midPair m x).1 (midPair m x).2 ≠ 0 := by
  apply size_ne
  rcases pair_ne x.1 with h|h
  · exact Or.inl (pow_ne_zero _ (by simpa using h : conj x.1.val.1 ≠ 0))
  · exact Or.inr (pow_ne_zero _ (by simpa using h : conj x.1.val.2 ≠ 0))

lemma lastPair_ok (m : ℕ) (x : FrameBase) : sizeM (lastPair m x).1 (lastPair m x).2 ≠ 0 := by
  apply size_ne
  rcases pair_ne x.1 with h|h
  · exact Or.inl (pow_ne_zero _ (by simpa using h : conj x.1.val.1 ≠ 0))
  · exact Or.inr (pow_ne_zero _ h)

def change3 (m : ℕ) (x : FrameBase) : Triple ≃ Triple where
  toFun := mix3 (fstPair x) (midPair m x) (lastPair m x)
  invFun := unmix3 (fstPair x) (midPair m x) (lastPair m x)
  left_inv := unmix3_mix3 _ _ _ (fstPair_ok x) (midPair_ok m x) (lastPair_ok m x)
  right_inv := mix3_unmix3 _ _ _ (fstPair_ok x) (midPair_ok m x) (lastPair_ok m x)

lemma change_zero (m : ℕ) (x : FrameBase) : change3 m x 0 = 0 := mix3_zero .. 

lemma change_smul (m : ℕ) (x : FrameBase) (c : ℂ) (v : Triple) :
    change3 m x (c • v) = c • change3 m x v :=
  mix3_smul _ _ _ c v

lemma cont_unmix {T : Type} [TopologicalSpace T] {a b : T → Col}
    (ha : Continuous a) (hb : Continuous b)
    (hn : ∀ x, sizeM (a x).1 (a x).2 ≠ 0) :
    Continuous (fun x => unmix (a x).1 (a x).2 (b x)) := by
  have hc : Continuous (fun x => sizeM (a x).1 (a x).2) := by unfold sizeM;fun_prop
  unfold unmix
  apply Continuous.prodMk <;> exact Continuous.div (by fun_prop) hc hn

lemma cont_change (m : ℕ) : Continuous (fun w : Frames => change3 m w.1 w.2.val) := by
  change Continuous (fun w : Frames => mix3 (fstPair w.1) (midPair m w.1) (lastPair m w.1) w.2.val)
  unfold mix3 mix midPair fstPair lastPair
  fun_prop

lemma cont_unchange (m : ℕ) : Continuous (fun w : Frames => (change3 m w.1).symm w.2.val) := by
  let p (w : Frames) := unmix (lastPair m w.1).1 (lastPair m w.1).2 w.2.val.2
  let q (w : Frames) := unmix (midPair m w.1).1 (midPair m w.1).2 (w.2.val.1,(p w).1)
  let r (w : Frames) := unmix (fstPair w.1).1 (fstPair w.1).2 (q w)
  have hp : Continuous p := cont_unmix (a := fun w : Frames => lastPair m w.1)
    (b := fun w => w.2.val.2) (by unfold lastPair;fun_prop) (by fun_prop)
    (fun w => lastPair_ok m w.1)
  have hq : Continuous q := cont_unmix (a := fun w : Frames => midPair m w.1)
    (b := fun w => (w.2.val.1,(p w).1)) (by unfold midPair;fun_prop) (by fun_prop)
    (fun w => midPair_ok m w.1)
  have hr : Continuous r := cont_unmix (a := fun w : Frames => fstPair w.1)
    (b := q) (by unfold fstPair;fun_prop) hq (fun w => fstPair_ok w.1)
  exact hr.fst.prodMk (hp.snd.prodMk hr.snd)

def frameHomeo (m : ℕ) : Frames ≃ₜ Frames where
  toFun w := (w.1,⟨change3 m w.1 w.2.val,fun h =>
    w.2.property ((change3 m w.1).injective (h.trans (change_zero m _).symm))⟩)
  invFun w := (w.1,⟨(change3 m w.1).symm w.2.val,fun h =>
    w.2.property (((change3 m w.1).apply_symm_apply _).symm.trans
      ((congrArg _ h).trans (change_zero m _)))⟩)
  left_inv w := Prod.ext rfl (Subtype.ext ((change3 m w.1).symm_apply_apply _))
  right_inv w := Prod.ext rfl (Subtype.ext ((change3 m w.1).apply_symm_apply _))
  continuous_toFun := continuous_fst.prodMk ((cont_change m).subtype_mk _)
  continuous_invFun := continuous_fst.prodMk ((cont_unchange m).subtype_mk _)

lemma change_orbit (m : ℕ) (x y : FrameBase) (a b : ℂ) (ha : Phase a) (hb : Phase b)
    (ht : y.1.val = a • x.1.val) (hl : y.2.val = b • x.2.val) (v : Triple) :
    change3 m y (weights m a b v) = change3 m x v := by
  let p := mix (fstPair x).1 (fstPair x).2 (v.1,v.2.2)
  let r := mix (midPair m x).1 (midPair m x).2 p
  have h₁ : mix (fstPair y).1 (fstPair y).2
      ((weights m a b v).1,(weights m a b v).2.2) = (conj a ^ m) • p := by
    have h₀ : b^2 * conj b^2 = 1 := by rw [← mul_pow,mul_comm,show conj b * b = 1 from hb,one_pow]
    have hp := mix_phase (fstPair x).1 (fstPair x).2 (b^2) (conj b^2)
      (phase_pow hb 2) (phase_pow (phase_conj hb) 2) (v.1,v.2.2)
    rw [h₀,one_mul] at hp
    have he : fstPair y = (b^2 * (fstPair x).1,conj b^2 * (fstPair x).2) := by
      simp [fstPair,hl,mul_pow]
    rw [he]
    dsimp only [weights]
    rw [mul_assoc,mul_assoc (conj a ^ m) (conj b ^ 2),mix_scale]
    exact congrArg (fun w : Col => (conj a ^ m) • w) hp
  have h₂ : mix (midPair m y).1 (midPair m y).2 ((conj a ^ m) • p) =
      (r.1,conj a ^ (2*m)*r.2) := by
    have hp := mix_phase (midPair m x).1 (midPair m x).2 (conj a ^ m) (conj a ^ m)
      (phase_pow (phase_conj ha) m) (phase_pow (phase_conj ha) m) p
    have he : midPair m y = (conj a ^ m * (midPair m x).1,conj a ^ m * (midPair m x).2) := by
      simp [midPair,ht,mul_pow]
    rw [he,two_mul,pow_add]
    exact hp
  have h₃ : mix (lastPair m y).1 (lastPair m y).2
      (conj a ^ (2*m)*r.2,(weights m a b v).2.1) =
      mix (lastPair m x).1 (lastPair m x).2 (r.2,v.2.1) := by
    have hp := mix_phase (lastPair m x).1 (lastPair m x).2 (conj a ^ (2*m)) (a ^ (2*m))
      (phase_pow (phase_conj ha) _) (phase_pow ha _) (r.2,v.2.1)
    have he : lastPair m y = (conj a ^ (2*m) * (lastPair m x).1,a ^ (2*m) * (lastPair m x).2) := by
      simp [lastPair,ht,mul_pow]
    rw [← mul_pow,show conj a * a = 1 from ha,one_pow,one_mul] at hp
    rw [he]
    exact hp
  change mix3 (fstPair y) (midPair m y) (lastPair m y) _ =
    mix3 (fstPair x) (midPair m x) (lastPair m x) _
  dsimp only [mix3]
  rw [h₁,h₂]
  exact Prod.ext rfl h₃

lemma orbit_iff (m : ℕ) (x y : Frames) :
    orbit m x y ↔ productOrbit (frameHomeo m x) (frameHomeo m y) := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,ht,hl,hv⟩
    refine ⟨a,b,c,ha,hb,hc,ht,hl,?_⟩
    change change3 m y.1 y.2.val = c • change3 m x.1 x.2.val
    rw [hv,change_smul,change_orbit m x.1 y.1 a b ha hb ht hl]
  · rintro ⟨a,b,c,ha,hb,hc,ht,hl,hv⟩
    refine ⟨a,b,c,ha,hb,hc,ht,hl,?_⟩
    apply (change3 m y.1).injective
    rw [change_smul,change_orbit m x.1 y.1 a b ha hb ht hl]
    exact hv

def projectiveHomeo (m : ℕ) : ProjectiveModel m ≃ₜ ProductModel :=
  Homeomorph.Quot.congr (frameHomeo m) (orbit_iff m)

lemma split_law : SplitLaw := by
  rintro ⟨⟨u,v⟩,hu⟩ q z l h
  change conj u * u + conj v * v = 1 at hu
  dsimp only
  constructor
  · intro he
    refine ⟨conj u*h-conj v*l,⟨?_,?_⟩,?_⟩
    · linear_combination conj u * he - l * hu
    · linear_combination conj v * he - h * hu
    · rintro r ⟨hl,hh⟩
      linear_combination conj v * hl - conj u * hh - r * hu
  · rintro ⟨r,⟨hl,hh⟩,_⟩
    linear_combination u * hl + v * hh + (q*z) * hu

lemma col_det {u v x y a b : ℂ} (ha : a ≠ 0)
    (e : (u*a,v*a) = (x*b,y*b)) : u*y = v*x := by
  apply mul_right_cancel₀ ha
  linear_combination y * congrArg Prod.fst e - x * congrArg Prod.snd e

lemma recovery : Recovery := by
  intro p p' l h w l' h' w' he hn
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  rcases hn with hl | hh | hw
  · exact col_det (b := l') hl (congrArg Prod.fst he₁)
  · exact col_det (b := h') hh (congrArg Prod.snd he₁)
  rcases pair_ne p with hu | hv
  · apply col_det (b := p'.val.1^3*w') (mul_ne_zero (pow_ne_zero 3 hu) hw)
    convert congrArg Prod.fst he₂ using 1 <;> apply Prod.ext <;> dsimp [block] <;> ring
  · apply col_det (b := p'.val.2^3*w') (mul_ne_zero (pow_ne_zero 3 hv) hw)
    convert congrArg Prod.snd he₂ using 1 <;> apply Prod.ext <;> dsimp [block] <;> ring

def differences (n : ℕ) : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun f i := f i.succ - f 0
  map_add' f g := by ext i; simp; ring
  map_smul' c f := by ext i; simp [mul_sub]

lemma range_degrees (n : ℕ) :
    (restrictCurves n).range = (differences n).ker := by
  ext f
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  constructor
  · rintro ⟨v,rfl⟩
    funext i
    exact sub_self _
  · intro hf
    refine ⟨(0,f 0,0),?_⟩
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      change f 0 = f j.succ
      exact (sub_eq_zero.mp (show f j.succ - f 0 = 0 from congrFun hf j)).symm

lemma projective_rank (n : ℕ) : Module.finrank ℂ (ProjectiveThird n) = n := by
  have he : Function.Surjective (differences n) := by
    intro f
    refine ⟨Fin.cons 0 f,?_⟩
    funext j
    change Fin.cons (α := fun _ => ℂ) 0 f j.succ - Fin.cons (α := fun _ => ℂ) 0 f 0 = f j
    rw [Fin.cons_succ,Fin.cons_zero,sub_zero]
  unfold ProjectiveThird
  rw [range_degrees,((differences n).quotKerEquivOfSurjective he).finrank_eq,
    Module.finrank_pi,Fintype.card_fin]

lemma laurent_cover {R : Type} [CommRing R] [Algebra ℂ R]
    {w v : R} (h : w*v = 1) (A B : Subalgebra ℂ R) (hw : w ∈ A) (hv : v ∈ B)
    (S : Set R) (hs : ∀ u ∈ S, u = w ∨ u = v ∨ (u ∈ A ∧ u ∈ B)) :
    (Algebra.adjoin ℂ S).toSubmodule ≤ A.toSubmodule ⊔ B.toSubmodule := by
  rw [Algebra.adjoin_eq_span,Submodule.span_le]
  intro u hu
  change u ∈ Submonoid.closure S at hu
  have hmon : ∃ (c : R) (i j : ℕ), c ∈ A ∧ c ∈ B ∧ u = c*w^i*v^j := by
    induction hu using Submonoid.closure_induction with
    | mem x hx =>
      rcases hs x hx with rfl | rfl | ⟨ha,hb⟩
      · exact ⟨1,1,0,A.one_mem,B.one_mem,by simp⟩
      · exact ⟨1,0,1,A.one_mem,B.one_mem,by simp⟩
      · exact ⟨x,0,0,ha,hb,by simp⟩
    | one => exact ⟨1,0,0,A.one_mem,B.one_mem,by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,i,j,ha,ha',rfl⟩ := hx
      obtain ⟨b,k,l,hb,hb',rfl⟩ := hy
      exact ⟨a*b,i+k,j+l,A.mul_mem ha hb,B.mul_mem ha' hb',by rw [pow_add,pow_add]; ring⟩
  obtain ⟨c,i,j,ha,hb,rfl⟩ := hmon
  change c*w^i*v^j ∈ A.toSubmodule ⊔ B.toSubmodule
  rcases le_total j i with hji|hij
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hji
    have he : c*w^(j+k)*v^j = c*w^k := calc
      _ = c*w^k*(w*v)^j := by rw [pow_add,mul_pow];ring
      _ = c*w^k := by rw [h,one_pow,mul_one]
    rw [he]
    exact Submodule.mem_sup_left (A.mul_mem ha (A.pow_mem hw k))
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
    have he : c*w^i*v^(i+k) = c*v^k := calc
      _ = c*v^k*(w*v)^i := by rw [pow_add,mul_pow];ring
      _ = c*v^k := by rw [h,one_pow,mul_one]
    rw [he]
    exact Submodule.mem_sup_right (B.mul_mem hb (B.pow_mem hv k))

lemma cech_law : CechLaw := by
  intro R _ _ t q w v b c r s he hc hs f hf
  let A := Algebra.adjoin ℂ ({t,q,w,b,r} : Set R)
  let B := Algebra.adjoin ℂ ({t,q,v,c,s} : Set R)
  have hw : w ∈ A := Algebra.subset_adjoin (by simp)
  have hv : v ∈ B := Algebra.subset_adjoin (by simp)
  have hb : b ∈ B := by
    have hq : q ∈ B := Algebra.subset_adjoin (by simp)
    have hc' : c ∈ B := Algebra.subset_adjoin (by simp)
    have h' : v*c = q-w*b := by rw [hc,← mul_assoc,mul_comm v w,he,one_mul]
    have h'' : v*(q-v*c) = b := by rw [h',sub_sub_cancel,← mul_assoc,mul_comm v w,he,one_mul]
    exact h'' ▸ B.mul_mem hv (B.sub_mem hq (B.mul_mem hv hc'))
  have hr : r ∈ B := by
    have hs' : s ∈ B := Algebra.subset_adjoin (by simp)
    have h' : v^4*s = r := by rw [hs,← mul_assoc,← mul_pow,mul_comm v w,he,one_pow,one_mul]
    exact h' ▸ B.mul_mem (B.pow_mem hv 4) hs'
  have hl := laurent_cover he A B hw hv {t,q,w,v,b,r} (by
    intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inr ⟨Algebra.subset_adjoin (by simp),Algebra.subset_adjoin (by simp)⟩)
    · exact Or.inr (Or.inr ⟨Algebra.subset_adjoin (by simp),Algebra.subset_adjoin (by simp)⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨Algebra.subset_adjoin (by simp),hb⟩)
    · exact Or.inr (Or.inr ⟨Algebra.subset_adjoin (by simp),hr⟩))
  obtain ⟨g,hg,d,hd,heq⟩ := Submodule.mem_sup.mp (hl hf)
  exact ⟨g,hg,-d,B.neg_mem hd,by rw [sub_neg_eq_add,heq]⟩

lemma determinant_scale (c : ℂ) (A : Mat) : detM (c • A) = c^2 * detM A := by
  simp [detM]
  ring

lemma poly_factor (n : ℕ) (i : Fin (n+1)) (t : ℂ) :
    poly n t = (t - (i.val : ℂ)) * cofactor n i t :=
  (Finset.mul_prod_erase _ (fun j : Fin (n+1) => t - (j.val : ℂ)) (Finset.mem_univ i)).symm

lemma node_law (n : ℕ) : NodeLaw n := by
  refine ⟨roots n,?_⟩
  intro i
  refine ⟨?_,?_,?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    exact fun h => (Finset.mem_erase.mp hj).1 (Fin.ext (Nat.cast_injective (Eq.symm h)))
  · intro x hx
    have ht : (i.val : ℂ) + trM (toNode n i x.val) = x.val.1 := by
      rw [toNode,trace_scale,x.property.1,poly_factor n i,mul_comm (_ - _),inv_mul_cancel_left₀ hx]
      ring
    refine ⟨by rw [toNode,determinant_scale,x.property.2,mul_zero],?_⟩
    rw [fromNode,ht,toNode,smul_smul,mul_inv_cancel₀ hx,one_smul]
  · intro A hA h
    simp only [fromNode,toNode,trace_scale,determinant_scale,hA,mul_zero,smul_smul,
      inv_mul_cancel₀ h,one_smul,and_true]
    rw [poly_factor n i]
    ring

theorem counterexamples :
    ChartLaw ∧ CechLaw ∧
    (∀ n : ℕ, NodeLaw n ∧ IsProperMap (πMap n) ∧ Function.Surjective (πMap n) ∧
      (∀ y z : Y n, πMap n y = πMap n z → (πMap n y).val.2 ≠ 0 → y = z) ∧
      Nonempty (Y n ≃ₜ Common) ∧ Retracts (core n) ∧ Third (core n) n) ∧
    SplitLaw ∧ Recovery ∧
    (∀ m : ℕ, Nonempty (ProjectiveModel (m+1) ≃ₜ ProductModel) ∧
      Module.finrank ℂ (ProjectiveThird (3*(m+1)-1)) = 3*(m+1)-1) ∧
    (∀ B : (T : Type) → [TopologicalSpace T] → ℕ, TopInv B →
      (∃ n : ℕ, B (Y n) < n ∧ Third (core n) n) ∧
      ∃ m : ℕ, B (ProjectiveModel (m+1)) <
        Module.finrank ℂ (ProjectiveThird (3*(m+1)-1))) := by
  refine ⟨chart_law,cech_law,fun n => ⟨node_law n,proper_projection n,onto_projection n,
    projection_unique n,⟨sameResolution n⟩,retract n,compute_third n⟩,
    split_law,recovery,fun m => ⟨⟨projectiveHomeo _⟩,projective_rank _⟩,?_⟩
  intro B h
  constructor
  · refine ⟨B Common + 1,?_,compute_third _⟩
    rw [h _ Common ⟨sameResolution _⟩]
    exact Nat.lt_succ_self _
  · refine ⟨B ProductModel,?_⟩
    rw [h _ ProductModel ⟨projectiveHomeo _⟩,projective_rank]
    omega

end
end OMA.S_mo_503669

open OMA.S_mo_503669

theorem OMA.solution : type_of% @OMA.S_mo_503669.main := by
  exact counterexamples
