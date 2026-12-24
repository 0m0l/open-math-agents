import FormalConjectures.GreensOpenProblems.«41»

/-!
# Computing the minimum for Green's pyjama problem

For each copy count n there is a *terminating two-sided test*, even
at an exact critical width. For rational ε this uses just integer and
rational arithmetic. For arbitrary real ε allow comparisons q ≤ ε
for rational q. There is no need for an oracle for the angles, for
lattice relations among arbitrary real vectors, or for the solvability
of systems over the reals. The tests are extremely costly and no new
growth bound in ε is claimed.

Here is the formula, implemented by Stripe.output below. At stage m
use fractions with numerator of absolute value ≤ m and denominator
between 1 and m, together with 0. Try j = 0,...,m.

* A yes certificate for j+1 is a collection B of integer rows with
  entries in [−m,m]. Test that there are unit vectors satisfying
  these linear relations. Compute the rational number threshold B by
  eliminating variables from linear programs
    Bx = k,    s ≤ xᵢ ≤ 1−s,    s ≤ 1,
  maximizing s, taking the maximum with zero and over all integer
  k bounded in each component by the ℓ¹ norm of that row. Require
  threshold B ≤ ε.
* A no certificate for j > 0 is a fraction ε < q ≤ 1 for which the
  simultaneous test on all pairs of fractions fails. That test fits
  j unit vectors to the finite sample with projection errors at most
  q modulo one. For j = 0 the no certificate is automatic.
* Both feasibility tests are explicit determinant and grid formulas.
  Score j+1 if both certificates pass. Return the first nonzero stage
  score, expressed as a series with at most one nonzero term.

For completeness in the yes direction use Fourier separation of the
orbit closure in a torus and finite generation of its integral
annihilator. Every fixed frame has a sharp rational threshold. So
does the best frame of each nonzero size, by compactness. In the no
direction compactness gives finite rational samples even at a slightly
enlarged width. See frame_threshold, rational_cut, finite_obstruction,
terminates and detected.

The identity proved here includes the original empty-set convention
and does not rely on a formalization of the existence theorem. As
soon as any finite cover exists the series detects the answer in
finite time. For ε > 0 existence follows separately from Manners
(2015), also formalized in this repository under
Green41.minCopies_set_nonempty.

The generic integer polynomial feasibility argument in RealSieve is
adapted from our submissions #261032 and #260963 in this repository.
-/

/- Elementary Fourier separation of closed subgroups of a torus. -/

noncomputable section
namespace Stripe
open UnitAddTorus MeasureTheory Set
abbrev Tor (n : ℕ) := UnitAddTorus (Fin n)
abbrev Row (n : ℕ) := Fin n → ℤ
variable {n : ℕ}

lemma char_add (r : Row n) (x y : Tor n) :
    mFourier r (x+y) = mFourier r x * mFourier r y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,smul_add,
    AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

def mean (H : AddSubgroup (Tor n)) [CompactSpace H] (t : Tor n) : C(Tor n,ℂ) →L[ℂ] ℂ := by
  let μ : Measure H := Measure.addHaar
  have hi (f : C(Tor n,ℂ)) : Integrable (fun x : H => f (t+x.val)) μ :=
    (f.continuous.comp (continuous_const.add continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let f : C(Tor n,ℂ) →ₗ[ℂ] ℂ := {
    toFun g := ∫ x : H, g (t+x.val) ∂μ
    map_add' g k := by simp only [ContinuousMap.add_apply,integral_add (hi g) (hi k)]
    map_smul' c g := by simp only [ContinuousMap.smul_apply,integral_smul,RingHom.id_apply] }
  refine f.mkContinuous (μ.real univ) (fun g => ?_)
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
    (fun x : H => g.norm_coe_le_norm (t+x.val)))

lemma mean_eq (H : AddSubgroup (Tor n)) [CompactSpace H] (t : Tor n) (f : C(Tor n,ℂ)) :
    mean H t f = ∫ x : H, f (t+x.val) ∂Measure.addHaar := rfl

lemma mean_char (H : AddSubgroup (Tor n)) [CompactSpace H] (t : Tor n) (r : Row n)
    (ht : (∀ x ∈ H, mFourier r x = 1) → mFourier r t = 1) :
    mean H t (mFourier r) = mean H 0 (mFourier r) := by
  rw [mean_eq,mean_eq]
  simp only [zero_add,char_add,integral_const_mul]
  let μ : Measure H := Measure.addHaar
  let a := ∫ x : H, mFourier r x.val ∂μ
  change mFourier r t * a = a
  by_cases ha : a = 0
  · simp [ha]
  have h1 : mFourier r t = 1 := by
    apply ht
    intro x hx
    have h := integral_add_left_eq_self (μ:=μ) (fun z : H => mFourier r z.val) (⟨x,hx⟩ : H)
    simp only [AddSubgroup.coe_add,char_add,integral_const_mul] at h
    exact mul_right_cancel₀ ha (show mFourier r x * a = 1*a from h.trans (one_mul a).symm)
  rw [h1,one_mul]

lemma separation (H : AddSubgroup (Tor n)) (hH : IsClosed (H:Set (Tor n))) (t : Tor n)
    (ht : ∀ r : Row n, (∀ x ∈ H, mFourier r x = 1) → mFourier r t = 1) :
    t ∈ H := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have he : mean H t = mean H 0 := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_mFourier_closure_eq_top) ?_
    rintro _ ⟨r,rfl⟩
    exact mean_char H t r (ht r)
  by_contra h
  let K := (fun x => t+x) '' (H : Set (Tor n))
  have hK : IsClosed K := (hH.isCompact.image (continuous_const.add continuous_id)).isClosed
  have hd : Disjoint (H : Set (Tor n)) K := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hx ⟨z,hz,rfl⟩
    exact h (by simpa using H.sub_mem hx hz)
  obtain ⟨f,hf0,hf1,_⟩ := exists_continuous_zero_one_of_isClosed hH hK hd
  let g : C(Tor n,ℂ) := ⟨fun x => f x, by fun_prop⟩
  have hg0 (x : H) : g x.val = 0 := by
    change (f x.val:ℂ) = 0
    rw [hf0 x.prop]; simp
  have hg1 (x : H) : g (t+x.val) = 1 := by
    change (f (t+x.val):ℂ) = 1
    rw [hf1 (show t+x.val ∈ K from ⟨_,x.prop,rfl⟩)]; simp
  have hh := DFunLike.congr_fun he g
  rw [mean_eq,mean_eq] at hh
  simp only [zero_add,hg0,hg1,integral_zero,integral_const] at hh
  have hp := isOpen_univ.measure_pos (Measure.addHaar : Measure H) Set.univ_nonempty
  exact (smul_ne_zero (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne' one_ne_zero) hh

end Stripe
end

/- The compact obstruction exactly matches a finite system of linear congruences. -/

noncomputable section
namespace Stripe
open UnitAddTorus Set Finset
abbrev Frame (n : ℕ) := Fin n → ℂ
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def proj (u z : ℂ) : ℝ := u.re * z.re + u.im * z.im
def UnitFrame (A : Frame n) : Prop := ∀ i, ‖A i‖ = 1
def Covers (A : Frame n) (ε : ℝ) : Prop := ∀ z : ℂ, ∃ i, ‖(proj (A i) z : UnitAddCircle)‖ ≤ ε

def pair (x : Vec n) : Row n →+ ℝ where
  toFun r := ∑ i, (r i:ℝ)*x i
  map_zero' := by simp
  map_add' := by intros; simp [add_mul,sum_add_distrib]

def evalOn (A : Frame n) : Row n →ₗ[ℤ] (ℝ × ℝ) :=
  ((pair (fun i => (A i).re)).prod (pair (fun i => (A i).im))).toIntLinearMap

def phase (x : Vec n) : Row n →ₗ[ℤ] UnitAddCircle :=
  ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))).comp (pair x)).toIntLinearMap

def reduce (x : Vec n) : Tor n := fun i => x i

lemma phase_zero (x : Vec n) (r : Row n) : phase x r = 0 ↔ ∃ k : ℤ, pair x r = k := by
  change (pair x r : UnitAddCircle) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul,eq_comm]

lemma char_pair (r : Row n) (x : Vec n) :
    mFourier r (reduce x) = ↑(AddCircle.toCircle (phase x r)) := by
  have h (s : Finset (Fin n)) :
      (∏ i ∈ s, fourier (r i) (reduce x i)) =
      ↑(AddCircle.toCircle ((∑ i ∈ s, (r i:ℝ)*x i : ℝ):UnitAddCircle)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi,ih,AddCircle.coe_add,AddCircle.toCircle_add,Circle.coe_mul]
      congr 1
      rw [fourier_apply,← zsmul_eq_mul,AddCircle.coe_zsmul]
      rfl
  exact h univ

lemma char_one (r : Row n) (x : Vec n) : mFourier r (reduce x) = 1 ↔ phase x r = 0 := by
  rw [char_pair]
  constructor
  · intro h
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_zero]
    exact Circle.ext h
  · intro h; rw [h,AddCircle.toCircle_zero,Circle.coe_one]

def projected (A : Frame n) (z : ℂ) : Vec n := fun i => proj (A i) z

def orbit (A : Frame n) : ℂ →+ Tor n where
  toFun z := reduce (projected A z)
  map_zero' := by ext1; simp [reduce,projected,proj]
  map_add' z w := by
    ext1 i
    simp only [reduce,projected,proj,Complex.add_re,Complex.add_im,Pi.add_apply]
    rw [← AddCircle.coe_add]
    congr 1
    ring

lemma row_project (A : Frame n) (r : Row n) (z : ℂ) :
    pair (projected A z) r = (evalOn A r).1*z.re+(evalOn A r).2*z.im := by
  change ∑ i, (r i:ℝ)*((A i).re*z.re+(A i).im*z.im) =
    (∑ i, (r i:ℝ)*(A i).re)*z.re+(∑ i, (r i:ℝ)*(A i).im)*z.im
  simp [sum_mul,mul_add,sum_add_distrib,mul_assoc]

lemma zero_from_integer (x : ℝ) (hx : ∀ t : ℝ, ∃ k : ℤ, x*t = k) : x = 0 := by
  by_contra h
  obtain ⟨k,hk⟩ := hx ((1/2)/x)
  rw [mul_div_cancel₀ _ h] at hk
  have h1 : (0:ℤ) < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have h2 : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  omega

lemma trivial_relation (A : Frame n) (r : Row n)
    (h : ∀ z : ℂ, mFourier r (orbit A z) = 1) : evalOn A r = 0 := by
  have hi (z : ℂ) := (phase_zero _ _).mp ((char_one r (projected A z)).mp (h z))
  simp_rw [row_project] at hi
  apply Prod.ext
  · exact zero_from_integer _ fun t => by simpa using hi (t:ℂ)
  · exact zero_from_integer _ fun t => by simpa using hi ((t:ℂ)*Complex.I)

lemma relation_trivial {A : Frame n} {r : Row n} (h : evalOn A r = 0) (z : ℂ) :
    phase (projected A z) r = 0 := by
  rw [phase_zero]
  exact ⟨0,by rw [row_project,h];simp⟩

def Sound (A : Frame n) (B : Finset (Row n)) : Prop := ∀ r ∈ B, evalOn A r = 0
def Tight (B : Finset (Row n)) (ε : ℝ) : Prop :=
  ¬ ∃ x : Vec n, (∀ i, ε < x i ∧ x i < 1-ε) ∧ ∀ r ∈ B, phase x r = 0

lemma from_certificate {A : Frame n} {B : Finset (Row n)} {ε : ℝ} (hs : Sound A B)
    (ht : Tight B ε) : Covers A ε := by
  intro z
  by_contra! h
  apply ht
  let x := projected A z
  refine ⟨fun i => Int.fract (x i),fun i => ?_,fun r hr => ?_⟩
  · have hh : ε < ‖(x i : UnitAddCircle)‖ := h i
    rw [AddCircle.norm_eq,inv_one,one_mul,mul_one,abs_sub_round_eq_min] at hh
    exact ⟨(lt_min_iff.mp hh).1,by linarith [(lt_min_iff.mp hh).2]⟩
  · have hx : reduce (fun i => Int.fract (x i)) = reduce x := by
      funext i
      exact AddCircle.coe_fract _
    rw [← char_one,hx,char_one]
    exact relation_trivial (hs r hr) _

lemma to_certificate {A : Frame n} {ε : ℝ} (h : Covers A ε) :
    ∃ B : Finset (Row n), Sound A B ∧ Tight B ε := by
  classical
  obtain ⟨B,hB⟩ := IsNoetherian.noetherian (LinearMap.ker (evalOn A))
  refine ⟨B,fun r hr => LinearMap.mem_ker.mp (by rw [← hB]; exact Submodule.subset_span hr),?_⟩
  rintro ⟨x,hx,hxr⟩
  have hk : LinearMap.ker (evalOn A) ≤ LinearMap.ker (phase x) := by
    rw [← hB]
    exact Submodule.span_le.mpr fun r hr => LinearMap.mem_ker.mpr (hxr r hr)
  let H := (orbit A).range.topologicalClosure
  have hh : reduce x ∈ H := by
    apply separation H (orbit A).range.isClosed_topologicalClosure
    intro r hr
    rw [char_one]
    exact hk (LinearMap.mem_ker.mpr (trivial_relation A r fun z =>
      hr _ ((orbit A).range.le_topologicalClosure ⟨z,rfl⟩)))
  have hc : IsClosed (⋃ i : Fin n, {t : Tor n | ‖t i‖ ≤ ε}) :=
    isClosed_iUnion_of_finite fun i => isClosed_le (continuous_apply i).norm continuous_const
  have hs : (↑(orbit A).range : Set (Tor n)) ⊆ (⋃ i : Fin n, {t : Tor n | ‖t i‖ ≤ ε}) := by
    rintro _ ⟨z,rfl⟩
    exact Set.mem_iUnion.mpr (h z)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (closure_minimal hs hc hh)
  change ‖(x i : UnitAddCircle)‖ ≤ ε at hi
  rw [AddCircle.norm_eq,inv_one,one_mul,mul_one] at hi
  have hl := abs_le.mp hi
  rcases le_or_gt (round (x i)) 0 with h'|h'
  · have hz : ((round (x i)):ℝ) ≤ 0 := by exact_mod_cast h'
    linarith [(hx i).1]
  · have hz : (1:ℝ) ≤ round (x i) := by exact_mod_cast (show (1:ℤ) ≤ round (x i) by omega)
    linarith [(hx i).2]

end Stripe
end

/- Rational Fourier–Motzkin elimination leaving one free parameter. -/

namespace Stripe
open Finset

variable {n : ℕ}
abbrev Inequality (n : ℕ) := (Fin n → ℚ) × ℚ × ℚ

def dropHead (a : Inequality (n+1)) : Inequality n := (fun i => a.1 i.succ, a.2)

def cancel (a b : Inequality (n+1)) : Inequality n :=
  (-(b.1 0)) • dropHead a + (a.1 0) • dropHead b

def eliminate (S : Finset (Inequality (n+1))) : Finset (Inequality n) :=
  ((S.filter fun a => a.1 0 = 0).image dropHead) ∪
    (((S.filter fun a => 0 < a.1 0) ×ˢ (S.filter fun b => b.1 0 < 0)).image fun p =>
      cancel p.1 p.2)

def project : (n : ℕ) → Finset (Inequality n) → Finset (Inequality 0)
  | 0, S => S
  | n+1, S => project n (eliminate S)

noncomputable section
def slack (a : Inequality n) (x : Vec n) (s : ℝ) : ℝ :=
  (a.2.1:ℝ) + a.2.2*s - ∑ i, (a.1 i:ℝ) * x i
def feasible (S : Finset (Inequality n)) (x : Vec n) (s : ℝ) : Prop :=
  ∀ a ∈ S, 0 ≤ slack a x s

lemma slack_add (a b : Inequality n) (x : Vec n) (s : ℝ) :
    slack (a+b) x s = slack a x s + slack b x s := by
  simp [slack,add_mul,sum_add_distrib]
  ring

lemma slack_smul (a : Inequality n) (x : Vec n) (s : ℝ) (t : ℚ) :
    slack (t • a) x s = (t:ℝ) * slack a x s := by
  simp [slack,smul_eq_mul,mul_assoc,mul_sum,mul_add,mul_sub]

lemma slack_cancel (a b : Inequality (n+1)) (x : Vec n) (s : ℝ) :
    slack (cancel a b) x s =
      (a.1 0:ℝ)*slack (dropHead b) x s - (b.1 0:ℝ)*slack (dropHead a) x s := by
  rw [cancel,slack_add,slack_smul,slack_smul,Rat.cast_neg]
  ring

lemma head_iff (a : Inequality (n+1)) (x : Vec n) (s t : ℝ) :
    0 ≤ slack a (Fin.cons t x) s ↔ (a.1 0:ℝ)*t ≤ slack (dropHead a) x s := by
  unfold slack
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,dropHead]
  constructor <;> intro h <;> linarith

lemma one_variable {ι : Type} (S : Finset ι) (a b : ι → ℝ)
    (h0 : ∀ i ∈ S, a i = 0 → 0 ≤ b i)
    (hp : ∀ i ∈ S, ∀ j ∈ S, 0 < a i → a j < 0 → a j*b i ≤ a i*b j) :
    ∃ t : ℝ, ∀ i ∈ S, a i*t ≤ b i := by
  classical
  by_cases hu : (S.filter fun i => 0 < a i).Nonempty
  · obtain ⟨j,hj,hj'⟩ := exists_min_image _ (fun i => b i/a i) hu
    obtain ⟨hj,hjp⟩ := mem_filter.mp hj
    refine ⟨b j/a j,fun i hi => ?_⟩
    rcases lt_trichotomy (a i) 0 with h|h|h
    · rw [← mul_div_assoc,div_le_iff₀ hjp,mul_comm (b i)]
      exact hp j hj i hi hjp h
    · rw [h,zero_mul]; exact h0 i hi h
    · rw [mul_comm,← le_div_iff₀ h]
      exact hj' i (mem_filter.mpr ⟨hi,h⟩)
  by_cases hl : (S.filter fun i => a i < 0).Nonempty
  · obtain ⟨j,_,hj⟩ := exists_max_image _ (fun i => b i/a i) hl
    refine ⟨b j/a j,fun i hi => ?_⟩
    rcases lt_trichotomy (a i) 0 with h|h|h
    · rw [mul_comm,← div_le_iff_of_neg h]
      exact hj i (mem_filter.mpr ⟨hi,h⟩)
    · rw [h,zero_mul]; exact h0 i hi h
    · exact (hu ⟨i,mem_filter.mpr ⟨hi,h⟩⟩).elim
  refine ⟨0,fun i hi => ?_⟩
  rw [mul_zero]
  exact h0 i hi (le_antisymm (not_lt.mp fun h => hu ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)
    (not_lt.mp fun h => hl ⟨i,mem_filter.mpr ⟨hi,h⟩⟩))

lemma elim_iff (S : Finset (Inequality (n+1))) (x : Vec n) (s : ℝ) :
    feasible (eliminate S) x s ↔ ∃ t, feasible S (Fin.cons t x) s := by
  constructor
  · intro h
    have hh := one_variable S (fun a => (a.1 0:ℝ)) (fun a => slack (dropHead a) x s)
    obtain ⟨t,ht⟩ := hh (by
      intro a ha he
      exact h _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr
        ⟨ha,by exact_mod_cast he⟩)))) (by
      intro a ha b hb hp hn
      have h' := h (cancel a b) (mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr
        ⟨mem_filter.mpr ⟨ha,by exact_mod_cast hp⟩,mem_filter.mpr ⟨hb,by exact_mod_cast hn⟩⟩,rfl⟩))
      rw [slack_cancel,sub_nonneg] at h'; exact h')
    exact ⟨t,fun a ha => (head_iff _ _ _ _).mpr (ht a ha)⟩
  · rintro ⟨t,ht⟩ a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨hb,h0⟩ := mem_filter.mp hb
      simpa [h0] using (head_iff _ _ _ _).mp (ht b hb)
    · obtain ⟨⟨b,c⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨hb,hc⟩ := mem_product.mp hp
      obtain ⟨hb,hbp⟩ := mem_filter.mp hb
      obtain ⟨hc,hcn⟩ := mem_filter.mp hc
      have h1 := (head_iff _ _ _ _).mp (ht b hb)
      have h2 := (head_iff _ _ _ _).mp (ht c hc)
      have h3 := mul_le_mul_of_nonneg_left h2 (by exact_mod_cast hbp.le : 0 ≤ (b.1 0:ℝ))
      have h4 := mul_le_mul_of_nonpos_left h1 (by exact_mod_cast hcn.le : (c.1 0:ℝ) ≤ 0)
      rw [slack_cancel]
      linarith

lemma project_iff (S : Finset (Inequality n)) (s : ℝ) :
    feasible (project n S) 0 s ↔ ∃ x, feasible S x s := by
  induction n with
  | zero =>
    exact ⟨fun h => ⟨0,h⟩,fun ⟨x,h⟩ => by rw [Subsingleton.elim x 0] at h;exact h⟩
  | succ n ih =>
    rw [project,ih]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨t,ht⟩ := (elim_iff _ _ _).mp h
      exact ⟨_,ht⟩
    · rintro ⟨x,h⟩
      refine ⟨Fin.tail x,(elim_iff _ _ _).mpr ⟨x 0,?_⟩⟩
      simpa

end
end Stripe

/- Maximizing the free parameter with an extra bound s ≤ 1. -/

namespace Stripe
open Finset
variable {n : ℕ}

def ceilingSet (S : Finset (Inequality 0)) : Finset ℚ :=
  insert 1 ((S.filter fun a => a.2.2 < 0).image fun a => a.2.1 / (-a.2.2))

def ceilingQ (S : Finset (Inequality 0)) : ℚ :=
  (ceilingSet S).min' ⟨1,mem_insert_self _ _⟩

def topQ (S : Finset (Inequality 0)) : ℚ :=
  let b := ceilingQ S
  if ∀ a ∈ S, 0 ≤ a.2.1 + a.2.2*b then b else 0

def optimum (S : Finset (Inequality n)) := topQ (project n S)

lemma ceilingQ_le (S : Finset (Inequality 0)) : ceilingQ S ≤ 1 :=
  min'_le _ _ (mem_insert_self _ _)

lemma ceilingQ_bound {S : Finset (Inequality 0)} {a : Inequality 0}
    (ha : a ∈ S) (hneg : a.2.2 < 0) : 0 ≤ a.2.1 + a.2.2 * ceilingQ S := by
  have h : ceilingQ S ≤ a.2.1 / (-a.2.2) :=
    min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨ha,hneg⟩)))
  rw [le_div_iff₀ (by linarith)] at h
  linarith

lemma optimal_iff (S : Finset (Inequality n)) {ε : ℝ} (he : 0 ≤ ε) :
    ε < (optimum S:ℝ) ↔ ∃ s : ℝ, ε < s ∧ s ≤ 1 ∧ ∃ x, feasible S x s := by
  simp_rw [← project_iff]
  unfold optimum
  generalize project n S = U
  have hf (s : ℝ) : feasible U 0 s ↔ ∀ a ∈ U, 0 ≤ (a.2.1:ℝ) + a.2.2*s := by
    simp [feasible,slack]
  unfold topQ
  dsimp only
  constructor
  · intro h
    split_ifs at h with hh
    · exact ⟨_,h,by exact_mod_cast ceilingQ_le U,(hf _).mpr
        (fun a ha => by exact_mod_cast hh a ha)⟩
    · simp [not_lt_of_ge he] at h
  · rintro ⟨s,hs,h1,h2⟩
    rw [hf] at h2
    have hu : s ≤ (ceilingQ U:ℝ) := by
      have hmin : ceilingQ U ∈ ceilingSet U := min'_mem _ _
      rcases mem_insert.mp hmin with h|h
      · simpa [h] using h1
      obtain ⟨a,ha,hq⟩ := mem_image.mp h
      obtain ⟨ha,ha'⟩ := mem_filter.mp ha
      have hn : (a.2.2:ℝ) < 0 := by exact_mod_cast ha'
      rw [← hq,Rat.cast_div,Rat.cast_neg,le_div_iff₀ (by linarith)]
      linarith [h2 a ha]
    have hh (a) (ha : a ∈ U) : 0 ≤ a.2.1 + a.2.2 * ceilingQ U := by
      rcases lt_or_ge a.2.2 0 with h|h
      · exact ceilingQ_bound ha h
      have hp : (0:ℝ) ≤ a.2.2 := by exact_mod_cast h
      exact_mod_cast (h2 a ha).trans (add_le_add_right (mul_le_mul_of_nonneg_left hu hp) _)
    rw [if_pos hh]
    exact hs.trans_le hu

def height (r : Row n) : ℤ := ∑ i, |r i|
abbrev RHS (B : Finset (Row n)) := (r : ↥B) → ↥(Icc (-(height r.val)) (height r.val))

def low (i : Fin n) : Inequality n := (Pi.single i (-1),0,-1)
def high (i : Fin n) : Inequality n := (Pi.single i 1,1,-1)
def row (r : Row n) (k : ℤ) : Inequality n := (fun i => r i,k,0)
def system (B : Finset (Row n)) (k : RHS B) : Finset (Inequality n) :=
  (univ.image low ∪ univ.image high) ∪ (univ.biUnion fun r : ↥B =>
    {row r.val (k r).val,-row r.val (k r).val})

lemma low_ok (i : Fin n) (x : Vec n) (s : ℝ) : 0 ≤ slack (low i) x s ↔ s ≤ x i := by
  simp [slack,low,Pi.single_apply,apply_ite Rat.cast,ite_mul]

lemma high_ok (i : Fin n) (x : Vec n) (s : ℝ) : 0 ≤ slack (high i) x s ↔ x i ≤ 1-s := by
  simp [slack,high,Pi.single_apply,apply_ite Rat.cast,ite_mul]
  constructor <;> intro <;> linarith

lemma row_ok (r : Row n) (k : ℤ) (x : Vec n) (s : ℝ) :
    (0 ≤ slack (row r k) x s ∧ 0 ≤ slack (-row r k) x s) ↔ pair x r = k := by
  simp [slack,row,pair,sum_neg_distrib]
  constructor
  · intro; linarith
  · intro; constructor <;> linarith

lemma system_iff (B : Finset (Row n)) (k : RHS B) (x : Vec n) (s : ℝ) :
    feasible (system B k) x s ↔ (∀ i, s ≤ x i ∧ x i ≤ 1-s) ∧
      ∀ r : ↥B, pair x r.val = (k r).val := by
  simp only [system,feasible,forall_mem_union,forall_mem_image,mem_univ,true_implies,
    high_ok,low_ok,forall_and]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h r
    apply (row_ok (r:Row n) (k r).val x s).mp
    exact ⟨h _ (mem_biUnion.mpr ⟨r,mem_univ _,mem_insert_self _ _⟩),
      h _ (mem_biUnion.mpr ⟨r,mem_univ _,mem_insert_of_mem (mem_singleton_self _)⟩)⟩
  · intro h a ha
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp ha
    have hh := (row_ok r.val (k r).val x s).mpr (h r)
    rcases mem_insert.mp hr with rfl|h'
    · exact hh.1
    · rw [mem_singleton.mp h']; exact hh.2

end Stripe

/- A finite rational threshold for every nonempty family of normals. -/

namespace Stripe
open Finset
variable {n : ℕ}

def outcomes (B : Finset (Row n)) : Finset ℚ :=
  insert 0 (univ.image fun k : RHS B => optimum (system B k))

def threshold (B : Finset (Row n)) : ℚ :=
  (outcomes B).max' ⟨0,mem_insert_self _ _⟩

lemma threshold_nonneg (B : Finset (Row n)) : 0 ≤ threshold B :=
  le_max' _ _ (mem_insert_self _ _)

lemma threshold_le (B : Finset (Row n)) {ε : ℝ} (he : 0 ≤ ε) :
    (threshold B:ℝ) ≤ ε ↔ ∀ k : RHS B, (optimum (system B k):ℝ) ≤ ε := by
  constructor
  · intro h k
    have hh : optimum (system B k) ≤ threshold B :=
      le_max' (outcomes B) _ (mem_insert_of_mem (mem_image_of_mem (fun j => optimum (system B j)) (mem_univ k)))
    exact (Rat.cast_le.mpr hh).trans h
  intro h
  have hh : threshold B ∈ outcomes B := max'_mem (outcomes B) _
  rcases mem_insert.mp hh with hx|hx
  · simpa [hx]
  obtain ⟨k,_,hk⟩ := mem_image.mp hx
  rw [← hk];exact h k

lemma rhs_bound {x : Vec n} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {r : Row n} {k : ℤ} (he : pair x r = k) : k ∈ Icc (-(height r)) (height r) := by
  rw [mem_Icc,← abs_le]
  suffices h : |(k:ℝ)| ≤ (height r:ℝ) by exact_mod_cast h
  rw [← he,height,Int.cast_sum]
  change |∑ i, (r i:ℝ)*x i| ≤ ∑ i, ((|r i|:ℤ):ℝ)
  refine (Finset.abs_sum_le_sum_abs (fun i => (r i:ℝ)*x i) univ).trans ?_
  apply sum_le_sum; intro i _
  rw [abs_mul,abs_of_nonneg (hx i).1,Int.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx i).2

lemma tight_iff (hn : 0 < n) (B : Finset (Row n)) {ε : ℝ} (he : 0 ≤ ε) :
    Tight B ε ↔ (threshold B:ℝ) ≤ ε := by
  rw [threshold_le B he]
  constructor
  · intro ht k
    by_contra! h
    obtain ⟨s,hs,_,x,hx⟩ := (optimal_iff _ he).mp h
    obtain ⟨h1,h2⟩ := (system_iff _ _ _ _).mp hx
    exact ht ⟨x,fun i => ⟨hs.trans_le (h1 i).1,by linarith [(h1 i).2]⟩,
      fun r hr => (phase_zero _ _).mpr ⟨_,h2 ⟨r,hr⟩⟩⟩
  · rintro h ⟨x,hx,hb⟩
    have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
    obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => min (x i) (1-x i)) hu
    let s := min (x j) (1-x j)
    have hs : ε < s := lt_min (hx j).1 (by linarith [(hx j).2])
    have hx' : ∀ i, 0 ≤ x i ∧ x i ≤ 1 :=
      fun i => ⟨he.trans (hx i).1.le,by linarith [(hx i).2]⟩
    have hk (r : ↥B) : ∃ k : ↥(Icc (-(height r.val)) (height r.val)), pair x r.val = k.val := by
      obtain ⟨k,hk⟩ := (phase_zero _ _).mp (hb _ r.prop)
      exact ⟨⟨k,rhs_bound hx' hk⟩,hk⟩
    choose k hke using hk
    refine (not_lt_of_ge (h k)) ((optimal_iff _ he).mpr
      ⟨s,hs,(min_le_left _ _).trans (hx' j).2,x,(system_iff _ _ _ _).mpr ⟨?_,hke⟩⟩)
    intro i
    obtain ⟨h1,h2⟩ := le_min_iff.mp (hj i (mem_univ _))
    exact ⟨h1,by unfold s;linarith⟩

theorem frame_threshold (hn : 0 < n) (A : Frame n) :
    ∃ B : Finset (Row n), Sound A B ∧ ∀ ε : ℝ, 0 ≤ ε →
      (Covers A ε ↔ (threshold B:ℝ) ≤ ε) := by
  classical
  obtain ⟨B,hB⟩ := IsNoetherian.noetherian (LinearMap.ker (evalOn A))
  have hs : Sound A B := fun r hr => LinearMap.mem_ker.mp
    (by rw [← hB]; exact Submodule.subset_span hr)
  refine ⟨B,hs,fun ε he => ?_⟩
  rw [← tight_iff hn B he]
  refine ⟨fun h => ?_,from_certificate hs⟩
  obtain ⟨D,hD,ht⟩ := to_certificate h
  rintro ⟨x,hx,hxr⟩
  have hk : LinearMap.ker (evalOn A) ≤ LinearMap.ker (phase x) := by
    rw [← hB]
    exact Submodule.span_le.mpr fun r hr => LinearMap.mem_ker.mpr (hxr r hr)
  exact ht ⟨x,hx,fun r hr => hk (LinearMap.mem_ker.mpr (hD r hr))⟩

end Stripe

/- Integer eliminants and finite arithmetic zero testing. -/

noncomputable section
namespace RealSieve
open Polynomial Finset Filter Topology

def height (P : ℤ[X]) : ℕ := ∑ i ∈ P.support, (P.coeff i).natAbs

def strip {R : Type} [CommRing R] (P : R[X]) (f : R →+* ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ P.support, f (P.coeff i) * x ^ (i - P.natTrailingDegree)

lemma strip_zero {R : Type} [CommRing R] {P : R[X]} (hP : P ≠ 0) (f : R →+* ℝ) :
    strip P f 0 = f P.trailingCoeff := by
  unfold strip
  rw [sum_eq_single_of_mem P.natTrailingDegree (natTrailingDegree_mem_support_of_nonzero hP)]
  · simp [trailingCoeff]
  · intro i hi hne
    have h := natTrailingDegree_le_of_mem_supp i hi
    rw [zero_pow (by omega : i - P.natTrailingDegree ≠ 0), mul_zero]

lemma strip_root {R : Type} [CommRing R] {P : R[X]} {f : R →+* ℝ} {x : ℝ}
    (hx : x ≠ 0) (he : P.eval₂ f x = 0) : strip P f x = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero P.natTrailingDegree hx)
  rw [mul_zero, ← he, eval₂_eq_sum, sum_def, strip, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (natTrailingDegree_le_of_mem_supp i hi)]

lemma natAbs_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  simp

lemma height_bound {P : ℤ[X]} (hP : P ≠ 0) {x : ℝ}
    (hx : 0 < x) (hu : x ≤ 1) (he : P.eval₂ (Int.castRingHom ℝ) x = 0) :
    1 ≤ (height P : ℝ) * x := by
  let t := P.natTrailingDegree
  let f (i : ℕ) := (P.coeff i : ℝ) * x ^ (i - t)
  have ht : t ∈ P.support := natTrailingDegree_mem_support_of_nonzero hP
  have hsum : ∑ i ∈ P.support, f i = 0 := strip_root hx.ne' he
  have hmain : 1 ≤ |f t| := by
    simp only [f, Nat.sub_self, pow_zero, mul_one]
    exact_mod_cast Int.one_le_abs (mem_support_iff.mp ht)
  have htail : ∑ i ∈ P.support.erase t, f i = -f t :=
    eq_neg_of_add_eq_zero_left (by rw [sum_erase_add _ _ ht, hsum])
  calc
    1 ≤ |f t| := hmain
    _ = |∑ i ∈ P.support.erase t, f i| := by rw [htail, abs_neg]
    _ ≤ ∑ i ∈ P.support.erase t, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P.support.erase t, ((P.coeff i).natAbs : ℝ) * x := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      have h : t ≤ i := natTrailingDegree_le_of_mem_supp _ hi
      rw [natAbs_real, show |f i| = _ from abs_mul _ _, abs_of_nonneg (by positivity : 0 ≤ x^(i-t))]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using pow_le_pow_of_le_one hx.le hu (show 1 ≤ i-t by omega)
    _ ≤ ∑ i ∈ P.support, ((P.coeff i).natAbs : ℝ) * x :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)
    _ = _ := by rw [← sum_mul, height, Nat.cast_sum]

def specialize (x : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x

def evaluate (t x : ℝ) : ℤ[X][X] →+* ℝ := eval₂RingHom (specialize x) t

lemma continuous_specialize (P : ℤ[X]) : Continuous fun x => specialize x P := by
  change Continuous fun x => P.eval₂ (Int.castRingHom ℝ) x
  simp only [eval₂_eq_sum, sum_def]
  fun_prop

lemma limiting_root {α : Type} {l : Filter α} [l.NeBot] {P : ℤ[X][X]} (hP : P ≠ 0)
    {y t : α → ℝ} {x : ℝ} (hy : Tendsto y l (𝓝 x)) (ht : Tendsto t l (𝓝 0))
    (h : ∀ᶠ a in l, t a ≠ 0 ∧ evaluate (t a) (y a) P = 0) :
    specialize x P.trailingCoeff = 0 := by
  have hc : Tendsto (fun a => strip P (specialize (y a)) (t a)) l
      (𝓝 (strip P (specialize x) 0)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((continuous_specialize (P.coeff i)).continuousAt.tendsto.comp hy).mul (ht.pow _)
  rw [strip_zero hP] at hc
  apply tendsto_nhds_unique hc
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with a ha
  exact (strip_root ha.1 (f := specialize (y a)) (P := P) ha.2).symm

end RealSieve
end

/- A square Macaulay matrix for the perturbed gradient equations. -/

noncomputable section
namespace RealSieve
open MvPolynomial Finset Matrix

variable {σ : Type} [Fintype σ] [LinearOrder σ]
abbrev Poly (σ : Type) := MvPolynomial σ ℤ

def power (P : Poly σ) : ℕ :=
  2 * (P.totalDegree + univ.sup (fun i => (pderiv i P).totalDegree)) + 1

def bound (P : Poly σ) : ℕ := (Fintype.card σ + 1) * power P

def basis (P : Poly σ) : Finset (σ →₀ ℕ) :=
  ((Fintype.piFinset (fun _ : σ => range (bound P + 1))).image
    Finsupp.equivFunOnFinite.symm).filter fun u => (u.sum fun _ a => a) ≤ bound P

lemma in_basis (P : Poly σ) (u : σ →₀ ℕ) :
    u ∈ basis P ↔ (u.sum fun _ a => a) ≤ bound P := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  refine mem_image.mpr ⟨Finsupp.equivFunOnFinite u, Fintype.mem_piFinset.mpr ?_,
    Finsupp.equivFunOnFinite.symm_apply_apply _⟩
  intro i
  apply mem_range.mpr
  change u i < bound P + 1
  rw [Finsupp.sum_fintype _ _ (by intros; rfl)] at h
  exact Nat.lt_succ_of_le ((single_le_sum (f := u) (by intros; omega) (mem_univ i)).trans h)

def high (P : Poly σ) (u : σ →₀ ℕ) : Finset σ :=
  univ.filter fun i => power P ≤ u i

def pivot (P : Poly σ) (u : σ →₀ ℕ) : Option σ :=
  if h : (high P u).Nonempty then some ((high P u).min' h) else none

lemma pivot_some {P : Poly σ} {u : σ →₀ ℕ} {i : σ} (hi : pivot P u = some i) :
    Finsupp.single i (power P) ≤ u := by
  unfold pivot at hi
  split at hi
  · rename_i h
    cases hi
    exact Finsupp.single_le_iff.mpr (mem_filter.mp ((high P u).min'_mem h)).2
  · contradiction

lemma pivot_none {P : Poly σ} {u : σ →₀ ℕ} (hi : pivot P u = none) :
    (u.sum fun _ a => a) ≤ Fintype.card σ * power P := by
  rw [Finsupp.sum_fintype _ _ (by intros; rfl)]
  calc
    _ ≤ ∑ _i : σ, power P := by
      apply sum_le_sum
      intro i _
      by_contra! h
      have hn : (high P u).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, h.le⟩⟩
      simp [pivot, hn] at hi
    _ = _ := by simp

def observable (P : Poly σ) (b : Option σ) : Poly σ :=
  match b with
  | none => P
  | some i => X i

def row (P : Poly σ) (b : Option σ) (u : σ →₀ ℕ) : Poly σ :=
  match pivot P u with
  | none => monomial u 1 * observable P b
  | some i => -(monomial (u - Finsupp.single i (power P)) 1 * pderiv i P)

lemma row_bound (P : Poly σ) (b : Option σ) (u : σ →₀ ℕ) (hu : u ∈ basis P) :
    (row P b u).totalDegree ≤ bound P := by
  unfold row
  split
  · rename_i hi
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_monomial _ one_ne_zero, bound, add_mul, one_mul]
    apply Nat.add_le_add (pivot_none hi)
    cases b <;> simp only [observable, totalDegree_X, power] <;> omega
  · rename_i i hi
    rw [totalDegree_neg]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_monomial _ one_ne_zero]
    have hv : (pderiv i P).totalDegree ≤ power P := by
      have := le_sup (s := univ) (f := fun j => (pderiv j P).totalDegree) (mem_univ i)
      unfold power
      omega
    have h := (in_basis P u).mp hu
    rw [← tsub_add_cancel_of_le (pivot_some hi),
      Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl),
      Finsupp.sum_single_index (by rfl)] at h
    exact (Nat.add_le_add_left hv _).trans h

abbrev Index (P : Poly σ) := ↥(basis P)

def array (P : Poly σ) (b : Option σ) : Matrix (Index P) (Index P) ℤ :=
  Matrix.of fun u v => (row P b u).coeff v.val

def diagVar (P : Poly σ) (u : σ →₀ ℕ) : Polynomial (Polynomial ℤ) :=
  match pivot P u with
  | none => Polynomial.C Polynomial.X
  | some _ => Polynomial.X

def pencil (P : Poly σ) (b : Option σ) : Matrix (Index P) (Index P) (Polynomial (Polynomial ℤ)) :=
  Matrix.of fun u v =>
    (if u = v then diagVar P u else 0) - Polynomial.C (Polynomial.C (array P b u v))

def eliminant (P : Poly σ) (b : Option σ) := (pencil P b).det

lemma eliminant_ne (P : Poly σ) (b : Option σ) : eliminant P b ≠ 0 := by
  intro h
  let sub := Polynomial.evalRingHom (Polynomial.X : Polynomial ℤ)
  have he : sub.mapMatrix (pencil P b) = (array P b).charmatrix := by
    ext u v : 2
    by_cases huv : u = v
    · subst v
      simp [sub, pencil, diagVar, Matrix.charmatrix, Matrix.scalar_apply]
      split <;> simp
    · simp [sub, pencil, huv, Matrix.charmatrix, Matrix.scalar_apply]
  apply (array P b).charpoly_monic.ne_zero
  change (array P b).charmatrix.det = 0
  rw [← he, ← sub.map_det, show (pencil P b).det = 0 from h, map_zero]

def mon (x : σ → ℝ) (u : σ →₀ ℕ) : ℝ := aeval x (monomial u (1 : ℤ))

lemma array_eval (P : Poly σ) (b : Option σ) (x : σ → ℝ) (u : Index P) :
    ∑ v : Index P, (array P b u v : ℝ) * mon x v = aeval x (row P b u) := by
  unfold array
  simp only [Matrix.of_apply]
  refine (sum_finset_coe (fun v => (((row P b u).coeff v : ℤ) : ℝ) * mon x v) (basis P)).trans ?_
  have hs : (row P b u).support ⊆ basis P := fun v hv =>
    (in_basis P v).mpr ((le_totalDegree hv).trans (row_bound P b u u.property))
  rw [← sum_subset hs, aeval_def, eval₂_eq']
  · simp [mon, aeval_monomial, Finsupp.prod_pow]
  · intro v _ hv
    rw [notMem_support_iff.mp hv]
    simp

lemma critical_row (P : Poly σ) (b : Option σ) (x : σ → ℝ) (t : ℝ)
    (h : ∀ i, aeval x (pderiv i P) + t * x i ^ power P = 0) (u : σ →₀ ℕ) :
    evaluate t (aeval x (observable P b)) (diagVar P u) * mon x u = aeval x (row P b u) := by
  unfold row diagVar
  cases he : pivot P u with
  | none => simp [evaluate, specialize, mon, mul_comm]
  | some i =>
    have hm : mon x u = mon x (u - Finsupp.single i (power P)) * (x i ^ power P) := by
      unfold mon
      conv_lhs => rw [← tsub_add_cancel_of_le (pivot_some he), monomial_add_single]
      rw [map_mul, map_pow, aeval_X]
    have ht : evaluate t (aeval x (observable P b)) Polynomial.X = t := Polynomial.eval₂_X _ _
    rw [ht, hm, map_neg, map_mul, eq_neg_of_add_eq_zero_left (h i)]
    unfold mon
    ring

lemma critical_root (P : Poly σ) (b : Option σ) (x : σ → ℝ) (t : ℝ)
    (h : ∀ i, aeval x (pderiv i P) + t * x i ^ power P = 0) :
    evaluate t (aeval x (observable P b)) (eliminant P b) = 0 := by
  let f := evaluate t (aeval x (observable P b))
  change f (pencil P b).det = 0
  rw [f.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun u => mon x u, ?_, ?_⟩
  · have h0 : (0 : σ →₀ ℕ) ∈ basis P := (in_basis P 0).mpr (by simp)
    intro hz
    have := congrFun hz (⟨0, h0⟩ : Index P)
    simp [mon] at this
  · funext u
    have hc (a : ℤ) : f (Polynomial.C (Polynomial.C a)) = (a : ℝ) := by
      simp [f, evaluate, specialize]
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      pencil, Matrix.of_apply, map_sub, hc, apply_ite f, map_zero, sub_mul, ite_mul,
      zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, Pi.zero_apply]
    rw [array_eval]
    exact sub_eq_zero.mpr (critical_row P b x t h u)

end RealSieve
end

/- Perturb the objective on a compact cube, then pass to the lowest coefficient. -/

noncomputable section
namespace RealSieve
open MvPolynomial Finset Filter Topology

variable {σ : Type} [Fintype σ] [LinearOrder σ]

omit [Fintype σ] [LinearOrder σ] in
lemma poly_cont (P : Poly σ) : Continuous fun x : σ → ℝ => aeval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (continuous_apply i)

omit [Fintype σ] in
lemma poly_diff (P : Poly σ) (x : σ → ℝ) (i : σ) :
    HasDerivAt (fun u => aeval (Function.update x i u) P)
      (aeval x (pderiv i P)) (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [pderiv_C, map_zero, aeval_C]
    exact hasDerivAt_const _ _
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun u => aeval (Function.update x i u) (X j : Poly σ))
        (aeval x (pderiv i (X j : Poly σ))) (x i) := by
      by_cases he : j = i
      · subst j
        simpa using hasDerivAt_id' (x i)
      · simp only [aeval_X, Function.update_of_ne he, pderiv_X_of_ne he, map_zero]
        exact hasDerivAt_const _ _
    simpa only [map_mul, map_add, pderiv_mul, Function.update_eq_self] using hp.fun_mul hj

def penalty (P : Poly σ) : Poly σ := ∑ i : σ, X i ^ (power P + 1)

omit [LinearOrder σ] in
lemma penalty_nonneg (P : Poly σ) (x : σ → ℝ) : 0 ≤ aeval x (penalty P) := by
  simp only [penalty, map_sum, map_pow, aeval_X]
  exact sum_nonneg fun i _ => Even.pow_nonneg (by exact ⟨power P / 2 + 1, by unfold power; omega⟩) _

lemma penalty_partial (P : Poly σ) (x : σ → ℝ) (i : σ) :
    aeval x (pderiv i (penalty P)) = ((power P + 1 : ℕ) : ℝ) * x i ^ power P := by
  rw [penalty, map_sum, sum_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]

def objective (P : Poly σ) (s : ℝ) (x : σ → ℝ) : ℝ :=
  aeval x P + s * aeval x (penalty P)

def cube (σ : Type) : Set (σ → ℝ) := Set.Icc (fun _ => -2) (fun _ => 2)

omit [LinearOrder σ] in
lemma minimizer (P : Poly σ) (s : ℝ) :
    ∃ x ∈ cube σ, IsMinOn (objective P s) (cube σ) x := by
  have hn : (cube σ).Nonempty := ⟨0, (fun _ => by norm_num), (fun _ => by norm_num)⟩
  apply isCompact_Icc.exists_isMinOn hn
  exact ((poly_cont P).add (continuous_const.mul (poly_cont (penalty P)))).continuousOn

lemma stationary (P : Poly σ) {s : ℝ} {x : σ → ℝ}
    (hx : ∀ i, |x i| < 2) (hm : IsMinOn (objective P s) (cube σ) x) (i : σ) :
    aeval x (pderiv i P) + s * (power P + 1 : ℕ) * x i ^ power P = 0 := by
  have hd := (poly_diff P x i).fun_add ((poly_diff (penalty P) x i).const_mul s)
  rw [penalty_partial, ← mul_assoc] at hd
  apply IsLocalMin.hasDerivAt_eq_zero _ hd
  change ∀ᶠ u in 𝓝 (x i), objective P s (Function.update x i (x i)) ≤
    objective P s (Function.update x i u)
  rw [Function.update_eq_self]
  obtain ⟨hl, hu⟩ := abs_lt.mp (hx i)
  filter_upwards [Icc_mem_nhds hl hu] with u h
  apply isMinOn_iff.mp hm
  have hb (j : σ) : Function.update x i u j ∈ Set.Icc (-2) 2 := by
    by_cases he : j = i
    · subst j; simpa using h
    rw [Function.update_of_ne he]
    exact ⟨(abs_lt.mp (hx j)).1.le, (abs_lt.mp (hx j)).2.le⟩
  exact ⟨fun j => (hb j).1, fun j => (hb j).2⟩

def factor (P : Poly σ) : ℕ := height (eliminant P none).trailingCoeff + 2

lemma factor_ge (P : Poly σ) : 2 ≤ (factor P : ℝ) := by unfold factor; norm_cast; omega

lemma small_value (P : Poly σ)
    (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    (hi : ∀ x : σ → ℝ, aeval x P < 1 → ∀ i, |x i| < 2)
    {z : σ → ℝ} (hz : z ∈ cube σ) (hs : (factor P : ℝ) * aeval z P < 1) :
    ∃ x : σ → ℝ, aeval x P = 0 := by
  choose b hb hmin using minimizer P
  let m := aeval (b 0) P
  have hle (x) (hx : x ∈ cube σ) : m ≤ aeval x P := by
    simpa [objective, m] using isMinOn_iff.mp (hmin 0) x hx
  have h0 : 0 ≤ m := hn _
  have hl : m < 1 := by
    nlinarith [hle z hz, factor_ge P, hn z]
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun s : ℝ => m + s * aeval (b 0) (penalty P)) (𝓝[>] 0) (𝓝 m) := by
    simpa using (tendsto_const_nhds (x := m)).add (hid.mul_const (aeval (b 0) (penalty P)))
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hy : Tendsto (fun s : ℝ => aeval (b s) P) (𝓝[>] 0) (𝓝 m) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun s => hle _ (hb s)
    filter_upwards [hp] with s hs'
    exact (le_add_of_nonneg_right (mul_nonneg hs'.le (penalty_nonneg P (b s)))).trans
      (isMinOn_iff.mp (hmin s) _ (hb 0))
  have ht : Tendsto (fun s : ℝ => s * (power P + 1 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul_const ((power P + 1 : ℕ) : ℝ)
  have hr : specialize m (eliminant P none).trailingCoeff = 0 := by
    apply limiting_root (eliminant_ne P none) hy ht
    filter_upwards [hp, hy.eventually_lt_const hl] with s hs' hsmall
    exact ⟨by positivity, critical_root P none (b s) _ (stationary P (hi _ hsmall) (hmin s))⟩
  refine ⟨b 0, ?_⟩
  change m = 0
  by_contra hne
  have hh := height_bound (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (eliminant_ne P none))
    (lt_of_le_of_ne h0 (Ne.symm hne)) hl.le hr
  have hmg := mul_le_mul_of_nonneg_left (hle z hz) (by positivity : 0 ≤ (factor P : ℝ))
  unfold factor at hs hmg
  push_cast at hs hmg
  nlinarith

end RealSieve
end

/- The integer coefficient norm supplies an explicit mesh for the unit cube. -/

noncomputable section
namespace RealSieve
open MvPolynomial Finset

variable {σ : Type} [Fintype σ] [LinearOrder σ]

lemma product_err {a b x y ε δ : ℝ} (ha : |a| ≤ 1) (hy : |y| ≤ 1)
    (hab : |a-b| ≤ ε) (hxy : |x-y| ≤ δ) : |a*x-b*y| ≤ ε + δ := by
  calc
    _ = |(a-b)*y + a*(x-y)| := by ring_nf
    _ ≤ |(a-b)*y| + |a*(x-y)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hab
      · exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hxy

lemma power_err {x y ε : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hd : |x-y| ≤ ε) (n : ℕ) : |x^n-y^n| ≤ (n : ℝ)*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm]
    exact product_err hx (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy) hd ih

omit [Fintype σ] in
lemma mon_err {x y : σ → ℝ} {ε : ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hd : ∀ i, |x i-y i| ≤ ε) (u : σ →₀ ℕ) (s : Finset σ) :
    |(∏ i ∈ s, x i ^ u i) - ∏ i ∈ s, y i ^ u i| ≤ (∑ i ∈ s, (u i : ℝ)) * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, add_mul]
    apply product_err _ _ (power_err (hx i) (hy i) (hd i) _) ih
    · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i)
    · rw [Finset.abs_prod]
      exact prod_le_one (fun _ _ => abs_nonneg _) fun j _ => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy j)

def variation (P : Poly σ) : ℕ :=
  ∑ u ∈ P.support, (P.coeff u).natAbs * ∑ i, u i

lemma poly_err (P : Poly σ) {x y : σ → ℝ} {ε : ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (hd : ∀ i, |x i-y i| ≤ ε) :
    |aeval x P - aeval y P| ≤ (variation P : ℝ) * ε := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', ← sum_sub_distrib, variation,
    Nat.cast_sum, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro u _
  rw [← mul_sub, abs_mul, Nat.cast_mul, natAbs_real, Nat.cast_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mon_err hx hy hd _ _) (abs_nonneg _)

def mesh (P : Poly σ) : ℕ := (variation P + 1) * factor P

def grid (σ : Type) [Fintype σ] [LinearOrder σ] (N : ℕ) : Finset (σ → ℚ) :=
  Fintype.piFinset (fun _ =>
    (Icc (-(N : ℤ)) (N : ℤ)).image (fun z : ℤ => (z : ℚ) / N))

def witnesses (P : Poly σ) : ℕ :=
  ((grid σ (mesh P)).filter fun x => (factor P : ℚ) * aeval x P < 1).card

lemma mesh_pos (P : Poly σ) : 0 < mesh P := by unfold mesh factor; positivity

lemma grid_bound {N : ℕ} (hN : 0 < N) {q : σ → ℚ} (hq : q ∈ grid σ N) (i : σ) :
    |(q i : ℝ)| ≤ 1 := by
  obtain ⟨z, hz, he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hq i)
  obtain ⟨hl, hu⟩ := mem_Icc.mp hz
  rw [← he]
  push_cast
  rw [abs_div, (show |(N : ℝ)| = N from abs_of_nonneg (Nat.cast_nonneg N)), div_le_iff₀ (by positivity : 0 < (N : ℝ)), one_mul]
  exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

lemma round {N : ℕ} (hN : 0 < N) {x : σ → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    ∃ q ∈ grid σ N, ∀ i, |(q i : ℝ) - x i| ≤ 1 / (N : ℝ) := by
  let a (i : σ) := ⌊x i * N⌋
  have hp : 0 < (N : ℝ) := by positivity
  refine ⟨fun i => (a i : ℚ) / N, Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro i
    obtain ⟨hl, hu⟩ := abs_le.mp (hx i)
    refine mem_image.mpr ⟨a i, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · apply Int.le_floor.mpr
      push_cast
      nlinarith
    · have h : (a i : ℝ) ≤ (N : ℝ) := (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast h
  · intro i
    push_cast
    rw [show (a i : ℝ) / N - x i = ((a i : ℝ) - x i * N) / N by field_simp, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp]
    have hl : (a i : ℝ) ≤ x i * N := Int.floor_le _
    have hu : x i * N < (a i : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [LinearOrder σ] in
lemma rational_eval (P : Poly σ) (q : σ → ℚ) :
    ((aeval q P : ℚ) : ℝ) = aeval (fun i => (q i : ℝ)) P := by
  simp [aeval_def, eval₂_eq']

theorem grid_test (P : Poly σ)
    (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    (hi : ∀ x : σ → ℝ, aeval x P < 1 → ∀ i, |x i| < 2)
    (hb : ∀ x : σ → ℝ, aeval x P = 0 → ∀ i, |x i| ≤ 1) :
    0 < witnesses P ↔ ∃ x : σ → ℝ, aeval x P = 0 := by
  rw [witnesses, card_pos]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨hg, hs⟩ := mem_filter.mp hq
    have hz (i) : |(q i : ℝ)| ≤ 1 := grid_bound (mesh_pos P) hg i
    apply small_value P hn hi (z := fun i => (q i : ℝ))
    · exact ⟨fun i => by linarith [(abs_le.mp (hz i)).1],
        fun i => by linarith [(abs_le.mp (hz i)).2]⟩
    rw [← rational_eval]
    exact_mod_cast hs
  · rintro ⟨x, hx⟩
    obtain ⟨q, hg, hq⟩ := round (mesh_pos P) (hb x hx)
    refine ⟨q, mem_filter.mpr ⟨hg, ?_⟩⟩
    let z := fun i => (q i : ℝ)
    have h := poly_err P (grid_bound (mesh_pos P) hg) (hb x hx) hq
    rw [hx, sub_zero, abs_of_nonneg (hn z), ← mul_div_assoc, mul_one,
      le_div_iff₀ (by exact_mod_cast mesh_pos P)] at h
    have hc : (factor P : ℝ) * aeval z P < 1 := by
      unfold mesh at h
      push_cast at h
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ (variation P : ℝ) + 1 by positivity)
      change aeval z P * _ ≤ _ at h
      linarith
    change (factor P : ℝ) * aeval (fun i => (q i : ℝ)) P < 1 at hc
    rw [← rational_eval] at hc
    exact_mod_cast hc

end RealSieve
end

noncomputable section
namespace RealSieve
open Polynomial Finset Filter Topology

lemma large_root {P : ℤ[X]} (hP : P ≠ 0) {x : ℝ} (he : specialize x P = 0) :
    |x| ≤ (height P : ℝ) + 1 := by
  by_cases hx : |x| ≤ 1
  · exact hx.trans (le_add_of_nonneg_left (by positivity))
  have h1 := le_of_not_ge hx
  have hx' : 0 < |x| := by linarith
  let t := P.natDegree
  let f (i : ℕ) := (P.coeff i : ℝ) * x ^ i
  have ht : t ∈ P.support := natDegree_mem_support_of_nonzero hP
  have hsum : ∑ i ∈ P.support, f i = 0 := by
    change P.eval₂ (Int.castRingHom ℝ) x = 0 at he
    rw [eval₂_eq_sum] at he
    simpa [Polynomial.sum,f] using he
  have hmain : |x| ^ t ≤ |f t| := by
    rw [show |f t| = _ from abs_mul _ _, abs_pow]
    apply le_mul_of_one_le_left (by positivity)
    exact_mod_cast Int.one_le_abs (mem_support_iff.mp ht)
  have htail : ∑ i ∈ P.support.erase t, f i = -f t :=
    eq_neg_of_add_eq_zero_left (by rw [sum_erase_add _ _ ht, hsum])
  apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  apply le_of_mul_le_mul_right _ (pow_pos hx' t)
  calc
    |x| * |x|^t ≤ |x| * |f t| := by gcongr
    _ = |x| * |∑ i ∈ P.support.erase t, f i| := by rw [htail,abs_neg]
    _ ≤ |x| * ∑ i ∈ P.support.erase t, |f i| := by
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hx'.le
    _ ≤ ∑ i ∈ P.support.erase t, ((P.coeff i).natAbs : ℝ) * |x|^t := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have h : i ≤ t := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
      rw [natAbs_real,show |f i| = _ from abs_mul _ _,abs_pow,mul_left_comm,←pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (abs_nonneg _)
    _ ≤ ∑ i ∈ P.support, ((P.coeff i).natAbs : ℝ) * |x|^t :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)
    _ = _ := by rw [← sum_mul,height,Nat.cast_sum]

variable {σ : Type} [Fintype σ] [LinearOrder σ]
open MvPolynomial

def boxR (σ : Type) (R : ℝ) : Set (σ → ℝ) :=
  Set.Icc (fun _ => -R) (fun _ => R)

omit [LinearOrder σ] in
lemma norm_penalty (P : Poly σ) (x : σ → ℝ) (i : σ) :
    |x i| ≤ aeval x (penalty P) + 1 := by
  by_cases h : |x i| ≤ 1
  · exact h.trans (le_add_of_nonneg_left (penalty_nonneg _ _))
  have he : Even (power P + 1) := ⟨power P / 2 + 1, by unfold power; omega⟩
  apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  simp only [penalty,map_sum,map_pow,MvPolynomial.aeval_X]
  apply le_trans _ (single_le_sum (f:=fun j => x j ^ (power P + 1))
    (fun j _ => he.pow_nonneg _) (mem_univ i))
  rw [← he.pow_abs]
  simpa using pow_le_pow_right₀ (le_of_not_ge h) (Nat.le_add_left 1 (power P))

lemma stationaryR {R : ℝ} (P : Poly σ) {s : ℝ} {x : σ → ℝ}
    (hx : ∀ i, |x i| < R) (hm : IsMinOn (objective P s) (boxR σ R) x) (i : σ) :
    aeval x (pderiv i P) + s * (power P + 1 : ℕ) * x i ^ power P = 0 := by
  have hd := (poly_diff P x i).fun_add ((poly_diff (penalty P) x i).const_mul s)
  rw [penalty_partial, ← mul_assoc] at hd
  apply IsLocalMin.hasDerivAt_eq_zero _ hd
  change ∀ᶠ u in 𝓝 (x i), objective P s (Function.update x i (x i)) ≤
    objective P s (Function.update x i u)
  rw [Function.update_eq_self]
  obtain ⟨hl, hu⟩ := abs_lt.mp (hx i)
  filter_upwards [Icc_mem_nhds hl hu] with u h
  apply isMinOn_iff.mp hm
  have hb (j : σ) : Function.update x i u j ∈ Set.Icc (-R) R := by
    by_cases he : j = i
    · subst j; simpa using h
    rw [Function.update_of_ne he]
    exact ⟨(abs_lt.mp (hx j)).1.le, (abs_lt.mp (hx j)).2.le⟩
  exact ⟨fun j => (hb j).1, fun j => (hb j).2⟩


def radius (P : Poly σ) : ℕ :=
  1 + ∑ i : σ, height (eliminant P (some i)).trailingCoeff

lemma bounded_zero (P : Poly σ) (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    {w : σ → ℝ} (hw : aeval w P = 0) :
    ∃ x : σ → ℝ, aeval x P = 0 ∧ ∀ i, |x i| ≤ radius P := by
  let R := aeval w (penalty P) + 2
  have hbox (x : σ → ℝ) (h : aeval x (penalty P) ≤ aeval w (penalty P)) :
      ∀ i, |x i| < R := fun i => by unfold R; linarith [norm_penalty P x i]
  have hw' : w ∈ boxR σ R := ⟨fun i => (abs_lt.mp (hbox w le_rfl i)).1.le,
    fun i => (abs_lt.mp (hbox w le_rfl i)).2.le⟩
  let s := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hb (n : ℕ) : ∃ x ∈ boxR σ R, IsMinOn (objective P (s n)) (boxR σ R) x := by
    refine isCompact_Icc.exists_isMinOn ⟨w,hw'⟩ ?_
    exact ((poly_cont P).add (continuous_const.mul (poly_cont (penalty P)))).continuousOn
  choose b hmem hm using hb
  have hc (n : ℕ) : aeval (b n) P + s n * aeval (b n) (penalty P) ≤
      s n * aeval w (penalty P) := by
    simpa only [objective,hw,zero_add] using isMinOn_iff.mp (hm n) _ hw'
  have hi (n : ℕ) : ∀ i, |b n i| < R :=
    hbox _ (le_of_mul_le_mul_left ((le_add_of_nonneg_left (hn _)).trans (hc n)) (hs n))
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq hmem
  have ht : Tendsto (s ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨x,le_antisymm ?_ (hn x),?_⟩
  · have hb' := ((poly_cont P).tendsto x).comp hx
    have hu : Tendsto (fun n => s (φ n) * aeval w (penalty P)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ht.mul_const (aeval w (penalty P))
    exact le_of_tendsto_of_tendsto hb' hu (Eventually.of_forall fun n =>
      (le_add_of_nonneg_right (mul_nonneg (hs _).le (penalty_nonneg P _))).trans (hc (φ n)))
  intro i
  have ht' : Tendsto (fun n => s (φ n) * (power P + 1 : ℕ)) atTop (𝓝 (0:ℝ)) := by
    simpa [Function.comp_def] using ht.mul_const ((power P + 1 : ℕ) : ℝ)
  have hr : specialize (x i) (eliminant P (some i)).trailingCoeff = 0 := by
    apply limiting_root (eliminant_ne P (some i)) (tendsto_pi_nhds.mp hx i) ht'
    refine Eventually.of_forall fun n => ⟨mul_ne_zero (hs _).ne' (by positivity),?_⟩
    simpa only [observable,MvPolynomial.aeval_X,Function.comp_apply] using
      critical_root P (some i) (b (φ n)) _ (stationaryR P (hi _) (hm _))
  apply (large_root (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr
    (eliminant_ne P (some i))) hr).trans
  rw [radius,add_comm]
  exact_mod_cast Nat.add_le_add_left (single_le_sum
    (f := fun j => height (eliminant P (some j)).trailingCoeff)
    (fun _ _ => Nat.zero_le _) (mem_univ i)) 1

end RealSieve
end

noncomputable section
namespace RealSieve
open MvPolynomial Finset

variable {σ : Type} [Fintype σ] [LinearOrder σ]
abbrev PairVar (σ : Type) := σ ×ₗ Bool

def compactify (P : Poly σ) : Poly (PairVar σ) :=
  bind₁ (fun i => C (radius P : ℤ) * X (toLex (i,false))) P +
    ∑ i : σ, (X (toLex (i,false)) ^ 2 + X (toLex (i,true)) ^ 2 - 1) ^ 2

def pick (P : Poly σ) (x : PairVar σ → ℝ) (i : σ) :=
  (radius P : ℝ) * x (toLex (i,false))

def residual (x : PairVar σ → ℝ) (i : σ) :=
  (x (toLex (i,false)) ^ 2 + x (toLex (i,true)) ^ 2 - 1) ^ 2

lemma evaluate_compact (P : Poly σ) (x : PairVar σ → ℝ) :
    aeval x (compactify P) = aeval (pick P x) P + ∑ i, residual x i := by
  simp [compactify,aeval_bind₁,residual]
  rfl

lemma compact_bounded (P : Poly σ) (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    (x : PairVar σ → ℝ) (i : σ) : residual x i ≤ aeval x (compactify P) := by
  rw [evaluate_compact]
  exact le_add_of_nonneg_of_le (hn _) (single_le_sum (f:=residual x)
    (fun j _ => sq_nonneg _) (mem_univ i))

def test (P : Poly σ) := witnesses (compactify P)

theorem feasible (P : Poly σ) (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P) :
    0 < test P ↔ ∃ x : σ → ℝ, aeval x P = 0 := by
  have hi (x : PairVar σ → ℝ) (h : aeval x (compactify P) < 1) (u : PairVar σ) :
      |x u| < 2 := by
    obtain ⟨i,b⟩ := u
    have hl := lt_of_le_of_lt (compact_bounded P hn x i) h
    unfold residual at hl
    have h2 : x (toLex (i,false)) ^ 2 + x (toLex (i,true)) ^ 2 < 2 := by
      nlinarith
    change |x (toLex (i,b))| < 2
    rw [abs_lt]
    cases b <;> constructor <;> nlinarith [sq_nonneg (x (toLex (i,false))),
      sq_nonneg (x (toLex (i,true)))]
  have hb (x : PairVar σ → ℝ) (h : aeval x (compactify P) = 0) (u : PairVar σ) :
      |x u| ≤ 1 := by
    obtain ⟨i,b⟩ := u
    have hl := le_trans (compact_bounded P hn x i) (le_of_eq h)
    unfold residual at hl
    have h2 : x (toLex (i,false)) ^ 2 + x (toLex (i,true)) ^ 2 = 1 := by nlinarith
    change |x (toLex (i,b))| ≤ 1
    rw [abs_le]
    cases b <;> constructor <;> nlinarith [sq_nonneg (x (toLex (i,false))),
      sq_nonneg (x (toLex (i,true)))]
  have hc (x : PairVar σ → ℝ) : 0 ≤ aeval x (compactify P) := by
    rw [evaluate_compact]
    exact add_nonneg (hn _) (sum_nonneg fun i _ => sq_nonneg _)
  rw [test,grid_test _ hc hi hb]
  constructor
  · rintro ⟨x,hx⟩
    rw [evaluate_compact] at hx
    refine ⟨pick P x,le_antisymm ?_ (hn _)⟩
    exact (le_add_of_nonneg_right (sum_nonneg (s:=univ) (f:=residual x)
      (fun i _ => sq_nonneg _))).trans_eq hx
  · rintro ⟨w,hw⟩
    obtain ⟨x,hx,hb'⟩ := bounded_zero P hn hw
    have hr : 0 < (radius P : ℝ) := by unfold radius; positivity
    let y := fun i => x i / (radius P : ℝ)
    let z : PairVar σ → ℝ := fun u =>
      if (ofLex u).2 then Real.sqrt (1-y (ofLex u).1 ^ 2) else y (ofLex u).1
    have he : pick P z = x := by
      ext i
      change (radius P:ℝ) * (x i / (radius P:ℝ)) = _
      field_simp
    refine ⟨z,?_⟩
    rw [evaluate_compact,he,hx,zero_add]
    refine sum_eq_zero fun i _ => ?_
    have hy : |y i| ≤ 1 := by
      unfold y
      rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
      exact hb' i
    have hs : 0 ≤ 1 - y i ^ 2 := by nlinarith [abs_le.mp hy]
    change (y i ^ 2 + (Real.sqrt (1-y i ^ 2))^2 - 1)^2 = 0
    rw [Real.sq_sqrt hs]
    ring
end RealSieve
end

/- Exact finite test for realizability of integer relations. -/

noncomputable section
namespace Stripe
open Finset MvPolynomial

abbrev V (n : ℕ) (β : Type) := (Fin n ×ₗ Bool) ⊕ₗ β
variable {n : ℕ} {β : Type}

def slot (β : Type) (i : Fin n) (b : Bool) : V n β := toLex (.inl (toLex (i,b)))
def extra (n : ℕ) (b : β) : V n β := toLex (.inr b)

def decode (x : V n β → ℝ) : Frame n :=
  fun i => ⟨x (slot β i false),x (slot β i true)⟩

def encode (A : Frame n) (w : β → ℝ) (v : V n β) : ℝ :=
  match ofLex v with
  | .inl a => if (ofLex a).2 then (A (ofLex a).1).im else (A (ofLex a).1).re
  | .inr b => w b
@[simp] lemma decoded (A : Frame n) (w : β → ℝ) : decode (encode A w) = A := rfl

def circles (n : ℕ) (β : Type) : RealSieve.Poly (V n β) :=
  ∑ i : Fin n, (X (slot β i false)^2 + X (slot β i true)^2 - 1)^2

lemma circles_eval (x : V n β → ℝ) :
    aeval x (circles n β) = ∑ i, (‖decode x i‖^2 - 1)^2 := by
  simp [circles,Complex.sq_norm,Complex.normSq_apply,decode]
  simp [pow_two]

lemma circles_nonneg (x : V n β → ℝ) : 0 ≤ aeval x (circles n β) := by
  rw [circles_eval]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma circles_iff (x : V n β → ℝ) : aeval x (circles n β) = 0 ↔ UnitFrame (decode x) := by
  rw [circles_eval,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h i
    have hh := sq_eq_zero_iff.mp (h i (mem_univ _))
    nlinarith [norm_nonneg (decode x i)]
  · intro h i _
    rw [h i]; norm_num

def rowPoly (r : Row n) (b : Bool) : RealSieve.Poly (V n (Fin 0)) :=
  ∑ i, C (r i)*X (slot _ i b)

def relations (B : Finset (Row n)) : RealSieve.Poly (V n (Fin 0)) :=
  circles n (Fin 0) + ∑ r ∈ B, (rowPoly r false^2 + rowPoly r true^2)

lemma relations_eval (B : Finset (Row n)) (x : V n (Fin 0) → ℝ) :
    aeval x (relations B) = aeval x (circles n (Fin 0)) +
      ∑ r ∈ B, ((evalOn (decode x) r).1^2 + (evalOn (decode x) r).2^2) := by
  simp only [relations,rowPoly,map_add,map_sum,map_pow,map_mul,aeval_C,aeval_X]
  rfl

lemma relations_nn (B : Finset (Row n)) (x : V n (Fin 0) → ℝ) :
    0 ≤ aeval x (relations B) := by
  rw [relations_eval]
  exact add_nonneg (circles_nonneg _) (sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma relations_iff (B : Finset (Row n)) (x : V n (Fin 0) → ℝ) :
    aeval x (relations B) = 0 ↔ UnitFrame (decode x) ∧ Sound (decode x) B := by
  rw [relations_eval,add_eq_zero_iff_of_nonneg (circles_nonneg _)
    (sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)),
    sum_eq_zero_iff_of_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)),circles_iff]
  have hh (a b : ℝ) : a^2+b^2 = 0 ↔ a = 0 ∧ b = 0 := by
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),sq_eq_zero_iff,sq_eq_zero_iff]
  simp only [hh,Sound,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]

def possible (B : Finset (Row n)) : ℕ := RealSieve.test (relations B)

theorem possible_iff (B : Finset (Row n)) :
    0 < possible B ↔ ∃ A, UnitFrame A ∧ Sound A B := by
  rw [possible,RealSieve.feasible _ (relations_nn _)]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(relations_iff _ _).mp hx⟩
  · rintro ⟨A,ha,hs⟩
    exact ⟨encode A (fun _ : Fin 0 => 0),(relations_iff _ _).mpr ⟨ha,hs⟩⟩

def solvable (n : ℕ) (ε : ℝ) : Prop := ∃ A : Frame n, UnitFrame A ∧ Covers A ε

theorem yes_exact (hn : 0 < n) {ε : ℝ} (he : 0 ≤ ε) :
    solvable n ε ↔ ∃ B : Finset (Row n), 0 < possible B ∧ (threshold B:ℝ) ≤ ε := by
  constructor
  · rintro ⟨A,ha,h⟩
    obtain ⟨B,hs,ht⟩ := to_certificate h
    exact ⟨B,(possible_iff B).mpr ⟨A,ha,hs⟩,(tight_iff hn B he).mp ht⟩
  · rintro ⟨B,hb,ht⟩
    obtain ⟨A,ha,hs⟩ := (possible_iff B).mp hb
    exact ⟨A,ha,from_certificate hs ((tight_iff hn B he).mpr ht)⟩

end Stripe
end

/- Attainment at a rational radius. Finite obstructions at every
strictly smaller radius can be taken on the rational plane. -/

noncomputable section
namespace Stripe
open Set
variable {n : ℕ}

abbrev Point := ℚ ×ₗ ℚ
def realQ (z : Point) : ℚ := (ofLex z).1
def imagQ (z : Point) : ℚ := (ofLex z).2
def liftQ (z : Point) : ℂ := ⟨realQ z,imagQ z⟩

lemma dense_plane : DenseRange liftQ := by
  have hf : DenseRange (fun x : ℚ × ℚ => ((x.1:ℝ),(x.2:ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hh := Complex.equivRealProdCLM.symm.surjective.denseRange.comp hf
    Complex.equivRealProdCLM.symm.continuous
  intro x
  apply closure_mono _ (hh x)
  rintro _ ⟨y,rfl⟩
  refine ⟨toLex y,?_⟩
  apply Complex.ext <;> simp [liftQ,realQ,imagQ]

lemma compact_units (n : ℕ) : IsCompact {A : Frame n | UnitFrame A} := by
  simpa [UnitFrame,Metric.mem_sphere] using
    (isCompact_pi_infinite (ι:=Fin n) (s:=fun _ => Metric.sphere (0:ℂ) 1)
      fun _ => isCompact_sphere _ _)

lemma projection_cont {α : Type} [TopologicalSpace α] {u z : α → ℂ}
    (hu : Continuous u) (hz : Continuous z) :
    Continuous (fun t => ‖(proj (u t) (z t) : UnitAddCircle)‖) :=
  ((AddCircle.continuous_mk' 1).comp
    (show Continuous (fun t => proj (u t) (z t)) by unfold proj; fun_prop)).norm

lemma closed_covers : IsClosed {p : Frame n × ℝ | Covers p.1 p.2} := by
  rw [show {p : Frame n × ℝ | Covers p.1 p.2} =
    ⋂ z : ℂ, ⋃ i : Fin n, {p : Frame n × ℝ | ‖(proj (p.1 i) z : UnitAddCircle)‖ ≤ p.2} by
      ext; simp [Covers]]
  exact isClosed_iInter fun z => isClosed_iUnion_of_finite fun i =>
    isClosed_le (projection_cont ((continuous_apply i).comp continuous_fst) continuous_const)
      continuous_snd

lemma norm_residue (x : ℝ) :
    ‖(x:UnitAddCircle)‖ = |x - (round x:ℝ)| := by simp [AddCircle.norm_eq]

lemma coarse (hn : 0 < n) : solvable n (1/2) := by
  refine ⟨fun _ => 1,fun _ => norm_one,fun z => ⟨⟨0,hn⟩,?_⟩⟩
  rw [norm_residue]
  exact abs_sub_round _

theorem rational_cut (hn : 0 < n) :
    ∃ q : ℚ, 0 ≤ q ∧ (q:ℝ) ≤ 1/2 ∧ ∀ ε : ℝ, 0 ≤ ε → (solvable n ε ↔ (q:ℝ) ≤ ε) := by
  let S : Set (Frame n × ℝ) := ({A : Frame n | UnitFrame A} ×ˢ Set.Icc (0:ℝ) (1/2)) ∩
    {p | Covers p.1 p.2}
  have hk : IsCompact S := ((compact_units n).prod isCompact_Icc).inter_right closed_covers
  have hne : S.Nonempty := by
    obtain ⟨A,hA,h⟩ := coarse hn
    exact ⟨(A,1/2),⟨hA,by norm_num⟩,h⟩
  obtain ⟨⟨A,t⟩,⟨⟨hA,ht⟩,hc⟩,hmin⟩ := hk.exists_isMinOn hne continuous_snd.continuousOn
  change UnitFrame A at hA
  change t ∈ Set.Icc (0:ℝ) (1/2) at ht
  change Covers A t at hc
  obtain ⟨B,hs,hB⟩ := frame_threshold hn A
  have hh := (hB t ht.1).mp hc
  refine ⟨threshold B,threshold_nonneg _,hh.trans ht.2,fun ε he => ⟨?_,?_⟩⟩
  · rintro ⟨D,hD,h⟩
    rcases le_total ε (1/2) with h1|h1
    · have hx : (D,ε) ∈ S := ⟨⟨hD,he,h1⟩,h⟩
      exact hh.trans (isMinOn_iff.mp hmin (D,ε) hx)
    exact hh.trans (ht.2.trans h1)
  exact fun h => ⟨A,hA,(hB ε he).mpr h⟩

def localCover (n : ℕ) (Z : Finset Point) (q : ℚ) : Prop :=
  ∃ A : Frame n, UnitFrame A ∧
    ∀ z ∈ Z, ∃ i, ‖(proj (A i) (liftQ z) : UnitAddCircle)‖ ≤ (q:ℝ)

lemma finite_obstruction (hn : 0 < n) {ε : ℝ} (he : 0 ≤ ε) (h : ¬ solvable n ε) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ ε < q ∧ ∃ Z : Finset Point, ¬localCover n Z q := by
  obtain ⟨q,_,hq,hcut⟩ := rational_cut hn
  have hlt : ε < q := lt_of_not_ge fun hh => h ((hcut ε he).mpr hh)
  have hp : 0 < (q:ℝ) := he.trans_lt hlt
  obtain ⟨r,h1,h2⟩ := exists_rat_btwn hlt
  have hr : 0 ≤ (r:ℝ) := he.trans h1.le
  have hn' : ¬solvable n r := fun hh => not_le.mpr h2 ((hcut _ hr).mp hh)
  let U (z : Point) := {A : Frame n | ∀ i, (r:ℝ) < ‖(proj (A i) (liftQ z) : UnitAddCircle)‖}
  have ho (z) : IsOpen (U z) := by
    rw [show U z = ⋂ i, {A : Frame n | (r:ℝ) < ‖(proj (A i) (liftQ z) : UnitAddCircle)‖}
      by ext; simp [U]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (projection_cont (continuous_apply i) continuous_const)
  have hc : {A : Frame n | UnitFrame A} ⊆ ⋃ z, U z := by
    intro A hA
    have hnA : ¬Covers A r := fun hh => hn' ⟨_,hA,hh⟩
    unfold Covers at hnA
    push Not at hnA
    obtain ⟨w,hw⟩ := hnA
    have hop : IsOpen (⋂ i, {z : ℂ | (r:ℝ) < ‖(proj (A i) z : UnitAddCircle)‖}) :=
      isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
        (projection_cont continuous_const continuous_id)
    obtain ⟨z,hz⟩ := dense_plane.exists_mem_open hop ⟨w,Set.mem_iInter.mpr hw⟩
    exact Set.mem_iUnion.mpr ⟨z,Set.mem_iInter.mp hz⟩
  obtain ⟨Z,hZ⟩ := (compact_units n).elim_finite_subcover U ho hc
  refine ⟨r,by exact_mod_cast hr,by exact_mod_cast (show (r:ℝ) ≤ 1 by linarith),h1,Z,?_⟩
  rintro ⟨A,hA,hh⟩
  obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp (hZ hA)
  obtain ⟨i,hi⟩ := hh z hz
  exact not_le.mpr (hz' i) hi

end Stripe
end

/- A point and a rational half-width give polynomial constraints
after clearing the three positive denominators. -/

noncomputable section
namespace Stripe
open Finset MvPolynomial

def toll (z : Point) : ℤ := |(realQ z).num| + |(imagQ z).num| + 1
def interval (z : Point) : Finset ℤ := Icc (-toll z) (toll z)

lemma rational_bound (q : ℚ) : |(q:ℝ)| ≤ ((|q.num|:ℤ):ℝ) := by
  have hd : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ q.den),Int.cast_abs]
  exact div_le_self (abs_nonneg _) hd

lemma proj_bound (z : Point) {u : ℂ} (hu : ‖u‖ = 1) :
    |proj u (liftQ z)| ≤ (toll z:ℝ) - 1 := by
  have h1 := (Complex.abs_re_le_norm u).trans_eq hu
  have h2 := (Complex.abs_im_le_norm u).trans_eq hu
  rw [proj]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hb := add_le_add ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (rational_bound (realQ z)))
    ((mul_le_of_le_one_left (abs_nonneg _) h2).trans (rational_bound (imagQ z)))
  unfold toll
  rw [Int.cast_add, Int.cast_one,add_sub_cancel_right,Int.cast_add]
  exact hb

lemma round_bounded (z : Point) {u : ℂ} (hu : ‖u‖ = 1) :
    round (proj u (liftQ z)) ∈ interval z := by
  let x := proj u (liftQ z)
  have h1 : |x| ≤ (toll z:ℝ) - 1 := proj_bound z hu
  have h2 := abs_sub_round x
  have h3 : |((round x):ℝ)| ≤ (toll z:ℝ) := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h1,abs_le.mp h2]
  rw [interval,mem_Icc,← abs_le]
  exact_mod_cast h3

def factor (z : Point) (q : ℚ) : ℤ :=
  ((realQ z).den:ℤ)*(imagQ z).den*q.den

lemma factor_pos (z : Point) (q : ℚ) : 0 < (factor z q:ℝ) := by
  unfold factor
  have := (realQ z).den_pos
  have := (imagQ z).den_pos
  have := q.den_pos
  positivity

def level (z : Point) (q : ℚ) : ℤ := ((realQ z).den:ℤ)*(imagQ z).den*q.num
def first (z : Point) (q : ℚ) : ℤ := (realQ z).num*(imagQ z).den*q.den
def second (z : Point) (q : ℚ) : ℤ := (imagQ z).num*(realQ z).den*q.den

lemma level_val (z : Point) (q : ℚ) : (level z q:ℝ) = (factor z q:ℝ) * q := by
  have h : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  unfold level factor
  rw [Rat.cast_def]
  push_cast
  field_simp

lemma affine_val (z : Point) (q : ℚ) (u : ℂ) (k : ℤ) :
    (first z q:ℝ) * u.re + second z q * u.im - factor z q*k =
      (factor z q:ℝ) * (proj u (liftQ z) - k) := by
  have h1 : (0:ℝ) < (realQ z).den := by exact_mod_cast (realQ z).den_pos
  have h2 : (0:ℝ) < (imagQ z).den := by exact_mod_cast (imagQ z).den_pos
  unfold first second factor proj liftQ
  simp only [Rat.cast_def]
  push_cast
  field_simp

variable {n : ℕ} {Z : Finset Point}
def pointPoly (z : ↥Z) (q : ℚ) (i : Fin n) (k : ℤ) : RealSieve.Poly (V n ↥Z) :=
  (C (first z q)*X (slot ↥Z i false) + C (second z q)*X (slot ↥Z i true) -
    C (factor z q*k))^2 + X (extra n z)^2 - C (level z q)^2

def hitEq (u : ℂ) (z : Point) (q : ℚ) (k : ℤ) (t : ℝ) : Prop :=
  ((factor z q:ℝ) * (proj u (liftQ z) - k))^2 + t^2 = ((factor z q:ℝ)*q)^2

lemma hitEq_iff (u : ℂ) (z : Point) (q : ℚ) (hq : 0 ≤ q) (k : ℤ) :
    (∃ t, hitEq u z q k t) ↔ |proj u (liftQ z)-k| ≤ (q:ℝ) := by
  have hf := factor_pos z q
  have hp : (0:ℝ) ≤ q := by exact_mod_cast hq
  rw [← mul_le_mul_iff_right₀ hf,← abs_of_pos hf,← abs_mul,
      ← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (abs_nonneg _) hp),sq_abs,abs_of_pos hf]
  constructor
  · rintro ⟨t,ht⟩
    exact ht ▸ le_add_of_nonneg_right (sq_nonneg _)
  · intro h
    exact ⟨Real.sqrt _,by unfold hitEq;rw [Real.sq_sqrt (sub_nonneg.mpr h)];ring⟩

lemma pointPoly_iff (x : V n ↥Z → ℝ) (z : ↥Z) (q : ℚ) (i : Fin n) (k : ℤ) :
    aeval x (pointPoly z q i k) = 0 ↔ hitEq (decode x i) z q k (x (extra n z)) := by
  simp only [pointPoly,map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X,
    sub_eq_zero,hitEq,← affine_val,← level_val]
  rfl

end Stripe
end

/- Negative certificates use the same finite real feasibility test
with one slack variable for each rational sample point. -/

noncomputable section
namespace Stripe
open Finset MvPolynomial
variable {n : ℕ} {Z : Finset Point}

def pointTest (n : ℕ) (Z : Finset Point) (q : ℚ) : RealSieve.Poly (V n ↥Z) :=
  circles n ↥Z + ∑ z : ↥Z, (∏ i : Fin n, ∏ k ∈ interval z.val, pointPoly z q i k)^2

lemma pointTest_eval (x : V n ↥Z → ℝ) (q : ℚ) :
    aeval x (pointTest n Z q) = aeval x (circles n ↥Z) +
      ∑ z : ↥Z, (∏ i : Fin n, ∏ k ∈ interval z.val, aeval x (pointPoly z q i k))^2 := by
  simp only [pointTest,map_add,map_sum,map_prod,map_pow]

lemma pointTest_nn (q : ℚ) (x : V n ↥Z → ℝ) :
    0 ≤ aeval x (pointTest n Z q) := by
  rw [pointTest_eval]
  exact add_nonneg (circles_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma pointTest_iff (x : V n ↥Z → ℝ) (q : ℚ) :
    aeval x (pointTest n Z q) = 0 ↔ UnitFrame (decode x) ∧
    ∀ z : ↥Z, ∃ i : Fin n, ∃ k ∈ interval z.val, hitEq (decode x i) z q k (x (extra n z)) := by
  rw [pointTest_eval,add_eq_zero_iff_of_nonneg (circles_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _),circles_iff,
    sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [mem_univ,true_implies,true_and,sq_eq_zero_iff,prod_eq_zero_iff,pointPoly_iff]

def test (n : ℕ) (Z : Finset Point) (q : ℚ) : ℕ := RealSieve.test (pointTest n Z q)

theorem test_iff (Z : Finset Point) {q : ℚ} (hq : 0 ≤ q) :
    0 < test n Z q ↔ localCover n Z q := by
  rw [test,RealSieve.feasible _ (pointTest_nn _)]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hu,h⟩ := (pointTest_iff _ _).mp hx
    refine ⟨_,hu,fun z hz => ?_⟩
    obtain ⟨i,k,_,hk⟩ := h ⟨z,hz⟩
    refine ⟨i,?_⟩
    rw [norm_residue]
    exact (round_le _ k).trans ((hitEq_iff _ z q hq k).mp ⟨_,hk⟩)
  · rintro ⟨A,hA,h⟩
    have hw (z : ↥Z) : ∃ t : ℝ, ∃ i : Fin n, ∃ k ∈ interval z.val, hitEq (A i) z q k t := by
      obtain ⟨i,hi⟩ := h _ z.prop
      rw [norm_residue] at hi
      obtain ⟨t,ht⟩ := (hitEq_iff _ _ _ hq _).mpr hi
      exact ⟨t,i,_,round_bounded _ (hA i),ht⟩
    choose w hw' using hw
    exact ⟨encode A w,(pointTest_iff _ _).mpr ⟨hA,hw'⟩⟩

lemma test_pos {ε : ℝ} (hs : solvable n ε) (Z : Finset Point) {q : ℚ}
    (hq : 0 ≤ q) (he : ε ≤ q) : 0 < test n Z q := by
  obtain ⟨A,ha,h⟩ := hs
  refine (test_iff _ hq).mpr ⟨A,ha,fun z _ => ?_⟩
  obtain ⟨i,hi⟩ := h (liftQ z)
  exact ⟨i,hi.trans he⟩

lemma no_exact (hn : 0 < n) {ε : ℝ} (he : 0 ≤ ε) :
    ¬solvable n ε ↔ ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ ε < q ∧
      ∃ Z : Finset Point, test n Z q = 0 := by
  constructor
  · intro h
    obtain ⟨q,h0,h1,hq,Z,hZ⟩ := finite_obstruction hn he h
    exact ⟨q,h0,h1,hq,Z,Nat.eq_zero_of_not_pos (fun h => hZ ((test_iff Z h0).mp h))⟩
  · rintro ⟨q,h0,_,hq,Z,hZ⟩ hs
    exact (test_pos hs Z h0 hq.le).ne' hZ

end Stripe
end

/- Bounded searches. At each positive copy count one and only one
of the two searches eventually succeeds. -/

noncomputable section
namespace Stripe
open Finset

def integers (m : ℕ) := Icc (-(m:ℤ)) (m:ℤ)
def fractions (m : ℕ) : Finset ℚ :=
  ((integers m) ×ˢ range (m+1)).image fun z => (z.1:ℚ)/z.2
def cloud (m : ℕ) : Finset Point :=
  (fractions m ×ˢ fractions m).image toLex
def rows (n m : ℕ) : Finset (Row n) :=
  univ.image fun r : Fin n → ↥(integers m) => (fun i => (r i).val)

def yes (n : ℕ) (ε : ℝ) (m : ℕ) : Prop :=
  0 < n ∧ ∃ B ∈ (rows n m).powerset, 0 < possible B ∧ (threshold B:ℝ) ≤ ε

def no (n : ℕ) (ε : ℝ) (m : ℕ) : Prop :=
  n = 0 ∨ ∃ q ∈ fractions m, 0 ≤ q ∧ q ≤ 1 ∧ ε < q ∧ test n (cloud m) q = 0

variable {n m : ℕ} {ε : ℝ}

lemma integer_appears {k : ℤ} (h : k.natAbs ≤ m) : k ∈ integers m := by
  rw [integers,mem_Icc]
  omega

lemma rows_large (B : Finset (Row n)) :
    ∃ l, ∀ m ≥ l, B ∈ (rows n m).powerset := by
  refine ⟨B.sup fun r => univ.sup fun i => (r i).natAbs,fun m hm => mem_powerset.mpr ?_⟩
  intro r hr
  have h (i) : r i ∈ integers m := integer_appears
    ((le_sup (f:=fun i => (r i).natAbs) (mem_univ i)).trans
      ((le_sup (f:=fun r : Row n => univ.sup fun i => (r i).natAbs) hr).trans hm))
  exact mem_image.mpr ⟨fun i => ⟨_,h i⟩,mem_univ _,rfl⟩

def size (q : ℚ) := q.num.natAbs + q.den

lemma fraction_appears {q : ℚ} (h : size q ≤ m) : q ∈ fractions m := by
  unfold size at h
  exact mem_image.mpr ⟨(q.num,q.den),mem_product.mpr
    ⟨integer_appears (by omega),mem_range.mpr (by omega)⟩,Rat.num_div_den q⟩

lemma cloud_large (Z : Finset Point) :
    ∃ l, ∀ m ≥ l, Z ⊆ cloud m := by
  refine ⟨Z.sup fun z => size (realQ z) + size (imagQ z),fun m hm => ?_⟩
  intro z hz
  have hh := (le_sup (f:=fun z => size (realQ z) + size (imagQ z)) hz).trans hm
  exact mem_image.mpr ⟨ofLex z,mem_product.mpr
    ⟨fraction_appears (show size (realQ z) ≤ m by omega),
      fraction_appears (show size (imagQ z) ≤ m by omega)⟩,rfl⟩

lemma positive (he : 0 ≤ ε) (h : yes n ε m) : solvable n ε := by
  obtain ⟨hn,B,_,hb,hh⟩ := h
  exact (yes_exact hn he).mpr ⟨B,hb,hh⟩

lemma negative (_he : 0 ≤ ε) (h : no n ε m) : ¬solvable n ε := by
  rcases h with rfl|⟨q,_,h0,_,hq,hq'⟩
  · rintro ⟨A,_,ha⟩
    obtain ⟨i,_⟩ := ha 0
    exact Fin.elim0 i
  · intro hs
    exact (test_pos hs _ h0 hq.le).ne' hq'

lemma eventually_yes (he : 0 ≤ ε) (h : solvable n ε) :
    ∃ l, ∀ m ≥ l, yes n ε m := by
  have hn : 0 < n := by
    obtain ⟨_,_,h⟩ := h
    obtain ⟨i,_⟩ := h 0
    exact Nat.zero_lt_of_lt i.isLt
  obtain ⟨B,hb,hq⟩ := (yes_exact hn he).mp h
  obtain ⟨l,hl⟩ := rows_large B
  exact ⟨l,fun m hm => ⟨hn,B,hl m hm,hb,hq⟩⟩

lemma eventually_no (he : 0 ≤ ε) (h : ¬solvable n ε) :
    ∃ l, ∀ m ≥ l, no n ε m := by
  by_cases hn : n = 0
  · exact ⟨0,fun _ _ => Or.inl hn⟩
  obtain ⟨q,hq0,hq1,hq,Z,hZ⟩ := finite_obstruction (Nat.pos_of_ne_zero hn) he h
  obtain ⟨l,hl⟩ := cloud_large Z
  refine ⟨l+size q,fun m hm => Or.inr ⟨q,fraction_appears (by omega),hq0,hq1,hq,?_⟩⟩
  by_contra! ht
  obtain ⟨A,hA,hc⟩ := (test_iff (cloud m) hq0).mp (Nat.pos_of_ne_zero ht)
  exact hZ ⟨A,hA,fun z hz => hc _ (hl m (by omega) hz)⟩

theorem terminates (n : ℕ) (he : 0 ≤ ε) :
    ∃ l, ∀ m ≥ l, (yes n ε m ↔ solvable n ε) ∧ (no n ε m ↔ ¬solvable n ε) := by
  by_cases h : solvable n ε
  · obtain ⟨l,hl⟩ := eventually_yes he h
    exact ⟨l,fun m hm => ⟨iff_of_true (hl m hm) h,
      iff_of_false (fun hh => negative he hh h) (not_not.mpr h)⟩⟩
  obtain ⟨l,hl⟩ := eventually_no he h
  exact ⟨l,fun m hm => ⟨iff_of_false (fun hh => h (positive he hh)) h,
    iff_of_true (hl m hm) h⟩⟩

end Stripe
end

/- Relating normal vectors to the original rotations. Repeated entries
of a frame are harmless, and the empty frame does not cover. -/

noncomputable section
namespace Stripe
open Complex Finset
open scoped Pointwise ComplexConjugate
variable {n m : ℕ} {ε : ℝ}

def direction (θ : ℝ) := Complex.exp ((θ:ℂ) * Complex.I)
lemma dir_norm (θ : ℝ) : ‖direction θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
lemma dir_arg {u : ℂ} (hu : ‖u‖ = 1) : direction u.arg = u := by
  simpa only [direction,hu,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I u

set_option maxHeartbeats 900000 in
lemma stripe (z : ℂ) (θ : ℝ) :
    z ∈ direction θ • Green41.pyjamaSet ε ↔
      ‖(proj (direction θ) z : UnitAddCircle)‖ ≤ ε := by
  let u := direction θ
  have h1 : conj u * u = 1 := by rw [Complex.conj_mul',dir_norm];norm_num
  have h2 : u * conj u = 1 := by rw [mul_comm];exact h1
  have he : proj u z = (conj u * z).re := by simp [proj]
  rw [Set.mem_smul_set,he,norm_residue]
  constructor
  · rintro ⟨w,⟨k,hk⟩,rfl⟩
    change |(conj u * (u * w)).re - (round (conj u * (u * w)).re:ℝ)| ≤ ε
    rw [← mul_assoc,h1,one_mul]
    refine le_trans ?_ hk
    exact round_le w.re k
  · intro h
    exact ⟨conj u*z,⟨_,h⟩,show u*(conj u*z) = z by rw [← mul_assoc,h2,one_mul]⟩

lemma grow (h : solvable n ε) (hn : n ≤ m) : solvable m ε := by
  obtain ⟨A,ha,hc⟩ := h
  let D : Frame m := fun i => if hi : i.val < n then A ⟨i.val,hi⟩ else 1
  refine ⟨D,?_,fun z => ?_⟩
  · intro i; unfold D;split
    · exact ha _
    · exact norm_one
  · obtain ⟨i,hi⟩ := hc z
    exact ⟨i.castLE hn,by simpa only [D,Fin.val_castLE,dif_pos i.isLt] using hi⟩

lemma realize {k : ℕ} (h : k ∈ Green41.coveringCopies ε) : solvable k ε := by
  obtain ⟨s,rfl,hs⟩ := h
  let e := s.equivFin
  refine ⟨fun i => direction (e.symm i).val,fun _ => dir_norm _,fun z => ?_⟩
  obtain ⟨θ,hθ,hz⟩ := Set.mem_iUnion₂.mp (Set.eq_univ_iff_forall.mp hs z)
  refine ⟨e ⟨θ,hθ⟩,?_⟩
  simp only [e.symm_apply_apply]
  exact (stripe _ _).mp hz

lemma realize_back (h : solvable n ε) : ∃ k ∈ Green41.coveringCopies ε, k ≤ n := by
  classical
  obtain ⟨A,ha,hc⟩ := h
  let s := univ.image fun i => (A i).arg
  refine ⟨s.card,⟨s,rfl,Set.eq_univ_iff_forall.mpr fun z => ?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := hc z
    refine Set.mem_iUnion₂.mpr ⟨(A i).arg,mem_image_of_mem _ (mem_univ i),?_⟩
    apply (stripe _ _).mpr
    rw [dir_arg (ha i)]
    exact hi
  · exact card_image_le.trans (by simp)

lemma no_empty (ε : ℝ) : ¬solvable 0 ε := by
  rintro ⟨_,_,hc⟩
  obtain ⟨i,_⟩ := hc 0
  exact Fin.elim0 i

lemma minimal {j : ℕ} (hy : solvable (j+1) ε) (hn : ¬solvable j ε) :
    Green41.minCopies ε = j+1 := by
  obtain ⟨k,hk,hk'⟩ := realize_back hy
  have hh : Green41.minCopies ε ∈ Green41.coveringCopies ε :=
    Nat.sInf_mem ⟨k,hk⟩
  have hu : Green41.minCopies ε ≤ j+1 := (Nat.sInf_le hk).trans hk'
  exact le_antisymm hu (Nat.succ_le_iff.mpr (lt_of_not_ge fun h => hn (grow (realize hh) h)))

lemma minimal_iff {j : ℕ} : Green41.minCopies ε = j+1 ↔
    solvable (j+1) ε ∧ ¬solvable j ε := by
  refine ⟨fun h => ?_,fun ⟨hy,hn⟩ => minimal hy hn⟩
  have hs : (Green41.coveringCopies ε).Nonempty := by
    by_contra hh
    rw [Green41.minCopies,Set.not_nonempty_iff_eq_empty.mp hh,Nat.sInf_empty] at h
    omega
  have hn : Green41.minCopies ε ∈ Green41.coveringCopies ε := Nat.sInf_mem hs
  rw [h] at hn
  refine ⟨realize hn,fun hy => ?_⟩
  obtain ⟨k,hk,hk'⟩ := realize_back hy
  have : j+1 ≤ k := h ▸ (show Green41.minCopies ε ≤ k from Nat.sInf_le hk)
  omega
end Stripe
end

/- The readout. A positive threshold test and a negative test for
one fewer stripe certify the exact answer. -/

noncomputable section
namespace Stripe
open Finset

def win (ε : ℝ) (m j : ℕ) : Prop := yes (j+1) ε m ∧ no j ε m

instance (ε : ℝ) (m j : ℕ) : Decidable (win ε m j) := by
  unfold win yes no
  infer_instance

def score (ε : ℝ) (m : ℕ) : ℕ :=
  ∑ j ∈ range (m+1), if win ε m j then j+1 else 0

def output (ε : ℝ) (m : ℕ) : ℕ :=
  if ∀ i ∈ range m, score ε i = 0 then score ε m else 0

variable {ε : ℝ} {m j : ℕ}

lemma exact_win (he : 0 ≤ ε) (hw : win ε m j) :
    Green41.minCopies ε = j+1 := minimal (positive he hw.1) (negative he hw.2)

lemma score_win (he : 0 ≤ ε) (hw : win ε m j) (hj : j ∈ range (m+1)) :
    score ε m = Green41.minCopies ε := by
  rw [score,sum_eq_single_of_mem j hj,if_pos hw,exact_win he hw]
  intro i _ hi
  exact if_neg fun h => hi (Nat.succ.inj ((exact_win he h).symm.trans (exact_win he hw)))

lemma score_or (he : 0 ≤ ε) (m : ℕ) :
    score ε m = 0 ∨ score ε m = Green41.minCopies ε := by
  by_cases h : ∃ j ∈ range (m+1), win ε m j
  · obtain ⟨j,hj,hw⟩ := h
    exact Or.inr (score_win he hw hj)
  exact Or.inl (sum_eq_zero fun j hj => if_neg fun hw => h ⟨j,hj,hw⟩)

lemma detected (he : 0 ≤ ε) (hj : Green41.minCopies ε = j+1) :
    ∃ m, score ε m ≠ 0 := by
  obtain ⟨hy,hn⟩ := minimal_iff.mp hj
  obtain ⟨l,hl⟩ := eventually_yes he hy
  obtain ⟨k,hk⟩ := eventually_no he hn
  have hw : win ε (l+k+j) j := ⟨hl _ (by omega),hk _ (by omega)⟩
  exact ⟨l+k+j,by rw [score_win he hw (mem_range.mpr (by omega)),hj];omega⟩

theorem series (he : 0 ≤ ε) : Green41.minCopies ε = ∑' m, output ε m := by
  cases hv : Green41.minCopies ε with
  | zero =>
    have hz (m) : score ε m = 0 := (score_or he m).elim id (fun hh => hh.trans hv)
    simp [output,hz]
  | succ j =>
    let S := {m | score ε m ≠ 0}
    let k := sInf S
    have hk : score ε k ≠ 0 := Nat.sInf_mem (show S.Nonempty from detected he hv)
    have hl (i) (hi : i < k) : score ε i = 0 :=
      by_contradiction fun h => hi.not_ge (Nat.sInf_le (s:=S) h)
    rw [tsum_eq_single k]
    · rw [output,if_pos (fun i hi => hl i (mem_range.mp hi))]
      exact hv.symm.trans ((score_or he k).resolve_left hk).symm
    · intro i hi
      rcases lt_or_gt_of_ne hi with h|h
      · simp [output,hl i h]
      · exact if_neg fun hh => hk (hh k (mem_range.mpr h))

end Stripe
end

noncomputable def OMA.answer : ℝ → ℕ := fun ε => ∑' m, Stripe.output ε m

theorem OMA.solution : Green41.green_41.answer = OMA.answer →
    type_of% @Green41.green_41 := by
  intro h ε he
  rw [h]
  exact Stripe.series he.le
