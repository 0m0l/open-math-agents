import OMAStatements.S_mo_441947
import Mathlib

/-!
# Triangles in real-rooted polynomial lobes

For scale A > 1, affine normalization embeds every proposed-family ratio in the
set of general polynomial ratios. If 1 < M ≤ A, keep the same triangle and
exponent. Its height stays admissible while the lobe area increases by a factor
of at most A/M, by the substitution y = Mx/A. Taking M = ⌊A⌋ proves that a
limit at integer scales suffices. The symmetric quartic at A = √2 supplies
an explicit ratio 5/6.

Repeating each outside-root factor j² times at scale jM keeps the triangle and
gives a ratio of at least r/(1+1/M²), uniformly in j and in the original
exponent. Consequently the explicit family has a limiting extremal ratio,
given a uniform upper bound below one. Geometric dominance over arbitrary
lobes is the remaining comparison. The strict uniform upper bound already
has a Lean proof in the statement PR by @strickvl
(https://github.com/lefttosolve2/open-math-agents/pull/129176).
-/

namespace OMA.R_mo_441947_R1

open OMA.S_mo_441947 Set Filter Polynomial
open scoped Interval Topology Polynomial

private lemma shoulder_le_of_chords {F : ℝ → ℝ} {w s : ℝ}
    (hs : 0 ≤ s) (hF : 0 ≤ F s)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ F ((1-t)*w)) :
    shoulder w s ≤ F s := by
  unfold shoulder
  split_ifs with hw
  · apply max_le hF
    by_cases hsw : s ≤ w
    · have h := hline (1-s/w) ⟨by linarith [(div_le_one hw).2 hsw],
          by linarith [div_nonneg hs hw.le]⟩
      rwa [show (1-(1-s/w))*w = s by field_simp; ring] at h
    · linarith [(one_le_div₀ hw).2 (le_of_not_ge hsw)]
  · exact hF

private lemma embed {A : ℝ} (hA : 1 < A) : familyRatios A ⊆ ratios := by
  rintro r ⟨n,l,u,a,h,_,hl,hlu,hu,ha,hh,hleft,hright,rfl⟩
  let D := (u-l)/2
  let c := (u+l)/2
  let g := fun x : ℝ => D*x+c
  let inv := fun y : ℝ => (y-c)/D
  have hd : 0 < D := by dsimp [D]; linarith
  have hg (y : ℝ) : g (inv y) = y := by dsimp [g,inv]; field_simp; ring
  have hgm : StrictMono g := fun _ _ hxy => add_lt_add_left (mul_lt_mul_of_pos_left hxy hd) _
  have gl : g (-1) = l := by dsimp [g,D,c]; ring
  have gu : g 1 = u := by dsimp [g,D,c]; ring
  let z : ℝ[X] := C D * X + C c
  let v : ℝ[X] := C A⁻¹ * z
  let p : ℝ[X] := C h⁻¹ * ((1-z)*(1+z)) * ((1-v)*(1+v))^n
  have hz : z.natDegree ≤ 1 := by dsimp [z]; compute_degree
  have hv : v.natDegree ≤ 1 := by
    dsimp [v]; exact (natDegree_C_mul_le ..).trans hz
  have splitFactors (q : ℝ[X]) (hq : q.natDegree ≤ 1) : ((1-q)*(1+q)).Splits := by
    apply Splits.mul <;> apply Splits.of_natDegree_le_one
    · exact (natDegree_sub_le ..).trans (max_le (by simp) hq)
    · exact (natDegree_add_le ..).trans (max_le (by simp) hq)
  have hp : p.Splits := ((Splits.C _).mul (splitFactors z hz)).mul ((splitFactors v hv).pow _)
  have he (x : ℝ) : p.eval x = family A n (g x) / h := by
    simp [p,z,v,g,family,div_eq_mul_inv]; ring
  have fn {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ family A n x := by
    have h₁ : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith [hx.1])]
    have hs : (x/A)^2 ≤ 1 := by rw [div_pow, div_le_one (by positivity)]; nlinarith
    exact mul_nonneg h₁ (pow_nonneg (by linarith) _)
  have fp {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < family A n x := by
    have h₁ : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]
    have hs : (x/A)^2 < 1 := by rw [div_pow, div_lt_one (by positivity)]; nlinarith
    exact mul_pos h₁ (pow_pos (by linarith) _)
  refine ⟨p, inv a, inv (-1), inv 1, hp, ⟨hgm.le_iff_le.mp ?_,hgm.le_iff_le.mp ?_⟩,
    hgm.le_iff_le.mp ?_, hgm.le_iff_le.mp ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [gl,hg] using ha.1
  · simpa [gu,hg] using ha.2
  · simpa [hg,gl] using hl
  · simpa [hg,gu] using hu
  · simp [he,hg,family]
  · simp [he,hg,family]
  · intro x hx
    rw [he]; exact div_pos (fp ⟨by simpa [hg] using hgm hx.1, by simpa [hg] using hgm hx.2⟩) hh
  · rw [he,hg,le_div_iff₀ hh]; simpa using hleft 1 (by constructor <;> norm_num)
  · intro s hs
    apply shoulder_le_of_chords (F := fun t => p.eval (inv a - t)) hs.1
    · rw [he]; apply div_nonneg _ hh.le; apply fn; constructor
      · rw [← hg (-1)]; exact hgm.monotone (by linarith [hs.2])
      · calc g (inv a - s) ≤ g (inv a) := hgm.monotone (by linarith [hs.1])
             _ ≤ 1 := by rw [hg]; linarith [ha.2]
    · intro t ht
      rw [he,le_div_iff₀ hh]
      apply (hleft t ht).trans_eq
      congr 1
      dsimp [g] at gl ⊢
      have ha' := hg a
      dsimp [g] at ha'
      linear_combination (1-t)*(-gl) + t*(-ha')
  · intro s hs
    apply shoulder_le_of_chords (F := fun t => p.eval (inv a + t)) hs.1
    · rw [he]; apply div_nonneg _ hh.le; apply fn; constructor
      · calc -1 ≤ g (inv a) := by rw [hg]; linarith [ha.1]
             _ ≤ g (inv a + s) := hgm.monotone (by linarith [hs.1])
      · rw [← hg 1]; exact hgm.monotone (by linarith [hs.2])
    · intro t ht
      rw [he,le_div_iff₀ hh]
      apply (hright t ht).trans_eq
      congr 1
      dsimp [g] at gu ⊢
      have ha' := hg a
      dsimp [g] at ha'
      linear_combination (1-t)*(-gu) + t*(-ha')
  · simp_rw [he]
    rw [intervalIntegral.integral_div]
    have hi := intervalIntegral.integral_comp_mul_add (family A n) (a := inv (-1)) (b := inv 1) hd.ne' c
    change (∫ x in inv (-1)..inv 1, family A n (g x)) = D⁻¹ * ∫ x in g (inv (-1))..g (inv 1), family A n x at hi
    rw [hg,hg] at hi
    rw [hi]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]; dsimp [D]; ring

/-- The symmetric quartic admits the full-width tent of height one.
At A = √2 its integral is 6/5. -/
private lemma quartic : (5/6 : ℝ) ∈ familyRatios (Real.sqrt 2) := by
  have sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have ev (x : ℝ) : family (Real.sqrt 2) 1 x = (1-x^2)*(1-x^2/2) := by
    simp [family,div_pow,sq]
  have line {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      1-x ≤ (1-x^2)*(1-x^2/2) := by
    have e : 0 ≤ 2-x*(1+x) := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 2+x by linarith [hx.1])]
    nlinarith [mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) e]
  refine ⟨1,-1,1,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by constructor <;> norm_num,by norm_num,?_,?_,?_⟩
  · intro t ht
    rw [ev]
    convert line (x := 1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ using 1 <;> ring
  · intro t ht
    rw [ev]
    convert line (x := 1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ using 1 <;> ring
  · have poly (x : ℝ) : family (Real.sqrt 2) 1 x = (1 - (3/2)*x^2) + (1/2)*x^4 := by rw [ev]; ring
    simp_rw [poly]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · norm_num [intervalIntegral.integral_const, integral_pow]
    all_goals apply Continuous.intervalIntegrable; fun_prop

private lemma fam_nonneg {A x : ℝ} (hA : 1 < A) (hx : x ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    0 ≤ family A n x := by
  have h : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith [hx.1])]
  have h' : (x/A)^2 ≤ 1 := by rw [div_pow, div_le_one (by positivity)]; nlinarith
  exact mul_nonneg h (pow_nonneg (by linarith) _)

private lemma transfer {M A k r : ℝ} (hM : 1 < M) (hA : 1 < A)
    (hk : 0 < k) (hk1 : k ≤ 1)
    (hyp : ∀ n : ℕ, 0 < n → ∃ j : ℕ, 0 < j ∧
      (∀ ⦃x : ℝ⦄, x ∈ Icc (-1:ℝ) 1 → family M n x ≤ family A j x) ∧
      (∀ ⦃x : ℝ⦄, x ∈ Icc (-1:ℝ) 1 → family A j x ≤ family M n (k*x)))
    (hr : r ∈ familyRatios M) : ∃ s ∈ familyRatios A, k*r ≤ s := by
  obtain ⟨n,l,u,a,h,hn,hl,hlu,hu,ha,hh,htl,htr,rfl⟩ := hr
  obtain ⟨j,hj,mono,stretch⟩ := hyp n hn
  have cont (B : ℝ) (j : ℕ) : Continuous (family B j) := by unfold family; fun_prop
  have ipos (B : ℝ) (j : ℕ) (hb : 1 < B) : 0 < ∫ x in (-1 : ℝ)..1, family B j x := by
    apply intervalIntegral.integral_pos (by norm_num) (cont B j).continuousOn
    · intro x hx; exact fam_nonneg hb ⟨hx.1.le,hx.2⟩ j
    · exact ⟨0,by constructor <;> norm_num,by simp [family]⟩
  have icomp : k*(∫ x in (-1 : ℝ)..1, family A j x) ≤ ∫ x in (-1 : ℝ)..1, family M n x := by
    calc
      _ ≤ k*(∫ x in (-1 : ℝ)..1, family M n (k*x)) := by
        apply mul_le_mul_of_nonneg_left _ hk.le
        exact intervalIntegral.integral_mono_on (by norm_num) ((cont A j).intervalIntegrable ..)
          (((cont M n).comp (continuous_const.mul continuous_id)).intervalIntegrable ..) (fun x hx => stretch hx)
      _ = ∫ x in -k..k, family M n x := by
        simp [intervalIntegral.integral_comp_mul_left _ hk.ne', hk.ne']
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) hk1 _ ((cont M n).intervalIntegrable ..)
        apply (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        exact MeasureTheory.ae_of_all _ (fun x hx => fam_nonneg hM ⟨hx.1.le,hx.2⟩ n)
  have chord {b : ℝ} (hb : b ∈ Icc (-1 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      (1-t)*b+t*a ∈ Icc (-1 : ℝ) 1 := by
    have ha' : a ∈ Icc (-1 : ℝ) 1 := ⟨hl.trans ha.1,ha.2.trans hu⟩
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 1+b by linarith [hb.1]),
        mul_nonneg ht.1 (show 0 ≤ 1+a by linarith [ha'.1])]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hb.2),mul_nonneg ht.1 (sub_nonneg.mpr ha'.2)]
  refine ⟨_,⟨j,l,u,a,h,hj,hl,hlu,hu,ha,hh,fun t ht => (htl t ht).trans
    (mono (chord ⟨hl,hlu.le.trans hu⟩ ht)),fun t ht => (htr t ht).trans
    (mono (chord ⟨hl.trans hlu.le,hu⟩ ht)),rfl⟩,?_⟩
  rw [← mul_div_assoc, div_le_div_iff₀ (ipos M n hM) (ipos A j hA)]
  have H := mul_le_mul_of_nonneg_left icomp (show 0 ≤ (u-l)*h/2 by positivity)
  linarith only [H]

private lemma scale_transfer {M A r : ℝ} (hM : 1 < M) (hMA : M ≤ A)
    (hr : r ∈ familyRatios M) : ∃ s ∈ familyRatios A, M/A*r ≤ s := by
  have hA := hM.trans_le hMA
  let k := M/A
  have hk : 0 < k := div_pos (by linarith) (by linarith)
  have hk1 : k ≤ 1 := (div_le_one (by linarith : 0 < A)).mpr hMA
  apply transfer hM hA hk hk1 _ hr
  intro n hn
  have hsq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : x^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith [hx.1])]
  have nonneg_base {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
      0 ≤ 1-(x/M)^2 := by
    rw [div_pow]; have := (div_le_one (show 0 < M^2 by positivity)).mpr (show x^2 ≤ M^2 by nlinarith [hsq hx]); linarith
  have mono {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : family M n x ≤ family A n x := by
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hsq hx))
    apply pow_le_pow_left₀ (nonneg_base hx)
    simp only [div_pow, sub_le_sub_iff_left]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have stretch {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : family A n x ≤ family M n (k*x) := by
    have eq : k*x/M = x/A := by dsimp [k]; field_simp
    unfold family
    rw [eq]
    apply mul_le_mul_of_nonneg_right
    · rw [mul_pow]; nlinarith [mul_nonneg (show 0 ≤ 1-k^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (show 0 ≤ 1+k by linarith)]) (sq_nonneg x)]
    · apply pow_nonneg; rw [div_pow]
      have := (div_le_one (show 0 < A^2 by positivity)).mpr (show x^2 ≤ A^2 by nlinarith [hsq hx])
      linarith
  exact ⟨n,hn,@mono,@stretch⟩

/-- Repeating the outside-root factors j² times at scale jM keeps the old
triangle and increases the area by a factor at most 1 + 1/M². -/
private lemma repeat_transfer {M r : ℝ} (hM : 1 < M) (j : ℕ) (hj : 0 < j)
    (hr : r ∈ familyRatios M) :
    ∃ s ∈ familyRatios ((j:ℝ)*M), (1+(1/M)^2)⁻¹*r ≤ s := by
  let k := (1+(1/M)^2)⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : k ≤ 1 := by dsimp [k]; apply inv_le_one_of_one_le₀; nlinarith [sq_nonneg (1/M)]
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hA : 1 < (j:ℝ)*M := by nlinarith
  apply transfer hM hA hk hk1 _ hr
  intro n hn
  let N := j^2
  have hN : 0 < (N:ℝ) := by dsimp [N]; positivity
  refine ⟨N*n,Nat.mul_pos (by dsimp [N]; positivity) hn,?_,?_⟩
  all_goals intro x hx
  all_goals
    let t := (x/M)^2
    have ht : 0 ≤ t := sq_nonneg _
    have hx2 : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith [hx.1])]
    have htm : t ≤ (1/M)^2 := by dsimp [t]; simp only [div_pow,one_pow]; exact div_le_div_of_nonneg_right hx2 (sq_nonneg M)
    have ht1 : t ≤ 1 := by dsimp [t]; rw [div_pow,div_le_one (by positivity)]; nlinarith
    have hNs : (x/((j:ℝ)*M))^2 = t/N := by dsimp [N,t]; push_cast; ring
    have hN1 : 1 ≤ (N:ℝ) := by dsimp [N]; push_cast; nlinarith
    have hy : 0 ≤ t/N := by positivity
    have hy1 : t/N ≤ 1 := (div_le_one hN).mpr (ht1.trans hN1)
    unfold family
    rw [hNs,pow_mul]
  · apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply pow_le_pow_left₀ (by linarith : 0 ≤ 1-t)
    have h := one_add_mul_le_pow (show -2 ≤ -(t/N) by linarith) N
    rw [show 1+ -(t/N) = 1-t/N by ring] at h
    simpa [mul_div_cancel₀, hN.ne', mul_neg, mul_div_cancel_left₀, sub_eq_add_neg, mul_div_assoc'] using h
  · have hbern := one_add_mul_le_pow (show -2 ≤ t/N by linarith) N
    have hnum : (N:ℝ)*(t/N) = t := by field_simp
    rw [hnum] at hbern
    have hprod : (1-t/N)^N * (1+t/N)^N ≤ 1 := by
      rw [← mul_pow]
      apply pow_le_one₀ (mul_nonneg (by linarith) (by linarith))
      nlinarith [sq_nonneg (t/N)]
    have hrec : (1-t/N)^N ≤ 1/(1+t) := by
      apply (le_div_iff₀ (by linarith)).mpr
      exact (mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) N)).trans hprod
    have hkt : k*(1+t) ≤ 1 := by
      dsimp [k]; rw [← div_eq_inv_mul, div_le_one (by positivity)]; linarith
    have hkt2 : k^2*(1+t) ≤ 1 := by
      calc
        _ ≤ k*(1+t) := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hk1)]) (by linarith)
        _ ≤ 1 := hkt
    have hcomp : 1/(1+t) ≤ 1-k^2*t := by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith [mul_nonneg ht (sub_nonneg.mpr hkt2)]
    have hxcomp : 1-x^2 ≤ 1-(k*x)^2 := by
      rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-k^2 by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hk1)])]
    rw [show (k*x/M)^2 = k^2*t by dsimp [t]; ring]
    apply mul_le_mul hxcomp (pow_le_pow_left₀ (pow_nonneg (by linarith) N) (hrec.trans hcomp) n)
      (by positivity) (by linarith)

private lemma persist {M r v : ℝ} (hM : 1 < M) (hr : r ∈ familyRatios M)
    (hv : v < (1+(1/M)^2)⁻¹*r) :
    ∀ᶠ A : ℝ in atTop, ∃ s ∈ familyRatios A, v < s := by
  let w := (1+(1/M)^2)⁻¹*r
  have hM0 : 0 < M := by linarith
  have hD : Tendsto (fun A : ℝ => A / M) atTop atTop :=
    tendsto_id.atTop_div_const hM0
  have ratio : Tendsto (fun A : ℝ => (⌊A/M⌋₊ : ℝ)*M/A*w) atTop (𝓝 w) := by
    have h := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hD).mul_const w
    simpa [Function.comp_def,div_div_eq_mul_div] using h
  filter_upwards [(tendsto_order.mp ratio).1 v hv, (tendsto_nat_floor_atTop.comp hD).eventually
    (eventually_ge_atTop 1),eventually_gt_atTop (0:ℝ)] with A hlo hj hA0
  let j := ⌊A/M⌋₊
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hB : 1 < (j:ℝ)*M := by nlinarith
  have hBA : (j:ℝ)*M ≤ A := (le_div_iff₀ hM0).mp (Nat.floor_le (div_nonneg hA0.le hM0.le))
  obtain ⟨s,hs,hws⟩ := repeat_transfer hM j hj hr
  obtain ⟨s',hs',hss⟩ := scale_transfer hB hBA hs
  refine ⟨s',hs',(hlo.trans_le ?_).trans_le hss⟩
  exact mul_le_mul_of_nonneg_left hws (by positivity)

private lemma family_limit (hbound : ∃ b : ℝ, b < 1 ∧ ∀ r ∈ ratios, r ≤ b) :
    ∃ C : ℝ, C < 1 ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop, (∀ s ∈ familyRatios (m : ℝ), s ≤ C+ε) ∧
      ∃ s ∈ familyRatios (m : ℝ), C-ε < s := by
  obtain ⟨b,hb,hbound⟩ := hbound
  let S := {v : ℝ | ∀ᶠ m : ℕ in atTop, ∃ s ∈ familyRatios (m:ℝ), v < s}
  have hM : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have h0 : 0 ∈ S := tendsto_natCast_atTop_atTop.eventually (persist hM quartic (v := 0) (by positivity))
  have ub (v : ℝ) (hv : v ∈ S) : v ≤ b := by
    obtain ⟨m,⟨s,hs,hvs⟩,hm⟩ := (hv.and (eventually_ge_atTop 2)).exists
    exact hvs.le.trans (hbound s (embed (by exact_mod_cast (show 1 < m by omega)) hs))
  have bdd : BddAbove S := ⟨b,ub⟩
  let C := sSup S
  refine ⟨C,(csSup_le ⟨0,h0⟩ ub).trans_lt hb,?_⟩
  intro ε he
  have hhigh : ∀ᶠ m : ℕ in atTop, ∀ s ∈ familyRatios (m:ℝ), s ≤ C+ε := by
    have hlim : Tendsto (fun m : ℕ => (1+(1/(m:ℝ))^2)⁻¹*(C+ε)) atTop (𝓝 (C+ε)) := by
      have hz' : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h := ((tendsto_const_nhds (x := (1:ℝ))).add (hz'.pow 2)).inv₀ (by norm_num)
      simpa using h.mul_const (C+ε)
    filter_upwards [(tendsto_order.mp hlim).1 (C+ε/2) (by linarith),
      eventually_ge_atTop 2] with m hlarge hm
    intro s hs
    by_contra! hbad
    have hstrict : C+ε/2 < (1+(1/(m:ℝ))^2)⁻¹*s :=
      hlarge.trans_le (mul_le_mul_of_nonneg_left hbad.le (by positivity))
    have hmem : C+ε/2 ∈ S := tendsto_natCast_atTop_atTop.eventually
      (persist (by exact_mod_cast (show 1 < m by omega)) hs hstrict)
    have := le_csSup bdd hmem
    change C+ε/2 ≤ C at this
    linarith
  obtain ⟨v,hv,hv'⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨0,h0⟩)
    (show C-ε < C by linarith)
  filter_upwards [hhigh, hv] with m hu hl
  obtain ⟨s,hs,hvs⟩ := hl
  exact ⟨hu,s,hs,hv'.trans hvs⟩

/-- The explicit family's best ratio converges as its real scale tends to infinity.
Only a uniform gap below one is used here. No comparison to a general triangle is
needed to establish convergence. -/
theorem family_real_limit (h : ∃ b : ℝ, b < 1 ∧ ∀ r ∈ ratios, r ≤ b) :
    ∃ C : ℝ, C < 1 ∧ Tendsto (fun A => sSup (familyRatios A)) atTop (𝓝 C) := by
  obtain ⟨C,hC,hm⟩ := family_limit h
  obtain ⟨b,_,hu⟩ := h
  have bdd : BddAbove ratios := ⟨_,hu⟩
  refine ⟨C,hC,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro z hz
    let v := (C+z)/2
    have low := (tendsto_nat_floor_atTop (α := ℝ)).eventually (hm (C-v) (by dsimp [v]; linarith))
    have hratio : Tendsto (fun A : ℝ => (⌊A⌋₊ : ℝ)/A*v) atTop (𝓝 v) := by
      simpa using (tendsto_nat_floor_div_atTop (R := ℝ)).mul_const v
    filter_upwards [low, (tendsto_order.mp hratio).1 z (show z < v by dsimp [v]; linarith),
      (tendsto_nat_floor_atTop (α := ℝ)).eventually (eventually_ge_atTop 2), eventually_gt_atTop (1:ℝ)] with A hm' hlt hf hA
    obtain ⟨s,hs,hvs⟩ := hm'.2
    have hf1 : (1:ℝ) < ⌊A⌋₊ := by exact_mod_cast (show 1 < ⌊A⌋₊ by omega)
    obtain ⟨s',hs',hle⟩ := scale_transfer hf1 (Nat.floor_le (by linarith : 0 ≤ A)) hs
    exact ((hlt.trans_le (mul_le_mul_of_nonneg_left (show v ≤ s by linarith) (by positivity))).trans_le hle).trans_le (le_csSup (bdd.mono (embed hA)) hs')
  · intro z hz
    let v := (C+z)/2
    have hv : C < v := by dsimp [v]; linarith
    have hvz : v < z := by dsimp [v]; linarith
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hm (v-C) (by linarith))
    have hlim : Tendsto (fun A : ℝ => (1+(1/A)^2)⁻¹*((v+z)/2)) atTop (𝓝 ((v+z)/2)) := by
      have hh := ((tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero.pow 2)).inv₀ (by norm_num)
      simpa [one_div] using hh.mul_const ((v+z)/2)
    have hpos : 0 ≤ C := by
      by_contra! hc
      obtain ⟨m,h1,h2⟩ := ((hm (-C/2) (by linarith)).and (eventually_ge_atTop 2)).exists
      obtain ⟨s,hs,_⟩ := h1.2
      obtain ⟨n,l,u,a,h,hn,hl,hlu,hu,ha,hh,_,_,rfl⟩ := hs
      have H := h1.1 _ ⟨n,l,u,a,h,hn,hl,hlu,hu,ha,hh,by assumption,by assumption,rfl⟩
      have hm1 : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
      have hi := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (by norm_num : (-1:ℝ) ≤ 1) (fun x hx => fam_nonneg hm1 hx n)
      have hh' : 0 ≤ ((u-l)*h/2)/(∫ x in (-1:ℝ)..1, family m n x) := by positivity
      linarith
    filter_upwards [(tendsto_order.mp hlim).1 v (by linarith), eventually_gt_atTop (1:ℝ)] with A hlarge hA
    by_cases hn : (familyRatios A).Nonempty
    · refine (csSup_le hn ?_).trans_lt (show (v+z)/2 < z by linarith)
      intro s hs
      by_contra! hbad
      have hstrict : v < (1+(1/A)^2)⁻¹*s := hlarge.trans_le (mul_le_mul_of_nonneg_left hbad.le (by positivity))
      have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (persist hA hs hstrict)
      obtain ⟨m,⟨s',hs',hv'⟩,hm'⟩ := (he.and (eventually_ge_atTop N)).exists
      linarith [(hN m hm').1 s' hs']
    · rw [not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty]; linarith

/-- A uniform positive uncovered fraction for general real-rooted polynomial
lobes. The statement PR by @strickvl provides a Lean proof of this bound. -/
def H1 : Prop := ∃ b : ℝ, b < 1 ∧ ∀ r ∈ ratios, r ≤ b

/-- Geometric comparison. Each admissible polynomial triangle is matched up to
arbitrary loss at arbitrarily large integer scales in the explicit family.
The matching scales may depend on the triangle. -/
def H2 : Prop := ∀ r ∈ ratios, ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ m : ℕ, N ≤ m ∧ ∃ s ∈ familyRatios (m : ℝ), r-ε < s

theorem main : H1 → H2 → type_of% @OMA.S_mo_441947.main := by
  intro hgap hgeom
  obtain ⟨C,hC,hlim⟩ := family_real_limit hgap
  obtain ⟨b,_,hb⟩ := hgap
  have bdd : BddAbove ratios := ⟨b,hb⟩
  have hM : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have mem := embed hM quartic
  have pos : 0 ≤ sSup ratios := (show (0 : ℝ) ≤ 5/6 by norm_num).trans (le_csSup bdd mem)
  have hle : C ≤ sSup ratios := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (1:ℝ)] with A hA
    by_cases hn : (familyRatios A).Nonempty
    · exact csSup_le hn (fun x hx => le_csSup bdd (embed hA hx))
    · rw [not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]; exact pos
  have hge : sSup ratios ≤ C := by
    apply csSup_le ⟨_,mem⟩
    intro r hr
    by_contra! h
    have he : 0 < (r-C)/3 := by linarith
    have hi := hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hi).2 (C+(r-C)/3) (by linarith))
    obtain ⟨m,hm,s,hs,hl⟩ := hgeom r hr _ he (max N 2)
    have hm1 : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hu := le_csSup (bdd.mono (embed hm1)) hs
    have ht : sSup (familyRatios (m:ℝ)) < C+(r-C)/3 := hN m (le_trans (le_max_left ..) hm)
    linarith
  rw [le_antisymm hge hle]
  exact ⟨hC,hlim⟩

end OMA.R_mo_441947_R1
