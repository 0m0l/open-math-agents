import OMAStatements.S_mo_419047
import Mathlib

/-!
A regular polygon agrees with its inscribed and circumscribed disks away from
the intervening annulus. Fix both disk traces on a finite sample. If at least
two points lie in the annulus, choose a reference annulus whose radius is at
most twice that of every annulus containing those points, and normalize its
radius to one.

Split the remaining points by which side of the line of centers they lie on.
For each half, directions from the moving center stay within a constant
multiple of the angular spacing either of a common direction or of the
reference directions rotated by a common angle. The former estimate applies
when the centers are separated by at least one quarter of the reference
radius. The latter estimate uses the small displacement of the center.

A fixed window of 401 facet directions per point therefore contains a closest
facet. After factoring out a shared rotation on each half, each window test
is linear in five features. Disk traces use four features each, and the split
uses two. The number of traces on m points is bounded by a constant times
(m + 1)^20, uniformly in the number of polygon sides.
-/

open Finset Set Filter
open scoped Topology BigOperators
open OMA.S_mo_419047

private noncomputable def linearPatterns {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (F : ι → (Fin d → ℝ)) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun T => ∃ L : (Fin d → ℝ) →ₗ[ℝ] ℝ,
    ∀ i, i ∈ T ↔ L (F i) ≤ 0

private theorem mem_linearPatterns {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {F : ι → (Fin d → ℝ)} {T : Finset ι} :
    T ∈ linearPatterns F ↔ ∃ L : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ i, i ∈ T ↔ L (F i) ≤ 0 := by
  simp [linearPatterns]

private theorem linear_shattered_independent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (F : ι → (Fin d → ℝ)) {S : Finset ι} (hS : (linearPatterns F).Shatters S) :
    LinearIndependent ℝ (fun i : S => F i) := by
  classical
  rw [linearIndependent_iff']
  intro T g hg i hi
  by_contra hgi
  let a (j : S) := (g i)⁻¹ * g j
  have ha : ∑ j ∈ T, a j • F j = 0 := by
    simp only [a, mul_smul, ← smul_sum, hg, smul_zero]
  have hai : a i = 1 := inv_mul_cancel₀ hgi
  let D := (T.filter fun j => a j ≤ 0).map (Function.Embedding.subtype fun j => j ∈ S)
  have hD : D ⊆ S := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
    exact k.2
  obtain ⟨P, hP, hPD⟩ := hS hD
  obtain ⟨L, hL⟩ := mem_linearPatterns.mp hP
  have hsign (j : S) (hj : j ∈ T) : L (F j) ≤ 0 ↔ a j ≤ 0 := by
    have hp : (j : ι) ∈ P ↔ (j : ι) ∈ D := by
      have hh := Finset.ext_iff.mp hPD (j : ι)
      simpa only [Finset.mem_inter, j.2, true_and] using hh
    rw [← hL, hp]
    simp only [D, Finset.mem_map, Function.Embedding.subtype_apply, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, hk'⟩
      have : k = j := Subtype.ext hk'
      exact this ▸ hk.2
    · intro h
      exact ⟨j, ⟨hj, h⟩, rfl⟩
  have hz := congrArg L ha
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hz
  have hnn : ∀ j ∈ T, 0 ≤ a j * L (F j) := by
    intro j hj
    by_cases hj' : a j ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos hj' ((hsign j hj).mpr hj')
    · exact mul_nonneg (le_of_lt (lt_of_not_ge hj')) (le_of_lt (lt_of_not_ge fun h =>
        hj' ((hsign j hj).mp h)))
  have hip : 0 < L (F i) := by
    apply lt_of_not_ge
    intro h
    have := (hsign i hi).mp h
    rw [hai] at this
    norm_num at this
  have hp := Finset.sum_lt_sum (f := fun _ : S => (0 : ℝ)) hnn
    ⟨i, hi, by rw [hai, one_mul]; exact hip⟩
  simp only [Finset.sum_const_zero] at hp
  linarith

private theorem linearPatterns_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (F : ι → (Fin d → ℝ)) : (linearPatterns F).card ≤
    (d+1)*(Fintype.card ι+1)^d := by
  classical
  let P := linearPatterns F
  have hv : P.vcDim ≤ d := by
    unfold Finset.vcDim
    apply Finset.sup_le
    intro S hS
    have hi := linear_shattered_independent F (Finset.mem_shatterer.mp hS)
    simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      using hi.fintype_card_le_finrank
  refine (Finset.card_le_card_shatterer P).trans Finset.card_shatterer_le_sum_vcDim |>.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.Iic P.vcDim, (Fintype.card ι+1)^d := by
      apply Finset.sum_le_sum
      intro j hj
      have hjd : j ≤ d := (Finset.mem_Iic.mp hj).trans hv
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) hjd))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Iic]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hv)


/- Normalized complex directions and a chord estimate on a unit semicircle. -/

private noncomputable def unitDirection (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private theorem unitDirection_norm {z : ℂ} (hz : z ≠ 0) : ‖unitDirection z‖ = 1 := by
  rw [unitDirection, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

private theorem unitDirection_mul (z w : ℂ) :
    unitDirection (z*w) = unitDirection z * unitDirection w := by
  simp only [unitDirection, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

private theorem unitDirection_decomp (z : ℂ) :
    (‖z‖ : ℂ) * unitDirection z = z := by
  by_cases hz : z = 0
  · simp [hz]
  have h : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  unfold unitDirection
  field_simp [h]

private theorem unitDirection_near (z : ℂ) (hz : z ≠ 0) :
    ‖z-unitDirection z‖ = |‖z‖-1| := by
  have he : z-unitDirection z = ((‖z‖ : ℂ)-1) * unitDirection z := by
    rw [sub_mul, unitDirection_decomp, one_mul]
  rw [he, norm_mul, unitDirection_norm hz, mul_one, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem unitDirection_dist {z w : ℂ} (hw : w ≠ 0) {b : ℝ}
    (hb : 0 < b) (hzb : b ≤ ‖z‖) :
    ‖unitDirection z-unitDirection w‖ ≤ 2*‖z-w‖/b := by
  have hz : 0 < ‖z‖ := hb.trans_le hzb
  have hcz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hnum : unitDirection z-unitDirection w =
      ((z-w)+((‖w‖ : ℂ)-(‖z‖ : ℂ))*unitDirection w)/(‖z‖ : ℂ) := by
    rw [eq_div_iff hcz, sub_mul, mul_comm (unitDirection z), unitDirection_decomp,
      sub_mul, unitDirection_decomp]
    ring
  rw [hnum, norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le]
  have hp : ‖(z-w)+((‖w‖ : ℂ)-(‖z‖ : ℂ))*unitDirection w‖ ≤ 2*‖z-w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      unitDirection_norm hw, mul_one]
    have h := abs_norm_sub_norm_le w z
    rw [norm_sub_rev] at h
    linarith
  exact (div_le_div_of_nonneg_right hp hz.le).trans
    (div_le_div_of_nonneg_left (by positivity) hb hzb)

private def dot (u z : ℂ) : ℝ := ((starRingEnd ℂ) u * z).re

private theorem dot_sub (u z w : ℂ) : dot u (z-w) = dot u z-dot u w := by
  rw [dot, mul_sub, Complex.sub_re]
  rfl

private theorem dot_abs_le {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) : |dot u z| ≤ ‖z‖ := by
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj, hu, one_mul])

private theorem sq_dist_identity (c p q : ℂ) :
    2*dot c (p-q) = ‖p‖^2-‖q‖^2-(‖p-c‖^2-‖q-c‖^2) := by
  simp only [dot, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem dot_unit (c z : ℂ) :
    dot (unitDirection c) z = dot c z / ‖c‖ := by
  have he : (starRingEnd ℂ) (unitDirection c) =
      (starRingEnd ℂ) c * ((‖c‖ : ℂ)⁻¹) := by simp [unitDirection, div_eq_mul_inv]
  rw [dot, he, mul_right_comm, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  rfl

private theorem chord_of_strip {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hside : (0 ≤ u.im ∧ 0 ≤ v.im) ∨ (u.im ≤ 0 ∧ v.im ≤ 0)) :
    ‖u-v‖^2 ≤ 4*|u.re-v.re| := by
  have hre₁ := Complex.abs_re_le_norm u
  have hre₂ := Complex.abs_re_le_norm v
  rw [hu] at hre₁
  rw [hv] at hre₂
  have h0 : |u.re-v.re| ≤ 2 := by
    have ht := abs_sub_le u.re 0 v.re
    simp only [sub_zero, zero_sub, abs_neg] at ht
    linarith
  have hr₁ : u.re^2+u.im^2=1 := by
    have hs := Complex.sq_norm u
    rw [hu, Complex.normSq_apply] at hs
    nlinarith
  have hr₂ : v.re^2+v.im^2=1 := by
    have hs := Complex.sq_norm v
    rw [hv, Complex.normSq_apply] at hs
    nlinarith
  have him : (u.im-v.im)^2 ≤ |u.im^2-v.im^2| := by
    rcases hside with hside|hside
    · rcases le_total v.im u.im with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hside.2 h 2))]
        nlinarith [mul_nonneg hside.2 (sub_nonneg.mpr h)]
      · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hside.1 h 2))]
        nlinarith [mul_nonneg hside.1 (sub_nonneg.mpr h)]
    · rcases le_total v.im u.im with h | h
      · have hx : 0 ≤ -u.im * (u.im-v.im) :=
          mul_nonneg (neg_nonneg.mpr hside.1) (sub_nonneg.mpr h)
        have hy : v.im^2 ≥ u.im^2 := by nlinarith [sq_nonneg (u.im-v.im)]
        rw [abs_of_nonpos (sub_nonpos.mpr hy)]
        nlinarith
      · have hx : 0 ≤ -v.im * (v.im-u.im) :=
          mul_nonneg (neg_nonneg.mpr hside.2) (sub_nonneg.mpr h)
        have hy : u.im^2 ≥ v.im^2 := by nlinarith [sq_nonneg (v.im-u.im)]
        rw [abs_of_nonneg (sub_nonneg.mpr hy)]
        nlinarith
  have hs : |u.im^2-v.im^2| ≤ 2*|u.re-v.re| := by
    rw [show u.im^2-v.im^2 = (v.re-u.re)*(v.re+u.re) by nlinarith,
      abs_mul, abs_sub_comm v.re u.re]
    have ht := (abs_add_le v.re u.re).trans (add_le_add hre₂ hre₁)
    linarith [mul_le_mul_of_nonneg_left ht (abs_nonneg (u.re-v.re))]
  have hsq : (u.re-v.re)^2 ≤ 2*|u.re-v.re| := by
    have hh := mul_le_mul_of_nonneg_left h0 (abs_nonneg (u.re-v.re))
    nlinarith only [hh, sq_abs (u.re-v.re)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith


/- Intersection estimates for annuli with different centers. -/

private def NearBoundary (e : ℝ) (c : ℂ) (r : ℝ) (z : ℂ) : Prop :=
  r/2 ≤ ‖z-c‖ ∧ ‖z-c‖ ≤ r ∧ r^2-‖z-c‖^2 ≤ e^2*r^2

private def upperHalf (u p : ℂ) : Prop := 0 ≤ ((starRingEnd ℂ) u * p).im

private theorem shell_unit_near {e : ℝ} {z : ℂ} (hz : NearBoundary e 0 1 z) :
    ‖z-unitDirection z‖ ≤ e^2 := by
  unfold NearBoundary at hz
  simp only [sub_zero, one_pow, mul_one] at hz
  have h0 : z ≠ 0 := by
    intro h
    norm_num [h] at hz
  rw [unitDirection_near z h0, abs_of_nonpos (sub_nonpos.mpr hz.2.1)]
  nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz.2.1)]

private theorem upperHalf_unit_iff (u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    upperHalf u (unitDirection z) ↔ upperHalf u z := by
  have he : (starRingEnd ℂ) u * unitDirection z =
      ((starRingEnd ℂ) u * z) * ((‖z‖ : ℂ)⁻¹) := by simp [unitDirection, div_eq_mul_inv, mul_assoc]
  rw [upperHalf, he, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add, mul_nonneg_iff_of_pos_right
      (inv_pos.mpr (norm_pos_iff.mpr hz))]
  rfl

private theorem shell_sub_sq_abs {e r : ℝ} {c p q : ℂ}
    (hp : NearBoundary e c r p) (hq : NearBoundary e c r q) :
    |‖p-c‖^2-‖q-c‖^2| ≤ e^2*r^2 := by
  have hnp : ‖p-c‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) hp.2.1 2
  have hnq : ‖q-c‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) hq.2.1 2
  rw [abs_sub_le_iff]
  constructor <;> linarith [hp.2.2, hq.2.2]

private theorem shell_chord {e r : ℝ} {c p q : ℂ} (hc : c ≠ 0)
    (hp0 : NearBoundary e 0 1 p) (hq0 : NearBoundary e 0 1 q)
    (hp : NearBoundary e c r p) (hq : NearBoundary e c r q)
    (hside : upperHalf (unitDirection c) p ↔ upperHalf (unitDirection c) q) :
    ‖p-q‖ ≤ 2*e^2 + 2*Real.sqrt (e^2 * (2+(1+r^2)/(2*‖c‖))) := by
  let u := unitDirection c
  have hu : ‖u‖ = 1 := unitDirection_norm hc
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hp' : p ≠ 0 := by
    intro h
    have hh := hp0.1
    norm_num [h] at hh
  have hq' : q ≠ 0 := by
    intro h
    have hh := hq0.1
    norm_num [h] at hh
  have hbound := shell_sub_sq_abs hp hq
  have hbound₀ := shell_sub_sq_abs hp0 hq0
  simp only [sub_zero, one_pow, mul_one] at hbound₀
  have hband : |dot u (p-q)| ≤ e^2*(1+r^2)/(2*‖c‖) := by
    dsimp [u]
    rw [dot_unit, abs_div, abs_of_pos hc', ← div_div]
    apply div_le_div_of_nonneg_right _ hc'.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h : |2*dot c (p-q)| ≤ e^2*(1+r^2) := by
      rw [sq_dist_identity]
      refine (abs_sub_le _ 0 _).trans ?_
      simp only [sub_zero, zero_sub, abs_neg]
      nlinarith
    rwa [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), mul_comm 2] at h
  have hpnear := shell_unit_near hp0
  have hqnear := shell_unit_near hq0
  let β : ℝ := e^2*(2+(1+r^2)/(2*‖c‖))
  have hbeta : 0 ≤ β := by positivity
  have hproj : |dot u (unitDirection p-unitDirection q)| ≤ β := by
    rw [dot_sub]
    have hl := abs_sub_le (dot u (unitDirection p)) (dot u p) (dot u (unitDirection q))
    have hr := abs_sub_le (dot u p) (dot u q) (dot u (unitDirection q))
    have h₁ : |dot u (unitDirection p)-dot u p| ≤ e^2 := by
      rw [← dot_sub]
      exact (dot_abs_le hu _).trans (by rwa [norm_sub_rev])
    have h₂ : |dot u q-dot u (unitDirection q)| ≤ e^2 := by
      rw [← dot_sub]
      exact (dot_abs_le hu _).trans hqnear
    rw [dot_sub] at hband
    dsimp [β]
    have hh : e^2*(2+(1+r^2)/(2*‖c‖)) = 2*e^2 + e^2*(1+r^2)/(2*‖c‖) := by ring
    rw [hh]
    linarith
  let v := (starRingEnd ℂ) u * unitDirection p
  let w := (starRingEnd ℂ) u * unitDirection q
  have hv : ‖v‖ = 1 := by simp [v, hu, unitDirection_norm hp']
  have hw : ‖w‖ = 1 := by simp [w, hu, unitDirection_norm hq']
  have hvw : (0 ≤ v.im ∧ 0 ≤ w.im) ∨ (v.im ≤ 0 ∧ w.im ≤ 0) := by
    have hs : 0 ≤ v.im ↔ 0 ≤ w.im :=
      (upperHalf_unit_iff u hp').trans (hside.trans (upperHalf_unit_iff u hq').symm)
    by_cases hv₀ : 0 ≤ v.im
    · exact Or.inl ⟨hv₀, hs.mp hv₀⟩
    · exact Or.inr ⟨le_of_not_ge hv₀, le_of_not_ge (fun hw₀ => hv₀ (hs.mpr hw₀))⟩
  have hs := chord_of_strip hv hw hvw
  have hvwe : ‖v-w‖ = ‖unitDirection p-unitDirection q‖ := by
    dsimp [v, w]
    rw [← mul_sub, norm_mul, Complex.norm_conj, hu, one_mul]
  have hproj' : |v.re-w.re| ≤ β := by
    rw [dot_sub] at hproj
    exact hproj
  have hsq : ‖unitDirection p-unitDirection q‖ ^ 2 ≤ 4*β := by
    rw [hvwe] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hproj' (by norm_num))
  have hroot : ‖unitDirection p-unitDirection q‖ ≤ 2*Real.sqrt β := by
    have hsq' := Real.sq_sqrt hbeta
    by_contra! h
    have hw₀ : 0 < ‖unitDirection p-unitDirection q‖ + 2*Real.sqrt β := by
      nlinarith [Real.sqrt_nonneg β]
    nlinarith [mul_pos (sub_pos.mpr h) hw₀]
  calc
    _ ≤ ‖p-unitDirection p‖ + ‖unitDirection p-q‖ := by
      simpa only [dist_eq_norm] using dist_triangle p (unitDirection p) q
    _ ≤ ‖p-unitDirection p‖ + (‖unitDirection p-unitDirection q‖ + ‖unitDirection q-q‖) :=
      add_le_add (le_refl _) (by
        simpa only [dist_eq_norm] using dist_triangle (unitDirection p) (unitDirection q) q)
    _ ≤ _ := by rw [norm_sub_rev (unitDirection q) q]; linarith


/- Two estimates for the directions of points in a common half of the annuli. -/

private theorem shell_ref_bounds {e : ℝ} {p : ℂ} (hp : NearBoundary e 0 1 p) :
    1/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 1 := by
  have h₁ := hp.1
  have h₂ := hp.2.1
  simpa only [sub_zero] using And.intro h₁ h₂

private theorem shell_far_directions {e r : ℝ} {c p q : ℂ}
    (he : 0 ≤ e) (he' : e ≤ 2) (hr : 1/2 ≤ r) (hc : 1/4 ≤ ‖c‖)
    (hp0 : NearBoundary e 0 1 p) (hq0 : NearBoundary e 0 1 q)
    (hp : NearBoundary e c r p) (hq : NearBoundary e c r q)
    (hside : upperHalf (unitDirection c) p ↔ upperHalf (unitDirection c) q) :
    ‖unitDirection (p-c)-unitDirection (q-c)‖ ≤ 100*e := by
  have hc₀ : 0 < ‖c‖ := by linarith
  have hr₀ : 0 < r := by linarith
  have hcn : c ≠ 0 := norm_pos_iff.mp hc₀
  have hch := shell_chord hcn hp0 hq0 hp hq hside
  let β : ℝ := e^2*(2+(1+r^2)/(2*‖c‖))
  change ‖p-q‖ ≤ 2*e^2+2*Real.sqrt β at hch
  have hs : 1/(2*‖c‖) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*‖c‖)]
    linarith
  have hr2 : (1/4 : ℝ) ≤ r^2 := by
    norm_num at *
    nlinarith
  have hcf : 2+(1+r^2)/(2*‖c‖) ≤ 18*r^2 := by
    rw [div_eq_mul_inv (1+r^2)]
    have hh : (2*‖c‖)⁻¹ ≤ 2 := by simpa only [one_div] using hs
    nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+r^2)]
  have hβ : β ≤ (5*e*r)^2 := by
    have hmul := mul_le_mul_of_nonneg_left hcf (sq_nonneg e)
    dsimp [β]
    nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg r)]
  have hroot : Real.sqrt β ≤ 5*e*r := (Real.sqrt_le_iff).2 ⟨by positivity, hβ⟩
  have hpe : e^2 ≤ 4*e*r := by
    have he2 : e ≤ 4*r := by linarith
    nlinarith [mul_le_mul_of_nonneg_left he2 he]
  have hdist : ‖p-q‖ ≤ 18*e*r := by linarith
  have hqn : q-c ≠ 0 := norm_pos_iff.mp ((show 0 < r/2 by positivity).trans_le hq.1)
  refine (unitDirection_dist hqn (show 0 < r/2 by positivity) hp.1).trans ?_
  rw [sub_sub_sub_cancel_right, div_le_iff₀ (show 0 < r/2 by positivity)]
  nlinarith [mul_nonneg he hr₀.le]

private noncomputable def relativeDirection (c p : ℂ) : ℂ := unitDirection ((p-c)/p)

private theorem relativeDirection_mul {c p : ℂ} (hp : p ≠ 0) :
    relativeDirection c p * unitDirection p = unitDirection (p-c) := by
  rw [relativeDirection, ← unitDirection_mul, div_mul_cancel₀ _ hp]

private theorem shell_near_directions {e r : ℝ} {c p q : ℂ}
    (he : 0 ≤ e) (he' : e ≤ 2) (hr : 1/2 ≤ r) (hc : ‖c‖ < 1/4)
    (hp0 : NearBoundary e 0 1 p) (hq0 : NearBoundary e 0 1 q)
    (hp : NearBoundary e c r p) (hq : NearBoundary e c r q)
    (hside : upperHalf (unitDirection c) p ↔ upperHalf (unitDirection c) q) :
    ‖relativeDirection c p-relativeDirection c q‖ ≤ 100*e := by
  by_cases hcz : c = 0
  · have hpn : p ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le
      (shell_ref_bounds hp0).1)
    have hqn : q ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le
      (shell_ref_bounds hq0).1)
    simp only [hcz, relativeDirection, sub_zero, div_self hpn, div_self hqn, sub_self, norm_zero]
    positivity
  have hc₀ : 0 < ‖c‖ := norm_pos_iff.mpr hcz
  have hpr := shell_ref_bounds hp0
  have hqr := shell_ref_bounds hq0
  have hpn : p ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le hpr.1)
  have hqn : q ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le hqr.1)
  have hch := shell_chord hcz hp0 hq0 hp hq hside
  let β : ℝ := e^2*(2+(1+r^2)/(2*‖c‖))
  change ‖p-q‖ ≤ 2*e^2+2*Real.sqrt β at hch
  have hr₃ : r ≤ 3 := by
    have hh := norm_sub_le p c
    linarith [hp.1, hpr.2]
  have hβ₀ : 0 ≤ β := by positivity
  have hs₂ : ‖c‖^2 ≤ (1/4 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg c) hc.le 2
  have hr₂ : r^2 ≤ 3^2 := pow_le_pow_left₀ (by linarith : 0 ≤ r) hr₃ 2
  have hcoef : ‖c‖^2*(2+(1+r^2)/(2*‖c‖)) ≤ 2 := by
    have heq : ‖c‖^2*(2+(1+r^2)/(2*‖c‖)) =
        2*‖c‖^2+‖c‖*(1+r^2)/2 := by field_simp [hc₀.ne']
    rw [heq]
    have hh := mul_le_mul hc.le (show 1+r^2 ≤ 10 by linarith) (by positivity) (by norm_num)
    linarith
  have hβ : ‖c‖^2*β ≤ (2*e)^2 := by
    have hh := mul_le_mul_of_nonneg_right hcoef (sq_nonneg e)
    dsimp [β]
    nlinarith [sq_nonneg e]
  have hroot : ‖c‖*Real.sqrt β ≤ 2*e := by
    have hh : (‖c‖*Real.sqrt β)^2 ≤ (2*e)^2 := by
      rwa [mul_pow, Real.sq_sqrt hβ₀]
    by_contra! heq
    have hup : 0 < ‖c‖*Real.sqrt β + 2*e := by linarith
    nlinarith [mul_pos (sub_pos.mpr heq) hup]
  have hpq : ‖c‖*‖p-q‖ ≤ 5*e := by
    have hul := mul_le_mul_of_nonneg_left hch hc₀.le
    have hse : ‖c‖ * e ≤ 1/2 := by
      have := mul_le_mul hc.le he' he (by norm_num : (0 : ℝ) ≤ 1/4)
      linarith
    have hse₂ := mul_le_mul_of_nonneg_right hse he
    nlinarith
  let z := (p-c)/p
  let w := (q-c)/q
  have hn (x : ℂ) (hx : 1/2 ≤ ‖x‖) : 1/2 ≤ ‖(x-c)/x‖ := by
    have hxn := (by norm_num : (0 : ℝ) < 1/2).trans_le hx
    have hne := norm_pos_iff.mp hxn
    rw [sub_div, div_self hne]
    have hsmall : ‖c/x‖ ≤ 1/2 := by
      rw [norm_div, div_le_iff₀ hxn]
      linarith
    have ht := norm_add_le ((1 : ℂ) - c/x) (c/x)
    simp only [sub_add_cancel, norm_one] at ht
    linarith
  have hz : 1/2 ≤ ‖z‖ := hn p hpr.1
  have hw : 1/2 ≤ ‖w‖ := hn q hqr.1
  have hwn := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le hw)
  have hsub : ‖z-w‖ ≤ 4*‖c‖*‖p-q‖ := by
    have heq : z-w = c*(p-q)/(p*q) := by
      dsimp [z,w]
      field_simp [hpn, hqn]
      ring
    rw [heq, norm_div, norm_mul, norm_mul, div_le_iff₀
      (mul_pos (norm_pos_iff.mpr hpn) (norm_pos_iff.mpr hqn))]
    have hm : (1/4 : ℝ) ≤ ‖p‖*‖q‖ := by
      nlinarith [mul_le_mul hpr.1 hqr.1 (by norm_num : 0 ≤ (1/2 : ℝ)) (norm_nonneg p)]
    have hm' : (1 : ℝ) ≤ 4*(‖p‖*‖q‖) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hm' (mul_nonneg hc₀.le (norm_nonneg (p-q)))]
  change ‖unitDirection z-unitDirection w‖ ≤ _
  refine (unitDirection_dist hwn (by norm_num : (0 : ℝ) < 1/2) hz).trans ?_
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1/2)]
  nlinarith


/- Angles modulo a full turn and the distance to a nearest point of an angular lattice. -/

private noncomputable def wave (t : ℝ) : ℂ := Complex.exp ((t : ℂ)*Complex.I)

private theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

private theorem wave_add (s t : ℝ) : wave (s+t) = wave s*wave t := by
  rw [wave, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

private theorem wave_conj (t : ℝ) : (starRingEnd ℂ) (wave t) = wave (-t) := by
  have h := Complex.mul_conj (wave t)
  rw [Complex.normSq_eq_norm_sq, wave_norm, one_pow, Complex.ofReal_one] at h
  have hh : wave t*wave (-t) = 1 := by rw [← wave_add, add_neg_cancel]; simp [wave]
  exact mul_left_cancel₀ (by intro h; simpa [h] using wave_norm t) (h.trans hh.symm)

private theorem wave_re (t : ℝ) : (wave t).re = Real.cos t := by
  rw [wave, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  simp

private theorem wave_im (t : ℝ) : (wave t).im = Real.sin t := by
  rw [wave, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  simp

private theorem wave_period (t : ℝ) (n : ℤ) :
    wave (t+(n : ℝ)*(2*Real.pi)) = wave t := by
  have h : wave ((n : ℝ)*(2*Real.pi)) = 1 := by
    rw [wave, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]
    push_cast
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [wave_add, h, mul_one]

private theorem wave_at_arg {z : ℂ} (hz : z ≠ 0) : wave z.arg = unitDirection z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  apply (eq_div_iff hn).mpr
  rw [mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem dot_wave (s t : ℝ) : dot (wave s) (wave t) = Real.cos (t-s) := by
  rw [dot, wave_conj, ← wave_add, wave_re]
  congr 1
  ring

private theorem rounded_integer (x : ℝ) : ∃ n : ℤ, |x-n| ≤ 1/2 := by
  let n : ℤ := ⌊x+1/2⌋
  use n
  have h₁ := Int.floor_le (x+1/2)
  have h₂ := Int.sub_one_lt_floor (x+1/2)
  rw [abs_le]
  constructor <;> linarith

private theorem nearest_angle {δ : ℝ} (hδ : 0 < δ) (s θ : ℝ) :
    ∃ n : ℤ, |s-(θ+δ*n)| ≤ δ/2 := by
  obtain ⟨n,hn⟩ := rounded_integer ((s-θ)/δ)
  use n
  have h : s-(θ+δ*n) = δ*((s-θ)/δ-n) := by
    field_simp [hδ.ne']
    ring
  rw [h, abs_mul, abs_of_pos hδ]
  nlinarith [mul_le_mul_of_nonneg_left hn hδ.le]

private theorem phase_bound {s t B : ℝ} (h : ‖wave s-wave t‖ ≤ B) :
    ∃ n : ℤ, |s-t-(n : ℝ)*(2*Real.pi)| ≤ 2*B := by
  have hπ : 0 < 2*Real.pi := by positivity
  obtain ⟨n, hn⟩ := nearest_angle hπ (s-t) 0
  have hh : |s-t-(n : ℝ)*(2*Real.pi)| ≤ Real.pi := by
    simpa only [zero_add, mul_comm (2*Real.pi), mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      using hn
  let a : ℝ := s-t-(n : ℝ)*(2*Real.pi)
  use n
  have he : ‖wave a-1‖ = ‖wave s-wave t‖ := by
    have hw : wave a = wave (s-t) := by
      dsimp [a]
      rw [sub_eq_add_neg, show -((n:ℝ)*(2*Real.pi)) = ((-n : ℤ) : ℝ)*(2*Real.pi)
        by push_cast; ring, wave_period]
    rw [hw]
    have hh' : wave (s-t)-1 = (wave s-wave t)*wave (-t) := by
      rw [sub_mul, ← wave_add, ← wave_add, add_neg_cancel, ← sub_eq_add_neg]
      simp [wave]
    rw [hh', norm_mul, wave_norm, mul_one]
  have hnorm : ‖wave a-1‖ = 2*Real.sin (|a|/2) := by
    rw [wave, mul_comm (a : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    by_cases ha : 0 ≤ a
    · rw [abs_of_nonneg ha, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
        have := le_abs_self a
        change |a| ≤ Real.pi at hh
        linarith [Real.pi_pos]))]
    · have ha' : a ≤ 0 := le_of_not_ge ha
      have hs : Real.sin (-(a/2)) ≥ 0 := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · linarith
        · have := neg_le_abs a
          change |a| ≤ Real.pi at hh
          linarith [Real.pi_pos]
      rw [Real.sin_neg] at hs
      rw [abs_of_nonpos ha', abs_of_nonpos (by linarith : Real.sin (a/2) ≤ 0),
        neg_div, Real.sin_neg]
  have hsin := Real.mul_le_sin (show 0 ≤ |a|/2 by positivity) (by
    change |a| ≤ Real.pi at hh
    linarith)
  have hU : (2/Real.pi)*|a| ≤ B := by
    rw [← he, hnorm] at h
    linarith
  have he' : 0 ≤ B := (norm_nonneg _).trans h
  have hfinal : |a| ≤ (Real.pi/2)*B := by
    have hmul := mul_le_mul_of_nonneg_left hU (show 0 ≤ Real.pi/2 by positivity)
    have hh : (Real.pi/2)*(2/Real.pi*|a|) = |a| := by field_simp [Real.pi_ne_zero]
    rwa [hh] at hmul
  exact hfinal.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) he')


/- Supporting halfplanes of a regular polygon. -/

private noncomputable def gap (k : ℕ) : ℝ := 2*Real.pi/k

private theorem gap_pos {k : ℕ} (hk : 3 ≤ k) : 0 < gap k := by
  have h : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  exact div_pos (by positivity) h

private theorem gap_mul {k : ℕ} (hk : 3 ≤ k) : gap k * (k : ℝ) = 2*Real.pi := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact div_mul_cancel₀ _ h

private theorem half_gap_le {k : ℕ} (hk : 3 ≤ k) : gap k/2 ≤ Real.pi/3 := by
  have h : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  unfold gap
  have he : 2*Real.pi/(k : ℝ)/2 = Real.pi/(k : ℝ) := by ring
  rw [he]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h

private theorem half_gap_cos {k : ℕ} (hk : 3 ≤ k) : (1/2 : ℝ) ≤ Real.cos (gap k/2) := by
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [gap_pos hk])
    (by linarith [Real.pi_pos]) (half_gap_le hk)

private theorem integer_half_gap_lower (j : ℤ) : 1/2 ≤ |(j : ℝ)-1/2| := by
  rcases le_or_gt j 0 with h|h
  · have h₁ : (j : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith

private theorem cos_integer_half_gap {k : ℕ} (hk : 3 ≤ k) (j : ℤ) :
    Real.cos (gap k*((j : ℝ)-1/2)) ≤ Real.cos (gap k/2) := by
  let δ := gap k
  let x := δ*((j : ℝ)-1/2)
  have hδ : 0 < δ := gap_pos hk
  obtain ⟨m,hm⟩ := nearest_angle (show 0 < 2*Real.pi by positivity) x 0
  have hma : |x-(m : ℝ)*(2*Real.pi)| ≤ Real.pi := by
    have he : 2*Real.pi/2=Real.pi := by ring
    simpa only [zero_add, mul_comm (2*Real.pi), he] using hm
  let a := x-(m : ℝ)*(2*Real.pi)
  have he : a = δ*(((j-(k : ℤ)*m : ℤ) : ℝ)-1/2) := by
    dsimp [a,x]
    push_cast
    rw [← gap_mul hk]
    change δ*(↑j-1/2)-↑m*(δ*↑k) = δ*(↑j-↑k*↑m-1/2)
    ring
  have ha : δ/2 ≤ |a| := by
    rw [he, abs_mul, abs_of_pos hδ]
    have h := mul_le_mul_of_nonneg_left (integer_half_gap_lower (j-(k : ℤ)*m)) hδ.le
    linarith
  have hcos : Real.cos x = Real.cos |a| := by
    have hs : x = a+(m : ℝ)*(2*Real.pi) := by dsimp [a]; ring
    rw [Real.cos_abs, ← wave_re, ← wave_re, hs, wave_period]
  change Real.cos x ≤ Real.cos (δ/2)
  rw [hcos]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hma ha

private def dotLinear (u : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun := dot u
  map_add' x y := by simp [dot, mul_add, Complex.add_re]
  map_smul' x y := by simp [dot, Complex.real_smul, mul_left_comm]

private theorem convex_shift_halfspace (u c : ℂ) (a : ℝ) :
    Convex ℝ {p | dot u (p-c) ≤ a} := by
  have he : {p | dot u (p-c) ≤ a} = (dotLinear u) ⁻¹' Iic (a+dot u c) := by
    ext p
    change dot u (p-c) ≤ a ↔ dot u p ≤ a+dot u c
    rw [dot_sub]
    exact sub_le_iff_le_add
  rw [he]
  exact (convex_Iic _).linear_preimage (dotLinear u)

private theorem polygon_vertex_support {k : ℕ} (hk : 3 ≤ k) (c : ℂ) {r θ : ℝ}
    (hr : 0 ≤ r) (n : ℤ) (j : Fin k) :
    dot (wave (θ+gap k*(n+1/2))) (c+(r : ℂ)*wave (θ+gap k*j.val)-c) ≤
      r*Real.cos (gap k/2) := by
  rw [add_sub_cancel_left]
  have h : dot (wave (θ+gap k*(n+1/2))) ((r : ℂ)*wave (θ+gap k*j.val)) =
      r*dot (wave (θ+gap k*(n+1/2))) (wave (θ+gap k*j.val)) := by
    change (dotLinear _) (r • wave _) = _
    simp only [map_smul, smul_eq_mul]
    rfl
  rw [h, dot_wave]
  apply mul_le_mul_of_nonneg_left _ hr
  have he : (θ+gap k*j.val)-(θ+gap k*(n+1/2)) =
      gap k*((((j.val : ℤ)-n : ℤ) : ℝ)-1/2) := by push_cast; ring
  rw [he]
  exact cos_integer_half_gap hk _

private theorem polygon_support {k : ℕ} (hk : 3 ≤ k) (c : ℂ) {r θ : ℝ} (hr : 0 ≤ r)
    (n : ℤ) {p : ℂ} (hp : p ∈ regularPolygon k c r θ) :
    dot (wave (θ+gap k*(n+1/2))) (p-c) ≤ r*Real.cos (gap k/2) := by
  apply convexHull_min _ (convex_shift_halfspace _ _ _) hp
  rintro _ ⟨j, rfl⟩
  have he : (θ+2*Real.pi*(j.val : ℝ)/k) = (θ+gap k*j.val) := by unfold gap; ring
  simp only [he]
  exact polygon_vertex_support hk c hr n j


/- The center, the circumdisk and the nearest-facet criterion. -/

private theorem wave_nat_mul (s : ℝ) (n : ℕ) : wave ((n : ℝ)*s) = (wave s)^n := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, wave_add, ih, pow_succ]

private theorem vertex_mem_integer {k : ℕ} (hk : 3 ≤ k) (c : ℂ) (r θ : ℝ) (n : ℤ) :
    c+(r : ℂ)*wave (θ+gap k*n) ∈ regularPolygon k c r θ := by
  have hk₀ : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  let m := n % (k : ℤ)
  have hm : 0 ≤ m := Int.emod_nonneg _ hk₀.ne'
  have hmk : m < k := Int.emod_lt_of_pos _ hk₀
  have hmNat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
  have hmlt : m.toNat < k := by
    exact_mod_cast (show (m.toNat : ℤ) < (k : ℤ) from hmNat ▸ hmk)
  let j : Fin k := ⟨m.toNat, hmlt⟩
  apply subset_convexHull ℝ _
  refine ⟨j, ?_⟩
  change c+(r : ℂ)*wave (θ+2*Real.pi*j.val/k) = c+(r : ℂ)*wave (θ+gap k*n)
  have hj : (j.val : ℝ) = (m : ℝ) := by exact_mod_cast hmNat
  have hmod : n = m + n/(k : ℤ)*(k : ℤ) := (Int.emod_add_ediv_mul n (k : ℤ)).symm
  have hEq : θ+gap k*n = θ+gap k*m + (n/(k : ℤ) : ℤ)*(2*Real.pi) := by
    conv_lhs => rw [hmod]
    push_cast
    rw [← gap_mul hk]
    ring
  rw [hEq, wave_period, hj]
  congr 3
  unfold gap
  ring

private theorem polygon_center {k : ℕ} (hk : 3 ≤ k) (c : ℂ) (r θ : ℝ) :
    c ∈ regularPolygon k c r θ := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hδ : 0 < gap k := gap_pos hk
  have hδ' : gap k < Real.pi := by linarith [half_gap_le hk, Real.pi_pos]
  have hroot : (wave (gap k))^k = 1 := by
    rw [← wave_nat_mul, mul_comm, gap_mul hk]
    simp [wave, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]
  have hn : wave (gap k) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have him := congrArg Complex.im he
    rw [wave_im, Complex.one_im] at him
    exact (Real.sin_pos_of_pos_of_lt_pi hδ hδ').ne' him
  have hsum : ∑ j : Fin k, (wave (gap k))^j.val = 0 := by
    rw [← Finset.sum_range]
    apply mul_right_cancel₀ hn
    rw [geom_sum_mul, hroot, sub_self, zero_mul]
  have hcenter : (∑ j : Fin k, ((k : ℝ)⁻¹) •
      (c+(r : ℂ)*wave (θ+gap k*j.val))) = c := by
    have hv (j : Fin k) : (r : ℂ)*wave (θ+gap k*j.val) =
        (r : ℂ)*wave θ*(wave (gap k))^j.val := by
      rw [wave_add, mul_comm (gap k), wave_nat_mul]
      ring
    simp only [Complex.real_smul, Complex.ofReal_inv, ← Finset.mul_sum]
    simp_rw [hv]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hsum, mul_zero, add_zero]
    have hk₁ : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    push_cast
    field_simp [hk₁]
  have hm : (∑ j : Fin k, (k : ℝ)⁻¹ • (c+(r : ℂ)*wave (θ+gap k*j.val))) ∈
      regularPolygon k c r θ := by
    apply (convex_convexHull ℝ _).sum_mem
    · intro j _
      positivity
    · simp [hk₀.ne']
    · intro j _
      have h := vertex_mem_integer hk c r θ (j.val : ℤ)
      exact_mod_cast h
  rwa [hcenter] at hm

private theorem polygon_radius {k : ℕ} (c : ℂ) {r θ : ℝ} (hr : 0 ≤ r) {p : ℂ}
    (hp : p ∈ regularPolygon k c r θ) : ‖p-c‖ ≤ r := by
  have h : p ∈ Metric.closedBall c r := by
    apply convexHull_min _ (convex_closedBall c r) hp
    rintro _ ⟨j,rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr]
    change r * ‖wave (θ+2*Real.pi*j.val/k)‖ ≤ r
    rw [wave_norm, mul_one]
  rwa [Metric.mem_closedBall, dist_eq_norm] at h

private theorem polygon_nearest_mem {k : ℕ} {c p : ℂ} {r θ : ℝ} (hk : 3 ≤ k) (hr : 0 < r)
    (n : ℤ) (hangle : |(p-c).arg-(θ+gap k*(n+1/2))| ≤ gap k/2)
    (hside : dot (wave (θ+gap k*(n+1/2))) (p-c) ≤ r*Real.cos (gap k/2)) :
    p ∈ regularPolygon k c r θ := by
  by_cases he : p = c
  · rw [he]
    exact polygon_center hk c r θ
  let z := p-c
  have hz : z ≠ 0 := sub_ne_zero.mpr he
  let a := gap k/2
  let φ := θ+gap k*(n+1/2)
  let b := z.arg-φ
  have ha : 0 < a := half_pos (gap_pos hk)
  have haπ : a ≤ Real.pi/3 := half_gap_le hk
  have hAbs : |b| ≤ a := hangle
  have hca : 0 < Real.cos a := (by norm_num : (0 : ℝ) < 1/2).trans_le (half_gap_cos hk)
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hcb : Real.cos a ≤ Real.cos b := by
    rw [← Real.cos_abs b]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hAbs
  have hsb : |Real.sin b| ≤ Real.sin a := by
    have he : |Real.sin b| = Real.sin |b| := by
      by_cases hb : 0 ≤ b
      · rw [abs_of_nonneg hb, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi hb (by rw [abs_of_nonneg hb] at hAbs; linarith [Real.pi_pos]))]
      · have hn : b ≤ 0 := le_of_not_ge hb
        have hs : 0 ≤ Real.sin (-b) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hn) (by
            rw [abs_of_nonpos hn] at hAbs
            linarith [Real.pi_pos])
        rw [Real.sin_neg] at hs
        rw [abs_of_nonpos hn, Real.sin_neg, abs_of_nonpos (by linarith : Real.sin b ≤ 0)]
    rw [he]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg b, Real.pi_pos])
      (by linarith [Real.pi_pos]) hAbs
  have hvec : z = (‖z‖ : ℂ)*wave φ*wave b := by
    rw [mul_assoc, ← wave_add, show φ+b=z.arg by dsimp [b]; ring]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have hdot : dot (wave φ) z = ‖z‖*Real.cos b := by
    calc
      _ = dot (wave φ) ((‖z‖ : ℝ) • wave z.arg) := by
        rw [Complex.real_smul]
        exact congrArg (dot (wave φ)) (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = _ := by rw [show dot (wave φ) (‖z‖ • wave z.arg) =
        ‖z‖ * dot (wave φ) (wave z.arg) from (dotLinear _).map_smul_of_tower _ _, dot_wave]
  let A := ‖z‖*Real.cos b/(r*Real.cos a)
  let B := ‖z‖*Real.sin b/(r*Real.sin a)
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (norm_nonneg _) (hca.le.trans hcb))
    (mul_nonneg hr.le hca.le)
  have hA₁ : A ≤ 1 := by
    change dot (wave φ) z ≤ r*Real.cos a at hside
    rw [hdot] at hside
    exact (div_le_one (mul_pos hr hca)).mpr hside
  have hBA : |B| ≤ A := by
    have hrz : 0 ≤ ‖z‖/r := by positivity
    have hB : |B| = (‖z‖/r)*(|Real.sin b|/Real.sin a) := by
      dsimp [B]
      rw [abs_div, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_pos (mul_pos hr hsa), div_mul_eq_mul_div]
      field_simp [hr.ne', hsa.ne']
    have hA' : A = (‖z‖/r)*(Real.cos b/Real.cos a) := by
      dsimp [A]
      field_simp [hr.ne', hca.ne']
    rw [hB, hA']
    apply mul_le_mul_of_nonneg_left _ hrz
    exact ((div_le_one hsa).mpr hsb).trans ((one_le_div hca).mpr hcb)
  let w : Fin 3 → ℝ := ![1-A,(A-B)/2,(A+B)/2]
  let V : Fin 3 → ℂ := ![c,c+(r : ℂ)*wave (φ-a),c+(r : ℂ)*wave (φ+a)]
  have hw (j : Fin 3) : 0 ≤ w j := by
    rw [abs_le] at hBA
    fin_cases j <;> simp [w] <;> linarith
  have hw' : ∑ j : Fin 3, w j = 1 := by
    simp [Fin.sum_univ_succ, w]
    ring
  have hV (j : Fin 3) : V j ∈ regularPolygon k c r θ := by
    fin_cases j
    · exact polygon_center hk c r θ
    · change c+(r : ℂ)*wave (φ-a) ∈ _
      rw [show φ-a=θ+gap k*n by dsimp [φ,a]; ring]
      exact vertex_mem_integer hk c r θ n
    · change c+(r : ℂ)*wave (φ+a) ∈ _
      rw [show φ+a=θ+gap k*((n+1 : ℤ) : ℝ) by push_cast; dsimp [φ,a]; ring]
      exact vertex_mem_integer hk c r θ (n+1)
  have hbase : (r:ℂ)*(((A-B)/2 : ℝ) • wave (-a) + ((A+B)/2 : ℝ) • wave a) =
      (‖z‖ : ℂ)*wave b := by
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, wave_re, wave_im, Real.cos_neg, Real.sin_neg]
      dsimp [A, B]
      field_simp [hr.ne', hca.ne', hsa.ne']
      ring
    · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, wave_re, wave_im, Real.cos_neg, Real.sin_neg]
      dsimp [A, B]
      field_simp [hr.ne', hca.ne', hsa.ne']
      ring
  have hsum : (∑ j : Fin 3, w j • V j) = p := by
    have hp : p = c+(‖z‖ : ℂ)*wave φ*wave b := by
      rw [← hvec]
      dsimp [z]
      ring
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w, V, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, add_zero, Complex.real_smul]
    have hminus : wave (φ-a) = wave φ*wave (-a) := by
      rw [sub_eq_add_neg, wave_add]
    rw [hminus, wave_add φ a, hp]
    rw [show (‖z‖ : ℂ)*wave φ*wave b = wave φ*((‖z‖ : ℂ)*wave b) by ring, ← hbase]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [← hsum]
  exact (convex_convexHull ℝ _).sum_mem (t := Finset.univ) (fun j _ => hw j) hw'
    (fun j _ => hV j)


/- The inner disk and a fixed window that contains a nearest facet. -/

private theorem polygon_containing_inner_disk {k : ℕ} {c p : ℂ} {r θ : ℝ}
    (hk : 3 ≤ k) (hr : 0 < r) (hp : ‖p-c‖ ≤ r*Real.cos (gap k/2)) :
    p ∈ regularPolygon k c r θ := by
  obtain ⟨n, hn⟩ := nearest_angle (gap_pos hk) (p-c).arg (θ+gap k/2)
  rw [show θ+gap k/2+gap k*n = θ+gap k*(n+1/2) by ring] at hn
  refine polygon_nearest_mem hk hr n hn ?_
  exact (le_abs_self _).trans ((dot_abs_le (wave_norm _) _).trans hp)

private theorem shell_from_disks {k : ℕ} {c p : ℂ} {r : ℝ} (hk : 3 ≤ k) (hr : 0 < r)
    (hp : ‖p-c‖ ≤ r) (hp' : r*Real.cos (gap k/2) < ‖p-c‖) :
    NearBoundary (gap k/2) c r p := by
  have hc := half_gap_cos hk
  have hb : r/2 ≤ ‖p-c‖ := by
    linarith [mul_le_mul_of_nonneg_left hc hr.le]
  refine ⟨hb, hp, ?_⟩
  have ht : r*Real.cos (gap k/2) ≥ 0 := by
    exact mul_nonneg hr.le ((by norm_num : (0 : ℝ) ≤ 1/2).trans hc)
  have hsq := pow_le_pow_left₀ ht hp'.le 2
  have hsin : (Real.sin (gap k/2))^2 ≤ (gap k/2)^2 := by
    have h := Real.abs_sin_le_abs (x := gap k/2)
    rw [abs_of_nonneg (half_pos (gap_pos hk)).le] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hh := Real.sin_sq_add_cos_sq (gap k/2)
  calc
    _ ≤ r^2-(r*Real.cos (gap k/2))^2 := sub_le_sub_left hsq _
    _ = (Real.sin (gap k/2))^2*r^2 := by
      linear_combination -(r^2) * hh
    _ ≤ _ := mul_le_mul_of_nonneg_right hsin (sq_nonneg r)

private noncomputable def windowIndex (δ α : ℝ) (j : Fin 401) : ℤ :=
  ⌊α/δ⌋ + j.val - 200

private theorem window_contains {δ α : ℝ} {m : ℤ} (hm : |(m : ℝ)-α/δ| ≤ 102) :
    ∃ j : Fin 401, windowIndex δ α j = m := by
  let b : ℤ := ⌊α/δ⌋
  have hb₀ : (b : ℝ) ≤ α/δ := Int.floor_le _
  have hb₁ : α/δ-1 < b := Int.sub_one_lt_floor _
  rw [abs_le] at hm
  have hl : b-200 ≤ m := by
    exact_mod_cast (show (b : ℝ)-200 ≤ (m : ℝ) by linarith [hm.1])
  have hu : m ≤ b+200 := by
    exact_mod_cast (show (m : ℝ) ≤ (b : ℝ)+200 by linarith [hm.2])
  let i : ℤ := m-b+200
  have hi : 0 ≤ i := by dsimp [i]; omega
  have hit : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
  have hi' : i.toNat < 401 := by exact_mod_cast (show (i.toNat : ℤ) < 401 by
    rw [hit]; dsimp [i]; omega)
  refine ⟨⟨i.toNat, hi'⟩, ?_⟩
  unfold windowIndex
  rw [hit]
  dsimp [i,b]
  ring

private theorem active_window {k : ℕ} (hk : 3 ≤ k) (φ θ α τ : ℝ)
    (h : ‖wave φ-wave (α+τ)‖ ≤ 100*(gap k/2)) :
    let δ := gap k
    let b : ℤ := ⌊(τ-(θ+δ/2))/δ⌋
    ∃ j : Fin 401, ∃ n : ℤ,
      |φ-(θ+δ*(n+1/2))| ≤ δ/2 ∧
      wave (θ+δ*(n+1/2)) =
        wave (θ+δ*(b+1/2))*wave (δ*windowIndex δ α j) := by
  dsimp only
  let δ := gap k
  let ω := θ+δ/2
  let b : ℤ := ⌊(τ-ω)/δ⌋
  have hδ : 0 < δ := gap_pos hk
  obtain ⟨q,hq⟩ := phase_bound h
  obtain ⟨n,hn⟩ := nearest_angle hδ φ ω
  have hb₀ : (b : ℝ) ≤ (τ-ω)/δ := Int.floor_le _
  have hb₁ : (τ-ω)/δ-1 < b := Int.sub_one_lt_floor _
  have hb₂ : 0 ≤ τ-ω-δ*b := by
    have ht := (le_div_iff₀ hδ).mp hb₀
    nlinarith
  have hb₃ : τ-ω-δ*b < δ := by
    have hs : (τ-ω)/δ < (b : ℝ)+1 := by linarith
    have ht := (div_lt_iff₀ hδ).mp hs
    nlinarith
  let m := n-(k : ℤ)*q-b
  have he : δ*((m : ℝ)-α/δ) =
      (φ-(α+τ)-q*(2*Real.pi))-(φ-(ω+δ*n)) + (τ-ω-δ*b) := by
    dsimp [m]
    push_cast
    rw [← gap_mul hk]
    change δ*(↑n-↑k*↑q-↑b-α/δ) = (φ-(α+τ)-↑q*(δ*↑k))-(φ-(ω+δ*↑n))+(τ-ω-δ*↑b)
    field_simp [hδ.ne']
    ring
  have hm : |(m : ℝ)-α/δ| ≤ 102 := by
    have hbig := abs_sub_le (φ-(α+τ)-q*(2*Real.pi)) 0 (φ-(ω+δ*n))
    simp only [sub_zero, zero_sub, abs_neg] at hbig
    have htotal := abs_add_le ((φ-(α+τ)-q*(2*Real.pi))-(φ-(ω+δ*n))) (τ-ω-δ*b)
    rw [abs_of_nonneg hb₂] at htotal
    rw [← he, abs_mul, abs_of_pos hδ] at htotal
    change |φ-(α+τ)-q*(2*Real.pi)| ≤ 2*(100*(δ/2)) at hq
    by_contra! hfalse
    nlinarith [mul_pos hδ (sub_pos.mpr hfalse)]
  obtain ⟨j,hj⟩ := window_contains hm
  refine ⟨j,n,?_,?_⟩
  · simpa only [ω, show θ+δ/2+δ*n = θ+δ*(n+1/2) by ring] using hn
  · change wave (θ+δ*(n+1/2)) = wave (θ+δ*(b+1/2))*wave (δ*windowIndex δ α j)
    rw [hj, ← wave_add]
    have hp : θ+δ*(n+1/2) = (θ+δ*(b+1/2)+δ*(m : ℝ)) + q*(2*Real.pi) := by
      dsimp [m]
      push_cast
      rw [← gap_mul hk]
      change θ+δ*(↑n+1/2) = θ+δ*(↑b+1/2)+δ*(↑n-↑k*↑q-↑b)+↑q*(δ*↑k)
      ring
    rw [hp, wave_period]


/- A reference annulus and one common rotation for each half of the sample. -/

private noncomputable def normalizePoint (c : ℂ) (r : ℝ) (p : ℂ) : ℂ := (p-c)/(r : ℂ)

private theorem normalize_sub {c₀ : ℂ} {r₀ : ℝ} (c p : ℂ) :
    normalizePoint c₀ r₀ p-normalizePoint c₀ r₀ c = (p-c)/(r₀ : ℂ) := by
  simp only [normalizePoint, ← sub_div, sub_sub_sub_cancel_right]

private theorem normalize_shell {e r₀ r : ℝ} {c₀ c p : ℂ} (hr₀ : 0 < r₀)
    (hp : NearBoundary e c r p) :
    NearBoundary e (normalizePoint c₀ r₀ c) (r/r₀) (normalizePoint c₀ r₀ p) := by
  unfold NearBoundary
  rw [normalize_sub, norm_div, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
  refine ⟨?_, div_le_div_of_nonneg_right hp.2.1 hr₀.le, ?_⟩
  · rw [show r/r₀/2 = (r/2)/r₀ by ring]
    exact div_le_div_of_nonneg_right hp.1 hr₀.le
  · rw [div_pow, div_pow, ← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hp.2.2 (sq_nonneg r₀)

private theorem normalize_ref {e r₀ : ℝ} {c₀ p : ℂ} (hr₀ : 0 < r₀)
    (hp : NearBoundary e c₀ r₀ p) : NearBoundary e 0 1 (normalizePoint c₀ r₀ p) := by
  simpa [normalizePoint, hr₀.ne'] using normalize_shell (c₀ := c₀) hr₀ hp

private theorem normalize_direction {c₀ c p : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) :
    unitDirection (normalizePoint c₀ r₀ p-normalizePoint c₀ r₀ c) = unitDirection (p-c) := by
  rw [normalize_sub, div_eq_mul_inv, unitDirection_mul, ← Complex.ofReal_inv]
  have h : unitDirection (((r₀⁻¹ : ℝ) : ℂ)) = 1 := by
    have hr : 0 < r₀⁻¹ := inv_pos.mpr hr₀
    rw [unitDirection, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self]
    exact_mod_cast hr.ne'
  rw [h, mul_one]

private theorem reference_shell {ι : Type*} {e : ℝ} (p : ι → ℂ)
    (S : Finset ι) (hp : Function.Injective p) (hS : 2 ≤ S.card)
    (hex : ∃ c r, 0 < r ∧ ∀ i ∈ S, NearBoundary e c r (p i)) :
    ∃ c₀ r₀, 0 < r₀ ∧ (∀ i ∈ S, NearBoundary e c₀ r₀ (p i)) ∧
      ∀ c r, 0 < r → (∀ i ∈ S, NearBoundary e c r (p i)) → r₀ ≤ 2*r := by
  classical
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  let R : Set ℝ := {r | 0 < r ∧ ∃ c, ∀ i ∈ S, NearBoundary e c r (p i)}
  obtain ⟨c,r,hr,hc⟩ := hex
  have hR : R.Nonempty := ⟨r,hr,c,hc⟩
  have hlow₀ : 0 < ‖p i-p j‖/2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun h => hij (hp h))))
  have hlow : ‖p i-p j‖/2 ∈ lowerBounds R := by
    rintro x ⟨_,z,hz⟩
    have ht := norm_sub_le (p i-z) (p j-z)
    rw [sub_sub_sub_cancel_right] at ht
    linarith [(hz i hi).2.1, (hz j hj).2.1]
  have hbd : BddBelow R := ⟨_,hlow⟩
  have hinf : 0 < sInf R := hlow₀.trans_le (le_csInf hR hlow)
  obtain ⟨r₀, ⟨hr₀,c₀,hc₀⟩, hlt⟩ := exists_lt_of_csInf_lt hR
    (show sInf R < 2*sInf R by linarith)
  refine ⟨c₀,r₀,hr₀,hc₀,?_⟩
  intro c r hr hc
  have hm : r ∈ R := ⟨hr,c,hc⟩
  linarith [csInf_le hbd hm]

private noncomputable def baseline (small : Bool) (p : ℂ) : ℝ := if small then p.arg else 0

private theorem cluster_shift {ι : Type*} {k : ℕ} {e r : ℝ} {c : ℂ}
    (p : ι → ℂ) (S : Finset ι) (heq : e = gap k/2) (hk : 3 ≤ k) (hr : 1/2 ≤ r)
    (h₀ : ∀ i ∈ S, NearBoundary e 0 1 (p i)) (h : ∀ i ∈ S, NearBoundary e c r (p i))
    (small : Bool) (hs : small = true ↔ ‖c‖ < 1/4)
    (side : Bool) :
    ∃ τ : ℝ, ∀ i ∈ S, (side = true ↔ upperHalf (unitDirection c) (p i)) →
      ‖unitDirection (p i-c)-wave (baseline small (p i)+τ)‖ ≤ 100*e := by
  by_cases hex : ∃ i ∈ S, (side = true ↔ upperHalf (unitDirection c) (p i))
  swap
  · exact ⟨0, fun i hi hh => (hex ⟨i,hi,hh⟩).elim⟩
  obtain ⟨j,hj,hj'⟩ := hex
  have he : 0 ≤ e := by rw [heq]; exact (half_pos (gap_pos hk)).le
  have he' : e ≤ 2 := by rw [heq]; linarith [half_gap_le hk, Real.pi_lt_four]
  have hpos (i) (hi : i ∈ S) : p i ≠ 0 := norm_pos_iff.mp
    ((by norm_num : (0 : ℝ) < 1/2).trans_le (shell_ref_bounds (h₀ i hi)).1)
  have hsub (i) (hi : i ∈ S) : p i-c ≠ 0 := norm_pos_iff.mp
    ((show 0 < r/2 by linarith).trans_le (h i hi).1)
  cases small
  · have hfar : 1/4 ≤ ‖c‖ := le_of_not_gt (by simpa using hs.symm)
    refine ⟨(p j-c).arg, ?_⟩
    intro i hi hi'
    simp only [baseline, Bool.false_eq_true, if_false, zero_add, wave_at_arg (hsub j hj)]
    exact shell_far_directions he he' hr hfar (h₀ i hi) (h₀ j hj) (h i hi) (h j hj)
      (hi'.symm.trans hj')
  · have hnear := hs.mp rfl
    have hrel : (p j-c)/p j ≠ 0 := div_ne_zero (hsub j hj) (hpos j hj)
    refine ⟨((p j-c)/p j).arg, ?_⟩
    intro i hi hi'
    simp only [baseline, if_true, wave_add, wave_at_arg (hpos i hi), wave_at_arg hrel]
    change ‖unitDirection (p i-c)-unitDirection (p i)*relativeDirection c (p j)‖ ≤ _
    rw [← relativeDirection_mul (hpos i hi)]
    rw [mul_comm (unitDirection (p i)) (relativeDirection c (p j))]
    rw [← sub_mul, norm_mul, unitDirection_norm (hpos i hi), mul_one]
    exact shell_near_directions he he' hr hnear (h₀ i hi) (h₀ j hj) (h i hi) (h j hj)
      (hi'.symm.trans hj')

private theorem polygon_mem_window {k : ℕ} (hk : 3 ≤ k) {c p : ℂ} {r θ α τ : ℝ}
    (hr : 0 < r) (hp : p-c ≠ 0)
    (h : ‖unitDirection (p-c)-wave (α+τ)‖ ≤ 100*(gap k/2)) :
    let δ := gap k
    let b : ℤ := ⌊(τ-(θ+δ/2))/δ⌋
    p ∈ regularPolygon k c r θ ↔ ∀ j : Fin 401,
      dot (wave (θ+δ*(b+1/2))*wave (δ*windowIndex δ α j)) (p-c) ≤
        r*Real.cos (gap k/2) := by
  dsimp only
  let δ := gap k
  let b : ℤ := ⌊(τ-(θ+δ/2))/δ⌋
  constructor
  · intro hm j
    have he : wave (θ+δ*(b+1/2))*wave (δ*windowIndex δ α j) =
        wave (θ+δ*((b+windowIndex δ α j : ℤ)+1/2)) := by
      rw [← wave_add]
      congr 1
      push_cast
      ring
    rw [he]
    exact polygon_support hk c hr.le _ hm
  · intro hm
    rw [← wave_at_arg hp] at h
    obtain ⟨j,n,hn,he⟩ := active_window hk (p-c).arg θ α τ h
    exact polygon_nearest_mem hk hr n hn (he ▸ hm j)


/- Linear features for disks, the split and facet tests. -/

private noncomputable def weightedForm {d : ℕ} (w : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, w j • LinearMap.proj j

private theorem weightedForm_apply {d : ℕ} (w v : Fin d → ℝ) :
    weightedForm w v = ∑ j, w j * v j := by
  simp [weightedForm]

private noncomputable def diskPatterns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℂ) : Finset (Finset ι) :=
  linearPatterns (d := 4) (fun i => ![(p i).re, (p i).im, ‖p i‖^2, 1])

private theorem disk_mem_patterns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℂ) (c : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    (Finset.univ.filter fun i => ‖p i-c‖ ≤ a) ∈ diskPatterns p := by
  classical
  unfold diskPatterns
  apply mem_linearPatterns.mpr
  refine ⟨weightedForm ![-2*c.re,-2*c.im,1,‖c‖^2-a^2], fun i => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, weightedForm_apply, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.sum_empty, Finset.univ_eq_empty, mul_one,
    one_mul, add_zero]
  have hlin : ‖p i-c‖^2 = ‖p i‖^2 + ‖c‖^2 - 2*c.re*(p i).re - 2*c.im*(p i).im := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  constructor
  · intro h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  · intro h
    by_contra! hn
    have hpos : 0 < ‖p i-c‖+a := by linarith
    nlinarith [mul_pos (sub_pos.mpr hn) hpos]

private noncomputable def halfPatterns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℂ) : Finset (Finset ι) :=
  linearPatterns (d := 2) (fun i => ![(q i).re, (q i).im])

private noncomputable def halfTrace {ι : Type*} [Fintype ι]
    (q : ι → ℂ) (u : ℂ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => upperHalf u (q i))

private theorem half_mem_patterns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℂ) (u : ℂ) :
    halfTrace q u ∈ halfPatterns q := by
  classical
  unfold halfPatterns
  apply mem_linearPatterns.mpr
  refine ⟨weightedForm ![u.im,-u.re], fun i => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, weightedForm_apply, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.sum_empty, Finset.univ_eq_empty, add_zero,
    halfTrace, upperHalf, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  constructor <;> intro h <;> linarith

private noncomputable def facetDirection {ι : Type*} (k : ℕ) (q : ι → ℂ)
    (small : Bool) (x : ι × Fin 401) : ℂ :=
  wave (gap k * windowIndex (gap k) (baseline small (q x.1)) x.2)

private noncomputable def testFeatures (u p : ℂ) : Fin 5 → ℝ :=
  ![dot u p, dot (Complex.I*u) p, -u.re, -u.im, -1]

private noncomputable def testPatterns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℂ) (u : ι × Fin 401 → ℂ) : Finset (Finset (ι × Fin 401)) :=
  linearPatterns (fun x => testFeatures (u x) (p x.1))

private theorem tests_mem_patterns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℂ) (u : ι × Fin 401 → ℂ) (w c : ℂ) (a : ℝ) :
    (Finset.univ.filter fun x => dot (w*u x) (p x.1-c) ≤ a) ∈ testPatterns p u := by
  classical
  unfold testPatterns
  apply mem_linearPatterns.mpr
  let v := (starRingEnd ℂ) w*c
  refine ⟨weightedForm ![w.re,w.im,v.re,v.im,a], fun x => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, weightedForm_apply, Fin.sum_univ_succ,
    testFeatures, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.sum_empty, Finset.univ_eq_empty,
    add_zero]
  have he : w.re*dot (u x) (p x.1) + (w.im*dot (Complex.I*u x) (p x.1) +
      (v.re*(-(u x).re) + (v.im*(-(u x).im) + a*(-1)))) =
      dot (w*u x) (p x.1-c)-a := by
    simp only [v, dot, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [he, sub_nonpos]

private noncomputable def acceptedTests {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι × Fin 401)) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ∀ j : Fin 401, (i,j) ∈ A)

private theorem acceptedTests_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι}
    (A : Finset (ι × Fin 401)) : i ∈ acceptedTests A ↔ ∀ j : Fin 401, (i,j) ∈ A := by
  classical
  simp [acceptedTests]


/- Covering all polygon traces for a fixed pair of disk traces. -/

private noncomputable def diskTraces {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℂ) (k : ℕ) (I O : Finset ι) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun A => ∃ c : ℂ, ∃ r θ : ℝ, 0 < r ∧
    (∀ i, i ∈ I ↔ ‖p i-c‖ ≤ r*Real.cos (gap k/2)) ∧
    (∀ i, i ∈ O ↔ ‖p i-c‖ ≤ r) ∧
    ∀ i, i ∈ A ↔ p i ∈ regularPolygon k c r θ

private theorem mem_diskTraces {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℂ}
    {k : ℕ} {I O A : Finset ι} :
    A ∈ diskTraces p k I O ↔ ∃ c : ℂ, ∃ r θ : ℝ, 0 < r ∧
      (∀ i, i ∈ I ↔ ‖p i-c‖ ≤ r*Real.cos (gap k/2)) ∧
      (∀ i, i ∈ O ↔ ‖p i-c‖ ≤ r) ∧
      ∀ i, i ∈ A ↔ p i ∈ regularPolygon k c r θ := by
  simp [diskTraces]

private theorem diskTraces_between {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℂ}
    {k : ℕ} (hk : 3 ≤ k) {I O A : Finset ι} (hA : A ∈ diskTraces p k I O) :
    I ⊆ A ∧ A ⊆ O := by
  obtain ⟨c,r,θ,hr,hI,hO,hA⟩ := mem_diskTraces.mp hA
  constructor
  · intro i hi
    exact (hA i).mpr (polygon_containing_inner_disk hk hr ((hI i).mp hi))
  · intro i hi
    exact (hO i).mpr (polygon_radius c hr.le ((hA i).mp hi))

private theorem diskTraces_shell {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℂ}
    {k : ℕ} (hk : 3 ≤ k) {I O : Finset ι} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hI : ∀ i, i ∈ I ↔ ‖p i-c‖ ≤ r*Real.cos (gap k/2))
    (hO : ∀ i, i ∈ O ↔ ‖p i-c‖ ≤ r) :
    ∀ i ∈ O \ I, NearBoundary (gap k/2) c r (p i) := by
  intro i hi
  have ⟨ho,hn⟩ := Finset.mem_sdiff.mp hi
  exact shell_from_disks hk hr ((hO i).mp ho) (lt_of_not_ge fun x => hn ((hI i).mpr x))

private noncomputable def traceCover {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι → ℂ) (k : ℕ) (I S : Finset ι) (small : Bool) : Finset (Finset ι) := by
  classical
  let tests := testPatterns p (facetDirection k q small)
  exact ((halfPatterns q) ×ˢ (tests ×ˢ tests)).image
    (fun (T,A,B) => I ∪ (S ∩ T ∩ acceptedTests A) ∪ ((S \ T) ∩ acceptedTests B))

private theorem diskTraces_subset_cover {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℂ}
    {k : ℕ} (hk : 3 ≤ k) (hp : Function.Injective p) {I O : Finset ι}
    (hS : 2 ≤ (O \ I).card) (hex : (diskTraces p k I O).Nonempty) :
    ∃ q : ι → ℂ, diskTraces p k I O ⊆
      (Finset.univ : Finset Bool).biUnion (traceCover p q k I (O \ I)) := by
  classical
  let S := O \ I
  let e := gap k/2
  have hex' : ∃ c r, 0 < r ∧ ∀ i ∈ S, NearBoundary e c r (p i) := by
    obtain ⟨A,hA⟩ := hex
    obtain ⟨c,r,_,hr,hI,hO,_⟩ := mem_diskTraces.mp hA
    exact ⟨c,r,hr,diskTraces_shell hk hr hI hO⟩
  obtain ⟨c₀,r₀,hr₀,h₀,hmin⟩ := reference_shell p S hp hS hex'
  let q (i : ι) := normalizePoint c₀ r₀ (p i)
  have href (i) (hi : i ∈ S) : NearBoundary e 0 1 (q i) := normalize_ref hr₀ (h₀ i hi)
  refine ⟨q,fun A hA => ?_⟩
  have ⟨hIA,hAO⟩ := diskTraces_between hk hA
  obtain ⟨c,r,θ,hr,hI,hO,htrace⟩ := mem_diskTraces.mp hA
  have hraw := diskTraces_shell hk hr hI hO
  let c' := normalizePoint c₀ r₀ c
  have hrad : 1/2 ≤ r/r₀ := by
    rw [le_div_iff₀ hr₀]
    linarith [hmin c r hr hraw]
  have hnorm (i) (hi : i ∈ S) : NearBoundary e c' (r/r₀) (q i) :=
    normalize_shell hr₀ (hraw i hi)
  let small : Bool := decide (‖c'‖ < 1/4)
  have hsmall : small = true ↔ ‖c'‖ < 1/4 := decide_eq_true_iff
  let T := halfTrace q (unitDirection c')
  have hT : T ∈ halfPatterns q := half_mem_patterns q _
  obtain ⟨τ₁,hτ₁⟩ := cluster_shift q S rfl hk hrad href hnorm small hsmall true
  obtain ⟨τ₂,hτ₂⟩ := cluster_shift q S rfl hk hrad href hnorm small hsmall false
  let u := facetDirection k q small
  let a := r*Real.cos e
  let w (τ : ℝ) := wave (θ+gap k*((⌊(τ-(θ+gap k/2))/gap k⌋ : ℤ)+1/2))
  let tests (τ : ℝ) : Finset (ι × Fin 401) :=
    Finset.univ.filter (fun x => dot (w τ*u x) (p x.1-c) ≤ a)
  have htest τ : tests τ ∈ testPatterns p u := tests_mem_patterns p u (w τ) c a
  have hlocal (τ : ℝ) (i : ι) (hi : i ∈ S)
      (h : ‖unitDirection (q i-c')-wave (baseline small (q i)+τ)‖ ≤ 100*e) :
      i ∈ A ↔ i ∈ acceptedTests (tests τ) := by
    have hn : p i-c ≠ 0 := norm_pos_iff.mp ((half_pos hr).trans_le (hraw i hi).1)
    have hn' : unitDirection (q i-c') = unitDirection (p i-c) := normalize_direction hr₀
    rw [hn'] at h
    rw [htrace, acceptedTests_iff]
    have he := polygon_mem_window hk (θ := θ) hr hn h
    simpa only [tests, w, u, facetDirection, a, e, Finset.mem_filter, Finset.mem_univ, true_and]
      using he
  apply Finset.mem_biUnion.mpr
  refine ⟨small,Finset.mem_univ _,Finset.mem_image.mpr ?_⟩
  refine ⟨(T,tests τ₁,tests τ₂),?_,?_⟩
  · exact Finset.mem_product.mpr ⟨hT,Finset.mem_product.mpr ⟨htest _,htest _⟩⟩
  change I ∪ (S ∩ T ∩ acceptedTests (tests τ₁)) ∪ ((S \ T) ∩ acceptedTests (tests τ₂)) = A
  ext i
  have hTi : i ∈ T ↔ upperHalf (unitDirection c') (q i) := by simp [T, halfTrace]
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  by_cases hiI : i ∈ I
  · simp [hiI, hIA hiI]
  have hiS : i ∈ S ↔ i ∈ O := by simp [S, hiI]
  by_cases hi : i ∈ S
  · by_cases ht : i ∈ T
    · have hs : true = true ↔ upperHalf (unitDirection c') (q i) := by simp [(hTi.mp ht)]
      simpa [hiI, hi, ht] using (hlocal τ₁ i hi (hτ₁ i hi hs)).symm
    · have hs : false = true ↔ upperHalf (unitDirection c') (q i) := by
        simp [show ¬ upperHalf (unitDirection c') (q i) from fun h => ht (hTi.mpr h)]
      simpa [hiI, hi, ht] using (hlocal τ₂ i hi (hτ₂ i hi hs)).symm
  · have hno : i ∉ A := fun h => hi (hiS.mpr (hAO h))
    simp [hiI, hi, hno]


/- Counting the covers and comparing the resulting polynomial with the number of subsets. -/

private def testFactor : ℕ := 6*401^5

private def tracesFactor : ℕ := 6*testFactor^2

private theorem testPatterns_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℂ) (u : ι × Fin 401 → ℂ) :
    (testPatterns p u).card ≤ testFactor*(Fintype.card ι+1)^5 := by
  let m := Fintype.card ι
  have hb : m*401+1 ≤ 401*(m+1) := by omega
  unfold testPatterns
  calc
    _ ≤ 6*(m*401+1)^5 := by
      simpa only [Fintype.card_prod, Fintype.card_fin, show 5+1=6 by decide]
        using linearPatterns_card (fun x : ι × Fin 401 => testFeatures (u x) (p x.1))
    _ ≤ 6*(401*(m+1))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = _ := by rw [mul_pow]; unfold testFactor; ring

private theorem traceCover_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι → ℂ) (k : ℕ) (I S : Finset ι) (small : Bool) :
    (traceCover p q k I S small).card ≤ 3*testFactor^2*(Fintype.card ι+1)^12 := by
  classical
  let m := Fintype.card ι
  unfold traceCover
  dsimp only
  apply Finset.card_image_le.trans
  simp only [Finset.card_product]
  have hhalf : (halfPatterns q).card ≤ 3*(m+1)^2 :=
    linearPatterns_card _
  have ht := testPatterns_card p (facetDirection k q small)
  calc
    _ ≤ (3*(m+1)^2)*(testFactor*(m+1)^5*(testFactor*(m+1)^5)) :=
      Nat.mul_le_mul hhalf (Nat.mul_le_mul ht ht)
    _ = _ := by
      change 3*(m+1)^2*(testFactor*(m+1)^5*(testFactor*(m+1)^5)) = 3*testFactor^2*(m+1)^12
      ring

private theorem diskTraces_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℂ) (k : ℕ) (hk : 3 ≤ k) (hp : Function.Injective p) (I O : Finset ι) :
    (diskTraces p k I O).card ≤ tracesFactor*(Fintype.card ι+1)^12 := by
  classical
  let S := O \ I
  let m := Fintype.card ι
  by_cases hS : 2 ≤ S.card
  · by_cases hex : (diskTraces p k I O).Nonempty
    · obtain ⟨q,hq⟩ := diskTraces_subset_cover hk hp hS hex
      refine (Finset.card_le_card hq).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.univ : Finset Bool)
        (traceCover p q k I S) (3*testFactor^2*(m+1)^12)
        (fun small _ => traceCover_card p q k I S small)
      rw [Finset.card_univ, Fintype.card_bool] at hb
      exact hb.trans_eq (by unfold tracesFactor; ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hex, Finset.card_empty]
      exact Nat.zero_le _
  have hsub : diskTraces p k I O ⊆ (S.powerset.image (fun B => I ∪ B)) := by
    intro A hA
    obtain ⟨hI,hO⟩ := diskTraces_between hk hA
    apply Finset.mem_image.mpr
    refine ⟨A \ I,Finset.mem_powerset.mpr ?_,?_⟩
    · intro i hi
      exact Finset.mem_sdiff.mpr ⟨hO (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
    · ext i
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hi | hi)
        · exact hI hi
        · exact hi.1
      · intro hi
        by_cases h : i ∈ I
        · exact Or.inl h
        · exact Or.inr ⟨hi,h⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_powerset]
  have hh : S.card ≤ 1 := by omega
  refine (Nat.pow_le_pow_right (by decide) hh).trans ?_
  have hf : 2 ≤ tracesFactor := by decide
  have hm : 0 < (m+1)^12 := by positivity
  exact hf.trans (Nat.le_mul_of_pos_right _ hm)

private noncomputable def polygonTraces {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℂ) (k : ℕ) : Finset (Finset ι) := by
  classical
  exact ((diskPatterns p) ×ˢ (diskPatterns p)).biUnion
    (fun (I,O) => diskTraces p k I O)

private theorem polygonTraces_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℂ) (k : ℕ) (hk : 3 ≤ k) (hp : Function.Injective p) :
    (polygonTraces p k).card ≤ (25*tracesFactor)*(Fintype.card ι+1)^20 := by
  classical
  let m := Fintype.card ι
  unfold polygonTraces
  apply (Finset.card_biUnion_le_card_mul _ _ (tracesFactor*(m+1)^12)
    (fun (I,O) _ => diskTraces_card p k hk hp I O)).trans
  rw [Finset.card_product]
  have hdisk : (diskPatterns p).card ≤ 5*(m+1)^4 := linearPatterns_card _
  calc
    _ ≤ (5*(m+1)^4*(5*(m+1)^4))*(tracesFactor*(m+1)^12) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hdisk hdisk)
    _ = _ := by
      change 5*(m+1)^4*(5*(m+1)^4)*(tracesFactor*(m+1)^12) = (25*tracesFactor)*(m+1)^20
      ring

private theorem polygon_trace_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℂ)
    {k : ℕ} (hk : 3 ≤ k) (A : Finset ι) {c : ℂ} {r θ : ℝ} (hr : 0 < r)
    (hA : ∀ i, i ∈ A ↔ p i ∈ regularPolygon k c r θ) : A ∈ polygonTraces p k := by
  classical
  let a := r*Real.cos (gap k/2)
  let I := Finset.univ.filter (fun i => ‖p i-c‖ ≤ a)
  let O := Finset.univ.filter (fun i => ‖p i-c‖ ≤ r)
  have ha : 0 ≤ a := mul_nonneg hr.le ((by norm_num : (0 : ℝ) ≤ 1/2).trans (half_gap_cos hk))
  refine Finset.mem_biUnion.mpr ⟨(I,O),Finset.mem_product.mpr
    ⟨disk_mem_patterns p c ha,disk_mem_patterns p c hr.le⟩, mem_diskTraces.mpr ?_⟩
  exact ⟨c,r,θ,hr,fun i => by simp [I,a],fun i => by simp [O],hA⟩

private theorem shattered_card_bound {k : ℕ} (hk : 3 ≤ k) (C : Finset ℂ)
    (hC : OMA.S_mo_419047.Shatters (regularPolygons k) C) :
    2^C.card ≤ (25*tracesFactor)*(C.card+1)^20 := by
  classical
  let p : C → ℂ := Subtype.val
  have he : (Finset.univ : Finset (Finset C)) = polygonTraces p k := by
    refine Finset.Subset.antisymm (fun A _ => ?_) (Finset.subset_univ _)
    let f : C ↪ ℂ := Function.Embedding.subtype _
    let D := A.map f
    have hD : D ⊆ C := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
      exact j.2
    obtain ⟨P,hP,htrace⟩ := hC D hD
    obtain ⟨c,r,θ,hr,rfl⟩ := hP
    refine polygon_trace_mem p hk A (c := c) (θ := θ) hr (fun i => ?_)
    change i ∈ A ↔ (i : ℂ) ∈ regularPolygon k c r θ
    rw [htrace i.val i.2]
    constructor
    · intro hi
      exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
    · intro hi
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hi
      exact (Subtype.ext he) ▸ hj
  have hcnt := polygonTraces_card p k hk Subtype.val_injective
  rw [← he, ← Finset.powerset_univ, Finset.card_powerset, Finset.card_univ, Fintype.card_coe] at hcnt
  exact hcnt

private theorem eventual_exponential_dominance (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, K*(n+1)^20 < 2^n := by
  let A : ℝ := (K : ℝ)*2^20
  have hlim : Tendsto (fun n : ℕ => A*((n : ℝ)^20*(1/2 : ℝ)^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := A)).mul
        (tendsto_pow_const_mul_const_pow_of_abs_lt_one 20 (by norm_num : |(1/2 : ℝ)| < 1))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  refine ⟨max M 1,fun n hn => ?_⟩
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right hn)
  have hp : (0 : ℝ) < (1/2 : ℝ)^n := by positivity
  have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ (n : ℝ)+1 by positivity)
    (show (n : ℝ)+1 ≤ 2*(n : ℝ) by linarith) 20
  have hbound : (K : ℝ)*((n : ℝ)+1)^20*(1/2 : ℝ)^n ≤ A*((n : ℝ)^20*(1/2 : ℝ)^n) := by
    calc
      _ ≤ (K : ℝ)*(2*(n : ℝ))^20*(1/2 : ℝ)^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hp.le
      _ = _ := by rw [mul_pow]; dsimp [A]; ring
  have hcancel : (2 : ℝ)^n*(1/2 : ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  have hz := hbound.trans_lt (hM n (le_of_max_le_left hn))
  have hh : (K : ℝ)*((n : ℝ)+1)^20 < (2 : ℝ)^n :=
    (mul_lt_mul_iff_of_pos_right hp).mp (hz.trans_eq hcancel.symm)
  exact_mod_cast hh

theorem OMA.solution : type_of% @OMA.S_mo_419047.main := by
  obtain ⟨N,hN⟩ := eventual_exponential_dominance (25*tracesFactor)
  refine ⟨N,fun k hk C hC => ?_⟩
  by_contra! hh
  exact (Nat.not_lt_of_ge (shattered_card_bound hk C hC)) (hN _ hh.le)
