import OMAStatements.S_mo_511424

/-!
# Regular polygons on concurrent circles

MathOverflow 511424, asked by Đào Thanh Oai.
Earlier work in open-math-agents includes the twelve-circle obstruction
in PR #131791 and the full classification in PR #171144. The statement
builds on PR #111898. This shorter proof uses a different obstruction.

For three circles, rotate the two remaining circles about their common point.
For four or more, use centers 1, -1/2 and a family escaping to infinity on
the real axis. The first two complex moments of the real projections give
closed necessary conditions, incompatible with the limiting reciprocals.
-/

open Complex Filter Topology Finset
open scoped ComplexConjugate
open OMA.S_mo_511424

noncomputable section
namespace CircleSelection

def root (n : ℕ) : ℂ := exp (2 * Real.pi * I / (n : ℂ))

theorem phase_eq_pow {n : ℕ} (i : Fin n) : phase n i = root n ^ i.val := by
  unfold phase root
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem phase_inj {n : ℕ} (hn : 0 < n) : Function.Injective (phase n) := by
  intro i j h
  rw [phase_eq_pow, phase_eq_pow] at h
  exact Fin.ext ((Complex.isPrimitiveRoot_exp n hn.ne').pow_inj i.isLt j.isLt h)

theorem phase_norm {n : ℕ} (i : Fin n) : ‖phase n i‖ = 1 := by
  rw [phase_eq_pow, norm_pow]
  have h : ‖root n‖ = 1 := by
    unfold root
    rw [show 2 * (Real.pi : ℂ) * I / (n : ℂ) =
      ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h, one_pow]

theorem phase_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : 0 < k) (hkn : k < n) :
    ∑ i, phase n (σ i) ^ k = 0 := by
  have hprim : IsPrimitiveRoot (root n) n :=
    Complex.isPrimitiveRoot_exp n (by omega)
  rw [Equiv.sum_comp σ (fun i => phase n i ^ k)]
  simp_rw [phase_eq_pow, ← pow_mul, Nat.mul_comm _ k, pow_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (root n ^ k) ^ i)]
  apply (mul_eq_zero.mp (show (∑ i ∈ range n, (root n ^ k) ^ i) * (root n ^ k - 1) = 0 from
    by rw [geom_sum_mul, ← pow_mul, Nat.mul_comm k n, pow_mul, hprim.pow_eq_one, one_pow, sub_self])).resolve_right
  exact sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt hk.ne' hkn)

def moment {n : ℕ} (u : Fin n → ℂ) (f : Fin n → ℝ) (k : ℕ) : ℂ :=
  ∑ i, (f i : ℂ) * u i ^ k

theorem project {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) (z w : ℂ) :
    let u := fun i => phase n (σ i)
    let f := fun i => 2 * (z + w * u i).re
    moment u f 0 = n * (2 * (z.re : ℂ)) ∧
    moment u f 1 = n * conj w ∧ moment u f 2 = 0 := by
  intro u f
  have h1 : ∑ i, u i = 0 := by simpa [u] using phase_sum σ 1 (by decide) (by omega)
  have h2 : ∑ i, u i ^ 2 = 0 := phase_sum σ 2 (by decide) (by omega)
  have h3 : ∑ i, u i ^ 3 = 0 := phase_sum σ 3 (by decide) (by omega)
  have hc : ∑ i, conj (u i) = 0 := by rw [← map_sum, h1, map_zero]
  have hunit (i : Fin n) : u i * conj (u i) = 1 := by
    rw [Complex.mul_conj, normSq_eq_norm_sq, phase_norm, one_pow, ofReal_one]
  have hf (i : Fin n) : (f i : ℂ) = 2 * (z.re : ℂ) + w * u i + conj w * conj (u i) := by
    change ((2 * (z + w * u i).re : ℝ) : ℂ) = _
    rw [← add_conj, map_add, map_mul, ← ofReal_ofNat, ← ofReal_mul, ← add_conj]
    ring
  have hg (i : Fin n) : (f i : ℂ) * u i =
      2 * (z.re : ℂ) * u i + w * u i ^ 2 + conj w := by
    rw [hf]
    linear_combination conj w * hunit i
  have hh (i : Fin n) : (f i : ℂ) * u i ^ 2 =
      2 * (z.re : ℂ) * u i ^ 2 + w * u i ^ 3 + conj w * u i := by
    rw [hf]
    linear_combination (conj w * u i) * hunit i
  refine ⟨?_,?_,?_⟩
  · simp only [moment, pow_zero, mul_one, hf, sum_add_distrib, ← mul_sum, h1, hc,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero]
    ring
  · simp only [moment, pow_one, hg, sum_add_distrib, ← mul_sum, h1, h2,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, zero_add]
  · simp only [moment, hh, sum_add_distrib, ← mul_sum, h1, h2, h3, mul_zero, add_zero]

/-- A nonzero common point of two circles through zero after a rotation. -/
theorem rotated_meet (a b η : ℂ) (hu : normSq η = 1)
    (hn : (η * a * conj b).im ≠ 0) :
    ∃ x : ℂ, x ≠ 0 ∧ ‖x - a‖ = ‖a‖ ∧ ‖η * x - b‖ = ‖b‖ := by
  let v := I * (a - conj η * b)
  let h := (v * conj a).re
  have ha : h = -(η * a * conj b).im := by
    simp only [h, v, mul_re, mul_im, sub_re, sub_im, I_re, I_im, conj_re, conj_im]
    ring
  have hb : (η * v * conj b).re = h := by
    have he : η * v * conj b =
        I * (η * a * conj b - (η * conj η) * (b * conj b)) := by unfold v; ring
    rw [he, mul_conj, mul_conj, ha]
    simp
  have hh : h ≠ 0 := ha.symm ▸ neg_ne_zero.mpr hn
  have hv : v ≠ 0 := by
    intro e
    apply hh
    simp [h,e]
  let s := (2 * h) / normSq v
  have hnz : normSq v ≠ 0 := mt normSq_eq_zero.mp hv
  have hs : s * normSq v = 2 * h := div_mul_cancel₀ _ hnz
  have hsn : s ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hh) hnz
  have eqdist (r y : ℂ) (hy : normSq y = normSq v) (hd : (y * conj r).re = h) :
      ‖(s : ℂ) * y - r‖ = ‖r‖ := by
    rw [Complex.norm_def, Complex.norm_def, normSq_sub, normSq_mul, normSq_ofReal, hy,
        mul_assoc (s : ℂ) y, re_ofReal_mul, hd, mul_assoc s s, hs]
    congr 1
    ring
  refine ⟨(s : ℂ) * v, mul_ne_zero (ofReal_ne_zero.mpr hsn) hv,
    eqdist a v rfl rfl, ?_⟩
  rw [mul_left_comm]
  exact eqdist b (η * v) (by rw [normSq_mul, hu, one_mul]) hb

/-- One of the two assignments of the remaining circles is transverse. -/
theorem orientation (a b η : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : η.re ≠ 0) (hi : η.im ≠ 0) :
    (η * a * conj b).im ≠ 0 ∨ (η * b * conj a).im ≠ 0 := by
  by_contra! e
  obtain ⟨h,k⟩ := e
  have he : a * conj b = 0 := by
    rw [Complex.ext_iff]
    simp only [mul_im, mul_re, conj_im, conj_re, zero_re, zero_im] at *
    constructor
    · apply (mul_eq_zero.mp (show η.im * (a.re * b.re - a.im * -b.im) = 0 by
        linarith)).resolve_left hi
    · apply (mul_eq_zero.mp (show η.re * (a.re * -b.im + a.im * b.re) = 0 by
        linarith)).resolve_left hr
  exact mul_ne_zero ha (by simpa using hb) he

theorem turn_props : normSq (root 3 + 1) = 1 ∧ (root 3 + 1).re ≠ 0 ∧
    (root 3 + 1).im ≠ 0 := by
  have hp : IsPrimitiveRoot (root 3) 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have h : (1 : ℂ) + root 3 + root 3 ^ 2 = 0 := by
    simpa [sum_range_succ] using hp.geom_sum_eq_zero (by decide)
  have hn : normSq (root 3) = 1 := by
    have he : root 3 = phase 3 ⟨1, by decide⟩ := by rw [phase_eq_pow]; exact (pow_one _).symm
    rw [he, normSq_eq_norm_sq, phase_norm, one_pow]
  have hq := congrArg Complex.re h
  simp only [normSq_apply, pow_two, add_re, add_im, one_re, one_im, mul_re, zero_re] at *
  have hi : (root 3).im ≠ 0 := by
    intro e
    nlinarith [sq_nonneg ((root 3).re + 1/2)]
  have e := congrArg Complex.im h
  simp only [add_im, mul_im, one_im, zero_im] at e
  have he : 1 + 2*(root 3).re = 0 :=
    (mul_eq_zero.mp (show (root 3).im * (1 + 2*(root 3).re) = 0 by linarith)).resolve_left hi
  exact ⟨by linarith, by linarith, by simpa using hi⟩

theorem triangle : RegularCircles 3 := by
  intro c r p hr _ hd
  let a := c 1 - p
  let b := c 2 - p
  have hp (i : Fin 3) : ‖c i - p‖ = r i := by rw [← dist_eq_norm, dist_comm, hd]
  have hn (i : Fin 3) : c i - p ≠ 0 := norm_pos_iff.mp ((hp i).symm ▸ hr i)
  let η := root 3 + 1
  obtain ⟨hu, hre, him⟩ := turn_props
  have aux : ∃ (x : ℂ) (σ : Equiv.Perm (Fin 3)), x ≠ 0 ∧
      dist (p + x) (c (σ 1)) = r (σ 1) ∧ dist (p + η*x) (c (σ 2)) = r (σ 2) ∧ σ 0 = 0 := by
    have hshift (x : ℂ) (i : Fin 3) (h : ‖x - (c i - p)‖ = ‖c i - p‖) :
        dist (p+x) (c i) = r i := by
      rw [dist_eq_norm, show p+x-c i = x-(c i-p) by ring, h, hp]
    rcases orientation a b η (hn 1) (hn 2) hre him with h|h
    · obtain ⟨x,hx,h1,h2⟩ := rotated_meet a b η hu h
      exact ⟨x,Equiv.refl _,hx,hshift _ 1 h1,hshift _ 2 h2,rfl⟩
    · obtain ⟨x,hx,h1,h2⟩ := rotated_meet b a η hu h
      exact ⟨x,Equiv.swap 1 2,hx,by simpa using hshift _ 2 h1,by simpa using hshift _ 1 h2,by decide⟩
  obtain ⟨x,σ,hx,h1,h2,h0⟩ := aux
  have hζ : root 3 - 1 ≠ 0 := sub_ne_zero.mpr (by
    have h := (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_ne_one_of_pos_of_lt
      (l:=1) (by decide) (by decide)
    simpa [root] using h)
  let w := x / (root 3 - 1)
  have hw : w * (root 3 - 1) = x := div_mul_cancel₀ _ hζ
  refine ⟨p - w, w, div_ne_zero hx hζ, σ.symm, ?_⟩
  intro i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [Equiv.symm_apply_apply, phase_eq_pow]
  fin_cases j
  · change dist (p - w + w * root 3 ^ 0) (c (σ 0)) = r (σ 0)
    simpa [h0] using hd (σ 0)
  · change dist (p - w + w * root 3 ^ 1) (c (σ 1)) = r (σ 1)
    rw [show p - w + w * root 3 ^ 1 = p + x by rw [← hw]; ring]
    exact h1
  · change dist (p - w + w * root 3 ^ 2) (c (σ 2)) = r (σ 2)
    rw [show p - w + w * root 3 ^ 2 = p + η*x by rw [← hw]; unfold η; ring]
    exact h2

abbrev Pair := ℂ × ℂ
abbrev UnitPair := ↥(Metric.sphere (0 : Pair) 1)

def dataAt {n : ℕ} (u : Fin n → ℂ) (t : Fin n → ℝ) (p : Pair) (i : Fin n) : ℝ :=
  t i * normSq (p.1 + p.2 * u i)

/-- Homogeneous consequences of the circle equations that survive normalization. -/
def compatible {n : ℕ} (u : Fin n → ℂ) (t : Fin n → ℝ) (p : Pair) : Prop :=
  let M := moment u (dataAt u t p)
  M 2 = 0 ∧ M 1 * (2 * (p.1.re : ℂ)) = M 0 * conj p.2 ∧ (M 1 * p.2).im = 0

theorem compat_of_project {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n))
    (t : Fin n → ℝ) (p : Pair) (s : ℝ)
    (h : ∀ i, dataAt (phase n ∘ σ) t p i =
      s * (2 * (p.1 + p.2 * phase n (σ i)).re)) :
    compatible (phase n ∘ σ) t p := by
  let u := phase n ∘ σ
  let f : Fin n → ℝ := fun i => 2 * (p.1 + p.2 * u i).re
  have hm (k : ℕ) : moment u (dataAt u t p) k = (s : ℂ) * moment u f k := by
    unfold moment
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h, ofReal_mul, mul_assoc]
    rfl
  obtain ⟨h0, h1, h2⟩ := project hn σ p.1 p.2
  change moment u f 0 = _ at h0
  change moment u f 1 = _ at h1
  change moment u f 2 = _ at h2
  change compatible u t p
  unfold compatible
  dsimp only
  rw [hm 2, hm 1, hm 0, h0, h1, h2]
  refine ⟨mul_zero _, by ring, ?_⟩
  rw [mul_assoc, mul_assoc, mul_comm (conj p.2), mul_conj]
  simp

theorem circle_eq (a : ℝ) (ha : a ≠ 0) (v : ℂ)
    (h : dist v (a : ℂ) = ‖(a : ℂ)‖) :
    a⁻¹ * normSq v = 2 * v.re := by
  rw [dist_eq_norm] at h
  have e := congrArg (fun d : ℝ => d ^ 2) h
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_sub, conj_ofReal, mul_re, ofReal_re, ofReal_im] at e
  rw [show normSq v = a * (2 * v.re) by linarith, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

theorem normalize {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n))
    (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) (z w : ℂ) (hw : w ≠ 0)
    (hv : ∀ i, dist (z + w * phase n (σ i)) (a i : ℂ) = ‖(a i : ℂ)‖) :
    ∃ p : UnitPair, compatible (phase n ∘ σ) (fun i => (a i)⁻¹) p.val := by
  let s := ‖(z,w)‖⁻¹
  have hnz : (z,w) ≠ (0 : Pair) := fun h => hw (congrArg Prod.snd h)
  have hs : s * ‖(z,w)‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnz)
  have hm : s • (z,w) ∈ Metric.sphere (0 : Pair) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by unfold s; positivity)]
    exact hs
  refine ⟨⟨_, hm⟩, compat_of_project hn σ _ _ s ?_⟩
  intro i
  have he := circle_eq _ (ha i) _ (hv i)
  change (a i)⁻¹ * normSq ((s : ℂ) * z + (s : ℂ) * w * phase n (σ i)) =
    s * (2 * ((s : ℂ) * z + (s : ℂ) * w * phase n (σ i)).re)
  rw [mul_assoc (s : ℂ) w, ← mul_add, normSq_mul, normSq_ofReal, re_ofReal_mul]
  linear_combination (s*s) * he

def possible {n : ℕ} (u : Fin n → ℂ) : Set (Fin n → ℝ) :=
  {t | ∃ p : UnitPair, compatible u t p.val}

theorem closed_possible {n : ℕ} (u : Fin n → ℂ) : IsClosed (possible u) := by
  let _ : CompactSpace UnitPair := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Pair) 1)
  let E : Set ((Fin n → ℝ) × UnitPair) := {x | compatible u x.1 x.2.val}
  have hE : IsClosed E := by
    unfold E compatible
    dsimp only
    have cm (k : ℕ) : Continuous (fun x : (Fin n → ℝ) × UnitPair =>
        moment u (dataAt u x.1 x.2.val) k) := by
      unfold moment dataAt
      simp only [normSq_eq_norm_sq]
      fun_prop
    refine IsClosed.inter (isClosed_eq (cm 2) continuous_const) (IsClosed.inter ?_ ?_)
    · exact isClosed_eq ((cm 1).mul (by fun_prop)) ((cm 0).mul (by fun_prop))
    · exact isClosed_eq (Complex.continuous_im.comp ((cm 1).mul (by fun_prop))) continuous_const
  have hp : possible u = Prod.fst '' E := by
    ext t
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨(t,p),hp,rfl⟩
    · rintro ⟨⟨t,p⟩,hp,rfl⟩
      exact ⟨p,hp⟩
  rw [hp]
  exact isClosedMap_fst_of_compactSpace E hE

def twoTerms {n : ℕ} (a b i : Fin n) : ℝ :=
  (if a = i then 1 else 0) - (if b = i then 2 else 0)

theorem two_moment {n : ℕ} (u : Fin n → ℂ) (a b : Fin n) (p : Pair) (k : ℕ) :
    moment u (dataAt u (twoTerms a b) p) k =
    (normSq (p.1 + p.2 * u a) : ℂ) * u a ^ k -
    ((2 * normSq (p.1 + p.2 * u b) : ℝ) : ℂ) * u b ^ k := by
  unfold moment dataAt twoTerms
  simp only [sub_mul, ofReal_sub, sum_sub_distrib, ite_mul, zero_mul, one_mul,
    apply_ite Complex.ofReal, ofReal_zero, Fintype.sum_ite_eq]

theorem vanish_pair (z w u v : ℂ) (huv : u ≠ v) (h1 : z + w*u = 0) (h2 : z + w*v = 0) :
    z = 0 ∧ w = 0 := by
  have e : w * (u-v) = 0 := by linear_combination h1 - h2
  have hw := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr huv)
  exact ⟨by simpa [hw] using h1,hw⟩

/-- At a two-point limit the second moment forces opposite phases and equal
weighted masses. The first moment then forces equal unweighted masses. -/
theorem obstruct {n : ℕ} (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (a b : Fin n) (hab : u a ≠ u b) : twoTerms a b ∉ possible u := by
  rintro ⟨⟨⟨z,w⟩,hp⟩,hc⟩
  rw [Metric.mem_sphere, dist_zero_right] at hp
  change compatible u (twoTerms a b) (z,w) at hc
  unfold compatible at hc
  dsimp only at hc
  simp only [two_moment, pow_one, pow_zero, mul_one] at hc
  obtain ⟨h2,h1,hr⟩ := hc
  let A := normSq (z + w * u a)
  let B := 2 * normSq (z + w * u b)
  have hAB : (A : ℂ) * u a ^ 2 = (B : ℂ) * u b ^ 2 := sub_eq_zero.mp h2
  have he : A = B := by
    have e := congrArg norm hAB
    have hA : 0 ≤ A := normSq_nonneg _
    have hB : 0 ≤ B := mul_nonneg (by norm_num) (normSq_nonneg _)
    simpa only [norm_mul, norm_pow, hu, one_pow, mul_one, norm_real,
      Real.norm_of_nonneg hA, Real.norm_of_nonneg hB] using e
  have ha : A ≠ 0 := by
    intro e
    have hb : B = 0 := he.symm.trans e
    have hnb : normSq (z + w * u b) = 0 := by unfold B at hb; linarith
    obtain ⟨hz,hw⟩ := vanish_pair z w _ _ hab (normSq_eq_zero.mp e) (normSq_eq_zero.mp hnb)
    rw [hz,hw] at hp
    change ‖(0 : Pair)‖ = 1 at hp
    exact zero_ne_one ((norm_zero (E := Pair)).symm.trans hp)
  have hu0 : u a ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hcA : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
  rw [← he] at hAB
  have hsq := mul_left_cancel₀ hcA hAB
  have hv : u b = -u a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · contradiction
    · rw [h, neg_neg]
  change ((A : ℂ)*u a - (B : ℂ)*u b) * (2 * (z.re : ℂ)) =
    ((A : ℂ)-(B : ℂ)) * conj w at h1
  change (((A : ℂ)*u a - (B : ℂ)*u b)*w).im = 0 at hr
  rw [← he, hv, sub_self, zero_mul, mul_neg, sub_neg_eq_add, ← two_mul] at h1
  have hz : z.re = 0 := by
    have h := (mul_eq_zero.mp h1).resolve_left
      (mul_ne_zero two_ne_zero (mul_ne_zero hcA hu0))
    exact ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)
  have hw : (w * u a).im = 0 := by
    rw [← he, hv, show ((A : ℂ)*u a - (A : ℂ)* -u a)*w =
      (2 : ℂ) * ((A : ℂ)*(w*u a)) by ring] at hr
    norm_num at hr
    exact hr.resolve_left ha
  have hnorm : normSq (z + w * u b) = normSq (z + w * u a) := by
    rw [hv, mul_neg]
    simp only [normSq_apply, add_re, add_im, neg_re, neg_im, hz, hw]
    ring
  apply ha
  unfold B at he
  rw [hnorm] at he
  change A = 2 * A at he
  linarith

/-- The centers are 1 and -1/2, followed by distinct real centers tending to infinity. -/
def center {n : ℕ} (a b : Fin n) (m : ℕ) (i : Fin n) : ℝ :=
  if a = i then 1 else if b = i then -(1/2) else (m : ℝ) + (i.val + 2 : ℝ)

theorem center_ne {n : ℕ} (a b : Fin n) (m : ℕ) (i : Fin n) :
    center a b m i ≠ 0 := by
  unfold center
  split_ifs <;> first | (norm_num; done) | positivity

theorem center_inj {n : ℕ} (a b : Fin n) (m : ℕ) :
    Function.Injective (center a b m) := by
  intro i j h
  have mi : (0 : ℝ) ≤ m := by positivity
  have hi : (0 : ℝ) ≤ i.val := by positivity
  have hj : (0 : ℝ) ≤ j.val := by positivity
  unfold center at h
  split_ifs at h <;> try grind
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

theorem limit_center {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    Tendsto (fun m : ℕ => fun i => (center a b m i)⁻¹) atTop (𝓝 (twoTerms a b)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases e : a = i
  · subst i
    simp [center,twoTerms,Ne.symm hab]
  by_cases f : b = i
  · subst i
    simp [center,twoTerms,hab]
  · simpa [center,twoTerms,e,f,Function.comp_def] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_atTop_add_const_right atTop
        (i.val + 2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))))

theorem exclusion (n : ℕ) (hn : 4 ≤ n) : ¬ RegularCircles n := by
  intro h
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let S := ⋃ σ : Equiv.Perm (Fin n), possible (phase n ∘ σ)
  have hclosed : IsClosed S := isClosed_iUnion_of_finite (fun σ => closed_possible _)
  have hm (m : ℕ) : (fun i => (center a b m i)⁻¹) ∈ S := by
    let c : Fin n → ℂ := fun i => (center a b m i : ℂ)
    have hi (i : Fin n) : 0 < ‖c i‖ := norm_pos_iff.mpr (ofReal_ne_zero.mpr (center_ne a b m i))
    obtain ⟨z,w,hw,σ,hv⟩ := h c (fun i => ‖c i‖) 0 hi
      (fun _ _ hij => Or.inl (fun e => hij (center_inj a b m (ofReal_injective e))))
      (fun i => dist_zero_left _)
    exact Set.mem_iUnion.mpr ⟨σ, normalize hn σ (center a b m) (center_ne a b m) z w hw hv⟩
  have hl := hclosed.mem_of_tendsto (limit_center a b hab) (Eventually.of_forall hm)
  obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hl
  exact obstruct (phase n ∘ σ) (fun i => phase_norm _) a b
    (fun he => hab (σ.injective (phase_inj (by omega) he))) hσ

end CircleSelection
end

theorem OMA.solution : type_of% @OMA.S_mo_511424.main := by
  intro n hn
  constructor
  · intro h
    by_contra hne
    exact CircleSelection.exclusion n (by omega) h
  · rintro rfl
    exact CircleSelection.triangle
