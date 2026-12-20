import OMAStatements.S_mo_380895
import Mathlib

-- Problem: mo-380895
-- Upstream: https://mathoverflow.net/questions/380895
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_380895
namespace OMA.Aux_mo_380895

lemma inverseStep {K : Type} [DivisionRing K] (a b z : K)
    (hd : 1 - b * z ≠ 0) (hn : 1 - b * a ≠ 0)
    (hc : a * b * z = z * (b * a)) :
    let w := (z - a) * (1 - b * z)⁻¹
    (w + a) * (1 + b * w)⁻¹ = z := by
  intro w
  have hw : w * (1 - b * z) = z - a := by unfold w; rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
  have he : (1 + b * w) * (1 - b * z) = 1 - b * a := by
    rw [add_mul, mul_assoc, hw, one_mul, mul_sub]
    abel
  have h : 1 + b * w ≠ 0 := left_ne_zero_of_mul (he ▸ hn : (1 + b * w) * (1 - b * z) ≠ 0)
  apply (mul_inv_eq_iff_eq_mul₀ h).2
  apply mul_right_cancel₀ hd
  rw [mul_assoc z, he, add_mul, hw, mul_sub a, ← mul_assoc, hc, mul_one, mul_sub z, mul_one]
  abel

open Complex in
lemma cm (a z : ℂ) (ha : normSq a < 1) (hz : normSq z ≤ 1) :
    1 - star a * z ≠ 0 ∧ complexMobius (-a) (complexMobius a z) = z := by
  have hd (x : ℂ) (hx : normSq x ≤ 1) : 1 - star a * x ≠ 0 := by
    intro h
    have e := congrArg normSq (sub_eq_zero.mp h)
    rw [normSq_one, normSq_mul, star_def, normSq_conj] at e
    nlinarith [normSq_nonneg a]
  refine ⟨hd z hz, ?_⟩
  simpa only [complexMobius, div_eq_mul_inv, star_neg, neg_mul, sub_neg_eq_add] using
    inverseStep a (star a) z (hd z hz) (hd a ha.le) (by ring)

open Complex in
lemma sz (a x y : ℂ) :
    normSq (x - star a * y) - normSq (y - a * x) =
    (1 - normSq a) * (normSq x - normSq y) := by
  simp [normSq_apply]
  ring

open Quaternion in
lemma qm (a z : Quaternion ℝ) (ha : normSq a < 1) (hz : normSq z ≤ 1) :
    1 - star a * z ≠ 0 ∧ quatMobius (-a) (quatMobius a z) = z := by
  have hd (x : Quaternion ℝ) (hx : normSq x ≤ 1) : 1 - star a * x ≠ 0 := by
    intro h
    have e := congrArg normSq (sub_eq_zero.mp h)
    rw [map_one, map_mul, normSq_star] at e
    nlinarith [show 0 ≤ normSq a from normSq_nonneg]
  refine ⟨hd z hz, ?_⟩
  simpa only [quatMobius, star_neg, neg_mul, sub_neg_eq_add] using
    inverseStep a (star a) z (hd z hz) (hd a ha.le)
      (by rw [self_mul_star, star_mul_self, coe_commutes])

open Quaternion in
lemma qi (a z : Quaternion ℝ) (ha : normSq a < 1) (hz : normSq z ≤ 1) :
    1 - normSq (quatMobius a z) =
    (1 - normSq a) * (1 - normSq z) / normSq (1 - star a * z) := by
  have hd := normSq_ne_zero.mpr (qm a z ha hz).1
  rw [quatMobius, map_mul, normSq_inv, ← div_eq_mul_inv, sub_div' hd]
  congr 1
  simp only [sub_eq_add_neg, normSq_add, normSq_neg, map_mul, normSq_star, map_one]
  simp
  ring

open Quaternion in
lemma qpres (a z : Quaternion ℝ) (ha : normSq a < 1) :
    (normSq z < 1 → normSq (quatMobius a z) < 1) ∧
    (normSq z = 1 → normSq (quatMobius a z) = 1) := by
  constructor
  · intro hz
    apply sub_pos.mp
    rw [qi a z ha hz.le]
    exact div_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hz))
      (lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr (qm a z ha hz.le).1).symm)
  · intro hz
    have h := qi a z ha hz.le
    rw [hz, sub_self, mul_zero, zero_div] at h
    exact (sub_eq_zero.mp h).symm

lemma plane (a z : Quaternion ℝ) (ha : a.imK = 0) (hz : z.imK = 0) :
    (quatMobius a z).imK = 0 := by
  rw [quatMobius, Quaternion.inv_def, Algebra.mul_smul_comm]
  simp [ha, hz]
  right
  simp [show (1 : Quaternion ℝ).imK = 0 from rfl, show (1 : Quaternion ℝ).imI = 0 from rfl, show (1 : Quaternion ℝ).imJ = 0 from rfl]
  ring

lemma powers (x y : Quaternion ℝ) (hx : x^2 = -1) (hy : y^2 = -1) (n : ℕ) :
    x^n + (-x)^n = y^n + (-y)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h _ =>
    rw [pow_add, pow_add, pow_add, pow_add, neg_sq, neg_sq, hx, hy, ← add_mul, ← add_mul, h]

noncomputable def pair {S : Set (Quaternion ℝ)} (x : Quaternion ℝ)
    (h : x ∈ S) (k : -x ∈ S) : DiscreteProbOn S where
  n := 2
  pts := ![x,-x]
  w := fun _ => 1/2
  hpts := by intro i; fin_cases i <;> assumption
  hw_nn := by intro i; norm_num
  hw_sum := by norm_num [Fin.sum_univ_two]

lemma avg {S : Set (Quaternion ℝ)} (x : Quaternion ℝ)
    (h : x ∈ S) (k : -x ∈ S) {A : Type} [AddCommMonoid A] [Module ℝ A]
    (f : Quaternion ℝ → A) :
    expect (pair x h k) f = (1/2 : ℝ) • f x + (1/2 : ℝ) • f (-x) := by
  exact Fin.sum_univ_two (fun i : Fin 2 => (1/2 : ℝ) • f (![x,-x] i))

lemma witnesses (S : Set (Quaternion ℝ)) (hs : quatSphere2 ⊆ S) :
    ∃ μ ν : DiscreteProbOn S,
      (∀ n : ℕ, expect μ (fun q => q ^ n) = expect ν (fun q => q ^ n)) ∧
      (∀ n : ℕ, expect μ (fun q => (star q) ^ n) = expect ν (fun q => (star q) ^ n)) ∧
      expect μ (fun q => q.imI ^ 2) ≠ expect ν (fun q => q.imI ^ 2) := by
  let x : Quaternion ℝ := ⟨0,1,0,0⟩
  let y : Quaternion ℝ := ⟨0,0,1,0⟩
  have nx : Quaternion.normSq x = 1 := by rw [Quaternion.normSq_def']; norm_num [x]
  have ny : Quaternion.normSq y = 1 := by rw [Quaternion.normSq_def']; norm_num [y]
  have hx : x^2 = -1 := by
    rw [(Quaternion.sq_eq_neg_normSq (a := x)).mpr rfl, nx, Quaternion.coe_one]
  have hy : y^2 = -1 := by
    rw [(Quaternion.sq_eq_neg_normSq (a := y)).mpr rfl, ny, Quaternion.coe_one]
  refine ⟨pair x (hs ⟨rfl,nx⟩) (hs ⟨neg_zero, by rw [Quaternion.normSq_neg, nx]⟩),
    pair y (hs ⟨rfl,ny⟩) (hs ⟨neg_zero, by rw [Quaternion.normSq_neg, ny]⟩), ?_, ?_, ?_⟩
  · intro n
    simp [avg, ← smul_add, powers x y hx hy n]
  · intro n
    have h := powers (star x) (star y) (by rw [← star_pow, hx, star_neg, star_one])
      (by rw [← star_pow, hy, star_neg, star_one]) n
    simpa only [avg,
      star_neg, ← smul_add] using congrArg (fun t => (1/2 : ℝ) • t) h
  · rw [avg, avg]
    change (1/2 : ℝ) • (1 : ℝ)^2 + (1/2 : ℝ) • (-1 : ℝ)^2 ≠
      (1/2 : ℝ) • (0 : ℝ)^2 + (1/2 : ℝ) • (-(0 : ℝ))^2
    norm_num

open Complex

lemma lagrange (z a : Fin 2 → ℂ) :
    normSq (c2Inner z a) + normSq (z 0 * a 1 - z 1 * a 0) = c2NormSq z * c2NormSq a := by
  simp [c2Inner, c2NormSq, normSq_apply]
  ring

lemma castN (x : ℂ) : (normSq x : ℂ) = x * star x := (mul_conj x).symm

lemma expandN (a z : Fin 2 → ℂ) (s : ℝ) (c : ℂ) :
    (c2NormSq (fun j => c * a j - s * z j) : ℂ) =
      c * star c * (c2NormSq a : ℂ) - s * star c * c2Inner z a -
      s * c * star (c2Inner z a) + (s : ℂ)^2 * c2NormSq z := by
  simp only [c2NormSq, ofReal_add, castN, c2Inner, star_sub, star_add, star_mul,
    show star (s : ℂ) = s from conj_ofReal _, star_star]
  ring

lemma scalarN (s c t u v Z : ℂ) (ht : t = (1-c)*(1+s)) (hu : u = (1-v)*(1+s)) :
    (1-t)*(1-u) - (c*v*(1-s^2) - s*v*t - s*c*u + s^2*Z) = s^2*(1-Z) := by
  rw [ht, hu]
  ring

lemma innerW (a z : Fin 2 → ℂ) (s c d : ℂ) :
    c2Inner (fun j => (c * a j - s * z j) / d) a =
      (c * (c2NormSq a : ℂ) - s * c2Inner z a) / d := by
  simp only [c2Inner, c2NormSq, ofReal_add, castN, div_eq_mul_inv]
  ring

lemma scalarInv (s t x y : ℂ) (hs : s ≠ 0) (hp : 1+s ≠ 0) (hd : 1-t ≠ 0) :
    let c := 1-t/(1+s)
    let u := (c*(1-s^2)-s*t)/(1-t)
    ((1-u/(1+s))*x-s*((c*x-s*y)/(1-t)))/(1-u) = y := by
  intro c u
  have he : 1-u = s^2/(1-t) := by
    unfold u c
    field_simp
    ring
  rw [he]
  unfold u c
  field_simp
  ring

lemma berg (a z : Fin 2 → ℂ) (ha : c2NormSq a < 1) (hz : c2NormSq z ≤ 1) :
    1 - c2Inner z a ≠ 0 ∧
    1 - c2NormSq (bergmanAut a z) =
      (1 - c2NormSq a)*(1 - c2NormSq z)/normSq (1 - c2Inner z a) ∧
    bergmanAut a (bergmanAut a z) = z := by
  let s := Real.sqrt (1 - c2NormSq a)
  let t := c2Inner z a
  let c := 1 - t / (1 + (s : ℂ))
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr ha)
  have hp : 1 + (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1+s ≠ 0)
  have hsq : s^2 = 1 - c2NormSq a := Real.sq_sqrt (sub_nonneg.mpr ha.le)
  have hA : (c2NormSq a : ℂ) = 1 - (s : ℂ)^2 := by
    exact_mod_cast (by linarith : c2NormSq a = 1 - s^2)
  have hd : 1 - t ≠ 0 := by
    intro h
    have e := lagrange z a
    change normSq t + _ = _ at e
    rw [← sub_eq_zero.mp h, normSq_one] at e
    have hn : 0 ≤ c2NormSq a := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
    nlinarith [normSq_nonneg (z 0 * a 1 - z 1 * a 0)]
  have hw : bergmanAut a z = fun j => (c * a j - s * z j) / (1-t) := by
    simp only [bergmanAut, c, t, s, ofReal_add, ofReal_one]
  refine ⟨hd, ?_, ?_⟩
  · have ht : t = (1-c)*(1+(s : ℂ)) := by
      unfold c
      rw [sub_sub_cancel, div_mul_cancel₀ _ hp]
    have hu := congrArg star ht
    simp only [star_mul, star_sub, star_add, star_one, show star (s : ℂ) = s from conj_ofReal _] at hu
    rw [hw]
    change 1 - (normSq ((_ - _) / (1-t)) + normSq ((_ - _) / (1-t))) = _
    rw [normSq_div, normSq_div, ← add_div, sub_div' (normSq_pos.mpr hd).ne', one_mul]
    apply congrArg (fun r : ℝ => r / normSq (1-t))
    change normSq (1-t) - c2NormSq (fun j => c * a j - s * z j) = _
    apply ofReal_injective
    rw [ofReal_sub, castN, expandN, hA, ← hsq, ofReal_mul, ofReal_pow, ofReal_sub,
      ofReal_one, star_sub, star_one]
    exact scalarN s c t (star t) (star c) (c2NormSq z) ht (hu.trans (mul_comm _ _))
  · funext j
    rw [hw]
    unfold bergmanAut
    simp only [ofReal_add, ofReal_one, innerW, hA]
    exact scalarInv s t (a j) (z j) (by exact_mod_cast hs.ne') hp hd

lemma recSz (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    normSq (szegoPhi a (n+1) z) - normSq (szegoPhi.szegoPhiStar a (n+1) z) =
    (1 - normSq (a n)) * (normSq (z * szegoPhi a n z) -
      normSq (szegoPhi.szegoPhiStar a n z)) := by
  rw [szegoPhi, szegoPhi.szegoPhiStar, mul_assoc (a n)]
  exact sz _ _ _

end OMA.Aux_mo_380895

open OMA.Aux_mo_380895

theorem OMA.solution : type_of% @OMA.S_mo_380895.main := by
  refine ⟨⟨?_, recSz, ?_⟩, ⟨?_, ?_⟩, witnesses _ (fun _ h => h.2), ?_, ?_,
    witnesses _ (Set.Subset.refl _)⟩
  · intro a z ha hz
    obtain ⟨hd, hi⟩ := cm a z ha hz
    refine ⟨hd, ?_, hi, by simpa using (cm (-a) z (by simpa) hz).2⟩
    rw [complexMobius, Complex.normSq_div, sub_div' (Complex.normSq_pos.mpr hd).ne']
    congr 1
    simp [Complex.normSq_apply]
    ring
  · intro a n z hz
    induction n with
    | zero => simp [szegoPhi, szegoPhi.szegoPhiStar]
    | succ n ih =>
      apply sub_eq_zero.mp
      rw [recSz, Complex.normSq_mul, hz, one_mul, ih, sub_self, mul_zero]
  · intro a z ha hz
    change Quaternion.normSq a < 1 at ha
    exact ⟨(qm a z ha hz).1, qi a z ha hz, (qm a z ha hz).2,
      by simpa using (qm (-a) z (by rw [Quaternion.normSq_neg]; exact ha) hz).2⟩
  · intro a ha n q
    induction n with
    | zero => simp [quatSchurCompose]
    | succ n ih =>
      rw [quatSchurCompose]
      have h := qpres (a n) (quatSchurCompose a n q) (ha n)
      exact ⟨fun e => h.1 (ih.1 e), fun e => h.2 (ih.2 e)⟩
  · intro a z ha hz
    obtain ⟨hd, he, hi⟩ := berg a z ha hz
    refine ⟨hd, he, ?_, ?_, hi⟩
    · intro h
      exact sub_pos.mp (he.symm ▸ div_pos (mul_pos (sub_pos.mpr (show c2NormSq a < 1 from ha))
        (sub_pos.mpr (show c2NormSq z < 1 from h))) (Complex.normSq_pos.mpr hd) :
          0 < 1 - c2NormSq (bergmanAut a z))
    · intro h
      change c2NormSq z = 1 at h
      rw [h, sub_self, mul_zero, zero_div] at he
      exact (sub_eq_zero.mp he).symm
  · intro a z ha
    have h := qpres a z ha.2
    exact ⟨fun e => ⟨plane a z ha.1 e.1, h.1 e.2⟩, fun e => ⟨plane a z ha.1 e.1, h.2 e.2⟩⟩
