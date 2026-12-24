import OMAStatements.S_mo_387485

-- Problem: mo-387485
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_387485 Metric
open scoped ComplexConjugate Real
noncomputable section
namespace Cellular387485


lemma chart {K : Type*} [Field K] (n : ℕ) (a u z : K) (hz : z ≠ 0) :
    a * z^(n+1) = u^(n+2) ↔ a = z * (u/z)^(n+2) := by
  rw [div_pow, show z^(n+2) = z^(n+1) * z from pow_succ ..]
  field_simp

lemma atZero {K : Type*} [Field K] (n : ℕ) (a b u v : K) :
    surface n a b u v 0 ↔ u = 0 ∧ v = 0 := by
  simp [surface, eq_comm (a := (0 : K))]

lemma parametrized {K : Type*} [Field K] (n : ℕ) (x t : K) :
    x^(n+2) * (t^(n+2))^(n+1) = (x*t^(n+1))^(n+2) := by
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (n+2)]

lemma param (n : ℕ) (a b u v z : ℂ) :
    surface n a b u v z ↔ ∃ x y t : ℂ,
      a = x^(n+2) ∧ b = y^(n+2) ∧ u = x*t^(n+1) ∧ v = y*t^(n+1) ∧ z = t^(n+2) := by
  constructor
  · intro h
    by_cases hz : z = 0
    · subst z
      obtain ⟨rfl, rfl⟩ := (atZero n a b u v).mp h
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < n+2 by omega)
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq b (show 0 < n+2 by omega)
      exact ⟨x, y, 0, hx.symm, hy.symm, by simp⟩
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < n+2 by omega)
    have ht' : t ≠ 0 := by rintro rfl; simp [← ht] at hz
    refine ⟨u/t^(n+1), v/t^(n+1), t, ?_, ?_, (div_mul_cancel₀ _ (pow_ne_zero _ ht')).symm,
      (div_mul_cancel₀ _ (pow_ne_zero _ ht')).symm, ht.symm⟩
    · rw [div_pow, ← pow_mul, Nat.mul_comm (n+1), pow_mul, ht]
      exact (eq_div_iff (pow_ne_zero _ hz)).mpr h.1
    · rw [div_pow, ← pow_mul, Nat.mul_comm (n+1), pow_mul, ht]
      exact (eq_div_iff (pow_ne_zero _ hz)).mpr h.2
  · rintro ⟨x,y,t,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨parametrized n x t, parametrized n y t⟩

lemma circlePower (m : ℕ) (t : ℝ) : Circle.exp (m * t) = (Circle.exp t)^m := by
  simpa only [nsmul_eq_mul] using Circle.exp_nsmul t m

lemma onto (n : ℕ) : Function.Surjective (attaching n) := by
  intro z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  let m := 2*(n+2)
  have hm : (m : ℝ) ≠ 0 := by unfold m; positivity
  exact ⟨Circle.exp (t/m), (circlePower m _).symm.trans (by rw [mul_div_cancel₀ _ hm])⟩

-- Uniqueness of the lift based at zero determines the endpoint after one turn.
lemma degree (n : ℕ) (k : ℤ) : turns (attaching n) k ↔ k = ↑(2*(n+2) : ℕ) := by
  let m := 2*(n+2)
  have hc : Continuous (fun t : ℝ => (m : ℝ)*t) := by fun_prop
  constructor
  · rintro ⟨L, hL, h0, h, ht⟩
    have hEq := Circle.isCoveringMap_exp.eq_of_comp_eq hL hc
      (funext fun t => (h t).trans (circlePower m t).symm) 0 (by simp [h0])
    rw [hEq] at ht
    have hh := mul_right_cancel₀ (show 2 * π ≠ 0 by positivity) ht.symm
    exact_mod_cast hh
  · rintro rfl
    exact ⟨_, hc, mul_zero _, circlePower m, by simp [m]⟩

lemma iso (n : ℕ) : Nonempty (topCohomology (attaching n) ≃+ ZMod (2*(n+2))) := by
  have hs : {k : ℤ | turns (attaching n) k} = {↑(2*(n+2) : ℕ)} := Set.ext (degree n)
  unfold topCohomology
  rw [hs, ← AddSubgroup.zmultiples_eq_closure]
  exact ⟨Int.quotientZMultiplesNatEquivZMod _⟩

lemma orderHalf (n : ℕ) : addOrderOf (2 • (1 : ZMod (2*(n+2)))) = n+2 := by
  rw [addOrderOf_nsmul, ZMod.addOrderOf_one, Nat.gcd_eq_right (dvd_mul_right 2 _),
    Nat.mul_div_cancel_left _ (by decide)]

lemma normNZ {q : ℂ} {e : ℝ} (h : q ≠ 0 ∨ e ≠ 0) : normalizer q e ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  rcases h with h|h <;> positivity

lemma scaled (q v : ℂ) (e r : ℝ) (hr : r ≠ 0) :
    encode q v e = encode (r*q) (r*v) (r*e) := by
  have hn : normalizer (r*q) (r*e) = (r : ℂ)^2 * normalizer q e := by
    unfold normalizer
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    push_cast
    ring
  have h : (r : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr)
  unfold encode
  rw [hn, Complex.ofReal_mul, mul_pow, mul_pow, show (r : ℂ)*v*(r*e) = (r : ℂ)^2*(v*e) by ring]
  simp only [mul_div_mul_left _ _ h]

-- On the affine chart the common denominator cancels in this ratio.
def readV (p : Ambient) := p.2.1 / p.2.2

lemma read_encode (q v : ℂ) {e : ℝ} (he : e ≠ 0) :
    readV (encode q v e) = v / e := by
  have he' := Complex.ofReal_ne_zero.mpr he
  unfold readV encode
  dsimp
  rw [div_div_div_cancel_right₀ (normNZ (Or.inr he))]
  field_simp

lemma lastZero (q v : ℂ) (e : ℝ) :
    (encode q v e).2.2 = 0 ↔ e = 0 := by
  by_cases he : e = 0
  · simp [he, encode]
  · exact iff_of_false (div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr he))
      (normNZ (Or.inr he))) he

def direction (q : ℂ) (hq : q ≠ 0) : Circle :=
  ⟨q / (‖q‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hq)]⟩

lemma encode_zero {q : ℂ} (hq : q ≠ 0) (v : ℂ) :
    encode q v 0 = infinity ((direction q hq)^2) := by
  unfold infinity
  rw [Circle.coe_pow]
  simp [encode, normalizer, direction, div_pow]

lemma infinity_inj : Function.Injective infinity := by
  intro a b h
  exact Circle.ext (congrArg Prod.fst h)

lemma realOf {n : ℕ} {q v : ℂ} {e : ℝ} (h : q ≠ 0 ∨ e ≠ 0)
    (he : q * (e : ℂ)^(n+1) = v^(n+2)) : realPoint n q v e := by
  refine ⟨h, he, ?_⟩
  simpa using congrArg (starRingEnd ℂ) he

lemma diskReal (n : ℕ) (z : Disk) :
    realPoint n (z.val^(n+2)) (z.val * ((1 - ‖z.val‖ : ℝ) : ℂ)^(n+1))
      ((1 - ‖z.val‖)^(n+2)) := by
  apply realOf
  · by_cases hz : z.val = 0
    · right; simp [hz]
    · exact Or.inl (pow_ne_zero _ hz)
  · rw [Complex.ofReal_pow]
    exact parametrized n _ _

-- At infinity we instead recover the unit direction up to a sign.
lemma separated (n : ℕ) (q v a b : ℂ) (e t : ℝ) (hp : realPoint n q v e)
    (ha : realPoint n a b t) :
    encode q v e = encode a b t ↔ ∃ r : ℝ, r ≠ 0 ∧ a = r*q ∧ b = r*v ∧ t = r*e := by
  constructor
  · intro h
    have hzero : e = 0 ↔ t = 0 := by rw [← lastZero q v, h, lastZero]
    by_cases he : e = 0
    · have ht := hzero.mp he
      subst e t
      have hq := hp.1.resolve_right (not_not.mpr rfl)
      have ha' := ha.1.resolve_right (not_not.mpr rfl)
      have hv := ((atZero n q (conj q) v (conj v)).mp (by simpa using hp.2)).1
      have hb := ((atZero n a (conj a) b (conj b)).mp (by simpa using ha.2)).1
      subst v b
      rw [encode_zero hq, encode_zero ha'] at h
      have hd := congrArg (fun z : Circle => z.val) (infinity_inj h.symm)
      change ((direction a ha')^2 : Circle).val = ((direction q hq)^2 : Circle).val at hd
      rw [Circle.coe_pow, Circle.coe_pow] at hd
      change (a / (‖a‖ : ℂ))^2 = (q / (‖q‖ : ℂ))^2 at hd
      have na := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha')
      have nq := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with hh|hh
      · refine ⟨‖a‖/‖q‖, by positivity, ?_, by simp, by simp⟩
        rw [Complex.ofReal_div]
        field_simp at hh ⊢
        exact hh
      · refine ⟨-(‖a‖/‖q‖), neg_ne_zero.mpr (by positivity), ?_, by simp, by simp⟩
        rw [Complex.ofReal_neg, Complex.ofReal_div]
        field_simp at hh ⊢
        exact hh
    · have ht := mt hzero.mpr he
      have he' := Complex.ofReal_ne_zero.mpr he
      have ht' := Complex.ofReal_ne_zero.mpr ht
      have hh := congrArg readV h
      rw [read_encode _ _ he, read_encode _ _ ht] at hh
      refine ⟨t/e, div_ne_zero ht he, ?_, ?_, (div_mul_cancel₀ _ he).symm⟩
      · rw [(chart n _ _ _ ht').mp ha.2.1, (chart n _ _ _ he').mp hp.2.1, hh,
          Complex.ofReal_div]
        field_simp
      · rw [Complex.ofReal_div]
        field_simp at hh ⊢
        exact hh.symm
  · rintro ⟨r, hr, rfl, rfl, rfl⟩
    exact scaled _ _ _ _ hr

def affine (n : ℕ) (w : ℂ) : Ambient := encode (w^(n+2)) w 1

lemma toAffine {n : ℕ} {q v : ℂ} {e : ℝ} (hp : realPoint n q v e) (he : e ≠ 0) :
    encode q v e = affine n (v/e) := by
  have he' := Complex.ofReal_ne_zero.mpr he
  unfold affine
  rw [scaled _ _ 1 e he, mul_one, mul_div_cancel₀ _ he', ← (chart n _ _ _ he').mp hp.2.1]

lemma interior (n : ℕ) (z : Disk) (hz : ‖z.val‖ ≠ 1) :
    characteristic n z = affine n (z.val / ((1 - ‖z.val‖ : ℝ) : ℂ)) := by
  have hh := sub_ne_zero.mpr (Ne.symm hz)
  have hh' := Complex.ofReal_ne_zero.mpr hh
  unfold characteristic
  dsimp only
  rw [toAffine (diskReal n z) (pow_ne_zero _ hh), Complex.ofReal_pow]
  congr 1
  rw [show (((1 - ‖z.val‖ : ℝ) : ℂ))^(n+2) = _ from pow_succ _ (n+1)]
  field_simp

lemma affine_read (n : ℕ) (w : ℂ) : readV (affine n w) = w := by
  rw [affine, read_encode _ _ one_ne_zero, Complex.ofReal_one, div_one]

lemma affine_last (n : ℕ) (w : ℂ) : (affine n w).2.2 ≠ 0 :=
  mt (lastZero _ _ _).mp one_ne_zero

-- Inverse radial coordinate for the open disk.
def shrink (w : ℂ) := w / ((1 + ‖w‖ : ℝ) : ℂ)

lemma shrink_norm (w : ℂ) : ‖shrink w‖ = ‖w‖ / (1 + ‖w‖) := by
  rw [shrink, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma shrink_lt (w : ℂ) : ‖shrink w‖ < 1 := by
  rw [shrink_norm, div_lt_iff₀ (by positivity)]
  linarith

lemma expand_shrink (w : ℂ) : shrink w / ((1 - ‖shrink w‖ : ℝ) : ℂ) = w := by
  rw [shrink_norm, show 1 - ‖w‖ / (1 + ‖w‖) = 1 / (1 + ‖w‖) by field_simp; ring,
    shrink, Complex.ofReal_div, Complex.ofReal_one]
  have hn := Complex.ofReal_ne_zero.mpr (show 1 + ‖w‖ ≠ 0 by positivity)
  field_simp

lemma shrink_expand (z : ℂ) (hz : ‖z‖ < 1) :
    shrink (z / ((1 - ‖z‖ : ℝ) : ℂ)) = z := by
  have hh := sub_pos.mpr hz
  rw [shrink, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
    show 1 + ‖z‖ / (1 - ‖z‖) = 1 / (1 - ‖z‖) by field_simp; ring,
    Complex.ofReal_div, Complex.ofReal_one]
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp

-- Squaring the projective direction doubles the boundary exponent.
lemma rim_eq (n : ℕ) (t : Circle) :
    characteristic n (rim t) = infinity (attaching n t) := by
  unfold characteristic rim infinity attaching encode normalizer
  dsimp only
  rw [Circle.coe_pow, Nat.mul_comm 2, pow_mul]
  simp [norm_pow, Circle.norm_coe]

lemma continuous_char (n : ℕ) : Continuous (characteristic n) := by
  unfold characteristic encode
  dsimp only
  have h (z : Disk) := normNZ (diskReal n z).1
  have hc : Continuous (fun z : Disk => normalizer (z.val^(n+2)) ((1-‖z.val‖)^(n+2))) := by
    unfold normalizer
    fun_prop
  fun_prop (disch := exact h _)

lemma disk_cases (z : Disk) : ‖z.val‖ < 1 ∨ ∃ t, z = rim t := by
  have hz := z.property
  rw [mem_closedBall, dist_zero_right] at hz
  rcases hz.lt_or_eq with h|h
  · exact Or.inl h
  · exact Or.inr ⟨⟨z.val, mem_sphere_zero_iff_norm.mpr h⟩, rfl⟩

lemma recover (n : ℕ) (z : Disk) (hz : ‖z.val‖ < 1) :
    shrink (readV (characteristic n z)) = z.val := by
  rw [interior n z hz.ne, affine_read, shrink_expand _ hz]

lemma not_rim (n : ℕ) (z : Disk) (hz : ‖z.val‖ < 1) (a : Circle) :
    characteristic n z ≠ characteristic n (rim a) := by
  rw [interior n z hz.ne, rim_eq]
  exact fun h => affine_last n _ (congrArg (fun p : Ambient => p.2.2) h)

lemma fibers (n : ℕ) (z w : Disk) :
    characteristic n z = characteristic n w ↔ z = w ∨
      ∃ a b : Circle, z = rim a ∧ w = rim b ∧ attaching n a = attaching n b := by
  constructor
  · intro h
    rcases disk_cases z with hz | ⟨a, rfl⟩ <;> rcases disk_cases w with hw | ⟨b, rfl⟩
    · left
      apply Subtype.ext
      rw [← recover n z hz, h, recover n w hw]
    · exact (not_rim n z hz b h).elim
    · exact (not_rim n w hw a h.symm).elim
    · rw [rim_eq, rim_eq] at h
      exact Or.inr ⟨a, b, rfl, rfl, infinity_inj h⟩
  · rintro (rfl | ⟨a, b, rfl, rfl, h⟩)
    · rfl
    · rw [rim_eq, rim_eq, h]

lemma char_mem (n : ℕ) (z : Disk) : characteristic n z ∈ locus n :=
  ⟨_, _, _, diskReal n z, rfl⟩

lemma inf_mem (n : ℕ) (t : Circle) : infinity t ∈ locus n := by
  obtain ⟨a, rfl⟩ := onto n t
  rw [← rim_eq]
  exact char_mem n _

lemma char_onto (n : ℕ) (p : Ambient) (hp : p ∈ locus n) :
    ∃ z, characteristic n z = p := by
  obtain ⟨q, v, e, h, rfl⟩ := hp
  by_cases he : e = 0
  · subst e
    have hq := h.1.resolve_right (not_not.mpr rfl)
    obtain ⟨a, ha⟩ := onto n ((direction q hq)^2)
    exact ⟨rim a, by rw [rim_eq, ha, encode_zero hq]⟩
  · let w := v / (e : ℂ)
    let z : Disk := ⟨shrink w, mem_closedBall_zero_iff.mpr (shrink_lt w).le⟩
    refine ⟨z, ?_⟩
    rw [interior n z (shrink_lt w).ne, toAffine h he]
    exact congrArg (affine n) (expand_shrink w)

-- The continuous surjection from the compact disk to the Hausdorff locus is closed.
lemma present (n : ℕ) : presentation n (attaching n) := by
  let χ : Disk → ↥(locus n) := fun z => ⟨characteristic n z, char_mem n z⟩
  let j : Circle → ↥(locus n) := fun t => ⟨infinity t, inf_mem n t⟩
  have hc : Continuous χ := (continuous_char n).subtype_mk _
  have hs : Function.Surjective χ := by
    intro p
    obtain ⟨z,hz⟩ := char_onto n p.val p.property
    exact ⟨z, Subtype.ext hz⟩
  have hj : Continuous j := by
    unfold j infinity
    fun_prop
  refine ⟨by unfold attaching; fun_prop, onto n, χ, j,
    hc.isClosedMap.isQuotientMap hc hs, hj.isClosedEmbedding ?_, fun _ => rfl,
    fun _ => rfl, fun t => Subtype.ext (rim_eq n t), ?_⟩
  · exact fun _ _ h => infinity_inj (congrArg Subtype.val h)
  · intro z w
    exact Subtype.ext_iff.trans (fibers n z w)

end Cellular387485
end

open Cellular387485

theorem OMA.solution : type_of% @OMA.S_mo_387485.main := by
  intro n
  obtain ⟨e⟩ := iso n
  refine ⟨?_, fun K _ => atZero n, param n, separated n, present n, degree n, ⟨e⟩,
    ⟨e.symm 1, (e.symm.addOrderOf_eq _).trans (ZMod.addOrderOf_one _)⟩,
    ⟨e.symm (2 • 1), (e.symm.addOrderOf_eq _).trans (orderHalf n)⟩⟩
  intro K _ a b u v z hz
  exact and_congr (chart n a u z hz) (chart n b v z hz)
