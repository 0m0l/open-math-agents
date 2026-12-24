import OMAStatements.S_mo_62953
import Mathlib

namespace OMA_Helpers

section NumberTheory
open Finset

def RW (p : ℕ) (q : ℚ) (a : ZMod p) : Prop :=
  ∃ m n : ℤ, (n : ZMod p) ≠ 0 ∧ q * n = m ∧ a * n = m

variable {p : ℕ} [hp : Fact p.Prime] {q r : ℚ} {a b : ZMod p}

lemma RW.int (z : ℤ) : RW p z z := ⟨z, 1, by simp, by simp, by simp⟩
lemma RW.nat (z : ℕ) : RW p z z := by simpa using RW.int (p := p) z
lemma RW.zero : RW p 0 0 := by simpa using RW.int (p := p) 0
lemma RW.one : RW p 1 1 := by simpa using RW.int (p := p) 1
lemma RW.self : RW p p 0 := by simpa using RW.nat (p := p) p

lemma RW.add (h : RW p q a) (h' : RW p r b) : RW p (q + r) (a + b) := by
  obtain ⟨m, n, h1, h2, h3⟩ := h
  obtain ⟨m', n', h1', h2', h3'⟩ := h'
  refine ⟨m * n' + m' * n, n * n', by push_cast; exact mul_ne_zero h1 h1', ?_, ?_⟩ <;> push_cast
  · rw [← h2, ← h2']; ring
  · rw [← h3, ← h3']; ring

lemma RW.mul (h : RW p q a) (h' : RW p r b) : RW p (q * r) (a * b) := by
  obtain ⟨m, n, h1, h2, h3⟩ := h
  obtain ⟨m', n', h1', h2', h3'⟩ := h'
  refine ⟨m * m', n * n', by push_cast; exact mul_ne_zero h1 h1', ?_, ?_⟩ <;> push_cast
  · rw [← h2, ← h2']; ring
  · rw [← h3, ← h3']; ring

lemma RW.neg (h : RW p q a) : RW p (-q) (-a) := by
  simpa using (RW.int (p := p) (-1)).mul h

lemma RW.sub (h : RW p q a) (h' : RW p r b) : RW p (q - r) (a - b) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

lemma RW.pow (h : RW p q a) (n : ℕ) : RW p (q ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using RW.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma RW.inv (h : RW p q a) (ha : a ≠ 0) : RW p q⁻¹ a⁻¹ := by
  obtain ⟨m, n, h1, h2, h3⟩ := h
  have hm : (m : ZMod p) ≠ 0 := by rw [← h3]; exact mul_ne_zero ha h1
  have hm' : (m : ℚ) ≠ 0 := by
    intro h; apply hm; have : m = 0 := by exact_mod_cast h
    simp [this]
  have hq : q ≠ 0 := by rintro rfl; apply hm'; rw [← h2]; simp
  refine ⟨n, m, hm, ?_, ?_⟩
  · rw [← h2]; field_simp
  · rw [← h3]; field_simp

lemma RW.sum {ι : Type*} (s : Finset ι) {f : ι → ℚ} {g : ι → ZMod p}
    (h : ∀ i ∈ s, RW p (f i) (g i)) : RW p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RW.zero
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))

lemma RW_iff : RW p q a ↔ ¬ (p ∣ q.den) ∧ OMA.S_mo_62953.redMod p q = a := by
  constructor
  · rintro ⟨m, n, h1, h2, h3⟩
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have e : q.num * n = m * q.den := by
      have : (q.num : ℚ) * n = m * q.den := by
        rw [← h2]; nth_rw 2 [← Rat.num_div_den q]; field_simp
      exact_mod_cast this
    have e' : (q.num : ZMod p) * n = m * q.den := by exact_mod_cast congrArg (Int.cast) e
    have hnd : (q.den : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at e'
      have h4 : (q.num : ZMod p) = 0 := (mul_eq_zero.mp e').resolve_right h1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.dvd_gcd (Int.natCast_dvd.mp h4) h0
      rw [Nat.Coprime.gcd_eq_one q.reduced] at this
      exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
    refine ⟨fun h ↦ hnd ((ZMod.natCast_eq_zero_iff _ _).mpr h), ?_⟩
    unfold OMA.S_mo_62953.redMod
    apply mul_right_cancel₀ h1
    rw [h3]; field_simp; linear_combination e'
  · rintro ⟨h, rfl⟩
    have hnd : (q.den : ZMod p) ≠ 0 := fun h0 ↦ h ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    refine ⟨q.num, q.den, by simpa using hnd, by simp, ?_⟩
    unfold OMA.S_mo_62953.redMod
    push_cast; field_simp

lemma small_ne (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 ∧ (12 : ZMod p) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  refine ⟨h2, h3, ?_⟩
  rw [show (12 : ZMod p) = 2 * 2 * 3 by norm_num]
  exact mul_ne_zero (mul_ne_zero h2 h2) h3

lemma pB {m : ℕ} (hm : 0 < m) :
    RW p (p * bernoulli (2 * m)) (if (p - 1) ∣ 2 * m then -1 else 0) := by
  obtain ⟨T, hT⟩ := Bernoulli.vonStaudt_clausen m
  set S := (range (2 * m + 2)).filter fun q ↦ q.Prime ∧ (q - 1) ∣ 2 * m with hS
  have h1 : RW p (∑ q ∈ S, (p : ℚ) * (1 / q)) (∑ q ∈ S, if q = p then 1 else 0) := by
    apply RW.sum
    intro q hq
    have hq' : q.Prime := (mem_filter.mp hq).2.1
    split_ifs with h
    · subst h
      have : (q : ℚ) ≠ 0 := by exact_mod_cast hq'.ne_zero
      rw [mul_one_div_cancel this]; exact RW.one
    · have : (q : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp.out hq']
        exact fun h' ↦ h h'.symm
      simpa using RW.self.mul ((RW.nat q).inv this)
  have h2 := (RW.self.mul (RW.int (p := p) T)).sub h1
  have e : (p : ℚ) * bernoulli (2 * m) = p * T - ∑ q ∈ S, (p : ℚ) * (1 / q) := by
    rw [hT, ← mul_sum]; ring
  rw [e]
  convert h2 using 1
  rw [sum_ite_eq']
  have : p ∈ S ↔ (p - 1) ∣ 2 * m := by
    simp only [hS, mem_filter, mem_range]
    refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨?_, hp.out, h⟩⟩
    have := Nat.le_of_dvd (by omega) h
    omega
  simp only [this]
  split_ifs <;> simp

lemma pB' (hp5 : 5 ≤ p) (i : ℕ) : ∃ a, RW p (p * bernoulli i) a := by
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, by simpa using RW.self⟩
    · exact ⟨_, pB hm⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨0 * (-1 * 2⁻¹), ?_⟩
      have := RW.self.mul (((RW.int (p := p) (-1))).mul ((RW.nat 2).inv
        (by exact_mod_cast (small_ne hp5).1)))
      simpa [div_eq_mul_inv] using this
    · refine ⟨0, ?_⟩
      rw [bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega)]; simpa using RW.zero

lemma sum_zmod (f : ℕ → ℤ) : ∑ x : ZMod p, f x.val = ∑ v ∈ range p, f v :=
  Finset.sum_bij' (fun x _ ↦ x.val) (fun v _ ↦ (v : ZMod p))
    (fun x _ ↦ mem_range.mpr (ZMod.val_lt x)) (fun _ _ ↦ mem_univ _)
    (fun x _ ↦ ZMod.natCast_zmod_val x)
    (fun _ hv ↦ ZMod.val_cast_of_lt (mem_range.mp hv)) (fun _ _ ↦ rfl)

lemma S2p (hp5 : 5 ≤ p) : (p : ℤ) ^ 2 ∣ ∑ v ∈ range p, (v : ℤ) ^ (2 * p) := by
  rw [← sum_zmod (fun v ↦ (v : ℤ) ^ (2 * p))]
  have h2 := (small_ne hp5).1
  set S := ∑ x : ZMod p, (x.val : ℤ) ^ (2 * p) with hS
  have e1 : S = ∑ x : ZMod p, ((2 * x).val : ℤ) ^ (2 * p) :=
    (Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h2) (fun x ↦ (x.val : ℤ) ^ (2 * p))).symm
  have e2 : (p : ℤ) ^ 2 ∣ (4 ^ p - 1) * S := by
    have : (4 ^ p - 1) * S = ∑ x : ZMod p,
        ((2 * (x.val : ℤ)) ^ (2 * p) - ((2 * x).val : ℤ) ^ (2 * p)) := by
      rw [sum_sub_distrib, ← e1, sub_mul, one_mul, hS, mul_sum]
      congr 1
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_pow, pow_mul 2 2 p]; norm_num
    rw [this]
    refine dvd_sum fun x _ ↦ ?_
    have h : (p : ℤ) ∣ (2 * (x.val : ℤ)) - ((2 * x).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; simp
    have := dvd_sub_pow_of_dvd_sub h 1
    rw [pow_one] at this
    rw [mul_comm 2 p, pow_mul, pow_mul]
    exact this.trans (sub_dvd_pow_sub_pow _ _ 2)
  refine IsCoprime.dvd_of_dvd_mul_left ?_ e2
  apply IsCoprime.pow_left
  rw [Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp.out),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card]
  norm_num
  exact (small_ne hp5).2.1

lemma sum_sq (n : ℕ) : 6 * ∑ v ∈ range n, (v : ℤ) ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

lemma Sp1 (hp5 : 5 ≤ p) :
    ∃ c : ℤ, 12 * ∑ v ∈ range p, (v : ℤ) ^ (p + 1) = p * ((p - 1) * (2 * p - 1) + 6 * p * c) := by
  have h1 : (p : ℤ) ^ 2 ∣ ∑ v ∈ range p, ((v : ℤ) ^ p - v) ^ 2 := by
    refine dvd_sum fun v _ ↦ pow_dvd_pow_of_dvd ?_ 2
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [ZMod.pow_card, sub_self]
  have h2 : ∑ v ∈ range p, ((v : ℤ) ^ p - v) ^ 2 = ∑ v ∈ range p, (v : ℤ) ^ (2 * p)
      - 2 * ∑ v ∈ range p, (v : ℤ) ^ (p + 1) + ∑ v ∈ range p, (v : ℤ) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by ring
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd⟩ := S2p (p := p) hp5
  have h3 := sum_sq p
  exact ⟨d - c, by rw [h2, hd] at hc; linear_combination h3 - 6 * hc⟩

lemma kummer (hp5 : 5 ≤ p) : RW p (bernoulli (p + 1)) 12⁻¹ := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨h2, h3, h12⟩ := small_ne hp5
  obtain ⟨c, hc⟩ := Sp1 (p := p) hp5
  have hodd : Odd p := hp.out.odd_of_ne_two (by omega)
  have F := sum_range_pow p (p + 1)
  rw [sum_range_succ, sum_range_succ, bernoulli_eq_zero_of_odd hodd (by omega)] at F
  have hc' : 12 * ∑ v ∈ range p, (v : ℚ) ^ (p + 1)
      = p * ((p - 1) * (2 * p - 1) + 6 * p * c) := by exact_mod_cast hc
  have hp2 : ((p : ℚ) + 2) ≠ 0 := by positivity
  have key : bernoulli (p + 1) = ((12 : ℕ) : ℚ)⁻¹ *
      (((p : ℚ) - 1) * ((2 : ℕ) * p - 1) + (6 : ℕ) * p * c)
      - ∑ i ∈ range p, (p * bernoulli i) * ((p + 1 + 1).choose i : ℕ) * (p : ℚ) ^ (p - 1 - i) *
        p * ((p + 2 : ℕ) : ℚ)⁻¹ := by
    have e : ∑ i ∈ range p, bernoulli i * ((p + 1 + 1).choose i : ℕ) * (p : ℚ) ^ (p + 1 + 1 - i) /
          (((p + 1 : ℕ) : ℚ) + 1) = p * ∑ i ∈ range p, (p * bernoulli i) *
          ((p + 1 + 1).choose i : ℕ) * (p : ℚ) ^ (p - 1 - i) * p * ((p + 2 : ℕ) : ℚ)⁻¹ := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      have hi := mem_range.mp hi
      rw [show p + 1 + 1 - i = (p - 1 - i) + 3 by omega, pow_add]
      push_cast
      rw [show (p : ℚ) + 1 + 1 = p + 2 by ring, div_eq_mul_inv]
      ring
    rw [e] at F
    have hch : ((p + 1 + 1).choose (p + 1) : ℚ) = p + 2 := by
      rw [Nat.choose_succ_self_right]; push_cast; ring
    rw [hch, show p + 1 + 1 - (p + 1) = 1 by omega] at F
    push_cast at F hc' ⊢
    rw [show (p : ℚ) + 1 + 1 = p + 2 by ring] at F
    set X := ∑ i ∈ range p, (p * bernoulli i) *
          ((p + 1 + 1).choose i : ℚ) * (p : ℚ) ^ (p - 1 - i) * p * ((p : ℚ) + 2)⁻¹
    have F' : bernoulli (p + 1) * (p + 2) * (p : ℚ) ^ 1 / (p + 2) = p * bernoulli (p + 1) := by
      field_simp
    rw [F'] at F
    apply mul_left_cancel₀ hp0
    linear_combination (1 / 12 : ℚ) * hc' - F
  rw [key]
  have hs : RW p (∑ i ∈ range p, (p * bernoulli i) * ((p + 1 + 1).choose i : ℕ) *
      (p : ℚ) ^ (p - 1 - i) * p * ((p + 2 : ℕ) : ℚ)⁻¹) (∑ i ∈ range p, 0) := by
    refine RW.sum _ fun i _ ↦ ?_
    obtain ⟨a, ha⟩ := pB' (p := p) hp5 i
    have hh : ((p + 2 : ℕ) : ZMod p) ≠ 0 := by push_cast; simpa using h2
    simpa using ((((ha.mul (RW.nat ((p + 1 + 1).choose i))).mul (RW.self.pow (p - 1 - i))).mul
      RW.self).mul ((RW.nat (p + 2)).inv hh))
  have h := (((RW.nat (p := p) 12).inv (by exact_mod_cast h12)).mul
    (((RW.self.sub RW.one).mul (((RW.nat 2).mul RW.self).sub RW.one)).add
      (((RW.nat 6).mul RW.self).mul (RW.int c)))).sub hs
  convert h using 1
  simp

end NumberTheory

section Analytic
open UpperHalfPlane hiding I
open Complex Filter Function
open scoped Manifold MatrixGroups ModularForm Topology Real

lemma per_of_hasSum {F : ℍ → ℂ} {c : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m • Periodic.qParam (1:ℝ) τ ^ m) (F τ)) :
    Periodic (F ∘ ofComplex) ((1:ℝ):ℂ) := by
  intro w
  by_cases hw : 0 < im w
  · have h1 : 0 < im (w + ((1:ℝ):ℂ)) := by simpa using hw
    simp only [comp_apply, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos hw]
    have a := hF ⟨_, h1⟩
    have b := hF ⟨_, hw⟩
    have e : Periodic.qParam (1:ℝ) (w + ((1:ℝ):ℂ)) = Periodic.qParam (1:ℝ) w := by
      simp only [Periodic.qParam, ofReal_one, div_one, mul_add, mul_one]
      exact Complex.exp_periodic _
    simp only [UpperHalfPlane.coe_mk] at a b
    rw [e] at a
    exact a.unique b
  · have : im (w + ((1:ℝ):ℂ)) ≤ 0 := by simpa using hw
    simp only [comp_apply, ofComplex_apply_of_im_nonpos this,
      ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

lemma ana_of_hasSum {F : ℍ → ℂ} {c : ℕ → ℂ} (hd : MDiff F)
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m • Periodic.qParam (1:ℝ) τ ^ m) (F τ)) :
    AnalyticAt ℂ (cuspFunction 1 F) 0 :=
  analyticAt_cuspFunction_zero one_pos (per_of_hasSum hF) hd
    (isBoundedAtImInfty_of_hasSum_qExpansion one_pos hF)

lemma q_of_hasSum {F : ℍ → ℂ} {c : ℕ → ℂ} (hd : MDiff F)
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m • Periodic.qParam (1:ℝ) τ ^ m) (F τ)) :
    qExpansion 1 F = PowerSeries.mk c := by
  have h1 := hasFPowerSeriesOnBall_cuspFunction one_pos (ana_of_hasSum hd hF) hF
  have h2 := hasFPowerSeriesOnBall_cuspFunction one_pos (ana_of_hasSum hd hF)
    (hasSum_qExpansion one_pos (per_of_hasSum hF) hd
      (isBoundedAtImInfty_of_hasSum_qExpansion one_pos hF))
  have h3 := h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  ext n
  have h4 := congrArg (fun P ↦ FormalMultilinearSeries.coeff P n) h3
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h4
  rw [PowerSeries.coeff_mk, h4]

lemma D_hasSum {k : ℤ} (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ ((m : ℂ) * (qExpansion 1 f).coeff m) • Periodic.qParam (1:ℝ) τ ^ m)
      (Derivative.normalizedDerivOfComplex f τ) := by
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f
    (h := 1) one_mem_strictPeriods_SL
  have hd := differentiableOn_cuspFunction_ball one_pos hper
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)
  have hq : ‖Periodic.qParam (1:ℝ) τ‖ < 1 := Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hq' : Periodic.qParam (1:ℝ) τ ∈ Metric.ball (0:ℂ) 1 := by simpa using hq
  have h1 := Complex.hasSum_taylorSeries_on_ball (hd.deriv Metric.isOpen_ball) hq'
  have hD : Derivative.normalizedDerivOfComplex f τ
      = Periodic.qParam (1:ℝ) τ * deriv (cuspFunction 1 f) (Periodic.qParam (1:ℝ) τ) := by
    have e : (⇑f ∘ ofComplex) =ᶠ[𝓝 (τ:ℂ)]
        (cuspFunction 1 f ∘ fun w : ℂ ↦ (Periodic.qParam (1:ℝ) w)) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      have := eq_cuspFunction (f := f) ⟨w, hw⟩ one_ne_zero hper
      simp only [comp_apply, ofComplex_apply_of_im_pos hw, ← this]
    have hqd : HasDerivAt (fun w : ℂ ↦ Periodic.qParam (1:ℝ) w)
        (Periodic.qParam (1:ℝ) τ * (2 * π * I)) (τ:ℂ) := by
      simp only [Periodic.qParam]
      have := ((hasDerivAt_id (τ:ℂ)).const_mul (2 * π * I)).div_const ((1:ℝ):ℂ)
      simpa using this.cexp
    have hc := (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hq')).hasDerivAt
    have := (hc.comp (τ:ℂ) hqd)
    rw [Derivative.normalizedDerivOfComplex, e.deriv_eq, this.deriv]
    have := two_pi_I_ne_zero
    field_simp
  rw [hD, ← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_smul, sub_zero]
  convert! h1.mul_left (Periodic.qParam (1:ℝ) τ) using 1
  ext n
  rw [qExpansion_coeff, iteratedDeriv_succ', Nat.factorial_succ]
  have : ((n:ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  simp only [smul_eq_mul, sub_zero]
  field_simp
  ring

lemma E2_hasSum (τ : ℍ) : HasSum (fun m : ℕ ↦
    (if m = 0 then 1 else -24 * ArithmeticFunction.sigma 1 m : ℂ) •
      Periodic.qParam (1:ℝ) τ ^ m) (EisensteinSeries.E2 τ) := by
  simpa only [Periodic.qParam, ofReal_one, div_one] using
    EisensteinSeries.hasSum_qExpansion_E2 (z := τ)

lemma serre_fun (k : ℤ) (f : ℍ → ℂ) : Derivative.serreDerivative k f =
    Derivative.normalizedDerivOfComplex f - ((k:ℂ) * 12⁻¹) • (EisensteinSeries.E2 * f) := by
  funext z
  simp [mul_assoc]

/-- The Serre derivative as a modular form of weight `k + 2`. -/
noncomputable def serre {k : ℤ} (f : ModularForm 𝒮ℒ k) : ModularForm 𝒮ℒ (k + 2) where
  toFun := Derivative.serreDerivative k f
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    exact Derivative.serreDerivative_slash_invariant (ModularFormClass.holo f)
      (SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩)
  holo' := Derivative.serreDerivative_mdifferentiable _ (ModularFormClass.holo f)
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have : Derivative.serreDerivative k f ∣[k + 2] γ = Derivative.serreDerivative k f :=
      Derivative.serreDerivative_slash_invariant (ModularFormClass.holo f)
        (SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩)
    rw [this]
    have h1 := isBoundedAtImInfty_of_hasSum_qExpansion one_pos (D_hasSum f)
    have h2 := (EisensteinSeries.isBoundedAtImInfty_E2.mul
      (ModularFormClass.bdd_at_infty f)).const_smul_left ((k:ℂ) * 12⁻¹)
    have h3 := h1.sub h2
    rw [serre_fun]
    exact h3

lemma smul_ana {F : ℍ → ℂ} (a : ℂ) (h : AnalyticAt ℂ (cuspFunction 1 F) 0) :
    AnalyticAt ℂ (cuspFunction 1 (a • F)) 0 := by
  rw [cuspFunction_smul h.continuousAt]
  exact analyticAt_const.smul h

lemma mul_ana {F G : ℍ → ℂ} (h : AnalyticAt ℂ (cuspFunction 1 F) 0)
    (h' : AnalyticAt ℂ (cuspFunction 1 G) 0) :
    AnalyticAt ℂ (cuspFunction 1 (F * G)) 0 := by
  rw [cuspFunction_mul h.continuousAt h'.continuousAt]
  exact h.mul h'

lemma q_comb {F G H : ℍ → ℂ} (a : ℂ) (hF : AnalyticAt ℂ (cuspFunction 1 F) 0)
    (hG : AnalyticAt ℂ (cuspFunction 1 G) 0) (hH : AnalyticAt ℂ (cuspFunction 1 H) 0) :
    qExpansion 1 (F - a • (G * H)) =
      qExpansion 1 F - a • (qExpansion 1 G * qExpansion 1 H) := by
  rw [qExpansion_sub hF (smul_ana a (mul_ana hG hH)), qExpansion_smul (mul_ana hG hH),
    qExpansion_mul hG hH]

lemma serre_q {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    qExpansion 1 (serre f) = PowerSeries.mk (fun n ↦ (n:ℂ) * (qExpansion 1 f).coeff n)
      - ((k:ℂ) * 12⁻¹) • (PowerSeries.mk (fun m : ℕ ↦
    (if m = 0 then 1 else -24 * ArithmeticFunction.sigma 1 m : ℂ)) * qExpansion 1 f) := by
  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL
  have hDm := Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo f)
  have hDa := ana_of_hasSum hDm (D_hasSum f)
  have hEa := ana_of_hasSum E2_mdifferentiable E2_hasSum
  have e : (⇑(serre f) : ℍ → ℂ) = Derivative.normalizedDerivOfComplex f
      - ((k:ℂ) * 12⁻¹) • (EisensteinSeries.E2 * ⇑f) := serre_fun k f
  rw [e, q_comb _ hDa hEa hf, q_of_hasSum hDm (D_hasSum f),
    q_of_hasSum E2_mdifferentiable E2_hasSum]

end Analytic

section Reduction
open Finset
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm
open OMA.S_mo_62953
variable {p : ℕ} [hp : Fact p.Prime] {f f' : PowerSeries ℂ} {g g' : PowerSeries (ZMod p)}

def RS (p : ℕ) (f : PowerSeries ℂ) (g : PowerSeries (ZMod p)) : Prop :=
  ∀ n : ℕ, ∃ q : ℚ, f.coeff n = (q : ℂ) ∧ RW p q (g.coeff n)

lemma RS_iff : RS p f g ↔ reducesTo p f g := by
  simp only [RS, reducesTo, RW_iff]

lemma RS.add (h : RS p f g) (h' : RS p f' g') : RS p (f + f') (g + g') := fun n ↦ by
  obtain ⟨q, h1, h2⟩ := h n
  obtain ⟨q', h1', h2'⟩ := h' n
  exact ⟨q + q', by simp [h1, h1'], by simpa using h2.add h2'⟩

lemma RS.sub (h : RS p f g) (h' : RS p f' g') : RS p (f - f') (g - g') := fun n ↦ by
  obtain ⟨q, h1, h2⟩ := h n
  obtain ⟨q', h1', h2'⟩ := h' n
  exact ⟨q - q', by simp [h1, h1'], by simpa using h2.sub h2'⟩

lemma RS.smul (h : RS p f g) {c : ℂ} {q : ℚ} {a : ZMod p} (hc : c = q) (ha : RW p q a) :
    RS p (c • f) (a • g) := fun n ↦ by
  obtain ⟨r, h1, h2⟩ := h n
  exact ⟨q * r, by simp [h1, hc], by simpa using ha.mul h2⟩

lemma RS.mul (h : RS p f g) (h' : RS p f' g') : RS p (f * f') (g * g') := fun n ↦ by
  choose u hu1 hu2 using h
  choose v hv1 hv2 using h'
  refine ⟨∑ x ∈ antidiagonal n, u x.1 * v x.2, ?_, ?_⟩
  · rw [PowerSeries.coeff_mul]; push_cast
    exact sum_congr rfl fun x _ ↦ by rw [hu1, hv1]
  · rw [PowerSeries.coeff_mul]
    exact RW.sum _ fun x _ ↦ (hu2 _).mul (hv2 _)

lemma RS.theta (h : RS p f g) :
    RS p (PowerSeries.mk fun n ↦ (n:ℂ) * f.coeff n) (thetaMod p g) := fun n ↦ by
  obtain ⟨q, h1, h2⟩ := h n
  exact ⟨n * q, by simp [h1], by simpa [thetaMod] using (RW.nat n).mul h2⟩

lemma RS_E2 : RS p (PowerSeries.mk (fun m : ℕ ↦
    (if m = 0 then 1 else -24 * ArithmeticFunction.sigma 1 m : ℂ))) (E2Mod p) := fun n ↦ by
  by_cases h : n = 0
  · exact ⟨1, by simp [h], by simpa [E2Mod, h] using RW.one⟩
  · refine ⟨((-24 : ℤ) : ℚ) * (ArithmeticFunction.sigma 1 n : ℕ), by simp [h], ?_⟩
    have := (RW.int (p := p) (-24)).mul (RW.nat (ArithmeticFunction.sigma 1 n))
    simpa [E2Mod, h] using this

lemma RS_serre {k : ℤ} {f : ModularForm 𝒮ℒ k} (hp5 : 5 ≤ p) (h : RS p (qExpansion 1 f) g) :
    RS p (qExpansion 1 (serre f))
      (thetaMod p g - ((k : ZMod p) * (12 : ZMod p)⁻¹) • (E2Mod p * g)) := by
  rw [serre_q]
  refine h.theta.sub ((RS_E2.mul h).smul (q := (k : ℚ) * ((12 : ℕ) : ℚ)⁻¹) (by push_cast; rfl) ?_)
  simpa using (RW.int k).mul ((RW.nat (p := p) 12).inv (by exact_mod_cast (small_ne hp5).2.2))

lemma sigma_red (n : ℕ) : ((ArithmeticFunction.sigma p n : ℕ) : ZMod p)
    = (ArithmeticFunction.sigma 1 n : ℕ) := by
  simp [ArithmeticFunction.sigma_apply, ZMod.pow_card]

lemma even_p1 (hp5 : 5 ≤ p) : Even (p + 1) :=
  (hp.out.odd_of_ne_two (by omega)).add_one

lemma RS_Ep1 (hp5 : 5 ≤ p) (h : 3 ≤ p + 1) :
    RS p (qExpansion 1 (ModularForm.E h)) (E2Mod p) := fun n ↦ by
  rw [EisensteinSeries.E_qExpansion_coeff h (even_p1 hp5)]
  by_cases hn : n = 0
  · exact ⟨1, by simp [hn], by simpa [E2Mod, hn] using RW.one⟩
  · have h12 := (small_ne hp5).2.2
    refine ⟨-(((2 : ℕ) : ℚ) * (p + 1 : ℕ) * (bernoulli (p + 1))⁻¹) *
      (ArithmeticFunction.sigma p n : ℕ), by simp [hn, div_eq_mul_inv], ?_⟩
    have := (((RW.nat (p := p) 2).mul (RW.nat (p + 1))).mul
      ((kummer hp5).inv (inv_ne_zero h12))).neg.mul (RW.nat (ArithmeticFunction.sigma p n))
    convert this using 1
    rw [sigma_red]
    simp [E2Mod, hn]
    left; norm_num

lemma RS_Em1 (hp5 : 5 ≤ p) (h : 3 ≤ p - 1) :
    RS p (qExpansion 1 (ModularForm.E h)) 1 := fun n ↦ by
  obtain ⟨m, hm⟩ := (hp.out.odd_of_ne_two (by omega))
  have hm' : p - 1 = 2 * m := by omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [EisensteinSeries.E_qExpansion_coeff h ⟨m, by omega⟩, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · exact ⟨1, by simp [hn], by simpa [hn] using RW.one⟩
  · have h1 := pB (p := p) (m := m) (by omega)
    rw [← hm', if_pos dvd_rfl] at h1
    refine ⟨-(((2 : ℕ) : ℚ) * (p - 1 : ℕ) * p * (p * bernoulli (p - 1))⁻¹) *
      (ArithmeticFunction.sigma (p - 1 - 1) n : ℕ), ?_, ?_⟩
    · have : ((2 : ℕ) : ℚ) * (p - 1 : ℕ) * p * (p * bernoulli (p - 1))⁻¹
          = 2 * (p - 1 : ℕ) / bernoulli (p - 1) := by
        rw [mul_inv]; field_simp; push_cast; rfl
      rw [this]; simp [hn]
    · have := ((((RW.nat (p := p) 2).mul (RW.nat (p - 1))).mul RW.self).mul
        (h1.inv (by simp))).neg.mul (RW.nat (ArithmeticFunction.sigma (p - 1 - 1) n))
      simpa [hn] using this

end Reduction
end OMA_Helpers

open OMA_Helpers OMA.S_mo_62953 UpperHalfPlane in
theorem OMA.solution : type_of% @OMA.S_mo_62953.main := by
  intro p hpp hp5
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨h2, h3, h12⟩ := small_ne hp5
  have hB := kummer hp5
  have hB1 : RW p (bernoulli (p + 1) / ((p + 1 : ℕ) : ℚ)) (12 : ZMod p)⁻¹ := by
    have := hB.mul ((RW.nat (p := p) (p + 1)).inv (by simp))
    simpa [div_eq_mul_inv] using this
  refine ⟨RW_iff.mp hB1, by omega, ?_⟩
  have hE := RS_Ep1 hp5 (by omega)
  refine ⟨?_, RS_iff.mp hE, ⟨ModularForm.E (by omega), RS_iff.mp hE⟩, ?_⟩
  · rw [← RS_iff]
    have hc : RW p (-(bernoulli (p + 1) / (2 * ((p + 1 : ℕ) : ℚ)))) (-(24 : ZMod p)⁻¹) := by
      have := (hB1.mul ((RW.nat (p := p) 2).inv (by exact_mod_cast h2))).neg
      convert this using 1
      · push_cast; field_simp
      · push_cast; rw [← mul_inv]; norm_num
    have h24 : (24 : ZMod p) ≠ 0 := by
      rw [show (24 : ZMod p) = 2 * 12 by norm_num]; exact mul_ne_zero h2 h12
    convert hE.smul rfl hc using 1
    ext n
    by_cases hn : n = 0
    · simp [E2Mod, E2UnnormMod, hn]
    · simp [E2Mod, E2UnnormMod, hn, h24]
  · intro k f g hfg
    rw [← RS_iff] at hfg
    have hs := RS_serre hp5 hfg
    have hEf : RS p (qExpansion 1 ((ModularForm.E (show 3 ≤ p + 1 by omega)).mul f))
        (E2Mod p * g) := by
      rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
      exact hE.mul hfg
    refine ⟨?_, ?_, ?_⟩
    · have hm := RS_Em1 hp5 (by omega)
      let A := ModularForm.mcast (show ((p - 1 : ℕ) : ℤ) + (k + 2) = k + ((p + 1 : ℕ) : ℤ) by omega)
        ((ModularForm.E (show 3 ≤ p - 1 by omega)).mul (serre f))
      let B := ModularForm.mcast (show ((p + 1 : ℕ) : ℤ) + k = k + ((p + 1 : ℕ) : ℤ) by omega)
        ((ModularForm.E (show 3 ≤ p + 1 by omega)).mul f)
      refine ⟨A + ((k:ℂ) * 12⁻¹) • B, ?_⟩
      rw [← RS_iff]
      have hA : RS p (qExpansion 1 A)
          (1 * (thetaMod p g - ((k : ZMod p) * (12 : ZMod p)⁻¹) • (E2Mod p * g))) := by
        change RS p (qExpansion 1 ((ModularForm.E (show 3 ≤ p - 1 by omega)).mul (serre f))) _
        rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
        exact hm.mul hs
      have hB' : RS p (qExpansion 1 B) (E2Mod p * g) := hEf
      have hk : RW p ((k : ℚ) * ((12 : ℕ) : ℚ)⁻¹) ((k : ZMod p) * (12 : ZMod p)⁻¹) := by
        simpa using (RW.int k).mul ((RW.nat (p := p) 12).inv (by exact_mod_cast h12))
      have hsum := hA.add (hB'.smul (c := (k:ℂ) * 12⁻¹) (by push_cast; rfl) hk)
      rw [one_mul, sub_add_cancel] at hsum
      rw [FunLike.coe_add, FunLike.coe_smul]
      have e1 := ModularForm.qExpansion_smul (h := 1) one_pos one_mem_strictPeriods_SL
        ((k:ℂ) * 12⁻¹) B
      have e2 := ModularForm.qExpansion_add (h := 1) one_pos one_mem_strictPeriods_SL
        A (((k:ℂ) * 12⁻¹) • B)
      rw [FunLike.coe_smul] at e2
      rw [e2, e1]
      exact hsum
    · intro hk
      refine ⟨serre f, ?_⟩
      rw [← RS_iff]
      have : (k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hk
      simpa [this] using hs
    · intro _
      exact ⟨serre f, _, RS_iff.mp hs, RS_iff.mp hEf, by rw [sub_add_cancel]⟩
