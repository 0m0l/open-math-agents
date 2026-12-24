import OMAStatements.S_mo_452966
import Mathlib

open OMA.S_mo_452966

namespace OMA_Helpers

variable {τ c : ℂ}

noncomputable def cr (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

lemma cr_lat (τ : ℂ) (p q m n : ℤ) :
    cr ((p:ℂ) + q * τ) ((m:ℂ) + n * τ) = ((p * n - q * m : ℤ) : ℝ) * τ.im := by
  simp [cr]; ring

lemma cr_real {u v : ℂ} (hv : v ≠ 0) (h : cr u v = 0) : ∃ s : ℝ, u = s * v := by
  refine ⟨(u / v).re, ?_⟩
  have h1 : (u / v).im = 0 := by
    rw [Complex.div_im]
    unfold cr at h
    ring_nf
    linear_combination -(Complex.normSq v)⁻¹ * h
  have : ((u / v).re : ℂ) = u / v := Complex.ext (by simp) (by simp [h1])
  rw [this]; field_simp

lemma vec_ne (L : GradedSpecialLag τ c) : L.vec ≠ 0 := by
  intro h
  have := L.calibrated_re
  unfold GradedSpecialLag.vec at h
  rw [h] at this
  simp at this

lemma bez {m n : ℤ} (h : Int.gcd m n = 1) (k : ℤ) : ∃ p q : ℤ, p * n - q * m = k := by
  have := Int.gcd_eq_gcd_ab m n
  rw [h] at this
  refine ⟨k * Int.gcdB m n, -k * Int.gcdA m n, ?_⟩
  push_cast at this
  linear_combination (-k) * this

lemma mem_curve (L : GradedSpecialLag τ c) (z : ℂ) :
    (QuotientAddGroup.mk z : ℂ ⧸ lattice τ) ∈ L.curveSet ↔
      ∃ k : ℤ, cr (z - L.base) L.vec = k * τ.im := by
  constructor
  · rintro ⟨t, ht⟩
    rw [QuotientAddGroup.eq] at ht
    obtain ⟨p, q, h⟩ := ht
    refine ⟨p * L.n - q * L.m, ?_⟩
    unfold GradedSpecialLag.vec
    rw [← cr_lat, ← h]
    simp [cr, straightCurve]; ring
  · rintro ⟨k, hk⟩
    obtain ⟨p, q, h⟩ := bez L.coprime k
    have h0 : cr (z - L.base - ((p:ℂ) + q * τ)) L.vec = 0 := by
      have h1 := cr_lat τ p q L.m L.n
      unfold GradedSpecialLag.vec at *
      rw [h, ← hk] at h1
      simp only [cr, Complex.sub_re, Complex.sub_im] at *
      linear_combination -h1
    obtain ⟨s, hs⟩ := cr_real (vec_ne L) h0
    refine ⟨s, ?_⟩
    rw [QuotientAddGroup.eq]
    refine ⟨p, q, ?_⟩
    unfold straightCurve
    unfold GradedSpecialLag.vec at hs
    linear_combination hs

def Cal (c w : ℂ) (φ : ℝ) : Prop :=
  0 < (Complex.exp (-(Real.pi * φ : ℂ) * Complex.I) * (c * w)).re ∧
  (Complex.exp (-(Real.pi * φ : ℂ) * Complex.I) * (c * w)).im = 0

lemma cal_L (L : GradedSpecialLag τ c) : Cal c L.vec L.phase :=
  ⟨L.calibrated_re, L.calibrated_im⟩

lemma cal_eq {w : ℂ} {φ : ℝ} (h : Cal c w φ) :
    ∃ r : ℝ, 0 < r ∧ c * w = r * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) := by
  refine ⟨_, h.1, ?_⟩
  have : (((Complex.exp (-(Real.pi * φ : ℂ) * Complex.I) * (c * w)).re : ℝ) : ℂ)
      = Complex.exp (-(Real.pi * φ : ℂ) * Complex.I) * (c * w) :=
    Complex.ext (by simp) (by rw [h.2]; simp)
  rw [this, mul_right_comm, ← Complex.exp_add]
  push_cast
  simp

lemma cal_div {u v : ℂ} {x y : ℝ} (hc : c ≠ 0) (h1 : Cal c u x) (h2 : Cal c v y) :
    ∃ r : ℝ, 0 < r ∧ v / u = r * Complex.exp ((Real.pi * (y - x) : ℝ) * Complex.I) := by
  obtain ⟨r, hr, e1⟩ := cal_eq h1
  obtain ⟨s, hs, e2⟩ := cal_eq h2
  refine ⟨s / r, by positivity, ?_⟩
  have : v / u = (c * v) / (c * u) := by rw [mul_div_mul_left _ _ hc]
  rw [this, e1, e2, mul_sub, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div]
  ring

lemma sin_int {x : ℝ} (h : Real.sin (Real.pi * x) = 0) : ∃ n : ℤ, x = n := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  exact ⟨n, by apply mul_left_cancel₀ Real.pi_pos.ne'; linarith⟩

lemma spa_pos {u v : ℂ} (h : cr u v ≠ 0) :
    0 < shortPathAngle u v ∧ shortPathAngle u v < 1 := by
  have hu : u ≠ 0 := by rintro rfl; simp [cr] at h
  have hi : (v / u).im ≠ 0 := by
    rw [show (v / u).im = cr u v / Complex.normSq u by rw [Complex.div_im]; unfold cr; ring]
    exact div_ne_zero h (Complex.normSq_pos.2 hu).ne'
  have key : ∀ z : ℂ, 0 < z.im → 0 < Complex.arg z / Real.pi ∧ Complex.arg z / Real.pi < 1 := by
    intro z hz
    have hp := Real.pi_pos
    have h1 : 0 < z.arg := by
      rcases (Complex.arg_nonneg_iff.2 hz.le).lt_or_eq with h | h
      · exact h
      · have := Complex.arg_eq_zero_iff.1 h.symm
        linarith [this.2]
    have h2 : z.arg < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')
    exact ⟨by positivity, by rw [div_lt_one hp]; exact h2⟩
  unfold shortPathAngle
  split_ifs with h3
  · exact key _ h3
  · apply key
    rw [Complex.neg_im]
    exact neg_pos.mpr (lt_of_le_of_ne (not_lt.1 h3) hi)

lemma spa_exp (u v : ℂ) : ∃ s : ℝ,
    v / u = s * Complex.exp ((Real.pi * shortPathAngle u v : ℝ) * Complex.I) := by
  have hp := Real.pi_pos
  unfold shortPathAngle
  split_ifs
  · refine ⟨‖v / u‖, ?_⟩
    rw [mul_div_cancel₀ _ hp.ne']
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  · refine ⟨-‖-(v / u)‖, ?_⟩
    rw [mul_div_cancel₀ _ hp.ne', Complex.ofReal_neg, neg_mul, Complex.norm_mul_exp_arg_mul_I]
    simp

lemma deg_eq {u v : ℂ} {x y : ℝ} (hc : c ≠ 0) (h1 : Cal c u x) (h2 : Cal c v y) :
    (seidelMaslovDeg u v x y : ℝ) = x + shortPathAngle u v - y := by
  obtain ⟨r, hr, e⟩ := cal_div hc h1 h2
  obtain ⟨s, e'⟩ := spa_exp u v
  rw [e] at e'
  set δ := shortPathAngle u v
  have h3 : (r : ℂ) = s * Complex.exp ((Real.pi * (x + δ - y) : ℝ) * Complex.I) := by
    have : ((Real.pi * (x + δ - y) : ℝ) : ℂ) * Complex.I
      = (Real.pi * δ : ℝ) * Complex.I - (Real.pi * (y - x) : ℝ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_sub, ← mul_div_assoc, ← e', mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hs : s ≠ 0 := by
    intro h
    simp [h] at h3
    linarith
  have h4 := congrArg Complex.im h3
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at h4
  obtain ⟨n, hn⟩ := sin_int ((mul_eq_zero.1 h4.symm).resolve_left hs)
  change (⌊x + δ - y⌋ : ℝ) = _
  rw [hn, Int.floor_intCast]

lemma cal_pert (L : GradedSpecialLag τ c) (ε t : ℝ) :
    Cal c (perturbedTangent τ ε L t) (perturbedPhase ε L t) := by
  have hp := Real.pi_pos
  obtain ⟨r, hr, e⟩ := cal_eq (cal_L L)
  set s := 2 * Real.pi * ε * Real.cos (2 * Real.pi * t) with hs
  have h1 : (1 + Complex.I * (s:ℂ)) = (Real.sqrt (1 + s^2) : ℝ) *
      Complex.exp ((Real.arctan s : ℝ) * Complex.I) := by
    have h0 : 0 < Real.sqrt (1 + s^2) := by positivity
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_arctan]
      simp; field_simp
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_arctan]
      simp; field_simp
  have h2 : Complex.exp (-(Real.pi * perturbedPhase ε L t : ℂ) * Complex.I) *
      (c * perturbedTangent τ ε L t) = ((Real.sqrt (1 + s^2) * r : ℝ) : ℂ) := by
    have h3 : perturbedTangent τ ε L t = (1 + Complex.I * (s:ℂ)) * L.vec := by
      unfold perturbedTangent; rw [hs]; push_cast; rfl
    have h4 : -(Real.pi * perturbedPhase ε L t : ℂ) * Complex.I
      = -((Real.pi * L.phase : ℝ) * Complex.I + (Real.arctan s : ℝ) * Complex.I) := by
      have : Real.pi * perturbedPhase ε L t = Real.pi * L.phase + Real.arctan s := by
        unfold perturbedPhase; rw [← hs]; field_simp
      rw [← Complex.ofReal_mul, this]; push_cast; ring
    rw [h3, h4, h1, Complex.exp_neg, Complex.exp_add]
    rw [show ∀ a b : ℂ, c * (a * b * L.vec) = a * b * (c * L.vec) by intros; ring, e]
    field_simp
    rw [Complex.ofReal_mul]
  unfold Cal
  rw [h2]
  exact ⟨by rw [Complex.ofReal_re]; positivity, Complex.ofReal_im _⟩

lemma count (A : ℝ) (N : ℕ) (hN : 0 < N) :
    Nonempty ({t : ℝ // 0 ≤ t ∧ t < 1 ∧ ∃ k : ℤ, A + t * N = k} ≃ Fin N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  refine ⟨(Equiv.ofBijective (fun j : Fin N => (⟨((⌈A⌉ + (j:ℕ) : ℤ) - A) / N, ?_, ?_, ⌈A⌉ + (j:ℕ), ?_⟩ :
    {t : ℝ // 0 ≤ t ∧ t < 1 ∧ ∃ k : ℤ, A + t * N = k})) ⟨?_, ?_⟩).symm⟩
  · have := Int.le_ceil A
    push_cast
    apply div_nonneg _ hN'.le
    have : (0:ℝ) ≤ (j:ℕ) := by positivity
    linarith
  · have := Int.ceil_lt_add_one A
    rw [div_lt_one hN']
    have : ((j:ℕ):ℝ) + 1 ≤ N := by exact_mod_cast j.2
    push_cast; linarith
  · field_simp; ring
  · intro i j h
    have h := congrArg Subtype.val h
    simp only at h
    field_simp at h
    push_cast at h
    have : ((i:ℕ):ℝ) = (j:ℕ) := by linarith
    exact Fin.ext (by exact_mod_cast this)
  · rintro ⟨t, h0, h1, k, hk⟩
    have a1 : ⌈A⌉ ≤ k := Int.ceil_le.2 (by rw [← hk]; nlinarith)
    have a2 : k < ⌈A⌉ + N := by
      have : (k:ℝ) < ⌈A⌉ + N := by have := Int.le_ceil A; rw [← hk]; nlinarith
      exact_mod_cast this
    refine ⟨⟨(k - ⌈A⌉).toNat, by omega⟩, ?_⟩
    apply Subtype.ext
    simp only
    rw [show (⌈A⌉ + ((k - ⌈A⌉).toNat : ℤ)) = k by omega, ← hk]
    field_simp; ring

lemma metric (lam : ℝ) (v : ℂ) : kahlerMetric lam v v = lam * ‖v‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [kahlerMetric, sympForm, Complex.normSq_apply]

lemma len (lam : ℝ) (hl : 0 < lam) (γ : ℝ → ℂ) :
    curveLength lam γ = Real.sqrt lam * ∫ t in (0:ℝ)..1, ‖deriv γ t‖ := by
  simp only [curveLength, metric, Real.sqrt_mul hl.le, Real.sqrt_sq (norm_nonneg _),
    intervalIntegral.integral_const_mul]

lemma straight_len (lam : ℝ) (hl : 0 < lam) (L : GradedSpecialLag τ c) :
    curveLength lam (straightCurve τ L.base L.m L.n) = Real.sqrt lam * ‖L.vec‖ := by
  have hd (t : ℝ) : deriv (straightCurve τ L.base L.m L.n) t = L.vec := by
    have h := (((hasDerivAt_id' t).ofReal_comp.mul_const L.vec).const_add L.base).deriv
    rw [Complex.ofReal_one, one_mul] at h
    exact h
  simp [len lam hl, hd]

lemma lenmin (lam : ℝ) (hl : 0 < lam) (L : GradedSpecialLag τ c) (γ : ℝ → ℂ)
    (h : ContDiff ℝ 1 γ) (he : γ 1 - γ 0 = L.vec) :
    curveLength lam (straightCurve τ L.base L.m L.n) ≤ curveLength lam γ := by
  rw [straight_len lam hl, len lam hl, ← he,
    ← intervalIntegral.integral_deriv_eq_sub (f := γ) (fun x _ => h.differentiable one_ne_zero x)
      ((h.continuous_deriv le_rfl).intervalIntegrable _ _)]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
    (Real.sqrt_nonneg _)

lemma area (lam : ℝ) (L : GradedSpecialLag τ c) (ε : ℝ) :
    (∫ t in (0:ℝ)..1, sympForm lam L.vec
      (perturbedCurve τ ε L t - straightCurve τ L.base L.m L.n t)) = 0 := by
  have he (t : ℝ) : sympForm lam L.vec
      (perturbedCurve τ ε L t - straightCurve τ L.base L.m L.n t) =
      (lam * ε * (L.vec.re ^ 2 + L.vec.im ^ 2)) * Real.sin (2 * Real.pi * t) := by
    change sympForm lam L.vec (perturbedCurve τ ε L t - (L.base + t * L.vec)) = _
    simp [perturbedCurve, sympForm, -Complex.ofReal_sin]; ring
  simp only [he, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left Real.sin (by positivity), integral_sin]
  simp

lemma velocity (L : GradedSpecialLag τ c) (ε t : ℝ) :
    HasDerivAt (perturbedCurve τ ε L) (perturbedTangent τ ε L t) t := by
  have h := ((hasDerivAt_id' t).ofReal_comp.add
    (((((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin).ofReal_comp.const_mul (ε:ℂ)).const_mul
      Complex.I)).mul_const L.vec
  convert h.const_add L.base using 1 <;> try rfl
  unfold perturbedTangent
  push_cast
  ring

lemma count_signed (A : ℝ) (D : ℤ) (hd : D ≠ 0) :
    Nonempty ({t : ℝ // 0 ≤ t ∧ t < 1 ∧ ∃ k : ℤ, A + t * D = k} ≃ Fin D.natAbs) := by
  have hp : 0 < D.natAbs := by omega
  by_cases h : 0 ≤ D
  · have he : (D : ℝ) = (D.natAbs : ℝ) := by rw [← Int.cast_natCast, show (D.natAbs : ℤ) = D by omega]
    rw [he]
    exact count A _ hp
  · obtain ⟨e⟩ := count (-A) _ hp
    refine ⟨(Equiv.subtypeEquivProp ?_).trans e⟩
    funext t
    apply propext
    have he : (D.natAbs : ℝ) = -(D : ℝ) := by rw [← Int.cast_natCast, show (D.natAbs : ℤ) = -D by omega, Int.cast_neg]
    rw [he]
    simp only [and_congr_right_iff]
    intro _ _
    constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨-k, by push_cast; linarith⟩

lemma line (a b u v : ℂ) (t : ℝ) :
    cr (a + t * u - b) v = cr (a - b) v + t * cr u v := by
  simp [cr]; ring

lemma unique_line (a b u v : ℂ) (hv : v ≠ 0) (h : cr u v ≠ 0) :
    ∃! z : ℂ, (∃ t : ℝ, z = a + t * u) ∧ (∃ s : ℝ, z = b + s * v) := by
  let t := -cr (a - b) v / cr u v
  have ht : cr (a + t * u - b) v = 0 := by
    rw [line]; unfold t; field_simp; ring
  obtain ⟨s, hs⟩ := cr_real hv ht
  refine ⟨a + t * u, ⟨⟨t, rfl⟩, s, by linear_combination hs⟩, ?_⟩
  rintro _ ⟨⟨r, rfl⟩, q, he⟩
  have hr : cr (a + r * u - b) v = 0 := by rw [he]; simp [cr]; ring
  rw [line] at ht hr
  rw [show r = t by apply mul_right_cancel₀ h; linarith]

lemma eps_zero (L M : GradedSpecialLag τ c) (h : L.m*M.n - L.n*M.m ≠ 0) :
    effEps τ L M = 0 := by simp [effEps, h]

lemma icount (ht : 0 < τ.im) (L M : GradedSpecialLag τ c) (h : L.m*M.n - L.n*M.m ≠ 0) :
    Nonempty (IntersectionParam τ c L M ≃ Fin (L.m*M.n - L.n*M.m).natAbs) := by
  obtain ⟨e⟩ := count_signed (cr (L.base - M.base) M.vec / τ.im) _ h
  refine ⟨(Equiv.subtypeEquivProp ?_).trans e⟩
  funext t
  apply propext
  rw [eps_zero L M h, mem_curve]
  have he : perturbedCurve τ 0 L t = L.base + t * L.vec := by simp [perturbedCurve]
  rw [he, line, show cr L.vec M.vec = _ from cr_lat τ L.m L.n M.m M.n]
  simp only [and_congr_right_iff]
  intro _ _
  apply exists_congr
  intro k
  rw [← div_eq_iff ht.ne', add_div, ← mul_assoc, mul_div_cancel_right₀ _ ht.ne']

lemma bounds (u v : ℂ) : 0 ≤ shortPathAngle u v ∧ shortPathAngle u v ≤ 1 := by
  have key (z : ℂ) (hz : 0 ≤ z.im) :
      0 ≤ z.arg / Real.pi ∧ z.arg / Real.pi ≤ 1 :=
    ⟨div_nonneg (Complex.arg_nonneg_iff.mpr hz) Real.pi_pos.le,
      (div_le_one Real.pi_pos).mpr (Complex.arg_le_pi z)⟩
  unfold shortPathAngle
  split_ifs with h
  · exact key _ h.le
  · exact key _ (by rw [Complex.neg_im]; linarith)

lemma int_unique {d k : ℤ} (ha : (k : ℝ) - 1 < d) (hb : (d : ℝ) < k + 1) : d = k := by
  have ha' : k - 1 < d := by exact_mod_cast ha
  have hb' : d < k + 1 := by exact_mod_cast hb
  omega

lemma degree_window {u v : ℂ} {x y : ℝ} (hc : c ≠ 0) (h1 : Cal c u x) (h2 : Cal c v y)
    (k : ℤ) (ha : (k : ℝ) - 1 < x - y) (hb : x - y < k) :
    seidelMaslovDeg u v x y = k := by
  have he := deg_eq hc h1 h2
  obtain ⟨h0, h1⟩ := bounds u v
  apply int_unique <;> linarith

lemma dual (hc : c ≠ 0) (L M : GradedSpecialLag τ c) (h : cr L.vec M.vec ≠ 0) :
    seidelMaslovDeg L.vec M.vec L.phase M.phase +
      seidelMaslovDeg M.vec L.vec M.phase L.phase = 1 := by
  have h' : cr M.vec L.vec ≠ 0 := by unfold cr at *; contrapose! h; linarith
  obtain ⟨ha,hb⟩ := spa_pos h
  obtain ⟨hc',hd⟩ := spa_pos h'
  apply int_unique <;> rw [Int.cast_add, deg_eq hc (cal_L L) (cal_L M),
    deg_eq hc (cal_L M) (cal_L L), Int.cast_one] <;> linarith

lemma rank {α : Type} {n : ℕ} (e : α ≃ Fin n) : Module.finrank ℂ (α →₀ ℂ) = n := by
  let := Fintype.ofEquiv _ e.symm
  rw [Module.finrank_finsupp_self, Fintype.card_congr e, Fintype.card_fin]

lemma rank_all (L M : GradedSpecialLag τ c) (d : ℤ) {n : ℕ}
    (e : IntersectionParam τ c L M ≃ Fin n)
    (h : ∀ t, intersectionDeg τ c L M t = d) : Module.finrank ℂ (FloerHom τ c d L M) = n := by
  exact rank ((Equiv.subtypeUnivEquiv h).trans e)

lemma vanish (hc : c ≠ 0) (L M : GradedSpecialLag τ c) (hp : M.phase < L.phase) :
    Subsingleton (FloerHom τ c 0 L M) := by
  have : IsEmpty {t : IntersectionParam τ c L M // intersectionDeg τ c L M t = 0} := by
    constructor
    rintro ⟨t, ht⟩
    let ε := effEps τ L M
    have hg : M.phase < perturbedPhase ε L t.val := by
      by_cases h : L.m*M.n - L.n*M.m = 0
      · have hv : (M.vec / L.vec).im = 0 := by
          have he : cr L.vec M.vec = 0 := by
            unfold GradedSpecialLag.vec
            rw [cr_lat, h]; simp
          rw [show (M.vec / L.vec).im = cr L.vec M.vec / Complex.normSq L.vec by
            rw [Complex.div_im]; unfold cr; ring, he, zero_div]
        obtain ⟨r, hr, he⟩ := cal_div hc (cal_L L) (cal_L M)
        rw [he, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hv
        obtain ⟨n, hn⟩ := sin_int ((mul_eq_zero.mp hv).resolve_left hr.ne')
        have hn' : (n : ℝ) < 0 := by linarith
        have hn'' : n < 0 := by exact_mod_cast hn'
        have hn3 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        have hδ (s : ℝ) : -1 < Real.arctan s / Real.pi := by
          rw [lt_div_iff₀ Real.pi_pos]
          linarith [Real.neg_pi_div_two_lt_arctan s, Real.pi_pos]
        unfold perturbedPhase
        linarith [hδ (2 * Real.pi * ε * Real.cos (2 * Real.pi * t.val))]
      · simp [ε, eps_zero L M h, perturbedPhase, hp]
    have he := deg_eq hc (cal_pert L ε t.val) (cal_L M)
    unfold intersectionDeg at ht
    rw [ht, Int.cast_zero] at he
    linarith [(bounds (perturbedTangent τ ε L t.val) M.vec).1]
  unfold FloerHom
  infer_instance

lemma self_eps (L : GradedSpecialLag τ c) : effEps τ L L = pertScale τ L := by
  simp [effEps, mul_comm]

lemma self_mem (ht : 0 < τ.im) (L : GradedSpecialLag τ c) (t : ℝ) :
    (QuotientAddGroup.mk (perturbedCurve τ (effEps τ L L) L t) : ℂ ⧸ lattice τ) ∈
      L.curveSet ↔ Real.sin (2 * Real.pi * t) = 0 := by
  rw [mem_curve, self_eps]
  have hn := norm_pos_iff.mpr (vec_ne L)
  have he : cr (perturbedCurve τ (pertScale τ L) L t - L.base) L.vec =
      -Real.sin (2 * Real.pi * t) / 2 * τ.im := by
    calc
      _ = -Real.sin (2 * Real.pi * t) * pertScale τ L * ‖L.vec‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [perturbedCurve, cr, Complex.normSq_apply, -Complex.ofReal_sin]; ring
      _ = _ := by unfold pertScale; field_simp
  rw [he]
  constructor
  · rintro ⟨k, hk⟩
    have hk' := mul_right_cancel₀ ht.ne' hk
    have hl : (-1:ℝ) < k := by linarith [Real.sin_le_one (2 * Real.pi * t)]
    have hu : (k:ℝ) < 1 := by linarith [Real.neg_one_le_sin (2 * Real.pi * t)]
    have hl' : -1 < k := by exact_mod_cast hl
    have hu' : k < 1 := by exact_mod_cast hu
    rw [show k = 0 by omega, Int.cast_zero] at hk'
    linarith
  · intro h
    exact ⟨0, by simp [h]⟩

lemma self_cases (ht : 0 < τ.im) (hc : c ≠ 0) (L : GradedSpecialLag τ c)
    (t : IntersectionParam τ c L L) :
    (t.val = 0 ∧ intersectionDeg τ c L L t = 1) ∨
    (t.val = 1/2 ∧ intersectionDeg τ c L L t = 0) := by
  have hs := (self_mem ht L t.val).mp t.property.2.2
  rw [show 2 * Real.pi * t.val = Real.pi * (2 * t.val) by ring] at hs
  obtain ⟨n, hn⟩ := sin_int hs
  have hl : (0:ℝ) ≤ n := by linarith [t.property.1]
  have hu : (n:ℝ) < 2 := by linarith [t.property.2.1]
  have hl' : 0 ≤ n := by exact_mod_cast hl
  have hu' : n < 2 := by exact_mod_cast hu
  have hp := Real.pi_pos
  have ha : 0 < effEps τ L L := by
    rw [self_eps]; unfold pertScale
    have := norm_pos_iff.mpr (vec_ne L)
    positivity
  set a := 2 * Real.pi * effEps τ L L
  have h1 : 0 < Real.arctan a / Real.pi := div_pos (Real.arctan_pos.mpr (by unfold a; positivity)) hp
  have h2 : Real.arctan a / Real.pi < 1 := by
    rw [div_lt_one hp]; linarith [Real.arctan_lt_pi_div_two a]
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · have he : t.val = 0 := by push_cast at hn; linarith
    refine Or.inl ⟨he, degree_window hc (cal_pert L _ _) (cal_L L) _ ?_ ?_⟩
    all_goals
      simp only [perturbedPhase, he, mul_zero, Real.cos_zero, mul_one, Int.cast_one]
      linarith
  · have he : t.val = 1/2 := by push_cast at hn; linarith
    have he' : 2 * Real.pi * t.val = Real.pi := by rw [he]; ring
    refine Or.inr ⟨he, degree_window hc (cal_pert L _ _) (cal_L L) _ ?_ ?_⟩
    all_goals
      simp only [perturbedPhase, he', Real.cos_pi, mul_neg_one, Real.arctan_neg, Int.cast_zero]
      rw [neg_div]
      linarith

lemma one_rank {α : Type} (p : α → Prop) (x : α) (hx : p x) (h : ∀ y, p y → y = x) :
    Module.finrank ℂ (Subtype p →₀ ℂ) = 1 := by
  apply rank
  exact ⟨fun _ => 0, fun _ => ⟨x, hx⟩, fun y => Subtype.ext (h y y.property).symm,
    fun _ => Subsingleton.elim _ _⟩

lemma self (ht : 0 < τ.im) (hc : c ≠ 0) (L : GradedSpecialLag τ c) :
    Module.finrank ℂ (FloerHom τ c 0 L L) = 1 ∧
    Module.finrank ℂ (FloerHom τ c 1 L L) = 1 ∧
    ∀ d : ℤ, d ≠ 0 → d ≠ 1 → Subsingleton (FloerHom τ c d L L) := by
  let t₀ : IntersectionParam τ c L L :=
    ⟨0, le_rfl, zero_lt_one, (self_mem ht L _).mpr (by simp)⟩
  let t₁ : IntersectionParam τ c L L :=
    ⟨1/2, by norm_num, by norm_num, (self_mem ht L _).mpr (by
      rw [show 2 * Real.pi * (1/2) = Real.pi by ring, Real.sin_pi])⟩
  have cases' := self_cases ht hc L
  refine ⟨?_, ?_, ?_⟩
  · apply one_rank (fun t => intersectionDeg τ c L L t = 0) t₁
    · rcases cases' t₁ with h | h
      · norm_num [t₁] at h
      · exact h.2
    · intro t h
      rcases cases' t with he | he
      · omega
      · exact Subtype.ext he.1
  · apply one_rank (fun t => intersectionDeg τ c L L t = 1) t₀
    · rcases cases' t₀ with h | h
      · exact h.2
      · norm_num [t₀] at h
    · intro t h
      rcases cases' t with he | he
      · exact Subtype.ext he.1
      · omega
  · intro d hd hd'
    have : IsEmpty {t : IntersectionParam τ c L L // intersectionDeg τ c L L t = d} := by
      constructor
      rintro ⟨t, rfl⟩
      rcases cases' t with he | he
      · exact hd' he.2
      · exact hd he.2
    unfold FloerHom
    infer_instance

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_452966.main := by
  intro τ c lam ht hc hl
  refine ⟨⟨?_, ?_, ?_, straight_len lam hl, lenmin lam hl⟩,
    fun L M => ⟨area lam L _, velocity L _, cal_pert L _⟩, vanish hc, ?_, self ht hc⟩
  · intro u v
    simp [sympForm]; ring
  · intro v
    simp [sympForm, mul_comm]
  · intro v hv
    rw [metric]
    exact mul_pos hl (pow_pos (norm_pos_iff.mpr hv) _)
  · intro L M hd
    have h : cr L.vec M.vec ≠ 0 := by
      unfold GradedSpecialLag.vec
      rw [cr_lat]
      exact mul_ne_zero (by exact_mod_cast hd) ht.ne'
    obtain ⟨e⟩ := icount ht L M hd
    have he (t : IntersectionParam τ c L M) : intersectionDeg τ c L M t =
        seidelMaslovDeg L.vec M.vec L.phase M.phase := by
      simp [intersectionDeg, eps_zero L M hd, perturbedTangent, perturbedPhase]
    refine ⟨unique_line L.base M.base L.vec M.vec (vec_ne M) h, ⟨e⟩,
      deg_eq hc (cal_L L) (cal_L M), dual hc L M h, ?_, ?_⟩
    · intro h1 h2
      apply rank_all L M 0 e
      intro t
      rw [he]
      apply degree_window hc (cal_L L) (cal_L M) <;> push_cast <;> linarith
    · intro h1 h2
      apply rank_all L M 1 e
      intro t
      rw [he]
      apply degree_window hc (cal_L L) (cal_L M) <;> push_cast <;> linarith
