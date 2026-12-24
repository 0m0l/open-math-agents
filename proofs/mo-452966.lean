import OMAStatements.S_mo_452966
import Mathlib

namespace OMA_H_S
open OMA.S_mo_452966 Complex

def cr (u w : ℂ) : ℝ := u.re * w.im - u.im * w.re

lemma vre {τ c : ℂ} (L : GradedSpecialLag τ c) : L.vec.re = L.m + L.n * τ.re := by
  simp [GradedSpecialLag.vec]
lemma vim {τ c : ℂ} (L : GradedSpecialLag τ c) : L.vec.im = L.n * τ.im := by
  simp [GradedSpecialLag.vec]

lemma bez {τ c : ℂ} (L : GradedSpecialLag τ c) : ∃ a b : ℤ, a * L.m + b * L.n = 1 := by
  have h := Int.gcd_eq_gcd_ab L.m L.n
  rw [L.coprime] at h
  refine ⟨Int.gcdA L.m L.n, Int.gcdB L.m L.n, ?_⟩
  push_cast at h
  linear_combination -h

lemma vne {τ c : ℂ} (hτ : 0 < τ.im) (L : GradedSpecialLag τ c) : L.vec ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  rw [vim] at h1
  rw [vre] at h2
  simp at h1 h2
  have hn : L.n = 0 := by
    rcases h1 with h1 | h1
    · exact h1
    · linarith
  rw [hn] at h2
  simp at h2
  obtain ⟨a, b, hab⟩ := bez L
  rw [hn, h2] at hab
  simp at hab

lemma crv {τ c : ℂ} (L : GradedSpecialLag τ c) (a b : ℤ) :
    cr L.vec ((a:ℂ) + b * τ) = τ.im * ((L.m * b - L.n * a : ℤ) : ℝ) := by
  simp [cr, vre, vim]; ring

lemma crvv {τ c : ℂ} (L M : GradedSpecialLag τ c) :
    cr L.vec M.vec = τ.im * ((L.m * M.n - L.n * M.m : ℤ) : ℝ) :=
  crv L M.m M.n

lemma mem_iff {τ c : ℂ} (hτ : 0 < τ.im) (L : GradedSpecialLag τ c) (p : ℂ) :
    (QuotientAddGroup.mk p : ℂ ⧸ lattice τ) ∈ L.curveSet ↔
      ∃ k : ℤ, cr L.vec (p - L.base) = τ.im * k := by
  constructor
  · rintro ⟨s, hs⟩
    rw [QuotientAddGroup.eq] at hs
    obtain ⟨a, b, hab⟩ := hs
    refine ⟨L.m * b - L.n * a, ?_⟩
    have : p - L.base = (s:ℂ) * L.vec + ((a:ℂ) + b * τ) := by
      simp only [straightCurve] at hab
      unfold GradedSpecialLag.vec
      linear_combination hab
    rw [this, ← crv]
    simp [cr]; ring
  · rintro ⟨k, hk⟩
    obtain ⟨x, y, hxy⟩ := bez L
    set a : ℤ := -(k * y)
    set b : ℤ := k * x
    have hab : L.m * b - L.n * a = k := by
      simp only [a, b]; linear_combination k * hxy
    set w := p - L.base - ((a:ℂ) + b * τ) with hw
    have h0 : cr L.vec w = 0 := by
      have : cr L.vec w = cr L.vec (p - L.base) - cr L.vec ((a:ℂ) + b * τ) := by
        simp [hw, cr]; ring
      rw [this, hk, crv, hab]; ring
    have hv := vne hτ L
    have him : (w / L.vec).im = 0 := by
      have : (w / L.vec).im = cr L.vec w / normSq L.vec := by
        rw [Complex.div_im]; unfold cr; ring
      rw [this, h0, zero_div]
    have hre : (((w / L.vec).re : ℝ) : ℂ) = w / L.vec := Complex.ext (by simp) (by simp [him])
    refine ⟨(w / L.vec).re, ?_⟩
    rw [QuotientAddGroup.eq]
    refine ⟨a, b, ?_⟩
    have h2 : (((w / L.vec).re : ℝ) : ℂ) * L.vec = w := by rw [hre]; field_simp
    unfold straightCurve
    unfold GradedSpecialLag.vec at h2 hw ⊢
    linear_combination -h2 - hw

lemma par {τ c : ℂ} (L M : GradedSpecialLag τ c) (h : L.m * M.n - L.n * M.m = 0) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ M.vec = (e:ℂ) * L.vec := by
  obtain ⟨a, b, hab⟩ := bez L
  set e := a * M.m + b * M.n with he
  have h1 : M.m = e * L.m := by
    rw [he]; linear_combination (-M.m) * hab - b * h
  have h2 : M.n = e * L.n := by
    rw [he]; linear_combination (-M.n) * hab + a * h
  obtain ⟨x, y, hxy⟩ := bez M
  have h3 : e * (x * L.m + y * L.n) = 1 := by
    rw [h1, h2] at hxy; linear_combination hxy
  refine ⟨e, Int.eq_one_or_neg_one_of_mul_eq_one h3, ?_⟩
  unfold GradedSpecialLag.vec
  rw [h1, h2]; push_cast; ring

lemma polar {τ c : ℂ} (L : GradedSpecialLag τ c) :
    ∃ r : ℝ, 0 < r ∧ c * L.vec = r * Complex.exp ((Real.pi * L.phase : ℂ) * I) := by
  set w := Complex.exp (-(Real.pi * L.phase : ℂ) * I) * (c * L.vec) with hw
  refine ⟨w.re, L.calibrated_re, ?_⟩
  have h : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by
    rw [Complex.ofReal_im]; exact L.calibrated_im.symm)
  rw [h, hw, mul_right_comm, ← Complex.exp_add]
  simp

lemma ratio {τ c : ℂ} (hτ : 0 < τ.im) (hc : c ≠ 0) (L M : GradedSpecialLag τ c) :
    ∃ r : ℝ, 0 < r ∧ M.vec / L.vec =
      r * (Complex.cos ((Real.pi * (M.phase - L.phase) : ℝ)) +
        Complex.sin ((Real.pi * (M.phase - L.phase) : ℝ)) * I) := by
  obtain ⟨r, hr, h1⟩ := polar L
  obtain ⟨s, hs, h2⟩ := polar M
  refine ⟨s / r, div_pos hs hr, ?_⟩
  rw [← Complex.exp_mul_I]
  have : M.vec / L.vec = (c * M.vec) / (c * L.vec) := by
    rw [mul_div_mul_left _ _ hc]
  rw [this, h1, h2, mul_div_mul_comm, ← Complex.exp_sub]
  push_cast
  ring_nf

lemma spa_int {z1 z2 : ℂ} (r : ℝ) (hr : 0 < r) (θ : ℝ)
    (h : z2 / z1 = r * (Complex.cos θ + Complex.sin θ * I)) (hi : (z2/z1).im ≠ 0) :
    ∃ k : ℤ, shortPathAngle z1 z2 = θ / Real.pi + k := by
  have hp := Real.pi_pos
  have ha := Complex.arg_mul_cos_add_sin_mul_I_sub hr θ
  rw [← h] at ha
  set j := ⌊(Real.pi - θ) / (2 * Real.pi)⌋
  unfold shortPathAngle
  split_ifs with h1
  · refine ⟨2 * j, ?_⟩
    have : arg (z2/z1) = θ + 2 * Real.pi * j := by linarith
    rw [this]; push_cast; field_simp
  · have h2 : (z2/z1).im < 0 := lt_of_le_of_ne (not_lt.1 h1) hi
    refine ⟨2 * j + 1, ?_⟩
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h2]
    have : arg (z2/z1) = θ + 2 * Real.pi * j := by linarith
    rw [this]; push_cast; field_simp; ring

lemma spa_range {z1 z2 : ℂ} (hi : (z2/z1).im ≠ 0) :
    0 < shortPathAngle z1 z2 ∧ shortPathAngle z1 z2 < 1 := by
  have hp := Real.pi_pos
  have key : ∀ w : ℂ, 0 < w.im → 0 < arg w / Real.pi ∧ arg w / Real.pi < 1 := by
    intro w hw
    have h0 : 0 ≤ arg w := Complex.arg_nonneg_iff.2 hw.le
    have h1 : arg w ≠ 0 := by
      intro h; rw [Complex.arg_eq_zero_iff] at h; linarith [h.2]
    have h2 : arg w < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr hw.ne')
    exact ⟨div_pos (lt_of_le_of_ne h0 h1.symm) hp, (div_lt_one hp).2 h2⟩
  unfold shortPathAngle
  split_ifs with h1
  · exact key _ h1
  · have h2 : (z2/z1).im < 0 := lt_of_le_of_ne (not_lt.1 h1) hi
    exact key _ (by simpa using h2)

lemma spa_sum {z1 z2 : ℂ} (hi : (z2/z1).im ≠ 0) :
    shortPathAngle z1 z2 + shortPathAngle z2 z1 = 1 := by
  have hp := Real.pi_pos
  unfold shortPathAngle
  rw [← inv_div z2 z1]
  set z := z2 / z1 with hz
  have hz0 : z ≠ 0 := by intro h; rw [h] at hi; simp at hi
  have hn : 0 < normSq z := normSq_pos.2 hz0
  have hinv : (z⁻¹).im = -z.im / normSq z := Complex.inv_im z
  have harg : arg z⁻¹ = -arg z := by
    rw [Complex.arg_inv, if_neg]
    intro h; rw [Complex.arg_eq_pi_iff] at h; exact hi h.2
  rcases lt_or_gt_of_ne hi with h | h
  · have h' : 0 < (z⁻¹).im := by rw [hinv]; exact div_pos (by linarith) hn
    rw [if_neg (not_lt.2 h.le), if_pos h', harg,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg h]
    field_simp; ring
  · have h' : (z⁻¹).im < 0 := by rw [hinv]; exact div_neg_of_neg_of_pos (by linarith) hn
    rw [if_pos h, if_neg (not_lt.2 h'.le),
      Complex.arg_neg_eq_arg_add_pi_of_im_neg h', harg]
    field_simp; ring

lemma arg1 (y : ℝ) : arg (1 + y * I) = Real.arctan y := by
  rw [Complex.arg_of_re_nonneg (by simp), Real.arctan_eq_arcsin]
  congr 1
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

lemma spa_co (v : ℂ) (hv : v ≠ 0) (e : ℤ) (he : e = 1 ∨ e = -1) (x : ℝ) (hx : x ≠ 0) :
    shortPathAngle ((1 + I * x) * v) (e * v) =
      if 0 < x then 1 - Real.arctan x / Real.pi else -Real.arctan x / Real.pi := by
  have hp := Real.pi_pos
  have hn : (0:ℝ) < 1 + x^2 := by positivity
  set q : ℂ := 1 + ((-x : ℝ) : ℂ) * I with hq
  have hqim : q.im = -x := by simp [hq]
  have h1 : (1 + I * (x:ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hr : (e:ℂ) * v / ((1 + I * x) * v) = (e:ℂ) * (((1+x^2)⁻¹ : ℝ) * q) := by
    have h2 : ((1+x^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_div_mul_right _ _ hv, div_eq_mul_inv]
    congr 1
    apply inv_eq_of_mul_eq_one_right
    have : (1 + I * (x:ℂ)) * q = ((1+x^2 : ℝ) : ℂ) := by
      rw [hq]; push_cast; linear_combination (-(x:ℂ)^2) * I_sq
    rw [mul_left_comm, this, ← Complex.ofReal_mul, inv_mul_cancel₀ hn.ne', Complex.ofReal_one]
  have key : shortPathAngle ((1 + I * x) * v) (e * v) =
      if 0 < q.im then arg q / Real.pi else arg (-q) / Real.pi := by
    unfold shortPathAngle
    rw [hr]
    set s : ℝ := (1+x^2)⁻¹ with hs
    have hs0 : 0 < s := inv_pos.2 hn
    have a1 : arg ((s:ℂ) * q) = arg q := Complex.arg_real_mul q hs0
    have a2 : arg (-((s:ℂ) * q)) = arg (-q) := by
      rw [← mul_neg]; exact Complex.arg_real_mul _ hs0
    have i1 : ((s:ℂ) * q).im = s * (-x) := by rw [Complex.im_ofReal_mul, hqim]
    rcases he with rfl | rfl
    · simp only [Int.cast_one, one_mul, a1, a2, i1, hqim]
      have : (0 < s * -x) = (0 < -x) := propext (mul_pos_iff_of_pos_left hs0)
      simp only [this]
    · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg, a1, a2, neg_im, i1, hqim]
      rcases lt_or_gt_of_ne hx with h | h
      · have u : ¬ 0 < -(s * -x) := by nlinarith
        have w : 0 < -x := by linarith
        rw [if_neg u, if_pos w]
      · have u : 0 < -(s * -x) := by nlinarith
        have w : ¬ 0 < -x := by linarith
        rw [if_pos u, if_neg w]
  rw [key, hqim]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_pos (by linarith), if_neg (by linarith), hq, arg1, Real.arctan_neg]
  · rw [if_neg (by linarith), if_pos h,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg (by rw [hqim]; linarith), hq, arg1, Real.arctan_neg]
    field_simp; ring

lemma sqk (lam : ℝ) (hl : 0 < lam) (w : ℂ) :
    Real.sqrt (kahlerMetric lam w w) = Real.sqrt lam * ‖w‖ := by
  have : kahlerMetric lam w w = lam * normSq w := by
    simp [kahlerMetric, sympForm, normSq_apply]
  rw [this, Real.sqrt_mul hl.le, Complex.norm_def]

lemma cnt (N : ℕ) (hN : 0 < N) (β : ℝ) :
    Nonempty ({t : ℝ // 0 ≤ t ∧ t < 1 ∧ ∃ k : ℤ, (N:ℝ) * t - β = k} ≃ Fin N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have f0 := Int.fract_nonneg β
  have f1 := Int.fract_lt_one β
  let f : Fin N → {t : ℝ // 0 ≤ t ∧ t < 1 ∧ ∃ k : ℤ, (N:ℝ) * t - β = k} := fun j =>
    ⟨(Int.fract β + (j:ℕ)) / N, by
      refine ⟨by positivity, ?_, (j:ℕ) - ⌊β⌋, ?_⟩
      · rw [div_lt_one hN']
        have : ((j:ℕ):ℝ) + 1 ≤ N := by exact_mod_cast j.2
        linarith
      · rw [mul_div_cancel₀ _ hN'.ne', Int.fract]; push_cast; ring⟩
  refine ⟨(Equiv.ofBijective f ⟨?_, ?_⟩).symm⟩
  · intro i j h
    have := congrArg Subtype.val h
    simp only [f] at this
    rw [div_left_inj' hN'.ne', add_right_inj] at this
    exact Fin.ext (by exact_mod_cast this)
  · rintro ⟨t, t0, t1, k, hk⟩
    set j : ℤ := k + ⌊β⌋ with hj
    have e : (N:ℝ) * t = Int.fract β + j := by
      rw [hj, Int.fract]; push_cast; linarith
    have a : (-1:ℝ) < j := by nlinarith
    have b : (j:ℝ) < N := by nlinarith
    have a' : (-1:ℤ) < j := by exact_mod_cast a
    have b' : j < (N:ℤ) := by exact_mod_cast b
    refine ⟨⟨j.toNat, by omega⟩, Subtype.ext ?_⟩
    simp only [f]
    have : ((j.toNat : ℕ) : ℝ) = (j:ℝ) := by
      have : ((j.toNat : ℕ) : ℤ) = j := by omega
      exact_mod_cast this
    rw [this, ← e]; field_simp

section
variable {τ c : ℂ}

lemma eff_tr (L M : GradedSpecialLag τ c) (h : L.m * M.n - L.n * M.m ≠ 0) : effEps τ L M = 0 := by
  unfold effEps; exact if_neg (fun g => h g.1)

lemma deg_tr (L M : GradedSpecialLag τ c) (h : effEps τ L M = 0) (t) :
    intersectionDeg τ c L M t = seidelMaslovDeg L.vec M.vec L.phase M.phase := by
  unfold intersectionDeg
  generalize t.1 = s
  rw [h]
  simp [perturbedTangent, perturbedPhase]

lemma imne (hτ : 0 < τ.im) (L M : GradedSpecialLag τ c) (h : L.m * M.n - L.n * M.m ≠ 0) :
    (M.vec / L.vec).im ≠ 0 := by
  have : (M.vec / L.vec).im = cr L.vec M.vec / normSq L.vec := by
    rw [Complex.div_im]; unfold cr; ring
  rw [this, crvv]
  have : ((L.m * M.n - L.n * M.m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h
  exact div_ne_zero (mul_ne_zero hτ.ne' this) (normSq_pos.2 (vne hτ L)).ne'

lemma degval (hτ : 0 < τ.im) (hc : c ≠ 0) (L M : GradedSpecialLag τ c)
    (h : L.m * M.n - L.n * M.m ≠ 0) :
    (seidelMaslovDeg L.vec M.vec L.phase M.phase : ℝ) =
      L.phase + shortPathAngle L.vec M.vec - M.phase := by
  obtain ⟨r, hr, e⟩ := ratio hτ hc L M
  obtain ⟨k, hk⟩ := spa_int r hr _ e (imne hτ L M h)
  have : L.phase + shortPathAngle L.vec M.vec - M.phase = (k:ℝ) := by
    rw [hk]
    have := Real.pi_ne_zero
    field_simp; ring
  unfold seidelMaslovDeg
  rw [this, Int.floor_intCast]

lemma nonco (hτ : 0 < τ.im) (L M : GradedSpecialLag τ c) (h : L.m * M.n - L.n * M.m = 0)
    (hs : L.curveSet ≠ M.curveSet) : IsEmpty (IntersectionParam τ c L M) := by
  constructor
  rintro ⟨t, _, _, ht⟩
  have he : effEps τ L M = 0 := by unfold effEps; exact if_neg (fun g => hs g.2)
  rw [he, mem_iff hτ] at ht
  obtain ⟨k, hk⟩ := ht
  obtain ⟨e, he1, hv⟩ := par L M h
  have key : cr M.vec (L.base - M.base) = τ.im * k := by
    rw [← hk, hv]
    simp [cr, perturbedCurve]; ring
  apply hs
  ext p
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective p
  rw [mem_iff hτ, mem_iff hτ]
  have e2 : (e:ℝ) * e = 1 := by rcases he1 with rfl | rfl <;> norm_num
  have main : cr M.vec (p - M.base) = e * cr L.vec (p - L.base) + τ.im * k := by
    rw [← key, hv]; simp [cr]; ring
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨e * j + k, by rw [main, hj]; push_cast; ring⟩
  · rintro ⟨j, hj⟩
    refine ⟨e * (j - k), ?_⟩
    rw [main] at hj
    push_cast
    linear_combination (e:ℝ) * hj - cr L.vec (p - L.base) * e2

lemma eff_co (L M : GradedSpecialLag τ c) (h : L.m * M.n - L.n * M.m = 0)
    (hs : L.curveSet = M.curveSet) : effEps τ L M = pertScale τ L := by
  unfold effEps; exact if_pos ⟨h, hs⟩

lemma eps_pos (hτ : 0 < τ.im) (L : GradedSpecialLag τ c) : 0 < pertScale τ L := by
  have := norm_pos_iff.2 (vne hτ L)
  unfold pertScale; positivity

lemma co_t (hτ : 0 < τ.im) (L M : GradedSpecialLag τ c) (h : L.m * M.n - L.n * M.m = 0)
    (hs : L.curveSet = M.curveSet) (t : ℝ) (t0 : 0 ≤ t) (t1 : t < 1) :
    (QuotientAddGroup.mk (perturbedCurve τ (effEps τ L M) L t) : ℂ ⧸ lattice τ) ∈ M.curveSet ↔
      t = 0 ∨ t = 1/2 := by
  rw [eff_co L M h hs, ← hs, mem_iff hτ]
  have hn : ‖L.vec‖^2 = normSq L.vec := Complex.sq_norm _
  have hn0 := normSq_pos.2 (vne hτ L)
  have key : cr L.vec (perturbedCurve τ (pertScale τ L) L t - L.base) =
      τ.im * (Real.sin (2 * Real.pi * t) / 2) := by
    have : cr L.vec (perturbedCurve τ (pertScale τ L) L t - L.base) =
        pertScale τ L * Real.sin (2 * Real.pi * t) * normSq L.vec := by
      unfold perturbedCurve
      rw [add_sub_cancel_left]
      generalize Real.sin (2 * Real.pi * t) = s
      simp [cr, normSq_apply]; ring
    rw [this]
    unfold pertScale
    rw [hn]
    field_simp
  rw [key]
  constructor
  · rintro ⟨k, hk⟩
    have h1 := mul_left_cancel₀ hτ.ne' hk
    have a := Real.neg_one_le_sin (2 * Real.pi * t)
    have b := Real.sin_le_one (2 * Real.pi * t)
    have k1 : (-1:ℝ) < k := by linarith
    have k2 : (k:ℝ) < 1 := by linarith
    have k1' : (-1:ℤ) < k := by exact_mod_cast k1
    have k2' : k < 1 := by exact_mod_cast k2
    have k0 : k = 0 := by omega
    rw [k0, Int.cast_zero] at h1
    have h2 : Real.sin (2 * Real.pi * t) = 0 := by linarith
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h2
    have h3 : (n:ℝ) = 2 * t := by
      have := Real.pi_ne_zero
      apply mul_right_cancel₀ this
      linear_combination hn
    have n0 : (-1:ℝ) < n := by linarith
    have n2 : (n:ℝ) < 2 := by linarith
    have n0' : (-1:ℤ) < n := by exact_mod_cast n0
    have n2' : n < 2 := by exact_mod_cast n2
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · left; simp at h3; linarith
    · right; simp at h3; linarith
  · intro ht
    refine ⟨0, ?_⟩
    rcases ht with rfl | rfl
    · simp
    · have : 2 * Real.pi * (1/2) = Real.pi := by ring
      rw [this, Real.sin_pi]; simp

lemma co_phase (hτ : 0 < τ.im) (hc : c ≠ 0) (L M : GradedSpecialLag τ c)
    (h : L.m * M.n - L.n * M.m = 0) : ∃ N : ℤ, M.phase = L.phase + N := by
  obtain ⟨e, he, hv⟩ := par L M h
  obtain ⟨r, hr, q⟩ := ratio hτ hc L M
  rw [hv, mul_div_cancel_right₀ _ (vne hτ L)] at q
  have := congrArg Complex.im q
  rw [Complex.im_ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at this
  simp only [intCast_im, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] at this
  have hs : Real.sin (Real.pi * (M.phase - L.phase)) = 0 := by
    rcases mul_eq_zero.1 this.symm with h | h
    · linarith
    · exact h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
  refine ⟨n, ?_⟩
  have : (n:ℝ) = M.phase - L.phase := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    linear_combination hn
  linarith

lemma co_deg (hτ : 0 < τ.im) (L M : GradedSpecialLag τ c) (h : L.m * M.n - L.n * M.m = 0)
    (hs : L.curveSet = M.curveSet) (N : ℤ) (hN : M.phase = L.phase + N)
    (t : IntersectionParam τ c L M) :
    (t.1 = 0 → intersectionDeg τ c L M t = 1 - N) ∧
    (t.1 = 1/2 → intersectionDeg τ c L M t = -N) := by
  obtain ⟨e, he, hv⟩ := par L M h
  have hp := Real.pi_pos
  have hε := eps_pos hτ L
  have hx : 0 < 2 * Real.pi * pertScale τ L := by positivity
  have gen : ∀ x : ℝ, x ≠ 0 → 2 * Real.pi * pertScale τ L * Real.cos (2 * Real.pi * t.1) = x →
      intersectionDeg τ c L M t = if 0 < x then 1 - N else -N := by
    intro x x0 hxx
    unfold intersectionDeg seidelMaslovDeg perturbedTangent perturbedPhase
    generalize t.1 = u at hxx ⊢
    rw [eff_co L M h hs, hv]
    have a : (2 * Real.pi * pertScale τ L * Real.cos (2 * Real.pi * u) : ℂ) = (x:ℂ) := by
      rw [← hxx]; push_cast; ring
    rw [a, hxx, spa_co _ (vne hτ L) e he x x0, hN]
    split_ifs
    · have : L.phase + Real.arctan x / Real.pi + (1 - Real.arctan x / Real.pi) - (L.phase + N)
        = ((1 - N : ℤ) : ℝ) := by push_cast; ring
      rw [this, Int.floor_intCast]
    · have : L.phase + Real.arctan x / Real.pi + (-Real.arctan x / Real.pi) - (L.phase + N)
        = ((-N : ℤ) : ℝ) := by push_cast; ring
      rw [this, Int.floor_intCast]
  constructor
  · intro ht
    rw [gen _ hx.ne' (by rw [ht]; simp), if_pos hx]
  · intro ht
    have : 2 * Real.pi * (1/2) = Real.pi := by ring
    rw [gen (-(2 * Real.pi * pertScale τ L)) (by linarith) (by rw [ht, this, Real.cos_pi]; ring),
      if_neg (by linarith)]

lemma one_dim (L M : GradedSpecialLag τ c) (d : ℤ) (a : IntersectionParam τ c L M)
    (ha : intersectionDeg τ c L M a = d)
    (u : ∀ b : IntersectionParam τ c L M, intersectionDeg τ c L M b = d → b = a) :
    Module.finrank ℂ (FloerHom τ c d L M) = 1 := by
  haveI : Unique {t : IntersectionParam τ c L M // intersectionDeg τ c L M t = d} :=
    ⟨⟨⟨a, ha⟩⟩, fun b => Subtype.ext (u b.1 b.2)⟩
  rw [Module.finrank_finsupp_self, Fintype.card_unique]

end
end OMA_H_S

open OMA.S_mo_452966 OMA_H_S Complex in
theorem OMA.solution : type_of% @OMA.S_mo_452966.main := by
  intro τ c lam hτ hc hl
  have len : ∀ (L : GradedSpecialLag τ c),
      curveLength lam (straightCurve τ L.base L.m L.n) = Real.sqrt lam * ‖L.vec‖ := by
    intro L
    have d : ∀ t : ℝ, deriv (straightCurve τ L.base L.m L.n) t = L.vec := by
      intro t
      have : HasDerivAt (straightCurve τ L.base L.m L.n) (1 * L.vec) t :=
        ((hasDerivAt_id t).ofReal_comp.mul_const _).const_add _
      rw [one_mul] at this
      exact this.deriv
    unfold curveLength
    simp only [d, sqk lam hl]
    simp
  refine ⟨⟨?_, ?_, ?_, len, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro u v; simp [sympForm]; ring
  · intro v; simp [sympForm]; right; ring
  · intro v hv
    have : kahlerMetric lam v v = lam * normSq v := by
      simp [kahlerMetric, sympForm, normSq_apply]
    rw [this]; exact mul_pos hl (normSq_pos.2 hv)
  · intro L γ hγ hv
    rw [len L]
    unfold curveLength
    simp only [sqk lam hl]
    rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hcd := hγ.continuous_deriv le_rfl
    have : ∫ t in (0:ℝ)..1, deriv γ t = L.vec := by
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun t _ => (hγ.differentiable one_ne_zero) t) (hcd.intervalIntegrable _ _), hv]
    rw [← this]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  · intro L₁ L₂
    set ε := effEps τ L₁ L₂
    refine ⟨?_, ?_, ?_⟩
    · have : ∀ t : ℝ, sympForm lam L₁.vec (perturbedCurve τ ε L₁ t - straightCurve τ L₁.base L₁.m L₁.n t)
          = (lam * ε * normSq L₁.vec) * Real.sin (2 * Real.pi * t) := by
        intro t
        have : perturbedCurve τ ε L₁ t - straightCurve τ L₁.base L₁.m L₁.n t
            = I * ((ε * Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * L₁.vec := by
          unfold perturbedCurve straightCurve GradedSpecialLag.vec; push_cast; ring
        rw [this]
        generalize Real.sin (2 * Real.pi * t) = s
        simp [sympForm, normSq_apply]; ring
      simp only [this]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ (by positivity)]
      simp [Real.cos_two_pi]
    · intro t
      have h1 : HasDerivAt (fun t : ℝ => ε * Real.sin (2 * Real.pi * t))
          (ε * (Real.cos (2 * Real.pi * t) * (2 * Real.pi * 1))) t :=
        (((hasDerivAt_id t).const_mul (2 * Real.pi)).sin).const_mul ε
      have h2 := ((((hasDerivAt_id t).ofReal_comp).add (h1.ofReal_comp.const_mul I)).mul_const
        L₁.vec).const_add L₁.base
      have e1 : perturbedCurve τ ε L₁ = fun t : ℝ => L₁.base +
          (((id t : ℝ) : ℂ) + I * ((ε * Real.sin (2 * Real.pi * t) : ℝ) : ℂ)) * L₁.vec := by
        funext s; unfold perturbedCurve; simp only [id]; push_cast; ring
      rw [e1]
      refine h2.congr_deriv ?_
      unfold perturbedTangent; push_cast; ring
    · intro t
      set x := 2 * Real.pi * ε * Real.cos (2 * Real.pi * t) with hx
      have hs : 0 < Real.sqrt (1 + x^2) := Real.sqrt_pos.2 (by positivity)
      have rot : Complex.exp (-(Real.arctan x : ℂ) * I) * (1 + I * x) = (Real.sqrt (1 + x^2) : ℂ) := by
        have : (1 + I * (x:ℂ)) = (Real.sqrt (1 + x^2) : ℂ) * Complex.exp ((Real.arctan x : ℂ) * I) := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_arctan, Real.sin_arctan]
          have : (Real.sqrt (1 + x^2) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
          push_cast; field_simp
        rw [this, mul_left_comm, ← Complex.exp_add]
        simp
      have tot : Complex.exp (-(Real.pi * perturbedPhase ε L₁ t : ℂ) * I) *
          (c * perturbedTangent τ ε L₁ t) = (Real.sqrt (1 + x^2) : ℂ) *
          (Complex.exp (-(Real.pi * L₁.phase : ℂ) * I) * (c * L₁.vec)) := by
        have a : -(Real.pi * perturbedPhase ε L₁ t : ℂ) * I =
            -(Real.pi * L₁.phase : ℂ) * I + -(Real.arctan x : ℂ) * I := by
          unfold perturbedPhase
          rw [← hx]
          have : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          push_cast; field_simp; ring
        have b : perturbedTangent τ ε L₁ t = (1 + I * x) * L₁.vec := by
          unfold perturbedTangent; rw [hx]; push_cast; ring
        rw [a, b, Complex.exp_add, ← rot]; ring
      rw [tot, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      exact ⟨mul_pos hs L₁.calibrated_re, by
        have := L₁.calibrated_im
        unfold GradedSpecialLag.vec
        rw [this, mul_zero]⟩
  · intro L₁ L₂ hφ
    have : IsEmpty {t : IntersectionParam τ c L₁ L₂ // intersectionDeg τ c L₁ L₂ t = 0} := by
      constructor
      rintro ⟨t, ht⟩
      by_cases h : L₁.m * L₂.n - L₁.n * L₂.m = 0
      · by_cases hs : L₁.curveSet = L₂.curveSet
        · obtain ⟨N, hN⟩ := co_phase hτ hc L₁ L₂ h
          have : (N:ℝ) < 0 := by linarith
          have N0 : N < 0 := by exact_mod_cast this
          have d := co_deg hτ L₁ L₂ h hs N hN t
          rcases (co_t hτ L₁ L₂ h hs t.1 t.2.1 t.2.2.1).1 t.2.2.2 with q | q
          · rw [d.1 q] at ht; omega
          · rw [d.2 q] at ht; omega
        · exact (nonco hτ L₁ L₂ h hs).false t
      · rw [deg_tr L₁ L₂ (eff_tr _ _ h)] at ht
        have v := degval hτ hc L₁ L₂ h
        rw [ht, Int.cast_zero] at v
        have := (spa_range (imne hτ L₁ L₂ h)).1
        linarith
    unfold FloerHom
    infer_instance
  · intro L₁ L₂ h
    have hD : ((L₁.m * L₂.n - L₁.n * L₂.m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h
    have hE : cr L₁.vec L₂.vec ≠ 0 := by rw [crvv]; exact mul_ne_zero hτ.ne' hD
    have cnt' : Nonempty (IntersectionParam τ c L₁ L₂ ≃
        Fin (Int.natAbs (L₁.m * L₂.n - L₁.n * L₂.m))) := by
      set D := L₁.m * L₂.n - L₁.n * L₂.m with hDdef
      set α := cr L₂.vec (L₁.base - L₂.base) / τ.im with hα
      have mem : ∀ t : ℝ, (QuotientAddGroup.mk (perturbedCurve τ (effEps τ L₁ L₂) L₁ t) ∈ L₂.curveSet)
          ↔ ∃ k : ℤ, α - D * t = k := by
        intro t
        rw [eff_tr _ _ h, mem_iff hτ]
        have : cr L₂.vec (perturbedCurve τ 0 L₁ t - L₂.base) = τ.im * (α - D * t) := by
          have a : cr L₂.vec (perturbedCurve τ 0 L₁ t - L₂.base)
              = cr L₂.vec (L₁.base - L₂.base) - t * cr L₁.vec L₂.vec := by
            simp [cr, perturbedCurve]; ring
          rw [a, crvv, ← hDdef, hα]; field_simp
        rw [this]
        exact exists_congr fun k => ⟨fun q => mul_left_cancel₀ hτ.ne' q, fun q => by rw [q]⟩
      have N0 : 0 < D.natAbs := Int.natAbs_pos.2 h
      obtain ⟨s, hs, hsD⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (D.natAbs : ℤ) = s * D := by
        rcases le_total 0 D with q | q
        · exact ⟨1, Or.inl rfl, by omega⟩
        · exact ⟨-1, Or.inr rfl, by omega⟩
      have hsD' : (D.natAbs : ℝ) = s * D := by
        rw [← Int.cast_natCast (R := ℝ) D.natAbs, hsD, Int.cast_mul]
      obtain ⟨e⟩ := cnt D.natAbs N0 (s * α)
      refine ⟨(Equiv.subtypeEquivRight fun t => ?_).trans e⟩
      refine and_congr_right' (and_congr_right' ?_)
      rw [mem, hsD']
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨-(s * k), by push_cast; rw [← hk]; ring⟩
      · rintro ⟨k, hk⟩
        refine ⟨-(s * k), ?_⟩
        have s2 : (s:ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
        push_cast
        linear_combination (-(s:ℝ)) * hk + (D * t - α) * s2
    have v := degval hτ hc L₁ L₂ h
    have rg := spa_range (imne hτ L₁ L₂ h)
    have dim : ∀ d : ℤ, seidelMaslovDeg L₁.vec L₂.vec L₁.phase L₂.phase = d →
        Module.finrank ℂ (FloerHom τ c d L₁ L₂) = Int.natAbs (L₁.m * L₂.n - L₁.n * L₂.m) := by
      intro d hd
      obtain ⟨e⟩ := cnt'
      have e' := (Equiv.subtypeUnivEquiv (p := fun t => intersectionDeg τ c L₁ L₂ t = d)
        (fun t => by rw [deg_tr L₁ L₂ (eff_tr _ _ h), hd])).trans e
      haveI := Fintype.ofEquiv _ e'.symm
      rw [Module.finrank_finsupp_self, Fintype.card_congr e', Fintype.card_fin]
    refine ⟨?_, cnt', v, ?_, ?_, ?_⟩
    · have dec : ∀ w : ℂ, ((cr L₁.vec L₂.vec : ℝ) : ℂ) * w =
          (cr w L₂.vec : ℝ) * L₁.vec + (cr L₁.vec w : ℝ) * L₂.vec := by
        intro w
        apply Complex.ext <;> simp [cr] <;> ring
      set w := L₂.base - L₁.base with hw
      set a := cr w L₂.vec / cr L₁.vec L₂.vec with ha
      set b := cr L₁.vec w / cr L₁.vec L₂.vec with hb
      have hE' : ((cr L₁.vec L₂.vec : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hE
      have wd : w = (a:ℂ) * L₁.vec + (b:ℂ) * L₂.vec := by
        apply mul_left_cancel₀ hE'
        rw [dec w, ha, hb]; push_cast; field_simp
      have P : straightCurve τ L₁.base L₁.m L₁.n a = straightCurve τ L₂.base L₂.m L₂.n (-b) := by
        unfold straightCurve
        unfold GradedSpecialLag.vec at wd
        push_cast
        linear_combination -wd + hw
      refine ⟨straightCurve τ L₁.base L₁.m L₁.n a, ⟨⟨a, rfl⟩, ⟨-b, P⟩⟩, ?_⟩
      rintro z ⟨⟨t1, h1⟩, ⟨t2, h2⟩⟩
      have q : ((t1 - a : ℝ) : ℂ) * L₁.vec = ((t2 + b : ℝ) : ℂ) * L₂.vec := by
        have x := h1.symm.trans h2
        unfold straightCurve at x P
        unfold GradedSpecialLag.vec
        push_cast at x P ⊢
        linear_combination x - P
      have q' : (t2 + b) * cr L₁.vec L₂.vec = 0 := by
        have r := congrArg (cr L₁.vec) q
        have l : cr L₁.vec (((t1 - a : ℝ) : ℂ) * L₁.vec) = 0 := by
          generalize t1 - a = s; simp [cr]; ring
        have m : cr L₁.vec (((t2 + b : ℝ) : ℂ) * L₂.vec) = (t2 + b) * cr L₁.vec L₂.vec := by
          generalize t2 + b = s; simp [cr]; ring
        rw [l, m] at r; exact r.symm
      have t2b : t2 = -b := by
        rcases mul_eq_zero.1 q' with z | z
        · linarith
        · exact absurd z hE
      rw [h2, t2b, P]
    · have h' : L₂.m * L₁.n - L₂.n * L₁.m ≠ 0 := by
        intro q; apply h; linear_combination -q
      have v' := degval hτ hc L₂ L₁ h'
      have s := spa_sum (imne hτ L₁ L₂ h)
      have : (seidelMaslovDeg L₁.vec L₂.vec L₁.phase L₂.phase : ℝ) +
          (seidelMaslovDeg L₂.vec L₁.vec L₂.phase L₁.phase : ℝ) = 1 := by
        rw [v, v']; linarith
      exact_mod_cast this
    · intro p1 p2
      apply dim
      have a : (-1:ℝ) < seidelMaslovDeg L₁.vec L₂.vec L₁.phase L₂.phase := by
        rw [v]; linarith [rg.1]
      have b : (seidelMaslovDeg L₁.vec L₂.vec L₁.phase L₂.phase : ℝ) < 1 := by
        rw [v]; linarith [rg.2]
      have a' : (-1:ℤ) < seidelMaslovDeg L₁.vec L₂.vec L₁.phase L₂.phase := by exact_mod_cast a
      have b' : seidelMaslovDeg L₁.vec L₂.vec L₁.phase L₂.phase < 1 := by exact_mod_cast b
      omega
    · intro p1 p2
      apply dim
      have a : (0:ℝ) < seidelMaslovDeg L₁.vec L₂.vec L₁.phase L₂.phase := by
        rw [v]; linarith [rg.1]
      have b : (seidelMaslovDeg L₁.vec L₂.vec L₁.phase L₂.phase : ℝ) < 2 := by
        rw [v]; linarith [rg.2]
      have a' : (0:ℤ) < seidelMaslovDeg L₁.vec L₂.vec L₁.phase L₂.phase := by exact_mod_cast a
      have b' : seidelMaslovDeg L₁.vec L₂.vec L₁.phase L₂.phase < 2 := by exact_mod_cast b
      omega
  · intro L
    have h : L.m * L.n - L.n * L.m = 0 := by ring
    have N : L.phase = L.phase + ((0:ℤ):ℝ) := by simp
    have q := co_t hτ L L h rfl
    have d := co_deg hτ L L h rfl 0 N
    have m0 := (q 0 le_rfl one_pos).2 (Or.inl rfl)
    have m1 := (q (1/2) (by norm_num) (by norm_num)).2 (Or.inr rfl)
    let a0 : IntersectionParam τ c L L := ⟨0, le_rfl, one_pos, m0⟩
    let a1 : IntersectionParam τ c L L := ⟨1/2, by norm_num, by norm_num, m1⟩
    have all : ∀ b : IntersectionParam τ c L L,
        (b = a0 ∧ intersectionDeg τ c L L b = 1) ∨ (b = a1 ∧ intersectionDeg τ c L L b = 0) := by
      intro b
      rcases (q b.1 b.2.1 b.2.2.1).1 b.2.2.2 with z | z
      · exact Or.inl ⟨Subtype.ext z, by rw [(d b).1 z]; norm_num⟩
      · exact Or.inr ⟨Subtype.ext z, by rw [(d b).2 z]; norm_num⟩
    refine ⟨one_dim L L 0 a1 (by rw [(d a1).2 rfl]; norm_num) ?_,
      one_dim L L 1 a0 (by rw [(d a0).1 rfl]; norm_num) ?_, ?_⟩
    · intro b hb
      rcases all b with ⟨_, z⟩ | ⟨z, _⟩
      · omega
      · exact z
    · intro b hb
      rcases all b with ⟨z, _⟩ | ⟨_, z⟩
      · exact z
      · omega
    · intro k k0 k1
      have : IsEmpty {t : IntersectionParam τ c L L // intersectionDeg τ c L L t = k} := by
        constructor
        rintro ⟨b, hb⟩
        rcases all b with ⟨_, z⟩ | ⟨_, z⟩ <;> omega
      unfold FloerHom
      infer_instance
