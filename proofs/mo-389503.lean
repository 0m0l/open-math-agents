import OMAStatements.S_mo_389503
import Mathlib

/-!
Disproof of `OMA.S_mo_389503.main`.

The counterexample is a curve of von Koch type. Let `p = 1/2 + i/4` and let `γ : ℝ → ℂ` be the
continuous solution of `γ t = p * conj (γ (2 t))` for `t ≤ 1/2` and
`γ t = p + (1 - p) * conj (γ (2 t - 1))` for `t ≥ 1/2`, with `γ 0 = 0`, `γ 1 = 1` and values in
the triangle `R` with corners `0`, `1`, `p` (a fixed point of a contraction on a closed set of
bounded continuous functions). Both maps scale distances by `‖p‖ = √5 / 4 > 1/2`, and the two
half curves lie in two triangles that meet only at `p` under a positive angle. This gives
`‖γ t - γ s‖ ≥ ‖p‖ ^ (k + 1) / 8` whenever `t - s ≥ 2 ^ (-k)` in `[0, 1]`. So `γ` is injective
on `[0, 1]`, and on the connected set `A = γ '' [0, 1]` the inverse parameter `f (γ t) = t`
satisfies `|f z - f a| ≤ 32 * (10 / 11) ^ k * ‖z - a‖` once `‖z - a‖ < ‖p‖ ^ (k + 1) / 8`.
Hence `f` has derivative `0` relative to `A` at every point, but `f 0 = 0` and `f 1 = 1`.
-/

namespace OMA.P389503

open Filter Topology Set
open scoped ComplexConjugate BoundedContinuousFunction NNReal

noncomputable section

/-- The apex of the triangle. -/
def p : ℂ := ⟨1 / 2, 1 / 4⟩

theorem p_re : p.re = 1 / 2 := rfl
theorem p_im : p.im = 1 / 4 := rfl

theorem norm_p_sq : ‖p‖ ^ 2 = 5 / 16 := by
  rw [Complex.sq_norm, Complex.normSq_apply, p_re, p_im]; norm_num

theorem hp_lo : 11 / 20 ≤ ‖p‖ := by
  nlinarith [norm_p_sq, norm_nonneg p]

theorem hp_lt_one : ‖p‖ < 1 := by
  nlinarith [norm_p_sq, norm_nonneg p]

theorem hp_pos : 0 < ‖p‖ := lt_of_lt_of_le (by norm_num) hp_lo

theorem norm_one_sub_p : ‖1 - p‖ = ‖p‖ := by
  have h : 1 - p = conj p := by
    apply Complex.ext
    · simp [p_re]; norm_num
    · simp [p_im]
  rw [h, Complex.norm_conj]

/-- The closed triangle with corners `0`, `1` and `p`. -/
def R : Set ℂ := {w | 0 ≤ w.im ∧ w.im ≤ w.re / 2 ∧ w.im ≤ (1 - w.re) / 2}

theorem mem_R {w : ℂ} : w ∈ R ↔ 0 ≤ w.im ∧ w.im ≤ w.re / 2 ∧ w.im ≤ (1 - w.re) / 2 := Iff.rfl

/-- The two similarities. -/
def ψ0 (w : ℂ) : ℂ := p * conj w
def ψ1 (w : ℂ) : ℂ := p + (1 - p) * conj w

theorem ψ0_re (w : ℂ) : (ψ0 w).re = w.re / 2 + w.im / 4 := by
  simp [ψ0, p_re, p_im]; ring
theorem ψ0_im (w : ℂ) : (ψ0 w).im = w.re / 4 - w.im / 2 := by
  simp [ψ0, p_re, p_im]; ring
theorem ψ1_re (w : ℂ) : (ψ1 w).re = 1 / 2 + w.re / 2 - w.im / 4 := by
  simp [ψ1, p_re, p_im]; ring
theorem ψ1_im (w : ℂ) : (ψ1 w).im = 1 / 4 - w.re / 4 - w.im / 2 := by
  simp [ψ1, p_re, p_im]; ring

theorem ψ0_sub (z w : ℂ) : ‖ψ0 z - ψ0 w‖ = ‖p‖ * ‖z - w‖ := by
  have h : ψ0 z - ψ0 w = p * conj (z - w) := by simp [ψ0, mul_sub]
  rw [h, norm_mul, Complex.norm_conj]

theorem ψ1_sub (z w : ℂ) : ‖ψ1 z - ψ1 w‖ = ‖p‖ * ‖z - w‖ := by
  have h : ψ1 z - ψ1 w = (1 - p) * conj (z - w) := by simp [ψ1, mul_sub]
  rw [h, norm_mul, Complex.norm_conj, norm_one_sub_p]

theorem ψ0_norm (w : ℂ) : ‖ψ0 w‖ = ‖p‖ * ‖w‖ := by
  rw [ψ0, norm_mul, Complex.norm_conj]

theorem one_sub_ψ1 (w : ℂ) : ‖1 - ψ1 w‖ = ‖p‖ * ‖1 - w‖ := by
  have h : 1 - ψ1 w = (1 - p) * conj (1 - w) := by
    simp [ψ1, map_sub]; ring
  rw [h, norm_mul, Complex.norm_conj, norm_one_sub_p]

theorem ψ0_mem {w : ℂ} (hw : w ∈ R) : ψ0 w ∈ R := by
  obtain ⟨a, b, c⟩ := mem_R.1 hw
  refine mem_R.2 ⟨?_, ?_, ?_⟩
  · rw [ψ0_im]; linarith
  · rw [ψ0_im, ψ0_re]; linarith
  · rw [ψ0_im, ψ0_re]; linarith

theorem ψ1_mem {w : ℂ} (hw : w ∈ R) : ψ1 w ∈ R := by
  obtain ⟨a, b, c⟩ := mem_R.1 hw
  refine mem_R.2 ⟨?_, ?_, ?_⟩
  · rw [ψ1_im]; linarith
  · rw [ψ1_im, ψ1_re]; linarith
  · rw [ψ1_im, ψ1_re]; linarith

theorem norm_le_two_of_mem {w : ℂ} (hw : w ∈ R) : ‖w‖ ≤ 2 := by
  obtain ⟨a, b, c⟩ := mem_R.1 hw
  have hn := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg (by linarith : 0 ≤ w.re), abs_of_nonneg a] at hn
  linarith

/-! ### The curve as a fixed point -/

/-- The functional equation. -/
structure Good (G : ℝ → ℂ) : Prop where
  zero : G 0 = 0
  one : G 1 = 1
  mem : ∀ t, G t ∈ R
  lo : ∀ t, t ≤ 1 / 2 → G t = ψ0 (G (2 * t))
  hi : ∀ t, 1 / 2 ≤ t → G t = ψ1 (G (2 * t - 1))

/-- The operator whose fixed point is the curve. -/
def Tfun (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then ψ0 (g (2 * t)) else ψ1 (g (2 * t - 1))

theorem Tfun_lo (g : ℝ → ℂ) {t : ℝ} (ht : t ≤ 1 / 2) : Tfun g t = ψ0 (g (2 * t)) := if_pos ht

theorem Tfun_hi {g : ℝ → ℂ} (h0 : g 0 = 0) (h1 : g 1 = 1) {t : ℝ} (ht : 1 / 2 ≤ t) :
    Tfun g t = ψ1 (g (2 * t - 1)) := by
  rcases ht.lt_or_eq with h | h
  · exact if_neg (not_le.2 h)
  · subst h
    have a : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [Tfun_lo g le_rfl, a, sub_self, h0, h1]
    simp [ψ0, ψ1]

theorem Tfun_zero {g : ℝ → ℂ} (h0 : g 0 = 0) : Tfun g 0 = 0 := by
  rw [Tfun_lo g (by norm_num), mul_zero, h0]
  simp [ψ0]

theorem Tfun_one {g : ℝ → ℂ} (h0 : g 0 = 0) (h1 : g 1 = 1) : Tfun g 1 = 1 := by
  have a : (2 : ℝ) * 1 - 1 = 1 := by norm_num
  rw [Tfun_hi h0 h1 (by norm_num), a, h1]
  simp [ψ1]

theorem Tfun_mem {g : ℝ → ℂ} (h : ∀ t, g t ∈ R) (t : ℝ) : Tfun g t ∈ R := by
  unfold Tfun
  split_ifs
  · exact ψ0_mem (h _)
  · exact ψ1_mem (h _)

theorem continuous_ψ0 : Continuous ψ0 :=
  continuous_const.mul Complex.continuous_conj

theorem continuous_ψ1 : Continuous ψ1 :=
  continuous_const.add (continuous_const.mul Complex.continuous_conj)

theorem continuous_Tfun {g : ℝ → ℂ} (hg : Continuous g) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    Continuous (Tfun g) := by
  have key : Continuous fun t : ℝ =>
      if t ≤ 1 / 2 then ψ0 (g (2 * t)) else ψ1 (g (2 * t - 1)) := by
    refine Continuous.if_le (continuous_ψ0.comp (hg.comp (continuous_const.mul continuous_id)))
      (continuous_ψ1.comp (hg.comp ((continuous_const.mul continuous_id).sub continuous_const)))
      continuous_id continuous_const ?_
    intro t ht
    have ht' : t = 1 / 2 := ht
    have e := Tfun_hi h0 h1 (le_of_eq ht'.symm)
    rw [Tfun_lo g (le_of_eq ht')] at e
    exact e
  exact key

/-- The closed set of admissible bounded continuous functions. -/
def X : Set (ℝ →ᵇ ℂ) := {g | g 0 = 0 ∧ g 1 = 1 ∧ ∀ t, g t ∈ R}

theorem mem_X {g : ℝ →ᵇ ℂ} : g ∈ X ↔ g 0 = 0 ∧ g 1 = 1 ∧ ∀ t, g t ∈ R := Iff.rfl

theorem isClosed_R : IsClosed R := by
  have h : R = {w : ℂ | 0 ≤ w.im} ∩ ({w : ℂ | w.im ≤ w.re / 2} ∩
      {w : ℂ | w.im ≤ (1 - w.re) / 2}) := rfl
  rw [h]
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le Complex.continuous_im (Complex.continuous_re.div_const 2)).inter
      (isClosed_le Complex.continuous_im
        ((continuous_const.sub Complex.continuous_re).div_const 2)))

theorem isClosed_X : IsClosed X := by
  have e : ∀ t : ℝ, Continuous fun g : ℝ →ᵇ ℂ => g t := fun t =>
    (continuous_apply t).comp BoundedContinuousFunction.continuous_coe
  have h : X = {g : ℝ →ᵇ ℂ | g 0 = 0} ∩ ({g : ℝ →ᵇ ℂ | g 1 = 1} ∩
      ⋂ t : ℝ, {g : ℝ →ᵇ ℂ | g t ∈ R}) := by
    ext g
    simp only [mem_inter_iff, mem_setOf_eq, mem_iInter]
    exact mem_X
  rw [h]
  exact (isClosed_eq (e 0) continuous_const).inter
    ((isClosed_eq (e 1) continuous_const).inter
      (isClosed_iInter fun t => isClosed_R.preimage (e t)))

/-- The clamp `t ↦ max 0 (min 1 t)`, a first admissible function. -/
def g0 : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => ((max 0 (min 1 t) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id)))
    1 (fun t => by
      have a : (0 : ℝ) ≤ max 0 (min 1 t) := le_max_left _ _
      have b : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg a]; exact b)

theorem g0_apply (t : ℝ) : g0 t = ((max 0 (min 1 t) : ℝ) : ℂ) := rfl

theorem g0_mem : g0 ∈ X := by
  refine mem_X.2 ⟨?_, ?_, fun t => ?_⟩
  · rw [g0_apply]; norm_num
  · rw [g0_apply]; norm_num
  · have a : (0 : ℝ) ≤ max 0 (min 1 t) := le_max_left _ _
    have b : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [g0_apply, mem_R, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨le_rfl, by linarith, by linarith⟩

/-- The operator on the admissible set. -/
def T (g : X) : X :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (Tfun g.1)
      (continuous_Tfun g.1.continuous (mem_X.1 g.2).1 (mem_X.1 g.2).2.1) 2
      (fun t => norm_le_two_of_mem (Tfun_mem (mem_X.1 g.2).2.2 t)),
    mem_X.2 ⟨Tfun_zero (mem_X.1 g.2).1, Tfun_one (mem_X.1 g.2).1 (mem_X.1 g.2).2.1,
      Tfun_mem (mem_X.1 g.2).2.2⟩⟩

theorem T_apply (g : X) (t : ℝ) : (T g).1 t = Tfun g.1 t := rfl

theorem T_dist (g h : X) : dist (T g) (T h) ≤ ‖p‖ * dist g h := by
  rw [Subtype.dist_eq, Subtype.dist_eq]
  refine (BoundedContinuousFunction.dist_le (mul_nonneg (norm_nonneg _) dist_nonneg)).2
    fun t => ?_
  rw [T_apply, T_apply]
  unfold Tfun
  split_ifs
  · rw [dist_eq_norm, ψ0_sub, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist _)
      (norm_nonneg _)
  · rw [dist_eq_norm, ψ1_sub, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist _)
      (norm_nonneg _)

theorem T_contr : ContractingWith ‖p‖₊ T := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun g h => ?_⟩
  · rw [← NNReal.coe_lt_coe]; simpa using hp_lt_one
  · simpa using T_dist g h

theorem exists_good : ∃ G : ℝ → ℂ, Continuous G ∧ Good G := by
  haveI : CompleteSpace X := IsClosed.completeSpace_coe (hs := isClosed_X)
  haveI : Nonempty X := ⟨⟨g0, g0_mem⟩⟩
  obtain ⟨γ, hfix⟩ : ∃ γ : X, T γ = γ := ⟨_, T_contr.fixedPoint_isFixedPt⟩
  have hpt : ∀ t, γ.1 t = Tfun γ.1 t := fun t => by
    have h := congrArg (fun g : X => g.1 t) hfix
    exact h.symm
  obtain ⟨h0, h1, hm⟩ := mem_X.1 γ.2
  refine ⟨γ.1, γ.1.continuous, ⟨h0, h1, hm, ?_, ?_⟩⟩
  · intro t ht
    exact (hpt t).trans (Tfun_lo _ ht)
  · intro t ht
    exact (hpt t).trans (Tfun_hi h0 h1 ht)

/-! ### Separation estimates -/

section estimates

variable {G : ℝ → ℂ}

theorem half_le_re (hG : Good G) {t : ℝ} (ht : 1 / 2 ≤ t) : 1 / 2 ≤ (G t).re := by
  obtain ⟨a, b, c⟩ := mem_R.1 (hG.mem (2 * t - 1))
  rw [hG.hi t ht, ψ1_re]; linarith

theorem re_le_half (hG : Good G) {t : ℝ} (ht : t ≤ 1 / 2) : (G t).re ≤ 1 / 2 := by
  obtain ⟨a, b, c⟩ := mem_R.1 (hG.mem (2 * t))
  rw [hG.lo t ht, ψ0_re]; linarith

theorem sep_hi (hG : Good G) {t : ℝ} (ht : 1 / 2 ≤ t) :
    ‖G (2 * t - 1)‖ / 4 ≤ (G t).re - 1 / 2 := by
  obtain ⟨a, b, c⟩ := mem_R.1 (hG.mem (2 * t - 1))
  have hn := Complex.norm_le_abs_re_add_abs_im (G (2 * t - 1))
  rw [abs_of_nonneg (by linarith : 0 ≤ (G (2 * t - 1)).re), abs_of_nonneg a] at hn
  rw [hG.hi t ht, ψ1_re]; linarith

theorem sep_lo (hG : Good G) {t : ℝ} (ht : t ≤ 1 / 2) :
    ‖1 - G (2 * t)‖ / 4 ≤ 1 / 2 - (G t).re := by
  obtain ⟨a, b, c⟩ := mem_R.1 (hG.mem (2 * t))
  have hn := Complex.norm_le_abs_re_add_abs_im (1 - G (2 * t))
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
    abs_neg] at hn
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 - (G (2 * t)).re), abs_of_nonneg a] at hn
  rw [hG.lo t ht, ψ0_re]; linarith

theorem pow_p_le_one (k : ℕ) : ‖p‖ ^ k ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) hp_lt_one.le

theorem lower0 (hG : Good G) :
    ∀ (k : ℕ) (t : ℝ), t ≤ 1 → (1 / 2 : ℝ) ^ k ≤ t → ‖p‖ ^ k / 2 ≤ ‖G t‖ := by
  have big : ∀ (k : ℕ) (t : ℝ), 1 / 2 ≤ t → ‖p‖ ^ k / 2 ≤ ‖G t‖ := fun k t ht => by
    have h1 := half_le_re hG ht
    have h2 := Complex.re_le_norm (G t)
    have h3 := pow_p_le_one k
    linarith
  intro k
  induction k with
  | zero =>
    intro t _ h
    rw [pow_zero] at h
    exact big 0 t (by linarith)
  | succ k ih =>
    intro t ht1 h
    rcases le_or_gt (1 / 2) t with ht | ht
    · exact big _ t ht
    · rw [pow_succ] at h
      have h4 := ih (2 * t) (by linarith) (by linarith)
      have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg p)
      rw [hG.lo t ht.le, ψ0_norm, pow_succ]
      linarith

theorem lower1 (hG : Good G) :
    ∀ (k : ℕ) (t : ℝ), 0 ≤ t → (1 / 2 : ℝ) ^ k ≤ 1 - t → ‖p‖ ^ k / 2 ≤ ‖1 - G t‖ := by
  have big : ∀ (k : ℕ) (t : ℝ), t ≤ 1 / 2 → ‖p‖ ^ k / 2 ≤ ‖1 - G t‖ := fun k t ht => by
    have h1 := re_le_half hG ht
    have h2 := Complex.re_le_norm (1 - G t)
    rw [Complex.sub_re, Complex.one_re] at h2
    have h3 := pow_p_le_one k
    linarith
  intro k
  induction k with
  | zero =>
    intro t _ h
    rw [pow_zero] at h
    exact big 0 t (by linarith)
  | succ k ih =>
    intro t ht0 h
    rcases le_or_gt t (1 / 2) with ht | ht
    · exact big _ t ht
    · rw [pow_succ] at h
      have h4 := ih (2 * t - 1) (by linarith) (by linarith)
      have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg p)
      rw [hG.hi t ht.le, one_sub_ψ1, pow_succ]
      linarith

theorem straddle (hG : Good G) (k : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (ht1 : t ≤ 1)
    (hs : s ≤ 1 / 2) (ht : 1 / 2 ≤ t) (h : (1 / 2 : ℝ) ^ k ≤ t - s) :
    ‖p‖ ^ (k + 1) / 8 ≤ ‖G t - G s‖ := by
  have h1 := sep_hi hG ht
  have h2 := sep_lo hG hs
  have h3 : (G t).re - (G s).re ≤ ‖G t - G s‖ := by
    have := Complex.re_le_norm (G t - G s)
    rwa [Complex.sub_re] at this
  have hpk : ‖p‖ ^ (k + 1) ≤ ‖p‖ ^ k :=
    pow_le_pow_of_le_one (norm_nonneg _) hp_lt_one.le (Nat.le_succ k)
  have n1 := norm_nonneg (G (2 * t - 1))
  have n2 := norm_nonneg (1 - G (2 * s))
  rcases le_or_gt ((1 / 2 : ℝ) ^ (k + 1)) (t - 1 / 2) with c | c
  · rw [pow_succ] at c
    have := lower0 hG k (2 * t - 1) (by linarith) (by linarith)
    linarith
  · rw [pow_succ] at c
    have := lower1 hG k (2 * s) (by linarith) (by linarith)
    linarith

theorem lower (hG : Good G) :
    ∀ (k : ℕ) (s t : ℝ), 0 ≤ s → t ≤ 1 → (1 / 2 : ℝ) ^ k ≤ t - s →
      ‖p‖ ^ (k + 1) / 8 ≤ ‖G t - G s‖ := by
  intro k
  induction k with
  | zero =>
    intro s t hs0 ht1 h
    have h' := h
    rw [pow_zero] at h'
    exact straddle hG 0 hs0 ht1 (by linarith) (by linarith) h
  | succ k ih =>
    intro s t hs0 ht1 h
    have hpos : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
    rcases le_or_gt t (1 / 2) with c1 | c1
    · have h' := h
      rw [pow_succ] at h'
      have h4 := ih (2 * s) (2 * t) (by linarith) (by linarith) (by linarith)
      have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg p)
      rw [hG.lo t c1, hG.lo s (by linarith), ψ0_sub, pow_succ ‖p‖ (k + 1)]
      linarith
    · rcases le_or_gt (1 / 2) s with c2 | c2
      · have h' := h
        rw [pow_succ] at h'
        have h4 := ih (2 * s - 1) (2 * t - 1) (by linarith) (by linarith) (by linarith)
        have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg p)
        rw [hG.hi t c1.le, hG.hi s c2, ψ1_sub, pow_succ ‖p‖ (k + 1)]
        linarith
      · exact straddle hG (k + 1) hs0 ht1 c2.le c1.le h

theorem lower_abs (hG : Good G) (k : ℕ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : (1 / 2 : ℝ) ^ k ≤ |t - s|) :
    ‖p‖ ^ (k + 1) / 8 ≤ ‖G t - G s‖ := by
  rcases le_total s t with c | c
  · rw [abs_of_nonneg (by linarith)] at h
    exact lower hG k s t hs.1 ht.2 h
  · rw [abs_of_nonpos (by linarith), neg_sub] at h
    rw [norm_sub_rev]
    exact lower hG k t s ht.1 hs.2 h

theorem ratio (hG : Good G) (k : ℕ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hne : s ≠ t) (h : |t - s| < (1 / 2 : ℝ) ^ k) :
    |t - s| ≤ (10 / 11 : ℝ) ^ k * (32 * ‖G t - G s‖) := by
  have hx : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  have hx1 : |t - s| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hx hx1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hkn : k ≤ n := by
    by_contra hc
    push_neg at hc
    have : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ (n + 1) := pow_le_pow_of_le_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.succ_le_of_lt hc)
    linarith
  have hL : ‖p‖ ^ (n + 2) / 8 ≤ ‖G t - G s‖ := lower_abs hG (n + 1) hs ht hn1.le
  have e1 : (1 / 2 : ℝ) ^ n ≤ (10 / 11) ^ n * ‖p‖ ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [hp_lo]) n
  have e2 : ‖p‖ ^ n ≤ 4 * ‖p‖ ^ (n + 2) := by
    rw [pow_add, norm_p_sq]
    linarith [pow_nonneg (norm_nonneg p) n]
  have e3 : (10 / 11 : ℝ) ^ n ≤ (10 / 11) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn
  have e4 : ‖p‖ ^ n ≤ 32 * ‖G t - G s‖ := by linarith
  have e5 : (0 : ℝ) ≤ (10 / 11) ^ n := by positivity
  have e6 : (0 : ℝ) ≤ 32 * ‖G t - G s‖ := by positivity
  calc |t - s| ≤ (1 / 2 : ℝ) ^ n := hn2
    _ ≤ (10 / 11) ^ n * ‖p‖ ^ n := e1
    _ ≤ (10 / 11) ^ n * (32 * ‖G t - G s‖) := mul_le_mul_of_nonneg_left e4 e5
    _ ≤ (10 / 11) ^ k * (32 * ‖G t - G s‖) := mul_le_mul_of_nonneg_right e3 e6

end estimates

end

end OMA.P389503

open Filter Topology Set OMA.P389503 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389503.main) := by
  intro H
  obtain ⟨G, hc, hG⟩ := exists_good
  have hsel : ∀ z : (G '' Icc (0 : ℝ) 1 : Set ℂ), ∃ t, t ∈ Icc (0 : ℝ) 1 ∧ G t = z :=
    fun z => z.2
  choose τ hτ hGτ using hsel
  have h0A : (0 : ℂ) ∈ G '' Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hG.zero⟩
  have h1A : (1 : ℂ) ∈ G '' Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, hG.one⟩
  have hconn : IsConnected (G '' Icc (0 : ℝ) 1) :=
    (isConnected_Icc zero_le_one).image G hc.continuousOn
  have hper : ∀ a ∈ G '' Icc (0 : ℝ) 1, a ∈ closure (G '' Icc (0 : ℝ) 1 \ {a}) := by
    have hnt : (G '' Icc (0 : ℝ) 1).Nontrivial := ⟨0, h0A, 1, h1A, zero_ne_one⟩
    intro a ha
    have h := hconn.isPreconnected.preperfect_of_nontrivial hnt a ha
    rw [accPt_principal_iff_clusterPt] at h
    exact mem_closure_iff_clusterPt.2 h
  have hder : ∀ a : (G '' Icc (0 : ℝ) 1 : Set ℂ), Tendsto (fun z : (G '' Icc (0 : ℝ) 1 : Set ℂ) =>
      (((τ z : ℝ) : ℂ) - ((τ a : ℝ) : ℂ)) / ((z : ℂ) - (a : ℂ))) (𝓝[≠] a) (𝓝 0) := by
    intro a
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 32 by positivity)
      (show (10 / 11 : ℝ) < 1 by norm_num)
    refine ⟨‖p‖ ^ (K + 1) / 8, div_pos (pow_pos hp_pos _) (by norm_num), fun z hz hd => ?_⟩
    have hne : (z : ℂ) ≠ a := fun h => hz (Subtype.ext h)
    have hd' : ‖G (τ z) - G (τ a)‖ < ‖p‖ ^ (K + 1) / 8 := by
      rw [hGτ, hGτ, ← dist_eq_norm]; exact hd
    have hτne : τ a ≠ τ z := fun h => hne (by rw [← hGτ z, ← hGτ a, h])
    have hlt : |τ z - τ a| < (1 / 2 : ℝ) ^ K := by
      by_contra hcon
      push_neg at hcon
      have := lower_abs hG K (hτ a) (hτ z) hcon
      linarith
    have hr := ratio hG K (hτ a) (hτ z) hτne hlt
    rw [hGτ, hGτ] at hr
    have hpos : 0 < ‖(z : ℂ) - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [dist_zero_right, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      div_lt_iff₀ hpos]
    calc |τ z - τ a| ≤ (10 / 11 : ℝ) ^ K * (32 * ‖(z : ℂ) - a‖) := hr
      _ < ε / 32 * (32 * ‖(z : ℂ) - a‖) :=
        mul_lt_mul_of_pos_right hK (by positivity)
      _ = ε * ‖(z : ℂ) - a‖ := by ring
  obtain ⟨c, hcst⟩ := H (G '' Icc (0 : ℝ) 1) (fun z => (τ z : ℂ)) hconn hper hder
  have e0 := hcst ⟨0, h0A⟩
  have e1 := hcst ⟨1, h1A⟩
  have e : τ ⟨0, h0A⟩ = τ ⟨1, h1A⟩ := by exact_mod_cast e0.trans e1.symm
  have a0 := hGτ ⟨0, h0A⟩
  have a1 := hGτ ⟨1, h1A⟩
  rw [e] at a0
  exact zero_ne_one (a0.symm.trans a1)
