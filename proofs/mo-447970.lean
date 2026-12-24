import OMAStatements.S_mo_447970
import Mathlib
-- Credit: @pankajarm

/-!
The number of leftover unit rectangles is of order `log n`.

Write `S x = √(c - x ^ 2)`, `R = √c`, `x_k = xs c k`, `h_k = S x_k`.  The largest root at stage `k`
satisfies `x_k / 2 ≤ x_{k+1} < x_k`.  The area above height `h` is `∫ t in h..R, 2 * S t`, and the
area lost at step `k` lies between `(x_k / x_{k+1} - 1) / 2` and `x_k / x_{k+1} - 1`, so that the
total loss telescopes to a quantity comparable to `log (R / x_K)`, where `x_K` is the last abscissa.
The absence of a root at the last stage gives `x_K ^ 3 ≤ 3 * R`, and `2 * x_K * R ≥ 1` always holds.
-/

open OMA.S_mo_447970

namespace Aux447970

/-- The half-width of the semicircle at height `x` (and conversely). -/
noncomputable def S (c x : ℝ) : ℝ := Real.sqrt (c - x ^ 2)

lemma S_nonneg (c x : ℝ) : 0 ≤ S c x := Real.sqrt_nonneg _

lemma S_cont (c : ℝ) : Continuous (S c) := by
  unfold S; fun_prop

lemma S_sq {c x : ℝ} (h : x ^ 2 ≤ c) : S c x ^ 2 = c - x ^ 2 :=
  Real.sq_sqrt (by linarith)

lemma S_anti {c x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : S c y ≤ S c x := by
  unfold S
  apply Real.sqrt_le_sqrt
  nlinarith

lemma S_le {c : ℝ} (x : ℝ) : S c x ≤ Real.sqrt c := by
  unfold S
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg x]

lemma S_invol {c x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ c) : S c (S c x) = x := by
  have h1 := S_sq h
  unfold S at h1 ⊢
  rw [h1]
  rw [show c - (c - x ^ 2) = x ^ 2 by ring]
  exact Real.sqrt_sq hx

lemma S_concave {c a b l m : ℝ} (ha : a ^ 2 ≤ c) (hb : b ^ 2 ≤ c) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hlm : l + m = 1) : l * S c a + m * S c b ≤ S c (l * a + m * b) := by
  have h1 := S_sq ha
  have h2 := S_sq hb
  have h0a := S_nonneg c a
  have h0b := S_nonneg c b
  apply Real.le_sqrt_of_sq_le
  have hm' : m = 1 - l := by linarith
  have key : S c a * S c b ≤ c - a * b := by
    nlinarith [sq_nonneg (S c a - S c b), sq_nonneg (a - b)]
  have hlm0 : 0 ≤ l * m := mul_nonneg hl hm
  have e1 : (l * S c a + m * S c b) ^ 2
      = l ^ 2 * (c - a ^ 2) + m ^ 2 * (c - b ^ 2) + 2 * (l * m) * (S c a * S c b) := by
    rw [← h1, ← h2]; ring
  have e2 : c - (l * a + m * b) ^ 2
      = l ^ 2 * (c - a ^ 2) + m ^ 2 * (c - b ^ 2) + 2 * (l * m) * (c - a * b) := by
    subst hm'; ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ 2 * (l * m))
  linarith

/-- The root set at a stage with current abscissa `x`. -/
def E (c x : ℝ) : Set ℝ := {y : ℝ | 0 < y ∧ 2 * y * (S c y - S c x) = 1}

lemma E_lt {c x y : ℝ} (hx : 0 ≤ x) (hy : y ∈ E c x) : y < x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1⟩ := hy
  have := S_anti (c := c) hx hcon
  nlinarith

/-- Intermediate value theorem for the function `2 * y * (S y - S x)`. -/
lemma ivt {c x y : ℝ} (hy0 : 0 < y) (hyx : y ≤ x) (h : 1 ≤ 2 * y * (S c y - S c x)) :
    ∃ z, y ≤ z ∧ z ≤ x ∧ z ∈ E c x := by
  have hc : ContinuousOn (fun z => 2 * z * (S c z - S c x)) (Set.Icc y x) := by
    have := S_cont c
    fun_prop
  have h2 := intermediate_value_Icc' hyx hc
  have h3 : (1 : ℝ) ∈ Set.Icc (2 * x * (S c x - S c x)) (2 * y * (S c y - S c x)) := by
    refine ⟨?_, h⟩
    simp
  obtain ⟨z, hz, hz1⟩ := h2 h3
  exact ⟨z, hz.1, hz.2, lt_of_lt_of_le hy0 hz.1, hz1⟩

lemma half_root {c x : ℝ} (hx : 0 < x) (hxc : x ^ 2 ≤ c) (hE : (E c x).Nonempty) :
    ∃ z, x / 2 ≤ z ∧ z ∈ E c x := by
  obtain ⟨r, hr⟩ := hE
  have hrx := E_lt hx.le hr
  rcases le_or_gt (x / 2) r with h | h
  · exact ⟨r, h, hr⟩
  · obtain ⟨hr0, hr1⟩ := hr
    have hd : 0 < x - r := by linarith
    have hrc : r ^ 2 ≤ c := by nlinarith
    have hconc := S_concave (c := c) (a := r) (b := x) (l := (x / 2) / (x - r))
      (m := 1 - (x / 2) / (x - r)) hrc hxc (by positivity)
      (by rw [sub_nonneg, div_le_one hd]; linarith) (by ring)
    have e : (x / 2) / (x - r) * r + (1 - (x / 2) / (x - r)) * x = x / 2 := by
      field_simp; ring
    rw [e] at hconc
    have hq : 0 < S c r - S c x := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have h4 : (x / 2) / (x - r) * (S c r - S c x) ≤ S c (x / 2) - S c x := by linarith
    have h5 : r ≤ (x / 2) * ((x / 2) / (x - r)) := by
      rw [← mul_div_assoc, le_div_iff₀ hd]
      nlinarith [sq_nonneg (x / 2 - r)]
    have h6 : 1 ≤ 2 * (x / 2) * (S c (x / 2) - S c x) := by
      calc 1 = 2 * (r * (S c r - S c x)) := by linarith
        _ ≤ 2 * ((x / 2) * ((x / 2) / (x - r)) * (S c r - S c x)) := by
            have := mul_le_mul_of_nonneg_right h5 hq.le
            linarith
        _ = 2 * (x / 2) * ((x / 2) / (x - r) * (S c r - S c x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by linarith)
    obtain ⟨z, hz1, _, hz3⟩ := ivt (by linarith : 0 < x / 2) (by linarith) h6
    exact ⟨z, hz1, hz3⟩

lemma sup_mem {c x : ℝ} (hx : 0 < x) (hxc : x ^ 2 ≤ c) (hE : (E c x).Nonempty) :
    sSup (E c x) ∈ E c x ∧ x / 2 ≤ sSup (E c x) ∧ sSup (E c x) < x := by
  obtain ⟨z, hz, hzE⟩ := half_root hx hxc hE
  have hbdd : BddAbove (E c x) := ⟨x, fun y hy => (E_lt hx.le hy).le⟩
  have h1 : x / 2 ≤ sSup (E c x) := hz.trans (le_csSup hbdd hzE)
  have h2 : sSup (E c x) ∈ closure (E c x) := csSup_mem_closure hE hbdd
  have hcl : IsClosed {y : ℝ | 2 * y * (S c y - S c x) = 1} := by
    apply isClosed_eq _ continuous_const
    have := S_cont c
    fun_prop
  have h3 : E c x ⊆ {y : ℝ | 2 * y * (S c y - S c x) = 1} := fun y hy => hy.2
  have h4 := closure_minimal h3 hcl h2
  have h5 : sSup (E c x) ∈ E c x := ⟨by linarith, h4⟩
  exact ⟨h5, h1, E_lt hx.le h5⟩

/-- Area of the part of the semicircle above height `h`. -/
noncomputable def A (c h : ℝ) : ℝ := ∫ t in h..Real.sqrt c, 2 * S c t

lemma integrand_int (c a b : ℝ) : IntervalIntegrable (fun t => 2 * S c t) MeasureTheory.volume a b :=
  (continuous_const.mul (S_cont c)).intervalIntegrable _ _

lemma A_sub (c a b : ℝ) : A c a - A c b = ∫ t in a..b, 2 * S c t := by
  unfold A
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrand_int c a b)
    (integrand_int c b _)]
  ring

lemma int_upper {c a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, 2 * S c t ≤ 2 * (b - a) * S c a := by
  have h1 : ∫ t in a..b, 2 * S c t ≤ ∫ _t in a..b, 2 * S c a := by
    apply intervalIntegral.integral_mono_on hab (integrand_int c a b) (by simp)
    intro t ht
    have := S_anti (c := c) ha ht.1
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

lemma int_lower {c a b : ℝ} (hab : a < b) (ha : a ^ 2 ≤ c) (hb : b ^ 2 ≤ c) :
    (b - a) * (S c a + S c b) ≤ ∫ t in a..b, 2 * S c t := by
  have hd : 0 < b - a := by linarith
  have h1 : ∫ t in a..b, (2 * S c a - 2 * a * ((S c b - S c a) / (b - a))
        + 2 * ((S c b - S c a) / (b - a)) * t) ≤ ∫ t in a..b, 2 * S c t := by
    apply intervalIntegral.integral_mono_on hab.le _ (integrand_int c a b)
    · intro t ht
      have h2 := S_concave (c := c) (a := a) (b := b) (l := (b - t) / (b - a))
        (m := (t - a) / (b - a)) ha hb (div_nonneg (by linarith [ht.2]) hd.le)
        (div_nonneg (by linarith [ht.1]) hd.le) (by field_simp; ring)
      have e : (b - t) / (b - a) * a + (t - a) / (b - a) * b = t := by field_simp; ring
      rw [e] at h2
      have e2 : 2 * S c a - 2 * a * ((S c b - S c a) / (b - a))
        + 2 * ((S c b - S c a) / (b - a)) * t
          = 2 * ((b - t) / (b - a) * S c a + (t - a) / (b - a) * S c b) := by
        field_simp; ring
      rw [e2]; linarith
    · apply Continuous.intervalIntegrable
      fun_prop
  refine le_trans (le_of_eq ?_) h1
  rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  field_simp
  ring

lemma A_zero {c : ℝ} (hc : 0 < c) : A c 0 = Real.pi * c / 2 := by
  have hR : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have h1 : ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) = Real.pi / 2 := integral_sqrt_one_sub_sq
  have hcont : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) := by fun_prop
  have h2 : ∫ x in (-1 : ℝ)..0, Real.sqrt (1 - x ^ 2) = ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      (fun x : ℝ => Real.sqrt (1 - x ^ 2))
    simp only [neg_sq, neg_zero] at this
    exact this.symm
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  have h4 : ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) = Real.pi / 4 := by linarith
  have h5 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (S c) hR.ne'
  have h6 : ∀ x : ℝ, S c (Real.sqrt c * x) = Real.sqrt c * Real.sqrt (1 - x ^ 2) := by
    intro x
    unfold S
    rw [← Real.sqrt_mul hc.le, mul_pow, Real.sq_sqrt hc.le]
    congr 1; ring
  simp only [h6, mul_zero, mul_one, intervalIntegral.integral_const_mul, h4, smul_eq_mul] at h5
  unfold A
  rw [intervalIntegral.integral_const_mul]
  have h7 : ∫ x in (0 : ℝ)..Real.sqrt c, S c x = Real.sqrt c * (Real.sqrt c * (Real.pi / 4)) := by
    rw [h5]; field_simp
  rw [h7, ← mul_assoc (Real.sqrt c), Real.mul_self_sqrt hc.le]
  ring

lemma A_nonneg {c h : ℝ} (hh : h ≤ Real.sqrt c) : 0 ≤ A c h := by
  unfold A
  apply intervalIntegral.integral_nonneg hh
  intro t _
  have := S_nonneg c t
  linarith

/-- The area lost in one step. -/
lemma step_loss {c x y : ℝ} (hx : 0 < x) (hxc : x ^ 2 ≤ c) (hy : y ∈ E c x) (hy2 : x / 2 ≤ y) :
    1 + (1 / 2) * Real.log (x / y) ≤ A c (S c x) - A c (S c y) ∧
    A c (S c x) - A c (S c y) ≤ 1 + 2 * Real.log (x / y) := by
  have hyx := E_lt hx.le hy
  obtain ⟨hy0, hy1⟩ := hy
  have hyc : y ^ 2 ≤ c := by nlinarith
  have hab : S c x < S c y := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have ha2 : S c x ^ 2 ≤ c := by rw [S_sq hxc]; nlinarith
  have hb2 : S c y ^ 2 ≤ c := by rw [S_sq hyc]; nlinarith
  have hu := int_upper (c := c) (S_nonneg c x) hab.le
  have hl := int_lower (c := c) hab ha2 hb2
  rw [S_invol hx.le hxc] at hu hl
  rw [S_invol hy0.le hyc] at hl
  rw [A_sub]
  have hd : S c y - S c x = 1 / (2 * y) := by
    field_simp; linarith
  rw [hd] at hu hl
  have hr : 1 ≤ x / y := by rw [one_le_div hy0]; exact hyx.le
  have hr2 : x / y ≤ 2 := by rw [div_le_iff₀ hy0]; linarith
  have e1 : 2 * (1 / (2 * y)) * x = x / y := by field_simp
  have e2 : 1 / (2 * y) * (x + y) = (x / y + 1) / 2 := by field_simp
  rw [e1] at hu
  rw [e2] at hl
  have hr0 : 0 < x / y := by linarith
  have l1 := Real.log_le_sub_one_of_pos hr0
  have l2 := Real.one_sub_inv_le_log_of_pos hr0
  have l3 : (x / y - 1) / 2 ≤ 1 - (x / y)⁻¹ := by
    have : (x / y)⁻¹ * (x / y) = 1 := inv_mul_cancel₀ hr0.ne'
    have h8 : 1 / 2 ≤ (x / y)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hr0 hr2
    nlinarith
  constructor <;> linarith

/-- The predicate that a root exists at stage `j`. -/
def Ex (c : ℝ) (j : ℕ) : Prop := (E c (xs c j)).Nonempty

lemma xs_succ (c : ℝ) (k : ℕ) : xs c (k + 1) = sSup (E c (xs c k)) := rfl

lemma packed_eq (c : ℝ) : packed c = sSup {k : ℕ | ∀ j < k, Ex c j} := rfl

/-- Invariants along the process. -/
lemma invariant {c : ℝ} (hc : 1 ≤ c) (k : ℕ) (hk : ∀ j < k, Ex c j) :
    0 < xs c k ∧ xs c k ≤ Real.sqrt c ∧ 1 ≤ 2 * xs c k * Real.sqrt c ∧
    (k : ℝ) + (1 / 2) * Real.log (Real.sqrt c / xs c k) ≤ A c 0 - A c (S c (xs c k)) ∧
    A c 0 - A c (S c (xs c k)) ≤ k + 2 * Real.log (Real.sqrt c / xs c k) := by
  have hc0 : 0 < c := by linarith
  have hR : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  induction k with
  | zero =>
    have h0 : xs c 0 = Real.sqrt c := rfl
    have h1 : S c (Real.sqrt c) = 0 := by
      unfold S; rw [Real.sq_sqrt hc0.le]; simp
    rw [h0, h1, div_self hR.ne', Real.log_one]
    refine ⟨hR, le_rfl, ?_, by simp, by simp⟩
    rw [mul_assoc, Real.mul_self_sqrt hc0.le]; linarith
  | succ k ih =>
    obtain ⟨i1, i2, _, i4, i5⟩ := ih (fun j hj => hk j (by omega))
    have hE : (E c (xs c k)).Nonempty := hk k (by omega)
    have hxc : xs c k ^ 2 ≤ c := by
      calc xs c k ^ 2 ≤ Real.sqrt c ^ 2 := by gcongr
        _ = c := Real.sq_sqrt hc0.le
    obtain ⟨s1, s2, s3⟩ := sup_mem i1 hxc hE
    rw [← xs_succ] at s1 s2 s3
    obtain ⟨l1, l2⟩ := step_loss i1 hxc s1 s2
    have hy0 : 0 < xs c (k + 1) := s1.1
    have hlog : Real.log (Real.sqrt c / xs c (k + 1))
        = Real.log (Real.sqrt c / xs c k) + Real.log (xs c k / xs c (k + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    refine ⟨hy0, by linarith, ?_, ?_, ?_⟩
    · have h1 := s1.2
      have h2 := S_le (c := c) (xs c (k + 1))
      have h3 := S_nonneg c (xs c k)
      calc 1 = 2 * xs c (k + 1) * (S c (xs c (k + 1)) - S c (xs c k)) := h1.symm
        _ ≤ 2 * xs c (k + 1) * Real.sqrt c :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · rw [hlog]; push_cast; linarith
    · rw [hlog]; push_cast; linarith

/-- At the final stage. -/
lemma final_stage {c : ℝ} (hbd : ∀ k : ℕ, (∀ j < k, Ex c j) → (k : ℝ) ≤ A c 0) :
    (∀ j < packed c, Ex c j) ∧ ¬ Ex c (packed c) := by
  have hbdd : BddAbove {k : ℕ | ∀ j < k, Ex c j} := by
    refine ⟨⌊A c 0⌋₊, fun k hk => ?_⟩
    exact Nat.le_floor (hbd k hk)
  have hne : {k : ℕ | ∀ j < k, Ex c j}.Nonempty := ⟨0, fun j hj => by omega⟩
  have hmem := Nat.sSup_mem hne hbdd
  rw [← packed_eq] at hmem
  refine ⟨hmem, fun hcon => ?_⟩
  have h1 : packed c + 1 ∈ {k : ℕ | ∀ j < k, Ex c j} := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact hmem j h
    · rw [h]; exact hcon
  have h2 := le_csSup hbdd h1
  rw [← packed_eq] at h2
  omega

/-- Consequences of the absence of a root. -/
lemma no_root {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (hxR : x ≤ Real.sqrt c)
    (hE : ¬ (E c x).Nonempty) :
    x ^ 3 ≤ 3 * Real.sqrt c ∧ A c (S c x) ≤ 4 := by
  have hR : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hR2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hxc : x ^ 2 ≤ c := by
    calc x ^ 2 ≤ Real.sqrt c ^ 2 := by gcongr
      _ = c := hR2
  have hlt : 2 * (x / 2) * (S c (x / 2) - S c x) < 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, _, _, hz⟩ := ivt (by linarith : 0 < x / 2) (by linarith) hcon
    exact hE ⟨z, hz⟩
  have hh2 : (x / 2) ^ 2 ≤ c := by nlinarith
  have q1 := S_sq hxc
  have q2 := S_sq hh2
  have q3 := S_le (c := c) x
  have q4 := S_le (c := c) (x / 2)
  have q5 := S_nonneg c x
  have q6 := S_anti (c := c) (by linarith : 0 ≤ x / 2) (by linarith : x / 2 ≤ x)
  constructor
  · have k1 : (3 / 4) * x ^ 2 ≤ (S c (x / 2) - S c x) * (2 * Real.sqrt c) := by
      calc (3 / 4) * x ^ 2 = (S c (x / 2) - S c x) * (S c (x / 2) + S c x) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k2 : x * ((S c (x / 2) - S c x) * (2 * Real.sqrt c)) ≤ 2 * Real.sqrt c := by
      have := mul_le_mul_of_nonneg_right hlt.le (by linarith : 0 ≤ 2 * Real.sqrt c)
      linarith
    have k3 := mul_le_mul_of_nonneg_left k1 hx.le
    nlinarith
  · have m1 : A c (S c x) ≤ 2 * (Real.sqrt c - S c x) * x := by
      have := int_upper (c := c) q5 q3
      rw [S_invol hx.le hxc] at this
      exact this
    have m2 := S_concave (c := c) (a := 0) (b := x) (l := 1 / 2) (m := 1 / 2) (by simpa using hc.le)
      hxc (by norm_num) (by norm_num) (by norm_num)
    have m3 : S c 0 = Real.sqrt c := by unfold S; simp
    rw [m3, show (1 / 2 : ℝ) * 0 + 1 / 2 * x = x / 2 by ring] at m2
    have m4 : x * ((Real.sqrt c - S c x) / 2) ≤ x * (S c (x / 2) - S c x) :=
      mul_le_mul_of_nonneg_left (by linarith) hx.le
    linarith

lemma final_bounds (n : ℕ) (hn : 25 ≤ n) :
    (1 / 12) * Real.log n ≤ (n : ℝ) - packed (2 * n / Real.pi) ∧
    (n : ℝ) - packed (2 * n / Real.pi) ≤ 8 * Real.log n := by
  have hn' : (25 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  set c : ℝ := 2 * n / Real.pi with hcdef
  have hc1 : (3 / 5) * (n : ℝ) ≤ c := by
    rw [hcdef, le_div_iff₀ hpi]; nlinarith
  have hc2 : c ≤ n := by
    rw [hcdef, div_le_iff₀ hpi]; nlinarith
  have hc : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hR : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hR2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
  have hA : A c 0 = n := by
    rw [A_zero hc0, hcdef]; field_simp
  have hbd : ∀ k : ℕ, (∀ j < k, Ex c j) → (k : ℝ) ≤ A c 0 := by
    intro k hk
    obtain ⟨i1, i2, _, i4, _⟩ := invariant hc k hk
    have h1 := A_nonneg (c := c) (S_le (c := c) (xs c k))
    have h2 : 0 ≤ Real.log (Real.sqrt c / xs c k) :=
      Real.log_nonneg (by rw [one_le_div i1]; exact i2)
    linarith
  obtain ⟨f1, f2⟩ := final_stage hbd
  obtain ⟨i1, i2, i3, i4, i5⟩ := invariant hc _ f1
  obtain ⟨g1, g2⟩ := no_root hc0 i1 i2 f2
  have g3 := A_nonneg (c := c) (S_le (c := c) (xs c (packed c)))
  rw [hA] at i4 i5
  generalize packed c = K at *
  generalize xs c K = x at *
  have hlogn : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  constructor
  · have p1 : (n : ℝ) ≤ ((Real.sqrt c / x) ^ 3) ^ 2 := by
      have p2 : c / 3 ≤ (Real.sqrt c / x) ^ 3 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        calc c / 3 * x ^ 3 ≤ c / 3 * (3 * Real.sqrt c) :=
              mul_le_mul_of_nonneg_left g1 (by linarith)
          _ = Real.sqrt c ^ 3 := by rw [pow_succ, hR2]; ring
      have p3 : (n : ℝ) / 5 ≤ (Real.sqrt c / x) ^ 3 := by linarith
      nlinarith
    have p4 := Real.log_le_log (by linarith) p1
    rw [Real.log_pow, Real.log_pow] at p4
    push_cast at p4
    linarith
  · have p1 : Real.sqrt c / x ≤ (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ i1]
      have p2 : Real.sqrt c ≤ 2 * c * x := by
        calc Real.sqrt c = Real.sqrt c * 1 := by ring
          _ ≤ Real.sqrt c * (2 * x * Real.sqrt c) := mul_le_mul_of_nonneg_left i3 hR.le
          _ = 2 * Real.sqrt c ^ 2 * x := by ring
          _ = 2 * c * x := by rw [hR2]
      have p3 : 2 * c * x ≤ (n : ℝ) ^ 2 * x :=
        mul_le_mul_of_nonneg_right (by nlinarith) i1.le
      linarith
    have p4 := Real.log_le_log (by positivity) p1
    rw [Real.log_pow] at p4
    push_cast at p4
    linarith

end Aux447970

theorem OMA.solution : type_of% @OMA.S_mo_447970.main :=
  ⟨1 / 12, 8, by norm_num, by norm_num, 25, fun n hn => Aux447970.final_bounds n hn⟩
