import OMAStatements.S_mo_218785
import Mathlib

namespace OMA.P_mo_218785

open OMA.S_mo_218785

private lemma mono_aux (f f' : ℝ → ℝ) (T : ℝ) (hd : ∀ x, T ≤ x → HasDerivAt f (f' x) x)
    (hnn : ∀ x, T < x → 0 ≤ f' x) : ∀ x, T ≤ x → f T ≤ f x := by
  intro x hx
  have hm : MonotoneOn f (Set.Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici T)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt) ?_ ?_
    · intro z hz
      rw [interior_Ici] at hz ⊢
      exact (hd z (le_of_lt hz)).hasDerivWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      exact hnn z hz
  exact hm (Set.mem_Ici.mpr le_rfl) hx hx

private lemma two_abs (u v : ℝ) : 2 * |u * v| ≤ u ^ 2 + v ^ 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]

private lemma trig_bound (s u : ℝ) (hs : |s| ≤ 1) : -|u| ≤ s * u := by
  have h1 : |s * u| ≤ |u| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs
  linarith [neg_abs_le (s * u)]

private lemma ineqA (a b κ R Y W c : ℝ) (ha : 0 < a) (hb : 0 < b) (hκ0 : 0 < κ)
    (hκa : κ * a = b) (hR1 : 1 ≤ R) (hc : |c| ≤ 1) :
    0 ≤ 2 * b * c * Y * W / R ^ 4 + (b + κ) * (W ^ 2 + a * Y ^ 2 / R ^ 2) := by
  have hR : 0 < R := by linarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR1
  have h1 := two_abs Y W
  have h2 := trig_bound c (Y * W) hc
  have hk2 : κ * (a * Y ^ 2 * R ^ 2) = b * Y ^ 2 * R ^ 2 := by rw [← hκa]; ring
  have hnum : 0 ≤ 2 * b * c * Y * W + (b + κ) * (W ^ 2 * R ^ 4 + a * Y ^ 2 * R ^ 2) := by
    nlinarith [mul_nonneg hb.le (by linarith : 0 ≤ c * (Y * W) + |Y * W|),
      mul_nonneg hb.le (by linarith : 0 ≤ Y ^ 2 + W ^ 2 - 2 * |Y * W|),
      mul_nonneg (mul_nonneg hb.le (sq_nonneg W)) (by linarith : 0 ≤ R ^ 4 - 1),
      mul_nonneg hκ0.le (mul_nonneg (sq_nonneg W) (by positivity : (0:ℝ) ≤ R ^ 4)),
      mul_nonneg (mul_nonneg hb.le (sq_nonneg Y)) (by linarith : 0 ≤ R ^ 2 - 1),
      mul_nonneg (mul_nonneg hb.le ha.le) (mul_nonneg (sq_nonneg Y) (by positivity : (0:ℝ) ≤ R ^ 2))]
  have hsum : 2 * b * c * Y * W / R ^ 4 + (b + κ) * (W ^ 2 + a * Y ^ 2 / R ^ 2)
      = (2 * b * c * Y * W + (b + κ) * (W ^ 2 * R ^ 4 + a * Y ^ 2 * R ^ 2)) / R ^ 4 := by
    field_simp
  rw [hsum]; exact div_nonneg hnum (by positivity)

private lemma ineqFE (a b κ R Y W s : ℝ) (ha : 0 < a) (hb : 0 < b) (hκ0 : 0 < κ)
    (hκa : κ * a = b) (hRb : 1 + b + κ ≤ R) (hs : |s| ≤ 1) :
    (W ^ 2 + a * Y ^ 2 / R ^ 2) / 2 ≤ W ^ 2 + a * Y ^ 2 / R ^ 2 - b * s * Y * W / R ^ 4 ∧
    W ^ 2 + a * Y ^ 2 / R ^ 2 - b * s * Y * W / R ^ 4 ≤ 3 * (W ^ 2 + a * Y ^ 2 / R ^ 2) / 2 := by
  have hR : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR4 : R ≤ R ^ 4 := le_self_pow₀ hR1 (by norm_num)
  have hR2 : R ≤ R ^ 2 := le_self_pow₀ hR1 (by norm_num)
  have hb4 : b ≤ R ^ 4 := by linarith
  have hba : b ≤ a * R ^ 2 := by
    have : a * κ ≤ a * R ^ 2 := mul_le_mul_of_nonneg_left (by linarith) ha.le
    linarith [hκa]
  have h1 := two_abs Y W
  have h2 := trig_bound s (Y * W) hs
  have h3 := trig_bound (-s) (Y * W) (by rw [abs_neg]; exact hs)
  have e1 : W ^ 2 + a * Y ^ 2 / R ^ 2 - b * s * Y * W / R ^ 4 - (W ^ 2 + a * Y ^ 2 / R ^ 2) / 2
      = (W ^ 2 * R ^ 4 + a * Y ^ 2 * R ^ 2 - 2 * b * s * Y * W) / (2 * R ^ 4) := by
    field_simp; ring
  have e2 : 3 * (W ^ 2 + a * Y ^ 2 / R ^ 2) / 2 - (W ^ 2 + a * Y ^ 2 / R ^ 2 - b * s * Y * W / R ^ 4)
      = (W ^ 2 * R ^ 4 + a * Y ^ 2 * R ^ 2 + 2 * b * s * Y * W) / (2 * R ^ 4) := by
    field_simp; ring
  have n1 : 0 ≤ W ^ 2 * R ^ 4 + a * Y ^ 2 * R ^ 2 - 2 * b * s * Y * W := by
    nlinarith [mul_nonneg hb.le (by linarith : 0 ≤ -s * (Y * W) + |Y * W|),
      mul_nonneg hb.le (by linarith : 0 ≤ Y ^ 2 + W ^ 2 - 2 * |Y * W|),
      mul_nonneg (sq_nonneg W) (by linarith : 0 ≤ R ^ 4 - b),
      mul_nonneg (sq_nonneg Y) (by linarith : 0 ≤ a * R ^ 2 - b)]
  have n2 : 0 ≤ W ^ 2 * R ^ 4 + a * Y ^ 2 * R ^ 2 + 2 * b * s * Y * W := by
    nlinarith [mul_nonneg hb.le (by linarith : 0 ≤ s * (Y * W) + |Y * W|),
      mul_nonneg hb.le (by linarith : 0 ≤ Y ^ 2 + W ^ 2 - 2 * |Y * W|),
      mul_nonneg (sq_nonneg W) (by linarith : 0 ≤ R ^ 4 - b),
      mul_nonneg (sq_nonneg Y) (by linarith : 0 ≤ a * R ^ 2 - b)]
  have d1 := div_nonneg n1 (by positivity : (0:ℝ) ≤ 2 * R ^ 4)
  have d2 := div_nonneg n2 (by positivity : (0:ℝ) ≤ 2 * R ^ 4)
  rw [← e1] at d1
  rw [← e2] at d2
  constructor <;> linarith

private lemma ineqFd (a b κ R Y W s c : ℝ) (ha : 0 < a) (hb : 0 < b) (hκ0 : 0 < κ)
    (hκa : κ * a = b) (hR1 : 1 ≤ R) (hs : |s| ≤ 1) (hc : |c| ≤ 1) :
    0 ≤ (-b * s * W ^ 2 * R ^ 3 + 3 / 4 * b * s * Y * W + a * b * s * Y ^ 2 * R
        - b ^ 2 * s * c * Y ^ 2) / R ^ 8
      + (3 * b + κ + b * κ) * (W ^ 2 + a * Y ^ 2 / R ^ 2) / R ^ 5 := by
  have hR : 0 < R := by linarith
  have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR1
  have hs1 : s ≤ 1 := (abs_le.mp hs).2
  have hs2 : -1 ≤ s := (abs_le.mp hs).1
  have hsc : s * c ≤ 1 := by
    have : |s * c| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ hs (abs_nonneg _) hc
    exact (abs_le.mp this).2
  have h1 := two_abs Y W
  have h2 := trig_bound s (Y * W) hs
  have hk3 : κ * (a * Y ^ 2 * R) = b * Y ^ 2 * R := by rw [← hκa]; ring
  have hk4 : b * κ * (a * Y ^ 2 * R) = b ^ 2 * Y ^ 2 * R := by rw [← hκa]; ring
  have e : (-b * s * W ^ 2 * R ^ 3 + 3 / 4 * b * s * Y * W + a * b * s * Y ^ 2 * R
        - b ^ 2 * s * c * Y ^ 2) / R ^ 8
      + (3 * b + κ + b * κ) * (W ^ 2 + a * Y ^ 2 / R ^ 2) / R ^ 5
      = (-b * s * W ^ 2 * R ^ 3 + 3 / 4 * b * s * Y * W + a * b * s * Y ^ 2 * R
        - b ^ 2 * s * c * Y ^ 2 + (3 * b + κ + b * κ) * (W ^ 2 * R ^ 3 + a * Y ^ 2 * R)) / R ^ 8 := by
    field_simp
  rw [e]
  apply div_nonneg _ (by positivity)
  linarith [hk3, hk4, mul_nonneg (mul_nonneg (mul_nonneg hb.le (sq_nonneg W))
        (by positivity : (0:ℝ) ≤ R ^ 3)) (by linarith : 0 ≤ 1 - s),
    mul_nonneg hb.le (by linarith : 0 ≤ s * (Y * W) + |Y * W|),
    mul_nonneg hb.le (by linarith : 0 ≤ Y ^ 2 + W ^ 2 - 2 * |Y * W|),
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg Y)) hR.le)
        (by linarith : 0 ≤ 1 + s),
    mul_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg Y)) (by linarith : 0 ≤ 1 - s * c),
    mul_nonneg (mul_nonneg hb.le (sq_nonneg W)) (by linarith : 0 ≤ R ^ 3 - 1),
    mul_nonneg (mul_nonneg hb.le (sq_nonneg Y)) (by linarith : 0 ≤ R - 1),
    mul_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg Y)) (by linarith : 0 ≤ R - 1),
    mul_nonneg hκ0.le (mul_nonneg (sq_nonneg W) (by positivity : (0:ℝ) ≤ R ^ 3)),
    mul_nonneg (mul_nonneg hb.le hκ0.le) (mul_nonneg (sq_nonneg W) (by positivity : (0:ℝ) ≤ R ^ 3)),
    mul_nonneg hb.le (sq_nonneg W), mul_nonneg hb.le (sq_nonneg Y),
    mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg Y)) hR.le]

private lemma derivW (a b : ℝ) (r y y1 : ℝ → ℝ) (x Y2 : ℝ) (hR : 0 < r x)
    (hrd : HasDerivAt r (1 / (4 * r x ^ 3)) x) (hd1 : HasDerivAt y (y1 x) x)
    (hd2 : HasDerivAt y1 Y2 x)
    (hy2 : Y2 = -(3 / (16 * r x ^ 8) + a / r x ^ 4 - b / r x ^ 5 * Real.cos (2 * x)) * y x) :
    HasDerivAt (fun t => r t * y1 t - y t / (4 * r t ^ 3))
      (-a * y x / r x ^ 3 + b * Real.cos (2 * x) * y x / r x ^ 4) x := by
  have h := (hrd.mul hd2).sub (hd1.div ((hrd.pow 3).const_mul 4)
    (by positivity : (4:ℝ) * r x ^ 3 ≠ 0))
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [hy2]
  field_simp
  ring

private lemma derivE (a b : ℝ) (r y y1 W : ℝ → ℝ) (x : ℝ) (hR : 0 < r x)
    (hrd : HasDerivAt r (1 / (4 * r x ^ 3)) x) (hd1 : HasDerivAt y (y1 x) x)
    (hW : HasDerivAt W (-a * y x / r x ^ 3 + b * Real.cos (2 * x) * y x / r x ^ 4) x)
    (hWx : W x = r x * y1 x - y x / (4 * r x ^ 3)) :
    HasDerivAt (fun t => W t ^ 2 + a * y t ^ 2 / r t ^ 2)
      (2 * b * Real.cos (2 * x) * y x * W x / r x ^ 4) x := by
  have h := (hW.pow 2).add (((hd1.pow 2).const_mul a).div (hrd.pow 2)
    (by positivity : r x ^ 2 ≠ 0))
  refine h.congr_deriv ?_
  have hR' : r x ≠ 0 := hR.ne'
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [hWx]
  field_simp
  ring

private lemma derivF (a b : ℝ) (r y y1 W E : ℝ → ℝ) (x : ℝ) (hR : 0 < r x)
    (hrd : HasDerivAt r (1 / (4 * r x ^ 3)) x) (hd1 : HasDerivAt y (y1 x) x)
    (hW : HasDerivAt W (-a * y x / r x ^ 3 + b * Real.cos (2 * x) * y x / r x ^ 4) x)
    (hWx : W x = r x * y1 x - y x / (4 * r x ^ 3))
    (hE : HasDerivAt E (2 * b * Real.cos (2 * x) * y x * W x / r x ^ 4) x) :
    HasDerivAt (fun t => E t - b * Real.sin (2 * t) * y t * W t / r t ^ 4)
      ((-b * Real.sin (2 * x) * W x ^ 2 * r x ^ 3 + 3 / 4 * b * Real.sin (2 * x) * y x * W x
        + a * b * Real.sin (2 * x) * y x ^ 2 * r x
        - b ^ 2 * Real.sin (2 * x) * Real.cos (2 * x) * y x ^ 2) / r x ^ 8) x := by
  have hs : HasDerivAt (fun t => Real.sin (2 * t)) (Real.cos (2 * x) * (2 * 1)) x :=
    ((hasDerivAt_id' x).const_mul 2).sin
  have h := hE.sub ((((hs.const_mul b).mul hd1).mul hW).div
    (hrd.pow 4) (by positivity : r x ^ 4 ≠ 0))
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply]
  rw [hWx]
  field_simp
  ring

/-- Steps A and B: the energy `E` stays bounded below by a positive constant. -/
private lemma energy_lb (a b κ : ℝ) (ha : 0 < a) (hb : 0 < b) (hκ0 : 0 < κ) (hκa : κ * a = b)
    (r y W E F FD : ℝ → ℝ) (t0 T : ℝ) (ht0 : 1 < t0) (hTt0 : t0 ≤ T)
    (r_pos : ∀ t, 0 < t → 0 < r t) (r_ge1 : ∀ t, 1 ≤ t → 1 ≤ r t)
    (r_deriv : ∀ t, 0 < t → HasDerivAt r (1 / (4 * r t ^ 3)) t)
    (bigR : ∀ x, T ≤ x → 1 + b + κ ≤ r x)
    (hEx : ∀ x, E x = W x ^ 2 + a * y x ^ 2 / r x ^ 2)
    (hFx : ∀ x, F x = E x - b * Real.sin (2 * x) * y x * W x / r x ^ 4)
    (hFD : ∀ x, FD x = (-b * Real.sin (2 * x) * W x ^ 2 * r x ^ 3
        + 3 / 4 * b * Real.sin (2 * x) * y x * W x
        + a * b * Real.sin (2 * x) * y x ^ 2 * r x
        - b ^ 2 * Real.sin (2 * x) * Real.cos (2 * x) * y x ^ 2) / r x ^ 8)
    (E_deriv : ∀ x, 1 < x → HasDerivAt E (2 * b * Real.cos (2 * x) * y x * W x / r x ^ 4) x)
    (F_deriv : ∀ x, 1 < x → HasDerivAt F (FD x) x)
    (h0 : 0 < E t0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, T ≤ x → c ≤ E x := by
  -- Step A: E stays positive after t0
  have E_pos : ∀ x, t0 ≤ x → 0 < E x := by
    have hd : ∀ x, t0 ≤ x → HasDerivAt (fun t => E t * Real.exp ((b + κ) * t))
        (2 * b * Real.cos (2 * x) * y x * W x / r x ^ 4 * Real.exp ((b + κ) * x)
          + E x * (Real.exp ((b + κ) * x) * ((b + κ) * 1))) x := by
      intro x hx
      exact (E_deriv x (by linarith)).mul (((hasDerivAt_id' x).const_mul (b + κ)).exp)
    have hnn : ∀ x, t0 < x →
        0 ≤ 2 * b * Real.cos (2 * x) * y x * W x / r x ^ 4 * Real.exp ((b + κ) * x)
          + E x * (Real.exp ((b + κ) * x) * ((b + κ) * 1)) := by
      intro x hx
      have hx1 : 1 < x := by linarith
      have hpos := ineqA a b κ (r x) (y x) (W x) (Real.cos (2 * x)) ha hb hκ0 hκa
        (r_ge1 x hx1.le) (Real.abs_cos_le_one _)
      rw [← hEx x] at hpos
      have he := Real.exp_pos ((b + κ) * x)
      have : 2 * b * Real.cos (2 * x) * y x * W x / r x ^ 4 * Real.exp ((b + κ) * x)
          + E x * (Real.exp ((b + κ) * x) * ((b + κ) * 1))
          = Real.exp ((b + κ) * x)
            * (2 * b * Real.cos (2 * x) * y x * W x / r x ^ 4 + (b + κ) * E x) := by ring
      rw [this]; exact mul_nonneg he.le hpos
    intro x hx
    have hm := mono_aux _ _ t0 hd hnn x hx
    have h1 : 0 < E t0 * Real.exp ((b + κ) * t0) := mul_pos h0 (Real.exp_pos _)
    have h2 : 0 < E x * Real.exp ((b + κ) * x) := lt_of_lt_of_le h1 hm
    exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp h2
  -- Step B: the corrected energy F
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 3 * b + κ + b * κ := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hKdef]; positivity
  have FE : ∀ x, T ≤ x → E x / 2 ≤ F x ∧ F x ≤ 3 * E x / 2 := by
    intro x hx
    have h := ineqFE a b κ (r x) (y x) (W x) (Real.sin (2 * x)) ha hb hκ0 hκa (bigR x hx)
      (Real.abs_sin_le_one _)
    rw [← hEx x] at h
    rw [hFx x]
    exact h
  have Fd_bound : ∀ x, T < x → 0 ≤ FD x + K * E x / r x ^ 5 := by
    intro x hx
    have h := ineqFd a b κ (r x) (y x) (W x) (Real.sin (2 * x)) (Real.cos (2 * x)) ha hb hκ0 hκa
      (r_ge1 x (by linarith)) (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    rw [← hEx x, ← hFD x, ← hKdef] at h
    exact h
  have hφ : ∀ x, 1 < x → HasDerivAt (fun t => -8 * K / r t) (2 * K / r x ^ 5) x := by
    intro x hx
    have hR := r_pos x (by linarith)
    have h := (hasDerivAt_const x (-8 * K)).div (r_deriv x (by linarith)) hR.ne'
    refine h.congr_deriv ?_
    field_simp; ring
  have G_mono : ∀ x, T ≤ x →
      F T * Real.exp (-8 * K / r T) ≤ F x * Real.exp (-8 * K / r x) := by
    have hd : ∀ x, T ≤ x → HasDerivAt (fun t => F t * Real.exp (-8 * K / r t))
        (FD x * Real.exp (-8 * K / r x)
          + F x * (Real.exp (-8 * K / r x) * (2 * K / r x ^ 5))) x := by
      intro x hx
      exact (F_deriv x (by linarith)).mul (hφ x (by linarith)).exp
    have hnn : ∀ x, T < x → 0 ≤ FD x * Real.exp (-8 * K / r x)
          + F x * (Real.exp (-8 * K / r x) * (2 * K / r x ^ 5)) := by
      intro x hx
      have hA := Fd_bound x hx
      have hFE := FE x hx.le
      have hR := r_pos x (by linarith)
      have hB : 0 ≤ K * (2 * F x - E x) / r x ^ 5 :=
        div_nonneg (mul_nonneg hK0.le (by linarith [hFE.1])) (by positivity)
      have : FD x * Real.exp (-8 * K / r x)
          + F x * (Real.exp (-8 * K / r x) * (2 * K / r x ^ 5))
          = Real.exp (-8 * K / r x)
            * ((FD x + K * E x / r x ^ 5) + K * (2 * F x - E x) / r x ^ 5) := by ring
      rw [this]; exact mul_nonneg (Real.exp_pos _).le (add_nonneg hA hB)
    exact mono_aux _ _ T hd hnn
  have hET := E_pos T hTt0
  have hFT : 0 < F T := by have := (FE T le_rfl).1; linarith
  refine ⟨2 * (F T * Real.exp (-8 * K / r T)) / 3, by positivity, ?_⟩
  intro x hx
  have hR := r_pos x (by linarith)
  have hFE := FE x hx
  have hEx0 := E_pos x (by linarith)
  have hF0 : 0 ≤ F x := by linarith [hFE.1]
  have hexp : Real.exp (-8 * K / r x) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 8 * K / r x := by positivity
    have e : -8 * K / r x = -(8 * K / r x) := by ring
    rw [e]; linarith
  have h1 : F x * Real.exp (-8 * K / r x) ≤ F x := mul_le_of_le_one_right hF0 hexp
  have h2 := G_mono x hx
  linarith [hFE.2]

end OMA.P_mo_218785

open OMA.S_mo_218785 OMA.P_mo_218785 in
theorem OMA.solution : type_of% @OMA.S_mo_218785.main := by
  intro a b ha hb y hy hne hbdd
  obtain ⟨y1, y2, hsol⟩ := hy
  obtain ⟨t0, ht0, hyt0⟩ := hne
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM t0 ht0)
  -- the function r(t) = t^(1/4)
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ, r = fun t => t ^ ((1:ℝ)/4) := ⟨_, rfl⟩
  have r_pos : ∀ t, 0 < t → 0 < r t := by
    intro t ht; rw [hr]; exact Real.rpow_pos_of_pos ht _
  have r_pow : ∀ t, 0 < t → ∀ n : ℕ, r t ^ n = t ^ ((n:ℝ)/4) := by
    intro t ht n; rw [hr]; dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring
  have r_pow4 : ∀ t, 0 < t → r t ^ 4 = t := by
    intro t ht; rw [r_pow t ht 4]; norm_num
  have r_mono : ∀ s t, 0 < s → s ≤ t → r s ≤ r t := by
    intro s t hs hst; rw [hr]; exact Real.rpow_le_rpow hs.le hst (by norm_num)
  have r_ge1 : ∀ t, 1 ≤ t → 1 ≤ r t := by
    intro t ht; rw [hr]; exact Real.one_le_rpow ht (by norm_num)
  have r_big : ∀ L t, 0 ≤ L → L ^ 4 ≤ t → 0 < t → L ≤ r t := by
    intro L t hL hLt ht
    exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (r_pos t ht).le
      (by rw [r_pow4 t ht]; exact hLt)
  have r_deriv : ∀ t, 0 < t → HasDerivAt r (1 / (4 * r t ^ 3)) t := by
    intro t ht
    have h := Real.hasDerivAt_rpow_const (x := t) (p := (1:ℝ)/4) (Or.inl ht.ne')
    have e : (1:ℝ) / (4 * r t ^ 3) = 1/4 * t ^ ((1:ℝ)/4 - 1) := by
      have h3 := r_pow t ht 3
      rw [show (1:ℝ)/4 - 1 = -(((3:ℕ):ℝ)/4) by norm_num, Real.rpow_neg ht.le, ← h3]
      field_simp
    rw [e, hr]; exact h
  have coeff_eq : ∀ t, 0 < t → coeff a b t
      = 3 / (16 * r t ^ 8) + a / r t ^ 4 - b / r t ^ 5 * Real.cos (2 * t) := by
    intro t ht
    have h5 := r_pow t ht 5
    have h4 := r_pow4 t ht
    unfold coeff
    rw [show r t ^ 8 = (r t ^ 4) ^ 2 by ring, h4, h5]
    norm_num
  have hx0 : ∀ x : ℝ, 1 < x → 0 < x := fun x hx => by linarith
  have hy2 : ∀ x, 1 < x → y2 x =
      -(3 / (16 * r x ^ 8) + a / r x ^ 4 - b / r x ^ 5 * Real.cos (2 * x)) * y x := by
    intro x hx
    have h := (hsol x hx).2.2
    rw [coeff_eq x (hx0 x hx)] at h
    linear_combination h
  -- the modified energy
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun t => r t * y1 t - y t / (4 * r t ^ 3) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t => W t ^ 2 + a * y t ^ 2 / r t ^ 2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ,
      F = fun t => E t - b * Real.sin (2 * t) * y t * W t / r t ^ 4 := ⟨_, rfl⟩
  obtain ⟨FD, hFD⟩ : ∃ FD : ℝ → ℝ, FD = fun x =>
      (-b * Real.sin (2 * x) * W x ^ 2 * r x ^ 3 + 3 / 4 * b * Real.sin (2 * x) * y x * W x
        + a * b * Real.sin (2 * x) * y x ^ 2 * r x
        - b ^ 2 * Real.sin (2 * x) * Real.cos (2 * x) * y x ^ 2) / r x ^ 8 := ⟨_, rfl⟩
  have hWx : ∀ x, W x = r x * y1 x - y x / (4 * r x ^ 3) := fun x => by rw [hW]
  have hEx : ∀ x, E x = W x ^ 2 + a * y x ^ 2 / r x ^ 2 := fun x => by rw [hE]
  have hFx : ∀ x, F x = E x - b * Real.sin (2 * x) * y x * W x / r x ^ 4 :=
    fun x => by rw [hF]
  have hFDx : ∀ x, FD x = (-b * Real.sin (2 * x) * W x ^ 2 * r x ^ 3
        + 3 / 4 * b * Real.sin (2 * x) * y x * W x
        + a * b * Real.sin (2 * x) * y x ^ 2 * r x
        - b ^ 2 * Real.sin (2 * x) * Real.cos (2 * x) * y x ^ 2) / r x ^ 8 :=
    fun x => by rw [hFD]
  have W_deriv : ∀ x, 1 < x → HasDerivAt W
      (-a * y x / r x ^ 3 + b * Real.cos (2 * x) * y x / r x ^ 4) x := by
    intro x hx
    rw [hW]
    exact derivW a b r y y1 x (y2 x) (r_pos x (hx0 x hx)) (r_deriv x (hx0 x hx))
      (hsol x hx).1 (hsol x hx).2.1 (hy2 x hx)
  have E_deriv : ∀ x, 1 < x → HasDerivAt E
      (2 * b * Real.cos (2 * x) * y x * W x / r x ^ 4) x := by
    intro x hx
    rw [hE]
    exact derivE a b r y y1 W x (r_pos x (hx0 x hx)) (r_deriv x (hx0 x hx))
      (hsol x hx).1 (W_deriv x hx) (hWx x)
  have F_deriv : ∀ x, 1 < x → HasDerivAt F (FD x) x := by
    intro x hx
    rw [hF, hFDx x]
    exact derivF a b r y y1 W E x (r_pos x (hx0 x hx)) (r_deriv x (hx0 x hx))
      (hsol x hx).1 (W_deriv x hx) (hWx x) (E_deriv x hx)
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = b / a := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκdef]; exact div_pos hb ha
  have hκa : κ * a = b := by rw [hκdef]; field_simp
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = max t0 ((1 + b + κ) ^ 4) := ⟨_, rfl⟩
  have hTt0 : t0 ≤ T := by rw [hTdef]; exact le_max_left _ _
  have hT1 : 1 < T := by linarith
  have bigR : ∀ x, T ≤ x → 1 + b + κ ≤ r x := by
    intro x hx
    exact r_big _ _ (by positivity)
      (le_trans (by rw [hTdef]; exact le_max_right _ _) hx) (by linarith)
  have h0 : 0 < E t0 := by
    rw [hEx t0]
    have hR := r_pos t0 (hx0 t0 ht0)
    have : 0 < y t0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hyt0))
    have : 0 < a * y t0 ^ 2 / r t0 ^ 2 := by positivity
    linarith [sq_nonneg (W t0)]
  obtain ⟨c, hc0, E_lb⟩ := energy_lb a b κ ha hb hκ0 hκa r y W E F FD t0 T ht0 hTt0
    r_pos r_ge1 r_deriv bigR hEx hFx hFDx E_deriv F_deriv h0
  -- Step C: a bounded solution would have |y'| ≳ t^(-1/4), a contradiction
  obtain ⟨δ, hδ0, hδsq⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ^ 2 = c / 2 :=
    ⟨Real.sqrt (c / 2), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = 1 + 2 * a * M ^ 2 / c + 8 * M / δ := ⟨_, rfl⟩
  have hΛa : 0 ≤ 2 * a * M ^ 2 / c := by positivity
  have hΛb : 0 ≤ 8 * M / δ := by positivity
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; linarith
  have key : ∀ x, T ≤ x → Λ ^ 4 ≤ x → δ / 2 ≤ |r x * y1 x| := by
    intro x hxT hxΛ
    have hx1 : 1 < x := by linarith
    have hR := r_pos x (hx0 x hx1)
    have hRΛ : Λ ≤ r x := r_big Λ x (by linarith) hxΛ (by linarith)
    have hR1 : 1 ≤ r x := by linarith
    have hR2 : r x ≤ r x ^ 2 := le_self_pow₀ hR1 (by norm_num)
    have hR3 : r x ≤ r x ^ 3 := le_self_pow₀ hR1 (by norm_num)
    have hEc := E_lb x hxT
    have hyM : |y x| ≤ M := hM x hx1
    have hy2M : y x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyM 2
    have hA : a * y x ^ 2 / r x ^ 2 ≤ c / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 2 * a * M ^ 2 / c ≤ r x ^ 2 := by rw [hΛdef] at hRΛ; linarith
      rw [div_le_iff₀ hc0] at h3
      linarith [mul_le_mul_of_nonneg_left hy2M ha.le]
    have hW2 : c / 2 ≤ W x ^ 2 := by rw [hEx x] at hEc; linarith
    have hWabs : δ ≤ |W x| := by
      rw [← pow_le_pow_iff_left₀ hδ0.le (abs_nonneg _) (by norm_num : (2:ℕ) ≠ 0), sq_abs, hδsq]
      exact hW2
    have hsmall : |y x / (4 * r x ^ 3)| ≤ δ / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 4 * r x ^ 3), div_le_iff₀ (by positivity)]
      have h8 : 8 * M / δ ≤ r x := by rw [hΛdef] at hRΛ; linarith
      rw [div_le_iff₀ hδ0] at h8
      linarith [mul_le_mul_of_nonneg_left hR3 hδ0.le]
    have htri := abs_sub (r x * y1 x) (y x / (4 * r x ^ 3))
    rw [← hWx x] at htri
    linarith
  obtain ⟨τ1, hτ1def⟩ : ∃ τ1 : ℝ, τ1 = max T (Λ ^ 4) := ⟨_, rfl⟩
  have hτ1T : T ≤ τ1 := by rw [hτ1def]; exact le_max_left _ _
  have hτ1Λ : Λ ^ 4 ≤ τ1 := by rw [hτ1def]; exact le_max_right _ _
  have hτ1pos : 0 < τ1 := by linarith
  have hlt : τ1 < 2 * τ1 := by linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y y1 hlt
    (fun z hz => ((hsol z (by linarith [hz.1])).1).continuousAt.continuousWithinAt)
    (fun z hz => (hsol z (by linarith [hz.1])).1)
  have hξ1 := hξ.1
  have hξ2 := hξ.2
  have hk := key ξ (by linarith) (by linarith)
  have hRξ := r_pos ξ (by linarith)
  have hR2pos := r_pos (2 * τ1) (by linarith)
  have hmono := r_mono ξ (2 * τ1) (by linarith) hξ2.le
  have hΛ4 : 0 ≤ Λ ^ 4 := by positivity
  have hR2Λ : Λ ≤ r (2 * τ1) := r_big Λ (2 * τ1) (by linarith) (by linarith) (by linarith)
  have hR21 : 1 ≤ r (2 * τ1) := by linarith
  have hR24 := r_pow4 (2 * τ1) (by linarith)
  have hR23 : r (2 * τ1) ≤ r (2 * τ1) ^ 3 := le_self_pow₀ hR21 (by norm_num)
  have hinc : y (2 * τ1) - y τ1 = y1 ξ * τ1 := by
    rw [hslope, show 2 * τ1 - τ1 = τ1 by ring, div_mul_cancel₀ _ hτ1pos.ne']
  have hbd : |y (2 * τ1) - y τ1| ≤ 2 * M := by
    have h1 := hM (2 * τ1) (by linarith)
    have h2 := hM τ1 (by linarith)
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  rw [hinc, abs_mul, abs_of_pos hτ1pos] at hbd
  have hy1 : δ / 2 ≤ |y1 ξ| * r (2 * τ1) := by
    rw [abs_mul, abs_of_pos hRξ] at hk
    linarith [mul_le_mul_of_nonneg_left hmono (abs_nonneg (y1 ξ))]
  have h8 : 8 * M + δ ≤ δ * r (2 * τ1) := by
    have h9 : 8 * M / δ + 1 ≤ Λ := by rw [hΛdef]; linarith
    have h10 : δ * (8 * M / δ + 1) = 8 * M + δ := by field_simp
    have h11 := mul_le_mul_of_nonneg_left (h9.trans hR2Λ) hδ0.le
    linarith
  have hτ : τ1 = r (2 * τ1) ^ 4 / 2 := by rw [hR24]; ring
  rw [hτ] at hbd
  have hA := mul_le_mul_of_nonneg_right hy1 (by positivity : (0:ℝ) ≤ r (2 * τ1) ^ 3)
  have hB := mul_le_mul_of_nonneg_left hR23 hδ0.le
  have hU : |y1 ξ| * r (2 * τ1) * r (2 * τ1) ^ 3 = |y1 ξ| * (r (2 * τ1) ^ 4 / 2) * 2 := by ring
  linarith
