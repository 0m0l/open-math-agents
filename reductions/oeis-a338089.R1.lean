import OMAStatements.S_oeis_a338089

-- Reduction oeis-a338089.R1 of A338089: Minimal number of moves for the cyclic variant of Hanoi's tower for 4 pegs and n disks, with the final peg three steps away.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a338089_R1

/-- The conjectured recurrence of A338089 in three-term form: for `n ≥ 8`,
`a(n) = a(n-1) + 2 a(n-3) + 16 + (-1)^n` (it gives the five-term recurrence for `n > 9`). -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    (OMA.S_oeis_a338089.a n : ℤ) =
      OMA.S_oeis_a338089.a (n - 1) + 2 * OMA.S_oeis_a338089.a (n - 3) + 16 + (-1) ^ n

/-- Three initial values: 75, 134 and 233 moves for 5, 6 and 7 disks. -/
def H2 : Prop :=
  OMA.S_oeis_a338089.a 5 = 75 ∧ OMA.S_oeis_a338089.a 6 = 134 ∧ OMA.S_oeis_a338089.a 7 = 233

open Filter Asymptotics

/-- The real root of `x^3 - x^2 - 2` lies in `(1.69, 1.7)`. -/
lemma r_bounds {r : ℝ} (hr : r ^ 3 - r ^ 2 - 2 = 0) : 169 / 100 < r ∧ r < 17 / 10 := by
  constructor
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (r + 69 / 200))]
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (r + 7 / 20))]

/-- A solution of `v (n+3) = v (n+2) + 2 v n` is `c r^n + O((8/5)^n)`, with the constant `c`
given by the left eigenvector `(r^2 - r, r - 1, 1)` of the companion matrix. -/
lemma hom_bound (v : ℕ → ℝ) {r : ℝ} (hr : r ^ 3 - r ^ 2 - 2 = 0)
    (hrec : ∀ n, v (n + 3) = v (n + 2) + 2 * v n) :
    ∃ C : ℝ, ∀ n, |v n - ((r ^ 2 - r) * v 0 + (r - 1) * v 1 + v 2) / (3 * r ^ 2 - 2 * r) * r ^ n|
      ≤ C * (8 / 5) ^ n := by
  obtain ⟨hr1, hr2⟩ := r_bounds hr
  have hra : 0 < r - 1 := by linarith
  have hrb : 0 < r ^ 2 - r := by nlinarith
  have hrc : 0 < 3 * r ^ 2 - 2 * r := by nlinarith
  -- z n = v (n+1) - r v n solves the recurrence of the two complex roots
  let z : ℕ → ℝ := fun n => v (n + 1) - r * v n
  have hzrec : ∀ n, z (n + 2) = -(r - 1) * z (n + 1) - (r ^ 2 - r) * z n := by
    intro n
    show v (n + 3) - r * v (n + 2) =
      -(r - 1) * (v (n + 2) - r * v (n + 1)) - (r ^ 2 - r) * (v (n + 1) - r * v n)
    linear_combination hrec n - v n * hr
  set C : ℝ := |z 0| + |z 1| with hC
  have hC0 : 0 ≤ C := by positivity
  have hzb : ∀ n, |z n| ≤ C * (8 / 5) ^ n ∧ |z (n + 1)| ≤ C * (8 / 5) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp only [pow_zero, mul_one, hC]
        linarith [abs_nonneg (z 1)]
      · simp only [zero_add, pow_one, hC]
        nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hp : (0 : ℝ) ≤ (8 / 5) ^ n := by positivity
      have key : |z (n + 2)| ≤ (r - 1) * |z (n + 1)| + (r ^ 2 - r) * |z n| := by
        rw [hzrec n]
        have e1 : |-(r - 1) * z (n + 1)| = (r - 1) * |z (n + 1)| := by
          rw [abs_mul, abs_neg, abs_of_pos hra]
        have e2 : |(r ^ 2 - r) * z n| = (r ^ 2 - r) * |z n| := by
          rw [abs_mul, abs_of_pos hrb]
        calc |-(r - 1) * z (n + 1) - (r ^ 2 - r) * z n|
            ≤ |-(r - 1) * z (n + 1)| + |(r ^ 2 - r) * z n| := abs_sub _ _
          _ = (r - 1) * |z (n + 1)| + (r ^ 2 - r) * |z n| := by rw [e1, e2]
      have hμ : (r - 1) * (8 / 5) + (r ^ 2 - r) ≤ (8 / 5) ^ 2 := by nlinarith
      show |z (n + 2)| ≤ C * (8 / 5) ^ (n + 2)
      calc |z (n + 2)| ≤ (r - 1) * |z (n + 1)| + (r ^ 2 - r) * |z n| := key
        _ ≤ (r - 1) * (C * (8 / 5) ^ (n + 1)) + (r ^ 2 - r) * (C * (8 / 5) ^ n) := by
          gcongr
          · exact ih.2
          · exact ih.1
        _ = C * (8 / 5) ^ n * ((r - 1) * (8 / 5) + (r ^ 2 - r)) := by ring
        _ ≤ C * (8 / 5) ^ n * (8 / 5) ^ 2 := by gcongr
        _ = C * (8 / 5) ^ (n + 2) := by ring
  -- the eigen-functional grows exactly like r^n
  set L0 : ℝ := (r ^ 2 - r) * v 0 + (r - 1) * v 1 + v 2 with hL0
  have hL : ∀ n, (r ^ 2 - r) * v n + (r - 1) * v (n + 1) + v (n + 2) = L0 * r ^ n := by
    intro n
    induction n with
    | zero => simp [hL0]
    | succ n ih =>
      have step : (r ^ 2 - r) * v (n + 1) + (r - 1) * v (n + 2) + v (n + 3) =
          r * ((r ^ 2 - r) * v n + (r - 1) * v (n + 1) + v (n + 2)) := by
        rw [hrec n]
        linear_combination (-(v n)) * hr
      show (r ^ 2 - r) * v (n + 1) + (r - 1) * v (n + 2) + v (n + 3) = L0 * r ^ (n + 1)
      rw [step, ih]
      ring
  refine ⟨C * (2 * r - 1 + 8 / 5) / (3 * r ^ 2 - 2 * r), fun n => ?_⟩
  have hdec : (3 * r ^ 2 - 2 * r) * (v n - L0 / (3 * r ^ 2 - 2 * r) * r ^ n) =
      -((2 * r - 1) * z n) - z (n + 1) := by
    have h := hL n
    have hz0 : z n = v (n + 1) - r * v n := rfl
    have hz1 : z (n + 1) = v (n + 2) - r * v (n + 1) := rfl
    have hq : L0 / (3 * r ^ 2 - 2 * r) * (3 * r ^ 2 - 2 * r) = L0 := div_mul_cancel₀ L0 hrc.ne'
    rw [hz0, hz1]
    linear_combination h - r ^ n * hq
  have hb := hzb n
  have hp : (0 : ℝ) ≤ (8 / 5) ^ n := by positivity
  have habs : |(3 * r ^ 2 - 2 * r) * (v n - L0 / (3 * r ^ 2 - 2 * r) * r ^ n)| ≤
      C * (2 * r - 1 + 8 / 5) * (8 / 5) ^ n := by
    rw [hdec]
    have e1 : |(2 * r - 1) * z n| = (2 * r - 1) * |z n| := by
      rw [abs_mul, abs_of_pos (by linarith)]
    calc |-((2 * r - 1) * z n) - z (n + 1)| ≤ |-((2 * r - 1) * z n)| + |z (n + 1)| := abs_sub _ _
      _ = (2 * r - 1) * |z n| + |z (n + 1)| := by rw [abs_neg, e1]
      _ ≤ (2 * r - 1) * (C * (8 / 5) ^ n) + C * (8 / 5) ^ (n + 1) := by
        gcongr
        · linarith
        · exact hb.1
        · exact hb.2
      _ = C * (2 * r - 1 + 8 / 5) * (8 / 5) ^ n := by ring
  rw [abs_mul, abs_of_pos hrc] at habs
  have e : C * (2 * r - 1 + 8 / 5) / (3 * r ^ 2 - 2 * r) * (8 / 5) ^ n =
      C * (2 * r - 1 + 8 / 5) * (8 / 5) ^ n / (3 * r ^ 2 - 2 * r) := by ring
  rw [e, le_div_iff₀ hrc, mul_comm]
  exact habs

/-- The constant of the conjectured asymptotic formula, as an element of `ℚ(r)`. -/
lemma kConst_eq {r : ℝ} (hr : r ^ 3 - r ^ 2 - 2 = 0) :
    OMA.S_oeis_a338089.kConst = 85 / 58 + 81 / 116 * r + 67 / 58 * r ^ 2 := by
  obtain ⟨hr1, hr2⟩ := r_bounds hr
  have hs87 : Real.sqrt 87 ^ 2 = 87 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 87 := Real.sqrt_nonneg _
  have hs10 : Real.sqrt 87 < 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hApos : (0 : ℝ) < 310451786 - 3203949 * Real.sqrt 87 := by nlinarith
  have hBpos : (0 : ℝ) < 310451786 + 3203949 * Real.sqrt 87 := by positivity
  set X : ℝ := (310451786 - 3203949 * Real.sqrt 87) ^ ((1 : ℝ) / 3) with hX
  set Y : ℝ := (310451786 + 3203949 * Real.sqrt 87) ^ ((1 : ℝ) / 3) with hY
  have hX3 : X ^ 3 = 310451786 - 3203949 * Real.sqrt 87 := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hApos.le]
    norm_num
  have hY3 : Y ^ 3 = 310451786 + 3203949 * Real.sqrt 87 := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]
    norm_num
  have hX0 : 0 < X := Real.rpow_pos_of_pos hApos _
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hBpos _
  have hXY : X * Y = 457069 := by
    have h3 : (X * Y) ^ 3 = (457069 : ℝ) ^ 3 := by
      rw [mul_pow, hX3, hY3]
      linear_combination (-(3203949 : ℝ) ^ 2) * hs87
    have hXY0 : 0 ≤ X * Y := by positivity
    nlinarith [sq_nonneg (X * Y - 457069), sq_nonneg (X * Y + 457069)]
  have hs : (X + Y) ^ 3 - 1371207 * (X + Y) - 620903572 = 0 := by
    have e : (X + Y) ^ 3 = X ^ 3 + Y ^ 3 + 3 * (X * Y) * (X + Y) := by ring
    rw [e, hX3, hY3, hXY]
    ring
  have htc : (-215 + 243 * r + 402 * r ^ 2) ^ 3 - 1371207 * (-215 + 243 * r + 402 * r ^ 2)
      - 620903572 = 0 := by
    linear_combination
      (168016221 + 149752638 * r + 182774124 * r ^ 2 + 64964808 * r ^ 3) * hr
  have ht0 : 0 < -215 + 243 * r + 402 * r ^ 2 := by nlinarith
  have hst : X + Y = -215 + 243 * r + 402 * r ^ 2 := by
    have hsq : 4 * (X * Y) ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
    have hfac : (X + Y - (-215 + 243 * r + 402 * r ^ 2)) *
        ((X + Y) ^ 2 + (X + Y) * (-215 + 243 * r + 402 * r ^ 2) +
          (-215 + 243 * r + 402 * r ^ 2) ^ 2 - 1371207) = 0 := by
      linear_combination hs - htc
    have hpos : 0 < (X + Y) ^ 2 + (X + Y) * (-215 + 243 * r + 402 * r ^ 2) +
        (-215 + 243 * r + 402 * r ^ 2) ^ 2 - 1371207 := by
      nlinarith [mul_pos (add_pos hX0 hY0) ht0, sq_nonneg (-215 + 243 * r + 402 * r ^ 2)]
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  show (725 + X + Y) / 348 = _
  rw [add_assoc, hst]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338089.main := by
  intro h1 h2
  obtain ⟨h5, h6, h7⟩ := h2
  refine ⟨fun n hn => ?_, fun r hr => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have e1 := h1 (m + 10) (by omega)
    have e2 := h1 (m + 8) (by omega)
    simp only [show m + 10 - 1 = m + 9 by omega, show m + 10 - 3 = m + 7 by omega,
      show m + 8 - 1 = m + 7 by omega, show m + 8 - 3 = m + 5 by omega] at e1 e2
    simp only [show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega,
      show m + 10 - 3 = m + 7 by omega, show m + 10 - 5 = m + 5 by omega]
    have e3 : ((-1 : ℤ)) ^ (m + 10) = (-1) ^ (m + 8) := by ring
    linarith
  · obtain ⟨hr1, hr2⟩ := r_bounds hr
    -- the real sequence and its recurrence from n = 8 on
    have hrecu : ∀ m : ℕ, (OMA.S_oeis_a338089.a (m + 8) : ℝ) =
        OMA.S_oeis_a338089.a (m + 7) + 2 * OMA.S_oeis_a338089.a (m + 5) + 16 + (-1) ^ (m + 8) := by
      intro m
      have e := h1 (m + 8) (by omega)
      simp only [show m + 8 - 1 = m + 7 by omega, show m + 8 - 3 = m + 5 by omega] at e
      have e' := congrArg (fun x : ℤ => (x : ℝ)) e
      push_cast at e'
      exact e'
    -- the homogeneous sequence
    let v : ℕ → ℝ := fun m => (OMA.S_oeis_a338089.a (m + 5) : ℝ) + 8 + (-1) ^ m / 4
    have hv : ∀ m, v (m + 3) = v (m + 2) + 2 * v m := by
      intro m
      show (OMA.S_oeis_a338089.a (m + 8) : ℝ) + 8 + (-1) ^ (m + 3) / 4 =
        ((OMA.S_oeis_a338089.a (m + 7) : ℝ) + 8 + (-1) ^ (m + 2) / 4) +
          2 * ((OMA.S_oeis_a338089.a (m + 5) : ℝ) + 8 + (-1) ^ m / 4)
      rw [hrecu m]
      ring
    obtain ⟨C, hC⟩ := hom_bound v hr hv
    have hv0 : v 0 = 333 / 4 := by
      show (OMA.S_oeis_a338089.a 5 : ℝ) + 8 + (-1) ^ 0 / 4 = 333 / 4
      rw [h5]; norm_num
    have hv1 : v 1 = 567 / 4 := by
      show (OMA.S_oeis_a338089.a 6 : ℝ) + 8 + (-1) ^ 1 / 4 = 567 / 4
      rw [h6]; norm_num
    have hv2 : v 2 = 965 / 4 := by
      show (OMA.S_oeis_a338089.a 7 : ℝ) + 8 + (-1) ^ 2 / 4 = 965 / 4
      rw [h7]; norm_num
    have hrc : 0 < 3 * r ^ 2 - 2 * r := by nlinarith
    have hc : ((r ^ 2 - r) * v 0 + (r - 1) * v 1 + v 2) / (3 * r ^ 2 - 2 * r) =
        OMA.S_oeis_a338089.kConst * r ^ 5 := by
      rw [kConst_eq hr, hv0, hv1, hv2, div_eq_iff hrc.ne']
      linear_combination
        (-199 / 4 - 117 / 4 * r - 67 / 4 * r ^ 2 - 41 / 4 * r ^ 3 - 25 / 4 * r ^ 4
          - 13 / 4 * r ^ 5 - 201 / 58 * r ^ 6) * hr
    rw [hc] at hC
    have hk : OMA.S_oeis_a338089.kConst ≠ 0 := by
      rw [kConst_eq hr]
      positivity
    -- |a n - kConst r^n| ≤ (C + 9) (8/5)^n for n ≥ 5
    have hbound : ∀ n, 5 ≤ n →
        |(OMA.S_oeis_a338089.a n : ℝ) - OMA.S_oeis_a338089.kConst * r ^ n| ≤ (C + 9) * (8 / 5) ^ n := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have h := hC m
      have hpm : (1 : ℝ) ≤ (8 / 5) ^ m := one_le_pow₀ (by norm_num)
      have hmono : ((8 : ℝ) / 5) ^ m ≤ (8 / 5) ^ (m + 5) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hsign : |((-1 : ℝ)) ^ m| = 1 := by simp
      have eq : (OMA.S_oeis_a338089.a (m + 5) : ℝ) - OMA.S_oeis_a338089.kConst * r ^ (m + 5) =
          (v m - OMA.S_oeis_a338089.kConst * r ^ 5 * r ^ m) - 8 - (-1) ^ m / 4 := by
        show _ = ((OMA.S_oeis_a338089.a (m + 5) : ℝ) + 8 + (-1) ^ m / 4 -
          OMA.S_oeis_a338089.kConst * r ^ 5 * r ^ m) - 8 - (-1) ^ m / 4
        ring
      rw [eq]
      have hC0 : 0 ≤ C := by
        have := (abs_nonneg _).trans h
        have hp : (0 : ℝ) < (8 / 5) ^ m := by positivity
        nlinarith
      calc |(v m - OMA.S_oeis_a338089.kConst * r ^ 5 * r ^ m) - 8 - (-1) ^ m / 4|
          ≤ |v m - OMA.S_oeis_a338089.kConst * r ^ 5 * r ^ m| + 8 + 1 / 4 := by
            have := abs_sub (v m - OMA.S_oeis_a338089.kConst * r ^ 5 * r ^ m - 8) ((-1 : ℝ) ^ m / 4)
            have h8 := abs_sub (v m - OMA.S_oeis_a338089.kConst * r ^ 5 * r ^ m) (8 : ℝ)
            rw [abs_div, hsign] at this
            norm_num at this h8 ⊢
            linarith
        _ ≤ C * (8 / 5) ^ m + 9 * (8 / 5) ^ m := by linarith
        _ = (C + 9) * (8 / 5) ^ m := by ring
        _ ≤ (C + 9) * (8 / 5) ^ (m + 5) := mul_le_mul_of_nonneg_left hmono (by linarith)
    show ((fun n : ℕ => (OMA.S_oeis_a338089.a n : ℝ)) - fun n => OMA.S_oeis_a338089.kConst * r ^ n)
      =o[atTop] fun n => OMA.S_oeis_a338089.kConst * r ^ n
    have hO : ((fun n : ℕ => (OMA.S_oeis_a338089.a n : ℝ)) -
        fun n => OMA.S_oeis_a338089.kConst * r ^ n) =O[atTop] fun n : ℕ => ((8 : ℝ) / 5) ^ n := by
      apply IsBigO.of_bound (C + 9)
      filter_upwards [eventually_ge_atTop 5] with n hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (8 / 5) ^ n)]
      exact hbound n hn
    have ho : (fun n : ℕ => ((8 : ℝ) / 5) ^ n) =o[atTop] fun n => r ^ n :=
      isLittleO_pow_pow_of_lt_left (by norm_num) (by linarith)
    have hO2 : (fun n : ℕ => r ^ n) =O[atTop] fun n => OMA.S_oeis_a338089.kConst * r ^ n := by
      apply IsBigO.of_bound (1 / |OMA.S_oeis_a338089.kConst|)
      filter_upwards with n
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, ← mul_assoc, one_div,
        inv_mul_cancel₀ (abs_ne_zero.mpr hk), one_mul]
    exact (hO.trans_isLittleO ho).trans_isBigO hO2

end OMA.R_oeis_a338089_R1
