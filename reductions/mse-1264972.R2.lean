import OMAStatements.S_mse_1264972

/-!
# Niven's `π²` irrationality and Euler-digamma `[0, 1]` integral reduction for `mse-1264972`

Reduction `mse-1264972.R2` — Credit: @eoin-or

We establish a complex-free reduction of the reciprocal quadratic series rationality problem
$$\sum_{n=0}^{\infty} \frac{1}{n^2 + 2an + b} \in \mathbb{Q}
  \iff \exists k \in \mathbb{N}^+,\; a^2 - b = k^2$$
for positive integers $a, b > 0$, proving four components unconditionally in Lean:

1. **`irrational_pi_sq` (`Irrational (Real.pi ^ 2)`)**: Formalized from scratch via Niven's 1947
   polynomial-integral method on $[0, 1]$ using $P_n(X) = X^n (1 - X)^n \in \mathbb{Z}[X]$ and the
   telescoping second-order operator $q F'' + p F = p^{n+1} P_n$. Unlike `R1` (which deduced
   $\pi^2 / 6 \notin \mathbb{Q}$ from Nesterenko's modular-forms theorem), this closes the entire
   zero-discriminant Basel-tail regime $a^2 = b$ unconditionally.
2. **`square_rational`**: Proves the $(\Leftarrow)$ direction unconditionally by telescoping partial
   fractions when $a^2 - b = k^2$ ($k > 0$).
3. **`neg_euler_hasSum`**: Proves that for $m = b - a^2 > 0$, the canonical shifted series
   $\sum_{n=0}^\infty \frac{1}{(n + 2)^2 + m}$ equals the uniformly bounded oscillatory Euler-Mellin
   integral $\int_0^1 \frac{t \sin(-\sqrt{m} \log t)}{\sqrt{m} (1 - t)} \, dt$ on $[0, 1]$.
4. **`pos_euler_hasSum`**: Proves that for nonsquare $m = a^2 - b > 0$ with canonical shift
   $s_m = \lfloor \sqrt{m} \rfloor + 3$ (so both exponents $\alpha = \lfloor \sqrt{m} \rfloor + 2 - \sqrt{m}$
   and $\beta = \lfloor \sqrt{m} \rfloor + 2 + \sqrt{m}$ exceed $1$), the canonical shifted series
   $\sum_{n=0}^\infty \frac{1}{(n + s_m)^2 - m}$ equals the uniformly bounded positive Euler-digamma
   integral $\int_0^1 \frac{t^\alpha - t^\beta}{2 \sqrt{m} (1 - t)} \, dt$ on $[0, 1]$ (following
   Adhikari-Saradha-Shorey-Tijdeman 2001 and Murty-Saradha 2007).

Finite rational prefix shifts reduce all $(a, b)$ in the two nonzero non-square discriminant regimes
to `H1` (known via Nesterenko 1996, Corollary 6, and strictly weaker than `R1.H1`) and `H2` (the open
positive nonsquare Euler-digamma irrationality problem).
-/

namespace OMA.R_mse_1264972_R2

open scoped Nat Polynomial
open Polynomial Finset Filter Topology MeasureTheory intervalIntegral

/- Section 1: Unconditional proof of `Irrational (Real.pi ^ 2)` via Niven's polynomial method. -/

lemma factorial_dvd_eval_iterate_derivative (n k : ℕ) (P q : ℤ[X]) (c : ℤ)
    (hqc : q.eval c = 0) (hdvd : q ^ n ∣ P) :
    (n ! : ℤ) ∣ (Polynomial.derivative^[k] P).eval c := by
  rcases lt_or_ge k n with hlt | hge
  · obtain ⟨R, hR⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd k hdvd
    have hpos : n - k ≠ 0 := by omega
    have hev : (Polynomial.derivative^[k] P).eval c = 0 := by
      rw [hR, eval_mul, eval_pow, hqc, zero_pow hpos, zero_mul]
    rw [hev]
    exact dvd_zero _
  · rw [iterate_derivative_eq_factorial_smul_sum P k, nsmul_eq_mul, eval_mul, eval_natCast]
    exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial hge)) _

lemma niven_endpoints_dvd (n j : ℕ) :
    let P : ℤ[X] := X ^ n * (1 - X) ^ n
    (n ! : ℤ) ∣ (Polynomial.derivative^[2 * j] P).eval 0 ∧
      (n ! : ℤ) ∣ (Polynomial.derivative^[2 * j] P).eval 1 := by
  dsimp only
  constructor
  · exact factorial_dvd_eval_iterate_derivative n (2 * j) _ X 0 eval_X
      (dvd_mul_right (X ^ n) ((1 - X) ^ n))
  · exact factorial_dvd_eval_iterate_derivative n (2 * j) _ (1 - X) 1 (by simp)
      (dvd_mul_left ((1 - X) ^ n) (X ^ n))

theorem irrational_pi_sq : Irrational (Real.pi ^ 2) := by
  rw [Irrational]
  rintro ⟨r, hr⟩
  have hpos_r : (0 : ℝ) < (r : ℝ) := by
    rw [hr]
    positivity
  have hpos_q : (0 : ℚ) < r := by exact_mod_cast hpos_r
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hpos_q
  let p : ℕ := r.num.natAbs
  let q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  have hp_int : (p : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
  have hp_pos : 0 < p := by omega
  have hpq : (q : ℝ) * Real.pi ^ 2 = (p : ℝ) := by
    have h1 : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
    have h2 : (r.num : ℝ) = (p : ℝ) := by exact_mod_cast hp_int.symm
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    dsimp [q] at hq_ne ⊢
    rw [← hr, h1, h2]
    field_simp [hq_ne]
  have htend : Tendsto (fun n : ℕ => Real.pi * ((p : ℝ) ^ n / (n ! : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop (p : ℝ)).const_mul Real.pi
  obtain ⟨n, hn_lt⟩ := (htend.eventually_lt_const one_pos).exists
  let PZ : ℤ[X] := X ^ n * (1 - X) ^ n
  let FZ : ℤ[X] := ∑ j ∈ range (n + 1),
    C ((-1 : ℤ) ^ j * (p : ℤ) ^ (n - j) * (q : ℤ) ^ j) * (Polynomial.derivative^[2 * j] PZ)
  let FR : ℝ[X] := FZ.map (Int.castRingHom ℝ)
  have hdvd_sum : (n ! : ℤ) ∣ FZ.eval 0 + FZ.eval 1 := by
    dsimp [FZ]
    simp only [eval_finsetSum, eval_mul, eval_C, ← sum_add_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    rw [← mul_add]
    obtain ⟨h0, h1⟩ := niven_endpoints_dvd n j
    exact dvd_mul_of_dvd_right (dvd_add h0 h1) _
  obtain ⟨z, hz⟩ := hdvd_sum
  have hdeg : PZ.natDegree ≤ 2 * n := by
    calc PZ.natDegree ≤ (X ^ n : ℤ[X]).natDegree + ((1 - X) ^ n : ℤ[X]).natDegree := natDegree_mul_le
      _ ≤ n + n * (1 - X : ℤ[X]).natDegree := by
          gcongr
          · exact natDegree_X_pow_le n
          · exact natDegree_pow_le
      _ ≤ n + n * 1 := by
          gcongr
          exact (natDegree_sub_le 1 X).trans (by simp)
      _ = 2 * n := by omega
  have hvanish : Polynomial.derivative^[2 * n + 2] PZ = 0 :=
    iterate_derivative_eq_zero (by omega)
  have htele_Z : C (q : ℤ) * Polynomial.derivative (Polynomial.derivative FZ) + C (p : ℤ) * FZ =
      C ((p : ℤ) ^ (n + 1)) * PZ := by
    dsimp [FZ]
    rw [derivative_sum, derivative_sum, mul_sum, mul_sum]
    have hterm1 : ∀ j ∈ range (n + 1),
        C (q : ℤ) * Polynomial.derivative (Polynomial.derivative
          (C ((-1 : ℤ) ^ j * (p : ℤ) ^ (n - j) * (q : ℤ) ^ j) *
            (Polynomial.derivative^[2 * j] PZ))) =
        -(C ((-1 : ℤ) ^ (j + 1) * (p : ℤ) ^ (n - j) * (q : ℤ) ^ (j + 1)) *
          (Polynomial.derivative^[2 * (j + 1)] PZ)) := by
      intro j _
      rw [derivative_C_mul, derivative_C_mul, ← mul_assoc, ← C_mul]
      have hiter : Polynomial.derivative (Polynomial.derivative (Polynomial.derivative^[2 * j] PZ)) =
          Polynomial.derivative^[2 * (j + 1)] PZ := by
        rw [show 2 * (j + 1) = (2 * j).succ.succ by omega,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [hiter, ← neg_mul, ← C_neg]
      congr 1
      rw [pow_succ (-1 : ℤ) j, pow_succ (q : ℤ) j]
      ring
    rw [Finset.sum_congr rfl hterm1, sum_neg_distrib, sum_range_succ _ n]
    have htop : C ((-1 : ℤ) ^ (n + 1) * (p : ℤ) ^ (n - n) * (q : ℤ) ^ (n + 1)) *
        (Polynomial.derivative^[2 * (n + 1)] PZ) = 0 := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, hvanish, mul_zero]
    rw [htop, add_zero]
    conv_lhs => rhs; rw [sum_range_succ' _ n]
    simp only [pow_zero, one_mul, mul_one, mul_zero, Nat.sub_zero, Function.iterate_zero_apply,
      ← mul_assoc, ← C_mul]
    have hmatch : ∑ k ∈ range n,
        C ((p : ℤ) * (-1 : ℤ) ^ (k + 1) * (p : ℤ) ^ (n - (k + 1)) * (q : ℤ) ^ (k + 1)) *
          (Polynomial.derivative^[2 * (k + 1)] PZ) =
      ∑ j ∈ range n,
        C ((-1 : ℤ) ^ (j + 1) * (p : ℤ) ^ (n - j) * (q : ℤ) ^ (j + 1)) *
          (Polynomial.derivative^[2 * (j + 1)] PZ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := mem_range.mp hk
      have hp_pow : (p : ℤ) * (p : ℤ) ^ (n - (k + 1)) = (p : ℤ) ^ (n - k) := by
        rw [← pow_succ', show n - (k + 1) + 1 = n - k by omega]
      congr 2
      linear_combination ((-1 : ℤ) ^ (k + 1) * (q : ℤ) ^ (k + 1)) * hp_pow
    rw [hmatch, show (p : ℤ) * (p : ℤ) ^ n = (p : ℤ) ^ (n + 1) from (pow_succ' _ _).symm]
    abel
  have htele_R (x : ℝ) :
      FR.derivative.derivative.eval x + Real.pi ^ 2 * FR.eval x =
        Real.pi ^ 2 * (p : ℝ) ^ n * (x ^ n * (1 - x) ^ n) := by
    have hm := congrArg (fun Q : ℤ[X] => (Q.map (Int.castRingHom ℝ)).eval x) htele_Z
    dsimp [PZ] at hm
    simp only [Polynomial.map_add, Polynomial.map_mul, eq_intCast,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_intCast, ← derivative_map, eval_add, eval_mul, eval_pow,
      eval_sub, eval_one, eval_X, eval_intCast] at hm
    push_cast at hm
    change (q : ℝ) * FR.derivative.derivative.eval x + (p : ℝ) * FR.eval x =
      (p : ℝ) ^ (n + 1) * (x ^ n * (1 - x) ^ n) at hm
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hq_ne
    calc (q : ℝ) * (FR.derivative.derivative.eval x + Real.pi ^ 2 * FR.eval x)
        = (q : ℝ) * FR.derivative.derivative.eval x + ((q : ℝ) * Real.pi ^ 2) * FR.eval x := by ring
      _ = (q : ℝ) * FR.derivative.derivative.eval x + (p : ℝ) * FR.eval x := by rw [hpq]
      _ = (p : ℝ) ^ (n + 1) * (x ^ n * (1 - x) ^ n) := hm
      _ = ((q : ℝ) * Real.pi ^ 2) * (p : ℝ) ^ n * (x ^ n * (1 - x) ^ n) := by rw [hpq]; ring
      _ = (q : ℝ) * (Real.pi ^ 2 * (p : ℝ) ^ n * (x ^ n * (1 - x) ^ n)) := by ring
  let G : ℝ → ℝ := fun x =>
    FR.derivative.eval x * Real.sin (Real.pi * x) - Real.pi * FR.eval x * Real.cos (Real.pi * x)
  let g : ℝ → ℝ := fun x =>
    Real.pi ^ 2 * (p : ℝ) ^ n * (x ^ n * (1 - x) ^ n * Real.sin (Real.pi * x))
  have hderivG : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g x) x := by
    intro x _
    have h1 := FR.derivative.hasDerivAt x
    have h2 := FR.hasDerivAt x
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
        (Real.cos (Real.pi * x) * Real.pi) x := hlin.sin
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
        (-Real.sin (Real.pi * x) * Real.pi) x := hlin.cos
    have hd := (h1.mul hsin).sub ((h2.const_mul Real.pi).mul hcos)
    refine hd.congr_deriv ?_
    dsimp [g]
    linear_combination Real.sin (Real.pi * x) * htele_R x
  have hint_g : IntervalIntegrable g volume 0 1 :=
    (by fun_prop : Continuous g).intervalIntegrable 0 1
  have hftc : ∫ x in (0 : ℝ)..1, g x = G 1 - G 0 :=
    integral_eq_sub_of_hasDerivAt hderivG hint_g
  have hev0 : FR.eval 0 = ((FZ.eval 0 : ℤ) : ℝ) := by
    dsimp [FR]
    have h := FZ.eval₂_hom (Int.castRingHom ℝ) (0 : ℤ)
    simpa only [eval_map, eq_intCast, Int.cast_zero] using h
  have hev1 : FR.eval 1 = ((FZ.eval 1 : ℤ) : ℝ) := by
    dsimp [FR]
    have h := FZ.eval₂_hom (Int.castRingHom ℝ) (1 : ℤ)
    simpa only [eval_map, eq_intCast, Int.cast_one] using h
  have hG_diff : G 1 - G 0 = Real.pi * ((FZ.eval 0 + FZ.eval 1 : ℤ) : ℝ) := by
    dsimp [G]
    rw [mul_one, mul_zero, Real.sin_pi, Real.sin_zero, Real.cos_pi, Real.cos_zero, hev0, hev1]
    push_cast
    ring
  let I : ℝ := ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * Real.sin (Real.pi * x)
  have hg_eq : ∫ x in (0 : ℝ)..1, g x = Real.pi ^ 2 * (p : ℝ) ^ n * I := by
    dsimp [g, I]
    exact intervalIntegral.integral_const_mul _ _
  have hz_eq : Real.pi * ((p : ℝ) ^ n / (n ! : ℝ)) * I = (z : ℝ) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hfac_ne : (n ! : ℝ) ≠ 0 := by positivity
    have hcomb : Real.pi * (p : ℝ) ^ n * I = (n ! : ℝ) * (z : ℝ) := by
      apply mul_left_cancel₀ hpi_ne
      calc Real.pi * (Real.pi * (p : ℝ) ^ n * I)
          = Real.pi ^ 2 * (p : ℝ) ^ n * I := by ring
        _ = Real.pi * ((n ! : ℝ) * (z : ℝ)) := by
            rw [← hg_eq, hftc, hG_diff, hz]
            push_cast
            ring
    field_simp [hfac_ne]
    linear_combination hcomb
  have hI_pos : 0 < I := by
    dsimp [I]
    refine integral_pos zero_lt_one (by fun_prop) ?_ ⟨1 / 2, by norm_num, ?_⟩
    · intro x hx
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      have hsin0 : 0 ≤ Real.sin (Real.pi * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx0)
          (mul_le_of_le_one_right Real.pi_pos.le hx.2)
      positivity
    · have hsin_half : Real.sin (Real.pi * (1 / 2)) = 1 := by
        rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      rw [hsin_half]
      norm_num
  have hI_le_one : I ≤ 1 := by
    dsimp [I]
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ n * (1 - x) ^ n * Real.sin (Real.pi * x) ≤ 1 := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x ≤ 1 := hx.2
      have h1x0 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have h1x1 : 1 - x ≤ 1 := by linarith
      have hsin0 : 0 ≤ Real.sin (Real.pi * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx0)
          (mul_le_of_le_one_right Real.pi_pos.le hx1)
      have hsin1 : Real.sin (Real.pi * x) ≤ 1 := Real.sin_le_one _
      calc x ^ n * (1 - x) ^ n * Real.sin (Real.pi * x)
          ≤ 1 * 1 * 1 := by
            gcongr
            · exact pow_le_one₀ hx0 hx1
            · exact pow_le_one₀ h1x0 h1x1
        _ = 1 := by norm_num
    calc ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * Real.sin (Real.pi * x)
        ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          integral_mono_on zero_le_one ((by fun_prop : Continuous _).intervalIntegrable 0 1)
            intervalIntegrable_const hle
      _ = 1 := by simp
  have hz_pos : (0 : ℝ) < (z : ℝ) := by
    rw [← hz_eq]
    positivity
  have hz_lt_one : (z : ℝ) < 1 := by
    rw [← hz_eq]
    calc Real.pi * ((p : ℝ) ^ n / (n ! : ℝ)) * I
        ≤ Real.pi * ((p : ℝ) ^ n / (n ! : ℝ)) * 1 := by gcongr
      _ = Real.pi * ((p : ℝ) ^ n / (n ! : ℝ)) := mul_one _
      _ < 1 := hn_lt
  have hz0 : 0 < z := by exact_mod_cast hz_pos
  have hz1 : z < 1 := by exact_mod_cast hz_lt_one
  omega

/- Section 2: Unconditional telescoping `(⇐)` and zero-discriminant Basel contradiction. -/

lemma adjacent_hasSum (u : ℕ) (hu : 0 < u) :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + u) - (1 : ℝ) / ((n : ℝ) + u + 1))
      ((1 : ℝ) / (u : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n =>
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))]
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + u)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat u)
  have hstep (N : ℕ) :
      ∑ n ∈ range N, ((1 : ℝ) / ((n : ℝ) + u) - (1 : ℝ) / ((n : ℝ) + u + 1)) =
        (1 : ℝ) / (u : ℝ) - (1 : ℝ) / ((N : ℝ) + u) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  simp_rw [hstep]
  simpa using (tendsto_const_nhds (x := (1 : ℝ) / (u : ℝ))).sub hlim

lemma telescope_hasSum (u : ℕ) (hu : 0 < u) (l : ℕ) :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + u) - (1 : ℝ) / ((n : ℝ) + u + l))
      (((∑ j ∈ range l, (1 : ℚ) / ((u : ℚ) + j)) : ℚ) : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := ih.add (adjacent_hasSum (u + l) (by omega))
    convert h using 1
    · ext n
      push_cast
      ring
    · rw [sum_range_succ]
      push_cast
      rfl

theorem square_rational {a b k : ℕ} (hb : 0 < b) (hk : 0 < k)
    (hd : (a : ℤ) ^ 2 - (b : ℤ) = (k : ℤ) ^ 2) :
    ∃ q : ℚ, HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2 + 2 * (a : ℝ) * (n : ℝ) + (b : ℝ)))
      (q : ℝ) := by
  have hka : k < a := by
    by_contra! hle
    have hle' : (a : ℤ) ≤ (k : ℤ) := by exact_mod_cast hle
    have hb' : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
    nlinarith
  let u : ℕ := a - k
  have hu : 0 < u := by omega
  have huk : (u : ℝ) + (k : ℝ) = (a : ℝ) := by exact_mod_cast (show u + k = a by omega)
  have hdR : (a : ℝ) ^ 2 - (b : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast hd
  refine ⟨((1 : ℚ) / (2 * (k : ℚ))) * ∑ j ∈ range (2 * k), (1 : ℚ) / ((u : ℚ) + j), ?_⟩
  have h := (telescope_hasSum u hu (2 * k)).mul_left ((1 : ℝ) / (2 * (k : ℝ)))
  have hfun : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2 + 2 * (a : ℝ) * (n : ℝ) + (b : ℝ))) =
      fun n : ℕ => ((1 : ℝ) / (2 * (k : ℝ))) *
        ((1 : ℝ) / ((n : ℝ) + (u : ℝ)) - (1 : ℝ) / ((n : ℝ) + (u : ℝ) + (2 * k : ℕ))) := by
    funext n
    have hden : (n : ℝ) ^ 2 + 2 * (a : ℝ) * (n : ℝ) + (b : ℝ) =
        ((n : ℝ) + (u : ℝ)) * ((n : ℝ) + (u : ℝ) + 2 * (k : ℝ)) := by
      linear_combination -(2 * (n : ℝ) + (a : ℝ) + (u : ℝ) + (k : ℝ)) * huk - hdR
    push_cast
    rw [hden]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hu1 : (n : ℝ) + (u : ℝ) ≠ 0 := by positivity
    have hu2 : (n : ℝ) + (u : ℝ) + 2 * (k : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne, hu1, hu2]
    ring
  have hval : (((((1 : ℚ) / (2 * (k : ℚ))) * ∑ j ∈ range (2 * k), (1 : ℚ) / ((u : ℚ) + j)) : ℚ) : ℝ) =
      ((1 : ℝ) / (2 * (k : ℝ))) * (((∑ j ∈ range (2 * k), (1 : ℚ) / ((u : ℚ) + j)) : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hfun, hval]
  exact h

theorem zero_discriminant_false {a b : ℕ} (hzero : (a : ℤ) ^ 2 - (b : ℤ) = 0) {q : ℚ}
    (hs : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2 + 2 * (a : ℝ) * (n : ℝ) + (b : ℝ)))
      (q : ℝ)) : False := by
  have hdR : (a : ℝ) ^ 2 - (b : ℝ) = 0 := by exact_mod_cast hzero
  let f : ℕ → ℚ := fun j => 1 / (j : ℚ) ^ 2
  have hfun1 : (fun n : ℕ => (f (n + a) : ℝ)) =
      fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2 + 2 * (a : ℝ) * (n : ℝ) + (b : ℝ)) := by
    funext n
    dsimp [f]
    push_cast
    congr 1
    linear_combination hdR
  have htail : HasSum (fun n : ℕ => (f (n + a) : ℝ)) (q : ℝ) := hfun1.symm ▸ hs
  have hfun2 : (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) = fun j : ℕ => (f j : ℝ) := by
    funext j
    dsimp [f]
    push_cast
    rfl
  have hfull : HasSum (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2)
      ((q : ℝ) + ∑ j ∈ range a, (f j : ℝ)) := by
    rw [hfun2]
    exact (hasSum_nat_add_iff a (f := fun j : ℕ => (f j : ℝ))).mp htail
  have heq : Real.pi ^ 2 / 6 = (q : ℝ) + ∑ j ∈ range a, (f j : ℝ) :=
    hasSum_zeta_two.unique hfull
  exact irrational_pi_sq ⟨6 * (q + ∑ j ∈ range a, f j), by push_cast; linarith⟩

/- Section 3: Negative-discriminant Euler-Mellin `[0, 1]` integral representation. -/

lemma neg_term_integral (m k : ℕ) (hm : 0 < m) :
    ∫ t in (0 : ℝ)..1,
      t ^ (k + 1) * Real.sin (-Real.sqrt m * Real.log t) / Real.sqrt m =
        (1 : ℝ) / (((k : ℝ) + 2) ^ 2 + (m : ℝ)) := by
  let ω : ℝ := Real.sqrt m
  let p : ℝ := (k : ℝ) + 2
  let D : ℝ := p ^ 2 + (m : ℝ)
  have hω : 0 < ω := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hω2 : ω ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hp : 0 < p := by positivity
  have hD : 0 < D := by positivity
  let A : ℝ → ℝ := fun t =>
    t ^ (k + 2) / (ω * D) * (p * Real.sin (-ω * Real.log t) + ω * Real.cos (-ω * Real.log t))
  let g : ℝ → ℝ := fun t => t ^ (k + 1) * Real.sin (-ω * Real.log t) / ω
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (g t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hf1 : HasDerivAt (fun x : ℝ => x ^ (k + 2) / (ω * D))
        (((k + 2 : ℕ) : ℝ) * t ^ (k + 1) / (ω * D)) t := by
      simpa using (hasDerivAt_pow (k + 2) t).div_const (ω * D)
    have hfθ : HasDerivAt (fun x : ℝ => -ω * Real.log x) (-ω * t⁻¹) t := by
      simpa using (Real.hasDerivAt_log ht0.ne').const_mul (-ω)
    have hsin : HasDerivAt (fun x : ℝ => p * Real.sin (-ω * Real.log x))
        (p * (Real.cos (-ω * Real.log t) * (-ω * t⁻¹))) t := hfθ.sin.const_mul p
    have hcos : HasDerivAt (fun x : ℝ => ω * Real.cos (-ω * Real.log x))
        (ω * (-Real.sin (-ω * Real.log t) * (-ω * t⁻¹))) t := hfθ.cos.const_mul ω
    refine (hf1.mul (hsin.add hcos)).congr_deriv ?_
    dsimp [g, D]
    have hkp : ((k + 2 : ℕ) : ℝ) = p := by dsimp [p]; push_cast; ring
    have htpow : t ^ (k + 2) = t ^ (k + 1) * t := pow_succ t (k + 1)
    rw [hkp, htpow]
    field_simp [ht0.ne', hω.ne', hD.ne']
    have harg : -(ω * Real.log t) = -ω * Real.log t := by ring
    simp only [harg]
    linear_combination Real.sin (-ω * Real.log t) * hω2
  have hint : IntervalIntegrable g volume 0 1 := by
    have hmeas : Measurable g := by dsimp [g]; fun_prop
    refine (intervalIntegrable_const (c := 1 / ω)).mono_fun' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    rw [Real.norm_eq_abs]
    dsimp [g]
    rw [abs_div, abs_mul, abs_of_pos hω, abs_pow, abs_of_nonneg ht0]
    have h1 : t ^ (k + 1) * |Real.sin (-ω * Real.log t)| ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ ht0 ht1) (abs_nonneg _) (Real.abs_sin_le_one _)
    exact div_le_div_of_nonneg_right h1 hω.le
  have ha : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    let B : ℝ → ℝ := fun t => |t| ^ (k + 2) / (ω * D) * (p + ω)
    have hB0 : Tendsto B (𝓝 0) (𝓝 0) := by
      have hc : Continuous B := by dsimp [B]; fun_prop
      simpa [B] using hc.tendsto 0
    refine squeeze_zero_norm ?_ (hB0.mono_left nhdsWithin_le_nhds)
    intro t
    rw [Real.norm_eq_abs]
    dsimp [A, B]
    rw [abs_mul, abs_div, abs_pow, abs_of_pos (mul_pos hω hD)]
    gcongr
    calc |p * Real.sin (-ω * Real.log t) + ω * Real.cos (-ω * Real.log t)|
        ≤ |p * Real.sin (-ω * Real.log t)| + |ω * Real.cos (-ω * Real.log t)| := abs_add_le _ _
      _ = p * |Real.sin (-ω * Real.log t)| + ω * |Real.cos (-ω * Real.log t)| := by
          rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hω]
      _ ≤ p * 1 + ω * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ = p + ω := by ring
  have hb : Tendsto A (𝓝[<] 1) (𝓝 ((1 : ℝ) / D)) := by
    have hcont1 : ContinuousAt A 1 := by
      dsimp [A]
      fun_prop (disch := norm_num)
    have hA1 : A 1 = (1 : ℝ) / D := by
      dsimp [A]
      rw [one_pow, Real.log_one, mul_zero, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add]
      field_simp [hω.ne', hD.ne']
    rw [← hA1]
    exact hcont1.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint ha hb
  simpa [g, D, p] using hftc

lemma neg_kernel_norm_le_one (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : t ∈ Set.uIoc (0 : ℝ) 1) :
    ‖t * Real.sin (-Real.sqrt m * Real.log t) / (Real.sqrt m * (1 - t))‖ ≤ 1 := by
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht0 : 0 < t := ht.1
  have hω : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp
  · have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hlog_neg : Real.log t < 0 := Real.log_neg ht0 ht1
    have hlog_bound : t * (-Real.log t) ≤ 1 - t := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
      rw [Real.log_inv] at hinv
      have hm_le := mul_le_mul_of_nonneg_left hinv ht0.le
      calc t * (-Real.log t) ≤ t * (t⁻¹ - 1) := hm_le
        _ = 1 - t := by field_simp [ht0.ne']
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht0, abs_of_pos (mul_pos hω h1t)]
    have hsin_le : |Real.sin (-Real.sqrt m * Real.log t)| ≤ Real.sqrt m * (-Real.log t) := by
      calc |Real.sin (-Real.sqrt m * Real.log t)|
          ≤ |-Real.sqrt m * Real.log t| := Real.abs_sin_le_abs
        _ = Real.sqrt m * (-Real.log t) := by
            rw [abs_mul, abs_neg, abs_of_pos hω, abs_of_neg hlog_neg]
    rw [div_le_one (mul_pos hω h1t)]
    calc t * |Real.sin (-Real.sqrt m * Real.log t)|
        ≤ t * (Real.sqrt m * (-Real.log t)) := mul_le_mul_of_nonneg_left hsin_le ht0.le
      _ = Real.sqrt m * (t * (-Real.log t)) := by ring
      _ ≤ Real.sqrt m * (1 - t) := mul_le_mul_of_nonneg_left hlog_bound hω.le

theorem neg_euler_hasSum (m : ℕ) (hm : 0 < m) :
    HasSum (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 2) ^ 2 + (m : ℝ)))
      (∫ t in (0 : ℝ)..1, t * Real.sin (-Real.sqrt m * Real.log t) / (Real.sqrt m * (1 - t))) := by
  let ω : ℝ := Real.sqrt m
  have hω : 0 < ω := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  let K : ℝ → ℝ := fun t => t * Real.sin (-ω * Real.log t) / (ω * (1 - t))
  have hintK : IntervalIntegrable K volume 0 1 := by
    have hmeasK : Measurable K := by dsimp [K]; fun_prop
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeasK.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact neg_kernel_norm_le_one m hm ht
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have hpartial (N : ℕ) :
      ∑ n ∈ range N, (1 : ℝ) / (((n : ℝ) + 2) ^ 2 + (m : ℝ)) =
        (∫ t in (0 : ℝ)..1, K t) - ∫ t in (0 : ℝ)..1, K t * t ^ N := by
    simp_rw [← neg_term_integral m _ hm]
    have hint_term : ∀ n ∈ range N, IntervalIntegrable
        (fun t : ℝ => t ^ (n + 1) * Real.sin (-ω * Real.log t) / ω) volume 0 1 := by
      intro n _
      have hmeas_n : Measurable (fun t : ℝ => t ^ (n + 1) * Real.sin (-ω * Real.log t) / ω) := by
        fun_prop
      refine (intervalIntegrable_const (c := 1 / ω)).mono_fun' hmeas_n.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hω, abs_pow, abs_of_nonneg ht.1.le]
      exact div_le_div_of_nonneg_right
        (mul_le_one₀ (pow_le_one₀ ht.1.le ht.2) (abs_nonneg _) (Real.abs_sin_le_one _)) hω.le
    rw [← intervalIntegral.integral_finsetSum hint_term]
    have hintKN : IntervalIntegrable (fun t : ℝ => K t * t ^ N) volume 0 1 :=
      hintK.mul_continuousOn (by fun_prop)
    rw [← intervalIntegral.integral_sub hintK hintKN]
    refine intervalIntegral.integral_congr_ae ?_
    have hnot1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hnot1] with t ht1 _
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
    dsimp [K]
    have hgeom : ∑ x ∈ range N, t ^ (x + 1) * Real.sin (-ω * Real.log t) / ω =
        (t * Real.sin (-ω * Real.log t) / ω) * ∑ x ∈ range N, t ^ x := by
      rw [mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_succ']
      ring
    rw [hgeom, geom_sum_eq ht1]
    field_simp [hω.ne', h1t]
    ring
  simp_rw [hpartial]
  suffices hrem : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..1, K t * t ^ N) atTop (𝓝 0) by
    simpa [K] using tendsto_const_nhds.sub hrem
  refine squeeze_zero_norm (a := fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) ?_ ?_
  · intro N
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖K t * t ^ N‖ ≤ t ^ N := by
      intro t ht
      have hK := neg_kernel_norm_le_one m hm (by rwa [Set.uIoc_of_le zero_le_one])
      simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg ht.1.le] at hK ⊢
      exact mul_le_of_le_one_left (pow_nonneg ht.1.le N) hK
    have hnot0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simp
    calc ‖∫ t in (0 : ℝ)..1, K t * t ^ N‖
        ≤ ∫ t in (0 : ℝ)..1, ‖K t * t ^ N‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, t ^ N := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one
            (hintK.mul_continuousOn (by fun_prop)).norm
            ((by fun_prop : Continuous (fun t : ℝ => t ^ N)).intervalIntegrable 0 1) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnot0] with t ht ht0
          exact hle t ⟨lt_of_le_of_ne ht.1 ht0.symm, ht.2⟩
      _ = (1 : ℝ) / ((N : ℝ) + 1) := by
          rw [integral_pow]
          simp
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

/- Section 4: Positive-nonsquare Euler-digamma `[0, 1]` integral representation. -/

lemma sqrt_lt_nat_sqrt_succ (m : ℕ) : Real.sqrt m < (m.sqrt : ℝ) + 1 := by
  have hlt : (m : ℝ) < ((m.sqrt + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' m
  push_cast at hlt
  have hsq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  nlinarith [Real.sqrt_nonneg m]

lemma pos_term_integral (m n : ℕ) (hm : 0 < m) :
    let s : ℕ := m.sqrt + 3
    let α : ℝ := (m.sqrt : ℝ) + 2 - Real.sqrt m
    let β : ℝ := (m.sqrt : ℝ) + 2 + Real.sqrt m
    ∫ t in (0 : ℝ)..1, (t ^ α - t ^ β) * t ^ n / (2 * Real.sqrt m) =
      (1 : ℝ) / (((n : ℝ) + (s : ℝ)) ^ 2 - (m : ℝ)) := by
  intro s α β
  have hω : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hω2 : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hsqrt_lt : Real.sqrt m < (m.sqrt : ℝ) + 1 := sqrt_lt_nat_sqrt_succ m
  have hα : 1 < α := by dsimp [α]; linarith
  have hβ : 1 < β := by dsimp [β]; linarith
  have hcongr : Set.EqOn (fun t : ℝ => (t ^ α - t ^ β) * t ^ n / (2 * Real.sqrt m))
      (fun t : ℝ => (t ^ (α + (n : ℝ)) - t ^ (β + (n : ℝ))) / (2 * Real.sqrt m))
      (Set.uIcc 0 1) := by
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1
    have heqα : t ^ (α + (n : ℝ)) = t ^ α * t ^ n := by
      rw [Real.rpow_add' ht0 (by positivity), Real.rpow_natCast]
    have heqβ : t ^ (β + (n : ℝ)) = t ^ β * t ^ n := by
      rw [Real.rpow_add' ht0 (by positivity), Real.rpow_natCast]
    rw [heqα, heqβ]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div]
  have hintα : IntervalIntegrable (fun t : ℝ => t ^ (α + (n : ℝ))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.rpow_const continuousOn_id fun x _ => Or.inr (by positivity)
  have hintβ : IntervalIntegrable (fun t : ℝ => t ^ (β + (n : ℝ))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.rpow_const continuousOn_id fun x _ => Or.inr (by positivity)
  rw [intervalIntegral.integral_sub hintα hintβ,
    integral_rpow (Or.inl (by linarith : -1 < α + (n : ℝ))),
    integral_rpow (Or.inl (by linarith : -1 < β + (n : ℝ))),
    Real.one_rpow, Real.one_rpow,
    Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), sub_zero]
  have hαn : α + (n : ℝ) + 1 ≠ 0 := by positivity
  have hβn : β + (n : ℝ) + 1 ≠ 0 := by positivity
  have hden_pos : 0 < ((n : ℝ) + (s : ℝ)) ^ 2 - (m : ℝ) := by
    have hs_gt : Real.sqrt m < (n : ℝ) + (s : ℝ) := by dsimp [s]; push_cast; linarith
    nlinarith
  field_simp [hαn, hβn, hω.ne', hden_pos.ne']
  dsimp [α, β, s]
  push_cast
  linear_combination 2 * Real.sqrt m * hω2

lemma pos_kernel_norm_le (m : ℕ) (hm : 0 < m) :
    let α : ℝ := (m.sqrt : ℝ) + 2 - Real.sqrt m
    let β : ℝ := (m.sqrt : ℝ) + 2 + Real.sqrt m
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(t ^ α - t ^ β) / (2 * Real.sqrt m * (1 - t))‖ ≤ C := by
  intro α β
  have hω : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hsqrt_lt : Real.sqrt m < (m.sqrt : ℝ) + 1 := sqrt_lt_nat_sqrt_succ m
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hαβ : α ≤ β := by dsimp [α, β]; linarith
  let K : ℕ := ⌈β⌉₊
  refine ⟨(K : ℝ) / (2 * Real.sqrt m), by positivity, fun t ht => ?_⟩
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht0 : 0 < t := ht.1
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp only [sub_self, mul_zero, div_zero, norm_zero]
    positivity
  · have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hsub_nonneg : 0 ≤ t ^ α - t ^ β :=
      sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hαβ)
    have hle_K : t ^ α - t ^ β ≤ (K : ℝ) * (1 - t) := by
      have hα_le1 : t ^ α ≤ 1 := Real.rpow_le_one ht0.le ht1.le hα0.le
      have hK_leβ : t ^ K ≤ t ^ β := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (Nat.le_ceil β)
      have h1K : 1 - t ^ K = (∑ j ∈ range K, t ^ j) * (1 - t) := by
        linear_combination geom_sum_mul t K
      have hsum_le : ∑ j ∈ range K, t ^ j ≤ (K : ℝ) := by
        calc ∑ j ∈ range K, t ^ j ≤ ∑ _ ∈ range K, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => pow_le_one₀ ht0.le ht1.le
          _ = (K : ℝ) := by simp
      calc t ^ α - t ^ β ≤ 1 - t ^ K := by linarith
        _ = (∑ j ∈ range K, t ^ j) * (1 - t) := h1K
        _ ≤ (K : ℝ) * (1 - t) := mul_le_mul_of_nonneg_right hsum_le h1t.le
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hsub_nonneg, abs_of_pos (mul_pos (by positivity) h1t)]
    calc (t ^ α - t ^ β) / (2 * Real.sqrt m * (1 - t))
        ≤ ((K : ℝ) * (1 - t)) / (2 * Real.sqrt m * (1 - t)) :=
          div_le_div_of_nonneg_right hle_K (by positivity)
      _ = (K : ℝ) / (2 * Real.sqrt m) := by field_simp [h1t.ne', hω.ne']

theorem pos_euler_hasSum (m : ℕ) (hm : 0 < m) :
    let s : ℕ := m.sqrt + 3
    let α : ℝ := (m.sqrt : ℝ) + 2 - Real.sqrt m
    let β : ℝ := (m.sqrt : ℝ) + 2 + Real.sqrt m
    HasSum (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + (s : ℝ)) ^ 2 - (m : ℝ)))
      (∫ t in (0 : ℝ)..1, (t ^ α - t ^ β) / (2 * Real.sqrt m * (1 - t))) := by
  intro s α β
  have hω : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hsqrt_lt : Real.sqrt m < (m.sqrt : ℝ) + 1 := sqrt_lt_nat_sqrt_succ m
  let L : ℝ → ℝ := fun t => (t ^ α - t ^ β) / (2 * Real.sqrt m * (1 - t))
  obtain ⟨C, hC0, hL_le⟩ := pos_kernel_norm_le m hm
  have hintL : IntervalIntegrable L volume 0 1 := by
    have hmeasL : Measurable L := by dsimp [L]; fun_prop
    refine (intervalIntegrable_const (c := C)).mono_fun' hmeasL.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact hL_le t ht
  have hterm_nonneg (n : ℕ) : 0 ≤ (1 : ℝ) / (((n : ℝ) + (s : ℝ)) ^ 2 - (m : ℝ)) := by
    have hs_gt : Real.sqrt m < (n : ℝ) + (s : ℝ) := by dsimp [s]; push_cast; linarith
    have hden : 0 < ((n : ℝ) + (s : ℝ)) ^ 2 - (m : ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg m)]
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hterm_nonneg]
  have hpartial (N : ℕ) :
      ∑ n ∈ range N, (1 : ℝ) / (((n : ℝ) + (s : ℝ)) ^ 2 - (m : ℝ)) =
        (∫ t in (0 : ℝ)..1, L t) - ∫ t in (0 : ℝ)..1, L t * t ^ N := by
    have hterm_eq (n : ℕ) : (1 : ℝ) / (((n : ℝ) + (s : ℝ)) ^ 2 - (m : ℝ)) =
        ∫ t in (0 : ℝ)..1, (t ^ α - t ^ β) * t ^ n / (2 * Real.sqrt m) :=
      (pos_term_integral m n hm).symm
    simp_rw [hterm_eq]
    have hα0 : 0 < α := by dsimp [α]; linarith
    have hβ0 : 0 < β := by dsimp [β]; linarith
    have hint_term : ∀ n ∈ range N, IntervalIntegrable
        (fun t : ℝ => (t ^ α - t ^ β) * t ^ n / (2 * Real.sqrt m)) volume 0 1 := by
      intro n _
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have hcα : ContinuousOn (fun t : ℝ => t ^ α) (Set.Icc 0 1) :=
        ContinuousOn.rpow_const continuousOn_id fun x _ => Or.inr hα0.le
      have hcβ : ContinuousOn (fun t : ℝ => t ^ β) (Set.Icc 0 1) :=
        ContinuousOn.rpow_const continuousOn_id fun x _ => Or.inr hβ0.le
      exact ((hcα.sub hcβ).mul (continuousOn_pow n)).div_const _
    rw [← intervalIntegral.integral_finsetSum hint_term]
    have hintLN : IntervalIntegrable (fun t : ℝ => L t * t ^ N) volume 0 1 :=
      hintL.mul_continuousOn (by fun_prop)
    rw [← intervalIntegral.integral_sub hintL hintLN]
    refine intervalIntegral.integral_congr_ae ?_
    have hnot1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hnot1] with t ht1 _
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
    dsimp [L]
    have hgeom : ∑ x ∈ range N, (t ^ α - t ^ β) * t ^ x / (2 * Real.sqrt m) =
        ((t ^ α - t ^ β) / (2 * Real.sqrt m)) * ∑ x ∈ range N, t ^ x := by
      rw [mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hgeom, geom_sum_eq ht1]
    field_simp [hω.ne', h1t]
    ring
  simp_rw [hpartial]
  suffices hrem : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..1, L t * t ^ N) atTop (𝓝 0) by
    simpa [L] using tendsto_const_nhds.sub hrem
  refine squeeze_zero_norm (a := fun N : ℕ => C * ((1 : ℝ) / ((N : ℝ) + 1))) ?_ ?_
  · intro N
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖L t * t ^ N‖ ≤ C * t ^ N := by
      intro t ht
      have hL := hL_le t (by rwa [Set.uIoc_of_le zero_le_one])
      simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg ht.1.le] at hL ⊢
      exact mul_le_mul_of_nonneg_right hL (pow_nonneg ht.1.le N)
    have hnot0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simp
    calc ‖∫ t in (0 : ℝ)..1, L t * t ^ N‖
        ≤ ∫ t in (0 : ℝ)..1, ‖L t * t ^ N‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, C * t ^ N := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one
            (hintL.mul_continuousOn (by fun_prop)).norm
            ((by fun_prop : Continuous (fun t : ℝ => C * t ^ N)).intervalIntegrable 0 1) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnot0] with t ht ht0
          exact hle t ⟨lt_of_le_of_ne ht.1 ht0.symm, ht.2⟩
      _ = C * ((1 : ℝ) / ((N : ℝ) + 1)) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]
          simp
  · simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C

/- Section 5: Rational shift equivalences and main equivalence proof. -/

/-- Irrationality of the canonical oscillatory Euler-Mellin integral on `[0, 1]` for positive
integer parameter `m = b - a^2 > 0` (known via Nesterenko 1996, Corollary 6, and strictly weaker
than full two-variable algebraic independence). -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    Irrational (∫ t in (0 : ℝ)..1,
      t * Real.sin (-Real.sqrt m * Real.log t) / (Real.sqrt m * (1 - t)))

/-- Irrationality of the canonical positive Euler-digamma integral on `[0, 1]` for positive
nonsquare discriminant `m = a^2 - b > 0`. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ IsSquare m →
    Irrational (∫ t in (0 : ℝ)..1,
      (t ^ ((m.sqrt : ℝ) + 2 - Real.sqrt m) - t ^ ((m.sqrt : ℝ) + 2 + Real.sqrt m)) /
        (2 * Real.sqrt m * (1 - t)))

theorem main : H1 → H2 → type_of% @OMA.S_mse_1264972.main := by
  intro h1 h2 a b ha hb
  constructor
  · rintro ⟨q, hs⟩
    by_cases hzero : (a : ℤ) ^ 2 - (b : ℤ) = 0
    · exact (zero_discriminant_false hzero hs).elim
    rcases lt_or_gt_of_ne hzero with hneg | hpos
    · -- Negative discriminant: m = b - a^2 > 0
      let m : ℕ := b - a ^ 2
      have hab : a ^ 2 < b := by exact_mod_cast (show (a : ℤ) ^ 2 < (b : ℤ) by omega)
      have hm : 0 < m := Nat.sub_pos_of_lt hab
      have hmR : (m : ℝ) = (b : ℝ) - (a : ℝ) ^ 2 := by
        dsimp [m]
        rw [Nat.cast_sub hab.le, Nat.cast_pow]
      let f : ℕ → ℚ := fun j => 1 / ((j : ℚ) ^ 2 + (m : ℚ))
      have hf_cast (j : ℕ) : (f j : ℝ) = (1 : ℝ) / ((j : ℝ) ^ 2 + (m : ℝ)) := by
        dsimp [f]
        push_cast
        rfl
      have htail_a : HasSum (fun n : ℕ => (f (n + a) : ℝ)) (q : ℝ) := by
        convert hs using 1
        ext n
        rw [hf_cast]
        push_cast
        congr 1
        linarith
      have hfull_a := (hasSum_nat_add_iff a (f := fun j : ℕ => (f j : ℝ))).mp htail_a
      have htail_2 : HasSum (fun n : ℕ => (f (n + 2) : ℝ))
          (∫ t in (0 : ℝ)..1,
            t * Real.sin (-Real.sqrt m * Real.log t) / (Real.sqrt m * (1 - t))) := by
        convert neg_euler_hasSum m hm using 1
        ext n
        rw [hf_cast]
        push_cast
        rfl
      have hfull_2 := (hasSum_nat_add_iff 2 (f := fun j : ℕ => (f j : ℝ))).mp htail_2
      have hu := hfull_2.unique hfull_a
      exfalso
      refine (h1 m hm).ne_rat (q + ∑ j ∈ range a, f j - ∑ j ∈ range 2, f j) ?_
      push_cast
      linarith
    · -- Positive discriminant: m = a^2 - b > 0
      let m : ℕ := a ^ 2 - b
      have hba : b < a ^ 2 := by exact_mod_cast (show (b : ℤ) < (a : ℤ) ^ 2 by omega)
      have hm : 0 < m := Nat.sub_pos_of_lt hba
      have hmZ : (m : ℤ) = (a : ℤ) ^ 2 - (b : ℤ) := by
        dsimp [m]
        rw [Nat.cast_sub hba.le, Nat.cast_pow]
      by_cases hsq : IsSquare m
      · obtain ⟨k, hk_eq⟩ := hsq
        have hk : 0 < k := by
          by_contra! hk0
          have hk0' : k = 0 := by omega
          rw [hk0'] at hk_eq
          omega
        exact ⟨k, hk, by rw [← hmZ, hk_eq]; push_cast; ring⟩
      · have hmR : (m : ℝ) = (a : ℝ) ^ 2 - (b : ℝ) := by exact_mod_cast hmZ
        let s : ℕ := m.sqrt + 3
        let f : ℕ → ℚ := fun j => 1 / ((j : ℚ) ^ 2 - (m : ℚ))
        have hf_cast (j : ℕ) : (f j : ℝ) = (1 : ℝ) / ((j : ℝ) ^ 2 - (m : ℝ)) := by
          dsimp [f]
          push_cast
          rfl
        have htail_a : HasSum (fun n : ℕ => (f (n + a) : ℝ)) (q : ℝ) := by
          convert hs using 1
          ext n
          rw [hf_cast]
          push_cast
          congr 1
          linarith
        have hfull_a := (hasSum_nat_add_iff a (f := fun j : ℕ => (f j : ℝ))).mp htail_a
        have htail_s : HasSum (fun n : ℕ => (f (n + s) : ℝ))
            (∫ t in (0 : ℝ)..1,
              (t ^ ((m.sqrt : ℝ) + 2 - Real.sqrt m) - t ^ ((m.sqrt : ℝ) + 2 + Real.sqrt m)) /
                (2 * Real.sqrt m * (1 - t))) := by
          convert pos_euler_hasSum m hm using 1
          ext n
          rw [hf_cast]
          dsimp [s]
          push_cast
          rfl
        have hfull_s := (hasSum_nat_add_iff s (f := fun j : ℕ => (f j : ℝ))).mp htail_s
        have hu := hfull_s.unique hfull_a
        exfalso
        refine (h2 m hm hsq).ne_rat (q + ∑ j ∈ range a, f j - ∑ j ∈ range s, f j) ?_
        push_cast
        linarith
  · rintro ⟨k, hk, hd⟩
    exact square_rational hb hk hd

end OMA.R_mse_1264972_R2
