import OMAStatements.S_mo_417353
import Mathlib

open OMA.S_mo_417353

namespace L417353

/-! Skeleton for mo-417353.  Conventions: N = 2m, M = 2m+1, nodes x_j = j/M. -/

/-- Coefficients of the derivative: `(trigPoly N a)' = trigPoly N (dco a)`. -/
noncomputable def dco (a : ℤ → ℂ) : ℤ → ℂ :=
  fun n => 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * a n

/-- The periodic Bernoulli polynomial `B_2` on `[0,1]`. -/
noncomputable def Bq (x : ℝ) : ℝ := x ^ 2 - x + 1 / 6

/-- `f - 1/4 - B_2`; on `[0,1]` it equals `-B_2(x + 1/2 mod 1) = 1/12 - min(x,1-x)^2`. -/
noncomputable def G2 (x : ℝ) : ℝ := f x - 1 / 4 - Bq x

/-! Basic algebra of trigonometric polynomials -/

/-- L01: derivative of a trigonometric polynomial. -/
theorem trigPoly_hasDerivAt (N : ℕ) (a : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (trigPoly N a) (trigPoly N (dco a) x) x := by
  have hfun : trigPoly N a = fun y => ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n * e (n * y) := rfl
  rw [hfun]
  unfold trigPoly
  apply HasDerivAt.fun_sum
  intro n _
  have h1 : HasDerivAt (fun y : ℝ => (((n : ℝ) * y : ℝ) : ℂ)) (n : ℂ) x := by
    have := ((hasDerivAt_id x).const_mul (n : ℝ)).ofReal_comp
    simpa using this
  have h2 : HasDerivAt (fun y : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) * y : ℝ) : ℂ))
      (2 * Real.pi * Complex.I * n) x := h1.const_mul _
  have h3 := (h2.cexp).const_mul (a n)
  unfold e dco
  refine h3.congr_deriv ?_
  ring

/-- L02: integer periodicity. -/
theorem trigPoly_add_int (N : ℕ) (a : ℤ → ℂ) (x : ℝ) (k : ℤ) :
    trigPoly N a (x + k) = trigPoly N a x := by
  unfold trigPoly
  refine Finset.sum_congr rfl (fun n _ => ?_)
  congr 1
  unfold e
  have : 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) * (x + k) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (((n : ℝ) * x : ℝ) : ℂ) +
        ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- L03: real on `[0,1]` implies real everywhere (via L02 and `Int.fract`). -/
theorem real_everywhere (N : ℕ) (a : ℤ → ℂ)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, (trigPoly N a x).im = 0) :
    ∀ x : ℝ, (trigPoly N a x).im = 0 := by
  intro x
  have hx : x = Int.fract x + (⌊x⌋ : ℤ) := (Int.fract_add_floor x).symm
  rw [hx, trigPoly_add_int]
  exact h _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- Linearity (proved here, used in the assembly). -/
theorem trigPoly_sub (N : ℕ) (a b : ℤ → ℂ) (x : ℝ) :
    trigPoly N (fun n => a n - b n) x = trigPoly N a x - trigPoly N b x := by
  unfold trigPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  ring

namespace zerob

open Polynomial

theorem e_pow (x : ℝ) (k : ℕ) : e x ^ k = e (k * x) := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem e_mul (x y : ℝ) : e x * e y = e (x + y) := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_ne_zero (x : ℝ) : e x ≠ 0 := Complex.exp_ne_zero _

theorem e_injOn : Set.InjOn e (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold e at hxy
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hxy
  have h2 := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.intCast_re, Complex.intCast_im] at h2
  have hpi := Real.pi_pos
  have h3 : (2 * Real.pi) * x = (2 * Real.pi) * (y + n) := by linarith
  have h4 : x = y + n := mul_left_cancel₀ (by positivity) h3
  have h5 : (n : ℝ) < 1 := by linarith [hx.2, hy.1]
  have h6 : (-1 : ℝ) < n := by linarith [hx.1, hy.2]
  have h7 : n = 0 := by
    have : n < 1 := by exact_mod_cast h5
    have : -1 < n := by exact_mod_cast h6
    omega
  rw [h4, h7]
  simp

noncomputable def P (N : ℕ) (a : ℤ → ℂ) : ℂ[X] :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, C (a n) * X ^ (n + N).toNat

theorem P_natDegree (N : ℕ) (a : ℤ → ℂ) : (P N a).natDegree ≤ 2 * N := by
  unfold P
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro n hn
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  simp only [Finset.mem_Icc] at hn
  omega

theorem P_eval (N : ℕ) (a : ℤ → ℂ) (x : ℝ) :
    trigPoly N a x = e (-(N : ℝ) * x) * (P N a).eval (e x) := by
  unfold trigPoly P
  rw [Polynomial.eval_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [eval_mul, eval_C, eval_pow, eval_X, e_pow, mul_left_comm, e_mul]
  congr 2
  simp only [Finset.mem_Icc] at hn
  have h : (((n + N).toNat : ℕ) : ℤ) = n + N := Int.toNat_of_nonneg (by omega)
  have h' : (((n + N).toNat : ℕ) : ℝ) = (n : ℝ) + N := by exact_mod_cast h
  rw [h']
  ring

theorem P_coeff (N : ℕ) (a : ℤ → ℂ) (n0 : ℤ) (h : n0 ∈ Finset.Icc (-(N : ℤ)) N) :
    (P N a).coeff (n0 + N).toNat = a n0 := by
  unfold P
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single n0]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro b hb hne
    rw [coeff_C_mul_X_pow, if_neg]
    simp only [Finset.mem_Icc] at hb h
    omega
  · intro h'
    exact absurd h h'

end zerob

/-- L04: zero bound.  A trigonometric polynomial of degree `≤ N` vanishing at more than `2N`
distinct points of `[0,1)` has all coefficients `a n`, `|n| ≤ N`, equal to zero. -/
theorem zero_bound (N : ℕ) (a : ℤ → ℂ) (S : Finset ℝ)
    (hS : ∀ x ∈ S, x ∈ Set.Ico (0 : ℝ) 1) (hz : ∀ x ∈ S, trigPoly N a x = 0)
    (hcard : 2 * N < S.card) : ∀ n ∈ Finset.Icc (-(N : ℤ)) N, a n = 0 := by
  classical
  have hP : zerob.P N a = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S.image e)
    · intro z hzi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzi
      have h0 := hz x hx
      rw [zerob.P_eval] at h0
      exact (mul_eq_zero.mp h0).resolve_left (zerob.e_ne_zero _)
    · rw [Finset.card_image_of_injOn (zerob.e_injOn.mono (fun x hx => hS x hx))]
      exact lt_of_le_of_lt (zerob.P_natDegree N a) hcard
  intro n hn
  rw [← zerob.P_coeff N a n hn, hP, Polynomial.coeff_zero]

namespace quadG

theorem e_add (r s : ℝ) : e (r + s) = e r * e s := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_nat_mul (k : ℕ) (r : ℝ) : e (k * r) = e r ^ k := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem e_int (k : ℤ) : e k = 1 := by
  unfold e
  have : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = k * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem e_ne_one (n : ℤ) (M : ℕ) (hn : n ≠ 0) (hM : |n| < M) : e (n / M) ≠ 1 := by
  intro h
  unfold e at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h3 : (((n : ℝ) / M : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
    apply mul_left_cancel₀ h2
    rw [hk]; push_cast; ring
  have h4 : (n : ℝ) / M = k := by exact_mod_cast h3
  have hMpos : (0 : ℝ) < M := by
    have : (0 : ℤ) < M := lt_of_le_of_lt (abs_nonneg n) hM
    exact_mod_cast this
  have h5 : (n : ℝ) = k * M := by
    field_simp at h4; linarith
  have h6 : n = k * M := by exact_mod_cast h5
  have hk0 : k ≠ 0 := by rintro rfl; simp at h6; exact hn h6
  have : (M : ℤ) ≤ |n| := by
    rw [h6, abs_mul]
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    have hM0 : (0:ℤ) ≤ |(M:ℤ)| := abs_nonneg _
    rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ M)]
    nlinarith
  omega

theorem geom_zero (n : ℤ) (M : ℕ) (hn : n ≠ 0) (hM : |n| < M) :
    ∑ j ∈ Finset.range M, e (n / M) ^ j = 0 := by
  have hne := e_ne_one n M hn hM
  rw [geom_sum_eq hne]
  have hMpos : (M : ℝ) ≠ 0 := by
    have : (0 : ℤ) < M := lt_of_le_of_lt (abs_nonneg n) hM
    have : (0:ℝ) < M := by exact_mod_cast this
    exact this.ne'
  have : e (n / M) ^ M = 1 := by
    rw [← e_nat_mul]
    have : (M : ℝ) * (n / M) = ((n : ℤ) : ℝ) := by field_simp
    rw [this, e_int]
  rw [this]; simp

end quadG

/-- L05: shifted quadrature, exact in degree `< M`. -/
theorem quad (N M : ℕ) (hNM : N < M) (a : ℤ → ℂ) (t : ℝ) :
    ∑ j ∈ Finset.range M, trigPoly N a (t + (j : ℝ) / M) = (M : ℂ) * a 0 := by
  unfold trigPoly
  rw [Finset.sum_comm]
  have hterm : ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
      ∑ j ∈ Finset.range M, a n * e (n * (t + (j : ℝ) / M)) =
        if n = 0 then (M : ℂ) * a 0 else 0 := by
    intro n hn
    have hsplit : ∀ j : ℕ, a n * e (n * (t + (j : ℝ) / M)) =
        a n * e (n * t) * e (n / M) ^ j := by
      intro j
      rw [← quadG.e_nat_mul, mul_assoc, ← quadG.e_add]
      congr 2; ring
    simp_rw [hsplit, ← Finset.mul_sum]
    split_ifs with h0
    · subst h0; simp [e]; ring
    · rw [quadG.geom_zero n M h0 ?_, mul_zero]
      rw [Finset.mem_Icc] at hn
      rw [abs_lt]; constructor <;> omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- L06: the integral over `[0,1]` is the constant coefficient. -/
theorem integral_eq (N : ℕ) (a : ℤ → ℂ) : integralOver N a = a 0 := by
  unfold integralOver trigPoly
  rw [intervalIntegral.integral_finset_sum]
  · have hterm : ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
        ∫ x in (0:ℝ)..1, a n * e (n * x) = if n = 0 then a 0 else 0 := by
      intro n _
      rw [intervalIntegral.integral_const_mul]
      split_ifs with h0
      · subst h0; simp [e]
      · have hc : (2 * (Real.pi : ℂ) * Complex.I * n) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero, h0]
        have : (fun x : ℝ => e (n * x)) =
            fun x : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * n) * x) := by
          funext x; unfold e; congr 1; push_cast; ring
        rw [this, integral_exp_mul_complex hc]
        have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * n * ((1:ℝ) : ℂ)) = 1 := by
          have : 2 * (Real.pi : ℂ) * Complex.I * n * ((1:ℝ) : ℂ) = n * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        rw [h1]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  · intro n _
    apply Continuous.intervalIntegrable
    unfold e
    fun_prop

/-! The function `f` and the lower bound -/

/-- L07: `f` on `[0,1]`. -/
theorem f_eq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : f x = |x - 1 / 2| := by
  unfold f
  rcases eq_or_lt_of_le hx.2 with h | h
  · subst h
    rw [Int.fract_one]
    norm_num
  · rw [Int.fract_eq_self.mpr ⟨hx.1, h⟩]

namespace nodes

theorem absSum (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), |2 * (j : ℝ) - (2 * m + 1)| =
      2 * (m : ℝ) ^ 2 + 2 * m + 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ']
    have h : ∀ j ∈ Finset.range (2 * k + 1),
        |2 * ((j + 1 : ℕ) : ℝ) - (2 * ((k + 1 : ℕ) : ℝ) + 1)| = |2 * (j : ℝ) - (2 * k + 1)| := by
      intro j _
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl h, ih]
    have e1 : |2 * ((0 : ℕ) : ℝ) - (2 * ((k + 1 : ℕ) : ℝ) + 1)| = 2 * (k : ℝ) + 3 := by
      push_cast
      have hk : (0 : ℝ) ≤ k := by positivity
      rw [abs_of_nonpos (by linarith)]
      ring
    have e2 : |2 * ((2 * k + 1 + 1 : ℕ) : ℝ) - (2 * ((k + 1 : ℕ) : ℝ) + 1)| = 2 * (k : ℝ) + 1 := by
      push_cast
      have hk : (0 : ℝ) ≤ k := by positivity
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [e1, e2]
    push_cast
    ring

theorem node_mem (m j : ℕ) (hj : j < 2 * m + 1) :
    (j : ℝ) / (2 * m + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hM]
  have : (j : ℝ) < 2 * m + 1 := by exact_mod_cast hj
  linarith

theorem f_node (m j : ℕ) (hj : j < 2 * m + 1) :
    f ((j : ℝ) / (2 * m + 1)) = |2 * (j : ℝ) - (2 * m + 1)| / (2 * (2 * m + 1)) := by
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  have h0 : 0 ≤ (j : ℝ) / (2 * m + 1) := by positivity
  have h1 : (j : ℝ) / (2 * m + 1) < 1 := by
    rw [div_lt_one hM]
    exact_mod_cast hj
  unfold f
  rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]
  rw [show (j : ℝ) / (2 * m + 1) - 1 / 2 = (2 * j - (2 * m + 1)) / (2 * (2 * m + 1)) by
    field_simp]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 * m + 1))]

theorem sum_re (m : ℕ) (a : ℤ → ℂ) :
    ∑ j ∈ Finset.range (2 * m + 1), (trigPoly (2 * m) a ((j : ℝ) / (2 * m + 1))).re =
      (2 * m + 1) * (a 0).re := by
  have h := quad (2 * m) (2 * m + 1) (by omega) a 0
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum] at h2
  simp only [zero_add] at h2
  push_cast at h2
  rw [h2]
  simp [Complex.mul_re]

end nodes

/-- L08: node sum of `f`: `∑_{j<M} f(j/M) = M/4 + 1/(4M)`. -/
theorem sum_f_nodes (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), f ((j : ℝ) / (2 * m + 1)) =
      (2 * m + 1 : ℝ) / 4 + 1 / (4 * (2 * m + 1)) := by
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  rw [Finset.sum_congr rfl (fun j hj => nodes.f_node m j (Finset.mem_range.mp hj)),
    ← Finset.sum_div, nodes.absSum]
  field_simp
  ring

/-- L09: lower bound (conjunct 2). -/
theorem lower_bound (m : ℕ) (a : ℤ → ℂ) (ha : IsMajorant (2 * m) a) :
    minValue (2 * m + 1) ≤ (integralOver (2 * m) a).re := by
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  rw [integral_eq]
  have hle : ∑ j ∈ Finset.range (2 * m + 1), f ((j : ℝ) / (2 * m + 1)) ≤
      ∑ j ∈ Finset.range (2 * m + 1), (trigPoly (2 * m) a ((j : ℝ) / (2 * m + 1))).re :=
    Finset.sum_le_sum (fun j hj => (ha _ (nodes.node_mem m j (Finset.mem_range.mp hj))).2)
  rw [nodes.sum_re, sum_f_nodes] at hle
  unfold minValue
  push_cast
  rw [← sub_nonneg]
  have hx : (a 0).re - (1 / 4 + 1 / (4 * (2 * (m : ℝ) + 1) ^ 2)) =
      ((2 * m + 1) * (a 0).re - ((2 * m + 1) / 4 + 1 / (4 * (2 * m + 1)))) / (2 * m + 1) := by
    field_simp
  rw [hx]
  exact div_nonneg (by linarith) hM.le

/-- L10: a minimizer interpolates `f` at all nodes. -/
theorem node_values (m : ℕ) (a : ℤ → ℂ) (ha : IsMajorant (2 * m) a)
    (heq : (integralOver (2 * m) a).re = minValue (2 * m + 1)) :
    ∀ j : ℕ, j ≤ 2 * m →
      trigPoly (2 * m) a (j / (2 * m + 1)) = ((f (j / (2 * m + 1)) : ℝ) : ℂ) := by
  intro j hj
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  rw [integral_eq] at heq
  have hsum : ∑ i ∈ Finset.range (2 * m + 1),
      ((trigPoly (2 * m) a ((i : ℝ) / (2 * m + 1))).re - f ((i : ℝ) / (2 * m + 1))) = 0 := by
    rw [Finset.sum_sub_distrib, nodes.sum_re, sum_f_nodes, heq]
    unfold minValue
    push_cast
    field_simp
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => sub_nonneg.mpr
    (ha _ (nodes.node_mem m i (Finset.mem_range.mp hi))).2)).mp hsum j
    (Finset.mem_range.mpr (by omega))
  have him := (ha _ (nodes.node_mem m j (by omega))).1
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    linarith
  · simp only [Complex.ofReal_im]
    exact him

namespace nderiv

theorem im_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun y => (g y).im) g'.im x := by
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  exact this

theorem re_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun y => (g y).re) g'.re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  exact this

theorem node_mem (m j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * m) :
    (j : ℝ) / (2 * m + 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj2' : (j : ℝ) ≤ 2 * m := by exact_mod_cast hj2
  constructor
  · exact div_pos (by linarith) hM
  · rw [div_lt_one hM]; linarith

theorem Icc_eq_map (m : ℕ) : Finset.Icc 1 (2 * m) =
    (Finset.range (2 * m)).map ⟨(· + 1), add_left_injective 1⟩ := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · intro hk
    exact ⟨k - 1, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    omega

end nderiv

/-- L11: a majorant touching `f` at an interior node has the slope of `f` there. -/
theorem node_deriv (m : ℕ) (a : ℤ → ℂ) (ha : IsMajorant (2 * m) a) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ 2 * m)
    (hv : trigPoly (2 * m) a (j / (2 * m + 1)) = ((f (j / (2 * m + 1)) : ℝ) : ℂ)) :
    HasDerivAt (trigPoly (2 * m) a) (if 2 * j < 2 * m + 1 then (-1 : ℂ) else 1)
      (j / (2 * m + 1)) := by
  set x0 : ℝ := (j : ℝ) / (2 * m + 1) with hx0
  have hmem := nderiv.node_mem m j hj1 hj2
  set s : ℝ := if 2 * j < 2 * m + 1 then -1 else 1 with hs
  have hsC : (if 2 * j < 2 * m + 1 then (-1 : ℂ) else 1) = ((s : ℝ) : ℂ) := by
    rw [hs]; split_ifs <;> simp
  rw [hsC]
  have hD := trigPoly_hasDerivAt (2 * m) a x0
  have hnhds : Set.Icc (0 : ℝ) 1 ∈ nhds x0 := Icc_mem_nhds hmem.1 hmem.2
  have him : (trigPoly (2 * m) (dco a) x0).im = 0 := by
    have h1 := nderiv.im_hasDerivAt hD
    have h2 : HasDerivAt (fun y => (trigPoly (2 * m) a y).im) 0 x0 := by
      apply (hasDerivAt_const x0 (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [hnhds] with y hy
      exact (ha y hy).1
    exact h1.unique h2
  have hre : (trigPoly (2 * m) (dco a) x0).re = s := by
    have h1 := (nderiv.re_hasDerivAt hD).sub
      (((hasDerivAt_id x0).sub_const (1 / 2 : ℝ)).const_mul s)
    have hval : (trigPoly (2 * m) a x0).re - s * (id x0 - 1 / 2) = 0 := by
      rw [hv, Complex.ofReal_re, f_eq x0 (Set.Ioo_subset_Icc_self hmem)]
      simp only [id]
      rw [hs]
      split_ifs with h
      · have hle : x0 ≤ 1 / 2 := by
          rw [hx0, div_le_iff₀ (by positivity)]
          have : ((2 * j : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast h.le
          push_cast at this
          linarith
        rw [abs_of_nonpos (by linarith)]
        ring
      · have hle : 1 / 2 ≤ x0 := by
          rw [hx0, le_div_iff₀ (by positivity)]
          have : ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * j : ℕ) : ℝ) := by exact_mod_cast (not_lt.mp h)
          push_cast at this
          linarith
        rw [abs_of_nonneg (by linarith)]
        ring
    have hmin : IsLocalMin (fun y => (trigPoly (2 * m) a y).re - s * (id y - 1 / 2)) x0 := by
      filter_upwards [hnhds] with y hy
      rw [hval]
      have h3 := (ha y hy).2
      rw [f_eq y hy] at h3
      simp only [id]
      have h4 : s * (y - 1 / 2) ≤ |y - 1 / 2| := by
        rw [hs]
        split_ifs
        · linarith [neg_abs_le (y - 1 / 2)]
        · linarith [le_abs_self (y - 1 / 2)]
      linarith
    have := hmin.hasDerivAt_eq_zero h1
    linarith
  apply hD.congr_deriv
  apply Complex.ext
  · simp [hre]
  · simp [him]

/-! Hermite interpolation at the nodes -/

namespace hermite

theorem re_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun y => (g y).re) g'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

theorem im_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun y => (g y).im) g'.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

theorem trigPoly_im_dco (N : ℕ) (a : ℤ → ℂ) (hreal : ∀ x : ℝ, (trigPoly N a x).im = 0)
    (x : ℝ) : (trigPoly N (dco a) x).im = 0 := by
  have h1 := im_hasDerivAt (trigPoly_hasDerivAt N a x)
  have h2 : HasDerivAt (fun y => (trigPoly N a y).im) 0 x := by
    have : (fun y => (trigPoly N a y).im) = fun _ => (0 : ℝ) := funext hreal
    rw [this]
    exact hasDerivAt_const x 0
  exact h1.unique h2

theorem e_conj (r : ℝ) : (starRingEnd ℂ) (e r) = e (-r) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast
  ring

theorem trigPoly_conj (N : ℕ) (a : ℤ → ℂ) (x : ℝ) :
    (starRingEnd ℂ) (trigPoly N a x) = trigPoly N (fun n => (starRingEnd ℂ) (a (-n))) x := by
  unfold trigPoly
  rw [map_sum]
  refine Finset.sum_nbij' (fun n => -n) (fun n => -n) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_Icc] at hn ⊢
    omega
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_Icc] at hn ⊢
    omega
  · intro n _
    simp
  · intro n _
    simp
  · intro n _
    simp only [map_mul, e_conj, neg_neg]
    congr 2
    push_cast
    ring

theorem trigPoly_lin (N : ℕ) (a b : ℤ → ℂ) (u v : ℂ) (x : ℝ) :
    trigPoly N (fun n => u * a n + v * b n) x = u * trigPoly N a x + v * trigPoly N b x := by
  unfold trigPoly
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun n _ => by ring)

/-- Hermitian (real) part of a coefficient sequence. -/
noncomputable def herm (a : ℤ → ℂ) : ℤ → ℂ :=
  fun n => (1 / 2 : ℂ) * a n + (1 / 2 : ℂ) * (starRingEnd ℂ) (a (-n))

/-- Anti-Hermitian (imaginary) part of a coefficient sequence. -/
noncomputable def aherm (a : ℤ → ℂ) : ℤ → ℂ :=
  fun n => (1 / (2 * Complex.I)) * a n + (-1 / (2 * Complex.I)) * (starRingEnd ℂ) (a (-n))

theorem trigPoly_herm (N : ℕ) (a : ℤ → ℂ) (x : ℝ) :
    trigPoly N (herm a) x = ((trigPoly N a x).re : ℂ) := by
  unfold herm
  rw [trigPoly_lin N a (fun n => (starRingEnd ℂ) (a (-n))), ← trigPoly_conj,
    Complex.re_eq_add_conj]
  ring

theorem trigPoly_aherm (N : ℕ) (a : ℤ → ℂ) (x : ℝ) :
    trigPoly N (aherm a) x = ((trigPoly N a x).im : ℂ) := by
  unfold aherm
  rw [trigPoly_lin N a (fun n => (starRingEnd ℂ) (a (-n))), ← trigPoly_conj,
    Complex.im_eq_sub_conj]
  ring

theorem herm_add (a : ℤ → ℂ) (n : ℤ) : a n = herm a n + Complex.I * aherm a n := by
  unfold herm aherm
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

theorem herm_hasDerivAt (N : ℕ) (a : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (trigPoly N (herm a)) ((trigPoly N (dco a) x).re : ℂ) x := by
  have hfun : trigPoly N (herm a) = fun y => ((trigPoly N a y).re : ℂ) :=
    funext (fun y => trigPoly_herm N a y)
  rw [hfun]
  exact (re_hasDerivAt (trigPoly_hasDerivAt N a x)).ofReal_comp

theorem aherm_hasDerivAt (N : ℕ) (a : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (trigPoly N (aherm a)) ((trigPoly N (dco a) x).im : ℂ) x := by
  have hfun : trigPoly N (aherm a) = fun y => ((trigPoly N a y).im : ℂ) :=
    funext (fun y => trigPoly_aherm N a y)
  rw [hfun]
  exact (im_hasDerivAt (trigPoly_hasDerivAt N a x)).ofReal_comp

end hermite

/-- L12: injectivity of the Hermite data (values at all nodes, slopes at nonzero nodes). -/
theorem hermite_unique (m : ℕ) (d : ℤ → ℂ) (hreal : ∀ x : ℝ, (trigPoly (2 * m) d x).im = 0)
    (hv : ∀ j : ℕ, j ≤ 2 * m → trigPoly (2 * m) d (j / (2 * m + 1)) = 0)
    (hd : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m →
      HasDerivAt (trigPoly (2 * m) d) 0 (j / (2 * m + 1))) :
    ∀ n ∈ Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ), d n = 0 := by
  classical
  have hMpos : (0 : ℝ) < 2 * m + 1 := by positivity
  have hlt : ∀ i j : ℕ, i < j → (i : ℝ) / (2 * m + 1) < (j : ℝ) / (2 * m + 1) := fun i j h =>
    div_lt_div_of_pos_right (by exact_mod_cast h) hMpos
  have hlt' : ∀ i j : ℕ, (i : ℝ) / (2 * m + 1) < (j : ℝ) / (2 * m + 1) → i < j := by
    intro i j h
    have h' := (div_lt_div_iff_of_pos_right hMpos).mp h
    exact_mod_cast h'
  have hφ : ∀ y, HasDerivAt (fun y => (trigPoly (2 * m) d y).re)
      (trigPoly (2 * m) (dco d) y).re y :=
    fun y => hermite.re_hasDerivAt (trigPoly_hasDerivAt _ d y)
  have him := hermite.trigPoly_im_dco (2 * m) d hreal
  have hzero : ∀ j : ℕ, j ≤ 2 * m + 1 → trigPoly (2 * m) d ((j : ℝ) / (2 * m + 1)) = 0 := by
    intro j hj
    rcases Nat.lt_or_ge j (2 * m + 1) with h | h
    · exact hv j (by omega)
    · have hj' : j = 2 * m + 1 := by omega
      subst hj'
      have h1 : ((2 * m + 1 : ℕ) : ℝ) / (2 * m + 1) = (0 : ℝ) + ((1 : ℤ) : ℝ) := by
        push_cast
        rw [div_self (ne_of_gt hMpos)]
        ring
      rw [h1, trigPoly_add_int]
      have := hv 0 (Nat.zero_le _)
      simpa using this
  have hrolle : ∀ j : ℕ, ∃ ξ : ℝ, j ≤ 2 * m →
      (ξ ∈ Set.Ioo ((j : ℝ) / (2 * m + 1)) (((j + 1 : ℕ) : ℝ) / (2 * m + 1)) ∧
        trigPoly (2 * m) (dco d) ξ = 0) := by
    intro j
    by_cases hj : j ≤ 2 * m
    · obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero
        (f := fun y => (trigPoly (2 * m) d y).re)
        (f' := fun y => (trigPoly (2 * m) (dco d) y).re)
        (hlt j (j + 1) (Nat.lt_succ_self j))
        (fun y _ => (hφ y).continuousAt.continuousWithinAt)
        (by simp only [hzero j (by omega), hzero (j + 1) (by omega)])
        (fun y _ => hφ y)
      exact ⟨c, fun _ => ⟨hc, Complex.ext (by simpa using hc0) (by simpa using him c)⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose ξ hξ using hrolle
  have hnode : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m →
      trigPoly (2 * m) (dco d) ((j : ℝ) / (2 * m + 1)) = 0 :=
    fun j h1 h2 => (trigPoly_hasDerivAt _ d _).unique (hd j h1 h2)
  have hξinj : Set.InjOn ξ (Finset.range (2 * m + 1)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    have key : ∀ i j : ℕ, i < j → j < 2 * m + 1 → ξ i < ξ j := by
      intro i j h hj
      have a1 := (hξ i (by omega)).1.2
      have a2 := (hξ j (by omega)).1.1
      have : ((i + 1 : ℕ) : ℝ) / (2 * m + 1) ≤ (j : ℝ) / (2 * m + 1) := by
        rcases Nat.lt_or_ge (i + 1) j with h' | h'
        · exact (hlt _ _ h').le
        · rw [show i + 1 = j by omega]
      linarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hij (key i j h hj).ne
    · exact absurd hij (key j i h hi).ne'
  have hxinj : Set.InjOn (fun j : ℕ => (j : ℝ) / (2 * m + 1)) (Finset.Icc 1 (2 * m)) := by
    intro i _ j _ hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hlt i j h).ne
    · exact h
    · exact absurd hij (hlt j i h).ne'
  have hdisj : Disjoint ((Finset.range (2 * m + 1)).image ξ)
      ((Finset.Icc 1 (2 * m)).image (fun j : ℕ => (j : ℝ) / (2 * m + 1))) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hy1 hy2
    obtain ⟨i, hi, rfl⟩ := hy1
    obtain ⟨j, hj, hji⟩ := hy2
    have h1 := (hξ i (by omega)).1
    rw [← hji] at h1
    have := hlt' _ _ h1.1
    have := hlt' _ _ h1.2
    omega
  set S : Finset ℝ := (Finset.range (2 * m + 1)).image ξ ∪
    (Finset.Icc 1 (2 * m)).image (fun j : ℕ => (j : ℝ) / (2 * m + 1)) with hS
  have hcard : S.card = 4 * m + 1 := by
    rw [hS, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hξinj,
      Finset.card_image_of_injOn hxinj]
    simp only [Finset.card_range, Nat.card_Icc]
    omega
  have hle1 : ∀ j : ℕ, j ≤ 2 * m + 1 → (j : ℝ) / (2 * m + 1) ≤ 1 := by
    intro j hj
    rw [div_le_one hMpos]
    have : (j : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hj
    push_cast at this
    exact this
  have hlt1 : ∀ j : ℕ, j ≤ 2 * m → (j : ℝ) / (2 * m + 1) < 1 := by
    intro j hj
    rw [div_lt_one hMpos]
    have : (j : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show j < 2 * m + 1 by omega)
    push_cast at this
    exact this
  have hSin : ∀ x ∈ S, x ∈ Set.Ico (0 : ℝ) 1 := by
    intro x hx
    rw [hS, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [Finset.mem_range] at hi
      have h1 := (hξ i (by omega)).1
      have h2 : (0 : ℝ) ≤ (i : ℝ) / (2 * m + 1) := by positivity
      have h3 := hle1 (i + 1) (by omega)
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · rw [Finset.mem_Icc] at hj
      exact ⟨by positivity, hlt1 j hj.2⟩
  have hSz : ∀ x ∈ S, trigPoly (2 * m) (dco d) x = 0 := by
    intro x hx
    rw [hS, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [Finset.mem_range] at hi
      exact (hξ i (by omega)).2
    · rw [Finset.mem_Icc] at hj
      exact hnode j hj.1 hj.2
  have hz := zero_bound (2 * m) (dco d) S hSin hSz (by rw [hcard]; omega)
  have hne0 : ∀ n ∈ Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ), n ≠ 0 → d n = 0 := by
    intro n hn hn0
    have h := hz n hn
    unfold dco at h
    rcases mul_eq_zero.mp h with h' | h'
    · exfalso
      have hn0' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) ≠ 0 := by
        apply mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hn0'
      exact this h'
    · exact h'
  intro n hn
  by_cases hn0 : n = 0
  · subst hn0
    have h0 := hv 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, zero_div] at h0
    unfold trigPoly at h0
    rw [Finset.sum_eq_single 0] at h0
    · simpa [e] using h0
    · intro b hb hb0
      rw [hne0 b hb hb0, zero_mul]
    · intro h
      exact absurd hn h
  · exact hne0 n hn hn0

namespace hermite

/-- Coefficients supported on `[-N, N]` from a vector indexed by that interval. -/
noncomputable def toA (N : ℕ) (c : (Finset.Icc (-(N : ℤ)) N) → ℂ) : ℤ → ℂ :=
  fun n => if h : n ∈ Finset.Icc (-(N : ℤ)) N then c ⟨n, h⟩ else 0

theorem trigPoly_toA (N : ℕ) (c : (Finset.Icc (-(N : ℤ)) N) → ℂ) (x : ℝ) :
    trigPoly N (toA N c) x = ∑ n : (Finset.Icc (-(N : ℤ)) N), c n * e ((n : ℤ) * x) := by
  unfold trigPoly
  rw [← Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [toA, dif_pos n.2]

theorem trigPoly_dco_toA (N : ℕ) (c : (Finset.Icc (-(N : ℤ)) N) → ℂ) (x : ℝ) :
    trigPoly N (dco (toA N c)) x = ∑ n : (Finset.Icc (-(N : ℤ)) N),
      2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ)) : ℂ) * e ((n : ℤ) * x) * c n := by
  unfold trigPoly
  rw [← Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [dco, toA, dif_pos n.2]
  ring

/-- Node attached to a row index `r`: `|r| / (2m+1)`. -/
noncomputable def pt (m : ℕ) (r : ℤ) : ℝ := (r.natAbs : ℝ) / (2 * m + 1)

/-- Hermite data matrix: rows `r ≤ 0` give values at node `-r`, rows `r > 0` slopes at `r`. -/
noncomputable def W (m : ℕ) :
    Matrix (Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ))
      (Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ)) ℂ :=
  fun r n => if (r : ℤ) ≤ 0 then e ((n : ℤ) * pt m r) else
    2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ)) : ℂ) * e ((n : ℤ) * pt m r)

theorem W_mulVec (m : ℕ) (c : (Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ)) → ℂ)
    (r : (Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ))) :
    (W m).mulVec c r = if (r : ℤ) ≤ 0 then trigPoly (2 * m) (toA (2 * m) c) (pt m r) else
      trigPoly (2 * m) (dco (toA (2 * m) c)) (pt m r) := by
  have hmv : (W m).mulVec c r = ∑ n, W m r n * c n := rfl
  rw [hmv]
  by_cases h : (r : ℤ) ≤ 0
  · rw [if_pos h, trigPoly_toA]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [W, if_pos h]
    ring
  · rw [if_neg h, trigPoly_dco_toA]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [W, if_neg h]

theorem W_inj (m : ℕ) : Function.Injective (Matrix.mulVecLin (W m)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have hval : ∀ j : ℕ, j ≤ 2 * m →
      trigPoly (2 * m) (toA (2 * m) c) ((j : ℝ) / (2 * m + 1)) = 0 := by
    intro j hj
    have h := congrFun hc ⟨-(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [Matrix.mulVecLin_apply, W_mulVec, if_pos (by simp)] at h
    simpa [pt] using h
  have hder : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m →
      trigPoly (2 * m) (dco (toA (2 * m) c)) ((j : ℝ) / (2 * m + 1)) = 0 := by
    intro j hj1 hj2
    have h := congrFun hc ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [Matrix.mulVecLin_apply, W_mulVec, if_neg (by simp; omega)] at h
    simpa [pt] using h
  have hR := hermite_unique m (herm (toA (2 * m) c))
    (fun x => by rw [trigPoly_herm]; simp)
    (fun j hj => by rw [trigPoly_herm, hval j hj]; simp)
    (fun j h1 h2 => by
      have h := herm_hasDerivAt (2 * m) (toA (2 * m) c) ((j : ℝ) / (2 * m + 1))
      rwa [hder j h1 h2, Complex.zero_re, Complex.ofReal_zero] at h)
  have hI := hermite_unique m (aherm (toA (2 * m) c))
    (fun x => by rw [trigPoly_aherm]; simp)
    (fun j hj => by rw [trigPoly_aherm, hval j hj]; simp)
    (fun j h1 h2 => by
      have h := aherm_hasDerivAt (2 * m) (toA (2 * m) c) ((j : ℝ) / (2 * m + 1))
      rwa [hder j h1 h2, Complex.zero_im, Complex.ofReal_zero] at h)
  funext n
  have h := herm_add (toA (2 * m) c) n
  rw [hR n n.2, hI n n.2] at h
  simp only [toA, dif_pos n.2] at h
  simpa using h

end hermite

/-- L13: existence of the real Hermite interpolant for arbitrary real data. -/
theorem hermite_exists (m : ℕ) (V D : ℕ → ℝ) :
    ∃ a : ℤ → ℂ, (∀ x : ℝ, (trigPoly (2 * m) a x).im = 0) ∧
      (∀ j : ℕ, j ≤ 2 * m → trigPoly (2 * m) a (j / (2 * m + 1)) = ((V j : ℝ) : ℂ)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 * m →
        HasDerivAt (trigPoly (2 * m) a) ((D j : ℝ) : ℂ) (j / (2 * m + 1))) := by
  classical
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp (hermite.W_inj m))
    (fun r => if (r : ℤ) ≤ 0 then ((V (r : ℤ).natAbs : ℝ) : ℂ) else ((D (r : ℤ).natAbs : ℝ) : ℂ))
  refine ⟨hermite.herm (hermite.toA (2 * m) c), fun x => by rw [hermite.trigPoly_herm]; simp,
    ?_, ?_⟩
  · intro j hj
    have h := congrFun hc ⟨-(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [Matrix.mulVecLin_apply, hermite.W_mulVec, if_pos (by simp), if_pos (by simp)] at h
    simp only [hermite.pt, Int.natAbs_neg, Int.natAbs_natCast] at h
    rw [hermite.trigPoly_herm, h, Complex.ofReal_re]
  · intro j h1 h2
    have h := congrFun hc ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [Matrix.mulVecLin_apply, hermite.W_mulVec, if_neg (by simp; omega),
      if_neg (by simp; omega)] at h
    simp only [hermite.pt, Int.natAbs_natCast] at h
    have hd := hermite.herm_hasDerivAt (2 * m) (hermite.toA (2 * m) c) ((j : ℝ) / (2 * m + 1))
    rwa [h, Complex.ofReal_re] at hd

/-- L14: if the prescribed slopes sum to zero, the slope at the node `0` is zero. -/
theorem deriv_at_zero (m : ℕ) (a : ℤ → ℂ) (D : ℕ → ℝ)
    (hd : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m →
      HasDerivAt (trigPoly (2 * m) a) ((D j : ℝ) : ℂ) (j / (2 * m + 1)))
    (hsum : ∑ j ∈ Finset.Icc 1 (2 * m), D j = 0) :
    HasDerivAt (trigPoly (2 * m) a) 0 0 := by
  have hD0 := trigPoly_hasDerivAt (2 * m) a 0
  have hq := quad (2 * m) (2 * m + 1) (by omega) (dco a) 0
  have hdco0 : dco a 0 = 0 := by simp [dco]
  rw [hdco0, mul_zero, Finset.sum_range_succ'] at hq
  have hterm : ∀ j ∈ Finset.range (2 * m),
      trigPoly (2 * m) (dco a) (0 + ((j + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) =
        ((D (j + 1) : ℝ) : ℂ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hpt : (0 : ℝ) + ((j + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) =
        ((j + 1 : ℕ) : ℝ) / (2 * m + 1) := by
      push_cast
      ring
    rw [hpt]
    exact (trigPoly_hasDerivAt (2 * m) a _).unique (hd (j + 1) (by omega) (by omega))
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum] at hq
  have hsum' : ∑ j ∈ Finset.range (2 * m), D (j + 1) = 0 := by
    rw [nderiv.Icc_eq_map, Finset.sum_map] at hsum
    exact hsum
  rw [hsum', Complex.ofReal_zero, zero_add] at hq
  have h0 : (0 : ℝ) + ((0 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) = 0 := by simp
  rw [h0] at hq
  rw [hq] at hD0
  exact hD0

/-! Zero counting and sign analysis -/

namespace rolle

/-- One Rolle step for `φ'`. -/
theorem step (φ' φ'' : ℝ → ℝ) (h2 : ∀ x, HasDerivAt φ' (φ'' x) x) (a b : ℝ) (hab : a < b)
    (ha : φ' a = 0) (hb : φ' b = 0) : ∃ z ∈ Set.Ioo a b, φ'' z = 0 := by
  have hc : ContinuousOn φ' (Set.Icc a b) :=
    fun x _ => (h2 x).continuousAt.continuousWithinAt
  exact exists_hasDerivAt_eq_zero hab hc (by rw [ha, hb]) (fun x _ => h2 x)

/-- Optional Rolle step producing a finset of size `≥ k`. -/
theorem opt (φ' φ'' : ℝ → ℝ) (h2 : ∀ x, HasDerivAt φ' (φ'' x) x) (a b : ℝ) (k : ℕ)
    (hk : k ≤ 1) (h : k = 1 → a < b ∧ φ' a = 0 ∧ φ' b = 0) :
    ∃ T : Finset ℝ, (∀ x ∈ T, x ∈ Set.Ioo a b ∧ φ'' x = 0) ∧ k ≤ T.card := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h0 | h1
  · exact ⟨∅, by simp, by simp [h0]⟩
  · obtain ⟨hab, ha, hb⟩ := h h1
    obtain ⟨z, hz, hz0⟩ := step φ' φ'' h2 a b hab ha hb
    refine ⟨{z}, ?_, by simp [h1]⟩
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨hz, hz0⟩

/-- Gluing finsets lying in consecutive intervals. -/
theorem glue (P : ℝ → Prop) (a b c d : ℝ) (hbc : b ≤ c) (T1 T2 : Finset ℝ) (k1 k2 : ℕ)
    (h1 : ∀ x ∈ T1, x ∈ Set.Ioo a b ∧ P x) (hk1 : k1 ≤ T1.card)
    (h2 : ∀ x ∈ T2, x ∈ Set.Ioo c d ∧ P x) (hk2 : k2 ≤ T2.card) (had : a ≤ c) (hbd : b ≤ d) :
    ∃ T : Finset ℝ, (∀ x ∈ T, x ∈ Set.Ioo a d ∧ P x) ∧ k1 + k2 ≤ T.card := by
  classical
  refine ⟨T1 ∪ T2, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨⟨hx1, hx2⟩, hP⟩ := h1 x hx
      exact ⟨⟨hx1, by linarith⟩, hP⟩
    · obtain ⟨⟨hx1, hx2⟩, hP⟩ := h2 x hx
      exact ⟨⟨by linarith, hx2⟩, hP⟩
  · have hdis : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := (h1 x hx1).1.2
      have := (h2 x hx2).1.1
      linarith
    rw [Finset.card_union_of_disjoint hdis]
    omega

/-- Im of a derivative of an everywhere-real function vanishes. -/
theorem im_deriv_zero (g : ℝ → ℂ) (g' : ℝ → ℂ) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hr : ∀ x, (g x).im = 0) (x : ℝ) : (g' x).im = 0 := by
  have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hg x)
  have h2 : (⇑Complex.imCLM ∘ g) = fun _ => (0 : ℝ) := funext fun y => by simp [hr y]
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const x 0)
  simpa using h3

end rolle

/-- L15: Rolle counting on one interval.  `φ` vanishes at `p < q`; `np`/`nq` flag a double
zero at `p`/`q`, `ne` flags an extra zero inside.  Then `φ''` has `np + nq + ne` distinct
zeros in `(p,q)`. -/
theorem rolle_count (φ φ' φ'' : ℝ → ℝ) (h1 : ∀ x, HasDerivAt φ (φ' x) x)
    (h2 : ∀ x, HasDerivAt φ' (φ'' x) x) (p q : ℝ) (hpq : p < q) (hp : φ p = 0) (hq : φ q = 0)
    (np nq ne : ℕ) (hnp : np ≤ 1) (hnq : nq ≤ 1) (hne : ne ≤ 1)
    (hdp : np = 1 → φ' p = 0) (hdq : nq = 1 → φ' q = 0)
    (hex : ne = 1 → ∃ y ∈ Set.Ioo p q, φ y = 0) :
    ∃ S : Finset ℝ, (∀ x ∈ S, x ∈ Set.Ioo p q ∧ φ'' x = 0) ∧ np + nq + ne ≤ S.card := by
  have hc : ContinuousOn φ (Set.Icc p q) :=
    fun x _ => (h1 x).continuousAt.continuousWithinAt
  -- zeros ξ1 ≤ ξ2 of φ' in (p,q), with ξ1 < ξ2 when ne = 1
  obtain ⟨ξ1, ξ2, hp1, h12, h2q, hz1, hz2, hlt⟩ : ∃ ξ1 ξ2 : ℝ, p < ξ1 ∧ ξ1 ≤ ξ2 ∧ ξ2 < q ∧
      φ' ξ1 = 0 ∧ φ' ξ2 = 0 ∧ (ne = 1 → ξ1 < ξ2) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hne with h0 | h1'
    · obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero hpq hc (by rw [hp, hq]) (fun x _ => h1 x)
      exact ⟨ξ, ξ, hξ.1, le_refl _, hξ.2, hξ0, hξ0, fun h => by omega⟩
    · obtain ⟨y, hy, hy0⟩ := hex h1'
      obtain ⟨ξ1, hξ1, hξ10⟩ := exists_hasDerivAt_eq_zero hy.1 (hc.mono
        (Set.Icc_subset_Icc (le_refl _) hy.2.le)) (by rw [hp, hy0]) (fun x _ => h1 x)
      obtain ⟨ξ2, hξ2, hξ20⟩ := exists_hasDerivAt_eq_zero hy.2 (hc.mono
        (Set.Icc_subset_Icc hy.1.le (le_refl _))) (by rw [hq, hy0]) (fun x _ => h1 x)
      exact ⟨ξ1, ξ2, hξ1.1, by linarith [hξ1.2, hξ2.1], hξ2.2, hξ10, hξ20,
        fun _ => by linarith [hξ1.2, hξ2.1]⟩
  obtain ⟨TL, hTL, hkL⟩ := rolle.opt φ' φ'' h2 p ξ1 np hnp (fun h => ⟨hp1, hdp h, hz1⟩)
  obtain ⟨TM, hTM, hkM⟩ := rolle.opt φ' φ'' h2 ξ1 ξ2 ne hne (fun h => ⟨hlt h, hz1, hz2⟩)
  obtain ⟨TR, hTR, hkR⟩ := rolle.opt φ' φ'' h2 ξ2 q nq hnq (fun h => ⟨h2q, hz2, hdq h⟩)
  obtain ⟨T1, hT1, hk1⟩ := rolle.glue (fun x => φ'' x = 0) p ξ1 ξ1 ξ2 (le_refl _) TL TM np ne
    hTL hkL hTM hkM hp1.le h12
  obtain ⟨T, hT, hk⟩ := rolle.glue (fun x => φ'' x = 0) p ξ2 ξ2 q (le_refl _) T1 TR (np + ne) nq
    hT1 hk1 hTR hkR (by linarith) h2q.le
  exact ⟨T, hT, by omega⟩

/-- Counting helper (proved here): finsets lying in consecutive disjoint open intervals
`(u k, u (k+1))` have a union whose cardinality is the sum of the cardinalities. -/
theorem card_union_intervals (K : ℕ) (u : ℕ → ℝ) (hu : StrictMono u) (S : ℕ → Finset ℝ)
    (hS : ∀ k < K, ∀ x ∈ S k, x ∈ Set.Ioo (u k) (u (k + 1))) :
    ((Finset.range K).biUnion S).card = ∑ k ∈ Finset.range K, (S k).card := by
  classical
  apply Finset.card_biUnion
  intro k hk l hl hkl
  simp only [Finset.coe_range, Set.mem_Iio] at hk hl
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxk hxl
  have h1 := hS k hk x hxk
  have h2 := hS l hl x hxl
  rcases lt_or_gt_of_ne hkl with h | h
  · have : u (k + 1) ≤ u l := hu.monotone (by omega)
    linarith [h1.2, h2.1]
  · have : u (l + 1) ≤ u k := hu.monotone (by omega)
    linarith [h1.1, h2.2]

/-- L16: the second derivative of a real trigonometric polynomial of degree `≤ N` takes a
nonzero constant value `c` at no more than `2N` points of `[0,1)`. -/
theorem zero_count (N : ℕ) (a : ℤ → ℂ) (hreal : ∀ x : ℝ, (trigPoly N a x).im = 0) (c : ℝ)
    (hc : c ≠ 0) (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Set.Ico (0 : ℝ) 1)
    (hz : ∀ x ∈ S, (trigPoly N (dco (dco a)) x).re = c) : S.card ≤ 2 * N := by
  by_contra hlt
  push_neg at hlt
  have hr1 : ∀ x : ℝ, (trigPoly N (dco a) x).im = 0 :=
    rolle.im_deriv_zero _ _ (fun x => trigPoly_hasDerivAt N a x) hreal
  have hr2 : ∀ x : ℝ, (trigPoly N (dco (dco a)) x).im = 0 :=
    rolle.im_deriv_zero _ _ (fun x => trigPoly_hasDerivAt N (dco a) x) hr1
  set b : ℤ → ℂ := fun n => dco (dco a) n - (if n = 0 then (c : ℂ) else 0) with hb
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := by
    rw [Finset.mem_Icc]; omega
  have hbx : ∀ x : ℝ, trigPoly N b x = trigPoly N (dco (dco a)) x - c := by
    intro x
    have : trigPoly N b x = trigPoly N (dco (dco a)) x -
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (if n = 0 then (c : ℂ) else 0) * e (n * x) := by
      unfold trigPoly
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      simp only [hb]
      ring
    rw [this]
    congr 1
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [e]
    · intro n _ hn
      simp [hn]
    · intro h; exact absurd h0mem h
  have hzero : ∀ x ∈ S, trigPoly N b x = 0 := by
    intro x hx
    rw [hbx x]
    apply Complex.ext
    · simp [hz x hx]
    · simp [hr2 x]
  have := zero_bound N b S hS hzero hlt 0 h0mem
  simp only [hb, dco] at this
  simp at this
  exact hc this

namespace sign

theorem local_pos (φ φ' : ℝ → ℝ) (x0 c : ℝ) (hc : 0 < c) (h0 : φ x0 = 0)
    (hd : ∀ᶠ x in nhds x0, HasDerivAt φ (φ' x) x) (hd0 : φ' x0 = 0)
    (hd2 : HasDerivAt φ' c x0) : ∀ᶠ z in nhdsWithin x0 {x0}ᶜ, 0 < φ z := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hd2
  have hev : ∀ᶠ z in nhdsWithin x0 {x0}ᶜ, 0 < slope φ' x0 z := hs.eventually (lt_mem_nhds hc)
  rw [Metric.eventually_nhds_iff] at hd
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε1, hε1, h1⟩ := hd
  obtain ⟨ε2, hε2, h2⟩ := hev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min ε1 ε2, lt_min hε1 hε2, fun z hz hzne => ?_⟩
  have hzne' : z ≠ x0 := hzne
  have hzd : |z - x0| < min ε1 ε2 := by rwa [Real.dist_eq] at hz
  have hm1 := min_le_left ε1 ε2
  have hm2 := min_le_right ε1 ε2
  rw [abs_lt] at hzd
  -- every point between z and x0 is close to x0
  have hclose : ∀ w, min z x0 ≤ w → w ≤ max z x0 → dist w x0 < ε1 ∧ dist w x0 < ε2 := by
    intro w hw1 hw2
    simp only [Real.dist_eq, abs_lt]
    rcases le_total z x0 with h | h
    · rw [min_eq_left h] at hw1
      rw [max_eq_right h] at hw2
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rw [min_eq_right h] at hw1
      rw [max_eq_left h] at hw2
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rcases lt_or_gt_of_ne hzne' with hlt | hgt
  · have hcon : ContinuousOn φ (Set.Icc z x0) := by
      intro w hw
      exact (h1 (hclose w (by rw [min_eq_left hlt.le]; exact hw.1)
        (by rw [max_eq_right hlt.le]; exact hw.2)).1).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcon
      (fun w hw => h1 (hclose w (by rw [min_eq_left hlt.le]; exact hw.1.le)
        (by rw [max_eq_right hlt.le]; exact hw.2.le)).1)
    have hsl := h2 (hclose ξ (by rw [min_eq_left hlt.le]; exact hξ.1.le)
        (by rw [max_eq_right hlt.le]; exact hξ.2.le)).2 (ne_of_lt hξ.2)
    rw [slope_def_field, hd0, sub_zero] at hsl
    have hneg : ξ - x0 < 0 := by linarith [hξ.2]
    have hφ' : φ' ξ < 0 := by
      by_contra hcon'
      push_neg at hcon'
      have : φ' ξ / (ξ - x0) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hcon' hneg.le
      linarith
    rw [h0, eq_div_iff (by linarith)] at hξeq
    nlinarith
  · have hcon : ContinuousOn φ (Set.Icc x0 z) := by
      intro w hw
      exact (h1 (hclose w (by rw [min_eq_right hgt.le]; exact hw.1)
        (by rw [max_eq_left hgt.le]; exact hw.2)).1).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ φ' hgt hcon
      (fun w hw => h1 (hclose w (by rw [min_eq_right hgt.le]; exact hw.1.le)
        (by rw [max_eq_left hgt.le]; exact hw.2.le)).1)
    have hsl := h2 (hclose ξ (by rw [min_eq_right hgt.le]; exact hξ.1.le)
        (by rw [max_eq_left hgt.le]; exact hξ.2.le)).2 (ne_of_gt hξ.1)
    rw [slope_def_field, hd0, sub_zero] at hsl
    have hpos : 0 < ξ - x0 := by linarith [hξ.1]
    have hφ' : 0 < φ' ξ := by
      by_contra hcon'
      push_neg at hcon'
      have : φ' ξ / (ξ - x0) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcon' hpos.le
      linarith
    rw [h0, eq_div_iff (by linarith)] at hξeq
    nlinarith

theorem local_ne (φ φ' : ℝ → ℝ) (x0 c : ℝ) (hc : c ≠ 0) (h0 : φ x0 = 0)
    (hd : ∀ᶠ x in nhds x0, HasDerivAt φ (φ' x) x) (hd0 : φ' x0 = 0)
    (hd2 : HasDerivAt φ' c x0) :
    (0 < c → ∀ᶠ z in nhdsWithin x0 {x0}ᶜ, 0 < φ z) ∧
      (c < 0 → ∀ᶠ z in nhdsWithin x0 {x0}ᶜ, φ z < 0) := by
  refine ⟨fun hcp => local_pos φ φ' x0 c hcp h0 hd hd0 hd2, fun hcn => ?_⟩
  have := local_pos (fun x => -φ x) (fun x => -φ' x) x0 (-c) (by linarith)
    (by simp [h0]) (hd.mono fun x hx => hx.neg) (by simp [hd0]) hd2.neg
  exact this.mono fun z hz => by linarith

end sign

/-- L17: sign propagation.  `φ` is nonzero off the nodes in `(0,1)`, has a double zero with
nonzero second derivative at each interior node, and is positive somewhere: then `φ ≥ 0`. -/
theorem sign_lemma (m : ℕ) (φ φ' : ℝ → ℝ) (c : ℕ → ℝ)
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hnz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, (∀ j : ℕ, y ≠ j / (2 * m + 1)) → φ y ≠ 0)
    (hnode : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m → φ (j / (2 * m + 1)) = 0)
    (hderiv : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m →
      ∀ᶠ x in nhds ((j : ℝ) / (2 * m + 1)), HasDerivAt φ (φ' x) x)
    (hd0 : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m → φ' (j / (2 * m + 1)) = 0)
    (hd2 : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m → HasDerivAt φ' (c j) (j / (2 * m + 1)) ∧ c j ≠ 0)
    (hpos : ∃ y ∈ Set.Ioo (0 : ℝ) 1, 0 < φ y) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ x := by
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  -- a node in (0,1) has index in [1, 2m]
  have hidx : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ j : ℕ, y = j / (2 * m + 1) → 1 ≤ j ∧ j ≤ 2 * m := by
    intro y hy j hj
    rw [hj] at hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [div_pos_iff_of_pos_right hM] at hy1
    rw [div_lt_one hM] at hy2
    have h1 : (0 : ℝ) < j := hy1
    have h2 : (j : ℝ) < 2 * m + 1 := hy2
    have h1' : 0 < j := by exact_mod_cast h1
    have h2' : j < 2 * m + 1 := by exact_mod_cast h2
    omega
  have hcat : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt φ y := fun y hy =>
    hcont.continuousAt (Icc_mem_nhds hy.1 hy.2)
  -- local behaviour at a point of (0,1)
  let A : Set ℝ := {y | ∀ᶠ z in nhds y, 0 ≤ φ z}
  let B : Set ℝ := {y | ∀ᶠ z in nhds y, φ z ≤ 0}
  have hA : IsOpen A := isOpen_setOf_eventually_nhds
  have hB : IsOpen B := isOpen_setOf_eventually_nhds
  have hcover : Set.Ioo (0 : ℝ) 1 ⊆ A ∪ B := by
    intro y hy
    by_cases hn : ∃ j : ℕ, y = j / (2 * m + 1)
    · obtain ⟨j, hj⟩ := hn
      obtain ⟨hj1, hj2⟩ := hidx y hy j hj
      have hl := sign.local_ne φ φ' _ (c j) (hd2 j hj1 hj2).2 (hnode j hj1 hj2)
        (hderiv j hj1 hj2) (hd0 j hj1 hj2) (hd2 j hj1 hj2).1
      rcases lt_or_gt_of_ne (hd2 j hj1 hj2).2 with hneg | hposc
      · right
        have h := eventually_nhdsWithin_iff.mp (hl.2 hneg)
        show ∀ᶠ z in nhds y, φ z ≤ 0
        rw [hj]
        refine h.mono fun z hz => ?_
        by_cases hzj : z = (j : ℝ) / (2 * m + 1)
        · rw [hzj, hnode j hj1 hj2]
        · exact (hz hzj).le
      · left
        have h := eventually_nhdsWithin_iff.mp (hl.1 hposc)
        show ∀ᶠ z in nhds y, 0 ≤ φ z
        rw [hj]
        refine h.mono fun z hz => ?_
        by_cases hzj : z = (j : ℝ) / (2 * m + 1)
        · rw [hzj, hnode j hj1 hj2]
        · exact (hz hzj).le
    · push_neg at hn
      have hne := hnz y hy hn
      rcases lt_or_gt_of_ne hne with hneg | hposy
      · right
        exact ((hcat y hy).eventually (gt_mem_nhds hneg)).mono fun z hz => hz.le
      · left
        exact ((hcat y hy).eventually (lt_mem_nhds hposy)).mono fun z hz => hz.le
  have hdisj : ∀ y ∈ Set.Ioo (0 : ℝ) 1, y ∈ A → y ∈ B → False := by
    intro y hy hyA hyB
    have hz : ∀ᶠ z in nhds y, φ z = 0 :=
      (hyA.and hyB).mono fun z hz => le_antisymm hz.2 hz.1
    by_cases hn : ∃ j : ℕ, y = j / (2 * m + 1)
    · obtain ⟨j, hj⟩ := hn
      obtain ⟨hj1, hj2⟩ := hidx y hy j hj
      have hl := sign.local_ne φ φ' _ (c j) (hd2 j hj1 hj2).2 (hnode j hj1 hj2)
        (hderiv j hj1 hj2) (hd0 j hj1 hj2) (hd2 j hj1 hj2).1
      have hne : ∀ᶠ z in nhdsWithin y {y}ᶜ, φ z ≠ 0 := by
        rw [hj]
        rcases lt_or_gt_of_ne (hd2 j hj1 hj2).2 with hneg | hposc
        · exact (hl.2 hneg).mono fun z hz => hz.ne
        · exact (hl.1 hposc).mono fun z hz => hz.ne'
      obtain ⟨z, hz1, hz2⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and hne).exists
      exact hz2 hz1
    · push_neg at hn
      exact hnz y hy hn hz.self_of_nhds
  have hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ x := by
    intro x hx
    by_contra hneg
    push_neg at hneg
    obtain ⟨y, hy, hyp⟩ := hpos
    have hyA : y ∈ A := ((hcat y hy).eventually (lt_mem_nhds hyp)).mono fun z hz => hz.le
    have hxB : x ∈ B := ((hcat x hx).eventually (gt_mem_nhds hneg)).mono fun z hz => hz.le
    obtain ⟨z, hzI, hzA, hzB⟩ :=
      isPreconnected_Ioo A B hA hB hcover ⟨y, hy, hyA⟩ ⟨x, hx, hxB⟩
    exact hdisj z hzI hzA hzB
  intro x hx
  have hxc : x ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact hx
  exact ContinuousWithinAt.closure_le hxc continuousWithinAt_const
    ((hcont x hx).mono Set.Ioo_subset_Icc_self) hIoo

namespace eone

lemma hasDerivAt_re {F : ℝ → ℂ} {F' : ℂ} {x : ℝ} (h : HasDerivAt F F' x) :
    HasDerivAt (fun y => (F y).re) F'.re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  simpa [Function.comp_def] using this

lemma sum_flags (m : ℕ) (ne : ℕ → ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1),
        ((if 1 ≤ k then 1 else 0) + (if k + 1 ≤ 2 * m then 1 else 0) + ne k)
      = 4 * m + ∑ k ∈ Finset.range (2 * m + 1), ne k := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.range (2 * m + 1), (if 1 ≤ k then 1 else 0 : ℕ) = 2 * m := by
    rw [Finset.sum_range_succ']
    simp
  have h2 : ∑ k ∈ Finset.range (2 * m + 1), (if k + 1 ≤ 2 * m then 1 else 0 : ℕ) = 2 * m := by
    rw [Finset.sum_range_succ]
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun k hk => by
      simp only [Finset.mem_range] at hk
      rw [if_pos (by omega)])]
    simp
  omega

lemma u_strictMono (m : ℕ) : StrictMono (fun k : ℕ => (k : ℝ) / (2 * m + 1)) := by
  intro i j hij
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  apply div_lt_div_of_pos_right _ hM
  exact_mod_cast hij

lemma mem_Ioo01 (m : ℕ) (x : ℝ) (k : ℕ) (hk : k < 2 * m + 1)
    (hx : x ∈ Set.Ioo ((k : ℝ) / (2 * m + 1)) (((k + 1 : ℕ) : ℝ) / (2 * m + 1))) :
    x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  have h0 : (0 : ℝ) ≤ (k : ℝ) / (2 * m + 1) := by positivity
  have h1 : ((k + 1 : ℕ) : ℝ) / (2 * m + 1) ≤ 1 := by
    rw [div_le_one hM]
    have : k + 1 ≤ 2 * m + 1 := hk
    exact_mod_cast this
  exact ⟨lt_of_le_of_lt h0 hx.1, lt_of_lt_of_le hx.2 h1⟩

lemma count (m : ℕ) (φ φ' φ'' : ℝ → ℝ) (h1 : ∀ x, HasDerivAt φ (φ' x) x)
    (h2 : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hz : ∀ k : ℕ, k ≤ 2 * m + 1 → φ ((k : ℝ) / (2 * m + 1)) = 0)
    (hd : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * m → φ' ((k : ℝ) / (2 * m + 1)) = 0)
    (ne : ℕ → ℕ) (hne : ∀ k, ne k ≤ 1)
    (hex : ∀ k, k < 2 * m + 1 → ne k = 1 →
      ∃ y ∈ Set.Ioo ((k : ℝ) / (2 * m + 1)) (((k + 1 : ℕ) : ℝ) / (2 * m + 1)), φ y = 0) :
    ∃ T : Finset ℝ, (∀ x ∈ T, ∃ k, k < 2 * m + 1 ∧
        x ∈ Set.Ioo ((k : ℝ) / (2 * m + 1)) (((k + 1 : ℕ) : ℝ) / (2 * m + 1))) ∧
      (∀ x ∈ T, φ'' x = 0) ∧ 4 * m + ∑ k ∈ Finset.range (2 * m + 1), ne k ≤ T.card := by
  have hu := u_strictMono m
  have H : ∀ k : ℕ, ∃ S : Finset ℝ, k < 2 * m + 1 →
      (∀ x ∈ S, x ∈ Set.Ioo ((k : ℝ) / (2 * m + 1)) (((k + 1 : ℕ) : ℝ) / (2 * m + 1)) ∧
        φ'' x = 0) ∧
      (if 1 ≤ k then 1 else 0) + (if k + 1 ≤ 2 * m then 1 else 0) + ne k ≤ S.card := by
    intro k
    by_cases hk : k < 2 * m + 1
    · obtain ⟨S, hS1, hS2⟩ := rolle_count φ φ' φ'' h1 h2 ((k : ℝ) / (2 * m + 1))
        (((k + 1 : ℕ) : ℝ) / (2 * m + 1)) (hu (Nat.lt_succ_self k)) (hz k (by omega))
        (hz (k + 1) (by omega)) (if 1 ≤ k then 1 else 0) (if k + 1 ≤ 2 * m then 1 else 0)
        (ne k) (by split_ifs <;> omega) (by split_ifs <;> omega) (hne k)
        (fun h => hd k (by split_ifs at h <;> omega) (by omega))
        (fun h => hd (k + 1) (by omega) (by split_ifs at h <;> omega)) (hex k hk)
      exact ⟨S, fun _ => ⟨hS1, hS2⟩⟩
    · exact ⟨∅, fun h => absurd h hk⟩
  choose S hS using H
  refine ⟨(Finset.range (2 * m + 1)).biUnion S, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨k, hk, hxk⟩ := hx
    have hk' := Finset.mem_range.mp hk
    exact ⟨k, hk', ((hS k hk').1 x hxk).1⟩
  · intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨k, hk, hxk⟩ := hx
    have hk' := Finset.mem_range.mp hk
    exact ((hS k hk').1 x hxk).2
  · rw [card_union_intervals (2 * m + 1) (fun k : ℕ => (k : ℝ) / (2 * m + 1)) hu S
      (fun k hk x hx => ((hS k hk).1 x hx).1), ← sum_flags]
    exact Finset.sum_le_sum (fun k hk => (hS k (Finset.mem_range.mp hk)).2)

end eone

/-- L18: the Hermite interpolant of `B_2` (slope 0 at 0) majorizes `B_2` on `[0,1]`. -/
theorem E1_nonneg (m : ℕ) (a : ℤ → ℂ) (hreal : ∀ x : ℝ, (trigPoly (2 * m) a x).im = 0)
    (hv : ∀ j : ℕ, j ≤ 2 * m →
      trigPoly (2 * m) a (j / (2 * m + 1)) = ((Bq (j / (2 * m + 1)) : ℝ) : ℂ))
    (hd : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m →
      HasDerivAt (trigPoly (2 * m) a) (((2 * (j / (2 * m + 1)) - 1 : ℝ)) : ℂ)
        (j / (2 * m + 1)))
    (hd0 : HasDerivAt (trigPoly (2 * m) a) 0 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, Bq x ≤ (trigPoly (2 * m) a x).re := by
  classical
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  set φ : ℝ → ℝ := fun x => (trigPoly (2 * m) a x).re - Bq x with hφ
  set φ' : ℝ → ℝ := fun x => (trigPoly (2 * m) (dco a) x).re - (2 * x - 1) with hφ'
  set φ'' : ℝ → ℝ := fun x => (trigPoly (2 * m) (dco (dco a)) x).re - 2 with hφ''
  have hB : ∀ x : ℝ, HasDerivAt Bq (2 * x - 1) x := by
    intro x
    have := ((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).add_const (1 / 6 : ℝ)
    exact this.congr_deriv (by norm_num)
  have h1 : ∀ x, HasDerivAt φ (φ' x) x := fun x =>
    (eone.hasDerivAt_re (trigPoly_hasDerivAt (2 * m) a x)).sub (hB x)
  have h2 : ∀ x, HasDerivAt φ' (φ'' x) x := by
    intro x
    have hl : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    exact (eone.hasDerivAt_re (trigPoly_hasDerivAt (2 * m) (dco a) x)).sub hl
  have hz : ∀ k : ℕ, k ≤ 2 * m + 1 → φ ((k : ℝ) / (2 * m + 1)) = 0 := by
    intro k hk
    rcases Nat.lt_or_ge k (2 * m + 1) with hk' | hk'
    · simp only [hφ]
      rw [hv k (by omega), Complex.ofReal_re, sub_self]
    · have hk2 : k = 2 * m + 1 := by omega
      subst hk2
      have h1' : ((2 * m + 1 : ℕ) : ℝ) / (2 * m + 1) = (0 : ℝ) + ((1 : ℤ) : ℝ) := by
        push_cast; rw [div_self hM.ne']; ring
      simp only [hφ]
      rw [h1', trigPoly_add_int]
      have h0 := hv 0 (by omega)
      simp only [Nat.cast_zero, zero_div] at h0
      rw [h0, Complex.ofReal_re]
      norm_num [Bq]
  have hdn : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * m → φ' ((k : ℝ) / (2 * m + 1)) = 0 := by
    intro k hk1 hk2
    have := (trigPoly_hasDerivAt (2 * m) a ((k : ℝ) / (2 * m + 1))).unique (hd k hk1 hk2)
    simp only [hφ']
    rw [this, Complex.ofReal_re, sub_self]
  have hd00 : φ' 0 = 1 := by
    have := (trigPoly_hasDerivAt (2 * m) a 0).unique hd0
    simp only [hφ']
    rw [this, Complex.zero_re]
    norm_num
  have hTsub : ∀ T : Finset ℝ, (∀ x ∈ T, ∃ k, k < 2 * m + 1 ∧
        x ∈ Set.Ioo ((k : ℝ) / (2 * m + 1)) (((k + 1 : ℕ) : ℝ) / (2 * m + 1))) →
      ∀ x ∈ T, x ∈ Set.Ico (0 : ℝ) 1 := by
    intro T hT x hx
    obtain ⟨k, hk, hxk⟩ := hT x hx
    exact Set.Ioo_subset_Ico_self (eone.mem_Ioo01 m x k hk hxk)
  have hre2 : ∀ x, φ'' x = 0 → (trigPoly (2 * m) (dco (dco a)) x).re = 2 := by
    intro x hx
    simp only [hφ''] at hx
    linarith
  -- no extra zeros
  have hnz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, (∀ j : ℕ, y ≠ j / (2 * m + 1)) → φ y ≠ 0 := by
    intro y hy hyn hy0
    set k0 := ⌊y * (2 * m + 1)⌋₊ with hk0
    have hfl : (k0 : ℝ) ≤ y * (2 * m + 1) := Nat.floor_le (by nlinarith [hy.1])
    have hfl2 : y * (2 * m + 1) < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk0lt : k0 < 2 * m + 1 := by
      rw [hk0, Nat.floor_lt (by nlinarith [hy.1])]
      push_cast
      nlinarith [hy.2]
    have hlo : (k0 : ℝ) / (2 * m + 1) < y := by
      rcases lt_or_eq_of_le ((div_le_iff₀ hM).mpr hfl) with h | h
      · exact h
      · exact absurd h.symm (hyn k0)
    have hhi : y < ((k0 + 1 : ℕ) : ℝ) / (2 * m + 1) := by
      rw [lt_div_iff₀ hM]; push_cast; exact hfl2
    obtain ⟨T, hT1, hT2, hT3⟩ := eone.count m φ φ' φ'' h1 h2 hz hdn
      (fun k => if k = k0 then 1 else 0) (fun k => by split_ifs <;> omega)
      (fun k _ hk => by
        have : k = k0 := by by_contra hne; simp [hne] at hk
        subst this
        exact ⟨y, ⟨hlo, hhi⟩, hy0⟩)
    rw [Finset.sum_ite_eq' (Finset.range (2 * m + 1)) k0 (fun _ => 1),
      if_pos (Finset.mem_range.mpr hk0lt)] at hT3
    have := zero_count (2 * m) a hreal 2 (by norm_num) T (hTsub T hT1)
      (fun x hx => hre2 x (hT2 x hx))
    omega
  -- nonzero second derivative at interior nodes
  have hd2 : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m →
      HasDerivAt φ' (φ'' ((j : ℝ) / (2 * m + 1))) ((j : ℝ) / (2 * m + 1)) ∧
        φ'' ((j : ℝ) / (2 * m + 1)) ≠ 0 := by
    intro j hj1 hj2
    refine ⟨h2 _, fun hzero => ?_⟩
    obtain ⟨T, hT1, hT2, hT3⟩ := eone.count m φ φ' φ'' h1 h2 hz hdn
      (fun _ => 0) (fun _ => by omega) (fun _ _ hk => by simp at hk)
    simp only [Finset.sum_const_zero, add_zero] at hT3
    have hnot : (j : ℝ) / (2 * m + 1) ∉ T := by
      intro hmem
      obtain ⟨k, _, hlo, hhi⟩ := hT1 _ hmem
      have hu := eone.u_strictMono m
      have a1 : k < j := hu.lt_iff_lt.mp hlo
      have a2 : j < k + 1 := hu.lt_iff_lt.mp hhi
      omega
    have hcard := Finset.card_insert_of_notMem hnot
    have := zero_count (2 * m) a hreal 2 (by norm_num) (insert ((j : ℝ) / (2 * m + 1)) T)
      (by
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with hx | hx
        · subst hx
          have hlt : (j : ℝ) < 2 * m + 1 := by
            have : j < 2 * m + 1 := by omega
            exact_mod_cast this
          refine ⟨by positivity, ?_⟩
          rw [div_lt_one hM]; exact hlt
        · exact hTsub T hT1 x hx)
      (by
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with hx | hx
        · subst hx; exact hre2 _ hzero
        · exact hre2 x (hT2 x hx))
    omega
  -- positivity near 0
  have hpos : ∃ y ∈ Set.Ioo (0 : ℝ) 1, 0 < φ y := by
    have hφ0 : φ 0 = 0 := by
      have := hz 0 (by omega)
      simpa using this
    have ht := hasDerivAt_iff_tendsto_slope.mp (h1 0)
    rw [hd00] at ht
    have ht' := ht.mono_left (nhdsWithin_mono _ (fun y (hy : y ∈ Set.Ioi (0 : ℝ)) =>
      (ne_of_gt hy : y ≠ 0)))
    have hev := (ht'.eventually_const_lt (zero_lt_one' ℝ)).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
    obtain ⟨y, hy1, hy2⟩ := hev.exists
    refine ⟨y, hy2, ?_⟩
    rw [slope_def_field, hφ0, sub_zero, sub_zero] at hy1
    exact (div_pos_iff_of_pos_right hy2.1).mp hy1
  intro x hx
  have := sign_lemma m φ φ' (fun j => φ'' ((j : ℝ) / (2 * m + 1)))
    (fun y _ => (h1 y).continuousAt.continuousWithinAt) hnz
    (fun j hj1 hj2 => hz j (by omega)) (fun j _ _ => Filter.Eventually.of_forall h1)
    hdn hd2 hpos x hx
  simp only [hφ] at this
  linarith

namespace etwo

/-- The node `j / (2m+1)`. -/
noncomputable def nd (m j : ℕ) : ℝ := (j : ℝ) / (2 * m + 1)

/-- A continuous function equal to `G2` on `[0,1]`. -/
noncomputable def g (x : ℝ) : ℝ := |x - 1 / 2| - 1 / 4 - Bq x

theorem den_pos (m : ℕ) : (0 : ℝ) < 2 * m + 1 := by positivity

theorem nd_lt_iff (m i j : ℕ) : nd m i < nd m j ↔ i < j := by
  unfold nd
  rw [div_lt_div_iff_of_pos_right (den_pos m)]
  exact Nat.cast_lt

theorem nd_le_iff (m i j : ℕ) : nd m i ≤ nd m j ↔ i ≤ j := by
  unfold nd
  rw [div_le_div_iff_of_pos_right (den_pos m)]
  exact Nat.cast_le

theorem nd_strictMono (m : ℕ) : StrictMono (nd m) := fun i j h => (nd_lt_iff m i j).2 h

theorem nd_zero (m : ℕ) : nd m 0 = 0 := by simp [nd]

theorem nd_top (m : ℕ) : nd m (2 * m + 1) = 1 := by
  unfold nd
  push_cast
  exact div_self (den_pos m).ne'

theorem nd_nonneg (m j : ℕ) : 0 ≤ nd m j := by
  unfold nd
  have := den_pos m
  positivity

theorem nd_lt_half (m j : ℕ) (h : j ≤ m) : nd m j < 1 / 2 := by
  unfold nd
  rw [div_lt_iff₀ (den_pos m)]
  have : (j : ℝ) ≤ m := by exact_mod_cast h
  linarith

theorem nd_gt_half (m j : ℕ) (h : m + 1 ≤ j) : 1 / 2 < nd m j := by
  unfold nd
  rw [lt_div_iff₀ (den_pos m)]
  have : (m : ℝ) + 1 ≤ j := by exact_mod_cast h
  linarith

theorem nd_lt_one (m j : ℕ) (h : j ≤ 2 * m) : nd m j < 1 := by
  rw [← nd_top m]
  exact (nd_lt_iff m _ _).2 (by omega)

theorem nd_le_one (m j : ℕ) (h : j ≤ 2 * m + 1) : nd m j ≤ 1 := by
  rw [← nd_top m]
  exact (nd_le_iff m _ _).2 h

theorem g_left (x : ℝ) (hx : x ≤ 1 / 2) : g x = 1 / 12 - x ^ 2 := by
  unfold g Bq
  rw [abs_of_nonpos (by linarith)]
  ring

theorem g_right (x : ℝ) (hx : 1 / 2 ≤ x) : g x = -x ^ 2 + 2 * x - 11 / 12 := by
  unfold g Bq
  rw [abs_of_nonneg (by linarith)]
  ring

theorem g_cont : Continuous g := by
  unfold g Bq
  fun_prop

theorem re_d (N : ℕ) (b : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (fun y => (trigPoly N b y).re) ((trigPoly N (dco b) x).re) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (trigPoly_hasDerivAt N b x)
  simpa [Function.comp_def] using h

theorem phiA_d (R R1 : ℝ → ℝ) (hR : ∀ x, HasDerivAt R (R1 x) x) (x : ℝ) :
    HasDerivAt (fun y => R y - (1 / 12 - y ^ 2)) (R1 x + 2 * x) x := by
  have h := (hR x).sub ((hasDerivAt_const x (1 / 12 : ℝ)).sub ((hasDerivAt_id x).mul (hasDerivAt_id x)))
  have e : R1 x - (0 - (1 * id x + id x * 1)) = R1 x + 2 * x := by simp only [id]; ring
  rw [e] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => ?_))
  simp only [Pi.sub_apply, Pi.mul_apply, id]
  ring

theorem phiB_d (R R1 : ℝ → ℝ) (hR : ∀ x, HasDerivAt R (R1 x) x) (x : ℝ) :
    HasDerivAt (fun y => R y - (-y ^ 2 + 2 * y - 11 / 12)) (R1 x + 2 * x - 2) x := by
  have h := (hR x).sub (((((hasDerivAt_id x).mul (hasDerivAt_id x)).neg).add
    ((hasDerivAt_id x).const_mul 2)).sub (hasDerivAt_const x (11 / 12 : ℝ)))
  have e : R1 x - (-(1 * id x + id x * 1) + 2 * 1 - 0) = R1 x + 2 * x - 2 := by
    simp only [id]; ring
  rw [e] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => ?_))
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, id]
  ring

theorem phiA'_d (R1 R2 : ℝ → ℝ) (hR1 : ∀ x, HasDerivAt R1 (R2 x) x) (x : ℝ) :
    HasDerivAt (fun y => R1 y + 2 * y) (R2 x + 2) x := by
  have h := (hR1 x).add ((hasDerivAt_id x).const_mul 2)
  rw [mul_one] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => ?_))
  simp only [Pi.add_apply, id]

theorem phiB'_d (R1 R2 : ℝ → ℝ) (hR1 : ∀ x, HasDerivAt R1 (R2 x) x) (x : ℝ) :
    HasDerivAt (fun y => R1 y + 2 * y - 2) (R2 x + 2) x := by
  have h := ((hR1 x).add ((hasDerivAt_id x).const_mul 2)).sub_const 2
  rw [mul_one] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => ?_))
  simp only [Pi.add_apply, id]

section core

variable (m : ℕ) (R R1 R2 : ℝ → ℝ) (hR : ∀ x, HasDerivAt R (R1 x) x)
  (hR1 : ∀ x, HasDerivAt R1 (R2 x) x) (hR2 : Continuous R2)
  (hA0 : ∀ k ≤ m, R (nd m k) = 1 / 12 - nd m k ^ 2)
  (hA1 : ∀ k ≤ m, R1 (nd m k) = -2 * nd m k)
  (hB0 : ∀ k, m + 1 ≤ k → k ≤ 2 * m + 1 → R (nd m k) = -nd m k ^ 2 + 2 * nd m k - 11 / 12)
  (hB1 : ∀ k, m + 1 ≤ k → k ≤ 2 * m + 1 → R1 (nd m k) = 2 - 2 * nd m k)
  (hcount : ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Set.Ico (0 : ℝ) 1 ∧ R2 x = -2) → S.card ≤ 4 * m)

include hR hR1 hR2 hA0 hA1 hB0 hB1 hcount

theorem count (k0 e : ℕ) (he : e ≤ 1)
    (hex : e = 1 →
      (k0 < m ∧ ∃ y ∈ Set.Ioo (nd m k0) (nd m (k0 + 1)), R y = 1 / 12 - y ^ 2) ∨
      (m < k0 ∧ k0 ≤ 2 * m ∧
        ∃ y ∈ Set.Ioo (nd m k0) (nd m (k0 + 1)), R y = -y ^ 2 + 2 * y - 11 / 12))
    (E : Finset ℝ) (hE : ∀ z ∈ E, z ∈ Set.Ico (0 : ℝ) 1 ∧ R2 z = -2 ∧
      ∀ k ≤ 2 * m, k ≠ m → z ∉ Set.Ioo (nd m k) (nd m (k + 1))) :
    4 * m + e + E.card ≤ 4 * m := by
  classical
  have hS : ∀ k, ∃ S : Finset ℝ,
      (∀ x ∈ S, x ∈ Set.Ioo (nd m k) (nd m (k + 1)) ∧ R2 x + 2 = 0) ∧
      (k = m ∨ 2 * m < k → S = ∅) ∧
      (k ≠ m → k ≤ 2 * m → 2 + (if k = k0 then e else 0) ≤ S.card) := by
    intro k
    rcases lt_trichotomy k m with hk | hk | hk
    · obtain ⟨S, hS1, hS2⟩ := rolle_count (fun y => R y - (1 / 12 - y ^ 2))
        (fun y => R1 y + 2 * y) (fun y => R2 y + 2) (phiA_d R R1 hR) (phiA'_d R1 R2 hR1)
        (nd m k) (nd m (k + 1)) (nd_strictMono m (by omega))
        (by rw [hA0 k hk.le]; ring) (by rw [hA0 (k + 1) hk]; ring)
        1 1 (if k = k0 then e else 0) le_rfl le_rfl (by split_ifs <;> omega)
        (fun _ => by rw [hA1 k hk.le]; ring)
        (fun _ => by rw [hA1 (k + 1) hk]; ring)
        (fun h1 => by
          split_ifs at h1 with hkk
          · subst hkk
            rcases hex h1 with ⟨_, y, hy, hRy⟩ | ⟨h2, _⟩
            · exact ⟨y, hy, sub_eq_zero.2 hRy⟩
            · omega
          all_goals omega)
      exact ⟨S, hS1, fun h => absurd h (by omega), fun _ _ => by omega⟩
    · exact ⟨∅, by simp, fun _ => rfl, fun h => absurd hk h⟩
    · by_cases hk2 : k ≤ 2 * m
      · obtain ⟨S, hS1, hS2⟩ := rolle_count (fun y => R y - (-y ^ 2 + 2 * y - 11 / 12))
          (fun y => R1 y + 2 * y - 2) (fun y => R2 y + 2) (phiB_d R R1 hR) (phiB'_d R1 R2 hR1)
          (nd m k) (nd m (k + 1)) (nd_strictMono m (by omega))
          (by rw [hB0 k (by omega) (by omega)]; ring)
          (by rw [hB0 (k + 1) (by omega) (by omega)]; ring)
          1 1 (if k = k0 then e else 0) le_rfl le_rfl (by split_ifs <;> omega)
          (fun _ => by rw [hB1 k (by omega) (by omega)]; ring)
          (fun _ => by rw [hB1 (k + 1) (by omega) (by omega)]; ring)
          (fun h1 => by
            split_ifs at h1 with hkk
            · subst hkk
              rcases hex h1 with ⟨h2, _⟩ | ⟨_, _, y, hy, hRy⟩
              · omega
              · exact ⟨y, hy, sub_eq_zero.2 hRy⟩
            all_goals omega)
        exact ⟨S, hS1, fun h => absurd h (by omega), fun _ _ => by omega⟩
      · exact ⟨∅, by simp, fun _ => rfl, fun _ h => absurd h hk2⟩
  choose S hS1 hS2 hS3 using hS
  have hT := card_union_intervals (2 * m + 1) (nd m) (nd_strictMono m) S
    (fun k _ x hx => (hS1 k x hx).1)
  have hdisj : Disjoint ((Finset.range (2 * m + 1)).biUnion S) E := by
    rw [Finset.disjoint_left]
    intro x hxU hxE
    rw [Finset.mem_biUnion] at hxU
    obtain ⟨k, hk, hxk⟩ := hxU
    rw [Finset.mem_range] at hk
    by_cases hkm : k = m
    · rw [hS2 k (Or.inl hkm)] at hxk
      simp at hxk
    · exact (hE x hxE).2.2 k (by omega) hkm (hS1 k x hxk).1
  have hcardT := hcount ((Finset.range (2 * m + 1)).biUnion S ∪ E) (by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · rw [Finset.mem_biUnion] at hx
      obtain ⟨k, hk, hxk⟩ := hx
      rw [Finset.mem_range] at hk
      have h1 := hS1 k x hxk
      have h2 := nd_le_one m (k + 1) (by omega)
      refine ⟨⟨?_, ?_⟩, by linarith [h1.2]⟩
      · linarith [h1.1.1, nd_nonneg m k]
      · linarith [h1.1.2]
    · exact ⟨(hE x hx).1, (hE x hx).2.1⟩)
  rw [Finset.card_union_of_disjoint hdisj, hT] at hcardT
  have hle : ∀ k ∈ Finset.range (2 * m + 1),
      (if k = m then 0 else 2) + (if k = k0 then e else 0) ≤ (S k).card := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hkm : k = m
    · rw [if_pos hkm]
      have : (if k = k0 then e else 0) = 0 := by
        split_ifs with hkk
        · rcases Nat.lt_or_ge e 1 with h | h
          · omega
          · rcases hex (by omega) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
        · rfl
      omega
    · rw [if_neg hkm]
      exact hS3 k hkm (by omega)
  have hsum := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib] at hsum
  have hc : ∑ k ∈ Finset.range (2 * m + 1), (if k = m then 0 else 2 : ℕ) = 4 * m := by
    have h1 : ∑ k ∈ Finset.range (2 * m + 1), ((if k = m then 0 else 2 : ℕ) +
        (if k = m then 2 else 0 : ℕ)) = 2 * (2 * m + 1) := by
      rw [Finset.sum_congr rfl (g := fun _ => 2) (fun k _ => by split_ifs <;> rfl)]
      simp [mul_comm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h1
    rw [if_pos (Finset.mem_range.2 (by omega))] at h1
    omega
  have hd : ∑ k ∈ Finset.range (2 * m + 1), (if k = k0 then e else 0 : ℕ) = e := by
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rcases Nat.lt_or_ge e 1 with h' | h'
      · omega
      · exfalso
        rw [Finset.mem_range] at h
        rcases hex (by omega) with ⟨h2, _⟩ | ⟨_, h2, _⟩ <;> omega
  rw [hc, hd] at hsum
  omega

theorem noZ (z : ℝ) (hz : z ∈ Set.Ico (0 : ℝ) 1) (hR2z : R2 z = -2)
    (hout : ∀ k ≤ 2 * m, k ≠ m → z ∉ Set.Ioo (nd m k) (nd m (k + 1))) : False := by
  have := count m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount 0 0 (by omega)
    (fun h => absurd h (by omega)) {z}
    (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact ⟨hz, hR2z, hout⟩)
  rw [Finset.card_singleton] at this
  omega

theorem noA (k : ℕ) (hk : k < m) (y : ℝ) (hy : y ∈ Set.Ioo (nd m k) (nd m (k + 1))) :
    R y ≠ 1 / 12 - y ^ 2 := by
  intro h
  have := count m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount k 1 le_rfl
    (fun _ => Or.inl ⟨hk, y, hy, h⟩) ∅ (by simp)
  simp at this

theorem noB (k : ℕ) (hk : m < k) (hk2 : k ≤ 2 * m) (y : ℝ)
    (hy : y ∈ Set.Ioo (nd m k) (nd m (k + 1))) :
    R y ≠ -y ^ 2 + 2 * y - 11 / 12 := by
  intro h
  have := count m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount k 1 le_rfl
    (fun _ => Or.inr ⟨hk, hk2, y, hy, h⟩) ∅ (by simp)
  simp at this

theorem mid_ne (y : ℝ) (hy : y ∈ Set.Ioo (nd m m) (nd m (m + 1))) : R2 y ≠ -2 := by
  intro h
  have h1 := nd_le_one m (m + 1) (by omega)
  apply noZ m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount y
    ⟨by linarith [nd_nonneg m m, hy.1], by linarith [hy.2]⟩ h
  intro k _ hkm hyk
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · have : nd m (k + 1) ≤ nd m m := (nd_le_iff m _ _).2 (by omega)
    linarith [hyk.2, hy.1]
  · have : nd m (m + 1) ≤ nd m k := (nd_le_iff m _ _).2 (by omega)
    linarith [hyk.1, hy.2]

theorem node_ne (j : ℕ) (hj2 : j ≤ 2 * m) : R2 (nd m j) ≠ -2 := by
  intro h
  apply noZ m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount (nd m j)
    ⟨nd_nonneg m j, nd_lt_one m j hj2⟩ h
  intro k _ _ hk
  have h1 := (nd_lt_iff m _ _).1 hk.1
  have h2 := (nd_lt_iff m _ _).1 hk.2
  omega

theorem mid_pos (y : ℝ) (hy : y ∈ Set.Ioo (nd m m) (nd m (m + 1))) : 0 < R2 y + 2 := by
  have hlt : nd m m < nd m (m + 1) := nd_strictMono m (by omega)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun y => R1 y + 2 * y)
    (fun y => R2 y + 2) hlt
    (fun x _ => (phiA'_d R1 R2 hR1 x).continuousAt.continuousWithinAt)
    (fun x _ => phiA'_d R1 R2 hR1 x)
  have hξpos : 0 < R2 ξ + 2 := by
    have e : (R1 (nd m (m + 1)) + 2 * nd m (m + 1)) - (R1 (nd m m) + 2 * nd m m) = 2 := by
      rw [hA1 m le_rfl, hB1 (m + 1) le_rfl (by omega)]
      ring
    rw [hξeq, e]
    exact div_pos two_pos (sub_pos.2 hlt)
  by_contra hneg
  push_neg at hneg
  have hcont : ContinuousOn (fun y => R2 y + 2) (Set.uIcc ξ y) :=
    (hR2.add continuous_const).continuousOn
  have h0 : (0 : ℝ) ∈ Set.uIcc ((fun y => R2 y + 2) ξ) ((fun y => R2 y + 2) y) := by
    rw [Set.mem_uIcc]
    right
    exact ⟨hneg, hξpos.le⟩
  obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc hcont h0
  have hwI : w ∈ Set.Ioo (nd m m) (nd m (m + 1)) := by
    rw [Set.mem_uIcc] at hw
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [hξ.1], by linarith [hy.2]⟩
    · exact ⟨by linarith [hy.1], by linarith [hξ.2]⟩
  exact mid_ne m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount w hwI (by have hw0' : R2 w + 2 = 0 := hw0; linarith)

theorem convA (y : ℝ) (hy1 : nd m m < y) (hy2 : y ≤ nd m (m + 1)) :
    0 < R y - (1 / 12 - y ^ 2) := by
  obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun y => R y - (1 / 12 - y ^ 2))
    (fun y => R1 y + 2 * y) hy1
    (fun x _ => (phiA_d R R1 hR x).continuousAt.continuousWithinAt)
    (fun x _ => phiA_d R R1 hR x)
  obtain ⟨ζ, hζ, hζeq⟩ := exists_hasDerivAt_eq_slope (fun y => R1 y + 2 * y)
    (fun y => R2 y + 2) hη.1
    (fun x _ => (phiA'_d R1 R2 hR1 x).continuousAt.continuousWithinAt)
    (fun x _ => phiA'_d R1 R2 hR1 x)
  have hψ := mid_pos m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount ζ
    ⟨hζ.1, by linarith [hζ.2, hη.2]⟩
  rw [hA0 m le_rfl] at hηeq
  rw [hA1 m le_rfl] at hζeq
  have hp1 : 0 < η - nd m m := sub_pos.2 hη.1
  have hp2 : 0 < y - nd m m := sub_pos.2 hy1
  rw [eq_div_iff hp1.ne'] at hζeq
  rw [eq_div_iff hp2.ne'] at hηeq
  have h3 : 0 < R1 η + 2 * η := by nlinarith
  nlinarith

theorem convB (y : ℝ) (hy1 : nd m m ≤ y) (hy2 : y < nd m (m + 1)) :
    0 < R y - (-y ^ 2 + 2 * y - 11 / 12) := by
  obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun y => R y - (-y ^ 2 + 2 * y - 11 / 12))
    (fun y => R1 y + 2 * y - 2) hy2
    (fun x _ => (phiB_d R R1 hR x).continuousAt.continuousWithinAt)
    (fun x _ => phiB_d R R1 hR x)
  obtain ⟨ζ, hζ, hζeq⟩ := exists_hasDerivAt_eq_slope (fun y => R1 y + 2 * y - 2)
    (fun y => R2 y + 2) hη.2
    (fun x _ => (phiB'_d R1 R2 hR1 x).continuousAt.continuousWithinAt)
    (fun x _ => phiB'_d R1 R2 hR1 x)
  have hψ := mid_pos m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount ζ
    ⟨by linarith [hζ.1, hη.1], hζ.2⟩
  rw [hB0 (m + 1) le_rfl (by omega)] at hηeq
  rw [hB1 (m + 1) le_rfl (by omega)] at hζeq
  have hp1 : 0 < nd m (m + 1) - η := sub_pos.2 hη.2
  have hp2 : 0 < nd m (m + 1) - y := sub_pos.2 hy2
  rw [eq_div_iff hp1.ne'] at hζeq
  rw [eq_div_iff hp2.ne'] at hηeq
  have h3 : R1 η + 2 * η - 2 < 0 := by nlinarith
  nlinarith

theorem core : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ R x := by
  have hM := den_pos m
  have hφd : ∀ x : ℝ, x ≠ 1 / 2 → HasDerivAt (fun x => R x - g x)
      (R1 x - ((if x < 1 / 2 then (-1 : ℝ) else 1) - (2 * x - 1))) x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · have h1 : (fun y => R y - g y) =ᶠ[nhds x] (fun y => R y - (1 / 12 - y ^ 2)) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        rw [g_left y (le_of_lt hy)]
      rw [if_pos hx]
      exact ((phiA_d R R1 hR x).congr_of_eventuallyEq h1).congr_deriv (by ring)
    · have h1 : (fun y => R y - g y) =ᶠ[nhds x]
          (fun y => R y - (-y ^ 2 + 2 * y - 11 / 12)) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        rw [g_right y (le_of_lt hy)]
      rw [if_neg (not_lt.2 hx.le)]
      exact ((phiB_d R R1 hR x).congr_of_eventuallyEq h1).congr_deriv (by ring)
  have hnode_ne : ∀ j : ℕ, nd m j ≠ 1 / 2 := by
    intro j h
    unfold nd at h
    rw [div_eq_iff hM.ne'] at h
    have h2 : (2 * j : ℝ) = 2 * m + 1 := by linarith
    have h3 : 2 * j = 2 * m + 1 := by exact_mod_cast h2
    omega
  have hRc : Continuous R := continuous_iff_continuousAt.2 (fun x => (hR x).continuousAt)
  have hsl := sign_lemma m (fun x => R x - g x)
    (fun x => R1 x - ((if x < 1 / 2 then (-1 : ℝ) else 1) - (2 * x - 1)))
    (fun j => R2 (nd m j) + 2) ((hRc.sub g_cont).continuousOn)
    (by
      intro y hy hyn
      show R y - g y ≠ 0
      set k := ⌊y * (2 * m + 1)⌋₊ with hk
      have hk1 : (k : ℝ) ≤ y * (2 * m + 1) := Nat.floor_le (mul_nonneg hy.1.le hM.le)
      have hk2 : y * (2 * m + 1) < k + 1 := Nat.lt_floor_add_one _
      have hlo : nd m k < y := by
        refine lt_of_le_of_ne ?_ (fun h => hyn k h.symm)
        unfold nd
        rw [div_le_iff₀ hM]
        exact hk1
      have hhi : y < nd m (k + 1) := by
        unfold nd
        rw [lt_div_iff₀ hM]
        push_cast
        exact hk2
      have hk2m : k ≤ 2 * m := by
        have h1 : (k : ℝ) < 2 * m + 1 := by
          calc (k : ℝ) ≤ y * (2 * m + 1) := hk1
            _ < 1 * (2 * m + 1) := mul_lt_mul_of_pos_right hy.2 hM
            _ = 2 * m + 1 := one_mul _
        have h2 : k < 2 * m + 1 := by exact_mod_cast h1
        omega
      rcases lt_trichotomy k m with h | h | h
      · have h1 : nd m (k + 1) ≤ nd m m := (nd_le_iff m _ _).2 (by omega)
        have h2 := nd_lt_half m m le_rfl
        rw [g_left y (by linarith)]
        exact sub_ne_zero.2 (noA m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount k h y ⟨hlo, hhi⟩)
      · rw [h] at hlo hhi
        by_cases hy2 : y ≤ 1 / 2
        · rw [g_left y hy2]
          exact (convA m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount y hlo hhi.le).ne'
        · rw [g_right y (by linarith)]
          exact (convB m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount y hlo.le hhi).ne'
      · have h1 : nd m (m + 1) ≤ nd m k := (nd_le_iff m _ _).2 (by omega)
        have h2 := nd_gt_half m (m + 1) le_rfl
        rw [g_right y (by linarith)]
        exact sub_ne_zero.2
          (noB m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount k h hk2m y ⟨hlo, hhi⟩))
    (by
      intro j hj1 hj2
      show R (nd m j) - g (nd m j) = 0
      by_cases hjm : j ≤ m
      · rw [g_left _ (nd_lt_half m j hjm).le, hA0 j hjm]
        ring
      · rw [g_right _ (nd_gt_half m j (by omega)).le, hB0 j (by omega) (by omega)]
        ring)
    (fun j _ _ => (eventually_ne_nhds (hnode_ne j)).mono (fun x hx => hφd x hx))
    (by
      intro j hj1 hj2
      show R1 (nd m j) - ((if nd m j < 1 / 2 then (-1 : ℝ) else 1) - (2 * nd m j - 1)) = 0
      by_cases hjm : j ≤ m
      · rw [if_pos (nd_lt_half m j hjm), hA1 j hjm]
        ring
      · rw [if_neg (not_lt.2 (nd_gt_half m j (by omega)).le), hB1 j (by omega) (by omega)]
        ring)
    (by
      intro j _ hj2
      refine ⟨?_, ?_⟩
      · show HasDerivAt (fun x => R1 x - ((if x < 1 / 2 then (-1 : ℝ) else 1) - (2 * x - 1)))
          (R2 (nd m j) + 2) (nd m j)
        by_cases hjm : j ≤ m
        · have hlt := nd_lt_half m j hjm
          have h1 : (fun x => R1 x - ((if x < 1 / 2 then (-1 : ℝ) else 1) - (2 * x - 1)))
              =ᶠ[nhds (nd m j)] (fun y => R1 y + 2 * y) := by
            filter_upwards [Iio_mem_nhds hlt] with y hy
            rw [if_pos (show y < 1 / 2 from hy)]
            ring
          exact (phiA'_d R1 R2 hR1 _).congr_of_eventuallyEq h1
        · have hgt := nd_gt_half m j (by omega)
          have h1 : (fun x => R1 x - ((if x < 1 / 2 then (-1 : ℝ) else 1) - (2 * x - 1)))
              =ᶠ[nhds (nd m j)] (fun y => R1 y + 2 * y - 2) := by
            filter_upwards [Ioi_mem_nhds hgt] with y hy
            rw [if_neg (not_lt.2 (show 1 / 2 < y from hy).le)]
            ring
          exact (phiB'_d R1 R2 hR1 _).congr_of_eventuallyEq h1
      · intro h
        exact node_ne m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount j hj2 (by linarith))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
      show 0 < R (1 / 2) - g (1 / 2)
      rw [g_left _ le_rfl]
      exact convA m R R1 R2 hR hR1 hR2 hA0 hA1 hB0 hB1 hcount (1 / 2)
        (nd_lt_half m m le_rfl) (nd_gt_half m (m + 1) le_rfl).le⟩
  intro x hx
  have := hsl x hx
  linarith

end core

end etwo

/-- L19: the Hermite interpolant of `G2 = f - 1/4 - B_2` (slope 0 at 0) majorizes `G2`. -/
theorem E2_nonneg (m : ℕ) (a : ℤ → ℂ) (hreal : ∀ x : ℝ, (trigPoly (2 * m) a x).im = 0)
    (hv : ∀ j : ℕ, j ≤ 2 * m →
      trigPoly (2 * m) a (j / (2 * m + 1)) = ((G2 (j / (2 * m + 1)) : ℝ) : ℂ))
    (hd : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m →
      HasDerivAt (trigPoly (2 * m) a)
        ((((if 2 * j < 2 * m + 1 then (-1 : ℝ) else 1) - (2 * (j / (2 * m + 1)) - 1) : ℝ)) : ℂ)
        (j / (2 * m + 1)))
    (hd0 : HasDerivAt (trigPoly (2 * m) a) 0 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, G2 x ≤ (trigPoly (2 * m) a x).re := by
  classical
  have hM := etwo.den_pos m
  have hval : ∀ j, j ≤ 2 * m → (trigPoly (2 * m) a (etwo.nd m j)).re = etwo.g (etwo.nd m j) := by
    intro j hj
    have h : trigPoly (2 * m) a (etwo.nd m j) = ((G2 (etwo.nd m j) : ℝ) : ℂ) := hv j hj
    rw [h, Complex.ofReal_re]
    unfold G2
    rw [f_eq _ ⟨etwo.nd_nonneg m j, (etwo.nd_lt_one m j hj).le⟩]
    rfl
  have hslope : ∀ j, 1 ≤ j → j ≤ 2 * m → (trigPoly (2 * m) (dco a) (etwo.nd m j)).re =
      (if 2 * j < 2 * m + 1 then (-1 : ℝ) else 1) - (2 * etwo.nd m j - 1) := by
    intro j hj1 hj2
    have h := (hd j hj1 hj2).unique (trigPoly_hasDerivAt (2 * m) a _)
    have h' : trigPoly (2 * m) (dco a) (etwo.nd m j) =
        (((if 2 * j < 2 * m + 1 then (-1 : ℝ) else 1) - (2 * etwo.nd m j - 1) : ℝ) : ℂ) :=
      h.symm
    rw [h', Complex.ofReal_re]
  have h0 : (trigPoly (2 * m) (dco a) 0).re = 0 := by
    have h := hd0.unique (trigPoly_hasDerivAt (2 * m) a 0)
    rw [← h, Complex.zero_re]
  have hper : ∀ b : ℤ → ℂ, trigPoly (2 * m) b 1 = trigPoly (2 * m) b 0 := by
    intro b
    have h := trigPoly_add_int (2 * m) b 0 1
    simpa using h
  have hR0 : (trigPoly (2 * m) a 0).re = 1 / 12 := by
    have h := hval 0 (Nat.zero_le _)
    rw [etwo.nd_zero, etwo.g_left 0 (by norm_num)] at h
    rw [h]
    norm_num
  have hR2c : Continuous (fun x => (trigPoly (2 * m) (dco (dco a)) x).re) :=
    continuous_iff_continuousAt.2 (fun x => (etwo.re_d (2 * m) (dco (dco a)) x).continuousAt)
  have hcore := etwo.core m (fun x => (trigPoly (2 * m) a x).re)
    (fun x => (trigPoly (2 * m) (dco a) x).re) (fun x => (trigPoly (2 * m) (dco (dco a)) x).re)
    (etwo.re_d (2 * m) a) (etwo.re_d (2 * m) (dco a)) hR2c
    (by
      intro k hk
      show (trigPoly (2 * m) a (etwo.nd m k)).re = _
      rw [hval k (by omega), etwo.g_left _ (etwo.nd_lt_half m k hk).le])
    (by
      intro k hk
      show (trigPoly (2 * m) (dco a) (etwo.nd m k)).re = _
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h
        rw [etwo.nd_zero, h0]
        ring
      · rw [hslope k h (by omega), if_pos (by omega)]
        ring)
    (by
      intro k hk1 hk2
      show (trigPoly (2 * m) a (etwo.nd m k)).re = _
      rcases Nat.lt_or_ge k (2 * m + 1) with h | h
      · rw [hval k (by omega), etwo.g_right _ (etwo.nd_gt_half m k hk1).le]
      · have hk : k = 2 * m + 1 := by omega
        subst hk
        rw [etwo.nd_top, hper, hR0]
        norm_num)
    (by
      intro k hk1 hk2
      show (trigPoly (2 * m) (dco a) (etwo.nd m k)).re = _
      rcases Nat.lt_or_ge k (2 * m + 1) with h | h
      · rw [hslope k (by omega) (by omega), if_neg (by omega)]
        ring
      · have hk : k = 2 * m + 1 := by omega
        subst hk
        rw [etwo.nd_top, hper, h0]
        norm_num)
    (by
      intro S hS
      have := zero_count (2 * m) a hreal (-2) (by norm_num) S (fun x hx => (hS x hx).1)
        (fun x hx => (hS x hx).2)
      omega)
  intro x hx
  have h1 := hcore x hx
  have h2 : G2 x = etwo.g x := by
    unfold G2
    rw [f_eq x hx]
    rfl
  rw [h2]
  exact h1

namespace exist

theorem trigPoly_const (N : ℕ) (c : ℂ) (x : ℝ) :
    trigPoly N (fun n => if n = 0 then c else 0) x = c := by
  unfold trigPoly
  simp [e]

theorem sum_Icc_id (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, ((j : ℕ) : ℝ) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem sum_sign (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * m), (if 2 * j < 2 * m + 1 then (-1 : ℝ) else 1) = 0 := by
  rw [Finset.sum_ite]
  have h1 : Finset.filter (fun j => 2 * j < 2 * m + 1) (Finset.Icc 1 (2 * m)) =
      Finset.Icc 1 m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have h2 : Finset.filter (fun j => ¬ 2 * j < 2 * m + 1) (Finset.Icc 1 (2 * m)) =
      Finset.Icc (m + 1) (2 * m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [h1, h2]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have : 2 * m + 1 - (m + 1) = m := by omega
  rw [this]
  simp

theorem sum_lin (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * m), (2 * ((j : ℝ) / (2 * m + 1)) - 1) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h : ∑ j ∈ Finset.Icc 1 (2 * m), (2 * ((j : ℝ) / (2 * m + 1))) =
      (∑ j ∈ Finset.Icc 1 (2 * m), ((j : ℕ) : ℝ) * 2) / (2 * m + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [h, sum_Icc_id]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end exist

/-- L20: existence of an optimal majorant (conjunct 1). -/
theorem existence (m : ℕ) :
    ∃ a : ℤ → ℂ, IsMajorant (2 * m) a ∧
      integralOver (2 * m) a = ((minValue (2 * m + 1) : ℝ) : ℂ) := by
  obtain ⟨a, ha_re, ha_v, ha_d⟩ := hermite_exists m (fun j => f ((j : ℝ) / (2 * m + 1)))
    (fun j => if 2 * j < 2 * m + 1 then (-1 : ℝ) else 1)
  obtain ⟨b, hb_re, hb_v, hb_d⟩ := hermite_exists m (fun j => Bq ((j : ℝ) / (2 * m + 1)))
    (fun j => 2 * ((j : ℝ) / (2 * m + 1)) - 1)
  have ha0 : HasDerivAt (trigPoly (2 * m) a) 0 0 :=
    deriv_at_zero m a (fun j => if 2 * j < 2 * m + 1 then (-1 : ℝ) else 1) ha_d
      (exist.sum_sign m)
  have hb0 : HasDerivAt (trigPoly (2 * m) b) 0 0 :=
    deriv_at_zero m b (fun j => 2 * ((j : ℝ) / (2 * m + 1)) - 1) hb_d (exist.sum_lin m)
  have E1 := E1_nonneg m b hb_re hb_v hb_d hb0
  set c : ℤ → ℂ := fun n => a n - b n - (if n = 0 then (((1 / 4 : ℝ)) : ℂ) else 0) with hcdef
  have hc : ∀ x, trigPoly (2 * m) c x =
      trigPoly (2 * m) a x - trigPoly (2 * m) b x - (((1 / 4 : ℝ)) : ℂ) := by
    intro x
    rw [← exist.trigPoly_const (2 * m) (((1 / 4 : ℝ)) : ℂ) x, ← trigPoly_sub, ← trigPoly_sub]
  have hcfun : trigPoly (2 * m) c =
      fun x => trigPoly (2 * m) a x - trigPoly (2 * m) b x - (((1 / 4 : ℝ)) : ℂ) := funext hc
  have E2 := E2_nonneg m c
    (fun x => by
      rw [hc, Complex.sub_im, Complex.sub_im, ha_re x, hb_re x, Complex.ofReal_im]
      ring)
    (fun j hj => by
      rw [hc, ha_v j hj, hb_v j hj, G2]
      push_cast
      ring)
    (fun j hj1 hj2 => by
      rw [hcfun]
      have h := ((ha_d j hj1 hj2).sub (hb_d j hj1 hj2)).sub_const (((1 / 4 : ℝ)) : ℂ)
      exact h.congr_deriv (by push_cast; ring))
    (by
      rw [hcfun]
      have h := (ha0.sub hb0).sub_const (((1 / 4 : ℝ)) : ℂ)
      simpa using h)
  refine ⟨a, fun x hx => ⟨ha_re x, ?_⟩, ?_⟩
  · have h1 := E1 x hx
    have h2 := E2 x hx
    rw [hc, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, G2] at h2
    linarith
  · rw [integral_eq]
    have hq := quad (2 * m) (2 * m + 1) (by omega) a 0
    have hsum : ∑ j ∈ Finset.range (2 * m + 1),
        trigPoly (2 * m) a (0 + (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) =
        ((∑ j ∈ Finset.range (2 * m + 1), f ((j : ℝ) / (2 * m + 1)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j ≤ 2 * m := by
        have := Finset.mem_range.mp hj
        omega
      have hx : (0 : ℝ) + (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) = (j : ℝ) / (2 * m + 1) := by
        push_cast
        ring
      rw [hx]
      exact ha_v j hj'
    rw [hsum, sum_f_nodes] at hq
    have hM : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (2 * m))
    have hM' : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * m)
    apply mul_left_cancel₀ hM
    rw [← hq]
    unfold minValue
    push_cast
    field_simp

end L417353

open L417353

theorem OMA.solution : type_of% @OMA.S_mo_417353.main := by
  intro m
  refine ⟨existence m, fun a ha => lower_bound m a ha,
    fun a ha heq => ⟨node_values m a ha heq, fun j hj1 hj2 =>
      node_deriv m a ha j hj1 hj2 (node_values m a ha heq j hj2)⟩, ?_⟩
  intro a b ha hb hea heb α
  have hra := real_everywhere (2 * m) a (fun x hx => (ha x hx).1)
  have hrb := real_everywhere (2 * m) b (fun x hx => (hb x hx).1)
  have hfun : trigPoly (2 * m) (fun n => a n - b n) =
      fun x => trigPoly (2 * m) a x - trigPoly (2 * m) b x :=
    funext (fun x => trigPoly_sub (2 * m) a b x)
  have hz := hermite_unique m (fun n => a n - b n)
    (fun x => by rw [trigPoly_sub, Complex.sub_im, hra x, hrb x, sub_zero])
    (fun j hj => by
      rw [trigPoly_sub, node_values m a ha hea j hj, node_values m b hb heb j hj, sub_self])
    (fun j hj1 hj2 => by
      rw [hfun]
      have h := (node_deriv m a ha j hj1 hj2 (node_values m a ha hea j hj2)).sub
        (node_deriv m b hb j hj1 hj2 (node_values m b hb heb j hj2))
      rwa [sub_self] at h)
  have h0 : trigPoly (2 * m) (fun n => a n - b n) α = 0 := by
    unfold trigPoly
    refine Finset.sum_eq_zero (fun n hn => ?_)
    have hn' := hz n (by exact_mod_cast hn)
    show (a n - b n) * _ = 0
    rw [hn', zero_mul]
  rw [trigPoly_sub] at h0
  exact sub_eq_zero.mp h0
