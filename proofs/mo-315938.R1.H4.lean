import OMAReductions.R_mo_315938_R1

-- Step mo-315938.R1.H4: hypothesis H4 of reduction mo-315938.R1
-- Credit: @ordinarybob

/-!
# Separate smoothness with uniform pure-derivative bounds implies joint smoothness

We prove `OMA.R_mo_315938_R1.H4` by elementary real analysis without Fourier analysis or
distributions:
1. Recursive Richardson extrapolation `richardson k h f t` gives order-`N` approximation to
   `deriv f t` using only shifts inside `[t, t + h]`, with spatial derivatives bounded by `D / h`.
2. Multilinear directional forward differences `dirDiff m v s g x` satisfy an elementary mean
   value theorem `dirDiff m v s g x = s ^ m * iteratedFDeriv ℝ m g ξ v`, yielding the
   interpolation bound `‖iteratedFDeriv ℝ m g x‖ ≤ (2 / s) ^ m * M₀ + m * s * M₁` on any normed
   space `E`.
3. Applying (2) with `s = h_r ^ 2` to dyadic Richardson differences `g (r + 1) - g r` at order
   `N = 2 * m + 1` gives geometric decay `O(2 ^ (-r))` for all `iteratedFDeriv ℝ k` (`k ≤ m`),
   so `hasFDerivAt_of_tendstoLocallyUniformlyOn` passes uniform convergence through every order.
4. This single Banach-space black box shows that on shrunk open balls `U' ×ˢ V'`, the partial
   derivatives `∂_t w`, `∂_{x₀} w`, `∂_{x₁} w` inherit the exact same separate-smoothness
   hypotheses, and `uncurry w` has `HasFDerivAt` expressed as a linear combination of those three
   partials. Induction on `n` via `contDiffAt_succ_iff_hasFDerivAt` concludes `ContDiffOn ℝ ∞`.
-/

namespace OMA.P_mo_315938_R1_H4

open OMA.S_mo_315938 Set Filter
open scoped ContDiff Topology

/-! ### Part 1: Richardson extrapolation on 1D intervals -/

/-- Recursive Richardson extrapolation approximating `deriv f t` using only shifts in `[t, t + h]`. -/
noncomputable def richardson : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, h, f, t => (f (t + h) - f t) / h
  | k + 1, h, f, t =>
      ((2 : ℝ) ^ (k + 1) * richardson k (h / 2) f t - richardson k h f t) /
        ((2 : ℝ) ^ (k + 1) - 1)

lemma infty_add_nat_le (i : ℕ) : (∞ : WithTop ℕ∞) + (i : WithTop ℕ∞) ≤ ∞ := by
  change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((i : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  rw [← WithTop.coe_add, top_add]

lemma infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  rw [← WithTop.coe_add, top_add]

lemma nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ := by
  change ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

lemma iteratedDerivWithin_Icc_eq {U : Set ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hU : IsOpen U) (hab : a < b) (hsub : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) (y : ℝ) (hy : y ∈ Icc a b) :
    iteratedDerivWithin k f (Icc a b) y = iteratedDeriv k f y :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    ((hf.contDiffAt (hU.mem_nhds (hsub hy))).of_le (nat_le_infty k)) hy

lemma richardson_zero_taylor {N : ℕ} (hN : 1 ≤ N) {U : Set ℝ} {f : ℝ → ℝ} {t h M : ℝ}
    (hU : IsOpen U) (hh : 0 < h) (hsub : Icc t (t + h) ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hM : ∀ y ∈ Icc t (t + h), ‖iteratedDeriv (N + 1) f y‖ ≤ M) :
    |richardson 0 h f t - deriv f t -
        ∑ j ∈ Finset.Ico 1 N,
          ((j + 1).factorial : ℝ)⁻¹ * h ^ j * iteratedDeriv (j + 1) f t| ≤
      (N.factorial : ℝ)⁻¹ * h ^ N * M := by
  have hab : t < t + h := by linarith
  have hmem : t + h ∈ Icc t (t + h) := ⟨by linarith, le_rfl⟩
  have htmem : t ∈ Icc t (t + h) := ⟨le_rfl, by linarith⟩
  have hcf : ContDiffOn ℝ (↑N + 1) f (Icc t (t + h)) :=
    (hf.mono hsub).of_le (by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact nat_le_infty (N + 1))
  have hM' : ∀ y ∈ Icc t (t + h), ‖iteratedDerivWithin (N + 1) f (Icc t (t + h)) y‖ ≤ M := by
    intro y hy
    rw [iteratedDerivWithin_Icc_eq hU hab hsub hf (N + 1) y hy]
    exact hM y hy
  have htay := taylor_mean_remainder_bound (f := f) (a := t) (b := t + h) (x := t + h) (n := N)
    hab.le hcf hmem hM'
  rw [Real.norm_eq_abs, add_sub_cancel_left] at htay
  have heval : taylorWithinEval f N (Icc t (t + h)) t (t + h) =
      f t + h * deriv f t +
        ∑ j ∈ Finset.Ico 1 N,
          ((j + 1).factorial : ℝ)⁻¹ * h ^ (j + 1) * iteratedDeriv (j + 1) f t := by
    rw [taylor_within_apply]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        ((k.factorial : ℝ)⁻¹ * (t + h - t) ^ k) •
          iteratedDerivWithin k f (Icc t (t + h)) t =
        (k.factorial : ℝ)⁻¹ * h ^ k * iteratedDeriv k f t := by
      intro k _
      rw [add_sub_cancel_left, smul_eq_mul, iteratedDerivWithin_Icc_eq hU hab hsub hf k t htmem]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
      iteratedDeriv_zero]
    have hsplit : ∑ k ∈ Finset.range N,
        ((k + 1).factorial : ℝ)⁻¹ * h ^ (k + 1) * iteratedDeriv (k + 1) f t =
        h * deriv f t +
          ∑ j ∈ Finset.Ico 1 N,
            ((j + 1).factorial : ℝ)⁻¹ * h ^ (j + 1) * iteratedDeriv (j + 1) f t := by
      cases N with
      | zero => omega
      | succ m =>
        rw [Finset.sum_range_succ']
        simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_mul,
          iteratedDeriv_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Ico]
          omega
        · intro a _ b _ hab'; omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
    rw [hsplit]
    ring
  rw [heval] at htay
  have hdiv :
      |richardson 0 h f t - deriv f t -
        ∑ j ∈ Finset.Ico 1 N,
          ((j + 1).factorial : ℝ)⁻¹ * h ^ j * iteratedDeriv (j + 1) f t| =
      |f (t + h) - (f t + h * deriv f t +
        ∑ j ∈ Finset.Ico 1 N,
          ((j + 1).factorial : ℝ)⁻¹ * h ^ (j + 1) * iteratedDeriv (j + 1) f t)| / h := by
    have hne : h ≠ 0 := hh.ne'
    have hsum :
        h * ∑ j ∈ Finset.Ico 1 N,
          ((j + 1).factorial : ℝ)⁻¹ * h ^ j * iteratedDeriv (j + 1) f t =
        ∑ j ∈ Finset.Ico 1 N,
          ((j + 1).factorial : ℝ)⁻¹ * h ^ (j + 1) * iteratedDeriv (j + 1) f t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      ring
    have hquot :
        richardson 0 h f t - deriv f t -
          ∑ j ∈ Finset.Ico 1 N,
            ((j + 1).factorial : ℝ)⁻¹ * h ^ j * iteratedDeriv (j + 1) f t =
        (f (t + h) - (f t + h * deriv f t +
          ∑ j ∈ Finset.Ico 1 N,
            ((j + 1).factorial : ℝ)⁻¹ * h ^ (j + 1) * iteratedDeriv (j + 1) f t)) / h := by
      simp only [richardson]
      rw [← hsum]
      field_simp [hne]
      ring
    rw [hquot, abs_div, abs_of_pos hh]
  rw [hdiv]
  have hle : M * h ^ (N + 1) / (N.factorial : ℝ) / h = (N.factorial : ℝ)⁻¹ * h ^ N * M := by
    have hne : h ≠ 0 := hh.ne'
    rw [pow_succ]
    field_simp [hne]
  calc
    |f (t + h) - (f t + h * deriv f t +
        ∑ j ∈ Finset.Ico 1 N,
          ((j + 1).factorial : ℝ)⁻¹ * h ^ (j + 1) * iteratedDeriv (j + 1) f t)| / h
        ≤ (M * h ^ (N + 1) / (N.factorial : ℝ)) / h :=
          div_le_div_of_nonneg_right htay hh.le
    _ = (N.factorial : ℝ)⁻¹ * h ^ N * M := hle

lemma richardson_taylor_step (N : ℕ) (hN : 1 ≤ N) :
    ∀ k : ℕ, k < N →
      ∃ (c : ℕ → ℝ) (A : ℝ), 0 ≤ A ∧
        ∀ {U : Set ℝ} {f : ℝ → ℝ} {t h M : ℝ},
          IsOpen U → 0 < h → 0 ≤ M → Icc t (t + h) ⊆ U →
          ContDiffOn ℝ ∞ f U →
          (∀ y ∈ Icc t (t + h), ‖iteratedDeriv (N + 1) f y‖ ≤ M) →
          |richardson k h f t - deriv f t -
              ∑ j ∈ Finset.Ico (k + 1) N, c j * h ^ j * iteratedDeriv (j + 1) f t| ≤
            A * h ^ N * M
  | 0, _ => by
    refine ⟨fun j => ((j + 1).factorial : ℝ)⁻¹, (N.factorial : ℝ)⁻¹, by positivity, ?_⟩
    intro U f t h M hU hh _ hsub hf hM
    exact richardson_zero_taylor hN hU hh hsub hf hM
  | k + 1, hk => by
    obtain ⟨c, A, hA, ih⟩ := richardson_taylor_step N hN k (by omega)
    set d : ℝ := (2 : ℝ) ^ (k + 1) - 1
    have hd_pos : 0 < d := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ (Nat.zero_le k))
      linarith
    set c' : ℕ → ℝ := fun j => c j * ((2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ j - 1) / d
    set A' : ℝ := A * ((2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ N + 1) / d
    have hA' : 0 ≤ A' := by positivity
    refine ⟨c', A', hA', ?_⟩
    intro U f t h M hU hh hM0 hsub hf hM
    have hh2 : 0 < h / 2 := half_pos hh
    have hsub2 : Icc t (t + h / 2) ⊆ Icc t (t + h) :=
      Icc_subset_Icc_right (by linarith)
    have e1 := ih hU hh hM0 hsub hf hM
    have e2 := ih hU hh2 hM0 (hsub2.trans hsub) hf (fun y hy => hM y (hsub2 hy))
    set err1 : ℝ := richardson k h f t - deriv f t -
      ∑ j ∈ Finset.Ico (k + 1) N, c j * h ^ j * iteratedDeriv (j + 1) f t
    set err2 : ℝ := richardson k (h / 2) f t - deriv f t -
      ∑ j ∈ Finset.Ico (k + 1) N, c j * (h / 2) ^ j * iteratedDeriv (j + 1) f t
    have hid :
        richardson (k + 1) h f t - deriv f t -
          ∑ j ∈ Finset.Ico (k + 2) N, c' j * h ^ j * iteratedDeriv (j + 1) f t =
        ((2 : ℝ) ^ (k + 1) * err2 - err1) / d := by
      have hsum_split :
          ∑ j ∈ Finset.Ico (k + 1) N,
            ((2 : ℝ) ^ (k + 1) * (c j * (h / 2) ^ j * iteratedDeriv (j + 1) f t) -
              c j * h ^ j * iteratedDeriv (j + 1) f t) / d =
          ∑ j ∈ Finset.Ico (k + 2) N, c' j * h ^ j * iteratedDeriv (j + 1) f t := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hk]
        have hzero :
            ((2 : ℝ) ^ (k + 1) * (c (k + 1) * (h / 2) ^ (k + 1) * iteratedDeriv (k + 2) f t) -
              c (k + 1) * h ^ (k + 1) * iteratedDeriv (k + 2) f t) / d = 0 := by
          rw [div_pow]
          have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
          field_simp [h2ne, hd_pos.ne']
          ring
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [c']
        rw [div_pow]
        have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [h2ne, hd_pos.ne']
      simp only [richardson, err1, err2]
      rw [← hsum_split, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdne : d ≠ 0 := hd_pos.ne'
      dsimp only [d] at hdne ⊢
      field_simp [hdne]
      ring
    rw [hid, abs_div, abs_of_pos hd_pos]
    have htri : |(2 : ℝ) ^ (k + 1) * err2 - err1| ≤
        (2 : ℝ) ^ (k + 1) * |err2| + |err1| := by
      calc
        |(2 : ℝ) ^ (k + 1) * err2 - err1|
            ≤ |(2 : ℝ) ^ (k + 1) * err2| + |err1| := abs_sub _ _
        _ = (2 : ℝ) ^ (k + 1) * |err2| + |err1| := by
              rw [abs_mul, abs_of_pos (by positivity)]
    have hnum : (2 : ℝ) ^ (k + 1) * |err2| + |err1| ≤
        (2 : ℝ) ^ (k + 1) * (A * (h / 2) ^ N * M) + A * h ^ N * M :=
      add_le_add (mul_le_mul_of_nonneg_left e2 (by positivity)) e1
    calc
      |(2 : ℝ) ^ (k + 1) * err2 - err1| / d
          ≤ ((2 : ℝ) ^ (k + 1) * (A * (h / 2) ^ N * M) + A * h ^ N * M) / d :=
            div_le_div_of_nonneg_right (htri.trans hnum) hd_pos.le
      _ = A' * h ^ N * M := by
            dsimp [A']
            rw [div_pow]
            have h2ne : (2 : ℝ) ^ N ≠ 0 := by positivity
            have hdne : d ≠ 0 := hd_pos.ne'
            field_simp [h2ne, hdne]

lemma richardson_approx (N : ℕ) (hN : 1 ≤ N) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {U : Set ℝ} {f : ℝ → ℝ} {t h M : ℝ},
        IsOpen U → 0 < h → 0 ≤ M → Icc t (t + h) ⊆ U →
        ContDiffOn ℝ ∞ f U →
        (∀ y ∈ Icc t (t + h), ‖iteratedDeriv (N + 1) f y‖ ≤ M) →
        |richardson (N - 1) h f t - deriv f t| ≤ A * h ^ N * M := by
  obtain ⟨c, A, hA, hstep⟩ := richardson_taylor_step N hN (N - 1) (by omega)
  refine ⟨A, hA, ?_⟩
  intro U f t h M hU hh hM0 hsub hf hM
  have h1 := hstep hU hh hM0 hsub hf hM
  have hemp : Finset.Ico (N - 1 + 1) N = ∅ := by
    rw [show N - 1 + 1 = N by omega, Finset.Ico_self]
  rw [hemp, Finset.sum_empty, sub_zero] at h1
  exact h1

/-- Spatial smoothness and `iteratedFDeriv` norm bound for `richardson k h`. -/
lemma richardson_spatial (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {U : Set ℝ} {V : Set E} {F : ℝ → E → ℝ} {t h : ℝ},
        IsOpen V → 0 < h → Icc t (t + h) ⊆ U →
        (∀ s ∈ U, ContDiffOn ℝ ∞ (F s) V) →
        ContDiffOn ℝ ∞ (fun x => richardson k h (fun s => F s x) t) V ∧
        ∀ (m : ℕ) (x : E) (M : ℝ), x ∈ V → 0 ≤ M →
          (∀ s ∈ Icc t (t + h), ‖iteratedFDeriv ℝ m (F s) x‖ ≤ M) →
          ‖iteratedFDeriv ℝ m (fun y => richardson k h (fun s => F s y) t) x‖ ≤ (D / h) * M := by
  induction k with
  | zero =>
    refine ⟨2, by norm_num, ?_⟩
    intro E _ _ U V F t h hV hh hsub hF
    have ht1 : t + h ∈ U := hsub ⟨by linarith, le_rfl⟩
    have ht0 : t ∈ U := hsub ⟨le_rfl, by linarith⟩
    have hfun : (fun x => richardson 0 h (fun s => F s x) t) =
        fun x => h⁻¹ • (F (t + h) x - F t x) := by
      ext x
      simp [richardson, div_eq_inv_mul]
    rw [hfun]
    have hcd : ContDiffOn ℝ ∞ (fun x => h⁻¹ • (F (t + h) x - F t x)) V :=
      ((hF (t + h) ht1).sub (hF t ht0)).const_smul h⁻¹
    refine ⟨hcd, ?_⟩
    intro m x M hx hM0 hM
    have hcd1 : ContDiffAt ℝ m (F (t + h)) x :=
      ((hF (t + h) ht1).contDiffAt (hV.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    have hcd0 : ContDiffAt ℝ m (F t) x :=
      ((hF t ht0).contDiffAt (hV.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    have heq : iteratedFDeriv ℝ m (fun y => h⁻¹ • (F (t + h) y - F t y)) x =
        h⁻¹ • (iteratedFDeriv ℝ m (F (t + h)) x - iteratedFDeriv ℝ m (F t) x) := by
      change iteratedFDeriv ℝ m (h⁻¹ • fun y => F (t + h) y - F t y) x = _
      rw [iteratedFDeriv_const_smul_apply (hcd1.sub hcd0)]
      change h⁻¹ • iteratedFDeriv ℝ m (F (t + h) - F t) x = _
      rw [iteratedFDeriv_sub_apply hcd1 hcd0]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    have hsub_le : ‖iteratedFDeriv ℝ m (F (t + h)) x - iteratedFDeriv ℝ m (F t) x‖ ≤ 2 * M := by
      calc
        ‖iteratedFDeriv ℝ m (F (t + h)) x - iteratedFDeriv ℝ m (F t) x‖
            ≤ ‖iteratedFDeriv ℝ m (F (t + h)) x‖ + ‖iteratedFDeriv ℝ m (F t) x‖ :=
              norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM (t + h) ⟨by linarith, le_rfl⟩) (hM t ⟨le_rfl, by linarith⟩)
        _ = 2 * M := by ring
    calc
      h⁻¹ * ‖iteratedFDeriv ℝ m (F (t + h)) x - iteratedFDeriv ℝ m (F t) x‖
          ≤ h⁻¹ * (2 * M) := mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr hh.le)
      _ = (2 / h) * M := by ring
  | succ k ih =>
    obtain ⟨D, hD, hstep⟩ := ih
    set d : ℝ := (2 : ℝ) ^ (k + 1) - 1
    have hd_pos : 0 < d := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ (Nat.zero_le k))
      linarith
    set D' : ℝ := ((2 : ℝ) ^ (k + 1) * (2 * D) + D) / d
    have hD' : 0 ≤ D' := by positivity
    refine ⟨D', hD', ?_⟩
    intro E _ _ U V F t h hV hh hsub hF
    have hh2 : 0 < h / 2 := half_pos hh
    have hsub2 : Icc t (t + h / 2) ⊆ Icc t (t + h) := Icc_subset_Icc_right (by linarith)
    obtain ⟨hcd1, hbd1⟩ := hstep hV hh hsub hF
    obtain ⟨hcd2, hbd2⟩ := hstep hV hh2 (hsub2.trans hsub) hF
    set g1 : E → ℝ := fun x => richardson k h (fun s => F s x) t
    set g2 : E → ℝ := fun x => richardson k (h / 2) (fun s => F s x) t
    have hfun : (fun x => richardson (k + 1) h (fun s => F s x) t) =
        fun x => d⁻¹ • ((2 : ℝ) ^ (k + 1) • g2 x - g1 x) := by
      ext x
      simp [richardson, g1, g2, d, div_eq_inv_mul]
    rw [hfun]
    have hcd : ContDiffOn ℝ ∞ (fun x => d⁻¹ • ((2 : ℝ) ^ (k + 1) • g2 x - g1 x)) V :=
      ((hcd2.const_smul ((2 : ℝ) ^ (k + 1))).sub hcd1).const_smul d⁻¹
    refine ⟨hcd, ?_⟩
    intro m x M hx hM0 hM
    have h1 : ContDiffAt ℝ m g1 x :=
      (hcd1.contDiffAt (hV.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffAt ℝ m g2 x :=
      (hcd2.contDiffAt (hV.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    have heq :
        iteratedFDeriv ℝ m (fun y => d⁻¹ • ((2 : ℝ) ^ (k + 1) • g2 y - g1 y)) x =
        d⁻¹ • ((2 : ℝ) ^ (k + 1) • iteratedFDeriv ℝ m g2 x - iteratedFDeriv ℝ m g1 x) := by
      change iteratedFDeriv ℝ m (d⁻¹ • fun y => (2 : ℝ) ^ (k + 1) • g2 y - g1 y) x = _
      rw [iteratedFDeriv_const_smul_apply ((h2.const_smul _).sub h1)]
      change d⁻¹ • iteratedFDeriv ℝ m ((fun y => (2 : ℝ) ^ (k + 1) • g2 y) - g1) x = _
      rw [iteratedFDeriv_sub_apply (h2.const_smul _) h1]
      change d⁻¹ • (iteratedFDeriv ℝ m ((2 : ℝ) ^ (k + 1) • g2) x - iteratedFDeriv ℝ m g1 x) = _
      rw [iteratedFDeriv_const_smul_apply h2]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos)]
    have b1 := hbd1 m x M hx hM0 hM
    have b2 := hbd2 m x M hx hM0 (fun s hs => hM s (hsub2 hs))
    have hsub_le :
        ‖(2 : ℝ) ^ (k + 1) • iteratedFDeriv ℝ m g2 x - iteratedFDeriv ℝ m g1 x‖ ≤
        (2 : ℝ) ^ (k + 1) * (D / (h / 2) * M) + (D / h) * M := by
      calc
        ‖(2 : ℝ) ^ (k + 1) • iteratedFDeriv ℝ m g2 x - iteratedFDeriv ℝ m g1 x‖
            ≤ ‖(2 : ℝ) ^ (k + 1) • iteratedFDeriv ℝ m g2 x‖ + ‖iteratedFDeriv ℝ m g1 x‖ :=
              norm_sub_le _ _
        _ = (2 : ℝ) ^ (k + 1) * ‖iteratedFDeriv ℝ m g2 x‖ + ‖iteratedFDeriv ℝ m g1 x‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        _ ≤ (2 : ℝ) ^ (k + 1) * (D / (h / 2) * M) + (D / h) * M :=
              add_le_add (mul_le_mul_of_nonneg_left b2 (by positivity)) b1
    calc
      d⁻¹ * ‖(2 : ℝ) ^ (k + 1) • iteratedFDeriv ℝ m g2 x - iteratedFDeriv ℝ m g1 x‖
          ≤ d⁻¹ * ((2 : ℝ) ^ (k + 1) * (D / (h / 2) * M) + (D / h) * M) :=
            mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr hd_pos.le)
      _ = (D' / h) * M := by
            dsimp [D']
            have hne : h ≠ 0 := hh.ne'
            have hdne : d ≠ 0 := hd_pos.ne'
            field_simp [hne, hdne]

/-! ### Part 2: Multilinear forward differences and `C^0 + C^{m+1} -> C^m` interpolation -/

/-- Iterated directional forward difference of `g : E → ℝ` along `v : Fin m → E` with step `s`. -/
def dirDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (m : ℕ) → (Fin m → E) → ℝ → (E → ℝ) → E → ℝ
  | 0, _, _, g, x => g x
  | m + 1, v, s, g, x =>
      dirDiff m (Fin.tail v) s g (x + s • v 0) - dirDiff m (Fin.tail v) s g x

lemma dirDiff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) (v : Fin m → E) (s : ℝ) (g₁ g₂ : E → ℝ) (x : E),
      dirDiff m v s (fun y => g₁ y - g₂ y) x = dirDiff m v s g₁ x - dirDiff m v s g₂ x
  | 0, _, _, _, _, _ => rfl
  | m + 1, v, s, g₁, g₂, x => by
    simp only [dirDiff, dirDiff_sub m]
    ring

lemma dirDiff_comp_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) (v : Fin m → E) (s : ℝ) (g : E → ℝ) (a x : E),
      dirDiff m v s (fun y => g (y + a)) x = dirDiff m v s g (x + a)
  | 0, _, _, _, _, _ => rfl
  | m + 1, v, s, g, a, x => by
    simp only [dirDiff, dirDiff_comp_add m]
    congr 1
    rw [add_right_comm]

lemma dirDiff_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) {v : Fin m → E} {s M₀ : ℝ} {g : E → ℝ} {x : E},
      0 ≤ s → (∀ i, ‖v i‖ ≤ 1) →
      (∀ y, ‖y - x‖ ≤ (m : ℝ) * s → ‖g y‖ ≤ M₀) →
      |dirDiff m v s g x| ≤ (2 : ℝ) ^ m * M₀
  | 0, _, _, _, _, x, _, _, hM => by
    simpa [dirDiff] using hM x (by simp)
  | m + 1, v, s, M₀, g, x, hs, hv, hM => by
    simp only [dirDiff]
    have h1 := dirDiff_bound m (v := Fin.tail v) (x := x + s • v 0) hs
      (fun i => hv i.succ) (fun y hy => by
        apply hM y
        calc
          ‖y - x‖ = ‖(y - (x + s • v 0)) + s • v 0‖ := by congr 1; abel
          _ ≤ ‖y - (x + s • v 0)‖ + ‖s • v 0‖ := norm_add_le _ _
          _ ≤ (m : ℝ) * s + s * 1 := by
                refine add_le_add hy ?_
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
                exact mul_le_mul_of_nonneg_left (hv 0) hs
          _ = ((m + 1 : ℕ) : ℝ) * s := by push_cast; ring)
    have h2 := dirDiff_bound m (v := Fin.tail v) (x := x) hs
      (fun i => hv i.succ) (fun y hy => by
        apply hM y
        calc
          ‖y - x‖ ≤ (m : ℝ) * s := hy
          _ ≤ ((m + 1 : ℕ) : ℝ) * s := by
                push_cast
                nlinarith)
    calc
      |dirDiff m (Fin.tail v) s g (x + s • v 0) - dirDiff m (Fin.tail v) s g x|
          ≤ |dirDiff m (Fin.tail v) s g (x + s • v 0)| + |dirDiff m (Fin.tail v) s g x| :=
            abs_sub _ _
      _ ≤ (2 : ℝ) ^ m * M₀ + (2 : ℝ) ^ m * M₀ := add_le_add h1 h2
      _ = (2 : ℝ) ^ (m + 1) * M₀ := by rw [pow_succ]; ring

lemma dirDiff_mvt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) {V : Set E} {v : Fin m → E} {s : ℝ} {g : E → ℝ} {x : E},
      IsOpen V → 0 < s → (∀ i, ‖v i‖ ≤ 1) →
      Metric.closedBall x ((m : ℝ) * s) ⊆ V →
      ContDiffOn ℝ ∞ g V →
      ∃ ξ : E, ‖ξ - x‖ ≤ (m : ℝ) * s ∧
        dirDiff m v s g x = s ^ m * iteratedFDeriv ℝ m g ξ v
  | 0, _, v, _, g, x, _, _, _, _, _ => by
    refine ⟨x, by simp, ?_⟩
    simp [dirDiff, iteratedFDeriv_zero_apply]
  | m + 1, V, v, s, g, x, hV, hs, hv, hsub, hg => by
    set h : E → ℝ := fun y => g (y + s • v 0) - g y
    set W : Set E := V ∩ {y : E | y + s • v 0 ∈ V}
    have hWopen : IsOpen W :=
      hV.inter (hV.preimage (continuous_id.add continuous_const))
    have hWsub : Metric.closedBall x ((m : ℝ) * s) ⊆ W := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      refine ⟨hsub ?_, hsub ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        calc
          ‖y - x‖ ≤ (m : ℝ) * s := hy
          _ ≤ ((m + 1 : ℕ) : ℝ) * s := by push_cast; nlinarith
      · rw [Metric.mem_closedBall, dist_eq_norm]
        calc
          ‖y + s • v 0 - x‖ = ‖(y - x) + s • v 0‖ := by congr 1; abel
          _ ≤ ‖y - x‖ + ‖s • v 0‖ := norm_add_le _ _
          _ ≤ (m : ℝ) * s + s * 1 := by
                refine add_le_add hy ?_
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
                exact mul_le_mul_of_nonneg_left (hv 0) hs.le
          _ = ((m + 1 : ℕ) : ℝ) * s := by push_cast; ring
    have hh_cd : ContDiffOn ℝ ∞ h W := by
      have h1 : ContDiffOn ℝ ∞ (fun y => g (y + s • v 0)) W :=
        hg.comp (contDiffOn_id.add contDiffOn_const) (fun y hy => hy.2)
      exact h1.sub (hg.mono Set.inter_subset_left)
    have hrew : dirDiff (m + 1) v s g x = dirDiff m (Fin.tail v) s h x := by
      simp only [h, dirDiff_sub, dirDiff_comp_add, dirDiff]
    obtain ⟨ξ, hξ_norm, hξ_eq⟩ :=
      dirDiff_mvt m hWopen hs (fun i => hv i.succ) hWsub hh_cd
    have hξW : ξ ∈ W := hWsub (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hξ_norm)
    have hcd1 : ContDiffAt ℝ m (fun y => g (y + s • v 0)) ξ :=
      ((hg.comp (contDiffOn_id.add contDiffOn_const) (fun y hy => hy.2)).contDiffAt
        (hWopen.mem_nhds hξW)).of_le (by exact_mod_cast le_top)
    have hcd0 : ContDiffAt ℝ m g ξ :=
      (hg.contDiffAt (hV.mem_nhds hξW.1)).of_le (by exact_mod_cast le_top)
    have hdiff_eval : iteratedFDeriv ℝ m h ξ (Fin.tail v) =
        iteratedFDeriv ℝ m g (ξ + s • v 0) (Fin.tail v) -
          iteratedFDeriv ℝ m g ξ (Fin.tail v) := by
      have heq : iteratedFDeriv ℝ m h ξ =
          iteratedFDeriv ℝ m (fun y => g (y + s • v 0)) ξ - iteratedFDeriv ℝ m g ξ :=
        iteratedFDeriv_sub_apply hcd1 hcd0
      rw [heq]
      change iteratedFDeriv ℝ m (fun y => g (y + s • v 0)) ξ (Fin.tail v) -
        iteratedFDeriv ℝ m g ξ (Fin.tail v) = _
      rw [iteratedFDeriv_comp_add_right]
    set φ : ℝ → ℝ := fun u => iteratedFDeriv ℝ m g (ξ + u • v 0) (Fin.tail v)
    have hseg : ∀ u ∈ Icc (0 : ℝ) s, ξ + u • v 0 ∈ V := by
      intro u hu
      apply hsub
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc
        ‖ξ + u • v 0 - x‖ = ‖(ξ - x) + u • v 0‖ := by congr 1; abel
        _ ≤ ‖ξ - x‖ + ‖u • v 0‖ := norm_add_le _ _
        _ ≤ (m : ℝ) * s + s * 1 := by
              refine add_le_add hξ_norm ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
              exact mul_le_mul hu.2 (hv 0) (norm_nonneg _) hs.le
        _ = ((m + 1 : ℕ) : ℝ) * s := by push_cast; ring
    have hφ_deriv : ∀ u ∈ Icc (0 : ℝ) s,
        HasDerivAt φ (iteratedFDeriv ℝ (m + 1) g (ξ + u • v 0) v) u := by
      intro u hu
      have hcd_m : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ m g) (ξ + u • v 0) :=
        (hg.contDiffAt (hV.mem_nhds (hseg u hu))).iteratedFDeriv_right (infty_add_nat_le m)
      have hf1 : HasFDerivAt (iteratedFDeriv ℝ m g)
          (fderiv ℝ (iteratedFDeriv ℝ m g) (ξ + u • v 0)) (ξ + u • v 0) :=
        (hcd_m.differentiableAt (by simp)).hasFDerivAt
      have hf2 : HasDerivAt (fun r : ℝ => ξ + r • v 0) (v 0) u := by
        simpa using (hasDerivAt_id u).smul_const (v 0) |>.const_add ξ
      have hf3 : HasDerivAt (fun r : ℝ => iteratedFDeriv ℝ m g (ξ + r • v 0))
          (fderiv ℝ (iteratedFDeriv ℝ m g) (ξ + u • v 0) (v 0)) u :=
        hf1.comp_hasDerivAt u hf2
      have heval_lin :
          HasDerivAt (fun r : ℝ => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℝ
            (Fin.tail v)) (iteratedFDeriv ℝ m g (ξ + r • v 0)))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℝ (Fin.tail v))
            (fderiv ℝ (iteratedFDeriv ℝ m g) (ξ + u • v 0) (v 0))) u :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℝ (Fin.tail v)).hasFDerivAt.comp_hasDerivAt u hf3
      simpa [φ, iteratedFDeriv_succ_apply_left] using heval_lin
    have hφ_cont : ContinuousOn φ (Icc 0 s) := fun u hu =>
      (hφ_deriv u hu).continuousAt.continuousWithinAt
    obtain ⟨u, hu, hu_eq⟩ := exists_hasDerivAt_eq_slope φ
      (fun r => iteratedFDeriv ℝ (m + 1) g (ξ + r • v 0) v) hs hφ_cont
      (fun r hr => hφ_deriv r (Ioo_subset_Icc_self hr))
    refine ⟨ξ + u • v 0, ?_, ?_⟩
    · calc
        ‖ξ + u • v 0 - x‖ = ‖(ξ - x) + u • v 0‖ := by congr 1; abel
        _ ≤ ‖ξ - x‖ + ‖u • v 0‖ := norm_add_le _ _
        _ ≤ (m : ℝ) * s + s * 1 := by
              refine add_le_add hξ_norm ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu.1]
              exact mul_le_mul hu.2.le (hv 0) (norm_nonneg _) hs.le
        _ = ((m + 1 : ℕ) : ℝ) * s := by push_cast; ring
    · have hsub_eq : φ s - φ 0 = s * iteratedFDeriv ℝ (m + 1) g (ξ + u • v 0) v := by
        rw [sub_zero] at hu_eq
        have hne : s ≠ 0 := hs.ne'
        rw [hu_eq]
        field_simp [hne]
      have hφ0 : φ 0 = iteratedFDeriv ℝ m g ξ (Fin.tail v) := by simp [φ]
      have hφs : φ s = iteratedFDeriv ℝ m g (ξ + s • v 0) (Fin.tail v) := rfl
      rw [hrew]
      have hξ_eq' : dirDiff m (Fin.tail v) s h x = s ^ m * iteratedFDeriv ℝ m h ξ (Fin.tail v) :=
        hξ_eq
      rw [hξ_eq', hdiff_eval, ← hφ0, ← hφs, hsub_eq, pow_succ]
      ring

lemma interp_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {g : E → ℝ} {x : E} {m : ℕ} {s M₀ M₁ : ℝ}
    (hV : IsOpen V) (hs : 0 < s) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hsub : Metric.closedBall x ((m : ℝ) * s) ⊆ V)
    (hg : ContDiffOn ℝ ∞ g V)
    (hb0 : ∀ y ∈ Metric.closedBall x ((m : ℝ) * s), ‖g y‖ ≤ M₀)
    (hb1 : ∀ y ∈ Metric.closedBall x ((m : ℝ) * s), ‖iteratedFDeriv ℝ (m + 1) g y‖ ≤ M₁) :
    ‖iteratedFDeriv ℝ m g x‖ ≤ (2 : ℝ) ^ m / s ^ m * M₀ + (m : ℝ) * s * M₁ := by
  have hRHS : 0 ≤ (2 : ℝ) ^ m / s ^ m * M₀ + (m : ℝ) * s * M₁ := by positivity
  refine ContinuousMultilinearMap.opNorm_le_bound hRHS fun w => ?_
  by_cases hw : ∃ i, w i = 0
  · obtain ⟨i, hi⟩ := hw
    rw [(iteratedFDeriv ℝ m g x).map_coord_zero i hi, norm_zero]
    exact mul_nonneg hRHS (Finset.prod_nonneg fun j _ => norm_nonneg _)
  · push Not at hw
    have hpos : ∀ i, 0 < ‖w i‖ := fun i => norm_pos_iff.mpr (hw i)
    set u : Fin m → E := fun i => (‖w i‖)⁻¹ • w i
    have hu_norm : ∀ i, ‖u i‖ ≤ 1 := fun i => by
      simp [u, norm_smul, inv_mul_cancel₀ (hpos i).ne']
    have hscale : iteratedFDeriv ℝ m g x w =
        (∏ i : Fin m, ‖w i‖) * iteratedFDeriv ℝ m g x u := by
      have hwu : w = fun i => ‖w i‖ • u i := by
        ext i
        simp [u, smul_smul, mul_inv_cancel₀ (hpos i).ne']
      conv_lhs => rw [hwu]
      rw [(iteratedFDeriv ℝ m g x).map_smul_univ, smul_eq_mul]
    rw [hscale, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _)]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => norm_nonneg _)
    obtain ⟨ξ, hξ_norm, hξ_eq⟩ := dirDiff_mvt m hV hs hu_norm hsub hg
    have hdd := dirDiff_bound m hs.le hu_norm fun y hy =>
      hb0 y (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy)
    have hξ_bound : ‖iteratedFDeriv ℝ m g ξ u‖ ≤ (2 : ℝ) ^ m / s ^ m * M₀ := by
      rw [Real.norm_eq_abs]
      have hsm_pos : 0 < s ^ m := pow_pos hs m
      have habs : s ^ m * |iteratedFDeriv ℝ m g ξ u| ≤ (2 : ℝ) ^ m * M₀ := by
        rw [← abs_of_pos hsm_pos, ← abs_mul, ← hξ_eq]
        exact hdd
      calc
        |iteratedFDeriv ℝ m g ξ u| = (s ^ m * |iteratedFDeriv ℝ m g ξ u|) / s ^ m := by
              field_simp [hsm_pos.ne']
        _ ≤ ((2 : ℝ) ^ m * M₀) / s ^ m := div_le_div_of_nonneg_right habs hsm_pos.le
        _ = (2 : ℝ) ^ m / s ^ m * M₀ := by ring
    have hlip : ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g ξ‖ ≤ M₁ * ‖x - ξ‖ := by
      have hconv : Convex ℝ (Metric.closedBall x ((m : ℝ) * s)) := convex_closedBall _ _
      have hdiff : ∀ y ∈ Metric.closedBall x ((m : ℝ) * s),
          DifferentiableAt ℝ (iteratedFDeriv ℝ m g) y := fun y hy =>
        ((hg.contDiffAt (hV.mem_nhds (hsub hy))).iteratedFDeriv_right (infty_add_nat_le m)).differentiableAt
          (by simp)
      have hfbd : ∀ y ∈ Metric.closedBall x ((m : ℝ) * s),
          ‖fderiv ℝ (iteratedFDeriv ℝ m g) y‖ ≤ M₁ := by
        intro y hy
        have hnorm_eq : ‖fderiv ℝ (iteratedFDeriv ℝ m g) y‖ = ‖iteratedFDeriv ℝ (m + 1) g y‖ := by
          rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
            LinearIsometryEquiv.norm_map]
        rw [hnorm_eq]
        exact hb1 y hy
      exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hfbd
        (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hξ_norm)
        (Metric.mem_closedBall_self (by positivity))
    have hdiff_u : ‖iteratedFDeriv ℝ m g x u - iteratedFDeriv ℝ m g ξ u‖ ≤ (m : ℝ) * s * M₁ := by
      have h1 : ‖(iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g ξ) u‖ ≤
          ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g ξ‖ * ∏ i : Fin m, ‖u i‖ :=
        ContinuousMultilinearMap.le_opNorm _ u
      have hprod : ∏ i : Fin m, ‖u i‖ ≤ 1 :=
        Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hu_norm i)
      calc
        ‖iteratedFDeriv ℝ m g x u - iteratedFDeriv ℝ m g ξ u‖
            = ‖(iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g ξ) u‖ := rfl
        _ ≤ ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g ξ‖ * 1 :=
              h1.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
        _ = ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g ξ‖ := mul_one _
        _ ≤ M₁ * ‖x - ξ‖ := hlip
        _ = M₁ * ‖ξ - x‖ := by rw [norm_sub_rev]
        _ ≤ M₁ * ((m : ℝ) * s) := mul_le_mul_of_nonneg_left hξ_norm hM₁
        _ = (m : ℝ) * s * M₁ := by ring
    calc
      ‖iteratedFDeriv ℝ m g x u‖
          = ‖(iteratedFDeriv ℝ m g x u - iteratedFDeriv ℝ m g ξ u) +
              iteratedFDeriv ℝ m g ξ u‖ := by congr 1; ring
      _ ≤ ‖iteratedFDeriv ℝ m g x u - iteratedFDeriv ℝ m g ξ u‖ +
            ‖iteratedFDeriv ℝ m g ξ u‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * s * M₁ + (2 : ℝ) ^ m / s ^ m * M₀ := add_le_add hdiff_u hξ_bound
      _ = (2 : ℝ) ^ m / s ^ m * M₀ + (m : ℝ) * s * M₁ := by ring

/-! ### Part 3: Geometric uniform convergence of derivatives on an open ball -/

lemma uniform_limit_of_geom_steps {α : Type*} {G : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    {W : Set α} {u : ℕ → α → G} {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ r : ℕ, ∀ x ∈ W, ‖u (r + 1) x - u r x‖ ≤ B * (1 / 2 : ℝ) ^ r) :
    ∃ L : α → G,
      TendstoUniformlyOn u L atTop W ∧
      ∀ x ∈ W, ‖L x - u 0 x‖ ≤ 2 * B := by
  have hdiff : ∀ (r p : ℕ), r ≤ p → ∀ x ∈ W, ‖u p x - u r x‖ ≤ 2 * B * (1 / 2 : ℝ) ^ r := by
    intro r p hrp x hx
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrp
    have htele : ∀ d : ℕ, ‖u (r + d) x - u r x‖ ≤
        ∑ i ∈ Finset.range d, B * (1 / 2 : ℝ) ^ (r + i) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ]
        calc
          ‖u (r + (d + 1)) x - u r x‖
              = ‖(u (r + d + 1) x - u (r + d) x) + (u (r + d) x - u r x)‖ := by
                  congr 1; rw [← add_assoc]; abel
          _ ≤ ‖u (r + d + 1) x - u (r + d) x‖ + ‖u (r + d) x - u r x‖ := norm_add_le _ _
          _ ≤ B * (1 / 2 : ℝ) ^ (r + d) + ∑ i ∈ Finset.range d, B * (1 / 2 : ℝ) ^ (r + i) :=
                add_le_add (hstep (r + d) x hx) ih
          _ = (∑ i ∈ Finset.range d, B * (1 / 2 : ℝ) ^ (r + i)) + B * (1 / 2 : ℝ) ^ (r + d) :=
                add_comm _ _
    have hgeom : ∑ i ∈ Finset.range d, B * (1 / 2 : ℝ) ^ (r + i) ≤ 2 * B * (1 / 2 : ℝ) ^ r := by
      have hfac : ∑ i ∈ Finset.range d, B * (1 / 2 : ℝ) ^ (r + i) =
          B * (1 / 2 : ℝ) ^ r * ∑ i ∈ Finset.range d, (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add]
        ring
      rw [hfac]
      have hsum_le : ∑ i ∈ Finset.range d, (1 / 2 : ℝ) ^ i ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ d := by positivity
        have heq : ((1 / 2 : ℝ) ^ d - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ d := by ring
        linarith
      calc
        B * (1 / 2 : ℝ) ^ r * ∑ i ∈ Finset.range d, (1 / 2 : ℝ) ^ i
            ≤ B * (1 / 2 : ℝ) ^ r * 2 :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 2 * B * (1 / 2 : ℝ) ^ r := by ring
    exact (htele d).trans hgeom
  have hcauchy : ∀ x ∈ W, CauchySeq (fun r => u r x) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun r : ℕ => 2 * B * (1 / 2 : ℝ) ^ r) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * B)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm, norm_sub_rev]
    have hlt := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact (hdiff m n hmn x hx).trans_lt hlt
  choose L hL using fun (x : W) => cauchySeq_tendsto_of_complete (hcauchy x.1 x.2)
  classical
  let Lfull : α → G := fun x => if hx : x ∈ W then L ⟨x, hx⟩ else 0
  have hL_lim : ∀ x ∈ W, Tendsto (fun r => u r x) atTop (𝓝 (Lfull x)) := by
    intro x hx
    simpa [Lfull, dif_pos hx] using hL ⟨x, hx⟩
  have hbound : ∀ (r : ℕ), ∀ x ∈ W, ‖Lfull x - u r x‖ ≤ 2 * B * (1 / 2 : ℝ) ^ r := by
    intro r x hx
    have ht : Tendsto (fun p => ‖u p x - u r x‖) atTop (𝓝 ‖Lfull x - u r x‖) :=
      ((hL_lim x hx).sub tendsto_const_nhds).norm
    exact le_of_tendsto ht (eventually_atTop.mpr ⟨r, fun p hp => hdiff r p hp x hx⟩)
  refine ⟨Lfull, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun r : ℕ => 2 * B * (1 / 2 : ℝ) ^ r) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * B)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine eventually_atTop.mpr ⟨N, fun r hr x hx => ?_⟩
    rw [dist_eq_norm]
    have hlt := hN r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact (hbound r x hx).trans_lt hlt
  · intro x hx
    simpa using hbound 0 x hx

/-- Passing uniform convergence of all `iteratedFDeriv ℝ k` (`k ≤ m`) to the limit function. -/
lemma contDiffOn_of_uniform_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {g : ℕ → E → ℝ} {lim : E → ℝ} {m : ℕ} {B : ℕ → ℝ}
    (hW : IsOpen W)
    (hg : ∀ r : ℕ, ContDiffOn ℝ ∞ (g r) W)
    (hlim : ∀ x ∈ W, Tendsto (fun r => g r x) atTop (𝓝 (lim x)))
    (hB : ∀ k ≤ m, 0 ≤ B k)
    (hstep : ∀ k ≤ m, ∀ r : ℕ, ∀ x ∈ W,
      ‖iteratedFDeriv ℝ k (fun y => g (r + 1) y - g r y) x‖ ≤ B k * (1 / 2 : ℝ) ^ r) :
    ContDiffOn ℝ m lim W ∧
      ∀ k ≤ m, ∀ x ∈ W, ‖iteratedFDeriv ℝ k lim x - iteratedFDeriv ℝ k (g 0) x‖ ≤ 2 * B k := by
  have hex : ∀ k ≤ m, ∃ L : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ,
      TendstoUniformlyOn (fun r x => iteratedFDeriv ℝ k (g r) x) L atTop W ∧
      (∀ x ∈ W, ‖L x - iteratedFDeriv ℝ k (g 0) x‖ ≤ 2 * B k) ∧
      ContinuousOn L W := by
    intro k hk
    have hstep' : ∀ r : ℕ, ∀ x ∈ W,
        ‖iteratedFDeriv ℝ k (g (r + 1)) x - iteratedFDeriv ℝ k (g r) x‖ ≤
          B k * (1 / 2 : ℝ) ^ r := by
      intro r x hx
      have h1 : ContDiffAt ℝ k (g (r + 1)) x :=
        ((hg (r + 1)).contDiffAt (hW.mem_nhds hx)).of_le (by exact_mod_cast le_top)
      have h0 : ContDiffAt ℝ k (g r) x :=
        ((hg r).contDiffAt (hW.mem_nhds hx)).of_le (by exact_mod_cast le_top)
      rw [← iteratedFDeriv_sub_apply h1 h0]
      exact hstep k hk r x hx
    obtain ⟨L, hLu, hLbd⟩ := uniform_limit_of_geom_steps
      (u := fun r x => iteratedFDeriv ℝ k (g r) x) (hB k hk) hstep'
    have hLcont : ContinuousOn L W := by
      refine hLu.continuousOn (Frequently.of_forall fun r => ?_)
      intro x hx
      exact (((hg r).contDiffAt (hW.mem_nhds hx)).iteratedFDeriv_right
        (infty_add_nat_le k)).continuousAt.continuousWithinAt
    exact ⟨L, hLu, hLbd, hLcont⟩
  choose L hLu hLbd hLcont using hex
  have hid : ∀ k (hk : k ≤ m),
      (∀ x ∈ W, iteratedFDeriv ℝ k lim x = L k hk x) ∧
      (∀ hk' : k < m, ∀ x ∈ W,
        HasFDerivAt (iteratedFDeriv ℝ k lim)
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ)
            (L (k + 1) hk' x)) x) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : ∀ x ∈ W, iteratedFDeriv ℝ 0 lim x = L 0 hk x := by
        intro x hx
        have ht1 : Tendsto (fun r => iteratedFDeriv ℝ 0 (g r) x) atTop
            (𝓝 (iteratedFDeriv ℝ 0 lim x)) := by
          have heq : ∀ f : E → ℝ, iteratedFDeriv ℝ 0 f x =
              (continuousMultilinearCurryFin0 ℝ E ℝ).symm (f x) := fun f => by
            ext v; simp [iteratedFDeriv_zero_apply]
          simp only [heq]
          exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.tendsto _).comp (hlim x hx)
        have ht2 : Tendsto (fun r => iteratedFDeriv ℝ 0 (g r) x) atTop (𝓝 (L 0 hk x)) :=
          (hLu 0 hk).tendsto_at hx
        exact tendsto_nhds_unique ht1 ht2
      refine ⟨h0, fun hk' x hx => ?_⟩
      set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => E) ℝ
      have hflu : TendstoLocallyUniformlyOn
          (fun r y => e (iteratedFDeriv ℝ 1 (g r) y))
          (fun y => e (L 1 hk' y)) atTop W := by
        have htu : TendstoUniformlyOn
            (fun r y => e (iteratedFDeriv ℝ 1 (g r) y))
            (fun y => e (L 1 hk' y)) atTop W :=
          e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hLu 1 hk')
        exact htu.tendstoLocallyUniformlyOn
      have hfd : ∀ r : ℕ, ∀ y ∈ W,
          HasFDerivAt (iteratedFDeriv ℝ 0 (g r)) (e (iteratedFDeriv ℝ 1 (g r) y)) y := by
        intro r y hy
        have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 0 (g r)) y :=
          (((hg r).contDiffAt (hW.mem_nhds hy)).iteratedFDeriv_right (infty_add_nat_le 0)).differentiableAt
            (by simp)
        have hfeq : e (iteratedFDeriv ℝ 1 (g r) y) = fderiv ℝ (iteratedFDeriv ℝ 0 (g r)) y := by
          rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
            LinearIsometryEquiv.apply_symm_apply]
        rw [hfeq]
        exact hd.hasFDerivAt
      have hpt : ∀ y ∈ W, Tendsto (fun r => iteratedFDeriv ℝ 0 (g r) y) atTop
          (𝓝 (iteratedFDeriv ℝ 0 lim y)) := by
        intro y hy
        rw [h0 y hy]
        exact (hLu 0 hk).tendsto_at hy
      exact hasFDerivAt_of_tendstoLocallyUniformlyOn hW hflu hfd hpt hx
    | succ k ih =>
      intro hk
      obtain ⟨hprev, hprev_fd⟩ := ih (Nat.le_of_succ_le hk)
      have hEq : ∀ x ∈ W, iteratedFDeriv ℝ (k + 1) lim x = L (k + 1) hk x := by
        intro x hx
        have hfd := hprev_fd hk x hx
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfd.fderiv,
          LinearIsometryEquiv.symm_apply_apply]
      refine ⟨hEq, fun hk' x hx => ?_⟩
      set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => E) ℝ
      have hflu : TendstoLocallyUniformlyOn
          (fun r y => e (iteratedFDeriv ℝ (k + 2) (g r) y))
          (fun y => e (L (k + 2) hk' y)) atTop W := by
        have htu : TendstoUniformlyOn
            (fun r y => e (iteratedFDeriv ℝ (k + 2) (g r) y))
            (fun y => e (L (k + 2) hk' y)) atTop W :=
          e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hLu (k + 2) hk')
        exact htu.tendstoLocallyUniformlyOn
      have hfd : ∀ r : ℕ, ∀ y ∈ W,
          HasFDerivAt (iteratedFDeriv ℝ (k + 1) (g r))
            (e (iteratedFDeriv ℝ (k + 2) (g r) y)) y := by
        intro r y hy
        have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) (g r)) y :=
          (((hg r).contDiffAt (hW.mem_nhds hy)).iteratedFDeriv_right (infty_add_nat_le (k + 1))).differentiableAt
            (by simp)
        have hfeq : e (iteratedFDeriv ℝ (k + 2) (g r) y) =
            fderiv ℝ (iteratedFDeriv ℝ (k + 1) (g r)) y := by
          rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
            LinearIsometryEquiv.apply_symm_apply]
        rw [hfeq]
        exact hd.hasFDerivAt
      have hpt : ∀ y ∈ W, Tendsto (fun r => iteratedFDeriv ℝ (k + 1) (g r) y) atTop
          (𝓝 (iteratedFDeriv ℝ (k + 1) lim y)) := by
        intro y hy
        rw [hEq y hy]
        exact (hLu (k + 1) hk).tendsto_at hy
      exact hasFDerivAt_of_tendstoLocallyUniformlyOn hW hflu hfd hpt hx
  refine ⟨?_, ?_⟩
  · have hcd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) lim W := by
      rw [contDiffOn_iff_continuousOn_differentiableOn hW.uniqueDiffOn]
      constructor
      · intro k hk
        have hk' : k ≤ m := by exact_mod_cast hk
        have hcongr : EqOn (iteratedFDerivWithin ℝ k lim W) (L k hk') W := fun x hx => by
          rw [iteratedFDerivWithin_of_isOpen k hW hx, (hid k hk').1 x hx]
        exact (hLcont k hk').congr hcongr
      · intro k hk
        have hk' : k < m := by exact_mod_cast hk
        intro x hx
        have hfd := (hid k hk'.le).2 hk' x hx
        have hfeq : iteratedFDerivWithin ℝ k lim W =ᶠ[𝓝 x] iteratedFDeriv ℝ k lim :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨W, hW.mem_nhds hx, fun y hy => iteratedFDerivWithin_of_isOpen k hW hy⟩
        exact (hfd.congr_of_eventuallyEq hfeq).differentiableAt.differentiableWithinAt
    exact hcd
  · intro k hk x hx
    rw [(hid k hk).1 x hx]
    exact hLbd k hk x hx

/-! ### Part 4: Master black-box theorem for differentiating in one variable -/

/-- Differentiating a family `F : α → ℝ → E → ℝ` in the `ℝ` slot preserves `ContDiffOn ℝ ∞` in `E`
and uniform `iteratedFDeriv` bounds across the parameter `α` and shrunk balls. -/
lemma sep_deriv_smooth {α : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} {V : Set E} {F : α → ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} {δ : ℝ}
    (hδ : 0 < δ) (hU : IsOpen U) (hV : IsOpen V)
    (hUball : Metric.ball t₀ (2 * δ) ⊆ U)
    (hVball : Metric.ball x₀ (2 * δ) ⊆ V)
    (hE : ∀ a, ∀ t ∈ U, ContDiffOn ℝ ∞ (F a t) V)
    (hR : ∀ a, ∀ x ∈ V, ContDiffOn ℝ ∞ (fun t => F a t x) U)
    (hbdR : ∀ n : ℕ, ∃ C : ℝ, ∀ a, ∀ t ∈ U, ∀ x ∈ V, ‖iteratedDeriv n (fun s => F a s x) t‖ ≤ C)
    (hbdE : ∀ n : ℕ, ∃ C : ℝ, ∀ a, ∀ t ∈ U, ∀ x ∈ V, ‖iteratedFDeriv ℝ n (F a t) x‖ ≤ C) :
    (∀ a, ∀ t ∈ Metric.ball t₀ δ,
      ContDiffOn ℝ ∞ (fun x => deriv (fun s => F a s x) t) (Metric.ball x₀ δ)) ∧
    (∀ m : ℕ, ∃ C : ℝ, ∀ a, ∀ t ∈ Metric.ball t₀ δ, ∀ x ∈ Metric.ball x₀ δ,
      ‖iteratedFDeriv ℝ m (fun y => deriv (fun s => F a s y) t) x‖ ≤ C) := by
  have hmain : ∀ m : ℕ, ∃ C : ℝ,
      ∀ a, ∀ t ∈ Metric.ball t₀ δ,
        ContDiffOn ℝ m (fun x => deriv (fun s => F a s x) t) (Metric.ball x₀ δ) ∧
        ∀ x ∈ Metric.ball x₀ δ,
          ‖iteratedFDeriv ℝ m (fun y => deriv (fun s => F a s y) t) x‖ ≤ C := by
    intro m
    set N : ℕ := 2 * m + 1
    have hN : 1 ≤ N := by omega
    obtain ⟨A, hA, hRapprox⟩ := richardson_approx N hN
    obtain ⟨D, hD, hRspat⟩ := richardson_spatial (N - 1)
    obtain ⟨CR_raw, hCR_raw⟩ := hbdR (N + 1)
    set CR : ℝ := max CR_raw 0
    have hCR0 : 0 ≤ CR := le_max_right _ _
    have hCR : ∀ a, ∀ t ∈ U, ∀ x ∈ V, ‖iteratedDeriv (N + 1) (fun s => F a s x) t‖ ≤ CR :=
      fun a t ht x hx => (hCR_raw a t ht x hx).trans (le_max_left _ _)
    have hCE_all : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ a, ∀ t ∈ U, ∀ x ∈ V, ‖iteratedFDeriv ℝ k (F a t) x‖ ≤ C := by
      intro k
      obtain ⟨Ck, hCk⟩ := hbdE k
      exact ⟨max Ck 0, le_max_right _ _, fun a t ht x hx =>
        (hCk a t ht x hx).trans (le_max_left _ _)⟩
    choose CE hCE0 hCE using hCE_all
    set h₀ : ℝ := min (δ / 2) (min 1 (δ / (2 * ((m : ℝ) + 1))))
    have hh₀_pos : 0 < h₀ := by
      have : 0 < δ / 2 := half_pos hδ
      have : 0 < δ / (2 * ((m : ℝ) + 1)) := div_pos hδ (by positivity)
      positivity
    have hh₀_le_d2 : h₀ ≤ δ / 2 := min_le_left _ _
    have hh₀_le_1 : h₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hh₀_le_m : h₀ ≤ δ / (2 * ((m : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    set Bfn : ℕ → ℝ := fun k => (2 : ℝ) ^ k * (2 * A * CR) * h₀ + (k : ℝ) * (3 * D * CE (k + 1)) * h₀
    have hBfn0 : ∀ k, 0 ≤ Bfn k := fun k => by
      have := hCE0 (k + 1)
      positivity
    refine ⟨(D / h₀) * CE m + 2 * Bfn m, ?_⟩
    intro a t ht
    set W : Set E := Metric.ball x₀ δ
    have hWopen : IsOpen W := Metric.isOpen_ball
    set hr : ℕ → ℝ := fun r => h₀ * (1 / 2 : ℝ) ^ r
    have hhr_pos : ∀ r, 0 < hr r := fun r => by positivity
    have hhr_le_h0 : ∀ r, hr r ≤ h₀ := fun r => by
      have h1 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hhr_sub : ∀ r, Icc t (t + hr r) ⊆ U := by
      intro r s hs
      apply hUball
      rw [Metric.mem_ball, Real.dist_eq]
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have h1 : hr r ≤ δ / 2 := (hhr_le_h0 r).trans hh₀_le_d2
      have habs : |s - t₀| ≤ |t - t₀| + hr r := by
        have hst : |s - t| ≤ hr r := by
          rw [abs_le]
          constructor <;> linarith [hs.1, hs.2]
        calc
          |s - t₀| = |(s - t) + (t - t₀)| := by congr 1; ring
          _ ≤ |s - t| + |t - t₀| := abs_add_le _ _
          _ ≤ hr r + |t - t₀| := add_le_add_left hst _
          _ = |t - t₀| + hr r := add_comm _ _
      linarith
    set g : ℕ → E → ℝ := fun r x => richardson (N - 1) (hr r) (fun s => F a s x) t
    set lim : E → ℝ := fun x => deriv (fun s => F a s x) t
    have hg_cd : ∀ r, ContDiffOn ℝ ∞ (g r) V := fun r =>
      (hRspat hV (hhr_pos r) (hhr_sub r) (hE a)).1
    have hg_cdW : ∀ r, ContDiffOn ℝ ∞ (g r) W := fun r =>
      (hg_cd r).mono (Metric.ball_subset_ball (by linarith) |>.trans hVball)
    have hlim_pt : ∀ x ∈ W, Tendsto (fun r => g r x) atTop (𝓝 (lim x)) := by
      intro x hx
      have hxV : x ∈ V := hVball (Metric.ball_subset_ball (by linarith) hx)
      have herr : ∀ r, |g r x - lim x| ≤ A * (hr r) ^ N * CR := fun r =>
        hRapprox hU (hhr_pos r) hCR0 (hhr_sub r) (hR a x hxV)
          (fun y hy => hCR a y (hhr_sub r hy) x hxV)
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htend0 : Tendsto (fun r : ℕ => A * (h₀ * (1 / 2 : ℝ) ^ r) ^ N * CR) atTop (𝓝 0) := by
        have h1 : Tendsto (fun r : ℕ => ((1 / 2 : ℝ) ^ N) ^ r) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
        have h2 : (fun r : ℕ => A * (h₀ * (1 / 2 : ℝ) ^ r) ^ N * CR) =
            fun r => (A * h₀ ^ N * CR) * ((1 / 2 : ℝ) ^ N) ^ r := by
          ext r
          rw [mul_pow, ← pow_mul, mul_comm r N, pow_mul]
          ring
        rw [h2]
        simpa using h1.const_mul (A * h₀ ^ N * CR)
      obtain ⟨R, hRε⟩ := (Metric.tendsto_atTop.mp htend0) ε hε
      refine ⟨R, fun r hr' => ?_⟩
      rw [Real.dist_eq]
      have hlt := hRε r hr'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact (herr r).trans_lt hlt
    have hstep_all : ∀ k ≤ m, ∀ r : ℕ, ∀ x ∈ W,
        ‖iteratedFDeriv ℝ k (fun y => g (r + 1) y - g r y) x‖ ≤ Bfn k * (1 / 2 : ℝ) ^ r := by
      intro k hk r x hx
      set s : ℝ := (hr r) ^ 2
      have hs_pos : 0 < s := by positivity
      have hhr_le1 : hr r ≤ 1 := (hhr_le_h0 r).trans hh₀_le_1
      have hks_le : (k : ℝ) * s ≤ δ / 2 := by
        have hkm' : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ m + 1)
        have hs_le : s ≤ hr r := by nlinarith [hhr_pos r]
        have h1 : (k : ℝ) * s ≤ ((m : ℝ) + 1) * (δ / (2 * ((m : ℝ) + 1))) :=
          mul_le_mul hkm' (hs_le.trans ((hhr_le_h0 r).trans hh₀_le_m)) hs_pos.le (by positivity)
        have hpos_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h2 : ((m : ℝ) + 1) * (δ / (2 * ((m : ℝ) + 1))) = δ / 2 := by
          field_simp [hpos_m.ne']
        linarith
      have hcball_sub : Metric.closedBall x ((k : ℝ) * s) ⊆ V := by
        intro y hy
        apply hVball
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hy
        rw [Metric.mem_ball] at hx
        calc
          dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
          _ ≤ (k : ℝ) * s + δ := add_le_add hy hx.le
          _ < 2 * δ := by linarith
      have hb0 : ∀ y ∈ Metric.closedBall x ((k : ℝ) * s),
          ‖g (r + 1) y - g r y‖ ≤ 2 * A * CR * (hr r) ^ N := by
        intro y hy
        have hyV : y ∈ V := hcball_sub hy
        have e1 := hRapprox hU (hhr_pos r) hCR0 (hhr_sub r) (hR a y hyV)
          (fun z hz => hCR a z (hhr_sub r hz) y hyV)
        have e2 := hRapprox hU (hhr_pos (r + 1)) hCR0 (hhr_sub (r + 1)) (hR a y hyV)
          (fun z hz => hCR a z (hhr_sub (r + 1) hz) y hyV)
        have hhr_mono : hr (r + 1) ≤ hr r := by
          simp only [hr, pow_succ]
          nlinarith [hhr_pos r]
        have he2' : |g (r + 1) y - lim y| ≤ A * (hr r) ^ N * CR :=
          e2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hhr_pos _).le hhr_mono N) hA) hCR0)
        rw [Real.norm_eq_abs]
        calc
          |g (r + 1) y - g r y| = |(g (r + 1) y - lim y) - (g r y - lim y)| := by congr 1; ring
          _ ≤ |g (r + 1) y - lim y| + |g r y - lim y| := abs_sub _ _
          _ ≤ A * (hr r) ^ N * CR + A * (hr r) ^ N * CR := add_le_add he2' e1
          _ = 2 * A * CR * (hr r) ^ N := by ring
      have hb1 : ∀ y ∈ Metric.closedBall x ((k : ℝ) * s),
          ‖iteratedFDeriv ℝ (k + 1) (fun z => g (r + 1) z - g r z) y‖ ≤
            3 * D * CE (k + 1) / hr r := by
        intro y hy
        have hyV : y ∈ V := hcball_sub hy
        have b1 := (hRspat hV (hhr_pos r) (hhr_sub r) (hE a)).2 (k + 1) y (CE (k + 1)) hyV
          (hCE0 (k + 1)) (fun z hz => hCE (k + 1) a z (hhr_sub r hz) y hyV)
        have b2 := (hRspat hV (hhr_pos (r + 1)) (hhr_sub (r + 1)) (hE a)).2 (k + 1) y (CE (k + 1))
          hyV (hCE0 (k + 1)) (fun z hz => hCE (k + 1) a z (hhr_sub (r + 1) hz) y hyV)
        have hcd1 : ContDiffAt ℝ (k + 1) (g (r + 1)) y :=
          ((hg_cd (r + 1)).contDiffAt (hV.mem_nhds hyV)).of_le (by
            rw [← Nat.cast_one, ← Nat.cast_add]; exact nat_le_infty (k + 1))
        have hcd0 : ContDiffAt ℝ (k + 1) (g r) y :=
          ((hg_cd r).contDiffAt (hV.mem_nhds hyV)).of_le (by
            rw [← Nat.cast_one, ← Nat.cast_add]; exact nat_le_infty (k + 1))
        change ‖iteratedFDeriv ℝ (k + 1) (g (r + 1) - g r) y‖ ≤ _
        rw [iteratedFDeriv_sub_apply hcd1 hcd0]
        have hhr_succ : hr (r + 1) = hr r / 2 := by
          simp only [hr, pow_succ]
          ring
        calc
          ‖iteratedFDeriv ℝ (k + 1) (g (r + 1)) y - iteratedFDeriv ℝ (k + 1) (g r) y‖
              ≤ ‖iteratedFDeriv ℝ (k + 1) (g (r + 1)) y‖ + ‖iteratedFDeriv ℝ (k + 1) (g r) y‖ :=
                norm_sub_le _ _
          _ ≤ (D / hr (r + 1)) * CE (k + 1) + (D / hr r) * CE (k + 1) := add_le_add b2 b1
          _ = 3 * D * CE (k + 1) / hr r := by
                rw [hhr_succ]
                have hne : hr r ≠ 0 := (hhr_pos r).ne'
                field_simp [hne]
                ring
      have hM1_nn : 0 ≤ 3 * D * CE (k + 1) / hr r := by
        have := hCE0 (k + 1)
        positivity
      have hint := interp_iteratedFDeriv hV hs_pos (by positivity) hM1_nn
        hcball_sub ((hg_cd (r + 1)).sub (hg_cd r)) hb0 hb1
      have hterm1 : (2 : ℝ) ^ k / s ^ k * (2 * A * CR * (hr r) ^ N) ≤
          (2 : ℝ) ^ k * (2 * A * CR) * hr r := by
        have hsk : s ^ k = (hr r) ^ (2 * k) := by
          dsimp [s]
          rw [← pow_mul]
        rw [hsk]
        have hpow : (hr r) ^ N = (hr r) ^ (2 * k) * (hr r) ^ (N - 2 * k) := by
          rw [← pow_add, show 2 * k + (N - 2 * k) = N by omega]
        rw [hpow]
        have hne : (hr r) ^ (2 * k) ≠ 0 := by positivity
        have hsimpl :
            (2 : ℝ) ^ k / (hr r) ^ (2 * k) * (2 * A * CR * ((hr r) ^ (2 * k) * (hr r) ^ (N - 2 * k))) =
            (2 : ℝ) ^ k * (2 * A * CR) * (hr r) ^ (N - 2 * k) := by
          field_simp [hne]
        rw [hsimpl]
        have hpow_le : (hr r) ^ (N - 2 * k) ≤ hr r := by
          have hexp : 1 ≤ N - 2 * k := by omega
          simpa using pow_le_pow_of_le_one (hhr_pos r).le hhr_le1 hexp
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hterm2 : (k : ℝ) * s * (3 * D * CE (k + 1) / hr r) =
          (k : ℝ) * (3 * D * CE (k + 1)) * hr r := by
        dsimp [s]
        have hne : hr r ≠ 0 := (hhr_pos r).ne'
        field_simp [hne]
      calc
        ‖iteratedFDeriv ℝ k (fun y => g (r + 1) y - g r y) x‖
            ≤ (2 : ℝ) ^ k / s ^ k * (2 * A * CR * (hr r) ^ N) +
                (k : ℝ) * s * (3 * D * CE (k + 1) / hr r) := hint
        _ ≤ (2 : ℝ) ^ k * (2 * A * CR) * hr r + (k : ℝ) * (3 * D * CE (k + 1)) * hr r := by
              rw [hterm2]
              linarith [hterm1]
        _ = Bfn k * (1 / 2 : ℝ) ^ r := by
              dsimp [Bfn, hr]
              ring
    obtain ⟨hcd_m, hbd_all⟩ := contDiffOn_of_uniform_iteratedFDeriv hWopen hg_cdW hlim_pt
      (fun k _ => hBfn0 k) hstep_all
    refine ⟨hcd_m, fun x hx => ?_⟩
    have hxV : x ∈ V := hVball (Metric.ball_subset_ball (by linarith) hx)
    have h0bd : ‖iteratedFDeriv ℝ m (g 0) x‖ ≤ (D / h₀) * CE m := by
      have h0eq : hr 0 = h₀ := by simp [hr]
      have hres := (hRspat hV (hhr_pos 0) (hhr_sub 0) (hE a)).2 m x (CE m) hxV (hCE0 m)
        (fun z hz => hCE m a z (hhr_sub 0 hz) x hxV)
      simpa [g, h0eq] using hres
    calc
      ‖iteratedFDeriv ℝ m lim x‖
          = ‖(iteratedFDeriv ℝ m lim x - iteratedFDeriv ℝ m (g 0) x) +
              iteratedFDeriv ℝ m (g 0) x‖ := by congr 1; abel
      _ ≤ ‖iteratedFDeriv ℝ m lim x - iteratedFDeriv ℝ m (g 0) x‖ +
            ‖iteratedFDeriv ℝ m (g 0) x‖ := norm_add_le _ _
      _ ≤ 2 * Bfn m + (D / h₀) * CE m := add_le_add (hbd_all m le_rfl x hx) h0bd
      _ = (D / h₀) * CE m + 2 * Bfn m := add_comm _ _
  refine ⟨fun a t ht => ?_, fun m => ?_⟩
  · rw [contDiffOn_infty]
    intro m
    obtain ⟨_, h⟩ := hmain m
    exact (h a t ht).1
  · obtain ⟨C, h⟩ := hmain m
    exact ⟨C, fun a t ht x hx => (h a t ht).2 x hx⟩

/-! ### Part 5: Separate-smoothness preservation under partial differentiation -/

/-- Directional `iteratedDeriv` along a line equals `iteratedFDeriv` evaluated on the direction. -/
lemma iteratedDeriv_line_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {f : E → ℝ} {x v : E} {u : ℝ}
    (hV : IsOpen V) (hxu : x + u • v ∈ V) (hf : ContDiffOn ℝ ∞ f V) :
    ∀ n : ℕ, iteratedDeriv n (fun r : ℝ => f (x + r • v)) u =
      iteratedFDeriv ℝ n f (x + u • v) (fun _ => v) := by
  intro n
  induction n generalizing u with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hnbhd : ∀ᶠ r in 𝓝 u, x + r • v ∈ V :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
        (hV.mem_nhds hxu)
    have heq_ev : iteratedDeriv n (fun r : ℝ => f (x + r • v)) =ᶠ[𝓝 u]
        fun r => iteratedFDeriv ℝ n f (x + r • v) (fun _ => v) :=
      hnbhd.mono fun r hr => ih hr
    rw [heq_ev.deriv_eq]
    have hcd_n : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n f) (x + u • v) :=
      (hf.contDiffAt (hV.mem_nhds hxu)).iteratedFDeriv_right (infty_add_nat_le n)
    have hf1 : HasFDerivAt (iteratedFDeriv ℝ n f)
        (fderiv ℝ (iteratedFDeriv ℝ n f) (x + u • v)) (x + u • v) :=
      (hcd_n.differentiableAt (by simp)).hasFDerivAt
    have hf2 : HasDerivAt (fun r : ℝ => x + r • v) v u := by
      simpa using (hasDerivAt_id u).smul_const v |>.const_add x
    have hf3 : HasDerivAt (fun r : ℝ => iteratedFDeriv ℝ n f (x + r • v))
        (fderiv ℝ (iteratedFDeriv ℝ n f) (x + u • v) v) u :=
      hf1.comp_hasDerivAt u hf2
    have hlin := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ (fun _ => v)).hasFDerivAt.comp_hasDerivAt u hf3
    have hderiv := hlin.deriv
    have htail : Fin.tail (fun _ : Fin (n + 1) => v) = fun _ : Fin n => v := rfl
    rw [iteratedFDeriv_succ_apply_left, htail]
    exact hderiv

/-- Norm of `iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v)` is bounded by `‖v‖ * ‖iteratedFDeriv ℝ (n+1) f x‖`. -/
lemma norm_iteratedFDeriv_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {f : E → ℝ} {v x : E} (hV : IsOpen V) (hx : x ∈ V)
    (hf : ContDiffOn ℝ ∞ f V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  set L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hLnorm : ‖L‖ ≤ ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun T => ?_
    simpa [L, mul_comm] using T.le_opNorm v
  have hcdf : ContDiffAt ℝ n (fderiv ℝ f) x :=
    ((hf.contDiffAt (hV.mem_nhds hx)).fderiv_right infty_add_one_le).of_le (nat_le_infty n)
  have hcomp : iteratedFDeriv ℝ n (L ∘ fderiv ℝ f) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ f) x) :=
    L.iteratedFDeriv_comp_left hcdf le_rfl
  change ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ f) x‖ ≤ _
  rw [hcomp]
  calc
    ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ f) x)‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ f) x‖ :=
          L.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ f) x‖ :=
          mul_le_mul_of_nonneg_right hLnorm (norm_nonneg _)
    _ = ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
          rw [norm_iteratedFDeriv_fderiv]

/-- Bundled separate-smoothness predicate matching `OMA.R_mo_315938_R1.H4`. -/
structure SepSmooth (U : Set ℝ) (V : Set Plane) (w : ℝ → Plane → ℝ) : Prop where
  hU : IsOpen U
  hV : IsOpen V
  hcont : ContinuousOn (fun z : ℝ × Plane => w z.1 z.2) (U ×ˢ V)
  hx : ∀ t ∈ U, ContDiffOn ℝ ∞ (w t) V
  ht : ∀ x ∈ V, ContDiffOn ℝ ∞ (fun t => w t x) U
  hbd : ∀ n : ℕ, ∃ C : ℝ, ∀ t ∈ U, ∀ x ∈ V,
    ‖iteratedDeriv n (fun s => w s x) t‖ + ‖iteratedFDeriv ℝ n (w t) x‖ ≤ C

lemma sepSmooth_wt {U : Set ℝ} {V : Set Plane} {w : ℝ → Plane → ℝ}
    (hw : SepSmooth U V w) {t₀ : ℝ} {x₀ : Plane} {δ : ℝ} (hδ : 0 < δ)
    (hUball : Metric.ball t₀ (2 * δ) ⊆ U) (hVball : Metric.ball x₀ (2 * δ) ⊆ V) :
    SepSmooth (Metric.ball t₀ δ) (Metric.ball x₀ δ) (fun t x => deriv (fun s => w s x) t) := by
  have hbdR : ∀ n : ℕ, ∃ C : ℝ, ∀ _ : Unit, ∀ t ∈ U, ∀ x ∈ V,
      ‖iteratedDeriv n (fun s => w s x) t‖ ≤ C := fun n => by
    obtain ⟨C, hC⟩ := hw.hbd n
    exact ⟨C, fun _ t ht x hx => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hC t ht x hx)⟩
  have hbdE : ∀ n : ℕ, ∃ C : ℝ, ∀ _ : Unit, ∀ t ∈ U, ∀ x ∈ V,
      ‖iteratedFDeriv ℝ n (w t) x‖ ≤ C := fun n => by
    obtain ⟨C, hC⟩ := hw.hbd n
    exact ⟨C, fun _ t ht x hx => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hC t ht x hx)⟩
  obtain ⟨hx_cd, hx_bd⟩ := sep_deriv_smooth (α := Unit) (F := fun _ => w)
    hδ hw.hU hw.hV hUball hVball (fun _ => hw.hx) (fun _ => hw.ht) hbdR hbdE
  refine ⟨Metric.isOpen_ball, Metric.isOpen_ball, ?_, fun t ht => hx_cd () t ht, ?_, ?_⟩
  · -- Joint continuity of w_t via uniform convergence of difference quotients
    obtain ⟨A, hA, hRapprox⟩ := richardson_approx 1 le_rfl
    obtain ⟨C2_raw, hC2_raw⟩ := hbdR 2
    set C2 : ℝ := max C2_raw 0
    have hC20 : 0 ≤ C2 := le_max_right _ _
    set hr : ℕ → ℝ := fun r => (δ / 2) * (1 / 2 : ℝ) ^ r
    have hhr_pos : ∀ r, 0 < hr r := fun r => by positivity
    have hhr_le : ∀ r, hr r ≤ δ / 2 := fun r => by
      have h1 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hd2 : 0 ≤ δ / 2 := by linarith
      dsimp only [hr]
      nlinarith
    have htu : TendstoUniformlyOn
        (fun (r : ℕ) (z : ℝ × Plane) => (w (z.1 + hr r) z.2 - w z.1 z.2) / hr r)
        (fun z : ℝ × Plane => deriv (fun s => w s z.2) z.1)
        atTop (Metric.ball t₀ δ ×ˢ Metric.ball x₀ δ) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have htend : Tendsto (fun r : ℕ => A * ((δ / 2) * (1 / 2 : ℝ) ^ r) ^ 1 * C2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun r : ℕ => (1 / 2 : ℝ) ^ r) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 : (fun r : ℕ => A * ((δ / 2) * (1 / 2 : ℝ) ^ r) ^ 1 * C2) =
            fun r => (A * (δ / 2) * C2) * (1 / 2 : ℝ) ^ r := by
          ext r; ring
        rw [h2]
        simpa using h1.const_mul (A * (δ / 2) * C2)
      obtain ⟨R, hRε⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      refine eventually_atTop.mpr ⟨R, fun r hr' z hz => ?_⟩
      have hsub : Icc z.1 (z.1 + hr r) ⊆ U := by
        intro s hs
        apply hUball
        rw [Metric.mem_ball, Real.dist_eq]
        have hz1 := hz.1
        rw [Metric.mem_ball, Real.dist_eq] at hz1
        have hst : |s - z.1| ≤ hr r := by
          rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        have habs : |s - t₀| ≤ |s - z.1| + |z.1 - t₀| := by
          simpa [sub_add_sub_cancel] using abs_add_le (s - z.1) (z.1 - t₀)
        linarith [hhr_le r]
      have hz2V : z.2 ∈ V := hVball (Metric.ball_subset_ball (by linarith) hz.2)
      have herr := hRapprox hw.hU (hhr_pos r) hC20 hsub (hw.ht z.2 hz2V)
        (fun y hy => (hC2_raw () y (hsub hy) z.2 hz2V).trans (le_max_left _ _))
      have hlt := hRε r hr'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      rw [Real.dist_eq, abs_sub_comm]
      exact herr.trans_lt hlt
    refine htu.continuousOn (Frequently.of_forall fun r => ?_)
    have hcont1 : ContinuousOn (fun z : ℝ × Plane => w (z.1 + hr r) z.2)
        (Metric.ball t₀ δ ×ˢ Metric.ball x₀ δ) := by
      refine hw.hcont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn ?_
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      dsimp only
      refine ⟨hUball ?_, hVball (Metric.ball_subset_ball (by linarith) hx)⟩
      rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
      change |t - t₀| < δ at ht
      change |t + hr r - t₀| < 2 * δ
      have habs : |t + hr r - t₀| ≤ |t - t₀| + hr r := by
        calc
          |t + hr r - t₀| = |(t - t₀) + hr r| := by congr 1; ring
          _ ≤ |t - t₀| + |hr r| := abs_add_le _ _
          _ = |t - t₀| + hr r := by rw [abs_of_pos (hhr_pos r)]
      linarith [ht, habs, hhr_le r, hδ]
    have hcont0 : ContinuousOn (fun z : ℝ × Plane => w z.1 z.2)
        (Metric.ball t₀ δ ×ˢ Metric.ball x₀ δ) :=
      hw.hcont.mono (Set.prod_mono ((Metric.ball_subset_ball (by linarith)).trans hUball)
        ((Metric.ball_subset_ball (by linarith)).trans hVball))
    exact (hcont1.sub hcont0).div_const (hr r)
  · intro x hx
    have hxV : x ∈ V := hVball (Metric.ball_subset_ball (by linarith) hx)
    have hsub : Metric.ball t₀ δ ⊆ U := (Metric.ball_subset_ball (by linarith)).trans hUball
    exact ((hw.ht x hxV).deriv_of_isOpen hw.hU infty_add_one_le).mono hsub
  · intro n
    obtain ⟨CR, hCR⟩ := hbdR (n + 1)
    obtain ⟨CE, hCE⟩ := hx_bd n
    refine ⟨CR + CE, fun t ht x hx => ?_⟩
    have htU : t ∈ U := hUball (Metric.ball_subset_ball (by linarith) ht)
    have hxV : x ∈ V := hVball (Metric.ball_subset_ball (by linarith) hx)
    have h1 : ‖iteratedDeriv n (fun s => deriv (fun r => w r x) s) t‖ ≤ CR := by
      rw [← iteratedDeriv_succ']
      exact hCR () t htU x hxV
    exact add_le_add h1 (hCE () t ht x hx)

lemma sepSmooth_wcoord {U : Set ℝ} {V : Set Plane} {w : ℝ → Plane → ℝ}
    (hw : SepSmooth U V w) {t₀ : ℝ} {x₀ : Plane} {δ : ℝ} (hδ : 0 < δ)
    (hUball : Metric.ball t₀ (2 * δ) ⊆ U) (hVball : Metric.ball x₀ (3 * δ) ⊆ V)
    (i : Fin 2) :
    SepSmooth (Metric.ball t₀ δ) (Metric.ball x₀ δ)
      (fun t x => fderiv ℝ (w t) x (Pi.single i 1)) := by
  set e : Plane := Pi.single i (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    simp [e, Pi.norm_single]
  have hshift_sub : ∀ x ∈ Metric.ball x₀ δ, ∀ u ∈ Metric.ball (0 : ℝ) (2 * δ), x + u • e ∈ V := by
    intro x hx u hu
    apply hVball
    rw [Metric.mem_ball] at hx hu ⊢
    rw [dist_zero_right, Real.norm_eq_abs] at hu
    calc
      dist (x + u • e) x₀ = ‖(x - x₀) + u • e‖ := by rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖u • e‖ := norm_add_le _ _
      _ = dist x x₀ + |u| * 1 := by rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, he_norm]
      _ < 3 * δ := by linarith
  have hderiv_eq : ∀ t ∈ U, ∀ x ∈ Metric.ball x₀ δ,
      fderiv ℝ (w t) x e = deriv (fun u : ℝ => w t (x + u • e)) 0 := by
    intro t ht x hx
    have hxV : x ∈ V := hVball (Metric.ball_subset_ball (by linarith) hx)
    have hfd : HasFDerivAt (w t) (fderiv ℝ (w t) x) (x + (0 : ℝ) • e) := by
      simpa using ((hw.hx t ht).contDiffAt (hw.hV.mem_nhds hxV)).differentiableAt (by simp) |>.hasFDerivAt
    have hline : HasDerivAt (fun u : ℝ => x + u • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add x
    have hcomp := hfd.comp_hasDerivAt 0 hline
    exact hcomp.deriv.symm
  set U₁ : Set ℝ := Metric.ball (0 : ℝ) (2 * δ)
  set V₁ : Set ℝ := Metric.ball t₀ (2 * δ)
  set F : Metric.ball x₀ δ → ℝ → ℝ → ℝ := fun x u t => w t (x.1 + u • e)
  have hE1 : ∀ a : Metric.ball x₀ δ, ∀ u ∈ U₁, ContDiffOn ℝ ∞ (F a u) V₁ := by
    intro a u hu
    exact (hw.ht (a.1 + u • e) (hshift_sub a.1 a.2 u hu)).mono hUball
  have hR1 : ∀ a : Metric.ball x₀ δ, ∀ t ∈ V₁, ContDiffOn ℝ ∞ (fun u => F a u t) U₁ := by
    intro a t ht
    refine (hw.hx t (hUball ht)).comp ?_ (fun u hu => hshift_sub a.1 a.2 u hu)
    exact contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)
  have hbdR1 : ∀ n : ℕ, ∃ C : ℝ, ∀ a : Metric.ball x₀ δ, ∀ u ∈ U₁, ∀ t ∈ V₁,
      ‖iteratedDeriv n (fun s => F a s t) u‖ ≤ C := by
    intro n
    obtain ⟨C, hC⟩ := hw.hbd n
    refine ⟨C, fun a u hu t ht => ?_⟩
    have hxu : a.1 + u • e ∈ V := hshift_sub a.1 a.2 u hu
    rw [iteratedDeriv_line_eq hw.hV hxu (hw.hx t (hUball ht)) n]
    have h1 : ‖iteratedFDeriv ℝ n (w t) (a.1 + u • e) (fun _ => e)‖ ≤
        ‖iteratedFDeriv ℝ n (w t) (a.1 + u • e)‖ * ∏ _ : Fin n, ‖e‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    simp only [he_norm, Finset.prod_const_one, mul_one] at h1
    exact h1.trans (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hC t (hUball ht) _ hxu))
  have hbdE1 : ∀ n : ℕ, ∃ C : ℝ, ∀ a : Metric.ball x₀ δ, ∀ u ∈ U₁, ∀ t ∈ V₁,
      ‖iteratedFDeriv ℝ n (F a u) t‖ ≤ C := by
    intro n
    obtain ⟨C, hC⟩ := hw.hbd n
    refine ⟨C, fun a u hu t ht => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hxu : a.1 + u • e ∈ V := hshift_sub a.1 a.2 u hu
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hC t (hUball ht) _ hxu)
  obtain ⟨ht_cd, ht_bd⟩ := sep_deriv_smooth hδ Metric.isOpen_ball Metric.isOpen_ball
    Subset.rfl Subset.rfl hE1 hR1 hbdR1 hbdE1
  have h0ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
  refine ⟨Metric.isOpen_ball, Metric.isOpen_ball, ?_, ?_, ?_, ?_⟩
  · -- Joint continuity via uniform convergence of spatial difference quotients
    obtain ⟨A, hA, hRapprox⟩ := richardson_approx 1 le_rfl
    obtain ⟨C2_raw, hC2_raw⟩ := hbdR1 2
    set C2 : ℝ := max C2_raw 0
    have hC20 : 0 ≤ C2 := le_max_right _ _
    set hr : ℕ → ℝ := fun r => δ * (1 / 2 : ℝ) ^ r
    have hhr_pos : ∀ r, 0 < hr r := fun r => by positivity
    have hhr_le : ∀ r, hr r ≤ δ := fun r => by
      have h1 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have htu : TendstoUniformlyOn
        (fun (r : ℕ) (z : ℝ × Plane) => (w z.1 (z.2 + hr r • e) - w z.1 z.2) / hr r)
        (fun z : ℝ × Plane => fderiv ℝ (w z.1) z.2 e)
        atTop (Metric.ball t₀ δ ×ˢ Metric.ball x₀ δ) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have htend : Tendsto (fun r : ℕ => A * (δ * (1 / 2 : ℝ) ^ r) ^ 1 * C2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun r : ℕ => (1 / 2 : ℝ) ^ r) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 : (fun r : ℕ => A * (δ * (1 / 2 : ℝ) ^ r) ^ 1 * C2) =
            fun r => (A * δ * C2) * (1 / 2 : ℝ) ^ r := by
          ext r; ring
        rw [h2]
        simpa using h1.const_mul (A * δ * C2)
      obtain ⟨R, hRε⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      refine eventually_atTop.mpr ⟨R, fun r hr' z hz => ?_⟩
      have hsub : Icc (0 : ℝ) (0 + hr r) ⊆ U₁ := by
        intro u hu
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hu.1]
        linarith [hu.2, hhr_le r]
      have hz1V1 : z.1 ∈ V₁ := Metric.ball_subset_ball (by linarith) hz.1
      have herr := hRapprox Metric.isOpen_ball (hhr_pos r) hC20 hsub
        (hR1 ⟨z.2, hz.2⟩ z.1 hz1V1)
        (fun y hy => (hC2_raw ⟨z.2, hz.2⟩ y (hsub hy) z.1 hz1V1).trans (le_max_left _ _))
      have hlt := hRε r hr'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      rw [hderiv_eq z.1 (hUball hz1V1) z.2 hz.2, Real.dist_eq, abs_sub_comm]
      have hreq : richardson 0 (hr r) (fun u => F ⟨z.2, hz.2⟩ u z.1) 0 =
          (w z.1 (z.2 + hr r • e) - w z.1 z.2) / hr r := by
        simp [richardson, F]
      rw [← hreq]
      exact herr.trans_lt hlt
    refine htu.continuousOn (Frequently.of_forall fun r => ?_)
    have hcont1 : ContinuousOn (fun z : ℝ × Plane => w z.1 (z.2 + hr r • e))
        (Metric.ball t₀ δ ×ˢ Metric.ball x₀ δ) := by
      refine hw.hcont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn ?_
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      refine ⟨hUball (Metric.ball_subset_ball (by linarith) ht), ?_⟩
      apply hshift_sub x hx (hr r)
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (hhr_pos r)]
      linarith [hhr_le r]
    have hcont0 : ContinuousOn (fun z : ℝ × Plane => w z.1 z.2)
        (Metric.ball t₀ δ ×ˢ Metric.ball x₀ δ) :=
      hw.hcont.mono (Set.prod_mono ((Metric.ball_subset_ball (by linarith)).trans hUball)
        ((Metric.ball_subset_ball (by linarith)).trans hVball))
    exact (hcont1.sub hcont0).div_const (hr r)
  · intro t ht
    have htU : t ∈ U := hUball (Metric.ball_subset_ball (by linarith) ht)
    have hcd_f : ContDiffOn ℝ ∞ (fderiv ℝ (w t)) V :=
      (hw.hx t htU).fderiv_of_isOpen hw.hV infty_add_one_le
    have hcd_e : ContDiffOn ℝ ∞ (fun x => (ContinuousLinearMap.apply ℝ ℝ e) (fderiv ℝ (w t) x)) V :=
      (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp_contDiffOn hcd_f
    exact hcd_e.mono ((Metric.ball_subset_ball (by linarith)).trans hVball)
  · intro x hx
    have hcd_t := ht_cd ⟨x, hx⟩ 0 h0ball
    refine hcd_t.congr fun t ht => ?_
    exact hderiv_eq t (hUball (Metric.ball_subset_ball (by linarith) ht)) x hx
  · intro n
    obtain ⟨Ct, hCt⟩ := ht_bd n
    obtain ⟨Cx, hCx⟩ := hw.hbd (n + 1)
    refine ⟨Ct + Cx, fun t ht x hx => ?_⟩
    have htU : t ∈ U := hUball (Metric.ball_subset_ball (by linarith) ht)
    have hxV : x ∈ V := hVball (Metric.ball_subset_ball (by linarith) hx)
    have h1 : ‖iteratedDeriv n (fun s => fderiv ℝ (w s) x e) t‖ ≤ Ct := by
      have hev : (fun s => fderiv ℝ (w s) x e) =ᶠ[𝓝 t]
          fun s => deriv (fun u => F ⟨x, hx⟩ u s) 0 := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball t₀ δ, Metric.isOpen_ball.mem_nhds ht, fun s hs => ?_⟩
        exact hderiv_eq s (hUball (Metric.ball_subset_ball (by linarith) hs)) x hx
      rw [hev.iteratedDeriv_eq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hCt ⟨x, hx⟩ 0 h0ball t ht
    have h2 : ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ (w t) y e) x‖ ≤ Cx := by
      have hle := norm_iteratedFDeriv_fderiv_apply (v := e) hw.hV hxV (hw.hx t htU) n
      rw [he_norm, one_mul] at hle
      exact hle.trans (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hCx t htU x hxV))
    exact add_le_add h1 h2

/-! ### Part 6: Joint `HasFDerivAt` from continuous partial derivatives and induction on `n` -/

/-- The candidate total derivative `L (t, x)` built from `w_t`, `w_{x₀}`, `w_{x₁}`. -/
noncomputable def totalDerivMap (w : ℝ → Plane → ℝ) (z : ℝ × Plane) : (ℝ × Plane) →L[ℝ] ℝ :=
  (deriv (fun s => w s z.2) z.1) • ContinuousLinearMap.fst ℝ ℝ Plane +
  (fderiv ℝ (w z.1) z.2 (Pi.single 0 1)) •
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) +
  (fderiv ℝ (w z.1) z.2 (Pi.single 1 1)) •
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ Plane))

lemma plane_decomp (v : Plane) :
    v = v 0 • Pi.single (0 : Fin 2) (1 : ℝ) + v 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
  ext j
  fin_cases j <;> simp

lemma totalDerivMap_apply (w : ℝ → Plane → ℝ) (t : ℝ) (x : Plane) (dt : ℝ) (dx : Plane) :
    totalDerivMap w (t, x) (dt, dx) =
      dt * deriv (fun s => w s x) t + fderiv ℝ (w t) x dx := by
  have hdx : fderiv ℝ (w t) x dx =
      dx 0 * fderiv ℝ (w t) x (Pi.single (0 : Fin 2) (1 : ℝ)) +
      dx 1 * fderiv ℝ (w t) x (Pi.single (1 : Fin 2) (1 : ℝ)) := by
    conv_lhs => rw [plane_decomp dx]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hdx]
  simp [totalDerivMap]
  ring

lemma hasFDerivAt_uncurry {U : Set ℝ} {V : Set Plane} {w : ℝ → Plane → ℝ}
    (hw : SepSmooth U V w)
    (hwt_cont : ContinuousOn (fun z : ℝ × Plane => deriv (fun s => w s z.2) z.1) (U ×ˢ V))
    {t : ℝ} {x : Plane} (ht : t ∈ U) (hx : x ∈ V) :
    HasFDerivAt (fun z : ℝ × Plane => w z.1 z.2) (totalDerivMap w (t, x)) (t, x) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set c2 : ℝ := c / 2
  have hc2 : 0 < c2 := half_pos hc
  -- Step 1: spatial differentiability of w t at x
  have hfd_x : HasFDerivAt (w t) (fderiv ℝ (w t) x) x :=
    ((hw.hx t ht).contDiffAt (hw.hV.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
  have hx_lo := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfd_x)) hc2
  -- Step 2: continuity of w_t at (t, x) and open neighborhoods
  have hwt_at : ContinuousAt (fun z : ℝ × Plane => deriv (fun s => w s z.2) z.1) (t, x) :=
    hwt_cont.continuousAt ((hw.hU.prod hw.hV).mem_nhds ⟨ht, hx⟩)
  obtain ⟨r₁, hr₁, hballU⟩ := Metric.isOpen_iff.mp hw.hU t ht
  obtain ⟨r₂, hr₂, hballV⟩ := Metric.isOpen_iff.mp hw.hV x hx
  obtain ⟨r₃, hr₃, hwt_close⟩ := Metric.continuousAt_iff.mp hwt_at c2 hc2
  obtain ⟨r₄, hr₄, hx_close⟩ := Metric.eventually_nhds_iff.mp hx_lo
  set r : ℝ := min (min r₁ r₂) (min r₃ r₄)
  have hr : 0 < r := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun p hp => ?_⟩
  rw [dist_zero_right] at hp
  have hp1 : ‖p.1‖ < r := (norm_fst_le p).trans_lt hp
  have hp2 : ‖p.2‖ < r := (norm_snd_le p).trans_lt hp
  have hr_r1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_r2 : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr_r3 : r ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_r4 : r ≤ r₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hxp2V : x + p.2 ∈ V := by
    apply hballV
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hp2.trans_le hr_r2
  have hterm2 : ‖w t (x + p.2) - w t x - fderiv ℝ (w t) x p.2‖ ≤ c2 * ‖p.2‖ :=
    hx_close (by rw [dist_zero_right]; exact hp2.trans_le hr_r4)
  have hterm1 : ‖w (t + p.1) (x + p.2) - w t (x + p.2) - p.1 * deriv (fun s => w s x) t‖ ≤
      c2 * ‖p.1‖ := by
    by_cases h0 : p.1 = 0
    · simp [h0]
    · have hseg : ∀ s ∈ Icc (min t (t + p.1)) (max t (t + p.1)), s ∈ U := by
        intro s hs
        apply hballU
        rw [Metric.mem_ball, Real.dist_eq]
        have habs : |s - t| ≤ |p.1| := by
          rcases le_total t (t + p.1) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hs
            rw [abs_le]; constructor <;> linarith [hs.1, hs.2, le_abs_self p.1, neg_abs_le p.1]
          · rw [min_eq_right hle, max_eq_left hle] at hs
            rw [abs_le]; constructor <;> linarith [hs.1, hs.2, le_abs_self p.1, neg_abs_le p.1]
        have hp1' : |p.1| < r₁ := by simpa [Real.norm_eq_abs] using hp1.trans_le hr_r1
        linarith
      have hcd_seg : ∀ s ∈ Icc (min t (t + p.1)) (max t (t + p.1)),
          HasDerivAt (fun u => w u (x + p.2)) (deriv (fun u => w u (x + p.2)) s) s := fun s hs =>
        ((hw.ht (x + p.2) hxp2V).contDiffAt (hw.hU.mem_nhds (hseg s hs))).differentiableAt
          (by simp) |>.hasDerivAt
      have hex_xi : ∃ ξ ∈ Icc (min t (t + p.1)) (max t (t + p.1)),
          w (t + p.1) (x + p.2) - w t (x + p.2) = p.1 * deriv (fun u => w u (x + p.2)) ξ := by
        rcases lt_or_gt_of_ne h0 with hneg | hpos
        · have hlt : t + p.1 < t := by linarith
          have hmin : min t (t + p.1) = t + p.1 := min_eq_right hlt.le
          have hmax : max t (t + p.1) = t := max_eq_left hlt.le
          have hcont : ContinuousOn (fun u => w u (x + p.2)) (Icc (t + p.1) t) := fun s hs =>
            (hcd_seg s (by rwa [hmin, hmax])).continuousAt.continuousWithinAt
          obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun u => w u (x + p.2))
            (fun s => deriv (fun u => w u (x + p.2)) s) hlt hcont
            (fun s hs => hcd_seg s (by rw [hmin, hmax]; exact Ioo_subset_Icc_self hs))
          refine ⟨ξ, by rw [hmin, hmax]; exact Ioo_subset_Icc_self hξ, ?_⟩
          have hsub : t - (t + p.1) = -p.1 := by ring
          rw [hsub] at hξeq
          have hne : -p.1 ≠ 0 := by linarith
          have h1 : w t (x + p.2) - w (t + p.1) (x + p.2) =
              (-p.1) * deriv (fun u => w u (x + p.2)) ξ := by
            rw [hξeq]; field_simp [hne]
          linarith
        · have hlt : t < t + p.1 := by linarith
          have hmin : min t (t + p.1) = t := min_eq_left hlt.le
          have hmax : max t (t + p.1) = t + p.1 := max_eq_right hlt.le
          have hcont : ContinuousOn (fun u => w u (x + p.2)) (Icc t (t + p.1)) := fun s hs =>
            (hcd_seg s (by rwa [hmin, hmax])).continuousAt.continuousWithinAt
          obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun u => w u (x + p.2))
            (fun s => deriv (fun u => w u (x + p.2)) s) hlt hcont
            (fun s hs => hcd_seg s (by rw [hmin, hmax]; exact Ioo_subset_Icc_self hs))
          refine ⟨ξ, by rw [hmin, hmax]; exact Ioo_subset_Icc_self hξ, ?_⟩
          have hsub : t + p.1 - t = p.1 := by ring
          rw [hsub] at hξeq
          rw [hξeq]; field_simp [hpos.ne']
      obtain ⟨ξ, hξ, hξeq⟩ := hex_xi
      have hξ_dist : dist (ξ, x + p.2) (t, x) < r₃ := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · rw [Real.dist_eq]
          have habs : |ξ - t| ≤ |p.1| := by
            rcases le_total t (t + p.1) with hle | hle
            · rw [min_eq_left hle, max_eq_right hle] at hξ
              rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, le_abs_self p.1, neg_abs_le p.1]
            · rw [min_eq_right hle, max_eq_left hle] at hξ
              rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, le_abs_self p.1, neg_abs_le p.1]
          have hp1' : |p.1| < r₃ := by simpa [Real.norm_eq_abs] using hp1.trans_le hr_r3
          linarith
        · rw [dist_eq_norm, add_sub_cancel_left]
          exact hp2.trans_le hr_r3
      have hclose := hwt_close hξ_dist
      rw [Real.dist_eq] at hclose
      rw [hξeq, ← mul_sub, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      calc
        |p.1| * |deriv (fun u => w u (x + p.2)) ξ - deriv (fun u => w u x) t|
            ≤ |p.1| * c2 := mul_le_mul_of_nonneg_left hclose.le (abs_nonneg _)
        _ = c2 * |p.1| := mul_comm _ _
  have hdecomp :
      w (t + p.1) (x + p.2) - w t x - totalDerivMap w (t, x) p =
      (w (t + p.1) (x + p.2) - w t (x + p.2) - p.1 * deriv (fun s => w s x) t) +
      (w t (x + p.2) - w t x - fderiv ℝ (w t) x p.2) := by
    have hL : totalDerivMap w (t, x) p =
        p.1 * deriv (fun s => w s x) t + fderiv ℝ (w t) x p.2 := by
      simpa using totalDerivMap_apply w t x p.1 p.2
    rw [hL]
    ring
  change ‖w (t + p.1) (x + p.2) - w t x - totalDerivMap w (t, x) p‖ ≤ c * ‖p‖
  rw [hdecomp]
  calc
    ‖(w (t + p.1) (x + p.2) - w t (x + p.2) - p.1 * deriv (fun s => w s x) t) +
        (w t (x + p.2) - w t x - fderiv ℝ (w t) x p.2)‖
        ≤ ‖w (t + p.1) (x + p.2) - w t (x + p.2) - p.1 * deriv (fun s => w s x) t‖ +
            ‖w t (x + p.2) - w t x - fderiv ℝ (w t) x p.2‖ := norm_add_le _ _
    _ ≤ c2 * ‖p.1‖ + c2 * ‖p.2‖ := add_le_add hterm1 hterm2
    _ ≤ c2 * ‖p‖ + c2 * ‖p‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le p) hc2.le)
            (mul_le_mul_of_nonneg_left (norm_snd_le p) hc2.le)
    _ = c * ‖p‖ := by dsimp [c2]; ring

/-- Induction on regularity order `n : ℕ`: `SepSmooth` implies `ContDiffAt ℝ n` everywhere. -/
lemma sepSmooth_contDiffAt : ∀ (n : ℕ) {U : Set ℝ} {V : Set Plane} {w : ℝ → Plane → ℝ},
    SepSmooth U V w → ∀ {t₀ : ℝ} {x₀ : Plane}, t₀ ∈ U → x₀ ∈ V →
      ContDiffAt ℝ n (fun z : ℝ × Plane => w z.1 z.2) (t₀, x₀)
  | 0, _, _, _, hw, _, _, ht₀, hx₀ => by
    simp only [Nat.cast_zero, contDiffAt_zero]
    exact ⟨_, (hw.hU.prod hw.hV).mem_nhds ⟨ht₀, hx₀⟩, hw.hcont⟩
  | n + 1, U, V, w, hw, t₀, x₀, ht₀, hx₀ => by
    obtain ⟨r₁, hr₁, hballU⟩ := Metric.isOpen_iff.mp hw.hU t₀ ht₀
    obtain ⟨r₂, hr₂, hballV⟩ := Metric.isOpen_iff.mp hw.hV x₀ hx₀
    set δ : ℝ := min (r₁ / 3) (r₂ / 4)
    have hδ : 0 < δ := by positivity
    have hU2 : Metric.ball t₀ (2 * δ) ⊆ U :=
      (Metric.ball_subset_ball (by
        have : δ ≤ r₁ / 3 := min_le_left _ _
        linarith)).trans hballU
    have hV3 : Metric.ball x₀ (3 * δ) ⊆ V :=
      (Metric.ball_subset_ball (by
        have : δ ≤ r₂ / 4 := min_le_right _ _
        linarith)).trans hballV
    have hV2 : Metric.ball x₀ (2 * δ) ⊆ V :=
      (Metric.ball_subset_ball (by linarith)).trans hV3
    have hwt := sepSmooth_wt hw hδ hU2 hV2
    have hw0 := sepSmooth_wcoord hw hδ hU2 hV3 0
    have hw1 := sepSmooth_wcoord hw hδ hU2 hV3 1
    have hwt_cd : ContDiffAt ℝ n (fun z : ℝ × Plane => deriv (fun s => w s z.2) z.1) (t₀, x₀) :=
      sepSmooth_contDiffAt n hwt (Metric.mem_ball_self hδ) (Metric.mem_ball_self hδ)
    have hw0_cd : ContDiffAt ℝ n
        (fun z : ℝ × Plane => fderiv ℝ (w z.1) z.2 (Pi.single 0 1)) (t₀, x₀) :=
      sepSmooth_contDiffAt n hw0 (Metric.mem_ball_self hδ) (Metric.mem_ball_self hδ)
    have hw1_cd : ContDiffAt ℝ n
        (fun z : ℝ × Plane => fderiv ℝ (w z.1) z.2 (Pi.single 1 1)) (t₀, x₀) :=
      sepSmooth_contDiffAt n hw1 (Metric.mem_ball_self hδ) (Metric.mem_ball_self hδ)
    have hL_cd : ContDiffAt ℝ n (totalDerivMap w) (t₀, x₀) := by
      unfold totalDerivMap
      exact ((hwt_cd.smul contDiffAt_const).add (hw0_cd.smul contDiffAt_const)).add
        (hw1_cd.smul contDiffAt_const)
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨totalDerivMap w, ⟨Metric.ball t₀ δ ×ˢ Metric.ball x₀ δ, ?_, ?_⟩, hL_cd⟩
    · exact (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩
    · rintro ⟨t, x⟩ ⟨ht, hx⟩
      have hw_loc : SepSmooth (Metric.ball t₀ δ) (Metric.ball x₀ δ) w :=
        ⟨Metric.isOpen_ball, Metric.isOpen_ball,
          hw.hcont.mono (Set.prod_mono ((Metric.ball_subset_ball (by linarith)).trans hU2)
            ((Metric.ball_subset_ball (by linarith)).trans hV2)),
          fun s hs => (hw.hx s (hU2 (Metric.ball_subset_ball (by linarith) hs))).mono
            ((Metric.ball_subset_ball (by linarith)).trans hV2),
          fun y hy => (hw.ht y (hV2 (Metric.ball_subset_ball (by linarith) hy))).mono
            ((Metric.ball_subset_ball (by linarith)).trans hU2),
          fun k => by
            obtain ⟨C, hC⟩ := hw.hbd k
            exact ⟨C, fun s hs y hy =>
              hC s (hU2 (Metric.ball_subset_ball (by linarith) hs))
                y (hV2 (Metric.ball_subset_ball (by linarith) hy))⟩⟩
      exact hasFDerivAt_uncurry hw_loc hwt.hcont ht hx

end OMA.P_mo_315938_R1_H4

open scoped ContDiff in
theorem OMA.solution : OMA.R_mo_315938_R1.H4 := by
  intro U V w hU hV hcont hx ht hbd
  have hw : OMA.P_mo_315938_R1_H4.SepSmooth U V w := ⟨hU, hV, hcont, hx, ht, hbd⟩
  rintro ⟨t, x⟩ ⟨ht', hx'⟩
  have hinf : ContDiffAt ℝ ∞ (fun z : ℝ × OMA.S_mo_315938.Plane => w z.1 z.2) (t, x) := by
    rw [contDiffAt_infty]
    intro n
    exact OMA.P_mo_315938_R1_H4.sepSmooth_contDiffAt n hw ht' hx'
  exact hinf.contDiffWithinAt

