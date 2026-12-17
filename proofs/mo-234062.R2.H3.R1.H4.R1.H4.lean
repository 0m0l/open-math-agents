import OMAReductions.R_mo_234062_R2_H3_R1_H4_R1

/-! # mo-234062.R2.H3.R1.H4.R1.H4 — the path-cell condition for every m ≥ 30001 (analytic tail)

By-hand tail lemma (dossier wDH10.3, H4-form wDH10.9; Lean proof wDG run 16, 9 Dec 2026). Write τ = b − a, α = A(b), λ = mα.
DD branch when 8m ≤ exp(τG), G = m/2 − (m/2 + 1/4)(√(1+α²) − α) − 0.08/λ (all Y_k(b) + e_k(b) ≤ m/2 − G, cosh(x − G) ≤ 2e^{−G}cosh x).
Otherwise τG < log(8m) and the two Jensen budgets hold with: α < 1/2: Vm_k = V_k(a) (V antitone in u), lo_k = max(0, (m/2)n_k(A(a)) − 0.08/λ),
(Pa) from J ≥ N m J̃ (Riemann sums by mean-value telescoping: Σ(1−κ)/R ≤ m(arsinh(1/α) − √(α²+1) + α), Σ1/(a²+κ²) ≤ 2m/a),
(Pb) from K ≥ χ'(B)·D − τ²Σe² (convexity of χ), s²e^{−s} ≤ 4/e² and a geometric tail; α ≥ 1/2: Vm = m/8 + 0.08, lo = 0, χ convex at z = (2/3)(m/2+1/4).
Numeric inputs: λ⁴ ≥ 208m/2025 (outer condition), log²(8m) ≤ 0.0052m, log³(8m) ≤ 0.064m (m ≥ 30001), A(a) ≤ 3.0613α (α ≤ 1/10) or ≤ 1.2091α. -/

open Real Finset

namespace WDG234T

/-! ### Part 1 (wDG run 16): generic sums, mean-value telescoping, sqrt facts, numeric constants -/

set_option maxHeartbeats 1000000 in
lemma tele (g : ℕ → ℝ) : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Ico 1 m, (g k - g (k + 1)) = g 1 - g m := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with h | h
    · have : n = 0 := by omega
      subst this; simp
    · rw [Finset.sum_Ico_succ_top h, ih h]; ring

/- `Σ_{k=1}^{m-1} 1/(a² + (k/m)²) ≤ 2m/a` (telescoping, `(c+k)² ≤ 2(c²+k²)`). -/
set_option maxHeartbeats 1000000 in
lemma sum_inv_sq_le (m : ℕ) (a : ℝ) (ha : 0 < a) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico 1 m, 1 / (a ^ 2 + ((k : ℝ) / m) ^ 2) ≤ 2 * (m : ℝ) / a := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  set M : ℝ := (m : ℝ) with hMdef
  have hc : 0 < M * a := mul_pos hM ha
  set g : ℕ → ℝ := fun j => 1 / (M * a + (j : ℝ) - 1) with hg
  have key : ∀ k ∈ Finset.Ico 1 m, 1 / (a ^ 2 + ((k : ℝ) / M) ^ 2) ≤ 2 * M ^ 2 * (g k - g (k + 1)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have h1 : 0 < M * a + (k : ℝ) - 1 := by linarith
    have h2 : 0 < M * a + (k : ℝ) := by linarith
    have e1 : 1 / (a ^ 2 + ((k : ℝ) / M) ^ 2) = M ^ 2 / ((M * a) ^ 2 + (k : ℝ) ^ 2) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; field_simp <;> ring_nf
    have e2 : g k - g (k + 1) = 1 / ((M * a + (k : ℝ) - 1) * (M * a + (k : ℝ))) := by
      simp only [hg]; push_cast
      rw [show M * a + ((k : ℝ) + 1) - 1 = M * a + (k : ℝ) by ring, div_sub_div _ _ h1.ne' h2.ne']
      congr 1; ring
    rw [e1, e2, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (M * a + (k : ℝ) - 1) * (M * a + (k : ℝ)) ≤ 2 * ((M * a) ^ 2 + (k : ℝ) ^ 2) := by
      nlinarith [sq_nonneg (M * a - (k : ℝ))]
    nlinarith [sq_nonneg M]
  calc ∑ k ∈ Finset.Ico 1 m, 1 / (a ^ 2 + ((k : ℝ) / M) ^ 2)
      ≤ ∑ k ∈ Finset.Ico 1 m, 2 * M ^ 2 * (g k - g (k + 1)) := Finset.sum_le_sum key
    _ = 2 * M ^ 2 * (g 1 - g m) := by rw [← Finset.mul_sum, tele g m hm]
    _ ≤ 2 * M ^ 2 * g 1 := by
        have : 0 ≤ g m := by
          simp only [hg]; apply div_nonneg zero_le_one
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          rw [← hMdef]; nlinarith
        nlinarith [sq_nonneg M]
    _ = 2 * M / a := by simp only [hg]; push_cast; field_simp <;> ring_nf

/- one mean-value step for a function with antitone derivative on `[x,y]`. -/
set_option maxHeartbeats 1000000 in
lemma mvt_step {F f : ℝ → ℝ} {x y : ℝ} (hxy : x < y) (hF : ∀ t, HasDerivAt F (f t) t)
    (hf : ∀ t ∈ Set.Icc x y, f y ≤ f t) : f y * (y - x) ≤ F y - F x := by
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope F f hxy
    (fun t _ => (hF t).continuousAt.continuousWithinAt) (fun t _ => hF t)
  have h1 := hf c ⟨hc.1.le, hc.2.le⟩
  have hyx : 0 < y - x := by linarith
  have : F y - F x = f c * (y - x) := by rw [hc']; field_simp
  rw [this]; exact mul_le_mul_of_nonneg_right h1 hyx.le

/- Riemann-sum bound through an antiderivative: `Σ_{k=1}^{m-1} f(k/m) ≤ m (F 1 − F 0)` for `f ≥ 0`
antitone on `[0,1]` with `F' = f`. -/
set_option maxHeartbeats 1000000 in
lemma sum_le_antideriv (m : ℕ) (hm : 1 ≤ m) {F f : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (f t) t)
    (hanti : ∀ t s, 0 ≤ t → t ≤ s → s ≤ 1 → f s ≤ f t) (hf0 : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ f t) :
    ∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / m) ≤ (m : ℝ) * (F 1 - F 0) := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  set M : ℝ := (m : ℝ) with hMdef
  have step : ∀ k : ℕ, 1 ≤ k → k ≤ m → f ((k : ℝ) / M) * (1 / M) ≤ F ((k : ℝ) / M) - F (((k : ℝ) - 1) / M) := by
    intro k hk1 hkm
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkm' : (k : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hkm
    have hlt : ((k : ℝ) - 1) / M < (k : ℝ) / M := by
      apply div_lt_div_of_pos_right _ hM; linarith
    have h := mvt_step hlt hF (by
      intro t ht
      apply hanti t _ _ ht.2 _
      · have : 0 ≤ ((k : ℝ) - 1) / M := div_nonneg (by linarith) hM.le
        linarith [ht.1]
      · rw [div_le_one hM]; exact hkm')
    have e : (k : ℝ) / M - ((k : ℝ) - 1) / M = 1 / M := by field_simp <;> ring_nf
    rw [e] at h; exact h
  set g : ℕ → ℝ := fun j => -F (((j : ℝ) - 1) / M) with hg
  have hsum : ∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / M) * (1 / M) ≤ ∑ k ∈ Finset.Ico 1 m, (g k - g (k + 1)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk := Finset.mem_Ico.mp hk
    have := step k hk.1 hk.2.le
    simp only [hg]; push_cast
    have e : ((k : ℝ) + 1 - 1) = (k : ℝ) := by ring
    rw [e]; linarith
  rw [tele g m hm] at hsum
  have hlast := step m hm le_rfl
  have eM : (m : ℝ) / M = 1 := by rw [hMdef, div_self hM.ne']
  have hf1 : 0 ≤ f 1 := hf0 1 zero_le_one le_rfl
  simp only [hg] at hsum
  have e0 : (((1 : ℕ) : ℝ) - 1) / M = 0 := by simp
  rw [e0] at hsum
  rw [eM] at hlast
  have hs2 : (∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / M)) * (1 / M) ≤ F 1 - F 0 := by
    rw [Finset.sum_mul]
    have : 0 ≤ f 1 * (1 / M) := mul_nonneg hf1 (by positivity)
    linarith
  rw [mul_one_div, div_le_iff₀ hM] at hs2
  linarith

/- the integral of `(1 − x)/√(α²+x²)` as a Riemann bound (antiderivative `arsinh(x/α) − √(α²+x²)`). -/
set_option maxHeartbeats 1000000 in
lemma sum_oneminus_le (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (hα : 0 < α) :
    ∑ k ∈ Finset.Ico 1 m, (1 - (k : ℝ) / m) / Real.sqrt (α ^ 2 + ((k : ℝ) / m) ^ 2) ≤
      (m : ℝ) * (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α) := by
  have hpos : ∀ t : ℝ, 0 < α ^ 2 + t ^ 2 := fun t => by positivity
  have hF : ∀ t, HasDerivAt (fun x => Real.arsinh (x / α) - Real.sqrt (α ^ 2 + x ^ 2))
      ((1 - t) / Real.sqrt (α ^ 2 + t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x => Real.arsinh (x / α)) ((Real.sqrt (1 + (t / α) ^ 2))⁻¹ • (1 / α)) t :=
      ((hasDerivAt_id' t).div_const α).arsinh
    have h0 : HasDerivAt (fun x => α ^ 2 + x ^ 2) (2 * t) t :=
      ((hasDerivAt_pow 2 t).const_add (α ^ 2)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun x => Real.sqrt (α ^ 2 + x ^ 2)) ((2 * t) / (2 * Real.sqrt (α ^ 2 + t ^ 2))) t :=
      h0.sqrt (hpos t).ne'
    refine (h1.sub h2).congr_deriv ?_
    have hS : 0 < Real.sqrt (α ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (hpos t)
    have hrel : α * Real.sqrt (1 + (t / α) ^ 2) = Real.sqrt (α ^ 2 + t ^ 2) := by
      have e : α ^ 2 + t ^ 2 = (α * Real.sqrt (1 + (t / α) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
      rw [e, Real.sqrt_sq (by positivity)]
    have hS1 : Real.sqrt (1 + (t / α) ^ 2) = Real.sqrt (α ^ 2 + t ^ 2) / α := by
      rw [← hrel]; field_simp
    rw [smul_eq_mul, hS1]
    field_simp <;> ring_nf
  have := sum_le_antideriv m hm hF (fun t s ht hts hs1 => by
      have hSt : 0 < Real.sqrt (α ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (hpos t)
      have hle : Real.sqrt (α ^ 2 + t ^ 2) ≤ Real.sqrt (α ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      calc (1 - s) / Real.sqrt (α ^ 2 + s ^ 2) ≤ (1 - s) / Real.sqrt (α ^ 2 + t ^ 2) :=
            div_le_div_of_nonneg_left (by linarith) hSt hle
        _ ≤ (1 - t) / Real.sqrt (α ^ 2 + t ^ 2) := div_le_div_of_nonneg_right (by linarith) hSt.le)
    (fun t _ ht1 => div_nonneg (by linarith) (Real.sqrt_nonneg _))
  simp only [div_one, zero_div, Real.arsinh_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at this
  rw [Real.sqrt_sq hα.le] at this
  linarith

/- geometric tail: `Σ_{k=1}^{m-1} exp(−s(m−k)) ≤ 1/s`. -/
set_option maxHeartbeats 1000000 in
lemma sum_exp_le (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (hs : 0 < s) :
    ∑ k ∈ Finset.Ico 1 m, Real.exp (-(s * ((m : ℝ) - k))) ≤ 1 / s := by
  set g : ℕ → ℝ := fun j => Real.exp (-(s * ((m : ℝ) - j))) with hg
  have key : ∀ k ∈ Finset.Ico 1 m, Real.exp (-(s * ((m : ℝ) - k))) ≤ (1 / s) * (g (k + 1) - g k) := by
    intro k _
    simp only [hg]; push_cast
    have e : -(s * ((m : ℝ) - ((k : ℝ) + 1))) = -(s * ((m : ℝ) - k)) + s := by ring
    rw [e, Real.exp_add]
    set E := Real.exp (-(s * ((m : ℝ) - k))) with hE
    have h1 := Real.add_one_le_exp s
    have hp : 0 < E := Real.exp_pos _
    have key2 : E * s ≤ E * Real.exp s - E := by nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
    calc E = (E * s) / s := by field_simp
      _ ≤ (E * Real.exp s - E) / s := div_le_div_of_nonneg_right key2 hs.le
      _ = 1 / s * (E * Real.exp s - E) := by ring
  have tel : ∑ k ∈ Finset.Ico 1 m, (g (k + 1) - g k) = g m - g 1 := by
    have := tele (fun j => -g j) m hm
    simp only [neg_sub_neg] at this
    linarith [this]
  calc ∑ k ∈ Finset.Ico 1 m, Real.exp (-(s * ((m : ℝ) - k)))
      ≤ ∑ k ∈ Finset.Ico 1 m, (1 / s) * (g (k + 1) - g k) := Finset.sum_le_sum key
    _ = (1 / s) * (g m - g 1) := by rw [← Finset.mul_sum, tel]
    _ ≤ 1 / s := by
        have h1 : 0 ≤ g 1 := (Real.exp_pos _).le
        have h2 : g m = 1 := by simp [hg]
        rw [h2]
        have : 0 < 1 / s := by positivity
        nlinarith

/- `s² ≤ (4/e²)·e^s` for `s ≥ 0` (i.e. `s² e^{−s} ≤ 4/e²`). -/
set_option maxHeartbeats 1000000 in
lemma sq_le_exp (s : ℝ) (hs : 0 ≤ s) : s ^ 2 ≤ 4 / Real.exp 1 ^ 2 * Real.exp s := by
  have h1 := Real.add_one_le_exp (s / 2 - 1)
  have e : Real.exp (s / 2 - 1) = Real.exp (s / 2) / Real.exp 1 := by rw [Real.exp_sub]
  rw [e] at h1
  have he := Real.exp_pos 1
  have h2 : s / 2 * Real.exp 1 ≤ Real.exp (s / 2) := by
    rw [le_div_iff₀ he] at h1; nlinarith
  have h3 : Real.exp s = Real.exp (s / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [h3]
  have h4 : (s / 2 * Real.exp 1) ^ 2 ≤ Real.exp (s / 2) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) h2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

set_option maxHeartbeats 1000000 in
lemma exp1_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9

/- `exp (12.4) ≥ 240008`, i.e. `log (8·30001) ≤ 12.4`. -/
set_option maxHeartbeats 1000000 in
lemma exp_124 : (240008 : ℝ) ≤ Real.exp 12.4 := by
  have e : (12.4 : ℝ) = 12 + 0.4 := by norm_num
  rw [e, Real.exp_add]
  have h12 : (2.7182818283 : ℝ) ^ 12 ≤ Real.exp 12 := by
    have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 12
    rw [Real.exp_one_pow] at this; exact_mod_cast this
  have h04 : (1.48 : ℝ) ≤ Real.exp 0.4 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.4 by norm_num)
    norm_num at this ⊢; linarith
  calc (240008 : ℝ) ≤ 2.7182818283 ^ 12 * 1.48 := by norm_num
    _ ≤ Real.exp 12 * Real.exp 0.4 := mul_le_mul h12 h04 (by norm_num) (Real.exp_pos _).le

/- `log (8 m)² ≤ 0.0052 m`, `log (8 m)³ ≤ 0.064 m` and `12 ≤ log (8m)` for `m ≥ 30001`. -/
set_option maxHeartbeats 1000000 in
lemma logL_bounds (M : ℝ) (hM : 30001 ≤ M) :
    Real.log (8 * M) ^ 2 ≤ 0.0052 * M ∧ Real.log (8 * M) ^ 3 ≤ 0.064 * M ∧ 12 ≤ Real.log (8 * M) := by
  have hpos : 0 < 8 * M := by linarith
  have hexpL : Real.exp (Real.log (8 * M)) = 8 * M := Real.exp_log hpos
  have hL0le : Real.log 240008 ≤ 12.4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_124
  have hL0ge : 12 ≤ Real.log 240008 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 12
    rw [Real.exp_one_pow] at h
    have h' : Real.exp 12 ≤ (2.7182818286 : ℝ) ^ 12 := by exact_mod_cast h
    linarith [show (2.7182818286 : ℝ) ^ 12 ≤ 240008 by norm_num]
  have hLL0 : Real.log 240008 ≤ Real.log (8 * M) := Real.log_le_log (by norm_num) (by linarith)
  set L := Real.log (8 * M) with hL
  set L0 := Real.log 240008 with hL0
  set d := L - L0 with hd
  have hd0 : 0 ≤ d := by linarith
  have hexp0 : Real.exp L0 = 240008 := Real.exp_log (by norm_num)
  have hexpd : (1 + d / 3) ^ 3 ≤ Real.exp d := by
    have h := Real.add_one_le_exp (d / 3)
    have h3 := pow_le_pow_left₀ (by positivity) h 3
    rw [← Real.exp_nat_mul] at h3
    have e : ((3 : ℕ) : ℝ) * (d / 3) = d := by push_cast; ring
    rw [e] at h3; linarith
  have hM8 : 8 * M = 240008 * Real.exp d := by
    rw [← hexpL, ← hexp0, ← Real.exp_add, hd]; ring_nf
  have hLs : L = L0 + d := by rw [hd]; ring
  refine ⟨?_, ?_, by linarith⟩
  · rw [hLs]
    nlinarith [mul_nonneg hd0 hd0, mul_nonneg (mul_nonneg hd0 hd0) hd0]
  · rw [hLs]
    have hL0n : 0 ≤ L0 := by linarith
    have hq2 : L0 ^ 2 ≤ 153.76 := by nlinarith
    have hq3 : L0 ^ 3 ≤ 1906.624 := by nlinarith
    have e : (L0 + d) ^ 3 = L0 ^ 3 + 3 * L0 ^ 2 * d + 3 * L0 * d ^ 2 + d ^ 3 := by ring
    have i1 : 3 * L0 ^ 2 * d ≤ 3 * 153.76 * d := by nlinarith
    have i2 : 3 * L0 * d ^ 2 ≤ 3 * 12.4 * d ^ 2 := by nlinarith [sq_nonneg d]
    have i3 : 0.064 * M = 0.008 * (240008 * Real.exp d) := by linarith
    have i4 : 0.008 * (240008 * (1 + d / 3) ^ 3) ≤ 0.008 * (240008 * Real.exp d) := by nlinarith
    have e2 : 0.008 * (240008 * (1 + d / 3) ^ 3) = 1920.064 * (1 + d + d ^ 2 / 3 + d ^ 3 / 27) := by ring
    nlinarith [pow_nonneg hd0 3, sq_nonneg d]

/- `sinh (a/2) = sinh (b/2) e^{−(b−a)/2} − e^{−b/2} sinh ((b−a)/2)`. -/
set_option maxHeartbeats 1000000 in
lemma sinh_shift (a b : ℝ) :
    Real.sinh (a / 2) = Real.sinh (b / 2) * Real.exp (-((b - a) / 2)) - Real.exp (-(b / 2)) * Real.sinh ((b - a) / 2) := by
  have e : a / 2 = b / 2 - (b - a) / 2 := by ring
  rw [e, Real.sinh_sub]
  have h1 := Real.cosh_sub_sinh (b / 2)
  have h2 := Real.cosh_sub_sinh ((b - a) / 2)
  have : Real.cosh (b / 2) = Real.sinh (b / 2) + Real.exp (-(b / 2)) := by linarith
  rw [this, ← h2]
  ring_nf

set_option maxHeartbeats 1000000 in
lemma two_sinh_exp_le (x : ℝ) : 2 * Real.sinh x * Real.exp (-x) ≤ 1 := by
  rw [Real.sinh_eq]
  have h : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have : 2 * ((Real.exp x - Real.exp (-x)) / 2) * Real.exp (-x) = 1 - Real.exp (-x) ^ 2 := by
    linear_combination h
  nlinarith [Real.exp_pos (-x), sq_nonneg (Real.exp (-x))]

/-! ### Part 2 (wDG run 16): algebra of `c = √(1+A²)`, `R = √(A²+κ²)`, monotonicity in `A`, profile bounds -/

section CR
variable {A κ : ℝ}

set_option maxHeartbeats 1000000 in
lemma cR_basic (hA : 0 < A) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    1 ≤ Real.sqrt (1 + A ^ 2) ∧ A ≤ Real.sqrt (1 + A ^ 2) ∧ A ≤ Real.sqrt (A ^ 2 + κ ^ 2) ∧
    κ ≤ Real.sqrt (A ^ 2 + κ ^ 2) ∧ Real.sqrt (A ^ 2 + κ ^ 2) ≤ Real.sqrt (1 + A ^ 2) ∧
    0 < Real.sqrt (A ^ 2 + κ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  · calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  · calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  · calc κ = Real.sqrt (κ ^ 2) := (Real.sqrt_sq hκ0).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  · exact Real.sqrt_le_sqrt (by nlinarith)
  · exact Real.sqrt_pos.mpr (by positivity)

set_option maxHeartbeats 1000000 in
lemma cR_diff (hA : 0 < A) (hκ0 : 0 ≤ κ) :
    Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + κ ^ 2) =
      (1 - κ ^ 2) / (Real.sqrt (1 + A ^ 2) + Real.sqrt (A ^ 2 + κ ^ 2)) := by
  have hc : 0 < Real.sqrt (1 + A ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hR : 0 ≤ Real.sqrt (A ^ 2 + κ ^ 2) := Real.sqrt_nonneg _
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + A ^ 2 by positivity)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ A ^ 2 + κ ^ 2 by positivity)
  rw [eq_div_iff (by positivity)]
  nlinarith [h1, h2]

/- `n = c − R`: `0 ≤ n ≤ 1 − κ`, `(1−κ)/(2c) ≤ n`, `n ≤ c − A`, `c − A = 1/(c+A)`. -/
set_option maxHeartbeats 1000000 in
lemma n_bounds (hA : 0 < A) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    0 ≤ Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + κ ^ 2) ∧
    Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + κ ^ 2) ≤ 1 - κ ∧
    (1 - κ) / (2 * Real.sqrt (1 + A ^ 2)) ≤ Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + κ ^ 2) ∧
    Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + κ ^ 2) ≤ Real.sqrt (1 + A ^ 2) - A := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cR_basic hA hκ0 hκ1
  have hd := cR_diff hA hκ0
  set c := Real.sqrt (1 + A ^ 2)
  set R := Real.sqrt (A ^ 2 + κ ^ 2)
  refine ⟨by linarith, ?_, ?_, by linarith⟩
  · rw [hd, div_le_iff₀ (by linarith)]
    nlinarith
  · rw [hd, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg hκ0 (sub_nonneg.mpr hκ1)]

set_option maxHeartbeats 1000000 in
lemma n0_eq (hA : 0 < A) : Real.sqrt (1 + A ^ 2) - A = 1 / (Real.sqrt (1 + A ^ 2) + A) := by
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + A ^ 2 by positivity)
  have hc : 0 < Real.sqrt (1 + A ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [eq_div_iff (by positivity)]; nlinarith

end CR

section Mono
variable {A A' κ : ℝ}

set_option maxHeartbeats 1000000 in
lemma c_mono (h : A ≤ A') (hA : 0 < A) : Real.sqrt (1 + A ^ 2) ≤ Real.sqrt (1 + A' ^ 2) :=
  Real.sqrt_le_sqrt (by nlinarith)

set_option maxHeartbeats 1000000 in
lemma R_mono (h : A ≤ A') (hA : 0 < A) : Real.sqrt (A ^ 2 + κ ^ 2) ≤ Real.sqrt (A' ^ 2 + κ ^ 2) :=
  Real.sqrt_le_sqrt (by nlinarith)

set_option maxHeartbeats 1000000 in
lemma n0_anti (h : A ≤ A') (hA : 0 < A) :
    Real.sqrt (1 + A' ^ 2) - A' ≤ Real.sqrt (1 + A ^ 2) - A := by
  rw [n0_eq hA, n0_eq (lt_of_lt_of_le hA h)]
  have hc := c_mono h hA
  have hc0 : 0 < Real.sqrt (1 + A ^ 2) := Real.sqrt_pos.mpr (by positivity)
  apply one_div_le_one_div_of_le (by positivity); linarith

set_option maxHeartbeats 1000000 in
lemma n_anti (h : A ≤ A') (hA : 0 < A) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Real.sqrt (1 + A' ^ 2) - Real.sqrt (A' ^ 2 + κ ^ 2) ≤ Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + κ ^ 2) := by
  have hA' : 0 < A' := lt_of_lt_of_le hA h
  rw [cR_diff hA hκ0, cR_diff hA' hκ0]
  have hc := c_mono h hA
  have hR := R_mono (κ := κ) h hA
  have hc0 : 0 < Real.sqrt (1 + A ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hR0 : 0 ≤ Real.sqrt (A ^ 2 + κ ^ 2) := Real.sqrt_nonneg _
  apply div_le_div_of_nonneg_left (by nlinarith) (by linarith) (by linarith)

/- `A²(c − R)/R` is monotone in `A` (b-form monotonicity of the variance bound). -/
set_option maxHeartbeats 1000000 in
lemma w_mono (h : A ≤ A') (hA : 0 < A) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    A ^ 2 * (Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + κ ^ 2)) / Real.sqrt (A ^ 2 + κ ^ 2) ≤
      A' ^ 2 * (Real.sqrt (1 + A' ^ 2) - Real.sqrt (A' ^ 2 + κ ^ 2)) / Real.sqrt (A' ^ 2 + κ ^ 2) := by
  have hA' : 0 < A' := lt_of_lt_of_le hA h
  obtain ⟨_, _, hRA, _, _, hR0⟩ := cR_basic hA hκ0 hκ1
  obtain ⟨_, _, hRA', _, _, hR0'⟩ := cR_basic hA' hκ0 hκ1
  rw [cR_diff hA hκ0, cR_diff hA' hκ0]
  set c := Real.sqrt (1 + A ^ 2) with hcdef
  set R := Real.sqrt (A ^ 2 + κ ^ 2) with hRdef
  set c' := Real.sqrt (1 + A' ^ 2) with hc'def
  set R' := Real.sqrt (A' ^ 2 + κ ^ 2) with hR'def
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc0' : 0 < c' := Real.sqrt_pos.mpr (by positivity)
  have sc : c ^ 2 = 1 + A ^ 2 := Real.sq_sqrt (by positivity)
  have sc' : c' ^ 2 = 1 + A' ^ 2 := Real.sq_sqrt (by positivity)
  have sR : R ^ 2 = A ^ 2 + κ ^ 2 := Real.sq_sqrt (by positivity)
  have sR' : R' ^ 2 = A' ^ 2 + κ ^ 2 := Real.sq_sqrt (by positivity)
  -- c' A ≤ c A' and R' A ≤ R A' (compare squares)
  have hcA : c' * A ≤ c * A' := by
    have : (c' * A) ^ 2 ≤ (c * A') ^ 2 := by
      rw [mul_pow, mul_pow, sc, sc']; nlinarith [mul_le_mul h h hA.le hA'.le]
    nlinarith [mul_pos hc0' hA, mul_pos hc0 hA']
  have hRA2 : R' * A ≤ R * A' := by
    have : (R' * A) ^ 2 ≤ (R * A') ^ 2 := by
      rw [mul_pow, mul_pow, sR, sR']
      nlinarith [mul_le_mul h h hA.le hA'.le, sq_nonneg κ]
    nlinarith [mul_pos hR0' hA, mul_pos hR0 hA']
  have key : A ^ 2 * ((c' + R') * R') ≤ A' ^ 2 * ((c + R) * R) := by
    have e1 : A ^ 2 * ((c' + R') * R') = (c' * A + R' * A) * (R' * A) := by ring
    have e2 : A' ^ 2 * ((c + R) * R) = (c * A' + R * A') * (R * A') := by ring
    rw [e1, e2]
    apply mul_le_mul (by linarith) hRA2 (by positivity) (by positivity)
  have hk : 0 ≤ 1 - κ ^ 2 := by nlinarith
  have e3 : A ^ 2 * ((1 - κ ^ 2) / (c + R)) / R = (1 - κ ^ 2) * (A ^ 2 / ((c + R) * R)) := by
    field_simp
  have e4 : A' ^ 2 * ((1 - κ ^ 2) / (c' + R')) / R' = (1 - κ ^ 2) * (A' ^ 2 / ((c' + R') * R')) := by
    field_simp
  rw [e3, e4]
  apply mul_le_mul_of_nonneg_left _ hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end Mono

section Prof
variable {M A κ : ℝ}

/- profile bounds: `(M/2) n ≤ Y ≤ (M/2 + 1/4) n` and `0 ≤ Y`. -/
set_option maxHeartbeats 1000000 in
lemma Y_bounds (hM : 1 ≤ M) (hA : 0 < A) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    M / 2 * (Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + κ ^ 2)) ≤
      M / 2 * ((Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + κ ^ 2)) * (1 + A ^ 2 / (2 * M * (A ^ 2 + κ ^ 2)))) ∧
    M / 2 * ((Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + κ ^ 2)) * (1 + A ^ 2 / (2 * M * (A ^ 2 + κ ^ 2)))) ≤
      (M / 2 + 1 / 4) * (Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + κ ^ 2)) := by
  obtain ⟨hn0, -, -, -⟩ := n_bounds hA hκ0 hκ1
  set n := Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + κ ^ 2)
  have hq0 : 0 ≤ A ^ 2 / (2 * M * (A ^ 2 + κ ^ 2)) := by positivity
  have hq1 : A ^ 2 / (2 * M * (A ^ 2 + κ ^ 2)) ≤ 1 / (2 * M) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg κ]
  constructor
  · have : 0 ≤ M / 2 * (n * (A ^ 2 / (2 * M * (A ^ 2 + κ ^ 2)))) := by positivity
    nlinarith
  · have : M / 2 * (n * (1 + A ^ 2 / (2 * M * (A ^ 2 + κ ^ 2)))) ≤ M / 2 * (n * (1 + 1 / (2 * M))) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) hn0
    have e : M / 2 * (n * (1 + 1 / (2 * M))) = (M / 2 + 1 / 4) * n := by field_simp <;> ring_nf
    linarith

set_option maxHeartbeats 1000000 in
lemma Y0_eq (hM : 1 ≤ M) (hA : 0 < A) :
    M / 2 * ((Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + 0 ^ 2)) * (1 + A ^ 2 / (2 * M * (A ^ 2 + 0 ^ 2)))) =
      (M / 2 + 1 / 4) * (Real.sqrt (1 + A ^ 2) - A) := by
  have hR : Real.sqrt (A ^ 2 + 0 ^ 2) = A := by simp [Real.sqrt_sq hA.le]
  rw [hR]
  have : A ^ 2 + (0 : ℝ) ^ 2 = A ^ 2 := by ring
  rw [this]
  have hM0 : 0 < M := by linarith
  field_simp <;> ring_nf

end Prof

noncomputable def Af (u : ℝ) : ℝ := 1 / Real.sinh (u / 2)

/- `A u = 1/sinh(u/2)`: positivity and antitonicity on `u > 0`. -/
set_option maxHeartbeats 1000000 in
lemma A_pos {u : ℝ} (hu : 0 < u) : 0 < Af u :=
  one_div_pos.mpr (Real.sinh_pos_iff.mpr (by linarith))

set_option maxHeartbeats 1000000 in
lemma A_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : Af v ≤ Af u := by
  apply one_div_le_one_div_of_le (Real.sinh_pos_iff.mpr (by linarith))
  exact Real.sinh_le_sinh.mpr (by linarith)

/-! ### Part 3 (wDG run 16): assembly lemmas — DD branch, (Pa) from a pointwise lower bound, χ facts, (Pb) per-term bound -/

/- DD branch: if every `X k ∈ [0, M/2 − G]` and `8M ≤ exp(τG)` then the cosh inequality holds. -/
set_option maxHeartbeats 1000000 in
lemma dd_of (m : ℕ) (hm : 4 ≤ m) (τ G : ℝ) (hτ : 0 < τ) (X : ℕ → ℝ)
    (hX : ∀ k ∈ Finset.Ico 1 m, 0 ≤ X k ∧ X k ≤ (m : ℝ) / 2 - G) (hG : 0 ≤ G)
    (hexp : 8 * (m : ℝ) ≤ Real.exp (τ * G)) :
    2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh (τ * X k) + 2 <
      ((m : ℝ) + 1) * Real.cosh (τ * ((m : ℝ) / 2)) := by
  have hM : (4 : ℝ) ≤ m := by exact_mod_cast hm
  set C := Real.cosh (τ * ((m : ℝ) / 2)) with hC
  have hC1 : 1 ≤ C := Real.one_le_cosh _
  have hEG : Real.exp (-(τ * G)) ≤ 1 / (8 * (m : ℝ)) := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hexp
  have hterm : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh (τ * X k) ≤ ((m : ℝ) + 1) * (2 * Real.exp (-(τ * G)) * C) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkm : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk'.2
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'.1
    obtain ⟨hX0, hX1⟩ := hX k hk
    have hz : 0 ≤ τ * ((m : ℝ) / 2 - G) := mul_nonneg hτ.le (by linarith)
    have h1 : Real.cosh (τ * X k) ≤ Real.cosh (τ * ((m : ℝ) / 2 - G)) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hτ.le hX0), abs_of_nonneg hz]
      exact mul_le_mul_of_nonneg_left hX1 hτ.le
    have h2 : Real.cosh (τ * ((m : ℝ) / 2 - G)) ≤ Real.exp (τ * ((m : ℝ) / 2 - G)) := by
      rw [Real.cosh_eq]
      have : Real.exp (-(τ * ((m : ℝ) / 2 - G))) ≤ Real.exp (τ * ((m : ℝ) / 2 - G)) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have h3 : Real.exp (τ * ((m : ℝ) / 2 - G)) = Real.exp (τ * ((m : ℝ) / 2)) * Real.exp (-(τ * G)) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : Real.exp (τ * ((m : ℝ) / 2)) ≤ 2 * C := by
      rw [hC, Real.cosh_eq]; linarith [Real.exp_pos (-(τ * ((m : ℝ) / 2)))]
    have hE0 := Real.exp_pos (-(τ * G))
    have h5 : Real.cosh (τ * X k) ≤ 2 * Real.exp (-(τ * G)) * C := by
      calc Real.cosh (τ * X k) ≤ Real.exp (τ * ((m : ℝ) / 2)) * Real.exp (-(τ * G)) := by linarith
        _ ≤ 2 * C * Real.exp (-(τ * G)) := mul_le_mul_of_nonneg_right h4 hE0.le
        _ = 2 * Real.exp (-(τ * G)) * C := by ring
    have hc0 : 0 ≤ Real.cosh (τ * X k) := (Real.cosh_pos _).le
    calc ((m : ℝ) + 1 - k) * Real.cosh (τ * X k) ≤ ((m : ℝ) + 1) * Real.cosh (τ * X k) :=
          mul_le_mul_of_nonneg_right (by linarith) hc0
      _ ≤ ((m : ℝ) + 1) * (2 * Real.exp (-(τ * G)) * C) := mul_le_mul_of_nonneg_left h5 (by linarith)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hcard : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.sub_le m 1
  have hE0 := Real.exp_pos (-(τ * G))
  have hP : 0 ≤ ((m : ℝ) + 1) * (2 * Real.exp (-(τ * G)) * C) := by positivity
  have h6 : ((m - 1 : ℕ) : ℝ) * (((m : ℝ) + 1) * (2 * Real.exp (-(τ * G)) * C)) ≤ (m : ℝ) * (((m : ℝ) + 1) * (2 * Real.exp (-(τ * G)) * C)) :=
    mul_le_mul_of_nonneg_right hcard hP
  have h7 : (m : ℝ) * (((m : ℝ) + 1) * (2 * Real.exp (-(τ * G)) * C)) ≤ ((m : ℝ) + 1) * C / 4 := by
    have : (m : ℝ) * Real.exp (-(τ * G)) ≤ 1 / 8 := by
      calc (m : ℝ) * Real.exp (-(τ * G)) ≤ (m : ℝ) * (1 / (8 * (m : ℝ))) := mul_le_mul_of_nonneg_left hEG (by linarith)
        _ = 1 / 8 := by field_simp
    have hC0 : 0 ≤ ((m : ℝ) + 1) * C := by positivity
    have h8 := mul_le_mul_of_nonneg_left this hC0
    nlinarith only [h8]
  have hMC : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) * C := le_mul_of_one_le_right (by positivity) hC1
  linarith

/- (Pa) from a pointwise lower bound `Jmin ≥ 0` and an upper bound on `(a, b]`. -/
set_option maxHeartbeats 1000000 in
lemma pa_assemble {J : ℝ → ℝ} {a b S Jmin Jmax : ℝ} (hab : a < b) (hJm : Measurable J)
    (hlow : ∀ u, a < u → u ≤ b → Jmin ≤ J u) (hup : ∀ u, a < u → u ≤ b → J u ≤ Jmax) (hJmin : 0 ≤ Jmin)
    (hS : (b - a) ^ 2 / 6 * S < Jmin) :
    IntervalIntegrable J MeasureTheory.volume a b ∧ (b - a) ^ 2 / 6 * S < (∫ u in a..b, J u) / (b - a) := by
  have hint : IntervalIntegrable J MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    refine MeasureTheory.Measure.integrableOn_of_bounded (M := Jmax) (by simp) hJm.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
    intro u hu
    have h1 := hlow u hu.1 hu.2
    have h2 := hup u hu.1 hu.2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  refine ⟨hint, ?_⟩
  have hmono : (∫ _u in a..b, Jmin) ≤ ∫ u in a..b, J u :=
    intervalIntegral.integral_mono_on_of_le_Ioo hab.le intervalIntegrable_const hint
      (fun u hu => hlow u hu.1 hu.2.le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hba : 0 < b - a := by linarith
  rw [lt_div_iff₀ hba]
  nlinarith

/- convexity of `χ(y) = (τy − 1 + e^{−τy})/2`: `χ x − χ y ≥ χ'(y)(x − y)`. -/
set_option maxHeartbeats 1000000 in
lemma chi_conv (τ x y : ℝ) :
    ((τ - τ * Real.exp (-(τ * y))) / 2) * (x - y) ≤
      (τ * x - 1 + Real.exp (-(τ * x))) / 2 - (τ * y - 1 + Real.exp (-(τ * y))) / 2 := by
  have h := Real.add_one_le_exp (-(τ * (x - y)))
  have e : Real.exp (-(τ * x)) = Real.exp (-(τ * y)) * Real.exp (-(τ * (x - y))) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hp := Real.exp_pos (-(τ * y))
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

/- `χ'(y + e) ≤ χ'(y) + (τ²/2)·e` for `y ≥ 0, e ≥ 0, τ ≥ 0`. -/
set_option maxHeartbeats 1000000 in
lemma chid_add (τ y e : ℝ) (hτ : 0 ≤ τ) (hy : 0 ≤ y) (he : 0 ≤ e) :
    (τ - τ * Real.exp (-(τ * (y + e)))) / 2 ≤ (τ - τ * Real.exp (-(τ * y))) / 2 + τ ^ 2 / 2 * e := by
  have e1 : Real.exp (-(τ * (y + e))) = Real.exp (-(τ * y)) * Real.exp (-(τ * e)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1]
  have h1 : Real.exp (-(τ * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 := Real.add_one_le_exp (-(τ * e))
  have hp := Real.exp_pos (-(τ * y))
  have hq := Real.exp_pos (-(τ * e))
  have h3 : 0 ≤ 1 - Real.exp (-(τ * e)) := by
    have : Real.exp (-(τ * e)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  -- τ e^{-τy}(1 − e^{-τe}) ≤ τ · τ e
  have h4 : Real.exp (-(τ * y)) * (1 - Real.exp (-(τ * e))) ≤ τ * e := by
    calc Real.exp (-(τ * y)) * (1 - Real.exp (-(τ * e))) ≤ 1 * (1 - Real.exp (-(τ * e))) :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ τ * e := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h4 hτ]

/- `χ'(y) ≤ τ² y / 2` for `y ≥ 0`. -/
set_option maxHeartbeats 1000000 in
lemma chid_le (τ y : ℝ) (hτ : 0 ≤ τ) (hy : 0 ≤ y) :
    (τ - τ * Real.exp (-(τ * y))) / 2 ≤ τ ^ 2 / 2 * y := by
  have := chid_add τ 0 y hτ le_rfl hy
  simpa using this

/- `χ'(y) ≥ (τ/2)·τB/(1 + τB)` for `y ≥ B ≥ 0`. -/
set_option maxHeartbeats 1000000 in
lemma chid_ge (τ y B : ℝ) (hτ : 0 ≤ τ) (hB : 0 ≤ B) (hy : B ≤ y) :
    τ / 2 * (τ * B / (1 + τ * B)) ≤ (τ - τ * Real.exp (-(τ * y))) / 2 := by
  have h1 : Real.exp (-(τ * y)) ≤ Real.exp (-(τ * B)) := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-(τ * B)) ≤ 1 / (1 + τ * B) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (τ * B)])
  have hp : 0 < 1 + τ * B := by positivity
  have e : τ * B / (1 + τ * B) = 1 - 1 / (1 + τ * B) := by field_simp <;> ring_nf
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hτ]

/- per-term (Pb) bound: `τ⁴ e^{−τ lo} (ν w)² ≤ τ² w² (4/e² + τ² δ²)` when `lo ≥ 0`, `lo ≥ 2ν − δ`, `ν ≥ 0`. -/
set_option maxHeartbeats 1000000 in
lemma pb_term (τ ν lo w δ : ℝ) (hτ : 0 ≤ τ) (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hlo0 : 0 ≤ lo) (hlo : 2 * ν - δ ≤ lo) :
    τ ^ 4 * Real.exp (-(τ * lo)) * (ν * w) ^ 2 ≤ τ ^ 2 * w ^ 2 * (4 / Real.exp 1 ^ 2 + τ ^ 2 * δ ^ 2) := by
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  have hE1 : 0 ≤ 4 / Real.exp 1 ^ 2 := by positivity
  rcases le_or_gt δ ν with h | h
  · -- lo ≥ ν
    have hlo' : ν ≤ lo := by linarith
    have he : Real.exp (-(τ * lo)) ≤ Real.exp (-(τ * ν)) := Real.exp_le_exp.mpr (by nlinarith)
    have hs := sq_le_exp (τ * ν) (mul_nonneg hτ hν)
    have hk : (τ * ν) ^ 2 * Real.exp (-(τ * ν)) ≤ 4 / Real.exp 1 ^ 2 := by
      have hx : Real.exp (τ * ν) * Real.exp (-(τ * ν)) = 1 := by rw [← Real.exp_add]; simp
      have hp := Real.exp_pos (-(τ * ν))
      nlinarith [mul_le_mul_of_nonneg_right hs hp.le]
    have hp := Real.exp_pos (-(τ * lo))
    calc τ ^ 4 * Real.exp (-(τ * lo)) * (ν * w) ^ 2 = τ ^ 2 * w ^ 2 * ((τ * ν) ^ 2 * Real.exp (-(τ * lo))) := by ring
      _ ≤ τ ^ 2 * w ^ 2 * ((τ * ν) ^ 2 * Real.exp (-(τ * ν))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ ≤ τ ^ 2 * w ^ 2 * (4 / Real.exp 1 ^ 2) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ τ ^ 2 * w ^ 2 * (4 / Real.exp 1 ^ 2 + τ ^ 2 * δ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith [sq_nonneg (τ * δ)]
  · have he : Real.exp (-(τ * lo)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hν2 : ν ^ 2 ≤ δ ^ 2 := by nlinarith
    calc τ ^ 4 * Real.exp (-(τ * lo)) * (ν * w) ^ 2 ≤ τ ^ 4 * 1 * (ν * w) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left he (by positivity)
      _ = τ ^ 2 * w ^ 2 * (τ ^ 2 * ν ^ 2) := by ring
      _ ≤ τ ^ 2 * w ^ 2 * (τ ^ 2 * δ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hν2 (by positivity)
      _ ≤ τ ^ 2 * w ^ 2 * (4 / Real.exp 1 ^ 2 + τ ^ 2 * δ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith

/- outer condition in polynomial form: `(2/3)(13m/25)^{1/4} ≤ λ` ⇒ `208 m ≤ 2025 λ⁴`. -/
set_option maxHeartbeats 1000000 in
lemma outer_poly (M lam : ℝ) (hM : 0 ≤ M) (h : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * M) ^ (1 / 4 : ℝ) ≤ lam) :
    208 * M ≤ 2025 * lam ^ 4 := by
  have hx : (0 : ℝ) ≤ (13 / 25 : ℝ) * M := by positivity
  set r := ((13 / 25 : ℝ) * M) ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hx _
  have hr4 : r ^ 4 = (13 / 25 : ℝ) * M := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have h0 : 0 ≤ (2 / 3 : ℝ) * r := by positivity
  have h4 := pow_le_pow_left₀ h0 h 4
  rw [mul_pow, hr4] at h4
  nlinarith

/-! ### Part 4 (wDG run 16): the H4 objects as definitions and their pointwise bounds -/

noncomputable def Rf (m k : ℕ) (u : ℝ) : ℝ := Real.sqrt (Af u ^ 2 + ((k : ℝ) / m) ^ 2)
noncomputable def Yf (m k : ℕ) (u : ℝ) : ℝ := (m : ℝ) / 2 *
  ((Real.sqrt (1 + Af u ^ 2) - Rf m k u) * (1 + Af u ^ 2 / (2 * (m : ℝ) * (Af u ^ 2 + ((k : ℝ) / m) ^ 2))))
noncomputable def ef (m k : ℕ) (u : ℝ) : ℝ := 2 / 25 / ((m : ℝ) * Rf m k u)
noncomputable def Vf (m k : ℕ) (u : ℝ) : ℝ :=
  (m : ℝ) * Af u ^ 2 * (Real.sqrt (1 + Af u ^ 2) - Rf m k u) / (4 * Rf m k u) + 2 / 25
noncomputable def chif (τ y : ℝ) : ℝ := (τ * y - 1 + Real.exp (-(τ * y))) / 2
noncomputable def Jf (m : ℕ) (u : ℝ) : ℝ := ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yf m 0 u ^ 2) -
  2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yf m k u * ef m k u + ef m k u ^ 2)
noncomputable def Kf (m : ℕ) (a b u : ℝ) : ℝ := ((m : ℝ) + 1) * (chif (b - a) ((m : ℝ) / 2) - chif (b - a) (Yf m 0 u)) -
  2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
    (((b - a) - (b - a) * Real.exp (-((b - a) * (Yf m 0 u + ef m k u)))) / 2 * ef m k u)

set_option maxHeartbeats 1000000 in
lemma Jf_meas (m : ℕ) : Measurable (Jf m) := by
  unfold Jf Yf ef Rf Af
  fun_prop

/- pointwise facts at `u > 0` for `0 ≤ k ≤ m` (`κ = k/m`). -/
set_option maxHeartbeats 1000000 in
lemma pt_facts (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (u : ℝ) (hu : 0 < u) :
    0 < Af u ∧ Af u ≤ Rf m k u ∧ 0 < Rf m k u ∧
    0 ≤ Real.sqrt (1 + Af u ^ 2) - Rf m k u ∧
    Real.sqrt (1 + Af u ^ 2) - Rf m k u ≤ 1 - (k : ℝ) / m ∧
    (1 - (k : ℝ) / m) / (2 * Real.sqrt (1 + Af u ^ 2)) ≤ Real.sqrt (1 + Af u ^ 2) - Rf m k u ∧
    Real.sqrt (1 + Af u ^ 2) - Rf m k u ≤ Real.sqrt (1 + Af u ^ 2) - Af u ∧
    (m : ℝ) / 2 * (Real.sqrt (1 + Af u ^ 2) - Rf m k u) ≤ Yf m k u ∧
    Yf m k u ≤ ((m : ℝ) / 2 + 1 / 4) * (Real.sqrt (1 + Af u ^ 2) - Rf m k u) ∧
    0 < ef m k u ∧ ef m k u ≤ 2 / 25 / ((m : ℝ) * Af u) := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : 0 < Af u := A_pos hu
  have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
  have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one (by linarith)]; exact_mod_cast hk
  obtain ⟨_, _, hRA, _, _, hR0⟩ := cR_basic hA hκ0 hκ1
  obtain ⟨hn0, hn1, hn2, hn3⟩ := n_bounds hA hκ0 hκ1
  obtain ⟨hY1, hY2⟩ := Y_bounds (M := (m : ℝ)) hM hA hκ0 hκ1
  refine ⟨hA, hRA, hR0, hn0, hn1, hn2, hn3, hY1, hY2, ?_, ?_⟩
  · unfold ef; exact div_pos (by norm_num) (mul_pos (by linarith) hR0)
  · unfold ef
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) hA)
    exact mul_le_mul_of_nonneg_left hRA (by linarith)

set_option maxHeartbeats 1000000 in
lemma Y0_val (m : ℕ) (hm : 1 ≤ m) (u : ℝ) (hu : 0 < u) :
    Yf m 0 u = ((m : ℝ) / 2 + 1 / 4) * (Real.sqrt (1 + Af u ^ 2) - Af u) := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h := Y0_eq (M := (m : ℝ)) hM (A_pos hu)
  unfold Yf Rf
  simp only [Nat.cast_zero, zero_div] at h ⊢
  exact h

/- ### `J ≥ N M J̃` on `(a, b]` (any `α ≤ A u`, `m α ≥ 1/2`). -/
set_option maxHeartbeats 1000000 in
lemma J_lower (m : ℕ) (hm : 2 ≤ m) (u α : ℝ) (hu : 0 < u) (hα : 0 < α) (hαu : α ≤ Af u)
    (hlm : 1 / 2 ≤ (m : ℝ) * α) :
    ((m : ℝ) + 1) * ((m : ℝ) / 2) * ((m : ℝ) / 2 * (1 - (Real.sqrt (1 + α ^ 2) - α)) - 1 / 4) -
      ((m : ℝ) + 1) * (m : ℝ) * (0.16 * (1 + 1 / (2 * (m : ℝ))) *
        (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α) + 0.0128 / ((m : ℝ) * α) ^ 2) ≤ Jf m u := by
  have hm1 : 1 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -⟩ := pt_facts m 0 hm1 (Nat.zero_le _) u hu
  set A := Af u with hAdef
  have hY0 := Y0_val m hm1 u hu
  rw [← hAdef] at hY0
  -- n0 facts
  have hn0u : Real.sqrt (1 + A ^ 2) - A ≤ Real.sqrt (1 + α ^ 2) - α := n0_anti hαu hα
  have hn0pos : 0 ≤ Real.sqrt (1 + A ^ 2) - A := by
    obtain ⟨_, h2, _⟩ := cR_basic hA le_rfl zero_le_one; linarith
  have hn0le : Real.sqrt (1 + A ^ 2) - A ≤ 1 / (1 + A) := by
    rw [n0_eq hA]
    obtain ⟨h1, _⟩ := cR_basic hA le_rfl zero_le_one
    apply one_div_le_one_div_of_le (by positivity); linarith
  have hY0le : Yf m 0 u ≤ (m : ℝ) / 2 := by
    rw [hY0]
    have hMA : 1 / 2 ≤ (m : ℝ) * A := le_trans hlm (mul_le_mul_of_nonneg_left hαu (by linarith))
    calc ((m : ℝ) / 2 + 1 / 4) * (Real.sqrt (1 + A ^ 2) - A) ≤ ((m : ℝ) / 2 + 1 / 4) * (1 / (1 + A)) :=
          mul_le_mul_of_nonneg_left hn0le (by linarith)
      _ ≤ (m : ℝ) / 2 := by rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have hY0nn : 0 ≤ Yf m 0 u := by rw [hY0]; exact mul_nonneg (by linarith) hn0pos
  have hfirst : ((m : ℝ) + 1) * ((m : ℝ) / 2) * ((m : ℝ) / 2 * (1 - (Real.sqrt (1 + α ^ 2) - α)) - 1 / 4) ≤
      ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yf m 0 u ^ 2) := by
    have h1 : (m : ℝ) / 2 * (1 - (Real.sqrt (1 + α ^ 2) - α)) - 1 / 4 ≤ (m : ℝ) / 2 - Yf m 0 u := by
      rw [hY0]
      have : ((m : ℝ) / 2 + 1 / 4) * (Real.sqrt (1 + A ^ 2) - A) ≤ (m : ℝ) / 2 * (Real.sqrt (1 + α ^ 2) - α) + 1 / 4 := by
        have hle1 : Real.sqrt (1 + A ^ 2) - A ≤ 1 := by
          have := hn0le; have : 1 / (1 + A) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        have h5 := mul_le_mul_of_nonneg_left hn0u (show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity)
        linarith
      linarith
    have h2 : ((m : ℝ) / 2) * ((m : ℝ) / 2 - Yf m 0 u) ≤ ((m : ℝ) / 2) ^ 2 - Yf m 0 u ^ 2 := by
      have := mul_nonneg hY0nn (sub_nonneg.mpr hY0le)
      nlinarith only [this]
    have h3 : ((m : ℝ) / 2) * ((m : ℝ) / 2 * (1 - (Real.sqrt (1 + α ^ 2) - α)) - 1 / 4) ≤ ((m : ℝ) / 2) * ((m : ℝ) / 2 - Yf m 0 u) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hN : 0 ≤ (m : ℝ) + 1 := by linarith
    calc ((m : ℝ) + 1) * ((m : ℝ) / 2) * ((m : ℝ) / 2 * (1 - (Real.sqrt (1 + α ^ 2) - α)) - 1 / 4)
        = ((m : ℝ) + 1) * (((m : ℝ) / 2) * ((m : ℝ) / 2 * (1 - (Real.sqrt (1 + α ^ 2) - α)) - 1 / 4)) := by ring
      _ ≤ ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yf m 0 u ^ 2) := mul_le_mul_of_nonneg_left (h3.trans h2) hN
  -- the error sum
  have hterm : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yf m k u * ef m k u + ef m k u ^ 2) ≤
      ((m : ℝ) + 1) * ((0.08 * (1 + 1 / (2 * (m : ℝ))) * (1 - (k : ℝ) / (m : ℝ)) + 0.0064 / ((m : ℝ) ^ 2 * α)) /
        Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkm : k ≤ m := hk'.2.le
    have hkM : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk'.2
    obtain ⟨_, hAR, hR0, hn0, hn1, -, -, -, hYu, he0, heA⟩ := pt_facts m k hm1 hkm u hu
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / (m : ℝ) := by positivity
    have hκ1 : (k : ℝ) / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    set Rα := Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) with hRα
    obtain ⟨_, _, hαR, _, _, hRα0⟩ := cR_basic hα hκ0 hκ1
    have hRu : Rα ≤ Rf m k u := by
      show Rα ≤ Real.sqrt (A ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)
      exact R_mono hαu hα
    have hYk : Yf m k u ≤ ((m : ℝ) / 2 + 1 / 4) * (1 - (k : ℝ) / (m : ℝ)) := le_trans hYu (mul_le_mul_of_nonneg_left hn1 (by linarith))
    have hYk0 : 0 ≤ Yf m k u := le_trans (mul_nonneg (by positivity) hn0) (pt_facts m k hm1 hkm u hu).2.2.2.2.2.2.2.1
    have hek : ef m k u ≤ 0.08 / ((m : ℝ) * Rα) := by
      unfold ef; rw [show (2 : ℝ) / 25 = 0.08 by norm_num]; apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left hRu (by linarith)
    have hekα : ef m k u ≤ 0.08 / ((m : ℝ) * α) := by
      refine le_trans heA ?_
      rw [show (2 : ℝ) / 25 = 0.08 by norm_num]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left hαu (by linarith)
    have hbr : 2 * Yf m k u * ef m k u + ef m k u ^ 2 ≤
        (0.08 * (1 + 1 / (2 * (m : ℝ))) * (1 - (k : ℝ) / (m : ℝ)) + 0.0064 / ((m : ℝ) ^ 2 * α)) / Rα := by
      have e1 : 2 * (((m : ℝ) / 2 + 1 / 4) * (1 - (k : ℝ) / (m : ℝ))) * (0.08 / ((m : ℝ) * Rα)) =
          0.08 * (1 + 1 / (2 * (m : ℝ))) * (1 - (k : ℝ) / (m : ℝ)) / Rα := by field_simp <;> ring_nf
      have e2 : (0.08 / ((m : ℝ) * Rα)) * (0.08 / ((m : ℝ) * α)) = 0.0064 / ((m : ℝ) ^ 2 * α) / Rα := by field_simp <;> ring_nf
      have i1 : 2 * Yf m k u * ef m k u ≤ 2 * (((m : ℝ) / 2 + 1 / 4) * (1 - (k : ℝ) / (m : ℝ))) * (0.08 / ((m : ℝ) * Rα)) := by
        apply mul_le_mul (by linarith) hek he0.le
        exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))
      have i2 : ef m k u ^ 2 ≤ (0.08 / ((m : ℝ) * Rα)) * (0.08 / ((m : ℝ) * α)) := by
        rw [sq]; exact mul_le_mul hek hekα he0.le (by positivity)
      rw [add_div]; linarith
    have hfac : 0 ≤ (m : ℝ) + 1 - k := by linarith
    have hbr0 : 0 ≤ 2 * Yf m k u * ef m k u + ef m k u ^ 2 := by positivity
    calc ((m : ℝ) + 1 - k) * (2 * Yf m k u * ef m k u + ef m k u ^ 2)
        ≤ ((m : ℝ) + 1) * (2 * Yf m k u * ef m k u + ef m k u ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hbr0
      _ ≤ _ := mul_le_mul_of_nonneg_left hbr (by linarith)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hsplit : ∑ k ∈ Finset.Ico 1 m, (0.08 * (1 + 1 / (2 * (m : ℝ))) * (1 - (k : ℝ) / (m : ℝ)) + 0.0064 / ((m : ℝ) ^ 2 * α)) /
      Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) =
      0.08 * (1 + 1 / (2 * (m : ℝ))) * ∑ k ∈ Finset.Ico 1 m, (1 - (k : ℝ) / (m : ℝ)) / Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) +
      0.0064 / ((m : ℝ) ^ 2 * α) * ∑ k ∈ Finset.Ico 1 m, 1 / Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hS1 := sum_oneminus_le m hm1 α hα
  have hS2 : ∑ k ∈ Finset.Ico 1 m, 1 / Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) ≤ (m : ℝ) / α := by
    have hb : ∀ k ∈ Finset.Ico 1 m, 1 / Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) ≤ 1 / α := by
      intro k _
      apply one_div_le_one_div_of_le hα
      calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((k : ℝ) / (m : ℝ))])
    have := Finset.sum_le_sum hb
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
    have hc : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    calc _ ≤ ((m - 1 : ℕ) : ℝ) * (1 / α) := this
      _ ≤ (m : ℝ) * (1 / α) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (m : ℝ) / α := by ring
  have hX : 0 ≤ ∑ k ∈ Finset.Ico 1 m, (1 - (k : ℝ) / (m : ℝ)) / Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) := by
    apply Finset.sum_nonneg; intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have : (k : ℝ) / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact_mod_cast hk'.2.le
    apply div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hJ : Jf m u = ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yf m 0 u ^ 2) -
      2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yf m k u * ef m k u + ef m k u ^ 2) := rfl
  rw [hJ]
  have hc1 : 0 ≤ 0.08 * (1 + 1 / (2 * (m : ℝ))) := by positivity
  have hc2 : 0 ≤ 0.0064 / ((m : ℝ) ^ 2 * α) := by positivity
  have hE : 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yf m k u * ef m k u + ef m k u ^ 2) ≤
      ((m : ℝ) + 1) * (m : ℝ) * (0.16 * (1 + 1 / (2 * (m : ℝ))) * (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α) +
        0.0128 / ((m : ℝ) * α) ^ 2) := by
    have h1 : ∑ k ∈ Finset.Ico 1 m, (0.08 * (1 + 1 / (2 * (m : ℝ))) * (1 - (k : ℝ) / (m : ℝ)) + 0.0064 / ((m : ℝ) ^ 2 * α)) /
        Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) ≤
        0.08 * (1 + 1 / (2 * (m : ℝ))) * ((m : ℝ) * (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α)) +
        0.0064 / ((m : ℝ) ^ 2 * α) * ((m : ℝ) / α) := by
      rw [hsplit]
      exact add_le_add (mul_le_mul_of_nonneg_left hS1 hc1) (mul_le_mul_of_nonneg_left hS2 hc2)
    have e : 0.08 * (1 + 1 / (2 * (m : ℝ))) * ((m : ℝ) * (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α)) +
        0.0064 / ((m : ℝ) ^ 2 * α) * ((m : ℝ) / α) = (m : ℝ) / 2 * (0.16 * (1 + 1 / (2 * (m : ℝ))) *
          (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α) + 0.0128 / ((m : ℝ) * α) ^ 2) := by
      field_simp <;> ring_nf
    rw [e] at h1
    have hN : 0 ≤ (m : ℝ) + 1 := by linarith
    have h1' := mul_le_mul_of_nonneg_left h1 hN
    linarith
  linarith

/-! ### Part 5 (wDG run 16): lower bound of `K` (Jensen-gap side of (Pb)) -/

/- `D(u) = N(M/2 − Y₀) − 2Σ(N−k)e_k ≥ N·D̂`. -/
set_option maxHeartbeats 1000000 in
lemma D_lower (m : ℕ) (hm : 2 ≤ m) (u α : ℝ) (hu : 0 < u) (hα : 0 < α) (hαu : α ≤ Af u) :
    ((m : ℝ) + 1) * ((m : ℝ) / 2 * (1 - (Real.sqrt (1 + α ^ 2) - α)) - 1 / 4 -
      0.16 * (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α + 1 / ((m : ℝ) * α))) ≤
    ((m : ℝ) + 1) * ((m : ℝ) / 2 - Yf m 0 u) - 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m k u := by
  have hm1 : 1 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -⟩ := pt_facts m 0 hm1 (Nat.zero_le _) u hu
  set A := Af u with hAdef
  have hY0 := Y0_val m hm1 u hu
  rw [← hAdef] at hY0
  have hn0u : Real.sqrt (1 + A ^ 2) - A ≤ Real.sqrt (1 + α ^ 2) - α := n0_anti hαu hα
  have hn0le1 : Real.sqrt (1 + A ^ 2) - A ≤ 1 := by
    rw [n0_eq hA]; obtain ⟨h1, _⟩ := cR_basic hA le_rfl zero_le_one
    rw [div_le_one (by positivity)]; linarith
  have h1 : (m : ℝ) / 2 * (1 - (Real.sqrt (1 + α ^ 2) - α)) - 1 / 4 ≤ (m : ℝ) / 2 - Yf m 0 u := by
    rw [hY0]
    have h5 := mul_le_mul_of_nonneg_left hn0u (show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity)
    linarith
  -- Σ(N−k) e_k ≤ 0.08 (m : ℝ) X1 + 0.08/α
  have hterm : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m k u ≤
      0.08 * ((1 - (k : ℝ) / (m : ℝ)) / Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) +
      0.08 / (m : ℝ) * (1 / Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkM : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk'.2
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / (m : ℝ) := by positivity
    have hκ1 : (k : ℝ) / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    obtain ⟨_, _, _, _, _, hRα0⟩ := cR_basic hα hκ0 hκ1
    have hRu : Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) ≤ Rf m k u := by
      unfold Rf; rw [← hAdef]; exact R_mono hαu hα
    have hek : ef m k u ≤ 0.08 / ((m : ℝ) * Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) := by
      unfold ef; rw [show (2 : ℝ) / 25 = 0.08 by norm_num]; apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left hRu (by linarith)
    have he0 := (pt_facts m k hm1 hk'.2.le u hu).2.2.2.2.2.2.2.2.2.1
    have e : ((m : ℝ) + 1 - k) = (m : ℝ) * (1 - (k : ℝ) / (m : ℝ)) + 1 := by field_simp <;> ring_nf
    rw [e]
    have hfac : 0 ≤ (m : ℝ) * (1 - (k : ℝ) / (m : ℝ)) + 1 := by
      have : 0 ≤ 1 - (k : ℝ) / (m : ℝ) := by linarith
      positivity
    calc ((m : ℝ) * (1 - (k : ℝ) / (m : ℝ)) + 1) * ef m k u ≤ ((m : ℝ) * (1 - (k : ℝ) / (m : ℝ)) + 1) *
          (0.08 / ((m : ℝ) * Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2))) := mul_le_mul_of_nonneg_left hek hfac
      _ = _ := by field_simp <;> ring_nf
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hS1 := sum_oneminus_le m hm1 α hα
  have hS2 : ∑ k ∈ Finset.Ico 1 m, 1 / Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) ≤ (m : ℝ) / α := by
    have hb : ∀ k ∈ Finset.Ico 1 m, 1 / Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) ≤ 1 / α := by
      intro k _
      apply one_div_le_one_div_of_le hα
      calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((k : ℝ) / (m : ℝ))])
    have := Finset.sum_le_sum hb
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
    have hc : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    calc _ ≤ ((m - 1 : ℕ) : ℝ) * (1 / α) := this
      _ ≤ (m : ℝ) * (1 / α) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (m : ℝ) / α := by ring
  have hX1 : 0 ≤ Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α := by
    have h0 : 0 ≤ ∑ k ∈ Finset.Ico 1 m, (1 - (k : ℝ) / (m : ℝ)) / Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) := by
      apply Finset.sum_nonneg; intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have : (k : ℝ) / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact_mod_cast hk'.2.le
      apply div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have := le_trans h0 hS1
    by_contra hneg; push_neg at hneg
    have : (m : ℝ) * (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    linarith
  have h2 : 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m k u ≤
      ((m : ℝ) + 1) * (0.16 * (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α + 1 / ((m : ℝ) * α))) := by
    have h3 : 0.08 * ∑ k ∈ Finset.Ico 1 m, (1 - (k : ℝ) / (m : ℝ)) / Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) +
        0.08 / (m : ℝ) * ∑ k ∈ Finset.Ico 1 m, 1 / Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) ≤
        0.08 * ((m : ℝ) * (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α)) + 0.08 / (m : ℝ) * ((m : ℝ) / α) :=
      add_le_add (mul_le_mul_of_nonneg_left hS1 (by norm_num)) (mul_le_mul_of_nonneg_left hS2 (by positivity))
    have e : 0.08 * ((m : ℝ) * (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α)) + 0.08 / (m : ℝ) * ((m : ℝ) / α) =
        (m : ℝ) * (0.08 * (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α + 1 / ((m : ℝ) * α))) := by
      field_simp <;> ring_nf
    have hXX : 0 ≤ 0.08 * (Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α + 1 / ((m : ℝ) * α)) := by positivity
    nlinarith
  have hN : 0 ≤ (m : ℝ) + 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hN]

/- `Σ(N−k) e_k² ≤ 0.0128 N/λ`. -/
set_option maxHeartbeats 1000000 in
lemma E2_upper (m : ℕ) (hm : 2 ≤ m) (u α : ℝ) (hu : 0 < u) (hα : 0 < α) (hαu : α ≤ Af u) :
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m k u ^ 2 ≤ ((m : ℝ) + 1) * (0.0128 / ((m : ℝ) * α)) := by
  have hm1 : 1 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hterm : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m k u ^ 2 ≤
      ((m : ℝ) + 1) * (0.0064 / (m : ℝ) ^ 2) * (1 / (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkM : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk'.2
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / (m : ℝ) := by positivity
    have hκ1 : (k : ℝ) / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    obtain ⟨_, _, _, _, _, hRα0⟩ := cR_basic hα hκ0 hκ1
    have hRu : Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) ≤ Rf m k u := by
      unfold Rf; exact R_mono hαu hα
    have he0 := (pt_facts m k hm1 hk'.2.le u hu).2.2.2.2.2.2.2.2.2.1
    have hek : ef m k u ≤ 0.08 / ((m : ℝ) * Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) := by
      unfold ef; rw [show (2 : ℝ) / 25 = 0.08 by norm_num]; apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left hRu (by linarith)
    have hsq : ef m k u ^ 2 ≤ (0.0064 / (m : ℝ) ^ 2) * (1 / (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) := by
      have h1 : ef m k u ^ 2 ≤ (0.08 / ((m : ℝ) * Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2))) ^ 2 :=
        pow_le_pow_left₀ he0.le hek 2
      have e : (0.08 / ((m : ℝ) * Real.sqrt (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2))) ^ 2 =
          (0.0064 / (m : ℝ) ^ 2) * (1 / (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp <;> ring_nf
      linarith
    have hfac : 0 ≤ (m : ℝ) + 1 - k := by linarith
    calc ((m : ℝ) + 1 - k) * ef m k u ^ 2 ≤ ((m : ℝ) + 1) * ef m k u ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ ((m : ℝ) + 1) * ((0.0064 / (m : ℝ) ^ 2) * (1 / (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2))) := mul_le_mul_of_nonneg_left hsq (by linarith)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hT := sum_inv_sq_le m α hα hm1
  have hc : 0 ≤ ((m : ℝ) + 1) * (0.0064 / (m : ℝ) ^ 2) := by positivity
  calc _ ≤ ((m : ℝ) + 1) * (0.0064 / (m : ℝ) ^ 2) * ∑ k ∈ Finset.Ico 1 m, 1 / (α ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) := hsum
    _ ≤ ((m : ℝ) + 1) * (0.0064 / (m : ℝ) ^ 2) * (2 * (m : ℝ) / α) := mul_le_mul_of_nonneg_left hT hc
    _ = _ := by field_simp <;> ring_nf

/- `K(u) ≥ (τ/2)(τB/(1+τB))·D_low − τ²·E2` from `B ≤ Y₀(u)`, `D_low ≤ D(u)`, `Σ(N−k)e² ≤ E2`. -/
set_option maxHeartbeats 1000000 in
lemma K_lower (m : ℕ) (hm : 2 ≤ m) (a b u : ℝ) (hab : a < b) (hu : 0 < u) (B Dlow E2 : ℝ) (hB : 0 ≤ B)
    (hBY : B ≤ Yf m 0 u) (hD0 : 0 ≤ Dlow)
    (hD : Dlow ≤ ((m : ℝ) + 1) * ((m : ℝ) / 2 - Yf m 0 u) - 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m k u)
    (hE : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m k u ^ 2 ≤ E2) :
    (b - a) / 2 * ((b - a) * B / (1 + (b - a) * B)) * Dlow - (b - a) ^ 2 * E2 ≤ Kf m a b u := by
  have hm1 : 1 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set τ := b - a with hτdef
  have hτ : 0 ≤ τ := by linarith
  have hY0 : 0 ≤ Yf m 0 u := le_trans hB hBY
  set Y0 := Yf m 0 u with hY0def
  set χd := (τ - τ * Real.exp (-(τ * Y0))) / 2 with hχd
  have hχd0 : τ / 2 * (τ * B / (1 + τ * B)) ≤ χd := chid_ge τ Y0 B hτ hB hBY
  have hq0 : 0 ≤ τ / 2 * (τ * B / (1 + τ * B)) := by positivity
  -- convexity
  have hconv := chi_conv τ ((m : ℝ) / 2) Y0
  -- error terms
  have hterm : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((τ - τ * Real.exp (-(τ * (Y0 + ef m k u)))) / 2 * ef m k u) ≤
      χd * (((m : ℝ) + 1 - k) * ef m k u) + τ ^ 2 / 2 * (((m : ℝ) + 1 - k) * ef m k u ^ 2) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkM : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk'.2
    have he0 := (pt_facts m k hm1 hk'.2.le u hu).2.2.2.2.2.2.2.2.2.1
    have h := chid_add τ Y0 (ef m k u) hτ hY0 he0.le
    have hfac : 0 ≤ ((m : ℝ) + 1 - k) * ef m k u := mul_nonneg (by linarith) he0.le
    have := mul_le_mul_of_nonneg_right h hfac
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hK : Kf m a b u = ((m : ℝ) + 1) * (chif τ ((m : ℝ) / 2) - chif τ Y0) - 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      ((τ - τ * Real.exp (-(τ * (Y0 + ef m k u)))) / 2 * ef m k u) := rfl
  rw [hK]
  unfold chif
  have hN : 0 ≤ (m : ℝ) + 1 := by linarith
  have hS0 : 0 ≤ ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m k u ^ 2 := by
    apply Finset.sum_nonneg; intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkM : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk'.2
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have h1 : ((m : ℝ) + 1) * (χd * ((m : ℝ) / 2 - Y0)) ≤ ((m : ℝ) + 1) * ((τ * ((m : ℝ) / 2) - 1 + Real.exp (-(τ * ((m : ℝ) / 2)))) / 2 -
      (τ * Y0 - 1 + Real.exp (-(τ * Y0))) / 2) := mul_le_mul_of_nonneg_left hconv hN
  have h2 : χd * Dlow ≤ χd * (((m : ℝ) + 1) * ((m : ℝ) / 2 - Y0) - 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m k u) :=
    mul_le_mul_of_nonneg_left hD (le_trans hq0 hχd0)
  have h3 : τ / 2 * (τ * B / (1 + τ * B)) * Dlow ≤ χd * Dlow := mul_le_mul_of_nonneg_right hχd0 hD0
  have h4 : τ ^ 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m k u ^ 2 ≤ τ ^ 2 * E2 :=
    mul_le_mul_of_nonneg_left hE (sq_nonneg τ)
  nlinarith

/-! ### Part 6 (wDG run 16): the variance majorant `Vm k = V k a` (case α ≤ 1/2) — monotonicity and the two sums -/

/- `V k u ≤ V k a` for `a < u` (both positive), `1 ≤ k < m`. -/
set_option maxHeartbeats 1000000 in
lemma V_mono (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (a u : ℝ) (ha : 0 < a) (hau : a < u) :
    Vf m k u ≤ Vf m k a := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu : 0 < u := by linarith
  have hAu := A_pos hu
  have hAa := A_pos ha
  have hAle : Af u ≤ Af a := A_anti ha hau.le
  have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
  have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one (by linarith)]; exact_mod_cast hk
  have hw := w_mono hAle hAu hκ0 hκ1
  unfold Vf Rf
  have e1 : ∀ A : ℝ, (m : ℝ) * A ^ 2 * (Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + ((k : ℝ) / m) ^ 2)) /
      (4 * Real.sqrt (A ^ 2 + ((k : ℝ) / m) ^ 2)) = (m : ℝ) / 4 *
      (A ^ 2 * (Real.sqrt (1 + A ^ 2) - Real.sqrt (A ^ 2 + ((k : ℝ) / m) ^ 2)) / Real.sqrt (A ^ 2 + ((k : ℝ) / m) ^ 2)) := by
    intro A; ring
  rw [e1, e1]
  have := mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ (m : ℝ) / 4 by positivity)
  linarith

/- `V k a = ν·w + 0.08` with `ν = (m/4)(c₁ − R₁) ∈ [0, m/4]`, `w = a₁²/R₁`, `w² = a₁⁴/(a₁² + κ²)`. -/
set_option maxHeartbeats 1000000 in
lemma V_split (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (a : ℝ) (ha : 0 < a) :
    Vf m k a = ((m : ℝ) / 4 * (Real.sqrt (1 + Af a ^ 2) - Rf m k a)) * (Af a ^ 2 / Rf m k a) + 2 / 25 ∧
    0 ≤ (m : ℝ) / 4 * (Real.sqrt (1 + Af a ^ 2) - Rf m k a) ∧
    (m : ℝ) / 4 * (Real.sqrt (1 + Af a ^ 2) - Rf m k a) ≤ (m : ℝ) / 4 ∧
    (Af a ^ 2 / Rf m k a) ^ 2 = Af a ^ 4 * (1 / (Af a ^ 2 + ((k : ℝ) / m) ^ 2)) := by
  obtain ⟨hA, hAR, hR0, hn0, hn1, -, -, -, -, -, -⟩ := pt_facts m k hm hk a ha
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one (by linarith)]; exact_mod_cast hk
  have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
  refine ⟨?_, by positivity, ?_, ?_⟩
  · unfold Vf; field_simp <;> ring_nf
  · have : Real.sqrt (1 + Af a ^ 2) - Rf m k a ≤ 1 := by linarith
    nlinarith
  · have hsq : Rf m k a ^ 2 = Af a ^ 2 + ((k : ℝ) / m) ^ 2 := by unfold Rf; exact Real.sq_sqrt (by positivity)
    rw [div_pow, hsq]; ring

set_option maxHeartbeats 1000000 in
lemma sq_add_le (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]

/- `Σ(N−k) V(k,a)² ≤ N (m³ a₁³/4 + 0.0128 m)`. -/
set_option maxHeartbeats 1000000 in
lemma Sa_bound (m : ℕ) (hm : 2 ≤ m) (a : ℝ) (ha : 0 < a) :
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vf m k a ^ 2 ≤
      ((m : ℝ) + 1) * ((m : ℝ) ^ 3 * Af a ^ 3 / 4 + 0.0128 * (m : ℝ)) := by
  have hm1 : 1 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hA := A_pos ha
  have hterm : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vf m k a ^ 2 ≤
      ((m : ℝ) + 1) * ((m : ℝ) ^ 2 / 8 * (Af a ^ 4 * (1 / (Af a ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2))) + 0.0128) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkM : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk'.2
    obtain ⟨hV, hν0, hν1, hw2⟩ := V_split m k hm1 hk'.2.le a ha
    set ν := (m : ℝ) / 4 * (Real.sqrt (1 + Af a ^ 2) - Rf m k a)
    set w := Af a ^ 2 / Rf m k a
    have h1 : Vf m k a ^ 2 ≤ 2 * (ν * w) ^ 2 + 2 * (2 / 25) ^ 2 := by rw [hV]; exact sq_add_le _ _
    have h2 : (ν * w) ^ 2 ≤ ((m : ℝ) / 4) ^ 2 * w ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hν0 hν1 2) (sq_nonneg w)
    have h3 : Vf m k a ^ 2 ≤ (m : ℝ) ^ 2 / 8 * (Af a ^ 4 * (1 / (Af a ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2))) + 0.0128 := by
      rw [← hw2]; nlinarith
    calc ((m : ℝ) + 1 - k) * Vf m k a ^ 2 ≤ ((m : ℝ) + 1) * Vf m k a ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul] at hsum
  have hT := sum_inv_sq_le m (Af a) hA hm1
  have hc : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hT2 : (m : ℝ) ^ 2 / 8 * (Af a ^ 4 * ∑ k ∈ Finset.Ico 1 m, 1 / (Af a ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) ≤ (m : ℝ) ^ 3 * Af a ^ 3 / 4 := by
    have := mul_le_mul_of_nonneg_left hT (show 0 ≤ Af a ^ 4 by positivity)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ (m : ℝ) ^ 2 / 8 by positivity)
    have e : (m : ℝ) ^ 2 / 8 * (Af a ^ 4 * (2 * (m : ℝ) / Af a)) = (m : ℝ) ^ 3 * Af a ^ 3 / 4 := by field_simp <;> ring_nf
    linarith
  have hN : 0 ≤ (m : ℝ) + 1 := by linarith
  have h4 : ((m - 1 : ℕ) : ℝ) * 0.0128 ≤ (m : ℝ) * 0.0128 := mul_le_mul_of_nonneg_right hc (by norm_num)
  calc _ ≤ ((m : ℝ) + 1) * ((m : ℝ) ^ 2 / 8 * (Af a ^ 4 * ∑ k ∈ Finset.Ico 1 m, 1 / (Af a ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) +
        ((m - 1 : ℕ) : ℝ) * 0.0128) := hsum
    _ ≤ ((m : ℝ) + 1) * ((m : ℝ) ^ 3 * Af a ^ 3 / 4 + 0.0128 * (m : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hN; linarith

/- `τ⁴ Σ(N−k) e^{−τ lo_k} V(k,a)² ≤ N (4τ²(4/e² + τ²δ²) m a₁³ + 0.0512 τ³ c₁/(1 − τδ))`. -/
set_option maxHeartbeats 1000000 in
lemma Sb_bound (m : ℕ) (hm : 2 ≤ m) (a τ δ : ℝ) (ha : 0 < a) (hτ : 0 < τ) (hδ : 0 ≤ δ) (hτδ : τ * δ < 1) :
    τ ^ 4 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      Real.exp (-(τ * max 0 ((m : ℝ) / 2 * (Real.sqrt (1 + Af a ^ 2) - Rf m k a) - δ))) * Vf m k a ^ 2 ≤
    ((m : ℝ) + 1) * (4 * τ ^ 2 * (4 / Real.exp 1 ^ 2 + τ ^ 2 * δ ^ 2) * (m : ℝ) * Af a ^ 3 +
      0.0512 * τ ^ 3 * Real.sqrt (1 + Af a ^ 2) / (1 - τ * δ)) := by
  have hm1 : 1 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hA := A_pos ha
  set a1 := Af a with ha1
  set c1 := Real.sqrt (1 + a1 ^ 2) with hc1
  have hc10 : 1 ≤ c1 := (cR_basic hA le_rfl zero_le_one).1
  set s := τ / (4 * c1) with hs
  have hs0 : 0 < s := by positivity
  set E := 4 / Real.exp 1 ^ 2 + τ ^ 2 * δ ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hterm : ∀ k ∈ Finset.Ico 1 m, τ ^ 4 * (((m : ℝ) + 1 - k) *
      Real.exp (-(τ * max 0 ((m : ℝ) / 2 * (c1 - Rf m k a) - δ))) * Vf m k a ^ 2) ≤
      ((m : ℝ) + 1) * (2 * τ ^ 2 * E * (a1 ^ 4 * (1 / (a1 ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2))) +
        0.0128 * τ ^ 4 * (Real.exp (τ * δ) * Real.exp (-(s * ((m : ℝ) - k))))) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkM : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk'.2
    obtain ⟨hV, hν0, hν1, hw2⟩ := V_split m k hm1 hk'.2.le a ha
    obtain ⟨-, -, hR0, -, -, hn2, -, -, -, -, -⟩ := pt_facts m k hm1 hk'.2.le a ha
    set ν := (m : ℝ) / 4 * (c1 - Rf m k a) with hν
    set w := a1 ^ 2 / Rf m k a with hw
    set lo := max 0 ((m : ℝ) / 2 * (c1 - Rf m k a) - δ) with hlo
    have hlo0 : 0 ≤ lo := le_max_left _ _
    have hlo1 : 2 * ν - δ ≤ lo := by
      have : 2 * ν - δ = (m : ℝ) / 2 * (c1 - Rf m k a) - δ := by rw [hν]; ring
      rw [this]; exact le_max_right _ _
    have hP := pb_term τ ν lo w δ hτ.le hν0 hδ hlo0 hlo1
    have hexp0 := Real.exp_pos (-(τ * lo))
    -- e^{-τ lo} ≤ e^{τδ} e^{-s((m : ℝ)−k)}
    have h2ν : ((m : ℝ) - k) / (4 * c1) ≤ 2 * ν := by
      have h := hn2
      have e : 2 * ν = (m : ℝ) / 2 * (c1 - Rf m k a) := by rw [hν]; ring
      rw [e]
      have e2 : ((m : ℝ) - k) / (4 * c1) = (m : ℝ) / 2 * ((1 - (k : ℝ) / (m : ℝ)) / (2 * c1)) := by field_simp <;> ring_nf
      rw [e2]; exact mul_le_mul_of_nonneg_left h (by linarith)
    have hel : Real.exp (-(τ * lo)) ≤ Real.exp (τ * δ) * Real.exp (-(s * ((m : ℝ) - k))) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : s * ((m : ℝ) - k) = τ * (((m : ℝ) - k) / (4 * c1)) := by rw [hs]; field_simp
      rw [this]; nlinarith
    have hV2 : Vf m k a ^ 2 ≤ 2 * (ν * w) ^ 2 + 0.0128 := by
      rw [hV]; have := sq_add_le (ν * w) (2 / 25); norm_num at this ⊢; linarith
    have hfac : 0 ≤ (m : ℝ) + 1 - k := by linarith
    have hfac' : (m : ℝ) + 1 - k ≤ (m : ℝ) + 1 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have key : τ ^ 4 * Real.exp (-(τ * lo)) * Vf m k a ^ 2 ≤
        2 * τ ^ 2 * E * (a1 ^ 4 * (1 / (a1 ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2))) +
        0.0128 * τ ^ 4 * (Real.exp (τ * δ) * Real.exp (-(s * ((m : ℝ) - k)))) := by
      have h1 : τ ^ 4 * Real.exp (-(τ * lo)) * Vf m k a ^ 2 ≤
          τ ^ 4 * Real.exp (-(τ * lo)) * (2 * (ν * w) ^ 2 + 0.0128) :=
        mul_le_mul_of_nonneg_left hV2 (by positivity)
      have h3 : τ ^ 4 * Real.exp (-(τ * lo)) * 0.0128 ≤
          0.0128 * τ ^ 4 * (Real.exp (τ * δ) * Real.exp (-(s * ((m : ℝ) - k)))) := by
        have := mul_le_mul_of_nonneg_left hel (show 0 ≤ 0.0128 * τ ^ 4 by positivity)
        linarith
      have h4 : τ ^ 2 * w ^ 2 * E = τ ^ 2 * E * (a1 ^ 4 * (1 / (a1 ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2))) := by
        rw [hw2]; ring
      nlinarith
    have hrhs0 : 0 ≤ 2 * τ ^ 2 * E * (a1 ^ 4 * (1 / (a1 ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2))) +
        0.0128 * τ ^ 4 * (Real.exp (τ * δ) * Real.exp (-(s * ((m : ℝ) - k)))) := by positivity
    have hl0 : 0 ≤ τ ^ 4 * Real.exp (-(τ * lo)) * Vf m k a ^ 2 := by positivity
    calc τ ^ 4 * (((m : ℝ) + 1 - k) * Real.exp (-(τ * lo)) * Vf m k a ^ 2)
        = ((m : ℝ) + 1 - k) * (τ ^ 4 * Real.exp (-(τ * lo)) * Vf m k a ^ 2) := by ring
      _ ≤ ((m : ℝ) + 1) * (τ ^ 4 * Real.exp (-(τ * lo)) * Vf m k a ^ 2) := mul_le_mul_of_nonneg_right hfac' hl0
      _ ≤ _ := mul_le_mul_of_nonneg_left key (by linarith)
  have hsum := Finset.sum_le_sum hterm
  have hsplit : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1) * (2 * τ ^ 2 * E * (a1 ^ 4 * (1 / (a1 ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2))) +
        0.0128 * τ ^ 4 * (Real.exp (τ * δ) * Real.exp (-(s * ((m : ℝ) - k))))) =
      ((m : ℝ) + 1) * (2 * τ ^ 2 * E * (a1 ^ 4 * ∑ k ∈ Finset.Ico 1 m, 1 / (a1 ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) +
        0.0128 * τ ^ 4 * (Real.exp (τ * δ) * ∑ k ∈ Finset.Ico 1 m, Real.exp (-(s * ((m : ℝ) - k))))) := by
    simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  rw [hsplit] at hsum
  have hT := sum_inv_sq_le m a1 hA hm1
  have hG := sum_exp_le m hm1 s hs0
  have hexpd : Real.exp (τ * δ) ≤ 1 / (1 - τ * δ) := by
    have h := Real.add_one_le_exp (-(τ * δ))
    have hp := Real.exp_pos (τ * δ)
    have hx : Real.exp (τ * δ) * Real.exp (-(τ * δ)) = 1 := by rw [← Real.exp_add]; simp
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hA1 : 2 * τ ^ 2 * E * (a1 ^ 4 * ∑ k ∈ Finset.Ico 1 m, 1 / (a1 ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) ≤
      4 * τ ^ 2 * E * (m : ℝ) * a1 ^ 3 := by
    have := mul_le_mul_of_nonneg_left hT (show 0 ≤ a1 ^ 4 by positivity)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * τ ^ 2 * E by positivity)
    have e : 2 * τ ^ 2 * E * (a1 ^ 4 * (2 * (m : ℝ) / a1)) = 4 * τ ^ 2 * E * (m : ℝ) * a1 ^ 3 := by field_simp <;> ring_nf
    linarith
  have hA2 : 0.0128 * τ ^ 4 * (Real.exp (τ * δ) * ∑ k ∈ Finset.Ico 1 m, Real.exp (-(s * ((m : ℝ) - k)))) ≤
      0.0512 * τ ^ 3 * c1 / (1 - τ * δ) := by
    have h1 : Real.exp (τ * δ) * ∑ k ∈ Finset.Ico 1 m, Real.exp (-(s * ((m : ℝ) - k))) ≤ 1 / (1 - τ * δ) * (1 / s) :=
      mul_le_mul hexpd hG (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 0.0128 * τ ^ 4 by positivity)
    have e : 0.0128 * τ ^ 4 * (1 / (1 - τ * δ) * (1 / s)) = 0.0512 * τ ^ 3 * c1 / (1 - τ * δ) := by
      rw [hs]; field_simp <;> ring_nf
    linarith
  have hN : 0 ≤ (m : ℝ) + 1 := by linarith
  have hfinal := mul_le_mul_of_nonneg_left (add_le_add hA1 hA2) hN
  calc _ = ∑ k ∈ Finset.Ico 1 m, τ ^ 4 * (((m : ℝ) + 1 - k) *
        Real.exp (-(τ * max 0 ((m : ℝ) / 2 * (c1 - Rf m k a) - δ))) * Vf m k a ^ 2) := by rw [Finset.mul_sum]
    _ ≤ _ := hsum
    _ ≤ _ := hfinal

/-! ### Part 7 (wDG run 16): scalar facts — θ, arsinh/log bounds, and the final numeric inequalities -/

set_option maxHeartbeats 1000000 in
lemma theta_lb {α : ℝ} (hα : 0 < α) : α / (1 + α) ≤ 1 - (Real.sqrt (1 + α ^ 2) - α) := by
  rw [n0_eq hα]
  obtain ⟨h1, _⟩ := cR_basic hα le_rfl zero_le_one
  have : 1 / (Real.sqrt (1 + α ^ 2) + α) ≤ 1 / (1 + α) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have e : α / (1 + α) = 1 - 1 / (1 + α) := by field_simp <;> ring_nf
  linarith

set_option maxHeartbeats 1000000 in
lemma arsinh_le_log {x : ℝ} (hx : 0 ≤ x) : Real.arsinh x ≤ Real.log (2 * x + 1) := by
  unfold Real.arsinh
  have hs : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hp : 0 < x + Real.sqrt (1 + x ^ 2) := by
    have := Real.sqrt_pos.mpr (show (0 : ℝ) < 1 + x ^ 2 by positivity); linarith
  exact Real.log_le_log hp (by linarith)

set_option maxHeartbeats 1000000 in
lemma log_le_tangent {x c : ℝ} (hx : 0 < x) (hc : 0 < c) : Real.log x ≤ Real.log c + x / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne'] at h; linarith

set_option maxHeartbeats 1000000 in
lemma log8_lt : Real.log 8 < 2.0794416 := by
  have : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [this]; linarith [Real.log_two_lt_d9]

set_option maxHeartbeats 1000000 in
lemma log16_lt : Real.log 16 < 2.7725888 := by
  have : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  rw [this]; linarith [Real.log_two_lt_d9]

set_option maxHeartbeats 1000000 in
lemma log3_lt : Real.log 3 < 1.1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.1 by norm_num)
  have e : Real.exp 1.1 = Real.exp 1 * Real.exp 0.1 := by rw [← Real.exp_add]; norm_num
  rw [e]; norm_num at h2; nlinarith

/- `X1 = arsinh(1/α) − √(α²+1) + α ≤ 5.2297 + 0.375 λ + α` in the outer regime. -/
set_option maxHeartbeats 1000000 in
lemma X1_bound_small (M α : ℝ) (hM : 0 < M) (hα : 0 < α) (hpoly : 208 * M ≤ 2025 * (M * α) ^ 4)
    (hlam : 7.45 ≤ M * α) :
    Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α ≤ 5.2297 + 0.375 * (M * α) + α := by
  set lam := M * α with hlamdef
  have hs1 : 1 ≤ Real.sqrt (α ^ 2 + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  have h1 := arsinh_le_log (show 0 ≤ 1 / α by positivity)
  have hlam3 : 413 ≤ lam ^ 3 := by nlinarith [sq_nonneg lam]
  have h2 : 2 * (1 / α) + 1 ≤ 19.5 * lam ^ 3 := by
    have e : 1 / α = M / lam := by rw [hlamdef]; field_simp
    rw [e]
    have hl0 : 0 < lam := by linarith
    have : 2 * (M / lam) ≤ 19.4712 * lam ^ 3 := by
      rw [div_eq_mul_inv, ← mul_assoc]
      have hinv : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hl0.ne'
      have : 2 * M ≤ 19.4712 * lam ^ 4 := by nlinarith
      calc 2 * M * lam⁻¹ ≤ 19.4712 * lam ^ 4 * lam⁻¹ := mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hl0.le)
        _ = 19.4712 * lam ^ 3 := by field_simp
    nlinarith
  have hpos : 0 < 2 * (1 / α) + 1 := by positivity
  have h3 : Real.log (2 * (1 / α) + 1) ≤ Real.log (19.5 * lam ^ 3) := Real.log_le_log hpos h2
  have h4 : Real.log (19.5 * lam ^ 3) = Real.log 19.5 + 3 * Real.log lam := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have h5 : Real.log 19.5 ≤ Real.log 16 + 19.5 / 16 - 1 := log_le_tangent (by norm_num) (by norm_num)
  have h6 : Real.log lam ≤ Real.log 8 + lam / 8 - 1 := log_le_tangent (by linarith) (by norm_num)
  have h7 := log8_lt
  have h8 := log16_lt
  linarith

set_option maxHeartbeats 1000000 in
lemma X1_bound_big (α : ℝ) (hα : 1 / 10 < α) :
    Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α ≤ 2.0852 + α := by
  have hα0 : 0 < α := by linarith
  have hs1 : 1 ≤ Real.sqrt (α ^ 2 + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  have h1 := arsinh_le_log (show 0 ≤ 1 / α by positivity)
  have h2 : 2 * (1 / α) + 1 ≤ 21 := by
    have : 1 / α < 10 := by rw [div_lt_iff₀ hα0]; linarith
    linarith
  have h3 : Real.log (2 * (1 / α) + 1) ≤ Real.log 21 := Real.log_le_log (by positivity) h2
  have h5 : Real.log 21 ≤ Real.log 16 + 21 / 16 - 1 := log_le_tangent (by norm_num) (by norm_num)
  have h8 := log16_lt
  linarith


/-! ### Part 8 (wDG run 16): the final numeric inequalities (small contexts, explicit steps) and scalar helpers -/

set_option maxHeartbeats 1000000 in
lemma cube_bd {a1 α c : ℝ} (ha1 : 0 < a1) (hα : 0 < α) (h : a1 ≤ c * α) {C : ℝ} (hC : c ^ 3 ≤ C) :
    a1 ^ 3 ≤ C * α ^ 3 := by
  have h1 : a1 ^ 3 ≤ (c * α) ^ 3 := pow_le_pow_left₀ ha1.le h 3
  have h2 : (c * α) ^ 3 ≤ C * α ^ 3 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hC (pow_nonneg hα.le 3)
  exact h1.trans h2

set_option maxHeartbeats 1000000 in
lemma exp1_sq_bd : 4 / Real.exp 1 ^ 2 ≤ 0.5415 := by
  have h := exp1_gt
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [h]

/- final (Pa) inequality, case α ≤ 1/10. -/
set_option maxHeartbeats 1000000 in
lemma numA_S1 (M lam α τ a1 L X1 θ G : ℝ) (hM : 30001 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1 / 10)
    (hlamdef : lam = M * α) (hlam : 7.45 ≤ lam) (hτ0 : 0 < τ) (hτ22 : τ < 2.2) (ha10 : 0 < a1)
    (ha1 : a1 ≤ 3.0613 * α) (hθ : α / (1 + α) ≤ θ) (hX1 : X1 ≤ 5.2297 + 0.375 * lam + α) (hX10 : 0 ≤ X1)
    (hG : lam / 2 - 0.27 ≤ (1 + α) * G) (hτG : τ * G < L) (hL2 : L ^ 2 ≤ 0.0052 * M) :
    τ ^ 2 / 6 * (M ^ 2 * a1 ^ 3 / 4 + 0.0128) < M / 4 * θ - 1 / 8 - 0.16 * (1 + 1 / (2 * M)) * X1 - 0.0128 / lam ^ 2 := by
  have hM0 : 0 < M := by linarith
  have hl0 : 0 < lam := by linarith
  have ha13 : a1 ^ 3 ≤ 28.69 * α ^ 3 := cube_bd ha10 hα ha1 (by norm_num)
  have hMa : M ^ 2 * a1 ^ 3 ≤ 28.69 * (lam ^ 3 / M) := by
    have e : lam ^ 3 / M = M ^ 2 * α ^ 3 := by rw [hlamdef]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left ha13 (sq_nonneg M)
    linarith
  have hMθ : lam / (4 * (1 + α)) ≤ M / 4 * θ := by
    have e : lam / (4 * (1 + α)) = M / 4 * (α / (1 + α)) := by rw [hlamdef]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hθ (by linarith)
  have hinvM : 1 / (2 * M) ≤ 1 / 60002 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hX1s : 0.16 * (1 + 1 / (2 * M)) * X1 ≤ 0.16 * (1 + 1 / 60002) * (5.2297 + 0.375 * lam + α) :=
    mul_le_mul (by linarith) hX1 hX10 (by norm_num)
  rcases le_or_gt lam 20 with hsm | hlg
  · have hαs : α ≤ 20 / 30001 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith only [hlamdef, hsm, hM, hα]
    have hτ2 : τ ^ 2 ≤ 4.84 := by nlinarith only [hτ0, hτ22]
    have hl3 : lam ^ 3 / M ≤ lam ^ 3 / 30001 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hM
    have hchord : lam ^ 3 ≤ 604.5025 * lam - 4090.05 := by
      nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hlam) (sub_nonneg.mpr hsm))
        (show (0 : ℝ) ≤ lam + 27.45 by linarith)]
    have hden : lam / 4.0027 ≤ lam / (4 * (1 + α)) :=
      div_le_div_of_nonneg_left hl0.le (by positivity) (by linarith)
    have hP : M ^ 2 * a1 ^ 3 / 4 + 0.0128 ≤ 28.69 * (lam ^ 3 / 30001) / 4 + 0.0128 := by linarith
    have hP0 : 0 ≤ M ^ 2 * a1 ^ 3 / 4 + 0.0128 := by positivity
    have hlhs : τ ^ 2 / 6 * (M ^ 2 * a1 ^ 3 / 4 + 0.0128) ≤ 4.84 / 6 * (28.69 * (lam ^ 3 / 30001) / 4 + 0.0128) :=
      mul_le_mul (by linarith) hP hP0 (by norm_num)
    have hl4 : 0.249831 * lam ≤ lam / 4.0027 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have hlam2 : 0.0128 / lam ^ 2 ≤ 0.000231 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hlam]
    linarith
  · have hG1 : 0.442 * lam ≤ G := by
      have hpos : 0 ≤ (1 / 10 - α) * lam := mul_nonneg (by linarith) (by linarith)
      have h1 : (1 + α) * (0.442 * lam) ≤ (1 + α) * G := by nlinarith only [hG, hpos, hlg]
      exact le_of_mul_le_mul_left h1 (by linarith)
    have hτG0 : 0 ≤ τ * G := mul_nonneg hτ0.le (by linarith)
    have hτG2 : (τ * G) ^ 2 ≤ L ^ 2 := by nlinarith only [hτG, hτG0]
    have hτl : τ ^ 2 * lam ^ 2 ≤ 0.02662 * M := by
      have h1 : τ ^ 2 * (0.442 * lam) ^ 2 ≤ τ ^ 2 * G ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hG1 2) (sq_nonneg τ)
      have e : (τ * G) ^ 2 = τ ^ 2 * G ^ 2 := by ring
      nlinarith only [h1, hτG2, hL2, e]
    have hmain : τ ^ 2 * (M ^ 2 * a1 ^ 3) ≤ 0.7638 * lam := by
      have h1 : τ ^ 2 * (M ^ 2 * a1 ^ 3) ≤ τ ^ 2 * (28.69 * (lam ^ 3 / M)) := mul_le_mul_of_nonneg_left hMa (sq_nonneg τ)
      have e : τ ^ 2 * (28.69 * (lam ^ 3 / M)) = 28.69 * lam / M * (τ ^ 2 * lam ^ 2) := by field_simp
      have h2 : 28.69 * lam / M * (τ ^ 2 * lam ^ 2) ≤ 28.69 * lam / M * (0.02662 * M) :=
        mul_le_mul_of_nonneg_left hτl (by positivity)
      have e2 : 28.69 * lam / M * (0.02662 * M) = 28.69 * 0.02662 * lam := by field_simp
      nlinarith only [h1, e, h2, e2, hl0]
    have hτ2 : τ ^ 2 ≤ 4.84 := by nlinarith only [hτ0, hτ22]
    have hden : lam / 4.4 ≤ lam / (4 * (1 + α)) :=
      div_le_div_of_nonneg_left hl0.le (by positivity) (by linarith)
    have hl4 : 0.22727 * lam ≤ lam / 4.4 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have hlam2' : 0.0128 / lam ^ 2 ≤ 0.000032 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hlg]
    have hl6 : τ ^ 2 / 6 * (M ^ 2 * a1 ^ 3 / 4 + 0.0128) = τ ^ 2 * (M ^ 2 * a1 ^ 3) / 24 + τ ^ 2 * 0.0128 / 6 := by ring
    linarith

/- final (Pa) inequality, case 1/10 < α < 1/2. -/
set_option maxHeartbeats 1000000 in
lemma numA_S2 (M lam α τ a1 L X1 θ G : ℝ) (hM : 30001 ≤ M) (hα : 1 / 10 < α) (hα1 : α < 1 / 2)
    (hlamdef : lam = M * α) (hτ0 : 0 < τ) (hτs : τ < 0.013) (ha10 : 0 < a1) (ha1 : a1 ≤ 1.21 * α)
    (hθ : α / (1 + α) ≤ θ) (hX1 : X1 ≤ 2.0852 + α) (hX10 : 0 ≤ X1) (hG : lam / 2 - 0.27 ≤ (1 + α) * G)
    (hτG : τ * G < L) (hL2 : L ^ 2 ≤ 0.0052 * M) :
    τ ^ 2 / 6 * (M ^ 2 * a1 ^ 3 / 4 + 0.0128) < M / 4 * θ - 1 / 8 - 0.16 * (1 + 1 / (2 * M)) * X1 - 0.0128 / lam ^ 2 := by
  have hM0 : 0 < M := by linarith
  have hα0 : 0 < α := by linarith
  have hlam : 3000 ≤ lam := by rw [hlamdef]; nlinarith only [hM, hα]
  have hl0 : 0 < lam := by linarith
  have hG1 : 0.3332 * lam ≤ G := by
    have hpos : 0 ≤ (1 / 2 - α) * lam := mul_nonneg (by linarith) (by linarith)
    have h1 : (1 + α) * (0.3332 * lam) ≤ (1 + α) * G := by nlinarith only [hG, hpos, hlam]
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hτG0 : 0 ≤ τ * G := mul_nonneg hτ0.le (by linarith)
  have hτG2 : (τ * G) ^ 2 ≤ L ^ 2 := by nlinarith only [hτG, hτG0]
  have hτl : τ ^ 2 * lam ^ 2 ≤ 0.04684 * M := by
    have h1 : τ ^ 2 * (0.3332 * lam) ^ 2 ≤ τ ^ 2 * G ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hG1 2) (sq_nonneg τ)
    have e : (τ * G) ^ 2 = τ ^ 2 * G ^ 2 := by ring
    nlinarith only [h1, hτG2, hL2, e]
  have ha13 : a1 ^ 3 ≤ 1.772 * α ^ 3 := cube_bd ha10 hα0 ha1 (by norm_num)
  have hMa : M ^ 2 * a1 ^ 3 ≤ 1.772 * (lam ^ 3 / M) := by
    have e : lam ^ 3 / M = M ^ 2 * α ^ 3 := by rw [hlamdef]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left ha13 (sq_nonneg M)
    linarith
  have hmain : τ ^ 2 * (M ^ 2 * a1 ^ 3) ≤ 0.0831 * lam := by
    have h1 : τ ^ 2 * (M ^ 2 * a1 ^ 3) ≤ τ ^ 2 * (1.772 * (lam ^ 3 / M)) := mul_le_mul_of_nonneg_left hMa (sq_nonneg τ)
    have e : τ ^ 2 * (1.772 * (lam ^ 3 / M)) = 1.772 * lam / M * (τ ^ 2 * lam ^ 2) := by field_simp
    have h2 : 1.772 * lam / M * (τ ^ 2 * lam ^ 2) ≤ 1.772 * lam / M * (0.04684 * M) :=
      mul_le_mul_of_nonneg_left hτl (by positivity)
    have e2 : 1.772 * lam / M * (0.04684 * M) = 1.772 * 0.04684 * lam := by field_simp
    nlinarith only [h1, e, h2, e2, hl0]
  have hτ2 : τ ^ 2 ≤ 0.000169 := by nlinarith only [hτ0, hτs]
  have hMθ : lam / (4 * (1 + α)) ≤ M / 4 * θ := by
    have e : lam / (4 * (1 + α)) = M / 4 * (α / (1 + α)) := by rw [hlamdef]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hθ (by linarith)
  have hden : lam / 6 ≤ lam / (4 * (1 + α)) := div_le_div_of_nonneg_left hl0.le (by positivity) (by linarith)
  have hinvM : 1 / (2 * M) ≤ 1 / 60002 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hX1s : 0.16 * (1 + 1 / (2 * M)) * X1 ≤ 0.16 * (1 + 1 / 60002) * 2.5852 :=
    mul_le_mul (by linarith) (by linarith) hX10 (by norm_num)
  have hlam2 : 0.0128 / lam ^ 2 ≤ 0.0000001 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hlam]
  have hl6 : 0.16666 * lam ≤ lam / 6 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hl7 : τ ^ 2 / 6 * (M ^ 2 * a1 ^ 3 / 4 + 0.0128) = τ ^ 2 * (M ^ 2 * a1 ^ 3) / 24 + τ ^ 2 * 0.0128 / 6 := by ring
  linarith

/- final (Pb) inequality, case α ≤ 1/10. -/
set_option maxHeartbeats 1000000 in
lemma numB_S1 (M lam α τ a1 c1 B Dh X1 θ : ℝ) (hM : 30001 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1 / 10)
    (hlamdef : lam = M * α) (hlam : 7.45 ≤ lam) (hτ0 : 0 < τ) (hτ22 : τ < 2.2) (ha10 : 0 < a1)
    (ha1 : a1 ≤ 3.0613 * α) (hc1 : c1 ≤ 1 + a1) (hc10 : 1 ≤ c1) (hB : B = M / 2 / (c1 + a1))
    (hθ : α / (1 + α) ≤ θ) (hX1 : X1 ≤ 5.2297 + 0.375 * lam + α) (hX10 : 0 ≤ X1)
    (hDh : Dh = M / 2 * θ - 1 / 4 - 0.16 * (X1 + 1 / lam)) :
    0 ≤ Dh ∧ (4 * τ ^ 2 * (4 / Real.exp 1 ^ 2 + τ ^ 2 * (0.08 / lam) ^ 2) * M * a1 ^ 3 +
      0.0512 * τ ^ 3 * c1 / (1 - τ * (0.08 / lam))) / 24 + τ ^ 2 * (0.0128 / lam) <
      τ / 2 * (τ * B / (1 + τ * B)) * Dh := by
  have hM0 : 0 < M := by linarith
  have hl0 : 0 < lam := by linarith
  have ha1s : a1 ≤ 0.30613 := by linarith
  have hMθ : lam / (2 * (1 + α)) ≤ M / 2 * θ := by
    have e : lam / (2 * (1 + α)) = M / 2 * (α / (1 + α)) := by rw [hlamdef]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hθ (by linarith)
  have hden : lam / 2.2 ≤ lam / (2 * (1 + α)) := div_le_div_of_nonneg_left hl0.le (by positivity) (by linarith)
  have hl5 : 0.454545 * lam ≤ lam / 2.2 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hil : 1 / lam ≤ 0.1343 := by rw [div_le_iff₀ hl0]; linarith
  have hDh1 : 0.39454 * lam - 1.1244 ≤ Dh := by rw [hDh]; linarith
  have hDh0 : 0 ≤ Dh := by linarith
  refine ⟨hDh0, ?_⟩
  have hB0 : 9000 ≤ B := by
    rw [hB, le_div_iff₀ (by linarith)]; linarith
  have hfrac : 1 / 2.21 ≤ B / (1 + τ * B) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hτB : τ * B ≤ 2.2 * B := mul_le_mul_of_nonneg_right hτ22.le (by linarith)
    linarith
  have hR : τ ^ 2 * (Dh / 4.42) ≤ τ / 2 * (τ * B / (1 + τ * B)) * Dh := by
    calc τ ^ 2 * (Dh / 4.42) = τ ^ 2 / 2 * (1 / 2.21 * Dh) := by ring
      _ ≤ τ ^ 2 / 2 * (B / (1 + τ * B) * Dh) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfrac hDh0) (by positivity)
      _ = τ / 2 * (τ * B / (1 + τ * B)) * Dh := by ring
  have he := exp1_sq_bd
  have hδ : 0.08 / lam ≤ 0.010739 := by rw [div_le_iff₀ hl0]; linarith
  have hδ0 : 0 ≤ 0.08 / lam := by positivity
  have hτδ : τ * (0.08 / lam) ≤ 0.02363 := by nlinarith only [hτ0, hτ22, hδ, hδ0]
  have hτδ0 : 0 ≤ τ * (0.08 / lam) := mul_nonneg hτ0.le hδ0
  have hE : 4 / Real.exp 1 ^ 2 + τ ^ 2 * (0.08 / lam) ^ 2 ≤ 0.5421 := by
    have e : τ ^ 2 * (0.08 / lam) ^ 2 = (τ * (0.08 / lam)) ^ 2 := by ring
    have h2 : (τ * (0.08 / lam)) ^ 2 ≤ 0.02363 ^ 2 := pow_le_pow_left₀ hτδ0 hτδ 2
    norm_num at h2
    linarith
  have h3 : a1 ^ 3 ≤ 28.69 * α ^ 3 := cube_bd ha10 hα ha1 (by norm_num)
  have hα2 : α ^ 2 ≤ 0.01 := by nlinarith only [hα, hα1]
  have hMα : M * α ^ 3 ≤ 0.01 * lam := by
    calc M * α ^ 3 = (M * α) * α ^ 2 := by ring
      _ ≤ (M * α) * 0.01 := mul_le_mul_of_nonneg_left hα2 (by positivity)
      _ = 0.01 * lam := by rw [hlamdef]; ring
  have hMa : M * a1 ^ 3 ≤ 0.2869 * lam := by
    have := mul_le_mul_of_nonneg_left h3 hM0.le
    linarith
  set E := 4 / Real.exp 1 ^ 2 + τ ^ 2 * (0.08 / lam) ^ 2 with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hT1 : 4 * τ ^ 2 * E * M * a1 ^ 3 ≤ τ ^ 2 * (0.6223 * lam) := by
    have hp : E * (M * a1 ^ 3) ≤ 0.5421 * (0.2869 * lam) := mul_le_mul hE hMa (by positivity) (by norm_num)
    have hp2 : τ ^ 2 * (E * (M * a1 ^ 3)) ≤ τ ^ 2 * (0.5421 * (0.2869 * lam)) := mul_le_mul_of_nonneg_left hp (sq_nonneg τ)
    have hq : 0 ≤ τ ^ 2 * lam := mul_nonneg (sq_nonneg τ) hl0.le
    have e : 4 * τ ^ 2 * E * M * a1 ^ 3 = 4 * (τ ^ 2 * (E * (M * a1 ^ 3))) := by ring
    rw [e]; nlinarith only [hp2, hq]
  have hτc : τ * c1 ≤ 2.87349 := by nlinarith only [hτ0, hτ22, hc1, ha1s, hc10]
  have hT2 : 0.0512 * τ ^ 3 * c1 / (1 - τ * (0.08 / lam)) ≤ τ ^ 2 * 0.1508 := by
    rw [div_le_iff₀ (by linarith)]
    have h2 : 0.0512 * (τ * c1) ≤ 0.1508 * (1 - τ * (0.08 / lam)) := by linarith
    calc 0.0512 * τ ^ 3 * c1 = τ ^ 2 * (0.0512 * (τ * c1)) := by ring
      _ ≤ τ ^ 2 * (0.1508 * (1 - τ * (0.08 / lam))) := mul_le_mul_of_nonneg_left h2 (sq_nonneg τ)
      _ = τ ^ 2 * 0.1508 * (1 - τ * (0.08 / lam)) := by ring
  have hT3 : τ ^ 2 * (0.0128 / lam) ≤ τ ^ 2 * 0.00172 := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg τ); rw [div_le_iff₀ hl0]; linarith
  have key' : (0.6223 * lam / 24 + 0.1508 / 24 + 0.00172) * 4.42 < Dh := by linarith
  have key : 0.6223 * lam / 24 + 0.1508 / 24 + 0.00172 < Dh / 4.42 := by rw [lt_div_iff₀ (by norm_num)]; exact key'
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hk := mul_lt_mul_of_pos_left key hτ2
  have e2 : (4 * τ ^ 2 * E * M * a1 ^ 3 + 0.0512 * τ ^ 3 * c1 / (1 - τ * (0.08 / lam))) / 24 + τ ^ 2 * (0.0128 / lam) =
      (4 * τ ^ 2 * E * M * a1 ^ 3) / 24 + (0.0512 * τ ^ 3 * c1 / (1 - τ * (0.08 / lam))) / 24 + τ ^ 2 * (0.0128 / lam) := by ring
  rw [e2]
  nlinarith only [hk, hT1, hT2, hT3, hR]

/- final (Pb) inequality, case 1/10 < α < 1/2 (τ < 0.013). -/
set_option maxHeartbeats 1000000 in
lemma numB_S2 (M lam α τ a1 c1 B Dh X1 θ : ℝ) (hM : 30001 ≤ M) (hα : 1 / 10 < α) (hα1 : α < 1 / 2)
    (hlamdef : lam = M * α) (hτ0 : 0 < τ) (hτs : τ < 0.013) (ha10 : 0 < a1)
    (ha1 : a1 ≤ 1.21 * α) (hc1 : c1 ≤ 1 + a1) (hc10 : 1 ≤ c1) (hB : B = M / 2 / (c1 + a1))
    (hθ : α / (1 + α) ≤ θ) (hX1 : X1 ≤ 2.0852 + α) (hX10 : 0 ≤ X1)
    (hDh : Dh = M / 2 * θ - 1 / 4 - 0.16 * (X1 + 1 / lam)) :
    0 ≤ Dh ∧ (4 * τ ^ 2 * (4 / Real.exp 1 ^ 2 + τ ^ 2 * (0.08 / lam) ^ 2) * M * a1 ^ 3 +
      0.0512 * τ ^ 3 * c1 / (1 - τ * (0.08 / lam))) / 24 + τ ^ 2 * (0.0128 / lam) <
      τ / 2 * (τ * B / (1 + τ * B)) * Dh := by
  have hM0 : 0 < M := by linarith
  have hα0 : 0 < α := by linarith
  have hlam : 3000 ≤ lam := by rw [hlamdef]; nlinarith only [hM, hα]
  have hl0 : 0 < lam := by linarith
  have ha1s : a1 ≤ 0.605 := by linarith
  have hMθ : lam / (2 * (1 + α)) ≤ M / 2 * θ := by
    have e : lam / (2 * (1 + α)) = M / 2 * (α / (1 + α)) := by rw [hlamdef]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hθ (by linarith)
  have hden : lam / 3 ≤ lam / (2 * (1 + α)) := div_le_div_of_nonneg_left hl0.le (by positivity) (by linarith)
  have hil : 1 / lam ≤ 0.001 := by rw [div_le_iff₀ hl0]; linarith
  have hDh1 : 0.3333 * lam - 0.67 ≤ Dh := by rw [hDh]; linarith
  have hDh0 : 0 ≤ Dh := by linarith
  refine ⟨hDh0, ?_⟩
  have hB0 : 6700 ≤ B := by
    rw [hB, le_div_iff₀ (by linarith)]; linarith
  have hfrac : 1 / 0.0135 ≤ B / (1 + τ * B) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hτB : τ * B ≤ 0.013 * B := mul_le_mul_of_nonneg_right hτs.le (by linarith)
    linarith
  have hR : τ ^ 2 * (Dh / 0.027) ≤ τ / 2 * (τ * B / (1 + τ * B)) * Dh := by
    calc τ ^ 2 * (Dh / 0.027) = τ ^ 2 / 2 * (1 / 0.0135 * Dh) := by ring
      _ ≤ τ ^ 2 / 2 * (B / (1 + τ * B) * Dh) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfrac hDh0) (by positivity)
      _ = τ / 2 * (τ * B / (1 + τ * B)) * Dh := by ring
  have he := exp1_sq_bd
  have hδ : 0.08 / lam ≤ 0.0000267 := by rw [div_le_iff₀ hl0]; linarith
  have hδ0 : 0 ≤ 0.08 / lam := by positivity
  have hτδ : τ * (0.08 / lam) ≤ 0.000001 := by nlinarith only [hτ0, hτs, hδ, hδ0]
  have hτδ0 : 0 ≤ τ * (0.08 / lam) := mul_nonneg hτ0.le hδ0
  have hE : 4 / Real.exp 1 ^ 2 + τ ^ 2 * (0.08 / lam) ^ 2 ≤ 0.5416 := by
    have e : τ ^ 2 * (0.08 / lam) ^ 2 = (τ * (0.08 / lam)) ^ 2 := by ring
    have h2 : (τ * (0.08 / lam)) ^ 2 ≤ 0.000001 ^ 2 := pow_le_pow_left₀ hτδ0 hτδ 2
    norm_num at h2
    linarith
  have h3 : a1 ^ 3 ≤ 1.772 * α ^ 3 := cube_bd ha10 hα0 ha1 (by norm_num)
  have hα2 : α ^ 2 ≤ 0.25 := by nlinarith only [hα0, hα1]
  have hMα : M * α ^ 3 ≤ 0.25 * lam := by
    calc M * α ^ 3 = (M * α) * α ^ 2 := by ring
      _ ≤ (M * α) * 0.25 := mul_le_mul_of_nonneg_left hα2 (by positivity)
      _ = 0.25 * lam := by rw [hlamdef]; ring
  have hMa : M * a1 ^ 3 ≤ 0.443 * lam := by
    have := mul_le_mul_of_nonneg_left h3 hM0.le
    linarith
  set E := 4 / Real.exp 1 ^ 2 + τ ^ 2 * (0.08 / lam) ^ 2 with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hT1 : 4 * τ ^ 2 * E * M * a1 ^ 3 ≤ τ ^ 2 * (0.9598 * lam) := by
    have hp : E * (M * a1 ^ 3) ≤ 0.5416 * (0.443 * lam) := mul_le_mul hE hMa (by positivity) (by norm_num)
    have hp2 : τ ^ 2 * (E * (M * a1 ^ 3)) ≤ τ ^ 2 * (0.5416 * (0.443 * lam)) := mul_le_mul_of_nonneg_left hp (sq_nonneg τ)
    have hq : 0 ≤ τ ^ 2 * lam := mul_nonneg (sq_nonneg τ) hl0.le
    have e : 4 * τ ^ 2 * E * M * a1 ^ 3 = 4 * (τ ^ 2 * (E * (M * a1 ^ 3))) := by ring
    rw [e]; nlinarith only [hp2, hq]
  have hτc : τ * c1 ≤ 0.020865 := by nlinarith only [hτ0, hτs, hc1, ha1s, hc10]
  have hT2 : 0.0512 * τ ^ 3 * c1 / (1 - τ * (0.08 / lam)) ≤ τ ^ 2 * 0.0011 := by
    rw [div_le_iff₀ (by linarith)]
    have h2 : 0.0512 * (τ * c1) ≤ 0.0011 * (1 - τ * (0.08 / lam)) := by linarith
    calc 0.0512 * τ ^ 3 * c1 = τ ^ 2 * (0.0512 * (τ * c1)) := by ring
      _ ≤ τ ^ 2 * (0.0011 * (1 - τ * (0.08 / lam))) := mul_le_mul_of_nonneg_left h2 (sq_nonneg τ)
      _ = τ ^ 2 * 0.0011 * (1 - τ * (0.08 / lam)) := by ring
  have hT3 : τ ^ 2 * (0.0128 / lam) ≤ τ ^ 2 * 0.00001 := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg τ); rw [div_le_iff₀ hl0]; linarith
  have key' : (0.9598 * lam / 24 + 0.0011 / 24 + 0.00001) * 0.027 < Dh := by linarith
  have key : 0.9598 * lam / 24 + 0.0011 / 24 + 0.00001 < Dh / 0.027 := by rw [lt_div_iff₀ (by norm_num)]; exact key'
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hk := mul_lt_mul_of_pos_left key hτ2
  have e2 : (4 * τ ^ 2 * E * M * a1 ^ 3 + 0.0512 * τ ^ 3 * c1 / (1 - τ * (0.08 / lam))) / 24 + τ ^ 2 * (0.0128 / lam) =
      (4 * τ ^ 2 * E * M * a1 ^ 3) / 24 + (0.0512 * τ ^ 3 * c1 / (1 - τ * (0.08 / lam))) / 24 + τ ^ 2 * (0.0128 / lam) := by ring
  rw [e2]
  nlinarith only [hk, hT1, hT2, hT3, hR]

/- `B = (m/2)/(c₁ + a₁) ≤ Y₀(u)` for `A(u) ≤ a₁`. -/
set_option maxHeartbeats 1000000 in
lemma B_le_Y0 (m : ℕ) (hm : 1 ≤ m) (u a1 : ℝ) (hu : 0 < u) (hAu : Af u ≤ a1) :
    (m : ℝ) / 2 / (Real.sqrt (1 + a1 ^ 2) + a1) ≤ Yf m 0 u := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : 0 < Af u := A_pos hu
  rw [Y0_val m hm u hu, n0_eq hA]
  have hc := c_mono hAu hA
  have hc0 : 0 < Real.sqrt (1 + Af u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : (m : ℝ) / 2 / (Real.sqrt (1 + a1 ^ 2) + a1) ≤ (m : ℝ) / 2 * (1 / (Real.sqrt (1 + Af u ^ 2) + Af u)) := by
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
  have h2 : (m : ℝ) / 2 * (1 / (Real.sqrt (1 + Af u ^ 2) + Af u)) ≤
      ((m : ℝ) / 2 + 1 / 4) * (1 / (Real.sqrt (1 + Af u ^ 2) + Af u)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/- scalar helpers for `sinh(a/2)` (s₁) from `sinh(b/2)` (s₂): positivity and `A(a) ≤ ρ A(b)`. -/
set_option maxHeartbeats 1000000 in
lemma sinh_a_pos (s2 E s1 : ℝ) (hs2 : 2 < s2) (hE : 1 / 3 < E) (hs1 : s2 * E - 2 / (3 * s2) ≤ s1) : 0 < s1 := by
  have hs2p : 0 < s2 := by linarith
  have h1 : s2 * (1 / 3) ≤ s2 * E := mul_le_mul_of_nonneg_left hE.le hs2p.le
  have h2 : 2 / (3 * s2) ≤ 1 / 3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

set_option maxHeartbeats 1000000 in
lemma rho_S1 (s2 E s1 : ℝ) (hs2 : 10 ≤ s2) (hE : 1 / 3 < E) (hs1 : s2 * E - 2 / (3 * s2) ≤ s1) :
    1 / s1 ≤ 3.0613 * (1 / s2) := by
  have hs2p : 0 < s2 := by linarith
  have a1 : 2 / (3 * s2) ≤ 1 / 15 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have k2 : s2 * (1 / 3) ≤ s2 * E := mul_le_mul_of_nonneg_left hE.le hs2p.le
  have hlow' : s2 ≤ s1 * 3.0613 := by linarith
  have hlow : s2 / 3.0613 ≤ s1 := by rw [div_le_iff₀ (by norm_num)]; exact hlow'
  have hpos : 0 < s2 / 3.0613 := by positivity
  calc 1 / s1 ≤ 1 / (s2 / 3.0613) := one_div_le_one_div_of_le hpos hlow
    _ = 3.0613 * (1 / s2) := by field_simp

set_option maxHeartbeats 1000000 in
lemma rho_S2 (s2 E s1 τ : ℝ) (hs2 : 2 < s2) (hτ0 : 0 ≤ τ) (hτ : τ < 0.013) (hE : 1 - τ / 2 ≤ E)
    (hs1 : s2 * E - 2 / (3 * s2) ≤ s1) : 1 / s1 ≤ 1.21 * (1 / s2) := by
  have hs2p : 0 < s2 := by linarith
  have a1 : 2 / (3 * s2) ≤ 1 / 3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have k2 : s2 * 0.9935 ≤ s2 * E := mul_le_mul_of_nonneg_left (by linarith) hs2p.le
  have hlow' : s2 ≤ s1 * 1.21 := by linarith
  have hlow : s2 / 1.21 ≤ s1 := by rw [div_le_iff₀ (by norm_num)]; exact hlow'
  have hpos : 0 < s2 / 1.21 := by positivity
  calc 1 / s1 ≤ 1 / (s2 / 1.21) := one_div_le_one_div_of_le hpos hlow
    _ = 1.21 * (1 / s2) := by field_simp

set_option maxHeartbeats 1000000 in
lemma tau_S2 (M lam G τ L : ℝ) (hM : 30001 ≤ M) (hlam : 0.1 * M ≤ lam) (hG : 0.3332 * lam ≤ G) (hτ0 : 0 ≤ τ)
    (hτG : τ * G < L) (hL2 : L ^ 2 ≤ 0.0052 * M) : τ < 0.013 := by
  have hG1 : 0.03332 * M ≤ G := by linarith
  have hM0 : 0 < M := by linarith
  have hτG0 : 0 ≤ τ * G := mul_nonneg hτ0 (by linarith)
  have h4 : (τ * G) ^ 2 < L ^ 2 := by nlinarith only [hτG, hτG0]
  by_contra h
  push_neg at h
  have h5 : 0.013 * (0.03332 * M) ≤ τ * G := mul_le_mul h hG1 (by positivity) hτ0
  have h6 : (0.013 * (0.03332 * M)) ^ 2 ≤ (τ * G) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
  nlinarith only [h4, h6, hL2, hM]

/-! ### Part 9 (wDG run 16): the Jensen branch for α = A(b) < 1/2 -/

set_option maxHeartbeats 1000000 in
lemma X1_nonneg {α : ℝ} (hα : 0 < α) : 0 ≤ Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α := by
  have h := sum_oneminus_le 2 (by norm_num) α hα
  have h0 : 0 ≤ ∑ k ∈ Finset.Ico (1 : ℕ) 2, (1 - (k : ℝ) / ((2 : ℕ) : ℝ)) /
      Real.sqrt (α ^ 2 + ((k : ℝ) / ((2 : ℕ) : ℝ)) ^ 2) := by
    apply Finset.sum_nonneg
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hk2 : (k : ℝ) ≤ ((2 : ℕ) : ℝ) := by exact_mod_cast hk'.2.le
    have : (k : ℝ) / ((2 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by norm_num)]; exact hk2
    exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h2 := le_trans h0 h
  push_cast at h2
  linarith

set_option maxHeartbeats 1000000 in
lemma G_lb (M α : ℝ) (hM : 30001 ≤ M) (hα : 0 < α) (hlam : 7.45 ≤ M * α) :
    M * α / 2 - 0.27 ≤ (1 + α) * (M / 2 - (M / 2 + 1 / 4) * (Real.sqrt (1 + α ^ 2) - α) - 0.08 / (M * α)) := by
  have h1 : (Real.sqrt (1 + α ^ 2) - α) * (1 + α) ≤ 1 := by
    rw [n0_eq hα]
    obtain ⟨hc1, _⟩ := cR_basic hα le_rfl zero_le_one
    rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
  have hl0 : 0 < M * α := by linarith
  have h1' : (M / 2 + 1 / 4) * ((Real.sqrt (1 + α ^ 2) - α) * (1 + α)) ≤ (M / 2 + 1 / 4) * 1 :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h2 : (1 + α) * (0.08 / (M * α)) ≤ 0.0108 + 0.08 / M := by
    have e : (1 + α) * (0.08 / (M * α)) = 0.08 / (M * α) + 0.08 / M := by
      field_simp <;> ring_nf
    rw [e]
    have : 0.08 / (M * α) ≤ 0.0108 := by rw [div_le_iff₀ hl0]; linarith
    linarith
  have h3 : 0.08 / M ≤ 0.000003 := by rw [div_le_iff₀ (by linarith)]; linarith
  have e : (1 + α) * (M / 2 - (M / 2 + 1 / 4) * (Real.sqrt (1 + α ^ 2) - α) - 0.08 / (M * α)) =
      M / 2 + M * α / 2 - (M / 2 + 1 / 4) * ((Real.sqrt (1 + α ^ 2) - α) * (1 + α)) - (1 + α) * (0.08 / (M * α)) := by
    ring
  rw [e]; linarith

set_option maxHeartbeats 1000000 in
lemma jensen_S (m : ℕ) (hm : 30001 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hτ22 : b - a < 2.2)
    (hy3 : Real.exp ((b - a) / 2) < 3) (hα2 : Af b < 1 / 2)
    (hpoly : 208 * (m : ℝ) ≤ 2025 * ((m : ℝ) * Af b) ^ 4) (hlam : 7.45 ≤ (m : ℝ) * Af b)
    (hL : (b - a) * ((m : ℝ) / 2 - ((m : ℝ) / 2 + 1 / 4) * (Real.sqrt (1 + Af b ^ 2) - Af b) -
      0.08 / ((m : ℝ) * Af b)) < Real.log (8 * (m : ℝ))) :
    ∃ Vm lo : ℕ → ℝ, (∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → Vf m k u ≤ Vm k ∧ lo k ≤ max 0 (Yf m k u - ef m k u)) ∧
      IntervalIntegrable (Jf m) MeasureTheory.volume a b ∧
      (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, Jf m u) / (b - a) ∧
      ∀ u, a < u → u ≤ b → (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
        Real.exp (-((b - a) * lo k)) * Vm k ^ 2 < Kf m a b u := by
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hM : (30001 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < b := by linarith
  have hαpos : 0 < Af b := A_pos hb
  have hM0 : 0 < (m : ℝ) := by linarith
  set τ := b - a with hτdef
  have hτ0 : 0 < τ := by linarith
  set α := Af b with hαdef
  set lam := (m : ℝ) * α with hlamdef
  set G := (m : ℝ) / 2 - ((m : ℝ) / 2 + 1 / 4) * (Real.sqrt (1 + α ^ 2) - α) - 0.08 / lam with hGdef
  set L := Real.log (8 * (m : ℝ)) with hLdef
  obtain ⟨hL2, hL3, hL12⟩ := logL_bounds (m : ℝ) hM
  have hGlb : lam / 2 - 0.27 ≤ (1 + α) * G := G_lb (m : ℝ) α (by linarith) hαpos hlam
  -- sinh(a/2) ≥ s2 e^{−τ/2} − 2/(3 s2)
  set s2 := Real.sinh (b / 2) with hs2
  have hs2pos : 0 < s2 := Real.sinh_pos_iff.mpr (by linarith)
  have hαs : α = 1 / s2 := rfl
  have hs2big : 2 < s2 := by
    have : 1 / s2 < 1 / 2 := by rw [← hαs]; exact hα2
    rw [div_lt_div_iff₀ hs2pos (by norm_num)] at this; linarith
  have hshift := sinh_shift a b
  rw [← hτdef, ← hs2] at hshift
  have hey : 1 / 3 < Real.exp (-(τ / 2)) := by
    rw [Real.exp_neg]
    have hp := Real.exp_pos (τ / 2)
    rw [lt_inv_comm₀ (by norm_num) hp]; norm_num; linarith
  have hsy0 : 0 ≤ Real.sinh (τ / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hsy : Real.sinh (τ / 2) < 4 / 3 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-(τ / 2))]
  have heb : Real.exp (-(b / 2)) ≤ 1 / (2 * s2) := by
    have h := two_sinh_exp_le (b / 2)
    rw [← hs2] at h
    rw [le_div_iff₀ (by positivity)]; linarith
  have hprod : Real.exp (-(b / 2)) * Real.sinh (τ / 2) ≤ 2 / (3 * s2) := by
    calc Real.exp (-(b / 2)) * Real.sinh (τ / 2) ≤ 1 / (2 * s2) * (4 / 3) :=
          mul_le_mul heb hsy.le hsy0 (by positivity)
      _ = 2 / (3 * s2) := by field_simp <;> ring_nf
  have hs1lb : s2 * Real.exp (-(τ / 2)) - 2 / (3 * s2) ≤ Real.sinh (a / 2) := by rw [hshift]; linarith
  have hs1pos : 0 < Real.sinh (a / 2) := sinh_a_pos s2 _ _ hs2big hey hs1lb
  have ha0 : 0 < a := by have := Real.sinh_pos_iff.mp hs1pos; linarith
  set a1 := Af a with ha1def
  have ha1pos : 0 < a1 := A_pos ha0
  have ha1s : a1 = 1 / Real.sinh (a / 2) := rfl
  have hAu : ∀ u, a < u → u ≤ b → α ≤ Af u ∧ Af u ≤ a1 :=
    fun u h1 h2 => ⟨A_anti (by linarith) h2, A_anti ha0 h1.le⟩
  set c1 := Real.sqrt (1 + a1 ^ 2) with hc1def
  have hc11 : 1 ≤ c1 := (cR_basic ha1pos le_rfl zero_le_one).1
  have hc1le : c1 ≤ 1 + a1 := by
    rw [hc1def, Real.sqrt_le_left (by linarith)]; nlinarith only [ha1pos]
  set θ := 1 - (Real.sqrt (1 + α ^ 2) - α) with hθdef
  have hθ : α / (1 + α) ≤ θ := theta_lb hαpos
  set X1 := Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α with hX1def
  have hX10 : 0 ≤ X1 := X1_nonneg hαpos
  have hτG : τ * G < L := hL
  -- case split for ρ and the numerics
  have hρ : (α ≤ 1 / 10 ∧ a1 ≤ 3.0613 * α ∧ X1 ≤ 5.2297 + 0.375 * lam + α) ∨
      (1 / 10 < α ∧ τ < 0.013 ∧ a1 ≤ 1.21 * α ∧ X1 ≤ 2.0852 + α) := by
    rcases le_or_gt α (1 / 10) with h1 | h1
    · left
      refine ⟨h1, ?_, X1_bound_small (m : ℝ) α hM0 hαpos hpoly hlam⟩
      have hs2b : 10 ≤ s2 := by
        have : 1 / s2 ≤ 1 / 10 := by rw [← hαs]; exact h1
        rw [div_le_div_iff₀ hs2pos (by norm_num)] at this; linarith
      rw [ha1s, hαs]
      exact rho_S1 s2 _ _ hs2b hey hs1lb
    · right
      have hlam3 : 0.1 * (m : ℝ) ≤ lam := by rw [hlamdef]; nlinarith only [h1, hM0]
      have hG1 : 0.3332 * lam ≤ G := by
        have hpos : 0 ≤ (1 / 2 - α) * lam := mul_nonneg (by linarith) (by linarith)
        have h3 : (1 + α) * (0.3332 * lam) ≤ (1 + α) * G := by nlinarith only [hGlb, hpos, hlam3, hM]
        exact le_of_mul_le_mul_left h3 (by linarith)
      have hτs : τ < 0.013 := tau_S2 (m : ℝ) lam G τ L hM hlam3 hG1 hτ0.le hτG hL2
      refine ⟨h1, hτs, ?_, X1_bound_big α h1⟩
      have hey2 : 1 - τ / 2 ≤ Real.exp (-(τ / 2)) := by linarith [Real.add_one_le_exp (-(τ / 2))]
      rw [ha1s, hαs]
      exact rho_S2 s2 _ _ τ hs2big hτ0.le hτs hey2 hs1lb
  -- the majorants
  refine ⟨fun k => Vf m k a, fun k => max 0 ((m : ℝ) / 2 * (c1 - Rf m k a) - 0.08 / lam), ?_, ?_⟩
  · intro k u hk1 hkm hau hub
    obtain ⟨hαu, hua1⟩ := hAu u hau hub
    have hu : 0 < u := by linarith
    refine ⟨V_mono m k hm1 hkm.le a u ha0 hau, max_le_max le_rfl ?_⟩
    obtain ⟨hA, -, -, -, -, -, -, hY1, -, -, he1⟩ := pt_facts m k hm1 hkm.le u hu
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / (m : ℝ) := by positivity
    have hκ1 : (k : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hM0]; exact_mod_cast hkm.le
    have hn := n_anti (κ := (k : ℝ) / (m : ℝ)) hua1 hA hκ0 hκ1
    have hRa : Rf m k a = Real.sqrt (a1 ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) := rfl
    have hRu : Rf m k u = Real.sqrt (Af u ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2) := rfl
    have he2 : ef m k u ≤ 0.08 / lam := by
      refine le_trans he1 ?_
      rw [hlamdef, show (2 : ℝ) / 25 = 0.08 by norm_num]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left hαu (by linarith)
    rw [hRa]
    rw [hRu] at hY1
    have : (m : ℝ) / 2 * (c1 - Real.sqrt (a1 ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) ≤
        (m : ℝ) / 2 * (Real.sqrt (1 + Af u ^ 2) - Real.sqrt (Af u ^ 2 + ((k : ℝ) / (m : ℝ)) ^ 2)) :=
      mul_le_mul_of_nonneg_left hn (by linarith)
    linarith
  -- (Pa) and integrability
  set Jt := (m : ℝ) / 4 * θ - 1 / 8 - 0.16 * (1 + 1 / (2 * (m : ℝ))) * X1 - 0.0128 / lam ^ 2 with hJt
  have hnumA : τ ^ 2 / 6 * ((m : ℝ) ^ 2 * a1 ^ 3 / 4 + 0.0128) < Jt := by
    rcases hρ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact numA_S1 (m : ℝ) lam α τ a1 L X1 θ G hM hαpos h1 hlamdef hlam hτ0 hτ22 ha1pos h2 hθ h3 hX10 hGlb hτG hL2
    · exact numA_S2 (m : ℝ) lam α τ a1 L X1 θ G hM h1 hα2 hlamdef hτ0 h2 ha1pos h3 hθ h4 hX10 hGlb hτG hL2
  have hJt0 : 0 ≤ Jt := le_trans (by positivity) hnumA.le
  have hJmin_eq : ((m : ℝ) + 1) * ((m : ℝ) / 2) * ((m : ℝ) / 2 * θ - 1 / 4) -
      ((m : ℝ) + 1) * (m : ℝ) * (0.16 * (1 + 1 / (2 * (m : ℝ))) * X1 + 0.0128 / ((m : ℝ) * α) ^ 2) = ((m : ℝ) + 1) * (m : ℝ) * Jt := by
    rw [hJt, ← hlamdef]; ring
  have hPa := pa_assemble (J := Jf m) (a := a) (b := b)
    (S := ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vf m k a ^ 2) (Jmin := ((m : ℝ) + 1) * (m : ℝ) * Jt)
    (Jmax := ((m : ℝ) + 1) * ((m : ℝ) / 2) ^ 2) hab (Jf_meas m)
    (fun u h1 h2 => by
      have := J_lower m hm2 u α (by linarith) hαpos (hAu u h1 h2).1 (by linarith)
      rw [← hJmin_eq]; exact this)
    (fun u h1 h2 => by
      have hu : 0 < u := by linarith
      have hJ : Jf m u = ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yf m 0 u ^ 2) -
          2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yf m k u * ef m k u + ef m k u ^ 2) := rfl
      rw [hJ]
      have hs : 0 ≤ ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yf m k u * ef m k u + ef m k u ^ 2) := by
        apply Finset.sum_nonneg; intro k hk
        have hk' := Finset.mem_Ico.mp hk
        have hkM : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk'.2
        obtain ⟨-, -, -, hn0, -, -, -, hY1, -, he0, -⟩ := pt_facts m k hm1 hk'.2.le u hu
        have hY0 : 0 ≤ Yf m k u := le_trans (mul_nonneg (by positivity) hn0) hY1
        exact mul_nonneg (by linarith) (by positivity)
      have hY2 : 0 ≤ ((m : ℝ) + 1) * Yf m 0 u ^ 2 := by positivity
      nlinarith only [hs, hY2])
    (by positivity)
    (by
      have hSa := Sa_bound m hm2 a ha0
      rw [← ha1def] at hSa
      have h1 : (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vf m k a ^ 2 ≤
          τ ^ 2 / 6 * (((m : ℝ) + 1) * ((m : ℝ) ^ 3 * a1 ^ 3 / 4 + 0.0128 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hSa (by positivity)
      have e : τ ^ 2 / 6 * (((m : ℝ) + 1) * ((m : ℝ) ^ 3 * a1 ^ 3 / 4 + 0.0128 * (m : ℝ))) =
          ((m : ℝ) + 1) * (m : ℝ) * (τ ^ 2 / 6 * ((m : ℝ) ^ 2 * a1 ^ 3 / 4 + 0.0128)) := by ring
      have h2 : ((m : ℝ) + 1) * (m : ℝ) * (τ ^ 2 / 6 * ((m : ℝ) ^ 2 * a1 ^ 3 / 4 + 0.0128)) < ((m : ℝ) + 1) * (m : ℝ) * Jt :=
        mul_lt_mul_of_pos_left hnumA (by positivity)
      linarith)
  refine ⟨hPa.1, hPa.2, ?_⟩
  -- (Pb)
  intro u hau hub
  have hu : 0 < u := by linarith
  obtain ⟨hαu, hua1⟩ := hAu u hau hub
  set B := (m : ℝ) / 2 / (c1 + a1) with hBdef
  set Dh := (m : ℝ) / 2 * θ - 1 / 4 - 0.16 * (X1 + 1 / lam) with hDhdef
  have hnumB : 0 ≤ Dh ∧ (4 * τ ^ 2 * (4 / Real.exp 1 ^ 2 + τ ^ 2 * (0.08 / lam) ^ 2) * (m : ℝ) * a1 ^ 3 +
      0.0512 * τ ^ 3 * c1 / (1 - τ * (0.08 / lam))) / 24 + τ ^ 2 * (0.0128 / lam) <
      τ / 2 * (τ * B / (1 + τ * B)) * Dh := by
    rcases hρ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact numB_S1 (m : ℝ) lam α τ a1 c1 B Dh X1 θ hM hαpos h1 hlamdef hlam hτ0 hτ22 ha1pos h2 hc1le hc11 rfl hθ h3 hX10 rfl
    · exact numB_S2 (m : ℝ) lam α τ a1 c1 B Dh X1 θ hM h1 hα2 hlamdef hτ0 h2 ha1pos h3 hc1le hc11 rfl hθ h4 hX10 rfl
  obtain ⟨hDh0, hnum⟩ := hnumB
  have hB0 : 0 ≤ B := by positivity
  have hBY : B ≤ Yf m 0 u := B_le_Y0 m hm1 u a1 hu hua1
  have hDl := D_lower m hm2 u α hu hαpos hαu
  have hE2 := E2_upper m hm2 u α hu hαpos hαu
  have hK := K_lower m hm2 a b u hab hu B (((m : ℝ) + 1) * Dh) (((m : ℝ) + 1) * (0.0128 / ((m : ℝ) * α))) hB0 hBY
    (by positivity) hDl hE2
  have hδτ : τ * (0.08 / lam) < 1 := by
    have h0 : 0.08 / lam ≤ 0.0108 := by rw [div_le_iff₀ (by linarith)]; linarith
    have := mul_le_mul hτ22.le h0 (by positivity) (by norm_num)
    linarith
  have hSb := Sb_bound m hm2 a τ (0.08 / lam) ha0 hτ0 (by positivity) hδτ
  rw [← ha1def, ← hc1def] at hSb
  -- assemble
  have hfin : ((m : ℝ) + 1) * ((4 * τ ^ 2 * (4 / Real.exp 1 ^ 2 + τ ^ 2 * (0.08 / lam) ^ 2) * (m : ℝ) * a1 ^ 3 +
      0.0512 * τ ^ 3 * c1 / (1 - τ * (0.08 / lam))) / 24 + τ ^ 2 * (0.0128 / lam)) <
      ((m : ℝ) + 1) * (τ / 2 * (τ * B / (1 + τ * B)) * Dh) := mul_lt_mul_of_pos_left hnum (by positivity)
  have hlamα : 0.0128 / ((m : ℝ) * α) = 0.0128 / lam := rfl
  rw [hlamα, ← hτdef] at hK
  have hS : (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      Real.exp (-((b - a) * max 0 ((m : ℝ) / 2 * (c1 - Rf m k a) - 0.08 / lam))) * Vf m k a ^ 2 ≤
      ((m : ℝ) + 1) * (4 * τ ^ 2 * (4 / Real.exp 1 ^ 2 + τ ^ 2 * (0.08 / lam) ^ 2) * (m : ℝ) * a1 ^ 3 +
        0.0512 * τ ^ 3 * c1 / (1 - τ * (0.08 / lam))) / 24 := by
    rw [← hτdef]
    have e : τ ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
        Real.exp (-(τ * max 0 ((m : ℝ) / 2 * (c1 - Rf m k a) - 0.08 / lam))) * Vf m k a ^ 2 =
        (τ ^ 4 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
        Real.exp (-(τ * max 0 ((m : ℝ) / 2 * (c1 - Rf m k a) - 0.08 / lam))) * Vf m k a ^ 2) / 24 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right hSb (by norm_num)
  show (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      Real.exp (-((b - a) * max 0 ((m : ℝ) / 2 * (c1 - Rf m k a) - 0.08 / lam))) * Vf m k a ^ 2 < Kf m a b u
  linarith only [hS, hfin, hK]

/-! ### Part 10 (wDG run 16): the Jensen branch for α = A(b) ≥ 1/2 (crude majorant `m/8 + 0.08`, `lo = 0`) -/

set_option maxHeartbeats 1000000 in
lemma V_crude (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (u : ℝ) (hu : 0 < u) : Vf m k u ≤ (m : ℝ) / 8 + 0.08 := by
  obtain ⟨hA, hAR, hR0, hn0, -, -, -, -, -, -, -⟩ := pt_facts m k hm hk u hu
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
  have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one (by linarith)]; exact_mod_cast hk
  obtain ⟨_, hcA, _, _, _, _⟩ := cR_basic hA hκ0 hκ1
  have hd := cR_diff hA hκ0
  have hRf : Rf m k u = Real.sqrt (Af u ^ 2 + ((k : ℝ) / m) ^ 2) := rfl
  rw [← hRf] at hd
  have hcR : (Real.sqrt (1 + Af u ^ 2) - Rf m k u) * (Real.sqrt (1 + Af u ^ 2) + Rf m k u) ≤ 1 := by
    rw [hd, div_mul_cancel₀ _ (by linarith)]
    have := sq_nonneg ((k : ℝ) / m)
    linarith
  have h2 : 2 * Af u ≤ Real.sqrt (1 + Af u ^ 2) + Rf m k u := by linarith
  have h3 : (Real.sqrt (1 + Af u ^ 2) - Rf m k u) * (2 * Af u) ≤
      (Real.sqrt (1 + Af u ^ 2) - Rf m k u) * (Real.sqrt (1 + Af u ^ 2) + Rf m k u) :=
    mul_le_mul_of_nonneg_left h2 hn0
  have h4 : Af u * (Real.sqrt (1 + Af u ^ 2) - Rf m k u) ≤ 1 / 2 := by linarith
  have h6 : Af u * (Af u * (Real.sqrt (1 + Af u ^ 2) - Rf m k u)) ≤ Af u * (1 / 2) :=
    mul_le_mul_of_nonneg_left h4 hA.le
  have h1 : Af u ^ 2 * (Real.sqrt (1 + Af u ^ 2) - Rf m k u) ≤ Rf m k u / 2 := by
    have e : Af u ^ 2 * (Real.sqrt (1 + Af u ^ 2) - Rf m k u) =
        Af u * (Af u * (Real.sqrt (1 + Af u ^ 2) - Rf m k u)) := by ring
    rw [e]; linarith
  unfold Vf
  have h7 : (m : ℝ) * Af u ^ 2 * (Real.sqrt (1 + Af u ^ 2) - Rf m k u) / (4 * Rf m k u) ≤ (m : ℝ) / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ m by positivity)
    have e : (m : ℝ) * Af u ^ 2 * (Real.sqrt (1 + Af u ^ 2) - Rf m k u) =
        (m : ℝ) * (Af u ^ 2 * (Real.sqrt (1 + Af u ^ 2) - Rf m k u)) := by ring
    rw [e]; linarith
  have h8 : (2 : ℝ) / 25 = 0.08 := by norm_num
  linarith

set_option maxHeartbeats 1000000 in
lemma K_lower_B (m : ℕ) (hm : 2 ≤ m) (a b u : ℝ) (hab : a < b) (hu : 0 < u) (hA2 : 1 / 2 ≤ Af u) :
    ((m : ℝ) + 1) * ((b - a) / 2 * ((b - a) * ((m : ℝ) / 3 + 1 / 6) / (1 + (b - a) * ((m : ℝ) / 3 + 1 / 6))) *
      ((m : ℝ) / 6 - 1 / 6)) - (b - a) ^ 2 * (((m : ℝ) + 1) * (0.16 * ((m : ℝ) / 3 + 1 / 6 + 0.16 / (m : ℝ)))) ≤
    Kf m a b u := by
  have hm1 : 1 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set τ := b - a with hτdef
  have hτ : 0 ≤ τ := by linarith
  have hA := A_pos hu
  set z := (m : ℝ) / 3 + 1 / 6 with hz
  have hY0 := Y0_val m hm1 u hu
  set Y0 := Yf m 0 u with hY0def
  have hn0 : Real.sqrt (1 + Af u ^ 2) - Af u ≤ 2 / 3 := by
    obtain ⟨h1, _⟩ := cR_basic hA le_rfl zero_le_one
    rw [n0_eq hA, div_le_iff₀ (by positivity)]; linarith
  have hn0' : 0 ≤ Real.sqrt (1 + Af u ^ 2) - Af u := by
    obtain ⟨_, h2, _⟩ := cR_basic hA le_rfl zero_le_one; linarith
  have hY0z : Y0 ≤ z := by
    have := mul_le_mul_of_nonneg_left hn0 (show (0 : ℝ) ≤ (m : ℝ) / 2 + 1 / 4 by positivity)
    rw [hY0, hz]; linarith
  have hY00 : 0 ≤ Y0 := by rw [hY0]; exact mul_nonneg (by positivity) hn0'
  have hχd0 : 0 ≤ (τ - τ * Real.exp (-(τ * Y0))) / 2 := by
    have h1 : Real.exp (-(τ * Y0)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ hY00))
    have := mul_nonneg hτ (sub_nonneg.mpr h1)
    linarith
  have hc1 := chi_conv τ z Y0
  have hc2 := chi_conv τ ((m : ℝ) / 2) z
  have hc3 := chid_ge τ z z hτ (by positivity) le_rfl
  have hmono : 0 ≤ ((τ - τ * Real.exp (-(τ * Y0))) / 2) * (z - Y0) := mul_nonneg hχd0 (by linarith)
  have hz2 : (m : ℝ) / 2 - z = (m : ℝ) / 6 - 1 / 6 := by rw [hz]; ring
  have hmain : τ / 2 * (τ * z / (1 + τ * z)) * ((m : ℝ) / 6 - 1 / 6) ≤
      (τ * ((m : ℝ) / 2) - 1 + Real.exp (-(τ * ((m : ℝ) / 2)))) / 2 - (τ * Y0 - 1 + Real.exp (-(τ * Y0))) / 2 := by
    have h4 : τ / 2 * (τ * z / (1 + τ * z)) * ((m : ℝ) / 6 - 1 / 6) ≤ (τ - τ * Real.exp (-(τ * z))) / 2 * ((m : ℝ) / 2 - z) := by
      rw [hz2]; exact mul_le_mul_of_nonneg_right hc3 (by linarith)
    linarith
  have hterm : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((τ - τ * Real.exp (-(τ * (Y0 + ef m k u)))) / 2 * ef m k u) ≤
      ((m : ℝ) + 1) * (τ ^ 2 / 2 * ((z + 0.16 / (m : ℝ)) * (0.16 / (m : ℝ)))) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkM : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk'.2
    obtain ⟨-, -, -, -, -, -, -, -, -, he0, he1⟩ := pt_facts m k hm1 hk'.2.le u hu
    have he2 : ef m k u ≤ 0.16 / (m : ℝ) := by
      refine le_trans he1 ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hA2 (show (0 : ℝ) ≤ m by positivity)
      linarith
    have hcd := chid_le τ (Y0 + ef m k u) hτ (by linarith)
    have hcd0 : 0 ≤ (τ - τ * Real.exp (-(τ * (Y0 + ef m k u)))) / 2 := by
      have h1 : Real.exp (-(τ * (Y0 + ef m k u))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ (by linarith)))
      have := mul_nonneg hτ (sub_nonneg.mpr h1)
      linarith
    have h1 : (τ - τ * Real.exp (-(τ * (Y0 + ef m k u)))) / 2 * ef m k u ≤ τ ^ 2 / 2 * ((z + 0.16 / (m : ℝ)) * (0.16 / (m : ℝ))) := by
      calc (τ - τ * Real.exp (-(τ * (Y0 + ef m k u)))) / 2 * ef m k u ≤ τ ^ 2 / 2 * (Y0 + ef m k u) * ef m k u :=
            mul_le_mul_of_nonneg_right hcd he0.le
        _ ≤ τ ^ 2 / 2 * (z + 0.16 / (m : ℝ)) * (0.16 / (m : ℝ)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) he2 he0.le (by positivity)
        _ = _ := by ring
    have h0 : 0 ≤ (τ - τ * Real.exp (-(τ * (Y0 + ef m k u)))) / 2 * ef m k u := mul_nonneg hcd0 he0.le
    calc ((m : ℝ) + 1 - k) * ((τ - τ * Real.exp (-(τ * (Y0 + ef m k u)))) / 2 * ef m k u)
        ≤ ((m : ℝ) + 1) * ((τ - τ * Real.exp (-(τ * (Y0 + ef m k u)))) / 2 * ef m k u) :=
          mul_le_mul_of_nonneg_right (by linarith) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hc : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hP0 : 0 ≤ ((m : ℝ) + 1) * (τ ^ 2 / 2 * ((z + 0.16 / (m : ℝ)) * (0.16 / (m : ℝ)))) := by positivity
  have hsum2 : 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((τ - τ * Real.exp (-(τ * (Y0 + ef m k u)))) / 2 * ef m k u) ≤
      τ ^ 2 * (((m : ℝ) + 1) * (0.16 * (z + 0.16 / (m : ℝ)))) := by
    have h1 := mul_le_mul_of_nonneg_right hc hP0
    have e : 2 * ((m : ℝ) * (((m : ℝ) + 1) * (τ ^ 2 / 2 * ((z + 0.16 / (m : ℝ)) * (0.16 / (m : ℝ)))))) =
        τ ^ 2 * (((m : ℝ) + 1) * (0.16 * (z + 0.16 / (m : ℝ)))) := by field_simp <;> ring_nf
    linarith
  have hK : Kf m a b u = ((m : ℝ) + 1) * (chif τ ((m : ℝ) / 2) - chif τ Y0) - 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      ((τ - τ * Real.exp (-(τ * (Y0 + ef m k u)))) / 2 * ef m k u) := rfl
  rw [hK]; unfold chif
  have hN : 0 ≤ (m : ℝ) + 1 := by linarith
  have hm' := mul_le_mul_of_nonneg_left hmain hN
  linarith

set_option maxHeartbeats 1000000 in
lemma jensen_B (m : ℕ) (hm : 30001 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hα2 : 1 / 2 ≤ Af b)
    (hlam : 7.45 ≤ (m : ℝ) * Af b)
    (hL : (b - a) * ((m : ℝ) / 2 - ((m : ℝ) / 2 + 1 / 4) * (Real.sqrt (1 + Af b ^ 2) - Af b) -
      0.08 / ((m : ℝ) * Af b)) < Real.log (8 * (m : ℝ))) :
    ∃ Vm lo : ℕ → ℝ, (∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → Vf m k u ≤ Vm k ∧ lo k ≤ max 0 (Yf m k u - ef m k u)) ∧
      IntervalIntegrable (Jf m) MeasureTheory.volume a b ∧
      (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, Jf m u) / (b - a) ∧
      ∀ u, a < u → u ≤ b → (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
        Real.exp (-((b - a) * lo k)) * Vm k ^ 2 < Kf m a b u := by
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hM : (30001 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < b := by linarith
  have hαpos : 0 < Af b := A_pos hb
  have hM0 : 0 < (m : ℝ) := by linarith
  set τ := b - a with hτdef
  have hτ0 : 0 < τ := by linarith
  set α := Af b with hαdef
  set lam := (m : ℝ) * α with hlamdef
  set G := (m : ℝ) / 2 - ((m : ℝ) / 2 + 1 / 4) * (Real.sqrt (1 + α ^ 2) - α) - 0.08 / lam with hGdef
  set L := Real.log (8 * (m : ℝ)) with hLdef
  obtain ⟨hL2, hL3, hL12⟩ := logL_bounds (m : ℝ) hM
  have hGlb : lam / 2 - 0.27 ≤ (1 + α) * G := G_lb (m : ℝ) α (by linarith) hαpos hlam
  have hG1 : 0.1666 * (m : ℝ) ≤ G := by
    have h1 : (1 + α) * (0.1666 * (m : ℝ)) ≤ (1 + α) * G := by
      have hp : (m : ℝ) * (1 / 2) ≤ (m : ℝ) * α := mul_le_mul_of_nonneg_left hα2 hM0.le
      have : (1 + α) * (0.1666 * (m : ℝ)) ≤ lam / 2 - 0.27 := by rw [hlamdef]; linarith
      linarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hτG : τ * G < L := hL
  have hτG0 : 0 ≤ τ * G := mul_nonneg hτ0.le (by linarith)
  have hτGL : τ * (0.1666 * (m : ℝ)) ≤ L := by
    have := mul_le_mul_of_nonneg_left hG1 hτ0.le
    linarith
  have hτ2 : τ ^ 2 * (m : ℝ) ^ 2 ≤ 0.18735 * (m : ℝ) := by
    have h0 : 0 ≤ τ * (0.1666 * (m : ℝ)) := by positivity
    have h1 := pow_le_pow_left₀ h0 hτGL 2
    nlinarith only [h1, hL2]
  have hLle : L ≤ 0.000434 * (m : ℝ) := by
    have : 12 * L ≤ L ^ 2 := by nlinarith only [hL12]
    linarith
  have hAu : ∀ u, a < u → u ≤ b → α ≤ Af u := fun u h1 h2 => A_anti (by linarith) h2
  set θ := 1 - (Real.sqrt (1 + α ^ 2) - α) with hθdef
  have hθ : α / (1 + α) ≤ θ := theta_lb hαpos
  have hθ3 : 1 / 3 ≤ θ := by
    have : 1 / 3 ≤ α / (1 + α) := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  set X1 := Real.arsinh (1 / α) - Real.sqrt (α ^ 2 + 1) + α with hX1def
  have hX1 : X1 ≤ 2.0852 := by
    have hs1 : α ≤ Real.sqrt (α ^ 2 + 1) := by
      calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hαpos.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    have h1 := arsinh_le_log (show 0 ≤ 1 / α by positivity)
    have h2 : 2 * (1 / α) + 1 ≤ 5 := by
      have : 1 / α ≤ 2 := by rw [div_le_iff₀ hαpos]; linarith
      linarith
    have h3 : Real.log (2 * (1 / α) + 1) ≤ Real.log 5 := Real.log_le_log (by positivity) h2
    have h5 : Real.log 5 ≤ Real.log 16 + 5 / 16 - 1 := log_le_tangent (by norm_num) (by norm_num)
    have h8 := log16_lt
    linarith
  have hX10 : 0 ≤ X1 := X1_nonneg hαpos
  refine ⟨fun _ => (m : ℝ) / 8 + 0.08, fun _ => 0, ?_, ?_⟩
  · intro k u hk1 hkm hau hub
    exact ⟨V_crude m k hm1 hkm.le u (by linarith), le_max_left _ _⟩
  set Jt := (m : ℝ) / 4 * θ - 1 / 8 - 0.16 * (1 + 1 / (2 * (m : ℝ))) * X1 - 0.0128 / lam ^ 2 with hJt
  have hJt1 : (m : ℝ) / 12 - 0.47 ≤ Jt := by
    have h1 : (m : ℝ) / 12 ≤ (m : ℝ) / 4 * θ := by
      have := mul_le_mul_of_nonneg_left hθ3 (show (0 : ℝ) ≤ (m : ℝ) / 4 by positivity)
      linarith
    have h2 : 0.16 * (1 + 1 / (2 * (m : ℝ))) * X1 ≤ 0.16 * 1.0001 * 2.0852 := by
      have : 1 / (2 * (m : ℝ)) ≤ 0.0001 := by rw [div_le_iff₀ (by positivity)]; linarith
      apply mul_le_mul (by linarith) hX1 hX10 (by norm_num)
    have h3 : 0.0128 / lam ^ 2 ≤ 0.001 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hlam]
    linarith
  have hsumN : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) ≤ ((m : ℝ) + 1) * (m : ℝ) := by
    have h : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) ≤ (m : ℝ) + 1 := by
      intro k _; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have := Finset.sum_le_sum h
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
    have hc : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
    linarith
  have hVV : ((m : ℝ) / 8 + 0.08) ^ 2 ≤ (m : ℝ) ^ 2 * (10 / 639) := by nlinarith only [hM]
  have hS : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) / 8 + 0.08) ^ 2 ≤ ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) ^ 2 * (10 / 639)) := by
    rw [← Finset.sum_mul]
    calc (∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k)) * ((m : ℝ) / 8 + 0.08) ^ 2 ≤ (((m : ℝ) + 1) * (m : ℝ)) * ((m : ℝ) / 8 + 0.08) ^ 2 :=
          mul_le_mul_of_nonneg_right hsumN (sq_nonneg _)
      _ ≤ ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) ^ 2 * (10 / 639)) := mul_le_mul_of_nonneg_left hVV (by positivity)
  have hJmin_eq : ((m : ℝ) + 1) * ((m : ℝ) / 2) * ((m : ℝ) / 2 * θ - 1 / 4) -
      ((m : ℝ) + 1) * (m : ℝ) * (0.16 * (1 + 1 / (2 * (m : ℝ))) * X1 + 0.0128 / ((m : ℝ) * α) ^ 2) = ((m : ℝ) + 1) * (m : ℝ) * Jt := by
    rw [hJt, ← hlamdef]; ring
  have hPa := pa_assemble (J := Jf m) (a := a) (b := b)
    (S := ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) / 8 + 0.08) ^ 2) (Jmin := ((m : ℝ) + 1) * (m : ℝ) * Jt)
    (Jmax := ((m : ℝ) + 1) * ((m : ℝ) / 2) ^ 2) hab (Jf_meas m)
    (fun u h1 h2 => by
      have := J_lower m hm2 u α (by linarith) hαpos (hAu u h1 h2) (by linarith)
      rw [← hJmin_eq]; exact this)
    (fun u h1 h2 => by
      have hu : 0 < u := by linarith
      have hJ : Jf m u = ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yf m 0 u ^ 2) -
          2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yf m k u * ef m k u + ef m k u ^ 2) := rfl
      rw [hJ]
      have hs : 0 ≤ ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yf m k u * ef m k u + ef m k u ^ 2) := by
        apply Finset.sum_nonneg; intro k hk
        have hk' := Finset.mem_Ico.mp hk
        have hkM : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk'.2
        obtain ⟨-, -, -, hn0, -, -, -, hY1, -, he0, -⟩ := pt_facts m k hm1 hk'.2.le u hu
        have hY0 : 0 ≤ Yf m k u := le_trans (mul_nonneg (by positivity) hn0) hY1
        exact mul_nonneg (by linarith) (by positivity)
      have hY2 : 0 ≤ ((m : ℝ) + 1) * Yf m 0 u ^ 2 := by positivity
      nlinarith only [hs, hY2])
    (mul_nonneg (by positivity) (by linarith))
    (by
      have h1 : τ ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) / 8 + 0.08) ^ 2 ≤
          τ ^ 2 / 6 * (((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) ^ 2 * (10 / 639))) := mul_le_mul_of_nonneg_left hS (by positivity)
      have h2 : τ ^ 2 / 6 * (((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) ^ 2 * (10 / 639))) = ((m : ℝ) + 1) * (m : ℝ) * ((τ ^ 2 * (m : ℝ) ^ 2) * (10 / 3834)) := by ring
      have h3 : ((m : ℝ) + 1) * (m : ℝ) * ((τ ^ 2 * (m : ℝ) ^ 2) * (10 / 3834)) < ((m : ℝ) + 1) * (m : ℝ) * Jt := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        have : (τ ^ 2 * (m : ℝ) ^ 2) * (10 / 3834) ≤ 0.18735 * (m : ℝ) * (10 / 3834) :=
          mul_le_mul_of_nonneg_right hτ2 (by norm_num)
        linarith
      linarith)
  refine ⟨hPa.1, hPa.2, ?_⟩
  intro u hau hub
  have hu : 0 < u := by linarith
  have hK := K_lower_B m hm2 a b u hab hu (le_trans hα2 (hAu u hau hub))
  rw [← hτdef] at hK
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  set z := (m : ℝ) / 3 + 1 / 6 with hz
  have hz0 : 0 < z := by positivity
  -- target:  τ⁴/24 · S < K
  have hS4 : τ ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) / 8 + 0.08) ^ 2 ≤
      ((m : ℝ) + 1) * (τ ^ 2 * ((τ ^ 2 * (m : ℝ) ^ 2) * (m : ℝ) / 1533.6)) := by
    have h1 := mul_le_mul_of_nonneg_left hS (show 0 ≤ τ ^ 4 / 24 by positivity)
    have e : τ ^ 4 / 24 * (((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) ^ 2 * (10 / 639))) = ((m : ℝ) + 1) * (τ ^ 2 * ((τ ^ 2 * (m : ℝ) ^ 2) * (m : ℝ) / 1533.6)) := by ring
    linarith
  have hτM : τ * (m : ℝ) ≤ 6.0025 * L := by linarith
  have hτ1 : τ ≤ 0.0027 := by
    by_contra h
    push_neg at h
    have : 0.0027 * (m : ℝ) < τ * (m : ℝ) := mul_lt_mul_of_pos_right h hM0
    linarith
  have hτz : τ * z ≤ 2.0009 * L + 0.0005 := by
    rw [hz]
    have e : τ * ((m : ℝ) / 3 + 1 / 6) = τ * (m : ℝ) / 3 + τ / 6 := by ring
    rw [e]; linarith
  have hτ2L : τ ^ 2 * (m : ℝ) ^ 2 ≤ 36.031 * L ^ 2 := by
    have h0 : 0 ≤ τ * (m : ℝ) := by positivity
    have h1 := pow_le_pow_left₀ h0 hτM 2
    nlinarith only [h1]
  have hD : ((m : ℝ) + 1) * (τ ^ 2 * ((τ ^ 2 * (m : ℝ) ^ 2) * (m : ℝ) / 1533.6)) <
      ((m : ℝ) + 1) * (τ / 2 * (τ * z / (1 + τ * z)) * ((m : ℝ) / 6 - 1 / 6)) - τ ^ 2 * (((m : ℝ) + 1) * (0.16 * (z + 0.16 / (m : ℝ)))) := by
    have hpos1 : 0 < 1 + τ * z := by positivity
    have e : τ / 2 * (τ * z / (1 + τ * z)) * ((m : ℝ) / 6 - 1 / 6) = τ ^ 2 * (z * ((m : ℝ) / 6 - 1 / 6) / (2 * (1 + τ * z))) := by
      field_simp
    rw [e]
    have key : (τ ^ 2 * (m : ℝ) ^ 2) * (m : ℝ) / 1533.6 + 0.16 * (z + 0.16 / (m : ℝ)) < z * ((m : ℝ) / 6 - 1 / 6) / (2 * (1 + τ * z)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hm16 : 0.16 / (m : ℝ) ≤ 0.0001 := by rw [div_le_iff₀ hM0]; linarith
      have hL0 : 0 ≤ L := by linarith
      set P := (τ ^ 2 * (m : ℝ) ^ 2) * (m : ℝ) / 1533.6 with hP
      set Q := 0.16 * (z + 0.16 / (m : ℝ)) with hQ
      have hP1 : P ≤ 0.023495 * (L ^ 2 * (m : ℝ)) := by
        rw [hP, div_le_iff₀ (by norm_num)]
        have := mul_le_mul_of_nonneg_right hτ2L hM0.le
        nlinarith only [this, hM0, sq_nonneg L]
      have hP0 : 0 ≤ P := by positivity
      have hQ1 : Q ≤ 0.05334 * (m : ℝ) + 0.0267 := by rw [hQ, hz]; linarith
      have hQ0 : 0 ≤ Q := by positivity
      have hτz0 : 0 ≤ τ * z := by positivity
      have hPτ : P * (τ * z) ≤ (0.023495 * (L ^ 2 * (m : ℝ))) * (2.0009 * L + 0.0005) :=
        mul_le_mul hP1 hτz hτz0 (by positivity)
      have hQτ : Q * (τ * z) ≤ (0.05334 * (m : ℝ) + 0.0267) * (2.0009 * L + 0.0005) :=
        mul_le_mul hQ1 hτz hτz0 (by positivity)
      have hL2M : L ^ 2 * (m : ℝ) ≤ 0.0052 * (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hL2 hM0.le
      have hL3M : L ^ 3 * (m : ℝ) ≤ 0.064 * (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hL3 hM0.le
      have hLM : L * (m : ℝ) ≤ 0.000434 * (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hLle hM0.le
      have hmm : 30001 * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hM hM0.le
      have hLL : L ≤ 0.000434 * (m : ℝ) := hLle
      have e2 : (P + Q) * (2 * (1 + τ * z)) = 2 * P + 2 * Q + 2 * (P * (τ * z)) + 2 * (Q * (τ * z)) := by ring
      rw [e2]
      have ez : z * ((m : ℝ) / 6 - 1 / 6) = (m : ℝ) * (m : ℝ) / 18 - (m : ℝ) / 36 - 1 / 36 := by rw [hz]; ring
      rw [ez]
      nlinarith only [hP1, hP0, hQ1, hQ0, hPτ, hQτ, hL2M, hL3M, hLM, hLL, hmm, hL0, hM0]
    have hτ2' : 0 < τ ^ 2 := by positivity
    have hN : 0 < (m : ℝ) + 1 := by linarith
    have h5 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left key hτ2') hN
    linarith only [h5]
  linarith only [hS4, hD, hK]

/-! ### Part 11 (wDG run 16): the main theorem -/

set_option maxHeartbeats 1000000 in
theorem tail_def (m : ℕ) (hm : 30001 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hτ : b - a < 2 * Real.log 3)
    (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)) :
    (2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Yf m k b + ef m k b)) + 2 <
        ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))) ∨
    ∃ Vm lo : ℕ → ℝ, (∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → Vf m k u ≤ Vm k ∧ lo k ≤ max 0 (Yf m k u - ef m k u)) ∧
      IntervalIntegrable (Jf m) MeasureTheory.volume a b ∧
      (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, Jf m u) / (b - a) ∧
      ∀ u, a < u → u ≤ b → (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
        Real.exp (-((b - a) * lo k)) * Vm k ^ 2 < Kf m a b u := by
  have hm1 : 1 ≤ m := by omega
  have hM : (30001 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < b := by linarith
  have hαpos : 0 < Af b := A_pos hb
  have hlam_eq : (m : ℝ) / Real.sinh (b / 2) = (m : ℝ) * Af b := by unfold Af; ring
  rw [hlam_eq] at hout
  have hpoly : 208 * (m : ℝ) ≤ 2025 * ((m : ℝ) * Af b) ^ 4 := outer_poly (m : ℝ) _ (by positivity) hout
  have hlam : 7.45 ≤ (m : ℝ) * Af b := by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ (m : ℝ) * Af b := by positivity
    have h4 : ((m : ℝ) * Af b) ^ 4 < 7.45 ^ 4 := pow_lt_pow_left₀ h h0 (by norm_num)
    norm_num at h4
    linarith only [hpoly, h4, hM]
  have hτ22 : b - a < 2.2 := by have := log3_lt; linarith
  have hy3 : Real.exp ((b - a) / 2) < 3 := by
    have h : (b - a) / 2 < Real.log 3 := by linarith
    calc Real.exp ((b - a) / 2) < Real.exp (Real.log 3) := Real.exp_lt_exp.mpr h
      _ = 3 := Real.exp_log (by norm_num)
  set α := Af b with hαdef
  set G := (m : ℝ) / 2 - ((m : ℝ) / 2 + 1 / 4) * (Real.sqrt (1 + α ^ 2) - α) - 0.08 / ((m : ℝ) * α) with hGdef
  have hGlb := G_lb (m : ℝ) α (by linarith) hαpos hlam
  have hG0 : 0 ≤ G := by
    have : 0 < (1 + α) * G := by rw [hGdef]; linarith
    exact (pos_of_mul_pos_right this (by linarith)).le
  have hX : ∀ k ∈ Finset.Ico 1 m, 0 ≤ Yf m k b + ef m k b ∧ Yf m k b + ef m k b ≤ (m : ℝ) / 2 - G := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨-, -, -, hn0, -, -, hn3, hY1, hY2, he0, he1⟩ := pt_facts m k hm1 hk'.2.le b hb
    have hY0 : 0 ≤ Yf m k b := le_trans (mul_nonneg (by positivity) hn0) hY1
    refine ⟨by linarith, ?_⟩
    have h1 : Yf m k b ≤ ((m : ℝ) / 2 + 1 / 4) * (Real.sqrt (1 + α ^ 2) - α) :=
      le_trans hY2 (mul_le_mul_of_nonneg_left hn3 (by positivity))
    have h2 : ef m k b ≤ 0.08 / ((m : ℝ) * α) := by
      have e : (2 / 25 : ℝ) / ((m : ℝ) * α) = 0.08 / ((m : ℝ) * α) := by norm_num
      rw [← e]; exact he1
    rw [hGdef]; linarith
  by_cases hD : 8 * (m : ℝ) ≤ Real.exp ((b - a) * G)
  · left
    exact dd_of m (by omega) (b - a) G (by linarith) (fun k => Yf m k b + ef m k b) hX hG0 hD
  · right
    push_neg at hD
    have hL : (b - a) * G < Real.log (8 * (m : ℝ)) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]; exact hD
    rcases lt_or_ge α (1 / 2) with h | h
    · exact jensen_S m hm a b ha hab hτ22 hy3 h hpoly hlam hL
    · exact jensen_B m hm a b ha hab h hlam hL

end WDG234T

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H4_R1.H4 := by
  intro m hm a b ha hab hτ hout
  exact WDG234T.tail_def m hm a b ha hab hτ hout
