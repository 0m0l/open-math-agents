import OMAStatements.S_mo_233020

-- Problem: Diophantine approximation in the Julia set
-- Upstream: formal-conjectures statements/mo-233020.lean:0 (declaration OMA.S_mo_233020.main)
-- Credit: @bdilouya

/- Disproof of the universal claim via part (ii) of Vesselin Dimitrov's
   MathOverflow question 233020. Part (i) is not addressed.

   Prior work and motivation. X. Buff and A. Chéritat, The Brjuno function
   continuously estimates the size of quadratic Siegel disks, preprint
   https://arxiv.org/abs/math/0401044, Section 2.3, Definition 10 and
   Corollary 1, give a distance estimate for nearby periodic points.
   Their estimate suggests another route via slow divergence of the
   Brjuno sum. For the stronger generic irreducibility results of Bousch
   and Lau-Schleicher see also Buff and Tan Lei, The quadratic
   dynatomic curves are smooth and irreducible. No priority claim.

   The proofs below derive the needed estimates directly. Around a fixed
   point x = a/2 we study w ↦ a*w + w^2. At a primitive q-th root of
   unity the q-th return differs from the identity to order at least q+1.
   Perturb the multiplier slightly. On the inner disc this rules out
   short cycles, while a larger displacement on the outer disc rules out
   interior of the filled Julia set in the limit. Nested closed arcs
   avoid all algebraic parameters. Reduction in characteristic two then
   bounds the minimal period by the degree over ℚ(c). -/

namespace Julia233

noncomputable def g (a z : ℂ) : ℂ := a * z + z ^ 2

@[simp] lemma orbit_zero (a : ℂ) (k : ℕ) : (g a)^[k] 0 = 0 :=
  Function.iterate_fixed (show g a 0 = 0 by simp [g]) k

lemma orbit_deriv (a : ℂ) (k : ℕ) : deriv ((g a)^[k]) 0 = a^k := by
  have h : HasDerivAt (g a) a 0 := by
    simpa using! (((hasDerivAt_id' (0 : ℂ)).const_mul a).add
      ((hasDerivAt_id' (0 : ℂ)).pow 2))
  exact (h.iterate 0 (by simp [g]) k).deriv

/-- The second derivative on the inner disc is controlled by Cauchy's estimate.
Applying the mean value inequality twice controls differences of the nonlinear part. -/
lemma orbit_lin {a : ℂ} {R : ℝ} {k : ℕ} (hR : 0 < R) (hR' : R ≤ 1)
    (hbound : ∀ z : ℂ, ‖z‖ ≤ R → ‖(g a)^[k] z‖ ≤ 2) (u v : ℂ)
    (hu : ‖u‖ ≤ R^2/100000) (hv : ‖v‖ ≤ R^2/100000) :
    ‖(g a)^[k] u - (g a)^[k] v - a^k * (u-v)‖ ≤ 1/100 * ‖u-v‖ := by
  let f := (g a)^[k]
  let S := Metric.closedBall (0 : ℂ) (R^2/100000)
  have hS : Convex ℝ S := convex_closedBall _ _
  have hf : Differentiable ℂ f :=
    (show Differentiable ℂ (g a) by unfold g; fun_prop).iterate k
  have hsecond (w : ℂ) (hw : w ∈ S) :
      ‖deriv (deriv f) w‖ ≤ 16 / R^2 := by
    have hw' : ‖w‖ ≤ R^2/100000 := by simpa [S] using hw
    have hs (x : ℂ) (hx : x ∈ Metric.sphere w (R/2)) : ‖f x‖ ≤ 2 := by
      apply hbound
      rw [mem_sphere_iff_norm] at hx
      nlinarith [norm_le_norm_sub_add x w]
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      2 (show 0 < R/2 by positivity) hf.diffContOnCl hs
    rw [show 2 = 1 + (1 : ℕ) by rfl, iteratedDeriv_succ, iteratedDeriv_one] at hc
    refine hc.trans_eq ?_
    norm_num [Nat.factorial]
    ring
  have hfirst (w : ℂ) (hw : w ∈ S) : ‖deriv f w - a^k‖ ≤ 1/100 := by
    have h0 : (0 : ℂ) ∈ S := Metric.mem_closedBall_self (by positivity)
    have h := hS.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf.deriv x) hsecond h0 hw
    rw [sub_zero, show deriv f 0 = a^k from orbit_deriv a k] at h
    have hw' : ‖w‖ ≤ R^2/100000 := by simpa [S] using hw
    refine h.trans ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans ?_)
    field_simp
    norm_num
  have hg (w : ℂ) : HasDerivAt (fun z => f z - a^k * z) (deriv f w - a^k) w := by
    simpa using! (hf w).hasDerivAt.sub ((hasDerivAt_id' w).const_mul (a^k))
  have h := hS.norm_image_sub_le_of_norm_deriv_le
    (fun w _ => (hg w).differentiableAt)
    (fun w hw => (hg w).deriv.symm ▸ hfirst w hw)
    (show v ∈ S by simpa [S] using hv) (show u ∈ S by simpa [S] using hu)
  rw [show f u - a^k * u - (f v - a^k * v) = f u - f v - a^k * (u-v) by ring] at h
  exact h

private lemma orbit_near {a b z : ℂ} {j : ℕ} (hb : ‖b‖ = 1)
    (hsmall : (j:ℝ) * ‖b-a‖ ≤ 1/100)
    (hlin : ‖(g a)^[j] z - a^j * z‖ ≤ 1/100 * ‖z‖)
    (hpart : ‖(g b)^[j] z - (g a)^[j] z - (b^j-a^j)*z‖ ≤ 1/10 * j * ‖b-a‖ * ‖z‖) :
    ‖(g b)^[j] z - b^j * z‖ ≤ 1/50 * ‖z‖ ∧ ‖(g b)^[j] z‖ ≤ 2 * ‖z‖ := by
  have hclose : ‖(g b)^[j] z - b^j * z‖ ≤ 1/50 * ‖z‖ := by
    calc
      _ = ‖((g b)^[j] z - (g a)^[j] z - (b^j-a^j)*z) + ((g a)^[j] z - a^j * z)‖ := by
          congr 1
          ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hpart hlin)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsmall (norm_nonneg z), norm_nonneg z]
  refine ⟨hclose, ?_⟩
  have h := norm_le_norm_sub_add ((g b)^[j] z) (b^j * z)
  rw [norm_mul, norm_pow, hb, one_pow, one_mul] at h
  linarith only [h, hclose, norm_nonneg z]

/-- Replace iterates of one multiplier by those of a nearby multiplier, one step
at a time. The outer iterates of the original map control the propagation of each
error. The powers of the multipliers account for the linear terms exactly. -/
lemma perturb {a b z : ℂ} {q : ℕ} {r : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hr : r ≤ 1) (hsmall : (q:ℝ) * ‖b-a‖ ≤ 1/100)
    (hlin : ∀ k ≤ q, ∀ u v : ℂ, ‖u‖ ≤ r → ‖v‖ ≤ r →
      ‖(g a)^[k] u - (g a)^[k] v - a^k * (u-v)‖ ≤ 1/100 * ‖u-v‖)
    (hz : ‖z‖ ≤ r/8) :
    ‖(g b)^[q] z - (g a)^[q] z - (b^q-a^q)*z‖ ≤ 1/10 * q * ‖b-a‖ * ‖z‖ ∧
    ‖(g b)^[q] z‖ ≤ 2*‖z‖ := by
  have hz' : ‖z‖ ≤ r := by linarith [norm_nonneg z]
  have h0 : ‖(0 : ℂ)‖ ≤ r := by simpa using (norm_nonneg z).trans hz'
  have hbase (j : ℕ) (hj : j ≤ q) : ‖(g a)^[j] z - a^j * z‖ ≤ 1/100 * ‖z‖ := by
    simpa using hlin j hj z 0 hz' h0
  have hsteps (j : ℕ) : ∀ k : ℕ, k + j ≤ q →
      ‖(g a)^[k] ((g b)^[j] z) - (g a)^[k+j] z - a^k * ((b^j - a^j)*z)‖ ≤
        1/10 * j * ‖b-a‖ * ‖z‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro k hkj
      have hj : j ≤ q := by omega
      have hjs : (j:ℝ) * ‖b-a‖ ≤ 1/100 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (norm_nonneg _)).trans hsmall
      let y := (g b)^[j] z
      have hprev : ‖y - (g a)^[j] z - (b^j - a^j)*z‖ ≤ 1/10 * j * ‖b-a‖ * ‖z‖ := by
        simpa [y] using ih 0 (by omega)
      obtain ⟨hclose, hy⟩ := orbit_near hb hjs (hbase j hj) hprev
      change ‖y - b^j * z‖ ≤ _ at hclose
      change ‖y‖ ≤ _ at hy
      have hstep (c : ℂ) (hc : ‖c‖ = 1) : ‖g c y‖ ≤ r := by
        have h := norm_add_le (c*y) (y^2)
        rw [norm_mul, norm_pow, hc, one_mul] at h
        apply le_trans h
        have hy' : ‖y‖ ≤ 1 := by linarith
        nlinarith [norm_nonneg y]
      have hdiff : g b y - g a y = (b-a)*y := by unfold g; ring
      have hdelta := hlin k (by omega) (g b y) (g a y) (hstep _ hb) (hstep _ ha)
      rw [hdiff, norm_mul] at hdelta
      have houter := ih (k+1) (by omega)
      rw [Function.iterate_succ_apply] at houter
      have he : ‖a^k * (b-a) * (y - b^j * z)‖ ≤ ‖b-a‖ * (1/50 * ‖z‖) := by
        rw [norm_mul, norm_mul, norm_pow, ha, one_pow, one_mul]
        exact mul_le_mul_of_nonneg_left hclose (norm_nonneg _)
      rw [Function.iterate_succ_apply' (g b), show k + (j+1) = k + 1 + j by omega]
      calc
        _ = ‖((g a)^[k] (g b y) - (g a)^[k] (g a y) - a^k * ((b-a)*y)) +
            ((g a)^[k] (g a y) - (g a)^[k+1+j] z - a^(k+1) * ((b^j - a^j)*z)) +
            a^k * (b-a) * (y - b^j * z)‖ := by
          congr 1
          dsimp [y]
          rw [pow_succ b j, pow_succ a j, pow_succ a k]
          ring
        _ ≤ _ := (norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add hdelta houter)) he)
        _ ≤ _ := by
          push_cast
          linarith only [mul_le_mul_of_nonneg_left hy (norm_nonneg (b-a)),
            mul_nonneg (norm_nonneg (b-a)) (norm_nonneg z)]
  have hfinal : ‖(g b)^[q] z - (g a)^[q] z - (b^q-a^q)*z‖ ≤ 1/10 * q * ‖b-a‖ * ‖z‖ := by
    simpa using hsteps q 0 (by simp)
  exact ⟨hfinal, (orbit_near hb hsmall (hbase q le_rfl) hfinal).2⟩

end Julia233

namespace Julia233

open OMA.S_mo_233020

lemma conjugacy {a x c : ℂ} (hx : x = a / 2) (hc : c = x - x^2) (k : ℕ) (z : ℂ) :
    (quad c)^[k] (x + z) = x + (g a)^[k] z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, quad, g, hc, hx]
    ring

end Julia233

namespace Julia233

open Polynomial

noncomputable section

private def orbitP (a : ℂ) : ℕ → ℂ[X]
  | 0 => X
  | n+1 => C a * orbitP a n + orbitP a n ^ 2

private lemma eval_orbitP (a z : ℂ) (n : ℕ) :
    (orbitP a n).eval z = (g a)^[n] z := by
  induction n with
  | zero => simp [orbitP]
  | succ n ih =>
    rw [orbitP, eval_add, eval_mul, eval_C, eval_pow, ih, Function.iterate_succ_apply']
    rfl

private lemma orbitP_linear (a : ℂ) (n : ℕ) :
    X ^ 2 ∣ orbitP a n - C (a ^ n) * X := by
  induction n with
  | zero => simp [orbitP]
  | succ n ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨C a * R + (X * R + C (a ^ n)) ^ 2, ?_⟩
    rw [orbitP, sub_eq_iff_eq_add.mp hR, pow_succ a, map_mul]
    ring

private lemma orbitP_commute (a : ℂ) (q : ℕ) :
    (orbitP a q - X).comp (X * (C a + X)) =
      (C a + orbitP a q + X) * (orbitP a q - X) := by
  apply Polynomial.funext
  intro z
  have hg : (X * (C a + X)).eval z = g a z := by
    simp only [eval_mul, eval_X, eval_add, eval_C, g]
    ring
  rw [eval_comp, hg, eval_sub, eval_X, eval_orbitP, ← Function.iterate_succ_apply,
    Function.iterate_succ_apply']
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_orbitP, g]
  ring

/-- After cancelling each known power of X, commutation forces the next
coefficient to vanish unless a raised to the preceding exponent is one. -/
private lemma orbitP_dvd {q : ℕ} {a : ℂ} (ha : IsPrimitiveRoot a q)
    (n : ℕ) (hn : 1 ≤ n) (hnq : n ≤ q) :
    X ^ (n + 1) ∣ orbitP a q - X := by
  induction n, hn using Nat.le_induction with
  | base => simpa [ha.pow_eq_one] using orbitP_linear a q
  | succ n hn ih =>
    obtain ⟨R, hR⟩ := ih (by omega)
    have hc := orbitP_commute a q
    rw [hR, mul_comp, X_pow_comp, mul_pow] at hc
    have he : (C a + X) ^ (n + 1) * R.comp (X * (C a + X)) =
        (C a + orbitP a q + X) * R := by
      apply mul_left_cancel₀ (pow_ne_zero (n + 1) (X_ne_zero : (X : ℂ[X]) ≠ 0))
      rw [← mul_assoc, hc]
      ac_rfl
    have h0 := congrArg (fun p : ℂ[X] => p.eval 0) he
    simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_comp, eval_orbitP,
      orbit_zero, add_zero, zero_mul] at h0
    have hne : a ^ (n + 1) ≠ a := by
      intro h
      apply ha.pow_ne_one_of_pos_of_lt (by omega : n ≠ 0) hnq
      apply mul_right_cancel₀ (ha.ne_zero (by omega))
      rw [← pow_succ, one_mul, h]
    have hd : X ∣ R := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      exact (mul_eq_zero.mp (show (a ^ (n + 1) - a) * R.eval 0 = 0 by
        rw [sub_mul, h0, sub_self])).resolve_left (sub_ne_zero.mpr hne)
    rw [hR, pow_succ X (n + 1)]
    exact mul_dvd_mul_left _ hd

theorem resonance {q : ℕ} (hq : 0 < q) {a : ℂ} (ha : IsPrimitiveRoot a q)
    {r : ℝ} (hr : 0 < r) (_hr1 : r ≤ 1) :
    ∃ M : ℝ, 0 < M ∧
      (∃ z : ℂ, ‖z‖ ≤ r ∧ z ≠ 0 ∧ ‖(g a)^[q] z - z‖ = M * ‖z‖) ∧
      (∀ z : ℂ, ‖z‖ ≤ r → ‖(g a)^[q] z - z‖ ≤ M * ‖z‖) ∧
      (∀ z : ℂ, ‖z‖ ≤ r / 2 → ‖(g a)^[q] z - z‖ ≤ (1/2 : ℝ)^q * M * ‖z‖) := by
  obtain ⟨R, hR⟩ := orbitP_dvd ha q hq le_rfl
  have hfact (z : ℂ) : (g a)^[q] z - z = z ^ (q+1) * R.eval z := by
    simpa only [eval_sub, eval_orbitP, eval_X, eval_mul, eval_pow] using
      congrArg (fun p : ℂ[X] => p.eval z) hR
  -- The orbit of -a reaches zero in one step, so the displacement is nonzero.
  have hne : R ≠ 0 := by
    intro h
    have hz := hfact (-a)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [Function.iterate_succ_apply, show g a (-a) = 0 by unfold g; ring,
      orbit_zero, h, eval_zero, mul_zero, sub_neg_eq_add, zero_add] at hz
    exact ha.ne_zero hq.ne' hz
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r))
    ⟨0, Metric.mem_closedBall_self hr.le⟩ R.differentiable.diffContOnCl
  have hw' : ‖w‖ = r := mem_sphere_zero_iff_norm.mp
    (Metric.frontier_closedBall_subset_sphere hw)
  have hm (z : ℂ) (hz : ‖z‖ ≤ r) : ‖R.eval z‖ ≤ ‖R.eval w‖ :=
    hmax (subset_closure (mem_closedBall_zero_iff.mpr hz))
  have hpos : 0 < ‖R.eval w‖ := by
    by_contra! hw0
    apply hne
    refine R.eq_of_infinite_eval_eq 0
      ((infinite_of_mem_nhds (0 : ℂ) (Metric.closedBall_mem_nhds _ hr)).mono ?_)
    intro z hz
    change R.eval z = (0 : ℂ[X]).eval z
    rw [eval_zero]
    exact norm_le_zero_iff.mp ((hm z (mem_closedBall_zero_iff.mp hz)).trans hw0)
  have heq (z : ℂ) : ‖(g a)^[q] z - z‖ = ‖z‖ ^ q * ‖R.eval z‖ * ‖z‖ := by
    rw [hfact, norm_mul, norm_pow, pow_succ]
    ring
  have hbound (z : ℂ) (s : ℝ) (hz : ‖z‖ ≤ s) (hs : s ≤ r) :
      ‖(g a)^[q] z - z‖ ≤ s ^ q * ‖R.eval w‖ * ‖z‖ := by
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
      (hm z (hz.trans hs)) (norm_nonneg _) (pow_nonneg ((norm_nonneg z).trans hz) _))
      (norm_nonneg _)
  refine ⟨r ^ q * ‖R.eval w‖, by positivity, ⟨w, hw'.le, norm_pos_iff.mp (hw' ▸ hr), ?_⟩,
    fun z hz => hbound z r hz le_rfl, ?_⟩
  · rw [heq, hw']
  · intro z hz
    rw [← mul_assoc ((1/2 : ℝ)^q), ← mul_pow, show (1/2 : ℝ) * r = r/2 by ring]
    exact hbound z (r/2) hz (by linarith)

end

end Julia233

namespace Julia233

private lemma long_blocks {F : ℂ → ℂ} {u z : ℂ} {t d : ℝ}
    (hu : ‖u‖ = 1) (hd : 0 < d)
    (herr : ∀ y : ℂ, ‖y‖ ≤ t / 2 → ‖F y - u * y‖ ≤ d * ‖y‖)
    (hz : ‖z‖ ≤ t / 16) (n : ℕ) (hn : (n:ℝ)*d ≤ 1) : ‖F^[n] z‖ ≤ 3 * ‖z‖ := by
  have hcap (m : ℕ) (hm : (m:ℝ)*d ≤ 1) : Real.exp (m*d) * ‖z‖ ≤ 3 * ‖z‖ :=
    mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hm).trans (by linarith [Real.exp_one_lt_d9])) (norm_nonneg z)
  apply le_trans _ (hcap n hn)
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : (n:ℝ)*d ≤ 1 := by push_cast at hn; nlinarith
    have hnz := ih hn'
    have hy := hnz.trans (hcap n hn')
    have he := herr _ (show ‖F^[n] z‖ ≤ t / 2 by linarith [norm_nonneg z])
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, Real.exp_add]
    have h := norm_le_norm_sub_add (F (F^[n] z)) (u * (F^[n] z))
    rw [norm_mul,hu,one_mul] at h
    calc
      _ ≤ (d+1) * ‖F^[n] z‖ := by linarith
      _ ≤ Real.exp d * (Real.exp (n*d) * ‖z‖) :=
        mul_le_mul (Real.add_one_le_exp _) hnz (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring

private lemma short_blocks {F : ℂ → ℂ} {u z : ℂ} {t d : ℝ}
    (hd : 0 < d)
    (hu1 : 3*d ≤ ‖u-1‖) (hu2 : ‖u-1‖ ≤ 8*d)
    (herr : ∀ y : ℂ, ‖y‖ ≤ t / 2 → ‖F y - u * y‖ ≤ d * ‖y‖)
    (hz : ‖z‖ ≤ t / 16) (n : ℕ) (hn : (n:ℝ)*d ≤ 1/1000) (hn0 : 0 < n)
    (hper : F^[n] z = z) : z = 0 := by
  have h (m : ℕ) (hm : (m:ℝ)*d ≤ 1/1000) :
      ‖F^[m] z - z - (m:ℂ)*((u-1)*z)‖ ≤ m*d*(2*‖z‖) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : (m:ℝ)*d ≤ 1/1000 := by push_cast at hm; nlinarith
      specialize ih hm'
      let y := F^[m] z
      have hy : ‖y-z‖ ≤ 1/100*‖z‖ := by
        have h := norm_le_norm_sub_add (y-z) ((m:ℂ)*((u-1)*z))
        rw [norm_mul, Complex.norm_natCast, norm_mul] at h
        change ‖y-z- _‖ ≤ _ at ih
        linarith [mul_le_mul_of_nonneg_right hu2 (show 0 ≤ (m:ℝ)*‖z‖ by positivity),
          mul_le_mul_of_nonneg_right hm' (norm_nonneg z)]
      have hy' := norm_le_norm_sub_add y z
      have he := herr y (by linarith [norm_nonneg z])
      have hincr : ‖F y-y-(u-1)*z‖ ≤ d*(2*‖z‖) := by
        rw [show F y-y-(u-1)*z = F y-u*y+(u-1)*(y-z) by ring]
        refine (norm_add_le ..).trans ?_
        rw [norm_mul]
        linarith [mul_le_mul_of_nonneg_left (show ‖y‖ ≤ 101/100*‖z‖ by linarith) hd.le,
          mul_le_mul hu2 hy (norm_nonneg _) (by positivity), mul_nonneg hd.le (norm_nonneg z)]
      rw [Function.iterate_succ_apply', Nat.cast_succ, Nat.cast_succ,
        show F (F^[m] z) - z - ((m:ℂ)+1)*((u-1)*z) =
          F^[m] z - z - (m:ℂ)*((u-1)*z) + (F y-y-(u-1)*z) by unfold y; ring]
      exact (norm_add_le ..).trans ((add_le_add ih hincr).trans_eq (by ring))
  specialize h n hn
  rw [hper, sub_self, zero_sub, norm_neg, norm_mul, Complex.norm_natCast, norm_mul] at h
  by_contra hne
  have hpos : 0 < (n:ℝ)*d*‖z‖ := by positivity
  linarith [mul_le_mul_of_nonneg_right hu1 (show 0 ≤ (n:ℝ)*‖z‖ by positivity)]


theorem block_step {a : ℂ} {q D : ℕ} {t : ℝ} (ha : ‖a‖ = 1)
    (hq : 0 < q) (hD : 1000000 ≤ D) (ht : t ≤ 1)
    (hu1 : 3 / (D:ℝ) ≤ ‖a^q-1‖) (hu2 : ‖a^q-1‖ ≤ 8 / (D:ℝ))
    (hshort : ∀ j ≤ q, ∀ y : ℂ, ‖y‖ ≤ t → ‖(g a)^[j] y‖ ≤ 2*‖y‖)
    (herr : ∀ y : ℂ, ‖y‖ ≤ t / 2 → ‖(g a)^[q] y - a^q * y‖ ≤ 1 / (D:ℝ) * ‖y‖) :
    (∀ k ≤ q * D, ∀ z : ℂ, ‖z‖ ≤ t / 16 → ‖(g a)^[k] z‖ ≤ 2) ∧
    (∀ n : ℕ, 0 < n → 1000 * n ≤ D → ∀ z : ℂ, ‖z‖ ≤ t / 16 → (g a)^[n] z = z → z = 0) := by
  have hD' : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hd : 0 < 1 / (D:ℝ) := by positivity
  have hu : ‖a^q‖ = 1 := by simp [norm_pow, ha]
  constructor
  · intro k hk z hz
    have hk' : k/q ≤ D := Nat.div_le_of_le_mul hk
    have hk'' : ((k/q:ℕ):ℝ) * (1 / D) ≤ 1 := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hD', one_mul]
      exact_mod_cast hk'
    have h := long_blocks hu hd herr hz _ hk''
    rw [← Function.iterate_mul] at h
    have h' := hshort (k%q) (Nat.mod_lt _ hq).le _ (show ‖(g a)^[q*(k/q)] z‖ ≤ t by
      linarith [norm_nonneg z])
    rw [← Function.iterate_add_apply, Nat.mod_add_div] at h'
    linarith
  · intro n hn hnD z hz hper
    have hn' : (n:ℝ) * (1 / D) ≤ 1/1000 := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hD' (by norm_num), one_mul, mul_comm]
      exact_mod_cast hnD
    apply short_blocks hd (by simpa only [← mul_div_assoc, mul_one] using
      (show 3 * (1 / (D:ℝ)) ≤ ‖a^q-1‖ by rw [← mul_div_assoc, mul_one]; exact hu1))
      (by rw [← mul_div_assoc, mul_one]; exact hu2) herr hz n hn' hn
    rw [← Function.iterate_mul, Nat.mul_comm, Function.iterate_mul]
    exact Function.iterate_fixed hper q

end Julia233

namespace Julia233

noncomputable section

private def angleRoot (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / n)

private lemma angle_bounds {n : ℕ} (hn : 100 ≤ n) :
    4 / (n : ℝ) ≤ ‖angleRoot n - 1‖ ∧ ‖angleRoot n - 1‖ ≤ 7 / (n : ℝ) := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hx : 0 ≤ Real.pi / n := by positivity
  have hx' : Real.pi / n ≤ Real.pi / 2 := by gcongr; linarith
  have hlow : 4 / (n : ℝ) ≤ 2 * Real.sin (Real.pi / n) := by
    calc
      _ = 2 * (2 / Real.pi * (Real.pi / n)) := by
        have := Real.pi_pos
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_le_sin hx hx') (by norm_num)
  have harg : 2 * (Real.pi : ℂ) * Complex.I / n =
      Complex.I * ((2 * Real.pi / n : ℝ) : ℂ) := by
    push_cast
    ring
  rw [angleRoot, harg, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi / n / 2 = Real.pi / n by ring,
    Real.norm_eq_abs, abs_of_nonneg ((by positivity : 0 ≤ 4 / (n : ℝ)).trans hlow)]
  refine ⟨hlow, ?_⟩
  calc
    _ ≤ 2 * (Real.pi / n) := mul_le_mul_of_nonneg_left (Real.sin_le hx) (by norm_num)
    _ ≤ _ := by rw [← mul_div_assoc]; gcongr; linarith [Real.pi_lt_d2]

private lemma angle_inv {w : ℂ} (hw : ‖w‖ = 1) : ‖w⁻¹ - 1‖ = ‖w - 1‖ := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  calc
    _ = ‖w * (w⁻¹ - 1)‖ := by rw [norm_mul, hw, one_mul]
    _ = _ := by rw [mul_sub, mul_inv_cancel₀ hw0, mul_one, norm_sub_rev]

/-- The two opposite choices of angular increment are separated enough
to keep at least one of the closed neighborhoods away from any given point. -/
private lemma angle_avoid {n : ℕ} (hn : 100 ≤ n) {a : ℂ} (ha : ‖a‖ = 1) (avoid : ℂ) :
    ∃ x : ℂ, (x = angleRoot n ∨ x = (angleRoot n)⁻¹) ∧
      1 / (n : ℝ) < ‖avoid - a * x‖ := by
  let w := angleRoot n
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hw : ‖w‖ = 1 := (Complex.isPrimitiveRoot_exp n (by omega)).norm'_eq_one (by omega)
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  obtain ⟨hlo, hup⟩ : 4 / (n : ℝ) ≤ ‖w - 1‖ ∧ ‖w - 1‖ ≤ 7 / (n : ℝ) :=
    angle_bounds hn
  have hplus : 1 ≤ ‖w + 1‖ := by
    have hsum := norm_sub_le (w+1) (w-1)
    rw [show w+1-(w-1) = 2 by ring, Complex.norm_ofNat] at hsum
    have ht : 7 / (n : ℝ) ≤ 1 := by rw [div_le_iff₀ hp]; linarith
    linarith
  have hsep : 2 * (1 / (n : ℝ)) < ‖a * w - a * w⁻¹‖ := by
    calc
      _ < 4 / (n : ℝ) := by rw [← mul_div_assoc]; gcongr; norm_num
      _ ≤ ‖w - 1‖ := hlo
      _ ≤ ‖w - 1‖ * ‖w + 1‖ := le_mul_of_one_le_right (norm_nonneg _) hplus
      _ = _ := by
        have he : (w-1)*(w+1) = w*(w-w⁻¹) := by
          rw [mul_sub w w _, mul_inv_cancel₀ hw0]
          ring
        rw [← norm_mul, he, norm_mul, hw, ← mul_sub, norm_mul, ha]
  by_cases h : 1 / (n : ℝ) < ‖avoid - a * w‖
  · exact ⟨w, Or.inl rfl, h⟩
  have ht := norm_sub_le_norm_sub_add_norm_sub (a*w) avoid (a*w⁻¹)
  rw [norm_sub_rev (a*w) avoid] at ht
  exact ⟨w⁻¹, Or.inr rfl, by linarith⟩

private lemma angle_primitive {a x : ℂ} {q D : ℕ} (hN : 0 < q * D) (hdvd : q ∣ D)
    (ha : IsPrimitiveRoot a q) (hx : IsPrimitiveRoot x (q*D)) :
    IsPrimitiveRoot (a*x) (q*D) := by
  have he : (a*x)^q = x^q := by rw [mul_pow, ha.pow_eq_one, one_mul]
  refine ⟨by rw [pow_mul, he, ← pow_mul, hx.pow_eq_one], ?_⟩
  intro m hm
  have hD : D ∣ m := by
    apply (hx.pow hN (show q * D = q * D from rfl)).dvd_of_pow_eq_one
    rw [← he, ← pow_mul, Nat.mul_comm q m, pow_mul, hm, one_pow]
  rw [mul_pow, (ha.pow_eq_one_iff_dvd m).mpr (hdvd.trans hD), one_mul] at hm
  exact hx.dvd_of_pow_eq_one m hm

private lemma angle_pow_lip {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (q : ℕ) :
    ‖u^q - v^q‖ ≤ (q : ℝ) * ‖u-v‖ := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      _ = ‖(u^q - v^q) * u + v^q * (u-v)‖ := by
        rw [pow_succ, pow_succ]
        congr 1
        ring
      _ ≤ ‖(u^q - v^q) * u‖ + ‖v^q * (u-v)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, norm_mul, norm_pow, hu, hv, one_pow, Nat.cast_succ]
        linarith

theorem next_angle {q D : ℕ} {a : ℂ} (hq : 100 ≤ q) (hD : 1000000 ≤ D) (hdvd : q ∣ D)
    (ha : IsPrimitiveRoot a q) (avoid : ℂ) :
    ∃ b : ℂ, IsPrimitiveRoot b (q*D) ∧ ‖b‖ = 1 ∧
      ∀ u : ℂ, ‖u‖ = 1 → ‖u - b‖ ≤ 1 / (100 * ((q*D : ℕ) : ℝ)) →
        u ≠ avoid ∧ ‖u - a‖ ≤ 1 / (100 * (q : ℝ)) ∧
        (q : ℝ) * ‖u-a‖ ≤ 8 / (D : ℝ) ∧
        3 / (D : ℝ) ≤ ‖u^q-1‖ ∧ ‖u^q-1‖ ≤ 8 / (D : ℝ) := by
  have hN : 100 ≤ q * D := hq.trans (Nat.le_mul_of_pos_right q (by omega))
  have hN0 : 0 < q * D := by omega
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hD' : (1000000 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : 0 < (D : ℝ) := by linarith
  have ha' := ha.norm'_eq_one (by omega)
  obtain ⟨x, hx, havoid⟩ := angle_avoid hN ha' avoid
  have hw : IsPrimitiveRoot (angleRoot (q*D)) (q*D) :=
    Complex.isPrimitiveRoot_exp _ hN0.ne'
  have he : angleRoot (q*D) ^ q = angleRoot D := by
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    unfold angleRoot
    rw [← Complex.exp_nat_mul, Nat.cast_mul]
    congr 1
    field_simp
  have hbounds : IsPrimitiveRoot x (q*D) ∧ ‖x-1‖ ≤ 7 / ((q*D : ℕ) : ℝ) ∧
      4 / (D : ℝ) ≤ ‖x^q-1‖ ∧ ‖x^q-1‖ ≤ 7 / (D : ℝ) := by
    have hlarge := angle_bounds (show 100 ≤ D by omega)
    have hsmall := (angle_bounds hN).2
    rcases hx with rfl | rfl
    · rw [he]
      exact ⟨hw, hsmall, hlarge⟩
    · rw [angle_inv (hw.norm'_eq_one hN0.ne'), inv_pow, he,
        angle_inv (show ‖angleRoot D‖ = 1 from
          (Complex.isPrimitiveRoot_exp D (by omega)).norm'_eq_one (by omega))]
      exact ⟨hw.inv, hsmall, hlarge⟩
  obtain ⟨hxprim, hxsmall, hlo, hup⟩ := hbounds
  have hb := angle_primitive hN0 hdvd ha hxprim
  have hb' := hb.norm'_eq_one hN0.ne'
  refine ⟨a*x, hb, hb', ?_⟩
  intro u hu hub
  have hnear : ‖u-a*x‖ ≤ 1 / ((q*D : ℕ) : ℝ) := by
    refine hub.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    linarith [show 0 < ((q*D : ℕ) : ℝ) by positivity]
  have hdiff : (q : ℝ) * ‖u-a*x‖ ≤ 1 / (D : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hnear hq0.le).trans_eq ?_
    rw [Nat.cast_mul]
    field_simp
  have hqa : (q : ℝ) * ‖u-a‖ ≤ 8 / (D : ℝ) := by
    have ht := norm_sub_le_norm_sub_add_norm_sub u (a*x) a
    rw [show a*x-a = a*(x-1) by ring, norm_mul, ha', one_mul] at ht
    refine (mul_le_mul_of_nonneg_left (ht.trans (add_le_add hnear hxsmall)) hq0.le).trans_eq ?_
    rw [Nat.cast_mul]
    field_simp
    ring
  refine ⟨fun h => (not_lt_of_ge hnear) (h.symm ▸ havoid), ?_, hqa, ?_⟩
  · apply le_of_mul_le_mul_left _ hq0
    refine hqa.trans ?_
    field_simp
    linarith
  · have hpow := (angle_pow_lip hu hb' q).trans hdiff
    have h := abs_norm_sub_norm_le (u^q-1) ((a*x)^q-1)
    rw [sub_sub_sub_cancel_right] at h
    have hh := h.trans hpow
    rw [mul_pow, ha.pow_eq_one, one_mul] at hh
    obtain ⟨h₁, h₂⟩ := abs_le.mp hh
    simp only [div_eq_mul_inv] at h₁ h₂ hlo hup ⊢
    constructor <;> linarith only [h₁, h₂, hlo, hup]

end

end Julia233

namespace Julia233

/-- Round the desired denominator up to a multiple of q. The rounding error
in the product M D is at most q M, hence at most one. -/
theorem choose_D {q : ℕ} {M : ℝ} (hq : 100 ≤ q) (hM : 0 < M)
    (hM' : M ≤ (1/2 : ℝ)^q) :
    ∃ D : ℕ, 1000000 ≤ D ∧ 1000 * 2^q ≤ D ∧ q ∣ D ∧
      1000000 / (D : ℝ) ≤ M ∧ (1/2 : ℝ)^q * M ≤ (1/10) / (D : ℝ) := by
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hMq : 0 < M * q := by positivity
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)] at hM'
  have hround : M * q ≤ 1 := by
    have ht : (q : ℝ) ≤ 2^q := by exact_mod_cast q.lt_two_pow_self.le
    exact (mul_le_mul_of_nonneg_left ht hM.le).trans hM'
  let D := q * ⌈1000000 / (M * q)⌉₊
  have hD : M * (D : ℝ) = (⌈1000000 / (M * q)⌉₊ : ℝ) * (M * q) := by
    unfold D
    rw [Nat.cast_mul]
    ring
  have hlo : 1000000 ≤ M * (D : ℝ) := by
    rw [hD, ← div_le_iff₀ hMq]
    exact Nat.le_ceil _
  have hup : M * (D : ℝ) ≤ 1000001 := by
    rw [hD]
    have ht := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (show 0 ≤ 1000000 / (M * q) by positivity)) hMq
    rw [add_mul, div_mul_cancel₀ _ hMq.ne', one_mul] at ht
    linarith only [ht, hround]
  have hlarge : (10000010 : ℝ) ≤ 2^q := by
    calc
      _ ≤ (2 : ℝ)^24 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsize : 1000000 * (2 : ℝ)^q ≤ D := by
    calc
      _ ≤ M * D * (2 : ℝ)^q := mul_le_mul_of_nonneg_right hlo (by positivity)
      _ = M * 2^q * D := by ring
      _ ≤ D := mul_le_of_le_one_left (Nat.cast_nonneg D) hM'
  have hs : (1000000 : ℝ) ≤ D := by linarith only [hlarge, hsize]
  have hD0 : (0 : ℝ) < D := by linarith only [hs]
  refine ⟨D, by exact_mod_cast hs, ?_, dvd_mul_right _ _, (div_le_iff₀ hD0).mpr hlo, ?_⟩
  · exact_mod_cast (show 1000 * (2 : ℝ)^q ≤ D by linarith only [hlarge, hsize])
  · rw [le_div_iff₀ hD0, div_pow, one_pow, div_mul_eq_mul_div, one_mul,
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hup, hlarge]

end Julia233

namespace Julia233

private lemma initial_bound {a : ℂ} (ha : ‖a‖ = 1) {z : ℂ}
    (hz : ‖z‖ ≤ (1/2:ℝ)^(100:ℕ)) (k : ℕ) (hk : k ≤ 1000000) :
    ‖(g a)^[k] z‖ ≤ 2 := by
  have hz' : ‖z‖ ≤ 1 / 4000000 := hz.trans (by norm_num)
  have hcap (n : ℕ) (hn : n ≤ 1000000) : (1 + (n:ℝ)/1000000) * ‖z‖ ≤ 2 * ‖z‖ := by
    have hn' : (n:ℝ) ≤ 1000000 := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hstep (n : ℕ) (hn : n ≤ 1000000) : ‖(g a)^[n] z‖ ≤ (1 + (n:ℝ)/1000000) * ‖z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' := Nat.le_of_succ_le hn
      specialize ih hn'
      have hy := ih.trans (hcap n hn')
      have hs : ‖(g a)^[n] z‖ ^ 2 ≤ ‖z‖ / 1000000 := by
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
        nlinarith only [h2, mul_le_mul_of_nonneg_right hz' (norm_nonneg z)]
      rw [Function.iterate_succ_apply', g, Nat.cast_succ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, ha, one_mul, norm_pow]
      linarith only [ih, hs]
  exact (hstep k hk).trans ((hcap k hk).trans (by linarith))

theorem initial : ∃ (q : ℕ) (a : ℂ), 100 * (100:ℕ)^2 ≤ q ∧ IsPrimitiveRoot a q ∧
    ‖a‖ = 1 ∧ ∀ k ≤ q, ∀ z : ℂ, ‖z‖ ≤ (1/2:ℝ)^(100:ℕ) → ‖(g a)^[k] z‖ ≤ 2 := by
  have hn : (1000000 : ℕ) ≠ 0 := by norm_num
  have hp := Complex.isPrimitiveRoot_exp 1000000 hn
  have ha := hp.norm'_eq_one hn
  exact ⟨1000000, _, by norm_num, hp, ha, fun k hk _ hz => initial_bound ha hz k hk⟩

theorem scale {s q D : ℕ} (hs : 100 ≤ s) (hq : 100*s^2 ≤ q) (hD : 1000 * 2^q ≤ D) :
    100*(4*s)^2 ≤ q*D ∧ 1000*2^((4*s)^2) ≤ D ∧
      (1/2:ℝ)^(4*s) ≤ ((1/2:ℝ)^s)^2 / 100000 / 8 / 16 := by
  have hD' : 16 ≤ D := by
    have : 0 < (2:ℕ)^q := by positivity
    omega
  refine ⟨?_, ?_, ?_⟩
  · calc
      100*(4*s)^2 = (100*s^2)*16 := by ring
      _ ≤ q*D := Nat.mul_le_mul hq hD'
  · have hs' : (4*s)^2 ≤ q := by nlinarith
    exact (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_right (by decide) hs')).trans hD
  · have hpow : (1/2:ℝ)^(s*2) ≤ 1/100000/8/16 := by
      exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num) (by omega : 24 ≤ s*2)).trans (by norm_num)
    rw [show 4*s = s*2+s*2 by omega, pow_add, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (1/2:ℝ)^(s*2))).trans_eq (by ring)

end Julia233

namespace Julia233

structure Stage (s : ℕ) where
  q : ℕ
  a : ℂ
  hs : 100 ≤ s
  hq : 100*s^2 ≤ q
  root : IsPrimitiveRoot a q
  unit : ‖a‖ = 1
  bound : ∀ k ≤ q, ∀ z : ℂ, ‖z‖ ≤ (1/2:ℝ)^s → ‖(g a)^[k] z‖ ≤ 2

def Near {s : ℕ} (A : Stage s) (u : ℂ) : Prop :=
  ‖u - A.a‖ ≤ 1 / (100 * (A.q:ℝ))

def Works {s : ℕ} (A : Stage s) (B : Stage (4*s)) (v : ℂ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → Near B u → u ≠ v ∧ Near A u ∧
    (∀ n : ℕ, 0 < n → n ≤ 2^((4*s)^2) → ∀ z : ℂ, ‖z‖ ≤ (1/2:ℝ)^(4*s) →
      (g u)^[n] z = z → z = 0) ∧
    (∃ (q D : ℕ) (z : ℂ), 1000000 ≤ D ∧ z ≠ 0 ∧ ‖z‖ ≤ (1/2:ℝ)^s ∧
      ‖u^q-1‖ ≤ 8 / (D:ℝ) ∧ ‖(g u)^[q] z‖ ≤ 2 * ‖z‖ ∧
      100000 / (D:ℝ) * ‖z‖ ≤ ‖(g u)^[q] z - z‖)

end Julia233

namespace Julia233

/-- At an exact rational rotation, the normalized displacement loses a factor
of at least 2^q on halving the radius. -/
private lemma displacement {q : ℕ} {a : ℂ} {t : ℝ} (hq : 0 < q)
    (ha : IsPrimitiveRoot a q) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (hlin : ∀ y : ℂ, ‖y‖ ≤ 2*t → ‖(g a)^[q] y - y‖ ≤ 1/100 * ‖y‖) :
    ∃ M : ℝ, 0 < M ∧ M ≤ (1/2:ℝ)^q ∧
      (∃ z : ℂ, ‖z‖ ≤ t ∧ z ≠ 0 ∧ ‖(g a)^[q] z - z‖ = M * ‖z‖) ∧
      (∀ z : ℂ, ‖z‖ ≤ t / 2 → ‖(g a)^[q] z - z‖ ≤ (1/2 : ℝ)^q * M * ‖z‖) := by
  obtain ⟨M,hM,⟨z,hz,hne,he⟩,_,hhalf⟩ := resonance hq ha ht (by linarith)
  obtain ⟨N,_,⟨w,hw,hne',he'⟩,_,hfull⟩ := resonance hq ha (by positivity) ht'
  have hN : N ≤ 1/100 :=
    le_of_mul_le_mul_right (he'.symm.le.trans (hlin w hw)) (norm_pos_iff.mpr hne')
  refine ⟨M,hM,?_,⟨z,hz,hne,he⟩,hhalf⟩
  have h := le_of_mul_le_mul_right
    (he.symm.le.trans (hfull z (by linarith))) (norm_pos_iff.mpr hne)
  exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith))

/-- On a smaller disc the linear detuning dominates all nonlinear terms.
On the larger disc there is a witness where the opposite holds. -/
private lemma detune {a u : ℂ} {q D : ℕ} {t M : ℝ}
    (ha : ‖a‖ = 1) (hu : ‖u‖ = 1) (hroot : a^q = 1) (ht : 0 < t) (ht' : 8*t ≤ 1)
    (hD : 1000000 ≤ D) (hlo : 1000000 / (D:ℝ) ≤ M)
    (hhi : (1/2:ℝ)^q * M ≤ (1/10) / (D:ℝ))
    (hw : ∃ z : ℂ, ‖z‖ ≤ t ∧ z ≠ 0 ∧ ‖(g a)^[q] z - z‖ = M * ‖z‖)
    (hh : ∀ z : ℂ, ‖z‖ ≤ t / 2 → ‖(g a)^[q] z - z‖ ≤ (1/2 : ℝ)^q * M * ‖z‖)
    (hlin : ∀ k ≤ q, ∀ x y : ℂ, ‖x‖ ≤ 8*t → ‖y‖ ≤ 8*t →
      ‖(g a)^[k] x - (g a)^[k] y - a^k * (x-y)‖ ≤ 1/100 * ‖x-y‖)
    (hclose : (q:ℝ) * ‖u-a‖ ≤ 8 / (D:ℝ)) (hu2 : ‖u^q-1‖ ≤ 8 / (D:ℝ)) :
    (∀ j ≤ q, ∀ y : ℂ, ‖y‖ ≤ t → ‖(g u)^[j] y‖ ≤ 2 * ‖y‖) ∧
    (∀ y : ℂ, ‖y‖ ≤ t / 2 → ‖(g u)^[q] y - u^q * y‖ ≤ 1 / (D:ℝ) * ‖y‖) ∧
    ∃ z : ℂ, ‖z‖ ≤ t ∧ z ≠ 0 ∧ 100000 / (D:ℝ) * ‖z‖ ≤ ‖(g u)^[q] z - z‖ := by
  have hD' : (1000000:ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0:ℝ) < D := by linarith
  have hs : (q:ℝ) * ‖u-a‖ ≤ 1/100 :=
    hclose.trans ((div_le_iff₀ hp).mpr (by linarith))
  have he (y : ℂ) (hy : ‖y‖ ≤ t) :
      ‖(g u)^[q] y - (g a)^[q] y - (u^q-1)*y‖ ≤ (8/10) / (D:ℝ) * ‖y‖ := by
    have h := (perturb ha hu ht' hs hlin (z := y) (by linarith)).1
    rw [hroot] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [show 8 / (D:ℝ) = 10 * ((8/10) / D) by ring]) (norm_nonneg _))
  refine ⟨?_,?_,?_⟩
  · intro j hj y hy
    have hs' : (j:ℝ)*‖u-a‖ ≤ 1/100 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (norm_nonneg _)).trans hs
    exact (perturb ha hu ht' hs' (fun k hk => hlin k (hk.trans hj)) (z := y) (by linarith)).2
  · intro y hy
    rw [show (g u)^[q] y - u^q*y =
      (g u)^[q] y - (g a)^[q] y - (u^q-1)*y + ((g a)^[q] y-y) by ring]
    refine (norm_add_le ..).trans ((add_le_add (he y (by linarith)) (hh y hy)).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ (8/10) / (D:ℝ) + (1/10) / D := by gcongr
      _ ≤ _ := by rw [← add_div]; gcongr; norm_num
  · obtain ⟨z,hz,hne,heq⟩ := hw
    refine ⟨z,hz,hne,?_⟩
    have h := norm_le_norm_sub_add ((g a)^[q] z - z) ((g u)^[q] z - z)
    have h1 : ‖(g a)^[q] z - z - ((g u)^[q] z - z)‖ ≤
        (8/10)/(D:ℝ)*‖z‖ + 8/(D:ℝ)*‖z‖ := by
      rw [sub_sub_sub_cancel_right, norm_sub_rev]
      refine (norm_le_norm_sub_add _ ((u^q-1)*z)).trans (add_le_add (he z hz) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hu2 (norm_nonneg _)
    have h2 : 100000 / (D:ℝ) + ((8/10)/D + 8/D) ≤ M := by
      refine le_trans ?_ hlo
      rw [← add_div, ← add_div]
      gcongr
      norm_num
    linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg z)]


theorem step {s : ℕ} (A : Stage s) (v : ℂ) : ∃ B : Stage (4*s), Works A B v := by
  let R := (1/2:ℝ)^s
  let t := R^2 / 100000 / 8
  have hR : 0 < R := by unfold R; positivity
  have hR' : R ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht : 0 < t := by unfold t; positivity
  have htR : 8*t ≤ R := by unfold t; nlinarith
  have ht' : 8*t ≤ 1 := htR.trans hR'
  have hq : 100 ≤ A.q := by nlinarith [A.hs,A.hq]
  have hq0 : 0 < A.q := by omega
  have hlin (k : ℕ) (hk : k ≤ A.q) (x y : ℂ) (hx : ‖x‖ ≤ 8*t) (hy : ‖y‖ ≤ 8*t) :
      ‖(g A.a)^[k] x - (g A.a)^[k] y - A.a^k * (x-y)‖ ≤ 1/100 * ‖x-y‖ :=
    orbit_lin hR hR' (A.bound k hk) _ _ (by unfold t at hx; linarith)
      (by unfold t at hy; linarith)
  have hr (y : ℂ) (hy : ‖y‖ ≤ 2*t) : ‖(g A.a)^[A.q] y - y‖ ≤ 1/100 * ‖y‖ := by
    simpa [A.root.pow_eq_one] using hlin A.q le_rfl y 0 (by linarith) (by simp; positivity)
  obtain ⟨M,hM,hM',hw,hh⟩ := displacement hq0 A.root ht (by linarith) hr
  obtain ⟨D,hD,hd,hdvd,hlo,hhi⟩ := choose_D hq hM hM'
  obtain ⟨hqd,hperiod,hsmall⟩ := scale A.hs A.hq hd
  obtain ⟨b,hb,hbu,hangle⟩ := next_angle hq hD hdvd A.root v
  have all_u (u : ℂ) (hu : ‖u‖ = 1) (hnear : ‖u-b‖ ≤ 1 / (100 * ((A.q*D:ℕ):ℝ))) :
      (∀ k ≤ A.q*D, ∀ z : ℂ, ‖z‖ ≤ (1/2:ℝ)^(4*s) → ‖(g u)^[k] z‖ ≤ 2) ∧
      u ≠ v ∧ Near A u ∧
      (∀ n : ℕ, 0 < n → n ≤ 2^((4*s)^2) → ∀ z : ℂ, ‖z‖ ≤ (1/2:ℝ)^(4*s) →
        (g u)^[n] z = z → z = 0) ∧
      (∃ (q D : ℕ) (z : ℂ), 1000000 ≤ D ∧ z ≠ 0 ∧ ‖z‖ ≤ (1/2:ℝ)^s ∧
        ‖u^q-1‖ ≤ 8 / (D:ℝ) ∧ ‖(g u)^[q] z‖ ≤ 2 * ‖z‖ ∧
        100000 / (D:ℝ) * ‖z‖ ≤ ‖(g u)^[q] z - z‖) := by
    obtain ⟨hne,hold,hclose,hu1,hu2⟩ := hangle u hu hnear
    obtain ⟨hshort,herr,z,hz,hne',hz'⟩ := detune A.unit hu A.root.pow_eq_one ht ht'
      hD hlo hhi hw hh hlin hclose hu2
    obtain ⟨hbound,hexcl⟩ := block_step hu hq0 hD (by linarith : t ≤ 1) hu1 hu2 hshort herr
    exact ⟨fun k hk w hw' => hbound k hk w (hw'.trans hsmall), hne, hold,
      fun n hn hn' w hw' => hexcl n hn ((Nat.mul_le_mul_left _ hn').trans hperiod) w (hw'.trans hsmall),
      A.q,D,z,hD,hne',hz.trans (by change t ≤ R; linarith),hu2,hshort A.q le_rfl z hz,hz'⟩
  have hbound := (all_u b hbu (by rw [sub_self, norm_zero]; positivity)).1
  exact ⟨⟨A.q*D,b,by have := A.hs; omega,hqd,hb,hbu,hbound⟩,
    fun u hu hnear => (all_u u hu hnear).2⟩

end Julia233

namespace Julia233

open Polynomial

theorem avoid_sequence : ∃ e : ℕ → ℂ, ∀ u : ℂ, (∀ i : ℕ, u ≠ e i) →
    Transcendental ℚ (u/2 - (u/2)^2) := by
  let : Countable ℚ[X] :=
    (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable
  have hc : (⋃ p : ℚ[X], p.rootSet ℂ).Countable :=
    Set.countable_iUnion fun p => (p.rootSet_finite ℂ).countable
  obtain ⟨e,he⟩ := Set.countable_iff_exists_subset_range.mp hc
  refine ⟨e, ?_⟩
  intro u hu
  have ht : Transcendental ℚ u := by
    rintro ⟨p, hp, hpu⟩
    obtain ⟨i,hi⟩ := he (Set.mem_iUnion.mpr ⟨p, mem_rootSet.mpr ⟨hp,hpu⟩⟩)
    exact hu i hi.symm
  let f := C (1/2 : ℚ) * X
  have hf : f.natDegree = 1 := natDegree_C_mul_X _ (by norm_num)
  have hd : (f - f^2).natDegree ≠ 0 := by
    have hlt : f.natDegree < (f^2).natDegree := by rw [natDegree_pow, hf]; decide
    rw [natDegree_sub_eq_right_of_natDegree_lt hlt, natDegree_pow, hf]
    decide
  have heval : aeval u (f - f^2) = u/2 - (u/2)^2 := by
    norm_num [f]
    ring
  rw [← heval]
  apply ht.aeval _ hd
  rw [mem_nonZeroDivisors_iff_ne_zero, Ne, leadingCoeff_eq_zero]
  exact ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd)

theorem common_unit (a : ℕ → ℂ) (r : ℕ → ℝ) (ha : ∀ j, ‖a j‖ = 1)
    (hr : ∀ j, 0 < r j)
    (hnest : ∀ j : ℕ, ∀ u : ℂ, ‖u‖ = 1 → ‖u - a (j+1)‖ ≤ r (j+1) →
      ‖u - a j‖ ≤ r j) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j, ‖u - a j‖ ≤ r j := by
  let S (j : ℕ) := {u : ℂ | ‖u‖ = 1 ∧ ‖u - a j‖ ≤ r j}
  have hclosed (j : ℕ) : IsClosed (S j) :=
    (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  have hcompact : IsCompact (S 0) := by
    apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (hclosed 0)
    intro u hu
    simpa using hu.1.le
  have hne (j : ℕ) : (S j).Nonempty :=
    ⟨a j, ha j, by simpa using (hr j).le⟩
  have hdec (j : ℕ) : S (j+1) ⊆ S j := fun u h => ⟨h.1, hnest j u h.1 h.2⟩
  obtain ⟨u, hu⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hdec hne hcompact hclosed
  exact ⟨u, (Set.mem_iInter.mp hu 0).1, fun j => (Set.mem_iInter.mp hu j).2⟩

end Julia233

namespace Julia233

open OMA.S_mo_233020

private lemma bounded_orbit {a x c z : ℂ} (hx : x = a / 2) (hc : c = x - x^2)
    (ha : ‖a‖ = 1) (hz : x + z ∈ filledJulia c) (k : ℕ) : ‖(g a)^[k] z‖ ≤ 2 := by
  change Bornology.IsBounded (Set.range fun n : ℕ => (quad c)^[n] (x+z)) at hz
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hz
  have hbound (n : ℕ) : ‖(g a)^[n] z‖ ≤ C + ‖x‖ := by
    have h : ‖(quad c)^[n] (x+z)‖ ≤ C := hC _ (Set.mem_range_self n)
    rw [conjugacy hx hc] at h
    have hs := norm_sub_le (x + (g a)^[n] z) x
    rw [add_sub_cancel_left] at hs
    exact hs.trans (add_le_add_left h _)
  by_contra! hlarge
  let d := ‖(g a)^[k] z‖ - 2
  have hd : 0 < d := sub_pos.mpr hlarge
  have hgrow (m : ℕ) : (m:ℝ)*d + ‖(g a)^[k] z‖ ≤ ‖(g a)^[m+k] z‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      let y := (g a)^[m+k] z
      change (m:ℝ)*d + ‖(g a)^[k] z‖ ≤ ‖y‖ at ih
      have hy : ‖(g a)^[k] z‖ ≤ ‖y‖ :=
        (le_add_of_nonneg_left (by positivity)).trans ih
      have h := norm_sub_le (g a y) (a*y)
      rw [show g a y - a*y = y^2 by unfold g; ring, norm_pow, norm_mul, ha] at h
      rw [Nat.succ_add, Function.iterate_succ_apply', Nat.cast_succ]
      change ((m:ℝ)+1)*d + ‖(g a)^[k] z‖ ≤ ‖g a y‖
      have heq : d = ‖(g a)^[k] z‖ - 2 := rfl
      nlinarith only [ih, hy, h, heq, mul_nonneg (show 0 ≤ ‖y‖ - 1 by linarith)
        (show 0 ≤ ‖y‖ - 2 by linarith)]
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + ‖x‖)/d)
  linarith only [(div_lt_iff₀ hd).mp hn, hgrow n, hbound (n+k), hlarge]

/-- A small rotation return gives a comparably small dynamical return on an
interior disc. The estimate follows by telescoping along multiples of q. -/
lemma interior_return {a : ℂ} (ha : ‖a‖ = 1) {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    (hbound : ∀ k : ℕ, ∀ z : ℂ, ‖z‖ ≤ R → ‖(g a)^[k] z‖ ≤ 2)
    (q : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R^2/200000) :
    ‖(g a)^[q] z - z‖ ≤ 3 * ‖a^q-1‖ * ‖z‖ := by
  have hz' : ‖z‖ ≤ R^2/100000 := by linarith [sq_nonneg R]
  have hsmall (k : ℕ) : ‖(g a)^[k] z‖ ≤ 2*‖z‖ := by
    have h := orbit_lin hR hR' (hbound k) z 0 hz' (by rw [norm_zero]; positivity)
    simp only [orbit_zero, sub_zero] at h
    have ht := norm_le_norm_sub_add ((g a)^[k] z) (a^k*z)
    rw [norm_mul, norm_pow, ha, one_pow, one_mul] at ht
    linarith only [ht, h, norm_nonneg z]
  let b := a^q
  let u := (g a)^[q] z - z
  let y (k : ℕ) := (g a)^[k*q] z
  have hb : ‖b‖ = 1 := by simp [b, norm_pow, ha]
  have ht (k : ℕ) : ‖y (k+1) - y k - b^k * u‖ ≤ 1/100 * ‖u‖ := by
    have h := orbit_lin hR hR' (hbound (k*q)) ((g a)^[q] z) z
      (by linarith only [hsmall q, hz]) hz'
    unfold y b u
    rw [Nat.succ_mul, Function.iterate_add_apply, ← pow_mul, Nat.mul_comm q k]
    exact h
  let E := 1/100 * ‖u‖ + 2 * ‖b-1‖ * ‖z‖
  let A (k : ℕ) := b * y k - b^k * (k:ℂ) * u
  have htel (k : ℕ) : ‖A k‖ ≤ ‖z‖ + k * E := by
    induction k with
    | zero => simp [A, y, hb]
    | succ k ih =>
      have herr : ‖b * (1-b) * y k‖ ≤ 2 * ‖b-1‖ * ‖z‖ := by
        rw [norm_mul, norm_mul, hb, one_mul, norm_sub_rev (1:ℂ)]
        have hky : ‖y k‖ ≤ 2 * ‖z‖ := hsmall _
        linarith only [mul_le_mul_of_nonneg_left hky (norm_nonneg (b-1))]
      have hmain : ‖b * (y (k+1) - y k - b^k * u)‖ ≤ 1/100 * ‖u‖ := by
        rw [norm_mul, hb, one_mul]
        exact ht k
      have hih : ‖b * A k‖ ≤ ‖z‖ + k * E := by
        rw [norm_mul, hb, one_mul]
        exact ih
      calc
        ‖A (k+1)‖ = ‖b * A k + (b * (y (k+1) - y k - b^k * u) + b * (1-b) * y k)‖ := by
          congr 1
          simp only [A, pow_succ, Nat.cast_succ]
          ring
        _ ≤ _ := (norm_add_le _ _).trans
          (add_le_add hih ((norm_add_le _ _).trans (add_le_add hmain herr)))
        _ = _ := by rw [Nat.cast_succ]; unfold E; ring
  have hu : ‖u‖ ≤ E := by
    by_contra! h
    obtain ⟨k, hk⟩ := exists_nat_gt ((3*‖z‖)/(‖u‖-E))
    have hle := norm_le_norm_sub_add (b^k * (k:ℂ) * u) (b*y k)
    rw [norm_sub_rev, norm_mul, norm_mul, norm_pow, hb, one_pow, one_mul,
      Complex.norm_natCast, norm_mul, hb, one_mul] at hle
    change (k:ℝ) * ‖u‖ ≤ ‖A k‖ + ‖y k‖ at hle
    have hky : ‖y k‖ ≤ 2 * ‖z‖ := hsmall _
    linarith only [hle, htel k, hky, (div_lt_iff₀ (sub_pos.mpr h)).mp hk]
  change ‖u‖ ≤ 3 * ‖b-1‖ * ‖z‖
  unfold E at hu
  linarith only [hu, mul_nonneg (norm_nonneg (b-1)) (norm_nonneg z)]

theorem mem_julia (a x c : ℂ) (hx : x = a / 2) (hc : c = x - x^2) (ha : ‖a‖ = 1)
    (hw : ∀ ε : ℝ, 0 < ε → ∃ (q D : ℕ) (z : ℂ), 1000000 ≤ D ∧ z ≠ 0 ∧ ‖z‖ ≤ ε ∧
      ‖a^q-1‖ ≤ 8 / (D:ℝ) ∧ ‖(g a)^[q] z‖ ≤ 2 * ‖z‖ ∧
      100000 / (D:ℝ) * ‖z‖ ≤ ‖(g a)^[q] z - z‖) :
    x ∈ julia c := by
  have hfix : quad c x = x := by rw [quad, hc]; ring
  have hxmem : x ∈ filledJulia c := by
    change Bornology.IsBounded (Set.range fun n : ℕ => (quad c)^[n] x)
    refine isBounded_iff_forall_norm_le.mpr ⟨‖x‖, ?_⟩
    rintro y ⟨n, rfl⟩
    simp [Function.iterate_fixed hfix]
  refine ⟨subset_closure hxmem, ?_⟩
  intro hi
  obtain ⟨r, hr, hdisc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let R := min r 1
  have hR : 0 < R := lt_min hr zero_lt_one
  have hR' : R ≤ 1 := min_le_right _ _
  have hbound (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R) : ‖(g a)^[k] z‖ ≤ 2 := by
    apply bounded_orbit hx hc ha _ k
    apply hdisc
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]
    exact hz.trans (min_le_left _ _)
  obtain ⟨q, D, z, hD, hnz, hz, hsmall, _, hbig⟩ := hw (R^2 / 200000) (by positivity)
  have hu := interior_return ha hR hR' hbound q z hz
  have hD' : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hgap : 3 * (8 / (D:ℝ)) < 100000 / (D:ℝ) := by
    field_simp
    norm_num
  exact (not_lt_of_ge (hbig.trans hu))
    (mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ) ≤ 3)).trans_lt
      hgap) (norm_pos_iff.mpr hnz))

end Julia233

namespace Julia233

open Polynomial Function OMA.S_mo_233020

noncomputable section

private def genIter : ℕ → ℤ[X][X]
  | 0 => X
  | n+1 => genIter n ^ 2 + C X

private def genFix (n : ℕ) : ℤ[X][X] := genIter n - X

private lemma genIter_monic (n : ℕ) :
    (genIter n).Monic ∧ (genIter n).natDegree = 2 ^ n := by
  induction n with
  | zero => simp [genIter]
  | succ n ih =>
    have ht : (C (X : ℤ[X])).natDegree < (genIter n ^ 2).natDegree := by
      rw [natDegree_C, natDegree_pow, ih.2]
      positivity
    rw [genIter, natDegree_add_eq_left_of_natDegree_lt ht, natDegree_pow, ih.2,
      pow_succ 2 n, mul_comm 2 (2 ^ n)]
    exact ⟨(ih.1.pow 2).add_of_left (degree_lt_degree ht), rfl⟩

private lemma genFix_monic {n : ℕ} (hn : 0 < n) : (genFix n).Monic := by
  apply (genIter_monic n).1.sub_of_left
  apply degree_lt_degree
  rw [natDegree_X, (genIter_monic n).2]
  exact Nat.one_lt_pow hn.ne' (by decide)

private lemma genFix_eval {A : Type*} [CommRing A] [Algebra ℤ[X] A]
    (z : A) (n : ℕ) :
    aeval z (genFix n) = 0 ↔
      IsPeriodicPt (fun a : A => a ^ 2 + algebraMap ℤ[X] A X) n z := by
  rw [genFix, map_sub, aeval_X, sub_eq_zero]
  have h : aeval z (genIter n) = (fun a : A => a ^ 2 + algebraMap ℤ[X] A X)^[n] z := by
    induction n with
    | zero => simp [genIter]
    | succ n ih =>
      rw [genIter, map_add, map_pow, aeval_C, ih, iterate_succ_apply']
  rw [h]
  rfl

private lemma genFix_dvd {m n : ℕ} (h : m ∣ n) : genFix m ∣ genFix n := by
  let x := AdjoinRoot.root (genFix m)
  have he : aeval x (genFix m) = 0 := by simp [x]
  have hf := ((genFix_eval x m).mp he).trans_dvd h
  simpa [x] using (genFix_eval x n).mpr hf

private def reduceTwo : ℤ[X] →+* ZMod 2 := (aeval (0 : ZMod 2)).toRingHom

private lemma genFix_reduction (n : ℕ) :
    (genFix n).map reduceTwo = X ^ (Nat.card (ZMod 2)) ^ n - X := by
  rw [genFix, Polynomial.map_sub, map_X, Nat.card_eq_fintype_card, ZMod.card]
  congr 1
  induction n with
  | zero => simp [genIter]
  | succ n ih =>
    have ht : reduceTwo X = 0 := aeval_X _
    rw [genIter, Polynomial.map_add, Polynomial.map_pow, ih, map_C, ht, map_zero,
      add_zero, pow_succ 2 n, pow_mul]

private lemma genFix_squarefree {n : ℕ} (hn : 0 < n) :
    Squarefree ((genFix n).map reduceTwo) := by
  rw [genFix_reduction, Nat.card_eq_fintype_card, ZMod.card]
  apply Polynomial.Separable.squarefree
  refine ⟨0, -1, ?_⟩
  have ht : (2 : ZMod 2) = 0 := by decide
  simp [derivative_X_pow, ht, hn.ne']

/-- Over the residue field, an irreducible factor of degree m divides
the fixed point polynomial at precisely the multiples of m. -/
private lemma genFix_bound {H : ℤ[X][X]} {n : ℕ} (hn : 0 < n)
    (hm : H.Monic) (hd : 0 < H.natDegree) (hH : H ∣ genFix n)
    (hproper : ∀ m : ℕ, 0 < m → m < n → m ∣ n → genFix m * H ∣ genFix n) :
    n ≤ H.natDegree := by
  have hs := hm.natDegree_map reduceTwo
  obtain ⟨q, hq, hdq⟩ := exists_irreducible_of_natDegree_pos (hs.symm ▸ hd :
    0 < (H.map reduceTwo).natDegree)
  have hiff (k : ℕ) : q.natDegree ∣ k ↔ q ∣ (genFix k).map reduceTwo := by
    rw [genFix_reduction, hq.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X]
  have hdvd := (hiff n).mpr (hdq.trans (Polynomial.map_dvd reduceTwo hH))
  have hdeg := natDegree_le_of_dvd hdq (hm.map reduceTwo).ne_zero
  rw [hs] at hdeg
  by_contra! hl
  have hmul := Polynomial.map_dvd reduceTwo
    (hproper _ hq.natDegree_pos (lt_of_le_of_lt hdeg hl) hdvd)
  rw [Polynomial.map_mul] at hmul
  exact hq.not_isUnit (genFix_squarefree hn q
    ((mul_dvd_mul ((hiff _).mp (dvd_refl _)) hdq).trans hmul))

private lemma fractional_repr {c z : ℂ} (φ : ℤ[X] →+* ℂ) (hφ : φ X = c)
    (hz : z ∈ IntermediateField.adjoin ℚ ({c} : Set ℂ)) :
    ∃ a b, φ b ≠ 0 ∧ z = φ a / φ b := by
  refine IntermediateField.adjoin_induction ℚ
    (p := fun w _ => ∃ a b, φ b ≠ 0 ∧ w = φ a / φ b) ?_ ?_ ?_ ?_ ?_ hz
  · rintro w (rfl : w = c)
    exact ⟨X, 1, by simp [hφ]⟩
  · intro q
    refine ⟨q.num, q.den, ?_, ?_⟩
    · rw [map_natCast]
      exact_mod_cast q.den_ne_zero
    · rw [map_natCast, map_intCast]
      exact Rat.cast_def q
  · rintro _ _ _ _ ⟨a, b, hb, rfl⟩ ⟨u, v, hv, rfl⟩
    refine ⟨a*v + b*u, b*v, by rw [map_mul]; exact mul_ne_zero hb hv, ?_⟩
    simp only [map_add, map_mul, div_add_div _ _ hb hv]
  · rintro _ _ ⟨a, b, hb, rfl⟩
    by_cases ha : φ a = 0
    · exact ⟨0, 1, by simp [ha]⟩
    exact ⟨b, a, ha, inv_div _ _⟩
  · rintro _ _ _ _ ⟨a, b, hb, rfl⟩ ⟨u, v, hv, rfl⟩
    refine ⟨a*u, b*v, by rw [map_mul]; exact mul_ne_zero hb hv, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]

private lemma period_bound_integral [Algebra ℤ[X] ℂ] [Module.IsTorsionFree ℤ[X] ℂ]
    {c y : ℂ} (hX : algebraMap ℤ[X] ℂ X = c) (hy : y ∈ periodicPts (quad c)) :
    IsIntegral ℤ[X] y ∧ minimalPeriod (quad c) y ≤ (minpoly ℤ[X] y).natDegree := by
  let n := minimalPeriod (quad c) y
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts hy
  have he (k : ℕ) : aeval y (genFix k) = 0 ↔ IsPeriodicPt (quad c) k y := by
    rw [genFix_eval, hX]
    rfl
  have hp := (he n).mpr (isPeriodicPt_minimalPeriod _ _)
  have hi : IsIntegral ℤ[X] y := ⟨genFix n, genFix_monic hn, hp⟩
  refine ⟨hi, genFix_bound hn (minpoly.monic hi) (minpoly.natDegree_pos hi)
    (minpoly.isIntegrallyClosed_dvd hi hp) ?_⟩
  intro m hm hlt hdiv
  obtain ⟨g, hg⟩ := genFix_dvd hdiv
  rw [hg] at hp ⊢
  rw [map_mul] at hp
  have hne : aeval y (genFix m) ≠ 0 := fun h =>
    hlt.not_ge (((he m).mp h).minimalPeriod_le hm)
  exact mul_dvd_mul_left _ (minpoly.isIntegrallyClosed_dvd hi
    ((mul_eq_zero.mp hp).resolve_left hne))

theorem period_le_degree {c y : ℂ} (hc : Transcendental ℚ c)
    (hy : y ∈ Function.periodicPts (quad c)) :
    Function.minimalPeriod (quad c) y ≤ degOver c y := by
  let K := IntermediateField.adjoin ℚ ({c} : Set ℂ)
  let t : K := ⟨c, IntermediateField.mem_adjoin_simple_self ℚ c⟩
  let : Algebra ℤ[X] K := (aeval (R := ℤ) t).toRingHom.toAlgebra
  let : Algebra ℤ[X] ℂ := (aeval (R := ℤ) c).toRingHom.toAlgebra
  let : IsScalarTower ℤ[X] K ℂ :=
    IsScalarTower.of_algebraMap_eq fun p => aeval_algebraMap_apply ℂ t p
  have ht : Transcendental ℤ c := hc.restrictScalars (algebraMap ℤ ℚ).injective_int
  have hinj : Injective (algebraMap ℤ[X] ℂ) := transcendental_iff_injective.mp ht
  let : Module.IsTorsionFree ℤ[X] ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hX : algebraMap ℤ[X] ℂ X = c := aeval_X _
  let : FaithfulSMul ℤ[X] K := (faithfulSMul_iff_algebraMap_injective ..).mpr <| by
    rw [IsScalarTower.algebraMap_eq ℤ[X] K ℂ] at hinj
    exact fun _ _ he => hinj (congrArg (algebraMap K ℂ) he)
  let : IsFractionRing ℤ[X] K := IsFractionRing.of_field ℤ[X] K <| by
    intro z
    obtain ⟨a,b,_,e⟩ := fractional_repr (algebraMap ℤ[X] ℂ) hX z.property
    refine ⟨a,b,(algebraMap K ℂ).injective ?_⟩
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact e
  obtain ⟨hi, hdeg⟩ := period_bound_integral hX hy
  change minimalPeriod (quad c) y ≤ (minpoly K y).natDegree
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hi, (minpoly.monic hi).natDegree_map]
  exact hdeg

end

end Julia233

namespace Julia233

open Polynomial Function OMA.S_mo_233020

private lemma fixedPoint_mem_roots {c y : ℂ} {n : ℕ} (hn : 0 < n)
    (hy : IsPeriodicPt (quad c) n y) : y ∈ (iterPoly c n - X).roots := by
  have hi : (iterPoly c n).natDegree = 2^n ∧ (iterPoly c n).eval y = (quad c)^[n] y := by
    clear hn hy
    induction n with
    | zero => simp [iterPoly]
    | succ n ih =>
      have he : iterPoly c (n+1) = (X^2 + C c).comp (iterPoly c n) :=
        Function.iterate_succ_apply' _ _ _
      rw [he, natDegree_comp, natDegree_X_pow_add_C, ih.1, pow_succ' 2 n, eval_comp,
        ih.2, Function.iterate_succ_apply']
      simp [quad]
  refine mem_roots'.mpr ⟨?_, ?_⟩
  · intro h
    have ht := congrArg natDegree (sub_eq_zero.mp h)
    rw [hi.1, natDegree_X] at ht
    exact (Nat.one_lt_pow hn.ne' (by decide : 1 < 2)).ne' ht
  · rw [IsRoot, eval_sub, eval_X, hi.2, hy.eq, sub_self]

private lemma scale_gt_index (j : ℕ) : j < 100 * 4^j := by
  have h := (Nat.lt_two_pow_self : j < 2^j).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j)
  omega

/-- Adjacent stages cover all sufficiently large periods. -/
private lemma choose_stage (J n : ℕ) (hn : 2^((100 * 4^J)^2) ≤ n) :
    ∃ j : ℕ, J ≤ j ∧ 2^((100 * 4^j)^2) ≤ n ∧ n ≤ 2^((4 * (100 * 4^j))^2) := by
  have h : ∃ i : ℕ, n ≤ 2^((4 * (100 * 4^(J+i)))^2) := by
    refine ⟨n, (Nat.lt_two_pow_self : n < 2^n).le.trans ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    have ht := scale_gt_index (J+n)
    nlinarith
  refine ⟨J + Nat.find h, by omega, ?_, Nat.find_spec h⟩
  have hmin : ∀ i < Nat.find h, 2^((4 * (100 * 4^(J+i)))^2) < n :=
    fun _ hi => not_le.mp (Nat.find_min h hi)
  generalize Nat.find h = k at hmin ⊢
  cases k with
  | zero => exact hn
  | succ i =>
    have ht := (hmin i (by omega)).le
    rw [Nat.add_succ, pow_succ' 4 (J+i), mul_left_comm 100 4]
    exact ht

private lemma degree_decay {s d : ℕ} {k : ℝ} (hk : 0 < k)
    (hs : 4 ≤ (s:ℝ) * k) (hd : 2^(s^2) ≤ d) :
    (d:ℝ) ^ (-k) ≤ (1/2:ℝ) ^ (4*s) := by
  have hpow : (2:ℝ) ^ (s^2) ≤ d := by exact_mod_cast hd
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hpow (by linarith : -k ≤ 0)).trans ?_
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), one_div, inv_pow,
    ← Real.rpow_natCast (2:ℝ) (4*s), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) s)]

theorem not_approachable {a : ℂ} (x c : ℂ) (hx : x = a / 2) (hcx : c = x - x^2)
    (hc : Transcendental ℚ c)
    (hexcl : ∀ j : ℕ, let s := 100 * 4^j
      ∀ n : ℕ, 0 < n → n ≤ 2^((4*s)^2) →
      ∀ z : ℂ, ‖z‖ ≤ (1/2:ℝ)^(4*s) → (g a)^[n] z = z → z = 0) :
    ¬ IsApproachable c x := by
  rintro ⟨k, hk, hinf⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt (4 / k)
  let N := 2^((100 * 4^J)^2)
  have hfin : (⋃ n ∈ Set.Iio N, {z | z ∈ (iterPoly c n - X).roots}).Finite :=
    (Set.finite_Iio N).biUnion (fun n _ => Multiset.finite_toSet _)
  apply hinf
  apply (hfin.insert x).subset
  rintro y ⟨hy, hclose⟩
  let n := minimalPeriod (quad c) y
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts hy
  have hper : IsPeriodicPt (quad c) n y := isPeriodicPt_minimalPeriod _ _
  rcases lt_or_ge n N with hsmall | hlarge
  · exact Set.mem_insert_of_mem x
      (Set.mem_biUnion hsmall (fixedPoint_mem_roots hn hper))
  obtain ⟨j, hj, hlo, hup⟩ := choose_stage J n hlarge
  have hs : 4 ≤ ((100 * 4^j : ℕ) : ℝ) * k := by
    apply (div_le_iff₀ hk).mp
    exact hJ.le.trans (Nat.cast_le.mpr (hj.trans (scale_gt_index j).le))
  have hr := degree_decay hk hs (hlo.trans (period_le_degree hc hy))
  have hz : (g a)^[n] (y-x) = y-x := by
    apply add_left_cancel (a := x)
    rw [← conjugacy hx hcx, add_sub_cancel, hper.eq]
  have he := hexcl j n hn hup (y-x)
    (by rw [norm_sub_rev]; exact hclose.le.trans hr) hz
  exact Set.mem_insert_iff.mpr (Or.inl (sub_eq_zero.mp he))

end Julia233

namespace Julia233

open OMA.S_mo_233020 MeasureTheory

/-- Choose nested closed arcs, avoiding one algebraic multiplier at each step.
At a common multiplier the stages supply arbitrarily small Julia witnesses and
exclusion discs for every sufficiently large period. -/
theorem assemble (step : ∀ {s : ℕ} (A : Stage s) (v : ℂ), ∃ B : Stage (4*s), Works A B v) :
    ¬ (∀ c : ℂ, (∀ μ : Measure ℂ, IsMaxEntropyMeasure c μ → ∀ᵐ x ∂μ, IsDiophantine c x) ∧
      ∀ x ∈ julia c, IsApproachable c x) := by
  intro hall
  obtain ⟨e, he⟩ := avoid_sequence
  obtain ⟨q, a, hq, hroot, ha, hbound⟩ := initial
  let start : Stage 100 := ⟨q, a, le_rfl, hq, hroot, ha, hbound⟩
  let next (j : ℕ) (X : Σ s, Stage s) : Σ s, Stage s :=
    ⟨4*X.1, (step X.2 (e j)).choose⟩
  let seq : ℕ → Σ s, Stage s := Nat.rec (motive := fun _ => Σ s, Stage s) ⟨100, start⟩ next
  have hw (j : ℕ) : Works (seq j).2 (seq (j+1)).2 (e j) :=
    (step (seq j).2 (e j)).choose_spec
  have hs (j : ℕ) : (seq j).1 = 100*4^j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change 4 * (seq j).1 = 100 * 4^(j+1)
      rw [ih, pow_succ]
      ring
  let r (j : ℕ) := 1 / (100 * ((seq j).2.q:ℝ))
  have hr (j : ℕ) : 0 < r j := by
    have hpos : 0 < (seq j).1 := by rw [hs]; positivity
    have hqpos : 0 < (seq j).2.q := lt_of_lt_of_le (by positivity) (seq j).2.hq
    unfold r
    positivity
  obtain ⟨u, hu, hnear⟩ := common_unit (fun j => (seq j).2.a) r (fun j => (seq j).2.unit) hr
    (fun j v hv hn => (hw j v hv hn).2.1)
  have hok (j : ℕ) := hw j u hu (hnear (j+1))
  have htrans := he u (fun j => (hok j).1)
  have hjulia : u/2 ∈ julia (u/2 - (u/2)^2) := by
    apply mem_julia u _ _ rfl rfl hu
    intro ε hε
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
    obtain ⟨m, D, z, hD, hnz, hz, hrest⟩ := (hok j).2.2.2
    have hj' : j ≤ (seq j).1 := by
      rw [hs]
      have hlt := (Nat.lt_two_pow_self : j < 2^j).trans_le
        (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j)
      omega
    exact ⟨m, D, z, hD, hnz, hz.trans ((pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hj').trans hj.le), hrest⟩
  refine not_approachable (a := u) _ _ rfl rfl htrans ?_ ((hall _).2 _ hjulia)
  intro j
  have hexcl := (hok j).2.2.1
  rw [hs j] at hexcl
  exact hexcl

end Julia233

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233020.main) := by
  exact Julia233.assemble Julia233.step
